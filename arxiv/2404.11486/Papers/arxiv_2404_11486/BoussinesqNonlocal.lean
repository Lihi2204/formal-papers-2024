module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Yusuf Fayziev, Muattar
   Khudoykulova, "On the non-local problem for Boussinesq type fractional equation",
   arXiv:2404.11486 (v1), https://arxiv.org/abs/2404.11486. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11486.CaputoODE
public import Papers.arxiv_2404_11486.MittagLefflerBounds
public import Papers.arxiv_2404_11486.SpectralOperator

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Non-Local Problem for the Fractional Boussinesq Equation

Formalizes the abstract non-local time-boundary problem for the fractional Boussinesq differential
equation $D_t^\alpha u(t) + A D_t^\alpha u(t) + \nu^2 A u(t) = 0$ ($0 < t < T$, $1 < \alpha < 2$)
with conditions $u(0) = u(T)$ and $\int_0^T u(t)\,\mathrm{d}t = \varphi$, its Fourier eigenmode
projection and $2 \times 2$ Mittag-Leffler algebraic system, partial-sum norm estimates, series
regularity, unconditional existence and uniqueness for $\varphi \in D(A)$, and an intended-domain
witness on $\ell^2(\mathbb{N}, \mathbb{C})$ under standard Lean axioms for R. Ashurov, Y. Fayziev,
and M. Khudoykulova, *On the non-local problem for Boussinesq type fractional equation*
(`arXiv:2404.11486v1`).

## Main declarations

- **Modal frequency, solution predicate, and formal Fourier series**: `boussinesqModalFreq`,
  `boussinesqModalFreq_pos`, `boussinesqModalFreq_lt`, `boussinesqModalFreq_mem_Ioc`,
  `boussinesqModalFreq_sq`, `IsBoussinesqNonlocalSolution`, `isBoussinesqNonlocalSolution_iff`,
  `IsBoussinesqNonlocalSolution.congr_of_eqOn`, `boussinesqModalDenom`, `boussinesqModalDenom_pos`,
  `boussinesqCoeffA`, `boussinesqCoeffB`, `boussinesqModalFunc`, `boussinesqSeriesTerm`,
  `boussinesqSeriesTerm_eq_formula`, `boussinesqPartialSum`, `boussinesqSolution`.
- **Fourier mode ODE, $2 \times 2$ Mittag-Leffler system, and uniqueness**:
  `boussinesqModalSystem_iff`, `fourierCoeff_solution_ode_and_nonlocal`,
  `fourierCoeff_eq_boussinesqModalFunc_of_isBoussinesqNonlocalSolution`,
  `eqOn_of_isBoussinesqNonlocalSolution`, `eqOn_zero_of_isBoussinesqNonlocalSolution_zero`.
- **Partial-sum estimates, domain regularity, and main existence-uniqueness theorems**:
  `norm_applyOp_boussinesqPartialSum_sq_le`, `norm_invOneAddOp_applyOp_boussinesqPartialSum_sq_le`,
  `hasSum_boussinesqSolution`, `boussinesqSolution_mem_domain`,
  `continuousOn_applyOp_boussinesqSolution`, `continuousOn_domainSpace_boussinesqSolution`,
  `caputoDerivBoussinesq_boussinesqSolution_eq`, `isBoussinesqNonlocalSolution_boussinesqSolution`,
  `exists_unique_isBoussinesqNonlocalSolution`,
  `exists_eigenbasis_and_unique_isBoussinesqNonlocalSolution`,
  `dirichletSeqOp_boussinesqNonlocal_nonvacuous`.

## Source correspondence

* `main.tex` (`arXiv:2404.11486v1`):
  - Section 1 (`\label{prob1}`, `\label{ConB}`, `\label{ConIn}`, `\label{def}`, `\label{w2}`,
    `\label{yechim}`, lines 113–184): `boussinesqModalFreq`, `IsBoussinesqNonlocalSolution`,
    `boussinesqSeriesTerm`, `boussinesqSeriesTerm_eq_formula`, `boussinesqSolution`,
    `exists_unique_isBoussinesqNonlocalSolution`,
    `exists_eigenbasis_and_unique_isBoussinesqNonlocalSolution`.
  - Section 3 (`\label{eq1}`–`\label{koef2}`, lines 329–379): `boussinesqModalDenom`,
    `boussinesqCoeffA`, `boussinesqCoeffB`, `boussinesqModalFunc`, `boussinesqModalSystem_iff`,
    `fourierCoeff_solution_ode_and_nonlocal`,
    `fourierCoeff_eq_boussinesqModalFunc_of_isBoussinesqNonlocalSolution`,
    `eqOn_of_isBoussinesqNonlocalSolution`, `eqOn_zero_of_isBoussinesqNonlocalSolution_zero`.
  - Section 4 (`\label{baho1}`–`\label{baho2}`, `\label{es1}`–`\label{es2}`, lines 384–449):
    `boussinesqPartialSum`, `norm_applyOp_boussinesqPartialSum_sq_le`,
    `norm_invOneAddOp_applyOp_boussinesqPartialSum_sq_le`, `boussinesqSolution_mem_domain`,
    `continuousOn_domainSpace_boussinesqSolution`, `caputoDerivBoussinesq_boussinesqSolution_eq`,
    `isBoussinesqNonlocalSolution_boussinesqSolution`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace LinearPMap Real Topology lp

namespace Papers.arxiv_2404_11486

section Definitions

/-- Spectral modal frequency $\nu_k = \nu \sqrt{\lambda_k / (1 + \lambda_k)}$. -/
noncomputable def boussinesqModalFreq (ν lam : ℝ) : ℝ := ν * Real.sqrt (lam / (1 + lam))

/-- Definitional unfolding of `boussinesqModalFreq`. -/
theorem boussinesqModalFreq_def (ν lam : ℝ) :
    boussinesqModalFreq ν lam = ν * Real.sqrt (lam / (1 + lam)) := by rfl

/-- Strict positivity of `boussinesqModalFreq ν lam` for $\nu > 0$ and $\lambda > 0$. -/
theorem boussinesqModalFreq_pos {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    0 < boussinesqModalFreq ν lam :=
  mul_pos hν (Real.sqrt_pos.mpr (div_pos hlam (by linarith)))

/-- Strict upper bound `boussinesqModalFreq ν lam < ν` for $\nu > 0$ and $\lambda \ge 0$. -/
theorem boussinesqModalFreq_lt {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 ≤ lam) :
    boussinesqModalFreq ν lam < ν := by
  rw [boussinesqModalFreq_def]
  have hlt1 : lam / (1 + lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsqrt : Real.sqrt (lam / (1 + lam)) < 1 :=
    (Real.sqrt_lt_sqrt (div_nonneg hlam (by linarith)) hlt1).trans_eq Real.sqrt_one
  nlinarith

/-- Membership `boussinesqModalFreq ν lam ∈ (0, ν]` for $\nu > 0$ and $\lambda > 0$. -/
theorem boussinesqModalFreq_mem_Ioc {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    boussinesqModalFreq ν lam ∈ Set.Ioc 0 ν :=
  ⟨boussinesqModalFreq_pos hν hlam, (boussinesqModalFreq_lt hν hlam.le).le⟩

/-- Square of `boussinesqModalFreq`: $(\nu \sqrt{\lambda / (1 + \lambda)})^2 =
\nu^2 \lambda / (1 + \lambda)$ for $\lambda \ge 0$. -/
@[simp, grind =]
theorem boussinesqModalFreq_sq {ν lam : ℝ} (hlam : 0 ≤ lam) :
    (boussinesqModalFreq ν lam) ^ 2 = ν ^ 2 * (lam / (1 + lam)) := by
  rw [boussinesqModalFreq_def, mul_pow, Real.sq_sqrt (div_nonneg hlam (by linarith))]

section HilbertDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Classical solution predicate for the non-local fractional Boussinesq problem on $[0, T]$:
$u \in C([0, T]; H)$, twice differentiable on $(0, T)$ with $u''$ Riemann-Liouville integrable of
order $2 - \alpha$, $D_t^\alpha u, A u, A D_t^\alpha u \in C((0, T); H)$ with pointwise membership
in $D(A)$, $D_t^\alpha u(t) + A D_t^\alpha u(t) + \nu^2 A u(t) = 0$ on $(0, T)$, $u(0) = u(T)$,
and $\int_0^T u(t)\,\mathrm{d}t = \varphi$. -/
def IsBoussinesqNonlocalSolution (A : H →ₗ.[ℂ] H) (α ν T : ℝ) (φ : H) (u : ℝ → H) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t ∧
      MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0 (iteratedDeriv 2 u) t) ∧
    ContinuousOn (caputoDerivBoussinesq α u) (Set.Ioo 0 T) ∧ (∀ t ∈ Set.Ioo 0 T, u t ∈ A.domain) ∧
    ContinuousOn (fun t ↦ applyOp A (u t)) (Set.Ioo 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, caputoDerivBoussinesq α u t ∈ A.domain) ∧
    ContinuousOn (fun t ↦ applyOp A (caputoDerivBoussinesq α u t)) (Set.Ioo 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, caputoDerivBoussinesq α u t + applyOp A (caputoDerivBoussinesq α u t) +
      ((ν ^ 2 : ℝ) : ℂ) • applyOp A (u t) = 0) ∧ u 0 = u T ∧ ∫ t in (0 : ℝ)..T, u t = φ

/-- Unfolding equivalence for `IsBoussinesqNonlocalSolution`. -/
@[simp, grind =]
theorem isBoussinesqNonlocalSolution_iff {A : H →ₗ.[ℂ] H} {α ν T : ℝ} {φ : H} {u : ℝ → H} :
    IsBoussinesqNonlocalSolution A α ν T φ u ↔
      ContinuousOn u (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t ∧
          MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0 (iteratedDeriv 2 u) t) ∧
        ContinuousOn (caputoDerivBoussinesq α u) (Set.Ioo 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, u t ∈ A.domain) ∧
        ContinuousOn (fun t ↦ applyOp A (u t)) (Set.Ioo 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, caputoDerivBoussinesq α u t ∈ A.domain) ∧
        ContinuousOn (fun t ↦ applyOp A (caputoDerivBoussinesq α u t)) (Set.Ioo 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, caputoDerivBoussinesq α u t + applyOp A (caputoDerivBoussinesq α u t) +
          ((ν ^ 2 : ℝ) : ℂ) • applyOp A (u t) = 0) ∧ u 0 = u T ∧ ∫ t in (0 : ℝ)..T, u t = φ := by
  rfl

/-- Agreement on $[0, T]$ ($T \ge 0$) preserves `IsBoussinesqNonlocalSolution`. -/
theorem IsBoussinesqNonlocalSolution.congr_of_eqOn {A : H →ₗ.[ℂ] H} {α ν T : ℝ} {φ : H}
    {u₁ u₂ : ℝ → H} (hT : 0 ≤ T) (hu : IsBoussinesqNonlocalSolution A α ν T φ u₁)
    (hEq : Set.EqOn u₁ u₂ (Set.Icc 0 T)) :
    IsBoussinesqNonlocalSolution A α ν T φ u₂ := by
  rw [isBoussinesqNonlocalSolution_iff] at hu ⊢
  rcases hu with ⟨hc₁, hd₁, hcapc₁, hdom₁, hAc₁, hcapdom₁, hAcapc₁, hpde₁, hbc₁, hint₁⟩
  have hEq_Ioo : Set.EqOn u₁ u₂ (Set.Ioo 0 T) := hEq.mono Ioo_subset_Icc_self
  have hcap_eq : Set.EqOn (caputoDerivBoussinesq α u₁) (caputoDerivBoussinesq α u₂)
      (Set.Ioo 0 T) := fun t ht ↦ by
    rw [caputoDerivBoussinesq_def, caputoDerivBoussinesq_def]
    exact MeasureTheory.caputoDerivOrder_congr (hEq_Ioo.mono (Ioo_subset_Ioo_right ht.2.le))
  refine ⟨hc₁.congr hEq.symm, ?_, hcapc₁.congr hcap_eq.symm,
    fun t ht ↦ hEq_Ioo ht ▸ hdom₁ t ht,
    hAc₁.congr fun t ht ↦ congrArg (applyOp A) (hEq_Ioo ht).symm,
    fun t ht ↦ hcap_eq ht ▸ hcapdom₁ t ht,
    hAcapc₁.congr fun t ht ↦ congrArg (applyOp A) (hcap_eq ht).symm,
    fun t ht ↦ by rw [← hcap_eq ht, ← hEq_Ioo ht]; exact hpde₁ t ht,
    by rw [← hEq ⟨le_rfl, hT⟩, ← hEq ⟨hT, le_rfl⟩, hbc₁], ?_⟩
  · intro t ht
    have hev : u₁ =ᶠ[𝓝 t] u₂ :=
      eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hEq_Ioo hs
    have hiter_eq : Set.EqOn (iteratedDeriv 2 u₁) (iteratedDeriv 2 u₂) (Set.Ioo 0 t) :=
      (hEq_Ioo.mono (Ioo_subset_Ioo_right ht.2.le)).iteratedDeriv_of_isOpen isOpen_Ioo 2
    have hrl : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0 (iteratedDeriv 2 u₂) t := by
      have h0 := (hd₁ t ht).2.2
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h0 ⊢
      exact h0.congr_fun (fun ξ hξ ↦ congrArg _ (hiter_eq hξ)) measurableSet_Ioo
    exact ⟨(hd₁ t ht).1.congr_of_eventuallyEq hev.symm,
      (hd₁ t ht).2.1.congr_of_eventuallyEq hev.deriv.symm, hrl⟩
  · rw [← hint₁]
    exact intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hT]; exact hEq.symm)

end HilbertDefs

/-- Modal spectral denominator $(E_{\alpha, 2}(-\mu^2 T^\alpha))^2 +
E_{\alpha, 3}(-\mu^2 T^\alpha)(1 - E_{\alpha, 1}(-\mu^2 T^\alpha))$. -/
noncomputable def boussinesqModalDenom (α μ T : ℝ) : ℝ :=
  (Real.mittagLeffler α 2 (-μ ^ 2 * T ^ α)) ^ 2 +
    Real.mittagLeffler α 3 (-μ ^ 2 * T ^ α) * (1 - Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α))

/-- Definitional unfolding of `boussinesqModalDenom`. -/
theorem boussinesqModalDenom_def (α μ T : ℝ) :
    boussinesqModalDenom α μ T = (Real.mittagLeffler α 2 (-μ ^ 2 * T ^ α)) ^ 2 +
      Real.mittagLeffler α 3 (-μ ^ 2 * T ^ α) *
        (1 - Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α)) := by rfl

/-- Strict positivity of `boussinesqModalDenom α μ T` for $1 < \alpha < 2$, $\mu \ge 0$, $T \ge 0$.
-/
theorem boussinesqModalDenom_pos {α μ T : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (hμ : 0 ≤ μ)
    (hT : 0 ≤ T) : 0 < boussinesqModalDenom α μ T := by
  rw [boussinesqModalDenom_def,
    boussinesqModalDenom_eq_boussinesqDenom (lt_trans zero_lt_one hα₁) hμ hT]
  exact boussinesqDenom_pos hα₁ hα₂ (mul_nonneg (Real.rpow_nonneg hμ _) hT)

/-- First Fourier modal coefficient $a_k = \varphi_k E_{\alpha, 2}(-\mu^2 T^\alpha) / (T \Delta)$.
-/
noncomputable def boussinesqCoeffA (α T μ : ℝ) (φk : ℂ) : ℂ :=
  φk * (Real.mittagLeffler α 2 (-μ ^ 2 * T ^ α) : ℂ) /
    ((T * boussinesqModalDenom α μ T : ℝ) : ℂ)

/-- Definitional unfolding of `boussinesqCoeffA`. -/
theorem boussinesqCoeffA_def (α T μ : ℝ) (φk : ℂ) :
    boussinesqCoeffA α T μ φk = φk * (Real.mittagLeffler α 2 (-μ ^ 2 * T ^ α) : ℂ) /
      ((T * boussinesqModalDenom α μ T : ℝ) : ℂ) := by rfl

/-- Second Fourier modal coefficient
$b_k = \varphi_k (1 - E_{\alpha, 1}(-\mu^2 T^\alpha)) / (T^2 \Delta)$. -/
noncomputable def boussinesqCoeffB (α T μ : ℝ) (φk : ℂ) : ℂ :=
  φk * ((1 - Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α) : ℝ) : ℂ) /
    ((T ^ 2 * boussinesqModalDenom α μ T : ℝ) : ℂ)

/-- Definitional unfolding of `boussinesqCoeffB`. -/
theorem boussinesqCoeffB_def (α T μ : ℝ) (φk : ℂ) :
    boussinesqCoeffB α T μ φk = φk * ((1 - Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α) : ℝ) : ℂ) /
      ((T ^ 2 * boussinesqModalDenom α μ T : ℝ) : ℂ) := by rfl

/-- Scalar modal time profile
$T_k(t) = a_k E_{\alpha, 1}(-\mu^2 t^\alpha) + b_k t E_{\alpha, 2}(-\mu^2 t^\alpha)$. -/
noncomputable def boussinesqModalFunc (α T μ : ℝ) (φk : ℂ) (t : ℝ) : ℂ :=
  boussinesqCoeffA α T μ φk * (Real.mittagLeffler α 1 (-μ ^ 2 * t ^ α) : ℂ) +
    boussinesqCoeffB α T μ φk * ((t * Real.mittagLeffler α 2 (-μ ^ 2 * t ^ α) : ℝ) : ℂ)

/-- Definitional unfolding of `boussinesqModalFunc`. -/
theorem boussinesqModalFunc_def (α T μ : ℝ) (φk : ℂ) (t : ℝ) :
    boussinesqModalFunc α T μ φk t =
      boussinesqCoeffA α T μ φk * (Real.mittagLeffler α 1 (-μ ^ 2 * t ^ α) : ℂ) +
        boussinesqCoeffB α T μ φk *
          ((t * Real.mittagLeffler α 2 (-μ ^ 2 * t ^ α) : ℝ) : ℂ) := by rfl

/-- At zero Fourier datum $\varphi_k = 0$, `boussinesqModalFunc` vanishes identically. -/
@[simp, grind =]
theorem boussinesqModalFunc_zero_right (α T μ t : ℝ) :
    boussinesqModalFunc α T μ 0 t = 0 := by
  simp [boussinesqModalFunc_def, boussinesqCoeffA_def, boussinesqCoeffB_def]

section SeriesDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The $k$-th eigenmode summand $T_k(t) v_k$ of the spectral series solution. -/
noncomputable def boussinesqSeriesTerm (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α ν T : ℝ)
    (φ : H) (t : ℝ) (k : ℕ) : H :=
  boussinesqModalFunc α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k) t • v k

/-- Definitional unfolding of `boussinesqSeriesTerm`. -/
theorem boussinesqSeriesTerm_def (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α ν T : ℝ) (φ : H)
    (t : ℝ) (k : ℕ) :
    boussinesqSeriesTerm v lam α ν T φ t k =
      boussinesqModalFunc α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k) t • v k := by rfl

/-- Explicit expanded formula for the $k$-th series summand in terms of Mittag-Leffler functions,
the modal frequency $\nu_k = \nu \sqrt{\lambda_k / (1 + \lambda_k)}$, and $\varphi_k =
\langle v_k, \varphi \rangle$. -/
theorem boussinesqSeriesTerm_eq_formula (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α ν T : ℝ)
    (φ : H) (t : ℝ) (k : ℕ) :
    boussinesqSeriesTerm v lam α ν T φ t k =
      (fourierCoeff v φ k *
          (Real.mittagLeffler α 2 (-(boussinesqModalFreq ν (lam k)) ^ 2 * T ^ α) : ℂ) *
          (Real.mittagLeffler α 1 (-(boussinesqModalFreq ν (lam k)) ^ 2 * t ^ α) : ℂ) /
          ((T * ((Real.mittagLeffler α 2 (-(boussinesqModalFreq ν (lam k)) ^ 2 * T ^ α)) ^ 2 +
            Real.mittagLeffler α 3 (-(boussinesqModalFreq ν (lam k)) ^ 2 * T ^ α) *
              (1 - Real.mittagLeffler α 1
                (-(boussinesqModalFreq ν (lam k)) ^ 2 * T ^ α))) : ℝ) : ℂ) +
        fourierCoeff v φ k * (t : ℂ) *
          ((1 - Real.mittagLeffler α 1
            (-(boussinesqModalFreq ν (lam k)) ^ 2 * T ^ α) : ℝ) : ℂ) *
          (Real.mittagLeffler α 2 (-(boussinesqModalFreq ν (lam k)) ^ 2 * t ^ α) : ℂ) /
          ((T ^ 2 * ((Real.mittagLeffler α 2
              (-(boussinesqModalFreq ν (lam k)) ^ 2 * T ^ α)) ^ 2 +
            Real.mittagLeffler α 3 (-(boussinesqModalFreq ν (lam k)) ^ 2 * T ^ α) *
              (1 - Real.mittagLeffler α 1
                (-(boussinesqModalFreq ν (lam k)) ^ 2 * T ^ α))) : ℝ) : ℂ)) • v k := by
  rw [boussinesqSeriesTerm_def, boussinesqModalFunc_def, boussinesqCoeffA_def,
    boussinesqCoeffB_def, boussinesqModalDenom_def]
  congr 1; push_cast; ring

/-- Partial sum $S_j(t) = \sum_{k=0}^{j-1} T_k(t) v_k$ of the spectral series. -/
noncomputable def boussinesqPartialSum (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α ν T : ℝ)
    (φ : H) (j : ℕ) (t : ℝ) : H :=
  ∑ k ∈ Finset.range j, boussinesqSeriesTerm v lam α ν T φ t k

/-- Definitional unfolding of `boussinesqPartialSum`. -/
theorem boussinesqPartialSum_def (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α ν T : ℝ) (φ : H)
    (j : ℕ) (t : ℝ) :
    boussinesqPartialSum v lam α ν T φ j t =
      ∑ k ∈ Finset.range j, boussinesqSeriesTerm v lam α ν T φ t k := by rfl

/-- Infinite spectral series $u(t) = \sum_{k=0}^\infty T_k(t) v_k$ solving the non-local fractional
Boussinesq problem. -/
noncomputable def boussinesqSolution (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α ν T : ℝ)
    (φ : H) (t : ℝ) : H :=
  ∑' k : ℕ, boussinesqSeriesTerm v lam α ν T φ t k

/-- Definitional unfolding of `boussinesqSolution`. -/
theorem boussinesqSolution_def (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (α ν T : ℝ) (φ : H)
    (t : ℝ) :
    boussinesqSolution v lam α ν T φ t = ∑' k : ℕ, boussinesqSeriesTerm v lam α ν T φ t k := by rfl

end SeriesDefs

end Definitions

section ModalSystemAndUniqueness

private lemma intervalIntegral_mittagLeffler_linear_comb {α : ℝ} (hα : 0 < α) (w : ℝ) {T : ℝ}
    (hT : 0 ≤ T) (a b : ℂ) :
    (∫ t in (0 : ℝ)..T, (((Real.mittagLeffler α 1 (w * t ^ α) : ℝ) : ℂ) * a +
        ((t * Real.mittagLeffler α 2 (w * t ^ α) : ℝ) : ℂ) * b)) =
      ((T * Real.mittagLeffler α 2 (w * T ^ α) : ℝ) : ℂ) * a +
        ((T ^ 2 * Real.mittagLeffler α 3 (w * T ^ α) : ℝ) : ℂ) * b := by
  have hc₁ : ContinuousOn (fun t : ℝ ↦ ((Real.mittagLeffler α 1 (w * t ^ α) : ℝ) : ℂ) * a)
      (Set.Icc 0 T) := (Complex.continuous_ofReal.comp_continuousOn
    ((Real.contDiff_mittagLeffler hα 1).continuous.comp_continuousOn
      (continuousOn_const.mul (Real.continuous_rpow_const hα.le).continuousOn))).mul
    continuousOn_const
  have hc₂ : ContinuousOn (fun t : ℝ ↦ ((t * Real.mittagLeffler α 2 (w * t ^ α) : ℝ) : ℂ) * b)
      (Set.Icc 0 T) := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_id.mul ((Real.contDiff_mittagLeffler hα 2).continuous.comp_continuousOn
      (continuousOn_const.mul (Real.continuous_rpow_const hα.le).continuousOn)))).mul
    continuousOn_const
  rw [intervalIntegral.integral_add (hc₁.intervalIntegrable_of_Icc hT)
      (hc₂.intervalIntegrable_of_Icc hT), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_mittagLeffler_one hα w hT,
    integral_mul_mittagLeffler_two hα w hT]

/-- Unique solvability and Cramer formulas for the $2 \times 2$ non-local modal system
$a = E_{\alpha, 1}(-\mu^2 T^\alpha) a + T E_{\alpha, 2}(-\mu^2 T^\alpha) b$ and
$\int_0^T (E_{\alpha, 1}(-\mu^2 t^\alpha) a + t E_{\alpha, 2}(-\mu^2 t^\alpha) b)\,\mathrm{d}t =
\varphi_k$ when $1 < \alpha < 2$, $\mu > 0$, and $T > 0$. -/
theorem boussinesqModalSystem_iff {α μ T : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (hμ : 0 < μ)
    (hT : 0 < T) (φk a b : ℂ) :
    (a = ((Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α) : ℝ) : ℂ) * a +
        ((T * Real.mittagLeffler α 2 (-μ ^ 2 * T ^ α) : ℝ) : ℂ) * b ∧
      (∫ t in (0 : ℝ)..T, (((Real.mittagLeffler α 1 (-μ ^ 2 * t ^ α) : ℝ) : ℂ) * a +
        ((t * Real.mittagLeffler α 2 (-μ ^ 2 * t ^ α) : ℝ) : ℂ) * b)) = φk) ↔
      a = boussinesqCoeffA α T μ φk ∧ b = boussinesqCoeffB α T μ φk := by
  rw [intervalIntegral_mittagLeffler_linear_comb (lt_trans zero_lt_one hα₁) (-μ ^ 2) hT.le a b,
    boussinesqCoeffA_def, boussinesqCoeffB_def]
  set E1 : ℝ := Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α)
  set E2 : ℝ := Real.mittagLeffler α 2 (-μ ^ 2 * T ^ α)
  set E3 : ℝ := Real.mittagLeffler α 3 (-μ ^ 2 * T ^ α)
  set D : ℝ := boussinesqModalDenom α μ T
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hDc : (D : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (boussinesqModalDenom_pos hα₁ hα₂ hμ.le hT.le).ne'
  have hDc_exp : (E2 : ℂ) ^ 2 + (E3 : ℂ) * (1 - (E1 : ℂ)) = (D : ℂ) := by
    change (E2 : ℂ) ^ 2 + (E3 : ℂ) * (1 - (E1 : ℂ)) = ((E2 ^ 2 + E3 * (1 - E1) : ℝ) : ℂ)
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (1 - (E1 : ℂ)) * a - (T : ℂ) * (E2 : ℂ) * b = 0 := by linear_combination h1
    exact ⟨by field_simp [hTc, hDc]; rw [← hDc_exp]
              linear_combination (T : ℂ) * (E3 : ℂ) * h1' + (E2 : ℂ) * h2,
      by field_simp [hTc, hDc]; rw [← hDc_exp]
         linear_combination -(T : ℂ) * (E2 : ℂ) * h1' + (1 - (E1 : ℂ)) * h2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by field_simp [hTc, hDc]; ring,
      by field_simp [hTc, hDc]; linear_combination φk * hDc_exp⟩

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Projecting any solution $u$ of `IsBoussinesqNonlocalSolution` onto $v_k$ yields a scalar mode
$T_k(t) = \langle v_k, u(t) \rangle$ satisfying $D_t^\alpha T_k(t) + \nu_k^2 T_k(t) = 0$ on
$(0, T)$, $T_k(0) = T_k(T)$, and $\int_0^T T_k(t)\,\mathrm{d}t = \varphi_k$. -/
theorem fourierCoeff_solution_ode_and_nonlocal {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H}
    {lam : ℕ → ℝ} {α ν T : ℝ} {φ : H} {u : ℝ → H} (hsa : IsSelfAdjoint A)
    (heig : IsEigenbasisOf A v lam) (hT : 0 < T)
    (hu : IsBoussinesqNonlocalSolution A α ν T φ u) (k : ℕ) :
    (∀ t ∈ Set.Ioo 0 T, caputoDerivBoussinesq α (fun s ↦ fourierCoeff v (u s) k) t +
        (((boussinesqModalFreq ν (lam k)) ^ 2 : ℝ) : ℂ) * fourierCoeff v (u t) k = 0) ∧
      fourierCoeff v (u 0) k = fourierCoeff v (u T) k ∧
      (∫ t in (0 : ℝ)..T, fourierCoeff v (u t) k) = fourierCoeff v φ k := by
  rcases isBoussinesqNonlocalSolution_iff.mp hu with
    ⟨hcont, hdiff, -, hdom, -, hcapdom, -, hpde, hbc, hint⟩
  let L : H →L[ℝ] ℂ := (innerSL ℂ (v k)).restrictScalars ℝ
  have hL_eq : (fun s ↦ fourierCoeff v (u s) k) = L ∘ u := by ext s; simp [L, fourierCoeff_eq_inner]
  have hlam_pos : 0 < lam k := ((isEigenbasisOf_iff.mp heig) k).1
  refine ⟨fun t ht ↦ ?_, congrArg (fun x ↦ fourierCoeff v x k) hbc, ?_⟩
  · rw [hL_eq, ContinuousLinearMap.map_caputoDerivBoussinesq L
      (fun ξ hξ ↦ ⟨(hdiff ξ ⟨hξ.1, hξ.2.trans ht.2⟩).1, (hdiff ξ ⟨hξ.1, hξ.2.trans ht.2⟩).2.1⟩)
      (hdiff t ht).2.2]
    change ⟪v k, caputoDerivBoussinesq α u t⟫_ℂ +
      (((boussinesqModalFreq ν (lam k)) ^ 2 : ℝ) : ℂ) * fourierCoeff v (u t) k = 0
    have hpde_k := congrArg (fun x ↦ ⟪v k, x⟫_ℂ) (hpde t ht)
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_zero_right,
      inner_applyOp_basis hsa heig (hcapdom t ht) k,
      inner_applyOp_basis hsa heig (hdom t ht) k, fourierCoeff_eq_inner] at hpde_k
    have h1lam : (1 : ℂ) + (lam k : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + lam k ≠ 0)
    rw [boussinesqModalFreq_sq hlam_pos.le]; push_cast at hpde_k ⊢; field_simp [h1lam]
    linear_combination hpde_k
  · have hcomp := L.intervalIntegral_comp_comm (hcont.intervalIntegrable_of_Icc (μ := volume) hT.le)
    simpa only [L, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
      fourierCoeff_eq_inner, hint] using hcomp

/-- Every solution $u$ of `IsBoussinesqNonlocalSolution` ($1 < \alpha < 2$, $\nu > 0$, $T > 0$) has
Fourier coefficients uniquely given by `boussinesqModalFunc` across all $t \in [0, T]$ and
$k \in \mathbb{N}$. -/
theorem fourierCoeff_eq_boussinesqModalFunc_of_isBoussinesqNonlocalSolution {A : H →ₗ.[ℂ] H}
    {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} {α ν T : ℝ} {φ : H} {u : ℝ → H}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T)
    (hu : IsBoussinesqNonlocalSolution A α ν T φ u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : ℕ) :
    fourierCoeff v (u t) k =
      boussinesqModalFunc α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k) t := by
  rcases isBoussinesqNonlocalSolution_iff.mp hu with ⟨hcont, hdiff, -⟩
  obtain ⟨hode, hbc, hint⟩ := fourierCoeff_solution_ode_and_nonlocal hsa heig hT hu k
  let μ : ℝ := boussinesqModalFreq ν (lam k)
  have hμ : 0 < μ := boussinesqModalFreq_pos hν ((isEigenbasisOf_iff.mp heig) k).1
  let L : H →L[ℝ] ℂ := (innerSL ℂ (v k)).restrictScalars ℝ
  let Tk : ℝ → ℂ := fun s ↦ fourierCoeff v (u s) k
  have hTk_eq : Tk = L ∘ u := by ext s; simp [Tk, L, fourierCoeff_eq_inner]
  have hTk_cont : ContinuousOn Tk (Set.Icc 0 T) := hTk_eq ▸ L.continuous.comp_continuousOn hcont
  have hTk_diff : ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ Tk s ∧ DifferentiableAt ℝ (deriv Tk) s := by
    intro s hs; rw [hTk_eq]
    exact (ContinuousLinearMap.iteratedDeriv_two_comp_of_Ioo L
      (fun ξ hξ ↦ ⟨(hdiff ξ hξ).1, (hdiff ξ hξ).2.1⟩) hs).1
  have hTk_rl : ∀ s ∈ Set.Ioo 0 T,
      MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0 (iteratedDeriv 2 Tk) s := by
    intro s hs; rw [hTk_eq]
    exact ContinuousLinearMap.riemannLiouvilleIntegrable_iteratedDeriv_two_comp L
      (fun ξ hξ ↦ ⟨(hdiff ξ ⟨hξ.1, hξ.2.trans hs.2⟩).1, (hdiff ξ ⟨hξ.1, hξ.2.trans hs.2⟩).2.1⟩)
      (hdiff s hs).2.2
  have hTk_ode : ∀ s ∈ Set.Ioo 0 T, caputoDerivBoussinesq α Tk s = (-μ ^ 2) • Tk s := by
    intro s hs
    have hs_ode := hode s hs
    change caputoDerivBoussinesq α Tk s + ((μ ^ 2 : ℝ) : ℂ) * Tk s = 0 at hs_ode
    rw [Complex.real_smul, Complex.ofReal_neg]
    linear_combination hs_ode
  obtain ⟨b, hb_rep⟩ := exists_eq_mittagLeffler_linear_comb_of_caputoDerivBoussinesq_Ioo
    hα₁ hα₂ hT hTk_cont (fun s hs ↦ (hTk_diff s hs).1) (fun s hs ↦ (hTk_diff s hs).2)
    hTk_rl hTk_ode
  have hEq1 : Tk 0 = ((Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α) : ℝ) : ℂ) * Tk 0 +
      ((T * Real.mittagLeffler α 2 (-μ ^ 2 * T ^ α) : ℝ) : ℂ) * b := by
    have hT_rep := hb_rep T ⟨hT.le, le_rfl⟩
    simp only [Complex.real_smul] at hT_rep
    exact hbc.trans hT_rep
  have hEq2 : (∫ s in (0 : ℝ)..T,
      (((Real.mittagLeffler α 1 (-μ ^ 2 * s ^ α) : ℝ) : ℂ) * Tk 0 +
        ((s * Real.mittagLeffler α 2 (-μ ^ 2 * s ^ α) : ℝ) : ℂ) * b)) =
      fourierCoeff v φ k := by
    rw [← hint]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hT.le] at hs
    have hs_rep := hb_rep s hs
    simp only [Complex.real_smul] at hs_rep
    exact hs_rep.symm
  obtain ⟨ha_eq, hb_eq⟩ := (boussinesqModalSystem_iff hα₁ hα₂ hμ hT (fourierCoeff v φ k)
    (Tk 0) b).mp ⟨hEq1, hEq2⟩
  have ht_rep := hb_rep t ht
  simp only [Complex.real_smul] at ht_rep
  rw [show fourierCoeff v (u t) k = Tk t from rfl, ht_rep, ha_eq, hb_eq, boussinesqModalFunc_def]
  ring

/-- Uniqueness of solutions to the non-local fractional Boussinesq problem: any two solutions
$u_1, u_2$ coincide everywhere on $[0, T]$. -/
theorem eqOn_of_isBoussinesqNonlocalSolution {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H}
    {lam : ℕ → ℝ} {α ν T : ℝ} {φ : H} {u₁ u₂ : ℝ → H}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T)
    (hu₁ : IsBoussinesqNonlocalSolution A α ν T φ u₁)
    (hu₂ : IsBoussinesqNonlocalSolution A α ν T φ u₂) :
    Set.EqOn u₁ u₂ (Set.Icc 0 T) := by
  intro t ht
  apply v.repr.injective; ext k
  rw [← fourierCoeff_def, ← fourierCoeff_def,
    fourierCoeff_eq_boussinesqModalFunc_of_isBoussinesqNonlocalSolution
      hsa heig hα₁ hα₂ hν hT hu₁ ht k,
    fourierCoeff_eq_boussinesqModalFunc_of_isBoussinesqNonlocalSolution
      hsa heig hα₁ hα₂ hν hT hu₂ ht k]

/-- Homogeneous uniqueness: when $\varphi = 0$, every solution $u$ of the non-local fractional
Boussinesq problem vanishes identically on $[0, T]$. -/
theorem eqOn_zero_of_isBoussinesqNonlocalSolution_zero {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H}
    {lam : ℕ → ℝ} {α ν T : ℝ} {u : ℝ → H}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T)
    (hu : IsBoussinesqNonlocalSolution A α ν T 0 u) :
    Set.EqOn u 0 (Set.Icc 0 T) := by
  intro t ht
  apply v.repr.injective; ext k
  rw [Pi.zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, ← fourierCoeff_def,
    fourierCoeff_eq_boussinesqModalFunc_of_isBoussinesqNonlocalSolution
      hsa heig hα₁ hα₂ hν hT hu ht k,
    fourierCoeff_eq_inner, inner_zero_right, boussinesqModalFunc_zero_right]

end Projection

end ModalSystemAndUniqueness

/-! ### Partial-Sum Norm Estimates, Scalar Kernel Derivatives, and $\ell^2$ Regularity -/

section EstimatesAndRegularity

/-! #### Real Scalar Modal Kernel and Its Derivatives -/

private noncomputable def modalA (α T μ : ℝ) : ℝ :=
  Real.mittagLeffler α 2 (-μ ^ 2 * T ^ α) / (T * boussinesqModalDenom α μ T)

private noncomputable def modalB (α T μ : ℝ) : ℝ :=
  (1 - Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α)) / (T ^ 2 * boussinesqModalDenom α μ T)

private noncomputable def modalKernel (α T μ t : ℝ) : ℝ :=
  modalA α T μ * Real.mittagLeffler α 1 (-μ ^ 2 * t ^ α) +
    modalB α T μ * (t * Real.mittagLeffler α 2 (-μ ^ 2 * t ^ α))

private noncomputable def modalKernelD1 (α T μ t : ℝ) : ℝ :=
  modalA α T μ * (-μ ^ 2 * t ^ (α - 1) * Real.mittagLeffler α α (-μ ^ 2 * t ^ α)) +
    modalB α T μ * Real.mittagLeffler α 1 (-μ ^ 2 * t ^ α)

private noncomputable def modalKernelD2 (α T μ t : ℝ) : ℝ :=
  modalA α T μ * (-μ ^ 2 * t ^ (α - 2) * Real.mittagLeffler α (α - 1) (-μ ^ 2 * t ^ α)) +
    modalB α T μ * (-μ ^ 2 * t ^ (α - 1) * Real.mittagLeffler α α (-μ ^ 2 * t ^ α))

private noncomputable def modalKernelD3 (α T μ t : ℝ) : ℝ :=
  modalA α T μ * (-μ ^ 2 * t ^ (α - 3) * Real.mittagLeffler α (α - 2) (-μ ^ 2 * t ^ α)) +
    modalB α T μ * (-μ ^ 2 * t ^ (α - 2) * Real.mittagLeffler α (α - 1) (-μ ^ 2 * t ^ α))

private lemma boussinesqModalFunc_eq_modalKernel (α T μ : ℝ) (φk : ℂ) (t : ℝ) :
    boussinesqModalFunc α T μ φk t = (modalKernel α T μ t : ℂ) * φk := by
  rw [boussinesqModalFunc_def, boussinesqCoeffA_def, boussinesqCoeffB_def,
    modalKernel, modalA, modalB]
  push_cast; ring

private lemma abs_mittagLeffler_one_neg_mul_rpow_le_one {α μ t : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (ht : 0 ≤ t) : |Real.mittagLeffler α 1 (-μ ^ 2 * t ^ α)| ≤ 1 := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  rcases (mul_nonneg (sq_nonneg μ) (Real.rpow_nonneg ht α)).eq_or_lt with h0 | hpos
  · rw [show -μ ^ 2 * t ^ α = -(μ ^ 2 * t ^ α) by ring, ← h0, neg_zero, Real.mittagLeffler_zero,
      Real.Gamma_one, inv_one, abs_one]
  · rw [show -μ ^ 2 * t ^ α = -(μ ^ 2 * t ^ α) by ring]
    exact (abs_mittagLeffler_one_neg_lt_one hα₀ hα₂ hpos).le

private lemma abs_mul_mittagLeffler_two_neg_mul_rpow_le {α μ t : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (hμ : 0 ≤ μ) (ht : 0 ≤ t) : |t * Real.mittagLeffler α 2 (-μ ^ 2 * t ^ α)| ≤ t := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  rw [abs_mul, abs_of_nonneg ht]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · rcases hμ.eq_or_lt with rfl | hμ_pos
    · simp [Real.mittagLeffler_zero]
    · have hpos : 0 < μ ^ 2 * t ^ α :=
        mul_pos (sq_pos_of_pos hμ_pos) (Real.rpow_pos_of_pos ht_pos _)
      rw [show -μ ^ 2 * t ^ α = -(μ ^ 2 * t ^ α) by ring]
      exact mul_le_of_le_one_right ht_pos.le (abs_mittagLeffler_two_neg_lt_one hα₀ hα₂ hpos).le

private lemma exists_modalA_modalB_bounds {α ν T : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (hν : 0 < ν) (hT : 0 < T) :
    ∃ C₀ > 0, ∀ μ ∈ Set.Ioc 0 ν,
      |modalA α T μ| ≤ 1 / (T * C₀) ∧ |modalB α T μ| ≤ 2 / (T ^ 2 * C₀) := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  obtain ⟨C₀, hC₀, hlow⟩ := exists_pos_lt_boussinesqModalDenom hα₁ hα₂ hν hT
  refine ⟨C₀, hC₀, fun μ hμ ↦ ?_⟩
  have hD_gt : C₀ < boussinesqModalDenom α μ T := hlow μ hμ
  have hD_pos : 0 < boussinesqModalDenom α μ T := lt_trans hC₀ hD_gt
  have hpos_arg : 0 < μ ^ 2 * T ^ α := mul_pos (sq_pos_of_pos hμ.1) (Real.rpow_pos_of_pos hT α)
  have hml2 : |Real.mittagLeffler α 2 (-μ ^ 2 * T ^ α)| ≤ 1 := by
    rw [show -μ ^ 2 * T ^ α = -(μ ^ 2 * T ^ α) by ring]
    exact (abs_mittagLeffler_two_neg_lt_one hα₀ hα₂ hpos_arg).le
  have hml1 : |1 - Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α)| ≤ 2 := by
    have h1 : |Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α)| < 1 := by
      rw [show -μ ^ 2 * T ^ α = -(μ ^ 2 * T ^ α) by ring]
      exact abs_mittagLeffler_one_neg_lt_one hα₀ hα₂ hpos_arg
    rw [abs_lt] at h1; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · rw [modalA, abs_div, abs_of_pos (mul_pos hT hD_pos)]
    exact (div_le_div_of_nonneg_right hml2 (mul_pos hT hD_pos).le).trans
      (one_div_le_one_div_of_le (mul_pos hT hC₀) (mul_le_mul_of_nonneg_left hD_gt.le hT.le))
  · rw [modalB, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hT) hD_pos)]
    exact (div_le_div_of_nonneg_right hml1 (mul_pos (sq_pos_of_pos hT) hD_pos).le).trans
      (div_le_div_of_nonneg_left zero_le_two (mul_pos (sq_pos_of_pos hT) hC₀)
        (mul_le_mul_of_nonneg_left hD_gt.le (sq_nonneg T)))

private lemma modalKernel_sq_le_of_bounds {α T μ t C₀ : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (hT : 0 < T) (hC₀ : 0 < C₀) (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (hA_bd : |modalA α T μ| ≤ 1 / (T * C₀)) (hB_bd : |modalB α T μ| ≤ 2 / (T ^ 2 * C₀)) :
    (modalKernel α T μ t) ^ 2 ≤
      (2 * Real.sqrt 2 / C₀) ^ 2 / T ^ 2 + (2 * Real.sqrt 2 / C₀) ^ 2 / T ^ 4 * t ^ 2 := by
  have hI1 : |modalA α T μ * Real.mittagLeffler α 1 (-μ ^ 2 * t ^ α)| ≤ 2 / (T * C₀) := by
    rw [abs_mul]
    exact (mul_le_mul hA_bd (abs_mittagLeffler_one_neg_mul_rpow_le_one hα₁ hα₂ ht)
      (abs_nonneg _) (by positivity)).trans
      (by rw [mul_one]; exact div_le_div_of_nonneg_right one_le_two (mul_pos hT hC₀).le)
  have hI2 : |modalB α T μ * (t * Real.mittagLeffler α 2 (-μ ^ 2 * t ^ α))| ≤
      2 * t / (T ^ 2 * C₀) := by
    rw [abs_mul]
    exact (mul_le_mul hB_bd (abs_mul_mittagLeffler_two_neg_mul_rpow_le hα₁ hα₂ hμ ht)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum_abs : |modalKernel α T μ t| ≤ 2 / (T * C₀) + 2 * t / (T ^ 2 * C₀) :=
    (abs_add_le _ _).trans (add_le_add hI1 hI2)
  have hsq_le : (modalKernel α T μ t) ^ 2 ≤
      2 * (2 / (T * C₀)) ^ 2 + 2 * (2 * t / (T ^ 2 * C₀)) ^ 2 := by
    have h1 : (modalKernel α T μ t) ^ 2 ≤ (2 / (T * C₀) + 2 * t / (T ^ 2 * C₀)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
    nlinarith [sq_nonneg (2 / (T * C₀) - 2 * t / (T ^ 2 * C₀))]
  refine hsq_le.trans_eq ?_
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [hC₀.ne', hT.ne']
  rw [hsq2]

/-! #### Section 4 Partial-Sum Norm Estimates -/

section PartialSumEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma sum_smul_basis_mem_domain {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (heig : IsEigenbasisOf A v lam) (c : ℕ → ℂ) (j : ℕ) :
    (∑ k ∈ Finset.range j, c k • v k) ∈ A.domain :=
  A.domain.sum_mem fun k _ ↦ A.domain.smul_mem (c k) ((isEigenbasisOf_iff.mp heig) k).2.choose

private lemma applyOp_sum_smul_basis {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    (heig : IsEigenbasisOf A v lam) (c : ℕ → ℂ) (j : ℕ) :
    applyOp A (∑ k ∈ Finset.range j, c k • v k) =
      ∑ k ∈ Finset.range j, ((lam k : ℂ) * c k) • v k := by
  induction j with
  | zero => rw [Finset.sum_range_zero, Finset.sum_range_zero, applyOp_zero]
  | succ j ih =>
    obtain ⟨-, hk_dom, hAv⟩ := (isEigenbasisOf_iff.mp heig) j
    rw [Finset.sum_range_succ, applyOp_add (sum_smul_basis_mem_domain heig c j)
        (A.domain.smul_mem (c j) hk_dom), ih, applyOp_smul (c j) hk_dom,
      applyOp_of_mem hk_dom, hAv, smul_smul, mul_comm, Finset.sum_range_succ]

private lemma norm_sum_smul_basis_sq (v : HilbertBasis ℕ ℂ H) (c : ℕ → ℂ) (j : ℕ) :
    ‖∑ k ∈ Finset.range j, c k • v k‖ ^ 2 = ∑ k ∈ Finset.range j, ‖c k‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, v.orthonormal.inner_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ((starRingEnd ℂ) (c k) * c k).re = ‖c k‖ ^ 2
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Partial-sum norm-square estimate in $H$ for $A S_j(t)$ ($1 < \alpha < 2$, $\nu > 0$, $T > 0$):
there exists $C > 0$ such that for all $\varphi \in H$, $j \in \mathbb{N}$, and $t \ge 0$,
$\|A S_j(t)\|^2 \le C^2 T^{-2} \sum_{k < j} \lambda_k^2 |\varphi_k|^2 +
C^2 T^{-4} t^2 \sum_{k < j} \lambda_k^2 |\varphi_k|^2$. -/
theorem norm_applyOp_boussinesqPartialSum_sq_le {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H}
    {lam : ℕ → ℝ} {α ν T : ℝ} (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) :
    ∃ C > 0, ∀ (φ : H) (j : ℕ) {t : ℝ}, 0 ≤ t →
      ‖applyOp A (boussinesqPartialSum v lam α ν T φ j t)‖ ^ 2 ≤
        C ^ 2 / T ^ 2 * (∑ k ∈ Finset.range j, (lam k) ^ 2 * ‖fourierCoeff v φ k‖ ^ 2) +
          C ^ 2 / T ^ 4 * t ^ 2 *
            (∑ k ∈ Finset.range j, (lam k) ^ 2 * ‖fourierCoeff v φ k‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hAB⟩ := exists_modalA_modalB_bounds hα₁ hα₂ hν hT
  refine ⟨2 * Real.sqrt 2 / C₀, by positivity, fun φ j {t} ht ↦ ?_⟩
  let c : ℕ → ℂ := fun k ↦
    boussinesqModalFunc α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k) t
  rw [boussinesqPartialSum_def]
  change ‖applyOp A (∑ k ∈ Finset.range j, c k • v k)‖ ^ 2 ≤ _
  rw [applyOp_sum_smul_basis heig c j, norm_sum_smul_basis_sq, ← add_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hμ := boussinesqModalFreq_mem_Ioc hν ((isEigenbasisOf_iff.mp heig) k).1
  have hker_sq := modalKernel_sq_le_of_bounds hα₁ hα₂ hT hC₀ hμ.1.le ht (hAB _ hμ).1 (hAB _ hμ).2
  dsimp only [c]
  rw [boussinesqModalFunc_eq_modalKernel, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  exact (by ring : (lam k) ^ 2 * ((modalKernel α T (boussinesqModalFreq ν (lam k)) t) ^ 2 *
      ‖fourierCoeff v φ k‖ ^ 2) =
    (modalKernel α T (boussinesqModalFreq ν (lam k)) t) ^ 2 *
      ((lam k) ^ 2 * ‖fourierCoeff v φ k‖ ^ 2)).trans_le
    (mul_le_mul_of_nonneg_right hker_sq (by positivity))

/-- Partial-sum norm-square estimate in $H$ for $(I + A)^{-1} A S_j(t)$ ($1 < \alpha < 2$,
$\nu > 0$, $T > 0$): there exists $C > 0$ such that for all $\varphi \in H$, $j \in \mathbb{N}$,
and $t \ge 0$, $\|(I + A)^{-1} A S_j(t)\|^2 \le C^2 T^{-2} \sum_{k < j} |\varphi_k|^2 +
C^2 T^{-4} t^2 \sum_{k < j} |\varphi_k|^2$. -/
theorem norm_invOneAddOp_applyOp_boussinesqPartialSum_sq_le [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} {α ν T : ℝ}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) :
    ∃ C > 0, ∀ (φ : H) (j : ℕ) {t : ℝ}, 0 ≤ t →
      ‖invOneAddOp A (applyOp A (boussinesqPartialSum v lam α ν T φ j t))‖ ^ 2 ≤
        C ^ 2 / T ^ 2 * (∑ k ∈ Finset.range j, ‖fourierCoeff v φ k‖ ^ 2) +
          C ^ 2 / T ^ 4 * t ^ 2 * (∑ k ∈ Finset.range j, ‖fourierCoeff v φ k‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hAB⟩ := exists_modalA_modalB_bounds hα₁ hα₂ hν hT
  refine ⟨2 * Real.sqrt 2 / C₀, by positivity, fun φ j {t} ht ↦ ?_⟩
  let c : ℕ → ℂ := fun k ↦
    boussinesqModalFunc α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k) t
  have hmap : invOneAddOp A (applyOp A (boussinesqPartialSum v lam α ν T φ j t)) =
      ∑ k ∈ Finset.range j, (((lam k / (1 + lam k) : ℝ) : ℂ) * c k) • v k := by
    rw [boussinesqPartialSum_def]
    change invOneAddOp A (applyOp A (∑ k ∈ Finset.range j, c k • v k)) = _
    rw [applyOp_sum_smul_basis heig c j, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, invOneAddOp_apply_basis hsa heig k, smul_smul]; congr 1; push_cast; ring
  rw [hmap, norm_sum_smul_basis_sq, ← add_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlam : 0 < lam k := ((isEigenbasisOf_iff.mp heig) k).1
  have hfrac_le : (lam k / (1 + lam k)) ^ 2 ≤ 1 := by
    have hle1 : lam k / (1 + lam k) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hnn : 0 ≤ lam k / (1 + lam k) := div_nonneg hlam.le (by linarith)
    nlinarith
  have hμ := boussinesqModalFreq_mem_Ioc hν hlam
  have hker_sq := modalKernel_sq_le_of_bounds hα₁ hα₂ hT hC₀ hμ.1.le ht (hAB _ hμ).1 (hAB _ hμ).2
  dsimp only [c]
  rw [boussinesqModalFunc_eq_modalKernel, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  exact (mul_le_mul_of_nonneg_right hfrac_le (by positivity)).trans
    (by rw [one_mul]; exact mul_le_mul_of_nonneg_right hker_sq (sq_nonneg _))

end PartialSumEstimates

/-! #### Scalar Derivatives and Uniform Bounds via Compactness -/

private lemma hasDerivAt_mul_rpow_mittagLeffler {α t : ℝ} (hα : 0 < α) (β w : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ w * s ^ (β - 1) * Real.mittagLeffler α β (w * s ^ α))
      (w * t ^ (β - 2) * Real.mittagLeffler α (β - 1) (w * t ^ α)) t := by
  have hd := (Real.hasDerivAt_rpow_mul_prabhakar hα β 1 w ht).const_mul w
  have hfun : (fun s : ℝ ↦ w * (s ^ (β - 1) * Real.prabhakar α β 1 (w * s ^ α))) =
      fun s : ℝ ↦ w * s ^ (β - 1) * Real.mittagLeffler α β (w * s ^ α) := by
    ext s; rw [Real.prabhakar_one_gamma, mul_assoc]
  rw [hfun] at hd
  exact hd.congr_deriv (by rw [Real.prabhakar_one_gamma, mul_assoc])

private lemma hasDerivAt_modalKernel {α T μ t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (modalKernel α T μ) (modalKernelD1 α T μ t) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.mittagLeffler α 1 (-μ ^ 2 * s ^ α))
      (-μ ^ 2 * t ^ (α - 1) * Real.mittagLeffler α α (-μ ^ 2 * t ^ α)) t := by
    simpa only [Real.mittagLefflerOne_def] using
      Real.hasDerivAt_mittagLefflerOne_mul_rpow hα (-μ ^ 2) ht
  have hd2 : HasDerivAt (fun s : ℝ ↦ s * Real.mittagLeffler α 2 (-μ ^ 2 * s ^ α))
      (Real.mittagLeffler α 1 (-μ ^ 2 * t ^ α)) t := by
    have h0 := Real.hasDerivAt_rpow_mul_prabhakar hα 2 1 (-μ ^ 2) ht
    have hfun : (fun s : ℝ ↦ s ^ ((2 : ℝ) - 1) * Real.prabhakar α 2 1 (-μ ^ 2 * s ^ α)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ s * Real.mittagLeffler α 2 (-μ ^ 2 * s ^ α) := by
      filter_upwards [Ioi_mem_nhds ht] with s _
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, Real.prabhakar_one_gamma]
    refine (h0.congr_of_eventuallyEq hfun.symm).congr_deriv ?_
    rw [show (2 : ℝ) - 2 = 0 by ring, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_zero, one_mul,
      Real.prabhakar_one_gamma]
  exact (hd1.const_mul (modalA α T μ)).add (hd2.const_mul (modalB α T μ))

private lemma hasDerivAt_modalKernelD1 {α T μ t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (modalKernelD1 α T μ) (modalKernelD2 α T μ t) t := by
  have hd1 := hasDerivAt_mul_rpow_mittagLeffler hα α (-μ ^ 2) ht
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.mittagLeffler α 1 (-μ ^ 2 * s ^ α))
      (-μ ^ 2 * t ^ (α - 1) * Real.mittagLeffler α α (-μ ^ 2 * t ^ α)) t := by
    simpa only [Real.mittagLefflerOne_def] using
      Real.hasDerivAt_mittagLefflerOne_mul_rpow hα (-μ ^ 2) ht
  exact (hd1.const_mul (modalA α T μ)).add (hd2.const_mul (modalB α T μ))

private lemma hasDerivAt_modalKernelD2 {α T μ t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (modalKernelD2 α T μ) (modalKernelD3 α T μ t) t := by
  have hd1 : HasDerivAt
      (fun s : ℝ ↦ -μ ^ 2 * s ^ (α - 2) * Real.mittagLeffler α (α - 1) (-μ ^ 2 * s ^ α))
      (-μ ^ 2 * t ^ (α - 3) * Real.mittagLeffler α (α - 2) (-μ ^ 2 * t ^ α)) t := by
    simpa only [show α - 1 - 1 = α - 2 by ring, show α - 1 - 2 = α - 3 by ring] using
      hasDerivAt_mul_rpow_mittagLeffler hα (α - 1) (-μ ^ 2) ht
  have hd2 := hasDerivAt_mul_rpow_mittagLeffler hα α (-μ ^ 2) ht
  exact (hd1.const_mul (modalA α T μ)).add (hd2.const_mul (modalB α T μ))

private lemma hasDerivAt_ofReal_mul_const {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t)
    (z : ℂ) : HasDerivAt (fun s : ℝ ↦ (f s : ℂ) * z) ((f' : ℂ) * z) t :=
  ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf).congr_deriv rfl).mul_const z

private lemma continuousOn_modalA_modalB {α ν T : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (hT : 0 < T) :
    ContinuousOn (modalA α T) (Set.Icc 0 ν) ∧ ContinuousOn (modalB α T) (Set.Icc 0 ν) := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  have hml (β : ℝ) : Continuous fun μ : ℝ ↦ Real.mittagLeffler α β (-μ ^ 2 * T ^ α) :=
    (Real.contDiff_mittagLeffler hα₀ β).continuous.comp
      ((continuous_id.pow 2).neg.mul continuous_const)
  have hden_cont : Continuous (fun μ : ℝ ↦ boussinesqModalDenom α μ T) :=
    ((hml 2).pow 2).add ((hml 3).mul (continuous_const.sub (hml 1)))
  have hden_nz : ∀ μ ∈ Set.Icc 0 ν, boussinesqModalDenom α μ T ≠ 0 :=
    fun μ hμ ↦ (boussinesqModalDenom_pos hα₁ hα₂ hμ.1 hT.le).ne'
  exact ⟨(hml 2).continuousOn.div (continuousOn_const.mul hden_cont.continuousOn)
      fun μ hμ ↦ mul_ne_zero hT.ne' (hden_nz μ hμ),
    (continuousOn_const.sub (hml 1).continuousOn).div
      (continuousOn_const.mul hden_cont.continuousOn)
      fun μ hμ ↦ mul_ne_zero (pow_ne_zero 2 hT.ne') (hden_nz μ hμ)⟩

private lemma continuousOn_modalKernel_all {α ν T : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (hT : 0 < T) (t : ℝ) :
    ContinuousOn (fun μ ↦ modalKernel α T μ t) (Set.Icc 0 ν) ∧
      ContinuousOn (fun μ ↦ modalKernelD1 α T μ t) (Set.Icc 0 ν) ∧
      ContinuousOn (fun μ ↦ modalKernelD2 α T μ t) (Set.Icc 0 ν) := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  obtain ⟨hA_c, hB_c⟩ := continuousOn_modalA_modalB (ν := ν) hα₁ hα₂ hT
  have hml (β : ℝ) : ContinuousOn (fun μ : ℝ ↦ Real.mittagLeffler α β (-μ ^ 2 * t ^ α))
      (Set.Icc 0 ν) :=
    ((Real.contDiff_mittagLeffler hα₀ β).continuous.comp
      ((continuous_id.pow 2).neg.mul continuous_const)).continuousOn
  exact ⟨(hA_c.mul (hml 1)).add (hB_c.mul (continuousOn_const.mul (hml 2))),
    (hA_c.mul ((((continuousOn_id.pow 2).neg).mul continuousOn_const).mul (hml α))).add
      (hB_c.mul (hml 1)),
    (hA_c.mul ((((continuousOn_id.pow 2).neg).mul continuousOn_const).mul (hml (α - 1)))).add
      (hB_c.mul ((((continuousOn_id.pow 2).neg).mul continuousOn_const).mul (hml α)))⟩

private lemma exists_compact_subinterval_deriv_bounds {α ν T a b : ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hT : 0 < T) (ha : 0 < a) :
    ∃ M ≥ 0, ∀ μ ∈ Set.Ioc 0 ν, ∀ ξ ∈ Set.Icc a b,
      |modalKernelD2 α T μ ξ| ≤ M ∧ |modalKernelD3 α T μ ξ| ≤ M := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  have hS_comp : IsCompact (Set.Icc 0 ν ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨hA_c, hB_c⟩ := continuousOn_modalA_modalB (ν := ν) hα₁ hα₂ hT
  have hAp : ContinuousOn (fun p : ℝ × ℝ ↦ modalA α T p.1) (Set.Icc 0 ν ×ˢ Set.Icc a b) :=
    hA_c.comp continuousOn_fst fun _ hp ↦ hp.1
  have hBp : ContinuousOn (fun p : ℝ × ℝ ↦ modalB α T p.1) (Set.Icc 0 ν ×ˢ Set.Icc a b) :=
    hB_c.comp continuousOn_fst fun _ hp ↦ hp.1
  have hrpow (q : ℝ) : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ q) (Set.Icc 0 ν ×ˢ Set.Icc a b) :=
    ContinuousOn.rpow_const continuousOn_snd fun _ hp ↦ Or.inl (lt_of_lt_of_le ha hp.2.1).ne'
  have hterm (q β : ℝ) : ContinuousOn
      (fun p : ℝ × ℝ ↦ -p.1 ^ 2 * p.2 ^ q * Real.mittagLeffler α β (-p.1 ^ 2 * p.2 ^ α))
      (Set.Icc 0 ν ×ˢ Set.Icc a b) :=
    (((continuousOn_fst.pow 2).neg).mul (hrpow q)).mul
      ((Real.contDiff_mittagLeffler hα₀ β).continuous.comp_continuousOn
        (((continuousOn_fst.pow 2).neg).mul (hrpow α)))
  obtain ⟨M2, hM2⟩ := hS_comp.exists_bound_of_continuousOn
    ((hAp.mul (hterm (α - 2) (α - 1))).add (hBp.mul (hterm (α - 1) α)))
  obtain ⟨M3, hM3⟩ := hS_comp.exists_bound_of_continuousOn
    ((hAp.mul (hterm (α - 3) (α - 2))).add (hBp.mul (hterm (α - 2) (α - 1))))
  refine ⟨max 0 (max M2 M3), le_max_left 0 _, fun μ hμ ξ hξ ↦ ?_⟩
  have hp : (μ, ξ) ∈ Set.Icc 0 ν ×ˢ Set.Icc a b := ⟨Ioc_subset_Icc_self hμ, hξ⟩
  have h2 : |modalKernelD2 α T μ ξ| ≤ M2 := by rw [← Real.norm_eq_abs]; exact hM2 (μ, ξ) hp
  have h3 : |modalKernelD3 α T μ ξ| ≤ M3 := by rw [← Real.norm_eq_abs]; exact hM3 (μ, ξ) hp
  exact ⟨h2.trans ((le_max_left M2 M3).trans (le_max_right 0 _)),
    h3.trans ((le_max_right M2 M3).trans (le_max_right 0 _))⟩

private lemma exists_global_Ioo_modalKernelD2_bound {α ν T : ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hT : 0 < T) :
    ∃ K₂ ≥ 0, ∀ μ ∈ Set.Ioc 0 ν, ∀ ξ ∈ Set.Ioo 0 T,
      |modalKernelD2 α T μ ξ| ≤ K₂ * (ξ ^ (α - 2) + ξ ^ (α - 1)) := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  have hS_comp : IsCompact (Set.Icc 0 ν ×ˢ Set.Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨hA_c, hB_c⟩ := continuousOn_modalA_modalB (ν := ν) hα₁ hα₂ hT
  have hml (β : ℝ) : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.mittagLeffler α β (-p.1 ^ 2 * p.2 ^ α))
      (Set.Icc 0 ν ×ˢ Set.Icc 0 T) :=
    (Real.contDiff_mittagLeffler hα₀ β).continuous.comp_continuousOn
      (((continuousOn_fst.pow 2).neg).mul ((Real.continuous_rpow_const hα₀.le).continuousOn.comp
        continuousOn_snd fun _ _ ↦ Set.mem_univ _))
  obtain ⟨C1, hC1⟩ := hS_comp.exists_bound_of_continuousOn
    ((hA_c.comp continuousOn_fst fun _ (hp : _ ∈ Set.Icc 0 ν ×ˢ Set.Icc 0 T) ↦ hp.1).mul
      (((continuousOn_fst.pow 2).neg).mul (hml (α - 1))))
  obtain ⟨C2, hC2⟩ := hS_comp.exists_bound_of_continuousOn
    ((hB_c.comp continuousOn_fst fun _ (hp : _ ∈ Set.Icc 0 ν ×ˢ Set.Icc 0 T) ↦ hp.1).mul
      (((continuousOn_fst.pow 2).neg).mul (hml α)))
  let K₂ : ℝ := max 0 (max C1 C2)
  refine ⟨K₂, le_max_left 0 _, fun μ hμ ξ hξ ↦ ?_⟩
  have hp : (μ, ξ) ∈ Set.Icc 0 ν ×ˢ Set.Icc 0 T := ⟨Ioc_subset_Icc_self hμ, Ioo_subset_Icc_self hξ⟩
  have hr2 : 0 < ξ ^ (α - 2) := Real.rpow_pos_of_pos hξ.1 _
  have hr1 : 0 < ξ ^ (α - 1) := Real.rpow_pos_of_pos hξ.1 _
  have h1c : |modalA α T μ * (-μ ^ 2 * Real.mittagLeffler α (α - 1) (-μ ^ 2 * ξ ^ α))| ≤ C1 := by
    rw [← Real.norm_eq_abs]; exact hC1 (μ, ξ) hp
  have h2c : |modalB α T μ * (-μ ^ 2 * Real.mittagLeffler α α (-μ ^ 2 * ξ ^ α))| ≤ C2 := by
    rw [← Real.norm_eq_abs]; exact hC2 (μ, ξ) hp
  have h1 : |modalA α T μ * (-μ ^ 2 * Real.mittagLeffler α (α - 1) (-μ ^ 2 * ξ ^ α))| ≤ K₂ :=
    h1c.trans ((le_max_left C1 C2).trans (le_max_right 0 _))
  have h2 : |modalB α T μ * (-μ ^ 2 * Real.mittagLeffler α α (-μ ^ 2 * ξ ^ α))| ≤ K₂ :=
    h2c.trans ((le_max_right C1 C2).trans (le_max_right 0 _))
  have heq : modalKernelD2 α T μ ξ =
      (modalA α T μ * (-μ ^ 2 * Real.mittagLeffler α (α - 1) (-μ ^ 2 * ξ ^ α))) * ξ ^ (α - 2) +
        (modalB α T μ * (-μ ^ 2 * Real.mittagLeffler α α (-μ ^ 2 * ξ ^ α))) * ξ ^ (α - 1) := by
    rw [modalKernelD2]; ring
  rw [heq]
  calc |(modalA α T μ * (-μ ^ 2 * Real.mittagLeffler α (α - 1) (-μ ^ 2 * ξ ^ α))) * ξ ^ (α - 2) +
          (modalB α T μ * (-μ ^ 2 * Real.mittagLeffler α α (-μ ^ 2 * ξ ^ α))) * ξ ^ (α - 1)|
      ≤ K₂ * ξ ^ (α - 2) + K₂ * ξ ^ (α - 1) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hr2]; exact mul_le_mul_of_nonneg_right h1 hr2.le
        · rw [abs_mul, abs_of_pos hr1]; exact mul_le_mul_of_nonneg_right h2 hr1.le
    _ = K₂ * (ξ ^ (α - 2) + ξ ^ (α - 1)) := by ring

private lemma lp_norm_sq_eq_tsum (x : ℓ²(ℕ, ℂ)) : ‖x‖ ^ 2 = ∑' k : ℕ, ‖x k‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private lemma lp_hasSum_norm_sq (x : ℓ²(ℕ, ℂ)) : HasSum (fun k : ℕ ↦ ‖x k‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private lemma lp_norm_le_of_coord_le {x d : ℓ²(ℕ, ℂ)} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ k : ℕ, ‖x k‖ ≤ K * ‖d k‖) : ‖x‖ ≤ K * ‖d‖ := by
  refine (sq_le_sq₀ (norm_nonneg x) (mul_nonneg hK (norm_nonneg d))).mp ?_
  rw [mul_pow]
  refine hasSum_le (fun k ↦ ?_) (lp_hasSum_norm_sq x) ((lp_hasSum_norm_sq d).mul_left (K ^ 2))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (x k)) (h k) 2

private lemma memℓp_of_coord_le (d : ℓ²(ℕ, ℂ)) {f : ℕ → ℂ} {K : ℝ}
    (h : ∀ k : ℕ, ‖f k‖ ≤ K * ‖d k‖) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((lp_hasSum_norm_sq d).summable.mul_left (K ^ 2))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (f k)) (h k) 2

private lemma continuousOn_lp_of_coord_bound {s : Set ℝ} {F : ℝ → ℓ²(ℕ, ℂ)} (d : ℓ²(ℕ, ℂ))
    {K : ℝ} (hcont : ∀ k : ℕ, ContinuousOn (fun t ↦ F t k) s)
    (hbd : ∀ t ∈ s, ∀ k : ℕ, ‖F t k‖ ≤ K * ‖d k‖) : ContinuousOn F s := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsum_d : Summable fun k : ℕ ↦ (2 * K) ^ 2 * ‖d k‖ ^ 2 :=
    (lp_hasSum_norm_sq d).summable.mul_left ((2 * K) ^ 2)
  have hlim_sq : Tendsto (fun t ↦ ‖F t - F t₀‖ ^ 2) (𝓝[s] t₀) (𝓝 0) := by
    have htsum := tendsto_tsum_of_dominated_convergence (G := ℝ) (𝓕 := 𝓝[s] t₀)
      (f := fun t k ↦ ‖F t k - F t₀ k‖ ^ 2) (g := fun _ ↦ 0) hsum_d
      (fun k ↦ by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hcont k t₀ ht₀)).pow 2)
      (by
        filter_upwards [self_mem_nhdsWithin] with t ht k
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hsub : ‖F t k - F t₀ k‖ ≤ 2 * K * ‖d k‖ :=
          (norm_sub_le _ _).trans ((add_le_add (hbd t ht k) (hbd t₀ ht₀ k)).trans_eq (by ring))
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hsub 2)
    rw [tsum_zero] at htsum
    refine htsum.congr fun t ↦ ?_
    rw [lp_norm_sq_eq_tsum]; rfl
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq

private lemma hasDerivAt_lp_of_coord_second_deriv_bound {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b)
    (d : ℓ²(ℕ, ℂ)) {F : ℝ → ℓ²(ℕ, ℂ)} {F' : ℓ²(ℕ, ℂ)} {c c' c'' : ℕ → ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hF_eq : ∀ t ∈ Set.Icc a b, ∀ k : ℕ, F t k = c k t) (hF'_eq : ∀ k : ℕ, F' k = c' k t₀)
    (hd1 : ∀ k : ℕ, ∀ t ∈ Set.Icc a b, HasDerivAt (c k) (c' k t) t)
    (hd2 : ∀ k : ℕ, ∀ t ∈ Set.Icc a b, HasDerivAt (c' k) (c'' k t) t)
    (hbd2 : ∀ k : ℕ, ∀ t ∈ Set.Icc a b, ‖c'' k t‖ ≤ M * ‖d k‖) : HasDerivAt F F' t₀ := by
  have ht₀_mem : t₀ ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  have hrem_le : ∀ t ∈ Set.Icc a b, ‖F t - F t₀ - (t - t₀) • F'‖ ≤ M * ‖d‖ * ‖t - t₀‖ ^ 2 := by
    intro t ht
    have hseg_sub : Set.uIcc t₀ t ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht₀_mem ht
    have hcoord : ∀ k : ℕ, ‖(F t - F t₀ - (t - t₀) • F') k‖ ≤ (M * ‖t - t₀‖ ^ 2) * ‖d k‖ := by
      intro k
      have hval : (F t - F t₀ - (t - t₀) • F') k = c k t - c k t₀ - (t - t₀) • c' k t₀ := by
        simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
          hF_eq t ht k, hF_eq t₀ ht₀_mem k, hF'_eq k]
      rw [hval]
      have hc'_diff : ∀ ξ ∈ Set.uIcc t₀ t, ‖c' k ξ - c' k t₀‖ ≤ (M * ‖d k‖) * ‖t - t₀‖ := by
        intro ξ hξ
        have hmvt1 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs ↦ (hd2 k s hs).hasDerivWithinAt) (fun s hs ↦ hbd2 k s hs)
          ht₀_mem (hseg_sub hξ)
        have hξ_dist : ‖ξ - t₀‖ ≤ ‖t - t₀‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          rcases le_total t₀ t with hle | hle
          · rw [Set.uIcc_of_le hle] at hξ
            rw [abs_of_nonneg (sub_nonneg.mpr hξ.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hξ.2]
          · rw [Set.uIcc_comm, Set.uIcc_of_le hle] at hξ
            rw [abs_of_nonpos (sub_nonpos.mpr hξ.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hξ.1]
        exact hmvt1.trans (mul_le_mul_of_nonneg_left hξ_dist (mul_nonneg hM (norm_nonneg _)))
      exact ((convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le'
        (fun ξ hξ ↦ (hd1 k ξ (hseg_sub hξ)).hasDerivWithinAt) hc'_diff
        Set.left_mem_uIcc Set.right_mem_uIcc).trans_eq (by ring)
    exact (lp_norm_le_of_coord_le (x := F t - F t₀ - (t - t₀) • F') (d := d)
      (K := M * ‖t - t₀‖ ^ 2) (by positivity) hcoord).trans_eq (by ring)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let δ : ℝ := min (min (t₀ - a) (b - t₀)) (ε / (M * ‖d‖ + 1))
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have ht_ab : t ∈ Set.Icc a b := by
    have h1 : |t - t₀| < t₀ - a := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : |t - t₀| < b - t₀ := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩
  have ht_ε : M * ‖d‖ * ‖t - t₀‖ ≤ ε := by
    have hlt : ‖t - t₀‖ ≤ ε / (M * ‖d‖ + 1) := by
      rw [Real.norm_eq_abs]; exact ht.le.trans (min_le_right _ _)
    calc M * ‖d‖ * ‖t - t₀‖
        ≤ M * ‖d‖ * (ε / (M * ‖d‖ + 1)) :=
          mul_le_mul_of_nonneg_left hlt (mul_nonneg hM (norm_nonneg d))
      _ = ε * (M * ‖d‖ / (M * ‖d‖ + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  have hrem := hrem_le t ht_ab
  rw [sq, ← mul_assoc] at hrem
  exact hrem.trans (mul_le_mul_of_nonneg_right ht_ε (norm_nonneg _))

private lemma memℓp_modal_coord {lam : ℕ → ℝ} (d : ℓ²(ℕ, ℂ)) {ν : ℝ}
    (hlam : ∀ k : ℕ, 0 < lam k) (hν : 0 < ν) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 ν)) :
    Memℓp (fun k : ℕ ↦ (f (boussinesqModalFreq ν (lam k)) : ℂ) * d k) 2 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine memℓp_of_coord_le d (K := K) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right
    (hK _ (Ioc_subset_Icc_self (boussinesqModalFreq_mem_Ioc hν (hlam k)))) (norm_nonneg _)

private noncomputable def modalLp (lam : ℕ → ℝ) (α ν T : ℝ) (d : ℓ²(ℕ, ℂ))
    (hlam : ∀ k : ℕ, 0 < lam k) (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T)
    (t : ℝ) : ℓ²(ℕ, ℂ) :=
  ⟨fun k : ℕ ↦ (modalKernel α T (boussinesqModalFreq ν (lam k)) t : ℂ) * d k,
    memℓp_modal_coord d hlam hν (fun μ ↦ modalKernel α T μ t)
      (continuousOn_modalKernel_all (ν := ν) hα₁ hα₂ hT t).1⟩

private noncomputable def modalLpD1 (lam : ℕ → ℝ) (α ν T : ℝ) (d : ℓ²(ℕ, ℂ))
    (hlam : ∀ k : ℕ, 0 < lam k) (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T)
    (t : ℝ) : ℓ²(ℕ, ℂ) :=
  ⟨fun k : ℕ ↦ (modalKernelD1 α T (boussinesqModalFreq ν (lam k)) t : ℂ) * d k,
    memℓp_modal_coord d hlam hν (fun μ ↦ modalKernelD1 α T μ t)
      (continuousOn_modalKernel_all (ν := ν) hα₁ hα₂ hT t).2.1⟩

private noncomputable def modalLpD2 (lam : ℕ → ℝ) (α ν T : ℝ) (d : ℓ²(ℕ, ℂ))
    (hlam : ∀ k : ℕ, 0 < lam k) (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T)
    (t : ℝ) : ℓ²(ℕ, ℂ) :=
  ⟨fun k : ℕ ↦ (modalKernelD2 α T (boussinesqModalFreq ν (lam k)) t : ℂ) * d k,
    memℓp_modal_coord d hlam hν (fun μ ↦ modalKernelD2 α T μ t)
      (continuousOn_modalKernel_all (ν := ν) hα₁ hα₂ hT t).2.2⟩

private lemma continuousOn_modalLp {lam : ℕ → ℝ} {α ν T : ℝ} (d : ℓ²(ℕ, ℂ))
    (hlam : ∀ k : ℕ, 0 < lam k) (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) :
    ContinuousOn (modalLp lam α ν T d hlam hα₁ hα₂ hν hT) (Set.Icc 0 T) := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  obtain ⟨hA_c, hB_c⟩ := continuousOn_modalA_modalB (ν := ν) hα₁ hα₂ hT
  have hml (β : ℝ) : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.mittagLeffler α β (-p.1 ^ 2 * p.2 ^ α))
      (Set.Icc 0 ν ×ˢ Set.Icc 0 T) :=
    (Real.contDiff_mittagLeffler hα₀ β).continuous.comp_continuousOn
      (((continuousOn_fst.pow 2).neg).mul ((Real.continuous_rpow_const hα₀.le).continuousOn.comp
        continuousOn_snd fun _ _ ↦ Set.mem_univ _))
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (((hA_c.comp continuousOn_fst fun _ (hp : _ ∈ Set.Icc 0 ν ×ˢ Set.Icc 0 T) ↦ hp.1).mul
      (hml 1)).add
      ((hB_c.comp continuousOn_fst fun _ (hp : _ ∈ Set.Icc 0 ν ×ˢ Set.Icc 0 T) ↦ hp.1).mul
        (continuousOn_snd.mul (hml 2))))
  refine continuousOn_lp_of_coord_bound d (K := K) (fun k ↦ ?_) fun t ht k ↦ ?_
  · have hcont_ker : ContinuousOn (modalKernel α T (boussinesqModalFreq ν (lam k))) (Set.Icc 0 T) :=
      (continuousOn_const.mul ((Real.contDiff_mittagLeffler hα₀ 1).continuous.comp_continuousOn
        (continuousOn_const.mul (Real.continuous_rpow_const hα₀.le).continuousOn))).add
        (continuousOn_const.mul (continuousOn_id.mul
          ((Real.contDiff_mittagLeffler hα₀ 2).continuous.comp_continuousOn
            (continuousOn_const.mul (Real.continuous_rpow_const hα₀.le).continuousOn))))
    exact (Complex.continuous_ofReal.comp_continuousOn hcont_ker).mul continuousOn_const
  · have hker : ‖modalKernel α T (boussinesqModalFreq ν (lam k)) t‖ ≤ K :=
      hK (_, t) ⟨Ioc_subset_Icc_self (boussinesqModalFreq_mem_Ioc hν (hlam k)), ht⟩
    change ‖(modalKernel α T (boussinesqModalFreq ν (lam k)) t : ℂ) * d k‖ ≤ K * ‖d k‖
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right hker (norm_nonneg _)

private lemma hasDerivAt_modalLp_and_D1 {lam : ℕ → ℝ} {α ν T : ℝ} (d : ℓ²(ℕ, ℂ))
    (hlam : ∀ k : ℕ, 0 < lam k) (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T) :
    HasDerivAt (modalLp lam α ν T d hlam hα₁ hα₂ hν hT)
        (modalLpD1 lam α ν T d hlam hα₁ hα₂ hν hT t₀) t₀ ∧
      HasDerivAt (modalLpD1 lam α ν T d hlam hα₁ hα₂ hν hT)
        (modalLpD2 lam α ν T d hlam hα₁ hα₂ hν hT t₀) t₀ ∧
      ContinuousAt (modalLpD2 lam α ν T d hlam hα₁ hα₂ hν hT) t₀ := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  let a : ℝ := t₀ / 2; let b : ℝ := (t₀ + T) / 2
  have ha_pos : 0 < a := half_pos ht₀.1
  have ha_lt : a < t₀ := half_lt_self ht₀.1
  have hb_gt : t₀ < b := by dsimp only [b]; linarith [ht₀.2]
  obtain ⟨M, hM, hbdM⟩ :=
    exists_compact_subinterval_deriv_bounds (ν := ν) (b := b) hα₁ hα₂ hT ha_pos
  let c0 : ℕ → ℝ → ℂ := fun k t ↦ (modalKernel α T (boussinesqModalFreq ν (lam k)) t : ℂ) * d k
  let c1 : ℕ → ℝ → ℂ := fun k t ↦ (modalKernelD1 α T (boussinesqModalFreq ν (lam k)) t : ℂ) * d k
  let c2 : ℕ → ℝ → ℂ := fun k t ↦ (modalKernelD2 α T (boussinesqModalFreq ν (lam k)) t : ℂ) * d k
  let c3 : ℕ → ℝ → ℂ := fun k t ↦ (modalKernelD3 α T (boussinesqModalFreq ν (lam k)) t : ℂ) * d k
  have hc0 : ∀ k, ∀ t ∈ Set.Icc a b, HasDerivAt (c0 k) (c1 k t) t := fun k t ht ↦
    hasDerivAt_ofReal_mul_const (hasDerivAt_modalKernel hα₀ (lt_of_lt_of_le ha_pos ht.1)) (d k)
  have hc1 : ∀ k, ∀ t ∈ Set.Icc a b, HasDerivAt (c1 k) (c2 k t) t := fun k t ht ↦
    hasDerivAt_ofReal_mul_const (hasDerivAt_modalKernelD1 hα₀ (lt_of_lt_of_le ha_pos ht.1)) (d k)
  have hc2 : ∀ k, ∀ t ∈ Set.Icc a b, HasDerivAt (c2 k) (c3 k t) t := fun k t ht ↦
    hasDerivAt_ofReal_mul_const (hasDerivAt_modalKernelD2 hα₀ (lt_of_lt_of_le ha_pos ht.1)) (d k)
  have hbd2 : ∀ k, ∀ t ∈ Set.Icc a b, ‖c2 k t‖ ≤ M * ‖d k‖ := fun k t ht ↦ by
    dsimp only [c2]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (hbdM _ (boussinesqModalFreq_mem_Ioc hν (hlam k)) t ht).1 (norm_nonneg _)
  have hbd3 : ∀ k, ∀ t ∈ Set.Icc a b, ‖c3 k t‖ ≤ M * ‖d k‖ := fun k t ht ↦ by
    dsimp only [c3]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (hbdM _ (boussinesqModalFreq_mem_Ioc hν (hlam k)) t ht).2 (norm_nonneg _)
  have hD1 := hasDerivAt_lp_of_coord_second_deriv_bound ha_lt hb_gt d
    (F := modalLp lam α ν T d hlam hα₁ hα₂ hν hT)
    (F' := modalLpD1 lam α ν T d hlam hα₁ hα₂ hν hT t₀) hM
    (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) hc0 hc1 hbd2
  have hD2 := hasDerivAt_lp_of_coord_second_deriv_bound ha_lt hb_gt d
    (F := modalLpD1 lam α ν T d hlam hα₁ hα₂ hν hT)
    (F' := modalLpD2 lam α ν T d hlam hα₁ hα₂ hν hT t₀) hM
    (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) hc1 hc2 hbd3
  have hcontD2 : ContinuousOn (modalLpD2 lam α ν T d hlam hα₁ hα₂ hν hT) (Set.Icc a b) :=
    continuousOn_lp_of_coord_bound d
      (fun k t ht ↦ (hc2 k t ht).continuousAt.continuousWithinAt)
      (fun t ht k ↦ hbd2 k t ht)
  exact ⟨hD1, hD2, hcontD2.continuousAt (Icc_mem_nhds ha_lt hb_gt)⟩

private lemma riemannLiouvilleIntegrable_modalLpD2 {lam : ℕ → ℝ} {α ν T : ℝ} (d : ℓ²(ℕ, ℂ))
    (hlam : ∀ k : ℕ, 0 < lam k) (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0
      (modalLpD2 lam α ν T d hlam hα₁ hα₂ hν hT) t := by
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
  have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨K₂, hK₂, hbdK₂⟩ := exists_global_Ioo_modalKernelD2_bound (ν := ν) hα₁ hα₂ hT
  have hcont_D2 : ContinuousOn (modalLpD2 lam α ν T d hlam hα₁ hα₂ hν hT) (Set.Ioo 0 t) :=
    fun ξ hξ ↦ (hasDerivAt_modalLp_and_D1 d hlam hα₁ hα₂ hν hT
      ⟨hξ.1, hξ.2.trans ht.2⟩).2.2.continuousWithinAt
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ((t - ξ) ^ (2 - α - 1) / Real.Gamma (2 - α)) •
        modalLpD2 lam α ν T d hlam hα₁ hα₂ hν hT ξ)
      (volume.restrict (Set.Ioo 0 t)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact (((continuousOn_const.sub continuousOn_id).rpow_const
      fun ξ (hξ : ξ ∈ Set.Ioo 0 t) ↦ Or.inl (sub_pos.mpr hξ.2).ne').div_const _).smul hcont_D2
  have hker_int (p : ℝ) (hp : -1 < p) :
      IntegrableOn (fun ξ : ℝ ↦ (t - ξ) ^ (2 - α - 1) * ξ ^ p) (Set.Ioo 0 t) := by
    have h0 : IntervalIntegrable (fun ξ : ℝ ↦ |ξ - 0| ^ p * |ξ - t| ^ (2 - α - 1)) volume 0 t :=
      TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow hp (by linarith)
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp h0).congr_fun
      (fun ξ hξ ↦ ?_) measurableSet_Ioo
    dsimp only; rw [sub_zero, abs_of_pos hξ.1, abs_of_neg (sub_neg.mpr hξ.2), neg_sub, mul_comm]
  have hdom : IntegrableOn
      (fun ξ : ℝ ↦ (K₂ * ‖d‖ / Real.Gamma (2 - α)) *
        ((t - ξ) ^ (2 - α - 1) * ξ ^ (α - 2) + (t - ξ) ^ (2 - α - 1) * ξ ^ (α - 1)))
      (Set.Ioo 0 t) :=
    ((hker_int (α - 2) (by linarith)).add (hker_int (α - 1) (by linarith))).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
  have htξ : 0 < (t - ξ) ^ (2 - α - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hξ.2) _
  have hr_sum : 0 ≤ ξ ^ (α - 2) + ξ ^ (α - 1) :=
    add_nonneg (Real.rpow_nonneg hξ.1.le _) (Real.rpow_nonneg hξ.1.le _)
  have hlp_bd : ‖modalLpD2 lam α ν T d hlam hα₁ hα₂ hν hT ξ‖ ≤
      (K₂ * (ξ ^ (α - 2) + ξ ^ (α - 1))) * ‖d‖ := by
    refine lp_norm_le_of_coord_le (mul_nonneg hK₂ hr_sum) fun k ↦ ?_
    change ‖(modalKernelD2 α T (boussinesqModalFreq ν (lam k)) ξ : ℂ) * d k‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (hbdK₂ _ (boussinesqModalFreq_mem_Ioc hν (hlam k)) ξ ⟨hξ.1, hξ.2.trans ht.2⟩)
      (norm_nonneg _)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos htξ, abs_of_pos hG]
  exact (mul_le_mul_of_nonneg_left hlp_bd (div_nonneg htξ.le hG.le)).trans_eq (by ring)

end EstimatesAndRegularity

/-! ### Main Existence-Uniqueness Theorems and Intended-Domain Witness -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma boussinesqSolution_eq_repr_symm_modalLp {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    {α ν T : ℝ} (φ : H) (hlam : ∀ k : ℕ, 0 < lam k)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) (t : ℝ) :
    HasSum (boussinesqSeriesTerm v lam α ν T φ t)
        (v.repr.symm (modalLp lam α ν T (v.repr φ) hlam hα₁ hα₂ hν hT t)) ∧
      boussinesqSolution v lam α ν T φ t =
        v.repr.symm (modalLp lam α ν T (v.repr φ) hlam hα₁ hα₂ hν hT t) := by
  have hsum : HasSum (boussinesqSeriesTerm v lam α ν T φ t)
      (v.repr.symm (modalLp lam α ν T (v.repr φ) hlam hα₁ hα₂ hν hT t)) := by
    refine (v.hasSum_repr_symm (modalLp lam α ν T (v.repr φ) hlam hα₁ hα₂ hν hT t)).congr_fun
      fun k ↦ ?_
    change boussinesqSeriesTerm v lam α ν T φ t k =
      ((modalKernel α T (boussinesqModalFreq ν (lam k)) t : ℂ) * v.repr φ k) • v k
    rw [boussinesqSeriesTerm_def, boussinesqModalFunc_eq_modalKernel, fourierCoeff_def]
  exact ⟨hsum, by rw [boussinesqSolution_def, hsum.tsum_eq]⟩

/-- The spectral series `boussinesqSeriesTerm v lam α ν T φ t` sums in $H$ to
`boussinesqSolution v lam α ν T φ t` for every $t \in \mathbb{R}$. -/
theorem hasSum_boussinesqSolution {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    {α ν T : ℝ} {φ : H} (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) (t : ℝ) :
    HasSum (boussinesqSeriesTerm v lam α ν T φ t) (boussinesqSolution v lam α ν T φ t) := by
  have hlam : ∀ k : ℕ, 0 < lam k := fun k ↦ ((isEigenbasisOf_iff.mp heig) k).1
  obtain ⟨hsum, heq⟩ := boussinesqSolution_eq_repr_symm_modalLp φ hlam hα₁ hα₂ hν hT t
  rwa [heq]

private lemma fourierCoeff_boussinesqSolution {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    {α ν T : ℝ} (φ : H) (hlam : ∀ k : ℕ, 0 < lam k)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) (t : ℝ) (k : ℕ) :
    fourierCoeff v (boussinesqSolution v lam α ν T φ t) k =
      boussinesqModalFunc α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k) t := by
  rw [(boussinesqSolution_eq_repr_symm_modalLp φ hlam hα₁ hα₂ hν hT t).2, fourierCoeff_def,
    LinearIsometryEquiv.apply_symm_apply]
  change (modalKernel α T (boussinesqModalFreq ν (lam k)) t : ℂ) * v.repr φ k = _
  rw [← fourierCoeff_def, boussinesqModalFunc_eq_modalKernel]

private lemma interior_regularity_boussinesqSolution {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    {α ν T : ℝ} (φ : H) (hlam : ∀ k : ℕ, 0 < lam k)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) :
    ContinuousOn (boussinesqSolution v lam α ν T φ) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (boussinesqSolution v lam α ν T φ) t ∧
          DifferentiableAt ℝ (deriv (boussinesqSolution v lam α ν T φ)) t ∧
          MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0
            (iteratedDeriv 2 (boussinesqSolution v lam α ν T φ)) t := by
  let E : ℓ²(ℕ, ℂ) →L[ℝ] H := v.repr.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let C := modalLp lam α ν T (v.repr φ) hlam hα₁ hα₂ hν hT
  let C1 := modalLpD1 lam α ν T (v.repr φ) hlam hα₁ hα₂ hν hT
  let C2 := modalLpD2 lam α ν T (v.repr φ) hlam hα₁ hα₂ hν hT
  have hu_eq : boussinesqSolution v lam α ν T φ = E ∘ C :=
    funext fun t ↦ (boussinesqSolution_eq_repr_symm_modalLp φ hlam hα₁ hα₂ hν hT t).2
  have hC_hd2 : ∀ s ∈ Set.Ioo 0 T, HasDerivAt C (C1 s) s ∧ HasDerivAt (deriv C) (C2 s) s := by
    intro s hs
    have hd1 : ∀ ξ ∈ Set.Ioo 0 T, HasDerivAt C (C1 ξ) ξ :=
      fun ξ hξ ↦ (hasDerivAt_modalLp_and_D1 (v.repr φ) hlam hα₁ hα₂ hν hT hξ).1
    have hderiv_ev : deriv C =ᶠ[𝓝 s] C1 := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with ξ hξ using (hd1 ξ hξ).deriv
    exact ⟨hd1 s hs,
      (hasDerivAt_modalLp_and_D1 (v.repr φ) hlam hα₁ hα₂ hν hT hs).2.1.congr_of_eventuallyEq
        hderiv_ev⟩
  have hC_diff : ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ C s ∧ DifferentiableAt ℝ (deriv C) s :=
    fun s hs ↦ ⟨(hC_hd2 s hs).1.differentiableAt, (hC_hd2 s hs).2.differentiableAt⟩
  rw [hu_eq]
  refine ⟨E.continuous.comp_continuousOn (continuousOn_modalLp (v.repr φ) hlam hα₁ hα₂ hν hT), ?_⟩
  intro t ht
  obtain ⟨⟨hdu, hd2u⟩, -⟩ := ContinuousLinearMap.iteratedDeriv_two_comp_of_Ioo E hC_diff ht
  have hC_rl : MeasureTheory.RiemannLiouvilleIntegrable (2 - α) 0 (iteratedDeriv 2 C) t := by
    have hrl0 := riemannLiouvilleIntegrable_modalLpD2 (v.repr φ) hlam hα₁ hα₂ hν hT ht
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl0 ⊢
    refine hrl0.congr_fun (fun ξ hξ ↦ congrArg _ ?_) measurableSet_Ioo
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hC_hd2 ξ ⟨hξ.1, hξ.2.trans ht.2⟩).2.deriv]
  exact ⟨hdu, hd2u, ContinuousLinearMap.riemannLiouvilleIntegrable_iteratedDeriv_two_comp E
    (fun ξ hξ ↦ hC_diff ξ ⟨hξ.1, hξ.2.trans ht.2⟩) hC_rl⟩

variable [CompleteSpace H]

/-- When $\varphi \in D(A)$, `boussinesqSolution v lam α ν T φ t` belongs to $D(A)$ for every
$t \in \mathbb{R}$. -/
theorem boussinesqSolution_mem_domain {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ}
    {α ν T : ℝ} {φ : H} (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) (hφ : φ ∈ A.domain) (t : ℝ) :
    boussinesqSolution v lam α ν T φ t ∈ A.domain := by
  have hlam : ∀ k : ℕ, 0 < lam k := fun k ↦ ((isEigenbasisOf_iff.mp heig) k).1
  rw [mem_domain_iff_summable_sq hsa heig]
  have hφ_sum := (mem_domain_iff_summable_sq hsa heig φ).mp hφ
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_modalKernel_all (ν := ν) hα₁ hα₂ hT t).1
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hφ_sum.mul_left (K ^ 2))
  rw [fourierCoeff_boussinesqSolution φ hlam hα₁ hα₂ hν hT t k,
    boussinesqModalFunc_eq_modalKernel, norm_mul, Complex.norm_real, mul_pow]
  have hk := pow_le_pow_left₀ (norm_nonneg _)
    (hK _ (Ioc_subset_Icc_self (boussinesqModalFreq_mem_Ioc hν (hlam k)))) 2
  calc (lam k) ^ 2 * (‖modalKernel α T (boussinesqModalFreq ν (lam k)) t‖ ^ 2 *
          ‖fourierCoeff v φ k‖ ^ 2)
      = ‖modalKernel α T (boussinesqModalFreq ν (lam k)) t‖ ^ 2 *
          ((lam k) ^ 2 * ‖fourierCoeff v φ k‖ ^ 2) := by ring
    _ ≤ K ^ 2 * ((lam k) ^ 2 * ‖fourierCoeff v φ k‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hk (by positivity)

/-- Continuity of $t \mapsto A u(t)$ in $H$ across $[0, T]$ when $\varphi \in D(A)$. -/
theorem continuousOn_applyOp_boussinesqSolution {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H}
    {lam : ℕ → ℝ} {α ν T : ℝ} {φ : H} (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) (hφ : φ ∈ A.domain) :
    ContinuousOn (fun t ↦ applyOp A (boussinesqSolution v lam α ν T φ t)) (Set.Icc 0 T) := by
  have hlam : ∀ k : ℕ, 0 < lam k := fun k ↦ ((isEigenbasisOf_iff.mp heig) k).1
  have hmem_dA : Memℓp (fun k : ℕ ↦ (lam k : ℂ) * fourierCoeff v φ k) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine ((mem_domain_iff_summable_sq hsa heig φ).mp hφ).congr fun k ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  let dA : ℓ²(ℕ, ℂ) := ⟨fun k : ℕ ↦ (lam k : ℂ) * fourierCoeff v φ k, hmem_dA⟩
  have hA_eq : ∀ t : ℝ, applyOp A (boussinesqSolution v lam α ν T φ t) =
      v.repr.symm (modalLp lam α ν T dA hlam hα₁ hα₂ hν hT t) := by
    intro t; apply v.repr.injective; ext k
    rw [LinearIsometryEquiv.apply_symm_apply, v.repr_apply_apply,
      inner_applyOp_basis hsa heig (boussinesqSolution_mem_domain hsa heig hα₁ hα₂ hν hT hφ t) k,
      fourierCoeff_boussinesqSolution φ hlam hα₁ hα₂ hν hT t k, boussinesqModalFunc_eq_modalKernel]
    change (lam k : ℂ) * ((modalKernel α T (boussinesqModalFreq ν (lam k)) t : ℂ) *
        fourierCoeff v φ k) =
      (modalKernel α T (boussinesqModalFreq ν (lam k)) t : ℂ) * ((lam k : ℂ) * fourierCoeff v φ k)
    ring
  rw [funext hA_eq]
  exact v.repr.symm.continuous.comp_continuousOn (continuousOn_modalLp dA hlam hα₁ hα₂ hν hT)

/-- Continuity of $t \mapsto \langle u(t), \mathrm{hu}(t) \rangle$ in `DomainSpace A` across
$[0, T]$ when $\varphi \in D(A)$ and $0 \in \rho(A)$. -/
theorem continuousOn_domainSpace_boussinesqSolution {A : H →ₗ.[ℂ] H}
    [Fact ((0 : ℂ) ∈ A.resolventSet)] {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} {α ν T : ℝ}
    {φ : H} (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) (hφ : φ ∈ A.domain) :
    ContinuousOn
      (fun t ↦ (⟨boussinesqSolution v lam α ν T φ t,
        boussinesqSolution_mem_domain hsa heig hα₁ hα₂ hν hT hφ t⟩ : DomainSpace A))
      (Set.Icc 0 T) := by
  let e := DomainSpace.domainSpaceLinearIsometryEquiv A
  have heq : (fun t ↦ (⟨boussinesqSolution v lam α ν T φ t,
        boussinesqSolution_mem_domain hsa heig hα₁ hα₂ hν hT hφ t⟩ : DomainSpace A)) =
      fun t ↦ e.symm (applyOp A (boussinesqSolution v lam α ν T φ t)) := by
    ext t : 1; apply e.injective
    rw [LinearIsometryEquiv.apply_symm_apply, DomainSpace.domainSpaceLinearIsometryEquiv_apply,
      applyOp_of_mem]
  rw [heq]
  exact e.symm.continuous.comp_continuousOn
    (continuousOn_applyOp_boussinesqSolution hsa heig hα₁ hα₂ hν hT hφ)

/-- Operator representation $D_t^\alpha u(t) = -\nu^2 (I + A)^{-1} (A u(t))$ of the Caputo
fractional derivative of `boussinesqSolution` on $(0, T)$ when $\varphi \in D(A)$. -/
theorem caputoDerivBoussinesq_boussinesqSolution_eq {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H}
    {lam : ℕ → ℝ} {α ν T : ℝ} {φ : H} (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) (hφ : φ ∈ A.domain)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    caputoDerivBoussinesq α (boussinesqSolution v lam α ν T φ) t =
      -((ν ^ 2 : ℝ) : ℂ) • invOneAddOp A (applyOp A (boussinesqSolution v lam α ν T φ t)) := by
  let u := boussinesqSolution v lam α ν T φ
  have hlam : ∀ k : ℕ, 0 < lam k := fun k ↦ ((isEigenbasisOf_iff.mp heig) k).1
  obtain ⟨-, hreg⟩ := interior_regularity_boussinesqSolution φ hlam hα₁ hα₂ hν hT
  apply v.repr.injective; ext k
  rw [v.repr_apply_apply, v.repr_apply_apply]
  let Lk : H →L[ℝ] ℂ := (innerSL ℂ (v k)).restrictScalars ℝ
  have hcomm := ContinuousLinearMap.map_caputoDerivBoussinesq Lk
    (fun ξ hξ ↦ ⟨(hreg ξ ⟨hξ.1, hξ.2.trans ht.2⟩).1, (hreg ξ ⟨hξ.1, hξ.2.trans ht.2⟩).2.1⟩)
    (hreg t ht).2.2
  have hlhs_fun : (Lk ∘ u) = fun s : ℝ ↦
      Real.mittagLeffler α 1 (-(boussinesqModalFreq ν (lam k)) ^ 2 * s ^ α) •
          boussinesqCoeffA α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k) +
        (s * Real.mittagLeffler α 2 (-(boussinesqModalFreq ν (lam k)) ^ 2 * s ^ α)) •
          boussinesqCoeffB α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k) := by
    ext s; change ⟪v k, u s⟫_ℂ = _
    rw [← fourierCoeff_eq_inner, fourierCoeff_boussinesqSolution φ hlam hα₁ hα₂ hν hT s k,
      boussinesqModalFunc_def, Complex.real_smul, Complex.real_smul]; ring
  have hlhs : ⟪v k, caputoDerivBoussinesq α u t⟫_ℂ =
      ((-(boussinesqModalFreq ν (lam k)) ^ 2 : ℝ) : ℂ) * fourierCoeff v (u t) k := by
    change Lk (caputoDerivBoussinesq α u t) = _
    rw [← hcomm, hlhs_fun,
      caputoDerivBoussinesq_mittagLeffler_linear_comb hα₁ hα₂
        (-(boussinesqModalFreq ν (lam k)) ^ 2)
        (boussinesqCoeffA α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k))
        (boussinesqCoeffB α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k)) ht.1,
      fourierCoeff_boussinesqSolution φ hlam hα₁ hα₂ hν hT t k, boussinesqModalFunc_def]
    simp only [Complex.real_smul]; ring
  rw [hlhs, inner_smul_right,
    invOneAddOp_applyOp_eq hsa heig (boussinesqSolution_mem_domain hsa heig hα₁ hα₂ hν hT hφ t) k,
    boussinesqModalFreq_sq (hlam k).le]
  push_cast; ring

/-- For every $\varphi \in D(A)$ ($1 < \alpha < 2$, $\nu > 0$, $T > 0$),
`boussinesqSolution v lam α ν T φ` solves `IsBoussinesqNonlocalSolution`. -/
theorem isBoussinesqNonlocalSolution_boussinesqSolution {A : H →ₗ.[ℂ] H}
    {v : HilbertBasis ℕ ℂ H} {lam : ℕ → ℝ} {α ν T : ℝ} {φ : H}
    (hsa : IsSelfAdjoint A) (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) (hφ : φ ∈ A.domain) :
    IsBoussinesqNonlocalSolution A α ν T φ (boussinesqSolution v lam α ν T φ) := by
  let u := boussinesqSolution v lam α ν T φ
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  have hlam : ∀ k : ℕ, 0 < lam k := fun k ↦ ((isEigenbasisOf_iff.mp heig) k).1
  obtain ⟨hu_cont, hu_reg⟩ := interior_regularity_boussinesqSolution φ hlam hα₁ hα₂ hν hT
  have hAu_cont : ContinuousOn (fun t ↦ applyOp A (u t)) (Set.Ioo 0 T) :=
    (continuousOn_applyOp_boussinesqSolution hsa heig hα₁ hα₂ hν hT hφ).mono Ioo_subset_Icc_self
  have hcap_eq : ∀ t ∈ Set.Ioo 0 T,
      caputoDerivBoussinesq α u t = -((ν ^ 2 : ℝ) : ℂ) • invOneAddOp A (applyOp A (u t)) :=
    fun t ht ↦ caputoDerivBoussinesq_boussinesqSolution_eq hsa heig hα₁ hα₂ hν hT hφ ht
  have hcap_cont : ContinuousOn (caputoDerivBoussinesq α u) (Set.Ioo 0 T) :=
    (((invOneAddOp A).continuous.comp_continuousOn hAu_cont).const_smul
      (-((ν ^ 2 : ℝ) : ℂ))).congr fun t ht ↦ hcap_eq t ht
  have hcap_dom : ∀ t ∈ Set.Ioo 0 T, caputoDerivBoussinesq α u t ∈ A.domain := fun t ht ↦ by
    rw [hcap_eq t ht]; exact A.domain.smul_mem _ (invOneAddOp_mem_domain hsa heig _)
  have hpde : ∀ t ∈ Set.Ioo 0 T,
      caputoDerivBoussinesq α u t + applyOp A (caputoDerivBoussinesq α u t) +
        ((ν ^ 2 : ℝ) : ℂ) • applyOp A (u t) = 0 := fun t ht ↦ by
    rw [hcap_eq t ht, applyOp_smul _ (invOneAddOp_mem_domain hsa heig _),
      applyOp_invOneAddOp hsa heig]
    module
  have hAcap_cont : ContinuousOn (fun t ↦ applyOp A (caputoDerivBoussinesq α u t))
      (Set.Ioo 0 T) := by
    refine (hcap_cont.neg.sub (hAu_cont.const_smul ((ν ^ 2 : ℝ) : ℂ))).congr fun t ht ↦ ?_
    have h0 := hpde t ht
    exact eq_sub_iff_add_eq.mpr (eq_neg_iff_add_eq_zero.mpr (by abel_nf at h0 ⊢; exact h0))
  have hsys (k : ℕ) := (boussinesqModalSystem_iff hα₁ hα₂ (boussinesqModalFreq_pos hν (hlam k)) hT
    (fourierCoeff v φ k)
    (boussinesqCoeffA α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k))
    (boussinesqCoeffB α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k))).mpr ⟨rfl, rfl⟩
  have hbc : u 0 = u T := by
    apply v.repr.injective; ext k
    rw [← fourierCoeff_def, ← fourierCoeff_def,
      fourierCoeff_boussinesqSolution φ hlam hα₁ hα₂ hν hT 0 k,
      fourierCoeff_boussinesqSolution φ hlam hα₁ hα₂ hν hT T k]
    have h0_val : boussinesqModalFunc α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k) 0 =
        boussinesqCoeffA α T (boussinesqModalFreq ν (lam k)) (fourierCoeff v φ k) := by
      rw [boussinesqModalFunc_def, Real.zero_rpow hα₀.ne', mul_zero, Real.mittagLeffler_zero,
        Real.Gamma_one, inv_one, zero_mul, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
        mul_zero, add_zero]
    rw [h0_val, (hsys k).1, boussinesqModalFunc_def]; ring
  have hint : (∫ t in (0 : ℝ)..T, u t) = φ := by
    apply v.repr.injective; ext k
    rw [v.repr_apply_apply, v.repr_apply_apply]
    let Lk : H →L[ℝ] ℂ := (innerSL ℂ (v k)).restrictScalars ℝ
    have hcomm :=
      (Lk.intervalIntegral_comp_comm (hu_cont.intervalIntegrable_of_Icc (μ := volume) hT.le)).symm
    change Lk (∫ t in (0 : ℝ)..T, u t) = ⟪v k, φ⟫_ℂ
    rw [hcomm, ← fourierCoeff_eq_inner, ← (hsys k).2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change ⟪v k, u t⟫_ℂ = _
    rw [← fourierCoeff_eq_inner, fourierCoeff_boussinesqSolution φ hlam hα₁ hα₂ hν hT t k,
      boussinesqModalFunc_def]; ring
  rw [isBoussinesqNonlocalSolution_iff]
  exact ⟨hu_cont, hu_reg, hcap_cont,
    fun t _ ↦ boussinesqSolution_mem_domain hsa heig hα₁ hα₂ hν hT hφ t,
    hAu_cont, hcap_dom, hAcap_cont, hpde, hbc, hint⟩

/-- Existence, Fourier series representation, and uniqueness of the solution to the non-local
fractional Boussinesq problem for any unbounded positive self-adjoint operator $A$ with compact
inverse, eigenbasis $(v_k, \lambda_k)$, $1 < \alpha < 2$, $\nu > 0$, $T > 0$, and
$\varphi \in D(A)$. -/
theorem exists_unique_isBoussinesqNonlocalSolution {A : H →ₗ.[ℂ] H} {v : HilbertBasis ℕ ℂ H}
    {lam : ℕ → ℝ} {α ν T : ℝ} {φ : H}
    (hA : IsPositiveUnboundedCompactInvOp A) (heig : IsEigenbasisOf A v lam)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) (hφ : φ ∈ A.domain) :
    ∃ u : ℝ → H, IsBoussinesqNonlocalSolution A α ν T φ u ∧
      (∀ t ∈ Set.Icc 0 T, HasSum (boussinesqSeriesTerm v lam α ν T φ t) (u t)) ∧
      ∀ u' : ℝ → H, IsBoussinesqNonlocalSolution A α ν T φ u' → Set.EqOn u' u (Set.Icc 0 T) := by
  have hsa : IsSelfAdjoint A := (isPositiveUnboundedCompactInvOp_iff.mp hA).1
  have hu := isBoussinesqNonlocalSolution_boussinesqSolution hsa heig hα₁ hα₂ hν hT hφ
  exact ⟨boussinesqSolution v lam α ν T φ, hu,
    fun t _ ↦ hasSum_boussinesqSolution heig hα₁ hα₂ hν hT t,
    fun _ hu' ↦ eqOn_of_isBoussinesqNonlocalSolution hsa heig hα₁ hα₂ hν hT hu' hu⟩

/-- Basis-free existence, spectral series representation, and uniqueness theorem for the non-local
fractional Boussinesq problem assuming only `IsPositiveUnboundedCompactInvOp A`, $1 < \alpha < 2$,
$\nu > 0$, $T > 0$, and $\varphi \in D(A)$. -/
theorem exists_eigenbasis_and_unique_isBoussinesqNonlocalSolution {A : H →ₗ.[ℂ] H}
    {α ν T : ℝ} {φ : H} (hA : IsPositiveUnboundedCompactInvOp A)
    (hα₁ : 1 < α) (hα₂ : α < 2) (hν : 0 < ν) (hT : 0 < T) (hφ : φ ∈ A.domain) :
    ∃ (v : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (u : ℝ → H),
      IsEigenbasisOf A v lam ∧ IsBoussinesqNonlocalSolution A α ν T φ u ∧
        (∀ t ∈ Set.Icc 0 T, HasSum (boussinesqSeriesTerm v lam α ν T φ t) (u t)) ∧
        ∀ u' : ℝ → H, IsBoussinesqNonlocalSolution A α ν T φ u' → Set.EqOn u' u (Set.Icc 0 T) := by
  obtain ⟨v, lam, heig, -⟩ := exists_eigenbasis_of_isPositiveUnboundedCompactInvOp hA
  obtain ⟨u, hu, hsum, huniq⟩ :=
    exists_unique_isBoussinesqNonlocalSolution hA heig hα₁ hα₂ hν hT hφ
  exact ⟨v, lam, u, heig, hu, hsum, huniq⟩

end MainTheorems

section IntendedDomainWitness

/-- Concrete intended-domain instantiation on $H = \ell^2(\mathbb{N}, \mathbb{C})$ with the
unbounded discrete Dirichlet operator `dirichletSeqOp` ($\lambda_k = (k + 1)^2$), $\alpha = 3 / 2$,
$\nu = 1$, $T = 1$, and nonzero datum `dirichletSeqPhi` $\in D(A)$, establishing that
`boussinesqSolution` solves the non-local problem, is unique on $[0, 1]$, and does not vanish
identically on $[0, 1]$. -/
theorem dirichletSeqOp_boussinesqNonlocal_nonvacuous :
    let u := boussinesqSolution seqHilbertBasis dirichletSeqEigval (3 / 2) 1 1 dirichletSeqPhi
    IsBoussinesqNonlocalSolution dirichletSeqOp (3 / 2) 1 1 dirichletSeqPhi u ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasSum (boussinesqSeriesTerm seqHilbertBasis dirichletSeqEigval (3 / 2) 1 1
          dirichletSeqPhi t) (u t)) ∧
      (∀ u' : ℝ → SeqH,
        IsBoussinesqNonlocalSolution dirichletSeqOp (3 / 2) 1 1 dirichletSeqPhi u' →
          Set.EqOn u' u (Set.Icc 0 1)) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, u t ≠ 0 := by
  dsimp only
  let u := boussinesqSolution seqHilbertBasis dirichletSeqEigval (3 / 2) 1 1 dirichletSeqPhi
  have hsa : IsSelfAdjoint dirichletSeqOp :=
    (isPositiveUnboundedCompactInvOp_iff.mp isPositiveUnboundedCompactInvOp_dirichletSeqOp).1
  have heig := isEigenbasisOf_dirichletSeqOp
  have hu_sol : IsBoussinesqNonlocalSolution dirichletSeqOp (3 / 2) 1 1 dirichletSeqPhi u :=
    isBoussinesqNonlocalSolution_boussinesqSolution hsa heig
      (by norm_num) (by norm_num) zero_lt_one zero_lt_one dirichletSeqPhi_mem_domain
  refine ⟨hu_sol,
    fun t _ ↦ hasSum_boussinesqSolution heig (by norm_num) (by norm_num) zero_lt_one zero_lt_one t,
    fun _ hu' ↦ eqOn_of_isBoussinesqNonlocalSolution hsa heig (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one hu' hu_sol, ?_⟩
  by_contra hzero; push Not at hzero
  have hint_u : (∫ t in (0 : ℝ)..1, u t) = dirichletSeqPhi :=
    (isBoussinesqNonlocalSolution_iff.mp hu_sol).2.2.2.2.2.2.2.2.2
  have hint_zero : (∫ t in (0 : ℝ)..1, u t) = 0 := by
    rw [intervalIntegral.integral_congr fun t ht ↦
      hzero t (by rwa [Set.uIcc_of_le zero_le_one] at ht), intervalIntegral.integral_zero]
  exact dirichletSeqPhi_ne_zero (hint_u.symm.trans hint_zero)

end IntendedDomainWitness

end Papers.arxiv_2404_11486
