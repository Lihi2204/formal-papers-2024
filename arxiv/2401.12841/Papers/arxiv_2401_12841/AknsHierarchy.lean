module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metin Gürses, Asli Pekcan, "Moving null
   curves and integrability", arXiv:2401.12841 (v1), https://arxiv.org/abs/2401.12841v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Moving null curves and integrability — AKNS hierarchy and bi-Hamiltonian structure

This module formalizes Section 3 (equations (151)–(231)) of *Moving null curves and
integrability* by Metin Gürses and Aslı Pekcan (`arXiv:2401.12841v1`), using only standard
Lean axioms. (The conservation laws in eq. (232) and decaying soliton witnesses are formalized
in `AknsConservation`.)

## Main declarations

* `IsAknsRecursionStep`, `IsAknsIntegrabilityEqs`, `aknsInvDeriv`, `aknsRecursionOp`:
  differential-algebraic and improper-integral formulations of the AKNS recursion operator
  $\mathcal{R}$, and equivalence with the moving-curve integrability conditions (151)–(153).
* `IsAknsHierarchySolution`, `aknsNlsFlow`, `aknsMkdvFlow`, `aknsHigherNlsFlow`: the
  $n$-step AKNS hierarchy $u_t = \mathcal{R}^n u_s$ and explicit reductions for
  $n = 0, 1, 2, 3$ (NLS, MKdV, and higher-order NLS), together with explicit
  differential-polynomial primitives for (151)–(153).
* `aknsJ1`, `aknsJ1Inv`, `IsAknsJ2Action`, `isAknsJ2Action_aknsJ1Inv_iff_isAknsRecursionStep`:
  the compatible bi-Hamiltonian operators $J_1, J_2$ and the exact factorization
  $\mathcal{R} = J_2 J_1^{-1}$.
* `aknsHam1`, `aknsHam2`, `aknsHam3`, `aknsDeltaH1`, `aknsDeltaH2`, `aknsDeltaH3`: the first
  three Hamiltonians, their variational derivatives via dominated differentiation and
  integration by parts (`hasDerivAt_aknsHam1`–`hasDerivAt_aknsHam3`,
  `aknsHam1_firstVariation`–`aknsHam3_firstVariation`), and the bi-Hamiltonian identities
  $u_t = J_1 \delta H_{n+1} = J_2 \delta H_n$ (`aknsBiHamiltonian_nls`,
  `aknsBiHamiltonian_mkdv`).

## Source correspondence

* Equations (151)–(165): `IsAknsIntegrabilityEqs`, `IsAknsRecursionStep`, `aknsInvDeriv`,
  `aknsRecursionOp`.
* Equations (171)–(203): `IsAknsHierarchySolution`, `aknsNlsFlow`, `aknsMkdvFlow`,
  `aknsHigherNlsFlow`.
* Equations (211)–(231): `aknsJ1`, `aknsJ1Inv`, `IsAknsJ2Action`, `aknsHam1`–`aknsHam3`,
  `aknsDeltaH1`–`aknsDeltaH3`, and `aknsBiHamiltonian_nls`–`aknsBiHamiltonian_mkdv`.

## Formalization Notes

None in Section 3 statements (equations (151)–(231)), aside from the inline typographical
substitution $\tau f$ for $\tau g$ on line 155 inside $f = D^{-1}(\kappa h - \tau f)$, which
is already resolved in equation (153) and in the recursion operator (161).
-/

public section

namespace Papers.arxiv_2401_12841

open Filter MeasureTheory Set
open scoped Topology

section RecursionOperator

/-- Differential-algebraic specification of a single step `(w₁, w₂) = R (v₁, v₂)` of the AKNS
recursion operator (eq. (161)): there exists an antiderivative `F` of `τ * v₁ + κ * v₂` such
that `w₁ = v₁' - κ * F` and `w₂ = -v₂' + τ * F`. -/
def IsAknsRecursionStep (κ τ v₁ v₂ w₁ w₂ : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ,
    (∀ s, HasDerivAt F (τ s * v₁ s + κ s * v₂ s) s) ∧
    (∀ s, w₁ s = deriv v₁ s - κ s * F s) ∧
    (∀ s, w₂ s = -deriv v₂ s + τ s * F s)

theorem isAknsRecursionStep_def : IsAknsRecursionStep = fun κ τ v₁ v₂ w₁ w₂ ↦
    ∃ F : ℝ → ℝ, (∀ s, HasDerivAt F (τ s * v₁ s + κ s * v₂ s) s) ∧
      (∀ s, w₁ s = deriv v₁ s - κ s * F s) ∧ (∀ s, w₂ s = -deriv v₂ s + τ s * F s) := by rfl

@[simp, grind =]
theorem isAknsRecursionStep_iff (κ τ v₁ v₂ w₁ w₂ : ℝ → ℝ) :
    IsAknsRecursionStep κ τ v₁ v₂ w₁ w₂ ↔
      ∃ F : ℝ → ℝ, (∀ s, HasDerivAt F (τ s * v₁ s + κ s * v₂ s) s) ∧
        (∀ s, w₁ s = deriv v₁ s - κ s * F s) ∧ (∀ s, w₂ s = -deriv v₂ s + τ s * F s) := by rfl

/-- Moving-curve integrability equations (151)–(153) for spatial profiles at a fixed time:
`κ_t = g_s + κ f`, `τ_t = h_s - τ f`, and `f_s = κ h - τ g`. -/
def IsAknsIntegrabilityEqs (κ τ κt τt g h f : ℝ → ℝ) : Prop :=
  (∀ s, κt s = deriv g s + κ s * f s) ∧
  (∀ s, τt s = deriv h s - τ s * f s) ∧
  (∀ s, HasDerivAt f (κ s * h s - τ s * g s) s)

theorem isAknsIntegrabilityEqs_def : IsAknsIntegrabilityEqs = fun κ τ κt τt g h f ↦
    (∀ s, κt s = deriv g s + κ s * f s) ∧ (∀ s, τt s = deriv h s - τ s * f s) ∧
      (∀ s, HasDerivAt f (κ s * h s - τ s * g s) s) := by rfl

@[simp, grind =]
theorem isAknsIntegrabilityEqs_iff (κ τ κt τt g h f : ℝ → ℝ) :
    IsAknsIntegrabilityEqs κ τ κt τt g h f ↔
      (∀ s, κt s = deriv g s + κ s * f s) ∧ (∀ s, τt s = deriv h s - τ s * f s) ∧
        (∀ s, HasDerivAt f (κ s * h s - τ s * g s) s) := by rfl

/-- From an explicit solution `(g, h, f)` of the integrability equations (151)–(153), setting
`v₁ = g`, `v₂ = -h`, and `F = -f` gives an AKNS recursion step `IsAknsRecursionStep`. -/
theorem isAknsRecursionStep_of_isAknsIntegrabilityEqs
    {κ τ κt τt g h f : ℝ → ℝ} (hint : IsAknsIntegrabilityEqs κ τ κt τt g h f) :
    IsAknsRecursionStep κ τ g (fun s ↦ -h s) κt τt := by
  rcases hint with ⟨h1, h2, h3⟩
  refine ⟨fun s ↦ -f s, fun s ↦ ?_, fun s ↦ by simpa using h1 s, fun s ↦ ?_⟩
  · convert (h3 s).neg using 1; ring
  · have hneg : deriv (fun r ↦ -h r) s = -deriv h s := deriv.neg
    rw [hneg]; linarith [h2 s]

/-- Equivalence between `IsAknsRecursionStep` for `(v₁, v₂) = (g, -h)` and existence of an
auxiliary function `f` solving the moving-curve integrability equations (151)–(153). -/
theorem isAknsRecursionStep_iff_exists_isAknsIntegrabilityEqs (κ τ κt τt g h : ℝ → ℝ) :
    IsAknsRecursionStep κ τ g (fun s ↦ -h s) κt τt ↔
      ∃ f : ℝ → ℝ, IsAknsIntegrabilityEqs κ τ κt τt g h f := by
  constructor
  · rintro ⟨F, hF, hw1, hw2⟩
    refine ⟨fun s ↦ -F s, fun s ↦ by linarith [hw1 s], fun s ↦ ?_, fun s ↦ ?_⟩
    · have h2 := hw2 s
      have hneg : deriv (fun r ↦ -h r) s = -deriv h s := deriv.neg
      rw [hneg] at h2; linarith
    · convert (hF s).neg using 1; ring
  · rintro ⟨f, hf⟩; exact isAknsRecursionStep_of_isAknsIntegrabilityEqs hf

/-- Concrete improper-integral antiderivative operator `D⁻¹ φ (s) = ∫ r in (-∞, s], φ r` used
in the AKNS recursion operator (eqs. (155), (161)). -/
noncomputable def aknsInvDeriv (φ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in Set.Iic s, φ r

theorem aknsInvDeriv_def : aknsInvDeriv = fun φ s ↦ ∫ r in Set.Iic s, φ r := by rfl

@[simp, grind =]
theorem aknsInvDeriv_apply (φ : ℝ → ℝ) (s : ℝ) :
    aknsInvDeriv φ s = ∫ r in Set.Iic s, φ r := by rfl

/-- Fundamental theorem of calculus for `aknsInvDeriv` when `φ` is continuous and integrable
on `(-∞, s + 1]`. -/
theorem hasDerivAt_aknsInvDeriv {φ : ℝ → ℝ} {s : ℝ} (hcont : Continuous φ)
    (hint : IntegrableOn φ (Set.Iic (s + 1))) :
    HasDerivAt (aknsInvDeriv φ) (φ s) s := by
  have hint_s : IntegrableOn φ (Set.Iic s) := hint.mono_set (Set.Iic_subset_Iic.mpr (by linarith))
  have hFTC : HasDerivAt (fun r ↦ aknsInvDeriv φ s + ∫ x in s..r, φ x) (φ s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable s s)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt).const_add _
  refine hFTC.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (by linarith : s < s + 1)] with r hr
  have hsub := intervalIntegral.integral_Iic_sub_Iic hint_s
    (hint.mono_set (Set.Iic_subset_Iic.mpr hr.le))
  simp only [aknsInvDeriv_apply] at hsub ⊢; linarith

/-- Global variant of `hasDerivAt_aknsInvDeriv` for globally integrable continuous functions. -/
theorem hasDerivAt_aknsInvDeriv_of_integrable {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hint : Integrable φ) (s : ℝ) : HasDerivAt (aknsInvDeriv φ) (φ s) s :=
  hasDerivAt_aknsInvDeriv hcont hint.integrableOn

/-- Concrete AKNS recursion operator `R` (eq. (161)) realized with `aknsInvDeriv`:
`R (v₁, v₂) = (v₁' - κ D⁻¹(τ v₁) - κ D⁻¹(κ v₂), τ D⁻¹(τ v₁) - v₂' + τ D⁻¹(κ v₂))`. -/
noncomputable def aknsRecursionOp (κ τ v₁ v₂ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ deriv v₁ s - κ s * aknsInvDeriv (fun r ↦ τ r * v₁ r) s -
      κ s * aknsInvDeriv (fun r ↦ κ r * v₂ r) s,
   fun s ↦ τ s * aknsInvDeriv (fun r ↦ τ r * v₁ r) s - deriv v₂ s +
      τ s * aknsInvDeriv (fun r ↦ κ r * v₂ r) s)

theorem aknsRecursionOp_def : aknsRecursionOp = fun κ τ v₁ v₂ ↦
    (fun s ↦ deriv v₁ s - κ s * aknsInvDeriv (fun r ↦ τ r * v₁ r) s -
        κ s * aknsInvDeriv (fun r ↦ κ r * v₂ r) s,
     fun s ↦ τ s * aknsInvDeriv (fun r ↦ τ r * v₁ r) s - deriv v₂ s +
        τ s * aknsInvDeriv (fun r ↦ κ r * v₂ r) s) := by rfl

@[simp, grind =]
theorem aknsRecursionOp_apply (κ τ v₁ v₂ : ℝ → ℝ) : aknsRecursionOp κ τ v₁ v₂ =
    (fun s ↦ deriv v₁ s - κ s * aknsInvDeriv (fun r ↦ τ r * v₁ r) s -
        κ s * aknsInvDeriv (fun r ↦ κ r * v₂ r) s,
     fun s ↦ τ s * aknsInvDeriv (fun r ↦ τ r * v₁ r) s - deriv v₂ s +
        τ s * aknsInvDeriv (fun r ↦ κ r * v₂ r) s) := by rfl

/-- Under continuity and global integrability of `τ * v₁` and `κ * v₂`, the concrete
integral operator `aknsRecursionOp` satisfies `IsAknsRecursionStep`. -/
theorem isAknsRecursionStep_aknsRecursionOp {κ τ v₁ v₂ : ℝ → ℝ}
    (hκ : Continuous κ) (hτ : Continuous τ) (hv₁ : Continuous v₁) (hv₂ : Continuous v₂)
    (h1 : Integrable (fun r ↦ τ r * v₁ r)) (h2 : Integrable (fun r ↦ κ r * v₂ r)) :
    IsAknsRecursionStep κ τ v₁ v₂
      (aknsRecursionOp κ τ v₁ v₂).1 (aknsRecursionOp κ τ v₁ v₂).2 :=
  ⟨fun s ↦ aknsInvDeriv (fun r ↦ τ r * v₁ r) s + aknsInvDeriv (fun r ↦ κ r * v₂ r) s,
    fun s ↦ (hasDerivAt_aknsInvDeriv_of_integrable (hτ.mul hv₁) h1 s).add
      (hasDerivAt_aknsInvDeriv_of_integrable (hκ.mul hv₂) h2 s),
    fun _ ↦ by simp only [aknsRecursionOp_apply]; ring,
    fun _ ↦ by simp only [aknsRecursionOp_apply]; ring⟩

end RecursionOperator

section HierarchyReductions

/-- The `n`-th step of the AKNS hierarchy `u_t = R^n u_s` (eq. (176)):
`n = 0` gives `u_t = (κ_s, τ_s)`, and `n + 1` applies `IsAknsRecursionStep` to the `n`-th
flow. -/
def IsAknsHierarchySolution : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | 0, κ, τ, κt, τt => (∀ s, κt s = deriv κ s) ∧ (∀ s, τt s = deriv τ s)
  | n + 1, κ, τ, κt, τt =>
      ∃ v₁ v₂, IsAknsHierarchySolution n κ τ v₁ v₂ ∧ IsAknsRecursionStep κ τ v₁ v₂ κt τt

@[simp, grind =]
theorem isAknsHierarchySolution_zero (κ τ κt τt : ℝ → ℝ) :
    IsAknsHierarchySolution 0 κ τ κt τt ↔
      (∀ s, κt s = deriv κ s) ∧ (∀ s, τt s = deriv τ s) := by rfl

@[simp, grind =]
theorem isAknsHierarchySolution_succ (n : ℕ) (κ τ κt τt : ℝ → ℝ) :
    IsAknsHierarchySolution (n + 1) κ τ κt τt ↔
      ∃ v₁ v₂, IsAknsHierarchySolution n κ τ v₁ v₂ ∧ IsAknsRecursionStep κ τ v₁ v₂ κt τt := by rfl

/-- Right-hand side of the `n = 1` AKNS (NLS) system (eqs. (185)–(186)):
`κ_t = κ_{ss} - κ² τ`, `τ_t = -τ_{ss} + τ² κ`. -/
noncomputable def aknsNlsFlow (κ τ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ iteratedDeriv 2 κ s - κ s ^ 2 * τ s, fun s ↦ -iteratedDeriv 2 τ s + τ s ^ 2 * κ s)

theorem aknsNlsFlow_def : aknsNlsFlow = fun κ τ ↦
    (fun s ↦ iteratedDeriv 2 κ s - κ s ^ 2 * τ s,
     fun s ↦ -iteratedDeriv 2 τ s + τ s ^ 2 * κ s) := by rfl

@[simp, grind =]
theorem aknsNlsFlow_apply (κ τ : ℝ → ℝ) : aknsNlsFlow κ τ =
    (fun s ↦ iteratedDeriv 2 κ s - κ s ^ 2 * τ s,
     fun s ↦ -iteratedDeriv 2 τ s + τ s ^ 2 * κ s) := by rfl

/-- Right-hand side of the `n = 2` AKNS (MKdV) system (eqs. (193)–(194)):
`κ_t = κ_{sss} - 3 κ τ κ_s`, `τ_t = τ_{sss} - 3 κ τ τ_s`. -/
noncomputable def aknsMkdvFlow (κ τ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ iteratedDeriv 3 κ s - 3 * κ s * τ s * deriv κ s,
   fun s ↦ iteratedDeriv 3 τ s - 3 * κ s * τ s * deriv τ s)

theorem aknsMkdvFlow_def : aknsMkdvFlow = fun κ τ ↦
    (fun s ↦ iteratedDeriv 3 κ s - 3 * κ s * τ s * deriv κ s,
     fun s ↦ iteratedDeriv 3 τ s - 3 * κ s * τ s * deriv τ s) := by rfl

@[simp, grind =]
theorem aknsMkdvFlow_apply (κ τ : ℝ → ℝ) : aknsMkdvFlow κ τ =
    (fun s ↦ iteratedDeriv 3 κ s - 3 * κ s * τ s * deriv κ s,
     fun s ↦ iteratedDeriv 3 τ s - 3 * κ s * τ s * deriv τ s) := by rfl

/-- Right-hand side of the `n = 3` AKNS (higher-order NLS) system (eqs. (201)–(202)). -/
noncomputable def aknsHigherNlsFlow (κ τ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ iteratedDeriv 4 κ s - 3 * τ s * deriv κ s ^ 2 -
      2 * κ s * deriv κ s * deriv τ s - 4 * κ s * τ s * iteratedDeriv 2 κ s -
      κ s ^ 2 * iteratedDeriv 2 τ s + (3 / 2 : ℝ) * κ s ^ 3 * τ s ^ 2,
   fun s ↦ -iteratedDeriv 4 τ s + 3 * κ s * deriv τ s ^ 2 +
      2 * τ s * deriv κ s * deriv τ s + 4 * κ s * τ s * iteratedDeriv 2 τ s +
      τ s ^ 2 * iteratedDeriv 2 κ s - (3 / 2 : ℝ) * κ s ^ 2 * τ s ^ 3)

theorem aknsHigherNlsFlow_def : aknsHigherNlsFlow = fun κ τ ↦
    (fun s ↦ iteratedDeriv 4 κ s - 3 * τ s * deriv κ s ^ 2 -
        2 * κ s * deriv κ s * deriv τ s - 4 * κ s * τ s * iteratedDeriv 2 κ s -
        κ s ^ 2 * iteratedDeriv 2 τ s + (3 / 2 : ℝ) * κ s ^ 3 * τ s ^ 2,
     fun s ↦ -iteratedDeriv 4 τ s + 3 * κ s * deriv τ s ^ 2 +
        2 * τ s * deriv κ s * deriv τ s + 4 * κ s * τ s * iteratedDeriv 2 τ s +
        τ s ^ 2 * iteratedDeriv 2 κ s - (3 / 2 : ℝ) * κ s ^ 2 * τ s ^ 3) := by rfl

@[simp, grind =]
theorem aknsHigherNlsFlow_apply (κ τ : ℝ → ℝ) : aknsHigherNlsFlow κ τ =
    (fun s ↦ iteratedDeriv 4 κ s - 3 * τ s * deriv κ s ^ 2 -
        2 * κ s * deriv κ s * deriv τ s - 4 * κ s * τ s * iteratedDeriv 2 κ s -
        κ s ^ 2 * iteratedDeriv 2 τ s + (3 / 2 : ℝ) * κ s ^ 3 * τ s ^ 2,
     fun s ↦ -iteratedDeriv 4 τ s + 3 * κ s * deriv τ s ^ 2 +
        2 * τ s * deriv κ s * deriv τ s + 4 * κ s * τ s * iteratedDeriv 2 τ s +
        τ s ^ 2 * iteratedDeriv 2 κ s - (3 / 2 : ℝ) * κ s ^ 2 * τ s ^ 3) := by rfl

private lemma hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {m n : ℕ}
    (hf : ContDiff ℝ n f) (hmn : m < n) (s : ℝ) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f s) s := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv m (by exact_mod_cast hmn)) s).hasDerivAt

private lemma deriv_iteratedDeriv_eq {f : ℝ → ℝ} (m : ℕ) (s : ℝ) :
    deriv (iteratedDeriv m f) s = iteratedDeriv (m + 1) f s :=
  congrFun iteratedDeriv_succ.symm s

/-- `n = 0` reduction: `(κ_s, τ_s)` satisfies `IsAknsHierarchySolution 0` and
`IsAknsIntegrabilityEqs` with `g = κ`, `h = τ`, `f = 0`. -/
theorem isAknsHierarchySolution_zero_eq (κ τ : ℝ → ℝ) :
    IsAknsHierarchySolution 0 κ τ (deriv κ) (deriv τ) ∧
      IsAknsIntegrabilityEqs κ τ (deriv κ) (deriv τ) κ τ (fun _ ↦ 0) :=
  ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ ↦ by ring, fun _ ↦ by ring, fun s ↦ by
    convert hasDerivAt_const s (0 : ℝ) using 1; ring⟩

/-- The NLS flow solves the moving-curve integrability equations (151)–(153) with
`g = κ_s`, `h = -τ_s`, and `f = -κ τ` (eq. (183)). -/
theorem isAknsIntegrabilityEqs_nls {κ τ : ℝ → ℝ}
    (hκ : Differentiable ℝ κ) (hτ : Differentiable ℝ τ) :
    IsAknsIntegrabilityEqs κ τ (aknsNlsFlow κ τ).1 (aknsNlsFlow κ τ).2
      (deriv κ) (fun s ↦ -deriv τ s) (fun s ↦ -(κ s * τ s)) := by
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · simp only [aknsNlsFlow_apply, ← deriv_iteratedDeriv_eq 1 s, iteratedDeriv_one]; ring
  · rw [show deriv (fun r ↦ -deriv τ r) s = -deriv (deriv τ) s from deriv.neg]
    simp only [aknsNlsFlow_apply, ← deriv_iteratedDeriv_eq 1 s, iteratedDeriv_one]; ring
  · convert ((hκ s).hasDerivAt.mul (hτ s).hasDerivAt).neg using 1; ring

/-- Recursion step from `u_s = (κ_s, τ_s)` to the NLS flow (`n = 1`, eqs. (183)–(186)). -/
theorem isAknsRecursionStep_nls_of_deriv {κ τ : ℝ → ℝ}
    (hκ : Differentiable ℝ κ) (hτ : Differentiable ℝ τ) :
    IsAknsRecursionStep κ τ (deriv κ) (deriv τ) (aknsNlsFlow κ τ).1 (aknsNlsFlow κ τ).2 := by
  simpa using isAknsRecursionStep_of_isAknsIntegrabilityEqs (isAknsIntegrabilityEqs_nls hκ hτ)

/-- The NLS flow (eqs. (185)–(186)) solves `IsAknsHierarchySolution 1`. -/
theorem isAknsHierarchySolution_nls {κ τ : ℝ → ℝ}
    (hκ : Differentiable ℝ κ) (hτ : Differentiable ℝ τ) :
    IsAknsHierarchySolution 1 κ τ (aknsNlsFlow κ τ).1 (aknsNlsFlow κ τ).2 :=
  ⟨deriv κ, deriv τ, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, isAknsRecursionStep_nls_of_deriv hκ hτ⟩

/-- The MKdV flow solves the moving-curve integrability equations (151)–(153) with
`g = κ_{ss} - κ² τ`, `h = τ_{ss} - τ² κ`, and `f = κ τ_s - τ κ_s` (eq. (191)). -/
theorem isAknsIntegrabilityEqs_mkdv {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 3 κ) (hτ : ContDiff ℝ 3 τ) :
    IsAknsIntegrabilityEqs κ τ (aknsMkdvFlow κ τ).1 (aknsMkdvFlow κ τ).2
      (aknsNlsFlow κ τ).1 (fun s ↦ -(aknsNlsFlow κ τ).2 s)
      (fun s ↦ κ s * deriv τ s - τ s * deriv κ s) := by
  have hκ0 := hκ.differentiable (by norm_num)
  have hτ0 := hτ.differentiable (by norm_num)
  have hκ1 := fun s ↦ by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hκ (m := 1) (n := 3) (by norm_num) s
  have hτ1 := fun s ↦ by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hτ (m := 1) (n := 3) (by norm_num) s
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · have hd1 : HasDerivAt (fun r ↦ iteratedDeriv 2 κ r - κ r ^ 2 * τ r)
        (iteratedDeriv 3 κ s - (2 * κ s ^ 1 * deriv κ s * τ s + κ s ^ 2 * deriv τ s)) s :=
      (hasDerivAt_iteratedDeriv hκ (m := 2) (n := 3) (by norm_num) s).sub
        (((hκ0 s).hasDerivAt.pow 2).mul (hτ0 s).hasDerivAt)
    simp only [aknsNlsFlow_apply, aknsMkdvFlow_apply, hd1.deriv]; ring
  · have hd2 : HasDerivAt (fun r ↦ iteratedDeriv 2 τ r - τ r ^ 2 * κ r)
        (iteratedDeriv 3 τ s - (2 * τ s ^ 1 * deriv τ s * κ s + τ s ^ 2 * deriv κ s)) s :=
      (hasDerivAt_iteratedDeriv hτ (m := 2) (n := 3) (by norm_num) s).sub
        (((hτ0 s).hasDerivAt.pow 2).mul (hκ0 s).hasDerivAt)
    have hcongr : (fun s ↦ -(aknsNlsFlow κ τ).2 s) =
        fun r ↦ iteratedDeriv 2 τ r - τ r ^ 2 * κ r := by
      ext r; simp [aknsNlsFlow_apply]; ring
    rw [hcongr]; simp only [aknsMkdvFlow_apply, hd2.deriv]; ring
  · convert ((hκ0 s).hasDerivAt.mul (hτ1 s)).sub ((hτ0 s).hasDerivAt.mul (hκ1 s)) using 1
    simp only [aknsNlsFlow_apply]; ring

/-- Recursion step from the NLS flow to the MKdV flow (`n = 2`, eqs. (191)–(194)). -/
theorem isAknsRecursionStep_mkdv_of_nls {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 3 κ) (hτ : ContDiff ℝ 3 τ) :
    IsAknsRecursionStep κ τ (aknsNlsFlow κ τ).1 (aknsNlsFlow κ τ).2
      (aknsMkdvFlow κ τ).1 (aknsMkdvFlow κ τ).2 := by
  simpa using isAknsRecursionStep_of_isAknsIntegrabilityEqs (isAknsIntegrabilityEqs_mkdv hκ hτ)

/-- The MKdV flow (eqs. (193)–(194)) solves `IsAknsHierarchySolution 2`. -/
theorem isAknsHierarchySolution_mkdv {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 3 κ) (hτ : ContDiff ℝ 3 τ) :
    IsAknsHierarchySolution 2 κ τ (aknsMkdvFlow κ τ).1 (aknsMkdvFlow κ τ).2 :=
  ⟨(aknsNlsFlow κ τ).1, (aknsNlsFlow κ τ).2,
    isAknsHierarchySolution_nls (hκ.differentiable (by norm_num))
      (hτ.differentiable (by norm_num)), isAknsRecursionStep_mkdv_of_nls hκ hτ⟩

/-- The higher-order NLS flow (`n = 3`, eqs. (199)–(202)) solves the moving-curve
integrability equations (151)–(153) with `g = κ_{sss} - 3 κ τ κ_s`,
`h = -τ_{sss} + 3 κ τ τ_s`, and
`f = -κ τ_{ss} + κ_s τ_s - τ κ_{ss} + (3 / 2) κ² τ²`. -/
theorem isAknsIntegrabilityEqs_higherNls {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 4 κ) (hτ : ContDiff ℝ 4 τ) :
    IsAknsIntegrabilityEqs κ τ (aknsHigherNlsFlow κ τ).1 (aknsHigherNlsFlow κ τ).2
      (aknsMkdvFlow κ τ).1 (fun s ↦ -(aknsMkdvFlow κ τ).2 s)
      (fun s ↦ -κ s * iteratedDeriv 2 τ s + deriv κ s * deriv τ s -
        τ s * iteratedDeriv 2 κ s + (3 / 2 : ℝ) * κ s ^ 2 * τ s ^ 2) := by
  have hκ0 := hκ.differentiable (by norm_num)
  have hτ0 := hτ.differentiable (by norm_num)
  have hκ1 := fun s ↦ by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hκ (m := 1) (n := 4) (by norm_num) s
  have hτ1 := fun s ↦ by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hτ (m := 1) (n := 4) (by norm_num) s
  have hκ2 := hasDerivAt_iteratedDeriv hκ (m := 2) (n := 4) (by norm_num)
  have hτ2 := hasDerivAt_iteratedDeriv hτ (m := 2) (n := 4) (by norm_num)
  have hκ3 := hasDerivAt_iteratedDeriv hκ (m := 3) (n := 4) (by norm_num)
  have hτ3 := hasDerivAt_iteratedDeriv hτ (m := 3) (n := 4) (by norm_num)
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · have hd1 : HasDerivAt (fun r ↦ iteratedDeriv 3 κ r - 3 * κ r * τ r * deriv κ r)
        (iteratedDeriv 4 κ s - ((3 * deriv κ s * τ s + 3 * κ s * deriv τ s) * deriv κ s +
          3 * κ s * τ s * iteratedDeriv 2 κ s)) s :=
      (hκ3 s).sub ((((hκ0 s).hasDerivAt.const_mul 3).mul (hτ0 s).hasDerivAt).mul (hκ1 s))
    simp only [aknsMkdvFlow_apply, aknsHigherNlsFlow_apply, hd1.deriv]; ring
  · have hd2 : HasDerivAt (fun r ↦ -(iteratedDeriv 3 τ r - 3 * κ r * τ r * deriv τ r))
        (-(iteratedDeriv 4 τ s - ((3 * deriv κ s * τ s + 3 * κ s * deriv τ s) * deriv τ s +
          3 * κ s * τ s * iteratedDeriv 2 τ s))) s :=
      ((hτ3 s).sub ((((hκ0 s).hasDerivAt.const_mul 3).mul (hτ0 s).hasDerivAt).mul (hτ1 s))).neg
    simp only [aknsMkdvFlow_apply, aknsHigherNlsFlow_apply] at hd2 ⊢
    rw [hd2.deriv]; ring
  · have hd := ((((hκ0 s).hasDerivAt.neg.mul (hτ2 s)).add ((hκ1 s).mul (hτ1 s))).sub
      ((hτ0 s).hasDerivAt.mul (hκ2 s))).add
      ((((hκ0 s).hasDerivAt.pow 2).const_mul (3 / 2 : ℝ)).mul ((hτ0 s).hasDerivAt.pow 2))
    convert hd using 1
    simp only [aknsMkdvFlow_apply, Pi.neg_apply, Pi.pow_apply]; ring

/-- Recursion step from the MKdV flow to the higher-order NLS flow (`n = 3`, eqs.
(199)–(202)). -/
theorem isAknsRecursionStep_higherNls_of_mkdv {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 4 κ) (hτ : ContDiff ℝ 4 τ) :
    IsAknsRecursionStep κ τ (aknsMkdvFlow κ τ).1 (aknsMkdvFlow κ τ).2
      (aknsHigherNlsFlow κ τ).1 (aknsHigherNlsFlow κ τ).2 := by
  simpa using isAknsRecursionStep_of_isAknsIntegrabilityEqs (isAknsIntegrabilityEqs_higherNls hκ hτ)

/-- The higher-order NLS flow (eqs. (201)–(202)) solves `IsAknsHierarchySolution 3`. -/
theorem isAknsHierarchySolution_higherNls {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 4 κ) (hτ : ContDiff ℝ 4 τ) :
    IsAknsHierarchySolution 3 κ τ (aknsHigherNlsFlow κ τ).1 (aknsHigherNlsFlow κ τ).2 :=
  ⟨(aknsMkdvFlow κ τ).1, (aknsMkdvFlow κ τ).2,
    isAknsHierarchySolution_mkdv (hκ.of_le (by norm_num)) (hτ.of_le (by norm_num)),
    isAknsRecursionStep_higherNls_of_mkdv hκ hτ⟩

end HierarchyReductions

section BiHamiltonianOperators

/-- First Hamiltonian operator `J₁ = [[0, -1], [1, 0]]` of the AKNS hierarchy (eq. (221)). -/
def aknsJ1 (w₁ w₂ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ -w₂ s, w₁)

theorem aknsJ1_def : aknsJ1 = fun w₁ w₂ ↦ (fun s ↦ -w₂ s, w₁) := by rfl

@[simp, grind =]
theorem aknsJ1_apply (w₁ w₂ : ℝ → ℝ) : aknsJ1 w₁ w₂ = (fun s ↦ -w₂ s, w₁) := by rfl

/-- Inverse `J₁⁻¹ = [[0, 1], [-1, 0]]` of the first Hamiltonian operator `aknsJ1`. -/
def aknsJ1Inv (v₁ v₂ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) := (v₂, fun s ↦ -v₁ s)

theorem aknsJ1Inv_def : aknsJ1Inv = fun v₁ v₂ ↦ (v₂, fun s ↦ -v₁ s) := by rfl

@[simp, grind =]
theorem aknsJ1Inv_apply (v₁ v₂ : ℝ → ℝ) : aknsJ1Inv v₁ v₂ = (v₂, fun s ↦ -v₁ s) := by rfl

/-- Right-inverse identity `J₁ (J₁⁻¹ v) = v`. -/
theorem aknsJ1_aknsJ1Inv (v₁ v₂ : ℝ → ℝ) :
    aknsJ1 (aknsJ1Inv v₁ v₂).1 (aknsJ1Inv v₁ v₂).2 = (v₁, v₂) := by ext s <;> simp

/-- Left-inverse identity `J₁⁻¹ (J₁ w) = w`. -/
theorem aknsJ1Inv_aknsJ1 (w₁ w₂ : ℝ → ℝ) :
    aknsJ1Inv (aknsJ1 w₁ w₂).1 (aknsJ1 w₁ w₂).2 = (w₁, w₂) := by ext s <;> simp

/-- Differential-algebraic specification of the second Hamiltonian operator `J₂` acting on
`(w₁, w₂)` to yield `(r₁, r₂)` (eq. (213)): there exists an antiderivative `G` of
`κ w₁ - τ w₂` such that `r₁ = -w₂' - κ G` and `r₂ = -w₁' + τ G`. -/
def IsAknsJ2Action (κ τ w₁ w₂ r₁ r₂ : ℝ → ℝ) : Prop :=
  ∃ G : ℝ → ℝ,
    (∀ s, HasDerivAt G (κ s * w₁ s - τ s * w₂ s) s) ∧
    (∀ s, r₁ s = -deriv w₂ s - κ s * G s) ∧
    (∀ s, r₂ s = -deriv w₁ s + τ s * G s)

theorem isAknsJ2Action_def : IsAknsJ2Action = fun κ τ w₁ w₂ r₁ r₂ ↦
    ∃ G : ℝ → ℝ, (∀ s, HasDerivAt G (κ s * w₁ s - τ s * w₂ s) s) ∧
      (∀ s, r₁ s = -deriv w₂ s - κ s * G s) ∧ (∀ s, r₂ s = -deriv w₁ s + τ s * G s) := by rfl

@[simp, grind =]
theorem isAknsJ2Action_iff (κ τ w₁ w₂ r₁ r₂ : ℝ → ℝ) :
    IsAknsJ2Action κ τ w₁ w₂ r₁ r₂ ↔
      ∃ G : ℝ → ℝ, (∀ s, HasDerivAt G (κ s * w₁ s - τ s * w₂ s) s) ∧
        (∀ s, r₁ s = -deriv w₂ s - κ s * G s) ∧ (∀ s, r₂ s = -deriv w₁ s + τ s * G s) := by rfl

/-- Exact bi-Hamiltonian factorization `R = J₂ J₁⁻¹` (line 211): `IsAknsJ2Action` applied to
`aknsJ1Inv v₁ v₂` is equivalent to `IsAknsRecursionStep` applied to `(v₁, v₂)`. -/
theorem isAknsJ2Action_aknsJ1Inv_iff_isAknsRecursionStep (κ τ v₁ v₂ r₁ r₂ : ℝ → ℝ) :
    IsAknsJ2Action κ τ (aknsJ1Inv v₁ v₂).1 (aknsJ1Inv v₁ v₂).2 r₁ r₂ ↔
      IsAknsRecursionStep κ τ v₁ v₂ r₁ r₂ := by
  have hneg : deriv (fun s ↦ -v₁ s) = fun s ↦ -deriv v₁ s := deriv.neg'
  simp only [isAknsJ2Action_iff, aknsJ1Inv_apply, isAknsRecursionStep_iff, hneg]
  refine ⟨fun ⟨G, hG, hr1, hr2⟩ ↦ ⟨G, fun s ↦ by convert hG s using 1; ring,
      fun s ↦ by linarith [hr1 s], fun s ↦ by linarith [hr2 s]⟩,
    fun ⟨F, hF, hr1, hr2⟩ ↦ ⟨F, fun s ↦ by convert hF s using 1; ring,
      fun s ↦ by linarith [hr1 s], fun s ↦ by linarith [hr2 s]⟩⟩

end BiHamiltonianOperators

section HamiltoniansAndVariations

/-- Integrand density `κ τ_s - τ κ_s` of the first AKNS Hamiltonian `H₁` (eq. (228)). -/
noncomputable def aknsHam1Density (κ τ : ℝ → ℝ) (s : ℝ) : ℝ := κ s * deriv τ s - τ s * deriv κ s

theorem aknsHam1Density_def :
    aknsHam1Density = fun κ τ s ↦ κ s * deriv τ s - τ s * deriv κ s := by rfl

@[simp, grind =]
theorem aknsHam1Density_apply (κ τ : ℝ → ℝ) (s : ℝ) :
    aknsHam1Density κ τ s = κ s * deriv τ s - τ s * deriv κ s := by rfl

/-- Integrand density `2 κ_s τ_s + κ² τ²` of the second AKNS Hamiltonian `H₂` (eq. (229)). -/
noncomputable def aknsHam2Density (κ τ : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * deriv κ s * deriv τ s + κ s ^ 2 * τ s ^ 2

theorem aknsHam2Density_def :
    aknsHam2Density = fun κ τ s ↦ 2 * deriv κ s * deriv τ s + κ s ^ 2 * τ s ^ 2 := by rfl

@[simp, grind =]
theorem aknsHam2Density_apply (κ τ : ℝ → ℝ) (s : ℝ) :
    aknsHam2Density κ τ s = 2 * deriv κ s * deriv τ s + κ s ^ 2 * τ s ^ 2 := by rfl

/-- Integrand density of the third AKNS Hamiltonian `H₃` (eq. (230)). -/
noncomputable def aknsHam3Density (κ τ : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv τ s * iteratedDeriv 2 κ s - deriv κ s * iteratedDeriv 2 τ s +
    (3 / 2 : ℝ) * (κ s * τ s ^ 2 * deriv κ s - τ s * κ s ^ 2 * deriv τ s)

theorem aknsHam3Density_def : aknsHam3Density = fun κ τ s ↦
    deriv τ s * iteratedDeriv 2 κ s - deriv κ s * iteratedDeriv 2 τ s +
      (3 / 2 : ℝ) * (κ s * τ s ^ 2 * deriv κ s - τ s * κ s ^ 2 * deriv τ s) := by rfl

@[simp, grind =]
theorem aknsHam3Density_apply (κ τ : ℝ → ℝ) (s : ℝ) : aknsHam3Density κ τ s =
    deriv τ s * iteratedDeriv 2 κ s - deriv κ s * iteratedDeriv 2 τ s +
      (3 / 2 : ℝ) * (κ s * τ s ^ 2 * deriv κ s - τ s * κ s ^ 2 * deriv τ s) := by rfl

/-- First AKNS Hamiltonian `H₁ = (1/2) ∫ (κ τ_s - τ κ_s) ds` (eq. (228)). -/
noncomputable def aknsHam1 (κ τ : ℝ → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ s : ℝ, aknsHam1Density κ τ s

theorem aknsHam1_def :
    aknsHam1 = fun κ τ ↦ (1 / 2 : ℝ) * ∫ s : ℝ, aknsHam1Density κ τ s := by rfl

@[simp, grind =]
theorem aknsHam1_apply (κ τ : ℝ → ℝ) :
    aknsHam1 κ τ = (1 / 2 : ℝ) * ∫ s : ℝ, aknsHam1Density κ τ s := by rfl

/-- Second AKNS Hamiltonian `H₂ = (1/2) ∫ (2 κ_s τ_s + κ² τ²) ds` (eq. (229)). -/
noncomputable def aknsHam2 (κ τ : ℝ → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ s : ℝ, aknsHam2Density κ τ s

theorem aknsHam2_def :
    aknsHam2 = fun κ τ ↦ (1 / 2 : ℝ) * ∫ s : ℝ, aknsHam2Density κ τ s := by rfl

@[simp, grind =]
theorem aknsHam2_apply (κ τ : ℝ → ℝ) :
    aknsHam2 κ τ = (1 / 2 : ℝ) * ∫ s : ℝ, aknsHam2Density κ τ s := by rfl

/-- Third AKNS Hamiltonian
`H₃ = (1/2) ∫ [τ_s κ_{ss} - κ_s τ_{ss} + (3/2)(κ τ² κ_s - τ κ² τ_s)] ds` (eq. (230)). -/
noncomputable def aknsHam3 (κ τ : ℝ → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ s : ℝ, aknsHam3Density κ τ s

theorem aknsHam3_def :
    aknsHam3 = fun κ τ ↦ (1 / 2 : ℝ) * ∫ s : ℝ, aknsHam3Density κ τ s := by rfl

@[simp, grind =]
theorem aknsHam3_apply (κ τ : ℝ → ℝ) :
    aknsHam3 κ τ = (1 / 2 : ℝ) * ∫ s : ℝ, aknsHam3Density κ τ s := by rfl

/-- Variational derivative `δ H₁ = (τ_s, -κ_s)`. -/
noncomputable def aknsDeltaH1 (κ τ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ deriv τ s, fun s ↦ -deriv κ s)

theorem aknsDeltaH1_def : aknsDeltaH1 = fun κ τ ↦ (fun s ↦ deriv τ s, fun s ↦ -deriv κ s) := by rfl

@[simp, grind =]
theorem aknsDeltaH1_apply (κ τ : ℝ → ℝ) :
    aknsDeltaH1 κ τ = (fun s ↦ deriv τ s, fun s ↦ -deriv κ s) := by rfl

/-- Variational derivative `δ H₂ = (-τ_{ss} + κ τ², -κ_{ss} + κ² τ)`. -/
noncomputable def aknsDeltaH2 (κ τ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ -iteratedDeriv 2 τ s + κ s * τ s ^ 2, fun s ↦ -iteratedDeriv 2 κ s + κ s ^ 2 * τ s)

theorem aknsDeltaH2_def : aknsDeltaH2 = fun κ τ ↦
    (fun s ↦ -iteratedDeriv 2 τ s + κ s * τ s ^ 2,
     fun s ↦ -iteratedDeriv 2 κ s + κ s ^ 2 * τ s) := by rfl

@[simp, grind =]
theorem aknsDeltaH2_apply (κ τ : ℝ → ℝ) : aknsDeltaH2 κ τ =
    (fun s ↦ -iteratedDeriv 2 τ s + κ s * τ s ^ 2,
     fun s ↦ -iteratedDeriv 2 κ s + κ s ^ 2 * τ s) := by rfl

/-- Variational derivative `δ H₃ = (τ_{sss} - 3 κ τ τ_s, -κ_{sss} + 3 κ τ κ_s)`. -/
noncomputable def aknsDeltaH3 (κ τ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ iteratedDeriv 3 τ s - 3 * κ s * τ s * deriv τ s,
   fun s ↦ -iteratedDeriv 3 κ s + 3 * κ s * τ s * deriv κ s)

theorem aknsDeltaH3_def : aknsDeltaH3 = fun κ τ ↦
    (fun s ↦ iteratedDeriv 3 τ s - 3 * κ s * τ s * deriv τ s,
     fun s ↦ -iteratedDeriv 3 κ s + 3 * κ s * τ s * deriv κ s) := by rfl

@[simp, grind =]
theorem aknsDeltaH3_apply (κ τ : ℝ → ℝ) : aknsDeltaH3 κ τ =
    (fun s ↦ iteratedDeriv 3 τ s - 3 * κ s * τ s * deriv τ s,
     fun s ↦ -iteratedDeriv 3 κ s + 3 * κ s * τ s * deriv κ s) := by rfl

/-- `u_s = J₁ δ H₁`. -/
theorem aknsJ1_aknsDeltaH1 (κ τ : ℝ → ℝ) :
    aknsJ1 (aknsDeltaH1 κ τ).1 (aknsDeltaH1 κ τ).2 = (deriv κ, deriv τ) := by ext s <;> simp

/-- `u_{t,1} = J₁ δ H₂` (eq. (224) for `n = 1`). -/
theorem aknsJ1_aknsDeltaH2 (κ τ : ℝ → ℝ) :
    aknsJ1 (aknsDeltaH2 κ τ).1 (aknsDeltaH2 κ τ).2 = aknsNlsFlow κ τ := by ext s <;> (simp; ring)

/-- `u_{t,2} = J₁ δ H₃` (eq. (224) for `n = 2`). -/
theorem aknsJ1_aknsDeltaH3 (κ τ : ℝ → ℝ) :
    aknsJ1 (aknsDeltaH3 κ τ).1 (aknsDeltaH3 κ τ).2 = aknsMkdvFlow κ τ := by ext s <;> simp; ring

/-- `u_{t,1} = J₂ δ H₁` (eq. (224) for `n = 1`). -/
theorem isAknsJ2Action_aknsDeltaH1 {κ τ : ℝ → ℝ}
    (hκ : Differentiable ℝ κ) (hτ : Differentiable ℝ τ) :
    IsAknsJ2Action κ τ (aknsDeltaH1 κ τ).1 (aknsDeltaH1 κ τ).2
      (aknsNlsFlow κ τ).1 (aknsNlsFlow κ τ).2 := by
  rw [show aknsDeltaH1 κ τ = aknsJ1Inv (deriv κ) (deriv τ) from by ext s <;> simp,
    isAknsJ2Action_aknsJ1Inv_iff_isAknsRecursionStep]
  exact isAknsRecursionStep_nls_of_deriv hκ hτ

/-- `u_{t,2} = J₂ δ H₂` (eq. (224) for `n = 2`). -/
theorem isAknsJ2Action_aknsDeltaH2 {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 3 κ) (hτ : ContDiff ℝ 3 τ) :
    IsAknsJ2Action κ τ (aknsDeltaH2 κ τ).1 (aknsDeltaH2 κ τ).2
      (aknsMkdvFlow κ τ).1 (aknsMkdvFlow κ τ).2 := by
  rw [show aknsDeltaH2 κ τ = aknsJ1Inv (aknsNlsFlow κ τ).1 (aknsNlsFlow κ τ).2 from by
      ext s <;> (simp; ring), isAknsJ2Action_aknsJ1Inv_iff_isAknsRecursionStep]
  exact isAknsRecursionStep_mkdv_of_nls hκ hτ

/-- `u_{t,3} = J₂ δ H₃` (eq. (224) for `n = 3`). -/
theorem isAknsJ2Action_aknsDeltaH3 {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 4 κ) (hτ : ContDiff ℝ 4 τ) :
    IsAknsJ2Action κ τ (aknsDeltaH3 κ τ).1 (aknsDeltaH3 κ τ).2
      (aknsHigherNlsFlow κ τ).1 (aknsHigherNlsFlow κ τ).2 := by
  rw [show aknsDeltaH3 κ τ = aknsJ1Inv (aknsMkdvFlow κ τ).1 (aknsMkdvFlow κ τ).2 from by
      ext s <;> simp; ring, isAknsJ2Action_aknsJ1Inv_iff_isAknsRecursionStep]
  exact isAknsRecursionStep_higherNls_of_mkdv hκ hτ

/-- Bi-Hamiltonian identity `u_{t,1} = J₁ δ H₂ = J₂ δ H₁` for the NLS flow (eq. (224)). -/
theorem aknsBiHamiltonian_nls {κ τ : ℝ → ℝ}
    (hκ : Differentiable ℝ κ) (hτ : Differentiable ℝ τ) :
    aknsNlsFlow κ τ = aknsJ1 (aknsDeltaH2 κ τ).1 (aknsDeltaH2 κ τ).2 ∧
      IsAknsJ2Action κ τ (aknsDeltaH1 κ τ).1 (aknsDeltaH1 κ τ).2
        (aknsNlsFlow κ τ).1 (aknsNlsFlow κ τ).2 :=
  ⟨(aknsJ1_aknsDeltaH2 κ τ).symm, isAknsJ2Action_aknsDeltaH1 hκ hτ⟩

/-- Bi-Hamiltonian identity `u_{t,2} = J₁ δ H₃ = J₂ δ H₂` for the MKdV flow (eq. (224)). -/
theorem aknsBiHamiltonian_mkdv {κ τ : ℝ → ℝ}
    (hκ : ContDiff ℝ 3 κ) (hτ : ContDiff ℝ 3 τ) :
    aknsMkdvFlow κ τ = aknsJ1 (aknsDeltaH3 κ τ).1 (aknsDeltaH3 κ τ).2 ∧
      IsAknsJ2Action κ τ (aknsDeltaH2 κ τ).1 (aknsDeltaH2 κ τ).2
        (aknsMkdvFlow κ τ).1 (aknsMkdvFlow κ τ).2 :=
  ⟨(aknsJ1_aknsDeltaH3 κ τ).symm, isAknsJ2Action_aknsDeltaH2 hκ hτ⟩

/-- Parametric derivative of `aknsHam1Density` along `(κt, τt)`. -/
noncomputable def aknsHam1VarDensity (κ τ κt τt : ℝ → ℝ) (s : ℝ) : ℝ :=
  κt s * deriv τ s + κ s * deriv τt s - τt s * deriv κ s - τ s * deriv κt s

theorem aknsHam1VarDensity_def : aknsHam1VarDensity = fun κ τ κt τt s ↦
    κt s * deriv τ s + κ s * deriv τt s - τt s * deriv κ s - τ s * deriv κt s := by rfl

@[simp, grind =]
theorem aknsHam1VarDensity_apply (κ τ κt τt : ℝ → ℝ) (s : ℝ) : aknsHam1VarDensity κ τ κt τt s =
    κt s * deriv τ s + κ s * deriv τt s - τt s * deriv κ s - τ s * deriv κt s := by rfl

/-- Integration-by-parts boundary primitive `κ τ_t - τ κ_t` for `aknsHam1`. -/
noncomputable def aknsHam1IbpBdry (κ τ κt τt : ℝ → ℝ) (s : ℝ) : ℝ := κ s * τt s - τ s * κt s

theorem aknsHam1IbpBdry_def : aknsHam1IbpBdry = fun κ τ κt τt s ↦ κ s * τt s - τ s * κt s := by rfl

@[simp, grind =]
theorem aknsHam1IbpBdry_apply (κ τ κt τt : ℝ → ℝ) (s : ℝ) :
    aknsHam1IbpBdry κ τ κt τt s = κ s * τt s - τ s * κt s := by rfl

/-- Parametric derivative of `aknsHam2Density` along `(κt, τt)`. -/
noncomputable def aknsHam2VarDensity (κ τ κt τt : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * deriv κt s * deriv τ s + 2 * deriv κ s * deriv τt s +
    2 * κ s * κt s * τ s ^ 2 + 2 * κ s ^ 2 * τ s * τt s

theorem aknsHam2VarDensity_def : aknsHam2VarDensity = fun κ τ κt τt s ↦
    2 * deriv κt s * deriv τ s + 2 * deriv κ s * deriv τt s +
      2 * κ s * κt s * τ s ^ 2 + 2 * κ s ^ 2 * τ s * τt s := by rfl

@[simp, grind =]
theorem aknsHam2VarDensity_apply (κ τ κt τt : ℝ → ℝ) (s : ℝ) : aknsHam2VarDensity κ τ κt τt s =
    2 * deriv κt s * deriv τ s + 2 * deriv κ s * deriv τt s +
      2 * κ s * κt s * τ s ^ 2 + 2 * κ s ^ 2 * τ s * τt s := by rfl

/-- Integration-by-parts boundary primitive `2 (τ_s κ_t + κ_s τ_t)` for `aknsHam2`. -/
noncomputable def aknsHam2IbpBdry (κ τ κt τt : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * (deriv τ s * κt s + deriv κ s * τt s)

theorem aknsHam2IbpBdry_def :
    aknsHam2IbpBdry = fun κ τ κt τt s ↦ 2 * (deriv τ s * κt s + deriv κ s * τt s) := by rfl

@[simp, grind =]
theorem aknsHam2IbpBdry_apply (κ τ κt τt : ℝ → ℝ) (s : ℝ) :
    aknsHam2IbpBdry κ τ κt τt s = 2 * (deriv τ s * κt s + deriv κ s * τt s) := by rfl

/-- Parametric derivative of `aknsHam3Density` along `(κt, τt)`. -/
noncomputable def aknsHam3VarDensity (κ τ κt τt : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv τt s * iteratedDeriv 2 κ s + deriv τ s * iteratedDeriv 2 κt s -
    deriv κt s * iteratedDeriv 2 τ s - deriv κ s * iteratedDeriv 2 τt s +
    (3 / 2 : ℝ) * ((κt s * τ s ^ 2 + 2 * κ s * τ s * τt s) * deriv κ s +
      κ s * τ s ^ 2 * deriv κt s -
      ((τt s * κ s ^ 2 + 2 * τ s * κ s * κt s) * deriv τ s + τ s * κ s ^ 2 * deriv τt s))

theorem aknsHam3VarDensity_def : aknsHam3VarDensity = fun κ τ κt τt s ↦
    deriv τt s * iteratedDeriv 2 κ s + deriv τ s * iteratedDeriv 2 κt s -
      deriv κt s * iteratedDeriv 2 τ s - deriv κ s * iteratedDeriv 2 τt s +
      (3 / 2 : ℝ) * ((κt s * τ s ^ 2 + 2 * κ s * τ s * τt s) * deriv κ s +
        κ s * τ s ^ 2 * deriv κt s - ((τt s * κ s ^ 2 +
          2 * τ s * κ s * κt s) * deriv τ s + τ s * κ s ^ 2 * deriv τt s)) := by rfl

@[simp, grind =]
theorem aknsHam3VarDensity_apply (κ τ κt τt : ℝ → ℝ) (s : ℝ) : aknsHam3VarDensity κ τ κt τt s =
    deriv τt s * iteratedDeriv 2 κ s + deriv τ s * iteratedDeriv 2 κt s -
      deriv κt s * iteratedDeriv 2 τ s - deriv κ s * iteratedDeriv 2 τt s +
      (3 / 2 : ℝ) * ((κt s * τ s ^ 2 + 2 * κ s * τ s * τt s) * deriv κ s +
        κ s * τ s ^ 2 * deriv κt s - ((τt s * κ s ^ 2 +
          2 * τ s * κ s * κt s) * deriv τ s + τ s * κ s ^ 2 * deriv τt s)) := by rfl

/-- Integration-by-parts boundary primitive for `aknsHam3`. -/
noncomputable def aknsHam3IbpBdry (κ τ κt τt : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv τ s * deriv κt s - 2 * iteratedDeriv 2 τ s * κt s -
    deriv κ s * deriv τt s + 2 * iteratedDeriv 2 κ s * τt s +
    (3 / 2 : ℝ) * (κ s * τ s ^ 2 * κt s - τ s * κ s ^ 2 * τt s)

theorem aknsHam3IbpBdry_def : aknsHam3IbpBdry = fun κ τ κt τt s ↦
    deriv τ s * deriv κt s - 2 * iteratedDeriv 2 τ s * κt s -
      deriv κ s * deriv τt s + 2 * iteratedDeriv 2 κ s * τt s +
      (3 / 2 : ℝ) * (κ s * τ s ^ 2 * κt s - τ s * κ s ^ 2 * τt s) := by rfl

@[simp, grind =]
theorem aknsHam3IbpBdry_apply (κ τ κt τt : ℝ → ℝ) (s : ℝ) : aknsHam3IbpBdry κ τ κt τt s =
    deriv τ s * deriv κt s - 2 * iteratedDeriv 2 τ s * κt s -
      deriv κ s * deriv τt s + 2 * iteratedDeriv 2 κ s * τt s +
      (3 / 2 : ℝ) * (κ s * τ s ^ 2 * κt s - τ s * κ s ^ 2 * τt s) := by rfl

private lemma cont_deriv1 {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (hn : 1 ≤ n) :
    Continuous (deriv f) := by
  rw [← iteratedDeriv_one]; exact hf.continuous_iteratedDeriv 1 (by exact_mod_cast hn)

private lemma hasDerivAt_deriv1 {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (hn : 2 ≤ n)
    (s : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
  simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hf (m := 1) (n := n) hn s

private lemma tendsto_bot_top_of_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := hf.isCompact.bddBelow; obtain ⟨M, hM⟩ := hf.isCompact.bddAbove
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_lt_atBot m] with x hx
    exact (image_eq_zero_of_notMem_tsupport (fun h ↦ absurd (hm h) (not_le_of_gt hx))).symm
  · filter_upwards [eventually_gt_atTop M] with x hx
    exact (image_eq_zero_of_notMem_tsupport (fun h ↦ absurd (hM h) (not_le_of_gt hx))).symm

private lemma hasDerivAt_half_integral_of_ibp {F F' : ℝ → ℝ → ℝ} {V P : ℝ → ℝ} {t₀ : ℝ}
    {sSet : Set ℝ} (hs : sSet ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume) (hF_int : Integrable (F t₀))
    (hF'_meas : AEStronglyMeasurable (F' t₀) volume)
    {bound : ℝ → ℝ} (hbound_int : Integrable bound)
    (hbound : ∀ s, ∀ t ∈ sSet, ‖F' t s‖ ≤ bound s)
    (hdiff : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ F r s) (F' t s) t)
    (hV_int : Integrable V) (hP_deriv : ∀ s, HasDerivAt P (F' t₀ s - 2 * V s) s)
    (hP_bot : Tendsto P atBot (𝓝 0)) (hP_top : Tendsto P atTop (𝓝 0)) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∫ s, F t s) (∫ s, V s) t₀ := by
  have ⟨hF'_int, hI⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas (Eventually.of_forall hbound) hbound_int (Eventually.of_forall hdiff)
  have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hP_deriv
    (hF'_int.sub (hV_int.const_mul 2)) hP_bot hP_top
  rw [integral_sub hF'_int (hV_int.const_mul 2), integral_const_mul, sub_zero, sub_eq_zero]
    at hzero
  convert hI.const_mul (1 / 2 : ℝ) using 1; linarith

/-- Parametric time-derivative and variational identity for `aknsHam1`. -/
theorem hasDerivAt_aknsHam1 {κ τ κt τt : ℝ → ℝ → ℝ} {t₀ : ℝ} {sSet : Set ℝ} (hs : sSet ∈ 𝓝 t₀)
    (hκt : ∀ s, ∀ t ∈ sSet, HasDerivAt (κ s) (κt s t) t)
    (hτt : ∀ s, ∀ t ∈ sSet, HasDerivAt (τ s) (τt s t) t)
    (hκst : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (fun r ↦ deriv (fun u ↦ κ u r) s) (deriv (fun u ↦ κt u t) s) t)
    (hτst : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (fun r ↦ deriv (fun u ↦ τ u r) s) (deriv (fun u ↦ τt u t) s) t)
    (hκs : ContDiff ℝ 1 (fun s ↦ κ s t₀)) (hτs : ContDiff ℝ 1 (fun s ↦ τ s t₀))
    (hκts : ContDiff ℝ 1 (fun s ↦ κt s t₀)) (hτts : ContDiff ℝ 1 (fun s ↦ τt s t₀))
    (hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam1Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF_int : Integrable (aknsHam1Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {bound : ℝ → ℝ} (hbound_int : Integrable bound)
    (hbound : ∀ s, ∀ t ∈ sSet, ‖aknsHam1VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (fun u ↦ κt u t) (fun u ↦ τt u t) s‖ ≤ bound s)
    (hV_int : Integrable (fun s ↦
      (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
      (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀))
    (hP_bot : Tendsto (aknsHam1IbpBdry (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)
      (fun u ↦ κt u t₀) (fun u ↦ τt u t₀)) atBot (𝓝 0))
    (hP_top : Tendsto (aknsHam1IbpBdry (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)
      (fun u ↦ κt u t₀) (fun u ↦ τt u t₀)) atTop (𝓝 0)) :
    HasDerivAt (fun t ↦ aknsHam1 (fun s ↦ κ s t) (fun s ↦ τ s t))
      (∫ s, (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
        (aknsDeltaH1 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀) t₀ := by
  have := hκs.continuous; have := hτs.continuous; have := hκts.continuous; have := hτts.continuous
  have := cont_deriv1 hκs le_rfl; have := cont_deriv1 hτs le_rfl
  have := cont_deriv1 hκts le_rfl; have := cont_deriv1 hτts le_rfl
  have hF'_meas : AEStronglyMeasurable (aknsHam1VarDensity (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)
      (fun u ↦ κt u t₀) (fun u ↦ τt u t₀)) volume := by
    simp only [aknsHam1VarDensity_def]; exact (by fun_prop : Continuous _).aestronglyMeasurable
  refine hasDerivAt_half_integral_of_ibp hs hF_meas hF_int hF'_meas hbound_int hbound
    (fun s t ht ↦ ?_) hV_int (fun s ↦ ?_) hP_bot hP_top
  · have hd := ((hκt s t ht).mul (hτst s t ht)).sub ((hτt s t ht).mul (hκst s t ht))
    simp only [aknsHam1Density_def, aknsHam1VarDensity_apply]; convert hd using 1; ring
  · have hd := ((hκs.differentiable (by norm_num) s).hasDerivAt.mul
      (hτts.differentiable (by norm_num) s).hasDerivAt).sub
      ((hτs.differentiable (by norm_num) s).hasDerivAt.mul
        (hκts.differentiable (by norm_num) s).hasDerivAt)
    simp only [aknsHam1IbpBdry_def, aknsHam1VarDensity_apply, aknsDeltaH1_apply]
    convert hd using 1; ring

/-- Parametric time-derivative and variational identity for `aknsHam2`. -/
theorem hasDerivAt_aknsHam2 {κ τ κt τt : ℝ → ℝ → ℝ} {t₀ : ℝ} {sSet : Set ℝ} (hs : sSet ∈ 𝓝 t₀)
    (hκt : ∀ s, ∀ t ∈ sSet, HasDerivAt (κ s) (κt s t) t)
    (hτt : ∀ s, ∀ t ∈ sSet, HasDerivAt (τ s) (τt s t) t)
    (hκst : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (fun r ↦ deriv (fun u ↦ κ u r) s) (deriv (fun u ↦ κt u t) s) t)
    (hτst : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (fun r ↦ deriv (fun u ↦ τ u r) s) (deriv (fun u ↦ τt u t) s) t)
    (hκs : ContDiff ℝ 2 (fun s ↦ κ s t₀)) (hτs : ContDiff ℝ 2 (fun s ↦ τ s t₀))
    (hκts : ContDiff ℝ 1 (fun s ↦ κt s t₀)) (hτts : ContDiff ℝ 1 (fun s ↦ τt s t₀))
    (hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam2Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF_int : Integrable (aknsHam2Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {bound : ℝ → ℝ} (hbound_int : Integrable bound)
    (hbound : ∀ s, ∀ t ∈ sSet, ‖aknsHam2VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (fun u ↦ κt u t) (fun u ↦ τt u t) s‖ ≤ bound s)
    (hV_int : Integrable (fun s ↦
      (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
      (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀))
    (hP_bot : Tendsto (aknsHam2IbpBdry (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)
      (fun u ↦ κt u t₀) (fun u ↦ τt u t₀)) atBot (𝓝 0))
    (hP_top : Tendsto (aknsHam2IbpBdry (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)
      (fun u ↦ κt u t₀) (fun u ↦ τt u t₀)) atTop (𝓝 0)) :
    HasDerivAt (fun t ↦ aknsHam2 (fun s ↦ κ s t) (fun s ↦ τ s t))
      (∫ s, (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
        (aknsDeltaH2 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀) t₀ := by
  have := hκs.continuous; have := hτs.continuous; have := hκts.continuous; have := hτts.continuous
  have := cont_deriv1 hκs (by norm_num); have := cont_deriv1 hτs (by norm_num)
  have := cont_deriv1 hκts le_rfl; have := cont_deriv1 hτts le_rfl
  have hF'_meas : AEStronglyMeasurable (aknsHam2VarDensity (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)
      (fun u ↦ κt u t₀) (fun u ↦ τt u t₀)) volume := by
    simp only [aknsHam2VarDensity_def]; exact (by fun_prop : Continuous _).aestronglyMeasurable
  refine hasDerivAt_half_integral_of_ibp hs hF_meas hF_int hF'_meas hbound_int hbound
    (fun s t ht ↦ ?_) hV_int (fun s ↦ ?_) hP_bot hP_top
  · have hd := (((hκst s t ht).const_mul 2).mul (hτst s t ht)).add
      (((hκt s t ht).pow 2).mul ((hτt s t ht).pow 2))
    simp only [aknsHam2Density_def, aknsHam2VarDensity_apply]
    convert hd using 1; simp only [Pi.pow_apply]; ring
  · have hd := (((hasDerivAt_deriv1 hτs le_rfl s).mul
      (hκts.differentiable (by norm_num) s).hasDerivAt).add ((hasDerivAt_deriv1 hκs le_rfl s).mul
        (hτts.differentiable (by norm_num) s).hasDerivAt)).const_mul 2
    simp only [aknsHam2IbpBdry_def, aknsHam2VarDensity_apply, aknsDeltaH2_apply]
    convert hd using 1; ring

/-- Parametric time-derivative and variational identity for `aknsHam3`. -/
theorem hasDerivAt_aknsHam3 {κ τ κt τt : ℝ → ℝ → ℝ} {t₀ : ℝ} {sSet : Set ℝ} (hs : sSet ∈ 𝓝 t₀)
    (hκt : ∀ s, ∀ t ∈ sSet, HasDerivAt (κ s) (κt s t) t)
    (hτt : ∀ s, ∀ t ∈ sSet, HasDerivAt (τ s) (τt s t) t)
    (hκst : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (fun r ↦ deriv (fun u ↦ κ u r) s) (deriv (fun u ↦ κt u t) s) t)
    (hτst : ∀ s, ∀ t ∈ sSet,
      HasDerivAt (fun r ↦ deriv (fun u ↦ τ u r) s) (deriv (fun u ↦ τt u t) s) t)
    (hκsst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ κ u r) s)
      (iteratedDeriv 2 (fun u ↦ κt u t) s) t)
    (hτsst : ∀ s, ∀ t ∈ sSet, HasDerivAt (fun r ↦ iteratedDeriv 2 (fun u ↦ τ u r) s)
      (iteratedDeriv 2 (fun u ↦ τt u t) s) t)
    (hκs : ContDiff ℝ 3 (fun s ↦ κ s t₀)) (hτs : ContDiff ℝ 3 (fun s ↦ τ s t₀))
    (hκts : ContDiff ℝ 2 (fun s ↦ κt s t₀)) (hτts : ContDiff ℝ 2 (fun s ↦ τt s t₀))
    (hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (aknsHam3Density (fun u ↦ κ u t) (fun u ↦ τ u t)) volume)
    (hF_int : Integrable (aknsHam3Density (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)))
    {bound : ℝ → ℝ} (hbound_int : Integrable bound)
    (hbound : ∀ s, ∀ t ∈ sSet, ‖aknsHam3VarDensity (fun u ↦ κ u t) (fun u ↦ τ u t)
      (fun u ↦ κt u t) (fun u ↦ τt u t) s‖ ≤ bound s)
    (hV_int : Integrable (fun s ↦
      (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
      (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀))
    (hP_bot : Tendsto (aknsHam3IbpBdry (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)
      (fun u ↦ κt u t₀) (fun u ↦ τt u t₀)) atBot (𝓝 0))
    (hP_top : Tendsto (aknsHam3IbpBdry (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)
      (fun u ↦ κt u t₀) (fun u ↦ τt u t₀)) atTop (𝓝 0)) :
    HasDerivAt (fun t ↦ aknsHam3 (fun s ↦ κ s t) (fun s ↦ τ s t))
      (∫ s, (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).1 s * κt s t₀ +
        (aknsDeltaH3 (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)).2 s * τt s t₀) t₀ := by
  have := hκs.continuous; have := hτs.continuous; have := hκts.continuous; have := hτts.continuous
  have := cont_deriv1 hκs (by norm_num); have := cont_deriv1 hτs (by norm_num)
  have := cont_deriv1 hκts (by norm_num); have := cont_deriv1 hτts (by norm_num)
  have := hκs.continuous_iteratedDeriv 2 (by norm_num)
  have := hτs.continuous_iteratedDeriv 2 (by norm_num)
  have := hκts.continuous_iteratedDeriv 2 le_rfl; have := hτts.continuous_iteratedDeriv 2 le_rfl
  have hF'_meas : AEStronglyMeasurable (aknsHam3VarDensity (fun u ↦ κ u t₀) (fun u ↦ τ u t₀)
      (fun u ↦ κt u t₀) (fun u ↦ τt u t₀)) volume := by
    simp only [aknsHam3VarDensity_def]; exact (by fun_prop : Continuous _).aestronglyMeasurable
  refine hasDerivAt_half_integral_of_ibp hs hF_meas hF_int hF'_meas hbound_int hbound
    (fun s t ht ↦ ?_) hV_int (fun s ↦ ?_) hP_bot hP_top
  · have hd := (((hτst s t ht).mul (hκsst s t ht)).sub ((hκst s t ht).mul (hτsst s t ht))).add
      (((((hκt s t ht).mul ((hτt s t ht).pow 2)).mul (hκst s t ht)).sub
        (((hτt s t ht).mul ((hκt s t ht).pow 2)).mul (hτst s t ht))).const_mul (3 / 2 : ℝ))
    simp only [aknsHam3Density_def, aknsHam3VarDensity_apply]
    convert hd using 1; simp only [Pi.mul_apply, Pi.pow_apply]; ring
  · have hdκ := (hκs.differentiable (by norm_num) s).hasDerivAt
    have hdτ := (hτs.differentiable (by norm_num) s).hasDerivAt
    have hdκt := (hκts.differentiable (by norm_num) s).hasDerivAt
    have hdτt := (hτts.differentiable (by norm_num) s).hasDerivAt
    have hd := ((((hasDerivAt_deriv1 hτs (by norm_num) s).mul
      (hasDerivAt_deriv1 hκts (by norm_num) s)).sub (((hasDerivAt_iteratedDeriv hτs (m := 2)
        (n := 3) (by norm_num) s).const_mul 2).mul hdκt)).sub
      ((hasDerivAt_deriv1 hκs (by norm_num) s).mul
        (hasDerivAt_deriv1 hτts (by norm_num) s))).add (((hasDerivAt_iteratedDeriv hκs (m := 2)
          (n := 3) (by norm_num) s).const_mul 2).mul hdτt) |>.add
      (((((hdκ.mul (hdτ.pow 2)).mul hdκt).sub ((hdτ.mul (hdκ.pow 2)).mul hdτt))).const_mul
        (3 / 2 : ℝ))
    simp only [aknsHam3IbpBdry_def, aknsHam3VarDensity_apply, aknsDeltaH3_apply]
    convert hd using 1; simp only [Pi.mul_apply, Pi.pow_apply]; ring

private lemma hcs_of_vanish_derivs {η₁ η₂ f : ℝ → ℝ} (hs₁ : HasCompactSupport η₁)
    (hs₂ : HasCompactSupport η₂)
    (hf : ∀ s, η₁ s = 0 → η₂ s = 0 → deriv η₁ s = 0 → deriv η₂ s = 0 →
      iteratedDeriv 2 η₁ s = 0 → iteratedDeriv 2 η₂ s = 0 → f s = 0) : HasCompactSupport f :=
  .intro (hs₁.isCompact.union hs₂.isCompact) fun s h ↦ by
    simp only [mem_union, not_or] at h
    have h0 : ∀ {g : ℝ → ℝ}, s ∉ tsupport g → ∀ k, iteratedDeriv k g s = 0 := fun {g} hg k ↦ by
      have hev : g =ᶠ[𝓝 s] fun _ ↦ 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport (f := g)).isOpen_compl.mem_nhds hg)
          fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
      simpa [iteratedDeriv_const] using hev.iteratedDeriv_eq k
    exact hf s (by simpa using h0 h.1 0) (by simpa using h0 h.2 0)
      (by simpa [iteratedDeriv_one] using h0 h.1 1)
      (by simpa [iteratedDeriv_one] using h0 h.2 1) (h0 h.1 2) (h0 h.2 2)

private lemma int_hcs_vanish {η₁ η₂ f : ℝ → ℝ} (hc : Continuous f)
    (hs₁ : HasCompactSupport η₁) (hs₂ : HasCompactSupport η₂)
    (hf : ∀ s, η₁ s = 0 → η₂ s = 0 → deriv η₁ s = 0 → deriv η₂ s = 0 →
      iteratedDeriv 2 η₁ s = 0 → iteratedDeriv 2 η₂ s = 0 → f s = 0) : Integrable f :=
  hc.integrable_of_hasCompactSupport (hcs_of_vanish_derivs hs₁ hs₂ hf)

private lemma hasDerivAt_lin_param (a b ε : ℝ) : HasDerivAt (fun r ↦ a + r * b) b ε := by
  rw [show (fun r : ℝ ↦ a + r * b) = fun r ↦ a + b * r from funext fun r ↦ by ring]
  simpa using ((hasDerivAt_id ε).const_mul b).const_add a

private lemma deriv_add_cmul {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (ε s : ℝ) : deriv (fun u ↦ f u + ε * g u) s = deriv f s + ε * deriv g s :=
  ((hf.differentiable (by norm_num) s).hasDerivAt.add
    ((hg.differentiable (by norm_num) s).hasDerivAt.const_mul ε)).deriv

private lemma iter2_add_cmul {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ε s : ℝ) :
    iteratedDeriv 2 (fun u ↦ f u + ε * g u) s = iteratedDeriv 2 f s + ε * iteratedDeriv 2 g s := by
  have h1 : deriv (fun u ↦ f u + ε * g u) = fun u ↦ deriv f u + ε * deriv g u :=
    funext (deriv_add_cmul (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) ε)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1,
    deriv_add_cmul (hf.deriv' (n := 1)) (hg.deriv' (n := 1)) ε s]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]

private lemma abs_add_mul_le (a b ε : ℝ) (hε : |ε| ≤ 1) : |a + ε * b| ≤ |a| + |b| :=
  (abs_add_le a (ε * b)).trans (by rw [abs_mul]; linarith [mul_le_of_le_one_left (abs_nonneg b) hε])

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_sub4_le (a b c d : ℝ) : |a + b - c - d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_sub (a + b - c) d, abs_sub (a + b) c, abs_add_le a b]

private lemma abs_ham3_var_le (k0 t0 k1 t1 k2 t2 e1 e2 de1 de2 d2e1 d2e2 ε : ℝ)
    (hε : |ε| ≤ 1) :
    |de2 * (k2 + ε * d2e1) + (t1 + ε * de2) * d2e1 - de1 * (t2 + ε * d2e2) -
      (k1 + ε * de1) * d2e2 + (3 / 2 : ℝ) *
      (((e1 * (t0 + ε * e2) ^ 2 + 2 * (k0 + ε * e1) * (t0 + ε * e2) * e2) * (k1 + ε * de1) +
        (k0 + ε * e1) * (t0 + ε * e2) ^ 2 * de1) -
      ((e2 * (k0 + ε * e1) ^ 2 + 2 * (t0 + ε * e2) * (k0 + ε * e1) * e1) * (t1 + ε * de2) +
        (t0 + ε * e2) * (k0 + ε * e1) ^ 2 * de2))| ≤
    |de2| * (|k2| + |d2e1|) + (|t1| + |de2|) * |d2e1| +
      |de1| * (|t2| + |d2e2|) + (|k1| + |de1|) * |d2e2| +
    (3 / 2 : ℝ) * (((|e1| * (|t0| + |e2|) ^ 2 + 2 * (|k0| + |e1|) * (|t0| + |e2|) * |e2|) *
      (|k1| + |de1|) + (|k0| + |e1|) * (|t0| + |e2|) ^ 2 * |de1|) +
      ((|e2| * (|k0| + |e1|) ^ 2 + 2 * (|t0| + |e2|) * (|k0| + |e1|) * |e1|) *
        (|t1| + |de2|) + (|t0| + |e2|) * (|k0| + |e1|) ^ 2 * |de2|)) := by
  have htri : ∀ x y z w : ℝ, |(3 / 2 : ℝ) * (x + y - (z + w))| ≤
      (3 / 2 : ℝ) * (|x| + |y| + (|z| + |w|)) := fun x y z w ↦ by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (abs_add_le x y) (abs_add_le z w))) (by norm_num)
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub4_le _ _ _ _) (htri _ _ _ _))).trans ?_
  have := abs_add_mul_le k0 e1 ε hε; have := abs_add_mul_le t0 e2 ε hε
  have := abs_add_mul_le k1 de1 ε hε; have := abs_add_mul_le t1 de2 ε hε
  have := abs_add_mul_le k2 d2e1 ε hε; have := abs_add_mul_le t2 d2e2 ε hε
  have ha1 : |e1 * (t0 + ε * e2) ^ 2 + 2 * (k0 + ε * e1) * (t0 + ε * e2) * e2| ≤
      |e1| * (|t0| + |e2|) ^ 2 + 2 * (|k0| + |e1|) * (|t0| + |e2|) * |e2| := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; gcongr
  have ha2 : |e2 * (k0 + ε * e1) ^ 2 + 2 * (t0 + ε * e2) * (k0 + ε * e1) * e1| ≤
      |e2| * (|k0| + |e1|) ^ 2 + 2 * (|t0| + |e2|) * (|k0| + |e1|) * |e1| := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; gcongr
  simp only [abs_mul, abs_pow]; gcongr

/-- Gâteaux first variation of `aknsHam1` for smooth compactly supported variations `(η₁, η₂)`. -/
theorem aknsHam1_firstVariation {κ τ η₁ η₂ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) (hτ : ContDiff ℝ 1 τ)
    (hη₁ : ContDiff ℝ 1 η₁) (hη₂ : ContDiff ℝ 1 η₂) (hs₁ : HasCompactSupport η₁)
    (hs₂ : HasCompactSupport η₂) (hint : Integrable (aknsHam1Density κ τ)) :
    HasDerivAt (fun ε ↦ aknsHam1 (fun s ↦ κ s + ε * η₁ s) (fun s ↦ τ s + ε * η₂ s))
      (∫ s : ℝ, (aknsDeltaH1 κ τ).1 s * η₁ s + (aknsDeltaH1 κ τ).2 s * η₂ s) 0 := by
  have := hκ.continuous; have := hτ.continuous; have := hη₁.continuous; have := hη₂.continuous
  have := cont_deriv1 hκ le_rfl; have := cont_deriv1 hτ le_rfl
  have := cont_deriv1 hη₁ le_rfl; have := cont_deriv1 hη₂ le_rfl
  let b : ℝ → ℝ := fun s ↦ |η₁ s| * (|deriv τ s| + |deriv η₂ s|) +
    (|κ s| + |η₁ s|) * |deriv η₂ s| + |η₂ s| * (|deriv κ s| + |deriv η₁ s|) +
    (|τ s| + |η₂ s|) * |deriv η₁ s|
  have hb_int : Integrable b := int_hcs_vanish (by dsimp only [b]; fun_prop) hs₁ hs₂
    fun s a1 a2 d1 d2 _ _ ↦ by simp [b, a1, a2, d1, d2]
  have hV_int :
      Integrable (fun s ↦ (aknsDeltaH1 κ τ).1 s * η₁ s + (aknsDeltaH1 κ τ).2 s * η₂ s) :=
    int_hcs_vanish (by simp only [aknsDeltaH1_apply]; fun_prop) hs₁ hs₂
      fun s a1 a2 _ _ _ _ ↦ by simp [aknsDeltaH1_apply, a1, a2]
  have hP := tendsto_bot_top_of_hasCompactSupport (hcs_of_vanish_derivs
    (f := aknsHam1IbpBdry κ τ η₁ η₂) hs₁ hs₂ fun s a1 a2 _ _ _ _ ↦ by
      simp [aknsHam1IbpBdry_apply, a1, a2])
  simpa using hasDerivAt_aknsHam1 (κ := fun s ε ↦ κ s + ε * η₁ s)
    (τ := fun s ε ↦ τ s + ε * η₂ s) (κt := fun s _ ↦ η₁ s) (τt := fun s _ ↦ η₂ s)
    (t₀ := 0) (sSet := Ioo (-1) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (fun s ε _ ↦ hasDerivAt_lin_param (κ s) (η₁ s) ε)
    (fun s ε _ ↦ hasDerivAt_lin_param (τ s) (η₂ s) ε)
    (fun s ε _ ↦ by simp_rw [deriv_add_cmul hκ hη₁]; exact hasDerivAt_lin_param _ _ ε)
    (fun s ε _ ↦ by simp_rw [deriv_add_cmul hτ hη₂]; exact hasDerivAt_lin_param _ _ ε)
    (by simpa using hκ) (by simpa using hτ) hη₁ hη₂ (Eventually.of_forall fun ε ↦ by
      have := cont_deriv1 (hκ.add (hη₁.const_smul ε)) le_rfl
      have := cont_deriv1 (hτ.add (hη₂.const_smul ε)) le_rfl
      simp only [aknsHam1Density_def]; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (by simpa using hint) hb_int (fun s ε hε ↦ by
      have hε1 : |ε| ≤ 1 := abs_le.mpr ⟨le_of_lt hε.1, le_of_lt hε.2⟩
      simp only [aknsHam1VarDensity_apply, deriv_add_cmul hκ hη₁, deriv_add_cmul hτ hη₂,
        Real.norm_eq_abs]
      refine (abs_sub4_le _ _ _ _).trans ?_; dsimp only [b]; simp only [abs_mul]
      have := abs_add_mul_le (deriv τ s) (deriv η₂ s) ε hε1
      have := abs_add_mul_le (κ s) (η₁ s) ε hε1
      have := abs_add_mul_le (deriv κ s) (deriv η₁ s) ε hε1
      have := abs_add_mul_le (τ s) (η₂ s) ε hε1; gcongr)
    (by simpa using hV_int) (by simpa using hP.1) (by simpa using hP.2)

/-- Gâteaux first variation of `aknsHam2` for smooth compactly supported variations `(η₁, η₂)`. -/
theorem aknsHam2_firstVariation {κ τ η₁ η₂ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ) (hτ : ContDiff ℝ 2 τ)
    (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂) (hs₁ : HasCompactSupport η₁)
    (hs₂ : HasCompactSupport η₂) (hint : Integrable (aknsHam2Density κ τ)) :
    HasDerivAt (fun ε ↦ aknsHam2 (fun s ↦ κ s + ε * η₁ s) (fun s ↦ τ s + ε * η₂ s))
      (∫ s : ℝ, (aknsDeltaH2 κ τ).1 s * η₁ s + (aknsDeltaH2 κ τ).2 s * η₂ s) 0 := by
  have hκ1 := hκ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hτ1 := hτ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hη₁1 := hη₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hη₂1 := hη₂.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have := hκ.continuous; have := hτ.continuous; have := hη₁.continuous; have := hη₂.continuous
  have := cont_deriv1 hκ1 le_rfl; have := cont_deriv1 hτ1 le_rfl
  have := cont_deriv1 hη₁1 le_rfl; have := cont_deriv1 hη₂1 le_rfl
  have := hκ.continuous_iteratedDeriv 2 le_rfl; have := hτ.continuous_iteratedDeriv 2 le_rfl
  let b : ℝ → ℝ := fun s ↦ 2 * |deriv η₁ s| * (|deriv τ s| + |deriv η₂ s|) +
    2 * (|deriv κ s| + |deriv η₁ s|) * |deriv η₂ s| +
    2 * (|κ s| + |η₁ s|) * |η₁ s| * (|τ s| + |η₂ s|) ^ 2 +
    2 * (|κ s| + |η₁ s|) ^ 2 * (|τ s| + |η₂ s|) * |η₂ s|
  have hb_int : Integrable b := int_hcs_vanish (by dsimp only [b]; fun_prop) hs₁ hs₂
    fun s a1 a2 d1 d2 _ _ ↦ by simp [b, a1, a2, d1, d2]
  have hV_int :
      Integrable (fun s ↦ (aknsDeltaH2 κ τ).1 s * η₁ s + (aknsDeltaH2 κ τ).2 s * η₂ s) :=
    int_hcs_vanish (by simp only [aknsDeltaH2_apply]; fun_prop) hs₁ hs₂
      fun s a1 a2 _ _ _ _ ↦ by simp [aknsDeltaH2_apply, a1, a2]
  have hP := tendsto_bot_top_of_hasCompactSupport (hcs_of_vanish_derivs
    (f := aknsHam2IbpBdry κ τ η₁ η₂) hs₁ hs₂ fun s a1 a2 _ _ _ _ ↦ by
      simp [aknsHam2IbpBdry_apply, a1, a2])
  simpa using hasDerivAt_aknsHam2 (κ := fun s ε ↦ κ s + ε * η₁ s)
    (τ := fun s ε ↦ τ s + ε * η₂ s) (κt := fun s _ ↦ η₁ s) (τt := fun s _ ↦ η₂ s)
    (t₀ := 0) (sSet := Ioo (-1) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (fun s ε _ ↦ hasDerivAt_lin_param (κ s) (η₁ s) ε)
    (fun s ε _ ↦ hasDerivAt_lin_param (τ s) (η₂ s) ε)
    (fun s ε _ ↦ by simp_rw [deriv_add_cmul hκ1 hη₁1]; exact hasDerivAt_lin_param _ _ ε)
    (fun s ε _ ↦ by simp_rw [deriv_add_cmul hτ1 hη₂1]; exact hasDerivAt_lin_param _ _ ε)
    (by simpa using hκ) (by simpa using hτ) hη₁1 hη₂1 (Eventually.of_forall fun ε ↦ by
      have := cont_deriv1 (hκ1.add (hη₁1.const_smul ε)) le_rfl
      have := cont_deriv1 (hτ1.add (hη₂1.const_smul ε)) le_rfl
      simp only [aknsHam2Density_def]; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (by simpa using hint) hb_int (fun s ε hε ↦ by
      have hε1 : |ε| ≤ 1 := abs_le.mpr ⟨le_of_lt hε.1, le_of_lt hε.2⟩
      simp only [aknsHam2VarDensity_apply, deriv_add_cmul hκ1 hη₁1, deriv_add_cmul hτ1 hη₂1,
        Real.norm_eq_abs]
      refine (abs_add4_le _ _ _ _).trans ?_
      dsimp only [b]; simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have := abs_add_mul_le (deriv τ s) (deriv η₂ s) ε hε1
      have := abs_add_mul_le (deriv κ s) (deriv η₁ s) ε hε1
      have := abs_add_mul_le (κ s) (η₁ s) ε hε1
      have := abs_add_mul_le (τ s) (η₂ s) ε hε1; gcongr)
    (by simpa using hV_int) (by simpa using hP.1) (by simpa using hP.2)

/-- Gâteaux first variation of `aknsHam3` for smooth compactly supported variations `(η₁, η₂)`. -/
theorem aknsHam3_firstVariation {κ τ η₁ η₂ : ℝ → ℝ} (hκ : ContDiff ℝ 3 κ) (hτ : ContDiff ℝ 3 τ)
    (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂) (hs₁ : HasCompactSupport η₁)
    (hs₂ : HasCompactSupport η₂) (hint : Integrable (aknsHam3Density κ τ)) :
    HasDerivAt (fun ε ↦ aknsHam3 (fun s ↦ κ s + ε * η₁ s) (fun s ↦ τ s + ε * η₂ s))
      (∫ s : ℝ, (aknsDeltaH3 κ τ).1 s * η₁ s + (aknsDeltaH3 κ τ).2 s * η₂ s) 0 := by
  have hκ2 := hκ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hτ2 := hτ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hκ1 := hκ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hτ1 := hτ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hη₁1 := hη₁.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hη₂1 := hη₂.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have := hκ.continuous; have := hτ.continuous; have := hη₁.continuous; have := hη₂.continuous
  have := cont_deriv1 hκ1 le_rfl; have := cont_deriv1 hτ1 le_rfl
  have := cont_deriv1 hη₁1 le_rfl; have := cont_deriv1 hη₂1 le_rfl
  have := hκ2.continuous_iteratedDeriv 2 le_rfl; have := hτ2.continuous_iteratedDeriv 2 le_rfl
  have := hη₁.continuous_iteratedDeriv 2 le_rfl; have := hη₂.continuous_iteratedDeriv 2 le_rfl
  have := hκ.continuous_iteratedDeriv 3 le_rfl; have := hτ.continuous_iteratedDeriv 3 le_rfl
  let K0 := fun s ↦ |κ s| + |η₁ s|; let T0 := fun s ↦ |τ s| + |η₂ s|
  let K1 := fun s ↦ |deriv κ s| + |deriv η₁ s|; let T1 := fun s ↦ |deriv τ s| + |deriv η₂ s|
  let b : ℝ → ℝ := fun s ↦
    |deriv η₂ s| * (|iteratedDeriv 2 κ s| + |iteratedDeriv 2 η₁ s|) +
      T1 s * |iteratedDeriv 2 η₁ s| +
      |deriv η₁ s| * (|iteratedDeriv 2 τ s| + |iteratedDeriv 2 η₂ s|) +
      K1 s * |iteratedDeriv 2 η₂ s| + (3 / 2 : ℝ) * (((|η₁ s| * T0 s ^ 2 +
        2 * K0 s * T0 s * |η₂ s|) * K1 s + K0 s * T0 s ^ 2 * |deriv η₁ s|) +
      ((|η₂ s| * K0 s ^ 2 + 2 * T0 s * K0 s * |η₁ s|) * T1 s +
        T0 s * K0 s ^ 2 * |deriv η₂ s|))
  have hb_int : Integrable b :=
    int_hcs_vanish (by dsimp only [K0, T0, K1, T1, b]; fun_prop) hs₁ hs₂
      fun s a1 a2 d1 d2 dd1 dd2 ↦ by simp [b, K0, T0, K1, T1, a1, a2, d1, d2, dd1, dd2]
  have hV_int :
      Integrable (fun s ↦ (aknsDeltaH3 κ τ).1 s * η₁ s + (aknsDeltaH3 κ τ).2 s * η₂ s) :=
    int_hcs_vanish (by simp only [aknsDeltaH3_apply]; fun_prop) hs₁ hs₂
      fun s a1 a2 _ _ _ _ ↦ by simp [aknsDeltaH3_apply, a1, a2]
  have hP := tendsto_bot_top_of_hasCompactSupport (hcs_of_vanish_derivs
    (f := aknsHam3IbpBdry κ τ η₁ η₂) hs₁ hs₂ fun s a1 a2 d1 d2 _ _ ↦ by
      simp [aknsHam3IbpBdry_apply, a1, a2, d1, d2])
  simpa using hasDerivAt_aknsHam3 (κ := fun s ε ↦ κ s + ε * η₁ s)
    (τ := fun s ε ↦ τ s + ε * η₂ s) (κt := fun s _ ↦ η₁ s) (τt := fun s _ ↦ η₂ s)
    (t₀ := 0) (sSet := Ioo (-1) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (fun s ε _ ↦ hasDerivAt_lin_param (κ s) (η₁ s) ε)
    (fun s ε _ ↦ hasDerivAt_lin_param (τ s) (η₂ s) ε)
    (fun s ε _ ↦ by simp_rw [deriv_add_cmul hκ1 hη₁1]; exact hasDerivAt_lin_param _ _ ε)
    (fun s ε _ ↦ by simp_rw [deriv_add_cmul hτ1 hη₂1]; exact hasDerivAt_lin_param _ _ ε)
    (fun s ε _ ↦ by simp_rw [iter2_add_cmul hκ2 hη₁]; exact hasDerivAt_lin_param _ _ ε)
    (fun s ε _ ↦ by simp_rw [iter2_add_cmul hτ2 hη₂]; exact hasDerivAt_lin_param _ _ ε)
    (by simpa using hκ) (by simpa using hτ) hη₁ hη₂ (Eventually.of_forall fun ε ↦ by
      have h1 := hκ2.add (hη₁.const_smul ε); have h2 := hτ2.add (hη₂.const_smul ε)
      have := cont_deriv1 (h1.of_le (by norm_num)) le_rfl
      have := cont_deriv1 (h2.of_le (by norm_num)) le_rfl
      have := h1.continuous_iteratedDeriv 2 le_rfl; have := h2.continuous_iteratedDeriv 2 le_rfl
      simp only [aknsHam3Density_def]; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (by simpa using hint) hb_int (fun s ε hε ↦ by
      simp only [aknsHam3VarDensity_apply, deriv_add_cmul hκ1 hη₁1, deriv_add_cmul hτ1 hη₂1,
        iter2_add_cmul hκ2 hη₁, iter2_add_cmul hτ2 hη₂, Real.norm_eq_abs]
      exact abs_ham3_var_le _ _ _ _ _ _ _ _ _ _ _ _ ε
        (abs_le.mpr ⟨le_of_lt hε.1, le_of_lt hε.2⟩))
    (by simpa using hV_int) (by simpa using hP.1) (by simpa using hP.2)

end HamiltoniansAndVariations

end Papers.arxiv_2401_12841

