module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19499.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Conformal Factor ODE Classification

Formalization of the Section 3 conformal factor ODE lemma of Seher Kaya and Rafael López,
*On intrinsic rotational surfaces in the Lorentz-Minkowski space* (`arXiv:2411.19499v1`),
classifying
all positive `C²` solutions to `ρ ρ'' - (ρ')² + ε e^{4au} = 0` (`ε ∈ {1, -1}`) on any nonempty
connected open interval `I ⊆ ℝ`.

## Main declarations

- `IsConformalFactorODESolOn`, `paperConformalFactor`.
- Smoothness, derivative formulas, and ODE satisfaction: `contDiff_paperConformalFactor`,
  `hasDerivAt_paperConformalFactor`, `deriv_paperConformalFactor`,
  `deriv_paperConformalFactor_eq_add`, `deriv_deriv_paperConformalFactor`,
  `paperConformalFactor_ode_eq`, `paperConformalFactor_isSol`, `paperConformalFactor_neg_isSol`.
- Complete ODE classifications: `conformalFactorODE_neg_classification`,
  `IsOpenInterval.conformalFactorODE_neg_classification`,
  `conformalFactorODE_pos_classification`, `IsOpenInterval.conformalFactorODE_pos_classification`,
  `conformalFactorODE_pos_omitted_solutions`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Section 3, lines 546–569 (Equations `\eqref{r3}`, `\eqref{r4}`, `\eqref{r1}` and Lemma 3.4).

## Formalization Notes

- In Lemma 3.4 for `ρ ρ'' - (ρ')² + ε e^{4au} = 0`, the single formula
  `ρ(u) = e^{2au}/(2B) (-ε A e^{Bu} + A⁻¹ e^{-Bu})` is complete for `ε = -1`
  (`conformalFactorODE_neg_classification`), whereas for `ε = 1` it omits three further families
  of positive solutions (`C > 0` with reversed sign, `C = 0`, and `C < 0`), demonstrated by
  `e^{2au} sinh u`, `u e^{2au}`, and `e^{2au} sin u` (`conformalFactorODE_pos_omitted_solutions`)
  and classified completely in `conformalFactorODE_pos_classification`.
-/

@[expose] public section

open scoped ContDiff Topology

namespace Papers.arxiv_2411_19499

section ConformalFactorODE

/-- A positive `C²` solution on `I` to the conformal factor ODE `ρ ρ'' - (ρ')² + ε e^{4au} = 0`. -/
def IsConformalFactorODESolOn (ε a : ℝ) (ρ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 ρ I ∧ (∀ u ∈ I, 0 < ρ u) ∧
    ∀ u ∈ I, ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2 + ε * Real.exp (4 * a * u) = 0

/-- Definitional unfolding of `IsConformalFactorODESolOn`. -/
theorem isConformalFactorODESolOn_def (ε a : ℝ) (ρ : ℝ → ℝ) (I : Set ℝ) :
    IsConformalFactorODESolOn ε a ρ I =
      (ContDiffOn ℝ 2 ρ I ∧ (∀ u ∈ I, 0 < ρ u) ∧
        ∀ u ∈ I, ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2 + ε * Real.exp (4 * a * u) = 0) := rfl

/-- Logical equivalence unfolding `IsConformalFactorODESolOn`. -/
@[simp, grind =] theorem isConformalFactorODESolOn_iff {ε a : ℝ} {ρ : ℝ → ℝ} {I : Set ℝ} :
    IsConformalFactorODESolOn ε a ρ I ↔
      ContDiffOn ℝ 2 ρ I ∧ (∀ u ∈ I, 0 < ρ u) ∧
        ∀ u ∈ I, ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2 + ε * Real.exp (4 * a * u) = 0 := Iff.rfl

/-- The conformal factor formula printed in `\eqref{r1}`:
`ρ(u) = e^{2au} / (2B) * (-ε A e^{Bu} + A⁻¹ e^{-Bu})`. -/
noncomputable def paperConformalFactor (ε a A B u : ℝ) : ℝ :=
  Real.exp (2 * a * u) / (2 * B) * (-ε * A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u))

/-- Definitional unfolding of `paperConformalFactor`. -/
theorem paperConformalFactor_def (ε a A B u : ℝ) :
    paperConformalFactor ε a A B u =
      Real.exp (2 * a * u) / (2 * B) * (-ε * A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u)) :=
  rfl

private lemma contDiff_exp_linear {n : ℕ∞ω} (c : ℝ) :
    ContDiff ℝ n (fun u : ℝ ↦ Real.exp (c * u)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_exp_mul (c u : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (c * x)) (Real.exp (c * u) * c) u := by
  simpa using ((hasDerivAt_id u).const_mul c).exp

private lemma hasDerivAt_exp_neg_two_a_mul (a : ℝ) {g : ℝ → ℝ} {u : ℝ}
    (hg : DifferentiableAt ℝ g u) :
    HasDerivAt (fun x ↦ Real.exp (-2 * a * x) * g x)
      (Real.exp (-2 * a * u) * (deriv g u - 2 * a * g u)) u := by
  convert (hasDerivAt_exp_mul (-2 * a) u).mul hg.hasDerivAt using 1; ring

private lemma contDiff_sinh_two : ContDiff ℝ 2 Real.sinh := by
  rw [show Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 from funext Real.sinh_eq]
  exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2

/-- Smoothness `C^∞` of `paperConformalFactor ε a A B` on `ℝ`. -/
theorem contDiff_paperConformalFactor (ε a A B : ℝ) :
    ContDiff ℝ ∞ (paperConformalFactor ε a A B) := by
  have h1 : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.exp (2 * a * u) / (2 * B)) :=
    (contDiff_exp_linear (2 * a)).div_const (2 * B)
  have h2 : ContDiff ℝ ∞
      (fun u : ℝ ↦ -ε * A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u)) :=
    (contDiff_const.mul (contDiff_exp_linear B)).add
      (contDiff_const.mul (contDiff_exp_linear (-B)))
  exact h1.mul h2

/-- Explicit `HasDerivAt` formula for `paperConformalFactor ε a A B` when `B ≠ 0`. -/
theorem hasDerivAt_paperConformalFactor {ε a A B : ℝ} (hB : B ≠ 0) (u : ℝ) :
    HasDerivAt (paperConformalFactor ε a A B)
      (Real.exp (2 * a * u) / (2 * B) *
        (-ε * A * (2 * a + B) * Real.exp (B * u) +
          A⁻¹ * (2 * a - B) * Real.exp (-B * u))) u := by
  let f : ℝ → ℝ := fun x ↦ (-ε * A * Real.exp (B * x) + A⁻¹ * Real.exp (-B * x)) / (2 * B)
  have hf : HasDerivAt f ((-ε * A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) / 2) u := by
    have h1 := ((hasDerivAt_exp_mul B u).const_mul (-ε * A)).add
      ((hasDerivAt_exp_mul (-B) u).const_mul A⁻¹)
    convert h1.div_const (2 * B) using 1
    field_simp [hB]; ring
  have heq : paperConformalFactor ε a A B = fun x ↦ Real.exp (2 * a * x) * f x := by
    ext x; simp [paperConformalFactor, f]; ring
  rw [heq]
  convert (hasDerivAt_exp_mul (2 * a) u).mul hf using 1
  dsimp [f]; field_simp [hB]; ring

/-- Explicit first derivative formula for `paperConformalFactor ε a A B` when `B ≠ 0`. -/
theorem deriv_paperConformalFactor {ε a A B : ℝ} (hB : B ≠ 0) (u : ℝ) :
    deriv (paperConformalFactor ε a A B) u =
      Real.exp (2 * a * u) / (2 * B) *
        (-ε * A * (2 * a + B) * Real.exp (B * u) +
          A⁻¹ * (2 * a - B) * Real.exp (-B * u)) :=
  (hasDerivAt_paperConformalFactor hB u).deriv

/-- Decomposition of `deriv (paperConformalFactor ε a A B) u` into `2 a ρ(u)` plus the symmetric
derivative term when `B ≠ 0`. -/
theorem deriv_paperConformalFactor_eq_add {ε a A B : ℝ} (hB : B ≠ 0) (u : ℝ) :
    deriv (paperConformalFactor ε a A B) u =
      2 * a * paperConformalFactor ε a A B u +
        Real.exp (2 * a * u) / 2 * (-ε * A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) := by
  rw [deriv_paperConformalFactor hB, paperConformalFactor_def]
  field_simp [hB]; ring

/-- Explicit second derivative formula for `paperConformalFactor ε a A B` when `B ≠ 0`. -/
theorem deriv_deriv_paperConformalFactor {ε a A B : ℝ} (hB : B ≠ 0) (u : ℝ) :
    deriv (deriv (paperConformalFactor ε a A B)) u =
      Real.exp (2 * a * u) / (2 * B) *
        (-ε * A * (2 * a + B) ^ 2 * Real.exp (B * u) +
          A⁻¹ * (2 * a - B) ^ 2 * Real.exp (-B * u)) := by
  have hd1 : deriv (paperConformalFactor ε a A B) = fun x ↦
      Real.exp (2 * a * x) / (2 * B) *
        (-ε * A * (2 * a + B) * Real.exp (B * x) +
          A⁻¹ * (2 * a - B) * Real.exp (-B * x)) :=
    funext fun x ↦ deriv_paperConformalFactor hB x
  rw [hd1]
  let g : ℝ → ℝ := fun x ↦
    (-ε * A * (2 * a + B) * Real.exp (B * x) +
      A⁻¹ * (2 * a - B) * Real.exp (-B * x)) / (2 * B)
  have hg : HasDerivAt g
      ((-ε * A * (2 * a + B) * Real.exp (B * u) -
        A⁻¹ * (2 * a - B) * Real.exp (-B * u)) / 2) u := by
    have h1 := ((hasDerivAt_exp_mul B u).const_mul (-ε * A * (2 * a + B))).add
      ((hasDerivAt_exp_mul (-B) u).const_mul (A⁻¹ * (2 * a - B)))
    convert h1.div_const (2 * B) using 1
    field_simp [hB]; ring
  have heq : (fun x ↦ Real.exp (2 * a * x) / (2 * B) *
      (-ε * A * (2 * a + B) * Real.exp (B * x) +
        A⁻¹ * (2 * a - B) * Real.exp (-B * x))) =
      fun x ↦ Real.exp (2 * a * x) * g x := by
    ext x; dsimp [g]; ring
  rw [heq]
  refine HasDerivAt.deriv ?_
  convert (hasDerivAt_exp_mul (2 * a) u).mul hg using 1
  dsimp [g]; field_simp [hB]; ring

/-- For any `A ≠ 0` and `B ≠ 0`, `paperConformalFactor ε a A B` satisfies the ODE
`ρ ρ'' - (ρ')² + ε e^{4au} = 0` everywhere on `ℝ`. -/
theorem paperConformalFactor_ode_eq {ε a A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (u : ℝ) :
    paperConformalFactor ε a A B u * deriv (deriv (paperConformalFactor ε a A B)) u -
      deriv (paperConformalFactor ε a A B) u ^ 2 + ε * Real.exp (4 * a * u) = 0 := by
  rw [deriv_paperConformalFactor hB, deriv_deriv_paperConformalFactor hB, paperConformalFactor_def]
  have hexp_sq : Real.exp (2 * a * u) * Real.exp (2 * a * u) = Real.exp (4 * a * u) := by
    rw [← Real.exp_add]; ring_nf
  have hexpB : Real.exp (B * u) * Real.exp (-B * u) = 1 := by
    rw [← Real.exp_add]; simp
  have hAA : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
  have h2B : (2 * B) ≠ 0 := mul_ne_zero two_ne_zero hB
  set X := Real.exp (B * u)
  set Y := Real.exp (-B * u)
  have hXY : X * Y = 1 := hexpB
  calc (Real.exp (2 * a * u) / (2 * B) * (-ε * A * X + A⁻¹ * Y)) *
        (Real.exp (2 * a * u) / (2 * B) *
          (-ε * A * (2 * a + B) ^ 2 * X + A⁻¹ * (2 * a - B) ^ 2 * Y)) -
        (Real.exp (2 * a * u) / (2 * B) *
          (-ε * A * (2 * a + B) * X + A⁻¹ * (2 * a - B) * Y)) ^ 2 +
        ε * Real.exp (4 * a * u)
      = (Real.exp (2 * a * u) * Real.exp (2 * a * u)) / (2 * B) ^ 2 *
          ((-ε * A * X + A⁻¹ * Y) * (-ε * A * (2 * a + B) ^ 2 * X + A⁻¹ * (2 * a - B) ^ 2 * Y) -
            (-ε * A * (2 * a + B) * X + A⁻¹ * (2 * a - B) * Y) ^ 2) +
          ε * Real.exp (4 * a * u) := by ring
    _ = Real.exp (4 * a * u) / (2 * B) ^ 2 *
          (-4 * B ^ 2 * ε * (A * A⁻¹) * (X * Y)) + ε * Real.exp (4 * a * u) := by
          rw [hexp_sq]; ring
    _ = 0 := by
          rw [hAA, hXY]
          field_simp [h2B]; ring

/-- For any `A ≠ 0` and `B ≠ 0`, `paperConformalFactor ε a A B` is a positive `C²` solution to the
conformal factor ODE on every set `I` where it is strictly positive. -/
theorem paperConformalFactor_isSol {ε a A B : ℝ} {I : Set ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hpos : ∀ u ∈ I, 0 < paperConformalFactor ε a A B u) :
    IsConformalFactorODESolOn ε a (paperConformalFactor ε a A B) I :=
  ⟨((contDiff_paperConformalFactor ε a A B).of_le (by simp)).contDiffOn, hpos,
    fun u _ ↦ paperConformalFactor_ode_eq hA hB u⟩

/-- Converse for `ε = -1`: for any `A > 0` and `B > 0`, `paperConformalFactor (-1) a A B` is a
global positive `C²` solution on `ℝ` to the conformal factor ODE. -/
theorem paperConformalFactor_neg_isSol (a A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    IsConformalFactorODESolOn (-1) a (paperConformalFactor (-1) a A B) Set.univ := by
  refine paperConformalFactor_isSol hA.ne' hB.ne' fun u _ ↦ ?_
  rw [paperConformalFactor_def]
  have h1 : 0 < -(-1) * A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u) := by
    have hA1 : 0 < A * Real.exp (B * u) := mul_pos hA (Real.exp_pos _)
    have hA2 : 0 < A⁻¹ * Real.exp (-B * u) := mul_pos (inv_pos.mpr hA) (Real.exp_pos _)
    linarith
  exact mul_pos (div_pos (Real.exp_pos _) (mul_pos two_pos hB)) h1

private lemma conformalFactorODE_first_integral {I : Set ℝ} (hIopen : IsOpen I)
    (hIpre : IsPreconnected I) {ε a : ℝ} {ρ : ℝ → ℝ}
    (hsol : IsConformalFactorODESolOn ε a ρ I) :
    let y : ℝ → ℝ := fun u ↦ Real.exp (-2 * a * u) * ρ u
    ContDiffOn ℝ 2 y I ∧ (∀ u ∈ I, 0 < y u) ∧ (∀ u ∈ I, DifferentiableAt ℝ y u) ∧
      (∀ u ∈ I, DifferentiableAt ℝ (deriv y) u) ∧
      ∃ C : ℝ, ∀ u ∈ I, deriv y u ^ 2 = C * y u ^ 2 + ε ∧ deriv (deriv y) u = C * y u := by
  intro y
  have hy_cd : ContDiffOn ℝ 2 y I :=
    (contDiff_exp_linear (-2 * a)).contDiffOn.mul hsol.1
  have hdy_cd : ContDiffOn ℝ 1 (deriv y) I := hy_cd.deriv_of_isOpen hIopen (by decide)
  have hdρ_cd : ContDiffOn ℝ 1 (deriv ρ) I := hsol.1.deriv_of_isOpen hIopen (by decide)
  have hy_pos : ∀ u ∈ I, 0 < y u := fun u hu ↦ mul_pos (Real.exp_pos _) (hsol.2.1 u hu)
  have hy_diff : ∀ u ∈ I, DifferentiableAt ℝ y u := fun u hu ↦
    (hy_cd.contDiffAt (hIopen.mem_nhds hu)).differentiableAt (by decide)
  have hdy_diff : ∀ u ∈ I, DifferentiableAt ℝ (deriv y) u := fun u hu ↦
    (hdy_cd.contDiffAt (hIopen.mem_nhds hu)).differentiableAt (by decide)
  have hρ_diff : ∀ u ∈ I, DifferentiableAt ℝ ρ u := fun u hu ↦
    (hsol.1.contDiffAt (hIopen.mem_nhds hu)).differentiableAt (by decide)
  have hdρ_diff : ∀ u ∈ I, DifferentiableAt ℝ (deriv ρ) u := fun u hu ↦
    (hdρ_cd.contDiffAt (hIopen.mem_nhds hu)).differentiableAt (by decide)
  have hdy_eq : ∀ u ∈ I, deriv y u = Real.exp (-2 * a * u) * (deriv ρ u - 2 * a * ρ u) :=
    fun u hu ↦ (hasDerivAt_exp_neg_two_a_mul a (hρ_diff u hu)).deriv
  have hy_ode : ∀ u ∈ I, y u * deriv (deriv y) u - deriv y u ^ 2 + ε = 0 := by
    intro u hu
    have hdy_ev : deriv y =ᶠ[nhds u] fun v ↦ Real.exp (-2 * a * v) * (deriv ρ v - 2 * a * ρ v) :=
      Filter.eventuallyEq_of_mem (hIopen.mem_nhds hu) hdy_eq
    have hg_diff : DifferentiableAt ℝ (fun v ↦ deriv ρ v - 2 * a * ρ v) u :=
      (hdρ_diff u hu).sub ((hρ_diff u hu).const_mul (2 * a))
    have hd2_g : deriv (fun v ↦ deriv ρ v - 2 * a * ρ v) u =
        deriv (deriv ρ) u - 2 * a * deriv ρ u :=
      ((hdρ_diff u hu).hasDerivAt.sub ((hρ_diff u hu).hasDerivAt.const_mul (2 * a))).deriv
    have hd2y : deriv (deriv y) u = Real.exp (-2 * a * u) *
        (deriv (deriv ρ) u - 4 * a * deriv ρ u + 4 * a ^ 2 * ρ u) := by
      have hd := (hasDerivAt_exp_neg_two_a_mul a hg_diff).congr_of_eventuallyEq hdy_ev
      rw [hd.deriv, hd2_g]; ring
    have hexp : Real.exp (-2 * a * u) * Real.exp (-2 * a * u) * Real.exp (4 * a * u) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have h0 : -2 * a * u + -2 * a * u + 4 * a * u = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hdy_eq u hu, hd2y]
    have hode := hsol.2.2 u hu
    calc y u * (Real.exp (-2 * a * u) *
          (deriv (deriv ρ) u - 4 * a * deriv ρ u + 4 * a ^ 2 * ρ u)) -
          (Real.exp (-2 * a * u) * (deriv ρ u - 2 * a * ρ u)) ^ 2 + ε
        = Real.exp (-2 * a * u) * Real.exp (-2 * a * u) *
            (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) + ε := by dsimp [y]; ring
      _ = Real.exp (-2 * a * u) * Real.exp (-2 * a * u) * (-ε * Real.exp (4 * a * u)) + ε := by
            linear_combination Real.exp (-2 * a * u) * Real.exp (-2 * a * u) * hode
      _ = 0 := by linear_combination -ε * hexp
  let Q : ℝ → ℝ := fun u ↦ (deriv y u ^ 2 - ε) / y u ^ 2
  have hQ_at : ∀ u ∈ I, HasDerivAt Q 0 u := fun u hu ↦ by
    have hy0 : y u ≠ 0 := (hy_pos u hu).ne'
    have hnum : HasDerivAt (fun x ↦ deriv y x ^ 2 - ε)
        (2 * deriv y u ^ 1 * deriv (deriv y) u) u :=
      ((hdy_diff u hu).hasDerivAt.pow 2).sub_const ε
    have hden : HasDerivAt (fun x ↦ y x ^ 2) (2 * y u ^ 1 * deriv y u) u :=
      (hy_diff u hu).hasDerivAt.pow 2
    have hdiv := hnum.div hden (pow_ne_zero 2 hy0)
    convert hdiv using 1
    have h0 := hy_ode u hu
    have hnum0 : 2 * deriv y u ^ 1 * deriv (deriv y) u * y u ^ 2 -
        (deriv y u ^ 2 - ε) * (2 * y u ^ 1 * deriv y u) = 0 := by
      linear_combination 2 * y u * deriv y u * h0
    rw [hnum0, zero_div]
  obtain ⟨C, hC⟩ := hIopen.exists_is_const_of_deriv_eq_zero hIpre
    (fun u hu ↦ (hQ_at u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hQ_at u hu).deriv)
  refine ⟨hy_cd, hy_pos, hy_diff, hdy_diff, C, fun u hu ↦ ?_⟩
  have hy0 : y u ≠ 0 := (hy_pos u hu).ne'
  have hQu : (deriv y u ^ 2 - ε) / y u ^ 2 = C := hC u hu
  have hsq : deriv y u ^ 2 = C * y u ^ 2 + ε := by
    have h1 := (div_eq_iff (pow_ne_zero 2 hy0)).mp hQu
    linarith
  have h2 : y u * deriv (deriv y) u = C * y u ^ 2 := by
    linarith [hy_ode u hu, hsq]
  exact ⟨hsq, mul_left_cancel₀ hy0 (by linarith)⟩

private lemma linear_ode_exp_sol {I : Set ℝ} (hIopen : IsOpen I) (hIpre : IsPreconnected I)
    {B : ℝ} (hB : B ≠ 0) {y : ℝ → ℝ} (hy_diff : ∀ u ∈ I, DifferentiableAt ℝ y u)
    (hdy_diff : ∀ u ∈ I, DifferentiableAt ℝ (deriv y) u)
    (hode : ∀ u ∈ I, deriv (deriv y) u = B ^ 2 * y u) :
    ∃ c₁ c₂ : ℝ, ∀ u ∈ I,
      y u = (c₁ * Real.exp (B * u) + c₂ * Real.exp (-B * u)) / (2 * B) ∧
      deriv y u = (c₁ * Real.exp (B * u) - c₂ * Real.exp (-B * u)) / 2 ∧
      (B * y u + deriv y u) * Real.exp (-B * u) = c₁ ∧
      (B * y u - deriv y u) * Real.exp (B * u) = c₂ := by
  let p : ℝ → ℝ := fun u ↦ (B * y u + deriv y u) * Real.exp (-B * u)
  let q : ℝ → ℝ := fun u ↦ (B * y u - deriv y u) * Real.exp (B * u)
  have hp : ∀ u ∈ I, HasDerivAt p 0 u := fun u hu ↦ by
    have h1 := (((hy_diff u hu).hasDerivAt.const_mul B).add (hdy_diff u hu).hasDerivAt).mul
      (hasDerivAt_exp_mul (-B) u)
    convert h1 using 1
    dsimp; linear_combination -Real.exp (-B * u) * hode u hu
  have hq : ∀ u ∈ I, HasDerivAt q 0 u := fun u hu ↦ by
    have h1 := (((hy_diff u hu).hasDerivAt.const_mul B).sub (hdy_diff u hu).hasDerivAt).mul
      (hasDerivAt_exp_mul B u)
    convert h1 using 1
    dsimp; linear_combination Real.exp (B * u) * hode u hu
  obtain ⟨c₁, hc₁⟩ := hIopen.exists_is_const_of_deriv_eq_zero hIpre
    (fun u hu ↦ (hp u hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ (hp u hu).deriv)
  obtain ⟨c₂, hc₂⟩ := hIopen.exists_is_const_of_deriv_eq_zero hIpre
    (fun u hu ↦ (hq u hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ (hq u hu).deriv)
  refine ⟨c₁, c₂, fun u hu ↦ ?_⟩
  have hpu : (B * y u + deriv y u) * Real.exp (-B * u) = c₁ := hc₁ u hu
  have hqu : (B * y u - deriv y u) * Real.exp (B * u) = c₂ := hc₂ u hu
  have hp' : B * y u + deriv y u = c₁ * Real.exp (B * u) := by
    have h := congrArg (· * Real.exp (B * u)) hpu
    simpa [mul_assoc, ← Real.exp_add] using h
  have hq' : B * y u - deriv y u = c₂ * Real.exp (-B * u) := by
    have h := congrArg (· * Real.exp (-B * u)) hqu
    simpa [mul_assoc, ← Real.exp_add] using h
  have hq'' : B * y u - deriv y u = c₂ * Real.exp (-(B * u)) := by simpa [neg_mul] using hq'
  refine ⟨?_, ?_, hpu, hqu⟩
  · field_simp [hB]; linarith
  · simp only [neg_mul]; linarith [hq']

/-- Complete classification for `ε = -1`: `\eqref{r1}` captures every positive `C²` solution on
any nonempty connected open interval `I`. -/
theorem conformalFactorODE_neg_classification {I : Set ℝ} (hIopen : IsOpen I)
    (hIne : I.Nonempty) (hIpre : IsPreconnected I) {a : ℝ} {ρ : ℝ → ℝ} :
    IsConformalFactorODESolOn (-1) a ρ I →
      ∃ A > 0, ∃ B > 0, ∀ u ∈ I, ρ u = paperConformalFactor (-1) a A B u := by
  intro hsol
  obtain ⟨_, hy_pos, hy_diff, hdy_diff, C, hC⟩ :=
    conformalFactorODE_first_integral hIopen hIpre hsol
  let y : ℝ → ℝ := fun u ↦ Real.exp (-2 * a * u) * ρ u
  obtain ⟨u₀, hu₀⟩ := hIne
  have hC_pos : 0 < C := by
    have hy0sq : 0 < y u₀ ^ 2 := sq_pos_of_pos (hy_pos u₀ hu₀)
    have h0 : 1 ≤ C * y u₀ ^ 2 := by linarith [sq_nonneg (deriv y u₀), (hC u₀ hu₀).1]
    exact pos_of_mul_pos_left (by linarith) hy0sq.le
  set B : ℝ := Real.sqrt C
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hC_pos
  have hB_sq : B ^ 2 = C := Real.sq_sqrt hC_pos.le
  obtain ⟨c₁, c₂, hc⟩ := linear_ode_exp_sol hIopen hIpre hB_pos.ne' hy_diff hdy_diff
    (fun u hu ↦ by rw [hB_sq]; exact (hC u hu).2)
  obtain ⟨hy0, _, hpu0, hqu0⟩ := hc u₀ hu₀
  change y u₀ = (c₁ * Real.exp (B * u₀) + c₂ * Real.exp (-B * u₀)) / (2 * B) at hy0
  have hc12 : c₁ * c₂ = 1 := by
    have hmul : c₁ * c₂ = B ^ 2 * y u₀ ^ 2 - deriv y u₀ ^ 2 := by
      rw [← hpu0, ← hqu0]
      have hexp : Real.exp (-B * u₀) * Real.exp (B * u₀) = 1 := by
        rw [← Real.exp_add]; simp
      calc ((B * y u₀ + deriv y u₀) * Real.exp (-B * u₀)) *
            ((B * y u₀ - deriv y u₀) * Real.exp (B * u₀))
          = (B ^ 2 * y u₀ ^ 2 - deriv y u₀ ^ 2) * (Real.exp (-B * u₀) * Real.exp (B * u₀)) := by
              ring
        _ = B ^ 2 * y u₀ ^ 2 - deriv y u₀ ^ 2 := by rw [hexp, mul_one]
    rw [hmul, hB_sq]; linarith [(hC u₀ hu₀).1]
  have hc1_pos : 0 < c₁ := by
    by_contra hle
    have hlt : c₁ < 0 := lt_of_le_of_ne (not_lt.mp hle) fun h0 ↦ by
      rw [h0, zero_mul] at hc12; norm_num at hc12
    have hc2_neg : c₂ < 0 := by nlinarith
    have hpos : 0 < c₁ * Real.exp (B * u₀) + c₂ * Real.exp (-B * u₀) := by
      have h1 : 0 < 2 * B * y u₀ := mul_pos (mul_pos (by norm_num) hB_pos) (hy_pos u₀ hu₀)
      rw [hy0] at h1; field_simp [hB_pos.ne'] at h1; simp only [neg_mul] at h1 ⊢; linarith
    have hneg : c₁ * Real.exp (B * u₀) + c₂ * Real.exp (-B * u₀) < 0 :=
      add_neg (mul_neg_of_neg_of_pos hlt (Real.exp_pos _))
        (mul_neg_of_neg_of_pos hc2_neg (Real.exp_pos _))
    linarith
  have hc2_eq : c₂ = c₁⁻¹ := by field_simp [hc1_pos.ne']; linarith
  refine ⟨c₁, hc1_pos, B, hB_pos, fun u hu ↦ ?_⟩
  have hyu : y u = (c₁ * Real.exp (B * u) + c₁⁻¹ * Real.exp (-B * u)) / (2 * B) := by
    have h := (hc u hu).1
    change y u = _ at h
    rw [h, hc2_eq]
  have hρu : ρ u = Real.exp (2 * a * u) * y u := by
    dsimp [y]; rw [← mul_assoc, ← Real.exp_add]; simp
  rw [hρu, hyu, paperConformalFactor_def]
  ring

/-- `IsOpenInterval` wrapper for `conformalFactorODE_neg_classification`. -/
theorem IsOpenInterval.conformalFactorODE_neg_classification {I : Set ℝ}
    (hI : IsOpenInterval I) {a : ℝ} {ρ : ℝ → ℝ}
    (hsol : IsConformalFactorODESolOn (-1) a ρ I) :
    ∃ A > 0, ∃ B > 0, ∀ u ∈ I, ρ u = paperConformalFactor (-1) a A B u :=
  Papers.arxiv_2411_19499.conformalFactorODE_neg_classification
    hI.isOpen hI.nonempty hI.isPreconnected hsol

/-- Complete four-branch classification for `ε = 1` on any nonempty connected open interval `I`:
every positive `C²` solution falls into either the printed `\eqref{r1}` branch, the omitted
opposite-sign hyperbolic (`C > 0`) branch, the linear (`C = 0`) branch, or the trigonometric
(`C < 0`) branch. -/
theorem conformalFactorODE_pos_classification {I : Set ℝ} (hIopen : IsOpen I)
    (hIne : I.Nonempty) (hIpre : IsPreconnected I) {a : ℝ} {ρ : ℝ → ℝ} :
    IsConformalFactorODESolOn 1 a ρ I →
      (∃ A > 0, ∃ B > 0, ∀ u ∈ I, ρ u = paperConformalFactor 1 a A B u) ∨
      (∃ A > 0, ∃ B > 0, ∀ u ∈ I, ρ u =
        Real.exp (2 * a * u) / (2 * B) * (A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u))) ∨
      (∃ s : ℝ, s ^ 2 = 1 ∧ ∃ c₀ : ℝ, ∀ u ∈ I, ρ u = Real.exp (2 * a * u) * (s * u + c₀)) ∨
      (∃ μ > 0, ∃ c₁ c₂ : ℝ, c₁ ^ 2 + c₂ ^ 2 = μ⁻¹ ^ 2 ∧
        ∀ u ∈ I, ρ u =
          Real.exp (2 * a * u) * (c₁ * Real.cos (μ * u) + c₂ * Real.sin (μ * u))) := by
  intro hsol
  obtain ⟨_, _, hy_diff, hdy_diff, C, hC⟩ :=
    conformalFactorODE_first_integral hIopen hIpre hsol
  let y : ℝ → ℝ := fun u ↦ Real.exp (-2 * a * u) * ρ u
  have hρ_from_y : ∀ u, ρ u = Real.exp (2 * a * u) * y u := fun u ↦ by
    dsimp [y]; rw [← mul_assoc, ← Real.exp_add]; simp
  obtain ⟨u₀, hu₀⟩ := hIne
  rcases lt_trichotomy C 0 with hC_neg | rfl | hC_pos
  · right; right; right
    set μ : ℝ := Real.sqrt (-C)
    have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hC_neg)
    have hμ_sq : μ ^ 2 = -C := Real.sq_sqrt (neg_pos.mpr hC_neg).le
    let f₁ : ℝ → ℝ := fun u ↦ y u * Real.cos (μ * u) - (deriv y u / μ) * Real.sin (μ * u)
    let f₂ : ℝ → ℝ := fun u ↦ y u * Real.sin (μ * u) + (deriv y u / μ) * Real.cos (μ * u)
    have hcos_d : ∀ u : ℝ, HasDerivAt (fun x ↦ Real.cos (μ * x)) (-Real.sin (μ * u) * μ) u :=
      fun u ↦ by
        have h := ((hasDerivAt_id u).const_mul μ).cos
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
          |>.congr_deriv (by simp)
    have hsin_d : ∀ u : ℝ, HasDerivAt (fun x ↦ Real.sin (μ * x)) (Real.cos (μ * u) * μ) u :=
      fun u ↦ by
        have h := ((hasDerivAt_id u).const_mul μ).sin
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
          |>.congr_deriv (by simp)
    have hC_eq : C = -μ ^ 2 := by linarith [hμ_sq]
    have hf₁ : ∀ u ∈ I, HasDerivAt f₁ 0 u := fun u hu ↦ by
      have h := ((hy_diff u hu).hasDerivAt.mul (hcos_d u)).sub
        (((hdy_diff u hu).hasDerivAt.div_const μ).mul (hsin_d u))
      have h2 : deriv (deriv y) u = -μ ^ 2 * y u := by
        have h' := (hC u hu).2; change deriv (deriv y) u = C * y u at h'
        rw [h', hC_eq]
      refine h.congr_deriv ?_
      have hc0 : (0 : ℝ) = deriv y u * Real.cos (μ * u) + y u * (-Real.sin (μ * u) * μ) -
          ((-μ ^ 2 * y u) / μ * Real.sin (μ * u) +
            deriv y u / μ * (Real.cos (μ * u) * μ)) := by
        have h1 : (-μ ^ 2 * y u) / μ = -μ * y u := by
          rw [neg_mul, neg_div, sq, mul_assoc, mul_div_cancel_left₀ _ hμ_pos.ne', neg_mul]
        have h3 : deriv y u / μ * (Real.cos (μ * u) * μ) = deriv y u * Real.cos (μ * u) := by
          rw [mul_comm (Real.cos (μ * u)) μ, ← mul_assoc, div_mul_cancel₀ _ hμ_pos.ne']
        rw [h1, h3]; ring
      change deriv y u * Real.cos (μ * u) + y u * (-Real.sin (μ * u) * μ) -
          (deriv (deriv y) u / μ * Real.sin (μ * u) +
            deriv y u / μ * (Real.cos (μ * u) * μ)) = 0
      rw [h2, ← hc0]
    have hf₂ : ∀ u ∈ I, HasDerivAt f₂ 0 u := fun u hu ↦ by
      have h := ((hy_diff u hu).hasDerivAt.mul (hsin_d u)).add
        (((hdy_diff u hu).hasDerivAt.div_const μ).mul (hcos_d u))
      have h2 : deriv (deriv y) u = -μ ^ 2 * y u := by
        have h' := (hC u hu).2; change deriv (deriv y) u = C * y u at h'
        rw [h', hC_eq]
      refine h.congr_deriv ?_
      have hc0 : (0 : ℝ) = deriv y u * Real.sin (μ * u) + y u * (Real.cos (μ * u) * μ) +
          ((-μ ^ 2 * y u) / μ * Real.cos (μ * u) +
            deriv y u / μ * (-Real.sin (μ * u) * μ)) := by
        have h1 : (-μ ^ 2 * y u) / μ = -μ * y u := by
          rw [neg_mul, neg_div, sq, mul_assoc, mul_div_cancel_left₀ _ hμ_pos.ne', neg_mul]
        have h3 : deriv y u / μ * (-Real.sin (μ * u) * μ) =
            -(deriv y u * Real.sin (μ * u)) := by
          rw [mul_comm (-Real.sin (μ * u)) μ, ← mul_assoc, div_mul_cancel₀ _ hμ_pos.ne']; ring
        rw [h1, h3]; ring
      change deriv y u * Real.sin (μ * u) + y u * (Real.cos (μ * u) * μ) +
          (deriv (deriv y) u / μ * Real.cos (μ * u) +
            deriv y u / μ * (-Real.sin (μ * u) * μ)) = 0
      rw [h2, ← hc0]
    obtain ⟨c₁, hc₁⟩ := hIopen.exists_is_const_of_deriv_eq_zero hIpre
      (fun u hu ↦ (hf₁ u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hf₁ u hu).deriv)
    obtain ⟨c₂, hc₂⟩ := hIopen.exists_is_const_of_deriv_eq_zero hIpre
      (fun u hu ↦ (hf₂ u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hf₂ u hu).deriv)
    refine ⟨μ, hμ_pos, c₁, c₂, ?_, fun u hu ↦ ?_⟩
    · have hf10 : f₁ u₀ = c₁ := hc₁ u₀ hu₀
      have hf20 : f₂ u₀ = c₂ := hc₂ u₀ hu₀
      have hcs := Real.cos_sq_add_sin_sq (μ * u₀)
      have h1 : deriv y u₀ ^ 2 = -μ ^ 2 * y u₀ ^ 2 + 1 := by
        have h' := (hC u₀ hu₀).1; change deriv y u₀ ^ 2 = C * y u₀ ^ 2 + 1 at h'
        rw [h', hC_eq]
      rw [← hf10, ← hf20]; dsimp [f₁, f₂]
      have hsq : (y u₀ * Real.cos (μ * u₀) - deriv y u₀ / μ * Real.sin (μ * u₀)) ^ 2 +
            (y u₀ * Real.sin (μ * u₀) + deriv y u₀ / μ * Real.cos (μ * u₀)) ^ 2 =
            (y u₀ ^ 2 + (deriv y u₀ / μ) ^ 2) *
              (Real.cos (μ * u₀) ^ 2 + Real.sin (μ * u₀) ^ 2) := by ring
      have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_pos.ne'
      rw [hsq, hcs, mul_one, div_pow, h1, add_div, neg_mul, neg_div,
        mul_div_cancel_left₀ _ hμ2, inv_pow, one_div]
      ring
    · have hf1u : f₁ u = c₁ := hc₁ u hu
      have hf2u : f₂ u = c₂ := hc₂ u hu
      have hcs := Real.cos_sq_add_sin_sq (μ * u)
      rw [hρ_from_y u, ← hf1u, ← hf2u]; dsimp [f₁, f₂]
      congr 1
      calc y u
          = y u * (Real.cos (μ * u) ^ 2 + Real.sin (μ * u) ^ 2) := by rw [hcs, mul_one]
        _ = (y u * Real.cos (μ * u) - deriv y u / μ * Real.sin (μ * u)) * Real.cos (μ * u) +
              (y u * Real.sin (μ * u) + deriv y u / μ * Real.cos (μ * u)) * Real.sin (μ * u) := by
            ring
  · right; right; left
    have hdy_const : ∀ u ∈ I, deriv y u = deriv y u₀ := fun u hu ↦
      hIopen.is_const_of_deriv_eq_zero hIpre (fun v hv ↦ (hdy_diff v hv).differentiableWithinAt)
        (fun v hv ↦ by simpa using (hC v hv).2) hu hu₀
    let s : ℝ := deriv y u₀
    have hs : s ^ 2 = 1 := by dsimp [s]; linarith [(hC u₀ hu₀).1]
    let g : ℝ → ℝ := fun u ↦ y u - s * u
    have hg : ∀ u ∈ I, HasDerivAt g 0 u := fun u hu ↦ by
      have h := (hy_diff u hu).hasDerivAt.sub ((hasDerivAt_id u).const_mul s)
      exact h.congr_deriv (by
        change deriv y u - s * 1 = 0
        rw [mul_one]; exact sub_eq_zero.mpr (hdy_const u hu))
    obtain ⟨c₀, hc₀⟩ := hIopen.exists_is_const_of_deriv_eq_zero hIpre
      (fun u hu ↦ (hg u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg u hu).deriv)
    refine ⟨s, hs, c₀, fun u hu ↦ ?_⟩
    have hgu : y u - s * u = c₀ := hc₀ u hu
    rw [hρ_from_y u]; congr 1; linarith
  · set B : ℝ := Real.sqrt C
    have hB_pos : 0 < B := Real.sqrt_pos.mpr hC_pos
    have hB_sq : B ^ 2 = C := Real.sq_sqrt hC_pos.le
    obtain ⟨c₁, c₂, hc⟩ := linear_ode_exp_sol hIopen hIpre hB_pos.ne' hy_diff hdy_diff
      (fun u hu ↦ by rw [hB_sq]; exact (hC u hu).2)
    obtain ⟨_, _, hpu0, hqu0⟩ := hc u₀ hu₀
    have hc12 : c₁ * c₂ = -1 := by
      have hmul : c₁ * c₂ = B ^ 2 * y u₀ ^ 2 - deriv y u₀ ^ 2 := by
        rw [← hpu0, ← hqu0]
        have hexp : Real.exp (-B * u₀) * Real.exp (B * u₀) = 1 := by
          rw [← Real.exp_add]; simp
        calc ((B * y u₀ + deriv y u₀) * Real.exp (-B * u₀)) *
              ((B * y u₀ - deriv y u₀) * Real.exp (B * u₀))
            = (B ^ 2 * y u₀ ^ 2 - deriv y u₀ ^ 2) * (Real.exp (-B * u₀) * Real.exp (B * u₀)) := by
                ring
          _ = B ^ 2 * y u₀ ^ 2 - deriv y u₀ ^ 2 := by rw [hexp, mul_one]
      rw [hmul, hB_sq]; linarith [(hC u₀ hu₀).1]
    have hc1_ne : c₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hc12; norm_num at hc12
    rcases lt_or_gt_of_ne hc1_ne with hc1_neg | hc1_pos
    · left
      have hc2_eq : c₂ = (-c₁)⁻¹ := by field_simp [hc1_ne]; linarith
      refine ⟨-c₁, neg_pos.mpr hc1_neg, B, hB_pos, fun u hu ↦ ?_⟩
      have hyu : y u = (c₁ * Real.exp (B * u) + (-c₁)⁻¹ * Real.exp (-B * u)) / (2 * B) := by
        have h := (hc u hu).1; change y u = _ at h; rw [h, hc2_eq]
      rw [hρ_from_y u, hyu, paperConformalFactor_def]
      ring
    · right; left
      have hc2_eq : c₂ = -c₁⁻¹ := by field_simp [hc1_ne]; linarith
      refine ⟨c₁, hc1_pos, B, hB_pos, fun u hu ↦ ?_⟩
      have hyu : y u = (c₁ * Real.exp (B * u) + -c₁⁻¹ * Real.exp (-B * u)) / (2 * B) := by
        have h := (hc u hu).1; change y u = _ at h; rw [h, hc2_eq]
      rw [hρ_from_y u, hyu]
      ring

/-- `IsOpenInterval` wrapper for `conformalFactorODE_pos_classification`. -/
theorem IsOpenInterval.conformalFactorODE_pos_classification {I : Set ℝ}
    (hI : IsOpenInterval I) {a : ℝ} {ρ : ℝ → ℝ}
    (hsol : IsConformalFactorODESolOn 1 a ρ I) :
    (∃ A > 0, ∃ B > 0, ∀ u ∈ I, ρ u = paperConformalFactor 1 a A B u) ∨
      (∃ A > 0, ∃ B > 0, ∀ u ∈ I, ρ u =
        Real.exp (2 * a * u) / (2 * B) * (A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u))) ∨
      (∃ s : ℝ, s ^ 2 = 1 ∧ ∃ c₀ : ℝ, ∀ u ∈ I, ρ u = Real.exp (2 * a * u) * (s * u + c₀)) ∨
      (∃ μ > 0, ∃ c₁ c₂ : ℝ, c₁ ^ 2 + c₂ ^ 2 = μ⁻¹ ^ 2 ∧
        ∀ u ∈ I, ρ u =
          Real.exp (2 * a * u) * (c₁ * Real.cos (μ * u) + c₂ * Real.sin (μ * u))) :=
  Papers.arxiv_2411_19499.conformalFactorODE_pos_classification
    hI.isOpen hI.nonempty hI.isPreconnected hsol

private lemma paperConformalFactor_pos_antitone {a A B u₁ u₂ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hu : u₁ < u₂) :
    Real.exp (-2 * a * u₂) * paperConformalFactor 1 a A B u₂ <
      Real.exp (-2 * a * u₁) * paperConformalFactor 1 a A B u₁ := by
  have heq : ∀ u : ℝ, Real.exp (-2 * a * u) * paperConformalFactor 1 a A B u =
      (-A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u)) / (2 * B) := fun u ↦ by
    rw [paperConformalFactor_def]
    have h1 : Real.exp (-2 * a * u) * Real.exp (2 * a * u) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-2 * a * u) *
          (Real.exp (2 * a * u) / (2 * B) * (-1 * A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u)))
        = (Real.exp (-2 * a * u) * Real.exp (2 * a * u)) *
            ((-A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u)) / (2 * B)) := by ring
      _ = (-A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u)) / (2 * B) := by rw [h1, one_mul]
  rw [heq u₁, heq u₂]
  have h1 : Real.exp (B * u₁) < Real.exp (B * u₂) := Real.exp_lt_exp.mpr (by nlinarith)
  have h2 : Real.exp (-B * u₂) < Real.exp (-B * u₁) := Real.exp_lt_exp.mpr (by nlinarith)
  have hAinv : 0 < A⁻¹ := inv_pos.mpr hA
  exact div_lt_div_of_pos_right (by nlinarith) (mul_pos (by norm_num) hB)

/-- Verified erratum counterexample for `ε = 1` in Lemma 3.4: for every `a : ℝ`, the three
families `e^{2au} sinh u`, `u e^{2au}`, and `e^{2au} sin u` are genuine positive `C²` solutions on
open intervals `(0, ∞)` / `(0, π)` that cannot be represented by `\eqref{r1}` for any `A, B > 0`. -/
theorem conformalFactorODE_pos_omitted_solutions (a : ℝ) :
    let ρ_sinh : ℝ → ℝ := fun u ↦ Real.exp (2 * a * u) * Real.sinh u
    let ρ_lin : ℝ → ℝ := fun u ↦ Real.exp (2 * a * u) * u
    let ρ_sin : ℝ → ℝ := fun u ↦ Real.exp (2 * a * u) * Real.sin u
    IsConformalFactorODESolOn 1 a ρ_sinh (Set.Ioi 0) ∧
    (¬ ∃ A > 0, ∃ B > 0, ∀ u ∈ Set.Ioi 0, ρ_sinh u = paperConformalFactor 1 a A B u) ∧
    IsConformalFactorODESolOn 1 a ρ_lin (Set.Ioi 0) ∧
    (¬ ∃ A > 0, ∃ B > 0, ∀ u ∈ Set.Ioi 0, ρ_lin u = paperConformalFactor 1 a A B u) ∧
    IsConformalFactorODESolOn 1 a ρ_sin (Set.Ioo 0 Real.pi) ∧
    (¬ ∃ A > 0, ∃ B > 0, ∀ u ∈ Set.Ioo 0 Real.pi, ρ_sin u = paperConformalFactor 1 a A B u) := by
  dsimp only
  have h_ode : ∀ (I : Set ℝ) (y : ℝ → ℝ), ContDiff ℝ 2 y → (∀ u ∈ I, 0 < y u) →
      (∀ u, y u * deriv (deriv y) u - deriv y u ^ 2 + 1 = 0) →
      IsConformalFactorODESolOn 1 a (fun u ↦ Real.exp (2 * a * u) * y u) I := by
    intro I y hy_cd hy_pos hy_eq
    have hexp_cd : ContDiff ℝ 2 (fun u ↦ Real.exp (2 * a * u)) := contDiff_exp_linear (2 * a)
    refine ⟨(hexp_cd.mul hy_cd).contDiffOn,
      fun u hu ↦ mul_pos (Real.exp_pos _) (hy_pos u hu), fun u _ ↦ ?_⟩
    have hy1 : Differentiable ℝ y := hy_cd.differentiable (by decide)
    have hdy1 : Differentiable ℝ (deriv y) := (hy_cd.deriv' (n := 1)).differentiable (by decide)
    have hd1 : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.exp (2 * a * t) * y t)
        (Real.exp (2 * a * x) * (2 * a * y x + deriv y x)) x := fun x ↦ by
      convert (hasDerivAt_exp_mul (2 * a) x).mul (hy1 x).hasDerivAt using 1; ring
    have hd1_eq : deriv (fun t ↦ Real.exp (2 * a * t) * y t) =
        fun x ↦ Real.exp (2 * a * x) * (2 * a * y x + deriv y x) := funext fun x ↦ (hd1 x).deriv
    have hd2 : HasDerivAt (deriv (fun t ↦ Real.exp (2 * a * t) * y t))
        (Real.exp (2 * a * u) * (4 * a ^ 2 * y u + 4 * a * deriv y u + deriv (deriv y) u)) u := by
      rw [hd1_eq]
      convert (hasDerivAt_exp_mul (2 * a) u).mul
        (((hy1 u).hasDerivAt.const_mul (2 * a)).add (hdy1 u).hasDerivAt) using 1
      dsimp [Pi.add_apply]; ring
    have hexp_sq : Real.exp (2 * a * u) * Real.exp (2 * a * u) = Real.exp (4 * a * u) := by
      rw [← Real.exp_add]; ring_nf
    rw [(hd1 u).deriv, hd2.deriv]
    calc (Real.exp (2 * a * u) * y u) *
          (Real.exp (2 * a * u) * (4 * a ^ 2 * y u + 4 * a * deriv y u + deriv (deriv y) u)) -
          (Real.exp (2 * a * u) * (2 * a * y u + deriv y u)) ^ 2 + 1 * Real.exp (4 * a * u)
        = (Real.exp (2 * a * u) * Real.exp (2 * a * u)) *
            (y u * deriv (deriv y) u - deriv y u ^ 2) + Real.exp (4 * a * u) := by ring
      _ = Real.exp (4 * a * u) * (y u * deriv (deriv y) u - deriv y u ^ 2 + 1) := by
            rw [hexp_sq]; ring
      _ = 0 := by rw [hy_eq u, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h_ode (Set.Ioi 0) Real.sinh contDiff_sinh_two (fun u hu ↦ Real.sinh_pos_iff.mpr hu)
      fun u ↦ ?_
    have hd1 : deriv Real.sinh = Real.cosh := funext fun x ↦ (Real.hasDerivAt_sinh x).deriv
    have hd2 : deriv Real.cosh u = Real.sinh u := (Real.hasDerivAt_cosh u).deriv
    rw [hd1, hd2]
    linear_combination -Real.cosh_sq_sub_sinh_sq u
  · rintro ⟨A, hA, B, hB, hrep⟩
    have h1 := hrep 1 (by norm_num)
    have h2 := hrep 2 (by norm_num)
    have hlt := paperConformalFactor_pos_antitone (a := a) hA hB (by norm_num : (1 : ℝ) < 2)
    rw [← h1, ← h2] at hlt
    have heq : ∀ u : ℝ, Real.exp (-2 * a * u) * (Real.exp (2 * a * u) * Real.sinh u) =
        Real.sinh u := fun u ↦ by rw [← mul_assoc, ← Real.exp_add]; simp
    rw [heq 1, heq 2] at hlt
    exact absurd hlt (not_lt.mpr (Real.sinh_le_sinh.mpr (by norm_num)))
  · refine h_ode (Set.Ioi 0) id contDiff_id (fun _ hu ↦ hu) fun u ↦ ?_
    have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun x ↦ (hasDerivAt_id x).deriv
    have hd2 : deriv (fun _ : ℝ ↦ (1 : ℝ)) u = 0 := (hasDerivAt_const u (1 : ℝ)).deriv
    rw [hd1, hd2]; ring
  · rintro ⟨A, hA, B, hB, hrep⟩
    have h1 := hrep 1 (by norm_num)
    have h2 := hrep 2 (by norm_num)
    have hlt := paperConformalFactor_pos_antitone (a := a) hA hB (by norm_num : (1 : ℝ) < 2)
    rw [← h1, ← h2] at hlt
    have heq : ∀ u : ℝ, Real.exp (-2 * a * u) * (Real.exp (2 * a * u) * u) = u := fun u ↦ by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [heq 1, heq 2] at hlt; linarith
  · refine h_ode (Set.Ioo 0 Real.pi) Real.sin Real.contDiff_sin
      (fun u hu ↦ Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2) fun u ↦ ?_
    have hd1 : deriv Real.sin = Real.cos := funext fun x ↦ (Real.hasDerivAt_sin x).deriv
    have hd2 : deriv Real.cos u = -Real.sin u := (Real.hasDerivAt_cos u).deriv
    rw [hd1, hd2]
    linear_combination -Real.sin_sq_add_cos_sq u
  · rintro ⟨A, hA, B, hB, hrep⟩
    have hp4 : Real.pi / 4 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hp2 : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have h1 := hrep (Real.pi / 4) hp4
    have h2 := hrep (Real.pi / 2) hp2
    have hlt := paperConformalFactor_pos_antitone (a := a) hA hB
      (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 2)
    rw [← h1, ← h2] at hlt
    have heq : ∀ u : ℝ, Real.exp (-2 * a * u) * (Real.exp (2 * a * u) * Real.sin u) =
        Real.sin u := fun u ↦ by rw [← mul_assoc, ← Real.exp_add]; simp
    rw [heq (Real.pi / 4), heq (Real.pi / 2), Real.sin_pi_div_four, Real.sin_pi_div_two] at hlt
    have hsq : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

end ConformalFactorODE

end Papers.arxiv_2411_19499
