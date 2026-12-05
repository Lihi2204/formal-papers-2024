module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranab Sarkar, Pratik Majhi, Madan Mohan
   Panja, Benoy Talukdar, "Inverse variational problem for equations in the Riccati chain",
   arXiv:2406.17529 (v1), https://arxiv.org/abs/2406.17529v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FormalAdjoint
public import PaperLib.Analysis.Variational.JetEulerLagrange
public import PaperLib.Analysis.Variational.NullLagrangian
public import Papers.arxiv_2406_17529.RiccatiChain

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverse Variational Problem for the First-Order Riccati Equation

Formalizes Sections 3 and 5 of Sarkar–Majhi–Panja–Talukdar (`arXiv:2406.17529v1`) under
standard Lean axioms: prototypes `y'' + y`, `y'''' + y` with gauge reductions, integrating factor
`μ(x) = exp (∫ t in x₀..x, α₁ t)`, linearized Lagrangian, Cole–Hopf pullback
`riccati1PotentialLagrangian` (in `W = ∫ ω`), regular quadratic reduction
`riccati1ReducedLagrangian`, first-order no-go theorem, frozen counterexample, and witnesses.

## Main declarations
* `harmonicLagrangian`, `harmonicReducedLagrangian`, `eulerLagrangeOrder_harmonicLagrangian`,
  `eulerLagrangeOrder_harmonicReducedLagrangian`, `eulerLagrange1D_harmonicReduced`: second-order
  harmonic prototype and first-order gauge reduction.
* `fourthHarmonicLagrangian`, `fourthHarmonicReducedLagrangian`,
  `eulerLagrangeOrder_fourthHarmonicLagrangian`,
  `eulerLagrangeOrder_fourthHarmonicReducedLagrangian`: fourth-order beam prototype and gauge.
* `riccati1IntegratingFactor`, `riccati1LinearCoeff`,
  `isSelfAdjointLinearOpOn_riccati1LinearCoeff`, `eulerLagrangeOrder_riccati1LinearLagrangian`:
  Sturm–Liouville integrating factor and self-adjoint second-order linear Lagrangian.
* `riccati1PotentialLagrangian`, `eulerLagrangeOrder_riccati1PotentialLagrangian`,
  `riccati1ReducedLagrangian`, `eulerLagrange1D_riccati1ReducedLagrangian`,
  `riccati1ReducedLagrangian_regular`: Cole–Hopf potential Lagrangian and regular quadratic
  first-order reduction in `W`.
* `no_firstOrder_affineVel_lagrangian_for_riccati1`,
  `erratum_riccati1_frozen_firstOrder_counterexample`, `witness_riccati1_varCoeff_and_trig`,
  `witness_riccati1_nonconst_coeff`: no-go theorem, counterexample, and non-vacuity witnesses.

## Source correspondence (`apstemplate.tex`, `arXiv:2406.17529v1`)
* `\label{psbtrhdrafteq11}`–`14`: `harmonicLagrangian`, `harmonicReducedLagrangian`,
  `fourthHarmonicLagrangian`, `fourthHarmonicReducedLagrangian`.
* `\label{psbtrhdrafteq15}`–`16`: `riccati1IntegratingFactor`, `riccati1LinearCoeff`,
  `eulerLagrangeOrder_riccati1LinearLagrangian`.
* `\label{psbtrhdrafteq17}`–`18` and Section 5: `riccati1PotentialLagrangian`,
  `riccati1ReducedLagrangian`, `riccati1ReducedLagrangian_regular`.

## Formalization Notes
* Section 3 `\label{psbtrhdrafteq18}` and Section 5 (`arXiv:2406.17529v1`): viewing Eq. (18) as a
  first-order Lagrangian in `ω` with frozen prefactor drops `α₀(x)`; no `C¹` affine-velocity
  first-order Lagrangian in `ω` yields the Riccati equation. In `W = ∫ ω`, Eq. (18) is a
  second-order Lagrangian gauge-equivalent to a regular quadratic first-order Lagrangian in `W'`.
-/

@[expose] public section

namespace Papers.arxiv_2406_17529

open Filter Set Topology CalculusOfVariations

/-! ### Private Calculus and Jet Helpers -/

private lemma contDiffAt_iteratedDeriv_nat {m j : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (m + j : ℕ) f x) : ContDiffAt ℝ m (iteratedDeriv j f) x := by
  induction j generalizing f with
  | zero => simpa only [iteratedDeriv_zero, Nat.add_zero] using hf
  | succ j ih => rw [iteratedDeriv_succ']; exact ih (hf.derivWithin (by norm_cast))

private lemma hasDerivAt_iteratedDeriv_one {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (by simpa only [Nat.cast_one, iteratedDeriv_one] using
    contDiffAt_iteratedDeriv_nat (m := 1) (j := 1) (by simpa using hf) :
    ContDiffAt ℝ 1 (deriv f) x).differentiableAt_one.hasDerivAt

private lemma hasDerivAt_integral_on {α₁ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hconn : S.OrdConnected) {x₀ x : ℝ} (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hα₁ : ContinuousOn α₁ S) : HasDerivAt (fun t ↦ ∫ s in x₀..t, α₁ s) (α₁ x) x := by
  have hsm := hα₁.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume)
    hS.measurableSet x
  rw [hS.nhdsWithin_eq hx] at hsm
  exact intervalIntegral.integral_hasDerivAt_right
    (hα₁.mono (hconn.uIcc_subset hx₀ hx)).intervalIntegrable
    hsm (hα₁.continuousAt (hS.mem_nhds hx))

private lemma update_jetVec_castSucc {n : ℕ} (y : ℝ → ℝ) (t s : ℝ) (i k : Fin (n + 1)) :
    Function.update (jetVec (n + 1) y t) i.castSucc s k.castSucc =
      Function.update (jetVec n y t) i s k := by
  by_cases h : k = i <;> simp [h, Fin.castSucc_inj, jetVec_apply]

private lemma hasDerivAt_exp_two_mul (c q : ℝ) :
    HasDerivAt (fun s ↦ c * Real.exp (2 * s)) (2 * c * Real.exp (2 * q)) q := by
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (((hasDerivAt_id' q).const_mul 2).exp.const_mul c)

private lemma chainJet_exp_one_fun (a : ℝ) :
    chainJet (fun u ↦ a * Real.exp u) 1 = fun w ↦ a * Real.exp (w 0) * w 1 := by
  funext w; rw [chainJet_succ, Fin.sum_univ_one]
  simp only [Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, chainJet_zero,
    Function.update_self]
  rw [((Real.hasDerivAt_exp (w 0)).const_mul a).deriv]

private lemma chainJet_exp_two (a : ℝ) (w : Fin 3 → ℝ) :
    chainJet (fun u ↦ a * Real.exp u) 2 w = a * Real.exp (w 0) * (w 2 + w 1 ^ 2) := by
  rw [chainJet_succ, Fin.sum_univ_two, chainJet_exp_one_fun]
  simp only [Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
    Fin.succ_one_eq_two, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rw [(((Real.hasDerivAt_exp (w 0)).const_mul a).mul_const (w 1)).deriv,
    ((hasDerivAt_id' (w 1)).const_mul (a * Real.exp (w 0))).deriv]; ring

/-! ### 1. Second- and Fourth-Order Self-Adjoint Prototype Checks -/

/-- Hojman second-order harmonic oscillator Lagrangian `L(x, y, y', y'') = y * (y'' + y)`. -/
noncomputable def harmonicLagrangian : ℝ → (Fin 3 → ℝ) → ℝ :=
  linearOpLagrangian 2 ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1]
theorem harmonicLagrangian_def :
    harmonicLagrangian = linearOpLagrangian 2 ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1] := rfl
@[simp, grind =] theorem harmonicLagrangian_apply (x : ℝ) (v : Fin 3 → ℝ) :
    harmonicLagrangian x v = v 0 * (v 2 + v 0) := by
  rw [harmonicLagrangian_def, linearOpLagrangian_apply, Fin.sum_univ_three]; dsimp
  simp only [Fin.isValue, one_mul, zero_mul, add_zero]; ring

/-- First-order gauge-reduced harmonic Lagrangian `v₀ ^ 2 - v₁ ^ 2`. -/
noncomputable def harmonicReducedLagrangian (v : Fin 3 → ℝ) : ℝ := v 0 ^ 2 - v 1 ^ 2
theorem harmonicReducedLagrangian_def :
    harmonicReducedLagrangian = fun v : Fin 3 → ℝ ↦ v 0 ^ 2 - v 1 ^ 2 := rfl
@[simp, grind =] theorem harmonicReducedLagrangian_apply (v : Fin 3 → ℝ) :
    harmonicReducedLagrangian v = v 0 ^ 2 - v 1 ^ 2 := rfl

/-- Second-order Euler–Lagrange evaluation of `harmonicLagrangian` yields `2 * (y'' + y)`. -/
theorem eulerLagrangeOrder_harmonicLagrangian (y : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeOrder 2 harmonicLagrangian y x = 2 * (iteratedDeriv 2 y x + y x) := by
  rw [harmonicLagrangian_def, eulerLagrangeOrder_linearOpLagrangian, ODE.nthOrderLinearOp_apply,
    ODE.nthOrderFormalAdjoint_two, Fin.sum_univ_three,
    show (fun s ↦ (![fun _ ↦ (1 : ℝ), fun _ ↦ 0, fun _ ↦ 1] 1) s * y s) = 0 from by ext; simp,
    show (fun s ↦ (![fun _ ↦ (1 : ℝ), fun _ ↦ 0, fun _ ↦ 1] 2) s * y s) = y from by ext; simp]
  simp; ring

/-- Subtracting the gauge term `(y y')'` from `harmonicLagrangian` gives `y^2 - (y')^2`. -/
theorem harmonicLagrangian_sub_totalJetDeriv (x : ℝ) (v : Fin 3 → ℝ) :
    harmonicLagrangian x v - totalJetDeriv 2 (fun _ u ↦ u 0 * u 1) x v =
      harmonicReducedLagrangian v := (harmonic_gauge_reduction_witness x).1 v

/-- `eulerLagrangeOrder 2` and `1` on `harmonicReducedLagrangian` both yield `2 * (y'' + y)`. -/
theorem eulerLagrangeOrder_harmonicReducedLagrangian (y : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeOrder 2 (fun _ ↦ harmonicReducedLagrangian) y x =
        2 * (iteratedDeriv 2 y x + y x) ∧
      eulerLagrangeOrder 1 (fun _ (v : Fin 2 → ℝ) ↦ v 0 ^ 2 - v 1 ^ 2) y x =
        2 * (iteratedDeriv 2 y x + y x) := by
  let L : ℝ → (Fin 2 → ℝ) → ℝ := fun _ v ↦ v 0 ^ 2 - v 1 ^ 2
  have he1 : eulerLagrangeOrder 1 L y x = 2 * (iteratedDeriv 2 y x + y x) := by
    rw [eulerLagrangeOrder_one, jetPartial_apply,
      show (fun s ↦ L x (Function.update (jetVec 1 y x) 0 s)) = fun s ↦ s ^ 2 - deriv y x ^ 2
        from funext fun s ↦ by simp [L, iteratedDeriv_one],
      show (fun t ↦ jetPartial 1 L 1 t (jetVec 1 y t)) = fun t ↦ -2 * deriv y t from
        funext fun t ↦ by rw [jetPartial_apply]; simp [L, mul_comm]]
    simp [deriv_const_mul_field, show deriv (deriv y) x = iteratedDeriv 2 y x from by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]; ring
  refine ⟨?_, he1⟩
  rw [eulerLagrangeOrder_apply, Fin.sum_univ_castSucc,
    show (fun t ↦ jetPartial 2 (fun _ ↦ harmonicReducedLagrangian) (Fin.last 2) t
        (jetVec 2 y t)) = 0 from funext fun t ↦ by rw [jetPartial_apply]; simp [Fin.ext_iff]]
  simp only [iteratedDeriv_const_zero, mul_zero, add_zero, Fin.val_castSucc]
  rw [← he1, eulerLagrangeOrder_apply]; congr 1; ext i; congr 2; ext t
  simp only [jetPartial_apply, harmonicReducedLagrangian_apply]
  exact congrArg₂ deriv (funext fun s ↦ congrArg₂ (· - ·)
    (congrArg (· ^ 2) (update_jetVec_castSucc y t s i 0))
    (congrArg (· ^ 2) (update_jetVec_castSucc y t s i 1))) (by simp [jetVec_apply])

/-- Bridge between `harmonicReducedLagrangian` and `TauCeti.eulerLagrange1D` for `q^2 - v^2`. -/
theorem eulerLagrange1D_harmonicReduced (y : ℝ → ℝ) (x : ℝ) :
    TauCeti.eulerLagrange1D (fun (v, q, _) ↦ q ^ 2 - v ^ 2) y x =
        -2 * (iteratedDeriv 2 y x + y x) ∧
      eulerLagrangeOrder 2 harmonicLagrangian y x =
        -TauCeti.eulerLagrange1D (fun (v, q, _) ↦ q ^ 2 - v ^ 2) y x := by
  have hb := eulerLagrangeOrder_one_eq_neg_eulerLagrange1D (fun (v, q, _) ↦ q ^ 2 - v ^ 2) y x
  rw [show (fun (_ : ℝ) (v : Fin 2 → ℝ) ↦ v 0 ^ 2 - v 1 ^ 2) =
      fun t v ↦ (fun (v, q, _) ↦ q ^ 2 - v ^ 2) (v 1, v 0, t) from rfl] at *
  rw [(eulerLagrangeOrder_harmonicReducedLagrangian y x).2] at hb
  exact ⟨by linarith, by rw [eulerLagrangeOrder_harmonicLagrangian, ← hb]⟩

/-- Hojman fourth-order beam Lagrangian `L(x, y, …, y^(4)) = y * (y^(4) + y)`. -/
noncomputable def fourthHarmonicLagrangian : ℝ → (Fin 5 → ℝ) → ℝ :=
  linearOpLagrangian 4 ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1]
theorem fourthHarmonicLagrangian_def : fourthHarmonicLagrangian =
    linearOpLagrangian 4 ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1] := rfl
@[simp, grind =] theorem fourthHarmonicLagrangian_apply (x : ℝ) (v : Fin 5 → ℝ) :
    fourthHarmonicLagrangian x v = v 0 * (v 4 + v 0) := by
  rw [fourthHarmonicLagrangian_def, linearOpLagrangian_apply, Fin.sum_univ_five]; dsimp
  simp only [Fin.isValue, one_mul, zero_mul, add_zero]; ring

/-- Third-order gauge-reduced beam Lagrangian `v₀ ^ 2 - v₁ * v₃`. -/
noncomputable def fourthHarmonicReducedLagrangian (v : Fin 5 → ℝ) : ℝ := v 0 ^ 2 - v 1 * v 3
theorem fourthHarmonicReducedLagrangian_def :
    fourthHarmonicReducedLagrangian = fun v : Fin 5 → ℝ ↦ v 0 ^ 2 - v 1 * v 3 := rfl
@[simp, grind =] theorem fourthHarmonicReducedLagrangian_apply (v : Fin 5 → ℝ) :
    fourthHarmonicReducedLagrangian v = v 0 ^ 2 - v 1 * v 3 := rfl

/-- Fourth-order Euler–Lagrange of `fourthHarmonicLagrangian` equals `2 * (y^(4) + y)`. -/
theorem eulerLagrangeOrder_fourthHarmonicLagrangian (y : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeOrder 4 fourthHarmonicLagrangian y x = 2 * (iteratedDeriv 4 y x + y x) := by
  rw [fourthHarmonicLagrangian_def, eulerLagrangeOrder_linearOpLagrangian,
    ODE.nthOrderLinearOp_apply, ODE.nthOrderFormalAdjoint_apply, Fin.sum_univ_five,
    Fin.sum_univ_five]
  have hk (j : Fin 5) (hj : j = 1 ∨ j = 2 ∨ j = 3) :
      (fun s ↦ (![fun _ ↦ (1 : ℝ), fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1] j) s * y s) =
        0 := funext fun _ ↦ by rcases hj with rfl | rfl | rfl <;> simp
  rw [hk 1 (.inl rfl), hk 2 (.inr (.inl rfl)), hk 3 (.inr (.inr rfl)),
    show (fun s ↦ (![fun _ ↦ (1 : ℝ), fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1] 4) s *
      y s) = y from by ext; simp]
  simp [iteratedDeriv_zero]; ring

/-- Subtracting `(y y''')'` from `fourthHarmonicLagrangian` gives `y^2 - y' y'''`. -/
theorem fourthHarmonicLagrangian_sub_totalJetDeriv (x : ℝ) (v : Fin 5 → ℝ) :
    fourthHarmonicLagrangian x v - totalJetDeriv 4 (fun _ u ↦ u 0 * u 3) x v =
      fourthHarmonicReducedLagrangian v := (fourth_harmonic_gauge_reduction_witness x).1 v

/-- `eulerLagrangeOrder 4` and `3` on the reduced beam Lagrangian equal `2 * (y^(4) + y)`. -/
theorem eulerLagrangeOrder_fourthHarmonicReducedLagrangian (y : ℝ → ℝ) (x : ℝ) :
    eulerLagrangeOrder 4 (fun _ ↦ fourthHarmonicReducedLagrangian) y x =
        2 * (iteratedDeriv 4 y x + y x) ∧
      eulerLagrangeOrder 3 (fun _ (v : Fin 4 → ℝ) ↦ v 0 ^ 2 - v 1 * v 3) y x =
        2 * (iteratedDeriv 4 y x + y x) := by
  let L : ℝ → (Fin 4 → ℝ) → ℝ := fun _ v ↦ v 0 ^ 2 - v 1 * v 3
  have he3 : eulerLagrangeOrder 3 L y x = 2 * (iteratedDeriv 4 y x + y x) := by
    rw [eulerLagrangeOrder_apply, Fin.sum_univ_four,
      show (fun t ↦ jetPartial 3 L 0 t (jetVec 3 y t)) = fun t ↦ 2 * y t from
        funext fun t ↦ by rw [jetPartial_apply]; simp [L],
      show (fun t ↦ jetPartial 3 L 1 t (jetVec 3 y t)) = fun t ↦ -iteratedDeriv 3 y t from
        funext fun t ↦ by rw [jetPartial_apply]; simp [L],
      show (fun t ↦ jetPartial 3 L 2 t (jetVec 3 y t)) = 0 from
        funext fun t ↦ by rw [jetPartial_apply]; simp [L],
      show (fun t ↦ jetPartial 3 L 3 t (jetVec 3 y t)) = fun t ↦ -deriv y t from
        funext fun t ↦ by rw [jetPartial_apply]; simp [L, iteratedDeriv_one]]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, iteratedDeriv_zero,
      pow_one, neg_one_mul, iteratedDeriv_one, iteratedDeriv_const_zero]
    rw [show (3 : Fin 4).val = 3 from rfl,
      show (fun t ↦ -iteratedDeriv 3 y t) = -iteratedDeriv 3 y from rfl, deriv.neg,
      show (fun t ↦ -deriv y t) = -deriv y from rfl, iteratedDeriv_neg,
      ← iteratedDeriv_succ (n := 3), ← iteratedDeriv_succ' (n := 3)]; norm_num; ring
  refine ⟨?_, he3⟩
  rw [eulerLagrangeOrder_apply, Fin.sum_univ_castSucc,
    show (fun t ↦ jetPartial 4 (fun _ ↦ fourthHarmonicReducedLagrangian) (Fin.last 4) t
        (jetVec 4 y t)) = 0 from funext fun t ↦ by rw [jetPartial_apply]; simp [Fin.ext_iff]]
  simp only [iteratedDeriv_const_zero, mul_zero, add_zero, Fin.val_castSucc]
  rw [← he3, eulerLagrangeOrder_apply]; congr 1; ext i; congr 2; ext t
  simp only [jetPartial_apply, fourthHarmonicReducedLagrangian_apply]
  exact congrArg₂ deriv (funext fun s ↦ congrArg₂ (· - ·)
    (congrArg (· ^ 2) (update_jetVec_castSucc y t s i 0))
    (congrArg₂ (· * ·) (update_jetVec_castSucc y t s i 1) (update_jetVec_castSucc y t s i 3)))
    (by simp [jetVec_apply])

/-! ### 2. Riccati-1 Integrating Factor and Cole–Hopf Potential Lagrangian -/

/-- Sturm–Liouville integrating factor `μ(x) = exp (∫ t in x₀..x, α₁ t)`. -/
noncomputable def riccati1IntegratingFactor (α₁ : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  Real.exp (∫ t in x₀..x, α₁ t)
theorem riccati1IntegratingFactor_def (α₁ : ℝ → ℝ) (x₀ : ℝ) :
    riccati1IntegratingFactor α₁ x₀ = fun x ↦ Real.exp (∫ t in x₀..x, α₁ t) := rfl
theorem riccati1IntegratingFactor_apply (α₁ : ℝ → ℝ) (x₀ x : ℝ) :
    riccati1IntegratingFactor α₁ x₀ x = Real.exp (∫ t in x₀..x, α₁ t) := rfl
/-- Strict positivity of `riccati1IntegratingFactor`. -/
theorem riccati1IntegratingFactor_pos (α₁ : ℝ → ℝ) (x₀ x : ℝ) :
    0 < riccati1IntegratingFactor α₁ x₀ x := Real.exp_pos _
/-- Nonvanishing of `riccati1IntegratingFactor`. -/
theorem riccati1IntegratingFactor_ne_zero (α₁ : ℝ → ℝ) (x₀ x : ℝ) :
    riccati1IntegratingFactor α₁ x₀ x ≠ 0 := Real.exp_ne_zero _

/-- First derivative of `riccati1IntegratingFactor` on an open order-connected set. -/
theorem hasDerivAt_riccati1IntegratingFactor {α₁ : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : S.OrdConnected) {x₀ x : ℝ} (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hα₁ : ContinuousOn α₁ S) : HasDerivAt (riccati1IntegratingFactor α₁ x₀)
      (riccati1IntegratingFactor α₁ x₀ x * α₁ x) x := by
  simpa only [riccati1IntegratingFactor_def] using
    (hasDerivAt_integral_on hS hconn hx₀ hx hα₁).exp

/-- Second-order smoothness of `riccati1IntegratingFactor` when `α₁` is `C¹` on `S`. -/
theorem contDiffOn_riccati1IntegratingFactor {α₁ : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : S.OrdConnected) {x₀ : ℝ} (hx₀ : x₀ ∈ S)
    (hα₁ : ContDiffOn ℝ 1 α₁ S) : ContDiffOn ℝ 2 (riccati1IntegratingFactor α₁ x₀) S := by
  have hF : ∀ t ∈ S, HasDerivAt (fun s ↦ ∫ u in x₀..s, α₁ u) (α₁ t) t := fun t ht ↦
    hasDerivAt_integral_on hS hconn hx₀ ht hα₁.continuousOn
  rw [riccati1IntegratingFactor_def]; refine ContDiffOn.exp ?_
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hS]
  exact ⟨fun t ht ↦ (hF t ht).differentiableAt.differentiableWithinAt, by simp,
    hα₁.congr fun t ht ↦ (hF t ht).deriv⟩

/-- Coefficients `![μ α₀, μ α₁, μ]` of the self-adjoint linearized Riccati operator. -/
noncomputable def riccati1LinearCoeff (α : Fin 2 → ℝ → ℝ) (x₀ : ℝ) : Fin 3 → ℝ → ℝ :=
  let μ := riccati1IntegratingFactor (α 1) x₀
  ![fun x ↦ μ x * α 0 x, fun x ↦ μ x * α 1 x, μ]
theorem riccati1LinearCoeff_def (α : Fin 2 → ℝ → ℝ) (x₀ : ℝ) : riccati1LinearCoeff α x₀ =
    ![fun x ↦ riccati1IntegratingFactor (α 1) x₀ x * α 0 x,
      fun x ↦ riccati1IntegratingFactor (α 1) x₀ x * α 1 x,
      riccati1IntegratingFactor (α 1) x₀] := rfl
@[simp] theorem riccati1LinearCoeff_zero (α : Fin 2 → ℝ → ℝ) (x₀ x : ℝ) :
    riccati1LinearCoeff α x₀ 0 x = riccati1IntegratingFactor (α 1) x₀ x * α 0 x := rfl
@[simp] theorem riccati1LinearCoeff_one (α : Fin 2 → ℝ → ℝ) (x₀ x : ℝ) :
    riccati1LinearCoeff α x₀ 1 x = riccati1IntegratingFactor (α 1) x₀ x * α 1 x := rfl
@[simp] theorem riccati1LinearCoeff_two (α : Fin 2 → ℝ → ℝ) (x₀ x : ℝ) :
    riccati1LinearCoeff α x₀ 2 x = riccati1IntegratingFactor (α 1) x₀ x := rfl

/-- The rescaled linear operator `μ(y'' + α₁ y' + α₀ y)` is formally self-adjoint on `S`. -/
theorem isSelfAdjointLinearOpOn_riccati1LinearCoeff {α : Fin 2 → ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : S.OrdConnected) {x₀ : ℝ} (hx₀ : x₀ ∈ S)
    (hα₁ : ContDiffOn ℝ 1 (α 1) S) (hα₀ : ContinuousOn (α 0) S) :
    ODE.IsSelfAdjointLinearOpOn 2 (riccati1LinearCoeff α x₀) S := by
  simpa only [riccati1LinearCoeff_def, riccati1IntegratingFactor_def] using
    ODE.exp_integral_mul_secondOrderLinearOpOn hS hconn hx₀ hα₁ hα₀

/-- Euler–Lagrange evaluation of the Hojman Lagrangian for `μ(y'' + α₁ y' + α₀ y)`. -/
theorem eulerLagrangeOrder_riccati1LinearLagrangian {α : Fin 2 → ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : S.OrdConnected) {x₀ x : ℝ} (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hα₁ : ContDiffOn ℝ 1 (α 1) S) (hα₀ : ContinuousOn (α 0) S)
    {y : ℝ → ℝ} (hy : ContDiffAt ℝ 2 y x) :
    eulerLagrangeOrder 2 (linearOpLagrangian 2 (riccati1LinearCoeff α x₀)) y x =
      2 * riccati1IntegratingFactor (α 1) x₀ x *
        (iteratedDeriv 2 y x + α 1 x * deriv y x + α 0 x * y x) := by
  rw [eulerLagrangeOrder_linearOpLagrangian_of_isSelfAdjoint
      (isSelfAdjointLinearOpOn_riccati1LinearCoeff hS hconn hx₀ hα₁ hα₀) hx hy,
    ODE.nthOrderLinearOp_apply, Fin.sum_univ_three]
  simp [iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- Cole–Hopf potential Lagrangian for the first-order Riccati equation in `W = ∫ ω`. -/
noncomputable def riccati1PotentialLagrangian (α : Fin 2 → ℝ → ℝ) (x₀ a x : ℝ)
    (w : Fin 3 → ℝ) : ℝ :=
  a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * w 0) *
    (w 2 + w 1 ^ 2 + α 1 x * w 1 + α 0 x)
theorem riccati1PotentialLagrangian_def (α : Fin 2 → ℝ → ℝ) (x₀ a : ℝ) :
    riccati1PotentialLagrangian α x₀ a = fun x w ↦ a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x *
      Real.exp (2 * w 0) * (w 2 + w 1 ^ 2 + α 1 x * w 1 + α 0 x) := rfl
@[simp, grind =] theorem riccati1PotentialLagrangian_apply (α : Fin 2 → ℝ → ℝ) (x₀ a x : ℝ)
    (w : Fin 3 → ℝ) : riccati1PotentialLagrangian α x₀ a x w = a ^ 2 *
      riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * w 0) *
      (w 2 + w 1 ^ 2 + α 1 x * w 1 + α 0 x) := rfl

/-- `riccati1PotentialLagrangian` equals the Cole–Hopf pullback of the linear Lagrangian. -/
theorem riccati1PotentialLagrangian_eq_pullback (α : Fin 2 → ℝ → ℝ) (x₀ a x : ℝ) (w : Fin 3 → ℝ) :
    riccati1PotentialLagrangian α x₀ a x w = pullbackJetLagrangian 2 (fun u ↦ a * Real.exp u)
        (linearOpLagrangian 2 (riccati1LinearCoeff α x₀)) x w := by
  have hf : (∀ h, (⟨0, h⟩ : Fin 3) = 0) ∧ (∀ h, (⟨1, h⟩ : Fin 3) = 1) ∧
      ∀ h, (⟨2, h⟩ : Fin 3) = 2 := ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [riccati1PotentialLagrangian_apply, pullbackJetLagrangian_apply, linearOpLagrangian_apply,
    Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, chainJet_zero,
    chainJet_exp_two, hf.1, hf.2.1, hf.2.2, show chainJet (fun u ↦ a * Real.exp u) 1
      (fun j : Fin 2 ↦ w ⟨j.1, by omega⟩) = a * Real.exp (w 0) * w 1 from by
      rw [chainJet_exp_one_fun]; rfl,
    riccati1LinearCoeff_zero, riccati1LinearCoeff_one, riccati1LinearCoeff_two,
    show Real.exp (2 * w 0) = Real.exp (w 0) * Real.exp (w 0) by rw [← Real.exp_add, two_mul]]
  ring

/-- Second-order Euler–Lagrange evaluation of `riccati1PotentialLagrangian` along `W`. -/
theorem eulerLagrangeOrder_riccati1PotentialLagrangian {α : Fin 2 → ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : S.OrdConnected) {x₀ x : ℝ} (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hα₁ : ContDiffOn ℝ 1 (α 1) S) (hα₀ : ContinuousOn (α 0) S)
    (a : ℝ) {W : ℝ → ℝ} (hW : ContDiffAt ℝ 2 W x) :
    eulerLagrangeOrder 2 (riccati1PotentialLagrangian α x₀ a) W x =
      2 * a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * W x) *
        riccatiChainExpr 1 α (deriv W) x := by
  by_cases ha : a = 0
  · subst ha; rw [show riccati1PotentialLagrangian α x₀ 0 = 0 from by ext; simp]; simp
  let μ := riccati1IntegratingFactor (α 1) x₀
  let y : ℝ → ℝ := (fun u ↦ a * Real.exp u) ∘ W
  let L := linearOpLagrangian 2 (riccati1LinearCoeff α x₀)
  have hmem := hS.mem_nhds hx
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ a * Real.exp u) := contDiff_const.mul Real.contDiff_exp
  have hμ_cd : ContDiffAt ℝ 2 μ x :=
    (contDiffOn_riccati1IntegratingFactor hS hconn hx₀ hα₁).contDiffAt hmem
  have hy_cd : ContDiffAt ℝ 2 y x := (hφ.contDiffAt.of_le (by simp)).comp x hW
  let P := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ)
  have hLdiff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ (L t) (jetVec 2 y t) :=
    Eventually.of_forall fun t ↦ (P 0).differentiableAt.mul
      (DifferentiableAt.fun_sum fun k _ ↦ (P k).differentiableAt.const_mul _)
  have h0 {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ (0 : ℕ) f x := hf.of_le (by simp)
  have hjp (k : Fin 3) (hk : k ≠ 0) : (fun t ↦ jetPartial 2 L k t (jetVec 2 y t)) =
      fun t ↦ riccati1LinearCoeff α x₀ k t * y t := funext fun t ↦ by
    rw [jetPartial_linearOpLagrangian_ne _ hk]; simp [jetVec_apply]
  have hLp : ∀ k : Fin 3, ContDiffAt ℝ (k : ℕ)
      (fun t ↦ jetPartial 2 L k t (jetVec 2 y t)) x := fun k ↦ by
    fin_cases k
    · change ContDiffAt ℝ (0 : ℕ) (fun t ↦ jetPartial 2 L 0 t (jetVec 2 y t)) x
      rw [show (fun t ↦ jetPartial 2 L 0 t (jetVec 2 y t)) = fun t ↦ μ t * α 0 t * y t +
          (μ t * α 0 t * y t + μ t * α 1 t * deriv y t + μ t * iteratedDeriv 2 y t) from
        funext fun t ↦ by rw [jetPartial_linearOpLagrangian_zero, Fin.sum_univ_three]
                          simp [μ, jetVec_apply]]
      let t0 := ((h0 hμ_cd).mul ((contDiffOn_zero.mpr hα₀).contDiffAt hmem)).mul (h0 hy_cd)
      have ha1 : ContDiffAt ℝ (0 : ℕ) (α 1) x := (hα₁.of_le (by simp)).contDiffAt hmem
      have hdy : ContDiffAt ℝ (0 : ℕ) (deriv y) x := by
        simpa [iteratedDeriv_one] using
          contDiffAt_iteratedDeriv_nat (m := 0) (j := 1) (hy_cd.of_le (by norm_num))
      exact t0.add ((t0.add (((h0 hμ_cd).mul ha1).mul hdy)).add ((h0 hμ_cd).mul
        (contDiffAt_iteratedDeriv_nat (m := 0) (j := 2) (by simpa using hy_cd))))
    · change ContDiffAt ℝ (1 : ℕ) (fun t ↦ jetPartial 2 L 1 t (jetVec 2 y t)) x
      rw [hjp 1 (by decide)]
      exact ((hμ_cd.of_le (by norm_num)).mul
        (hα₁.contDiffAt hmem)).mul (hy_cd.of_le (by norm_num))
    · change ContDiffAt ℝ (2 : ℕ) (fun t ↦ jetPartial 2 L 2 t (jetVec 2 y t)) x
      rw [hjp 2 (by decide)]; exact hμ_cd.mul hy_cd
  rw [show riccati1PotentialLagrangian α x₀ a = pullbackJetLagrangian 2 (fun u ↦ a * Real.exp u) L
      from funext fun t ↦ funext fun w ↦ riccati1PotentialLagrangian_eq_pullback α x₀ a t w,
    eulerLagrangeOrder_comp_dependent hφ hW hLdiff hLp,
    ((Real.hasDerivAt_exp (W x)).const_mul a).deriv,
    eulerLagrangeOrder_riccati1LinearLagrangian hS hconn hx₀ hx hα₁ hα₀ hy_cd]
  have hrc := riccatiChainExpr_deriv_exp_eq (N := 1) α ha hW
  rw [nthOrderLinearOp_snoc_one, Fin.sum_univ_two] at hrc
  simp only [Fin.isValue, Fin.val_zero, iteratedDeriv_zero, Fin.val_one, iteratedDeriv_one] at hrc
  rw [hrc, show y = fun t ↦ a * Real.exp (W t) from rfl,
    show Real.exp (2 * W x) = Real.exp (W x) * Real.exp (W x) by rw [← Real.exp_add, two_mul]]
  field_simp [mul_ne_zero ha (Real.exp_ne_zero (W x))]; ring

/-- Vanishing equivalence for `riccati1PotentialLagrangian` when `a ≠ 0`. -/
theorem eulerLagrangeOrder_riccati1PotentialLagrangian_eq_zero_iff {α : Fin 2 → ℝ → ℝ}
    {S : Set ℝ} (hS : IsOpen S) (hconn : S.OrdConnected) {x₀ x : ℝ} (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hα₁ : ContDiffOn ℝ 1 (α 1) S) (hα₀ : ContinuousOn (α 0) S)
    {a : ℝ} (ha : a ≠ 0) {W : ℝ → ℝ} (hW : ContDiffAt ℝ 2 W x) :
    eulerLagrangeOrder 2 (riccati1PotentialLagrangian α x₀ a) W x = 0 ↔
      riccatiChainExpr 1 α (deriv W) x = 0 := by
  have hne : 2 * a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * W x) ≠ 0 := by
    positivity [riccati1IntegratingFactor_pos (α 1) x₀ x]
  rw [eulerLagrangeOrder_riccati1PotentialLagrangian hS hconn hx₀ hx hα₁ hα₀ a hW,
    mul_eq_zero, or_iff_right hne]

/-! ### 3. Gauge Reduction to a Regular Quadratic First-Order Lagrangian in `W` -/

/-- Gauge-reduced quadratic first-order Lagrangian `a^2 μ(x) exp(2 q) (α₀(x) - v^2)`. -/
noncomputable def riccati1ReducedLagrangian (α : Fin 2 → ℝ → ℝ) (x₀ a v q x : ℝ) : ℝ :=
  a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * q) * (α 0 x - v ^ 2)
theorem riccati1ReducedLagrangian_def (α : Fin 2 → ℝ → ℝ) (x₀ a : ℝ) :
    riccati1ReducedLagrangian α x₀ a = fun v q x ↦
      a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * q) * (α 0 x - v ^ 2) := rfl
@[simp, grind =] theorem riccati1ReducedLagrangian_apply (α : Fin 2 → ℝ → ℝ)
    (x₀ a v q x : ℝ) : riccati1ReducedLagrangian α x₀ a v q x =
      a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * q) * (α 0 x - v ^ 2) := rfl

private lemma lagrangianVelDeriv_riccati1Reduced (α : Fin 2 → ℝ → ℝ) (x₀ a v q x : ℝ) :
    TauCeti.lagrangianVelDeriv
        (fun (u, y, t) ↦ riccati1ReducedLagrangian α x₀ a u y t) v q x =
      -2 * a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * q) * v := by
  rw [TauCeti.lagrangianVelDeriv_def, show deriv (fun u ↦
      riccati1ReducedLagrangian α x₀ a u q x) v = _ from
    (((hasDerivAt_pow 2 v).const_sub (α 0 x)).const_mul _).deriv]; ring

/-- Subtracting `totalJetDeriv 2` of `a^2 μ exp(2 u₀) u₁` gives `riccati1ReducedLagrangian`. -/
theorem riccati1PotentialLagrangian_sub_totalJetDeriv {α : Fin 2 → ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : S.OrdConnected) {x₀ x : ℝ} (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hα₁ : ContinuousOn (α 1) S) (a : ℝ) (w : Fin 3 → ℝ) :
    riccati1PotentialLagrangian α x₀ a x w - totalJetDeriv 2
        (fun t u ↦ a ^ 2 * riccati1IntegratingFactor (α 1) x₀ t * Real.exp (2 * u 0) * u 1) x w =
      riccati1ReducedLagrangian α x₀ a (w 1) (w 0) x := by
  let μ := riccati1IntegratingFactor (α 1) x₀
  have hμ := hasDerivAt_riccati1IntegratingFactor hS hconn hx₀ hx hα₁
  rw [riccati1PotentialLagrangian_apply, totalJetDeriv_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
    Fin.succ_one_eq_two, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rw [(((hμ.const_mul (a ^ 2)).mul_const (Real.exp (2 * w 0))).mul_const (w 1)).deriv,
    ((hasDerivAt_exp_two_mul (a ^ 2 * μ x) (w 0)).mul_const (w 1)).deriv,
    ((hasDerivAt_id' (w 1)).const_mul _).deriv, riccati1ReducedLagrangian_apply]; ring

/-- Direct 1D Euler–Lagrange evaluation of `riccati1ReducedLagrangian` along `W`. -/
theorem eulerLagrange1D_riccati1ReducedLagrangian {α : Fin 2 → ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : S.OrdConnected) {x₀ x : ℝ} (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hα₁ : ContinuousOn (α 1) S) (a : ℝ) {W : ℝ → ℝ} (hW : ContDiffAt ℝ 2 W x) :
    TauCeti.eulerLagrange1D (fun (v, q, t) ↦ riccati1ReducedLagrangian α x₀ a v q t) W x =
      -2 * a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * W x) *
        riccatiChainExpr 1 α (deriv W) x := by
  let μ := riccati1IntegratingFactor (α 1) x₀
  have hμ := hasDerivAt_riccati1IntegratingFactor hS hconn hx₀ hx hα₁
  have hm_fun : TauCeti.lagrangianMomentum
      (fun (v, q, t) ↦ riccati1ReducedLagrangian α x₀ a v q t) W =
      fun t ↦ -2 * a ^ 2 * μ t * Real.exp (2 * W t) * deriv W t :=
    funext fun t ↦ by rw [TauCeti.lagrangianMomentum_def, lagrangianVelDeriv_riccati1Reduced]
  have hm_deriv := ((hμ.const_mul (-2 * a ^ 2)).mul
    (((hW.differentiableAt two_ne_zero).hasDerivAt).const_mul 2).exp).mul
    (hasDerivAt_iteratedDeriv_one hW)
  have hpos := (hasDerivAt_exp_two_mul (a ^ 2 * μ x) (W x)).mul_const (α 0 x - deriv W x ^ 2)
  rw [TauCeti.eulerLagrange1D_def, hm_fun,
    show (fun t ↦ -2 * a ^ 2 * μ t * Real.exp (2 * W t) * deriv W t) =
      ((fun t ↦ -2 * a ^ 2 * μ t) * fun t ↦ Real.exp (2 * W t)) * deriv W from rfl,
    hm_deriv.deriv, TauCeti.lagrangianPosDeriv_def,
    show deriv (fun q ↦ riccati1ReducedLagrangian α x₀ a (deriv W x) q x) (W x) = _ from
      hpos.deriv,
    riccatiChainExpr_one, ← iteratedDeriv_one, ← iteratedDeriv_succ]
  simp only [Pi.mul_apply]; ring

/-- Equivalence of `riccati1ReducedLagrangian` with `riccatiChainExpr` and the potential EL. -/
theorem eulerLagrange1D_riccati1ReducedLagrangian_eq_zero_iff {α : Fin 2 → ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hconn : S.OrdConnected) {x₀ x : ℝ} (hx₀ : x₀ ∈ S) (hx : x ∈ S)
    (hα₁ : ContDiffOn ℝ 1 (α 1) S) (hα₀ : ContinuousOn (α 0) S)
    {a : ℝ} (ha : a ≠ 0) {W : ℝ → ℝ} (hW : ContDiffAt ℝ 2 W x) :
    (TauCeti.eulerLagrange1D (fun (v, q, t) ↦ riccati1ReducedLagrangian α x₀ a v q t) W x = 0 ↔
        riccatiChainExpr 1 α (deriv W) x = 0) ∧
      eulerLagrangeOrder 2 (riccati1PotentialLagrangian α x₀ a) W x = -TauCeti.eulerLagrange1D
        (fun (v, q, t) ↦ riccati1ReducedLagrangian α x₀ a v q t) W x := by
  have hne : -2 * a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * W x) ≠ 0 := by
    rw [neg_mul, neg_mul, neg_mul, neg_ne_zero]
    positivity [riccati1IntegratingFactor_pos (α 1) x₀ x]
  exact ⟨by rw [eulerLagrange1D_riccati1ReducedLagrangian hS hconn hx₀ hx hα₁.continuousOn a hW,
      mul_eq_zero, or_iff_right hne],
    by rw [eulerLagrangeOrder_riccati1PotentialLagrangian hS hconn hx₀ hx hα₁ hα₀ a hW,
      eulerLagrange1D_riccati1ReducedLagrangian hS hconn hx₀ hx hα₁.continuousOn a hW]; ring⟩

/-- Second velocity derivative of `riccati1ReducedLagrangian` is `-2 a^2 μ(x) exp(2 q) ≠ 0`. -/
theorem riccati1ReducedLagrangian_regular (α : Fin 2 → ℝ → ℝ) (x₀ : ℝ) {a : ℝ} (ha : a ≠ 0)
    (v q x : ℝ) :
    iteratedDeriv 2 (fun w ↦ riccati1ReducedLagrangian α x₀ a w q x) v =
        -2 * a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * q) ∧
      deriv (fun w ↦ TauCeti.lagrangianVelDeriv
          (fun (u, y, t) ↦ riccati1ReducedLagrangian α x₀ a u y t) w q x) v =
        -2 * a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * q) ∧
      iteratedDeriv 2 (fun w ↦ riccati1ReducedLagrangian α x₀ a w q x) v ≠ 0 := by
  let c := -2 * a ^ 2 * riccati1IntegratingFactor (α 1) x₀ x * Real.exp (2 * q)
  have h2 : deriv (fun w ↦ TauCeti.lagrangianVelDeriv
      (fun (u, y, t) ↦ riccati1ReducedLagrangian α x₀ a u y t) w q x) v = c := by
    simp only [lagrangianVelDeriv_riccati1Reduced]; simp [c]
  have h3 : iteratedDeriv 2 (fun w ↦ riccati1ReducedLagrangian α x₀ a w q x) v = c := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h2
  refine ⟨h3, h2, h3 ▸ ?_⟩
  dsimp [c]; rw [neg_mul, neg_mul, neg_mul]
  exact neg_ne_zero.mpr (by positivity [riccati1IntegratingFactor_pos (α 1) x₀ x])

/-! ### 4. Erratum 1: First-Order No-Go Theorem and Frozen Counterexample -/

/-- No `C¹` affine-velocity Lagrangian `B(q, t) v + C(q, t)` yields a nonzero multiple of
`riccatiChainExpr 1 α ω x` via `TauCeti.eulerLagrange1D`. -/
theorem no_firstOrder_affineVel_lagrangian_for_riccati1 (α : Fin 2 → ℝ → ℝ)
    {B C : ℝ × ℝ → ℝ} (hB : ContDiff ℝ 1 B) (hC : ContDiff ℝ 1 C) {c : ℝ} (hc : c ≠ 0) :
    ¬ ∀ ω : ℝ → ℝ, ContDiff ℝ 2 ω → ∀ x : ℝ,
      TauCeti.eulerLagrange1D (fun (v, q, t) ↦ B (q, t) * v + C (q, t)) ω x =
        c * riccatiChainExpr 1 α ω x := by
  intro h; have h0 := h (fun _ ↦ 0) contDiff_const 0; have hid := h id contDiff_id 0
  have he {ω : ℝ → ℝ} (hω : ContDiffAt ℝ 2 ω 0) :=
    TauCeti.eulerLagrange1D_affineVel_eq_sub isOpen_univ hB.contDiffOn hC.contDiffOn
      hω (Set.mem_univ _)
  rw [he contDiffAt_const, riccatiChainExpr_one] at h0
  rw [he contDiffAt_id, riccatiChainExpr_one] at hid
  simp only [id_eq, deriv_const', deriv_id] at h0 hid; exact hc (by linarith)

/-- `TauCeti.eulerLagrange1D` on the frozen-prefactor Lagrangian is `μ₀' - μ₀ (2 ω + α₁)`. -/
theorem eulerLagrange1D_riccati1FrozenLagrangian (μ₀ α₁ α₀ ω : ℝ → ℝ) (x : ℝ) :
    TauCeti.eulerLagrange1D (fun (v, q, t) ↦ μ₀ t * (v + q ^ 2 + α₁ t * q + α₀ t)) ω x =
      deriv μ₀ x - μ₀ x * (2 * ω x + α₁ x) := by
  have hm : TauCeti.lagrangianMomentum
      (fun (v, q, t) ↦ μ₀ t * (v + q ^ 2 + α₁ t * q + α₀ t)) ω = μ₀ := funext fun t ↦ by
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    simpa only [mul_one] using ((((hasDerivAt_id' (deriv ω t)).add_const _).add_const _).add_const
      _).const_mul (μ₀ t) |>.deriv
  have hpos := (((((hasDerivAt_pow 2 (ω x)).const_add (deriv ω x)).fun_add
    ((hasDerivAt_id' (ω x)).const_mul (α₁ x))).add_const (α₀ x)).const_mul (μ₀ x)).deriv
  rw [TauCeti.eulerLagrange1D_def, hm, TauCeti.lagrangianPosDeriv_def,
    show deriv (fun q ↦ μ₀ x * (deriv ω x + q ^ 2 + α₁ x * q + α₀ x)) (ω x) = _ from hpos]
  ring

/-- Frozen-prefactor first-order counterexample: independent of `α₀`, and `0` at `(![1, 0], 0, 0)`
while `riccatiChainExpr 1 ![1, 0] 0 0 = 1 ≠ 0`. -/
theorem erratum_riccati1_frozen_firstOrder_counterexample :
    (∀ a x₀ : ℝ, ∀ α₁ α₀ α₀' W₀ ω : ℝ → ℝ, ∀ x : ℝ,
      let μ₀ : ℝ → ℝ := fun t ↦ a ^ 2 * riccati1IntegratingFactor α₁ x₀ t * Real.exp (2 * W₀ t)
      TauCeti.eulerLagrange1D (fun (v, q, t) ↦ μ₀ t * (v + q ^ 2 + α₁ t * q + α₀ t)) ω x =
        TauCeti.eulerLagrange1D (fun (v, q, t) ↦ μ₀ t * (v + q ^ 2 + α₁ t * q + α₀' t)) ω x) ∧
    (let α : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 0]
      let μ₀ : ℝ → ℝ := fun t ↦
        1 ^ 2 * riccati1IntegratingFactor (α 1) 0 t * Real.exp (2 * (0 : ℝ → ℝ) t)
      TauCeti.eulerLagrange1D (fun (v, q, t) ↦ μ₀ t * (v + q ^ 2 + α 1 t * q + α 0 t)) 0 0 = 0 ∧
        riccatiChainExpr 1 α 0 0 = 1 ∧ riccatiChainExpr 1 α 0 0 ≠ 0) := by
  refine ⟨by intro a x₀ α₁ α₀ α₀' W₀ ω x μ₀; rw [eulerLagrange1D_riccati1FrozenLagrangian,
    eulerLagrange1D_riccati1FrozenLagrangian], ?_⟩; intro α μ₀
  have hμ : μ₀ = fun _ ↦ 1 := funext fun t ↦ by simp [μ₀, α, riccati1IntegratingFactor_apply]
  refine ⟨by rw [eulerLagrange1D_riccati1FrozenLagrangian, hμ]; simp [α],
    by rw [riccatiChainExpr_one]; simp [α], by rw [riccatiChainExpr_one]; simp [α]⟩

/-! ### 5. Non-Vacuity Witnesses -/

private lemma witness_el_univ {α : Fin 2 → ℝ → ℝ} (h1 : ContDiffOn ℝ 1 (α 1) Set.univ)
    (h0 : ContinuousOn (α 0) Set.univ) {W : ℝ → ℝ} (t : ℝ) (hW : ContDiffAt ℝ 2 W t)
    (hrc : riccatiChainExpr 1 α (deriv W) t = 0) :
    eulerLagrangeOrder 2 (riccati1PotentialLagrangian α 0 1) W t = 0 ∧
      TauCeti.eulerLagrange1D (fun (v, q, s) ↦ riccati1ReducedLagrangian α 0 1 v q s) W t = 0 :=
  ⟨by rw [eulerLagrangeOrder_riccati1PotentialLagrangian isOpen_univ ordConnected_univ
      (Set.mem_univ 0) (Set.mem_univ t) h1 h0 1 hW, hrc, mul_zero],
   by rw [eulerLagrange1D_riccati1ReducedLagrangian isOpen_univ ordConnected_univ
      (Set.mem_univ 0) (Set.mem_univ t) h1.continuousOn 1 hW, hrc, mul_zero]⟩

private lemma el_pot_univ_ne {α : Fin 2 → ℝ → ℝ} (h1 : ContDiffOn ℝ 1 (α 1) Set.univ)
    (h0 : ContinuousOn (α 0) Set.univ) {W : ℝ → ℝ} (t : ℝ) (hW : ContDiffAt ℝ 2 W t)
    (hrc : riccatiChainExpr 1 α (deriv W) t ≠ 0) :
    eulerLagrangeOrder 2 (riccati1PotentialLagrangian α 0 1) W t ≠ 0 := by
  rw [eulerLagrangeOrder_riccati1PotentialLagrangian isOpen_univ ordConnected_univ
    (Set.mem_univ 0) (Set.mem_univ t) h1 h0 1 hW]
  exact mul_ne_zero (by positivity [riccati1IntegratingFactor_pos (α 1) 0 t]) hrc

/-- Exponential (`α = ![0, 1]`, `W(x) = -x`) and trigonometric (`α = ![1, 0]`, `W = log ∘ cos`
on `(-π / 2, π / 2)`) non-vacuity witnesses for both Euler–Lagrange formulations. -/
theorem witness_riccati1_varCoeff_and_trig (x : ℝ) :
    let α₁ : Fin 2 → ℝ → ℝ := ![fun _ ↦ 0, fun _ ↦ 1]
    let W₁ : ℝ → ℝ := fun t ↦ -t
    let U : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    let α₂ : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 0]
    let W₂ : ℝ → ℝ := Real.log ∘ Real.cos
    (riccati1IntegratingFactor (α₁ 1) 0 x = Real.exp x ∧
      eulerLagrangeOrder 2 (riccati1PotentialLagrangian α₁ 0 1) W₁ x = 0 ∧
      TauCeti.eulerLagrange1D
        (fun (v, q, t) ↦ riccati1ReducedLagrangian α₁ 0 1 v q t) W₁ x = 0 ∧
      eulerLagrangeOrder 2 (riccati1PotentialLagrangian α₁ 0 1) id x ≠ 0) ∧
    ((∀ t ∈ U,
        eulerLagrangeOrder 2 (riccati1PotentialLagrangian α₂ 0 1) W₂ t = 0 ∧
        TauCeti.eulerLagrange1D
          (fun (v, q, s) ↦ riccati1ReducedLagrangian α₂ 0 1 v q s) W₂ t = 0) ∧
      IsRiccatiChainSolOn 1 α₂ (deriv W₂) U ∧
      eulerLagrangeOrder 2 (riccati1PotentialLagrangian α₂ 0 1) 0 0 ≠ 0) := by
  intro α₁ W₁ U α₂ W₂
  have hrc₁ : riccatiChainExpr 1 α₁ (deriv W₁) x = 0 := by
    rw [riccatiChainExpr_one, show deriv W₁ = fun _ ↦ -1 from funext fun _ ↦ by simp [W₁]]
    simp [α₁]
  have hrc_id : riccatiChainExpr 1 α₁ (deriv id) x ≠ 0 := by
    rw [riccatiChainExpr_one, show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from funext deriv_id]; simp [α₁]
  have hcos_pos : ∀ t ∈ U, 0 < Real.cos t := fun t ht ↦ Real.cos_pos_of_mem_Ioo ht
  have hEq₂ : Set.EqOn (deriv W₂) (fun t ↦ -Real.tan t) U := fun t ht ↦ by
    simpa [W₂, Function.comp_def, Real.tan_eq_sin_div_cos, neg_div] using
      ((Real.hasDerivAt_cos t).log (hcos_pos t ht).ne').deriv
  have hrc₂ : ∀ t ∈ U, riccatiChainExpr 1 α₂ (deriv W₂) t = 0 := fun t ht ↦ by
    rw [riccatiChainExpr_congr_nhds α₂ (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hEq₂)]
    exact witness_neg_tan_order_one_and_three.1.2 t ht
  have hW₂ : ∀ t ∈ U, ContDiffAt ℝ 2 W₂ t := fun t ht ↦
    Real.contDiff_cos.contDiffAt.log (hcos_pos t ht).ne'
  have h1 := witness_el_univ contDiffOn_const continuousOn_const x contDiffAt_id.neg hrc₁
  refine ⟨⟨by simp [riccati1IntegratingFactor_apply, α₁], h1.1, h1.2,
      el_pot_univ_ne contDiffOn_const continuousOn_const x contDiffAt_id hrc_id⟩,
    ⟨fun t ht ↦ witness_el_univ contDiffOn_const continuousOn_const t (hW₂ t ht) (hrc₂ t ht),
      ⟨fun t ht _ ↦ ?_, hrc₂⟩, el_pot_univ_ne contDiffOn_const continuousOn_const
        (W := fun _ ↦ 0) 0 contDiffAt_const (by rw [riccatiChainExpr_one]; simp [α₂])⟩⟩
  rw [Nat.sub_self, iteratedDeriv_zero]
  have hd : ContDiffAt ℝ 1 (deriv W₂) t := by
    simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv_nat (m := 1) (j := 1) (hW₂ t ht)
  exact ⟨hd.of_le (by norm_num), hd.differentiableAt one_ne_zero⟩

/-- Non-constant variable-coefficient witness for `α = ![1, id]` (`W(t) = -(t^2 / 2)`). -/
theorem witness_riccati1_nonconst_coeff (x : ℝ) :
    let α : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, id]
    let W : ℝ → ℝ := fun t ↦ -(t ^ 2 / 2)
    eulerLagrangeOrder 2 (riccati1PotentialLagrangian α 0 1) W x = 0 ∧
      TauCeti.eulerLagrange1D (fun (v, q, t) ↦ riccati1ReducedLagrangian α 0 1 v q t) W x = 0 ∧
      eulerLagrangeOrder 2 (riccati1PotentialLagrangian α 0 1) 0 x ≠ 0 := by
  intro α W
  have hrc : riccatiChainExpr 1 α (deriv W) x = 0 := by
    rw [riccatiChainExpr_one, show deriv W = fun t ↦ -t from funext fun t ↦
      (((hasDerivAt_pow 2 t).div_const 2).neg.congr_deriv (by ring)).deriv,
      show deriv (fun t : ℝ ↦ -t) x = -1 from by simp]; simp [α]; ring
  have hα₁_cd : ContDiffOn ℝ 1 (α 1) Set.univ := contDiff_id.contDiffOn
  have hw := witness_el_univ hα₁_cd continuousOn_const x
    ((contDiffAt_id.pow 2).div_const 2).neg hrc
  exact ⟨hw.1, hw.2, el_pot_univ_ne hα₁_cd continuousOn_const (W := fun _ ↦ 0) x contDiffAt_const
    (by rw [riccatiChainExpr_one]; simp [α])⟩

end Papers.arxiv_2406_17529

end
