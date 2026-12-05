module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Order.LiminfLimsup

/-!
# Core Definitions for Stability of Long-Run Functionals under Markov Controls

Defines the controlled transition kernels, uniform ergodicity `(UE)`, kernel convergence,
multiplicative minorization `(ME)`, average-reward and risk-sensitive long-run functionals,
span seminorm, risk-sensitive Bellman operator, hitting/return times, embedded return kernel,
and cycle/recurrence conditions `(EC)`, `(ER)`, `(PR)` from Lukasz Stettner,
*Stability of long run functionals with respect to stationary Markov controls* (`arXiv:2412.00587`).

## Main declarations

* `Papers.arxiv_2412_00587.constControlKernel`,
  `Papers.arxiv_2412_00587.controlledKernel`: constant and Markov-feedback transition kernels.
* `Papers.arxiv_2412_00587.UniformErgodicKernel`,
  `Papers.arxiv_2412_00587.ControlKernelConverges`,
  `Papers.arxiv_2412_00587.MinorizationEquivKernel`: ergodicity and convergence hypotheses.
* `Papers.arxiv_2412_00587.averageRewardFunctional`,
  `Papers.arxiv_2412_00587.riskSensitiveEventRate`,
  `Papers.arxiv_2412_00587.riskSensitiveCostRate`: long-run average and risk-sensitive costs.
* `Papers.arxiv_2412_00587.spanNorm`, `Papers.arxiv_2412_00587.riskBellmanOp`: span seminorm
  and risk-sensitive dynamic programming operator.
* `Papers.arxiv_2412_00587.firstEntranceTime`, `Papers.arxiv_2412_00587.returnTimeAfterExit`,
  `Papers.arxiv_2412_00587.embeddedReturnMeasure`,
  `Papers.arxiv_2412_00587.EmbeddedCycleBound`,
  `Papers.arxiv_2412_00587.EmbeddedUniformErgodic`,
  `Papers.arxiv_2412_00587.PositiveRecurrenceBound`,
  `Papers.arxiv_2412_00587.renewalInvariantMeasure`: cycle renewal definitions.

## Source correspondence

`main.tex` (`arXiv:2412.00587`):
* Section 1 (lines 95–136): `constControlKernel`, `controlledKernel`, `UniformErgodicKernel`,
  `averageRewardFunctional`, `riskSensitiveEventRate`, `riskSensitiveCostRate`.
* Section 2 (line 196): `ControlKernelConverges`.
* Section 3 (lines 262–271): `MinorizationEquivKernel`, `spanNorm`, `riskBellmanOp`.
* Section 4 (lines 376–410): `firstEntranceTime`, `returnTimeAfterExit`,
  `embeddedReturnMeasure`, `EmbeddedCycleBound`, `EmbeddedUniformErgodic`,
  `PositiveRecurrenceBound`, `renewalInvariantMeasure`.

## Formalization Notes

None in this definitions module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Controlled Markov Kernels and Path Laws -/

section ControlledKernels

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- Transition kernel `P^a(x, ·)` induced by a constant control parameter `a : U`. -/
def constControlKernel (P : Kernel (E × U) E) (a : U) : Kernel E E :=
  P.comap (fun x ↦ (x, a)) (measurable_id.prodMk measurable_const)

theorem constControlKernel_def (P : Kernel (E × U) E) (a : U) :
    constControlKernel P a = P.comap (fun x ↦ (x, a)) (measurable_id.prodMk measurable_const) := by
  rfl

@[simp]
theorem constControlKernel_apply (P : Kernel (E × U) E) (a : U) (x : E) :
    constControlKernel P a x = P (x, a) := by
  rw [constControlKernel_def, Kernel.comap_apply]

instance instIsMarkovKernelConstControlKernel (P : Kernel (E × U) E) [IsMarkovKernel P] (a : U) :
    IsMarkovKernel (constControlKernel P a) := by
  rw [constControlKernel_def]; infer_instance

/-- Transition kernel `P^{u(x)}(x, ·)` induced by a measurable stationary Markov control
`u : E → U`. -/
def controlledKernel (P : Kernel (E × U) E) (u : E → U) (hu : Measurable u) : Kernel E E :=
  P.comap (fun x ↦ (x, u x)) (measurable_id.prodMk hu)

theorem controlledKernel_def (P : Kernel (E × U) E) (u : E → U) (hu : Measurable u) :
    controlledKernel P u hu = P.comap (fun x ↦ (x, u x)) (measurable_id.prodMk hu) := by
  rfl

@[simp]
theorem controlledKernel_apply (P : Kernel (E × U) E) (u : E → U) (hu : Measurable u) (x : E) :
    controlledKernel P u hu x = P (x, u x) := by
  rw [controlledKernel_def, Kernel.comap_apply]

instance instIsMarkovKernelControlledKernel (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u) : IsMarkovKernel (controlledKernel P u hu) := by
  rw [controlledKernel_def]; infer_instance

/-- Canonical law on path space `ℕ → E` of the Markov chain controlled by `u` starting at `x`. -/
def controlledChainLaw (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u) (x : E) : Measure (ℕ → E) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac x) (controlledKernel P u hu)

theorem controlledChainLaw_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u) (x : E) :
    controlledChainLaw P u hu x =
      TauCeti.Probability.markovChainLaw (Measure.dirac x) (controlledKernel P u hu) := by
  rfl

instance instIsProbabilityMeasureControlledChainLaw (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u) (x : E) :
    IsProbabilityMeasure (controlledChainLaw P u hu x) := by
  rw [controlledChainLaw_def]; infer_instance

/-- Uniform ergodicity condition `(UE)` with contraction bound `Δ < 1`:
`P^a(x, B) - P^{a'}(x', B) ≤ Δ` uniformly over `x, x' ∈ E`, `a, a' ∈ U`, and measurable `B`. -/
def UniformErgodicKernel (P : Kernel (E × U) E) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ Δ < 1 ∧
    ∀ (x x' : E) (a a' : U) ⦃B : Set E⦄, MeasurableSet B →
      (constControlKernel P a x).real B - (constControlKernel P a' x').real B ≤ Δ

theorem uniformErgodicKernel_iff {P : Kernel (E × U) E} {Δ : ℝ} :
    UniformErgodicKernel P Δ ↔
      0 ≤ Δ ∧ Δ < 1 ∧
        ∀ (x x' : E) (a a' : U) ⦃B : Set E⦄, MeasurableSet B →
          (constControlKernel P a x).real B - (constControlKernel P a' x').real B ≤ Δ :=
  Iff.rfl

/-- Pointwise total-variation convergence condition `(m1)` for a sequence of Markov controls:
`sup_{B ∈ ℰ} |P^{u_n(x)}(x, B) - P^{u(x)}(x, B)| → 0` for every `x ∈ E`. -/
def ControlKernelConverges (P : Kernel (E × U) E)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u) : Prop :=
  ∀ x : E,
    Tendsto (fun n ↦ tvDist (controlledKernel P (u_n n) (hu_n n) x) (controlledKernel P u hu x) / 2)
      atTop (𝓝 0)

theorem controlKernelConverges_iff {P : Kernel (E × U) E}
    {u_n : ℕ → E → U} {hu_n : ∀ n, Measurable (u_n n)} {u : E → U} {hu : Measurable u} :
    ControlKernelConverges P u_n hu_n u hu ↔
      ∀ x : E,
        Tendsto
          (fun n ↦ tvDist (controlledKernel P (u_n n) (hu_n n) x) (controlledKernel P u hu x) / 2)
          atTop (𝓝 0) :=
  Iff.rfl

/-- Multiplicative minorization / equivalence condition `(ME)`: there exist `1 ≤ m` and `1 ≤ K`
such that `(P^u)^m(x, B) ≤ K * (P^u)^m(x', B)` uniformly over all controls `u`, states `x, x'`,
and measurable sets `B`. -/
def MinorizationEquivKernel (P : Kernel (E × U) E) (m : ℕ) (K : ℝ) : Prop :=
  1 ≤ m ∧ 1 ≤ K ∧
    ∀ (u : E → U) (hu : Measurable u) (x x' : E) ⦃B : Set E⦄, MeasurableSet B →
      ((controlledKernel P u hu ^ m : Kernel E E) x).real B ≤
        K * ((controlledKernel P u hu ^ m : Kernel E E) x').real B

theorem minorizationEquivKernel_iff {P : Kernel (E × U) E} {m : ℕ} {K : ℝ} :
    MinorizationEquivKernel P m K ↔
      1 ≤ m ∧ 1 ≤ K ∧
        ∀ (u : E → U) (hu : Measurable u) (x x' : E) ⦃B : Set E⦄, MeasurableSet B →
          ((controlledKernel P u hu ^ m : Kernel E E) x).real B ≤
            K * ((controlledKernel P u hu ^ m : Kernel E E) x').real B :=
  Iff.rfl

end ControlledKernels

/-! ### Long-Run Average and Risk-Sensitive Functionals -/

section Functionals

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- Long-run average reward per unit time `J_x(u)`:
`liminf_{n → ∞} (1 / n) E_x^u [∑_{i=0}^{n-1} c(X_i^u, u(X_i^u))]`. -/
def averageRewardFunctional (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : E → U → ℝ) (u : E → U) (hu : Measurable u) (x : E) : ℝ :=
  Filter.liminf
    (fun n : ℕ ↦
      (1 / (n : ℝ)) *
        ∫ ω, ∑ i ∈ Finset.range n, c (ω i) (u (ω i)) ∂(controlledChainLaw P u hu x))
    atTop

theorem averageRewardFunctional_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : E → U → ℝ) (u : E → U) (hu : Measurable u) (x : E) :
    averageRewardFunctional P c u hu x =
      Filter.liminf
        (fun n : ℕ ↦
          (1 / (n : ℝ)) *
            ∫ ω, ∑ i ∈ Finset.range n, c (ω i) (u (ω i)) ∂(controlledChainLaw P u hu x))
        atTop := by
  rfl

/-- Risk-sensitive empirical occupation functional `λ_x^{u, α}(B)` for `α ≠ 0`:
`liminf_{n → ∞} (1 / (α * n)) ln E_x^u [exp(α ∑_{i=0}^{n-1} 1_B(X_i^u))]`. -/
def riskSensitiveEventRate (P : Kernel (E × U) E) [IsMarkovKernel P]
    (B : Set E) (α : ℝ) (u : E → U) (hu : Measurable u) (x : E) : ℝ :=
  Filter.liminf
    (fun n : ℕ ↦
      (1 / (α * (n : ℝ))) *
        Real.log
          (∫ ω, Real.exp (α * ∑ i ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (ω i))
            ∂(controlledChainLaw P u hu x)))
    atTop

theorem riskSensitiveEventRate_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (B : Set E) (α : ℝ) (u : E → U) (hu : Measurable u) (x : E) :
    riskSensitiveEventRate P B α u hu x =
      Filter.liminf
        (fun n : ℕ ↦
          (1 / (α * (n : ℝ))) *
            Real.log
              (∫ ω, Real.exp (α * ∑ i ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (ω i))
                ∂(controlledChainLaw P u hu x)))
        atTop := by
  rfl

/-- Risk-sensitive cost rate `I_x^α(u)`:
`liminf_{n → ∞} (1 / n) ln E_x^u [exp(α ∑_{i=0}^{n-1} c(X_i^u, u(X_i^u)))]`. -/
def riskSensitiveCostRate (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : E → U → ℝ) (α : ℝ) (u : E → U) (hu : Measurable u) (x : E) : ℝ :=
  Filter.liminf
    (fun n : ℕ ↦
      (1 / (n : ℝ)) *
        Real.log
          (∫ ω, Real.exp (α * ∑ i ∈ Finset.range n, c (ω i) (u (ω i)))
            ∂(controlledChainLaw P u hu x)))
    atTop

theorem riskSensitiveCostRate_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : E → U → ℝ) (α : ℝ) (u : E → U) (hu : Measurable u) (x : E) :
    riskSensitiveCostRate P c α u hu x =
      Filter.liminf
        (fun n : ℕ ↦
          (1 / (n : ℝ)) *
            Real.log
              (∫ ω, Real.exp (α * ∑ i ∈ Finset.range n, c (ω i) (u (ω i)))
                ∂(controlledChainLaw P u hu x)))
        atTop := by
  rfl

end Functionals

/-! ### Span Seminorm and Risk-Sensitive Bellman Operator -/

section SpanAndBellman

variable {E U : Type*}

/-- Span seminorm `‖g‖_{sp} = sup_{x ∈ E} g(x) - inf_{x' ∈ E} g(x')` of a real-valued function. -/
def spanNorm (g : E → ℝ) : ℝ :=
  sSup (Set.range g) - sInf (Set.range g)

theorem spanNorm_def (g : E → ℝ) :
    spanNorm g = sSup (Set.range g) - sInf (Set.range g) := by
  rfl

theorem spanNorm_nonneg {g : E → ℝ} (hbdd : BddBelow (Set.range g) ∧ BddAbove (Set.range g)) :
    0 ≤ spanNorm g := by
  by_cases hE : Nonempty E
  · obtain ⟨x⟩ := hE
    rw [spanNorm_def]
    linarith [csInf_le hbdd.1 ⟨x, rfl⟩, le_csSup hbdd.2 ⟨x, rfl⟩]
  · rw [not_nonempty_iff] at hE
    simp [spanNorm_def, Set.range_eq_empty]

@[simp]
theorem spanNorm_const (c : ℝ) : spanNorm (fun _ : E ↦ c) = 0 := by
  by_cases hE : Nonempty E
  · simp [spanNorm_def, Set.range_const]
  · rw [not_nonempty_iff] at hE
    simp [spanNorm_def, Set.range_eq_empty]

theorem abs_sub_le_spanNorm {g : E → ℝ} (hbdd : BddBelow (Set.range g) ∧ BddAbove (Set.range g))
    (x y : E) : |g x - g y| ≤ spanNorm g := by
  rw [spanNorm_def, abs_sub_le_iff]
  have hx1 : g x ≤ sSup (Set.range g) := le_csSup hbdd.2 ⟨x, rfl⟩
  have hx2 : sInf (Set.range g) ≤ g x := csInf_le hbdd.1 ⟨x, rfl⟩
  have hy1 : g y ≤ sSup (Set.range g) := le_csSup hbdd.2 ⟨y, rfl⟩
  have hy2 : sInf (Set.range g) ≤ g y := csInf_le hbdd.1 ⟨y, rfl⟩
  constructor <;> linarith

theorem spanNorm_le_of_forall_sub_le [Nonempty E] {g : E → ℝ} {M : ℝ}
    (h : ∀ x y : E, g x - g y ≤ M) : spanNorm g ≤ M := by
  rw [spanNorm_def, sub_le_iff_le_add]
  refine csSup_le (Set.range_nonempty g) ?_
  rintro _ ⟨x, rfl⟩
  rw [← sub_le_iff_le_add']
  refine le_csInf (Set.range_nonempty g) ?_
  rintro _ ⟨y, rfl⟩
  linarith [h x y]

theorem spanNorm_le_two_mul_bound [Nonempty E] {g : E → ℝ} {M : ℝ}
    (hb : ∀ x : E, |g x| ≤ M) : spanNorm g ≤ 2 * M :=
  spanNorm_le_of_forall_sub_le fun x y ↦ by
    have hx := abs_le.mp (hb x)
    have hy := abs_le.mp (hb y)
    linarith

theorem spanNorm_add_const (g : E → ℝ) (c : ℝ)
    (hbdd : BddBelow (Set.range g) ∧ BddAbove (Set.range g)) :
    spanNorm (fun x ↦ g x + c) = spanNorm g := by
  by_cases hE : Nonempty E
  · have hbdd' : BddBelow (Set.range fun x ↦ g x + c) ∧ BddAbove (Set.range fun x ↦ g x + c) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨m, hm⟩ := hbdd.1
        exact ⟨m + c, by rintro _ ⟨x, rfl⟩; linarith [hm ⟨x, rfl⟩]⟩
      · obtain ⟨M, hM⟩ := hbdd.2
        exact ⟨M + c, by rintro _ ⟨x, rfl⟩; linarith [hM ⟨x, rfl⟩]⟩
    refine le_antisymm ?_ ?_
    · refine spanNorm_le_of_forall_sub_le fun x y ↦ ?_
      have h := (abs_sub_le_iff.mp (abs_sub_le_spanNorm hbdd x y)).1
      linarith
    · refine spanNorm_le_of_forall_sub_le fun x y ↦ ?_
      have h := (abs_sub_le_iff.mp (abs_sub_le_spanNorm hbdd' x y)).1
      linarith
  · rw [not_nonempty_iff] at hE
    simp [spanNorm_def, Set.range_eq_empty]

theorem spanNorm_add_le {g₁ g₂ : E → ℝ}
    (hb₁ : BddBelow (Set.range g₁) ∧ BddAbove (Set.range g₁))
    (hb₂ : BddBelow (Set.range g₂) ∧ BddAbove (Set.range g₂)) :
    spanNorm (fun x ↦ g₁ x + g₂ x) ≤ spanNorm g₁ + spanNorm g₂ := by
  by_cases hE : Nonempty E
  · refine spanNorm_le_of_forall_sub_le fun x y ↦ ?_
    have h1 := (abs_sub_le_iff.mp (abs_sub_le_spanNorm hb₁ x y)).1
    have h2 := (abs_sub_le_iff.mp (abs_sub_le_spanNorm hb₂ x y)).1
    linarith
  · rw [not_nonempty_iff] at hE
    simp [spanNorm_def, Set.range_eq_empty]

theorem exists_shift_abs_le_spanNorm [Nonempty E] {g : E → ℝ}
    (hbdd : BddBelow (Set.range g) ∧ BddAbove (Set.range g)) :
    ∃ c : ℝ, ∀ x : E, |g x - c| ≤ spanNorm g := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  exact ⟨g x₀, fun x ↦ abs_sub_le_spanNorm hbdd x x₀⟩

/-- Risk-sensitive Bellman operator
`(Ψ^{u, α} g)(x) = f(x) + (1 / α) ln ∫ e^{α g(y)} P^{u(x)}(x, dy)`. -/
def riskBellmanOp [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) (f : E → ℝ) (α : ℝ) (u : E → U) (hu : Measurable u)
    (g : E → ℝ) (x : E) : ℝ :=
  f x + (1 / α) * Real.log (∫ y, Real.exp (α * g y) ∂(controlledKernel P u hu x))

theorem riskBellmanOp_def [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) (f : E → ℝ) (α : ℝ) (u : E → U) (hu : Measurable u)
    (g : E → ℝ) (x : E) :
    riskBellmanOp P f α u hu g x =
      f x + (1 / α) * Real.log (∫ y, Real.exp (α * g y) ∂(controlledKernel P u hu x)) := by
  rfl

@[simp]
theorem riskBellmanOp_const [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (f : E → ℝ) {α : ℝ} (hα : α ≠ 0)
    (u : E → U) (hu : Measurable u) (c : ℝ) (x : E) :
    riskBellmanOp P f α u hu (fun _ ↦ c) x = f x + c := by
  rw [riskBellmanOp_def, integral_const]
  simp [Measure.real, measure_univ, Real.log_exp, inv_mul_cancel_left₀ hα]

theorem riskBellmanOp_add_const [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (f : E → ℝ) {α : ℝ} (hα : α ≠ 0)
    (u : E → U) (hu : Measurable u) {g : E → ℝ}
    (hint : ∀ x, Integrable (fun y ↦ Real.exp (α * g y)) (controlledKernel P u hu x))
    (c : ℝ) (x : E) :
    riskBellmanOp P f α u hu (fun y ↦ g y + c) x = riskBellmanOp P f α u hu g x + c := by
  rw [riskBellmanOp_def, riskBellmanOp_def]
  have hfun : (fun y ↦ Real.exp (α * (g y + c))) =
      fun y ↦ Real.exp (α * c) * Real.exp (α * g y) := by
    ext y; rw [mul_add, Real.exp_add, mul_comm]
  rw [hfun, integral_const_mul]
  have hpos : 0 < ∫ y, Real.exp (α * g y) ∂(controlledKernel P u hu x) :=
    integral_exp_pos (hint x)
  rw [Real.log_mul (Real.exp_ne_zero _) hpos.ne', Real.log_exp]
  field_simp [hα]
  ring

end SpanAndBellman

/-! ### Hitting Times, Return Times, and Embedded Renewal Chain -/

section Renewal

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- First entrance time `D_B(ω) = inf {s ≥ 0 : ω s ∈ B}` on path space `ℕ → E`. -/
def firstEntranceTime (B : Set E) (ω : ℕ → E) : ℕ∞ :=
  MeasureTheory.hittingAfter (fun (n : ℕ) (ω' : ℕ → E) ↦ ω' n) B 0 ω

omit [MeasurableSpace E] in
theorem firstEntranceTime_def (B : Set E) (ω : ℕ → E) :
    firstEntranceTime B ω =
      MeasureTheory.hittingAfter (fun (n : ℕ) (ω' : ℕ → E) ↦ ω' n) B 0 ω := by
  rfl

/-- Return time `τ_R(ω) = D_{R₁ᶜ}(ω) + D_R(θ_{D_{R₁ᶜ}(ω)} ω)` after exiting `R₁`. -/
def returnTimeAfterExit (R R₁ : Set E) (ω : ℕ → E) : ℕ∞ :=
  let d₁ := firstEntranceTime R₁ᶜ ω
  if d₁ = ⊤ then ⊤ else d₁ + firstEntranceTime R (fun s ↦ ω (d₁.toNat + s))

omit [MeasurableSpace E] in
theorem returnTimeAfterExit_def (R R₁ : Set E) (ω : ℕ → E) :
    returnTimeAfterExit R R₁ ω =
      let d₁ := firstEntranceTime R₁ᶜ ω
      if d₁ = ⊤ then ⊤ else d₁ + firstEntranceTime R (fun s ↦ ω (d₁.toNat + s)) := by
  rfl

/-- Probability distribution on `R` of `X_{τ_R}^u` starting from `x : R` (restricted to the event
`τ_R < ∞`). -/
def embeddedReturnMeasure (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (u : E → U) (hu : Measurable u) (x : R) : Measure R :=
  (((controlledChainLaw P u hu x.1).restrict {ω | returnTimeAfterExit R R₁ ω ≠ ⊤}).map
    (fun ω ↦ ω (returnTimeAfterExit R R₁ ω).toNat)).comap Subtype.val

theorem embeddedReturnMeasure_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (u : E → U) (hu : Measurable u) (x : R) :
    embeddedReturnMeasure P R R₁ u hu x =
      (((controlledChainLaw P u hu x.1).restrict {ω | returnTimeAfterExit R R₁ ω ≠ ⊤}).map
        (fun ω ↦ ω (returnTimeAfterExit R R₁ ω).toNat)).comap Subtype.val := by
  rfl

/-- Second-moment cycle excursion bound `(EC)`:
`sup_{x ∈ R} sup_{u ∈ 𝒰} E_x^u[(τ_R)^2] < ∞`. -/
def EmbeddedCycleBound (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (M₂ : ℝ) : Prop :=
  0 < M₂ ∧
    ∀ (u : E → U) (hu : Measurable u) (x : E), x ∈ R →
      ∫⁻ ω, ((returnTimeAfterExit R R₁ ω : ℝ≥0∞) ^ 2) ∂(controlledChainLaw P u hu x) ≤
        ENNReal.ofReal M₂

theorem embeddedCycleBound_iff {P : Kernel (E × U) E} [IsMarkovKernel P]
    {R R₁ : Set E} {M₂ : ℝ} :
    EmbeddedCycleBound P R R₁ M₂ ↔
      0 < M₂ ∧
        ∀ (u : E → U) (hu : Measurable u) (x : E), x ∈ R →
          ∫⁻ ω, ((returnTimeAfterExit R R₁ ω : ℝ≥0∞) ^ 2) ∂(controlledChainLaw P u hu x) ≤
            ENNReal.ofReal M₂ :=
  Iff.rfl

/-- Uniform ergodicity `(ER)` of the embedded return transition `Π^u` on `R`:
`sup_{x, x' ∈ R} sup_{u ∈ 𝒰} sup_{B ∈ ℬ(R)} |Π^u(x, B) - Π^u(x', B)| ≤ Δ_R < 1`. -/
def EmbeddedUniformErgodic (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (Δ_R : ℝ) : Prop :=
  0 ≤ Δ_R ∧ Δ_R < 1 ∧
    ∀ (u : E → U) (hu : Measurable u) (x x' : R) ⦃B : Set R⦄, MeasurableSet B →
      (embeddedReturnMeasure P R R₁ u hu x).real B -
        (embeddedReturnMeasure P R R₁ u hu x').real B ≤ Δ_R

theorem embeddedUniformErgodic_iff {P : Kernel (E × U) E} [IsMarkovKernel P]
    {R R₁ : Set E} {Δ_R : ℝ} :
    EmbeddedUniformErgodic P R R₁ Δ_R ↔
      0 ≤ Δ_R ∧ Δ_R < 1 ∧
        ∀ (u : E → U) (hu : Measurable u) (x x' : R) ⦃B : Set R⦄, MeasurableSet B →
          (embeddedReturnMeasure P R R₁ u hu x).real B -
            (embeddedReturnMeasure P R R₁ u hu x').real B ≤ Δ_R :=
  Iff.rfl

/-- Positive recurrence condition `(PR)`:
`sup_{x ∈ E} sup_{u ∈ 𝒰} E_x^u[D_R] < ∞`. -/
def PositiveRecurrenceBound (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R : Set E) (M₁ : ℝ) : Prop :=
  0 < M₁ ∧
    ∀ (u : E → U) (hu : Measurable u) (x : E),
      ∫⁻ ω, (firstEntranceTime R ω : ℝ≥0∞) ∂(controlledChainLaw P u hu x) ≤
        ENNReal.ofReal M₁

theorem positiveRecurrenceBound_iff {P : Kernel (E × U) E} [IsMarkovKernel P]
    {R : Set E} {M₁ : ℝ} :
    PositiveRecurrenceBound P R M₁ ↔
      0 < M₁ ∧
        ∀ (u : E → U) (hu : Measurable u) (x : E),
          ∫⁻ ω, (firstEntranceTime R ω : ℝ≥0∞) ∂(controlledChainLaw P u hu x) ≤
            ENNReal.ofReal M₁ :=
  Iff.rfl

/-- Khasminskii cycle-occupation invariant measure formula `(408)` on `E` induced by an
embedded stationary probability measure `μ` on `R`:
`π^u(B) = (∫_R E_x^u[∑_{i=0}^{τ_R - 1} 1_B(X_i^u)] μ(dx)) / (∫_R E_x^u[τ_R] μ(dx))`. -/
def renewalInvariantMeasure (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (u : E → U) (hu : Measurable u) (μ : Measure R) : Measure E :=
  let denom : ℝ≥0∞ :=
    ∫⁻ x : R,
      (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x.1)) ∂μ
  denom⁻¹ •
    (μ.bind fun x : R ↦
      (controlledChainLaw P u hu x.1).bind fun ω ↦
        Measure.sum fun i : Fin (returnTimeAfterExit R R₁ ω).toNat ↦ Measure.dirac (ω i.1))

theorem renewalInvariantMeasure_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (u : E → U) (hu : Measurable u) (μ : Measure R) :
    renewalInvariantMeasure P R R₁ u hu μ =
      (∫⁻ x : R,
        (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x.1))
        ∂μ)⁻¹ •
        (μ.bind fun x : R ↦
          (controlledChainLaw P u hu x.1).bind fun ω ↦
            Measure.sum fun i : Fin (returnTimeAfterExit R R₁ ω).toNat ↦
              Measure.dirac (ω i.1)) := by
  rfl

end Renewal

end Papers.arxiv_2412_00587
