module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Pozharskiy, Armin Nurkanović, Moritz
   Diehl, "Finite Elements with Switch Detection for Numerical Optimal Control of Projected
   Dynamical Systems", arXiv:2404.05367, https://arxiv.org/abs/2404.05367. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for Projected Dynamical Systems and Dynamic Complementarity Systems

This module defines the constrained feasible set, active index set, Linear Independence Constraint
Qualification (LICQ), Bouligand tangent cone, regular normal cone, linearized tangent cone,
complementarity predicates, the three dynamical system formulations (Projected Dynamical System,
minimum-norm First-Order Sweeping Process, and Dynamic Complementarity System), mode index sets
(strongly active, weakly active, inactive), switching predicates, and the continuous-time optimal
control problem.

## Main declarations

- `Papers.arxiv_2404_05367.feasibleSet`, `activeSet`, `constraintNLP`, `HasLICQAt`: finitely
  defined constraint set `C = {x | ∀ i, 0 ≤ c i x}`, active indices, and LICQ.
- `Papers.arxiv_2404_05367.regularNormalCone`, `linearizedTangentCone`: polar of the Bouligand
  tangent cone on `C` (empty outside `C`) and linearized polyhedral tangent cone.
- `Papers.arxiv_2404_05367.complementarity`, `gradSum`: algebraic complementarity
  `0 ≤ a ⊥ b ≥ 0` and weighted constraint gradient sum `∑ i, lam i • ∇ (c i) x`.
- `Papers.arxiv_2404_05367.IsPDSVelocity`, `IsMinNormSweepingVelocity`, `IsDCSVelocity`,
  `IsPDSTrajectory`, `IsMinNormFOSwPTrajectory`, `IsDCSTrajectory`: pointwise and trajectory-level
  formulations of PDS, minimum-norm FOSwP, and DCS.
- `Papers.arxiv_2404_05367.stronglyActiveSet`, `weaklyActiveSet`, `inactiveSet`: partition of
  constraint indices into strongly active, weakly active, and inactive modes.
- `Papers.arxiv_2404_05367.BecomesActiveAt`, `BecomesInactiveAt`, `BecomesInactiveAtLiteral`:
  switching events at a time `tHat`.
- `Papers.arxiv_2404_05367.ContinuousOCPFeasible`: feasibility predicate for the controlled DCS
  optimal control problem.

## Source correspondence

Corresponds to the Notation paragraph and Section II (`sec:PDS`, `eq:PDS`, `eq:MSP`, `eq:GCS`,
`eq:ocp`, `sec:types-of-switches`, `eq:activity-sets`) of `cdc2024_fesd_pds.tex`
(`arXiv:2404.05367`).

## Formalization Notes

In the definition of a constraint becoming inactive (`cdc2024_fesd_pds.tex:318`), the source writes
the half-closed interval `[tHat, tHat + ε)` for membership in the inactive set, which cannot hold
at `tHat` for any continuous `c_k ∘ x`; `BecomesInactiveAt` uses the open right interval
`(tHat, tHat + ε)`, while `BecomesInactiveAtLiteral` records the literal source wording for the
impossibility result in `Switches.lean`.
-/

public section

namespace Papers.arxiv_2404_05367

open MeasureTheory Set
open scoped InnerProductSpace

/-! ### Feasible set, active set, complementarity, and NLP interface -/

section BasicDefs

variable {H : Type*} {nc : ℕ}

/-- The finitely defined feasible set `C = {x : H | ∀ i : Fin nc, 0 ≤ c i x}`. -/
def feasibleSet (c : Fin nc → H → ℝ) : Set H :=
  {x : H | ∀ i : Fin nc, 0 ≤ c i x}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (c : Fin nc → H → ℝ) :
    feasibleSet c = {x : H | ∀ i : Fin nc, 0 ≤ c i x} := by rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp] theorem mem_feasibleSet_iff {c : Fin nc → H → ℝ} {x : H} :
    x ∈ feasibleSet c ↔ ∀ i : Fin nc, 0 ≤ c i x := by rfl

/-- The active constraint index set `A(x) = {i : Fin nc | c i x = 0}`. -/
def activeSet (c : Fin nc → H → ℝ) (x : H) : Set (Fin nc) :=
  {i : Fin nc | c i x = 0}

/-- Definitional unfolding of `activeSet`. -/
theorem activeSet_def (c : Fin nc → H → ℝ) (x : H) :
    activeSet c x = {i : Fin nc | c i x = 0} := by rfl

/-- Membership characterization for `activeSet`. -/
@[simp] theorem mem_activeSet_iff {c : Fin nc → H → ℝ} {x : H} {i : Fin nc} :
    i ∈ activeSet c x ↔ c i x = 0 := by rfl

/-- Auxiliary `Optimization.NonlinearProgram` with zero objective, no equality constraints, and
inequality constraints `c : Fin nc → H → ℝ`, interfacing with `PaperLib` LICQ results. -/
def constraintNLP (c : Fin nc → H → ℝ) : Optimization.NonlinearProgram H Empty (Fin nc) where
  obj := fun _ ↦ 0
  eqCon := Empty.elim
  ineqCon := c

/-- Definitional unfolding of `constraintNLP`. -/
theorem constraintNLP_def (c : Fin nc → H → ℝ) :
    constraintNLP c = ⟨fun _ ↦ 0, Empty.elim, c⟩ := by rfl

@[simp] theorem constraintNLP_obj (c : Fin nc → H → ℝ) (x : H) :
    (constraintNLP c).obj x = 0 := by rfl

@[simp] theorem constraintNLP_ineqCon (c : Fin nc → H → ℝ) (i : Fin nc) (x : H) :
    (constraintNLP c).ineqCon i x = c i x := by rfl

/-- Feasibility of `constraintNLP c` is equivalent to membership in `feasibleSet c`. -/
theorem constraintNLP_isFeasible_iff (c : Fin nc → H → ℝ) (x : H) :
    (constraintNLP c).IsFeasible x ↔ x ∈ feasibleSet c := by
  simp [Optimization.NonlinearProgram.isFeasible_iff, constraintNLP_def]

@[simp] theorem constraintNLP_feasibleSet (c : Fin nc → H → ℝ) :
    (constraintNLP c).feasibleSet = feasibleSet c := by
  ext x; simp [Optimization.NonlinearProgram.mem_feasibleSet_iff]

@[simp] theorem constraintNLP_activeSet (c : Fin nc → H → ℝ) (x : H) :
    (constraintNLP c).activeSet x = activeSet c x := by
  ext i; simp [Optimization.NonlinearProgram.mem_activeSet_iff]

/-- Closedness of `feasibleSet c` when every constraint function `c i` is continuous. -/
theorem isClosed_feasibleSet [TopologicalSpace H] {c : Fin nc → H → ℝ}
    (hc : ∀ i : Fin nc, Continuous (c i)) : IsClosed (feasibleSet c) := by
  rw [show feasibleSet c = ⋂ i : Fin nc, {x : H | 0 ≤ c i x} by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (hc i)

/-- Algebraic complementarity `0 ≤ a ⊥ b ≥ 0`, meaning `0 ≤ a`, `0 ≤ b`, and `a * b = 0`. -/
def complementarity (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a * b = 0

/-- Definitional unfolding of `complementarity`. -/
theorem complementarity_def (a b : ℝ) :
    complementarity a b = (0 ≤ a ∧ 0 ≤ b ∧ a * b = 0) := by rfl

/-- Characterization of `complementarity`. -/
@[simp] theorem complementarity_iff {a b : ℝ} :
    complementarity a b ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by rfl

/-! ### Activity mode partition and switching predicates -/

/-- Strongly active constraint index set `S(x, λ) = {k | c_k(x) = 0 ∧ λ_k > 0}`. -/
def stronglyActiveSet (c : Fin nc → H → ℝ) (x : H) (lam : Fin nc → ℝ) : Set (Fin nc) :=
  {k : Fin nc | c k x = 0 ∧ 0 < lam k}

/-- Definitional unfolding of `stronglyActiveSet`. -/
theorem stronglyActiveSet_def (c : Fin nc → H → ℝ) (x : H) (lam : Fin nc → ℝ) :
    stronglyActiveSet c x lam = {k : Fin nc | c k x = 0 ∧ 0 < lam k} := by rfl

@[simp] theorem mem_stronglyActiveSet_iff {c : Fin nc → H → ℝ} {x : H} {lam : Fin nc → ℝ}
    {k : Fin nc} :
    k ∈ stronglyActiveSet c x lam ↔ c k x = 0 ∧ 0 < lam k := by rfl

/-- Weakly active constraint index set `W(x, λ) = {k | c_k(x) = 0 ∧ λ_k = 0}`. -/
def weaklyActiveSet (c : Fin nc → H → ℝ) (x : H) (lam : Fin nc → ℝ) : Set (Fin nc) :=
  {k : Fin nc | c k x = 0 ∧ lam k = 0}

/-- Definitional unfolding of `weaklyActiveSet`. -/
theorem weaklyActiveSet_def (c : Fin nc → H → ℝ) (x : H) (lam : Fin nc → ℝ) :
    weaklyActiveSet c x lam = {k : Fin nc | c k x = 0 ∧ lam k = 0} := by rfl

@[simp] theorem mem_weaklyActiveSet_iff {c : Fin nc → H → ℝ} {x : H} {lam : Fin nc → ℝ}
    {k : Fin nc} :
    k ∈ weaklyActiveSet c x lam ↔ c k x = 0 ∧ lam k = 0 := by rfl

/-- Inactive constraint index set `I(x, λ) = {k | c_k(x) > 0 ∧ λ_k = 0}`. -/
def inactiveSet (c : Fin nc → H → ℝ) (x : H) (lam : Fin nc → ℝ) : Set (Fin nc) :=
  {k : Fin nc | 0 < c k x ∧ lam k = 0}

/-- Definitional unfolding of `inactiveSet`. -/
theorem inactiveSet_def (c : Fin nc → H → ℝ) (x : H) (lam : Fin nc → ℝ) :
    inactiveSet c x lam = {k : Fin nc | 0 < c k x ∧ lam k = 0} := by rfl

@[simp] theorem mem_inactiveSet_iff {c : Fin nc → H → ℝ} {x : H} {lam : Fin nc → ℝ}
    {k : Fin nc} :
    k ∈ inactiveSet c x lam ↔ 0 < c k x ∧ lam k = 0 := by rfl

/-- Under algebraic complementarity `0 ≤ c_k(x) ⊥ λ_k ≥ 0`, the three sets `stronglyActiveSet`,
`weaklyActiveSet`, and `inactiveSet` are pairwise disjoint and cover `Fin nc`. -/
theorem mode_sets_partition {c : Fin nc → H → ℝ} {x : H} {lam : Fin nc → ℝ}
    (hcomp : ∀ k : Fin nc, complementarity (c k x) (lam k)) :
    Disjoint (stronglyActiveSet c x lam) (weaklyActiveSet c x lam) ∧
      Disjoint (stronglyActiveSet c x lam) (inactiveSet c x lam) ∧
      Disjoint (weaklyActiveSet c x lam) (inactiveSet c x lam) ∧
      stronglyActiveSet c x lam ∪ weaklyActiveSet c x lam ∪ inactiveSet c x lam = univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro k hs hw; exact absurd hw.2 hs.2.ne'
  · rw [Set.disjoint_left]; intro k hs hi; exact absurd hs.1 hi.1.ne'
  · rw [Set.disjoint_left]; intro k hw hi; exact absurd hw.1 hi.1.ne'
  · ext k
    simp only [mem_union, mem_stronglyActiveSet_iff, mem_weaklyActiveSet_iff, mem_inactiveSet_iff,
      mem_univ, iff_true]
    obtain ⟨hc, hl, hmul⟩ := hcomp k
    rcases hc.eq_or_lt with hcz | hcpos
    · rcases hl.eq_or_lt with hlz | hlpos
      · exact Or.inl (Or.inr ⟨hcz.symm, hlz.symm⟩)
      · exact Or.inl (Or.inl ⟨hcz.symm, hlpos⟩)
    · have hlz : lam k = 0 := (mul_eq_zero.mp hmul).resolve_left hcpos.ne'
      exact Or.inr ⟨hcpos, hlz⟩

/-- Constraint `k` becomes active at `tHat`: for some `ε > 0`, `k ∈ I(x(t), λ(t))` on
`[tHat - ε, tHat)` and `k ∈ S(x(t), λ(t)) ∪ W(x(t), λ(t))` on `[tHat, tHat + ε)`. -/
def BecomesActiveAt (c : Fin nc → H → ℝ) (x : ℝ → H) (lam : ℝ → Fin nc → ℝ) (k : Fin nc)
    (tHat : ℝ) : Prop :=
  ∃ ε > 0,
    (∀ t ∈ Ico (tHat - ε) tHat, k ∈ inactiveSet c (x t) (lam t)) ∧
    (∀ t ∈ Ico tHat (tHat + ε),
      k ∈ stronglyActiveSet c (x t) (lam t) ∪ weaklyActiveSet c (x t) (lam t))

/-- Definitional unfolding of `BecomesActiveAt`. -/
theorem becomesActiveAt_def (c : Fin nc → H → ℝ) (x : ℝ → H) (lam : ℝ → Fin nc → ℝ) (k : Fin nc)
    (tHat : ℝ) :
    BecomesActiveAt c x lam k tHat =
      (∃ ε > 0,
        (∀ t ∈ Ico (tHat - ε) tHat, k ∈ inactiveSet c (x t) (lam t)) ∧
        (∀ t ∈ Ico tHat (tHat + ε),
          k ∈ stronglyActiveSet c (x t) (lam t) ∪ weaklyActiveSet c (x t) (lam t))) := by rfl

/-- Constraint `k` becomes inactive at `tHat` (repaired open-right interval): for some `ε > 0`,
`k ∉ I(x(t), λ(t))` on `[tHat - ε, tHat)` and `k ∈ I(x(t), λ(t))` on `(tHat, tHat + ε)`. -/
def BecomesInactiveAt (c : Fin nc → H → ℝ) (x : ℝ → H) (lam : ℝ → Fin nc → ℝ) (k : Fin nc)
    (tHat : ℝ) : Prop :=
  ∃ ε > 0,
    (∀ t ∈ Ico (tHat - ε) tHat, k ∉ inactiveSet c (x t) (lam t)) ∧
    (∀ t ∈ Ioo tHat (tHat + ε), k ∈ inactiveSet c (x t) (lam t))

/-- Definitional unfolding of `BecomesInactiveAt`. -/
theorem becomesInactiveAt_def (c : Fin nc → H → ℝ) (x : ℝ → H) (lam : ℝ → Fin nc → ℝ) (k : Fin nc)
    (tHat : ℝ) :
    BecomesInactiveAt c x lam k tHat =
      (∃ ε > 0,
        (∀ t ∈ Ico (tHat - ε) tHat, k ∉ inactiveSet c (x t) (lam t)) ∧
        (∀ t ∈ Ioo tHat (tHat + ε), k ∈ inactiveSet c (x t) (lam t))) := by rfl

/-- Literal source wording for a constraint becoming inactive at `tHat`, using the half-closed
right interval `[tHat, tHat + ε)`. -/
def BecomesInactiveAtLiteral (c : Fin nc → H → ℝ) (x : ℝ → H) (lam : ℝ → Fin nc → ℝ) (k : Fin nc)
    (tHat : ℝ) : Prop :=
  ∃ ε > 0,
    (∀ t ∈ Ico (tHat - ε) tHat, k ∉ inactiveSet c (x t) (lam t)) ∧
    (∀ t ∈ Ico tHat (tHat + ε), k ∈ inactiveSet c (x t) (lam t))

/-- Definitional unfolding of `BecomesInactiveAtLiteral`. -/
theorem becomesInactiveAtLiteral_def (c : Fin nc → H → ℝ) (x : ℝ → H) (lam : ℝ → Fin nc → ℝ)
    (k : Fin nc) (tHat : ℝ) :
    BecomesInactiveAtLiteral c x lam k tHat =
      (∃ ε > 0,
        (∀ t ∈ Ico (tHat - ε) tHat, k ∉ inactiveSet c (x t) (lam t)) ∧
        (∀ t ∈ Ico tHat (tHat + ε), k ∈ inactiveSet c (x t) (lam t))) := by rfl

end BasicDefs

/-! ### Cones in inner product spaces -/

section InnerProductCones

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {nc : ℕ}

/-- The regular normal cone `N_C(x)` defined as the polar cone of the Bouligand tangent cone
`posTangentConeAt C x` when `x ∈ C`, and `∅` when `x ∉ C`. -/
noncomputable def regularNormalCone (C : Set H) (x : H) : Set H :=
  @ite (Set H) (x ∈ C) (Classical.propDecidable _) (Optimization.polarCone (posTangentConeAt C x)) ∅

/-- Definitional unfolding of `regularNormalCone`. -/
theorem regularNormalCone_def (C : Set H) (x : H) :
    regularNormalCone C x =
      @ite (Set H) (x ∈ C) (Classical.propDecidable _)
        (Optimization.polarCone (posTangentConeAt C x)) ∅ := by rfl

/-- Membership characterization of `regularNormalCone`. -/
@[simp] theorem mem_regularNormalCone_iff {C : Set H} {x v : H} :
    v ∈ regularNormalCone C x ↔ x ∈ C ∧ ∀ d ∈ posTangentConeAt C x, ⟪v, d⟫_ℝ ≤ 0 := by
  rw [regularNormalCone_def]
  by_cases hx : x ∈ C
  · simp [hx, Optimization.mem_polarCone_iff]
  · simp [hx]

/-- On `C`, `regularNormalCone C x` is the polar cone of `posTangentConeAt C x`. -/
theorem regularNormalCone_of_mem {C : Set H} {x : H} (hx : x ∈ C) :
    regularNormalCone C x = Optimization.polarCone (posTangentConeAt C x) := by
  ext v; simp [hx, Optimization.mem_polarCone_iff]

/-- Outside `C`, `regularNormalCone C x` is empty. -/
theorem regularNormalCone_of_notMem {C : Set H} {x : H} (hx : x ∉ C) :
    regularNormalCone C x = ∅ := by
  ext v; simp [hx]

/-- Pointwise minimum-norm First-Order Sweeping Process (FOSwP) velocity relation:
`v ∈ f(x) - N_C(x)` and `‖v‖ ≤ ‖w‖` for every `w ∈ f(x) - N_C(x)`. -/
def IsMinNormSweepingVelocity (c : Fin nc → H → ℝ) (f : H → H) (x v : H) : Prop :=
  v ∈ (fun n ↦ f x - n) '' regularNormalCone (feasibleSet c) x ∧
    ∀ w ∈ (fun n ↦ f x - n) '' regularNormalCone (feasibleSet c) x, ‖v‖ ≤ ‖w‖

/-- Definitional unfolding of `IsMinNormSweepingVelocity`. -/
theorem isMinNormSweepingVelocity_def (c : Fin nc → H → ℝ) (f : H → H) (x v : H) :
    IsMinNormSweepingVelocity c f x v =
      (v ∈ (fun n ↦ f x - n) '' regularNormalCone (feasibleSet c) x ∧
        ∀ w ∈ (fun n ↦ f x - n) '' regularNormalCone (feasibleSet c) x, ‖v‖ ≤ ‖w‖) := by rfl

/-- Characterization of `IsMinNormSweepingVelocity`. -/
@[simp] theorem isMinNormSweepingVelocity_iff {c : Fin nc → H → ℝ} {f : H → H} {x v : H} :
    IsMinNormSweepingVelocity c f x v ↔
      v ∈ (fun n ↦ f x - n) '' regularNormalCone (feasibleSet c) x ∧
        ∀ w ∈ (fun n ↦ f x - n) '' regularNormalCone (feasibleSet c) x, ‖v‖ ≤ ‖w‖ := by rfl

/-- A Carathéodory trajectory `x : ℝ → H` of the minimum-norm First-Order Sweeping Process on
`[0, T]`: continuous on `[0, T]` and satisfying the minimum-norm differential inclusion
`x'(t) ∈ f(x(t)) - N_C(x(t))` for almost every `t ∈ (0, T)`. -/
def IsMinNormFOSwPTrajectory (c : Fin nc → H → ℝ) (f : H → H) (T : ℝ) (x : ℝ → H) : Prop :=
  ContinuousOn x (Icc 0 T) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∃ v, HasDerivAt x v t ∧ IsMinNormSweepingVelocity c f (x t) v

/-- Definitional unfolding of `IsMinNormFOSwPTrajectory`. -/
theorem isMinNormFOSwPTrajectory_def (c : Fin nc → H → ℝ) (f : H → H) (T : ℝ) (x : ℝ → H) :
    IsMinNormFOSwPTrajectory c f T x =
      (ContinuousOn x (Icc 0 T) ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          ∃ v, HasDerivAt x v t ∧ IsMinNormSweepingVelocity c f (x t) v) := by rfl

end InnerProductCones

/-! ### Complete Hilbert space gradients, LICQ, PDS, DCS, and OCP -/

section HilbertSystems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {nc : ℕ}

/-- Linear Independence Constraint Qualification (LICQ) at `x`: the gradients `∇ (c i) x` of the
active constraints `i ∈ activeSet c x` are linearly independent over `ℝ`. -/
def HasLICQAt (c : Fin nc → H → ℝ) (x : H) : Prop :=
  LinearIndependent ℝ (fun j : {j : Fin nc // c j x = 0} ↦ gradient (c j.1) x)

/-- Definitional unfolding of `HasLICQAt`. -/
theorem hasLICQAt_def (c : Fin nc → H → ℝ) (x : H) :
    HasLICQAt c x =
      LinearIndependent ℝ (fun j : {j : Fin nc // c j x = 0} ↦ gradient (c j.1) x) := by rfl

/-- Characterization of `HasLICQAt`. -/
theorem hasLICQAt_iff (c : Fin nc → H → ℝ) (x : H) :
    HasLICQAt c x ↔
      LinearIndependent ℝ (fun j : {j : Fin nc // c j x = 0} ↦ gradient (c j.1) x) := by rfl

/-- `HasLICQAt c x` is equivalent to `(constraintNLP c).HasLICQ x`. -/
theorem hasLICQAt_iff_constraintNLP (c : Fin nc → H → ℝ) (x : H) :
    HasLICQAt c x ↔ (constraintNLP c).HasLICQ x := by
  rw [Optimization.NonlinearProgram.hasLICQ_iff_gradient, hasLICQAt_iff]
  let e : {j : Fin nc // c j x = 0} ≃ Empty ⊕ {j : Fin nc // (constraintNLP c).ineqCon j x = 0} :=
    { toFun := Sum.inr
      invFun := fun s ↦ s.elim Empty.elim id
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ by cases s with | inl e => exact e.elim | inr _ => rfl }
  have h := linearIndependent_equiv (R := ℝ) (M := H) e
    (f := Sum.elim (fun i : Empty ↦ gradient ((constraintNLP c).eqCon i) x)
      (fun j : {j : Fin nc // (constraintNLP c).ineqCon j x = 0} ↦
        gradient ((constraintNLP c).ineqCon j.1) x))
  have hfun :
      (Sum.elim (fun i : Empty ↦ gradient ((constraintNLP c).eqCon i) x)
        (fun j : {j : Fin nc // (constraintNLP c).ineqCon j x = 0} ↦
          gradient ((constraintNLP c).ineqCon j.1) x) ∘ e) =
      (fun j : {j : Fin nc // c j x = 0} ↦ gradient (c j.1) x) := by
    funext j
    rfl
  rw [hfun] at h
  exact h

/-- The linearized polyhedral tangent cone `{v | ∀ i, c i x = 0 → 0 ≤ ⟪∇ (c i) x, v⟫_ℝ}`. -/
def linearizedTangentCone (c : Fin nc → H → ℝ) (x : H) : Set H :=
  {v : H | ∀ i : Fin nc, c i x = 0 → 0 ≤ ⟪gradient (c i) x, v⟫_ℝ}

/-- Definitional unfolding of `linearizedTangentCone`. -/
theorem linearizedTangentCone_def (c : Fin nc → H → ℝ) (x : H) :
    linearizedTangentCone c x =
      {v : H | ∀ i : Fin nc, c i x = 0 → 0 ≤ ⟪gradient (c i) x, v⟫_ℝ} := by rfl

/-- Membership characterization for `linearizedTangentCone`. -/
@[simp] theorem mem_linearizedTangentCone_iff {c : Fin nc → H → ℝ} {x v : H} :
    v ∈ linearizedTangentCone c x ↔ ∀ i : Fin nc, c i x = 0 → 0 ≤ ⟪gradient (c i) x, v⟫_ℝ := by
  rfl

/-- Weighted constraint gradient sum `∇ c(x) λ = ∑ i, lam i • ∇ (c i) x`. -/
noncomputable def gradSum (c : Fin nc → H → ℝ) (x : H) (lam : Fin nc → ℝ) : H :=
  ∑ i : Fin nc, lam i • gradient (c i) x

/-- Definitional unfolding of `gradSum`. -/
theorem gradSum_def (c : Fin nc → H → ℝ) (x : H) (lam : Fin nc → ℝ) :
    gradSum c x lam = ∑ i : Fin nc, lam i • gradient (c i) x := by rfl

/-- Evaluation of `gradSum`. -/
@[simp] theorem gradSum_apply (c : Fin nc → H → ℝ) (x : H) (lam : Fin nc → ℝ) :
    gradSum c x lam = ∑ i : Fin nc, lam i • gradient (c i) x := by rfl

/-- Pointwise Projected Dynamical System (PDS) velocity relation at `x ∈ feasibleSet c`:
`v = P_{T_C(x)}(f(x))`. -/
def IsPDSVelocity (c : Fin nc → H → ℝ) (f : H → H) (x v : H) : Prop :=
  x ∈ feasibleSet c ∧ v = Optimization.metricProj (posTangentConeAt (feasibleSet c) x) (f x)

/-- Definitional unfolding of `IsPDSVelocity`. -/
theorem isPDSVelocity_def (c : Fin nc → H → ℝ) (f : H → H) (x v : H) :
    IsPDSVelocity c f x v =
      (x ∈ feasibleSet c ∧
        v = Optimization.metricProj (posTangentConeAt (feasibleSet c) x) (f x)) := by rfl

/-- Characterization of `IsPDSVelocity`. -/
@[simp] theorem isPDSVelocity_iff {c : Fin nc → H → ℝ} {f : H → H} {x v : H} :
    IsPDSVelocity c f x v ↔
      x ∈ feasibleSet c ∧
        v = Optimization.metricProj (posTangentConeAt (feasibleSet c) x) (f x) := by rfl

/-- Pointwise Dynamic Complementarity System (DCS) velocity relation for multiplier `lam`:
`v = f(x) + ∇ c(x) λ` and `0 ≤ c_i(x) ⊥ λ_i ≥ 0` for all `i`. -/
def IsDCSVelocity (c : Fin nc → H → ℝ) (f : H → H) (x : H) (lam : Fin nc → ℝ) (v : H) : Prop :=
  v = f x + gradSum c x lam ∧ ∀ i : Fin nc, complementarity (c i x) (lam i)

/-- Definitional unfolding of `IsDCSVelocity`. -/
theorem isDCSVelocity_def (c : Fin nc → H → ℝ) (f : H → H) (x : H) (lam : Fin nc → ℝ) (v : H) :
    IsDCSVelocity c f x lam v =
      (v = f x + gradSum c x lam ∧ ∀ i : Fin nc, complementarity (c i x) (lam i)) := by rfl

/-- Characterization of `IsDCSVelocity`. -/
@[simp] theorem isDCSVelocity_iff {c : Fin nc → H → ℝ} {f : H → H} {x : H} {lam : Fin nc → ℝ}
    {v : H} :
    IsDCSVelocity c f x lam v ↔
      v = f x + gradSum c x lam ∧ ∀ i : Fin nc, complementarity (c i x) (lam i) := by rfl

/-- A Carathéodory trajectory `x : ℝ → H` of the PDS on `[0, T]`: continuous on `[0, T]`,
remaining in `feasibleSet c` for all `t ∈ [0, T]`, and satisfying
`HasDerivAt x (P_{T_C(x(t))}(f(x(t)))) t` for almost every `t ∈ (0, T)`. -/
def IsPDSTrajectory (c : Fin nc → H → ℝ) (f : H → H) (T : ℝ) (x : ℝ → H) : Prop :=
  ContinuousOn x (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, x t ∈ feasibleSet c) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∃ v, HasDerivAt x v t ∧ IsPDSVelocity c f (x t) v

/-- Definitional unfolding of `IsPDSTrajectory`. -/
theorem isPDSTrajectory_def (c : Fin nc → H → ℝ) (f : H → H) (T : ℝ) (x : ℝ → H) :
    IsPDSTrajectory c f T x =
      (ContinuousOn x (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, x t ∈ feasibleSet c) ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          ∃ v, HasDerivAt x v t ∧ IsPDSVelocity c f (x t) v) := by rfl

/-- A Carathéodory trajectory `(x, lam)` of the Dynamic Complementarity System on `[0, T]`:
`x` is continuous on `[0, T]`, complementarity `0 ≤ c_i(x(t)) ⊥ lam t i ≥ 0` holds for all
`t ∈ [0, T]`, and `x'(t) = f(x(t)) + ∇ c(x(t)) lam(t)` holds for almost every `t ∈ (0, T)`. -/
def IsDCSTrajectory (c : Fin nc → H → ℝ) (f : H → H) (T : ℝ) (x : ℝ → H)
    (lam : ℝ → Fin nc → ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, ∀ i : Fin nc, complementarity (c i (x t)) (lam t i)) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t

/-- Definitional unfolding of `IsDCSTrajectory`. -/
theorem isDCSTrajectory_def (c : Fin nc → H → ℝ) (f : H → H) (T : ℝ) (x : ℝ → H)
    (lam : ℝ → Fin nc → ℝ) :
    IsDCSTrajectory c f T x lam =
      (ContinuousOn x (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, ∀ i : Fin nc, complementarity (c i (x t)) (lam t i)) ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t) := by rfl

/-- Feasibility of a state-control-multiplier triple `(x, u, lam)` for the continuous-time
optimal control problem subject to controlled DCS dynamics, initial state `x0`, path constraints
`gp(x(t), u(t)) ≤ 0`, and terminal constraints `gt(x(T)) ≤ 0`. -/
def ContinuousOCPFeasible {U : Type*} {ngp ngt : ℕ} (c : Fin nc → H → ℝ) (f : H → U → H)
    (gp : Fin ngp → H → U → ℝ) (gt : Fin ngt → H → ℝ) (T : ℝ) (x0 : H)
    (x : ℝ → H) (u : ℝ → U) (lam : ℝ → Fin nc → ℝ) : Prop :=
  x 0 = x0 ∧
    ContinuousOn x (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, ∀ i : Fin nc, complementarity (c i (x t)) (lam t i)) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      HasDerivAt x (f (x t) (u t) + gradSum c (x t) (lam t)) t) ∧
    (∀ t ∈ Icc 0 T, ∀ j : Fin ngp, gp j (x t) (u t) ≤ 0) ∧
    (∀ j : Fin ngt, gt j (x T) ≤ 0)

/-- Definitional unfolding of `ContinuousOCPFeasible`. -/
theorem continuousOCPFeasible_def {U : Type*} {ngp ngt : ℕ} (c : Fin nc → H → ℝ) (f : H → U → H)
    (gp : Fin ngp → H → U → ℝ) (gt : Fin ngt → H → ℝ) (T : ℝ) (x0 : H)
    (x : ℝ → H) (u : ℝ → U) (lam : ℝ → Fin nc → ℝ) :
    ContinuousOCPFeasible c f gp gt T x0 x u lam =
      (x 0 = x0 ∧
        ContinuousOn x (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, ∀ i : Fin nc, complementarity (c i (x t)) (lam t i)) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          HasDerivAt x (f (x t) (u t) + gradSum c (x t) (lam t)) t) ∧
        (∀ t ∈ Icc 0 T, ∀ j : Fin ngp, gp j (x t) (u t) ≤ 0) ∧
        (∀ j : Fin ngt, gt j (x T) ≤ 0)) := by rfl

end HilbertSystems

end Papers.arxiv_2404_05367
