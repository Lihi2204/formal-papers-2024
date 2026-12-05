/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Complexity of linearized quadratic penalty for optimization with nonlinear equality
   constraints", arXiv:2402.15639 (v2), https://arxiv.org/abs/2402.15639, DOI:
   https://doi.org/10.1007/s10898-024-01456-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linearized Quadratic Penalty Method: Problem Formulation and Definitions

Core problem formulation, standing assumptions, penalty and linearized subproblem definitions,
first-order (KKT) optimality conditions, Kurdyka-Lojasiewicz property wrapper, and LQP iteration
predicate for El Bourkhissi and Necoara (`arXiv:2402.15639v2`, Sections 2-3).

## Main declarations

* `Papers.arxiv_2402_15639.penaltyFn`, `Papers.arxiv_2402_15639.penaltyGrad`:
  the quadratic penalty function `P_ρ(x) = f(x) + (ρ/2)‖F(x)‖^2` and its gradient.
* `Papers.arxiv_2402_15639.Assumption1`, `Papers.arxiv_2402_15639.fInf`,
  `Papers.arxiv_2402_15639.bddBelow_of_assumption1`,
  `Papers.arxiv_2402_15639.bddBelow_penalty_of_assumption1`:
  compact sublevel set hypothesis and Lemma 1.
* `Papers.arxiv_2402_15639.Assumption2Raw`, `Papers.arxiv_2402_15639.Assumption2`,
  `Papers.arxiv_2402_15639.Assumption3`: Lipschitz smoothness and LICQ,
  including the convexity repair on `S`, and bounded objective on `‖F(x)‖ ≤ 1`.
* `Papers.arxiv_2402_15639.IsFirstOrderSol`, `Papers.arxiv_2402_15639.IsEpsFirstOrderSol`,
  `Papers.arxiv_2402_15639.IsScaledEpsFirstOrderSol`:
  exact and `ε`-approximate KKT solutions.
* `Papers.arxiv_2402_15639.linObj`, `Papers.arxiv_2402_15639.linCon`,
  `Papers.arxiv_2402_15639.linearizedPenalty`, `Papers.arxiv_2402_15639.regLinearizedPenalty`,
  `Papers.arxiv_2402_15639.lqpStep`, `Papers.arxiv_2402_15639.IsLQPSequence`,
  `Papers.arxiv_2402_15639.adaptiveBetaBound`, `Papers.arxiv_2402_15639.gammaBoundV2`,
  `Papers.arxiv_2402_15639.gammaMax`:
  linearized quadratic penalty model, closed-form regularized step, adaptive regularization
  threshold `\eqref{eq_assu}`, and Algorithm 1.
* `Papers.arxiv_2402_15639.SatisfiesSmoothKLOn`, `Papers.arxiv_2402_15639.HasSmoothKLAt`:
  Kurdyka-Lojasiewicz property for smooth objectives.

## Source correspondence

Formalizes Section 2 (`\label{sec2}`: eq. `\eqref{eq1}`, Assumptions 1-3, Lemma 1, Definitions
1-2) and the algorithmic setup of Section 3 (`\label{sec3}`: eq. `\eqref{eq_assu}`, Algorithm 1)
of `revision4_corrected.tex` (`arXiv:2402.15639v2`).

## Formalization notes

See `README.md` (`## Formalization Notes`) regarding the omitted convexity condition on the compact
set `S` in `Assumption2` (disproved for `Assumption2Raw` via Case-1 counterexamples in
`Descent.lean`).
-/

public section

namespace Papers.arxiv_2402_15639

open Filter Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

/-! ### Quadratic penalty function and its gradient -/

section PenaltyBasic

variable {E : Type*} {G : Type*} [Norm G]

/-- Quadratic penalty objective `\mathcal{P}_\rho(x) = f(x) + \frac{\rho}{2} \|F(x)\|^2`
associated with the equality-constrained problem (1). -/
@[expose] def penaltyFn (f : E → ℝ) (F : E → G) (ρ : ℝ) (x : E) : ℝ :=
  f x + (ρ / 2) * ‖F x‖ ^ 2

theorem penaltyFn_def (f : E → ℝ) (F : E → G) (ρ : ℝ) (x : E) :
    penaltyFn f F ρ x = f x + (ρ / 2) * ‖F x‖ ^ 2 := rfl

@[simp]
theorem penaltyFn_apply (f : E → ℝ) (F : E → G) (ρ : ℝ) (x : E) :
    penaltyFn f F ρ x = f x + (ρ / 2) * ‖F x‖ ^ 2 := rfl

end PenaltyBasic

section PenaltyCont

variable {E : Type*} [TopologicalSpace E] {G : Type*} [SeminormedAddCommGroup G]

/-- Continuity of `penaltyFn f F ρ` when `f` and `F` are continuous. -/
theorem continuous_penaltyFn {f : E → ℝ} {F : E → G} {ρ : ℝ}
    (hf : Continuous f) (hF : Continuous F) : Continuous (penaltyFn f F ρ) := by
  unfold penaltyFn
  fun_prop

end PenaltyCont

section PenaltyGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Gradient `\nabla \mathcal{P}_\rho(x) = \nabla f(x) + \rho J_F(x)^* F(x)` of the
quadratic penalty function. -/
@[expose] def penaltyGrad (f : E → ℝ) (F : E → G) (ρ : ℝ) (x : E) : E :=
  gradient f x + ρ • (fderiv ℝ F x).adjoint (F x)

theorem penaltyGrad_def (f : E → ℝ) (F : E → G) (ρ : ℝ) (x : E) :
    penaltyGrad f F ρ x = gradient f x + ρ • (fderiv ℝ F x).adjoint (F x) := rfl

@[simp]
theorem penaltyGrad_apply (f : E → ℝ) (F : E → G) (ρ : ℝ) (x : E) :
    penaltyGrad f F ρ x = gradient f x + ρ • (fderiv ℝ F x).adjoint (F x) := rfl

/-- When `f` and `F` are differentiable at `x`, `penaltyGrad f F ρ x` is the gradient of
`penaltyFn f F ρ` at `x`. -/
theorem hasGradientAt_penaltyFn {f : E → ℝ} {F : E → G} {ρ : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    HasGradientAt (penaltyFn f F ρ) (penaltyGrad f F ρ x) x := by
  have h1 : HasGradientAt f (gradient f x) x := hf.hasGradientAt
  have h2 : HasGradientAt (fun y ↦ (ρ / 2) * ‖F y‖ ^ 2)
      (ρ • (fderiv ℝ F x).adjoint (F x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmul := hF.hasFDerivAt.norm_sq.const_mul (ρ / 2)
    convert hmul using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, innerSL_apply_apply, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, penaltyGrad, map_add]
  exact h1.add h2

/-- When `f` and `F` are differentiable at `x`,
`gradient (penaltyFn f F ρ) x = penaltyGrad f F ρ x`. -/
theorem gradient_penaltyFn {f : E → ℝ} {F : E → G} {ρ : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    gradient (penaltyFn f F ρ) x = penaltyGrad f F ρ x :=
  (hasGradientAt_penaltyFn hf hF).gradient

end PenaltyGrad

/-! ### Standing assumptions and Lemma 1 -/

section Assumption1Sec

/-- Assumption 1: every sublevel set `{x | f(x) ≤ α}` is compact (empty or
compact). -/
@[expose] def Assumption1 {E : Type*} [TopologicalSpace E] (f : E → ℝ) : Prop :=
  ∀ α : ℝ, IsCompact {x : E | f x ≤ α}

theorem assumption1_def {E : Type*} [TopologicalSpace E] (f : E → ℝ) :
    Assumption1 f = ∀ α : ℝ, IsCompact {x : E | f x ≤ α} := rfl

@[simp]
theorem assumption1_iff {E : Type*} [TopologicalSpace E] {f : E → ℝ} :
    Assumption1 f ↔ ∀ α : ℝ, IsCompact {x : E | f x ≤ α} := Iff.rfl

/-- Sufficient criterion for `Assumption1` when every sublevel set is norm-bounded in a
proper normed space (Remark 1). -/
theorem assumption1_of_sublevel_subset_closedBall
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {f : E → ℝ}
    (hf : Continuous f) (hbdd : ∀ α : ℝ, ∃ R : ℝ, ∀ x : E, f x ≤ α → ‖x‖ ≤ R) :
    Assumption1 f := by
  intro α
  obtain ⟨R, hR⟩ := hbdd α
  have hclosed : IsClosed {x : E | f x ≤ α} := isClosed_le hf continuous_const
  have hsub : {x : E | f x ≤ α} ⊆ Metric.closedBall (0 : E) R := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR x hx
  exact (isCompact_closedBall (0 : E) R).of_isClosed_subset hclosed hsub

/-- Lower bound `\bar{f} = \inf_x f(x)` in Lemma 1. -/
@[expose] def fInf {E : Type*} (f : E → ℝ) : ℝ :=
  sInf (Set.range f)

theorem fInf_def {E : Type*} (f : E → ℝ) :
    fInf f = sInf (Set.range f) := rfl

/-- Lower bound `\bar{L} = \inf_x P_{\rho}(x)` in Lemma 1. -/
@[expose] def penaltyInf {E G : Type*} [Norm G] (f : E → ℝ) (F : E → G) (ρ : ℝ) : ℝ :=
  sInf (Set.range (penaltyFn f F ρ))

theorem penaltyInf_def {E G : Type*} [Norm G] (f : E → ℝ) (F : E → G) (ρ : ℝ) :
    penaltyInf f F ρ = sInf (Set.range (penaltyFn f F ρ)) := rfl

end Assumption1Sec

section Lemma1Sec

variable {E : Type*} [TopologicalSpace E] [Nonempty E] {G : Type*} [SeminormedAddCommGroup G]

/-- **Lemma 1 (`\label{lem1}`, objective bound)**: under Assumption 1 and continuity of `f`,
`f` is bounded below on the whole space `E`. -/
theorem bddBelow_of_assumption1 {f : E → ℝ} (hf : Continuous f) (h1 : Assumption1 f) :
    BddBelow (Set.range f) := by
  obtain ⟨x₁⟩ := ‹Nonempty E›
  let α := f x₁
  have hne : {x : E | f x ≤ α}.Nonempty := ⟨x₁, by simp [α]⟩
  have hcomp : IsCompact {x : E | f x ≤ α} := h1 α
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne hf.continuousOn
  refine ⟨f x₀, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : f x ≤ α
  · exact hx₀_min hx
  · have hlt : α < f x := lt_of_not_ge hx
    have hx₀_le : f x₀ ≤ α := hx₀_mem
    exact hx₀_le.trans hlt.le

/-- Global objective lower bound `\bar{f} ≤ f(x)` from Lemma 1. -/
theorem fInf_le {f : E → ℝ} (hf : Continuous f) (h1 : Assumption1 f) (x : E) :
    fInf f ≤ f x :=
  csInf_le (bddBelow_of_assumption1 hf h1) ⟨x, rfl⟩

/-- **Lemma 1 (`\label{lem1}`, penalty bound)**: under Assumption 1 and continuity of `f`,
`P_ρ` is bounded below on the whole space `E` for every `ρ ≥ 0`. -/
theorem bddBelow_penalty_of_assumption1
    {f : E → ℝ} {F : E → G} {ρ : ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (hρ : 0 ≤ ρ) :
    BddBelow (Set.range (penaltyFn f F ρ)) := by
  obtain ⟨m, hm⟩ := bddBelow_of_assumption1 hf h1
  refine ⟨m, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hfx : m ≤ f x := hm ⟨x, rfl⟩
  have hpen : 0 ≤ (ρ / 2) * ‖F x‖ ^ 2 := by positivity
  rw [penaltyFn_apply]
  linarith

/-- Global penalty lower bound `\bar{L} ≤ P_ρ(x)` from Lemma 1. -/
theorem penaltyInf_le
    {f : E → ℝ} {F : E → G} {ρ : ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (hρ : 0 ≤ ρ) (x : E) :
    penaltyInf f F ρ ≤ penaltyFn f F ρ x :=
  csInf_le (bddBelow_penalty_of_assumption1 hf h1 hρ) ⟨x, rfl⟩

/-- Order between objective infimum and penalty infimum: `\bar{f} ≤ \bar{L}` for `ρ ≥ 0`. -/
theorem fInf_le_penaltyInf
    {f : E → ℝ} {F : E → G} {ρ : ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (hρ : 0 ≤ ρ) :
    fInf f ≤ penaltyInf f F ρ := by
  obtain ⟨x₁⟩ := ‹Nonempty E›
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hfx : fInf f ≤ f x := fInf_le hf h1 x
  have hpen : 0 ≤ (ρ / 2) * ‖F x‖ ^ 2 := by positivity
  rw [penaltyFn_apply]
  linarith

end Lemma1Sec

section Assumptions23

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Unrepaired Assumption 2 on a compact set `S` without convexity; see
`Assumption2` for the repaired version and `README.md` for the nonconvex counterexamples. -/
@[expose] def Assumption2Raw (f : E → ℝ) (F : E → G) (S : Set E) (M_F L_f L_F : ℝ) : Prop :=
  IsCompact S ∧ 0 < M_F ∧ 0 < L_f ∧ 0 < L_F ∧
    (∀ x ∈ S, ∀ y ∈ S, ‖gradient f x - gradient f y‖ ≤ L_f * ‖x - y‖) ∧
    (∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ M_F) ∧
    (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L_F * ‖x - y‖) ∧
    (∀ x ∈ S, Function.Injective (fderiv ℝ F x).adjoint)

theorem assumption2Raw_def (f : E → ℝ) (F : E → G) (S : Set E) (M_F L_f L_F : ℝ) :
    Assumption2Raw f F S M_F L_f L_F = (IsCompact S ∧ 0 < M_F ∧ 0 < L_f ∧ 0 < L_F ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖gradient f x - gradient f y‖ ≤ L_f * ‖x - y‖) ∧
      (∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ M_F) ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L_F * ‖x - y‖) ∧
      (∀ x ∈ S, Function.Injective (fderiv ℝ F x).adjoint)) := rfl

@[simp]
theorem assumption2Raw_iff {f : E → ℝ} {F : E → G} {S : Set E} {M_F L_f L_F : ℝ} :
    Assumption2Raw f F S M_F L_f L_F ↔ IsCompact S ∧ 0 < M_F ∧ 0 < L_f ∧ 0 < L_F ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖gradient f x - gradient f y‖ ≤ L_f * ‖x - y‖) ∧
      (∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ M_F) ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L_F * ‖x - y‖) ∧
      (∀ x ∈ S, Function.Injective (fderiv ℝ F x).adjoint) := Iff.rfl

/-- Assumption 2 (`\label{assump2}`, repaired with `Convex ℝ S`): on a compact convex set `S`,
`∇ f` is `L_f`-Lipschitz, `J_F` is bounded by `M_F` and `L_F`-Lipschitz, and LICQ holds
(`(fderiv ℝ F x).adjoint` is injective) at every `x ∈ S`. -/
@[expose] def Assumption2 (f : E → ℝ) (F : E → G) (S : Set E) (M_F L_f L_F : ℝ) : Prop :=
  Convex ℝ S ∧ Assumption2Raw f F S M_F L_f L_F

theorem assumption2_def (f : E → ℝ) (F : E → G) (S : Set E) (M_F L_f L_F : ℝ) :
    Assumption2 f F S M_F L_f L_F = (Convex ℝ S ∧ Assumption2Raw f F S M_F L_f L_F) := rfl

@[simp]
theorem assumption2_iff {f : E → ℝ} {F : E → G} {S : Set E} {M_F L_f L_F : ℝ} :
    Assumption2 f F S M_F L_f L_F ↔ Convex ℝ S ∧ Assumption2Raw f F S M_F L_f L_F := Iff.rfl

end Assumptions23

section Assumption3Sec

/-- Assumption 3: `f(x) ≤ \bar{\alpha}` on `{x | ‖F(x)‖ ≤ 1}`. -/
@[expose] def Assumption3 {E G : Type*} [Norm G] (f : E → ℝ) (F : E → G) (alphaBar : ℝ) : Prop :=
  ∀ x : E, ‖F x‖ ≤ 1 → f x ≤ alphaBar

theorem assumption3_def {E G : Type*} [Norm G] (f : E → ℝ) (F : E → G) (alphaBar : ℝ) :
    Assumption3 f F alphaBar = ∀ x : E, ‖F x‖ ≤ 1 → f x ≤ alphaBar := rfl

@[simp]
theorem assumption3_iff {E G : Type*} [Norm G] {f : E → ℝ} {F : E → G} {alphaBar : ℝ} :
    Assumption3 f F alphaBar ↔ ∀ x : E, ‖F x‖ ≤ 1 → f x ≤ alphaBar := Iff.rfl

end Assumption3Sec

/-! ### First-order (KKT) solutions and KL property -/

section Optimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Exact first-order (KKT) solution. -/
@[expose] def IsFirstOrderSol (f : E → ℝ) (F : E → G) (x : E) : Prop :=
  ∃ lam : G, gradient f x + (fderiv ℝ F x).adjoint lam = 0 ∧ F x = 0

theorem isFirstOrderSol_def (f : E → ℝ) (F : E → G) (x : E) :
    IsFirstOrderSol f F x =
      ∃ lam : G, gradient f x + (fderiv ℝ F x).adjoint lam = 0 ∧ F x = 0 := rfl

@[simp]
theorem isFirstOrderSol_iff {f : E → ℝ} {F : E → G} {x : E} :
    IsFirstOrderSol f F x ↔
      ∃ lam : G, gradient f x + (fderiv ℝ F x).adjoint lam = 0 ∧ F x = 0 := Iff.rfl

/-- `ε`-approximate first-order (KKT) solution with unit scaling (`c₁ = c₂ = 1`). -/
@[expose] def IsEpsFirstOrderSol (f : E → ℝ) (F : E → G) (ε : ℝ) (x : E) : Prop :=
  ∃ lam : G, ‖gradient f x + (fderiv ℝ F x).adjoint lam‖ ≤ ε ∧ ‖F x‖ ≤ ε

theorem isEpsFirstOrderSol_def (f : E → ℝ) (F : E → G) (ε : ℝ) (x : E) :
    IsEpsFirstOrderSol f F ε x =
      ∃ lam : G, ‖gradient f x + (fderiv ℝ F x).adjoint lam‖ ≤ ε ∧ ‖F x‖ ≤ ε := rfl

@[simp]
theorem isEpsFirstOrderSol_iff {f : E → ℝ} {F : E → G} {ε : ℝ} {x : E} :
    IsEpsFirstOrderSol f F ε x ↔
      ∃ lam : G, ‖gradient f x + (fderiv ℝ F x).adjoint lam‖ ≤ ε ∧ ‖F x‖ ≤ ε := Iff.rfl

/-- Scaled `(c₁, c₂)` `ε`-approximate first-order (KKT) solution (`\label{firstorder}` in
`v2`): `‖∇ f(x) + J_F(x)^* λ‖ ≤ c₁ ε` and `‖F(x)‖ ≤ c₂ ε`. -/
@[expose] def IsScaledEpsFirstOrderSol (f : E → ℝ) (F : E → G) (c₁ c₂ ε : ℝ) (x : E) : Prop :=
  ∃ lam : G, ‖gradient f x + (fderiv ℝ F x).adjoint lam‖ ≤ c₁ * ε ∧ ‖F x‖ ≤ c₂ * ε

theorem isScaledEpsFirstOrderSol_def (f : E → ℝ) (F : E → G) (c₁ c₂ ε : ℝ) (x : E) :
    IsScaledEpsFirstOrderSol f F c₁ c₂ ε x =
      ∃ lam : G, ‖gradient f x + (fderiv ℝ F x).adjoint lam‖ ≤ c₁ * ε ∧ ‖F x‖ ≤ c₂ * ε := rfl

@[simp]
theorem isScaledEpsFirstOrderSol_iff {f : E → ℝ} {F : E → G} {c₁ c₂ ε : ℝ} {x : E} :
    IsScaledEpsFirstOrderSol f F c₁ c₂ ε x ↔
      ∃ lam : G, ‖gradient f x + (fderiv ℝ F x).adjoint lam‖ ≤ c₁ * ε ∧ ‖F x‖ ≤ c₂ * ε := Iff.rfl

theorem isScaledEpsFirstOrderSol_one_iff {f : E → ℝ} {F : E → G} {ε : ℝ} {x : E} :
    IsScaledEpsFirstOrderSol f F 1 1 ε x ↔ IsEpsFirstOrderSol f F ε x := by
  simp

end Optimality

section SmoothKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Kurdyka-Lojasiewicz property on a set `Ω` where `Φ` takes constant value `cStar`, using
`TauCeti.IsDesingularizingOn` for the concave desingularizing function. -/
@[expose] def SatisfiesSmoothKLOn (Φ : E → ℝ) (Ω : Set E) (cStar ε τ : ℝ)
    (φ : ℝ → ℝ) : Prop :=
  0 < ε ∧ TauCeti.IsDesingularizingOn τ φ ∧ (∀ x ∈ Ω, Φ x = cStar) ∧
    ∀ xStar ∈ Ω, ∀ x : E, ‖x - xStar‖ < ε → cStar < Φ x → Φ x < cStar + τ →
      1 ≤ deriv φ (Φ x - cStar) * ‖gradient Φ x‖

theorem satisfiesSmoothKLOn_def (Φ : E → ℝ) (Ω : Set E) (cStar ε τ : ℝ) (φ : ℝ → ℝ) :
    SatisfiesSmoothKLOn Φ Ω cStar ε τ φ =
      (0 < ε ∧ TauCeti.IsDesingularizingOn τ φ ∧ (∀ x ∈ Ω, Φ x = cStar) ∧
        ∀ xStar ∈ Ω, ∀ x : E, ‖x - xStar‖ < ε → cStar < Φ x → Φ x < cStar + τ →
          1 ≤ deriv φ (Φ x - cStar) * ‖gradient Φ x‖) := rfl

@[simp]
theorem satisfiesSmoothKLOn_iff {Φ : E → ℝ} {Ω : Set E} {cStar ε τ : ℝ} {φ : ℝ → ℝ} :
    SatisfiesSmoothKLOn Φ Ω cStar ε τ φ ↔
      0 < ε ∧ TauCeti.IsDesingularizingOn τ φ ∧ (∀ x ∈ Ω, Φ x = cStar) ∧
        ∀ xStar ∈ Ω, ∀ x : E, ‖x - xStar‖ < ε → cStar < Φ x → Φ x < cStar + τ →
          1 ≤ deriv φ (Φ x - cStar) * ‖gradient Φ x‖ := Iff.rfl

/-- Local Kurdyka-Lojasiewicz property at a single point `xStar` with desingularizing
function `φ`. -/
@[expose] def HasSmoothKLAt (Φ : E → ℝ) (xStar : E) (φ : ℝ → ℝ) : Prop :=
  ∃ ε τ : ℝ, SatisfiesSmoothKLOn Φ {xStar} (Φ xStar) ε τ φ

theorem hasSmoothKLAt_def (Φ : E → ℝ) (xStar : E) (φ : ℝ → ℝ) :
    HasSmoothKLAt Φ xStar φ =
      ∃ ε τ : ℝ, SatisfiesSmoothKLOn Φ {xStar} (Φ xStar) ε τ φ := rfl

@[simp]
theorem hasSmoothKLAt_iff {Φ : E → ℝ} {xStar : E} {φ : ℝ → ℝ} :
    HasSmoothKLAt Φ xStar φ ↔
      ∃ ε τ : ℝ, SatisfiesSmoothKLOn Φ {xStar} (Φ xStar) ε τ φ := Iff.rfl

/-- Bridge from `VariationalAnalysis.SatisfiesSubdiffKLOn` on `C^1` functions to
`SatisfiesSmoothKLOn`. -/
theorem satisfiesSmoothKLOn_of_satisfiesSubdiffKLOn {Φ : E → ℝ} {Ω : Set E} {U : Set E}
    {cStar ε τ : ℝ} {φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hconst : ∀ x ∈ Ω, Φ x = cStar)
    (hU : ∀ xStar ∈ Ω, Metric.ball xStar ε ⊆ U) (hε : 0 < ε)
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn (fun y ↦ (Φ y : EReal)) U cStar τ φ) :
    SatisfiesSmoothKLOn Φ Ω cStar ε τ φ := by
  refine ⟨hε, hkl.1, hconst, fun xStar hxStar x hxdist hlt1 hlt2 ↦ ?_⟩
  have hxU : x ∈ U := hU xStar hxStar (by simpa [Metric.mem_ball, dist_eq_norm] using hxdist)
  have hmem : ((Φ x : EReal)).toReal ∈ Set.Ioo cStar (cStar + τ) := by
    simpa using ⟨hlt1, hlt2⟩
  have hdiff : DifferentiableAt ℝ Φ x := hΦ.differentiable (by simp) x
  have hfder : fderiv ℝ Φ x = innerSL ℝ (gradient Φ x) := hdiff.hasGradientAt.hasFDerivAt.fderiv
  have hsub : innerSL ℝ (gradient Φ x) ∈
      VariationalAnalysis.limitingSubdiff (fun y ↦ (Φ y : EReal)) x := by
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt (hΦ.contDiffAt)]
    exact hfder.symm ▸ rfl
  have hineq := hkl.2 x hxU (EReal.coe_ne_bot (Φ x)) (EReal.coe_ne_top (Φ x)) hmem _ hsub
  simpa [innerSL_apply_norm] using hineq

end SmoothKL

/-! ### Linearized penalty model and Algorithm 1 (LQP) -/

section LinearizedModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- First-order linearization `l_f(x; \bar{x}) = f(\bar{x}) + \langle \nabla f(\bar{x}),
x - \bar{x}\rangle` of the objective (Section 3 of `v2`). -/
@[expose] def linObj (f : E → ℝ) (x xBar : E) : ℝ :=
  f xBar + ⟪gradient f xBar, x - xBar⟫

theorem linObj_def (f : E → ℝ) (x xBar : E) :
    linObj f x xBar = f xBar + ⟪gradient f xBar, x - xBar⟫ := rfl

@[simp]
theorem linObj_apply (f : E → ℝ) (x xBar : E) :
    linObj f x xBar = f xBar + ⟪gradient f xBar, x - xBar⟫ := rfl

/-- First-order linearization `l_F(x; \bar{x}) = F(\bar{x}) + J_F(\bar{x})(x - \bar{x})`
of the constraint map (Section 3 of `v2`). -/
@[expose] def linCon (F : E → G) (x xBar : E) : G :=
  F xBar + fderiv ℝ F xBar (x - xBar)

omit [CompleteSpace E] in
theorem linCon_def (F : E → G) (x xBar : E) :
    linCon F x xBar = F xBar + fderiv ℝ F xBar (x - xBar) := rfl

omit [CompleteSpace E] in
@[simp]
theorem linCon_apply (F : E → G) (x xBar : E) :
    linCon F x xBar = F xBar + fderiv ℝ F xBar (x - xBar) := rfl

/-- Linearized penalty model `\bar{\mathcal{P}}_\rho(x; \bar{x})` from Section 3. -/
@[expose] def linearizedPenalty (f : E → ℝ) (F : E → G) (ρ : ℝ) (x xBar : E) : ℝ :=
  f xBar + ⟪gradient f xBar, x - xBar⟫ + (ρ / 2) * ‖F xBar + fderiv ℝ F xBar (x - xBar)‖ ^ 2

theorem linearizedPenalty_def (f : E → ℝ) (F : E → G) (ρ : ℝ) (x xBar : E) :
    linearizedPenalty f F ρ x xBar =
      f xBar + ⟪gradient f xBar, x - xBar⟫ +
        (ρ / 2) * ‖F xBar + fderiv ℝ F xBar (x - xBar)‖ ^ 2 := rfl

@[simp]
theorem linearizedPenalty_apply (f : E → ℝ) (F : E → G) (ρ : ℝ) (x xBar : E) :
    linearizedPenalty f F ρ x xBar =
      f xBar + ⟪gradient f xBar, x - xBar⟫ +
        (ρ / 2) * ‖F xBar + fderiv ℝ F xBar (x - xBar)‖ ^ 2 := rfl

theorem linearizedPenalty_eq_linObj_linCon (f : E → ℝ) (F : E → G) (ρ : ℝ) (x xBar : E) :
    linearizedPenalty f F ρ x xBar = linObj f x xBar + (ρ / 2) * ‖linCon F x xBar‖ ^ 2 := rfl

/-- Regularized LQP subproblem objective
`\bar{\mathcal{P}}_\rho(x; \bar{x}) + \frac{\beta}{2}\|x - \bar{x}\|^2`. -/
@[expose] def regLinearizedPenalty (f : E → ℝ) (F : E → G) (ρ β : ℝ) (x xBar : E) : ℝ :=
  linearizedPenalty f F ρ x xBar + (β / 2) * ‖x - xBar‖ ^ 2

theorem regLinearizedPenalty_def (f : E → ℝ) (F : E → G) (ρ β : ℝ) (x xBar : E) :
    regLinearizedPenalty f F ρ β x xBar =
      linearizedPenalty f F ρ x xBar + (β / 2) * ‖x - xBar‖ ^ 2 := rfl

@[simp]
theorem regLinearizedPenalty_apply (f : E → ℝ) (F : E → G) (ρ β : ℝ) (x xBar : E) :
    regLinearizedPenalty f F ρ β x xBar =
      linearizedPenalty f F ρ x xBar + (β / 2) * ‖x - xBar‖ ^ 2 := rfl

end LinearizedModel

section LQPOpSec

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Hessian operator `\rho J_F(\bar{x})^* J_F(\bar{x}) + \beta I` of the LQP subproblem. -/
@[expose] def lqpOp (F : E → G) (ρ β : ℝ) (xBar : E) : E →L[ℝ] E :=
  ρ • ((fderiv ℝ F xBar).adjoint.comp (fderiv ℝ F xBar)) + β • ContinuousLinearMap.id ℝ E

theorem lqpOp_def (F : E → G) (ρ β : ℝ) (xBar : E) :
    lqpOp F ρ β xBar =
      ρ • ((fderiv ℝ F xBar).adjoint.comp (fderiv ℝ F xBar)) +
        β • ContinuousLinearMap.id ℝ E := rfl

@[simp]
theorem lqpOp_apply (F : E → G) (ρ β : ℝ) (xBar v : E) :
    lqpOp F ρ β xBar v =
      ρ • (fderiv ℝ F xBar).adjoint (fderiv ℝ F xBar v) + β • v := by
  simp [lqpOp]

/-- Quadratic form of `lqpOp`: `⟪lqpOp v, v⟫ = ρ ‖J_F v‖^2 + β ‖v‖^2`. -/
theorem inner_lqpOp_self (F : E → G) (ρ β : ℝ) (xBar v : E) :
    ⟪lqpOp F ρ β xBar v, v⟫ = ρ * ‖fderiv ℝ F xBar v‖ ^ 2 + β * ‖v‖ ^ 2 := by
  simp only [lqpOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- For `0 ≤ ρ` and `0 < β`, `lqpOp F ρ β xBar` is injective. -/
theorem lqpOp_injective {F : E → G} {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β) (xBar : E) :
    Function.Injective (lqpOp F ρ β xBar) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : ⟪lqpOp F ρ β xBar v, v⟫ = 0 := by rw [hv, inner_zero_left]
  rw [inner_lqpOp_self] at h0
  have h1 : 0 ≤ ρ * ‖fderiv ℝ F xBar v‖ ^ 2 := mul_nonneg hρ (sq_nonneg _)
  have h2 : β * ‖v‖ ^ 2 ≤ 0 := by linarith
  have hv2 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h2 hβ
  have hv0 : ‖v‖ ^ 2 = 0 := le_antisymm hv2 (sq_nonneg _)
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hv0)

end LQPOpSec

section LQPStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- For `0 ≤ ρ` and `0 < β`, `lqpOp F ρ β xBar` is bijective on finite-dimensional `E`. -/
theorem lqpOp_bijective {F : E → G} {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β) (xBar : E) :
    Function.Bijective (lqpOp F ρ β xBar) := by
  have hinj : Function.Injective (lqpOp F ρ β xBar).toLinearMap := lqpOp_injective hρ hβ xBar
  exact ⟨hinj, (LinearMap.injective_iff_surjective.1 hinj)⟩

/-- Exact subproblem minimizer
`x^+ = \bar{x} - (\rho J_F(\bar{x})^* J_F(\bar{x}) + \beta I)^{-1} \nabla P_\rho(\bar{x})`.
Returns `xBar` outside the guarded domain `0 ≤ ρ ∧ 0 < β`. -/
def lqpStep (f : E → ℝ) (F : E → G) (ρ β : ℝ) (xBar : E) : E :=
  if h : 0 ≤ ρ ∧ 0 < β then
    xBar - ((LinearEquiv.ofBijective (lqpOp F ρ β xBar).toLinearMap
      (lqpOp_bijective h.1 h.2 xBar)).symm (penaltyGrad f F ρ xBar))
  else xBar

/-- First-order optimality equation for `lqpStep`:
`(\rho J_F(\bar{x})^* J_F(\bar{x}) + \beta I)(x^+ - \bar{x}) = -\nabla P_\rho(\bar{x})`. -/
theorem lqpOp_lqpStep_sub {f : E → ℝ} {F : E → G} {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β)
    (xBar : E) :
    lqpOp F ρ β xBar (lqpStep f F ρ β xBar - xBar) = -penaltyGrad f F ρ xBar := by
  have h : 0 ≤ ρ ∧ 0 < β := ⟨hρ, hβ⟩
  have hlqp : lqpStep f F ρ β xBar =
      xBar - ((LinearEquiv.ofBijective (lqpOp F ρ β xBar).toLinearMap
        (lqpOp_bijective h.1 h.2 xBar)).symm (penaltyGrad f F ρ xBar)) := by
    unfold lqpStep
    exact dite_eq_left_of_eq_true (eq_true h)
  rw [hlqp]
  have hsub : xBar - ((LinearEquiv.ofBijective (lqpOp F ρ β xBar).toLinearMap
      (lqpOp_bijective h.1 h.2 xBar)).symm (penaltyGrad f F ρ xBar)) - xBar =
      -((LinearEquiv.ofBijective (lqpOp F ρ β xBar).toLinearMap
        (lqpOp_bijective h.1 h.2 xBar)).symm (penaltyGrad f F ρ xBar)) := by
    abel
  rw [hsub, map_neg]
  congr 1
  exact (LinearEquiv.ofBijective (lqpOp F ρ β xBar).toLinearMap
    (lqpOp_bijective hρ hβ xBar)).apply_symm_apply (penaltyGrad f F ρ xBar)

/-- Explicit KKT optimality relation of the LQP subproblem:
`\nabla f(\bar{x}) + \rho J_F(\bar{x})^*(F(\bar{x}) + J_F(\bar{x})(x^+ - \bar{x}))`
`+ \beta (x^+ - \bar{x}) = 0`. -/
theorem lqpStep_optimality {f : E → ℝ} {F : E → G} {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β)
    (xBar : E) :
    gradient f xBar + ρ • (fderiv ℝ F xBar).adjoint
      (F xBar + fderiv ℝ F xBar (lqpStep f F ρ β xBar - xBar)) +
      β • (lqpStep f F ρ β xBar - xBar) = 0 := by
  have h := lqpOp_lqpStep_sub (f := f) (F := F) hρ hβ xBar
  simp only [lqpOp_apply, penaltyGrad_apply] at h
  have h1 : gradient f xBar + ρ • (fderiv ℝ F xBar).adjoint (F xBar) +
      (ρ • (fderiv ℝ F xBar).adjoint (fderiv ℝ F xBar (lqpStep f F ρ β xBar - xBar)) +
        β • (lqpStep f F ρ β xBar - xBar)) = 0 := by
    rw [h, add_neg_cancel]
  rw [map_add, smul_add]
  abel_nf at h1 ⊢
  exact h1

/-- Exact quadratic expansion of `regLinearizedPenalty` around `x^* = lqpStep f F ρ β xBar`:
`Φ(x) - Φ(x^*) = (ρ/2) ‖J_F(\bar{x})(x - x^*)‖^2 + (β/2) ‖x - x^*‖^2`. -/
theorem regLinearizedPenalty_sub_lqpStep {f : E → ℝ} {F : E → G} {ρ β : ℝ}
    (hρ : 0 ≤ ρ) (hβ : 0 < β) (x xBar : E) :
    regLinearizedPenalty f F ρ β x xBar -
        regLinearizedPenalty f F ρ β (lqpStep f F ρ β xBar) xBar =
      (ρ / 2) * ‖fderiv ℝ F xBar (x - lqpStep f F ρ β xBar)‖ ^ 2 +
        (β / 2) * ‖x - lqpStep f F ρ β xBar‖ ^ 2 := by
  let xStar := lqpStep f F ρ β xBar
  let d := x - xStar
  let d0 := xStar - xBar
  have hx : x - xBar = d0 + d := by simp [d, d0]
  have hF : F xBar + fderiv ℝ F xBar (x - xBar) =
      (F xBar + fderiv ℝ F xBar d0) + fderiv ℝ F xBar d := by
    rw [hx, map_add, add_assoc]
  have hnorm1 : ‖(F xBar + fderiv ℝ F xBar d0) + fderiv ℝ F xBar d‖ ^ 2 =
      ‖F xBar + fderiv ℝ F xBar d0‖ ^ 2 +
        2 * ⟪F xBar + fderiv ℝ F xBar d0, fderiv ℝ F xBar d⟫ +
        ‖fderiv ℝ F xBar d‖ ^ 2 := norm_add_sq_real _ _
  have hnorm2 : ‖d0 + d‖ ^ 2 = ‖d0‖ ^ 2 + 2 * ⟪d0, d⟫ + ‖d‖ ^ 2 := norm_add_sq_real _ _
  have hopt := lqpStep_optimality (f := f) (F := F) hρ hβ xBar
  have hlin : ⟪gradient f xBar, d⟫ +
      ρ * ⟪F xBar + fderiv ℝ F xBar d0, fderiv ℝ F xBar d⟫ +
      β * ⟪d0, d⟫ = 0 := by
    have h0 : ⟪gradient f xBar +
        ρ • (fderiv ℝ F xBar).adjoint (F xBar + fderiv ℝ F xBar d0) + β • d0, d⟫ = 0 := by
      rw [hopt, inner_zero_left]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      ContinuousLinearMap.adjoint_inner_left] at h0
    rw [inner_add_left]
    linarith [h0]
  change regLinearizedPenalty f F ρ β x xBar -
      regLinearizedPenalty f F ρ β xStar xBar =
    (ρ / 2) * ‖fderiv ℝ F xBar d‖ ^ 2 + (β / 2) * ‖d‖ ^ 2
  simp only [regLinearizedPenalty_apply, linearizedPenalty_apply]
  rw [hF, hx, inner_add_right, hnorm1, hnorm2]
  change (f xBar + (⟪gradient f xBar, d0⟫ + ⟪gradient f xBar, d⟫) +
      (ρ / 2) * (‖F xBar + fderiv ℝ F xBar d0‖ ^ 2 +
        2 * ⟪F xBar + fderiv ℝ F xBar d0, fderiv ℝ F xBar d⟫ +
        ‖fderiv ℝ F xBar d‖ ^ 2) +
      (β / 2) * (‖d0‖ ^ 2 + 2 * ⟪d0, d⟫ + ‖d‖ ^ 2)) -
    (f xBar + ⟪gradient f xBar, d0⟫ +
      (ρ / 2) * ‖F xBar + fderiv ℝ F xBar d0‖ ^ 2 +
      (β / 2) * ‖d0‖ ^ 2) =
    (ρ / 2) * ‖fderiv ℝ F xBar d‖ ^ 2 + (β / 2) * ‖d‖ ^ 2
  linarith [hlin]

/-- Global optimality of `lqpStep` for the regularized linearized penalty subproblem (Algorithm 1,
Step 5). -/
theorem isMinOn_regLinearizedPenalty_lqpStep {f : E → ℝ} {F : E → G} {ρ β : ℝ}
    (hρ : 0 ≤ ρ) (hβ : 0 < β) (xBar : E) :
    IsMinOn (fun x ↦ regLinearizedPenalty f F ρ β x xBar) Set.univ
      (lqpStep f F ρ β xBar) := by
  intro x _
  have hexp := regLinearizedPenalty_sub_lqpStep (f := f) (F := F) hρ hβ x xBar
  have h1 : 0 ≤ (ρ / 2) * ‖fderiv ℝ F xBar (x - lqpStep f F ρ β xBar)‖ ^ 2 := by positivity
  have h2 : 0 ≤ (β / 2) * ‖x - lqpStep f F ρ β xBar‖ ^ 2 := by positivity
  exact sub_nonneg.1 (hexp ▸ add_nonneg h1 h2)

/-- Uniqueness of the subproblem minimizer `lqpStep`. -/
theorem eq_lqpStep_of_isMinOn {f : E → ℝ} {F : E → G} {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β)
    {xBar y : E} (hy : IsMinOn (fun x ↦ regLinearizedPenalty f F ρ β x xBar) Set.univ y) :
    y = lqpStep f F ρ β xBar := by
  have hle : regLinearizedPenalty f F ρ β y xBar ≤
      regLinearizedPenalty f F ρ β (lqpStep f F ρ β xBar) xBar := hy (mem_univ _)
  have hexp := regLinearizedPenalty_sub_lqpStep (f := f) (F := F) hρ hβ y xBar
  have h1 : (ρ / 2) * ‖fderiv ℝ F xBar (y - lqpStep f F ρ β xBar)‖ ^ 2 ≥ 0 := by positivity
  have h2 : (β / 2) * ‖y - lqpStep f F ρ β xBar‖ ^ 2 ≤ 0 := by linarith
  have h3 : ‖y - lqpStep f F ρ β xBar‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right h2 (half_pos hβ)
  have h4 : ‖y - lqpStep f F ρ β xBar‖ = 0 :=
    sq_eq_zero_iff.1 (le_antisymm h3 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

/-- Descent inner-product relation from `lqpStep`:
`⟪∇ P_ρ(x_k), x_{k+1} - x_k⟫ = -ρ ‖J_F(x_k) Δx_{k+1}‖^2 - β_{k+1} ‖Δx_{k+1}‖^2`. -/
theorem inner_penaltyGrad_lqpStep_sub {f : E → ℝ} {F : E → G} {ρ β : ℝ}
    (hρ : 0 ≤ ρ) (hβ : 0 < β) (xBar : E) :
    ⟪penaltyGrad f F ρ xBar, lqpStep f F ρ β xBar - xBar⟫ =
      -(ρ * ‖fderiv ℝ F xBar (lqpStep f F ρ β xBar - xBar)‖ ^ 2 +
        β * ‖lqpStep f F ρ β xBar - xBar‖ ^ 2) := by
  have h := lqpOp_lqpStep_sub (f := f) (F := F) hρ hβ xBar
  have hneg : penaltyGrad f F ρ xBar = -lqpOp F ρ β xBar (lqpStep f F ρ β xBar - xBar) := by
    rw [h, neg_neg]
  rw [hneg, inner_neg_left, inner_lqpOp_self]

/-- **Algorithm 1**: a sequence `(x, β)` generated by the LQP method with
parameters `ρ > 0` and `βUnder > 0` satisfies `β k ≥ βUnder` for `k ≥ 1`,
`x (k + 1) = lqpStep f F ρ (β (k + 1)) (x k)`, and the descent condition `\eqref{decrease}`. -/
@[expose] def IsLQPSequence (f : E → ℝ) (F : E → G) (ρ βUnder : ℝ)
    (x : ℕ → E) (β : ℕ → ℝ) : Prop :=
  0 < ρ ∧ 0 < βUnder ∧
    (∀ k ≥ 1, βUnder ≤ β k) ∧
    (∀ k : ℕ, x (k + 1) = lqpStep f F ρ (β (k + 1)) (x k)) ∧
    (∀ k : ℕ, penaltyFn f F ρ (x (k + 1)) ≤
      penaltyFn f F ρ (x k) - (β (k + 1) / 2) * ‖x (k + 1) - x k‖ ^ 2)

theorem isLQPSequence_def (f : E → ℝ) (F : E → G) (ρ βUnder : ℝ)
    (x : ℕ → E) (β : ℕ → ℝ) :
    IsLQPSequence f F ρ βUnder x β = (0 < ρ ∧ 0 < βUnder ∧
      (∀ k ≥ 1, βUnder ≤ β k) ∧
      (∀ k : ℕ, x (k + 1) = lqpStep f F ρ (β (k + 1)) (x k)) ∧
      (∀ k : ℕ, penaltyFn f F ρ (x (k + 1)) ≤
        penaltyFn f F ρ (x k) - (β (k + 1) / 2) * ‖x (k + 1) - x k‖ ^ 2)) := rfl

@[simp]
theorem isLQPSequence_iff {f : E → ℝ} {F : E → G} {ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} :
    IsLQPSequence f F ρ βUnder x β ↔ 0 < ρ ∧ 0 < βUnder ∧
      (∀ k ≥ 1, βUnder ≤ β k) ∧
      (∀ k : ℕ, x (k + 1) = lqpStep f F ρ (β (k + 1)) (x k)) ∧
      (∀ k : ℕ, penaltyFn f F ρ (x (k + 1)) ≤
        penaltyFn f F ρ (x k) - (β (k + 1) / 2) * ‖x (k + 1) - x k‖ ^ 2) := Iff.rfl

/-- Remark in Section 3 (`revision4_corrected.tex:360-366`): when `f = 0` and `ρ = 1`, `lqpStep`
reduces to the Levenberg-Marquardt update
`(J_F(\bar{x})^* J_F(\bar{x}) + \beta I)(x^+ - \bar{x}) = -J_F(\bar{x})^* F(\bar{x})`. -/
theorem lqpStep_zero_obj {F : E → G} {β : ℝ} (hβ : 0 < β) (xBar : E) :
    lqpOp F 1 β xBar (lqpStep (fun _ : E ↦ (0 : ℝ)) F 1 β xBar - xBar) =
      -((fderiv ℝ F xBar).adjoint (F xBar)) := by
  have h := lqpOp_lqpStep_sub (f := fun _ : E ↦ (0 : ℝ)) (F := F) zero_le_one hβ xBar
  simpa [penaltyGrad_apply] using h

end LQPStep

section AdaptiveBounds

/-- Adaptive regularization threshold `L_f + L_F \sqrt{2\rho} \sqrt{P - \bar{f}}` from
`\eqref{eq_assu}` (`revision4_corrected.tex:373`). -/
@[expose] def adaptiveBetaBound (L_f L_F ρ fBar P : ℝ) : ℝ :=
  L_f + L_F * Real.sqrt (2 * ρ) * Real.sqrt (P - fBar)

theorem adaptiveBetaBound_def (L_f L_F ρ fBar P : ℝ) :
    adaptiveBetaBound L_f L_F ρ fBar P =
      L_f + L_F * Real.sqrt (2 * ρ) * Real.sqrt (P - fBar) := rfl

@[simp]
theorem adaptiveBetaBound_apply (L_f L_F ρ fBar P : ℝ) :
    adaptiveBetaBound L_f L_F ρ fBar P =
      L_f + L_F * Real.sqrt (2 * ρ) * Real.sqrt (P - fBar) := rfl

theorem adaptiveBetaBound_pos {L_f L_F ρ fBar P : ℝ}
    (hLf : 0 < L_f) (hLF : 0 ≤ L_F) :
    0 < adaptiveBetaBound L_f L_F ρ fBar P := by
  rw [adaptiveBetaBound_apply]
  have hnn : 0 ≤ L_F * Real.sqrt (2 * ρ) * Real.sqrt (P - fBar) := by positivity
  linarith

theorem adaptiveBetaBound_mono {L_f L_F ρ fBar P₁ P₂ : ℝ}
    (hLF : 0 ≤ L_F) (hP : P₁ ≤ P₂) :
    adaptiveBetaBound L_f L_F ρ fBar P₁ ≤ adaptiveBetaBound L_f L_F ρ fBar P₂ := by
  simp only [adaptiveBetaBound_apply]
  have hsq : Real.sqrt (P₁ - fBar) ≤ Real.sqrt (P₂ - fBar) := Real.sqrt_le_sqrt (by linarith)
  have hmul : L_F * Real.sqrt (2 * ρ) * Real.sqrt (P₁ - fBar) ≤
      L_F * Real.sqrt (2 * ρ) * Real.sqrt (P₂ - fBar) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

/-- Gradient-bound multiplier
`L_f + L_F \sqrt{2\rho} \sqrt{P - \bar{f}} + \beta_k + 2 \rho M_F^2` from
`\eqref{bounde_gradient}` (`revision4_corrected.tex:465`). -/
@[expose] def gammaBoundV2 (L_f L_F M_F ρ fBar P βk : ℝ) : ℝ :=
  adaptiveBetaBound L_f L_F ρ fBar P + βk + 2 * ρ * M_F ^ 2

theorem gammaBoundV2_def (L_f L_F M_F ρ fBar P βk : ℝ) :
    gammaBoundV2 L_f L_F M_F ρ fBar P βk =
      adaptiveBetaBound L_f L_F ρ fBar P + βk + 2 * ρ * M_F ^ 2 := rfl

@[simp]
theorem gammaBoundV2_apply (L_f L_F M_F ρ fBar P βk : ℝ) :
    gammaBoundV2 L_f L_F M_F ρ fBar P βk =
      adaptiveBetaBound L_f L_F ρ fBar P + βk + 2 * ρ * M_F ^ 2 := rfl

theorem gammaBoundV2_pos {L_f L_F M_F ρ fBar P βk : ℝ}
    (hLf : 0 < L_f) (hLF : 0 ≤ L_F) (hρ : 0 ≤ ρ) (hβ : 0 ≤ βk) :
    0 < gammaBoundV2 L_f L_F M_F ρ fBar P βk := by
  rw [gammaBoundV2_apply]
  have h1 : 0 < adaptiveBetaBound L_f L_F ρ fBar P := adaptiveBetaBound_pos hLf hLF
  have h2 : 0 ≤ 2 * ρ * M_F ^ 2 := by positivity
  linarith

/-- Uniform gradient multiplier `\Gamma_{\max} = 2(\bar{\beta} + \rho M_F^2)` from
`\eqref{key_formul}` (`revision4_corrected.tex:657`). -/
@[expose] def gammaMax (M_F ρ βBar : ℝ) : ℝ :=
  2 * (βBar + ρ * M_F ^ 2)

theorem gammaMax_def (M_F ρ βBar : ℝ) :
    gammaMax M_F ρ βBar = 2 * (βBar + ρ * M_F ^ 2) := rfl

@[simp]
theorem gammaMax_apply (M_F ρ βBar : ℝ) :
    gammaMax M_F ρ βBar = 2 * (βBar + ρ * M_F ^ 2) := rfl

theorem gammaMax_pos {M_F ρ βBar : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < βBar) :
    0 < gammaMax M_F ρ βBar := by
  rw [gammaMax_apply]
  have hnn : 0 ≤ ρ * M_F ^ 2 := by positivity
  linarith

theorem gammaBoundV2_le_gammaMax {L_f L_F M_F ρ fBar P βk βBar : ℝ}
    (h1 : adaptiveBetaBound L_f L_F ρ fBar P ≤ βBar) (h2 : βk ≤ βBar) :
    gammaBoundV2 L_f L_F M_F ρ fBar P βk ≤ gammaMax M_F ρ βBar := by
  simp only [gammaBoundV2_apply, gammaMax_apply]
  linarith

end AdaptiveBounds

end

end Papers.arxiv_2402_15639
