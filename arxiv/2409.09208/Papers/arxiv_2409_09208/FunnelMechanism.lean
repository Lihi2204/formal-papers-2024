/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kiessling, Sven Leyffer, Charlie
   Vanaret, "A Unified Funnel Restoration SQP Algorithm", arXiv:2409.09208,
   https://arxiv.org/abs/2409.09208. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MeritFunction

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Funnel Progress Measures, Restoration Acceptance, Filter Connection, and Feasibility Convergence

Formalizes the unified funnel globalization mechanism from `arxiv-2409.09208`
(`03-unified-abstraction.tex`, `04-funnel-sqp-algorithm.tex`, and `05-convergence.tex`):

1. **Progress measures** (`03-unified-abstraction.tex:153-180`): $\ell_1$ constraint violation
   `funnelViolation` (reusing `Optimization.l1Violation`), linearized $\ell_1$ constraint model
   `funnelConstraintModel` (with nonnegativity and convexity), quadratic objective model
   `funnelObjModel`, predicted reductions `funnelPredViolationRed` and `funnelPredObjRed`, and
   actual reductions `funnelActualObjRed` and `funnelActualViolationRed`.
2. **Funnel mechanism, Algorithm 1 acceptance, and Gould update**
   (`03-unified-abstraction.tex:181-388`): `FunnelPhase`, initialization `funnelInitWidth`, funnel
   width update `funnelUpdateWidth`, Gould's alternative update `gouldFunnelUpdateWidth`, switching
   condition `funnelSwitching`, optimality acceptance `funnelOptimalityAccepted`, restoration
   switch `funnelRestoSwitchesToOpt`, next phase `funnelNextPhase`, full Algorithm 1 step
   acceptance `funnelStepAccepted`, and next funnel width `funnelNextWidth` with monotonicity and
   funnel-bound invariants.
3. **Filter methods and one-entry filter connection** (`03-unified-abstraction.tex:389-422`):
   filter acceptability `filterAcceptable` on `Set (ℝ × ℝ)`, upper-bound acceptability
   `filterHMaxAcceptable`, and the asymptotic equivalence with a singleton filter entry `(hMax, B)`
   as `B → -∞`.
4. **Convergence to feasibility — Theorem 1** (`05-convergence.tex:47-92`): contraction factor
   `funnel_contraction_factor_mem_Ioo`, width convergence under infinitely many $h$-type steps
   `tendsto_funnel_width_zero_of_inf_h_steps`, telescoping bound and summability under eventually
   only $f$-type steps (`telescoping_sq_sum_le_sub`, `summable_sq_of_eventually_f_steps`,
   `tendsto_sq_zero_of_eventually_f_steps`, `tendsto_zero_of_eventually_f_steps`), repaired
   Theorem 1 (`tendsto_violation_zero_of_funnel_sequence`), line-search variant
   (`tendsto_violation_zero_of_ls_funnel_sequence`), and algorithmic SQP sequence bridge
   (`tendsto_violation_zero_of_optimality_accepted_seq`).
5. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: accepted $f$-type step, accepted $h$-type
   step shrinking $\tau$, rejected trial step, and convergent sequence witness.

## Main declarations

- **Progress measures**: `Optimization.funnelViolation`, `Optimization.funnelViolation_def`,
  `Optimization.funnelViolation_apply`, `Optimization.funnelViolation_nonneg`,
  `Optimization.funnelViolation_eq_zero_iff`, `Optimization.continuousAt_funnelViolation`,
  `Optimization.continuousOn_funnelViolation`, `Optimization.continuous_funnelViolation`,
  `Optimization.funnelConstraintModel`, `Optimization.funnelConstraintModel_zero`,
  `Optimization.funnelConstraintModel_nonneg`, `Optimization.funnelConstraintModel_convex_comb`,
  `Optimization.funnelConstraintModel_smul_le`, `Optimization.funnelObjModel`,
  `Optimization.funnelObjModel_zero`, `Optimization.funnelPredViolationRed`,
  `Optimization.funnelPredViolationRed_eq_funnelViolation_of_linearized`,
  `Optimization.funnelPredObjRed`, `Optimization.funnelActualObjRed`,
  `Optimization.funnelActualViolationRed`.
- **Funnel mechanism & Algorithm 1**: `Optimization.FunnelPhase`, `Optimization.funnelInitWidth`,
  `Optimization.funnelInitWidth_pos`, `Optimization.le_funnelInitWidth`,
  `Optimization.lt_funnelInitWidth`, `Optimization.funnelUpdateWidth`,
  `Optimization.hTrial_le_funnelUpdateWidth`, `Optimization.funnelUpdateWidth_le_self`,
  `Optimization.funnelUpdateWidth_pos`, `Optimization.funnelUpdateWidth_le_contraction`,
  `Optimization.gouldFunnelUpdateWidth`, `Optimization.hTrial_le_gouldFunnelUpdateWidth`,
  `Optimization.funnelSwitching`, `Optimization.funnelSwitching_of_zero_violation`,
  `Optimization.funnelOptimalityAccepted`, `Optimization.funnelOptimalityAccepted_f_step`,
  `Optimization.funnelOptimalityAccepted_h_step`, `Optimization.funnelRestoSwitchesToOpt`,
  `Optimization.funnelNextPhase`, `Optimization.funnelStepAccepted`, `Optimization.funnelNextWidth`,
  `Optimization.funnelNextWidth_le`, `Optimization.le_funnelNextWidth_of_optimalityAccepted`,
  `Optimization.le_funnelNextWidth_of_stepAccepted`.
- **Filter connection**: `Optimization.filterAcceptable`, `Optimization.filterAcceptable_empty`,
  `Optimization.filterAcceptable_insert_iff`, `Optimization.filterAcceptable_anti`,
  `Optimization.filterHMaxAcceptable`, `Optimization.filterHMaxAcceptable_iff_funnel_h_step`,
  `Optimization.filterHMaxAcceptable_iff_eventually_singleton`.
- **Convergence to feasibility**: `Optimization.funnel_contraction_factor_mem_Ioo`,
  `Optimization.tendsto_funnel_width_zero_of_inf_h_steps`, `Optimization.telescoping_sq_sum_le_sub`,
  `Optimization.summable_sq_of_eventually_f_steps`,
  `Optimization.tendsto_sq_zero_of_eventually_f_steps`,
  `Optimization.tendsto_zero_of_eventually_f_steps`,
  `Optimization.tendsto_violation_zero_of_funnel_sequence`,
  `Optimization.tendsto_violation_zero_of_ls_funnel_sequence`,
  `Optimization.funnelInvariant_of_optimality_accepted_seq`,
  `Optimization.pos_funnelWidth_of_optimality_accepted_seq`,
  `Optimization.tendsto_violation_zero_of_optimality_accepted_seq`.
- **Concrete `Fin 2` witnesses**: `Optimization.exists_funnel_f_step_witness_fin2`,
  `Optimization.exists_funnel_h_step_witness_fin2`,
  `Optimization.exists_funnel_rejected_step_witness_fin2`,
  `Optimization.exists_funnel_convergence_witness_fin2`.

## Source correspondence

- `03-unified-abstraction.tex` lines 153–180, Eqs. `(159)–(178)`: Section 1 (Progress Measures).
- `03-unified-abstraction.tex` lines 181–388, Algorithm `\label{alg:acceptance}` and Eqs.
  `(187)`, `(192)`, `(212)`, `(221)`, `(228)`, `(233)`, `(384)`: Section 2 (Funnel Mechanism).
- `03-unified-abstraction.tex` lines 389–422, Eqs. `(393)–(403)`: Section 3 (Filter Connection).
- `05-convergence.tex` lines 47–92, Theorem `\label{theorem:convergence_to_feasibility}`: Section 4
  (Convergence to Feasibility).

## Formalization notes

In `05-convergence.tex` (lines 47–62 and 87), Theorem 1
(`\label{theorem:convergence_to_feasibility}`) has three formal inaccuracies repaired here:
1. Parameters $\sigma$ and $\delta$ in Eq. (17) lack positivity hypotheses $0 < \sigma$ and
   $0 < \delta$ (without which `h^{(k)} ↛ 0` is immediate if $\sigma \le 0$ or $\delta \le 0$).
2. Line 49 states the overstated bound $h^{(k+n)} \le \beta \tau^{(k)}$ for all
   $k, n \in \mathbb{N}$ (which is violated whenever an $f$-type step has
   $h^{(k)} \in (\beta \tau^{(k)}, \tau^{(k)}]$ or $h^{(k+1)} \in (\beta \tau^{(k)}, \tau^{(k)}]$)
   instead of the genuine funnel invariant $h^{(k)} \le \tau^{(k)}$ from
   `03-unified-abstraction.tex:187`.
3. The telescoping display on line 87 writes $f^{(\overline{k})} - f^{(\overline{k}+N)}$ instead of
   $f^{(\overline{k})} - f^{(\overline{k}+N+1)}$.

The repaired convergence theorem is proved in `tendsto_violation_zero_of_funnel_sequence`; explicit
counterexamples to the unpatched source statements are in `ErrataCounterexamples.lean` /
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Optimization Set
open scoped Topology BigOperators Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2409_09208

/-! ### 1. Progress Measures (`03-unified-abstraction.tex:153-180`) -/

section ProgressMeasures

section Violation

variable {m : ℕ} {E : Type*}

/-- Exact $\ell_1$ equality-constraint violation $h(x) = \sum_{j=1}^m |c_j(x)|$, defined via
`Optimization.l1Violation` with empty inequality constraints. -/
def funnelViolation (c : Fin m → E → ℝ) (x : E) : ℝ :=
  l1Violation c (Fin.elim0 : Fin 0 → E → ℝ) x

theorem funnelViolation_def (c : Fin m → E → ℝ) :
    funnelViolation c = fun x ↦ l1Violation c (Fin.elim0 : Fin 0 → E → ℝ) x := rfl

@[simp, grind =]
theorem funnelViolation_apply (c : Fin m → E → ℝ) (x : E) :
    funnelViolation c x = ∑ j, |c j x| := by
  rw [funnelViolation_def]
  dsimp only
  rw [l1Violation_apply]
  simp

/-- The funnel constraint violation `Optimization.funnelViolation` is everywhere nonnegative. -/
theorem funnelViolation_nonneg (c : Fin m → E → ℝ) (x : E) : 0 ≤ funnelViolation c x := by
  rw [funnelViolation_def]
  exact l1Violation_nonneg _ _ _

/-- `Optimization.funnelViolation c x = 0` iff every constraint `c j x` vanishes. -/
theorem funnelViolation_eq_zero_iff (c : Fin m → E → ℝ) (x : E) :
    funnelViolation c x = 0 ↔ ∀ j, c j x = 0 := by
  rw [funnelViolation_def]
  dsimp only
  rw [l1Violation_eq_zero_iff]
  simp

/-- Pointwise continuity of `Optimization.funnelViolation`. -/
theorem continuousAt_funnelViolation [TopologicalSpace E] {c : Fin m → E → ℝ} {x : E}
    (hc : ∀ j, ContinuousAt (c j) x) : ContinuousAt (funnelViolation c) x := by
  rw [funnelViolation_def]
  exact continuousAt_l1Violation hc fun j ↦ j.elim0

/-- Continuity of `Optimization.funnelViolation` on a set `S`. -/
theorem continuousOn_funnelViolation [TopologicalSpace E] {c : Fin m → E → ℝ} {S : Set E}
    (hc : ∀ j, ContinuousOn (c j) S) : ContinuousOn (funnelViolation c) S := by
  rw [funnelViolation_def]
  exact continuousOn_l1Violation hc fun j ↦ j.elim0

/-- Global continuity of `Optimization.funnelViolation`. -/
theorem continuous_funnelViolation [TopologicalSpace E] {c : Fin m → E → ℝ}
    (hc : ∀ j, Continuous (c j)) : Continuous (funnelViolation c) := by
  rw [funnelViolation_def]
  exact continuous_l1Violation hc fun j ↦ j.elim0

end Violation

section ModelsAndReductions

variable {n m : ℕ}

/-- Linearized $\ell_1$ constraint violation model
$m_h(d) = \sum_{j=1}^m |c_j(x) + \langle \nabla c_j(x), d \rangle|$ at iterate `x`. -/
noncomputable def funnelConstraintModel (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin m, |c j x + ⟪∇ (c j) x, d⟫_ℝ|

theorem funnelConstraintModel_def (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    funnelConstraintModel c x = fun d ↦ ∑ j : Fin m, |c j x + ⟪∇ (c j) x, d⟫_ℝ| := rfl

@[simp, grind =]
theorem funnelConstraintModel_apply (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    funnelConstraintModel c x d = ∑ j : Fin m, |c j x + ⟪∇ (c j) x, d⟫_ℝ| := rfl

-- Not `@[simp]`: subsumed by `funnelConstraintModel_apply` (`simpNF`).
/-- At zero step `d = 0`, the constraint model equals `Optimization.funnelViolation c x`. -/
theorem funnelConstraintModel_zero (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    funnelConstraintModel c x 0 = funnelViolation c x := by
  simp

/-- The linearized constraint violation model is everywhere nonnegative. -/
theorem funnelConstraintModel_nonneg (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    0 ≤ funnelConstraintModel c x d :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Convexity of `Optimization.funnelConstraintModel c x` in the step `d`. -/
theorem funnelConstraintModel_convex_comb (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d₁ d₂ : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    funnelConstraintModel c x ((1 - α) • d₁ + α • d₂) ≤
      (1 - α) * funnelConstraintModel c x d₁ + α * funnelConstraintModel c x d₂ := by
  simp only [funnelConstraintModel_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlin : c j x + ⟪∇ (c j) x, (1 - α) • d₁ + α • d₂⟫_ℝ =
      (1 - α) * (c j x + ⟪∇ (c j) x, d₁⟫_ℝ) + α * (c j x + ⟪∇ (c j) x, d₂⟫_ℝ) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
  rw [hlin]
  calc |(1 - α) * (c j x + ⟪∇ (c j) x, d₁⟫_ℝ) + α * (c j x + ⟪∇ (c j) x, d₂⟫_ℝ)|
      ≤ |(1 - α) * (c j x + ⟪∇ (c j) x, d₁⟫_ℝ)| + |α * (c j x + ⟪∇ (c j) x, d₂⟫_ℝ)| :=
        abs_add_le _ _
    _ = (1 - α) * |c j x + ⟪∇ (c j) x, d₁⟫_ℝ| + α * |c j x + ⟪∇ (c j) x, d₂⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0]

/-- Convexity bound along a scaled step `α • d` for `α ∈ [0, 1]`. -/
theorem funnelConstraintModel_smul_le (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    funnelConstraintModel c x (α • d) ≤
      (1 - α) * funnelViolation c x + α * funnelConstraintModel c x d := by
  simpa [funnelConstraintModel_zero] using funnelConstraintModel_convex_comb c x 0 d hα0 hα1

/-- Local quadratic model $m_f(d) = \tfrac{1}{2} d^\top W d + \langle \nabla f(x), d \rangle + f(x)$
of the objective at `x`. -/
noncomputable def funnelObjModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W *ᵥ d.ofLp)) + ⟪∇ f x, d⟫_ℝ + f x

theorem funnelObjModel_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    funnelObjModel f W x = fun d ↦
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W *ᵥ d.ofLp)) + ⟪∇ f x, d⟫_ℝ + f x := rfl

@[simp, grind =]
theorem funnelObjModel_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    funnelObjModel f W x d =
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W *ᵥ d.ofLp)) + ⟪∇ f x, d⟫_ℝ + f x := rfl

-- Not `@[simp]`: subsumed by `funnelObjModel_apply` (`simpNF`).
/-- At zero step `d = 0`, the quadratic objective model equals `f x`. -/
theorem funnelObjModel_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : funnelObjModel f W x 0 = f x := by
  simp

/-- Predicted constraint violation reduction $\Delta m_h(d) = m_h(0) - m_h(d)$. -/
noncomputable def funnelPredViolationRed (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  funnelConstraintModel c x 0 - funnelConstraintModel c x d

theorem funnelPredViolationRed_def (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    funnelPredViolationRed c x d = funnelConstraintModel c x 0 - funnelConstraintModel c x d := rfl

@[simp]
theorem funnelPredViolationRed_eq (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    funnelPredViolationRed c x d = funnelViolation c x - funnelConstraintModel c x d := by
  rw [funnelPredViolationRed_def, funnelConstraintModel_zero]

-- Not `@[simp]`: subsumed by `funnelPredViolationRed_eq` (`simpNF`).
/-- At zero step `d = 0`, predicted constraint violation reduction vanishes. -/
theorem funnelPredViolationRed_zero (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : funnelPredViolationRed c x 0 = 0 := by
  simp

/-- When `d` satisfies all linearized equality constraints, predicted violation reduction equals
the full current violation `Optimization.funnelViolation c x`. -/
theorem funnelPredViolationRed_eq_funnelViolation_of_linearized
    (c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {x d : EuclideanSpace ℝ (Fin n)}
    (hlin : ∀ j, c j x + ⟪∇ (c j) x, d⟫_ℝ = 0) :
    funnelPredViolationRed c x d = funnelViolation c x := by
  rw [funnelPredViolationRed_eq, funnelConstraintModel_apply]
  simp only [hlin, abs_zero, Finset.sum_const_zero, sub_zero]

/-- Predicted objective reduction $\Delta m_f(d) = m_f(0) - m_f(d)$. -/
noncomputable def funnelPredObjRed (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  funnelObjModel f W x 0 - funnelObjModel f W x d

theorem funnelPredObjRed_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    funnelPredObjRed f W x d = funnelObjModel f W x 0 - funnelObjModel f W x d := rfl

@[simp]
theorem funnelPredObjRed_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    funnelPredObjRed f W x d =
      -(1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W *ᵥ d.ofLp)) - ⟪∇ f x, d⟫_ℝ := by
  rw [funnelPredObjRed_def, funnelObjModel_zero, funnelObjModel_apply]; ring

-- Not `@[simp]`: subsumed by `funnelPredObjRed_eq` (`simpNF`).
/-- At zero step `d = 0`, predicted objective reduction vanishes. -/
theorem funnelPredObjRed_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : funnelPredObjRed f W x 0 = 0 := by
  simp

end ModelsAndReductions

section ActualReductions

/-- Actual objective reduction $\Delta f(d) = f(x) - f(x + d)$. -/
def funnelActualObjRed {E : Type*} [Add E] (f : E → ℝ) (x d : E) : ℝ :=
  f x - f (x + d)

theorem funnelActualObjRed_def {E : Type*} [Add E] (f : E → ℝ) (x : E) :
    funnelActualObjRed f x = fun d ↦ f x - f (x + d) := rfl

@[simp, grind =]
theorem funnelActualObjRed_apply {E : Type*} [Add E] (f : E → ℝ) (x d : E) :
    funnelActualObjRed f x d = f x - f (x + d) := rfl

-- Not `@[simp]`: subsumed by `funnelActualObjRed_apply` (`simpNF`).
/-- At zero step `d = 0`, actual objective reduction vanishes. -/
theorem funnelActualObjRed_zero {E : Type*} [AddZeroClass E] (f : E → ℝ) (x : E) :
    funnelActualObjRed f x 0 = 0 := by
  simp

/-- Actual constraint violation reduction $\Delta h(d) = h(x) - h(x + d)$. -/
def funnelActualViolationRed {m : ℕ} {E : Type*} [Add E] (c : Fin m → E → ℝ) (x d : E) : ℝ :=
  funnelViolation c x - funnelViolation c (x + d)

theorem funnelActualViolationRed_def {m : ℕ} {E : Type*} [Add E] (c : Fin m → E → ℝ) (x : E) :
    funnelActualViolationRed c x = fun d ↦ funnelViolation c x - funnelViolation c (x + d) := rfl

@[simp, grind =]
theorem funnelActualViolationRed_apply {m : ℕ} {E : Type*} [Add E] (c : Fin m → E → ℝ)
    (x d : E) :
    funnelActualViolationRed c x d = funnelViolation c x - funnelViolation c (x + d) := rfl

-- Not `@[simp]`: subsumed by `funnelActualViolationRed_apply` (`simpNF`).
/-- At zero step `d = 0`, actual constraint violation reduction vanishes. -/
theorem funnelActualViolationRed_zero {m : ℕ} {E : Type*} [AddZeroClass E] (c : Fin m → E → ℝ)
    (x : E) : funnelActualViolationRed c x 0 = 0 := by
  simp

end ActualReductions

end ProgressMeasures

/-! ### 2. Funnel Mechanism, Restoration Acceptance, and Gould Update (03-unified-abstraction) -/

section FunnelMechanism

/-- Phase of the restoration funnel SQP globalization method. -/
inductive FunnelPhase : Type
  /-- Optimality phase solving the full SQP subproblem. -/
  | optimality
  /-- Feasibility restoration phase minimizing constraint violation. -/
  | restoration
  deriving DecidableEq, Repr

/-- Initial funnel width $\tau^{(0)} = \max(\bar{\tau}, \bar{\kappa} h^{(0)})$. -/
def funnelInitWidth (τBar κBar h₀ : ℝ) : ℝ :=
  max τBar (κBar * h₀)

theorem funnelInitWidth_def (τBar κBar : ℝ) :
    funnelInitWidth τBar κBar = fun h₀ ↦ max τBar (κBar * h₀) := rfl

@[simp, grind =]
theorem funnelInitWidth_apply (τBar κBar h₀ : ℝ) :
    funnelInitWidth τBar κBar h₀ = max τBar (κBar * h₀) := rfl

/-- Positivity of `Optimization.funnelInitWidth` when `0 < τBar`. -/
theorem funnelInitWidth_pos {τBar : ℝ} (hτBar : 0 < τBar) (κBar h₀ : ℝ) :
    0 < funnelInitWidth τBar κBar h₀ :=
  lt_max_of_lt_left hτBar

/-- The initial violation `h₀` lies inside `Optimization.funnelInitWidth` whenever `0 ≤ h₀` and
`1 ≤ κBar`. -/
theorem le_funnelInitWidth (τBar : ℝ) {κBar h₀ : ℝ} (hh₀ : 0 ≤ h₀) (hκBar : 1 ≤ κBar) :
    h₀ ≤ funnelInitWidth τBar κBar h₀ :=
  le_max_of_le_right (by simpa using mul_le_mul_of_nonneg_right hκBar hh₀)

/-- Strict funnel inclusion `h₀ < funnelInitWidth τBar κBar h₀` when `0 < τBar`, `1 < κBar`, and
`0 ≤ h₀`. -/
theorem lt_funnelInitWidth {τBar κBar h₀ : ℝ} (hτBar : 0 < τBar) (hκBar : 1 < κBar)
    (hh₀ : 0 ≤ h₀) : h₀ < funnelInitWidth τBar κBar h₀ := by
  rcases hh₀.eq_or_lt with rfl | hh₀_pos
  · exact funnelInitWidth_pos hτBar κBar 0
  · exact lt_max_of_lt_right (by simpa using mul_lt_mul_of_pos_right hκBar hh₀_pos)

/-- Funnel width update $\tau^{(k+1)} = (1 - \kappa) h_{\mathrm{trial}} + \kappa \tau^{(k)}$. -/
def funnelUpdateWidth (κ τ hTrial : ℝ) : ℝ :=
  (1 - κ) * hTrial + κ * τ

theorem funnelUpdateWidth_def (κ τ : ℝ) :
    funnelUpdateWidth κ τ = fun hTrial ↦ (1 - κ) * hTrial + κ * τ := rfl

@[simp, grind =]
theorem funnelUpdateWidth_apply (κ τ hTrial : ℝ) :
    funnelUpdateWidth κ τ hTrial = (1 - κ) * hTrial + κ * τ := rfl

/-- The trial violation remains inside the updated funnel when `0 ≤ κ` and `hTrial ≤ τ`. -/
theorem hTrial_le_funnelUpdateWidth {κ τ hTrial : ℝ} (hκ₀ : 0 ≤ κ) (hh : hTrial ≤ τ) :
    hTrial ≤ funnelUpdateWidth κ τ hTrial := by
  rw [funnelUpdateWidth_apply]
  have hdiff : 0 ≤ κ * (τ - hTrial) := mul_nonneg hκ₀ (sub_nonneg.mpr hh)
  linarith

/-- The updated funnel width is non-increasing when `κ ≤ 1` and `hTrial ≤ τ`. -/
theorem funnelUpdateWidth_le_self {κ τ hTrial : ℝ} (hκ₁ : κ ≤ 1) (hh : hTrial ≤ τ) :
    funnelUpdateWidth κ τ hTrial ≤ τ := by
  rw [funnelUpdateWidth_apply]
  have hdiff : 0 ≤ (1 - κ) * (τ - hTrial) := mul_nonneg (sub_nonneg.mpr hκ₁) (sub_nonneg.mpr hh)
  linarith

/-- Positivity of `Optimization.funnelUpdateWidth` when `0 < κ ≤ 1`, `0 ≤ hTrial`, and `0 < τ`. -/
theorem funnelUpdateWidth_pos {κ τ hTrial : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hh : 0 ≤ hTrial) (hτ : 0 < τ) : 0 < funnelUpdateWidth κ τ hTrial := by
  rw [funnelUpdateWidth_apply]
  have h1 : 0 ≤ (1 - κ) * hTrial := mul_nonneg (sub_nonneg.mpr hκ₁) hh
  have h2 : 0 < κ * τ := mul_pos hκ₀ hτ
  linarith

/-- Contraction bound for `Optimization.funnelUpdateWidth` on an $h$-type step `hTrial ≤ β * τ`. -/
theorem funnelUpdateWidth_le_contraction {β κ τ hTrial : ℝ} (hκ₁ : κ ≤ 1)
    (hh : hTrial ≤ β * τ) :
    funnelUpdateWidth κ τ hTrial ≤ (1 - (1 - β) * (1 - κ)) * τ := by
  rw [funnelUpdateWidth_apply]
  have hmul : (1 - κ) * hTrial ≤ (1 - κ) * (β * τ) :=
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hκ₁)
  linarith

/-- Gould's original funnel update
$\max(\beta \tau, (1 - \kappa) h_{\mathrm{trial}} + \kappa h_{\mathrm{curr}})$. -/
def gouldFunnelUpdateWidth (β κ τ hCurr hTrial : ℝ) : ℝ :=
  max (β * τ) ((1 - κ) * hTrial + κ * hCurr)

theorem gouldFunnelUpdateWidth_def (β κ τ hCurr : ℝ) :
    gouldFunnelUpdateWidth β κ τ hCurr = fun hTrial ↦
      max (β * τ) ((1 - κ) * hTrial + κ * hCurr) := rfl

@[simp, grind =]
theorem gouldFunnelUpdateWidth_apply (β κ τ hCurr hTrial : ℝ) :
    gouldFunnelUpdateWidth β κ τ hCurr hTrial =
      max (β * τ) ((1 - κ) * hTrial + κ * hCurr) := rfl

/-- Gould's funnel update keeps the trial iterate inside the funnel whenever `0 ≤ κ` and
`hTrial ≤ hCurr`. -/
theorem hTrial_le_gouldFunnelUpdateWidth (β τ : ℝ) {κ hCurr hTrial : ℝ} (hκ₀ : 0 ≤ κ)
    (hh : hTrial ≤ hCurr) :
    hTrial ≤ gouldFunnelUpdateWidth β κ τ hCurr hTrial :=
  le_max_of_le_right (hTrial_le_funnelUpdateWidth hκ₀ hh)

/-- Funnel switching condition $\Delta m_f \ge \delta h_{\mathrm{curr}}^2$. -/
def funnelSwitching (δ predObjRed hCurr : ℝ) : Prop :=
  δ * hCurr ^ 2 ≤ predObjRed

theorem funnelSwitching_def (δ predObjRed hCurr : ℝ) :
    funnelSwitching δ predObjRed hCurr = (δ * hCurr ^ 2 ≤ predObjRed) := rfl

@[simp, grind =]
theorem funnelSwitching_iff (δ predObjRed hCurr : ℝ) :
    funnelSwitching δ predObjRed hCurr ↔ δ * hCurr ^ 2 ≤ predObjRed := Iff.rfl

/-- At zero constraint violation, the switching condition holds whenever `0 ≤ predObjRed`. -/
theorem funnelSwitching_of_zero_violation (δ : ℝ) {predObjRed : ℝ} (hpred : 0 ≤ predObjRed) :
    funnelSwitching δ predObjRed 0 := by
  simpa [funnelSwitching_iff] using hpred

/-- Optimality-phase funnel acceptance predicate: the trial iterate satisfies the funnel condition
`hTrial ≤ τ`, and either the switching condition holds with Armijo decrease `σ * predObjRed ≤
actualObjRed`, or the switching condition fails with sufficient funnel decrease `hTrial ≤ β * τ`. -/
def funnelOptimalityAccepted (β δ σ τ hCurr hTrial predObjRed actualObjRed : ℝ) : Prop :=
  hTrial ≤ τ ∧
    ((δ * hCurr ^ 2 ≤ predObjRed ∧ σ * predObjRed ≤ actualObjRed) ∨
      (predObjRed < δ * hCurr ^ 2 ∧ hTrial ≤ β * τ))

theorem funnelOptimalityAccepted_def (β δ σ τ hCurr hTrial predObjRed actualObjRed : ℝ) :
    funnelOptimalityAccepted β δ σ τ hCurr hTrial predObjRed actualObjRed =
      (hTrial ≤ τ ∧
        ((δ * hCurr ^ 2 ≤ predObjRed ∧ σ * predObjRed ≤ actualObjRed) ∨
          (predObjRed < δ * hCurr ^ 2 ∧ hTrial ≤ β * τ))) := rfl

@[simp, grind =]
theorem funnelOptimalityAccepted_iff (β δ σ τ hCurr hTrial predObjRed actualObjRed : ℝ) :
    funnelOptimalityAccepted β δ σ τ hCurr hTrial predObjRed actualObjRed ↔
      hTrial ≤ τ ∧
        ((δ * hCurr ^ 2 ≤ predObjRed ∧ σ * predObjRed ≤ actualObjRed) ∨
          (predObjRed < δ * hCurr ^ 2 ∧ hTrial ≤ β * τ)) := Iff.rfl

/-- An $f$-type step inside the funnel satisfying switching and Armijo decrease is accepted. -/
theorem funnelOptimalityAccepted_f_step {β δ σ τ hCurr hTrial predObjRed actualObjRed : ℝ}
    (hFun : hTrial ≤ τ) (hSw : funnelSwitching δ predObjRed hCurr)
    (hArm : σ * predObjRed ≤ actualObjRed) :
    funnelOptimalityAccepted β δ σ τ hCurr hTrial predObjRed actualObjRed :=
  ⟨hFun, Or.inl ⟨hSw, hArm⟩⟩

/-- An $h$-type step inside the funnel failing switching and satisfying sufficient funnel decrease
is accepted. -/
theorem funnelOptimalityAccepted_h_step {β δ σ τ hCurr hTrial predObjRed actualObjRed : ℝ}
    (hFun : hTrial ≤ τ) (hNoSw : ¬ funnelSwitching δ predObjRed hCurr)
    (hDec : hTrial ≤ β * τ) :
    funnelOptimalityAccepted β δ σ τ hCurr hTrial predObjRed actualObjRed :=
  ⟨hFun, Or.inr ⟨lt_of_not_ge hNoSw, hDec⟩⟩

/-- Condition for switching from the feasibility restoration phase back to the optimality phase. -/
def funnelRestoSwitchesToOpt (phase : FunnelPhase) (subFeas : Prop)
    (β τ hResto hTrial : ℝ) : Prop :=
  phase = .restoration ∧ subFeas ∧ hTrial ≤ β * min τ hResto

theorem funnelRestoSwitchesToOpt_def (phase : FunnelPhase) (subFeas : Prop)
    (β τ hResto hTrial : ℝ) :
    funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial =
      (phase = .restoration ∧ subFeas ∧ hTrial ≤ β * min τ hResto) := rfl

@[simp, grind =]
theorem funnelRestoSwitchesToOpt_iff (phase : FunnelPhase) (subFeas : Prop)
    (β τ hResto hTrial : ℝ) :
    funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial ↔
      phase = .restoration ∧ subFeas ∧ hTrial ≤ β * min τ hResto := Iff.rfl

/-- Phase after evaluating the restoration-to-optimality switch in the restoration funnel
acceptance test. -/
noncomputable def funnelNextPhase (phase : FunnelPhase) (subFeas : Prop)
    (dNorm β τ hResto hTrial : ℝ) : FunnelPhase := by
  classical
  exact if dNorm = 0 then phase
    else if funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial then .optimality
    else phase

theorem funnelNextPhase_def (phase : FunnelPhase) (subFeas : Prop)
    (dNorm β τ hResto hTrial : ℝ) [Decidable (dNorm = 0)]
    [Decidable (funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial)] :
    funnelNextPhase phase subFeas dNorm β τ hResto hTrial =
      if dNorm = 0 then phase
      else if funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial then .optimality
      else phase := by
  classical
  dsimp only [funnelNextPhase]
  split_ifs <;> rfl

/-- Zero step norm leaves the phase unchanged. -/
theorem funnelNextPhase_of_dNorm_eq_zero (phase : FunnelPhase) (subFeas : Prop)
    {dNorm : ℝ} (hd : dNorm = 0) (β τ hResto hTrial : ℝ) :
    funnelNextPhase phase subFeas dNorm β τ hResto hTrial = phase := by
  classical
  simp [funnelNextPhase, hd]

/-- Nonzero step satisfying the restoration switch condition transitions to `.optimality`. -/
theorem funnelNextPhase_of_switch (phase : FunnelPhase) (subFeas : Prop)
    {dNorm β τ hResto hTrial : ℝ} (hd : dNorm ≠ 0)
    (hsw : funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial) :
    funnelNextPhase phase subFeas dNorm β τ hResto hTrial = .optimality := by
  classical
  dsimp only [funnelNextPhase]
  simp only [eq_false hd, eq_true hsw, ↓reduceIte]

/-- When the restoration switch condition fails, the phase remains unchanged. -/
theorem funnelNextPhase_of_not_switch (phase : FunnelPhase) (subFeas : Prop)
    {dNorm β τ hResto hTrial : ℝ}
    (hns : ¬ funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial) :
    funnelNextPhase phase subFeas dNorm β τ hResto hTrial = phase := by
  classical
  dsimp only [funnelNextPhase]
  simp only [eq_false hns, ↓reduceIte, ite_self]

@[simp]
theorem funnelNextPhase_optimality (subFeas : Prop) (dNorm β τ hResto hTrial : ℝ) :
    funnelNextPhase .optimality subFeas dNorm β τ hResto hTrial = .optimality := by
  classical
  dsimp only [funnelNextPhase]
  split_ifs with h1 h2
  · rfl
  · rfl
  · rfl

/-- Complete restoration funnel acceptance predicate matching the control flow of the restoration
funnel acceptance test. -/
def funnelStepAccepted (phase : FunnelPhase) (subFeas : Prop)
    (β δ σ dNorm τ hResto hCurr hTrial predObjRed actualObjRed predViolRed
      actualViolRed : ℝ) : Prop :=
  dNorm = 0 ∨
    ((funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial ∨ phase = .optimality) ∧
      funnelOptimalityAccepted β δ σ τ hCurr hTrial predObjRed actualObjRed) ∨
    (phase = .restoration ∧ ¬ funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial ∧
      σ * predViolRed ≤ actualViolRed)

theorem funnelStepAccepted_def (phase : FunnelPhase) (subFeas : Prop)
    (β δ σ dNorm τ hResto hCurr hTrial predObjRed actualObjRed predViolRed
      actualViolRed : ℝ) :
    funnelStepAccepted phase subFeas β δ σ dNorm τ hResto hCurr hTrial predObjRed actualObjRed
        predViolRed actualViolRed =
      (dNorm = 0 ∨
        ((funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial ∨ phase = .optimality) ∧
          funnelOptimalityAccepted β δ σ τ hCurr hTrial predObjRed actualObjRed) ∨
        (phase = .restoration ∧ ¬ funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial ∧
          σ * predViolRed ≤ actualViolRed)) := rfl

@[simp, grind =]
theorem funnelStepAccepted_iff (phase : FunnelPhase) (subFeas : Prop)
    (β δ σ dNorm τ hResto hCurr hTrial predObjRed actualObjRed predViolRed
      actualViolRed : ℝ) :
    funnelStepAccepted phase subFeas β δ σ dNorm τ hResto hCurr hTrial predObjRed actualObjRed
        predViolRed actualViolRed ↔
      dNorm = 0 ∨
        ((funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial ∨ phase = .optimality) ∧
          funnelOptimalityAccepted β δ σ τ hCurr hTrial predObjRed actualObjRed) ∨
        (phase = .restoration ∧ ¬ funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial ∧
          σ * predViolRed ≤ actualViolRed) := Iff.rfl

/-- A step with zero direction norm is always accepted. -/
theorem funnelStepAccepted_of_dNorm_eq_zero (phase : FunnelPhase) (subFeas : Prop)
    (β δ σ : ℝ) {dNorm : ℝ} (hd : dNorm = 0)
    (τ hResto hCurr hTrial predObjRed actualObjRed predViolRed actualViolRed : ℝ) :
    funnelStepAccepted phase subFeas β δ σ dNorm τ hResto hCurr hTrial predObjRed actualObjRed
      predViolRed actualViolRed :=
  Or.inl hd

/-- In `.optimality` with nonzero direction norm, step acceptance reduces to
`Optimization.funnelOptimalityAccepted`. -/
theorem funnelStepAccepted_optimality_iff (subFeas : Prop) (β δ σ : ℝ) {dNorm : ℝ}
    (hd : dNorm ≠ 0) (τ hResto hCurr hTrial predObjRed actualObjRed predViolRed
      actualViolRed : ℝ) :
    funnelStepAccepted .optimality subFeas β δ σ dNorm τ hResto hCurr hTrial predObjRed actualObjRed
        predViolRed actualViolRed ↔
      funnelOptimalityAccepted β δ σ τ hCurr hTrial predObjRed actualObjRed := by
  simp [hd]

/-- In `.restoration` with nonzero direction norm, when switching to `.optimality` holds, step
acceptance reduces to `Optimization.funnelOptimalityAccepted`. -/
theorem funnelStepAccepted_restoration_switch_iff {subFeas : Prop} {β δ σ dNorm τ hResto hCurr
    hTrial predObjRed actualObjRed predViolRed actualViolRed : ℝ} (hd : dNorm ≠ 0)
    (hsw : funnelRestoSwitchesToOpt .restoration subFeas β τ hResto hTrial) :
    funnelStepAccepted .restoration subFeas β δ σ dNorm τ hResto hCurr hTrial predObjRed
        actualObjRed predViolRed actualViolRed ↔
      funnelOptimalityAccepted β δ σ τ hCurr hTrial predObjRed actualObjRed := by
  rw [funnelStepAccepted_iff]
  constructor
  · rintro (hd0 | ⟨_, hopt⟩ | ⟨_, hns, _⟩)
    · exact absurd hd0 hd
    · exact hopt
    · exact absurd hsw hns
  · exact fun hopt ↦ Or.inr (Or.inl ⟨Or.inl hsw, hopt⟩)

/-- In `.restoration` with nonzero direction norm, when switching fails, step acceptance reduces to
the Armijo violation condition `σ * predViolRed ≤ actualViolRed`. -/
theorem funnelStepAccepted_restoration_no_switch_iff {subFeas : Prop} {β δ σ dNorm τ hResto hCurr
    hTrial predObjRed actualObjRed predViolRed actualViolRed : ℝ} (hd : dNorm ≠ 0)
    (hns : ¬ funnelRestoSwitchesToOpt .restoration subFeas β τ hResto hTrial) :
    funnelStepAccepted .restoration subFeas β δ σ dNorm τ hResto hCurr hTrial predObjRed
        actualObjRed predViolRed actualViolRed ↔
      σ * predViolRed ≤ actualViolRed := by
  rw [funnelStepAccepted_iff]
  constructor
  · rintro (hd0 | ⟨hbr, _⟩ | ⟨_, _, harm⟩)
    · exact absurd hd0 hd
    · rcases hbr with hsw | hopt
      · exact absurd hsw hns
      · cases hopt
    · exact harm
  · exact fun harm ↦ Or.inr (Or.inr ⟨rfl, hns, harm⟩)

/-- Updated funnel width $\tau^{(k+1)}$ after executing the restoration funnel acceptance test. -/
noncomputable def funnelNextWidth (phase : FunnelPhase) (subFeas : Prop)
    (β δ κ dNorm τ hResto hCurr hTrial predObjRed : ℝ) : ℝ := by
  classical
  exact if dNorm = 0 then τ
    else if funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial ∨
        (phase = .optimality ∧ hTrial ≤ τ ∧ predObjRed < δ * hCurr ^ 2 ∧
          hTrial ≤ β * τ) then
      funnelUpdateWidth κ τ hTrial
    else τ

theorem funnelNextWidth_def (phase : FunnelPhase) (subFeas : Prop)
    (β δ κ dNorm τ hResto hCurr hTrial predObjRed : ℝ) [Decidable (dNorm = 0)]
    [Decidable (funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial ∨
      (phase = .optimality ∧ hTrial ≤ τ ∧ predObjRed < δ * hCurr ^ 2 ∧ hTrial ≤ β * τ))] :
    funnelNextWidth phase subFeas β δ κ dNorm τ hResto hCurr hTrial predObjRed =
      if dNorm = 0 then τ
      else if funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial ∨
          (phase = .optimality ∧ hTrial ≤ τ ∧ predObjRed < δ * hCurr ^ 2 ∧ hTrial ≤ β * τ) then
        funnelUpdateWidth κ τ hTrial
      else τ := by
  classical
  dsimp only [funnelNextWidth]
  split_ifs <;> rfl

/-- Zero direction norm leaves the funnel width unchanged. -/
theorem funnelNextWidth_of_dNorm_eq_zero (phase : FunnelPhase) (subFeas : Prop)
    (β δ κ : ℝ) {dNorm : ℝ} (hd : dNorm = 0) (τ hResto hCurr hTrial predObjRed : ℝ) :
    funnelNextWidth phase subFeas β δ κ dNorm τ hResto hCurr hTrial predObjRed = τ := by
  classical
  dsimp only [funnelNextWidth]
  simp only [hd, ↓reduceIte]

/-- Nonzero step switching from restoration to optimality updates the funnel width via
`Optimization.funnelUpdateWidth`. -/
theorem funnelNextWidth_of_switch (phase : FunnelPhase) (subFeas : Prop)
    {β δ κ dNorm τ hResto hCurr hTrial predObjRed : ℝ} (hd : dNorm ≠ 0)
    (hsw : funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial) :
    funnelNextWidth phase subFeas β δ κ dNorm τ hResto hCurr hTrial predObjRed =
      funnelUpdateWidth κ τ hTrial := by
  classical
  dsimp only [funnelNextWidth]
  split_ifs with h1 h2
  · exact absurd h1 hd
  · rfl
  · exact absurd (Or.inl hsw) h2

/-- Nonzero optimality $h$-type step updates the funnel width via
`Optimization.funnelUpdateWidth`. -/
theorem funnelNextWidth_of_h_step (subFeas : Prop)
    {β δ κ dNorm τ hResto hCurr hTrial predObjRed : ℝ} (hd : dNorm ≠ 0)
    (hFun : hTrial ≤ τ) (hNoSw : ¬ funnelSwitching δ predObjRed hCurr)
    (hDec : hTrial ≤ β * τ) :
    funnelNextWidth .optimality subFeas β δ κ dNorm τ hResto hCurr hTrial predObjRed =
      funnelUpdateWidth κ τ hTrial := by
  classical
  have hlt : predObjRed < δ * hCurr ^ 2 := lt_of_not_ge hNoSw
  dsimp only [funnelNextWidth]
  split_ifs with h1 h2
  · exact absurd h1 hd
  · rfl
  · exact absurd (Or.inr ⟨rfl, hFun, hlt, hDec⟩) h2

/-- In `.optimality`, when switching holds (an $f$-type step), the funnel width is unchanged. -/
theorem funnelNextWidth_of_f_step (subFeas : Prop)
    {β δ κ dNorm τ hResto hCurr hTrial predObjRed : ℝ}
    (hSw : funnelSwitching δ predObjRed hCurr) :
    funnelNextWidth .optimality subFeas β δ κ dNorm τ hResto hCurr hTrial predObjRed = τ := by
  classical
  dsimp only [funnelNextWidth]
  split_ifs with h1 h2
  · rfl
  · rcases h2 with hsw | ⟨_, _, hlt, _⟩
    · exact absurd hsw.1 (by decide)
    · exact absurd hlt (not_lt_of_ge hSw)
  · rfl

/-- In `.restoration` without switching to optimality, the funnel width is unchanged. -/
theorem funnelNextWidth_of_restoration_no_switch (subFeas : Prop)
    {β δ κ dNorm τ hResto hCurr hTrial predObjRed : ℝ}
    (hns : ¬ funnelRestoSwitchesToOpt .restoration subFeas β τ hResto hTrial) :
    funnelNextWidth .restoration subFeas β δ κ dNorm τ hResto hCurr hTrial predObjRed = τ := by
  classical
  dsimp only [funnelNextWidth]
  split_ifs with h1 h2
  · rfl
  · rcases h2 with hsw | ⟨hopt, _⟩
    · exact absurd hsw hns
    · exact absurd hopt (by decide)
  · rfl

/-- Monotonicity of `Optimization.funnelNextWidth`: whenever `0 ≤ β ≤ 1`, `κ ≤ 1`, and `0 ≤ τ`,
the updated funnel width never exceeds `τ`. -/
theorem funnelNextWidth_le (phase : FunnelPhase) (subFeas : Prop)
    {β δ κ dNorm τ hResto hCurr hTrial predObjRed : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hκ₁ : κ ≤ 1) (hτ₀ : 0 ≤ τ) :
    funnelNextWidth phase subFeas β δ κ dNorm τ hResto hCurr hTrial predObjRed ≤ τ := by
  classical
  by_cases hd : dNorm = 0
  · simp [funnelNextWidth_of_dNorm_eq_zero, hd]
  · simp only [funnelNextWidth, hd, ↓reduceIte]
    split_ifs with hcond
    · rcases hcond with hsw | hopt
      · have hle : hTrial ≤ τ := by
          have h1 : hTrial ≤ β * min τ hResto := hsw.2.2
          have h2 : β * min τ hResto ≤ β * τ := mul_le_mul_of_nonneg_left (min_le_left _ _) hβ₀
          have h3 : β * τ ≤ 1 * τ := mul_le_mul_of_nonneg_right hβ₁ hτ₀
          linarith
        exact funnelUpdateWidth_le_self hκ₁ hle
      · exact funnelUpdateWidth_le_self hκ₁ hopt.2.1
    · exact le_rfl

/-- On any step satisfying `Optimization.funnelOptimalityAccepted` (with `0 ≤ κ`), the trial
violation remains bounded by `Optimization.funnelNextWidth`. -/
theorem le_funnelNextWidth_of_optimalityAccepted (phase : FunnelPhase) (subFeas : Prop)
    {β δ κ σ dNorm τ hResto hCurr hTrial predObjRed actualObjRed : ℝ}
    (hκ₀ : 0 ≤ κ)
    (hOpt : funnelOptimalityAccepted β δ σ τ hCurr hTrial predObjRed actualObjRed) :
    hTrial ≤ funnelNextWidth phase subFeas β δ κ dNorm τ hResto hCurr hTrial predObjRed := by
  classical
  have hFun : hTrial ≤ τ := hOpt.1
  simp only [funnelNextWidth]
  split_ifs
  · exact hFun
  · exact hTrial_le_funnelUpdateWidth hκ₀ hFun
  · exact hFun

/-- On any accepted nonzero optimality or switched restoration step (with `0 ≤ κ`), the trial
violation remains bounded by `Optimization.funnelNextWidth`. -/
theorem le_funnelNextWidth_of_stepAccepted {phase : FunnelPhase} {subFeas : Prop}
    {β δ κ σ dNorm τ hResto hCurr hTrial predObjRed actualObjRed predViolRed actualViolRed : ℝ}
    (hκ₀ : 0 ≤ κ) (hd : dNorm ≠ 0)
    (hAcc : funnelStepAccepted phase subFeas β δ σ dNorm τ hResto hCurr hTrial predObjRed
      actualObjRed predViolRed actualViolRed)
    (hBranch : phase = .optimality ∨ funnelRestoSwitchesToOpt phase subFeas β τ hResto hTrial) :
    hTrial ≤ funnelNextWidth phase subFeas β δ κ dNorm τ hResto hCurr hTrial predObjRed := by
  rcases hAcc with rfl | hAcc
  · exact absurd rfl hd
  · rcases hAcc with ⟨_, hOpt⟩ | ⟨hrest, hns, _⟩
    · exact le_funnelNextWidth_of_optimalityAccepted phase subFeas hκ₀ hOpt
    · exfalso
      rcases hBranch with rfl | hsw
      · exact absurd hrest (by decide)
      · exact hns hsw

end FunnelMechanism

/-! ### 3. Filter Methods and One-Entry Filter Connection (`03-unified-abstraction.tex:389-422`) -/

section FilterConnection

/-- Filter acceptability predicate for `(hTrial, fTrial)` with respect to a filter
`F : Set (ℝ × ℝ)` and parameters `β, γ`: for every `(h_p, f_p) ∈ F`, either
`hTrial ≤ β * h_p` or `fTrial ≤ f_p - γ * hTrial`. -/
def filterAcceptable (β γ : ℝ) (F : Set (ℝ × ℝ)) (hTrial fTrial : ℝ) : Prop :=
  ∀ p ∈ F, hTrial ≤ β * p.1 ∨ fTrial ≤ p.2 - γ * hTrial

theorem filterAcceptable_def (β γ : ℝ) (F : Set (ℝ × ℝ)) (hTrial fTrial : ℝ) :
    filterAcceptable β γ F hTrial fTrial =
      (∀ p ∈ F, hTrial ≤ β * p.1 ∨ fTrial ≤ p.2 - γ * hTrial) := rfl

@[simp, grind =]
theorem filterAcceptable_iff (β γ : ℝ) (F : Set (ℝ × ℝ)) (hTrial fTrial : ℝ) :
    filterAcceptable β γ F hTrial fTrial ↔
      ∀ p ∈ F, hTrial ≤ β * p.1 ∨ fTrial ≤ p.2 - γ * hTrial := Iff.rfl

-- Not `@[simp]`: subsumed by `filterAcceptable_iff` (`simpNF`).
/-- Every trial pair is acceptable to the empty filter. -/
theorem filterAcceptable_empty (β γ hTrial fTrial : ℝ) :
    filterAcceptable β γ ∅ hTrial fTrial := by
  simp

/-- Acceptability to `insert p F` splits into acceptability to `p` and to `F`. -/
theorem filterAcceptable_insert_iff (β γ : ℝ) (p : ℝ × ℝ) (F : Set (ℝ × ℝ))
    (hTrial fTrial : ℝ) :
    filterAcceptable β γ (insert p F) hTrial fTrial ↔
      (hTrial ≤ β * p.1 ∨ fTrial ≤ p.2 - γ * hTrial) ∧
        filterAcceptable β γ F hTrial fTrial := by
  simp [filterAcceptable_iff, or_and_right]

/-- Acceptability is antitone with respect to filter inclusion. -/
theorem filterAcceptable_anti {β γ : ℝ} {F₁ F₂ : Set (ℝ × ℝ)} (hsub : F₁ ⊆ F₂)
    {hTrial fTrial : ℝ} (hAcc : filterAcceptable β γ F₂ hTrial fTrial) :
    filterAcceptable β γ F₁ hTrial fTrial :=
  fun p hp ↦ hAcc p (hsub hp)

/-- Filter upper-bound acceptability condition $h_{\mathrm{trial}} \le \beta h_{\max}$. -/
def filterHMaxAcceptable (β hMax hTrial : ℝ) : Prop :=
  hTrial ≤ β * hMax

theorem filterHMaxAcceptable_def (β hMax hTrial : ℝ) :
    filterHMaxAcceptable β hMax hTrial = (hTrial ≤ β * hMax) := rfl

@[simp, grind =]
theorem filterHMaxAcceptable_iff (β hMax hTrial : ℝ) :
    filterHMaxAcceptable β hMax hTrial ↔ hTrial ≤ β * hMax := Iff.rfl

/-- Filter upper-bound acceptability with `hMax = τ` coincides with the funnel $h$-step sufficient
decrease condition. -/
theorem filterHMaxAcceptable_iff_funnel_h_step (β τ hTrial : ℝ) :
    filterHMaxAcceptable β τ hTrial ↔ hTrial ≤ β * τ :=
  filterHMaxAcceptable_iff β τ hTrial

/-- Asymptotic one-entry filter interpretation: `Optimization.filterHMaxAcceptable β hMax hTrial`
holds if and only if `(hTrial, fTrial)` is acceptable to the singleton filter `{(hMax, B)}` for all
sufficiently negative `B`. -/
theorem filterHMaxAcceptable_iff_eventually_singleton (β γ hMax hTrial fTrial : ℝ) :
    filterHMaxAcceptable β hMax hTrial ↔
      ∀ᶠ B : ℝ in Filter.atBot, filterAcceptable β γ {(hMax, B)} hTrial fTrial := by
  simp only [filterHMaxAcceptable_iff, filterAcceptable_iff, mem_singleton_iff, forall_eq]
  constructor
  · intro h
    exact Filter.Eventually.of_forall fun _ ↦ Or.inl h
  · intro hev
    obtain ⟨B₀, hB₀⟩ := Filter.eventually_atBot.mp hev
    let B : ℝ := min B₀ (fTrial + γ * hTrial - 1)
    rcases hB₀ B (min_le_left _ _) with hle | hf
    · exact hle
    · exfalso
      have hB_le : B ≤ fTrial + γ * hTrial - 1 := min_le_right _ _
      linarith

end FilterConnection

/-! ### 4. Convergence to Feasibility (`05-convergence.tex:47-92`) -/

section ConvergenceToFeasibility

/-- The funnel contraction factor `1 - (1 - β) * (1 - κ)` lies strictly in `(0, 1)` whenever
`β ∈ (0, 1)` and `κ ∈ (0, 1)`. -/
theorem funnel_contraction_factor_mem_Ioo {β κ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    1 - (1 - β) * (1 - κ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  refine ⟨?_, ?_⟩
  · have hpos : 0 < β + κ * (1 - β) := add_pos hβ₀ (mul_pos hκ₀ h1β)
    linarith
  · have hmul : 0 < (1 - β) * (1 - κ) := mul_pos h1β h1κ
    linarith

/-- If `τ : ℕ → ℝ` is nonnegative, non-increasing, and contracts via
`Optimization.funnelUpdateWidth` at infinitely many indices `k`, then `τ` converges to `0`. -/
theorem tendsto_funnel_width_zero_of_inf_h_steps {β κ : ℝ} {τ h : ℕ → ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hτ_nonneg : ∀ k, 0 ≤ τ k) (hτ_mono : ∀ k, τ (k + 1) ≤ τ k)
    (hInf : {k : ℕ | h (k + 1) ≤ β * τ k ∧
      τ (k + 1) = funnelUpdateWidth κ (τ k) (h (k + 1))}.Infinite) :
    Filter.Tendsto τ Filter.atTop (nhds 0) := by
  let θ : ℝ := 1 - (1 - β) * (1 - κ)
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := funnel_contraction_factor_mem_Ioo hβ₀ hβ₁ hκ₀ hκ₁
  have hθ₀ : 0 < θ := hθ_mem.1
  have hθ₁ : θ < 1 := hθ_mem.2
  have hτ_antitone : Antitone τ := antitone_nat_of_succ_le hτ_mono
  have h_sub : ∀ m : ℕ, ∃ K : ℕ, τ K ≤ θ ^ m * τ 0 := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨k, hk_mem, hk_gt⟩ := hInf.exists_gt K
      refine ⟨k + 1, ?_⟩
      have hk_step : τ (k + 1) ≤ θ * τ k := by
        rw [hk_mem.2]
        exact funnelUpdateWidth_le_contraction hκ₁.le hk_mem.1
      have hτk_le : τ k ≤ τ K := hτ_antitone hk_gt.le
      calc τ (k + 1) ≤ θ * τ k := hk_step
        _ ≤ θ * τ K := mul_le_mul_of_nonneg_left hτk_le hθ₀.le
        _ ≤ θ * (θ ^ m * τ 0) := mul_le_mul_of_nonneg_left hK hθ₀.le
        _ = θ ^ (m + 1) * τ 0 := by ring
  have h_pow : Filter.Tendsto (fun m : ℕ ↦ θ ^ m * τ 0) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀.le hθ₁).mul_const (τ 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp h_pow) ε hε
  have hθm : θ ^ m * τ 0 < ε := by
    have hdist : dist (θ ^ m * τ 0) 0 < ε := hm m le_rfl
    have hnonneg : 0 ≤ θ ^ m * τ 0 := mul_nonneg (pow_nonneg hθ₀.le m) (hτ_nonneg 0)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
  obtain ⟨K, hK⟩ := h_sub m
  refine ⟨K, fun n hn ↦ ?_⟩
  have hle : τ n ≤ τ K := hτ_antitone hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hτ_nonneg n)]
  linarith

/-- Telescoping bound along consecutive $f$-type steps from `kBar` to `kBar + N`
(correcting the upper endpoint to `kBar + N + 1`). -/
theorem telescoping_sq_sum_le_sub {c : ℝ} {f h : ℕ → ℝ} {kBar : ℕ}
    (hk : ∀ k ≥ kBar, c * (h k) ^ 2 ≤ f k - f (k + 1)) (N : ℕ) :
    c * (∑ k ∈ Finset.Icc kBar (kBar + N), (h k) ^ 2) ≤ f kBar - f (kBar + N + 1) := by
  induction N with
  | zero =>
    simpa using hk kBar le_rfl
  | succ N ih =>
    have hle : kBar ≤ kBar + N + 1 := by omega
    rw [show kBar + (N + 1) = kBar + N + 1 by omega, Finset.sum_Icc_succ_top hle, mul_add]
    have hstep := hk (kBar + N + 1) (by omega)
    linarith

/-- If `0 < c`, `f` is bounded below, and `c * (h k)^2 ≤ f k - f (k + 1)` eventually, then
`fun k ↦ (h k)^2` is summable. -/
theorem summable_sq_of_eventually_f_steps {c : ℝ} {f h : ℕ → ℝ} (hc : 0 < c)
    (hf_bdd : BddBelow (Set.range f))
    (hf_step : ∃ kBar : ℕ, ∀ k ≥ kBar, c * (h k) ^ 2 ≤ f k - f (k + 1)) :
    Summable (fun k : ℕ ↦ (h k) ^ 2) := by
  obtain ⟨kBar, hkBar⟩ := hf_step
  obtain ⟨B, hB⟩ := hf_bdd
  have h_shift : Summable (fun j : ℕ ↦ (h (j + kBar)) ^ 2) := by
    refine summable_of_sum_range_le (c := (f kBar - B) / c) (fun j ↦ sq_nonneg _) fun n ↦ ?_
    cases n with
    | zero =>
      simp only [Finset.sum_range_zero]
      have h0 : 0 ≤ f kBar - f (kBar + 1) :=
        le_trans (mul_nonneg hc.le (sq_nonneg _)) (hkBar kBar le_rfl)
      have hB1 : B ≤ f (kBar + 1) := hB ⟨kBar + 1, rfl⟩
      exact div_nonneg (by linarith) hc.le
    | succ n =>
      have hsum_eq : ∑ j ∈ Finset.range (n + 1), (h (j + kBar)) ^ 2 =
          ∑ k ∈ Finset.Icc kBar (kBar + n), (h k) ^ 2 := by
        refine Finset.sum_bij (fun j _ ↦ j + kBar) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_range] at hj
          simp only [Finset.mem_Icc]
          omega
        · intro j₁ _ j₂ _ heq
          omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          refine ⟨k - kBar, ?_, ?_⟩
          · simp only [Finset.mem_range]; omega
          · omega
        · intro _ _; rfl
      rw [hsum_eq, le_div_iff₀' hc]
      have htel := telescoping_sq_sum_le_sub hkBar n
      have hBn : B ≤ f (kBar + n + 1) := hB ⟨kBar + n + 1, rfl⟩
      linarith
  exact (summable_nat_add_iff kBar).mp h_shift

/-- Under the eventual $f$-step descent assumption, `(h k)^2 → 0`. -/
theorem tendsto_sq_zero_of_eventually_f_steps {c : ℝ} {f h : ℕ → ℝ} (hc : 0 < c)
    (hf_bdd : BddBelow (Set.range f))
    (hf_step : ∃ kBar : ℕ, ∀ k ≥ kBar, c * (h k) ^ 2 ≤ f k - f (k + 1)) :
    Filter.Tendsto (fun k : ℕ ↦ (h k) ^ 2) Filter.atTop (nhds 0) :=
  (summable_sq_of_eventually_f_steps hc hf_bdd hf_step).tendsto_atTop_zero

/-- Unconditional convergence `h k → 0` under eventual $f$-step descent (without requiring
`0 ≤ h k`). -/
theorem tendsto_zero_of_eventually_f_steps {c : ℝ} {f h : ℕ → ℝ} (hc : 0 < c)
    (hf_bdd : BddBelow (Set.range f))
    (hf_step : ∃ kBar : ℕ, ∀ k ≥ kBar, c * (h k) ^ 2 ≤ f k - f (k + 1)) :
    Filter.Tendsto h Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun k : ℕ ↦ (h k) ^ 2) Filter.atTop (nhds 0) :=
    tendsto_sq_zero_of_eventually_f_steps hc hf_bdd hf_step
  have habs : Filter.Tendsto (fun k : ℕ ↦ |h k|) Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt ((h k) ^ 2)) Filter.atTop
        (nhds (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Real.sqrt_sq_eq_abs] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

/-- Global convergence to feasibility for a funnel sequence: if `0 < β < 1`, `0 < κ < 1`,
`0 < σ`, `0 < δ`, `0 ≤ h k ≤ τ k`, `f` is bounded below, and every step is either an $h$-type
funnel update or an $f$-type Armijo step, then `τ` is monotonically non-increasing and
`h k → 0`. -/
theorem tendsto_violation_zero_of_funnel_sequence {β κ σ δ : ℝ} {τ h f : ℕ → ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hσ : 0 < σ) (hδ : 0 < δ)
    (h_nonneg : ∀ k, 0 ≤ h k) (h_funnel : ∀ k, h k ≤ τ k) (hf_bdd : BddBelow (Set.range f))
    (h_step_or_f_step : ∀ k,
      (h (k + 1) ≤ β * τ k ∧ τ (k + 1) = funnelUpdateWidth κ (τ k) (h (k + 1))) ∨
      (τ (k + 1) = τ k ∧ σ * δ * (h k) ^ 2 ≤ f k - f (k + 1))) :
    (∀ k, τ (k + 1) ≤ τ k) ∧ Filter.Tendsto h Filter.atTop (nhds 0) := by
  have hτ_nonneg : ∀ k, 0 ≤ τ k := fun k ↦ (h_nonneg k).trans (h_funnel k)
  have hτ_mono : ∀ k, τ (k + 1) ≤ τ k := fun k ↦ by
    rcases h_step_or_f_step k with ⟨hh, hτ⟩ | ⟨hτ, _⟩
    · have hle : h (k + 1) ≤ τ k := hh.trans (mul_le_of_le_one_left (hτ_nonneg k) hβ₁.le)
      rw [hτ]
      exact funnelUpdateWidth_le_self hκ₁.le hle
    · rw [hτ]
  refine ⟨hτ_mono, ?_⟩
  let S : Set ℕ :=
    {k : ℕ | h (k + 1) ≤ β * τ k ∧ τ (k + 1) = funnelUpdateWidth κ (τ k) (h (k + 1))}
  by_cases hS : S.Infinite
  · have hτ_lim : Filter.Tendsto τ Filter.atTop (nhds 0) :=
      tendsto_funnel_width_zero_of_inf_h_steps hβ₀ hβ₁ hκ₀ hκ₁ hτ_nonneg hτ_mono hS
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hτ_lim h_nonneg h_funnel
  · have hS_fin : S.Finite := Set.not_infinite.mp hS
    obtain ⟨N, hN⟩ := hS_fin.bddAbove
    refine tendsto_zero_of_eventually_f_steps (mul_pos hσ hδ) hf_bdd ⟨N + 1, fun k hk ↦ ?_⟩
    have hk_not : k ∉ S := fun hkS ↦ by have := hN hkS; omega
    rcases h_step_or_f_step k with hh | ⟨_, hf⟩
    · exact absurd hh hk_not
    · exact hf

/-- Line-search variant of convergence to feasibility with minimum step size `0 < αMin` in the
$f$-type Armijo branch. -/
theorem tendsto_violation_zero_of_ls_funnel_sequence {β κ σ δ αMin : ℝ} {τ h f : ℕ → ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hσ : 0 < σ) (hδ : 0 < δ)
    (hαMin : 0 < αMin) (h_nonneg : ∀ k, 0 ≤ h k) (h_funnel : ∀ k, h k ≤ τ k)
    (hf_bdd : BddBelow (Set.range f))
    (h_step_or_f_step : ∀ k,
      (h (k + 1) ≤ β * τ k ∧ τ (k + 1) = funnelUpdateWidth κ (τ k) (h (k + 1))) ∨
      (τ (k + 1) = τ k ∧ αMin * σ * δ * (h k) ^ 2 ≤ f k - f (k + 1))) :
    Filter.Tendsto h Filter.atTop (nhds 0) := by
  have h_step' : ∀ k,
      (h (k + 1) ≤ β * τ k ∧ τ (k + 1) = funnelUpdateWidth κ (τ k) (h (k + 1))) ∨
      (τ (k + 1) = τ k ∧ (αMin * σ) * δ * (h k) ^ 2 ≤ f k - f (k + 1)) := fun k ↦ by
    simpa [mul_assoc] using h_step_or_f_step k
  exact (tendsto_violation_zero_of_funnel_sequence hβ₀ hβ₁ hκ₀ hκ₁ (mul_pos hαMin hσ) hδ
    h_nonneg h_funnel hf_bdd h_step').2

section AlgorithmicBridge

variable {n m : ℕ}

/-- Every iterate generated by accepted optimality-phase steps starting from
`τ 0 = funnelInitWidth τBar κBar (funnelViolation c (x 0))` (`1 ≤ κBar`, `0 ≤ κ`) satisfies the
funnel invariant `funnelViolation c (x k) ≤ τ k`. -/
theorem funnelInvariant_of_optimality_accepted_seq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ → ℝ}
    {β δ σ κ τBar κBar : ℝ}
    (hκ₀ : 0 ≤ κ) (hκBar : 1 ≤ κBar)
    (hτ0 : τ 0 = funnelInitWidth τBar κBar (funnelViolation c (x 0)))
    (h_acc : ∀ k, funnelOptimalityAccepted β δ σ (τ k) (funnelViolation c (x k))
      (funnelViolation c (x (k + 1))) (funnelPredObjRed f (W k) (x k) (d k))
      (funnelActualObjRed f (x k) (d k)))
    (h_f_width : ∀ k, funnelSwitching δ (funnelPredObjRed f (W k) (x k) (d k))
      (funnelViolation c (x k)) → τ (k + 1) = τ k)
    (h_h_width : ∀ k, ¬ funnelSwitching δ (funnelPredObjRed f (W k) (x k) (d k))
      (funnelViolation c (x k)) →
      τ (k + 1) = funnelUpdateWidth κ (τ k) (funnelViolation c (x (k + 1)))) :
    ∀ k, funnelViolation c (x k) ≤ τ k := by
  intro k
  induction k with
  | zero =>
    rw [hτ0]
    exact le_funnelInitWidth τBar (funnelViolation_nonneg c (x 0)) hκBar
  | succ k _ =>
    have hFun : funnelViolation c (x (k + 1)) ≤ τ k := (h_acc k).1
    by_cases hsw : funnelSwitching δ (funnelPredObjRed f (W k) (x k) (d k))
        (funnelViolation c (x k))
    · rw [h_f_width k hsw]
      exact hFun
    · rw [h_h_width k hsw]
      exact hTrial_le_funnelUpdateWidth hκ₀ hFun

/-- If `0 < τBar` and `0 < κ ≤ 1`, then the funnel widths stay strictly positive along any
sequence updated by `f`-steps and `h`-steps. -/
theorem pos_funnelWidth_of_optimality_accepted_seq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ → ℝ}
    {δ κ τBar κBar : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (hτBar : 0 < τBar)
    (hτ0 : τ 0 = funnelInitWidth τBar κBar (funnelViolation c (x 0)))
    (h_f_width : ∀ k, funnelSwitching δ (funnelPredObjRed f (W k) (x k) (d k))
      (funnelViolation c (x k)) → τ (k + 1) = τ k)
    (h_h_width : ∀ k, ¬ funnelSwitching δ (funnelPredObjRed f (W k) (x k) (d k))
      (funnelViolation c (x k)) →
      τ (k + 1) = funnelUpdateWidth κ (τ k) (funnelViolation c (x (k + 1)))) :
    ∀ k, 0 < τ k := by
  intro k
  induction k with
  | zero =>
    rw [hτ0]
    exact funnelInitWidth_pos hτBar κBar _
  | succ k ih =>
    by_cases hsw : funnelSwitching δ (funnelPredObjRed f (W k) (x k) (d k))
        (funnelViolation c (x k))
    · rw [h_f_width k hsw]; exact ih
    · rw [h_h_width k hsw]
      exact funnelUpdateWidth_pos hκ₀ hκ₁ (funnelViolation_nonneg c (x (k + 1))) ih

/-- Algorithmic bridge: any infinite sequence of accepted optimality-phase steps with
`x (k + 1) = x k + d k`, initialized via `Optimization.funnelInitWidth` (`1 ≤ κBar`), updated via
`Optimization.funnelUpdateWidth` on $h$-steps and unchanged on $f$-steps, and with
`fun k ↦ f (x k)` bounded below, converges to feasibility `funnelViolation c (x k) → 0`. -/
theorem tendsto_violation_zero_of_optimality_accepted_seq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ → ℝ}
    {β δ σ κ τBar κBar : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hσ : 0 < σ) (hδ : 0 < δ)
    (hκBar : 1 ≤ κBar)
    (hτ0 : τ 0 = funnelInitWidth τBar κBar (funnelViolation c (x 0)))
    (hx_step : ∀ k, x (k + 1) = x k + d k)
    (h_acc : ∀ k, funnelOptimalityAccepted β δ σ (τ k) (funnelViolation c (x k))
      (funnelViolation c (x (k + 1))) (funnelPredObjRed f (W k) (x k) (d k))
      (funnelActualObjRed f (x k) (d k)))
    (h_f_width : ∀ k, funnelSwitching δ (funnelPredObjRed f (W k) (x k) (d k))
      (funnelViolation c (x k)) → τ (k + 1) = τ k)
    (h_h_width : ∀ k, ¬ funnelSwitching δ (funnelPredObjRed f (W k) (x k) (d k))
      (funnelViolation c (x k)) →
      τ (k + 1) = funnelUpdateWidth κ (τ k) (funnelViolation c (x (k + 1))))
    (hf_bdd : BddBelow (Set.range fun k ↦ f (x k))) :
    Filter.Tendsto (fun k ↦ funnelViolation c (x k)) Filter.atTop (nhds 0) := by
  have h_funnel := funnelInvariant_of_optimality_accepted_seq hκ₀.le hκBar hτ0 h_acc
    h_f_width h_h_width
  refine (tendsto_violation_zero_of_funnel_sequence hβ₀ hβ₁ hκ₀ hκ₁ hσ hδ
    (fun k ↦ funnelViolation_nonneg c (x k)) h_funnel hf_bdd fun k ↦ ?_).2
  rcases (h_acc k).2 with ⟨hsw, harm⟩ | ⟨hnotsw, hdec⟩
  · refine Or.inr ⟨h_f_width k hsw, ?_⟩
    have hact : funnelActualObjRed f (x k) (d k) = f (x k) - f (x (k + 1)) := by
      rw [funnelActualObjRed_apply, hx_step k]
    rw [← hact]
    calc σ * δ * (funnelViolation c (x k)) ^ 2
        = σ * (δ * (funnelViolation c (x k)) ^ 2) := by ring
      _ ≤ σ * funnelPredObjRed f (W k) (x k) (d k) := mul_le_mul_of_nonneg_left hsw hσ.le
      _ ≤ funnelActualObjRed f (x k) (d k) := harm
  · have hns : ¬ funnelSwitching δ (funnelPredObjRed f (W k) (x k) (d k))
        (funnelViolation c (x k)) := not_le_of_gt hnotsw
    exact Or.inl ⟨hdec, h_h_width k hns⟩

end AlgorithmicBridge

end ConvergenceToFeasibility

/-! ### 5. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private lemma hasFDerivAt_proj_fin2 (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y k)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).hasFDerivAt

private lemma inner_gradient_eq_of_hasFDerivAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : StrongDual ℝ (EuclideanSpace ℝ (Fin n))} {x d : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f L x) :
    ⟪∇ f x, d⟫_ℝ = L d := by
  rw [← InnerProductSpace.toDual_apply_apply,
    ← hf.differentiableAt.hasGradientAt.hasFDerivAt.fderiv, hf.fderiv]

private lemma hasFDerivAt_sq_sum_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x := by
    simpa [mul_comm] using (hasFDerivAt_proj_fin2 0 x).pow 2
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
    simpa [mul_comm] using (hasFDerivAt_proj_fin2 1 x).pow 2
  exact h0.add h1

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` of an accepted $f$-type step where switching
holds, Armijo decrease holds, and `Optimization.funnelNextWidth` leaves `τ` unchanged. -/
theorem exists_funnel_f_step_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (x d : EuclideanSpace ℝ (Fin 2))
      (β δ κ σ τ : ℝ),
      0 < β ∧ β < 1 ∧ 0 < κ ∧ κ < 1 ∧ 0 < δ ∧ 0 < σ ∧
      0 < funnelViolation c x ∧
      funnelSwitching δ (funnelPredObjRed f W x d) (funnelViolation c x) ∧
      funnelOptimalityAccepted β δ σ τ (funnelViolation c x) (funnelViolation c (x + d))
        (funnelPredObjRed f W x d) (funnelActualObjRed f x d) ∧
      funnelNextWidth .optimality False β δ κ ‖d‖ τ 0 (funnelViolation c x)
        (funnelViolation c (x + d)) (funnelPredObjRed f W x d) = τ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2 + y 1 ^ 2
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0 - 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0)
  let d : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 0)
  have hV_x : funnelViolation c x = 1 := by simp [funnelViolation_apply, c, x]; norm_num
  have hV_xd : funnelViolation c (x + d) = 0 := by
    simp [funnelViolation_apply, c, x, d]; norm_num
  have hgrad : ⟪∇ f x, d⟫_ℝ = -4 := by
    rw [inner_gradient_eq_of_hasFDerivAt (hasFDerivAt_sq_sum_fin2 x)]
    simp [x, d]; norm_num
  have hquad : d.ofLp ⬝ᵥ (W *ᵥ d.ofLp) = 1 := by
    simp [W, d, dotProduct]
  have hpred : funnelPredObjRed f W x d = 7 / 2 := by
    rw [funnelPredObjRed_eq, hquad, hgrad]; norm_num
  have hact : funnelActualObjRed f x d = 3 := by
    simp [funnelActualObjRed_apply, f, x, d]; norm_num
  refine ⟨f, c, W, x, d, 1 / 2, 1 / 2, 1 / 2, 1 / 4, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, ?_, ?_, ?_⟩
  · rw [funnelSwitching_iff, hV_x, hpred]; norm_num
  · refine funnelOptimalityAccepted_f_step (by linarith) ?_ ?_
    · rw [funnelSwitching_iff, hV_x, hpred]; norm_num
    · rw [hpred, hact]; norm_num
  · exact funnelNextWidth_of_f_step False (by rw [funnelSwitching_iff, hV_x, hpred]; norm_num)

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` of an accepted $h$-type step where switching
fails and `Optimization.funnelNextWidth` strictly shrinks `τ`. -/
theorem exists_funnel_h_step_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (x d : EuclideanSpace ℝ (Fin 2))
      (β δ κ σ τ : ℝ),
      0 < β ∧ β < 1 ∧ 0 < κ ∧ κ < 1 ∧ 0 < δ ∧ 0 < σ ∧
      0 < funnelViolation c x ∧
      ¬ funnelSwitching δ (funnelPredObjRed f W x d) (funnelViolation c x) ∧
      funnelOptimalityAccepted β δ σ τ (funnelViolation c x) (funnelViolation c (x + d))
        (funnelPredObjRed f W x d) (funnelActualObjRed f x d) ∧
      funnelNextWidth .optimality False β δ κ ‖d‖ τ 0 (funnelViolation c x)
        (funnelViolation c (x + d)) (funnelPredObjRed f W x d) < τ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2 + y 1 ^ 2
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0 - 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let d : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  have hV_x : funnelViolation c x = 1 := by simp [funnelViolation_apply, c, x]
  have hV_xd : funnelViolation c (x + d) = 0 := by simp [funnelViolation_apply, c, x, d]
  have hd_norm : ‖d‖ ≠ 0 := by
    intro hd0
    have h0 : d 0 = 0 := by
      have := norm_eq_zero.mp hd0
      simp [this]
    simp [d] at h0
  have hgrad : ⟪∇ f x, d⟫_ℝ = 0 := by
    rw [inner_gradient_eq_of_hasFDerivAt (hasFDerivAt_sq_sum_fin2 x)]
    simp [x]
  have hquad : d.ofLp ⬝ᵥ (W *ᵥ d.ofLp) = 1 := by
    simp [W, d, dotProduct]
  have hpred : funnelPredObjRed f W x d = -(1 / 2 : ℝ) := by
    rw [funnelPredObjRed_eq, hquad, hgrad]; norm_num
  have hnosw : ¬ funnelSwitching (1 / 2) (funnelPredObjRed f W x d) (funnelViolation c x) := by
    rw [funnelSwitching_iff, hV_x, hpred]; norm_num
  refine ⟨f, c, W, x, d, 1 / 2, 1 / 2, 1 / 2, 1 / 4, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, hnosw, ?_, ?_⟩
  · exact funnelOptimalityAccepted_h_step (by linarith) hnosw (by rw [hV_xd]; norm_num)
  · rw [funnelNextWidth_of_h_step False hd_norm (by linarith) hnosw (by rw [hV_xd]; norm_num),
      funnelUpdateWidth_apply, hV_xd]
    norm_num

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` of a rejected trial step lying inside the
funnel (`hTrial ≤ τ`) that fails both switching and sufficient violation decrease. -/
theorem exists_funnel_rejected_step_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (x d : EuclideanSpace ℝ (Fin 2))
      (β δ σ τ : ℝ),
      0 < β ∧ β < 1 ∧ 0 < δ ∧ 0 < σ ∧
      funnelViolation c (x + d) ≤ τ ∧
      ¬ funnelOptimalityAccepted β δ σ τ (funnelViolation c x) (funnelViolation c (x + d))
        (funnelPredObjRed f W x d) (funnelActualObjRed f x d) ∧
      ¬ funnelStepAccepted .optimality False β δ σ ‖d‖ τ 0 (funnelViolation c x)
        (funnelViolation c (x + d)) (funnelPredObjRed f W x d) (funnelActualObjRed f x d) 0 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2 + y 1 ^ 2
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0 - 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0)
  let d : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  have hd_norm : ‖d‖ ≠ 0 := by
    intro hd0
    have h0 : d 0 = 0 := by
      have := norm_eq_zero.mp hd0
      simp [this]
    simp [d] at h0
  have hV_x : funnelViolation c x = 1 := by simp [funnelViolation_apply, c, x]; norm_num
  have hV_xd : funnelViolation c (x + d) = 2 := by
    simp [funnelViolation_apply, c, x, d]
  have hgrad : ⟪∇ f x, d⟫_ℝ = 4 := by
    rw [inner_gradient_eq_of_hasFDerivAt (hasFDerivAt_sq_sum_fin2 x)]
    simp [x, d]; norm_num
  have hquad : d.ofLp ⬝ᵥ (W *ᵥ d.ofLp) = 1 := by
    simp [W, d, dotProduct]
  have hpred : funnelPredObjRed f W x d = -(9 / 2 : ℝ) := by
    rw [funnelPredObjRed_eq, hquad, hgrad]; norm_num
  have hrej : ¬ funnelOptimalityAccepted (1 / 2) (1 / 2) (1 / 4) 2 (funnelViolation c x)
      (funnelViolation c (x + d)) (funnelPredObjRed f W x d) (funnelActualObjRed f x d) := by
    rw [funnelOptimalityAccepted_iff, hV_x, hV_xd, hpred]
    norm_num
  refine ⟨f, c, W, x, d, 1 / 2, 1 / 2, 1 / 4, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by linarith, hrej, ?_⟩
  rwa [funnelStepAccepted_optimality_iff False (1 / 2) (1 / 2) (1 / 4) hd_norm]

/-- Concrete nontrivial convergent sequence witness on `EuclideanSpace ℝ (Fin 2)` satisfying all
hypotheses of `Optimization.tendsto_violation_zero_of_optimality_accepted_seq` with
`funnelViolation c (x 0) > 0`. -/
theorem exists_funnel_convergence_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x d : ℕ → EuclideanSpace ℝ (Fin 2)) (W : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (τ : ℕ → ℝ)
      (β δ σ κ τBar κBar : ℝ),
      0 < β ∧ β < 1 ∧ 0 < κ ∧ κ < 1 ∧ 0 < σ ∧ 0 < δ ∧ 0 < τBar ∧ 1 < κBar ∧
      0 < funnelViolation c (x 0) ∧
      τ 0 = funnelInitWidth τBar κBar (funnelViolation c (x 0)) ∧
      (∀ k, x (k + 1) = x k + d k) ∧
      (∀ k, funnelOptimalityAccepted β δ σ (τ k) (funnelViolation c (x k))
        (funnelViolation c (x (k + 1))) (funnelPredObjRed f (W k) (x k) (d k))
        (funnelActualObjRed f (x k) (d k))) ∧
      (∀ k, funnelSwitching δ (funnelPredObjRed f (W k) (x k) (d k))
        (funnelViolation c (x k)) → τ (k + 1) = τ k) ∧
      (∀ k, ¬ funnelSwitching δ (funnelPredObjRed f (W k) (x k) (d k))
        (funnelViolation c (x k)) →
        τ (k + 1) = funnelUpdateWidth κ (τ k) (funnelViolation c (x (k + 1)))) ∧
      BddBelow (Set.range fun k ↦ f (x k)) ∧
      Filter.Tendsto (fun k ↦ funnelViolation c (x k)) Filter.atTop (nhds 0) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2 + y 1 ^ 2
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) ^ k else 0)
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -(1 / 2 : ℝ) ^ (k + 1) else 0)
  let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let τ : ℕ → ℝ := fun _ ↦ 2
  have hx_step : ∀ k, x (k + 1) = x k + d k := fun k ↦ by
    ext i
    fin_cases i
    · simp only [x, d, PiLp.add_apply, Fin.zero_eta, ↓reduceIte]; ring
    · simp [x, d]
  have hV : ∀ k, funnelViolation c (x k) = (1 / 2 : ℝ) ^ k := fun k ↦ by
    simp [funnelViolation_apply, c, x]
  have hpred : ∀ k, funnelPredObjRed f (W k) (x k) (d k) =
      (7 / 8 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := fun k ↦ by
    have hgrad : ⟪∇ f (x k), d k⟫_ℝ = -((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [inner_gradient_eq_of_hasFDerivAt (hasFDerivAt_sq_sum_fin2 (x k))]
      simp only [add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, x, d,
        Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, smul_eq_mul]
      ring
    have hquad : (d k).ofLp ⬝ᵥ (W k *ᵥ (d k).ofLp) = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      simp only [W, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, d, Fin.isValue, ↓reduceIte,
        one_ne_zero, mul_zero, add_zero]
      ring
    rw [funnelPredObjRed_eq, hquad, hgrad]; ring
  have hact : ∀ k, funnelActualObjRed f (x k) (d k) =
      (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := fun k ↦ by
    rw [funnelActualObjRed_apply, ← hx_step k]
    simp only [f, x, ↓reduceIte, Fin.isValue, one_ne_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    ring
  have hsw : ∀ k, funnelSwitching (1 / 2) (funnelPredObjRed f (W k) (x k) (d k))
      (funnelViolation c (x k)) := fun k ↦ by
    rw [funnelSwitching_iff, hV k, hpred k]
    have hsq : 0 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := sq_nonneg _
    nlinarith
  have h_acc : ∀ k, funnelOptimalityAccepted (1 / 2) (1 / 2) (1 / 2) (τ k)
      (funnelViolation c (x k)) (funnelViolation c (x (k + 1)))
      (funnelPredObjRed f (W k) (x k) (d k)) (funnelActualObjRed f (x k) (d k)) := fun k ↦ by
    refine funnelOptimalityAccepted_f_step ?_ (hsw k) ?_
    · rw [hV (k + 1)]
      have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [show τ k = 2 from rfl]
    · rw [hpred k, hact k]
      have hsq : 0 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := sq_nonneg _
      nlinarith
  have hf_bdd : BddBelow (Set.range fun k ↦ f (x k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact add_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  have hτ0 : τ 0 = funnelInitWidth 2 2 (funnelViolation c (x 0)) := by
    rw [funnelInitWidth_apply, hV 0]; norm_num
  have h_f_width : ∀ k, funnelSwitching (1 / 2) (funnelPredObjRed f (W k) (x k) (d k))
      (funnelViolation c (x k)) → τ (k + 1) = τ k := fun _ _ ↦ rfl
  have h_h_width : ∀ k, ¬ funnelSwitching (1 / 2) (funnelPredObjRed f (W k) (x k) (d k))
      (funnelViolation c (x k)) →
      τ (k + 1) = funnelUpdateWidth (1 / 2) (τ k) (funnelViolation c (x (k + 1))) :=
    fun k hns ↦ absurd (hsw k) hns
  have h_lim : Filter.Tendsto (fun k ↦ funnelViolation c (x k)) Filter.atTop (nhds 0) :=
    tendsto_violation_zero_of_optimality_accepted_seq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hτ0 hx_step h_acc h_f_width h_h_width hf_bdd
  refine ⟨f, c, x, d, W, τ, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 2, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by rw [hV 0]; norm_num, hτ0, hx_step, h_acc, h_f_width, h_h_width,
    hf_bdd, h_lim⟩

end Witnesses

end Papers.arxiv_2409_09208
