module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin, Asmaa
   Abdo, Mohammad Alcheikh, "Optimal Convergence Rate for Mirror Descent Methods with special
   Time-Varying Step Sizes Rules", arXiv:2401.04754, https://arxiv.org/abs/2401.04754. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04754.Fundamentals
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Convex.Strong

/-!
# Mirror Descent Methods for Problems with Functional Constraints: Core Theory

This module formalizes the core functionally constrained mirror-descent framework, main convergence
inequalities, productive-step threshold analysis, online stopping criterion, and shared
one-dimensional compact-interval quadratic Bregman and subgradient helpers in Lean with standard
axioms for `arXiv:2401.04754` ("Optimal Convergence Rate for Mirror Descent Methods with special
Time-Varying Step Sizes Rules"), covering max-type constraint aggregation, productive vs.
non-productive mirror-descent iterations, general `-1 ≤ m` and unconditional `m = -1` convergence
bounds, canonical-step-size horizon thresholds guaranteeing productive-step nonemptiness, and
online stopping guarantees.

## Main declarations

- Functional constraint aggregation and `ε`-solutions:
  `maxConstraint`, `maxConstraint_def`, `maxConstraint_apply`, `le_maxConstraint`,
  `maxConstraint_le_iff`, `feasibleSet`, `feasibleSet_def`, `mem_feasibleSet_iff`,
  `feasibleSet_eq_maxConstraint_le_zero`, `IsEpsSolution`, `isEpsSolution_def`,
  `isEpsSolution_iff`, `maxConstraint_lipschitz`, `maxConstraint_convexOn`.
- Productive / non-productive steps and functionally constrained mirror-descent runs:
  `productiveSteps`, `productiveSteps_def`, `mem_productiveSteps_iff`,
  `nonproductiveSteps`, `nonproductiveSteps_def`, `mem_nonproductiveSteps_iff`,
  `productiveSteps_disj_nonproductiveSteps`, `productiveSteps_union_nonproductiveSteps`,
  `sum_productiveSteps_add_nonproductiveSteps`, `productiveSteps_card_add_nonproductiveSteps_card`,
  `combinedStepSize`, `combinedStepSize_def`, `combinedStepSize_apply`,
  `combinedStepSize_of_mem_productiveSteps`, `combinedStepSize_of_mem_nonproductiveSteps`,
  `IsFuncConstrMirrorRun`, `isFuncConstrMirrorRun_def`, `funcConstrMirrorRun`,
  `funcConstrMirrorRun_def`, `funcConstrMirrorRun_zero`, `funcConstrMirrorRun_one`,
  `funcConstrMirrorRun_succ`, `funcConstrMirrorRun_isFuncConstrMirrorRun`, `funcConstrAvg`,
  `funcConstrAvg_def`.
- Main functionally constrained convergence bounds, productive-step nonemptiness, and online
  stopping criterion:
  `theorem_alg3_le`, `theorem_alg3_lt_of_nonempty_J`, `theorem_alg3_m_neg_one_le`,
  `productiveSteps_nonempty_of_threshold`, `exists_N_threshold_productive`,
  `reverse_threshold_at_one`, `stopping_criterion_alg3_eps_solution`,
  `stopping_criterion_alg3_strict_of_nonempty_J`.
- Shared one-dimensional compact-interval quadratic Bregman and subgradient helpers:
  `strongConvexOn_quad_Icc`, `bregmanDivergence_quad_eq`, `norm_innerSL_real`,
  `isMinOn_bregmanProxObj_quad_Icc`, `convexOn_affine_Icc`, `abs_affine_sub_le`,
  `innerSL_mem_subdiffOn_affine`, `convexOn_abs_add_const_Icc`, `abs_abs_add_const_sub_le`.

## Source correspondence

- `mainFullpaper.tex`:
  - `\label{general_problem_1}`, `\label{general_problem}`: `maxConstraint`, `feasibleSet`,
    `feasibleSet_eq_maxConstraint_le_zero`, `IsEpsSolution`, `maxConstraint_lipschitz`,
    `maxConstraint_convexOn`.
  - `\label{alg_new_constraints}`: `productiveSteps`, `nonproductiveSteps`, `combinedStepSize`,
    `IsFuncConstrMirrorRun`, `funcConstrMirrorRun`, `funcConstrAvg`.
  - `\label{theorem_alg3}`:
    `theorem_alg3_le`, `theorem_alg3_lt_of_nonempty_J`, `theorem_alg3_m_neg_one_le`,
    `productiveSteps_nonempty_of_threshold`, `exists_N_threshold_productive`,
    `reverse_threshold_at_one`.
  - `\label{stop_criter_alg3}`: `stopping_criterion_alg3_eps_solution`,
    `stopping_criterion_alg3_strict_of_nonempty_J`.

## Formalization Notes

See `README.md#formalization-notes` for the detailed analysis and counterexamples covering
combined step-size monotonicity (`γ_k^f ≠ γ_k^g` when `m > -1`), strict `<` vs. `≤` when the
non-productive index set `J` is empty (`theorem_alg3_le` vs. `theorem_alg3_lt_of_nonempty_J`),
and productive-step nonemptiness under the horizon threshold `\label{eq_nnnn}`
(`productiveSteps_nonempty_of_threshold`, `exists_N_threshold_productive`, and
`reverse_threshold_at_one`).
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_04754

/-! ### Functional Constraint Aggregation and `ε`-Solutions -/

section ProblemFormulation

section SetOnly

variable {E : Type*}

/-- Pointwise maximum constraint `g(x) = max_{i : Fin p} g_i(x)` for a nonempty finite family of
functional constraints (`[NeZero p]`). -/
def maxConstraint {p : ℕ} [NeZero p] (g : Fin p → E → ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i x)

theorem maxConstraint_def {p : ℕ} [NeZero p] (g : Fin p → E → ℝ) (x : E) :
    maxConstraint g x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i x) := rfl

theorem maxConstraint_apply {p : ℕ} [NeZero p] (g : Fin p → E → ℝ) (x : E) :
    maxConstraint g x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i x) := rfl

/-- Each component constraint `g i x` is bounded above by `maxConstraint g x`. -/
theorem le_maxConstraint {p : ℕ} [NeZero p] (g : Fin p → E → ℝ) (i : Fin p) (x : E) :
    g i x ≤ maxConstraint g x :=
  Finset.le_sup' (fun j ↦ g j x) (Finset.mem_univ i)

/-- Universal upper-bound characterization of `maxConstraint g x`. -/
@[simp, grind =]
theorem maxConstraint_le_iff {p : ℕ} [NeZero p] {g : Fin p → E → ℝ} {x : E} {c : ℝ} :
    maxConstraint g x ≤ c ↔ ∀ i : Fin p, g i x ≤ c := by
  rw [maxConstraint_def, Finset.sup'_le_iff]; simp

/-- The feasible set `{x ∈ Q | ∀ i : Fin p, g i x ≤ 0}` of a problem with `p` functional
inequality constraints on `Q`. -/
def feasibleSet {p : ℕ} (Q : Set E) (g : Fin p → E → ℝ) : Set E :=
  {x ∈ Q | ∀ i : Fin p, g i x ≤ 0}

theorem feasibleSet_def {p : ℕ} (Q : Set E) (g : Fin p → E → ℝ) :
    feasibleSet Q g = {x ∈ Q | ∀ i : Fin p, g i x ≤ 0} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {p : ℕ} {Q : Set E} {g : Fin p → E → ℝ} {x : E} :
    x ∈ feasibleSet Q g ↔ x ∈ Q ∧ ∀ i : Fin p, g i x ≤ 0 := Iff.rfl

/-- **Exact equivalence of multi-constraint feasibility and single max-constraint feasibility**:
for `p ≥ 1` (`[NeZero p]`), `x ∈ feasibleSet Q g ↔ x ∈ Q ∧ maxConstraint g x ≤ 0`. -/
theorem feasibleSet_eq_maxConstraint_le_zero {p : ℕ} [NeZero p] (Q : Set E)
    (g : Fin p → E → ℝ) (x : E) :
    x ∈ feasibleSet Q g ↔ x ∈ Q ∧ maxConstraint g x ≤ 0 := by
  rw [mem_feasibleSet_iff, maxConstraint_le_iff]

/-- Predicate stating that `xHat` is an `ε`-solution relative to `xStar` for minimizing `f` over
`{x ∈ Q | g x ≤ 0}`, i.e., `xHat ∈ Q`, `f xHat - f xStar ≤ ε`, and `g xHat ≤ ε`. -/
def IsEpsSolution (Q : Set E) (f g : E → ℝ) (ε : ℝ) (xStar xHat : E) : Prop :=
  xHat ∈ Q ∧ f xHat - f xStar ≤ ε ∧ g xHat ≤ ε

theorem isEpsSolution_def (Q : Set E) (f g : E → ℝ) (ε : ℝ) (xStar xHat : E) :
    IsEpsSolution Q f g ε xStar xHat ↔ xHat ∈ Q ∧ f xHat - f xStar ≤ ε ∧ g xHat ≤ ε := Iff.rfl

@[simp, grind =]
theorem isEpsSolution_iff {Q : Set E} {f g : E → ℝ} {ε : ℝ} {xStar xHat : E} :
    IsEpsSolution Q f g ε xStar xHat ↔ xHat ∈ Q ∧ f xHat - f xStar ≤ ε ∧ g xHat ≤ ε := Iff.rfl

end SetOnly

section ConvexMax

variable {E : Type*} [SeminormedAddCommGroup E]

/-- If each component `g i` is `Mg i`-Lipschitz on `Q`, then `maxConstraint g` is `M_g`-Lipschitz
on `Q` with constant `M_g = sup_i Mg i`. -/
theorem maxConstraint_lipschitz {p : ℕ} [NeZero p] {Q : Set E} {g : Fin p → E → ℝ}
    {Mg : Fin p → ℝ}
    (hlip : ∀ i : Fin p, ∀ x ∈ Q, ∀ y ∈ Q, |g i x - g i y| ≤ Mg i * ‖x - y‖) :
    ∀ x ∈ Q, ∀ y ∈ Q,
      |maxConstraint g x - maxConstraint g y| ≤
        Finset.univ.sup' Finset.univ_nonempty Mg * ‖x - y‖ := by
  set Msup : ℝ := Finset.univ.sup' Finset.univ_nonempty Mg
  have hone : ∀ u ∈ Q, ∀ v ∈ Q, maxConstraint g u - maxConstraint g v ≤ Msup * ‖u - v‖ := by
    intro u hu v hv
    rw [sub_le_iff_le_add, maxConstraint_le_iff]
    intro i
    have hi_lip : g i u - g i v ≤ Mg i * ‖u - v‖ := (le_abs_self _).trans (hlip i u hu v hv)
    have hMg_le : Mg i * ‖u - v‖ ≤ Msup * ‖u - v‖ :=
      mul_le_mul_of_nonneg_right (Finset.le_sup' Mg (Finset.mem_univ i)) (norm_nonneg _)
    linarith [le_maxConstraint g i v]
  exact fun x hx y hy ↦ abs_sub_le_iff.mpr ⟨hone x hx y hy, norm_sub_rev y x ▸ hone y hy x hx⟩

/-- If every component `g i` (`i : Fin p`) is convex on `Q`, then `maxConstraint g` is convex on
`Q`. -/
theorem maxConstraint_convexOn [NormedSpace ℝ E] {p : ℕ} [NeZero p] {Q : Set E}
    {g : Fin p → E → ℝ} (hg : ∀ i : Fin p, ConvexOn ℝ Q (g i)) :
    ConvexOn ℝ Q (maxConstraint g) := by
  refine ⟨(hg 0).1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [maxConstraint_le_iff]
  intro i
  calc
    g i (a • x + b • y) ≤ a * g i x + b * g i y := by
      simpa [smul_eq_mul] using (hg i).2 hx hy ha hb hab
    _ ≤ a * maxConstraint g x + b * maxConstraint g y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_maxConstraint g i x) ha)
        (mul_le_mul_of_nonneg_left (le_maxConstraint g i y) hb)

end ConvexMax

end ProblemFormulation

/-! ### Productive / Non-Productive Steps and Functionally Constrained Mirror Descent -/

section Algorithm3

section StepPartition

variable {E : Type*}

/-- The set `I ⊆ Icc 1 N` of productive iterations (`g (x k) ≤ ε`). -/
noncomputable def productiveSteps (g : E → ℝ) (ε : ℝ) (x : ℕ → E) (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun k ↦ g (x k) ≤ ε) (Classical.decPred _) (Finset.Icc 1 N)

theorem productiveSteps_def (g : E → ℝ) (ε : ℝ) (x : ℕ → E) (N : ℕ) :
    productiveSteps g ε x N =
      @Finset.filter ℕ (fun k ↦ g (x k) ≤ ε) (Classical.decPred _) (Finset.Icc 1 N) := rfl

@[simp, grind =]
theorem mem_productiveSteps_iff {g : E → ℝ} {ε : ℝ} {x : ℕ → E} {N k : ℕ} :
    k ∈ productiveSteps g ε x N ↔ k ∈ Finset.Icc 1 N ∧ g (x k) ≤ ε := by
  simp [productiveSteps_def]

/-- The set `J ⊆ Icc 1 N` of non-productive iterations (`ε < g (x k)`). -/
noncomputable def nonproductiveSteps (g : E → ℝ) (ε : ℝ) (x : ℕ → E) (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun k ↦ ε < g (x k)) (Classical.decPred _) (Finset.Icc 1 N)

theorem nonproductiveSteps_def (g : E → ℝ) (ε : ℝ) (x : ℕ → E) (N : ℕ) :
    nonproductiveSteps g ε x N =
      @Finset.filter ℕ (fun k ↦ ε < g (x k)) (Classical.decPred _) (Finset.Icc 1 N) := rfl

@[simp, grind =]
theorem mem_nonproductiveSteps_iff {g : E → ℝ} {ε : ℝ} {x : ℕ → E} {N k : ℕ} :
    k ∈ nonproductiveSteps g ε x N ↔ k ∈ Finset.Icc 1 N ∧ ε < g (x k) := by
  simp [nonproductiveSteps_def]

/-- Productive and non-productive step sets are disjoint. -/
theorem productiveSteps_disj_nonproductiveSteps (g : E → ℝ) (ε : ℝ) (x : ℕ → E) (N : ℕ) :
    Disjoint (productiveSteps g ε x N) (nonproductiveSteps g ε x N) := by
  rw [Finset.disjoint_left]
  intro k hkI hkJ
  linarith [(mem_productiveSteps_iff.mp hkI).2, (mem_nonproductiveSteps_iff.mp hkJ).2]

/-- Productive and non-productive step sets partition `Finset.Icc 1 N`. -/
theorem productiveSteps_union_nonproductiveSteps (g : E → ℝ) (ε : ℝ) (x : ℕ → E) (N : ℕ) :
    productiveSteps g ε x N ∪ nonproductiveSteps g ε x N = Finset.Icc 1 N := by
  ext k
  simp only [Finset.mem_union, mem_productiveSteps_iff, mem_nonproductiveSteps_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hk ↦
    (le_or_gt (g (x k)) ε).imp (fun h ↦ ⟨hk, h⟩) (fun h ↦ ⟨hk, h⟩)⟩

/-- Partition identity for sums over `Finset.Icc 1 N` into productive and non-productive steps. -/
theorem sum_productiveSteps_add_nonproductiveSteps {M : Type*} [AddCommMonoid M]
    (g : E → ℝ) (ε : ℝ) (x : ℕ → E) (N : ℕ) (φ : ℕ → M) :
    (∑ k ∈ productiveSteps g ε x N, φ k) + (∑ k ∈ nonproductiveSteps g ε x N, φ k) =
      ∑ k ∈ Finset.Icc 1 N, φ k := by
  rw [← Finset.sum_union (productiveSteps_disj_nonproductiveSteps g ε x N),
    productiveSteps_union_nonproductiveSteps]

/-- Cardinality identity `|I| + |J| = N`. -/
theorem productiveSteps_card_add_nonproductiveSteps_card (g : E → ℝ) (ε : ℝ) (x : ℕ → E)
    (N : ℕ) :
    (productiveSteps g ε x N).card + (nonproductiveSteps g ε x N).card = N := by
  rw [← Finset.card_union_of_disjoint (productiveSteps_disj_nonproductiveSteps g ε x N),
    productiveSteps_union_nonproductiveSteps, Nat.card_Icc, Nat.add_sub_cancel]

/-- Combined step-size sequence `γ_k = if g (x k) ≤ ε then γf k else γg k`. -/
noncomputable def combinedStepSize (g : E → ℝ) (ε : ℝ) (x : ℕ → E) (γf γg : ℕ → ℝ) (k : ℕ) :
    ℝ :=
  @ite ℝ (g (x k) ≤ ε) (Classical.propDecidable _) (γf k) (γg k)

theorem combinedStepSize_def (g : E → ℝ) (ε : ℝ) (x : ℕ → E) (γf γg : ℕ → ℝ) (k : ℕ) :
    combinedStepSize g ε x γf γg k =
      @ite ℝ (g (x k) ≤ ε) (Classical.propDecidable _) (γf k) (γg k) := rfl

@[simp, grind =]
theorem combinedStepSize_apply (g : E → ℝ) (ε : ℝ) (x : ℕ → E) (γf γg : ℕ → ℝ) (k : ℕ)
    [Decidable (g (x k) ≤ ε)] :
    combinedStepSize g ε x γf γg k = if g (x k) ≤ ε then γf k else γg k := by
  rw [combinedStepSize_def]; congr

theorem combinedStepSize_of_mem_productiveSteps {g : E → ℝ} {ε : ℝ} {x : ℕ → E}
    {N k : ℕ} (γf γg : ℕ → ℝ) (hk : k ∈ productiveSteps g ε x N) :
    combinedStepSize g ε x γf γg k = γf k := by
  rw [combinedStepSize_def, ite_eq_left (mem_productiveSteps_iff.mp hk).2]

theorem combinedStepSize_of_mem_nonproductiveSteps {g : E → ℝ} {ε : ℝ} {x : ℕ → E}
    {N k : ℕ} (γf γg : ℕ → ℝ) (hk : k ∈ nonproductiveSteps g ε x N) :
    combinedStepSize g ε x γf γg k = γg k := by
  rw [combinedStepSize_def, ite_eq_right (not_le.mpr (mem_nonproductiveSteps_iff.mp hk).2)]

end StepPartition

section MirrorRun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate characterizing an `N`-step trajectory `x : ℕ → E` of the functionally constrained
mirror-descent method on `Q` with Bregman potential `ψ`, objective `f`, constraint `g`, tolerance
`ε`, step-size sequences `γf, γg : ℕ → ℝ`, and subgradient sequences `df, dg : ℕ → StrongDual ℝ E`.
-/
def IsFuncConstrMirrorRun (Q : Set E) (ψ f g : E → ℝ) (ε : ℝ) (γf γg : ℕ → ℝ)
    (df dg : ℕ → StrongDual ℝ E) (x : ℕ → E) (N : ℕ) : Prop :=
  (∀ k ∈ Finset.Icc 1 (N + 1), x k ∈ Q) ∧
    ∀ k ∈ Finset.Icc 1 N,
      df k ∈ subdiffOn f Q (x k) ∧
      dg k ∈ subdiffOn g Q (x k) ∧
      IsMinOn (Optimization.bregmanProxObj ψ
        (@ite (StrongDual ℝ E) (g (x k) ≤ ε) (Classical.propDecidable _) (df k) (dg k))
        (combinedStepSize g ε x γf γg k)⁻¹ (x k)) Q (x (k + 1))

theorem isFuncConstrMirrorRun_def (Q : Set E) (ψ f g : E → ℝ) (ε : ℝ) (γf γg : ℕ → ℝ)
    (df dg : ℕ → StrongDual ℝ E) (x : ℕ → E) (N : ℕ) :
    IsFuncConstrMirrorRun Q ψ f g ε γf γg df dg x N ↔
      (∀ k ∈ Finset.Icc 1 (N + 1), x k ∈ Q) ∧
        ∀ k ∈ Finset.Icc 1 N,
          df k ∈ subdiffOn f Q (x k) ∧
          dg k ∈ subdiffOn g Q (x k) ∧
          IsMinOn (Optimization.bregmanProxObj ψ
            (@ite (StrongDual ℝ E) (g (x k) ≤ ε) (Classical.propDecidable _) (df k) (dg k))
            (combinedStepSize g ε x γf γg k)⁻¹ (x k)) Q (x (k + 1)) := Iff.rfl

/-- Constructive `1`-indexed recursion generating iterates of the functionally constrained
mirror-descent method via `Optimization.bregmanProx` and `chooseSubgrad`. -/
noncomputable def funcConstrMirrorRun (Q : Set E) (ψ f g : E → ℝ) (Mf Mg ε : ℝ)
    (γf γg : ℕ → ℝ) (x1 : E) : ℕ → E
  | 0 => x1
  | 1 => x1
  | k + 2 =>
      let xk := funcConstrMirrorRun Q ψ f g Mf Mg ε γf γg x1 (k + 1)
      let v : StrongDual ℝ E :=
        @ite (StrongDual ℝ E) (g xk ≤ ε) (Classical.propDecidable _)
          (chooseSubgrad f Q Mf xk) (chooseSubgrad g Q Mg xk)
      let γk : ℝ := @ite ℝ (g xk ≤ ε) (Classical.propDecidable _) (γf (k + 1)) (γg (k + 1))
      Optimization.bregmanProx Q ψ v γk⁻¹ xk

theorem funcConstrMirrorRun_def (Q : Set E) (ψ f g : E → ℝ) (Mf Mg ε : ℝ)
    (γf γg : ℕ → ℝ) (x1 : E) (n : ℕ) :
    funcConstrMirrorRun Q ψ f g Mf Mg ε γf γg x1 n =
      match n with
      | 0 => x1
      | 1 => x1
      | k + 2 =>
          let xk := funcConstrMirrorRun Q ψ f g Mf Mg ε γf γg x1 (k + 1)
          let v : StrongDual ℝ E :=
            @ite (StrongDual ℝ E) (g xk ≤ ε) (Classical.propDecidable _)
              (chooseSubgrad f Q Mf xk) (chooseSubgrad g Q Mg xk)
          let γk : ℝ := @ite ℝ (g xk ≤ ε) (Classical.propDecidable _) (γf (k + 1)) (γg (k + 1))
          Optimization.bregmanProx Q ψ v γk⁻¹ xk := by
  cases n with | zero => rfl | succ m => cases m <;> rfl

@[simp, grind =]
theorem funcConstrMirrorRun_zero (Q : Set E) (ψ f g : E → ℝ) (Mf Mg ε : ℝ)
    (γf γg : ℕ → ℝ) (x1 : E) :
    funcConstrMirrorRun Q ψ f g Mf Mg ε γf γg x1 0 = x1 := rfl

@[simp, grind =]
theorem funcConstrMirrorRun_one (Q : Set E) (ψ f g : E → ℝ) (Mf Mg ε : ℝ)
    (γf γg : ℕ → ℝ) (x1 : E) :
    funcConstrMirrorRun Q ψ f g Mf Mg ε γf γg x1 1 = x1 := rfl

theorem funcConstrMirrorRun_succ (Q : Set E) (ψ f g : E → ℝ) (Mf Mg ε : ℝ)
    (γf γg : ℕ → ℝ) (x1 : E) {k : ℕ} (hk : 1 ≤ k) :
    funcConstrMirrorRun Q ψ f g Mf Mg ε γf γg x1 (k + 1) =
      let xk := funcConstrMirrorRun Q ψ f g Mf Mg ε γf γg x1 k
      Optimization.bregmanProx Q ψ
        (@ite (StrongDual ℝ E) (g xk ≤ ε) (Classical.propDecidable _)
          (chooseSubgrad f Q Mf xk) (chooseSubgrad g Q Mg xk))
        (combinedStepSize g ε (funcConstrMirrorRun Q ψ f g Mf Mg ε γf γg x1) γf γg k)⁻¹ xk := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 m]; rfl

/-- On a compact convex set `Q` with continuous `ψ`, convex `Mf`-Lipschitz `f`, and convex
`Mg`-Lipschitz `g`, `funcConstrMirrorRun` produces a valid `IsFuncConstrMirrorRun` for every
horizon `N`. -/
theorem funcConstrMirrorRun_isFuncConstrMirrorRun {Q : Set E} {ψ f g : E → ℝ} {Mf Mg ε : ℝ}
    {γf γg : ℕ → ℝ} {x1 : E} (hQ_comp : IsCompact Q) (hψ_cont : ContinuousOn ψ Q)
    (hf_conv : ConvexOn ℝ Q f) (hMf : 0 ≤ Mf)
    (hf_lip : ∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ Mf * ‖u - v‖)
    (hg_conv : ConvexOn ℝ Q g) (hMg : 0 ≤ Mg)
    (hg_lip : ∀ u ∈ Q, ∀ v ∈ Q, |g u - g v| ≤ Mg * ‖u - v‖)
    (hx1 : x1 ∈ Q) (N : ℕ) :
    let x := funcConstrMirrorRun Q ψ f g Mf Mg ε γf γg x1
    IsFuncConstrMirrorRun Q ψ f g ε γf γg
      (fun k ↦ chooseSubgrad f Q Mf (x k))
      (fun k ↦ chooseSubgrad g Q Mg (x k)) x N := by
  set x := funcConstrMirrorRun Q ψ f g Mf Mg ε γf γg x1
  have hx_mem : ∀ k : ℕ, x k ∈ Q := fun k ↦ by
    induction k with
    | zero => exact hx1
    | succ n _ =>
      cases n with
      | zero => exact hx1
      | succ m => exact Optimization.bregmanProx_mem _ _ _ hQ_comp ⟨x1, hx1⟩ hψ_cont
  refine ⟨fun k _ ↦ hx_mem k, fun k hk ↦ ⟨chooseSubgrad_mem_subdiffOn hf_conv hMf hf_lip (hx_mem k),
    chooseSubgrad_mem_subdiffOn hg_conv hMg hg_lip (hx_mem k), ?_⟩⟩
  rw [show x (k + 1) = funcConstrMirrorRun Q ψ f g Mf Mg ε γf γg x1 (k + 1) from rfl,
    funcConstrMirrorRun_succ Q ψ f g Mf Mg ε γf γg x1 (Finset.mem_Icc.mp hk).1]
  exact Optimization.isMinOn_bregmanProx _ _ _ hQ_comp ⟨x1, hx1⟩ hψ_cont

/-- Weighted ergodic output `xHat = (∑_{k ∈ I} (γf k)^{-m})⁻¹ • ∑_{k ∈ I} (γf k)^{-m} • x k` over
productive steps `I = productiveSteps g ε x N`. -/
noncomputable def funcConstrAvg (g : E → ℝ) (ε : ℝ) (γf : ℕ → ℝ) (m : ℝ) (x : ℕ → E)
    (N : ℕ) : E :=
  weightedAvg (productiveSteps g ε x N) (fun k ↦ (γf k) ^ (-m)) x

theorem funcConstrAvg_def (g : E → ℝ) (ε : ℝ) (γf : ℕ → ℝ) (m : ℝ) (x : ℕ → E) (N : ℕ) :
    funcConstrAvg g ε γf m x N =
      weightedAvg (productiveSteps g ε x N) (fun k ↦ (γf k) ^ (-m)) x := rfl

end MirrorRun

end Algorithm3

/-! ### Main Convergence Bounds, Productive-Step Nonemptiness, and Stopping Criterion -/

section TheoremAlg3AndStopping

section GapHelpers

variable {E : Type*}

private lemma nonproductive_weighted_gap_ge {g : E → ℝ} {ε m : ℝ} {γg : ℕ → ℝ} {x : ℕ → E}
    {N : ℕ} {xStar : E} (hg_feas : g xStar ≤ 0)
    (hγg_pos : ∀ k ∈ nonproductiveSteps g ε x N, 0 < γg k) :
    ε * ∑ k ∈ nonproductiveSteps g ε x N, (γg k) ^ (-m) ≤
      ∑ k ∈ nonproductiveSteps g ε x N, (γg k) ^ (-m) * (g (x k) - g xStar) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hgk : ε < g (x k) := (mem_nonproductiveSteps_iff.mp hk).2
  have hw_pos : 0 < (γg k) ^ (-m) := Real.rpow_pos_of_pos (hγg_pos k hk) _
  nlinarith

private lemma nonproductive_weighted_gap_gt_of_nonempty {g : E → ℝ} {ε m : ℝ} {γg : ℕ → ℝ}
    {x : ℕ → E} {N : ℕ} {xStar : E} (hg_feas : g xStar ≤ 0)
    (hJ_ne : (nonproductiveSteps g ε x N).Nonempty)
    (hγg_pos : ∀ k ∈ nonproductiveSteps g ε x N, 0 < γg k) :
    ε * ∑ k ∈ nonproductiveSteps g ε x N, (γg k) ^ (-m) <
      ∑ k ∈ nonproductiveSteps g ε x N, (γg k) ^ (-m) * (g (x k) - g xStar) := by
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum_of_nonempty hJ_ne fun k hk ↦ ?_
  have hgk : ε < g (x k) := (mem_nonproductiveSteps_iff.mp hk).2
  have hw_pos : 0 < (γg k) ^ (-m) := Real.rpow_pos_of_pos (hγg_pos k hk) _
  nlinarith

end GapHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma bregmanDivergence_nonneg_of_strongConvexOn {Q : Set E} {ψ : E → ℝ} {σ : ℝ}
    {u v : E} (hψ : StrongConvexOn Q σ ψ) (hσ : 0 ≤ σ) (hu : u ∈ Q) (hv : v ∈ Q)
    (hdiff : DifferentiableAt ℝ ψ v) :
    0 ≤ bregmanDivergence ψ u v := by
  have hquad := bregmanDivergence_ge_half_sigma_norm_sq hψ hu hv hdiff
  exact (by positivity : 0 ≤ (σ / 2) * ‖v - u‖ ^ 2).trans hquad

private lemma funcConstr_weighted_sum_le {Q : Set E} {ψ f g : E → ℝ} {σ ε m : ℝ}
    {γf γg : ℕ → ℝ} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hxStar : xStar ∈ Q) (hrun : IsFuncConstrMirrorRun Q ψ f g ε γf γg df dg x N)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < combinedStepSize g ε x γf γg k) :
    (∑ k ∈ productiveSteps g ε x N, (γf k) ^ (-m) * (f (x k) - f xStar)) +
        (∑ k ∈ nonproductiveSteps g ε x N, (γg k) ^ (-m) * (g (x k) - g xStar)) ≤
      (∑ k ∈ Finset.Icc 1 N,
        (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) *
          (bregmanDivergence ψ xStar (x k) - bregmanDivergence ψ xStar (x (k + 1)))) +
        (2 * σ)⁻¹ * (∑ k ∈ productiveSteps g ε x N, (γf k) ^ (-(m - 1)) * ‖df k‖ ^ 2) +
        (2 * σ)⁻¹ * (∑ k ∈ nonproductiveSteps g ε x N, (γg k) ^ (-(m - 1)) * ‖dg k‖ ^ 2) := by
  have hrpow_div : ∀ (a : ℝ), 0 < a → ∀ (Δ nsq : ℝ),
      a ^ (-m) * (Δ / a + a * nsq / (2 * σ)) =
        a ^ (-(m + 1)) * Δ + (2 * σ)⁻¹ * (a ^ (-(m - 1)) * nsq) := fun a ha Δ nsq ↦ by
    have h1 : a ^ (-m) / a = a ^ (-(m + 1)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ha]; congr 1; ring
    have h2 : a ^ (-m) * a = a ^ (-(m - 1)) := by
      nth_rw 2 [← Real.rpow_one a]; rw [← Real.rpow_add ha]; congr 1; ring
    calc
      a ^ (-m) * (Δ / a + a * nsq / (2 * σ))
          = (a ^ (-m) / a) * Δ + (2 * σ)⁻¹ * ((a ^ (-m) * a) * nsq) := by ring
      _ = a ^ (-(m + 1)) * Δ + (2 * σ)⁻¹ * (a ^ (-(m - 1)) * nsq) := by rw [h1, h2]
  have hI : ∀ k ∈ productiveSteps g ε x N,
      (γf k) ^ (-m) * (f (x k) - f xStar) ≤
        (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) *
          (bregmanDivergence ψ xStar (x k) - bregmanDivergence ψ xStar (x (k + 1))) +
          (2 * σ)⁻¹ * ((γf k) ^ (-(m - 1)) * ‖df k‖ ^ 2) := by
    intro k hk
    obtain ⟨hk_Icc, hgk⟩ := mem_productiveSteps_iff.mp hk
    have hγk_eq := combinedStepSize_of_mem_productiveSteps γf γg hk
    have hγf_pos : 0 < γf k := hγk_eq ▸ hγ_pos k hk_Icc
    obtain ⟨hdf, -, hmin⟩ := hrun.2 k hk_Icc
    rw [ite_eq_left hgk, hγk_eq] at hmin
    have hxk : x k ∈ Q := hrun.1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk_Icc).1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp hk_Icc).2⟩)
    have hxk1 : x (k + 1) ∈ Q := hrun.1 (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k,
      Nat.add_le_add_right (Finset.mem_Icc.mp hk_Icc).2 1⟩)
    have hmul := mul_le_mul_of_nonneg_left
      (mirror_step_subgrad_le hψ hσ hγf_pos hxk1 hxk hxStar hmin
        (hdiff _ hxk1) (hdiff _ hxk) hdf)
      (Real.rpow_nonneg hγf_pos.le (-m))
    rw [hrpow_div (γf k) hγf_pos] at hmul
    rwa [hγk_eq]
  have hJ : ∀ k ∈ nonproductiveSteps g ε x N,
      (γg k) ^ (-m) * (g (x k) - g xStar) ≤
        (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) *
          (bregmanDivergence ψ xStar (x k) - bregmanDivergence ψ xStar (x (k + 1))) +
          (2 * σ)⁻¹ * ((γg k) ^ (-(m - 1)) * ‖dg k‖ ^ 2) := by
    intro k hk
    obtain ⟨hk_Icc, hgk⟩ := mem_nonproductiveSteps_iff.mp hk
    have hγk_eq := combinedStepSize_of_mem_nonproductiveSteps γf γg hk
    have hγg_pos : 0 < γg k := hγk_eq ▸ hγ_pos k hk_Icc
    obtain ⟨-, hdg, hmin⟩ := hrun.2 k hk_Icc
    rw [ite_eq_right (not_le.mpr hgk), hγk_eq] at hmin
    have hxk : x k ∈ Q := hrun.1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk_Icc).1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp hk_Icc).2⟩)
    have hxk1 : x (k + 1) ∈ Q := hrun.1 (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k,
      Nat.add_le_add_right (Finset.mem_Icc.mp hk_Icc).2 1⟩)
    have hmul := mul_le_mul_of_nonneg_left
      (mirror_step_subgrad_le hψ hσ hγg_pos hxk1 hxk hxStar hmin
        (hdiff _ hxk1) (hdiff _ hxk) hdg)
      (Real.rpow_nonneg hγg_pos.le (-m))
    rw [hrpow_div (γg k) hγg_pos] at hmul
    rwa [hγk_eq]
  have hsumI := Finset.sum_le_sum hI
  have hsumJ := Finset.sum_le_sum hJ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsumI hsumJ
  have hpart := sum_productiveSteps_add_nonproductiveSteps g ε x N
    (fun k ↦ (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) *
      (bregmanDivergence ψ xStar (x k) - bregmanDivergence ψ xStar (x (k + 1))))
  linarith

/-- **Repaired functionally constrained mirror-descent bound (`≤` form)**: when the realized
combined step-size sequence `combinedStepSize g ε x γf γg` is positive and non-increasing on
`Icc 1 N`, `-1 ≤ m`, the initial Bregman domination condition
`bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1)` holds across `Q`, and
`productiveSteps g ε x N` is nonempty, `funcConstrAvg g ε γf m x N` belongs to `Q`, satisfies
`g xHat ≤ ε`, and satisfies the main functionally constrained mirror-descent bound with `≤`. -/
theorem theorem_alg3_le {Q : Set E} {ψ f g : E → ℝ} {σ ε m : ℝ} {γf γg : ℕ → ℝ}
    {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hN : 1 ≤ N) (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε γf γg df dg x N)
    (hm : -1 ≤ m)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < combinedStepSize g ε x γf γg k)
    (hγ_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N,
      k₁ ≤ k₂ → combinedStepSize g ε x γf γg k₂ ≤ combinedStepSize g ε x γf γg k₁)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hI_ne : (productiveSteps g ε x N).Nonempty) :
    let I := productiveSteps g ε x N
    let J := nonproductiveSteps g ε x N
    let γ := combinedStepSize g ε x γf γg
    let xHat := funcConstrAvg g ε γf m x N
    xHat ∈ Q ∧ g xHat ≤ ε ∧
      f xHat - f xStar ≤
        (∑ k ∈ I, (γf k) ^ (-m))⁻¹ *
          ((γ N) ^ (-(m + 1)) * bregmanDivergence ψ xStar (x 1) +
            (2 * σ)⁻¹ * (∑ k ∈ I, (γf k) ^ (-(m - 1)) * ‖df k‖ ^ 2) +
            (2 * σ)⁻¹ * (∑ k ∈ J, (γg k) ^ (-(m - 1)) * ‖dg k‖ ^ 2) -
            ε * (∑ k ∈ J, (γg k) ^ (-m))) := by
  have hγf_pos : ∀ k ∈ productiveSteps g ε x N, 0 < γf k := fun k hk ↦
    (combinedStepSize_of_mem_productiveSteps γf γg hk) ▸
      hγ_pos k (mem_productiveSteps_iff.mp hk).1
  have hγg_pos : ∀ k ∈ nonproductiveSteps g ε x N, 0 < γg k := fun k hk ↦
    (combinedStepSize_of_mem_nonproductiveSteps γf γg hk) ▸
      hγ_pos k (mem_nonproductiveSteps_iff.mp hk).1
  have hw_pos : ∀ k ∈ productiveSteps g ε x N, 0 < (γf k) ^ (-m) :=
    fun k hk ↦ Real.rpow_pos_of_pos (hγf_pos k hk) _
  have hw_sum_pos : 0 < ∑ k ∈ productiveSteps g ε x N, (γf k) ^ (-m) :=
    Finset.sum_pos hw_pos hI_ne
  have hxI_Q : ∀ k ∈ productiveSteps g ε x N, x k ∈ Q := fun k hk ↦
    hrun.1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).2⟩)
  have hsum_step := funcConstr_weighted_sum_le (m := m) hψ hσ hdiff hxStar_Q hrun hγ_pos
  have hxN1_Q : x (N + 1) ∈ Q := hrun.1 (N + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 N, le_rfl⟩)
  have htel := weighted_bregman_telescope_le hN (V := fun k ↦ bregmanDivergence ψ xStar (x k))
    hγ_pos hγ_anti hm
    (bregmanDivergence_nonneg_of_strongConvexOn hψ hσ.le hxStar_Q hxN1_Q (hdiff _ hxN1_Q))
    fun k hk ↦ hbreg_dom (x k) (hrun.1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2⟩))
  have hJ_gap := nonproductive_weighted_gap_ge (m := m) hg_xStar hγg_pos
  have hjensen := convexOn_weightedAvg_le_of_pos hf_conv hI_ne hw_pos hxI_Q xStar
  refine ⟨weightedAvg_mem_of_pos hψ.1 hI_ne hw_pos hxI_Q,
    convexOn_weightedAvg_le_const hg_conv (fun k hk ↦ (hw_pos k hk).le) hw_sum_pos hxI_Q
      fun k hk ↦ (mem_productiveSteps_iff.mp hk).2, ?_⟩
  change (∑ k ∈ productiveSteps g ε x N, (γf k) ^ (-m)) *
    (f (funcConstrAvg g ε γf m x N) - f xStar) ≤ _ at hjensen
  rw [le_inv_mul_iff₀ hw_sum_pos]
  linarith

/-- **Strict `<` functionally constrained mirror-descent bound when `J.Nonempty`**: whenever at
least one step is non-productive (`(nonproductiveSteps g ε x N).Nonempty`), the strict inequality
`<` holds because `g (x k) - g xStar ≥ g (x k) > ε` for every `k ∈ J`. -/
theorem theorem_alg3_lt_of_nonempty_J {Q : Set E} {ψ f g : E → ℝ} {σ ε m : ℝ} {γf γg : ℕ → ℝ}
    {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hN : 1 ≤ N) (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε γf γg df dg x N)
    (hm : -1 ≤ m)
    (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < combinedStepSize g ε x γf γg k)
    (hγ_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N,
      k₁ ≤ k₂ → combinedStepSize g ε x γf γg k₂ ≤ combinedStepSize g ε x γf γg k₁)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hI_ne : (productiveSteps g ε x N).Nonempty)
    (hJ_ne : (nonproductiveSteps g ε x N).Nonempty) :
    let I := productiveSteps g ε x N
    let J := nonproductiveSteps g ε x N
    let γ := combinedStepSize g ε x γf γg
    let xHat := funcConstrAvg g ε γf m x N
    xHat ∈ Q ∧ g xHat ≤ ε ∧
      f xHat - f xStar <
        (∑ k ∈ I, (γf k) ^ (-m))⁻¹ *
          ((γ N) ^ (-(m + 1)) * bregmanDivergence ψ xStar (x 1) +
            (2 * σ)⁻¹ * (∑ k ∈ I, (γf k) ^ (-(m - 1)) * ‖df k‖ ^ 2) +
            (2 * σ)⁻¹ * (∑ k ∈ J, (γg k) ^ (-(m - 1)) * ‖dg k‖ ^ 2) -
            ε * (∑ k ∈ J, (γg k) ^ (-m))) := by
  obtain ⟨hxHat_Q, hg_xHat, -⟩ := theorem_alg3_le hN hψ hσ hdiff hf_conv hg_conv hxStar_Q
    hg_xStar hrun hm hγ_pos hγ_anti hbreg_dom hI_ne
  have hγf_pos : ∀ k ∈ productiveSteps g ε x N, 0 < γf k := fun k hk ↦
    (combinedStepSize_of_mem_productiveSteps γf γg hk) ▸
      hγ_pos k (mem_productiveSteps_iff.mp hk).1
  have hγg_pos : ∀ k ∈ nonproductiveSteps g ε x N, 0 < γg k := fun k hk ↦
    (combinedStepSize_of_mem_nonproductiveSteps γf γg hk) ▸
      hγ_pos k (mem_nonproductiveSteps_iff.mp hk).1
  have hw_pos : ∀ k ∈ productiveSteps g ε x N, 0 < (γf k) ^ (-m) :=
    fun k hk ↦ Real.rpow_pos_of_pos (hγf_pos k hk) _
  have hw_sum_pos : 0 < ∑ k ∈ productiveSteps g ε x N, (γf k) ^ (-m) :=
    Finset.sum_pos hw_pos hI_ne
  have hxI_Q : ∀ k ∈ productiveSteps g ε x N, x k ∈ Q := fun k hk ↦
    hrun.1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).2⟩)
  have hsum_step := funcConstr_weighted_sum_le (m := m) hψ hσ hdiff hxStar_Q hrun hγ_pos
  have hxN1_Q : x (N + 1) ∈ Q := hrun.1 (N + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 N, le_rfl⟩)
  have htel := weighted_bregman_telescope_le hN (V := fun k ↦ bregmanDivergence ψ xStar (x k))
    hγ_pos hγ_anti hm
    (bregmanDivergence_nonneg_of_strongConvexOn hψ hσ.le hxStar_Q hxN1_Q (hdiff _ hxN1_Q))
    fun k hk ↦ hbreg_dom (x k) (hrun.1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2⟩))
  have hJ_gap := nonproductive_weighted_gap_gt_of_nonempty (m := m) hg_xStar hJ_ne hγg_pos
  have hjensen := convexOn_weightedAvg_le_of_pos hf_conv hI_ne hw_pos hxI_Q xStar
  change (∑ k ∈ productiveSteps g ε x N, (γf k) ^ (-m)) *
    (f (funcConstrAvg g ε γf m x N) - f xStar) ≤ _ at hjensen
  refine ⟨hxHat_Q, hg_xHat, ?_⟩
  rw [lt_inv_mul_iff₀ hw_sum_pos]
  linarith

/-- **Unconditional `m = -1` functionally constrained mirror-descent bound**: at `m = -1`, the
telescoping weights `γ_k^{-(m+1)} = 1` are constant, so the main convergence bound (`≤` form) holds
**without** requiring combined step-size monotonicity or the initial Bregman domination condition.
-/
theorem theorem_alg3_m_neg_one_le {Q : Set E} {ψ f g : E → ℝ} {σ ε : ℝ} {γf γg : ℕ → ℝ}
    {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hN : 1 ≤ N) (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε γf γg df dg x N)
    (hγf_pos : ∀ k ∈ productiveSteps g ε x N, 0 < γf k)
    (hγg_pos : ∀ k ∈ nonproductiveSteps g ε x N, 0 < γg k)
    (hI_ne : (productiveSteps g ε x N).Nonempty) :
    let I := productiveSteps g ε x N
    let J := nonproductiveSteps g ε x N
    let xTilde := funcConstrAvg g ε γf (-1) x N
    xTilde ∈ Q ∧ g xTilde ≤ ε ∧
      f xTilde - f xStar ≤
        (∑ k ∈ I, γf k)⁻¹ *
          (bregmanDivergence ψ xStar (x 1) +
            (2 * σ)⁻¹ * (∑ k ∈ I, (γf k) ^ (2 : ℝ) * ‖df k‖ ^ 2) +
            (2 * σ)⁻¹ * (∑ k ∈ J, (γg k) ^ (2 : ℝ) * ‖dg k‖ ^ 2) -
            ε * (∑ k ∈ J, γg k)) := by
  have hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < combinedStepSize g ε x γf γg k := fun k hk ↦ by
    rcases Finset.mem_union.mp ((productiveSteps_union_nonproductiveSteps g ε x N).symm ▸ hk) with
        hkI | hkJ
    · rw [combinedStepSize_of_mem_productiveSteps γf γg hkI]; exact hγf_pos k hkI
    · rw [combinedStepSize_of_mem_nonproductiveSteps γf γg hkJ]; exact hγg_pos k hkJ
  have hw_pos : ∀ k ∈ productiveSteps g ε x N, 0 < (γf k) ^ (-(-1 : ℝ)) := fun k hk ↦ by
    simpa using hγf_pos k hk
  have hw_sum_pos : 0 < ∑ k ∈ productiveSteps g ε x N, (γf k) ^ (-(-1 : ℝ)) :=
    Finset.sum_pos hw_pos hI_ne
  have hxI_Q : ∀ k ∈ productiveSteps g ε x N, x k ∈ Q := fun k hk ↦
    hrun.1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).2⟩)
  have hsum_step := funcConstr_weighted_sum_le (m := -1) hψ hσ hdiff hxStar_Q hrun hγ_pos
  have hxN1_Q : x (N + 1) ∈ Q := hrun.1 (N + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 N, le_rfl⟩)
  have htel := weighted_bregman_telescope_m_neg_one_le hN (combinedStepSize g ε x γf γg)
    (V := fun k ↦ bregmanDivergence ψ xStar (x k))
    (bregmanDivergence_nonneg_of_strongConvexOn hψ hσ.le hxStar_Q hxN1_Q (hdiff _ hxN1_Q))
  have hJ_gap := nonproductive_weighted_gap_ge (m := -1) hg_xStar hγg_pos
  have hjensen := convexOn_weightedAvg_le_of_pos hf_conv hI_ne hw_pos hxI_Q xStar
  have hxTilde_Q : funcConstrAvg g ε γf (-1) x N ∈ Q :=
    weightedAvg_mem_of_pos hψ.1 hI_ne hw_pos hxI_Q
  have hg_xTilde : g (funcConstrAvg g ε γf (-1) x N) ≤ ε :=
    convexOn_weightedAvg_le_const hg_conv (fun k hk ↦ (hw_pos k hk).le) hw_sum_pos hxI_Q
      fun k hk ↦ (mem_productiveSteps_iff.mp hk).2
  change (∑ k ∈ productiveSteps g ε x N, (γf k) ^ (-(-1 : ℝ))) *
    (f (funcConstrAvg g ε γf (-1) x N) - f xStar) ≤ _ at hjensen
  have h2eq : -((-1 : ℝ) - 1) = (2 : ℝ) := by ring
  have h0eq : -((-1 : ℝ) + 1) = (0 : ℝ) := by ring
  simp only [h0eq, h2eq, neg_neg, Real.rpow_zero, Real.rpow_one,
    one_mul] at htel hsum_step hJ_gap hjensen hw_sum_pos
  refine ⟨hxTilde_Q, hg_xTilde, ?_⟩
  rw [le_inv_mul_iff₀ hw_sum_pos]
  linarith

/-- **Productive-step nonemptiness under the canonical-step-size horizon threshold**: if the
horizon `N ≥ 1` satisfies the canonical-step-size threshold inequality under
`γg k = canonicalStepSize σ Mg k` with `Mg ≤ M`, then `productiveSteps g ε x N` is nonempty. -/
theorem productiveSteps_nonempty_of_threshold {Q : Set E} {ψ f g : E → ℝ} {σ Mg M θ ε m : ℝ}
    {γf : ℕ → ℝ} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hN : 1 ≤ N) (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hMg_pos : 0 < Mg) (hMg_le : Mg ≤ M)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε γf (canonicalStepSize σ Mg) df dg x N)
    (hdg_norm : ∀ k ∈ nonproductiveSteps g ε x N, ‖dg k‖ ≤ Mg)
    (hm : -1 ≤ m)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ θ)
    (hthresh :
      (M / Real.sqrt (2 * σ)) ^ (m + 1) *
          (θ * (Real.sqrt (N : ℝ)) ^ (m + 1) +
            ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)) <
        ε * (M / Real.sqrt (2 * σ)) ^ m * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m) :
    (productiveSteps g ε x N).Nonempty := by
  by_contra hI_empty
  rw [Finset.not_nonempty_iff_eq_empty] at hI_empty
  have hJ_eq : nonproductiveSteps g ε x N = Finset.Icc 1 N := by
    have hu := productiveSteps_union_nonproductiveSteps g ε x N
    rwa [hI_empty, Finset.empty_union] at hu
  have hM_pos : 0 < M := lt_of_lt_of_le hMg_pos hMg_le
  set γg := canonicalStepSize σ Mg
  have hγ_eq : ∀ k ∈ Finset.Icc 1 N, combinedStepSize g ε x γf γg k = γg k := fun k hk ↦
    combinedStepSize_of_mem_nonproductiveSteps γf γg (hJ_eq ▸ hk)
  have hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < combinedStepSize g ε x γf γg k := fun k hk ↦ by
    rw [hγ_eq k hk]; exact canonicalStepSize_pos hσ hMg_pos (Finset.mem_Icc.mp hk).1
  have hγ_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N,
      k₁ ≤ k₂ → combinedStepSize g ε x γf γg k₂ ≤ combinedStepSize g ε x γf γg k₁ := by
    intro k₁ hk₁ k₂ hk₂ hle; rw [hγ_eq k₁ hk₁, hγ_eq k₂ hk₂]
    exact canonicalStepSize_anti σ hMg_pos (Finset.mem_Icc.mp hk₁).1 hle
  have hsum_step := funcConstr_weighted_sum_le (m := m) hψ hσ hdiff hxStar_Q hrun hγ_pos
  rw [hI_empty, Finset.sum_empty, zero_add] at hsum_step
  have hI0 : (2 * σ)⁻¹ * ∑ k ∈ (∅ : Finset ℕ), (γf k) ^ (-(m - 1)) * ‖df k‖ ^ 2 = 0 := by simp
  rw [hI0, add_zero, hJ_eq] at hsum_step
  have hxN1_Q : x (N + 1) ∈ Q := hrun.1 (N + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 N, le_rfl⟩)
  have htel := weighted_bregman_telescope_le_of_upper_bound hN
    (V := fun k ↦ bregmanDivergence ψ xStar (x k)) hγ_pos hγ_anti hm
    (bregmanDivergence_nonneg_of_strongConvexOn hψ hσ.le hxStar_Q hxN1_Q (hdiff _ hxN1_Q))
    fun k hk ↦ hbreg_dom (x k) (hrun.1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2⟩))
  rw [hγ_eq N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)] at htel
  have hJ_gt := nonproductive_weighted_gap_gt_of_nonempty (m := m) hg_xStar
    (hJ_eq ▸ Finset.nonempty_Icc.mpr hN)
    (fun k hk ↦ canonicalStepSize_pos hσ hMg_pos (Finset.mem_Icc.mp (hJ_eq ▸ hk)).1)
  rw [hJ_eq] at hJ_gt
  have h2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr (by positivity)
  have hdiv_Mg_pos : 0 < Mg / Real.sqrt (2 * σ) := div_pos hMg_pos h2σ_pos
  have hdiv_M_pos : 0 < M / Real.sqrt (2 * σ) := div_pos hM_pos h2σ_pos
  have hlhs_eq : ε * ∑ k ∈ Finset.Icc 1 N, (γg k) ^ (-m) =
      (Mg / Real.sqrt (2 * σ)) ^ m * (ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m) := by
    have hs : ∑ k ∈ Finset.Icc 1 N, (γg k) ^ (-m) =
        (Mg / Real.sqrt (2 * σ)) ^ m * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦
        canonicalStepSize_rpow_neg hσ hMg_pos.le (Finset.mem_Icc.mp hk).1 m
    rw [hs]; ring
  set S : ℝ := θ * (Real.sqrt (N : ℝ)) ^ (m + 1) +
      ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)
  have hrhs_le : (γg N) ^ (-(m + 1)) * θ +
        (2 * σ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (γg k) ^ (-(m - 1)) * ‖dg k‖ ^ 2 ≤
      (Mg / Real.sqrt (2 * σ)) ^ (m + 1) * S := by
    have hterm1 : (γg N) ^ (-(m + 1)) * θ =
        (Mg / Real.sqrt (2 * σ)) ^ (m + 1) * (θ * (Real.sqrt (N : ℝ)) ^ (m + 1)) := by
      rw [canonicalStepSize_rpow_neg hσ hMg_pos.le hN (m + 1)]; ring
    have hsq_le : ∑ k ∈ Finset.Icc 1 N, (γg k) ^ (-(m - 1)) * ‖dg k‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 N, (γg k) ^ (-(m - 1)) * Mg ^ 2 := by
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
        (Real.rpow_nonneg (canonicalStepSize_pos hσ hMg_pos (Finset.mem_Icc.mp hk).1).le _)
      have hnk := hdg_norm k (hJ_eq ▸ hk); nlinarith [norm_nonneg (dg k)]
    have heq_Mg : (2 * σ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (γg k) ^ (-(m - 1)) * Mg ^ 2 =
        (Mg / Real.sqrt (2 * σ)) ^ (m + 1) *
          ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1) := by
      have hpow_id : (2 * σ)⁻¹ * Mg ^ 2 * (Mg / Real.sqrt (2 * σ)) ^ (m - 1) =
          (Mg / Real.sqrt (2 * σ)) ^ (m + 1) := by
        have hsq : (2 * σ)⁻¹ * Mg ^ 2 = (Mg / Real.sqrt (2 * σ)) ^ (2 : ℝ) := by
          rw [Real.rpow_two, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * σ)]; ring
        rw [hsq, ← Real.rpow_add hdiv_Mg_pos]; congr 1; ring
      calc
        (2 * σ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (γg k) ^ (-(m - 1)) * Mg ^ 2
            = ∑ k ∈ Finset.Icc 1 N, ((2 * σ)⁻¹ * Mg ^ 2 * (Mg / Real.sqrt (2 * σ)) ^ (m - 1)) *
                (Real.sqrt (k : ℝ)) ^ (m - 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [canonicalStepSize_rpow_neg hσ hMg_pos.le (Finset.mem_Icc.mp hk).1 (m - 1)]; ring
        _ = (Mg / Real.sqrt (2 * σ)) ^ (m + 1) *
              ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1) := by
              rw [hpow_id, ← Finset.mul_sum]
    dsimp only [S]
    linarith [mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ (2 * σ)⁻¹)]
  have hineq1 : (Mg / Real.sqrt (2 * σ)) ^ m *
        (ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m) <
      (Mg / Real.sqrt (2 * σ)) ^ (m + 1) * S := by linarith
  have hcancel_Mg : ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m <
      (Mg / Real.sqrt (2 * σ)) * S := by
    rw [show (Mg / Real.sqrt (2 * σ)) ^ (m + 1) =
        (Mg / Real.sqrt (2 * σ)) ^ m * (Mg / Real.sqrt (2 * σ)) by
      rw [Real.rpow_add hdiv_Mg_pos, Real.rpow_one], mul_assoc] at hineq1
    exact lt_of_mul_lt_mul_left hineq1 (Real.rpow_pos_of_pos hdiv_Mg_pos m).le
  have hcancel_M : (M / Real.sqrt (2 * σ)) * S <
      ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m := by
    have htr : (M / Real.sqrt (2 * σ)) ^ m * ((M / Real.sqrt (2 * σ)) * S) <
        (M / Real.sqrt (2 * σ)) ^ m * (ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m) := by
      rw [← mul_assoc, ← show (M / Real.sqrt (2 * σ)) ^ (m + 1) =
          (M / Real.sqrt (2 * σ)) ^ m * (M / Real.sqrt (2 * σ)) by
        rw [Real.rpow_add hdiv_M_pos, Real.rpow_one]]
      linarith
    exact lt_of_mul_lt_mul_left htr (Real.rpow_pos_of_pos hdiv_M_pos m).le
  have hS_nn : 0 ≤ S := by
    have hθ_nn := (bregmanDivergence_nonneg_of_strongConvexOn hψ hσ.le hxStar_Q hxStar_Q
      (hdiff _ hxStar_Q)).trans (hbreg_dom xStar hxStar_Q)
    exact add_nonneg (mul_nonneg hθ_nn (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMg_le h2σ_pos.le) hS_nn]

private lemma sum_sqrt_rpow_sub_one_le_of_lt_one {N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm_gt : -1 < m) (hm_lt1 : m < 1) :
    ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1) ≤
      2 * (Real.sqrt (N : ℝ)) ^ (m + 1) / (m + 1) := by
  set p : ℝ := (m + 1) / 2
  have hm1_pos : 0 < m + 1 := by linarith
  let G : ℝ → ℝ := fun x ↦ 2 / (m + 1) * x ^ p
  have hG_deriv : ∀ x : ℝ, 0 < x → HasDerivAt G (x ^ ((m - 1) / 2)) x := fun x hx ↦ by
    convert (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')).const_mul
      (2 / (m + 1)) using 1
    rw [show p - 1 = (m - 1) / 2 by dsimp [p]; ring]
    dsimp [p]; have hne : m + 1 ≠ 0 := hm1_pos.ne'; field_simp
  have hG_step : ∀ k : ℕ, 2 ≤ k →
      (Real.sqrt (k : ℝ)) ^ (m - 1) ≤ G (k : ℝ) - G ((k : ℝ) - 1) := fun k hk ↦ by
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G (fun x ↦ x ^ ((m - 1) / 2))
      (by linarith : (k : ℝ) - 1 < (k : ℝ))
      (fun x hx ↦ (hG_deriv x (lt_of_lt_of_le hk1_pos hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hG_deriv x (hk1_pos.trans hx.1))
    rw [sub_sub_cancel, div_one] at hslope
    have hξ_pos : 0 < ξ := hk1_pos.trans hξ.1
    have hle_ξ : (k : ℝ) ^ ((m - 1) / 2) ≤ ξ ^ ((m - 1) / 2) := by
      rw [← neg_neg ((m - 1) / 2), Real.rpow_neg (by positivity), Real.rpow_neg hξ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
        (Real.rpow_le_rpow hξ_pos.le hξ.2.le (by linarith))
    have hsqrt_eq : (k : ℝ) ^ ((m - 1) / 2) = (Real.sqrt (k : ℝ)) ^ (m - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
    linarith
  have hsum_le : ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1) ≤ G (N : ℝ) := by
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one, Real.one_rpow,
        G, mul_one]
      rw [le_div_iff₀ hm1_pos]; linarith
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hst := hG_step (n + 1) (by omega)
      push_cast at hst ⊢; rw [add_sub_cancel_right] at hst; linarith
  have hGN : G (N : ℝ) = 2 * (Real.sqrt (N : ℝ)) ^ (m + 1) / (m + 1) := by
    dsimp [G, p]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]; ring_nf
  rwa [← hGN]

private lemma lower_bound_sum_sqrt_rpow_of_neg {N : ℕ} (hN : 1 ≤ N) {m : ℝ}
    (hm_ge : -1 ≤ m) (hm_nonpos : m ≤ 0) :
    2 * ((Real.sqrt ((N : ℝ) + 1)) ^ (m + 2) - 1) / (m + 2) ≤
      ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m := by
  set p : ℝ := (m + 2) / 2
  have hm2_pos : 0 < m + 2 := by linarith
  let G : ℝ → ℝ := fun x ↦ 2 / (m + 2) * x ^ p
  have hG_deriv : ∀ x : ℝ, 0 < x → HasDerivAt G (x ^ (m / 2)) x := fun x hx ↦ by
    convert (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')).const_mul
      (2 / (m + 2)) using 1
    rw [show p - 1 = m / 2 by dsimp [p]; ring]
    dsimp [p]; have hne : m + 2 ≠ 0 := hm2_pos.ne'; field_simp
  have hG_step : ∀ k : ℕ, 1 ≤ k →
      G ((k : ℝ) + 1) - G (k : ℝ) ≤ (Real.sqrt (k : ℝ)) ^ m := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G (fun x ↦ x ^ (m / 2))
      (lt_add_one (k : ℝ))
      (fun x hx ↦ (hG_deriv x (lt_of_lt_of_le hk_pos hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hG_deriv x (hk_pos.trans hx.1))
    rw [add_sub_cancel_left, div_one] at hslope
    have hξ_pos : 0 < ξ := hk_pos.trans hξ.1
    have hle_ξ : ξ ^ (m / 2) ≤ (k : ℝ) ^ (m / 2) := by
      rw [← neg_neg (m / 2), Real.rpow_neg hξ_pos.le, Real.rpow_neg hk_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos _)
        (Real.rpow_le_rpow hk_pos.le hξ.1.le (by linarith))
    have hsqrt_eq : (k : ℝ) ^ (m / 2) = (Real.sqrt (k : ℝ)) ^ m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk_pos.le]; ring_nf
    linarith
  have hsum_ge : G ((N : ℝ) + 1) - G 1 ≤ ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m := by
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
      have h1 := hG_step 1 le_rfl; push_cast at h1; exact h1
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hst := hG_step (n + 1) (by omega); push_cast at hst ⊢; linarith
  have hdiff_eq : G ((N : ℝ) + 1) - G 1 =
      2 * ((Real.sqrt ((N : ℝ) + 1)) ^ (m + 2) - 1) / (m + 2) := by
    dsimp [G, p]
    rw [Real.one_rpow, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    ring_nf
  rwa [← hdiff_eq]

private lemma exists_N_threshold_m_neg_one {c θ ε : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (θ * (Real.sqrt (N : ℝ)) ^ ((-1 : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ ((-1 : ℝ) - 1)) <
        ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (-1 : ℝ) := by
  have hlog_quarter : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 4 * (x ^ (1 / 4 : ℝ) - 1) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hx_pos] at h1; linarith
  set A : ℝ := max 4 (4 * Real.sqrt 2 * c * (θ + 4) / ε)
  have hA_ge4 : 4 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (A ^ 4)
  have hN₀_ge1 : 1 ≤ N₀ := by
    have h1 : (1 : ℝ) ≤ A ^ 4 :=
      (by norm_num : (1 : ℝ) ≤ 4 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hA_ge4 4)
    exact_mod_cast (h1.trans_lt hN₀_gt).le
  refine ⟨N₀, hN₀_ge1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀_ge1.trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hN_gt_A4 : A ^ 4 < (N : ℝ) := hN₀_gt.trans_le (Nat.cast_le.mpr hN)
  set q : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have hq_gt_A : A < q := by
    have hA_eq : A = (A ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast A 4, ← Real.rpow_mul hA_pos.le]; norm_num
    rw [hA_eq]; exact Real.rpow_lt_rpow (by positivity) hN_gt_A4 (by norm_num)
  have hsum_m1 : ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ ((-1 : ℝ) - 1) ≤
      1 + Real.log (N : ℝ) := by
    have hcongr : ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ ((-1 : ℝ) - 1) =
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by ring, Real.rpow_neg (Real.sqrt_nonneg _),
        Real.rpow_two, Real.sq_sqrt hk_pos.le]
    rw [hcongr]; exact sum_inv_le_one_add_log hN1
  have hsum_m : Real.sqrt (N : ℝ) / Real.sqrt 2 ≤
      ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (-1 : ℝ) := by
    have hcongr : ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (-1 : ℝ) =
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ))⁻¹ :=
      Finset.sum_congr rfl fun k _ ↦ Real.rpow_neg_one _
    rw [hcongr]
    have h1 := two_mul_sqrt_succ_sub_two_le_sum_inv_sqrt hN1
    have h2 := sqrt_le_two_sqrt_two_mul_sqrt_succ_sub_one hN1
    rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  have hsqrt_eq_q2 : Real.sqrt (N : ℝ) = q ^ 2 := by
    dsimp [q]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
  have hlhs_le : c * (θ * (Real.sqrt (N : ℝ)) ^ ((-1 : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ ((-1 : ℝ) - 1)) ≤
      c * (θ + 4) * q := by
    rw [show (-1 : ℝ) + 1 = 0 by ring, Real.rpow_zero, mul_one]
    have hlog := hlog_quarter (N : ℝ) (Nat.one_le_cast.mpr hN1)
    have hq4 : 4 < q := hA_ge4.trans_lt hq_gt_A
    have h1 : θ + (1 + Real.log (N : ℝ)) ≤ (θ + 4) * q := by nlinarith
    nlinarith
  have hmid_lt : c * (θ + 4) * q < ε * (q ^ 2 / Real.sqrt 2) := by
    have hq_gt_bound : 4 * Real.sqrt 2 * c * (θ + 4) / ε < q :=
      (le_max_right _ _).trans_lt hq_gt_A
    rw [div_lt_iff₀ hε] at hq_gt_bound
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hq4 : 4 < q := hA_ge4.trans_lt hq_gt_A
    have hgoal : c * (θ + 4) * q * Real.sqrt 2 < ε * q ^ 2 := by nlinarith
    have hdiv := div_lt_div_of_pos_right hgoal hsqrt2_pos
    calc
      c * (θ + 4) * q = c * (θ + 4) * q * Real.sqrt 2 / Real.sqrt 2 :=
        (mul_div_cancel_right₀ _ hsqrt2_pos.ne').symm
      _ < ε * q ^ 2 / Real.sqrt 2 := hdiv
      _ = ε * (q ^ 2 / Real.sqrt 2) := by ring
  rw [hsqrt_eq_q2] at hsum_m
  exact hlhs_le.trans_lt (hmid_lt.trans_le (mul_le_mul_of_nonneg_left hsum_m hε.le))

private lemma exists_N_threshold_m_lt_one {c θ ε m : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) (hε : 0 < ε) (hm_gt : -1 < m) (hm_lt1 : m < 1) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (θ * (Real.sqrt (N : ℝ)) ^ (m + 1) +
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)) <
        ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m := by
  have hm1_pos : 0 < m + 1 := by linarith
  have hm2_pos : 0 < m + 2 := by linarith
  set K : ℝ := c * (θ + 2 / (m + 1)) * (m + 2) / ε + 2
  have hθ_part_pos : 0 < θ + 2 / (m + 1) := add_pos hθ (div_pos zero_lt_two hm1_pos)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (max 4 (K ^ 2))
  have hN₀_ge1 : 1 ≤ N₀ := by
    have h1 : (1 : ℝ) < (N₀ : ℝ) :=
      lt_of_lt_of_le (by norm_num) ((le_max_left 4 (K ^ 2)).trans_lt hN₀_gt).le
    exact_mod_cast h1.le
  refine ⟨N₀, hN₀_ge1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀_ge1.trans hN
  have hN_gt4 : (4 : ℝ) < (N : ℝ) :=
    (le_max_left 4 (K ^ 2)).trans_lt (hN₀_gt.trans_le (Nat.cast_le.mpr hN))
  have hN_gt_K2 : K ^ 2 < (N : ℝ) :=
    (le_max_right 4 (K ^ 2)).trans_lt (hN₀_gt.trans_le (Nat.cast_le.mpr hN))
  have hsqrtN_gt_K : K < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq hK_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg K) hN_gt_K2
  have hsqrtN_gt2 : 2 < Real.sqrt (N : ℝ) := by
    have h4 : Real.sqrt 4 < Real.sqrt (N : ℝ) := Real.sqrt_lt_sqrt (by norm_num) hN_gt4
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := by linarith
  have hsum_m1 := sum_sqrt_rpow_sub_one_le_of_lt_one hN1 hm_gt hm_lt1
  have hlhs_le : c * (θ * (Real.sqrt (N : ℝ)) ^ (m + 1) +
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)) ≤
      c * (θ + 2 / (m + 1)) * (Real.sqrt (N : ℝ)) ^ (m + 1) := by
    have hrew : 2 * (Real.sqrt (N : ℝ)) ^ (m + 1) / (m + 1) =
        (2 / (m + 1)) * (Real.sqrt (N : ℝ)) ^ (m + 1) := by ring
    rw [hrew] at hsum_m1; nlinarith
  have hsplit : (Real.sqrt (N : ℝ)) ^ (m + 2) =
      Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (m + 1) := by
    rw [show m + 2 = 1 + (m + 1) by ring, Real.rpow_add hsqrtN_pos, Real.rpow_one]
  have hrpow_pos : 0 < (Real.sqrt (N : ℝ)) ^ (m + 1) := Real.rpow_pos_of_pos hsqrtN_pos _
  have hsum_m : 2 * ((Real.sqrt (N : ℝ) - 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) / (m + 2) ≤
      ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m := by
    rcases le_or_gt m 0 with hm_nonpos | hm_pos
    · refine (div_le_div_of_nonneg_right ?_ hm2_pos.le).trans
        (lower_bound_sum_sqrt_rpow_of_neg hN1 hm_gt.le hm_nonpos)
      have hsucc_ge : (Real.sqrt (N : ℝ)) ^ (m + 2) ≤ (Real.sqrt ((N : ℝ) + 1)) ^ (m + 2) :=
        Real.rpow_le_rpow hsqrtN_pos.le
          (Real.sqrt_le_sqrt (by linarith : (N : ℝ) ≤ (N : ℝ) + 1)) hm2_pos.le
      have h1_le : (1 : ℝ) ≤ (Real.sqrt (N : ℝ)) ^ (m + 1) :=
        Real.one_le_rpow (by linarith) hm1_pos.le
      linarith
    · refine (div_le_div_of_nonneg_right ?_ hm2_pos.le).trans
        (two_mul_sqrt_rpow_div_lt_sum_sqrt_rpow hN1 hm_pos).le
      nlinarith
  have hK_def : c * (θ + 2 / (m + 1)) < ε * (2 * (Real.sqrt (N : ℝ) - 1) / (m + 2)) := by
    have h1 : c * (θ + 2 / (m + 1)) * (m + 2) / ε < 2 * (Real.sqrt (N : ℝ) - 1) := by
      dsimp [K] at hsqrtN_gt_K; linarith
    rw [div_lt_iff₀ hε] at h1
    have h2 := div_lt_div_of_pos_right h1 hm2_pos
    rw [mul_div_cancel_right₀ _ hm2_pos.ne'] at h2
    calc
      c * (θ + 2 / (m + 1)) < 2 * (Real.sqrt (N : ℝ) - 1) * ε / (m + 2) := h2
      _ = ε * (2 * (Real.sqrt (N : ℝ) - 1) / (m + 2)) := by ring
  have hmid_lt : c * (θ + 2 / (m + 1)) * (Real.sqrt (N : ℝ)) ^ (m + 1) <
      ε * (2 * ((Real.sqrt (N : ℝ) - 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) / (m + 2)) := by
    calc
      c * (θ + 2 / (m + 1)) * (Real.sqrt (N : ℝ)) ^ (m + 1)
          < ε * (2 * (Real.sqrt (N : ℝ) - 1) / (m + 2)) * (Real.sqrt (N : ℝ)) ^ (m + 1) :=
        mul_lt_mul_of_pos_right hK_def hrpow_pos
      _ = ε * (2 * ((Real.sqrt (N : ℝ) - 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)) / (m + 2)) := by ring
  exact hlhs_le.trans_lt (hmid_lt.trans_le (mul_le_mul_of_nonneg_left hsum_m hε.le))

private lemma exists_N_threshold_m_ge_one {c θ ε m : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) (hε : 0 < ε) (hm_ge1 : 1 ≤ m) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (θ * (Real.sqrt (N : ℝ)) ^ (m + 1) +
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)) <
        ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m := by
  have hθ1_pos : 0 < θ + 1 := add_pos hθ zero_lt_one
  have hm2_pos : 0 < m + 2 := by linarith
  set B : ℝ := c * (θ + 1) * (m + 2) / (2 * ε)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (max 1 (B ^ 2))
  have hN₀_ge1 : 1 ≤ N₀ := by
    have h1 : (1 : ℝ) < (N₀ : ℝ) := (le_max_left 1 (B ^ 2)).trans_lt hN₀_gt
    exact_mod_cast h1.le
  refine ⟨N₀, hN₀_ge1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀_ge1.trans hN
  have hB_lt_sqrtN : B < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq hB_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg B)
      ((le_max_right 1 (B ^ 2)).trans_lt (hN₀_gt.trans_le (Nat.cast_le.mpr hN)))
  have hsum_m1 := sum_sqrt_rpow_sub_one_le N hm_ge1
  have hsum_m := two_mul_sqrt_rpow_div_lt_sum_sqrt_rpow hN1 (by linarith : 0 < m)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))
  have hlhs_le : c * (θ * (Real.sqrt (N : ℝ)) ^ (m + 1) +
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)) ≤
      c * (θ + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) := by nlinarith
  have hkey : c * (θ + 1) < ε * (2 * Real.sqrt (N : ℝ) / (m + 2)) := by
    have h1 := mul_lt_mul_of_pos_right hB_lt_sqrtN (by positivity : 0 < 2 * ε / (m + 2))
    have hBeq : B * (2 * ε / (m + 2)) = c * (θ + 1) := by
      dsimp [B]; have hε_ne : ε ≠ 0 := hε.ne'; have hm2_ne : m + 2 ≠ 0 := hm2_pos.ne'
      field_simp
    rw [hBeq] at h1
    calc
      c * (θ + 1) < Real.sqrt (N : ℝ) * (2 * ε / (m + 2)) := h1
      _ = ε * (2 * Real.sqrt (N : ℝ) / (m + 2)) := by ring
  have hmid_lt : c * (θ + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1) <
      ε * (2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2)) := by
    have hrpow_split : (Real.sqrt (N : ℝ)) ^ (m + 2) =
        (Real.sqrt (N : ℝ)) ^ (m + 1) * Real.sqrt (N : ℝ) := by
      rw [show m + 2 = (m + 1) + 1 by ring, Real.rpow_add hsqrtN_pos, Real.rpow_one]
    calc
      c * (θ + 1) * (Real.sqrt (N : ℝ)) ^ (m + 1)
          < ε * (2 * Real.sqrt (N : ℝ) / (m + 2)) * (Real.sqrt (N : ℝ)) ^ (m + 1) :=
        mul_lt_mul_of_pos_right hkey (Real.rpow_pos_of_pos hsqrtN_pos _)
      _ = ε * (2 * ((Real.sqrt (N : ℝ)) ^ (m + 1) * Real.sqrt (N : ℝ)) / (m + 2)) := by ring
      _ = ε * (2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2)) := by rw [hrpow_split]
  exact hlhs_le.trans_lt (hmid_lt.trans (mul_lt_mul_of_pos_left hsum_m hε))

/-- **Asymptotic validity of the canonical-step-size horizon threshold for every `-1 ≤ m`**: for
any `0 < σ`, `0 < M`, `0 < θ`, `0 < ε`, and `-1 ≤ m`, there exists `N₀ ≥ 1` such that the
productive-step threshold inequality holds for all `N ≥ N₀`. -/
theorem exists_N_threshold_productive {σ M θ ε m : ℝ}
    (hσ : 0 < σ) (hM : 0 < M) (hθ : 0 < θ) (hε : 0 < ε) (hm : -1 ≤ m) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (M / Real.sqrt (2 * σ)) ^ (m + 1) *
          (θ * (Real.sqrt (N : ℝ)) ^ (m + 1) +
            ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)) <
        ε * (M / Real.sqrt (2 * σ)) ^ m * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m := by
  set c : ℝ := M / Real.sqrt (2 * σ)
  have hc_pos : 0 < c := div_pos hM (Real.sqrt_pos.mpr (by positivity))
  have hex : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (θ * (Real.sqrt (N : ℝ)) ^ (m + 1) +
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)) <
        ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m := by
    rcases eq_or_lt_of_le hm with rfl | hm_gt
    · exact exists_N_threshold_m_neg_one hc_pos hθ hε
    · rcases lt_or_ge m 1 with hm_lt1 | hm_ge1
      · exact exists_N_threshold_m_lt_one hc_pos hθ hε hm_gt hm_lt1
      · exact exists_N_threshold_m_ge_one hc_pos hθ hε hm_ge1
  obtain ⟨N₀, hN₀, hbound⟩ := hex
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  have hpow : c ^ (m + 1) = c ^ m * c := by rw [Real.rpow_add hc_pos, Real.rpow_one]
  have hmul := mul_lt_mul_of_pos_left (hbound N hN) (Real.rpow_pos_of_pos hc_pos m)
  change c ^ (m + 1) * _ < ε * c ^ m * _
  rw [hpow]; linarith

/-- **Reverse threshold inequality at `N = 1`**: for any `m : ℝ`, `0 < σ`, `0 < θ`, and
`0 < ε ≤ M / √(2 * σ)`, the reverse of the productive-step threshold inequality holds at `N = 1`. -/
theorem reverse_threshold_at_one (m : ℝ) {σ M θ ε : ℝ}
    (hσ : 0 < σ) (hθ : 0 < θ) (hε_pos : 0 < ε) (hε_le : ε ≤ M / Real.sqrt (2 * σ)) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 1, (Real.sqrt (k : ℝ)) ^ m ≤
      (M / (ε * Real.sqrt (2 * σ))) *
        (θ * (Real.sqrt (1 : ℝ)) ^ (m + 1) +
          ∑ k ∈ Finset.Icc (1 : ℕ) 1, (Real.sqrt (k : ℝ)) ^ (m - 1)) := by
  have hIcc1 : Finset.Icc (1 : ℕ) 1 = ({1} : Finset ℕ) := rfl
  simp only [hIcc1, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one, Real.one_rpow, mul_one]
  have h2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr (by positivity)
  have h1_le_ratio : 1 ≤ M / (ε * Real.sqrt (2 * σ)) := by
    rw [one_le_div (mul_pos hε_pos h2σ_pos)]
    rwa [le_div_iff₀ h2σ_pos] at hε_le
  nlinarith

/-- **Online stopping criterion for functionally constrained mirror descent**: if at iteration
`k ≥ 1` the combined step-size sequence `combinedStepSize g ε x γf γg` is positive and
non-increasing on `Icc 1 k`, `-1 ≤ m`, the initial Bregman domination bound holds,
`bregmanDivergence ψ xStar (x 1) ≤ θ1`, and the online stopping inequality holds, then:
1. `(productiveSteps g ε x k).Nonempty` holds **automatically**;
2. `funcConstrAvg g ε γf m x k` is an `ε`-solution (`IsEpsSolution Q f g ε xStar xHat`). -/
theorem stopping_criterion_alg3_eps_solution {Q : Set E} {ψ f g : E → ℝ} {σ ε m θ1 : ℝ}
    {γf γg : ℕ → ℝ} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {k : ℕ} {xStar : E}
    (hk : 1 ≤ k) (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε γf γg df dg x k)
    (hm : -1 ≤ m)
    (hγ_pos : ∀ i ∈ Finset.Icc 1 k, 0 < combinedStepSize g ε x γf γg i)
    (hγ_anti : ∀ i₁ ∈ Finset.Icc 1 k, ∀ i₂ ∈ Finset.Icc 1 k,
      i₁ ≤ i₂ → combinedStepSize g ε x γf γg i₂ ≤ combinedStepSize g ε x γf γg i₁)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hstop :
      (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) * θ1 +
          (2 * σ)⁻¹ * (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-(m - 1)) * ‖df i‖ ^ 2) +
          (2 * σ)⁻¹ * (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-(m - 1)) * ‖dg j‖ ^ 2) ≤
        ε * ∑ i ∈ Finset.Icc 1 k, (combinedStepSize g ε x γf γg i) ^ (-m)) :
    (productiveSteps g ε x k).Nonempty ∧
      IsEpsSolution Q f g ε xStar (funcConstrAvg g ε γf m x k) := by
  have hsum_γ_split : ∑ i ∈ Finset.Icc 1 k, (combinedStepSize g ε x γf γg i) ^ (-m) =
      (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-m)) +
        (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-m)) := by
    rw [← sum_productiveSteps_add_nonproductiveSteps g ε x k
      (fun i ↦ (combinedStepSize g ε x γf γg i) ^ (-m))]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by
        rw [combinedStepSize_of_mem_productiveSteps γf γg hi]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [combinedStepSize_of_mem_nonproductiveSteps γf γg hj]
  have hγk_pos : 0 < combinedStepSize g ε x γf γg k :=
    hγ_pos k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  have hV_le_θ : (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) * bregmanDivergence ψ xStar (x 1) ≤
      (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) * θ1 :=
    mul_le_mul_of_nonneg_left hθ1 (Real.rpow_nonneg hγk_pos.le _)
  have hI_ne : (productiveSteps g ε x k).Nonempty := by
    by_contra hI_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hI_emp
    have hJ_eq : nonproductiveSteps g ε x k = Finset.Icc 1 k := by
      have hu := productiveSteps_union_nonproductiveSteps g ε x k
      rwa [hI_emp, Finset.empty_union] at hu
    have hγg_pos : ∀ j ∈ nonproductiveSteps g ε x k, 0 < γg j := fun j hj ↦
      (combinedStepSize_of_mem_nonproductiveSteps γf γg hj) ▸
        hγ_pos j (mem_nonproductiveSteps_iff.mp hj).1
    have hsum_step := funcConstr_weighted_sum_le (m := m) hψ hσ hdiff hxStar_Q hrun hγ_pos
    have hxk1_Q : x (k + 1) ∈ Q := hrun.1 (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, le_rfl⟩)
    have htel := weighted_bregman_telescope_le hk (V := fun i ↦ bregmanDivergence ψ xStar (x i))
      hγ_pos hγ_anti hm
      (bregmanDivergence_nonneg_of_strongConvexOn hψ hσ.le hxStar_Q hxk1_Q (hdiff _ hxk1_Q))
      fun i hi ↦ hbreg_dom (x i) (hrun.1 i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hi).2⟩))
    have hJ_gt := nonproductive_weighted_gap_gt_of_nonempty (m := m) hg_xStar
      (hJ_eq ▸ Finset.nonempty_Icc.mpr hk) hγg_pos
    have hI0 : (2 * σ)⁻¹ * ∑ i ∈ (∅ : Finset ℕ), (γf i) ^ (-(m - 1)) * ‖df i‖ ^ 2 = 0 := by simp
    rw [hI_emp, Finset.sum_empty, zero_add] at hsum_step
    rw [hI0, add_zero] at hsum_step
    rw [hsum_γ_split, hI_emp] at hstop
    simp only [Finset.sum_empty, mul_zero, zero_add, add_zero] at hstop
    linarith
  obtain ⟨hxHat_Q, hg_xHat, hf_bound⟩ := theorem_alg3_le hk hψ hσ hdiff hf_conv hg_conv
    hxStar_Q hg_xStar hrun hm hγ_pos hγ_anti hbreg_dom hI_ne
  refine ⟨hI_ne, hxHat_Q, ?_, hg_xHat⟩
  have hγf_pos : ∀ i ∈ productiveSteps g ε x k, 0 < γf i := fun i hi ↦
    (combinedStepSize_of_mem_productiveSteps γf γg hi) ▸
      hγ_pos i (mem_productiveSteps_iff.mp hi).1
  have hw_sum_pos : 0 < ∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-m) :=
    Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hγf_pos i hi) _) hI_ne
  rw [hsum_γ_split, mul_add] at hstop
  have hnum_le : (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) *
          bregmanDivergence ψ xStar (x 1) +
        (2 * σ)⁻¹ * (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-(m - 1)) * ‖df i‖ ^ 2) +
        (2 * σ)⁻¹ * (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-(m - 1)) * ‖dg j‖ ^ 2) -
        ε * (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-m)) ≤
      (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-m)) * ε := by
    linarith
  have hdiv_le : (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-m))⁻¹ *
        ((combinedStepSize g ε x γf γg k) ^ (-(m + 1)) * bregmanDivergence ψ xStar (x 1) +
          (2 * σ)⁻¹ * (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-(m - 1)) * ‖df i‖ ^ 2) +
          (2 * σ)⁻¹ * (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-(m - 1)) * ‖dg j‖ ^ 2) -
          ε * (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-m))) ≤ ε := by
    rwa [inv_mul_le_iff₀ hw_sum_pos]
  exact hf_bound.trans hdiv_le

/-- **Strict `< ε` objective gap under the online stopping criterion when `J.Nonempty`**: whenever
at least one step in `1..k` is non-productive, `f (funcConstrAvg g ε γf m x k) - f xStar < ε`. -/
theorem stopping_criterion_alg3_strict_of_nonempty_J {Q : Set E} {ψ f g : E → ℝ} {σ ε m θ1 : ℝ}
    {γf γg : ℕ → ℝ} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {k : ℕ} {xStar : E}
    (hk : 1 ≤ k) (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε γf γg df dg x k)
    (hm : -1 ≤ m)
    (hγ_pos : ∀ i ∈ Finset.Icc 1 k, 0 < combinedStepSize g ε x γf γg i)
    (hγ_anti : ∀ i₁ ∈ Finset.Icc 1 k, ∀ i₂ ∈ Finset.Icc 1 k,
      i₁ ≤ i₂ → combinedStepSize g ε x γf γg i₂ ≤ combinedStepSize g ε x γf γg i₁)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hJ_ne : (nonproductiveSteps g ε x k).Nonempty)
    (hstop :
      (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) * θ1 +
          (2 * σ)⁻¹ * (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-(m - 1)) * ‖df i‖ ^ 2) +
          (2 * σ)⁻¹ * (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-(m - 1)) * ‖dg j‖ ^ 2) ≤
        ε * ∑ i ∈ Finset.Icc 1 k, (combinedStepSize g ε x γf γg i) ^ (-m)) :
    f (funcConstrAvg g ε γf m x k) - f xStar < ε := by
  obtain ⟨hI_ne, -⟩ := stopping_criterion_alg3_eps_solution hk hψ hσ hdiff hf_conv hg_conv
    hxStar_Q hg_xStar hrun hm hγ_pos hγ_anti hbreg_dom hθ1 hstop
  obtain ⟨-, -, hf_lt⟩ := theorem_alg3_lt_of_nonempty_J hk hψ hσ hdiff hf_conv hg_conv
    hxStar_Q hg_xStar hrun hm hγ_pos hγ_anti hbreg_dom hI_ne hJ_ne
  have hsum_γ_split : ∑ i ∈ Finset.Icc 1 k, (combinedStepSize g ε x γf γg i) ^ (-m) =
      (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-m)) +
        (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-m)) := by
    rw [← sum_productiveSteps_add_nonproductiveSteps g ε x k
      (fun i ↦ (combinedStepSize g ε x γf γg i) ^ (-m))]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by
        rw [combinedStepSize_of_mem_productiveSteps γf γg hi]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [combinedStepSize_of_mem_nonproductiveSteps γf γg hj]
  have hγk_pos : 0 < combinedStepSize g ε x γf γg k :=
    hγ_pos k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  have hV_le_θ : (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) * bregmanDivergence ψ xStar (x 1) ≤
      (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) * θ1 :=
    mul_le_mul_of_nonneg_left hθ1 (Real.rpow_nonneg hγk_pos.le _)
  have hγf_pos : ∀ i ∈ productiveSteps g ε x k, 0 < γf i := fun i hi ↦
    (combinedStepSize_of_mem_productiveSteps γf γg hi) ▸
      hγ_pos i (mem_productiveSteps_iff.mp hi).1
  have hw_sum_pos : 0 < ∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-m) :=
    Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hγf_pos i hi) _) hI_ne
  rw [hsum_γ_split, mul_add] at hstop
  have hnum_le : (combinedStepSize g ε x γf γg k) ^ (-(m + 1)) *
          bregmanDivergence ψ xStar (x 1) +
        (2 * σ)⁻¹ * (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-(m - 1)) * ‖df i‖ ^ 2) +
        (2 * σ)⁻¹ * (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-(m - 1)) * ‖dg j‖ ^ 2) -
        ε * (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-m)) ≤
      (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-m)) * ε := by
    linarith
  have hdiv_le : (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-m))⁻¹ *
        ((combinedStepSize g ε x γf γg k) ^ (-(m + 1)) * bregmanDivergence ψ xStar (x 1) +
          (2 * σ)⁻¹ * (∑ i ∈ productiveSteps g ε x k, (γf i) ^ (-(m - 1)) * ‖df i‖ ^ 2) +
          (2 * σ)⁻¹ * (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-(m - 1)) * ‖dg j‖ ^ 2) -
          ε * (∑ j ∈ nonproductiveSteps g ε x k, (γg j) ^ (-m))) ≤ ε := by
    rwa [inv_mul_le_iff₀ hw_sum_pos]
  exact hf_lt.trans_le hdiv_le

end TheoremAlg3AndStopping

/-! ### Shared 1D Compact-Interval Quadratic Bregman and Subgradient Helpers -/

section IntervalQuadHelpers

/-- Any real function `ψ` satisfying `ψ z = (σ / 2) * z ^ 2` is `σ`-strongly convex on `[a, b]`. -/
theorem strongConvexOn_quad_Icc {a b σ : ℝ} {ψ : ℝ → ℝ}
    (hψ_eq : ∀ z : ℝ, ψ z = (σ / 2) * z ^ 2) :
    StrongConvexOn (Set.Icc a b) σ ψ := by
  rw [strongConvexOn_iff_convex]
  have hzero : (fun z : ℝ ↦ ψ z - σ / 2 * ‖z‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext z; rw [hψ_eq z, Real.norm_eq_abs, sq_abs]; ring
  rw [hzero]
  exact convexOn_const 0 (convex_Icc a b)

/-- Closed-form Bregman divergence `(σ / 2) * (x - y) ^ 2` of `z ↦ σ * ((1 / 2) * ‖z‖ ^ 2)` on
`ℝ`. -/
theorem bregmanDivergence_quad_eq {σ : ℝ} {ψ : ℝ → ℝ}
    (hψ_eq : ψ = fun z : ℝ ↦ σ * ((1 / 2 : ℝ) * ‖z‖ ^ 2)) (x y : ℝ) :
    bregmanDivergence ψ x y = (σ / 2) * (x - y) ^ 2 := by
  rw [hψ_eq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq, Real.norm_eq_abs, sq_abs]
  ring

/-- Operator norm `‖innerSL ℝ c‖ = |c|` of the Riesz linear functional on `ℝ`. -/
theorem norm_innerSL_real (c : ℝ) : ‖innerSL ℝ c‖ = |c| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun z ↦ ?_) ?_
  · rw [innerSL_apply_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    have hinner : ⟪c, z⟫_ℝ = c * z := by simp [mul_comm]
    rw [hinner, abs_mul]
  · have h := (innerSL ℝ c).le_opNorm (1 : ℝ)
    rw [innerSL_apply_apply, Real.norm_eq_abs, Real.norm_eq_abs] at h
    have h1 : ⟪c, (1 : ℝ)⟫_ℝ = c := by simp
    rw [h1, abs_one, mul_one] at h
    exact h

/-- Interval clamping characterization of the one-dimensional quadratic Bregman proximal minimizer
on `Set.Icc a b` for `0 < σ` and `0 < α`. -/
theorem isMinOn_bregmanProxObj_quad_Icc {a b σ α c y xNext : ℝ} {ψ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 0 < α)
    (hψ_eq : ψ = fun z : ℝ ↦ σ * ((1 / 2 : ℝ) * ‖z‖ ^ 2))
    (hclamp :
      (xNext ∈ Set.Icc a b ∧ xNext = y - c / (α * σ)) ∨
      (xNext = a ∧ y - c / (α * σ) ≤ a) ∨
      (xNext = b ∧ b ≤ y - c / (α * σ))) :
    IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ c) α y) (Set.Icc a b) xNext := by
  set u : ℝ := y - c / (α * σ)
  have hασ_pos : 0 < α * σ := mul_pos hα hσ
  have hobj_eq : ∀ z : ℝ,
      Optimization.bregmanProxObj ψ (innerSL ℝ c) α y z =
        (α * σ / 2) * (z - u) ^ 2 + (c * y - c ^ 2 / (2 * (α * σ))) := fun z ↦ by
    rw [Optimization.bregmanProxObj_def, bregmanDivergence_quad_eq hψ_eq, innerSL_apply_apply]
    have hinner : ⟪c, z⟫_ℝ = c * z := by simp [mul_comm]
    rw [hinner]; dsimp only [u]
    have hne : α * σ ≠ 0 := hασ_pos.ne'
    field_simp; ring
  intro z hz
  change Optimization.bregmanProxObj ψ (innerSL ℝ c) α y xNext ≤
    Optimization.bregmanProxObj ψ (innerSL ℝ c) α y z
  rw [hobj_eq xNext, hobj_eq z]
  have hsq_le : (xNext - u) ^ 2 ≤ (z - u) ^ 2 := by
    rcases hclamp with ⟨_, hxu⟩ | ⟨hxa, hua⟩ | ⟨hxb, hub⟩
    · rw [hxu, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [hxa]; nlinarith [hz.1]
    · rw [hxb]; nlinarith [hz.2]
  nlinarith [mul_le_mul_of_nonneg_left hsq_le (half_pos hασ_pos).le]

/-- Convexity of the one-dimensional affine function `z ↦ c * z + d` on `Set.Icc a b`. -/
theorem convexOn_affine_Icc (a b c d : ℝ) :
    ConvexOn ℝ (Set.Icc a b) (fun z : ℝ ↦ c * z + d) := by
  refine ⟨convex_Icc a b, fun x _ y _ α β _ _ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : c * (α * x + β * y) + d = α * (c * x + d) + β * (c * y + d) := by
    calc
      c * (α * x + β * y) + d = c * (α * x + β * y) + (α + β) * d := by rw [hαβ, one_mul]
      _ = α * (c * x + d) + β * (c * y + d) := by ring
  exact hid.le

/-- Global `M`-Lipschitz bound for `z ↦ c * z + d` on `ℝ` whenever `|c| ≤ M`. -/
theorem abs_affine_sub_le {c d M : ℝ} (hc : |c| ≤ M) (u v : ℝ) :
    |(c * u + d) - (c * v + d)| ≤ M * ‖u - v‖ := by
  rw [show (c * u + d) - (c * v + d) = c * (u - v) by ring, abs_mul, ← Real.norm_eq_abs (u - v)]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

/-- Membership `innerSL ℝ c ∈ subdiffOn (fun z ↦ c * z + d) Q x` on any subset `Q ⊆ ℝ`. -/
theorem innerSL_mem_subdiffOn_affine (Q : Set ℝ) (c d x : ℝ) :
    innerSL ℝ c ∈ subdiffOn (fun z : ℝ ↦ c * z + d) Q x := by
  rw [mem_subdiffOn_iff]
  intro y _
  rw [innerSL_apply_apply]
  have hinner : ⟪c, y - x⟫_ℝ = c * (y - x) := by simp [mul_comm]
  rw [hinner]; linarith

/-- Convexity of `z ↦ |z| + d` on `Set.Icc a b`. -/
theorem convexOn_abs_add_const_Icc (a b d : ℝ) :
    ConvexOn ℝ (Set.Icc a b) (fun z : ℝ ↦ |z| + d) := by
  refine ⟨convex_Icc a b, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc
    |α * x + β * y| + d
        = |α * x + β * y| + (α + β) * d := by rw [hαβ, one_mul]
    _ ≤ |α * x| + |β * y| + (α + β) * d := add_le_add_left (abs_add_le (α * x) (β * y)) _
    _ = α * |x| + β * |y| + (α + β) * d := by
      rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
    _ = α * (|x| + d) + β * (|y| + d) := by ring

/-- Global `1`-Lipschitz bound for `z ↦ |z| + d` on `ℝ`. -/
theorem abs_abs_add_const_sub_le (d u v : ℝ) :
    |(|u| + d) - (|v| + d)| ≤ 1 * ‖u - v‖ := by
  rw [show (|u| + d) - (|v| + d) = |u| - |v| by ring, one_mul, Real.norm_eq_abs]
  exact abs_abs_sub_abs_le u v

end IntervalQuadHelpers

end Papers.arxiv_2401_04754
