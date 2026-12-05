module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.DoubleDual

/-!
# Vectorial Proximal Subproblems, Penalized Efficiency, and Asymptotic Regularity

Formalization of exponential objective rescaling, the max-penalized weak-efficiency positivity
lemma, vectorial proximal subproblems, repaired finite- and infinite-dimensional subproblem
solvability, and asymptotic regularity of exact proximal iterates for G. C. Bento,
J. X. Cruz Neto, J. O. Lopes, B. S. Mordukhovich, and P. R. Silva Filho, *A Refined Proximal
Algorithm for Nonconvex Multiobjective Optimization in Hilbert Spaces*, `arXiv:2403.09922v1`
(https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), Sections 2, 3.1, and 4.1 (`main.tex`
lines 121–138, 235–255, 360–392, 471–508). The companion `ℓ²(ℕ, ℝ)` counterexample refuting
unconditional infinite-dimensional solvability resides in
`Papers.«arxiv-2403.09922».ProximalCounterexample`.

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Exponential rescaling**: `expObj`, `expObj_pos`, `stronglyDominates_zero_expObj`,
  `stronglyDominates_expObj_iff`, `expObj_le_iff`, `isWeaklyEfficient_expObj_iff`,
  `weakParetoSet_expObj`, `isEfficient_expObj_iff`, `paretoSet_expObj`.
- **Max-penalized positivity and Lipschitz inheritance**: `ineqConstraintSet`, `maxPenalizedTerm`,
  `maxPenalizedObj`, `maxPenalizedObj_pos_of_isWeaklyEfficient`,
  `maxPenalizedObj_pos_of_isWeaklyEfficient_fin`, `maxPenalizedObj_self_eq`,
  `lipschitzOnWith_maxPenalizedObj`, `lipschitzWith_maxPenalizedObj`.
- **Proximal subproblem and `ℝ^m_+`-completeness**: `improveSet`, `proximalObj`,
  `IsParetoCompleteOn`, `isParetoCompleteOn_of_exists_le`.
- **Repaired solvability**: `exists_isWeaklyEfficient_proximalObj_of_finiteDimensional`,
  `exists_isWeaklyEfficient_proximalObj_of_pos_of_finiteDimensional`,
  `exists_isWeaklyEfficient_proximalObj_of_continuous_of_finiteDimensional`,
  `exists_isWeaklyEfficient_proximalObj_of_quasiconvex_coord`,
  `exists_isWeaklyEfficient_proximalObj_of_quasiconvex`.
- **Asymptotic regularity**: `mul_norm_sub_sq_le_norm_obj_sub`,
  `tendsto_norm_sub_zero_of_proximal_seq`, `tendsto_norm_sub_zero_of_proximal_seq_of_pos`.

## Source correspondence

- `main.tex` lines 131–137 (`\label{exp}`): `expObj`, `isWeaklyEfficient_expObj_iff`,
  `weakParetoSet_expObj`.
- `main.tex` lines 237–254, 278 (`\label{lema3.1}`): `ineqConstraintSet`, `maxPenalizedObj`,
  `maxPenalizedObj_pos_of_isWeaklyEfficient`, `maxPenalizedObj_self_eq`,
  `lipschitzOnWith_maxPenalizedObj`.
- `main.tex` lines 362–390, 472–478 (Section 3.1 & Section 4): `improveSet`, `proximalObj`,
  `IsParetoCompleteOn`, `exists_isWeaklyEfficient_proximalObj_of_finiteDimensional`,
  `exists_isWeaklyEfficient_proximalObj_of_quasiconvex`.
- `main.tex` lines 490–508 (`\label{ass}`, `\label{eq.18}`): `mul_norm_sub_sq_le_norm_obj_sub`,
  `tendsto_norm_sub_zero_of_proximal_seq`, `tendsto_norm_sub_zero_of_proximal_seq_of_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Bornology Filter Function Metric Set Topology Multiobjective
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Exponential objective rescaling -/

section ExponentialRescaling
variable {U ι : Type*}

/-- Coordinatewise exponential rescaling `e^{F(x)} := fun i ↦ Real.exp (F x i)`. -/
noncomputable def expObj (F : U → ι → ℝ) (x : U) (i : ι) : ℝ := Real.exp (F x i)
theorem expObj_def (F : U → ι → ℝ) (x : U) (i : ι) : expObj F x i = Real.exp (F x i) := rfl
@[simp, grind =]
theorem expObj_apply (F : U → ι → ℝ) (x : U) (i : ι) : expObj F x i = Real.exp (F x i) := rfl

/-- Every coordinate of `expObj F x` is strictly positive. -/
theorem expObj_pos (F : U → ι → ℝ) (x : U) (i : ι) : 0 < expObj F x i := Real.exp_pos (F x i)

/-- Strict coordinatewise positivity `0 ≺ expObj F x`. -/
theorem stronglyDominates_zero_expObj (F : U → ι → ℝ) (x : U) :
    StronglyDominates 0 (expObj F x) := fun i ↦ expObj_pos F x i

/-- `expObj F x` strongly dominates `expObj F y` iff `F x` strongly dominates `F y`. -/
@[grind =]
theorem stronglyDominates_expObj_iff {F : U → ι → ℝ} {x y : U} :
    StronglyDominates (expObj F x) (expObj F y) ↔ StronglyDominates (F x) (F y) := by
  simp only [stronglyDominates_iff, expObj_apply, Real.exp_lt_exp]
@[simp, grind =]
theorem expObj_le_iff {F : U → ι → ℝ} {x y : U} : expObj F x ≤ expObj F y ↔ F x ≤ F y := by
  simp only [Pi.le_def, expObj_apply, Real.exp_le_exp]
/-- `xStar` is weakly Pareto efficient for `expObj F` on `Ω` iff it is for `F`. -/
@[grind =]
theorem isWeaklyEfficient_expObj_iff {Ω : Set U} {F : U → ι → ℝ} {xStar : U} :
    IsWeaklyEfficient Ω (expObj F) xStar ↔ IsWeaklyEfficient Ω F xStar := by
  simp only [isWeaklyEfficient_iff, stronglyDominates_expObj_iff]

/-- `F` and `expObj F` have identical weak Pareto sets on any feasible set `Ω`. -/
@[simp, grind =]
theorem weakParetoSet_expObj (Ω : Set U) (F : U → ι → ℝ) :
    weakParetoSet Ω (expObj F) = weakParetoSet Ω F := by
  ext x; simp only [mem_weakParetoSet_iff, isWeaklyEfficient_expObj_iff]

/-- `xStar` is Pareto efficient for `expObj F` on `Ω` iff it is for `F`. -/
@[grind =]
theorem isEfficient_expObj_iff {Ω : Set U} {F : U → ι → ℝ} {xStar : U} :
    IsEfficient Ω (expObj F) xStar ↔ IsEfficient Ω F xStar := by
  simp only [isEfficient_iff_forall_lt, expObj_apply, Real.exp_le_exp, Real.exp_lt_exp]

/-- `F` and `expObj F` have identical Pareto sets on any feasible set `Ω`. -/
@[simp, grind =]
theorem paretoSet_expObj (Ω : Set U) (F : U → ι → ℝ) :
    paretoSet Ω (expObj F) = paretoSet Ω F := by
  ext x; simp only [mem_paretoSet_iff, isEfficient_expObj_iff]
end ExponentialRescaling

/-! ### 2. Max-penalized positivity lemma and Lipschitz inheritance -/

section MaxPenalized

section Defs

variable {U ι κ : Type*}

/-- Inequality-constrained feasible subset `{x ∈ C | ∀ j, g j x ≤ 0}` inside a base set `C`. -/
def ineqConstraintSet (C : Set U) (g : κ → U → ℝ) : Set U := {x ∈ C | ∀ j, g j x ≤ 0}
theorem ineqConstraintSet_def (C : Set U) (g : κ → U → ℝ) :
    ineqConstraintSet C g = {x ∈ C | ∀ j, g j x ≤ 0} := rfl
@[simp, grind =]
theorem mem_ineqConstraintSet_iff {C : Set U} {g : κ → U → ℝ} {x : U} :
    x ∈ ineqConstraintSet C g ↔ x ∈ C ∧ ∀ j, g j x ≤ 0 := Iff.rfl

/-- Every point of `ineqConstraintSet C g` belongs to `C`. -/
theorem ineqConstraintSet_subset (C : Set U) (g : κ → U → ℝ) : ineqConstraintSet C g ⊆ C :=
  fun _ hx ↦ hx.1

/-- Branch family `ι ⊕ κ → ℝ` (`Sum.inl i ↦ F x i - F xStar i + ε`, `Sum.inr j ↦ g j x`). -/
def maxPenalizedTerm (F : U → ι → ℝ) (g : κ → U → ℝ) (xStar : U) (ε : ℝ) (x : U) : ι ⊕ κ → ℝ
  | Sum.inl i => F x i - F xStar i + ε
  | Sum.inr j => g j x
theorem maxPenalizedTerm_def (F : U → ι → ℝ) (g : κ → U → ℝ) (xStar : U) (ε : ℝ) (x : U)
    (s : ι ⊕ κ) : maxPenalizedTerm F g xStar ε x s =
      Sum.elim (fun i ↦ F x i - F xStar i + ε) (fun j ↦ g j x) s := by cases s <;> rfl
@[simp, grind =]
theorem maxPenalizedTerm_inl (F : U → ι → ℝ) (g : κ → U → ℝ) (xStar : U) (ε : ℝ) (x : U)
    (i : ι) : maxPenalizedTerm F g xStar ε x (Sum.inl i) = F x i - F xStar i + ε := rfl
@[simp, grind =]
theorem maxPenalizedTerm_inr (F : U → ι → ℝ) (g : κ → U → ℝ) (xStar : U) (ε : ℝ) (x : U)
    (j : κ) : maxPenalizedTerm F g xStar ε x (Sum.inr j) = g j x := rfl
end Defs

section Fintype
variable {U ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]

/-- Exact max-penalized scalarization `F_ε(x) := max_{ι ⊕ κ} maxPenalizedTerm F g xStar ε x`. -/
noncomputable def maxPenalizedObj (F : U → ι → ℝ) (g : κ → U → ℝ) (xStar : U) (ε : ℝ) (x : U) :
    ℝ := Finset.univ.sup' Finset.univ_nonempty (maxPenalizedTerm F g xStar ε x)
theorem maxPenalizedObj_def (F : U → ι → ℝ) (g : κ → U → ℝ) (xStar : U) (ε : ℝ) (x : U) :
    maxPenalizedObj F g xStar ε x =
      Finset.univ.sup' Finset.univ_nonempty (maxPenalizedTerm F g xStar ε x) := rfl

/-- Upper bound `F x i - F xStar i + ε ≤ maxPenalizedObj F g xStar ε x`. -/
theorem le_maxPenalizedObj_left (F : U → ι → ℝ) (g : κ → U → ℝ) (xStar : U) (ε : ℝ) (x : U)
    (i : ι) : F x i - F xStar i + ε ≤ maxPenalizedObj F g xStar ε x :=
  Finset.le_sup' (maxPenalizedTerm F g xStar ε x) (Finset.mem_univ (Sum.inl i))

/-- Upper bound `g j x ≤ maxPenalizedObj F g xStar ε x`. -/
theorem le_maxPenalizedObj_right (F : U → ι → ℝ) (g : κ → U → ℝ) (xStar : U) (ε : ℝ) (x : U)
    (j : κ) : g j x ≤ maxPenalizedObj F g xStar ε x :=
  Finset.le_sup' (maxPenalizedTerm F g xStar ε x) (Finset.mem_univ (Sum.inr j))

@[simp, grind =]
theorem maxPenalizedObj_le_iff {F : U → ι → ℝ} {g : κ → U → ℝ} {xStar : U} {ε : ℝ} {x : U}
    {c : ℝ} : maxPenalizedObj F g xStar ε x ≤ c ↔
      (∀ i, F x i - F xStar i + ε ≤ c) ∧ (∀ j, g j x ≤ c) := by
  simp only [maxPenalizedObj_def, Finset.sup'_le_iff, Finset.mem_univ, forall_const, Sum.forall,
    maxPenalizedTerm_inl, maxPenalizedTerm_inr]

/-- **Strict positivity of `maxPenalizedObj`**: if `xStar` is weakly Pareto efficient for `F` on
`ineqConstraintSet C g` and `0 < ε`, then `0 < maxPenalizedObj F g xStar ε x` for all `x ∈ C`. -/
theorem maxPenalizedObj_pos_of_isWeaklyEfficient {C : Set U} {F : U → ι → ℝ} {g : κ → U → ℝ}
    {xStar : U} {ε : ℝ} (hW : IsWeaklyEfficient (ineqConstraintSet C g) F xStar) (hε : 0 < ε)
    {x : U} (hxC : x ∈ C) : 0 < maxPenalizedObj F g xStar ε x := by
  by_contra! hle
  obtain ⟨hobj, hcon⟩ := maxPenalizedObj_le_iff.mp hle
  exact hW.not_stronglyDominates ⟨hxC, hcon⟩ fun i ↦ by linarith [hobj i]

/-- If `xStar ∈ ineqConstraintSet C g` and `0 ≤ ε`, then `maxPenalizedObj F g xStar ε xStar = ε`. -/
theorem maxPenalizedObj_self_eq {C : Set U} {F : U → ι → ℝ} {g : κ → U → ℝ} {xStar : U} {ε : ℝ}
    (hxStar : xStar ∈ ineqConstraintSet C g) (hε : 0 ≤ ε) :
    maxPenalizedObj F g xStar ε xStar = ε :=
  le_antisymm (maxPenalizedObj_le_iff.mpr ⟨fun _ ↦ by linarith, fun j ↦ (hxStar.2 j).trans hε⟩)
    (by linarith [le_maxPenalizedObj_left F g xStar ε xStar (Classical.arbitrary ι)])

end Fintype

/-- `Fin m` / `Fin p` specialization of `maxPenalizedObj_pos_of_isWeaklyEfficient`
for `[NeZero m]`. -/
theorem maxPenalizedObj_pos_of_isWeaklyEfficient_fin {U : Type*} {m p : ℕ} [NeZero m]
    {C : Set U} {F : U → Fin m → ℝ} {g : Fin p → U → ℝ} {xStar : U} {ε : ℝ}
    (hW : IsWeaklyEfficient (ineqConstraintSet C g) F xStar) (hε : 0 < ε) {x : U} (hxC : x ∈ C) :
    0 < maxPenalizedObj F g xStar ε x :=
  maxPenalizedObj_pos_of_isWeaklyEfficient hW hε hxC

section Lipschitz

variable {E ι κ : Type*} [PseudoMetricSpace E] [Fintype ι] [Nonempty ι] [Fintype κ]

private lemma maxPenalizedObj_le_add_mul_dist {F : E → ι → ℝ} {g : κ → E → ℝ} (xStar : E)
    (ε : ℝ) {K : ℝ≥0} {s : Set E} (hF : ∀ i, LipschitzOnWith K (fun x ↦ F x i) s)
    (hg : ∀ j, LipschitzOnWith K (g j) s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    maxPenalizedObj F g xStar ε x ≤ maxPenalizedObj F g xStar ε y + K * dist x y := by
  rw [maxPenalizedObj_le_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hd := (lipschitzOnWith_iff_dist_le_mul.mp (hF i)) x hx y hy
    rw [Real.dist_eq] at hd
    linarith [(le_abs_self _).trans hd, le_maxPenalizedObj_left F g xStar ε y i]
  · have hd := (lipschitzOnWith_iff_dist_le_mul.mp (hg j)) x hx y hy
    rw [Real.dist_eq] at hd
    linarith [(le_abs_self _).trans hd, le_maxPenalizedObj_right F g xStar ε y j]

/-- **Lipschitz inheritance on `s` for `maxPenalizedObj`**: if every `F · i` and every `g j` is
`K`-Lipschitz on `s`, then `maxPenalizedObj F g xStar ε` is `K`-Lipschitz on `s`. -/
theorem lipschitzOnWith_maxPenalizedObj {F : E → ι → ℝ} {g : κ → E → ℝ} {xStar : E} {ε : ℝ}
    {K : ℝ≥0} {s : Set E} (hF : ∀ i, LipschitzOnWith K (fun x ↦ F x i) s)
    (hg : ∀ j, LipschitzOnWith K (g j) s) : LipschitzOnWith K (maxPenalizedObj F g xStar ε) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, abs_sub_le_iff]
  have hxy := maxPenalizedObj_le_add_mul_dist xStar ε hF hg hx hy
  have hyx := maxPenalizedObj_le_add_mul_dist xStar ε hF hg hy hx
  rw [dist_comm y x] at hyx
  exact ⟨by linarith, by linarith⟩

/-- Global `LipschitzWith K` inheritance for `maxPenalizedObj`. -/
theorem lipschitzWith_maxPenalizedObj {F : E → ι → ℝ} {g : κ → E → ℝ} {xStar : E} {ε : ℝ}
    {K : ℝ≥0} (hF : ∀ i, LipschitzWith K (fun x ↦ F x i)) (hg : ∀ j, LipschitzWith K (g j)) :
    LipschitzWith K (maxPenalizedObj F g xStar ε) :=
  lipschitzOnWith_univ.mp (lipschitzOnWith_maxPenalizedObj
    (fun i ↦ (hF i).lipschitzOnWith) (fun j ↦ (hg j).lipschitzOnWith))

end Lipschitz

end MaxPenalized

/-! ### 3. Vectorial proximal subproblem and `ℝ^m_+`-completeness -/

section ProximalDefs

section SetDefs

variable {U ι : Type*}

/-- Vectorial improvement set `Ω_k := {x ∈ Ω | F x ≤ F xk}` relative to an anchor `xk`. -/
def improveSet (Ω : Set U) (F : U → ι → ℝ) (xk : U) : Set U := {x ∈ Ω | F x ≤ F xk}
theorem improveSet_def (Ω : Set U) (F : U → ι → ℝ) (xk : U) :
    improveSet Ω F xk = {x ∈ Ω | F x ≤ F xk} := rfl
@[simp, grind =]
theorem mem_improveSet_iff {Ω : Set U} {F : U → ι → ℝ} {xk x : U} :
    x ∈ improveSet Ω F xk ↔ x ∈ Ω ∧ F x ≤ F xk := Iff.rfl

/-- Every element of `improveSet Ω F xk` belongs to `Ω`. -/
theorem improveSet_subset (Ω : Set U) (F : U → ι → ℝ) (xk : U) : improveSet Ω F xk ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- Any feasible anchor `xk ∈ Ω` belongs to `improveSet Ω F xk`. -/
theorem self_mem_improveSet {Ω : Set U} (F : U → ι → ℝ) {xk : U} (hxk : xk ∈ Ω) :
    xk ∈ improveSet Ω F xk := ⟨hxk, le_rfl⟩

/-- Monotonicity of `improveSet`: `xNext ∈ improveSet Ω F xk` implies
`improveSet Ω F xNext ⊆ improveSet Ω F xk`. -/
theorem improveSet_anti_of_mem {Ω : Set U} {F : U → ι → ℝ} {xNext xk : U}
    (hmem : xNext ∈ improveSet Ω F xk) : improveSet Ω F xNext ⊆ improveSet Ω F xk :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans hmem.2⟩

/-- `ℝ^ι_+`-completeness of `F` on `Ω` from `x0`: every `F`-nonincreasing sequence `a` in `Ω` with
`a 0 = x0` admits `xBar ∈ Ω` satisfying `∀ k, F xBar ≤ F (a k)`. -/
def IsParetoCompleteOn (Ω : Set U) (F : U → ι → ℝ) (x0 : U) : Prop :=
  ∀ a : ℕ → U, a 0 = x0 → (∀ k, a k ∈ Ω) → (∀ k, F (a (k + 1)) ≤ F (a k)) →
    ∃ xBar ∈ Ω, ∀ k, F xBar ≤ F (a k)
theorem isParetoCompleteOn_def (Ω : Set U) (F : U → ι → ℝ) (x0 : U) :
    IsParetoCompleteOn Ω F x0 = (∀ a : ℕ → U, a 0 = x0 → (∀ k, a k ∈ Ω) →
      (∀ k, F (a (k + 1)) ≤ F (a k)) → ∃ xBar ∈ Ω, ∀ k, F xBar ≤ F (a k)) := rfl
@[simp, grind =]
theorem isParetoCompleteOn_iff {Ω : Set U} {F : U → ι → ℝ} {x0 : U} :
    IsParetoCompleteOn Ω F x0 ↔ ∀ a : ℕ → U, a 0 = x0 → (∀ k, a k ∈ Ω) →
      (∀ k, F (a (k + 1)) ≤ F (a k)) → ∃ xBar ∈ Ω, ∀ k, F xBar ≤ F (a k) := Iff.rfl

/-- Unconstrained `IsParetoCompleteOn Set.univ F x0` characterization. -/
theorem isParetoCompleteOn_univ_iff {F : U → ι → ℝ} {x0 : U} :
    IsParetoCompleteOn Set.univ F x0 ↔
      ∀ a : ℕ → U, a 0 = x0 → (∀ k, F (a (k + 1)) ≤ F (a k)) →
        ∃ xBar, ∀ k, F xBar ≤ F (a k) := by
  simp only [isParetoCompleteOn_iff, mem_univ, forall_const, true_and]

/-- Any global Pareto lower bound `xBar ∈ Ω` implies `IsParetoCompleteOn Ω F x0`. -/
theorem isParetoCompleteOn_of_exists_le {Ω : Set U} {F : U → ι → ℝ} (x0 : U) {xBar : U}
    (hxBar : xBar ∈ Ω) (hle : ∀ x ∈ Ω, F xBar ≤ F x) : IsParetoCompleteOn Ω F x0 :=
  fun a _ ha _ ↦ ⟨xBar, hxBar, fun k ↦ hle (a k) (ha k)⟩
end SetDefs

section NormDefs
variable {H ι : Type*} [SeminormedAddCommGroup H]

/-- Vectorial proximal regularization `F_k(x)_i := F x i + (lam / 2) * ‖x - xk‖ ^ 2 * eps i`. -/
noncomputable def proximalObj (F : H → ι → ℝ) (xk : H) (lam : ℝ) (eps : ι → ℝ) (x : H) (i : ι) :
    ℝ := F x i + (lam / 2) * ‖x - xk‖ ^ 2 * eps i
theorem proximalObj_def (F : H → ι → ℝ) (xk : H) (lam : ℝ) (eps : ι → ℝ) (x : H) (i : ι) :
    proximalObj F xk lam eps x i = F x i + (lam / 2) * ‖x - xk‖ ^ 2 * eps i := rfl
@[simp, grind =]
theorem proximalObj_apply (F : H → ι → ℝ) (xk : H) (lam : ℝ) (eps : ι → ℝ) (x : H) (i : ι) :
    proximalObj F xk lam eps x i = F x i + (lam / 2) * ‖x - xk‖ ^ 2 * eps i := rfl

/-- At `x = xk`, `proximalObj F xk lam eps xk i = F xk i`. -/
@[grind =]
theorem proximalObj_self (F : H → ι → ℝ) (xk : H) (lam : ℝ) (eps : ι → ℝ) (i : ι) :
    proximalObj F xk lam eps xk i = F xk i := by
  simp only [proximalObj_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]

/-- Strict positivity of `proximalObj` when `0 < F x i`, `0 ≤ lam`, and `0 ≤ eps i`. -/
theorem proximalObj_pos_of_pos {F : H → ι → ℝ} {xk : H} {lam : ℝ} {eps : ι → ℝ} {x : H} {i : ι}
    (hF : 0 < F x i) (hlam : 0 ≤ lam) (heps : 0 ≤ eps i) : 0 < proximalObj F xk lam eps x i := by
  rw [proximalObj_apply]
  have hterm : 0 ≤ (lam / 2) * ‖x - xk‖ ^ 2 * eps i := by positivity
  linarith

end NormDefs

end ProximalDefs

/-! ### 4. Repaired well-definedness of the vectorial proximal subproblem -/

section ProximalExistence

private lemma isWeaklyEfficient_proximalObj_of_isMinOn_sublevel {H ι : Type*}
    [SeminormedAddCommGroup H] {S : Set H} {F : H → ι → ℝ} {xk xNext : H} {lam : ℝ}
    {eps : ι → ℝ} {i₀ : ι} (hxNext : xNext ∈ {x ∈ S | proximalObj F xk lam eps x i₀ ≤ F xk i₀})
    (hmin : IsMinOn (fun x ↦ proximalObj F xk lam eps x i₀)
      {x ∈ S | proximalObj F xk lam eps x i₀ ≤ F xk i₀} xNext) :
    IsWeaklyEfficient S (proximalObj F xk lam eps) xNext :=
  ⟨hxNext.1, fun _ hy hdom ↦ not_lt_of_ge (hmin ⟨hy, (hdom i₀).le.trans hxNext.2⟩) (hdom i₀)⟩

private lemma sublevel_proximalObj_subset_closedBall {H ι : Type*} [SeminormedAddCommGroup H]
    {S : Set H} {F : H → ι → ℝ} {xk : H} {lam B : ℝ} {eps : ι → ℝ} {i₀ : ι}
    (hB : ∀ x ∈ S, B ≤ F x i₀) (hlam : 0 < lam) (heps : 0 < eps i₀) :
    {x ∈ S | proximalObj F xk lam eps x i₀ ≤ F xk i₀} ⊆
      closedBall xk (Real.sqrt (max 0 (2 * (F xk i₀ - B) / (lam * eps i₀)))) := by
  intro x ⟨hxS, hx_le⟩
  rw [mem_closedBall, dist_eq_norm]
  rw [proximalObj_apply] at hx_le
  have hmul_le : ‖x - xk‖ ^ 2 * (lam * eps i₀) ≤ 2 * (F xk i₀ - B) := by linarith [hB x hxS]
  exact Real.le_sqrt_of_sq_le
    (((le_div_iff₀ (mul_pos hlam heps)).mpr hmul_le).trans (le_max_right _ _))

private lemma isClosed_improveSet_of_lsc {H ι : Type*} [TopologicalSpace H] {Ω : Set H}
    {F : H → ι → ℝ} (hΩ : IsClosed Ω) (hF : ∀ i, LowerSemicontinuous (fun x ↦ F x i)) (xk : H) :
    IsClosed (improveSet Ω F xk) := by
  have heq : improveSet Ω F xk = Ω ∩ ⋂ i, {x : H | F x i ≤ F xk i} := by
    ext x; simp only [mem_improveSet_iff, Pi.le_def, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact hΩ.inter (isClosed_iInter fun i ↦ (lowerSemicontinuous_iff_isClosed_preimage.mp (hF i)) _)

private lemma continuous_quad_penalty {H : Type*} [SeminormedAddCommGroup H] (xk : H)
    (lam e : ℝ) : Continuous (fun x : H ↦ (lam / 2) * ‖x - xk‖ ^ 2 * e) :=
  ((continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2)).mul continuous_const)

private lemma quasiconvexOn_quad_penalty {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (xk : H) {lam e : ℝ} (hlam : 0 < lam) (he : 0 < e) :
    QuasiconvexOn ℝ univ (fun x : H ↦ (lam / 2) * ‖x - xk‖ ^ 2 * e) := by
  intro c; by_cases hc : c < 0
  · have heq : {x ∈ (univ : Set H) | (lam / 2) * ‖x - xk‖ ^ 2 * e ≤ c} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_univ, true_and, mem_empty_iff_false, iff_false, not_le]
      have hnn : 0 ≤ (lam / 2) * ‖x - xk‖ ^ 2 * e := by positivity
      linarith
    rw [heq]; exact convex_empty
  · push Not at hc; set α : ℝ := (lam / 2) * e; have hα : 0 < α := by positivity
    have heq : {x ∈ (univ : Set H) | (lam / 2) * ‖x - xk‖ ^ 2 * e ≤ c} =
        closedBall xk (Real.sqrt (c / α)) := by
      ext x; simp only [mem_ofPred_eq, mem_univ, true_and, mem_closedBall, dist_eq_norm]
      have hmul : (lam / 2) * ‖x - xk‖ ^ 2 * e = ‖x - xk‖ ^ 2 * α := by dsimp [α]; ring
      rw [hmul, ← le_div_iff₀ hα]
      exact ⟨Real.le_sqrt_of_sq_le, fun h ↦ by
        rw [← Real.sq_sqrt (div_nonneg hc hα.le)]; exact pow_le_pow_left₀ (norm_nonneg _) h 2⟩
    rw [heq]; exact convex_closedBall xk _

section FiniteDimensional

variable {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Finite-dimensional well-definedness of the vectorial proximal subproblem**: if `Ω` is closed,
`xk ∈ Ω`, each coordinate `F · i` is lower semicontinuous, `0 < lam`, and some coordinate `i₀` is
bounded below on `improveSet Ω F xk` with `0 < eps i₀`, then `proximalObj F xk lam eps` admits a
weak Pareto minimizer on `improveSet Ω F xk`. -/
theorem exists_isWeaklyEfficient_proximalObj_of_finiteDimensional {Ω : Set H} {F : H → ι → ℝ}
    {xk : H} {lam : ℝ} {eps : ι → ℝ} (hΩ : IsClosed Ω) (hxk : xk ∈ Ω)
    (hF : ∀ i, LowerSemicontinuous (fun x ↦ F x i)) (hlam : 0 < lam)
    (hcoord : ∃ i₀ : ι, (∃ B : ℝ, ∀ x ∈ improveSet Ω F xk, B ≤ F x i₀) ∧ 0 < eps i₀) :
    ∃ xNext : H, IsWeaklyEfficient (improveSet Ω F xk) (proximalObj F xk lam eps) xNext := by
  obtain ⟨i₀, ⟨B, hB⟩, heps⟩ := hcoord
  set S₀ : Set H := {x ∈ improveSet Ω F xk | proximalObj F xk lam eps x i₀ ≤ F xk i₀}
  have hxk_mem : xk ∈ S₀ := ⟨self_mem_improveSet F hxk, by rw [proximalObj_self]⟩
  have hlsc_prox : LowerSemicontinuous (fun x ↦ proximalObj F xk lam eps x i₀) :=
    (hF i₀).add (continuous_quad_penalty xk lam (eps i₀)).lowerSemicontinuous
  have hS₀_closed : IsClosed S₀ := (isClosed_improveSet_of_lsc hΩ hF xk).inter
    ((lowerSemicontinuous_iff_isClosed_preimage.mp hlsc_prox) (F xk i₀))
  have hS₀_compact : IsCompact S₀ := (isCompact_closedBall xk _).of_isClosed_subset hS₀_closed
    (sublevel_proximalObj_subset_closedBall hB hlam heps)
  obtain ⟨xNext, hxNext, hmin⟩ :=
    (hlsc_prox.lowerSemicontinuousOn S₀).exists_isMinOn ⟨xk, hxk_mem⟩ hS₀_compact
  exact ⟨xNext, isWeaklyEfficient_proximalObj_of_isMinOn_sublevel hxNext hmin⟩

/-- Positive-objective specialization of `exists_isWeaklyEfficient_proximalObj_of_finiteDimensional`
for `[Nonempty ι]`, `∀ x i, 0 < F x i`, and `∀ i, 0 < eps i`. -/
theorem exists_isWeaklyEfficient_proximalObj_of_pos_of_finiteDimensional [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {xk : H} {lam : ℝ} {eps : ι → ℝ} (hΩ : IsClosed Ω) (hxk : xk ∈ Ω)
    (hF : ∀ i, LowerSemicontinuous (fun x ↦ F x i)) (hpos : ∀ x i, 0 < F x i) (hlam : 0 < lam)
    (heps : ∀ i, 0 < eps i) :
    ∃ xNext : H, IsWeaklyEfficient (improveSet Ω F xk) (proximalObj F xk lam eps) xNext :=
  exists_isWeaklyEfficient_proximalObj_of_finiteDimensional hΩ hxk hF hlam
    ⟨Classical.arbitrary ι, ⟨0, fun x _ ↦ (hpos x _).le⟩, heps _⟩

/-- Continuous-objective specialization of
`exists_isWeaklyEfficient_proximalObj_of_pos_of_finiteDimensional`. -/
theorem exists_isWeaklyEfficient_proximalObj_of_continuous_of_finiteDimensional [Nonempty ι]
    {Ω : Set H} {F : H → ι → ℝ} {xk : H} {lam : ℝ} {eps : ι → ℝ} (hΩ : IsClosed Ω) (hxk : xk ∈ Ω)
    (hF : ∀ i, Continuous (fun x ↦ F x i)) (hpos : ∀ x i, 0 < F x i) (hlam : 0 < lam)
    (heps : ∀ i, 0 < eps i) :
    ∃ xNext : H, IsWeaklyEfficient (improveSet Ω F xk) (proximalObj F xk lam eps) xNext :=
  exists_isWeaklyEfficient_proximalObj_of_pos_of_finiteDimensional hΩ hxk
    (fun i ↦ (hF i).lowerSemicontinuous) hpos hlam heps

end FiniteDimensional

section HilbertQuasiconvex

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Infinite-dimensional Hilbert well-definedness under quasiconvex lower semicontinuous
objectives (coordinate-bounded form)**: in a complete real inner product space `H`, if `Ω` is
closed and convex, `xk ∈ Ω`, every coordinate `F · i` is lower semicontinuous with convex sublevel
sets, `0 < lam`, and some coordinate `i₀` is bounded below on `improveSet Ω F xk` with
`0 < eps i₀`, then `proximalObj F xk lam eps` admits a weak Pareto minimizer on
`improveSet Ω F xk`. -/
theorem exists_isWeaklyEfficient_proximalObj_of_quasiconvex_coord {Ω : Set H} {F : H → ι → ℝ}
    {xk : H} {lam : ℝ} {eps : ι → ℝ} (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hxk : xk ∈ Ω) (hF_lsc : ∀ i, LowerSemicontinuous (fun x ↦ F x i))
    (hF_qc : ∀ i c, Convex ℝ {x : H | F x i ≤ c}) (hlam : 0 < lam)
    (hcoord : ∃ i₀ : ι, (∃ B : ℝ, ∀ x ∈ improveSet Ω F xk, B ≤ F x i₀) ∧ 0 < eps i₀) :
    ∃ xNext : H, IsWeaklyEfficient (improveSet Ω F xk) (proximalObj F xk lam eps) xNext := by
  obtain ⟨i₀, ⟨B, hB⟩, heps⟩ := hcoord
  set Ωk : Set H := improveSet Ω F xk
  set S₀ : Set H := {x ∈ Ωk | proximalObj F xk lam eps x i₀ ≤ F xk i₀}
  have hΩk_closed : IsClosed Ωk := isClosed_improveSet_of_lsc hΩ_closed hF_lsc xk
  have hΩk_conv : Convex ℝ Ωk := by
    have heq : Ωk = Ω ∩ ⋂ i, {x : H | F x i ≤ F xk i} := by
      ext x
      simp only [Ωk, mem_improveSet_iff, Pi.le_def, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [heq]; exact hΩ_conv.inter (convex_iInter fun i ↦ hF_qc i (F xk i))
  have hΩk_wclosed : IsClosed (toWeakSpace ℝ H '' Ωk) := by
    rw [← hΩk_closed.closure_eq, hΩk_conv.toWeakSpace_closure ℝ]; exact isClosed_closure
  have hF_qc_univ : QuasiconvexOn ℝ univ (fun x ↦ F x i₀) := fun c ↦ by
    simpa only [mem_univ, true_and] using hF_qc i₀ c
  have hw_F : LowerSemicontinuous (fun u : WeakSpace ℝ H ↦ F ((toWeakSpace ℝ H).symm u) i₀) :=
    hF_qc_univ.lowerSemicontinuous_comp_toWeakSpace_symm (hF_lsc i₀)
  have hw_pen : LowerSemicontinuous
      (fun u : WeakSpace ℝ H ↦ (lam / 2) * ‖(toWeakSpace ℝ H).symm u - xk‖ ^ 2 * eps i₀) :=
    (quasiconvexOn_quad_penalty xk hlam heps).lowerSemicontinuous_comp_toWeakSpace_symm
      (continuous_quad_penalty xk lam (eps i₀)).lowerSemicontinuous
  let φ : WeakSpace ℝ H → ℝ := fun u ↦ proximalObj F xk lam eps ((toWeakSpace ℝ H).symm u) i₀
  have hw_φ : LowerSemicontinuous φ := hw_F.add hw_pen
  have himg_eq : toWeakSpace ℝ H '' S₀ =
      (toWeakSpace ℝ H '' Ωk) ∩ {u : WeakSpace ℝ H | φ u ≤ F xk i₀} := by
    ext u; refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hxΩk, hxle⟩, rfl⟩; refine ⟨mem_image_of_mem _ hxΩk, ?_⟩
      rw [mem_ofPred_eq]; simpa only [φ, LinearEquiv.symm_apply_apply] using hxle
    · rintro ⟨⟨x, hxΩk, rfl⟩, hule⟩; rw [mem_ofPred_eq] at hule
      exact ⟨x, ⟨hxΩk, by simpa only [φ, LinearEquiv.symm_apply_apply] using hule⟩, rfl⟩
  have hS₀_wclosed : IsClosed (toWeakSpace ℝ H '' S₀) := by
    rw [himg_eq]
    exact hΩk_wclosed.inter ((lowerSemicontinuous_iff_isClosed_preimage.mp hw_φ) (F xk i₀))
  set R : ℝ := Real.sqrt (max 0 (2 * (F xk i₀ - B) / (lam * eps i₀)))
  have hball_wcompact : IsCompact (closure (toWeakSpace ℝ H '' closedBall xk R)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace isBounded_closedBall
  have hS₀_wcompact : IsCompact (toWeakSpace ℝ H '' S₀) :=
    hball_wcompact.of_isClosed_subset hS₀_wclosed
      ((image_mono (sublevel_proximalObj_subset_closedBall hB hlam heps)).trans subset_closure)
  have hxk_S₀ : toWeakSpace ℝ H xk ∈ toWeakSpace ℝ H '' S₀ :=
    mem_image_of_mem _ ⟨self_mem_improveSet F hxk, by rw [proximalObj_self]⟩
  obtain ⟨uNext, ⟨xNext, hxNext, rfl⟩, hmin_w⟩ :=
    (hw_φ.lowerSemicontinuousOn _).exists_isMinOn ⟨toWeakSpace ℝ H xk, hxk_S₀⟩ hS₀_wcompact
  have hmin : IsMinOn (fun x ↦ proximalObj F xk lam eps x i₀) S₀ xNext := by
    rw [isMinOn_iff] at hmin_w ⊢; intro y hy
    simpa only [φ, LinearEquiv.symm_apply_apply] using
      hmin_w _ (mem_image_of_mem (toWeakSpace ℝ H) hy)
  exact ⟨xNext, isWeaklyEfficient_proximalObj_of_isMinOn_sublevel hxNext hmin⟩

/-- **Infinite-dimensional Hilbert well-definedness under quasiconvex lower semicontinuous
nonnegative objectives**: in a complete real inner product space `H` with `[Nonempty ι]`, if `Ω` is
closed and convex, `xk ∈ Ω`, each coordinate `F · i` is lower semicontinuous, quasiconvex, and
nonnegative on `Ω`, `0 < lam`, and `∀ i, 0 < eps i`, then `proximalObj F xk lam eps` admits a weak
Pareto minimizer on `improveSet Ω F xk`. -/
theorem exists_isWeaklyEfficient_proximalObj_of_quasiconvex [Nonempty ι] {Ω : Set H}
    {F : H → ι → ℝ} {xk : H} {lam : ℝ} {eps : ι → ℝ} (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (hxk : xk ∈ Ω) (hF_lsc : ∀ i, LowerSemicontinuous (fun x ↦ F x i))
    (hF_qc : ∀ i c, Convex ℝ {x : H | F x i ≤ c}) (hF_nonneg : ∀ x ∈ Ω, ∀ i, 0 ≤ F x i)
    (hlam : 0 < lam) (heps : ∀ i, 0 < eps i) :
    ∃ xNext : H, IsWeaklyEfficient (improveSet Ω F xk) (proximalObj F xk lam eps) xNext :=
  exists_isWeaklyEfficient_proximalObj_of_quasiconvex_coord hΩ_closed hΩ_conv hxk hF_lsc hF_qc hlam
    ⟨Classical.arbitrary ι, ⟨0, fun x hx ↦ hF_nonneg x hx.1 _⟩, heps _⟩

end HilbertQuasiconvex

end ProximalExistence

/-! ### 5. Asymptotic regularity of proximal iterates -/

section AsymptoticRegularity

/-- **Quadratic step bound for a single exact vectorial proximal step**: if `xk ∈ Ω`, `xNext` is
weakly Pareto efficient for `proximalObj F xk lam eps` on `improveSet Ω F xk`, `0 ≤ a ≤ lam`, and
`0 ≤ c ≤ eps i` for all `i : ι`, then
`(a * c / 2) * ‖xNext - xk‖ ^ 2 ≤ Real.sqrt (∑ i, (F xk i - F xNext i) ^ 2)`. -/
theorem mul_norm_sub_sq_le_norm_obj_sub {H ι : Type*} [SeminormedAddCommGroup H] [Fintype ι]
    {Ω : Set H} {F : H → ι → ℝ} {xk xNext : H} {lam a c : ℝ} {eps : ι → ℝ} (hxk : xk ∈ Ω)
    (hW : IsWeaklyEfficient (improveSet Ω F xk) (proximalObj F xk lam eps) xNext)
    (ha : 0 ≤ a) (hlam : a ≤ lam) (hc : 0 ≤ c) (heps : ∀ i, c ≤ eps i) :
    (a * c / 2) * ‖xNext - xk‖ ^ 2 ≤ Real.sqrt (∑ i, (F xk i - F xNext i) ^ 2) := by
  obtain ⟨i₀, hi₀⟩ := (isWeaklyEfficient_iff_exists_le.mp hW).2 xk (self_mem_improveSet F hxk)
  rw [proximalObj_apply, proximalObj_self] at hi₀
  have hac_le : a * c ≤ lam * eps i₀ := mul_le_mul hlam (heps i₀) hc (ha.trans hlam)
  have hquad_le : (a * c / 2) * ‖xNext - xk‖ ^ 2 ≤ F xk i₀ - F xNext i₀ := by
    have hmul := mul_le_mul_of_nonneg_right hac_le (sq_nonneg ‖xNext - xk‖); linarith
  have hdiff_nn : 0 ≤ F xk i₀ - F xNext i₀ := le_trans (by positivity) hquad_le
  have hsq_le : (F xk i₀ - F xNext i₀) ^ 2 ≤ ∑ i, (F xk i - F xNext i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (F xk i - F xNext i)) (Finset.mem_univ i₀)
  calc (a * c / 2) * ‖xNext - xk‖ ^ 2
      ≤ F xk i₀ - F xNext i₀ := hquad_le
    _ = Real.sqrt ((F xk i₀ - F xNext i₀) ^ 2) := (Real.sqrt_sq hdiff_nn).symm
    _ ≤ Real.sqrt (∑ i, (F xk i - F xNext i) ^ 2) := Real.sqrt_le_sqrt hsq_le

/-- **Asymptotic regularity `‖x (k + 1) - x k‖ → 0` of exact vectorial proximal iterates**: if
`[Finite ι]`, `0 < a ≤ lam k`, `0 < c ≤ eps k i`, each `x (k + 1)` is weakly Pareto efficient for
`proximalObj F (x k) (lam k) (eps k)` on `improveSet Ω F (x k)`, and `F (x k) i` is bounded below
by `B`, then `Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)`. -/
theorem tendsto_norm_sub_zero_of_proximal_seq {H ι : Type*} [SeminormedAddCommGroup H] [Finite ι]
    {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {a c B : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hlam : ∀ k, a ≤ lam k) (heps : ∀ k i, c ≤ eps k i)
    (hW : ∀ k, IsWeaklyEfficient (improveSet Ω F (x k))
      (proximalObj F (x k) (lam k) (eps k)) (x (k + 1))) (hB : ∀ k i, B ≤ F (x k) i) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  classical
  cases nonempty_fintype ι
  have hmem (k : ℕ) : x (k + 1) ∈ improveSet Ω F (x k) := (hW k).mem
  have hcoord_sq (i : ι) : Tendsto (fun k ↦ (F (x k) i - F (x (k + 1)) i) ^ 2) atTop (𝓝 0) := by
    have hanti : Antitone (fun k ↦ F (x k) i) := antitone_nat_of_succ_le fun k ↦ (hmem k).2 i
    have hbdd : BddBelow (range fun k ↦ F (x k) i) := ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k i⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    have hdiff : Tendsto (fun k ↦ F (x k) i - F (x (k + 1)) i) atTop (𝓝 0) := by
      simpa only [sub_self] using hlim.sub ((tendsto_add_atTop_iff_nat 1).mpr hlim)
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hdiff.pow 2
  have hsum_s : ∀ s : Finset ι,
      Tendsto (fun k ↦ ∑ i ∈ s, (F (x k) i - F (x (k + 1)) i) ^ 2) atTop (𝓝 0) := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | cons i s _ ih => simp only [Finset.sum_cons]; simpa only [add_zero] using (hcoord_sq i).add ih
  have hsqrt_zero :
      Tendsto (fun k ↦ Real.sqrt (∑ i, (F (x k) i - F (x (k + 1)) i) ^ 2)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp (hsum_s Finset.univ)
    rw [Real.sqrt_zero] at h; exact h.congr fun _ ↦ rfl
  have hsqrt_shift := (tendsto_add_atTop_iff_nat 1).mpr hsqrt_zero
  have hac_pos : 0 < a * c / 2 := by positivity
  have hsq_shift : Tendsto (fun k ↦ ‖x (k + 2) - x (k + 1)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [zero_div] using hsqrt_shift.div_const (a * c / 2))
    rw [le_div_iff₀' hac_pos]
    exact mul_norm_sub_sq_le_norm_obj_sub (hmem k).1 (hW (k + 1)) ha.le (hlam (k + 1))
      hc.le (heps (k + 1))
  have hnorm_shift : Tendsto (fun k ↦ ‖x (k + 2) - x (k + 1)‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq_shift
    rw [Real.sqrt_zero] at h; exact h.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact (tendsto_add_atTop_iff_nat 1).mp hnorm_shift

/-- Positive-objective specialization of `tendsto_norm_sub_zero_of_proximal_seq` when
`∀ z i, 0 < F z i`. -/
theorem tendsto_norm_sub_zero_of_proximal_seq_of_pos {H ι : Type*} [SeminormedAddCommGroup H]
    [Finite ι] {Ω : Set H} {F : H → ι → ℝ} {x : ℕ → H} {lam : ℕ → ℝ} {eps : ℕ → ι → ℝ} {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hlam : ∀ k, a ≤ lam k) (heps : ∀ k i, c ≤ eps k i)
    (hW : ∀ k, IsWeaklyEfficient (improveSet Ω F (x k))
      (proximalObj F (x k) (lam k) (eps k)) (x (k + 1))) (hpos : ∀ z i, 0 < F z i) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
  tendsto_norm_sub_zero_of_proximal_seq ha hc hlam heps hW fun k i ↦ (hpos (x k) i).le

end AsymptoticRegularity

end Papers.arxiv_2403_09922
