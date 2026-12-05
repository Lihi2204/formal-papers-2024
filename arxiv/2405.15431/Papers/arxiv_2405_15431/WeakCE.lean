module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, Ş. İlker Birbil, Dick den
   Hertog, "Counterfactual Explanations for Linear Optimization", arXiv:2405.15431 (v1),
   https://arxiv.org/abs/2405.15431. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15431.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real

/-!
# Weak Counterfactual Explanations: Dual Reformulation and Structural Properties

Bilinear strong-duality reformulation (`WCEP` ↔ `WCEP'`) and structural geometry of weak
counterfactual explanations for inequality-form linear programs (`arXiv:2405.15431v1`,
Section 3.1).

## Main declarations

- `Papers.arxiv_2405_15431.exists_wcepDualFeasible_iff_wcepFeasible`,
  `Papers.arxiv_2405_15431.isWeakCE_iff_exists_wcepDualFeasible`,
  `Papers.arxiv_2405_15431.wcep_sInf_eq_wcepDual_sInf`:
  strong-duality equivalence between the bilevel weak CE formulation `WCEP` and its single-level
  bilinear reformulation `WCEP'`.
- `Papers.arxiv_2405_15431.openEx_zero_unique_optimal`,
  `Papers.arxiv_2405_15431.openEx_weakCE_set_eq_Ioc`,
  `Papers.arxiv_2405_15431.openEx_isOpen_Ioc_subspace`,
  `Papers.arxiv_2405_15431.openEx_not_isClosed_Ioc`,
  `Papers.arxiv_2405_15431.openEx_no_minimum_Ioc`:
  one-parameter example whose weak-CE parameter projection is `(0, 1]`, open in `[0, 1]` and
  lacking a minimum.
- `Papers.arxiv_2405_15431.l1Cone1_interior_unique_max`,
  `Papers.arxiv_2405_15431.l1Cone2_interior_unique_max`,
  `Papers.arxiv_2405_15431.l1Cone3_max`, `Papers.arxiv_2405_15431.l1Cone4_max`,
  `Papers.arxiv_2405_15431.l1Cones_union_eq_univ`,
  `Papers.arxiv_2405_15431.l1Shifted_weakCE_set_eq_union`,
  `Papers.arxiv_2405_15431.l1Cone3_union_l1Cone4_not_convex`:
  non-convex weak-CE objective-parameter projection on the two-dimensional $\ell_1$-ball and its
  shifted nonnegative-orthant LP form.
- `Papers.arxiv_2405_15431.l1Disconnected_literal_inter_eq`,
  `Papers.arxiv_2405_15431.l1Disconnected_literal_convex`,
  `Papers.arxiv_2405_15431.l1Disconnected_literal_isConnected`,
  `Papers.arxiv_2405_15431.l1Disconnected_repaired_not_isConnected`,
  `Papers.arxiv_2405_15431.l1Disconnected_strip_not_isConnected`:
  analysis of the disconnected-projection example, showing that $[0.5, 1.5]^2$ yields a convex
  connected intersection while $[0.5, 1.5] \times [-1.5, 1.5]$ and
  $[0.5, 1.5] \times \mathbb{R}$ yield disconnected intersections.
- `Papers.arxiv_2405_15431.zeroCost_nonconvexD_counterexample`,
  `Papers.arxiv_2405_15431.zeroCost_varyingAb_counterexample`,
  `Papers.arxiv_2405_15431.wcep_xProj_eq_feasible_inter_of_zero_mem`,
  `Papers.arxiv_2405_15431.wcep_xProj_convex_of_zero_mem`:
  counterexamples and repaired convexity theorem for the `x`-space projection when
  `(0, AHat, bHat) ∈ H`.
- `Papers.arxiv_2405_15431.nonconvexX_mem_xProj_zero_two`,
  `Papers.arxiv_2405_15431.nonconvexX_mem_xProj_zero_zero`,
  `Papers.arxiv_2405_15431.nonconvexX_not_mem_xProj_midpoint`,
  `Papers.arxiv_2405_15431.nonconvexX_xProj_not_convex`,
  `Papers.arxiv_2405_15431.nonconvexX_xyProj_not_convex`:
  example whose `x`-space and `(x, y)`-space projections are non-convex when only the cost vector
  varies in $\{1\} \times [-1, 1]$.

## Source correspondence

Compiled source `paper_main.tex` (`arXiv:2405.15431v1`,
Section 3.1, lines 372–510):
- `\label{thm:weakCE_reformulation}` (lines 387–403): `exists_wcepDualFeasible_iff_wcepFeasible`,
  `isWeakCE_iff_exists_wcepDualFeasible`, `wcep_sInf_eq_wcepDual_sInf`.
- `\label{thm:openess_weakCE}` (lines 416–424): `openEx_zero_unique_optimal`,
  `openEx_weakCE_set_eq_Ioc`, `openEx_isOpen_Ioc_subspace`, `openEx_not_isClosed_Ioc`,
  `openEx_no_minimum_Ioc`.
- `\label{ex:feasible_region_non-convex}` (lines 439–461): `l1Cone1_interior_unique_max`,
  `l1Cone2_interior_unique_max`, `l1Cone3_max`, `l1Cone4_max`, `l1Cones_union_eq_univ`,
  `l1Shifted_weakCE_set_eq_union`, `l1Cone3_union_l1Cone4_not_convex`.
- `\label{ex:feasible_region_disconnected}` (lines 479–481): `l1Disconnected_literal_inter_eq`,
  `l1Disconnected_literal_convex`, `l1Disconnected_literal_isConnected`,
  `l1Disconnected_repaired_not_isConnected`, `l1Disconnected_strip_not_isConnected`.
- Proposition on `(0, AHat, bHat) ∈ H` (lines 483–488): `zeroCost_nonconvexD_counterexample`,
  `zeroCost_varyingAb_counterexample`, `wcep_xProj_eq_feasible_inter_of_zero_mem`,
  `wcep_xProj_convex_of_zero_mem`.
- Structural item 4 and `\label{ex:nonconvex_region_x}` (lines 410, 489–499):
  `nonconvexX_mem_xProj_zero_two`, `nonconvexX_mem_xProj_zero_zero`,
  `nonconvexX_not_mem_xProj_midpoint`, `nonconvexX_xProj_not_convex`,
  `nonconvexX_xyProj_not_convex`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2405_15431

/-! ### Strong-duality reformulation of `WCEP` -/

section Reformulation

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Existence of a dual multiplier `y` making `(c, A, b, x, y)` feasible for the single-level
bilinear problem `WCEP'` is equivalent to `(c, A, b, x)` being feasible for the bilevel problem
`WCEP`. -/
theorem exists_wcepDualFeasible_iff_wcepFeasible
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    (∃ y : m → ℝ, wcepDualFeasible H D c A b x y) ↔ wcepFeasible H D c A b x := by
  constructor
  · rintro ⟨y, h⟩
    rw [wcepDualFeasible_iff] at h
    rcases h with ⟨hH, hxD, hxFeas, hyFeas, hle⟩
    have hge : b ⬝ᵥ y ≤ c ⬝ᵥ x := LinearProgramming.ineq_weak_duality hxFeas hyFeas
    have heq : c ⬝ᵥ x = b ⬝ᵥ y := le_antisymm hle hge
    have hxOpt : LinearProgramming.IsIneqPrimalOptimal A b c x :=
      LinearProgramming.isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq.mpr
        ⟨hxFeas, y, hyFeas, heq⟩
    exact wcepFeasible_iff.mpr ⟨hH, hxOpt, hxD⟩
  · intro h
    rw [wcepFeasible_iff] at h
    rcases h with ⟨hH, hxOpt, hxD⟩
    obtain ⟨y, hyFeas, hyEq⟩ :=
      LinearProgramming.exists_isIneqDualFeasible_of_isIneqPrimalOptimal hxOpt
    exact ⟨y, wcepDualFeasible_iff.mpr ⟨hH, hxD, hxOpt.isIneqPrimalFeasible, hyFeas, hyEq.ge⟩⟩

/-- A parameter tuple `(c, A, b)` is a weak counterfactual explanation if and only if there exist
primal and dual variables `(x, y)` feasible for the single-level reformulation `WCEP'`. -/
theorem isWeakCE_iff_exists_wcepDualFeasible
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {c : n → ℝ} {A : Matrix m n ℝ} {b : m → ℝ} :
    IsWeakCE H D c A b ↔ ∃ x : n → ℝ, ∃ y : m → ℝ, wcepDualFeasible H D c A b x y := by
  rw [isWeakCE_iff]
  constructor
  · rintro ⟨hH, x, hxOpt, hxD⟩
    obtain ⟨y, hy⟩ := exists_wcepDualFeasible_iff_wcepFeasible.mpr
      (wcepFeasible_iff.mpr ⟨hH, hxOpt, hxD⟩)
    exact ⟨x, y, hy⟩
  · rintro ⟨x, y, hy⟩
    have hx := exists_wcepDualFeasible_iff_wcepFeasible.mp ⟨y, hy⟩
    rw [wcepFeasible_iff] at hx
    exact ⟨hx.1, x, hx.2.1, hx.2.2⟩

/-- For any objective `δ` on the parameter space, the infimum values of `WCEP` and `WCEP'` are
equal. -/
theorem wcep_sInf_eq_wcepDual_sInf
    (H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))) (D : Set (n → ℝ))
    (δ : ((n → ℝ) × Matrix m n ℝ × (m → ℝ)) → ℝ) :
    sInf {r : ℝ | ∃ (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ),
        wcepFeasible H D c A b x ∧ r = δ (c, A, b)} =
      sInf {r : ℝ | ∃ (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (y : m → ℝ),
        wcepDualFeasible H D c A b x y ∧ r = δ (c, A, b)} := by
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, A, b, x, hx, rfl⟩
    obtain ⟨y, hy⟩ := exists_wcepDualFeasible_iff_wcepFeasible.mpr hx
    exact ⟨c, A, b, x, y, hy, rfl⟩
  · rintro ⟨c, A, b, x, y, hy, rfl⟩
    exact ⟨c, A, b, x, exists_wcepDualFeasible_iff_wcepFeasible.mp ⟨y, hy⟩, rfl⟩

end Reformulation

/-! ### Openness and non-attainment of the weak-CE parameter projection -/

section OpennessExample

/-- Constraint matrix `![![a], ![-a]]` encoding the equality `a * x = a` in inequality form. -/
def openExA (a : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := ![![a], ![-a]]

/-- Definitional unfolding of `openExA`. -/
theorem openExA_def (a : ℝ) : openExA a = ![![a], ![-a]] := (rfl)

@[simp] theorem openExA_apply_zero (a : ℝ) : openExA a 0 0 = a := (rfl)

@[simp] theorem openExA_apply_one (a : ℝ) : openExA a 1 0 = -a := (rfl)

/-- Right-hand side `![a, -a]` encoding `a * x = a` in inequality form. -/
def openExB (a : ℝ) : Fin 2 → ℝ := ![a, -a]

/-- Definitional unfolding of `openExB`. -/
theorem openExB_def (a : ℝ) : openExB a = ![a, -a] := (rfl)

@[simp] theorem openExB_apply_zero (a : ℝ) : openExB a 0 = a := (rfl)

@[simp] theorem openExB_apply_one (a : ℝ) : openExB a 1 = -a := (rfl)

/-- Objective vector `fun _ ↦ 1` for the one-variable openness example. -/
def openExC : Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `openExC`. -/
theorem openExC_def : openExC = fun _ ↦ 1 := (rfl)

@[simp] theorem openExC_apply (j : Fin 1) : openExC j = 1 := (rfl)

/-- Mutable parameter space parameterized by `a ∈ [0, 1]`. -/
def openExH : Set ((Fin 1 → ℝ) × Matrix (Fin 2) (Fin 1) ℝ × (Fin 2 → ℝ)) :=
  {p | ∃ a ∈ Set.Icc (0 : ℝ) 1, p = (openExC, openExA a, openExB a)}

/-- Definitional unfolding of `openExH`. -/
theorem openExH_def :
    openExH = {p | ∃ a ∈ Set.Icc (0 : ℝ) 1, p = (openExC, openExA a, openExB a)} := (rfl)

@[simp] theorem mem_openExH_iff
    {p : (Fin 1 → ℝ) × Matrix (Fin 2) (Fin 1) ℝ × (Fin 2 → ℝ)} :
    p ∈ openExH ↔ ∃ a ∈ Set.Icc (0 : ℝ) 1, p = (openExC, openExA a, openExB a) := (Iff.rfl)

/-- Favored solution space `{x : Fin 1 → ℝ | 1 ≤ x 0}` for the openness example. -/
def openExD : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | 1 ≤ x 0}

/-- Definitional unfolding of `openExD`. -/
theorem openExD_def : openExD = {x : Fin 1 → ℝ | 1 ≤ x 0} := (rfl)

@[simp] theorem mem_openExD_iff {x : Fin 1 → ℝ} : x ∈ openExD ↔ 1 ≤ x 0 := (Iff.rfl)

/-- At `a = 0`, the unique optimal solution of the openness example is `x = 0`, which lies outside
the favored set `openExD`. -/
theorem openEx_zero_unique_optimal :
    LinearProgramming.IsIneqPrimalOptimal (openExA 0) (openExB 0) openExC 0 ∧
      (∀ x : Fin 1 → ℝ,
        LinearProgramming.IsIneqPrimalOptimal (openExA 0) (openExB 0) openExC x → x = 0) ∧
      (0 : Fin 1 → ℝ) ∉ openExD := by
  have hopt0 : LinearProgramming.IsIneqPrimalOptimal (openExA 0) (openExB 0) openExC 0 := by
    rw [LinearProgramming.isIneqPrimalOptimal_iff]
    refine ⟨LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun _ ↦ le_rfl⟩,
      fun x hx ↦ ?_⟩
    · fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    · simpa [dotProduct] using hx.nonneg 0
  refine ⟨hopt0, fun x hx ↦ ?_, by simp⟩
  have hle : openExC ⬝ᵥ x ≤ openExC ⬝ᵥ 0 := hx.le_dotProduct hopt0.isIneqPrimalFeasible
  have hx0 : 0 ≤ x 0 := hx.isIneqPrimalFeasible.nonneg 0
  simp only [dotProduct, Fin.sum_univ_one, openExC_apply, one_mul, Pi.zero_apply] at hle
  ext j
  fin_cases j
  exact le_antisymm hle hx0

/-- For every `a > 0`, `fun _ ↦ 1` is the unique optimal solution of the openness example. -/
theorem openEx_pos_unique_optimal {a : ℝ} (ha : 0 < a) :
    LinearProgramming.IsIneqPrimalOptimal (openExA a) (openExB a) openExC (fun _ ↦ 1) ∧
      (∀ x : Fin 1 → ℝ,
        LinearProgramming.IsIneqPrimalOptimal (openExA a) (openExB a) openExC x →
          x = fun _ ↦ 1) := by
  have hfeas_eq : ∀ x : Fin 1 → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (openExA a) (openExB a) x → x = fun _ ↦ 1 := by
    intro x hx
    have h0 := hx.le_mulVec 0
    have h1 := hx.le_mulVec 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, openExA_apply_zero, openExA_apply_one,
      openExB_apply_zero, openExB_apply_one, neg_mul] at h0 h1
    have hmul : a * x 0 = a := le_antisymm (by linarith) h0
    have hx0 : x 0 = 1 := mul_left_cancel₀ ha.ne' (by linarith)
    ext j
    fin_cases j
    exact hx0
  have hopt1 : LinearProgramming.IsIneqPrimalOptimal (openExA a) (openExB a) openExC
      (fun _ ↦ 1) := by
    rw [LinearProgramming.isIneqPrimalOptimal_iff]
    refine ⟨LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun _ ↦ zero_le_one⟩,
      fun x hx ↦ by rw [hfeas_eq x hx]⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  exact ⟨hopt1, fun x hx ↦ hfeas_eq x hx.isIneqPrimalFeasible⟩

/-- The set of parameters `a ∈ [0, 1]` yielding a weak CE in the openness example is `(0, 1]`. -/
theorem openEx_weakCE_set_eq_Ioc :
    {a ∈ Set.Icc (0 : ℝ) 1 | IsWeakCE openExH openExD openExC (openExA a) (openExB a)} =
      Set.Ioc (0 : ℝ) 1 := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc, isWeakCE_iff]
  constructor
  · rintro ⟨⟨ha0, ha1⟩, _, x, hxOpt, hxD⟩
    refine ⟨?_, ha1⟩
    rcases ha0.eq_or_lt with rfl | hpos
    · have hx0 : x = 0 := openEx_zero_unique_optimal.2.1 x hxOpt
      subst hx0
      exact absurd hxD openEx_zero_unique_optimal.2.2
    · exact hpos
  · rintro ⟨ha0, ha1⟩
    exact ⟨⟨ha0.le, ha1⟩, ⟨a, ⟨ha0.le, ha1⟩, rfl⟩, fun _ ↦ 1,
      (openEx_pos_unique_optimal ha0).1, by simp⟩

/-- In the subspace topology on `[0, 1]`, the weak-CE parameter region `(0, 1]` is open. -/
theorem openEx_isOpen_Ioc_subspace :
    IsOpen {a : Set.Icc (0 : ℝ) 1 | (a : ℝ) ∈ Set.Ioc (0 : ℝ) 1} := by
  have heq : {a : Set.Icc (0 : ℝ) 1 | (a : ℝ) ∈ Set.Ioc (0 : ℝ) 1} =
      ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext ⟨a, _, ha1⟩
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_preimage, Set.mem_Ioi]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ha1⟩⟩
  rw [heq]
  exact isOpen_Ioi.preimage continuous_subtype_val

/-- The weak-CE parameter region `(0, 1]` is not closed in `ℝ`. -/
theorem openEx_not_isClosed_Ioc : ¬ IsClosed (Set.Ioc (0 : ℝ) 1) := by
  intro hclosed
  have hmem : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  rw [hclosed.closure_eq] at hmem
  exact lt_irrefl (0 : ℝ) hmem.1

/-- The weak-CE parameter region `(0, 1]` has no minimum element. -/
theorem openEx_no_minimum_Ioc :
    ¬ ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∀ a' ∈ Set.Ioc (0 : ℝ) 1, a ≤ a' := by
  rintro ⟨a, ⟨ha0, ha1⟩, hmin⟩
  have hle := hmin (a / 2) ⟨by linarith, by linarith⟩
  linarith

end OpennessExample

/-! ### Non-convexity and disconnectedness of the weak-CE parameter projection -/

section L1PolytopeExamples

/-- The two-dimensional $\ell_1$-unit ball `{x : Fin 2 → ℝ | |x 0| + |x 1| ≤ 1}`. -/
def l1Polytope : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | |x 0| + |x 1| ≤ 1}

/-- Definitional unfolding of `l1Polytope`. -/
theorem l1Polytope_def : l1Polytope = {x : Fin 2 → ℝ | |x 0| + |x 1| ≤ 1} := (rfl)

@[simp] theorem mem_l1Polytope_iff {x : Fin 2 → ℝ} : x ∈ l1Polytope ↔ |x 0| + |x 1| ≤ 1 :=
  (Iff.rfl)

/-- Favored solution strip `{x : Fin 2 → ℝ | -1/2 ≤ x 0 ∧ x 0 ≤ 1/2}`. -/
def l1Favored : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2}

/-- Definitional unfolding of `l1Favored`. -/
theorem l1Favored_def : l1Favored = {x : Fin 2 → ℝ | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2} := (rfl)

@[simp] theorem mem_l1Favored_iff {x : Fin 2 → ℝ} :
    x ∈ l1Favored ↔ -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2 := (Iff.rfl)

/-- Normal cone `C₁` generated by `(1, 1)` and `(1, -1)`. -/
def l1Cone1 : Set (Fin 2 → ℝ) :=
  {c : Fin 2 → ℝ | ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ c = l1 • ![1, 1] + l2 • ![1, -1]}

/-- Definitional unfolding of `l1Cone1`. -/
theorem l1Cone1_def :
    l1Cone1 = {c : Fin 2 → ℝ | ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ c = l1 • ![1, 1] + l2 • ![1, -1]} :=
  (rfl)

/-- Normal cone `C₂` generated by `(-1, 1)` and `(-1, -1)`. -/
def l1Cone2 : Set (Fin 2 → ℝ) :=
  {c : Fin 2 → ℝ | ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ c = l1 • ![-1, 1] + l2 • ![-1, -1]}

/-- Definitional unfolding of `l1Cone2`. -/
theorem l1Cone2_def :
    l1Cone2 =
      {c : Fin 2 → ℝ | ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ c = l1 • ![-1, 1] + l2 • ![-1, -1]} :=
  (rfl)

/-- Normal cone `C₃` generated by `(1, 1)` and `(-1, 1)`. -/
def l1Cone3 : Set (Fin 2 → ℝ) :=
  {c : Fin 2 → ℝ | ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ c = l1 • ![1, 1] + l2 • ![-1, 1]}

/-- Definitional unfolding of `l1Cone3`. -/
theorem l1Cone3_def :
    l1Cone3 = {c : Fin 2 → ℝ | ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ c = l1 • ![1, 1] + l2 • ![-1, 1]} :=
  (rfl)

/-- Normal cone `C₄` generated by `(1, -1)` and `(-1, -1)`. -/
def l1Cone4 : Set (Fin 2 → ℝ) :=
  {c : Fin 2 → ℝ | ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ c = l1 • ![1, -1] + l2 • ![-1, -1]}

/-- Definitional unfolding of `l1Cone4`. -/
theorem l1Cone4_def :
    l1Cone4 =
      {c : Fin 2 → ℝ | ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ c = l1 • ![1, -1] + l2 • ![-1, -1]} :=
  (rfl)

/-- Inequality characterization of `l1Cone1`: `c ∈ C₁ ↔ |c 1| ≤ c 0`. -/
theorem mem_l1Cone1_iff {c : Fin 2 → ℝ} : c ∈ l1Cone1 ↔ |c 1| ≤ c 0 := by
  rw [l1Cone1_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l1, l2, hl1, hl2, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_neg]
    rw [abs_le]
    constructor <;> linarith
  · intro hc
    rw [abs_le] at hc
    refine ⟨(c 0 + c 1) / 2, (c 0 - c 1) / 2, by linarith, by linarith, ?_⟩
    ext j; fin_cases j <;> simp <;> ring

/-- Inequality characterization of `l1Cone2`: `c ∈ C₂ ↔ |c 1| ≤ -c 0`. -/
theorem mem_l1Cone2_iff {c : Fin 2 → ℝ} : c ∈ l1Cone2 ↔ |c 1| ≤ -c 0 := by
  rw [l1Cone2_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l1, l2, hl1, hl2, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_neg]
    rw [abs_le]
    constructor <;> linarith
  · intro hc
    rw [abs_le] at hc
    refine ⟨(-c 0 + c 1) / 2, (-c 0 - c 1) / 2, by linarith, by linarith, ?_⟩
    ext j; fin_cases j <;> simp <;> ring

/-- Inequality characterization of `l1Cone3`: `c ∈ C₃ ↔ |c 0| ≤ c 1`. -/
theorem mem_l1Cone3_iff {c : Fin 2 → ℝ} : c ∈ l1Cone3 ↔ |c 0| ≤ c 1 := by
  rw [l1Cone3_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l1, l2, hl1, hl2, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_neg]
    rw [abs_le]
    constructor <;> linarith
  · intro hc
    rw [abs_le] at hc
    refine ⟨(c 1 + c 0) / 2, (c 1 - c 0) / 2, by linarith, by linarith, ?_⟩
    ext j; fin_cases j <;> simp <;> ring

/-- Inequality characterization of `l1Cone4`: `c ∈ C₄ ↔ |c 0| ≤ -c 1`. -/
theorem mem_l1Cone4_iff {c : Fin 2 → ℝ} : c ∈ l1Cone4 ↔ |c 0| ≤ -c 1 := by
  rw [l1Cone4_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l1, l2, hl1, hl2, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_neg]
    rw [abs_le]
    constructor <;> linarith
  · intro hc
    rw [abs_le] at hc
    refine ⟨(-c 1 + c 0) / 2, (-c 1 - c 0) / 2, by linarith, by linarith, ?_⟩
    ext j; fin_cases j <;> simp <;> ring

/-- Characterization of the topological interior of `l1Cone1`. -/
theorem mem_interior_l1Cone1_iff {c : Fin 2 → ℝ} : c ∈ interior l1Cone1 ↔ |c 1| < c 0 := by
  constructor
  · intro hc
    have hcont : Continuous (fun t : ℝ ↦ c - ![t, 0]) := by fun_prop
    have h0 : c - ![(0 : ℝ), 0] = c := by ext j; fin_cases j <;> simp
    have hpre : (fun t : ℝ ↦ c - ![t, 0]) ⁻¹' l1Cone1 ∈ nhds (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa [h0] using mem_interior_iff_mem_nhds.mp hc)
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hpre
    have hmem : c - ![ε / 2, 0] ∈ l1Cone1 := hε (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hεpos)]; linarith)
    rw [mem_l1Cone1_iff] at hmem
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hmem
    linarith
  · intro hlt
    have hopen : IsOpen {x : Fin 2 → ℝ | |x 1| < x 0} :=
      isOpen_lt (continuous_abs.comp (continuous_apply 1)) (continuous_apply 0)
    have hsub : {x : Fin 2 → ℝ | |x 1| < x 0} ⊆ l1Cone1 := fun _ hx ↦ mem_l1Cone1_iff.mpr hx.le
    exact (interior_maximal hsub hopen) hlt

/-- Characterization of the topological interior of `l1Cone2`. -/
theorem mem_interior_l1Cone2_iff {c : Fin 2 → ℝ} : c ∈ interior l1Cone2 ↔ |c 1| < -c 0 := by
  constructor
  · intro hc
    have hcont : Continuous (fun t : ℝ ↦ c + ![t, 0]) := by fun_prop
    have h0 : c + ![(0 : ℝ), 0] = c := by ext j; fin_cases j <;> simp
    have hpre : (fun t : ℝ ↦ c + ![t, 0]) ⁻¹' l1Cone2 ∈ nhds (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa [h0] using mem_interior_iff_mem_nhds.mp hc)
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp hpre
    have hmem : c + ![ε / 2, 0] ∈ l1Cone2 := hε (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hεpos)]; linarith)
    rw [mem_l1Cone2_iff] at hmem
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hmem
    linarith
  · intro hlt
    have hopen : IsOpen {x : Fin 2 → ℝ | |x 1| < -x 0} :=
      isOpen_lt (continuous_abs.comp (continuous_apply 1)) (continuous_apply 0).neg
    have hsub : {x : Fin 2 → ℝ | |x 1| < -x 0} ⊆ l1Cone2 := fun _ hx ↦ mem_l1Cone2_iff.mpr hx.le
    exact (interior_maximal hsub hopen) hlt

/-- For every `c ∈ interior l1Cone1`, `![1, 0]` is the unique maximizer of `c ⬝ᵥ ·` on
`l1Polytope`, and `![1, 0] ∉ l1Favored`. -/
theorem l1Cone1_interior_unique_max {c : Fin 2 → ℝ} (hc : c ∈ interior l1Cone1) :
    (![(1 : ℝ), 0] ∈ l1Polytope) ∧ (![(1 : ℝ), 0] ∉ l1Favored) ∧
      (∀ x ∈ l1Polytope, x ≠ ![1, 0] → c ⬝ᵥ x < c ⬝ᵥ ![1, 0]) := by
  rw [mem_interior_l1Cone1_iff] at hc
  have hc0 : 0 < c 0 := lt_of_le_of_lt (abs_nonneg _) hc
  refine ⟨by simp, by norm_num, fun x hx hne ↦ ?_⟩
  rw [mem_l1Polytope_iff] at hx
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    mul_zero, add_zero]
  have hx0_le : x 0 ≤ 1 - |x 1| := by have := le_abs_self (x 0); linarith
  by_cases hx1 : x 1 = 0
  · have hx0_lt : x 0 < 1 := by
      rcases (by simpa [hx1] using hx0_le : x 0 ≤ 1).eq_or_lt with h1 | hlt
      · exfalso; apply hne; ext j; fin_cases j <;> simp [h1, hx1]
      · exact hlt
    rw [hx1, mul_zero, add_zero]; nlinarith
  · have hterm1 : c 1 * x 1 ≤ |c 1| * |x 1| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    have hterm2 : |c 1| * |x 1| < c 0 * |x 1| := mul_lt_mul_of_pos_right hc (abs_pos.mpr hx1)
    have hterm3 : c 0 * x 0 ≤ c 0 * (1 - |x 1|) := mul_le_mul_of_nonneg_left hx0_le hc0.le
    linarith

/-- For every `c ∈ interior l1Cone2`, `![-1, 0]` is the unique maximizer of `c ⬝ᵥ ·` on
`l1Polytope`, and `![-1, 0] ∉ l1Favored`. -/
theorem l1Cone2_interior_unique_max {c : Fin 2 → ℝ} (hc : c ∈ interior l1Cone2) :
    (![(-1 : ℝ), 0] ∈ l1Polytope) ∧ (![(-1 : ℝ), 0] ∉ l1Favored) ∧
      (∀ x ∈ l1Polytope, x ≠ ![-1, 0] → c ⬝ᵥ x < c ⬝ᵥ ![-1, 0]) := by
  rw [mem_interior_l1Cone2_iff] at hc
  have hc0 : 0 < -c 0 := lt_of_le_of_lt (abs_nonneg _) hc
  refine ⟨by simp, by norm_num, fun x hx hne ↦ ?_⟩
  rw [mem_l1Polytope_iff] at hx
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg,
    mul_one, mul_zero, add_zero]
  have hx0_le : -x 0 ≤ 1 - |x 1| := by have := neg_le_abs (x 0); linarith
  by_cases hx1 : x 1 = 0
  · have hx0_lt : -x 0 < 1 := by
      rcases (by simpa [hx1] using hx0_le : -x 0 ≤ 1).eq_or_lt with h1 | hlt
      · exfalso; apply hne; ext j; fin_cases j
        · simp; linarith
        · simp [hx1]
      · exact hlt
    rw [hx1, mul_zero, add_zero]; nlinarith
  · have hterm1 : c 1 * x 1 ≤ |c 1| * |x 1| := (le_abs_self _).trans_eq (abs_mul _ _)
    have hterm2 : |c 1| * |x 1| < (-c 0) * |x 1| := mul_lt_mul_of_pos_right hc (abs_pos.mpr hx1)
    have hterm3 : (-c 0) * (-x 0) ≤ (-c 0) * (1 - |x 1|) :=
      mul_le_mul_of_nonneg_left hx0_le hc0.le
    linarith

/-- For every `c ∈ l1Cone3`, `![0, 1] ∈ l1Favored` maximizes `c ⬝ᵥ ·` on `l1Polytope`. -/
theorem l1Cone3_max {c : Fin 2 → ℝ} (hc : c ∈ l1Cone3) :
    (![(0 : ℝ), 1] ∈ l1Polytope) ∧ (![(0 : ℝ), 1] ∈ l1Favored) ∧
      (∀ x ∈ l1Polytope, c ⬝ᵥ x ≤ c ⬝ᵥ ![0, 1]) := by
  rw [mem_l1Cone3_iff] at hc
  have hc1 : 0 ≤ c 1 := le_trans (abs_nonneg _) hc
  refine ⟨by simp, by norm_num, fun x hx ↦ ?_⟩
  rw [mem_l1Polytope_iff] at hx
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    mul_one, zero_add]
  have h0 : c 0 * x 0 ≤ |c 0| * |x 0| := (le_abs_self _).trans_eq (abs_mul _ _)
  have h1 : |c 0| * |x 0| ≤ c 1 * |x 0| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have h2 : c 1 * x 1 ≤ c 1 * |x 1| := mul_le_mul_of_nonneg_left (le_abs_self _) hc1
  nlinarith

/-- For every `c ∈ l1Cone4`, `![0, -1] ∈ l1Favored` maximizes `c ⬝ᵥ ·` on `l1Polytope`. -/
theorem l1Cone4_max {c : Fin 2 → ℝ} (hc : c ∈ l1Cone4) :
    (![(0 : ℝ), -1] ∈ l1Polytope) ∧ (![(0 : ℝ), -1] ∈ l1Favored) ∧
      (∀ x ∈ l1Polytope, c ⬝ᵥ x ≤ c ⬝ᵥ ![0, -1]) := by
  rw [mem_l1Cone4_iff] at hc
  have hc1 : 0 ≤ -c 1 := le_trans (abs_nonneg _) hc
  refine ⟨by simp, by norm_num, fun x hx ↦ ?_⟩
  rw [mem_l1Polytope_iff] at hx
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    mul_neg, mul_one, zero_add]
  have h0 : c 0 * x 0 ≤ |c 0| * |x 0| := (le_abs_self _).trans_eq (abs_mul _ _)
  have h1 : |c 0| * |x 0| ≤ (-c 1) * |x 0| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have h2 : (-c 1) * (-x 1) ≤ (-c 1) * |x 1| := mul_le_mul_of_nonneg_left (neg_le_abs _) hc1
  nlinarith

/-- The four normal-cone regions cover all of `ℝ²`. -/
theorem l1Cones_union_eq_univ :
    interior l1Cone1 ∪ interior l1Cone2 ∪ l1Cone3 ∪ l1Cone4 = Set.univ := by
  ext c
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_interior_l1Cone1_iff,
    mem_interior_l1Cone2_iff, mem_l1Cone3_iff, mem_l1Cone4_iff]
  rcases le_or_gt |c 0| |c 1| with hle | hlt
  · rcases le_total 0 (c 1) with hc1 | hc1
    · left; right; rwa [abs_of_nonneg hc1] at hle
    · right; rwa [abs_of_nonpos hc1] at hle
  · rcases le_total 0 (c 0) with hc0 | hc0
    · left; left; left; rwa [abs_of_nonneg hc0] at hlt
    · left; left; right; rwa [abs_of_nonpos hc0] at hlt

/-- Constraint matrix for the shifted nonnegative-orthant formulation `y = x + (1, 1)` of the
$\ell_1$-ball LP. -/
def l1ShiftedA : Matrix (Fin 4) (Fin 2) ℝ := ![![-1, -1], ![-1, 1], ![1, -1], ![1, 1]]

/-- Definitional unfolding of `l1ShiftedA`. -/
theorem l1ShiftedA_def : l1ShiftedA = ![![-1, -1], ![-1, 1], ![1, -1], ![1, 1]] := (rfl)

/-- Right-hand side for the shifted nonnegative-orthant formulation of the $\ell_1$-ball LP. -/
def l1ShiftedB : Fin 4 → ℝ := ![-3, -1, -1, 1]

/-- Definitional unfolding of `l1ShiftedB`. -/
theorem l1ShiftedB_def : l1ShiftedB = ![-3, -1, -1, 1] := (rfl)

/-- Shifted favored solution space `y - (1, 1) ∈ l1Favored`. -/
def l1ShiftedD : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ y 0 ∧ y 0 ≤ 3 / 2}

/-- Definitional unfolding of `l1ShiftedD`. -/
theorem l1ShiftedD_def : l1ShiftedD = {y : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ y 0 ∧ y 0 ≤ 3 / 2} := (rfl)

@[simp] theorem mem_l1ShiftedD_iff {y : Fin 2 → ℝ} :
    y ∈ l1ShiftedD ↔ (1 / 2 : ℝ) ≤ y 0 ∧ y 0 ≤ 3 / 2 := (Iff.rfl)

/-- Mutable parameter space allowing arbitrary objective vectors with fixed shifted $\ell_1$-ball
constraints. -/
def l1ShiftedH : Set ((Fin 2 → ℝ) × Matrix (Fin 4) (Fin 2) ℝ × (Fin 4 → ℝ)) :=
  {p | ∃ c : Fin 2 → ℝ, p = (-c, l1ShiftedA, l1ShiftedB)}

/-- Definitional unfolding of `l1ShiftedH`. -/
theorem l1ShiftedH_def :
    l1ShiftedH = {p | ∃ c : Fin 2 → ℝ, p = (-c, l1ShiftedA, l1ShiftedB)} := (rfl)

@[simp] theorem mem_l1ShiftedH_iff
    {p : (Fin 2 → ℝ) × Matrix (Fin 4) (Fin 2) ℝ × (Fin 4 → ℝ)} :
    p ∈ l1ShiftedH ↔ ∃ c : Fin 2 → ℝ, p = (-c, l1ShiftedA, l1ShiftedB) := (Iff.rfl)

private lemma l1Shifted_rows (y : Fin 2 → ℝ) :
    ((l1ShiftedA *ᵥ y) 0 = -y 0 - y 1 ∧ l1ShiftedB 0 = -3) ∧
      ((l1ShiftedA *ᵥ y) 1 = -y 0 + y 1 ∧ l1ShiftedB 1 = -1) ∧
      ((l1ShiftedA *ᵥ y) 2 = y 0 - y 1 ∧ l1ShiftedB 2 = -1) ∧
      ((l1ShiftedA *ᵥ y) 3 = y 0 + y 1 ∧ l1ShiftedB 3 = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [l1ShiftedA_def, l1ShiftedB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- Primal feasibility of `y` in the shifted inequality LP is equivalent to `y - (1, 1)` belonging
to `l1Polytope`. -/
theorem l1Shifted_feasible_iff {y : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible l1ShiftedA l1ShiftedB y ↔
      (y - ![(1 : ℝ), 1]) ∈ l1Polytope := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, mem_l1Polytope_iff]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨⟨hm0, hb0⟩, ⟨hm1, hb1⟩, ⟨hm2, hb2⟩, ⟨hm3, hb3⟩⟩ := l1Shifted_rows y
  constructor
  · rintro ⟨hA, _⟩
    have h0 : -3 ≤ -y 0 - y 1 := by simpa [hm0, hb0] using hA 0
    have h1 : -1 ≤ -y 0 + y 1 := by simpa [hm1, hb1] using hA 1
    have h2 : -1 ≤ y 0 - y 1 := by simpa [hm2, hb2] using hA 2
    have h3 : 1 ≤ y 0 + y 1 := by simpa [hm3, hb3] using hA 3
    rcases le_total 0 (y 0 - 1) with hy0 | hy0 <;> rcases le_total 0 (y 1 - 1) with hy1 | hy1
    · rw [abs_of_nonneg hy0, abs_of_nonneg hy1]; linarith
    · rw [abs_of_nonneg hy0, abs_of_nonpos hy1]; linarith
    · rw [abs_of_nonpos hy0, abs_of_nonneg hy1]; linarith
    · rw [abs_of_nonpos hy0, abs_of_nonpos hy1]; linarith
  · intro hball
    have h0_le := le_abs_self (y 0 - 1)
    have h0_ge := neg_le_abs (y 0 - 1)
    have h1_le := le_abs_self (y 1 - 1)
    have h1_ge := neg_le_abs (y 1 - 1)
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · change l1ShiftedB 0 ≤ (l1ShiftedA *ᵥ y) 0; linarith
      · change l1ShiftedB 1 ≤ (l1ShiftedA *ᵥ y) 1; linarith
      · change l1ShiftedB 2 ≤ (l1ShiftedA *ᵥ y) 2; linarith
      · change l1ShiftedB 3 ≤ (l1ShiftedA *ᵥ y) 3; linarith
    · fin_cases j
      · change 0 ≤ y 0; linarith
      · change 0 ≤ y 1; linarith

/-- Optimality of `y` for the shifted minimization LP with cost `-c` is equivalent to
`y - (1, 1)` maximizing `c ⬝ᵥ ·` on `l1Polytope`. -/
theorem l1Shifted_optimal_iff {c y : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalOptimal l1ShiftedA l1ShiftedB (-c) y ↔
      (y - ![(1 : ℝ), 1]) ∈ l1Polytope ∧
        ∀ x ∈ l1Polytope, c ⬝ᵥ x ≤ c ⬝ᵥ (y - ![(1 : ℝ), 1]) := by
  rw [LinearProgramming.isIneqPrimalOptimal_iff, l1Shifted_feasible_iff]
  have hshift : ∀ z : Fin 2 → ℝ,
      (-c) ⬝ᵥ z = -(c ⬝ᵥ (z - ![(1 : ℝ), 1])) - c ⬝ᵥ ![(1 : ℝ), 1] := by
    intro z; simp [dotProduct, Fin.sum_univ_two]; ring
  constructor
  · rintro ⟨hy, hopt⟩
    refine ⟨hy, fun x hx ↦ ?_⟩
    have hzFeas : LinearProgramming.IsIneqPrimalFeasible l1ShiftedA l1ShiftedB
        (x + ![(1 : ℝ), 1]) := by
      rw [l1Shifted_feasible_iff, add_sub_cancel_right]; exact hx
    have hle := hopt (x + ![(1 : ℝ), 1]) hzFeas
    rw [hshift y, hshift (x + ![(1 : ℝ), 1]), add_sub_cancel_right] at hle
    linarith
  · rintro ⟨hy, hmax⟩
    refine ⟨hy, fun z hz ↦ ?_⟩
    rw [l1Shifted_feasible_iff] at hz
    have hle := hmax (z - ![(1 : ℝ), 1]) hz
    rw [hshift y, hshift z]; linarith

/-- The set of objective vectors `c` yielding a weak CE for the shifted $\ell_1$-ball LP is
precisely `l1Cone3 ∪ l1Cone4`. -/
theorem l1Shifted_weakCE_set_eq_union :
    {c : Fin 2 → ℝ | IsWeakCE l1ShiftedH l1ShiftedD (-c) l1ShiftedA l1ShiftedB} =
      l1Cone3 ∪ l1Cone4 := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_union, isWeakCE_iff]
  constructor
  · rintro ⟨_, y, hyOpt, hyD⟩
    rw [l1Shifted_optimal_iff] at hyOpt
    have hxD : (y - ![(1 : ℝ), 1]) ∈ l1Favored := by
      rw [mem_l1ShiftedD_iff] at hyD
      rw [mem_l1Favored_iff]
      simp only [Pi.sub_apply, Matrix.cons_val_zero]
      constructor <;> linarith
    have huniv : c ∈ interior l1Cone1 ∪ interior l1Cone2 ∪ l1Cone3 ∪ l1Cone4 := by
      rw [l1Cones_union_eq_univ]; trivial
    rcases huniv with ((hc1 | hc2) | hc3) | hc4
    · exfalso
      obtain ⟨h1P, h1notD, h1uniq⟩ := l1Cone1_interior_unique_max hc1
      have hlt := h1uniq (y - ![(1 : ℝ), 1]) hyOpt.1 (fun h ↦ h1notD (h ▸ hxD))
      have hge := hyOpt.2 ![(1 : ℝ), 0] h1P
      linarith
    · exfalso
      obtain ⟨h2P, h2notD, h2uniq⟩ := l1Cone2_interior_unique_max hc2
      have hlt := h2uniq (y - ![(1 : ℝ), 1]) hyOpt.1 (fun h ↦ h2notD (h ▸ hxD))
      have hge := hyOpt.2 ![(-1 : ℝ), 0] h2P
      linarith
    · exact Or.inl hc3
    · exact Or.inr hc4
  · rintro (hc3 | hc4)
    · obtain ⟨hP, _, hmax⟩ := l1Cone3_max hc3
      refine ⟨⟨c, rfl⟩, ![(0 : ℝ), 1] + ![(1 : ℝ), 1], ?_, by rw [mem_l1ShiftedD_iff]; norm_num⟩
      rw [l1Shifted_optimal_iff, add_sub_cancel_right]; exact ⟨hP, hmax⟩
    · obtain ⟨hP, _, hmax⟩ := l1Cone4_max hc4
      refine ⟨⟨c, rfl⟩, ![(0 : ℝ), -1] + ![(1 : ℝ), 1], ?_, by rw [mem_l1ShiftedD_iff]; norm_num⟩
      rw [l1Shifted_optimal_iff, add_sub_cancel_right]; exact ⟨hP, hmax⟩

/-- The weak-CE objective region `l1Cone3 ∪ l1Cone4` is not convex. -/
theorem l1Cone3_union_l1Cone4_not_convex : ¬ Convex ℝ (l1Cone3 ∪ l1Cone4) := by
  intro hconv
  have h1 : ![(1 : ℝ), 1] ∈ l1Cone3 ∪ l1Cone4 := Or.inl (mem_l1Cone3_iff.mpr (by norm_num))
  have h2 : ![(1 : ℝ), -1] ∈ l1Cone3 ∪ l1Cone4 := Or.inr (mem_l1Cone4_iff.mpr (by norm_num))
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • ![(1 : ℝ), 1] + (1 / 2 : ℝ) • ![(1 : ℝ), -1] = ![(1 : ℝ), 0] := by
    ext j; fin_cases j <;> norm_num
  rw [hmid_eq] at hmid
  rcases hmid with hc3 | hc4
  · rw [mem_l1Cone3_iff] at hc3; norm_num at hc3
  · rw [mem_l1Cone4_iff] at hc4; norm_num at hc4

/-- Literal parameter box `H = {(c₁, c₂) | 0.5 ≤ c₁ ≤ 1.5 ∧ 0.5 ≤ c₂ ≤ 1.5}`. -/
def l1LiteralBox : Set (Fin 2 → ℝ) :=
  {c : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ c 0 ∧ c 0 ≤ 3 / 2 ∧ (1 / 2 : ℝ) ≤ c 1 ∧ c 1 ≤ 3 / 2}

/-- Definitional unfolding of `l1LiteralBox`. -/
theorem l1LiteralBox_def :
    l1LiteralBox =
      {c : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ c 0 ∧ c 0 ≤ 3 / 2 ∧ (1 / 2 : ℝ) ≤ c 1 ∧ c 1 ≤ 3 / 2} :=
  (rfl)

/-- For the literal box `[0.5, 1.5]²`, `(C₃ ∪ C₄) ∩ H` equals the triangle
`{c | 0.5 ≤ c 0 ≤ c 1 ≤ 1.5}`. -/
theorem l1Disconnected_literal_inter_eq :
    (l1Cone3 ∪ l1Cone4) ∩ l1LiteralBox =
      {c : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ c 0 ∧ c 0 ≤ c 1 ∧ c 1 ≤ 3 / 2} := by
  ext c
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, mem_l1Cone3_iff,
    mem_l1Cone4_iff, l1LiteralBox_def]
  constructor
  · rintro ⟨hc3 | hc4, h0l, h0u, h1l, h1u⟩
    · rw [abs_of_nonneg (by linarith)] at hc3; exact ⟨h0l, hc3, h1u⟩
    · have : 0 ≤ -c 1 := le_trans (abs_nonneg _) hc4; linarith
  · rintro ⟨h0l, h01, h1u⟩
    refine ⟨Or.inl ?_, h0l, by linarith, by linarith, h1u⟩
    rwa [abs_of_nonneg (by linarith)]

/-- Counterexample showing that the literal box `[0.5, 1.5]²` produces a convex intersection
`(C₃ ∪ C₄) ∩ H`. -/
theorem l1Disconnected_literal_convex : Convex ℝ ((l1Cone3 ∪ l1Cone4) ∩ l1LiteralBox) := by
  rw [l1Disconnected_literal_inter_eq]
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Counterexample showing that the literal box `[0.5, 1.5]²` produces a connected intersection
`(C₃ ∪ C₄) ∩ H`. -/
theorem l1Disconnected_literal_isConnected :
    IsConnected ((l1Cone3 ∪ l1Cone4) ∩ l1LiteralBox) := by
  refine ⟨⟨![(1 : ℝ), 1], ?_⟩, l1Disconnected_literal_convex.isPreconnected⟩
  rw [l1Disconnected_literal_inter_eq]; norm_num

/-- Repaired symmetric box `H' = {(c₁, c₂) | 0.5 ≤ c₁ ≤ 1.5 ∧ -1.5 ≤ c₂ ≤ 1.5}` intersecting both
`C₃` and `C₄`. -/
def l1RepairedBox : Set (Fin 2 → ℝ) :=
  {c : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ c 0 ∧ c 0 ≤ 3 / 2 ∧ -(3 / 2 : ℝ) ≤ c 1 ∧ c 1 ≤ 3 / 2}

/-- Definitional unfolding of `l1RepairedBox`. -/
theorem l1RepairedBox_def :
    l1RepairedBox =
      {c : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ c 0 ∧ c 0 ≤ 3 / 2 ∧ -(3 / 2 : ℝ) ≤ c 1 ∧ c 1 ≤ 3 / 2} :=
  (rfl)

/-- Repaired strip `H'' = {(c₁, c₂) | 0.5 ≤ c₁ ≤ 1.5}`. -/
def l1RepairedStrip : Set (Fin 2 → ℝ) := {c : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ c 0 ∧ c 0 ≤ 3 / 2}

/-- Definitional unfolding of `l1RepairedStrip`. -/
theorem l1RepairedStrip_def :
    l1RepairedStrip = {c : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ c 0 ∧ c 0 ≤ 3 / 2} := (rfl)

private theorem l1Union_inter_not_isConnected_of_bounds {H : Set (Fin 2 → ℝ)}
    (hpos : ∀ c ∈ H, (1 / 2 : ℝ) ≤ c 0)
    (h1 : ![(1 : ℝ), 1] ∈ H) (h2 : ![(1 : ℝ), -1] ∈ H) :
    ¬ IsConnected ((l1Cone3 ∪ l1Cone4) ∩ H) := by
  intro hconn
  let U : Set (Fin 2 → ℝ) := {c | 0 < c 1}
  let V : Set (Fin 2 → ℝ) := {c | c 1 < 0}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_apply 1)
  have hV : IsOpen V := isOpen_lt (continuous_apply 1) continuous_const
  have hsub : (l1Cone3 ∪ l1Cone4) ∩ H ⊆ U ∪ V := by
    rintro c ⟨hc3 | hc4, hcH⟩
    · rw [mem_l1Cone3_iff] at hc3
      have hc0 := hpos c hcH
      have hc0_abs : (1 / 2 : ℝ) ≤ |c 0| := by rwa [abs_of_nonneg (by linarith)]
      exact Or.inl (show 0 < c 1 by linarith)
    · rw [mem_l1Cone4_iff] at hc4
      have hc0 := hpos c hcH
      have hc0_abs : (1 / 2 : ℝ) ≤ |c 0| := by rwa [abs_of_nonneg (by linarith)]
      exact Or.inr (show c 1 < 0 by linarith)
  have hU_ne : (((l1Cone3 ∪ l1Cone4) ∩ H) ∩ U).Nonempty :=
    ⟨![(1 : ℝ), 1], ⟨Or.inl (mem_l1Cone3_iff.mpr (by norm_num)), h1⟩, by norm_num [U]⟩
  have hV_ne : (((l1Cone3 ∪ l1Cone4) ∩ H) ∩ V).Nonempty :=
    ⟨![(1 : ℝ), -1], ⟨Or.inr (mem_l1Cone4_iff.mpr (by norm_num)), h2⟩, by norm_num [V]⟩
  obtain ⟨c, _, hcU, hcV⟩ := hconn.isPreconnected U V hU hV hsub hU_ne hV_ne
  exact lt_asymm (show 0 < c 1 from hcU) (show c 1 < 0 from hcV)

/-- Repaired disconnectedness result: for the box `0.5 ≤ c₁ ≤ 1.5 ∧ -1.5 ≤ c₂ ≤ 1.5`, the weak-CE
objective region `(C₃ ∪ C₄) ∩ H'` is disconnected. -/
theorem l1Disconnected_repaired_not_isConnected :
    ¬ IsConnected ((l1Cone3 ∪ l1Cone4) ∩ l1RepairedBox) :=
  l1Union_inter_not_isConnected_of_bounds (fun _ hc ↦ hc.1) (by norm_num [l1RepairedBox_def])
    (by norm_num [l1RepairedBox_def])

/-- Repaired disconnectedness result: for the strip `0.5 ≤ c₁ ≤ 1.5`, the weak-CE objective
region `(C₃ ∪ C₄) ∩ H''` is disconnected. -/
theorem l1Disconnected_strip_not_isConnected :
    ¬ IsConnected ((l1Cone3 ∪ l1Cone4) ∩ l1RepairedStrip) :=
  l1Union_inter_not_isConnected_of_bounds (fun _ hc ↦ hc.1) (by norm_num [l1RepairedStrip_def])
    (by norm_num [l1RepairedStrip_def])

end L1PolytopeExamples

/-! ### Convexity of the `x`-space projection under `(0, AHat, bHat) ∈ H` -/

section ZeroCostXProjection

/-- Counterexample showing that `(0, AHat, bHat) ∈ H` with compact convex `H` and fixed `(A, b)`
containing a feasible optimal present problem `(cHat, AHat, bHat)` with `xHat ∉ D` does not imply
convexity of the `x`-space projection when `D` is non-convex. -/
theorem zeroCost_nonconvexD_counterexample :
    ∃ (H : Set ((Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ))) (D : Set (Fin 1 → ℝ))
      (cHat xHat : Fin 1 → ℝ) (AHat : Matrix (Fin 1) (Fin 1) ℝ) (bHat : Fin 1 → ℝ),
      Convex ℝ H ∧ IsCompact H ∧ (cHat, AHat, bHat) ∈ H ∧
        LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat ∧ xHat ∉ D ∧
        (0, AHat, bHat) ∈ H ∧ (∀ c A b, (c, A, b) ∈ H → A = AHat ∧ b = bHat) ∧
        {x : Fin 1 → ℝ | ∃ c A b, wcepFeasible H D c A b x} =
          {(fun _ : Fin 1 ↦ (1 : ℝ)), fun _ ↦ 2} ∧
        ¬ Convex ℝ {x : Fin 1 → ℝ | ∃ c A b, wcepFeasible H D c A b x} := by
  let cHat : Fin 1 → ℝ := fun _ ↦ 1
  let AHat : Matrix (Fin 1) (Fin 1) ℝ := 1
  let bHat : Fin 1 → ℝ := 0
  let xHat : Fin 1 → ℝ := 0
  let mkP : ℝ → (Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ) :=
    fun t ↦ (fun _ ↦ t, AHat, bHat)
  let H : Set ((Fin 1 → ℝ) × Matrix (Fin 1) (Fin 1) ℝ × (Fin 1 → ℝ)) :=
    mkP '' Set.Icc (0 : ℝ) 1
  let D : Set (Fin 1 → ℝ) := {(fun _ : Fin 1 ↦ (1 : ℝ)), fun _ ↦ 2}
  have hH_conv : Convex ℝ H := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, convex_Icc (0 : ℝ) 1 ht₁ ht₂ ha hb hab, ?_⟩
    ext i j
    · simp [mkP]
    · simp only [mkP, AHat, Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fin_cases i; fin_cases j; simp; linarith
    · simp [mkP, bHat]
  have hH_comp : IsCompact H := by
    have hcont : Continuous mkP :=
      (continuous_pi fun _ ↦ continuous_id).prodMk (continuous_const.prodMk continuous_const)
    exact isCompact_Icc.image hcont
  have hxHatOpt : LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat :=
    ⟨⟨fun _ ↦ by simp [AHat, bHat, xHat], fun _ ↦ le_rfl⟩, fun x hx ↦ by
      simp only [cHat, xHat, dotProduct, Fin.sum_univ_one, one_mul, Pi.zero_apply, mul_zero]
      exact hx.nonneg 0⟩
  have hproj : {x : Fin 1 → ℝ | ∃ c A b, wcepFeasible H D c A b x} = D := by
    ext x
    simp only [Set.mem_ofPred_eq, wcepFeasible_iff]
    constructor
    · rintro ⟨_, _, _, _, _, hxD⟩; exact hxD
    · intro hxD
      refine ⟨0, AHat, bHat, ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i <;> simp [mkP]⟩, ?_, hxD⟩
      rw [LinearProgramming.isIneqPrimalOptimal_iff]
      refine ⟨LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
        fun _ _ ↦ by simp⟩
      · rcases hxD with rfl | rfl <;> simp [AHat, bHat]
      · rcases hxD with rfl | rfl <;> norm_num
  refine ⟨H, D, cHat, xHat, AHat, bHat, hH_conv, hH_comp,
    ⟨1, ⟨zero_le_one, le_rfl⟩, by ext i <;> simp [mkP, cHat]⟩, hxHatOpt,
    by rintro (h | h) <;> (have := congrFun h 0; norm_num [xHat] at this),
    ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i <;> simp [mkP]⟩, ?_, hproj, ?_⟩
  · rintro c A b ⟨t, _, hp⟩
    injection hp with _ hAb
    injection hAb with hA hb
    exact ⟨hA.symm, hb.symm⟩
  · rw [hproj]
    intro hconv
    have hmid := hconv (Or.inl rfl : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ D)
      (Or.inr rfl : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ D)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rcases hmid with hEq | hEq <;> (have := congrFun hEq 0; norm_num at this)

/-- Counterexample showing that `(0, AHat, bHat) ∈ H` together with a convex favored set `D`, a
compact convex polyhedral mutable parameter space `H`, and a feasible optimal present problem
`(cHat, AHat, bHat)` with `xHat ∉ D` still does not imply convexity of the `x`-space projection
when `(A, b)` is allowed to vary across `H`. -/
theorem zeroCost_varyingAb_counterexample :
    ∃ (H : Set ((Fin 2 → ℝ) × Matrix (Fin 1) (Fin 2) ℝ × (Fin 1 → ℝ))) (D : Set (Fin 2 → ℝ))
      (cHat xHat : Fin 2 → ℝ) (AHat : Matrix (Fin 1) (Fin 2) ℝ) (bHat : Fin 1 → ℝ),
      Convex ℝ H ∧ IsCompact H ∧ Convex ℝ D ∧
        (cHat, AHat, bHat) ∈ H ∧ LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat ∧
        xHat ∉ D ∧ (0, AHat, bHat) ∈ H ∧
        ![(0 : ℝ), 0] ∈ {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible H D c A b x} ∧
        ![(0 : ℝ), 2] ∈ {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible H D c A b x} ∧
        ![(0 : ℝ), 1] ∉ {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible H D c A b x} ∧
        ¬ Convex ℝ {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible H D c A b x} := by
  let cHat : Fin 2 → ℝ := ![1, 1]
  let AHat : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
  let bHat : Fin 1 → ℝ := ![2]
  let xHat : Fin 2 → ℝ := ![2, 0]
  let pHat : (Fin 2 → ℝ) × Matrix (Fin 1) (Fin 2) ℝ × (Fin 1 → ℝ) := (cHat, AHat, bHat)
  let p0 : (Fin 2 → ℝ) × Matrix (Fin 1) (Fin 2) ℝ × (Fin 1 → ℝ) := (0, AHat, bHat)
  let p1 : (Fin 2 → ℝ) × Matrix (Fin 1) (Fin 2) ℝ × (Fin 1 → ℝ) :=
    (![1, 1], ![![1, 0]], ![0])
  let H : Set ((Fin 2 → ℝ) × Matrix (Fin 1) (Fin 2) ℝ × (Fin 1 → ℝ)) :=
    convexHull ℝ ({pHat, p0, p1} : Set _)
  let D : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | x 0 ≤ 1}
  have hpHat_mem : pHat ∈ H := subset_convexHull ℝ _ (by simp)
  have hp0_mem : p0 ∈ H := subset_convexHull ℝ _ (by simp)
  have hp1_mem : p1 ∈ H := subset_convexHull ℝ _ (by simp)
  have hH_compact : IsCompact H :=
    (by simp : ({pHat, p0, p1} : Set _).Finite).isCompact_convexHull (𝕜 := ℝ)
  have hD_conv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    simp only [D, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith
  have hxHatOpt : LinearProgramming.IsIneqPrimalOptimal AHat bHat cHat xHat := by
    rw [LinearProgramming.isIneqPrimalOptimal_iff]
    refine ⟨LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
      fun x hx ↦ ?_⟩
    · fin_cases i; simp [AHat, bHat, xHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [xHat]
    · have h0 := hx.le_mulVec 0
      simp only [AHat, bHat, cHat, xHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_zero, add_zero] at h0 ⊢
      linarith
  have h00_mem : ![(0 : ℝ), 0] ∈ {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible H D c A b x} := by
    refine ⟨p1.1, p1.2.1, p1.2.2, wcepFeasible_iff.mpr ⟨hp1_mem, ?_, by norm_num [D]⟩⟩
    rw [LinearProgramming.isIneqPrimalOptimal_iff]
    refine ⟨LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
      fun x hx ↦ ?_⟩
    · fin_cases i; simp [p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num
    · have hx0 := hx.nonneg 0; have hx1 := hx.nonneg 1
      simp only [p1, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, one_mul, add_zero]
      linarith
  have h02_mem : ![(0 : ℝ), 2] ∈ {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible H D c A b x} := by
    refine ⟨p0.1, p0.2.1, p0.2.2, wcepFeasible_iff.mpr ⟨hp0_mem, ?_, by norm_num [D]⟩⟩
    rw [LinearProgramming.isIneqPrimalOptimal_iff]
    refine ⟨LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
      fun _ _ ↦ by simp [p0]⟩
    · fin_cases i; simp [p0, AHat, bHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num
  have hH_decomp : ∀ p ∈ H,
      ∃ lHat l0 l1 : ℝ, 0 ≤ lHat ∧ 0 ≤ l0 ∧ 0 ≤ l1 ∧ lHat + l0 + l1 = 1 ∧
        p = lHat • pHat + l0 • p0 + l1 • p1 := by
    let S : Set ((Fin 2 → ℝ) × Matrix (Fin 1) (Fin 2) ℝ × (Fin 1 → ℝ)) :=
      {p | ∃ lHat l0 l1 : ℝ, 0 ≤ lHat ∧ 0 ≤ l0 ∧ 0 ≤ l1 ∧ lHat + l0 + l1 = 1 ∧
        p = lHat • pHat + l0 • p0 + l1 • p1}
    have hS_conv : Convex ℝ S := by
      rintro p ⟨a1, a2, a3, ha1, ha2, ha3, hasum, rfl⟩ q ⟨b1, b2, b3, hb1, hb2, hb3, hbsum, rfl⟩
        u v hu hv huv
      refine ⟨u * a1 + v * b1, u * a2 + v * b2, u * a3 + v * b3,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      simp only [smul_add, add_smul, mul_smul]; abel
    have hsub : ({pHat, p0, p1} : Set _) ⊆ S := by
      rintro p (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    exact convexHull_min hsub hS_conv
  have h01_not_mem : ![(0 : ℝ), 1] ∉ {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible H D c A b x} := by
    rintro ⟨c, A, b, hfeas⟩
    rw [wcepFeasible_iff] at hfeas
    rcases hfeas with ⟨hpH, hxOpt, _⟩
    obtain ⟨lHat, l0, l1, hlHat, hl0, hl1, hsum, hpEq⟩ := hH_decomp (c, A, b) hpH
    have hc_eq : c = lHat • pHat.1 + l0 • p0.1 + l1 • p1.1 := congrArg Prod.fst hpEq
    have hA_eq : A = lHat • pHat.2.1 + l0 • p0.2.1 + l1 • p1.2.1 :=
      congrArg (fun q ↦ q.2.1) hpEq
    have hb_eq : b = lHat • pHat.2.2 + l0 • p0.2.2 + l1 • p1.2.2 :=
      congrArg (fun q ↦ q.2.2) hpEq
    have hrow := hxOpt.isIneqPrimalFeasible.le_mulVec 0
    rw [hA_eq, hb_eq] at hrow
    simp only [pHat, p0, p1, AHat, bHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero] at hrow
    change lHat * 2 + l0 * 2 ≤ 0 + (lHat * 1 + l0 * 1 + l1 * 0) at hrow
    have hl1_eq : l1 = 1 := by linarith
    have hlHat_eq : lHat = 0 := by linarith
    have hl0_eq : l0 = 0 := by linarith
    have h00_feas : LinearProgramming.IsIneqPrimalFeasible A b ![(0 : ℝ), 0] := by
      rw [LinearProgramming.isIneqPrimalFeasible_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i
        rw [hA_eq, hb_eq, hlHat_eq, hl0_eq, hl1_eq]
        simp [p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · fin_cases j <;> norm_num
    have hle := hxOpt.le_dotProduct h00_feas
    rw [hc_eq, hlHat_eq, hl0_eq, hl1_eq] at hle
    simp only [zero_smul, zero_add, one_smul, p1, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero] at hle
    linarith
  refine ⟨H, D, cHat, xHat, AHat, bHat, convex_convexHull ℝ _, hH_compact, hD_conv,
    hpHat_mem, hxHatOpt, by norm_num [D, xHat], hp0_mem, h00_mem, h02_mem, h01_not_mem, ?_⟩
  intro hconv
  have hmid := hconv h00_mem h02_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • ![(0 : ℝ), 0] + (1 / 2 : ℝ) • ![(0 : ℝ), 2] = ![(0 : ℝ), 1] := by
    ext j; fin_cases j <;> norm_num
  rw [hmid_eq] at hmid
  exact h01_not_mem hmid

/-- When `(0, AHat, bHat) ∈ H` and every parameter tuple in `H` has fixed constraints
`A = AHat` and `b = bHat`, the `x`-space projection of `wcepFeasible` coincides with the primal
feasible region of `(AHat, bHat)` intersected with `D`. -/
theorem wcep_xProj_eq_feasible_inter_of_zero_mem {m n : Type*} [Fintype n]
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {AHat : Matrix m n ℝ} {bHat : m → ℝ}
    (hzero : (0, AHat, bHat) ∈ H)
    (hfixed : ∀ c A b, (c, A, b) ∈ H → A = AHat ∧ b = bHat) :
    {x : n → ℝ | ∃ c A b, wcepFeasible H D c A b x} =
      {x : n → ℝ | LinearProgramming.IsIneqPrimalFeasible AHat bHat x} ∩ D := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, wcepFeasible_iff]
  constructor
  · rintro ⟨c, A, b, hH, hxOpt, hxD⟩
    obtain ⟨rfl, rfl⟩ := hfixed c A b hH
    exact ⟨hxOpt.isIneqPrimalFeasible, hxD⟩
  · rintro ⟨hxFeas, hxD⟩
    refine ⟨0, AHat, bHat, hzero, ?_, hxD⟩
    rw [LinearProgramming.isIneqPrimalOptimal_iff]
    exact ⟨hxFeas, fun _ _ ↦ by simp⟩

/-- Repaired proposition: if `D` is convex, `(0, AHat, bHat) ∈ H`, and `(A, b)` is fixed to
`(AHat, bHat)` on `H`, then the `x`-space projection of the feasible region of `WCEP` is
convex. -/
theorem wcep_xProj_convex_of_zero_mem {m n : Type*} [Fintype n]
    {H : Set ((n → ℝ) × Matrix m n ℝ × (m → ℝ))} {D : Set (n → ℝ)}
    {AHat : Matrix m n ℝ} {bHat : m → ℝ}
    (hD : Convex ℝ D)
    (hzero : (0, AHat, bHat) ∈ H)
    (hfixed : ∀ c A b, (c, A, b) ∈ H → A = AHat ∧ b = bHat) :
    Convex ℝ {x : n → ℝ | ∃ c A b, wcepFeasible H D c A b x} := by
  rw [wcep_xProj_eq_feasible_inter_of_zero_mem hzero hfixed]
  have hfeas_conv :
      Convex ℝ {x : n → ℝ | LinearProgramming.IsIneqPrimalFeasible AHat bHat x} := by
    intro x hx y hy a b ha hb hab
    rw [Set.mem_ofPred_eq, LinearProgramming.isIneqPrimalFeasible_iff] at hx hy ⊢
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : a * bHat i ≤ a * (AHat *ᵥ x) i := mul_le_mul_of_nonneg_left (hx.1 i) ha
      have h2 : b * bHat i ≤ b * (AHat *ᵥ y) i := mul_le_mul_of_nonneg_left (hy.1 i) hb
      have hsum : (a + b) * bHat i = bHat i := by rw [hab, one_mul]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hx_j := hx.2 j; have hy_j := hy.2 j; nlinarith
  exact hfeas_conv.inter hD

end ZeroCostXProjection

/-! ### Non-convexity of the `x`-space projection -/

section NonconvexXProjection

/-- Constraint matrix `![![-1, -1], ![-1, 1]]` encoding `x₁ + x₂ ≤ 2` and `x₁ - x₂ ≤ 0`. -/
def nonconvexXA : Matrix (Fin 2) (Fin 2) ℝ := ![![-1, -1], ![-1, 1]]

/-- Definitional unfolding of `nonconvexXA`. -/
theorem nonconvexXA_def : nonconvexXA = ![![-1, -1], ![-1, 1]] := (rfl)

/-- Right-hand side `![-2, 0]` encoding `x₁ + x₂ ≤ 2` and `x₁ - x₂ ≤ 0`. -/
def nonconvexXB : Fin 2 → ℝ := ![-2, 0]

/-- Definitional unfolding of `nonconvexXB`. -/
theorem nonconvexXB_def : nonconvexXB = ![-2, 0] := (rfl)

/-- Mutable parameter space for cost vectors `-c` with `c ∈ {1} × [-1, 1]`. -/
def nonconvexXH : Set ((Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ)) :=
  {p | ∃ c : Fin 2 → ℝ, c 0 = 1 ∧ -1 ≤ c 1 ∧ c 1 ≤ 1 ∧ p = (-c, nonconvexXA, nonconvexXB)}

/-- Definitional unfolding of `nonconvexXH`. -/
theorem nonconvexXH_def :
    nonconvexXH =
      {p | ∃ c : Fin 2 → ℝ, c 0 = 1 ∧ -1 ≤ c 1 ∧ c 1 ≤ 1 ∧ p = (-c, nonconvexXA, nonconvexXB)} :=
  (rfl)

/-- Favored solution space `Set.univ` (since `x ≥ 0` is already part of primal feasibility). -/
def nonconvexXD : Set (Fin 2 → ℝ) := Set.univ

/-- Definitional unfolding of `nonconvexXD`. -/
theorem nonconvexXD_def : nonconvexXD = Set.univ := (rfl)

private lemma nonconvexX_rows (x : Fin 2 → ℝ) :
    ((nonconvexXA *ᵥ x) 0 = -x 0 - x 1 ∧ nonconvexXB 0 = -2) ∧
      ((nonconvexXA *ᵥ x) 1 = -x 0 + x 1 ∧ nonconvexXB 1 = 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [nonconvexXA_def, nonconvexXB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem nonconvexX_feasible_iff {x : Fin 2 → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible nonconvexXA nonconvexXB x ↔
      x 0 + x 1 ≤ 2 ∧ x 0 ≤ x 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff]
  obtain ⟨⟨hm0, hb0⟩, ⟨hm1, hb1⟩⟩ := nonconvexX_rows x
  constructor
  · rintro ⟨hA, hx⟩
    have h0 : -2 ≤ -x 0 - x 1 := by simpa [hm0, hb0] using hA 0
    have h1 : 0 ≤ -x 0 + x 1 := by simpa [hm1, hb1] using hA 1
    exact ⟨by linarith, by linarith, hx 0, hx 1⟩
  · rintro ⟨hsum, hdiff, hx0, hx1⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · change nonconvexXB 0 ≤ (nonconvexXA *ᵥ x) 0; linarith
      · change nonconvexXB 1 ≤ (nonconvexXA *ᵥ x) 1; linarith
    · fin_cases j <;> assumption

/-- The vertex `(0, 2)` lies in the `x`-space projection (via `c = (1, 1)`). -/
theorem nonconvexX_mem_xProj_zero_two :
    ![(0 : ℝ), 2] ∈ {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible nonconvexXH nonconvexXD c A b x} := by
  refine ⟨-![(1 : ℝ), 1], nonconvexXA, nonconvexXB,
    wcepFeasible_iff.mpr ⟨⟨![(1 : ℝ), 1], by norm_num, by norm_num, by norm_num, rfl⟩, ?_,
      trivial⟩⟩
  rw [LinearProgramming.isIneqPrimalOptimal_iff]
  refine ⟨nonconvexX_feasible_iff.mpr (by norm_num), fun x hx ↦ ?_⟩
  rcases nonconvexX_feasible_iff.mp hx with ⟨hsum, _, _, _⟩
  simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_mul, one_mul, mul_zero]
  linarith

/-- The vertex `(0, 0)` lies in the `x`-space projection (via `c = (1, -1)`). -/
theorem nonconvexX_mem_xProj_zero_zero :
    ![(0 : ℝ), 0] ∈ {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible nonconvexXH nonconvexXD c A b x} := by
  refine ⟨-![(1 : ℝ), -1], nonconvexXA, nonconvexXB,
    wcepFeasible_iff.mpr ⟨⟨![(1 : ℝ), -1], by norm_num, by norm_num, by norm_num, rfl⟩, ?_,
      trivial⟩⟩
  rw [LinearProgramming.isIneqPrimalOptimal_iff]
  refine ⟨nonconvexX_feasible_iff.mpr (by norm_num), fun x hx ↦ ?_⟩
  rcases nonconvexX_feasible_iff.mp hx with ⟨_, hdiff, _, _⟩
  simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_mul, one_mul, mul_zero, neg_neg]
  linarith

/-- The midpoint `(0, 1)` of `(0, 2)` and `(0, 0)` is not in the `x`-space projection. -/
theorem nonconvexX_not_mem_xProj_midpoint :
    ![(0 : ℝ), 1] ∉ {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible nonconvexXH nonconvexXD c A b x} := by
  rintro ⟨c', A, b, hfeas⟩
  rw [wcepFeasible_iff] at hfeas
  rcases hfeas with ⟨⟨c, hc0, _, _, hpEq⟩, hxOpt, _⟩
  injection hpEq with hc' hAb
  injection hAb with hA hb
  subst hc' hA hb
  rcases lt_trichotomy (c 1) 0 with hneg | hzero | hpos
  · have hle := hxOpt.le_dotProduct (nonconvexX_feasible_iff.mpr (by norm_num) :
      LinearProgramming.IsIneqPrimalFeasible nonconvexXA nonconvexXB ![(0 : ℝ), 0])
    simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, zero_add, add_zero] at hle
    linarith
  · have hle := hxOpt.le_dotProduct (nonconvexX_feasible_iff.mpr (by norm_num) :
      LinearProgramming.IsIneqPrimalFeasible nonconvexXA nonconvexXB ![(1 : ℝ), 1])
    simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, hc0, hzero, neg_zero, add_zero] at hle
    linarith
  · have hle := hxOpt.le_dotProduct (nonconvexX_feasible_iff.mpr (by norm_num) :
      LinearProgramming.IsIneqPrimalFeasible nonconvexXA nonconvexXB ![(0 : ℝ), 2])
    simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, zero_add] at hle
    linarith

/-- The `x`-space projection of the feasible region of `WCEP` is not convex in general. -/
theorem nonconvexX_xProj_not_convex :
    ¬ Convex ℝ {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible nonconvexXH nonconvexXD c A b x} := by
  intro hconv
  have hmid := hconv nonconvexX_mem_xProj_zero_two nonconvexX_mem_xProj_zero_zero
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • ![(0 : ℝ), 2] + (1 / 2 : ℝ) • ![(0 : ℝ), 0] = ![(0 : ℝ), 1] := by
    ext j; fin_cases j <;> norm_num
  rw [hmid_eq] at hmid
  exact nonconvexX_not_mem_xProj_midpoint hmid

/-- Consequently, the `(x, y)`-space projection of the single-level bilinear reformulation
`WCEP'` is also not convex in general. -/
theorem nonconvexX_xyProj_not_convex :
    ¬ Convex ℝ {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      ∃ c A b, wcepDualFeasible nonconvexXH nonconvexXD c A b p.1 p.2} := by
  intro hconv
  apply nonconvexX_xProj_not_convex
  have himg := hconv.linear_image (LinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  have heq : LinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) ''
      {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) |
        ∃ c A b, wcepDualFeasible nonconvexXH nonconvexXD c A b p.1 p.2} =
      {x : Fin 2 → ℝ | ∃ c A b, wcepFeasible nonconvexXH nonconvexXD c A b x} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.fst_apply, Prod.exists]
    constructor
    · rintro ⟨x', y, ⟨c, A, b, hdual⟩, rfl⟩
      exact ⟨c, A, b, exists_wcepDualFeasible_iff_wcepFeasible.mp ⟨y, hdual⟩⟩
    · rintro ⟨c, A, b, hfeas⟩
      obtain ⟨y, hdual⟩ := exists_wcepDualFeasible_iff_wcepFeasible.mpr hfeas
      exact ⟨x, y, ⟨c, A, b, hdual⟩, rfl⟩
  rwa [heq] at himg

end NonconvexXProjection

end Papers.arxiv_2405_15431
