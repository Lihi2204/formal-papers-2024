module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Voracek, Tomas Werner, "Convergence
   of Some Convex Message Passing Algorithms to a Fixed Point", arXiv:2403.07004 (v1),
   https://arxiv.org/abs/2403.07004. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2403_07004.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mid-Point Rule in Coordinate Descent and Cycling Counterexamples

Formalization of Section 4 ("Mid-point Rule in Coordinate Descent") of Voráček and Werner,
establishing that coordinate descent equipped with the interval mid-point tie-breaking rule
can cycle both on a 12-vertex polytope $M \subset \mathbb{R}^3$ with constant objective and on
an unconstrained pointwise maximum of 13 affine functions in $\mathbb{R}^3$.

## Main declarations

- `Papers.arxiv_2403_07004.coordMinimizerSet`: univariate coordinate minimizer set of $f$.
- `Papers.arxiv_2403_07004.constrainedCoordSet`: univariate feasible slice of a constraint
  set $K$.
- `Papers.arxiv_2403_07004.midpointRuleStep`, `midpointRuleSweep`, `midpointRuleIter`:
  coordinate step, cyclic sweep, and outer iteration sequence of the interval mid-point rule.
- `Papers.arxiv_2403_07004.cycleVertices`, `cyclePolytope`: the 12 vertices and their convex
  hull $\mathrm{conv}\, M \subset \mathbb{R}^3$.
- `Papers.arxiv_2403_07004.cycleHalfspaceNormal`, `cycleHalfspaceRhs`: the 12 strict supporting
  hyperplanes separating each vertex of $M$.
- `Papers.arxiv_2403_07004.cycleVertices_mem_extremePoints`: every vertex of $M$ is an extreme
  point of $\mathrm{conv}\, M$.
- `Papers.arxiv_2403_07004.midpoint_constrained_cycles`: 6-step cycling and non-convergence on
  $\mathrm{conv}\, M$.
- `Papers.arxiv_2403_07004.cycleUnconstrainedObj`, `cycleMatrix`, `cycleOffset`,
  `cycleUnconstrainedObj_eq_maxAffineObj`, `midpoint_unconstrained_cycles`: representation as a
  pointwise maximum of affine functions and 6-step cycling in the unconstrained setting.

## Source correspondence

- `main.tex` (`arXiv:2403.07004v1`), Section 4
  (`\ref{sec:midpoint}`): Proposition on cycling of the mid-point rule, Table
  `\ref{tab:midpoint_points}`, Inequalities `\ref{eq:midpoint_hyperplanes}`, and Equation
  `\ref{eq:fun-cycle}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_07004

open scoped Matrix
open Filter Topology

public section

/-! ### General Interval-Midpoint Coordinate Descent Rule -/

/-- Set of coordinate minimizers `t ∈ ℝ` of `s ↦ f (Function.update x j s)` along coordinate `j`. -/
def coordMinimizerSet {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n) : Set ℝ :=
  {t : ℝ | ∀ s : ℝ, f (Function.update x j t) ≤ f (Function.update x j s)}

lemma coordMinimizerSet_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    coordMinimizerSet f x j =
      {t : ℝ | ∀ s : ℝ, f (Function.update x j t) ≤ f (Function.update x j s)} := by
  rfl

@[simp]
lemma mem_coordMinimizerSet {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    t ∈ coordMinimizerSet f x j ↔ ∀ s : ℝ, f (Function.update x j t) ≤ f (Function.update x j s) :=
  Iff.rfl

/-- Set of feasible values `t ∈ ℝ` along coordinate `j` inside a constraint set `K`. -/
def constrainedCoordSet {n : ℕ} (K : Set (Fin n → ℝ)) (x : Fin n → ℝ) (j : Fin n) : Set ℝ :=
  {t : ℝ | Function.update x j t ∈ K}

lemma constrainedCoordSet_def {n : ℕ} (K : Set (Fin n → ℝ)) (x : Fin n → ℝ) (j : Fin n) :
    constrainedCoordSet K x j = {t : ℝ | Function.update x j t ∈ K} := by
  rfl

@[simp]
lemma mem_constrainedCoordSet {n : ℕ} (K : Set (Fin n → ℝ)) (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    t ∈ constrainedCoordSet K x j ↔ Function.update x j t ∈ K :=
  Iff.rfl

/-- Single coordinate update under the interval mid-point rule: updates coordinate `j` to the
midpoint `(sInf (S x j) + sSup (S x j)) / 2` of the univariate minimizer/feasible set `S x j`. -/
noncomputable def midpointRuleStep {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ)
    (j : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=
  Function.update x j ((sInf (S x j) + sSup (S x j)) / 2)

lemma midpointRuleStep_def {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ)
    (j : Fin n) (x : Fin n → ℝ) :
    midpointRuleStep S j x = Function.update x j ((sInf (S x j) + sSup (S x j)) / 2) := by
  rfl

@[simp]
lemma midpointRuleStep_self {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ)
    (j : Fin n) (x : Fin n → ℝ) :
    midpointRuleStep S j x j = (sInf (S x j) + sSup (S x j)) / 2 := by
  simp [midpointRuleStep]

@[simp]
lemma midpointRuleStep_of_ne {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ)
    {j k : Fin n} (hjk : k ≠ j) (x : Fin n → ℝ) :
    midpointRuleStep S j x k = x k := by
  simp [midpointRuleStep, hjk]

lemma midpointRuleStep_eq_of_Icc {n : ℕ} {S : (Fin n → ℝ) → Fin n → Set ℝ}
    {j : Fin n} {x : Fin n → ℝ} {a b : ℝ} (hab : a ≤ b) (hS : S x j = Set.Icc a b) :
    midpointRuleStep S j x = Function.update x j ((a + b) / 2) := by
  rw [midpointRuleStep, hS, csInf_Icc hab, csSup_Icc hab]

lemma midpointRuleStep_eq_of_singleton {n : ℕ} {S : (Fin n → ℝ) → Fin n → Set ℝ}
    {j : Fin n} {x : Fin n → ℝ} {a : ℝ} (hS : S x j = {a}) :
    midpointRuleStep S j x = Function.update x j a := by
  rw [midpointRuleStep, hS, csInf_singleton, csSup_singleton, add_self_div_two]

/-- Partial cyclic sweep applying the interval mid-point rule across `k` coordinates in cyclic
order `(1, 2, ..., n - 1, 0) mod n`. -/
noncomputable def midpointRuleSweepPrefix {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ) :
    (k : ℕ) → k ≤ n → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, x => x
  | k + 1, hk, x =>
    let j : Fin n := ⟨(k + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩
    midpointRuleStep S j (midpointRuleSweepPrefix S k (Nat.le_of_lt hk) x)

@[simp]
lemma midpointRuleSweepPrefix_zero {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ)
    (h0 : 0 ≤ n) (x : Fin n → ℝ) :
    midpointRuleSweepPrefix S 0 h0 x = x := by
  rfl

@[simp]
lemma midpointRuleSweepPrefix_succ {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ)
    (k : ℕ) (hk : k + 1 ≤ n) (x : Fin n → ℝ) :
    midpointRuleSweepPrefix S (k + 1) hk x =
      midpointRuleStep S ⟨(k + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩
        (midpointRuleSweepPrefix S k (Nat.le_of_lt hk) x) := by
  rfl

/-- One full cyclic sweep of coordinate descent with the interval mid-point rule. -/
noncomputable def midpointRuleSweep {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  midpointRuleSweepPrefix S n le_rfl x

lemma midpointRuleSweep_def {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ) (x : Fin n → ℝ) :
    midpointRuleSweep S x = midpointRuleSweepPrefix S n le_rfl x := by
  rfl

/-- Outer iteration sequence generated by cyclic sweeps of the interval mid-point rule starting
from `x₀`. -/
noncomputable def midpointRuleIter {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ)
    (x₀ : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => x₀
  | t + 1 => midpointRuleSweep S (midpointRuleIter S x₀ t)

@[simp]
lemma midpointRuleIter_zero {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ) (x₀ : Fin n → ℝ) :
    midpointRuleIter S x₀ 0 = x₀ := by
  rfl

@[simp]
lemma midpointRuleIter_succ {n : ℕ} (S : (Fin n → ℝ) → Fin n → Set ℝ)
    (x₀ : Fin n → ℝ) (t : ℕ) :
    midpointRuleIter S x₀ (t + 1) = midpointRuleSweep S (midpointRuleIter S x₀ t) := by
  rfl

/-! ### The 12-Point Polytope `M ⊂ ℝ³` and Supporting Halfspaces -/

/-- The 12 vertices `M ⊂ ℝ³` from Table `tab:midpoint_points`. -/
def cycleVertices : Fin 12 → (Fin 3 → ℝ)
  | 0 => ![-2, 0, 0]
  | 1 => ![2, 0, 0]
  | 2 => ![0, -1, 0]
  | 3 => ![0, 3, 0]
  | 4 => ![0, 1, -1]
  | 5 => ![0, 1, 3]
  | 6 => ![-1, 1, 1]
  | 7 => ![3, 1, 1]
  | 8 => ![1, -2, 1]
  | 9 => ![1, 2, 1]
  | 10 => ![1, 0, -2]
  | 11 => ![1, 0, 2]

/-- The polytope `conv M ⊂ ℝ³` defined as the convex hull of the 12 points `cycleVertices`. -/
def cyclePolytope : Set (Fin 3 → ℝ) :=
  convexHull ℝ (Set.range cycleVertices)

lemma cyclePolytope_def :
    cyclePolytope = convexHull ℝ (Set.range cycleVertices) := by
  rfl

lemma cycleVertices_mem_cyclePolytope (k : Fin 12) :
    cycleVertices k ∈ cyclePolytope :=
  subset_convexHull ℝ (Set.range cycleVertices) (Set.mem_range_self k)

/-- Outward normal vectors of the 12 supporting halfspaces in `eq:midpoint_hyperplanes`. -/
noncomputable def cycleHalfspaceNormal : Fin 12 → (Fin 3 → ℝ)
  | 0 => ![-1, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![0, -1, 0]
  | 3 => ![0, 1, 0]
  | 4 => ![0, 0, -1]
  | 5 => ![0, 0, 1]
  | 6 => ![8, -5, -(7 / 2)]
  | 7 => ![-(7 / 2), -8, -5]
  | 8 => ![-5, 7 / 2, -8]
  | 9 => ![-8, 5, 7 / 2]
  | 10 => ![7 / 2, 8, 5]
  | 11 => ![5, -(7 / 2), 8]

/-- Right-hand side bounds of the 12 supporting halfspaces in `eq:midpoint_hyperplanes`. -/
noncomputable def cycleHalfspaceRhs : Fin 12 → ℝ
  | 0 => 2
  | 1 => 3
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | 5 => 3
  | 6 => 16
  | 7 => 8
  | 8 => 23 / 2
  | 9 => 33 / 2
  | 10 => 49 / 2
  | 11 => 21

private def supportingHyperplaneIndex : Fin 12 → Fin 12
  | 0 => 0
  | 1 => 6
  | 2 => 7
  | 3 => 3
  | 4 => 8
  | 5 => 5
  | 6 => 9
  | 7 => 1
  | 8 => 2
  | 9 => 10
  | 10 => 4
  | 11 => 11

private noncomputable def halfspaceLinear (h : Fin 12) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin 3, cycleHalfspaceNormal h i * x i
  map_add' x y := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [Finset.mul_sum, mul_left_comm]

private lemma halfspaceLinear_apply (h : Fin 12) (x : Fin 3 → ℝ) :
    halfspaceLinear h x =
      cycleHalfspaceNormal h 0 * x 0 + cycleHalfspaceNormal h 1 * x 1 +
        cycleHalfspaceNormal h 2 * x 2 := by
  simp [halfspaceLinear, Fin.sum_univ_three, add_assoc]

private lemma halfspaceLinear_cycleVertices_le (h k : Fin 12) :
    halfspaceLinear h (cycleVertices k) ≤ cycleHalfspaceRhs h := by
  fin_cases h <;> fin_cases k <;>
    simp [halfspaceLinear_apply, cycleHalfspaceNormal, cycleVertices, cycleHalfspaceRhs] <;>
    norm_num

private lemma halfspaceLinear_supporting_eq (k : Fin 12) :
    halfspaceLinear (supportingHyperplaneIndex k) (cycleVertices k) =
      cycleHalfspaceRhs (supportingHyperplaneIndex k) := by
  fin_cases k <;>
    simp [supportingHyperplaneIndex, halfspaceLinear_apply, cycleHalfspaceNormal,
      cycleVertices, cycleHalfspaceRhs] <;>
    norm_num

private lemma halfspaceLinear_supporting_lt {k k' : Fin 12} (hne : k' ≠ k) :
    halfspaceLinear (supportingHyperplaneIndex k) (cycleVertices k') <
      cycleHalfspaceRhs (supportingHyperplaneIndex k) := by
  fin_cases k <;> fin_cases k' <;>
    (first
      | exact absurd rfl hne
      | simp [supportingHyperplaneIndex, halfspaceLinear_apply, cycleHalfspaceNormal,
          cycleVertices, cycleHalfspaceRhs]) <;>
    norm_num

lemma halfspaceLinear_le_of_mem_cyclePolytope {x : Fin 3 → ℝ}
    (hx : x ∈ cyclePolytope) (h : Fin 12) :
    ∑ i : Fin 3, cycleHalfspaceNormal h i * x i ≤ cycleHalfspaceRhs h := by
  change halfspaceLinear h x ≤ cycleHalfspaceRhs h
  have hconv : Convex ℝ {y : Fin 3 → ℝ | halfspaceLinear h y ≤ cycleHalfspaceRhs h} := by
    intro u hu v hv a b ha hb hab
    change halfspaceLinear h (a • u + b • v) ≤ cycleHalfspaceRhs h
    change halfspaceLinear h u ≤ cycleHalfspaceRhs h at hu
    change halfspaceLinear h v ≤ cycleHalfspaceRhs h at hv
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      a * halfspaceLinear h u + b * halfspaceLinear h v
          ≤ a * cycleHalfspaceRhs h + b * cycleHalfspaceRhs h :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = (a + b) * cycleHalfspaceRhs h := by ring
      _ = cycleHalfspaceRhs h := by rw [hab, one_mul]
  have hsub : Set.range cycleVertices ⊆
      {y : Fin 3 → ℝ | halfspaceLinear h y ≤ cycleHalfspaceRhs h} := by
    rintro _ ⟨k, rfl⟩
    exact halfspaceLinear_cycleVertices_le h k
  exact convexHull_min hsub hconv hx

private lemma eq_cycleVertex_of_mem_cyclePolytope_of_support {x : Fin 3 → ℝ}
    (hx : x ∈ cyclePolytope) (k : Fin 12)
    (hsupp : halfspaceLinear (supportingHyperplaneIndex k) x =
      cycleHalfspaceRhs (supportingHyperplaneIndex k)) :
    x = cycleVertices k := by
  let h := supportingHyperplaneIndex k
  rw [cyclePolytope, convexHull_range_eq_exists_affineCombination] at hx
  rcases hx with ⟨s, w, hw_nonneg, hw_sum, hx_comb⟩
  have hx_lin : x = ∑ i ∈ s, w i • cycleVertices i := by
    rw [← hx_comb, Finset.affineCombination_eq_linear_combination s cycleVertices w hw_sum]
  have hsum_zero :
      ∑ i ∈ s, w i * (cycleHalfspaceRhs h - halfspaceLinear h (cycleVertices i)) = 0 := by
    have h1 : ∑ i ∈ s, w i * halfspaceLinear h (cycleVertices i) = cycleHalfspaceRhs h := by
      have hlin_x := congrArg (halfspaceLinear h) hx_lin
      rw [hsupp, map_sum] at hlin_x
      simp only [map_smul, smul_eq_mul] at hlin_x
      exact hlin_x.symm
    calc
      ∑ i ∈ s, w i * (cycleHalfspaceRhs h - halfspaceLinear h (cycleVertices i))
          = (∑ i ∈ s, w i) * cycleHalfspaceRhs h -
              ∑ i ∈ s, w i * halfspaceLinear h (cycleVertices i) := by
            simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = 1 * cycleHalfspaceRhs h - cycleHalfspaceRhs h := by rw [hw_sum, h1]
      _ = 0 := by ring
  have hterm_zero :
      ∀ i ∈ s, w i * (cycleHalfspaceRhs h - halfspaceLinear h (cycleVertices i)) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg] at hsum_zero
    · exact hsum_zero
    · intro i hi
      exact mul_nonneg (hw_nonneg i hi)
        (sub_nonneg.mpr (halfspaceLinear_cycleVertices_le h i))
  calc
    x = ∑ i ∈ s, w i • cycleVertices i := hx_lin
    _ = ∑ i ∈ s, w i • cycleVertices k := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        by_cases hik : i = k
        · subst hik; rfl
        · have hlt := halfspaceLinear_supporting_lt hik
          have hdiff : cycleHalfspaceRhs h - halfspaceLinear h (cycleVertices i) ≠ 0 :=
            sub_ne_zero.mpr (ne_of_gt hlt)
          have hwi : w i = 0 := (mul_eq_zero.mp (hterm_zero i hi)).resolve_right hdiff
          simp [hwi]
    _ = (∑ i ∈ s, w i) • cycleVertices k := by rw [← Finset.sum_smul]
    _ = cycleVertices k := by rw [hw_sum, one_smul]

/-- Every one of the 12 points in `cycleVertices` is an extreme point of `cyclePolytope`. -/
theorem cycleVertices_mem_extremePoints (k : Fin 12) :
    cycleVertices k ∈ Set.extremePoints ℝ cyclePolytope := by
  rw [mem_extremePoints]
  refine ⟨cycleVertices_mem_cyclePolytope k, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  let h := supportingHyperplaneIndex k
  have h1 : halfspaceLinear h x₁ ≤ cycleHalfspaceRhs h :=
    halfspaceLinear_le_of_mem_cyclePolytope hx₁ h
  have h2 : halfspaceLinear h x₂ ≤ cycleHalfspaceRhs h :=
    halfspaceLinear_le_of_mem_cyclePolytope hx₂ h
  have hlin_comb : a * halfspaceLinear h x₁ + b * halfspaceLinear h x₂ = cycleHalfspaceRhs h := by
    have happ := congrArg (halfspaceLinear h) hcomb
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      halfspaceLinear_supporting_eq k] at happ
    exact happ
  have heq1 : halfspaceLinear h x₁ = cycleHalfspaceRhs h := by
    by_contra hne1
    have hlt1 : halfspaceLinear h x₁ < cycleHalfspaceRhs h := lt_of_le_of_ne h1 hne1
    have hlt_sum :
        a * halfspaceLinear h x₁ + b * halfspaceLinear h x₂ < cycleHalfspaceRhs h := by
      calc
        a * halfspaceLinear h x₁ + b * halfspaceLinear h x₂
            < a * cycleHalfspaceRhs h + b * cycleHalfspaceRhs h :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt1 ha)
                (mul_le_mul_of_nonneg_left h2 (le_of_lt hb))
        _ = (a + b) * cycleHalfspaceRhs h := by ring
        _ = cycleHalfspaceRhs h := by rw [hab, one_mul]
    exact ne_of_lt hlt_sum hlin_comb
  have heq2 : halfspaceLinear h x₂ = cycleHalfspaceRhs h := by
    by_contra hne2
    have hlt2 : halfspaceLinear h x₂ < cycleHalfspaceRhs h := lt_of_le_of_ne h2 hne2
    have hlt_sum :
        a * halfspaceLinear h x₁ + b * halfspaceLinear h x₂ < cycleHalfspaceRhs h := by
      calc
        a * halfspaceLinear h x₁ + b * halfspaceLinear h x₂
            < a * cycleHalfspaceRhs h + b * cycleHalfspaceRhs h :=
              add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (le_of_lt ha))
                (mul_lt_mul_of_pos_left hlt2 hb)
        _ = (a + b) * cycleHalfspaceRhs h := by ring
        _ = cycleHalfspaceRhs h := by rw [hab, one_mul]
    exact ne_of_lt hlt_sum hlin_comb
  exact ⟨eq_cycleVertex_of_mem_cyclePolytope_of_support hx₁ k heq1,
    eq_cycleVertex_of_mem_cyclePolytope_of_support hx₂ k heq2⟩

/-! ### The 6 Cycle States and Constrained Cycling -/

/-- The 6 cycle states `z₀, ..., z₅` in the third column of Table `tab:midpoint_points`. -/
def cycleState : Fin 6 → (Fin 3 → ℝ)
  | 0 => ![0, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 1, 1]
  | 3 => ![1, 1, 1]
  | 4 => ![1, 0, 1]
  | 5 => ![1, 0, 0]

/-- Initial cycle point `z₀ = (0, 0, 0)`. -/
def cycleZ0 : Fin 3 → ℝ := cycleState 0

/-- Second cycle point `z₁ = (0, 1, 0)`. -/
def cycleZ1 : Fin 3 → ℝ := cycleState 1

/-- Third cycle point `z₂ = (0, 1, 1)`. -/
def cycleZ2 : Fin 3 → ℝ := cycleState 2

/-- Fourth cycle point `z₃ = (1, 1, 1)`. -/
def cycleZ3 : Fin 3 → ℝ := cycleState 3

/-- Fifth cycle point `z₄ = (1, 0, 1)`. -/
def cycleZ4 : Fin 3 → ℝ := cycleState 4

/-- Sixth cycle point `z₅ = (1, 0, 0)`. -/
def cycleZ5 : Fin 3 → ℝ := cycleState 5

private lemma Icc_subset_constrainedCoordSet_of_endpoints {x : Fin 3 → ℝ} {j : Fin 3}
    {a b : ℝ} (hab : a ≤ b)
    (ha : Function.update x j a ∈ cyclePolytope)
    (hb : Function.update x j b ∈ cyclePolytope) :
    Set.Icc a b ⊆ constrainedCoordSet cyclePolytope x j := by
  intro t ht
  rw [mem_constrainedCoordSet]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hta : t = a := le_antisymm ht.2 ht.1
    simpa [hta] using ha
  · have hden : 0 < b - a := sub_pos.mpr hlt
    have hθ0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hden)
    have hθ1 : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr ht.2) (le_of_lt hden)
    have hsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
      field_simp [ne_of_gt hden]
      ring
    have hvec :
        ((b - t) / (b - a)) • Function.update x j a +
          ((t - a) / (b - a)) • Function.update x j b = Function.update x j t := by
      ext i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]
        field_simp [ne_of_gt hden]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hij, smul_eq_mul]
        calc
          (b - t) / (b - a) * x i + (t - a) / (b - a) * x i
              = ((b - t) / (b - a) + (t - a) / (b - a)) * x i := by ring
          _ = x i := by rw [hsum, one_mul]
    rw [← hvec]
    exact convex_convexHull ℝ (Set.range cycleVertices) ha hb hθ1 hθ0 hsum

private lemma Icc_of_halfspace_bounds {x : Fin 3 → ℝ} {j : Fin 3} {a b : ℝ} {t : ℝ}
    (hall : ∀ h : Fin 12,
      ∑ i : Fin 3, cycleHalfspaceNormal h i * Function.update x j t i ≤ cycleHalfspaceRhs h)
    {hLo hHi : Fin 12}
    (hlo : ∑ i : Fin 3, cycleHalfspaceNormal hLo i * Function.update x j t i ≤
        cycleHalfspaceRhs hLo → a ≤ t)
    (hhi : ∑ i : Fin 3, cycleHalfspaceNormal hHi i * Function.update x j t i ≤
        cycleHalfspaceRhs hHi → t ≤ b) :
    t ∈ Set.Icc a b :=
  ⟨hlo (hall hLo), hhi (hall hHi)⟩

private lemma slice_Icc_z0 (t : ℝ)
    (hall : ∀ h : Fin 12,
      ∑ i : Fin 3, cycleHalfspaceNormal h i * Function.update cycleZ0 1 t i ≤
        cycleHalfspaceRhs h) :
    t ∈ Set.Icc (-1) 3 := by
  refine Icc_of_halfspace_bounds hall (hLo := 7) (hHi := 3) ?_ ?_
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ0, cycleState] at hle
    linarith
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ0, cycleState] at hle
    linarith

private lemma slice_Icc_z1 (t : ℝ)
    (hall : ∀ h : Fin 12,
      ∑ i : Fin 3, cycleHalfspaceNormal h i * Function.update cycleZ1 2 t i ≤
        cycleHalfspaceRhs h) :
    t ∈ Set.Icc (-1) 3 := by
  refine Icc_of_halfspace_bounds hall (hLo := 8) (hHi := 5) ?_ ?_
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ1, cycleState] at hle
    linarith
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ1, cycleState] at hle
    linarith

private lemma slice_Icc_z2 (t : ℝ)
    (hall : ∀ h : Fin 12,
      ∑ i : Fin 3, cycleHalfspaceNormal h i * Function.update cycleZ2 0 t i ≤
        cycleHalfspaceRhs h) :
    t ∈ Set.Icc (-1) 3 := by
  refine Icc_of_halfspace_bounds hall (hLo := 9) (hHi := 1) ?_ ?_
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ2, cycleState] at hle
    linarith
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ2, cycleState] at hle
    linarith

private lemma slice_Icc_z3 (t : ℝ)
    (hall : ∀ h : Fin 12,
      ∑ i : Fin 3, cycleHalfspaceNormal h i * Function.update cycleZ3 1 t i ≤
        cycleHalfspaceRhs h) :
    t ∈ Set.Icc (-2) 2 := by
  refine Icc_of_halfspace_bounds hall (hLo := 2) (hHi := 10) ?_ ?_
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ3, cycleState] at hle
    linarith
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ3, cycleState] at hle
    linarith

private lemma slice_Icc_z4 (t : ℝ)
    (hall : ∀ h : Fin 12,
      ∑ i : Fin 3, cycleHalfspaceNormal h i * Function.update cycleZ4 2 t i ≤
        cycleHalfspaceRhs h) :
    t ∈ Set.Icc (-2) 2 := by
  refine Icc_of_halfspace_bounds hall (hLo := 4) (hHi := 11) ?_ ?_
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ4, cycleState] at hle
    linarith
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ4, cycleState] at hle
    linarith

private lemma slice_Icc_z5 (t : ℝ)
    (hall : ∀ h : Fin 12,
      ∑ i : Fin 3, cycleHalfspaceNormal h i * Function.update cycleZ5 0 t i ≤
        cycleHalfspaceRhs h) :
    t ∈ Set.Icc (-2) 2 := by
  refine Icc_of_halfspace_bounds hall (hLo := 0) (hHi := 6) ?_ ?_
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ5, cycleState] at hle
    linarith
  · intro hle
    simp [Fin.sum_univ_three, cycleHalfspaceNormal, cycleHalfspaceRhs, cycleZ5, cycleState] at hle
    linarith

lemma constrainedCoordSet_cycleZ0 :
    constrainedCoordSet cyclePolytope cycleZ0 1 = Set.Icc (-1) 3 := by
  apply Set.Subset.antisymm
  · intro t ht
    exact slice_Icc_z0 t (halfspaceLinear_le_of_mem_cyclePolytope ht)
  · refine Icc_subset_constrainedCoordSet_of_endpoints (by norm_num) ?_ ?_
    · convert cycleVertices_mem_cyclePolytope 2 using 1
      ext i; fin_cases i <;> simp [cycleZ0, cycleState, cycleVertices]
    · convert cycleVertices_mem_cyclePolytope 3 using 1
      ext i; fin_cases i <;> simp [cycleZ0, cycleState, cycleVertices]

lemma constrainedCoordSet_cycleZ1 :
    constrainedCoordSet cyclePolytope cycleZ1 2 = Set.Icc (-1) 3 := by
  apply Set.Subset.antisymm
  · intro t ht
    exact slice_Icc_z1 t (halfspaceLinear_le_of_mem_cyclePolytope ht)
  · refine Icc_subset_constrainedCoordSet_of_endpoints (by norm_num) ?_ ?_
    · convert cycleVertices_mem_cyclePolytope 4 using 1
      ext i; fin_cases i <;> simp [cycleZ1, cycleState, cycleVertices]
    · convert cycleVertices_mem_cyclePolytope 5 using 1
      ext i; fin_cases i <;> simp [cycleZ1, cycleState, cycleVertices]

lemma constrainedCoordSet_cycleZ2 :
    constrainedCoordSet cyclePolytope cycleZ2 0 = Set.Icc (-1) 3 := by
  apply Set.Subset.antisymm
  · intro t ht
    exact slice_Icc_z2 t (halfspaceLinear_le_of_mem_cyclePolytope ht)
  · refine Icc_subset_constrainedCoordSet_of_endpoints (by norm_num) ?_ ?_
    · convert cycleVertices_mem_cyclePolytope 6 using 1
      ext i; fin_cases i <;> simp [cycleZ2, cycleState, cycleVertices]
    · convert cycleVertices_mem_cyclePolytope 7 using 1
      ext i; fin_cases i <;> simp [cycleZ2, cycleState, cycleVertices]

lemma constrainedCoordSet_cycleZ3 :
    constrainedCoordSet cyclePolytope cycleZ3 1 = Set.Icc (-2) 2 := by
  apply Set.Subset.antisymm
  · intro t ht
    exact slice_Icc_z3 t (halfspaceLinear_le_of_mem_cyclePolytope ht)
  · refine Icc_subset_constrainedCoordSet_of_endpoints (by norm_num) ?_ ?_
    · convert cycleVertices_mem_cyclePolytope 8 using 1
      ext i; fin_cases i <;> simp [cycleZ3, cycleState, cycleVertices]
    · convert cycleVertices_mem_cyclePolytope 9 using 1
      ext i; fin_cases i <;> simp [cycleZ3, cycleState, cycleVertices]

lemma constrainedCoordSet_cycleZ4 :
    constrainedCoordSet cyclePolytope cycleZ4 2 = Set.Icc (-2) 2 := by
  apply Set.Subset.antisymm
  · intro t ht
    exact slice_Icc_z4 t (halfspaceLinear_le_of_mem_cyclePolytope ht)
  · refine Icc_subset_constrainedCoordSet_of_endpoints (by norm_num) ?_ ?_
    · convert cycleVertices_mem_cyclePolytope 10 using 1
      ext i; fin_cases i <;> simp [cycleZ4, cycleState, cycleVertices]
    · convert cycleVertices_mem_cyclePolytope 11 using 1
      ext i; fin_cases i <;> simp [cycleZ4, cycleState, cycleVertices]

lemma constrainedCoordSet_cycleZ5 :
    constrainedCoordSet cyclePolytope cycleZ5 0 = Set.Icc (-2) 2 := by
  apply Set.Subset.antisymm
  · intro t ht
    exact slice_Icc_z5 t (halfspaceLinear_le_of_mem_cyclePolytope ht)
  · refine Icc_subset_constrainedCoordSet_of_endpoints (by norm_num) ?_ ?_
    · convert cycleVertices_mem_cyclePolytope 0 using 1
      ext i; fin_cases i <;> simp [cycleZ5, cycleState, cycleVertices]
    · convert cycleVertices_mem_cyclePolytope 1 using 1
      ext i; fin_cases i <;> simp [cycleZ5, cycleState, cycleVertices]

private lemma cycle_steps_of_Icc {S : (Fin 3 → ℝ) → Fin 3 → Set ℝ}
    (h0 : S cycleZ0 1 = Set.Icc (-1) 3)
    (h1 : S cycleZ1 2 = Set.Icc (-1) 3)
    (h2 : S cycleZ2 0 = Set.Icc (-1) 3)
    (h3 : S cycleZ3 1 = Set.Icc (-2) 2)
    (h4 : S cycleZ4 2 = Set.Icc (-2) 2)
    (h5 : S cycleZ5 0 = Set.Icc (-2) 2) :
    midpointRuleStep S 1 cycleZ0 = cycleZ1 ∧
    midpointRuleStep S 2 cycleZ1 = cycleZ2 ∧
    midpointRuleStep S 0 cycleZ2 = cycleZ3 ∧
    midpointRuleStep S 1 cycleZ3 = cycleZ4 ∧
    midpointRuleStep S 2 cycleZ4 = cycleZ5 ∧
    midpointRuleStep S 0 cycleZ5 = cycleZ0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [midpointRuleStep_eq_of_Icc (by norm_num) h0]
    ext i; fin_cases i
    · simp [cycleZ0, cycleZ1, cycleState]
    · simp [cycleZ0, cycleZ1, cycleState]; norm_num
    · simp [cycleZ0, cycleZ1, cycleState]
  · rw [midpointRuleStep_eq_of_Icc (by norm_num) h1]
    ext i; fin_cases i
    · simp [cycleZ1, cycleZ2, cycleState]
    · simp [cycleZ1, cycleZ2, cycleState]
    · simp [cycleZ1, cycleZ2, cycleState]; norm_num
  · rw [midpointRuleStep_eq_of_Icc (by norm_num) h2]
    ext i; fin_cases i
    · simp [cycleZ2, cycleZ3, cycleState]; norm_num
    · simp [cycleZ2, cycleZ3, cycleState]
    · simp [cycleZ2, cycleZ3, cycleState]
  · rw [midpointRuleStep_eq_of_Icc (by norm_num) h3]
    ext i; fin_cases i <;> simp [cycleZ3, cycleZ4, cycleState]
  · rw [midpointRuleStep_eq_of_Icc (by norm_num) h4]
    ext i; fin_cases i <;> simp [cycleZ4, cycleZ5, cycleState]
  · rw [midpointRuleStep_eq_of_Icc (by norm_num) h5]
    ext i; fin_cases i <;> simp [cycleZ5, cycleZ0, cycleState]

private lemma cycleZ3_ne_cycleZ0 : cycleZ3 ≠ cycleZ0 := by
  intro h
  have := congrFun h 0
  simp [cycleZ3, cycleZ0, cycleState] at this

private lemma iter_even_odd_and_not_tendsto {S : (Fin 3 → ℝ) → Fin 3 → Set ℝ}
    (hsweep0 : midpointRuleSweep S cycleZ0 = cycleZ3)
    (hsweep3 : midpointRuleSweep S cycleZ3 = cycleZ0) :
    (∀ k : ℕ, midpointRuleIter S cycleZ0 (2 * k) = cycleZ0) ∧
    (∀ k : ℕ, midpointRuleIter S cycleZ0 (2 * k + 1) = cycleZ3) ∧
    (¬ ∃ xStar, Tendsto (midpointRuleIter S cycleZ0) atTop (𝓝 xStar)) := by
  have heven : ∀ k : ℕ, midpointRuleIter S cycleZ0 (2 * k) = cycleZ0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx, midpointRuleIter_succ, midpointRuleIter_succ, ih, hsweep0, hsweep3]
  have hodd : ∀ k : ℕ, midpointRuleIter S cycleZ0 (2 * k + 1) = cycleZ3 := by
    intro k
    rw [midpointRuleIter_succ, heven k, hsweep0]
  refine ⟨heven, hodd, ?_⟩
  rintro ⟨xStar, hxStar⟩
  have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hlim0 : Tendsto (fun _ : ℕ ↦ cycleZ0) atTop (𝓝 xStar) := by
    have hcomp : Tendsto (fun k : ℕ ↦ midpointRuleIter S cycleZ0 (2 * k)) atTop (𝓝 xStar) :=
      hxStar.comp h2k
    simp only [heven] at hcomp
    exact hcomp
  have hlim3 : Tendsto (fun _ : ℕ ↦ cycleZ3) atTop (𝓝 xStar) := by
    have hcomp : Tendsto (fun k : ℕ ↦ midpointRuleIter S cycleZ0 (2 * k + 1)) atTop (𝓝 xStar) :=
      hxStar.comp h2k1
    simp only [hodd] at hcomp
    exact hcomp
  have hx0 : xStar = cycleZ0 := tendsto_nhds_unique hlim0 tendsto_const_nhds
  have hx3 : xStar = cycleZ3 := tendsto_nhds_unique hlim3 tendsto_const_nhds
  exact cycleZ3_ne_cycleZ0 (hx3.symm.trans hx0)

/-- Constrained cycling theorem (Section 4): coordinate descent with the interval mid-point
rule minimizing the constant zero objective on `cyclePolytope` from `z₀ = (0, 0, 0)` visits
`z₀ → z₁ → z₂ → z₃ → z₄ → z₅ → z₀` across 6 coordinate steps (2 cyclic sweeps) and does not
converge. -/
theorem midpoint_constrained_cycles :
    let S := constrainedCoordSet cyclePolytope
    midpointRuleStep S 1 cycleZ0 = cycleZ1 ∧
    midpointRuleStep S 2 cycleZ1 = cycleZ2 ∧
    midpointRuleStep S 0 cycleZ2 = cycleZ3 ∧
    midpointRuleStep S 1 cycleZ3 = cycleZ4 ∧
    midpointRuleStep S 2 cycleZ4 = cycleZ5 ∧
    midpointRuleStep S 0 cycleZ5 = cycleZ0 ∧
    (∀ k : ℕ, midpointRuleIter S cycleZ0 (2 * k) = cycleZ0) ∧
    (∀ k : ℕ, midpointRuleIter S cycleZ0 (2 * k + 1) = cycleZ3) ∧
    cycleZ3 ≠ cycleZ0 ∧
    (¬ ∃ xStar, Tendsto (midpointRuleIter S cycleZ0) atTop (𝓝 xStar)) := by
  dsimp only
  have hsteps := cycle_steps_of_Icc
    constrainedCoordSet_cycleZ0 constrainedCoordSet_cycleZ1 constrainedCoordSet_cycleZ2
    constrainedCoordSet_cycleZ3 constrainedCoordSet_cycleZ4 constrainedCoordSet_cycleZ5
  rcases hsteps with ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩
  have hsweep0 : midpointRuleSweep (constrainedCoordSet cyclePolytope) cycleZ0 = cycleZ3 := by
    simp [midpointRuleSweep, hs1, hs2, hs3]
  have hsweep3 : midpointRuleSweep (constrainedCoordSet cyclePolytope) cycleZ3 = cycleZ0 := by
    simp [midpointRuleSweep, hs4, hs5, hs6]
  rcases iter_even_odd_and_not_tendsto hsweep0 hsweep3 with ⟨heven, hodd, hnot⟩
  exact ⟨hs1, hs2, hs3, hs4, hs5, hs6, heven, hodd, cycleZ3_ne_cycleZ0, hnot⟩

/-! ### Unconstrained Piecewise-Affine Cycling Counterexample (`eq:fun-cycle`) -/

/-- The unconstrained piecewise-affine objective `f(x) = max(0, max_{k : Fin 12} (A x - b)_k)`
from Equation `eq:fun-cycle`. -/
noncomputable def cycleUnconstrainedObj (x : Fin 3 → ℝ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 12 ↦
    (∑ i : Fin 3, cycleHalfspaceNormal k i * x i) - cycleHalfspaceRhs k)

lemma cycleUnconstrainedObj_def (x : Fin 3 → ℝ) :
    cycleUnconstrainedObj x =
      max 0 (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 12 ↦
        (∑ i : Fin 3, cycleHalfspaceNormal k i * x i) - cycleHalfspaceRhs k) := by
  rfl

/-- 13-by-3 coefficient matrix representing `cycleUnconstrainedObj` as `maxAffineObj`. -/
noncomputable def cycleMatrix : Matrix (Fin 13) (Fin 3) ℝ :=
  Fin.cases 0 cycleHalfspaceNormal

/-- 13-dimensional offset vector representing `cycleUnconstrainedObj` as `maxAffineObj`. -/
noncomputable def cycleOffset : Fin 13 → ℝ :=
  Fin.cases 0 (fun k ↦ -cycleHalfspaceRhs k)

/-- `cycleUnconstrainedObj` is an instance of `maxAffineObj` with 13 affine functions in `ℝ³`. -/
theorem cycleUnconstrainedObj_eq_maxAffineObj (x : Fin 3 → ℝ) :
    cycleUnconstrainedObj x = maxAffineObj cycleMatrix cycleOffset x := by
  rw [cycleUnconstrainedObj, maxAffineObj_def]
  apply le_antisymm
  · apply max_le
    · have h0 :
          affineValue cycleMatrix cycleOffset x 0 ≤
            Finset.univ.sup' Finset.univ_nonempty (affineValue cycleMatrix cycleOffset x) :=
        Finset.le_sup' (affineValue cycleMatrix cycleOffset x) (Finset.mem_univ (0 : Fin 13))
      have h0eq : affineValue cycleMatrix cycleOffset x 0 = 0 := by
        simp [cycleMatrix, cycleOffset]
      rwa [h0eq] at h0
    · rw [Finset.sup'_le_iff]
      intro k _
      have hk :
          affineValue cycleMatrix cycleOffset x (Fin.succ k) ≤
            Finset.univ.sup' Finset.univ_nonempty (affineValue cycleMatrix cycleOffset x) :=
        Finset.le_sup' (affineValue cycleMatrix cycleOffset x) (Finset.mem_univ (Fin.succ k))
      have hkeq :
          affineValue cycleMatrix cycleOffset x (Fin.succ k) =
            (∑ i : Fin 3, cycleHalfspaceNormal k i * x i) - cycleHalfspaceRhs k := by
        simp [cycleMatrix, cycleOffset, sub_eq_add_neg]
      rwa [hkeq] at hk
  · rw [Finset.sup'_le_iff]
    intro r _
    refine Fin.cases ?_ ?_ r
    · have h0eq : affineValue cycleMatrix cycleOffset x 0 = 0 := by
        simp [cycleMatrix, cycleOffset]
      rw [h0eq]
      exact le_max_left 0 _
    · intro k
      have hk :
          (∑ i : Fin 3, cycleHalfspaceNormal k i * x i) - cycleHalfspaceRhs k ≤
            Finset.univ.sup' Finset.univ_nonempty fun j : Fin 12 ↦
              (∑ i : Fin 3, cycleHalfspaceNormal j i * x i) - cycleHalfspaceRhs j :=
        Finset.le_sup' (fun j : Fin 12 ↦
          (∑ i : Fin 3, cycleHalfspaceNormal j i * x i) - cycleHalfspaceRhs j) (Finset.mem_univ k)
      have hkeq :
          affineValue cycleMatrix cycleOffset x (Fin.succ k) =
            (∑ i : Fin 3, cycleHalfspaceNormal k i * x i) - cycleHalfspaceRhs k := by
        simp [cycleMatrix, cycleOffset, sub_eq_add_neg]
      rw [hkeq]
      exact le_max_of_le_right hk

private lemma cycleUnconstrainedObj_nonneg (x : Fin 3 → ℝ) :
    0 ≤ cycleUnconstrainedObj x :=
  le_max_left 0 _

private lemma cycleUnconstrainedObj_le_zero_iff (x : Fin 3 → ℝ) :
    cycleUnconstrainedObj x ≤ 0 ↔
      ∀ k : Fin 12, ∑ i : Fin 3, cycleHalfspaceNormal k i * x i ≤ cycleHalfspaceRhs k := by
  simp [cycleUnconstrainedObj]

private lemma cycleUnconstrainedObj_eq_zero_of_mem_cyclePolytope {x : Fin 3 → ℝ}
    (hx : x ∈ cyclePolytope) :
    cycleUnconstrainedObj x = 0 :=
  le_antisymm
    ((cycleUnconstrainedObj_le_zero_iff x).mpr (halfspaceLinear_le_of_mem_cyclePolytope hx))
    (cycleUnconstrainedObj_nonneg x)

private lemma coordMinimizerSet_unconstrained_eq_of_slice {x : Fin 3 → ℝ} {j : Fin 3}
    {a b : ℝ} (ha : Function.update x j a ∈ cyclePolytope)
    (hsub : Set.Icc a b ⊆ constrainedCoordSet cyclePolytope x j)
    (hslice : ∀ t : ℝ,
      (∀ k : Fin 12,
        ∑ i : Fin 3, cycleHalfspaceNormal k i * Function.update x j t i ≤ cycleHalfspaceRhs k) →
      t ∈ Set.Icc a b) :
    coordMinimizerSet cycleUnconstrainedObj x j = Set.Icc a b := by
  apply Set.Subset.antisymm
  · intro t ht
    have hle : cycleUnconstrainedObj (Function.update x j t) ≤
        cycleUnconstrainedObj (Function.update x j a) := ht a
    rw [cycleUnconstrainedObj_eq_zero_of_mem_cyclePolytope ha,
      cycleUnconstrainedObj_le_zero_iff] at hle
    exact hslice t hle
  · intro t ht s
    have hmem : Function.update x j t ∈ cyclePolytope := hsub ht
    rw [cycleUnconstrainedObj_eq_zero_of_mem_cyclePolytope hmem]
    exact cycleUnconstrainedObj_nonneg _

lemma coordMinimizerSet_unconstrained_cycleZ0 :
    coordMinimizerSet cycleUnconstrainedObj cycleZ0 1 = Set.Icc (-1) 3 := by
  refine coordMinimizerSet_unconstrained_eq_of_slice ?_ ?_ slice_Icc_z0
  · exact (mem_constrainedCoordSet _ _ _ _).mp
      (constrainedCoordSet_cycleZ0.symm ▸ Set.left_mem_Icc.mpr (by norm_num))
  · exact constrainedCoordSet_cycleZ0.symm.subset

lemma coordMinimizerSet_unconstrained_cycleZ1 :
    coordMinimizerSet cycleUnconstrainedObj cycleZ1 2 = Set.Icc (-1) 3 := by
  refine coordMinimizerSet_unconstrained_eq_of_slice ?_ ?_ slice_Icc_z1
  · exact (mem_constrainedCoordSet _ _ _ _).mp
      (constrainedCoordSet_cycleZ1.symm ▸ Set.left_mem_Icc.mpr (by norm_num))
  · exact constrainedCoordSet_cycleZ1.symm.subset

lemma coordMinimizerSet_unconstrained_cycleZ2 :
    coordMinimizerSet cycleUnconstrainedObj cycleZ2 0 = Set.Icc (-1) 3 := by
  refine coordMinimizerSet_unconstrained_eq_of_slice ?_ ?_ slice_Icc_z2
  · exact (mem_constrainedCoordSet _ _ _ _).mp
      (constrainedCoordSet_cycleZ2.symm ▸ Set.left_mem_Icc.mpr (by norm_num))
  · exact constrainedCoordSet_cycleZ2.symm.subset

lemma coordMinimizerSet_unconstrained_cycleZ3 :
    coordMinimizerSet cycleUnconstrainedObj cycleZ3 1 = Set.Icc (-2) 2 := by
  refine coordMinimizerSet_unconstrained_eq_of_slice ?_ ?_ slice_Icc_z3
  · exact (mem_constrainedCoordSet _ _ _ _).mp
      (constrainedCoordSet_cycleZ3.symm ▸ Set.left_mem_Icc.mpr (by norm_num))
  · exact constrainedCoordSet_cycleZ3.symm.subset

lemma coordMinimizerSet_unconstrained_cycleZ4 :
    coordMinimizerSet cycleUnconstrainedObj cycleZ4 2 = Set.Icc (-2) 2 := by
  refine coordMinimizerSet_unconstrained_eq_of_slice ?_ ?_ slice_Icc_z4
  · exact (mem_constrainedCoordSet _ _ _ _).mp
      (constrainedCoordSet_cycleZ4.symm ▸ Set.left_mem_Icc.mpr (by norm_num))
  · exact constrainedCoordSet_cycleZ4.symm.subset

lemma coordMinimizerSet_unconstrained_cycleZ5 :
    coordMinimizerSet cycleUnconstrainedObj cycleZ5 0 = Set.Icc (-2) 2 := by
  refine coordMinimizerSet_unconstrained_eq_of_slice ?_ ?_ slice_Icc_z5
  · exact (mem_constrainedCoordSet _ _ _ _).mp
      (constrainedCoordSet_cycleZ5.symm ▸ Set.left_mem_Icc.mpr (by norm_num))
  · exact constrainedCoordSet_cycleZ5.symm.subset

/-- Unconstrained cycling theorem (Section 4, Equation `eq:fun-cycle`): coordinate descent with
the interval mid-point rule applied to the unconstrained piecewise-affine objective
`cycleUnconstrainedObj` from `z₀ = (0, 0, 0)` produces the exact same 6-step cycle
`z₀ → z₁ → z₂ → z₃ → z₄ → z₅ → z₀` and does not converge. -/
theorem midpoint_unconstrained_cycles :
    let S := coordMinimizerSet cycleUnconstrainedObj
    midpointRuleStep S 1 cycleZ0 = cycleZ1 ∧
    midpointRuleStep S 2 cycleZ1 = cycleZ2 ∧
    midpointRuleStep S 0 cycleZ2 = cycleZ3 ∧
    midpointRuleStep S 1 cycleZ3 = cycleZ4 ∧
    midpointRuleStep S 2 cycleZ4 = cycleZ5 ∧
    midpointRuleStep S 0 cycleZ5 = cycleZ0 ∧
    (∀ k : ℕ, midpointRuleIter S cycleZ0 (2 * k) = cycleZ0) ∧
    (∀ k : ℕ, midpointRuleIter S cycleZ0 (2 * k + 1) = cycleZ3) ∧
    cycleZ3 ≠ cycleZ0 ∧
    (¬ ∃ xStar, Tendsto (midpointRuleIter S cycleZ0) atTop (𝓝 xStar)) := by
  dsimp only
  have hsteps := cycle_steps_of_Icc
    coordMinimizerSet_unconstrained_cycleZ0 coordMinimizerSet_unconstrained_cycleZ1
    coordMinimizerSet_unconstrained_cycleZ2 coordMinimizerSet_unconstrained_cycleZ3
    coordMinimizerSet_unconstrained_cycleZ4 coordMinimizerSet_unconstrained_cycleZ5
  rcases hsteps with ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩
  have hsweep0 :
      midpointRuleSweep (coordMinimizerSet cycleUnconstrainedObj) cycleZ0 = cycleZ3 := by
    simp [midpointRuleSweep, hs1, hs2, hs3]
  have hsweep3 :
      midpointRuleSweep (coordMinimizerSet cycleUnconstrainedObj) cycleZ3 = cycleZ0 := by
    simp [midpointRuleSweep, hs4, hs5, hs6]
  rcases iter_even_odd_and_not_tendsto hsweep0 hsweep3 with ⟨heven, hodd, hnot⟩
  exact ⟨hs1, hs2, hs3, hs4, hs5, hs6, heven, hodd, cycleZ3_ne_cycleZ0, hnot⟩

end

end Papers.arxiv_2403_07004
