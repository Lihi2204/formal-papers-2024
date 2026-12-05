module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagato Sanyal, "Randomized query
   composition and product distributions", arXiv:2401.15352, https://arxiv.org/abs/2401.15352.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.AndOrTree.Randomized
public import Papers.arxiv_2401_15352.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Distributional Upper Bound for the NAND Tree (Section 4, Lemma `lem:main21`)

This module formalizes Section 4 of `arXiv:2401.15352`:

* Truncation and Markov's inequality for deterministic decision trees:
  `D^prod_{1/3}(g) ≤ 3 · D̄^prod_0(g)`.
* Algorithm `algo:nand-distn` (`nandProductTree`), which recursively evaluates the child subtree
  of the complete binary NAND tree `g_d` with larger probability of evaluating to `0` under the
  induced product distribution.
* Two-level recurrence analysis with exact cubic maximum `B = (2 / 27) (17 + 7 √7) < α²`, where
  `α = (1 + √33) / 4` is the Saks–Wigderson directional rate.
* Lemma `lem:main21` (`prodDistributionalComplexity_nandTree_le`): there exists `δ > 0` such that
  `D^prod(g_d) = O((α - δ)^d)`.
-/

public section

open scoped NNReal BigOperators
open Cslib Cslib.QueryComplexity Cslib.QueryComplexity.NandTree Convexity Finset

namespace Papers.arxiv_2401_15352

/-! ### Truncation and Markov's inequality for distributional complexity -/

/-- Truncate a decision tree at depth `k`, replacing every subtree at depth `k` by a leaf with
value `default`. -/
@[expose] def truncate {ι β : Type*} (default : β) : ℕ → DecisionTree ι β → DecisionTree ι β
  | _, .leaf b => .leaf b
  | 0, .node _ _ _ => .leaf default
  | k + 1, .node i t₀ t₁ => .node i (truncate default k t₀) (truncate default k t₁)

theorem depth_truncate_le {ι β : Type*} (default : β) (k : ℕ) (t : DecisionTree ι β) :
    (truncate default k t).depth ≤ k := by
  induction k generalizing t with
  | zero =>
    cases t <;> simp [truncate]
  | succ k ih =>
    cases t with
    | leaf b => simp [truncate]
    | node i t₀ t₁ =>
      simp only [truncate, DecisionTree.depth_node]
      have h₀ := ih t₀
      have h₁ := ih t₁
      omega

theorem eval_truncate_of_cost_le {ι β : Type*} (default : β) {k : ℕ} {t : DecisionTree ι β}
    {x : ι → Bool} (h : t.cost x ≤ k) :
    (truncate default k t).eval x = t.eval x := by
  induction k generalizing t with
  | zero =>
    cases t with
    | leaf b => rfl
    | node i t₀ t₁ =>
      simp only [DecisionTree.cost_node] at h
      omega
  | succ k ih =>
    cases t with
    | leaf b => rfl
    | node i t₀ t₁ =>
      simp only [truncate, DecisionTree.eval_node]
      simp only [DecisionTree.cost_node] at h
      cases hx : x i
      · simp only [hx, Bool.cond_false] at h ⊢
        exact ih (by omega)
      · simp only [hx, Bool.cond_true] at h ⊢
        exact ih (by omega)

/-- Markov's inequality for deterministic decision trees: truncating an exact tree `t` at depth
`k` gives distributional error at most `distributionalCost t ν / (k + 1)`. -/
theorem mul_distributionalError_truncate_le {ι β : Type*} (default : β)
    {t : DecisionTree ι β} {g : (ι → Bool) → β} (ht : t.Computes g)
    (ν : StdSimplex ℝ (ι → Bool)) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (truncate default k t).distributionalError ν g ≤
      t.distributionalCost ν := by
  classical
  rw [DecisionTree.distributionalError_eq_sum, DecisionTree.distributionalCost_eq_sum,
    Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hw : 0 ≤ ν.weights x := ν.weights_nonneg x
  by_cases heq : (truncate default k t).eval x = g x
  · rw [ite_eq_left heq, mul_zero, mul_zero]
    exact mul_nonneg hw (Nat.cast_nonneg _)
  · rw [ite_eq_right heq, mul_one]
    have hgt : k + 1 ≤ t.cost x := by
      by_contra hle
      push Not at hle
      exact heq ((eval_truncate_of_cost_le default (by omega)).trans (ht x))
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ (t.cost x : ℝ) := by exact_mod_cast hgt
    nlinarith

/-- For any input distribution `ν` and `ε > 0`, bounded-error distributional complexity is at most
`D̄^ν_0(g) / ε`. -/
theorem distributionalComplexity_le_div_distributionalExpected {ι β : Type*} [Finite ι]
    [Inhabited β] {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (ν : StdSimplex ℝ (ι → Bool))
    (g : (ι → Bool) → β) :
    (Cslib.QueryComplexity.distributionalComplexity ε ν g : ℝ) ≤
      Cslib.QueryComplexity.distributionalExpectedComplexity ν g / (ε : ℝ) := by
  classical
  obtain ⟨t, ht, hcost⟩ :=
    Cslib.QueryComplexity.exists_computes_distributionalCost_eq ν g
  set c := t.distributionalCost ν
  have hc : 0 ≤ c := t.distributionalCost_nonneg ν
  set k : ℕ := Nat.floor (c / (ε : ℝ))
  have hk_gt : c / (ε : ℝ) < (k + 1 : ℕ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (c / (ε : ℝ))
  have hk_le : (k : ℝ) ≤ c / (ε : ℝ) := Nat.floor_le (div_nonneg hc hε.le)
  have herr : (truncate default k t).distributionalError ν g ≤ (ε : ℝ) := by
    have hm := mul_distributionalError_truncate_le (default : β) ht ν k
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hc_lt : c < ((k + 1 : ℕ) : ℝ) * (ε : ℝ) := (div_lt_iff₀ hε).mp hk_gt
    nlinarith
  have hd : Cslib.QueryComplexity.distributionalComplexity ε ν g ≤ k :=
    (Cslib.QueryComplexity.distributionalComplexity_le_depth herr).trans
      (depth_truncate_le default k t)
  rw [← hcost]
  exact (Nat.cast_le.mpr hd).trans hk_le

/-- Section 4 Markov bound: `D^prod(g) ≤ 3 · D̄^prod_0(g)`. -/
theorem prodDistributionalComplexityDefault_le_three_mul_expected {ι β : Type*} [Fintype ι]
    [DecidableEq ι] [Inhabited β] (g : (ι → Bool) → β) :
    (prodDistributionalComplexityDefault g : ℝ) ≤
      3 * prodDistributionalExpectedComplexity g := by
  obtain ⟨p, hp⟩ :=
    exists_prodDist_attaining_prodDistributionalComplexity (1 / 3 : ℝ≥0) g
  rw [prodDistributionalComplexityDefault, ← hp]
  have h1 := distributionalComplexity_le_div_distributionalExpected
    (ε := (1 / 3 : ℝ≥0)) (by norm_num) p.toStdSimplex g
  have h2 := distributionalExpectedComplexity_le_prod p g
  have hdiv :
      Cslib.QueryComplexity.distributionalExpectedComplexity p.toStdSimplex g /
          ((1 / 3 : ℝ≥0) : ℝ) =
        3 * Cslib.QueryComplexity.distributionalExpectedComplexity p.toStdSimplex g := by
    norm_num [div_eq_mul_inv]
    ring
  linarith

/-! ### Splitting product distributions across the root of the NAND tree -/

/-- Equivalence splitting an input to `nandTree (d + 1)` into its left and right subtree inputs. -/
private def splitNandInput (d : ℕ) :
    ((Fin (d + 1) → Bool) → Bool) ≃
      ((Fin d → Bool) → Bool) × ((Fin d → Bool) → Bool) where
  toFun x := (fun p ↦ x (Fin.cons false p), fun p ↦ x (Fin.cons true p))
  invFun yz q := cond (q 0) (yz.2 (Fin.tail q)) (yz.1 (Fin.tail q))
  left_inv x := by
    funext q
    rw [← Fin.cons_self_tail q]
    cases q 0 <;> simp
  right_inv yz := by
    ext p <;> simp

/-- Left-subtree marginal product distribution induced by `p` on `Fin (d + 1) → Bool`. -/
@[expose] def ProductDist.nandLeft {d : ℕ} (p : ProductDist (Fin (d + 1) → Bool)) :
    ProductDist (Fin d → Bool) where
  prob := fun q ↦ p.prob (Fin.cons false q)
  prob_nonneg := fun q ↦ p.prob_nonneg (Fin.cons false q)
  prob_le_one := fun q ↦ p.prob_le_one (Fin.cons false q)

/-- Right-subtree marginal product distribution induced by `p` on `Fin (d + 1) → Bool`. -/
@[expose] def ProductDist.nandRight {d : ℕ} (p : ProductDist (Fin (d + 1) → Bool)) :
    ProductDist (Fin d → Bool) where
  prob := fun q ↦ p.prob (Fin.cons true q)
  prob_nonneg := fun q ↦ p.prob_nonneg (Fin.cons true q)
  prob_le_one := fun q ↦ p.prob_le_one (Fin.cons true q)

private theorem ProductDist.weight_splitNandInput {d : ℕ}
    (p : ProductDist (Fin (d + 1) → Bool))
    (y z : (Fin d → Bool) → Bool) :
    p.weight ((splitNandInput d).symm (y, z)) = p.nandLeft.weight y * p.nandRight.weight z := by
  rw [ProductDist.weight_eq_prod, ProductDist.weight_eq_prod, ProductDist.weight_eq_prod]
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ : Fin (d + 1) ↦ Bool)
    (fun bp ↦
      p.coordWeight (Fin.cons bp.1 bp.2)
        ((splitNandInput d).symm (y, z) (Fin.cons bp.1 bp.2)))
    _ (fun _ ↦ rfl)]
  rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  congr 1

private theorem ProductDist.expect_splitNandInput {d : ℕ}
    (p : ProductDist (Fin (d + 1) → Bool))
    (f : ((Fin (d + 1) → Bool) → Bool) → ℝ) :
    p.expect f =
      ∑ y, ∑ z, p.nandLeft.weight y * p.nandRight.weight z *
        f ((splitNandInput d).symm (y, z)) := by
  rw [ProductDist.expect_eq_sum]
  rw [← (splitNandInput d).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [p.weight_splitNandInput]

private theorem ProductDist.expect_left_comp {d : ℕ}
    (p : ProductDist (Fin (d + 1) → Bool)) (h : ((Fin d → Bool) → Bool) → ℝ) :
    p.expect (fun x ↦ h fun q ↦ x (Fin.cons false q)) = p.nandLeft.expect h := by
  rw [p.expect_splitNandInput]
  have hsimp (y z : (Fin d → Bool) → Bool) :
      (fun q ↦ (splitNandInput d).symm (y, z) (Fin.cons false q)) = y := by
    funext q; simp [splitNandInput]
  simp_rw [hsimp, mul_assoc]
  rw [ProductDist.expect_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, p.nandRight.sum_weight, one_mul]

private theorem ProductDist.expect_right_comp {d : ℕ}
    (p : ProductDist (Fin (d + 1) → Bool)) (h : ((Fin d → Bool) → Bool) → ℝ) :
    p.expect (fun x ↦ h fun q ↦ x (Fin.cons true q)) = p.nandRight.expect h := by
  rw [p.expect_splitNandInput]
  have hsimp (y z : (Fin d → Bool) → Bool) :
      (fun q ↦ (splitNandInput d).symm (y, z) (Fin.cons true q)) = z := by
    funext q; simp [splitNandInput]
  simp_rw [hsimp]
  rw [Finset.sum_comm]
  rw [ProductDist.expect_eq_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have : ∀ y, p.nandLeft.weight y * p.nandRight.weight z * h z =
      p.nandLeft.weight y * (p.nandRight.weight z * h z) := fun _ ↦ by ring
  simp_rw [this, ← Finset.sum_mul, p.nandLeft.sum_weight, one_mul]

private theorem ProductDist.expect_mul_split {d : ℕ}
    (p : ProductDist (Fin (d + 1) → Bool)) (h₁ h₂ : ((Fin d → Bool) → Bool) → ℝ) :
    p.expect (fun x ↦ h₁ (fun q ↦ x (Fin.cons false q)) * h₂ (fun q ↦ x (Fin.cons true q))) =
      p.nandLeft.expect h₁ * p.nandRight.expect h₂ := by
  rw [p.expect_splitNandInput]
  have hL (y z : (Fin d → Bool) → Bool) :
      (fun q ↦ (splitNandInput d).symm (y, z) (Fin.cons false q)) = y := by
    funext q; simp [splitNandInput]
  have hR (y z : (Fin d → Bool) → Bool) :
      (fun q ↦ (splitNandInput d).symm (y, z) (Fin.cons true q)) = z := by
    funext q; simp [splitNandInput]
  simp_rw [hL, hR]
  rw [ProductDist.expect_eq_sum, ProductDist.expect_eq_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ by ring

/-- Probability that the NAND tree of depth `d` evaluates to `false` (`0`) under `p`. -/
@[expose] def nandZeroProb (d : ℕ) (p : ProductDist (Fin d → Bool)) : ℝ :=
  p.probEvent fun x ↦ nandTree d x = false

theorem nandZeroProb_nonneg (d : ℕ) (p : ProductDist (Fin d → Bool)) :
    0 ≤ nandZeroProb d p :=
  p.probEvent_nonneg _

theorem nandZeroProb_le_one (d : ℕ) (p : ProductDist (Fin d → Bool)) :
    nandZeroProb d p ≤ 1 :=
  p.probEvent_le_one _

/-- For a product distribution `p`, `Pr[g_{d+1} = 0] = (1 - Pr[g_ℓ = 0]) (1 - Pr[g_r = 0])`. -/
theorem nandZeroProb_succ (d : ℕ) (p : ProductDist (Fin (d + 1) → Bool)) :
    nandZeroProb (d + 1) p =
      (1 - nandZeroProb d p.nandLeft) * (1 - nandZeroProb d p.nandRight) := by
  have h1 (q : ProductDist (Fin d → Bool)) :
      1 - nandZeroProb d q = q.expect (fun x ↦ if nandTree d x = true then 1 else 0) := by
    rw [← q.probEvent_eq_expect, nandZeroProb]
    linarith [q.probEvent_bool_add (nandTree d)]
  rw [h1 p.nandLeft, h1 p.nandRight, ← p.expect_mul_split, nandZeroProb, p.probEvent_eq_expect]
  congr 1 with x
  rw [nandTree_succ]
  cases nandTree d (fun q ↦ x (Fin.cons false q)) <;>
    cases nandTree d (fun q ↦ x (Fin.cons true q)) <;> simp

/-! ### Algorithm `algo:nand-distn` and two-level analysis -/

/-- Algorithm `algo:nand-distn` (`A_μ`): deterministic zero-error decision tree for `nandTree d`
tailored to product distribution `p`, evaluating the child subtree more likely to return `0`
first and short-circuiting on `0`. -/
@[expose] noncomputable def nandProductTree :
    (d : ℕ) → ProductDist (Fin d → Bool) → DecisionTree (Fin d → Bool) Bool
  | 0, _ => .node Fin.elim0 (.leaf false) (.leaf true)
  | d + 1, p =>
    let tL := (nandProductTree d p.nandLeft).mapQueries (Fin.cons false)
    let tR := (nandProductTree d p.nandRight).mapQueries (Fin.cons true)
    if nandZeroProb d p.nandRight ≤ nandZeroProb d p.nandLeft then
      nandThen tL tR
    else
      nandThen tR tL

/-- Algorithm `algo:nand-distn` computes `nandTree d` with zero error on every input. -/
theorem nandProductTree_computes :
    ∀ (d : ℕ) (p : ProductDist (Fin d → Bool)), (nandProductTree d p).Computes (nandTree d)
  | 0, p => fun x ↦ by
      simp only [nandProductTree, DecisionTree.eval_node, nandTree_zero]
      cases x Fin.elim0 <;> rfl
  | d + 1, p => fun x ↦ by
      have hL := nandProductTree_computes d p.nandLeft (fun q ↦ x (Fin.cons false q))
      have hR := nandProductTree_computes d p.nandRight (fun q ↦ x (Fin.cons true q))
      simp only [nandProductTree, nandTree_succ]
      split_ifs
      · simp only [eval_nandThen, DecisionTree.eval_mapQueries, Function.comp_def, hL, hR]
      · simp only [eval_nandThen, DecisionTree.eval_mapQueries, Function.comp_def, hL, hR,
          Bool.and_comm]

private theorem distributionalCost_eq_expect {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (t : DecisionTree ι β) (p : ProductDist ι) :
    t.distributionalCost p.toStdSimplex = p.expect (fun x ↦ (t.cost x : ℝ)) := by
  rw [DecisionTree.distributionalCost_eq_sum, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  rfl

/-- At depth `0`, `nandProductTree` makes exactly `1` query. -/
theorem distributionalCost_nandProductTree_zero (p : ProductDist (Fin 0 → Bool)) :
    (nandProductTree 0 p).distributionalCost p.toStdSimplex = 1 := by
  rw [distributionalCost_eq_expect]
  have hcost (x : (Fin 0 → Bool) → Bool) : ((nandProductTree 0 p).cost x : ℝ) = 1 := by
    simp only [nandProductTree, DecisionTree.cost_node]
    cases x Fin.elim0 <;> simp
  simp_rw [hcost]
  exact p.expect_const 1

/-- Equation `eq:nandproeq1`: exact one-step expected-cost recurrence for `nandProductTree`. -/
theorem distributionalCost_nandProductTree_succ (d : ℕ) (p : ProductDist (Fin (d + 1) → Bool)) :
    (nandProductTree (d + 1) p).distributionalCost p.toStdSimplex =
      if nandZeroProb d p.nandRight ≤ nandZeroProb d p.nandLeft then
        (nandProductTree d p.nandLeft).distributionalCost p.nandLeft.toStdSimplex +
          (1 - nandZeroProb d p.nandLeft) *
            (nandProductTree d p.nandRight).distributionalCost p.nandRight.toStdSimplex
      else
        (nandProductTree d p.nandRight).distributionalCost p.nandRight.toStdSimplex +
          (1 - nandZeroProb d p.nandRight) *
            (nandProductTree d p.nandLeft).distributionalCost p.nandLeft.toStdSimplex := by
  rw [distributionalCost_eq_expect]
  have h1 (q : ProductDist (Fin d → Bool)) :
      1 - nandZeroProb d q = q.expect (fun x ↦ if nandTree d x = true then 1 else 0) := by
    rw [← q.probEvent_eq_expect, nandZeroProb]
    linarith [q.probEvent_bool_add (nandTree d)]
  simp only [nandProductTree]
  split_ifs with hle
  · have hpt (x : (Fin (d + 1) → Bool) → Bool) :
        ((nandThen ((nandProductTree d p.nandLeft).mapQueries (Fin.cons false))
          ((nandProductTree d p.nandRight).mapQueries (Fin.cons true))).cost x : ℝ) =
          ((nandProductTree d p.nandLeft).cost (fun q ↦ x (Fin.cons false q)) : ℝ) +
            (if nandTree d (fun q ↦ x (Fin.cons false q)) = true then 1 else 0) *
              ((nandProductTree d p.nandRight).cost (fun q ↦ x (Fin.cons true q)) : ℝ) := by
      rw [cost_nandThen, DecisionTree.cost_mapQueries, DecisionTree.cost_mapQueries,
        DecisionTree.eval_mapQueries, Function.comp_def, nandProductTree_computes d p.nandLeft]
      cases nandTree d (fun q ↦ x (Fin.cons false q)) <;> simp [Function.comp_def]
    simp_rw [hpt]
    rw [p.expect_add,
      p.expect_left_comp (fun y ↦ ((nandProductTree d p.nandLeft).cost y : ℝ)),
      p.expect_mul_split (fun y ↦ if nandTree d y = true then (1 : ℝ) else 0)
        (fun y ↦ ((nandProductTree d p.nandRight).cost y : ℝ)),
      ← h1 p.nandLeft, distributionalCost_eq_expect, distributionalCost_eq_expect]
  · have hpt (x : (Fin (d + 1) → Bool) → Bool) :
        ((nandThen ((nandProductTree d p.nandRight).mapQueries (Fin.cons true))
          ((nandProductTree d p.nandLeft).mapQueries (Fin.cons false))).cost x : ℝ) =
          ((nandProductTree d p.nandRight).cost (fun q ↦ x (Fin.cons true q)) : ℝ) +
            ((nandProductTree d p.nandLeft).cost (fun q ↦ x (Fin.cons false q)) : ℝ) *
              (if nandTree d (fun q ↦ x (Fin.cons true q)) = true then 1 else 0) := by
      rw [cost_nandThen, DecisionTree.cost_mapQueries, DecisionTree.cost_mapQueries,
        DecisionTree.eval_mapQueries, Function.comp_def, nandProductTree_computes d p.nandRight]
      cases nandTree d (fun q ↦ x (Fin.cons true q)) <;> simp [Function.comp_def]
    simp_rw [hpt]
    rw [p.expect_add,
      p.expect_right_comp (fun y ↦ ((nandProductTree d p.nandRight).cost y : ℝ)),
      p.expect_mul_split (fun y ↦ ((nandProductTree d p.nandLeft).cost y : ℝ))
        (fun y ↦ if nandTree d y = true then (1 : ℝ) else 0),
      ← h1 p.nandRight, distributionalCost_eq_expect, distributionalCost_eq_expect, mul_comm]

/-- The exact two-level growth constant `B = (2 / 27) (17 + 7 √7)` from Section 4. -/
@[expose] noncomputable def nandProductTwoStepConst : ℝ :=
  (2 / 27 : ℝ) * (17 + 7 * √7)

/-- The per-level base `β = √((2 / 27) (17 + 7 √7))` achieved by `nandProductTree`. -/
@[expose] noncomputable def nandProductBase : ℝ :=
  √nandProductTwoStepConst

/-- Maximum of `(2 - x) (1 + 2 x - x²)` on `[0, 1]` is `(2 / 27) (17 + 7 √7)`. -/
theorem cubic_bound_le_twoStepConst {x : ℝ} (hx1 : x ≤ 1) :
    (2 - x) * (1 + 2 * x - x ^ 2) ≤ nandProductTwoStepConst := by
  have hsq : (√(7 : ℝ)) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 ≤ √(7 : ℝ) := Real.sqrt_nonneg 7
  have hfactor :
      nandProductTwoStepConst - (2 - x) * (1 + 2 * x - x ^ 2) =
        (x - (4 - √7) / 3) ^ 2 * ((4 + 2 * √7) / 3 - x) := by
    rw [nandProductTwoStepConst]
    have hcube : (√(7 : ℝ)) ^ 3 = 7 * √7 := by
      calc (√(7 : ℝ)) ^ 3 = (√(7 : ℝ)) ^ 2 * √7 := by ring
        _ = 7 * √7 := by rw [hsq]
    ring_nf
    rw [hsq, hcube]
    ring
  have hnonneg : 0 ≤ (x - (4 - √7) / 3) ^ 2 * ((4 + 2 * √7) / 3 - x) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

theorem one_lt_nandProductTwoStepConst : 1 < nandProductTwoStepConst := by
  have h7 : (0 : ℝ) ≤ √7 := Real.sqrt_nonneg 7
  rw [nandProductTwoStepConst]
  linarith

theorem one_lt_nandProductBase : 1 < nandProductBase := by
  rw [nandProductBase]
  exact (Real.lt_sqrt (by norm_num)).mpr (by simpa using one_lt_nandProductTwoStepConst)

theorem nandProductBase_sq : nandProductBase ^ 2 = nandProductTwoStepConst :=
  Real.sq_sqrt (by linarith [one_lt_nandProductTwoStepConst])

/-- `B < α²`, where `α = (1 + √33) / 4` is the Saks–Wigderson directional rate. -/
theorem nandProductTwoStepConst_lt_directionalRate_sq :
    nandProductTwoStepConst < directionalRate ^ 2 := by
  have h7 : √(7 : ℝ) < 19 / 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hB : nandProductTwoStepConst < 8 / 3 := by
    rw [nandProductTwoStepConst]
    linarith
  have hα := three_halves_lt_directionalRate
  have hα2 := two_mul_directionalRate_sq
  linarith

/-- Per-level base `β` is strictly less than the Saks–Wigderson rate `α = (1 + √33) / 4`. -/
theorem nandProductBase_lt_directionalRate : nandProductBase < directionalRate := by
  have hα : 0 ≤ directionalRate := by linarith [three_halves_lt_directionalRate]
  rw [nandProductBase]
  exact (Real.sqrt_lt' (by linarith [three_halves_lt_directionalRate])).mpr
    nandProductTwoStepConst_lt_directionalRate_sq

/-- Two-step expected-cost upper bound for `nandProductTree`: for every `d` and every product
distribution `p`, the expected cost is at most `2 · β^d`. -/
theorem distributionalCost_nandProductTree_le (d : ℕ) (p : ProductDist (Fin d → Bool)) :
    (nandProductTree d p).distributionalCost p.toStdSimplex ≤ 2 * nandProductBase ^ d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 =>
      rw [distributionalCost_nandProductTree_zero, pow_zero, mul_one]
      norm_num
    | 1 =>
      have hrec := distributionalCost_nandProductTree_succ 0 p
      rw [hrec, distributionalCost_nandProductTree_zero, distributionalCost_nandProductTree_zero]
      have hL := nandZeroProb_nonneg 0 p.nandLeft
      have hR := nandZeroProb_nonneg 0 p.nandRight
      have hβ := one_lt_nandProductBase
      rw [pow_one]
      split_ifs <;> linarith
    | d + 2 =>
      set M : ℝ := 2 * nandProductBase ^ d
      have hM : 0 ≤ M := by
        have := one_lt_nandProductBase
        positivity
      -- Bound each depth-`(d + 1)` subtree in terms of `M` and its own child zero-probabilities.
      have hsub (q : ProductDist (Fin (d + 1) → Bool)) :
          (nandProductTree (d + 1) q).distributionalCost q.toStdSimplex ≤
            (2 - max (nandZeroProb d q.nandLeft) (nandZeroProb d q.nandRight)) * M := by
        rw [distributionalCost_nandProductTree_succ]
        have hL := ih d (by omega) q.nandLeft
        have hR := ih d (by omega) q.nandRight
        have h1L : 0 ≤ 1 - nandZeroProb d q.nandLeft :=
          sub_nonneg.mpr (nandZeroProb_le_one d q.nandLeft)
        have h1R : 0 ≤ 1 - nandZeroProb d q.nandRight :=
          sub_nonneg.mpr (nandZeroProb_le_one d q.nandRight)
        split_ifs with hle
        · rw [max_eq_left hle]
          nlinarith
        · rw [max_eq_right (le_of_not_ge hle)]
          nlinarith
      set aL := nandZeroProb d p.nandLeft.nandLeft
      set aR := nandZeroProb d p.nandLeft.nandRight
      set a := max aL aR
      set bL := nandZeroProb d p.nandRight.nandLeft
      set bR := nandZeroProb d p.nandRight.nandRight
      set b := max bL bR
      set x := min a b
      have ha_le : a ≤ 1 := max_le (nandZeroProb_le_one d _) (nandZeroProb_le_one d _)
      have hb_le : b ≤ 1 := max_le (nandZeroProb_le_one d _) (nandZeroProb_le_one d _)
      have hx_le : x ≤ 1 := (min_le_left a b).trans ha_le
      have hx_nonneg : 0 ≤ x :=
        le_min ((nandZeroProb_nonneg d _).trans (le_max_left _ _))
          ((nandZeroProb_nonneg d _).trans (le_max_left _ _))
      have hpL_ge : (1 - a) ^ 2 ≤ nandZeroProb (d + 1) p.nandLeft := by
        rw [nandZeroProb_succ]
        have h1 : 1 - a ≤ 1 - aL := by linarith [le_max_left aL aR]
        have h2 : 1 - a ≤ 1 - aR := by linarith [le_max_right aL aR]
        have hnn : 0 ≤ 1 - a := sub_nonneg.mpr ha_le
        nlinarith
      have hpR_ge : (1 - b) ^ 2 ≤ nandZeroProb (d + 1) p.nandRight := by
        rw [nandZeroProb_succ]
        have h1 : 1 - b ≤ 1 - bL := by linarith [le_max_left bL bR]
        have h2 : 1 - b ≤ 1 - bR := by linarith [le_max_right bL bR]
        have hnn : 0 ≤ 1 - b := sub_nonneg.mpr hb_le
        nlinarith
      set m := max (nandZeroProb (d + 1) p.nandLeft) (nandZeroProb (d + 1) p.nandRight)
      have hm_ge : (1 - x) ^ 2 ≤ m := by
        rcases le_total a b with hab | hba
        · have hx : x = a := min_eq_left hab
          rw [hx]
          exact hpL_ge.trans (le_max_left _ _)
        · have hx : x = b := min_eq_right hba
          rw [hx]
          exact hpR_ge.trans (le_max_right _ _)
      have hcostL :
          (nandProductTree (d + 1) p.nandLeft).distributionalCost p.nandLeft.toStdSimplex ≤
            (2 - x) * M :=
        (hsub p.nandLeft).trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left a b]) hM)
      have hcostR :
          (nandProductTree (d + 1) p.nandRight).distributionalCost p.nandRight.toStdSimplex ≤
            (2 - x) * M :=
        (hsub p.nandRight).trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right a b]) hM)
      have hstep :
          (nandProductTree (d + 2) p).distributionalCost p.toStdSimplex ≤
            (2 - x) * (2 - m) * M := by
        rw [distributionalCost_nandProductTree_succ]
        have h1L : 0 ≤ 1 - nandZeroProb (d + 1) p.nandLeft :=
          sub_nonneg.mpr (nandZeroProb_le_one (d + 1) p.nandLeft)
        have h1R : 0 ≤ 1 - nandZeroProb (d + 1) p.nandRight :=
          sub_nonneg.mpr (nandZeroProb_le_one (d + 1) p.nandRight)
        split_ifs with hle
        · have hm_eq : m = nandZeroProb (d + 1) p.nandLeft := max_eq_left hle
          rw [hm_eq]
          nlinarith
        · have hm_eq : m = nandZeroProb (d + 1) p.nandRight := max_eq_right (le_of_not_ge hle)
          rw [hm_eq]
          nlinarith
      have hcubic : (2 - x) * (2 - m) ≤ nandProductTwoStepConst := by
        calc (2 - x) * (2 - m)
            ≤ (2 - x) * (2 - (1 - x) ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = (2 - x) * (1 + 2 * x - x ^ 2) := by ring
          _ ≤ nandProductTwoStepConst := cubic_bound_le_twoStepConst hx_le
      calc (nandProductTree (d + 2) p).distributionalCost p.toStdSimplex
          ≤ (2 - x) * (2 - m) * M := hstep
        _ ≤ nandProductTwoStepConst * M := mul_le_mul_of_nonneg_right hcubic hM
        _ = 2 * nandProductBase ^ (d + 2) := by
            rw [← nandProductBase_sq]
            simp only [M, pow_add]
            ring

/-- Explicit bound on zero-error expected product distributional complexity of `nandTree d`:
`D̄^prod_0(g_d) ≤ 2 · β^d`. -/
theorem prodDistributionalExpectedComplexity_nandTree_le (d : ℕ) :
    prodDistributionalExpectedComplexity (nandTree d) ≤ 2 * nandProductBase ^ d :=
  prodDistributionalExpectedComplexity_le fun p ↦
    Cslib.QueryComplexity.distributionalExpectedComplexity_le
      (nandProductTree_computes d p) (distributionalCost_nandProductTree_le d p)

/-- Explicit bound on bounded-error product distributional complexity of `nandTree d`:
`D^prod(g_d) ≤ 6 · β^d`. -/
theorem prodDistributionalComplexityDefault_nandTree_le_six_mul_base_pow (d : ℕ) :
    (prodDistributionalComplexityDefault (nandTree d) : ℝ) ≤ 6 * nandProductBase ^ d := by
  calc (prodDistributionalComplexityDefault (nandTree d) : ℝ)
      ≤ 3 * prodDistributionalExpectedComplexity (nandTree d) :=
        prodDistributionalComplexityDefault_le_three_mul_expected (nandTree d)
    _ ≤ 3 * (2 * nandProductBase ^ d) := by
        linarith [prodDistributionalExpectedComplexity_nandTree_le d]
    _ = 6 * nandProductBase ^ d := by ring

/-- Lemma `lem:main21`: There exists a constant `δ > 0` (explicitly `δ = α - β`) such that
`D^prod(g_d) = O((α - δ)^d)`, where `α = (1 + √33) / 4`. -/
theorem prodDistributionalComplexity_nandTree_le :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      (prodDistributionalComplexityDefault (nandTree d) : ℝ) ≤
        C * (directionalRate - δ) ^ d := by
  refine ⟨directionalRate - nandProductBase,
    sub_pos.mpr nandProductBase_lt_directionalRate, 6, by norm_num, fun d ↦ ?_⟩
  simpa only [sub_sub_cancel] using
    prodDistributionalComplexityDefault_nandTree_le_six_mul_base_pow d

end Papers.arxiv_2401_15352
