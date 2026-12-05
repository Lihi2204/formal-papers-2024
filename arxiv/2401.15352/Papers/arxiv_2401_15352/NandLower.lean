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

public import Papers.arxiv_2401_15352.Defs
public import Papers.arxiv_2401_15352.NandUpper
public import Papers.arxiv_2401_15352.Sabotage
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sabotage Complexity Lower Bound for the NAND Tree and Theorem `thm:th4` (Section 5)

This module formalizes Section 5 of `arXiv:2401.15352`, proving:

* Recursive hard pair distribution `hardPairDist d` (`Prb_d`) via leaf expansion `expandInput` and
  Observation `obs:embed` (`obs_embed`).
* Tree simulation `simNandTree` and exact universal sabotage-query identities (holding for all
  deterministic decision trees, with no redundant-query restriction).
* Public counterexample at `d = 1` (`eq_finrel2_counterexample_depth_one`) showing that the literal
  inequality `eq:finrel2` (`main.tex:577`) `Q(t + 1, 1) ≥ 2 Q(t, 0) + (1/2) Q(t, 1)` fails at
  `t = 0` (where the optimal tree achieves `3/2 < 2`), together with the sharp repaired recurrence
  `Q(t + 1, 1) ≥ 2 Q(t, 0) + (1/2) Q(t, 1) - 1/2`.
* Eigenvalue solution giving:
  - `expectedSabotageComplexity (nandTree d) ≥ (1 / 7) · α^d`
    (`expectedSabotageComplexity_nandTree_ge`), where `α = (1 + √33) / 4`.
  - Saks–Wigderson zero-error lower bound:
    `zeroErrorComplexity (nandTree d) ≥ (1 / 7) · α^d` (`zeroErrorComplexity_nandTree_ge`).
  - Lemma `lem:main22`: `RS(g_d) = Ω(α^d)` (`sabotageComplexity_nandTree_ge`).
  - Santha bounded-error lower bound: `R(g_d) = Ω(α^d)` (`randomizedComplexity_nandTree_ge`),
    and `RS(g_d) = Θ(R(g_d))` (`sabotageComplexity_nandTree_theta_randomized`).
* Theorem `thm:th4` (`prodDistributionalComplexity_nandTree_le_rpow_sabotage`):
  polynomial separation `D^prod(g_d) = O(RS(g_d)^{1 - η})` and `D^prod(g_d) = O(R(g_d)^{1 - η})`
  with explicit `η = 1 - log β / log α ∈ (0, 1)`.
* Joint non-vacuity witnesses on non-degenerate Boolean functions (`nandTree 2`).
-/

public section

open scoped NNReal BigOperators
open Cslib Cslib.QueryComplexity Cslib.QueryComplexity.NandTree Convexity Finset

namespace Papers.arxiv_2401_15352

/-! ### Leaf Expansion (`expandBit`, `expandInput`), Observation `obs:embed`, and `Prb_d` -/

/-- Expand a single leaf value `a` using random choice `b` into a pair of child bits indexed by
`c : Bool`: place `!a` at child `c = b` and `true` (`1`) at child `c = !b`. -/
@[expose] def expandBit (a b c : Bool) : Bool :=
  if c = b then !a else true

theorem nand_expandBit (a b : Bool) :
    (!(expandBit a b false && expandBit a b true)) = a := by
  cases a <;> cases b <;> rfl

/-- Expand an input `x` of `nandTree d` into an input of `nandTree (d + 1)` using leaf choices
`b : (Fin d → Bool) → Bool`. -/
@[expose] def expandInput {d : ℕ} (x b : (Fin d → Bool) → Bool) :
    (Fin (d + 1) → Bool) → Bool :=
  fun p ↦ expandBit (x (Fin.init p)) (b (Fin.init p)) (p (Fin.last d))

private theorem init_cons {d : ℕ} (a : Bool) (q : Fin (d + 1) → Bool) :
    Fin.init (Fin.cons a q : Fin (d + 2) → Bool) = Fin.cons a (Fin.init q) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [Fin.init]
  · intro k
    simp [Fin.init]

/-- Leaf expansion preserves the value of the NAND tree: `g_{d + 1}(expandInput x b) = g_d(x)`. -/
theorem nandTree_expandInput :
    ∀ {d : ℕ} (x b : (Fin d → Bool) → Bool), nandTree (d + 1) (expandInput x b) = nandTree d x
  | 0, x, b => by
    rw [nandTree_succ, nandTree_zero, nandTree_zero, nandTree_zero]
    have h0 : expandInput x b (Fin.cons false Fin.elim0) =
        expandBit (x Fin.elim0) (b Fin.elim0) false := by
      have hi : Fin.init (Fin.cons false Fin.elim0 : Fin 1 → Bool) = Fin.elim0 :=
        Subsingleton.elim _ _
      simp [expandInput, hi]
    have h1 : expandInput x b (Fin.cons true Fin.elim0) =
        expandBit (x Fin.elim0) (b Fin.elim0) true := by
      have hi : Fin.init (Fin.cons true Fin.elim0 : Fin 1 → Bool) = Fin.elim0 :=
        Subsingleton.elim _ _
      simp [expandInput, hi]
    rw [h0, h1, nand_expandBit]
  | d + 1, x, b => by
    conv_lhs => rw [nandTree_succ]
    conv_rhs => rw [nandTree_succ]
    have hbranch (a : Bool) :
        (fun q : Fin (d + 1) → Bool ↦ expandInput x b (Fin.cons a q)) =
          expandInput (fun r ↦ x (Fin.cons a r)) (fun r ↦ b (Fin.cons a r)) := by
      funext q
      simp only [expandInput, init_cons]
      have hlast : (Fin.cons a q : Fin (d + 2) → Bool) (Fin.last (d + 1)) = q (Fin.last d) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      rw [hlast]
    rw [hbranch false, hbranch true, nandTree_expandInput, nandTree_expandInput]

/-- Observation `obs:embed`: at the two children `Fin.snoc i false` and `Fin.snoc i true` of leaf
`i`, `expandInput x b` equals `expandBit (x i) (b i) c`; in particular, the child bits of `x` and
`y` differ at `c` iff `x i ≠ y i` and `c = b i`. -/
theorem obs_embed {d : ℕ} (x y b : (Fin d → Bool) → Bool) (i : Fin d → Bool) (c : Bool) :
    expandInput x b (Fin.snoc i c) = expandBit (x i) (b i) c ∧
      (expandInput x b (Fin.snoc i c) ≠ expandInput y b (Fin.snoc i c) ↔
        x i ≠ y i ∧ c = b i) := by
  have hx : expandInput x b (Fin.snoc i c) = expandBit (x i) (b i) c := by
    simp [expandInput, Fin.init_snoc, Fin.snoc_last]
  have hy : expandInput y b (Fin.snoc i c) = expandBit (y i) (b i) c := by
    simp [expandInput, Fin.init_snoc, Fin.snoc_last]
  refine ⟨hx, ?_⟩
  rw [hx, hy]
  cases x i <;> cases y i <;> cases b i <;> cases c <;> simp [expandBit]

/-- Recursive hard pair distribution `Prb_d` on `((Fin d → Bool) → Bool) × ((Fin d → Bool) → Bool)`
supported on `g_d⁻¹(0) × g_d⁻¹(1)` (Section 5). -/
@[expose] noncomputable def hardPairDist :
    (d : ℕ) → StdSimplex ℝ (((Fin d → Bool) → Bool) × ((Fin d → Bool) → Bool))
  | 0 => StdSimplex.single (fun _ ↦ false, fun _ ↦ true)
  | d + 1 =>
      (simplexProd (hardPairDist d) (ProductDist.uniform (Fin d → Bool)).toStdSimplex).map
        fun p ↦ (expandInput p.1.1 p.2, expandInput p.1.2 p.2)

/-- Every pair `(x, y)` in the support of `hardPairDist d` satisfies `g_d(x) = 0` and
`g_d(y) = 1`. -/
theorem mem_support_hardPairDist :
    ∀ {d : ℕ} {xy : ((Fin d → Bool) → Bool) × ((Fin d → Bool) → Bool)},
      xy ∈ (hardPairDist d).weights.support →
        nandTree d xy.1 = false ∧ nandTree d xy.2 = true
  | 0, xy, hxy => by
    simp only [hardPairDist, StdSimplex.weights_single, Finsupp.mem_support_iff,
      Finsupp.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hxy
    subst hxy
    simp [nandTree_zero]
  | d + 1, xy, hxy => by
    obtain ⟨⟨uv, b⟩, hprod, rfl⟩ := StdSimplex.exists_of_mem_support_map hxy
    obtain ⟨h0, h1⟩ := mem_support_hardPairDist (mem_support_simplexProd hprod).1
    exact ⟨(nandTree_expandInput uv.1 b).trans h0, (nandTree_expandInput uv.2 b).trans h1⟩

/-! ### Sabotage Queries, Tree Simulation, and Exact Per-Coordinate Inequalities -/

/-- Set of coordinates queried by a deterministic decision tree `T` when run on `x` up to and
including the first coordinate where `x` and `y` differ. -/
@[expose] def sabotageQueries {ι β : Type*} [DecidableEq ι] :
    DecisionTree ι β → (ι → Bool) → (ι → Bool) → Finset ι
  | .leaf _, _, _ => ∅
  | .node i l r, x, y =>
      if x i ≠ y i then {i}
      else insert i (cond (x i) (sabotageQueries r x y) (sabotageQueries l x y))

theorem card_sabotageQueries_le_sabotageCost {ι β : Type*} [DecidableEq ι]
    (T : DecisionTree ι β) (x y : ι → Bool) :
    (sabotageQueries T x y).card ≤ sabotageCost T x y := by
  induction T with
  | leaf => simp [sabotageQueries, sabotageCost_leaf]
  | node i l r ihl ihr =>
    simp only [sabotageQueries, sabotageCost_node]
    split_ifs
    · simp
    · refine (Finset.card_insert_le _ _).trans ?_
      cases x i <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- Fact 3: at most one coordinate in `sabotageQueries T x y` has `x i ≠ y i` (since the sabotage
run stops immediately upon querying the first distinguishing coordinate). -/
theorem card_filter_ne_sabotageQueries_le_one {ι β : Type*} [DecidableEq ι]
    (T : DecisionTree ι β) (x y : ι → Bool) :
    ((sabotageQueries T x y).filter fun i ↦ x i ≠ y i).card ≤ 1 := by
  induction T with
  | leaf => simp [sabotageQueries]
  | node i l r ihl ihr =>
    simp only [sabotageQueries]
    split_ifs with hne
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · rw [Finset.filter_insert, ite_eq_right hne]
      cases x i
      · simpa only [Bool.cond_false] using ihl
      · simpa only [Bool.cond_true] using ihr

/-- Number of distinct coordinates `i` with `x i = val` queried by `T` on `(x, y)` before or at the
first distinguishing coordinate. -/
@[expose] def qCount {ι β : Type*} [DecidableEq ι]
    (T : DecisionTree ι β) (val : Bool) (x y : ι → Bool) : ℕ :=
  ((sabotageQueries T x y).filter fun i ↦ x i = val).card

theorem qCount_add_le_sabotageCost {ι β : Type*} [DecidableEq ι]
    (T : DecisionTree ι β) (x y : ι → Bool) :
    qCount T false x y + qCount T true x y ≤ sabotageCost T x y := by
  have hsum : qCount T false x y + qCount T true x y = (sabotageQueries T x y).card := by
    unfold qCount
    have hcomp : ((sabotageQueries T x y).filter fun i ↦ x i = true) =
        ((sabotageQueries T x y).filter fun i ↦ ¬ x i = false) := by
      ext i; simp
    rw [hcomp, Finset.card_filter_add_card_filter_not]
  rw [hsum]
  exact card_sabotageQueries_le_sabotageCost T x y

/-- Simulation `A_t` from `A_{t + 1}` for fixed leaf-expansion choices `b : (Fin t → Bool) → Bool`:
at a query `(i, c)` of `T`, if `c = b i` query `i` and invert its answer; otherwise answer `true`
without querying `i`. -/
@[expose] def simNandTree {t : ℕ} {β : Type*} (b : (Fin t → Bool) → Bool) :
    DecisionTree (Fin (t + 1) → Bool) β → DecisionTree (Fin t → Bool) β
  | .leaf v => .leaf v
  | .node p T₀ T₁ =>
      let i := Fin.init p
      let c := p (Fin.last t)
      if c = b i then
        .node i (simNandTree b T₁) (simNandTree b T₀)
      else
        simNandTree b T₁

theorem eval_simNandTree {t : ℕ} {β : Type*} (b : (Fin t → Bool) → Bool)
    (T : DecisionTree (Fin (t + 1) → Bool) β) (x : (Fin t → Bool) → Bool) :
    (simNandTree b T).eval x = T.eval (expandInput x b) := by
  induction T with
  | leaf v => rfl
  | node p T₀ T₁ ih₀ ih₁ =>
    simp only [simNandTree, DecisionTree.eval_node]
    by_cases hcb : p (Fin.last t) = b (Fin.init p)
    · rw [ite_eq_left hcb, DecisionTree.eval_node]
      have hexp : expandInput x b p = !x (Fin.init p) := by
        simp [expandInput, expandBit, hcb]
      rw [hexp]
      cases x (Fin.init p) <;> simp [ih₀, ih₁]
    · rw [ite_eq_right hcb]
      have hexp : expandInput x b p = true := by
        simp [expandInput, expandBit, hcb]
      rw [hexp, Bool.cond_true, ih₁]

theorem computes_simNandTree {t : ℕ} (b : (Fin t → Bool) → Bool)
    {T : DecisionTree (Fin (t + 1) → Bool) Bool} (hT : T.Computes (nandTree (t + 1))) :
    (simNandTree b T).Computes (nandTree t) := fun x ↦ by
  rw [eval_simNandTree, hT (expandInput x b), nandTree_expandInput]

/-- Fact 1: `simNandTree b T` queries `i` during its sabotage run on `(x, y)` if and only if `T`
queries the active child `Fin.snoc i (b i)` during its sabotage run on
`(expandInput x b, expandInput y b)`. -/
theorem mem_sabotageQueries_simNandTree_iff {t : ℕ} {β : Type*}
    (b : (Fin t → Bool) → Bool) (T : DecisionTree (Fin (t + 1) → Bool) β)
    (x y : (Fin t → Bool) → Bool) (i : Fin t → Bool) :
    i ∈ sabotageQueries (simNandTree b T) x y ↔
      Fin.snoc i (b i) ∈ sabotageQueries T (expandInput x b) (expandInput y b) := by
  induction T with
  | leaf v => simp [simNandTree, sabotageQueries]
  | node p T₀ T₁ ih₀ ih₁ =>
    set k := Fin.init p
    set c := p (Fin.last t)
    have hp_eq : p = Fin.snoc k c := (Fin.snoc_init_self p).symm
    have hdiff : expandInput x b p ≠ expandInput y b p ↔ x k ≠ y k ∧ c = b k := by
      rw [hp_eq]
      exact (obs_embed x y b k c).2
    by_cases hki : k = i
    · subst hki
      by_cases hcb : c = b k
      · have hcb_raw : p (Fin.last t) = b (Fin.init p) := hcb
        have hp_snoc : p = Fin.snoc k (b k) := hp_eq.trans (by rw [hcb])
        rw [← hp_snoc]
        simp only [simNandTree, ite_eq_left hcb_raw, sabotageQueries]
        have hl : k ∈ (if x k ≠ y k then ({k} : Finset _)
            else insert k (cond (x k) (sabotageQueries (simNandTree b T₀) x y)
              (sabotageQueries (simNandTree b T₁) x y))) := by
          split_ifs <;> simp
        have hr : p ∈ (if expandInput x b p ≠ expandInput y b p then ({p} : Finset _)
            else insert p (cond (expandInput x b p)
              (sabotageQueries T₁ (expandInput x b) (expandInput y b))
              (sabotageQueries T₀ (expandInput x b) (expandInput y b)))) := by
          split_ifs <;> simp
        exact iff_of_true hl hr
      · have hcb_raw : ¬ p (Fin.last t) = b (Fin.init p) := hcb
        have hne_snoc : Fin.snoc k (b k) ≠ p := by
          intro h
          have := congrFun h (Fin.last t)
          simp only [Fin.snoc_last] at this
          exact hcb this.symm
        have hnotdiff : ¬ expandInput x b p ≠ expandInput y b p := by
          rw [hdiff]; exact fun h ↦ hcb h.2
        have hexp_x : expandInput x b p = true := by
          simp [expandInput, expandBit, c, k, hcb]
        simp only [simNandTree, ite_eq_right hcb_raw, sabotageQueries]
        rw [ite_eq_right hnotdiff, hexp_x]
        simp only [Bool.cond_true, Finset.mem_insert, hne_snoc, false_or]
        exact ih₁
    · have hne_snoc : Fin.snoc i (b i) ≠ p := by
        intro h
        have := congrArg Fin.init h
        rw [Fin.init_snoc] at this
        exact hki this.symm
      by_cases hcb : c = b k
      · have hcb_raw : p (Fin.last t) = b (Fin.init p) := hcb
        simp only [simNandTree, ite_eq_left hcb_raw, sabotageQueries]
        change i ∈ (if x k ≠ y k then ({k} : Finset _)
            else insert k (cond (x k) (sabotageQueries (simNandTree b T₀) x y)
              (sabotageQueries (simNandTree b T₁) x y))) ↔ _
        by_cases hxk : x k ≠ y k
        · have hxp : expandInput x b p ≠ expandInput y b p := hdiff.mpr ⟨hxk, hcb⟩
          simp [ite_eq_left hxk, ite_eq_left hxp, Ne.symm hki, hne_snoc]
        · have hxp : ¬ expandInput x b p ≠ expandInput y b p := fun h ↦ hxk (hdiff.mp h).1
          have hexp_x : expandInput x b p = !x k := by
            simp [expandInput, expandBit, c, k, hcb]
          rw [ite_eq_right hxk, ite_eq_right hxp, hexp_x]
          simp only [Finset.mem_insert, Ne.symm hki, hne_snoc, false_or]
          cases x k
          · simpa only [Bool.cond_false, Bool.not_false, Bool.cond_true] using ih₁
          · simpa only [Bool.cond_true, Bool.not_true, Bool.cond_false] using ih₀
      · have hcb_raw : ¬ p (Fin.last t) = b (Fin.init p) := hcb
        have hxp : ¬ expandInput x b p ≠ expandInput y b p := fun h ↦ hcb (hdiff.mp h).2
        have hexp_x : expandInput x b p = true := by
          simp [expandInput, expandBit, c, k, hcb]
        simp only [simNandTree, ite_eq_right hcb_raw, sabotageQueries]
        rw [ite_eq_right hxp, hexp_x]
        simp only [Bool.cond_true, Finset.mem_insert, hne_snoc, false_or]
        exact ih₁

/-- Fact 2: if `T` queries the active child of `i` under at least one of `b_i = false` or
`b_i = true`, then `T` must query the inactive child of `i` under at least one of the two choices
(because both executions agree until the first query to `{Fin.snoc i false, Fin.snoc i true}`). -/
theorem active_hit_imp_inactive_hit {t : ℕ} {β : Type*}
    (b : (Fin t → Bool) → Bool) (T : DecisionTree (Fin (t + 1) → Bool) β)
    (x y : (Fin t → Bool) → Bool) (i : Fin t → Bool) :
    let bF := Function.update b i false
    let bT := Function.update b i true
    (Fin.snoc i false ∈ sabotageQueries T (expandInput x bF) (expandInput y bF) ∨
      Fin.snoc i true ∈ sabotageQueries T (expandInput x bT) (expandInput y bT)) →
    (Fin.snoc i false ∈ sabotageQueries T (expandInput x bT) (expandInput y bT) ∨
      Fin.snoc i true ∈ sabotageQueries T (expandInput x bF) (expandInput y bF)) := by
  intro bF bT
  induction T with
  | leaf v => simp [sabotageQueries]
  | node p T₀ T₁ ih₀ ih₁ =>
    set k := Fin.init p
    set c := p (Fin.last t)
    have hp_eq : p = Fin.snoc k c := (Fin.snoc_init_self p).symm
    by_cases hki : k = i
    · subst hki
      intro _
      cases hc : c with
      | false =>
        left
        have hp0 : p = Fin.snoc k false := hp_eq.trans (by rw [hc])
        simp only [sabotageQueries, hp0]
        split_ifs <;> simp
      | true =>
        right
        have hp1 : p = Fin.snoc k true := hp_eq.trans (by rw [hc])
        simp only [sabotageQueries, hp1]
        split_ifs <;> simp
    · have hbf : bF k = b k := Function.update_of_ne hki _ _
      have hbt : bT k = b k := Function.update_of_ne hki _ _
      have hxF : expandInput x bF p = expandInput x b p := by
        simp [expandInput, k, hbf]
      have hyF : expandInput y bF p = expandInput y b p := by
        simp [expandInput, k, hbf]
      have hxT : expandInput x bT p = expandInput x b p := by
        simp [expandInput, k, hbt]
      have hyT : expandInput y bT p = expandInput y b p := by
        simp [expandInput, k, hbt]
      have hne0 : Fin.snoc i false ≠ p := fun h ↦ hki (by
        have := congrArg Fin.init h; rw [Fin.init_snoc] at this; exact this.symm)
      have hne1 : Fin.snoc i true ≠ p := fun h ↦ hki (by
        have := congrArg Fin.init h; rw [Fin.init_snoc] at this; exact this.symm)
      simp only [sabotageQueries, hxF, hyF, hxT, hyT]
      by_cases hdiff : expandInput x b p ≠ expandInput y b p
      · simp [hdiff, hne0, hne1]
      · simp only [ite_eq_right hdiff, Finset.mem_insert, hne0, hne1, false_or]
        cases expandInput x b p
        · exact ih₀
        · exact ih₁

/-- Resampling a single coordinate `i` under the uniform product distribution averages over its two
Boolean values. -/
private theorem expect_uniform_resample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (F : (ι → Bool) → ℝ) :
    (ProductDist.uniform ι).expect F =
      (ProductDist.uniform ι).expect fun b ↦
        (F (Function.update b i false) + F (Function.update b i true)) / 2 := by
  let e : (ι → Bool) ≃ Bool × ({k : ι // k ≠ i} → Bool) := Equiv.piSplitAt i (fun _ ↦ Bool)
  have hw (b : ι → Bool) : (ProductDist.uniform ι).weight b = (1 / 2 : ℝ) ^ Fintype.card ι :=
    ProductDist.weight_uniform b
  rw [ProductDist.expect_eq_sum, ProductDist.expect_eq_sum]
  simp_rw [hw, ← Finset.mul_sum]
  congr 1
  conv_lhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hupd (a c : Bool) : Function.update (e.symm (a, r)) i c = e.symm (c, r) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [e]
    · simp [e, hk]
  simp_rw [Fintype.sum_bool, hupd]
  ring

/-- Local `0`/`1` child query count at leaf `i` of `x` under expansion `b`. -/
private def childCount {t : ℕ} {β : Type*}
    (T : DecisionTree (Fin (t + 1) → Bool) β) (val : Bool) (x y b : (Fin t → Bool) → Bool)
    (i : Fin t → Bool) : ℕ :=
  (Finset.univ.filter fun c : Bool ↦
    Fin.snoc i c ∈ sabotageQueries T (expandInput x b) (expandInput y b) ∧
      expandInput x b (Fin.snoc i c) = val).card

private theorem sum_childCount_eq_qCount {t : ℕ} {β : Type*}
    (T : DecisionTree (Fin (t + 1) → Bool) β) (val : Bool) (x y b : (Fin t → Bool) → Bool) :
    ∑ i : Fin t → Bool, childCount T val x y b i =
      qCount T val (expandInput x b) (expandInput y b) := by
  let e : ((Fin t → Bool) × Bool) ≃ (Fin (t + 1) → Bool) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun q ↦ (Fin.init q, q (Fin.last t))
      left_inv := fun ⟨i, c⟩ ↦ by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun q ↦ Fin.snoc_init_self q }
  have hrhs :
      qCount T val (expandInput x b) (expandInput y b) =
        ∑ q : Fin (t + 1) → Bool,
          if q ∈ sabotageQueries T (expandInput x b) (expandInput y b) ∧
              expandInput x b q = val then 1 else 0 := by
    unfold qCount
    rw [Finset.card_filter]
    exact (Finset.sum_congr rfl fun q hq ↦ by simp [hq]).trans
      (Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ by simp [hq])
  rw [hrhs, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [childCount, Finset.card_filter]
  rfl

/-- Per-coordinate averaging inequalities over `b_i ∈ {false, true}` for fixed `T, x, y, b, i`. -/
private theorem per_coord_recurrence_pair {t : ℕ} {β : Type*}
    (T : DecisionTree (Fin (t + 1) → Bool) β) (x y b : (Fin t → Bool) → Bool)
    (i : Fin t → Bool) :
    let bF := Function.update b i false
    let bT := Function.update b i true
    let ind (b' : (Fin t → Bool) → Bool) : ℝ :=
      if i ∈ sabotageQueries (simNandTree b' T) x y then 1 else 0
    (x i = true →
      (childCount T false x y bF i : ℝ) + (childCount T false x y bT i : ℝ) =
        ind bF + ind bT ∧
      (ind bF + ind bT) ≤
        2 * ((childCount T true x y bF i : ℝ) + (childCount T true x y bT i : ℝ))) ∧
    (x i = false → y i = false →
      (childCount T true x y bF i : ℝ) + (childCount T true x y bT i : ℝ) =
        2 * (ind bF + ind bT)) ∧
    (x i = false → y i = true →
      3 * (ind bF + ind bT) ≤
        2 * ((childCount T true x y bF i : ℝ) + (childCount T true x y bT i : ℝ))) := by
  intro bF bT ind
  set h00 : Prop := Fin.snoc i false ∈ sabotageQueries T (expandInput x bF) (expandInput y bF)
  set h01 : Prop := Fin.snoc i true ∈ sabotageQueries T (expandInput x bF) (expandInput y bF)
  set h10 : Prop := Fin.snoc i false ∈ sabotageQueries T (expandInput x bT) (expandInput y bT)
  set h11 : Prop := Fin.snoc i true ∈ sabotageQueries T (expandInput x bT) (expandInput y bT)
  have hfact2 : (h00 ∨ h11) → (h10 ∨ h01) := active_hit_imp_inactive_hit b T x y i
  have hindF : ind bF = if h00 then 1 else 0 := by
    simp only [ind, mem_sabotageQueries_simNandTree_iff, bF, Function.update_self, h00]
  have hindT : ind bT = if h11 then 1 else 0 := by
    simp only [ind, mem_sabotageQueries_simNandTree_iff, bT, Function.update_self, h11]
  have hcc_eq (val : Bool) (b' : (Fin t → Bool) → Bool) :
      (childCount T val x y b' i : ℝ) =
        (if Fin.snoc i false ∈ sabotageQueries T (expandInput x b') (expandInput y b') ∧
            expandBit (x i) (b' i) false = val then (1 : ℝ) else 0) +
        (if Fin.snoc i true ∈ sabotageQueries T (expandInput x b') (expandInput y b') ∧
            expandBit (x i) (b' i) true = val then (1 : ℝ) else 0) := by
    unfold childCount
    rw [Finset.card_filter, Fintype.sum_bool, add_comm]
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      (obs_embed x y b' i false).1, (obs_embed x y b' i true).1]
  have hstep_ineq :
      (if h00 then (1 : ℝ) else 0) + (if h11 then (1 : ℝ) else 0) ≤
        2 * ((if h01 then (1 : ℝ) else 0) + (if h10 then (1 : ℝ) else 0)) := by
    by_cases hA : h00 <;> by_cases hB : h11
    · rcases hfact2 (Or.inl hA) with hC | hD
      · by_cases h01' : h01 <;> (simp only [hA, hB, hC, h01', ↓reduceIte]; norm_num)
      · by_cases h10' : h10 <;> (simp only [hA, hB, hD, h10', ↓reduceIte]; norm_num)
    · rcases hfact2 (Or.inl hA) with hC | hD
      · by_cases h01' : h01 <;> (simp only [hA, hB, hC, h01', ↓reduceIte]; norm_num)
      · by_cases h10' : h10 <;> (simp only [hA, hB, hD, h10', ↓reduceIte]; norm_num)
    · rcases hfact2 (Or.inr hB) with hC | hD
      · by_cases h01' : h01 <;> (simp only [hA, hB, hC, h01', ↓reduceIte]; norm_num)
      · by_cases h10' : h10 <;> (simp only [hA, hB, hD, h10', ↓reduceIte]; norm_num)
    · simp only [hA, hB, ↓reduceIte, add_zero]
      split_ifs <;> norm_num
  refine ⟨fun hxi ↦ ?_, fun hxi hyi ↦ ?_, fun hxi _ ↦ ?_⟩
  · -- Case `x i = true`: active child has value `false`, inactive child has value `true`.
    have hc0F : (childCount T false x y bF i : ℝ) = if h00 then 1 else 0 := by
      rw [hcc_eq]
      simp [bF, hxi, expandBit, h00]
    have hc0T : (childCount T false x y bT i : ℝ) = if h11 then 1 else 0 := by
      rw [hcc_eq]
      simp [bT, hxi, expandBit, h11]
    have hc1F : (childCount T true x y bF i : ℝ) = if h01 then 1 else 0 := by
      rw [hcc_eq]
      simp [bF, hxi, expandBit, h01]
    have hc1T : (childCount T true x y bT i : ℝ) = if h10 then 1 else 0 := by
      rw [hcc_eq]
      simp [bT, hxi, expandBit, h10]
    rw [hc0F, hc0T, hc1F, hc1T, hindF, hindT]
    exact ⟨rfl, hstep_ineq⟩
  · -- Case `x i = false, y i = false`: `expandInput` does not depend on `b i` at all!
    have hexp_x : expandInput x bF = expandInput x bT := by
      funext p
      by_cases hpi : Fin.init p = i
      · simp [expandInput, hpi, hxi, expandBit]
      · simp [expandInput, bF, bT, Function.update_of_ne hpi]
    have hexp_y : expandInput y bF = expandInput y bT := by
      funext p
      by_cases hpi : Fin.init p = i
      · simp [expandInput, hpi, hyi, expandBit]
      · simp [expandInput, bF, bT, Function.update_of_ne hpi]
    have h00_10 : h00 ↔ h10 := by simp [h00, h10, hexp_x, hexp_y]
    have h01_11 : h01 ↔ h11 := by simp [h01, h11, hexp_x, hexp_y]
    have hc1F : (childCount T true x y bF i : ℝ) =
        (if h00 then 1 else 0) + (if h01 then 1 else 0) := by
      rw [hcc_eq]
      simp [bF, hxi, expandBit, h00, h01]
    have hc1T : (childCount T true x y bT i : ℝ) =
        (if h10 then 1 else 0) + (if h11 then 1 else 0) := by
      rw [hcc_eq]
      simp [bT, hxi, expandBit, h10, h11]
    rw [hc1F, hc1T, hindF, hindT]
    simp only [h00_10, h01_11]
    ring
  · -- Case `x i = false, y i = true`: both children of `x` are `true`.
    have hc1F : (childCount T true x y bF i : ℝ) =
        (if h00 then 1 else 0) + (if h01 then 1 else 0) := by
      rw [hcc_eq]
      simp [bF, hxi, expandBit, h00, h01]
    have hc1T : (childCount T true x y bT i : ℝ) =
        (if h10 then 1 else 0) + (if h11 then 1 else 0) := by
      rw [hcc_eq]
      simp [bT, hxi, expandBit, h10, h11]
    rw [hc1F, hc1T, hindF, hindT]
    linarith

/-! ### Expected Query Counts `Q(d, b)` and Repaired Section 5 Recurrence -/

/-- Expected number of distinct `val`-valued coordinates queried by `T` before or at the first
distinguishing coordinate under `hardPairDist d` (`Q(d, val)` in Section 5). -/
@[expose] noncomputable def nandExpectedQ (d : ℕ) (val : Bool)
    (T : DecisionTree (Fin d → Bool) Bool) : ℝ :=
  (hardPairDist d).weights.sum fun xy w ↦ w * (qCount T val xy.1 xy.2 : ℝ)

theorem nandExpectedQ_nonneg (d : ℕ) (val : Bool) (T : DecisionTree (Fin d → Bool) Bool) :
    0 ≤ nandExpectedQ d val T :=
  Finset.sum_nonneg fun xy _ ↦ mul_nonneg ((hardPairDist d).weights_nonneg xy) (Nat.cast_nonneg _)

/-- Exact base values at `d = 0`: every exact tree for `nandTree 0` has `Q(0, false) = 1` and
`Q(0, true) = 0`. -/
theorem nandExpectedQ_zero {T : DecisionTree (Fin 0 → Bool) Bool}
    (hT : T.Computes (nandTree 0)) :
    nandExpectedQ 0 false T = 1 ∧ nandExpectedQ 0 true T = 0 := by
  have hdist : Fin.elim0 ∈ sabotageQueries T (fun _ ↦ false) (fun _ ↦ true) := by
    by_contra hnot
    have hq_empty : sabotageQueries T (fun _ ↦ false) (fun _ ↦ true) = ∅ := by
      ext p
      have : p = Fin.elim0 := Subsingleton.elim p Fin.elim0
      simp [this, hnot]
    have hleaf : ∀ (S : DecisionTree (Fin 0 → Bool) Bool),
        sabotageQueries S (fun _ ↦ false) (fun _ ↦ true) = ∅ →
        S.eval (fun _ ↦ false) = S.eval (fun _ ↦ true) := by
      intro S hS
      cases S with
      | leaf b => rfl
      | node p l r =>
        simp [sabotageQueries] at hS
    have heq := hleaf T hq_empty
    rw [hT, hT, nandTree_zero, nandTree_zero] at heq
    exact Bool.noConfusion heq
  have hset : sabotageQueries T (fun _ ↦ false) (fun _ ↦ true) = {Fin.elim0} := by
    ext p
    have : p = Fin.elim0 := Subsingleton.elim p Fin.elim0
    simp [this, hdist]
  constructor
  · rw [nandExpectedQ, hardPairDist, StdSimplex.weights_single,
      Finsupp.sum_single_index (zero_mul _)]
    simp [qCount, hset]
  · rw [nandExpectedQ, hardPairDist, StdSimplex.weights_single,
      Finsupp.sum_single_index (zero_mul _)]
    simp [qCount]

/-- Public counterexample to literal Equation `eq:finrel2` (`main.tex:577`) and `Q(0, 1) = Ω(1)`
(`main.tex:579`) at depth `d = 1`: the optimal deterministic tree for `nandTree 1` satisfies
`Q(0, false) = 1`, `Q(0, true) = 0`, and
`Q(1, true) = 3 / 2 < 2 = 2 · Q(0, false) + (1/2) · Q(0, true)`. -/
theorem eq_finrel2_counterexample_depth_one :
    ∃ T : DecisionTree (Fin 1 → Bool) Bool,
      T.Computes (nandTree 1) ∧
      nandExpectedQ 1 false T = 0 ∧
      nandExpectedQ 1 true T = 3 / 2 ∧
      (ProductDist.uniform (Fin 0 → Bool)).expect
        (fun b ↦ nandExpectedQ 0 false (simNandTree b T)) = 1 ∧
      (ProductDist.uniform (Fin 0 → Bool)).expect
        (fun b ↦ nandExpectedQ 0 true (simNandTree b T)) = 0 ∧
      nandExpectedQ 1 true T <
        2 * (ProductDist.uniform (Fin 0 → Bool)).expect
            (fun b ↦ nandExpectedQ 0 false (simNandTree b T)) +
          (1 / 2 : ℝ) * (ProductDist.uniform (Fin 0 → Bool)).expect
            (fun b ↦ nandExpectedQ 0 true (simNandTree b T)) := by
  let p₀ : Fin 1 → Bool := fun _ ↦ false
  let p₁ : Fin 1 → Bool := fun _ ↦ true
  let T : DecisionTree (Fin 1 → Bool) Bool :=
    .node p₀ (.leaf true) (.node p₁ (.leaf true) (.leaf false))
  have hcomp : T.Computes (nandTree 1) := by
    intro x
    have h0 : x (Fin.cons false Fin.elim0) = x p₀ := by
      congr 1; funext j; fin_cases j; rfl
    have h1 : x (Fin.cons true Fin.elim0) = x p₁ := by
      congr 1; funext j; fin_cases j; rfl
    rw [nandTree_succ, nandTree_zero, nandTree_zero, h0, h1]
    simp only [T, DecisionTree.eval_node]
    cases x p₀ <;> cases x p₁ <;> rfl
  have hQ0F :
      (ProductDist.uniform (Fin 0 → Bool)).expect
        (fun b ↦ nandExpectedQ 0 false (simNandTree b T)) = 1 := by
    have hpt (b : (Fin 0 → Bool) → Bool) : nandExpectedQ 0 false (simNandTree b T) = 1 :=
      (nandExpectedQ_zero (computes_simNandTree b hcomp)).1
    simp_rw [hpt]
    exact (ProductDist.uniform (Fin 0 → Bool)).expect_const 1
  have hQ0T :
      (ProductDist.uniform (Fin 0 → Bool)).expect
        (fun b ↦ nandExpectedQ 0 true (simNandTree b T)) = 0 := by
    have hpt (b : (Fin 0 → Bool) → Bool) : nandExpectedQ 0 true (simNandTree b T) = 0 :=
      (nandExpectedQ_zero (computes_simNandTree b hcomp)).2
    simp_rw [hpt]
    exact (ProductDist.uniform (Fin 0 → Bool)).expect_const 0
  have hQ1 (val : Bool) :
      nandExpectedQ 1 val T =
        (ProductDist.uniform (Fin 0 → Bool)).expect fun b ↦
          (qCount T val (expandInput (fun _ ↦ false) b) (expandInput (fun _ ↦ true) b) : ℝ) := by
    rw [nandExpectedQ, hardPairDist, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      sum_simplexProd, hardPairDist, StdSimplex.weights_single,
      Finsupp.sum_single_index (by simp [Finsupp.sum])]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp [ProductDist.expect_eq_sum]
  have hQ1F : nandExpectedQ 1 false T = 0 := by
    rw [hQ1]
    have hpt (b : (Fin 0 → Bool) → Bool) :
        (qCount T false (expandInput (fun _ ↦ false) b)
          (expandInput (fun _ ↦ true) b) : ℝ) = 0 := by
      have hx (p : Fin 1 → Bool) : expandInput (fun _ ↦ false) b p = true := by
        simp [expandInput, expandBit]
      have hfilt : ((sabotageQueries T (expandInput (fun _ ↦ false) b)
          (expandInput (fun _ ↦ true) b)).filter fun p ↦
            expandInput (fun _ ↦ false) b p = false) = ∅ := by
        ext p; simp [hx]
      simp [qCount, hfilt]
    simp_rw [hpt]
    exact (ProductDist.uniform (Fin 0 → Bool)).expect_const 0
  have hQ1T : nandExpectedQ 1 true T = 3 / 2 := by
    rw [hQ1]
    let bF : (Fin 0 → Bool) → Bool := fun _ ↦ false
    let bT : (Fin 0 → Bool) → Bool := fun _ ↦ true
    have hbF_val : qCount T true (expandInput (fun _ ↦ false) bF)
        (expandInput (fun _ ↦ true) bF) = 1 := by
      have hx (p : Fin 1 → Bool) : expandInput (fun _ ↦ false) bF p = true := by
        simp [expandInput, expandBit]
      have hyp0 : expandInput (fun _ ↦ true) bF p₀ = false := by
        simp [expandInput, expandBit, bF, p₀]
      have hsq : sabotageQueries T (expandInput (fun _ ↦ false) bF)
          (expandInput (fun _ ↦ true) bF) = {p₀} := by
        simp [T, sabotageQueries, hx p₀, hyp0]
      simp [qCount, hsq, hx]
    have hbT_val : qCount T true (expandInput (fun _ ↦ false) bT)
        (expandInput (fun _ ↦ true) bT) = 2 := by
      have hx (p : Fin 1 → Bool) : expandInput (fun _ ↦ false) bT p = true := by
        simp [expandInput, expandBit]
      have hyp0 : expandInput (fun _ ↦ true) bT p₀ = true := by
        simp [expandInput, expandBit, bT, p₀]
      have hyp1 : expandInput (fun _ ↦ true) bT p₁ = false := by
        simp [expandInput, expandBit, bT, p₁]
      have hne : p₀ ≠ p₁ := fun h ↦ by
        have := congrFun h 0; simp [p₀, p₁] at this
      have hsq : sabotageQueries T (expandInput (fun _ ↦ false) bT)
          (expandInput (fun _ ↦ true) bT) = {p₀, p₁} := by
        simp [T, sabotageQueries, hx p₀, hx p₁, hyp0, hyp1]
      have hfilt : ({p₀, p₁} : Finset (Fin 1 → Bool)).filter
          (fun p ↦ expandInput (fun _ ↦ false) bT p = true) = {p₀, p₁} := by
        ext p; simp [hx]
      rw [qCount, hsq, hfilt, Finset.card_pair hne]
    let e : ((Fin 0 → Bool) → Bool) ≃ Bool :=
      { toFun := fun b ↦ b Fin.elim0
        invFun := fun c _ ↦ c
        left_inv := fun b ↦ funext fun q ↦ by rw [Subsingleton.elim q Fin.elim0]
        right_inv := fun _ ↦ rfl }
    rw [ProductDist.expect_eq_sum]
    rw [← e.symm.sum_comp, Fintype.sum_bool]
    have hw (c : Bool) : (ProductDist.uniform (Fin 0 → Bool)).weight (e.symm c) = 1 / 2 := by
      simpa using ProductDist.weight_uniform (ι := Fin 0 → Bool) (e.symm c)
    rw [hw false, hw true]
    have heF : e.symm false = bF := rfl
    have heT : e.symm true = bT := rfl
    rw [heF, heT, hbF_val, hbT_val]
    norm_num
  exact ⟨T, hcomp, hQ1F, hQ1T, hQ0F, hQ0T, by linarith⟩

/-- Repaired universal Section 5 recurrences (valid for every deterministic decision tree `T`):
`Q(d + 1, 0) ≥ 𝔼_b[Q(d, 1, simNandTree b T)]` and
`Q(d + 1, 1) ≥ 2 · 𝔼_b[Q(d, 0, simNandTree b T)] + (1/2) · 𝔼_b[Q(d, 1, simNandTree b T)] - 1/2`. -/
theorem nandExpectedQ_succ_recurrence (d : ℕ) (T : DecisionTree (Fin (d + 1) → Bool) Bool) :
    (ProductDist.uniform (Fin d → Bool)).expect
        (fun b ↦ nandExpectedQ d true (simNandTree b T)) ≤
      nandExpectedQ (d + 1) false T ∧
    2 * (ProductDist.uniform (Fin d → Bool)).expect
          (fun b ↦ nandExpectedQ d false (simNandTree b T)) +
        (1 / 2 : ℝ) * (ProductDist.uniform (Fin d → Bool)).expect
          (fun b ↦ nandExpectedQ d true (simNandTree b T)) - 1 / 2 ≤
      nandExpectedQ (d + 1) true T := by
  let U : ProductDist (Fin d → Bool) := ProductDist.uniform (Fin d → Bool)
  have hQ_succ (val : Bool) :
      nandExpectedQ (d + 1) val T =
        (hardPairDist d).weights.sum fun xy w ↦
          w * U.expect fun b ↦ (qCount T val (expandInput xy.1 b) (expandInput xy.2 b) : ℝ) := by
    rw [nandExpectedQ, hardPairDist, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      sum_simplexProd]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    dsimp only
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [U, ProductDist.expect_eq_sum, ProductDist.weights_toStdSimplex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hQ_sim (val : Bool) :
      U.expect (fun b ↦ nandExpectedQ d val (simNandTree b T)) =
        (hardPairDist d).weights.sum fun xy w ↦
          w * U.expect fun b ↦ (qCount (simNandTree b T) val xy.1 xy.2 : ℝ) := by
    simp only [nandExpectedQ, ProductDist.expect_eq_sum, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xy _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  -- Pointwise bounds for each fixed pair `(x, y)` averaged over `b ~ U`.
  have hpair_bounds (x y : (Fin d → Bool) → Bool) :
      U.expect (fun b ↦ (qCount (simNandTree b T) true x y : ℝ)) ≤
        U.expect (fun b ↦ (qCount T false (expandInput x b) (expandInput y b) : ℝ)) ∧
      2 * U.expect (fun b ↦ (qCount (simNandTree b T) false x y : ℝ)) +
          (1 / 2 : ℝ) * U.expect (fun b ↦ (qCount (simNandTree b T) true x y : ℝ)) - 1 / 2 ≤
        U.expect (fun b ↦ (qCount T true (expandInput x b) (expandInput y b) : ℝ)) := by
    have hq_sim_sum (val : Bool) (b : (Fin d → Bool) → Bool) :
        (qCount (simNandTree b T) val x y : ℝ) =
          ∑ i : Fin d → Bool,
            if x i = val then
              if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0
            else 0 := by
      unfold qCount
      rw [Finset.card_filter, Nat.cast_sum]
      exact (Finset.sum_congr rfl fun i hi ↦ by simp [hi]).trans
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hi])
    have hq_exp_sum (val : Bool) (b : (Fin d → Bool) → Bool) :
        (qCount T val (expandInput x b) (expandInput y b) : ℝ) =
          ∑ i : Fin d → Bool, (childCount T val x y b i : ℝ) := by
      rw [← sum_childCount_eq_qCount, Nat.cast_sum]
    have hcoord0 (i : Fin d → Bool) :
        U.expect (fun b ↦
            if x i = true then
              if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0
            else 0) ≤
          U.expect (fun b ↦ (childCount T false x y b i : ℝ)) := by
      cases hxi : x i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, U.expect_const]
        exact U.expect_nonneg fun b ↦ Nat.cast_nonneg _
      | true =>
        simp only [↓reduceIte]
        rw [expect_uniform_resample i (fun b ↦
              if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0),
            expect_uniform_resample i (fun b ↦ (childCount T false x y b i : ℝ))]
        refine U.expect_mono fun b ↦ ?_
        have h := (per_coord_recurrence_pair T x y b i).1 hxi
        linarith [h.1]
    have hcoord1 (i : Fin d → Bool) :
        U.expect (fun b ↦
            (if x i = false then
              2 * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
            else 0) +
            (if x i = true then
              (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
            else 0) -
            (if x i = false ∧ y i = true then
              (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
            else 0)) ≤
          U.expect (fun b ↦ (childCount T true x y b i : ℝ)) := by
      rw [expect_uniform_resample i,
        expect_uniform_resample i (fun b ↦ (childCount T true x y b i : ℝ))]
      refine U.expect_mono fun b ↦ ?_
      have h := per_coord_recurrence_pair T x y b i
      cases hxi : x i with
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte, false_and, zero_add, sub_zero]
        linarith [(h.1 hxi).2]
      | false =>
        cases hyi : y i with
        | false =>
          simp only [↓reduceIte, Bool.false_eq_true, and_false, add_zero, sub_zero]
          linarith [h.2.1 hxi hyi]
        | true =>
          simp only [↓reduceIte, Bool.false_eq_true, and_self, add_zero]
          linarith [h.2.2 hxi hyi]
    constructor
    · simp_rw [hq_sim_sum true, hq_exp_sum false, U.expect_sum]
      exact Finset.sum_le_sum fun i _ ↦ hcoord0 i
    · have hdist_le :
          U.expect (fun b ↦ ∑ i : Fin d → Bool,
              if x i = false ∧ y i = true then
                (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
              else 0) ≤ 1 / 2 := by
        conv_rhs => rw [← U.expect_const (1 / 2 : ℝ)]
        refine U.expect_mono fun b ↦ ?_
        have hle1 :
            (∑ i : Fin d → Bool,
              if x i = false ∧ y i = true then
                if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0
              else 0) ≤
            (((sabotageQueries (simNandTree b T) x y).filter fun i ↦ x i ≠ y i).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          have hrhs_eq :
              (∑ i ∈ sabotageQueries (simNandTree b T) x y,
                  ((if x i ≠ y i then 1 else 0 : ℕ) : ℝ)) =
                ∑ i : Fin d → Bool,
                  if i ∈ sabotageQueries (simNandTree b T) x y then
                    if x i ≠ y i then (1 : ℝ) else 0
                  else 0 :=
            (Finset.sum_congr rfl fun i hi ↦ by simp [hi]).trans
              (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hi])
          rw [hrhs_eq]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases h1 : i ∈ sabotageQueries (simNandTree b T) x y
          · by_cases h2 : x i = false ∧ y i = true
            · simp [h1, h2]
            · simp [h1, h2]
              split_ifs <;> norm_num
          · simp [h1]
        have hcard1 :
            (((sabotageQueries (simNandTree b T) x y).filter fun i ↦ x i ≠ y i).card : ℝ) ≤ 1 := by
          exact_mod_cast card_filter_ne_sabotageQueries_le_one (simNandTree b T) x y
        have hpull :
            (∑ i : Fin d → Bool,
              if x i = false ∧ y i = true then
                (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
              else 0) =
            (1 / 2 : ℝ) * ∑ i : Fin d → Bool,
              if x i = false ∧ y i = true then
                if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0
              else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        rw [hpull]
        linarith
      have hsum_le :
          (∑ i : Fin d → Bool, U.expect (fun b ↦
            (if x i = false then
              2 * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
            else 0) +
            (if x i = true then
              (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
            else 0) -
            (if x i = false ∧ y i = true then
              (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
            else 0))) ≤
          U.expect (fun b ↦ (qCount T true (expandInput x b) (expandInput y b) : ℝ)) := by
        simp_rw [hq_exp_sum true, U.expect_sum]
        exact Finset.sum_le_sum fun i _ ↦ hcoord1 i
      have hrewrite :
          (∑ i : Fin d → Bool, U.expect (fun b ↦
            (if x i = false then
              2 * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
            else 0) +
            (if x i = true then
              (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
            else 0) -
            (if x i = false ∧ y i = true then
              (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
            else 0))) =
          2 * U.expect (fun b ↦ (qCount (simNandTree b T) false x y : ℝ)) +
            (1 / 2 : ℝ) * U.expect (fun b ↦ (qCount (simNandTree b T) true x y : ℝ)) -
            U.expect (fun b ↦ ∑ i : Fin d → Bool,
              if x i = false ∧ y i = true then
                (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
              else 0) := by
        rw [← U.expect_sum]
        have hpt (b : (Fin d → Bool) → Bool) :
            (∑ i : Fin d → Bool,
              ((if x i = false then
                  2 * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
                else 0) +
                (if x i = true then
                  (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
                else 0) -
                (if x i = false ∧ y i = true then
                  (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
                else 0))) =
              2 * (qCount (simNandTree b T) false x y : ℝ) +
                (1 / 2 : ℝ) * (qCount (simNandTree b T) true x y : ℝ) -
                ∑ i : Fin d → Bool,
                  if x i = false ∧ y i = true then
                    (1 / 2 : ℝ) * (if i ∈ sabotageQueries (simNandTree b T) x y then (1 : ℝ) else 0)
                  else 0 := by
          rw [hq_sim_sum false, hq_sim_sum true, Finset.mul_sum, Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_add_distrib]
          congr 1
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        simp_rw [hpt]
        rw [U.expect_sub, U.expect_add, U.expect_const_mul, U.expect_const_mul]
      linarith
  rw [hQ_succ false, hQ_succ true, hQ_sim false, hQ_sim true]
  constructor
  · exact Finset.sum_le_sum fun xy _ ↦
      mul_le_mul_of_nonneg_left (hpair_bounds xy.1 xy.2).1 ((hardPairDist d).weights_nonneg xy)
  · have htot : ∑ xy ∈ (hardPairDist d).weights.support, (hardPairDist d).weights xy = 1 :=
      (hardPairDist d).total
    have hcomb :
        2 * ((hardPairDist d).weights.sum fun xy w ↦
            w * U.expect fun b ↦ (qCount (simNandTree b T) false xy.1 xy.2 : ℝ)) +
          (1 / 2 : ℝ) * ((hardPairDist d).weights.sum fun xy w ↦
            w * U.expect fun b ↦ (qCount (simNandTree b T) true xy.1 xy.2 : ℝ)) - 1 / 2 =
        (hardPairDist d).weights.sum fun xy w ↦
          w * (2 * U.expect (fun b ↦ (qCount (simNandTree b T) false xy.1 xy.2 : ℝ)) +
            (1 / 2 : ℝ) * U.expect (fun b ↦ (qCount (simNandTree b T) true xy.1 xy.2 : ℝ)) -
              1 / 2) := by
      simp only [Finsupp.sum, Finset.mul_sum]
      have hhalf : (1 / 2 : ℝ) =
          ∑ xy ∈ (hardPairDist d).weights.support, (hardPairDist d).weights xy * (1 / 2 : ℝ) := by
        rw [← Finset.sum_mul, htot, one_mul]
      conv_lhs => arg 2; rw [hhalf]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun xy _ ↦ by ring
    rw [hcomb]
    exact Finset.sum_le_sum fun xy _ ↦
      mul_le_mul_of_nonneg_left (hpair_bounds xy.1 xy.2).2 ((hardPairDist d).weights_nonneg xy)

/-! ### Solving the Recurrence: Lemma `lem:main22`, Santha, Saks–Wigderson, and Theorem `thm:th4` -/

/-- Exact left-eigenvector lower bound for every deterministic zero-error tree `T` computing
`nandTree d`:
`(2 / α) · Q(d, 0) + Q(d, 1) ≥ (2 / α - c) · α^d + c`, where `c = 1 / (2 (α - 1))`. -/
theorem nandExpectedQ_eigen_lower :
    ∀ (d : ℕ) (T : DecisionTree (Fin d → Bool) Bool),
      T.Computes (nandTree d) →
        let α := directionalRate
        let c := 1 / (2 * (α - 1))
        (2 / α - c) * α ^ d + c ≤
          (2 / α) * nandExpectedQ d false T + nandExpectedQ d true T
  | 0, T, hT => by
    intro α c
    obtain ⟨h0, h1⟩ := nandExpectedQ_zero hT
    rw [h0, h1, pow_zero]
    ring_nf
    exact le_rfl
  | d + 1, T, hT => by
    intro α c
    have hα_gt : 3 / 2 < α := three_halves_lt_directionalRate
    have hα_pos : 0 < α := by linarith
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hα_sub_ne : α - 1 ≠ 0 := by linarith
    have hα2 : 2 * α ^ 2 = α + 4 := two_mul_directionalRate_sq
    obtain ⟨hrec0, hrec1⟩ := nandExpectedQ_succ_recurrence d T
    have hcoeff : 2 / α + 1 / 2 = α := by
      field_simp [hα_ne]
      linarith
    have hfixed : α * c - 1 / 2 = c := by
      dsimp only [c]
      field_simp [hα_sub_ne]
      ring
    have hih (b : (Fin d → Bool) → Bool) :
        (2 / α - c) * α ^ d + c ≤
          (2 / α) * nandExpectedQ d false (simNandTree b T) +
            nandExpectedQ d true (simNandTree b T) :=
      nandExpectedQ_eigen_lower d (simNandTree b T) (computes_simNandTree b hT)
    let U : ProductDist (Fin d → Bool) := ProductDist.uniform (Fin d → Bool)
    have havg :
        (2 / α - c) * α ^ d + c ≤
          (2 / α) * U.expect (fun b ↦ nandExpectedQ d false (simNandTree b T)) +
            U.expect (fun b ↦ nandExpectedQ d true (simNandTree b T)) := by
      have h1 := U.expect_mono hih
      rw [U.expect_const, U.expect_add, U.expect_const_mul] at h1
      exact h1
    have hmul :
        α * ((2 / α - c) * α ^ d + c) - 1 / 2 ≤
          2 * U.expect (fun b ↦ nandExpectedQ d false (simNandTree b T)) +
            α * U.expect (fun b ↦ nandExpectedQ d true (simNandTree b T)) - 1 / 2 := by
      have hstep := mul_le_mul_of_nonneg_left havg hα_pos.le
      have hmul_eq : α * ((2 / α) * U.expect (fun b ↦ nandExpectedQ d false (simNandTree b T)) +
          U.expect (fun b ↦ nandExpectedQ d true (simNandTree b T))) =
          2 * U.expect (fun b ↦ nandExpectedQ d false (simNandTree b T)) +
            α * U.expect (fun b ↦ nandExpectedQ d true (simNandTree b T)) := by
        field_simp [hα_ne]
      linarith
    have hlhs : (2 / α - c) * α ^ (d + 1) + c = α * ((2 / α - c) * α ^ d + c) - 1 / 2 := by
      rw [pow_succ']
      linear_combination -hfixed
    have hrhs :
        2 * U.expect (fun b ↦ nandExpectedQ d false (simNandTree b T)) +
            α * U.expect (fun b ↦ nandExpectedQ d true (simNandTree b T)) - 1 / 2 ≤
          (2 / α) * nandExpectedQ (d + 1) false T + nandExpectedQ (d + 1) true T := by
      have hdist :
          α * U.expect (fun b ↦ nandExpectedQ d true (simNandTree b T)) =
            (2 / α) * U.expect (fun b ↦ nandExpectedQ d true (simNandTree b T)) +
              (1 / 2 : ℝ) * U.expect (fun b ↦ nandExpectedQ d true (simNandTree b T)) := by
        conv_lhs => rw [← hcoeff]
        ring
      rw [hdist]
      have h2a_nn : 0 ≤ 2 / α := by positivity
      have hmul0 := mul_le_mul_of_nonneg_left hrec0 h2a_nn
      linarith
    linarith

/-- Every deterministic zero-error tree `T` computing `nandTree d` has average sabotage cost under
`hardPairDist d` at least `(1 / 7) · α^d`. -/
theorem hardPairDist_sabotageCost_ge (d : ℕ) (T : DecisionTree (Fin d → Bool) Bool)
    (hT : T.Computes (nandTree d)) :
    (1 / 7 : ℝ) * directionalRate ^ d ≤
      (hardPairDist d).weights.sum fun xy w ↦ w * (sabotageCost T xy.1 xy.2 : ℝ) := by
  set α := directionalRate
  set c := 1 / (2 * (α - 1))
  have hα_gt : 3 / 2 < α := three_halves_lt_directionalRate
  have hα_lt : α < 7 / 4 := directionalRate_lt_seven_fourths
  have hα_pos : 0 < α := by linarith
  have hα_sub : 0 < α - 1 := by linarith
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hcoef : (4 / 21 : ℝ) < 2 / α - c := by
    dsimp only [c]
    have h1 : 2 / α - 1 / (2 * (α - 1)) = (3 * α - 4) / (2 * α * (α - 1)) := by
      field_simp [hα_pos.ne', (show α - 1 ≠ 0 by linarith)]
      ring
    rw [h1]
    have hden_pos : 0 < 2 * α * (α - 1) := by nlinarith
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have h2a_le : 2 / α ≤ 4 / 3 := by
    rw [div_le_iff₀ hα_pos]
    linarith
  have heig := nandExpectedQ_eigen_lower d T hT
  have hpow_nn : 0 ≤ α ^ d := pow_nonneg hα_pos.le d
  have hupper :
      (2 / α) * nandExpectedQ d false T + nandExpectedQ d true T ≤
        (4 / 3 : ℝ) *
          ((hardPairDist d).weights.sum fun xy w ↦ w * (sabotageCost T xy.1 xy.2 : ℝ)) := by
    have hsum_le :
        nandExpectedQ d false T + nandExpectedQ d true T ≤
          (hardPairDist d).weights.sum fun xy w ↦ w * (sabotageCost T xy.1 xy.2 : ℝ) := by
      simp only [nandExpectedQ, Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun xy _ ↦ ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ((hardPairDist d).weights_nonneg xy)
      exact_mod_cast qCount_add_le_sabotageCost T xy.1 xy.2
    have hq0_nn := nandExpectedQ_nonneg d false T
    have hq1_nn := nandExpectedQ_nonneg d true T
    have hmul0 := mul_le_mul_of_nonneg_right h2a_le hq0_nn
    linarith
  have hlower :
      (4 / 21 : ℝ) * α ^ d ≤ (2 / α) * nandExpectedQ d false T + nandExpectedQ d true T := by
    have hmul := mul_le_mul_of_nonneg_right hcoef.le hpow_nn
    linarith
  linarith

/-- Expected sabotage complexity lower bound for the NAND tree (Section 5):
`RS_E(g_d) ≥ (1 / 7) · α^d`. -/
theorem expectedSabotageComplexity_nandTree_ge (d : ℕ) :
    (1 / 7 : ℝ) * directionalRate ^ d ≤ expectedSabotageComplexity (nandTree d) := by
  refine le_expectedSabotageComplexity fun μ c _ hμ hc ↦ ?_
  have havg :
      (1 / 7 : ℝ) * directionalRate ^ d ≤
        (hardPairDist d).weights.sum fun xy w ↦ w * expectedSabotageCost μ xy.1 xy.2 := by
    have hswap :
        ((hardPairDist d).weights.sum fun xy w ↦ w * expectedSabotageCost μ xy.1 xy.2) =
          μ.weights.sum fun T wT ↦
            wT * ((hardPairDist d).weights.sum fun xy w ↦ w * (sabotageCost T xy.1 xy.2 : ℝ)) := by
      simp only [expectedSabotageCost_eq_sum, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy _ ↦ Finset.sum_congr rfl fun T _ ↦ by ring
    rw [hswap]
    have htot : ∑ T ∈ μ.weights.support, μ.weights T = 1 := μ.total
    calc (1 / 7 : ℝ) * directionalRate ^ d
        = ∑ T ∈ μ.weights.support, μ.weights T * ((1 / 7 : ℝ) * directionalRate ^ d) := by
            rw [← Finset.sum_mul, htot, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun T hT ↦
            mul_le_mul_of_nonneg_left
              (hardPairDist_sabotageCost_ge d T
                (RandomizedDecisionTree.computes_zero_iff.mp hμ T hT))
              (μ.weights_nonneg T)
  have hub :
      ((hardPairDist d).weights.sum fun xy w ↦ w * expectedSabotageCost μ xy.1 xy.2) ≤ c := by
    refine StdSimplex.sum_mul_le_of_forall_le fun xy hxy ↦ ?_
    obtain ⟨hx, hy⟩ := mem_support_hardPairDist hxy
    exact hc xy.1 xy.2 hx hy
  exact havg.trans hub

/-- Expected sabotage complexity is at most zero-error randomized query complexity:
`RS_E(g) ≤ R₀(g)`. -/
theorem expectedSabotageComplexity_le_zeroErrorComplexity {ι : Type*} [Finite ι]
    (g : (ι → Bool) → Bool) :
    expectedSabotageComplexity g ≤ zeroErrorComplexity g := by
  refine le_zeroErrorComplexity fun μ c hμ hc ↦ ?_
  have hc0 : 0 ≤ c :=
    (RandomizedDecisionTree.expectedCost_nonneg (μ := μ) (x := fun _ ↦ false)).trans (hc _)
  refine expectedSabotageComplexity_le hc0 hμ fun x y _ _ ↦ ?_
  calc expectedSabotageCost μ x y
      ≤ μ.expectedCost x := by
        rw [expectedSabotageCost_eq_sum, RandomizedDecisionTree.expectedCost_eq_sum]
        refine Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sabotageCost_le_cost t x y))
            (μ.weights_nonneg t)
    _ ≤ c := hc x

/-- **Saks–Wigderson lower bound** for the NAND tree: `R₀(g_d) ≥ (1 / 7) · α^d`. -/
theorem zeroErrorComplexity_nandTree_ge (d : ℕ) :
    (1 / 7 : ℝ) * directionalRate ^ d ≤ zeroErrorComplexity (nandTree d) :=
  (expectedSabotageComplexity_nandTree_ge d).trans
    (expectedSabotageComplexity_le_zeroErrorComplexity (nandTree d))

/-- Lemma `lem:main22`: `RS(g_d) = Ω(α^d)`, explicitly `RS(g_d) ≥ (2 / 21) · α^d`. -/
theorem sabotageComplexity_nandTree_ge (d : ℕ) :
    (2 / 21 : ℝ) * directionalRate ^ d ≤ (sabotageComplexityDefault (nandTree d) : ℝ) := by
  have h1 := expectedSabotageComplexity_nandTree_ge d
  have h2 := two_mul_expectedSabotageComplexity_le_three_mul_sabotageComplexity (nandTree d)
  linarith

/-- **Santha lower bound** for the NAND tree: `R(g_d) = Ω(α^d)`, explicitly
`R_{1/3}(g_d) ≥ (2 / 63) · α^d`. -/
theorem randomizedComplexity_nandTree_ge (d : ℕ) :
    (2 / 63 : ℝ) * directionalRate ^ d ≤
      (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree d) : ℝ) := by
  have h1 := sabotageComplexity_nandTree_ge d
  have h2 : (sabotageComplexityDefault (nandTree d) : ℝ) ≤
      3 * (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree d) : ℝ) := by
    exact_mod_cast sabotageComplexityDefault_le_three_mul_randomizedComplexity (nandTree d)
  linarith

/-- Upper bound `R(g_d) ≤ 3 · (α - 1 / 2) · α^d` by Markov's inequality on the directional
algorithm (`CslibFrontier`). -/
theorem randomizedComplexity_nandTree_le (d : ℕ) :
    (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree d) : ℝ) ≤
      3 * (directionalRate - 1 / 2) * directionalRate ^ d := by
  obtain ⟨ν, hν⟩ := exists_hardest_distribution (1 / 3 : ℝ≥0) (nandTree d)
  rw [← hν]
  have h1 := distributionalComplexity_le_div_distributionalExpected (ε := (1 / 3 : ℝ≥0))
    (by norm_num) ν (nandTree d)
  have h2 := distributionalExpectedComplexity_le_zeroErrorComplexity ν (nandTree d)
  have h3 := zeroErrorComplexity_nandTree_le_rate d
  have hdiv : distributionalExpectedComplexity ν (nandTree d) / ((1 / 3 : ℝ≥0) : ℝ) =
      3 * distributionalExpectedComplexity ν (nandTree d) := by
    norm_num [div_eq_mul_inv]; ring
  linarith

/-- Section 5 tight comparison: `RS(g_d) = Θ(R(g_d))` for all `d`. -/
theorem sabotageComplexity_nandTree_theta_randomized (d : ℕ) :
    (sabotageComplexityDefault (nandTree d) : ℝ) ≤
      3 * (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree d) : ℝ) ∧
    (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree d) : ℝ) ≤
      40 * (sabotageComplexityDefault (nandTree d) : ℝ) := by
  refine ⟨by exact_mod_cast
      sabotageComplexityDefault_le_three_mul_randomizedComplexity (nandTree d), ?_⟩
  have hup := randomizedComplexity_nandTree_le d
  have hlo := sabotageComplexity_nandTree_ge d
  have hα_lt := directionalRate_lt_seven_fourths
  have hα_pos : 0 < directionalRate := by linarith [three_halves_lt_directionalRate]
  have hpow_nn : 0 ≤ directionalRate ^ d := pow_nonneg hα_pos.le d
  have hcoef : 3 * (directionalRate - 1 / 2) ≤ 40 * (2 / 21 : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef hpow_nn
  linarith

/-- **Theorem `thm:th4`**: Polynomial separation between product distributional complexity and
sabotage complexity on the complete binary NAND tree `g_d`: there exists `η ∈ (0, 1)` (explicitly
`η = 1 - log β / log α`) such that `D^prod(g_d) ≤ 63 · RS(g_d)^{1 - η}` for all `d : ℕ`. -/
theorem prodDistributionalComplexity_nandTree_le_rpow_sabotage :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      (prodDistributionalComplexityDefault (nandTree d) : ℝ) ≤
        C * (sabotageComplexityDefault (nandTree d) : ℝ) ^ (1 - η) := by
  set α := directionalRate
  set β := nandProductBase
  have hβ_gt1 : 1 < β := one_lt_nandProductBase
  have hβ_lt_α : β < α := nandProductBase_lt_directionalRate
  have hα_gt1 : 1 < α := hβ_gt1.trans hβ_lt_α
  have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ_gt1
  have hlogα_pos : 0 < Real.log α := Real.log_pos hα_gt1
  have hlog_lt : Real.log β < Real.log α := Real.log_lt_log (by linarith) hβ_lt_α
  set θ : ℝ := Real.log β / Real.log α
  have hθ_pos : 0 < θ := div_pos hlogβ_pos hlogα_pos
  have hθ_lt1 : θ < 1 := (div_lt_one hlogα_pos).mpr hlog_lt
  refine ⟨1 - θ, sub_pos.mpr hθ_lt1, by linarith, 63, by norm_num, fun d ↦ ?_⟩
  rw [sub_sub_cancel]
  have hβ_eq : β ^ d = (α ^ d) ^ θ := by
    rw [← Real.rpow_natCast β, ← Real.rpow_natCast α, ← Real.rpow_mul (by linarith), mul_comm,
      Real.rpow_mul (by linarith)]
    congr 1
    rw [Real.rpow_def_of_pos (by linarith)]
    have hmul : Real.log α * θ = Real.log β := mul_div_cancel₀ _ hlogα_pos.ne'
    rw [hmul, Real.exp_log (by linarith)]
  have hup := prodDistributionalComplexityDefault_nandTree_le_six_mul_base_pow d
  have hlo := sabotageComplexity_nandTree_ge d
  have hαd_le : α ^ d ≤ (21 / 2 : ℝ) * (sabotageComplexityDefault (nandTree d) : ℝ) := by linarith
  have hpow_le : (α ^ d) ^ θ ≤
      ((21 / 2 : ℝ) * (sabotageComplexityDefault (nandTree d) : ℝ)) ^ θ :=
    Real.rpow_le_rpow (pow_nonneg (by linarith) d) hαd_le hθ_pos.le
  have hconst_le : (21 / 2 : ℝ) ^ θ ≤ (21 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 21 / 2 by norm_num) hθ_lt1.le
  calc (prodDistributionalComplexityDefault (nandTree d) : ℝ)
      ≤ 6 * β ^ d := hup
    _ = 6 * (α ^ d) ^ θ := by rw [hβ_eq]
    _ ≤ 6 * ((21 / 2 : ℝ) * (sabotageComplexityDefault (nandTree d) : ℝ)) ^ θ :=
        mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    _ = 6 * (21 / 2 : ℝ) ^ θ * (sabotageComplexityDefault (nandTree d) : ℝ) ^ θ := by
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring
    _ ≤ 6 * (21 / 2 : ℝ) * (sabotageComplexityDefault (nandTree d) : ℝ) ^ θ := by
        gcongr
    _ = 63 * (sabotageComplexityDefault (nandTree d) : ℝ) ^ θ := by ring

/-- Corollary of Theorem `thm:th4` (`main.tex:173`): polynomial separation between `D^prod(g_d)`
and `R(g_d)`: `D^prod(g_d) ≤ 189 · R(g_d)^{1 - η}` for all `d : ℕ`. -/
theorem prodDistributionalComplexity_nandTree_le_rpow_randomized :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      (prodDistributionalComplexityDefault (nandTree d) : ℝ) ≤
        C * (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree d) : ℝ) ^ (1 - η) := by
  obtain ⟨η, hη0, hη1, C, hC0, hbound⟩ := prodDistributionalComplexity_nandTree_le_rpow_sabotage
  refine ⟨η, hη0, hη1, 3 * C, by linarith, fun d ↦ ?_⟩
  have hRS_le : (sabotageComplexityDefault (nandTree d) : ℝ) ≤
      3 * (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree d) : ℝ) := by
    exact_mod_cast sabotageComplexityDefault_le_three_mul_randomizedComplexity (nandTree d)
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
  have h1η_le1 : 1 - η ≤ 1 := by linarith
  have h3_le : (3 : ℝ) ^ (1 - η) ≤ 3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num) h1η_le1
  calc (prodDistributionalComplexityDefault (nandTree d) : ℝ)
      ≤ C * (sabotageComplexityDefault (nandTree d) : ℝ) ^ (1 - η) := hbound d
    _ ≤ C * (3 * (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree d) : ℝ)) ^
          (1 - η) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hRS_le h1η_pos.le) hC0.le
    _ = C * (3 : ℝ) ^ (1 - η) *
          (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree d) : ℝ) ^ (1 - η) := by
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring
    _ ≤ C * 3 *
          (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree d) : ℝ) ^ (1 - η) := by
        gcongr
    _ = 3 * C *
          (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree d) : ℝ) ^ (1 - η) := by
        ring

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on the depth-`2` complete binary NAND tree (`4` variables):
`nandTree 2` is non-constant, has strictly positive expected sabotage complexity, bounded-error
sabotage complexity, and randomized query complexity, and satisfies the Section 4–5 bounds. -/
theorem nonvacuity_witness_nandTree_two :
    (∃ x y, nandTree 2 x = false ∧ nandTree 2 y = true) ∧
      0 < expectedSabotageComplexity (nandTree 2) ∧
      0 < sabotageComplexityDefault (nandTree 2) ∧
      0 < Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree 2) := by
  have hxy : ∃ x y, nandTree 2 x = false ∧ nandTree 2 y = true := by
    obtain ⟨xy, hxy⟩ := (hardPairDist 2).support_weights_nonempty
    exact ⟨xy.1, xy.2, mem_support_hardPairDist hxy⟩
  have hα_pos : 0 < directionalRate := by linarith [three_halves_lt_directionalRate]
  have hrsE : 0 < expectedSabotageComplexity (nandTree 2) :=
    lt_of_lt_of_le (by positivity) (expectedSabotageComplexity_nandTree_ge 2)
  have hrs : 0 < sabotageComplexityDefault (nandTree 2) := by
    have h := sabotageComplexity_nandTree_ge 2
    have hpos : (0 : ℝ) < (sabotageComplexityDefault (nandTree 2) : ℝ) :=
      lt_of_lt_of_le (by positivity) h
    exact_mod_cast hpos
  have hr : 0 < Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree 2) := by
    have h := randomizedComplexity_nandTree_ge 2
    have hpos : (0 : ℝ) < (Cslib.QueryComplexity.randomizedComplexity (1 / 3) (nandTree 2) : ℝ) :=
      lt_of_lt_of_le (by positivity) h
    exact_mod_cast hpos
  exact ⟨hxy, hrsE, hrs, hr⟩

end Papers.arxiv_2401_15352
