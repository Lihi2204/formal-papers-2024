module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Finkelstein, "Generalized
   Fixed-Depth Prefix and Postfix Symbolic Regression Grammars", arXiv:2410.08137,
   https://arxiv.org/abs/2410.08137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_08137.Algorithms
public import Papers.arxiv_2410_08137.GraspBound
import Mathlib.Tactic.NormNum

/-!
# Concrete Paper Benchmark Examples and Non-Degenerate Witnesses

Concrete instantiations of the benchmark expressions and joint-hypothesis non-vacuity witnesses
from Edward Finkelstein, *Generalized Fixed-Depth Prefix and Postfix Symbolic Regression
Grammars* (`arXiv:2410.08137`):

- Figure 2 (`main.tex:158-194`): `f(x₁, x₂) = cos(x₁ + x₂) + (x₁ + x₂)` (depth `3`, `8` tokens),
  verifying the exact token orders `1`–`8` in both prefix and postfix notation, semantic
  evaluation over `ℝ`, grammar membership in `prefixGrammarLang 3` and `postfixGrammarLang 3`,
  and depth-preserving grasp-bound splicing.
- Table 1 Hemberg 1 (`main.tex:550`): `8 / (2 + x^2 + y^2)` (depth `4`, binary-only operator set
  `{+, -, *, /, ^}` with `N_U = 0`, `N_B = 5`, `N_L = 3`), verifying `depth = 4` and membership
  in both fixed-depth grammars.
- Non-degenerate real-vector witness for Equation (1)'s `srScore` (`EuclideanSpace ℝ (Fin 3)`),
  Equation (2)'s `uctValue`, Equation (5)'s `saAcceptProb`, and the unary-only (`N_B = 0`)
  postfix repair.

## Main definitions

- `Papers.arxiv_2410_08137.fig2Expr`: exact expression tree of Figure 2 (`main.tex:192`).
- `Papers.arxiv_2410_08137.hemberg1Expr`: exact expression tree of Hemberg Benchmark 1
  (Table 1, `main.tex:550`).

## Main results

- `fig2Expr_prefix_and_postfix`: exact 8-token prefix and postfix orders, depth `3`, semantic
  evaluation `Real.cos (a + b) + (a + b)`, and grammar membership for Figure 2.
- `fig2Expr_grasp_splice_witness`: concrete depth-preserving prefix right-grasp and postfix
  left-grasp subexpression mutation on `fig2Expr`.
- `hemberg1Expr_depth_and_grammars`: exact depth `4`, `N_T = 8`, and grammar membership for
  Hemberg Benchmark 1 (`N_U = 0, N_B = 5, N_L = 3`).
- `section3_algorithms_nonvacuity`: concrete non-degenerate witnesses for `srScore`, `uctValue`,
  `psoSelectIndex`, and `saClampedAcceptProb`.
-/

public section

namespace Papers.arxiv_2410_08137

/-! ### Figure 2 Example: `f(x₁, x₂) = cos(x₁ + x₂) + (x₁ + x₂)` (`main.tex:158-194`) -/

/-- Leaf operands for the Figure 2 expression `cos(x₁ + x₂) + (x₁ + x₂)`. -/
inductive Fig2Leaf : Type
  | x₁
  | x₂
  deriving DecidableEq, Repr

/-- Unary operators for the Figure 2 expression (`cos`). -/
inductive Fig2Unary : Type
  | cos
  deriving DecidableEq, Repr

/-- Binary operators for the Figure 2 expression (`+`). -/
inductive Fig2Binary : Type
  | add
  deriving DecidableEq, Repr

/-- Expression tree for Figure 2 (`main.tex:192`): `cos(x₁ + x₂) + (x₁ + x₂)`. -/
def fig2Expr : Expr Fig2Leaf Fig2Unary Fig2Binary :=
  .binary .add
    (.unary .cos (.binary .add (.leaf .x₁) (.leaf .x₂)))
    (.binary .add (.leaf .x₁) (.leaf .x₂))

/-- Real-valued semantic evaluation of Figure 2's token signature at `(a, b)`. -/
noncomputable def evalFig2 (a b : ℝ) (e : Expr Fig2Leaf Fig2Unary Fig2Binary) : ℝ :=
  e.eval
    (fun | .x₁ => a | .x₂ => b)
    (fun | .cos => Real.cos)
    (fun | .add => (· + ·))

/-- Complete verification of Figure 2 (`main.tex:158-194`): depth `3`, size `8`, exact token
orders `1`–`8` in both prefix and postfix notation, semantic evaluation `cos(a + b) + (a + b)`,
and acceptance by both depth-`3` grammars. -/
theorem fig2Expr_prefix_and_postfix (a b : ℝ) :
    fig2Expr.depth = 3 ∧
      fig2Expr.size = 8 ∧
      fig2Expr.toPrefix =
        [.binary .add, .unary .cos, .binary .add, .leaf .x₁, .leaf .x₂,
          .binary .add, .leaf .x₁, .leaf .x₂] ∧
      fig2Expr.toPostfix =
        [.leaf .x₁, .leaf .x₂, .binary .add, .unary .cos,
          .leaf .x₁, .leaf .x₂, .binary .add, .binary .add] ∧
      evalFig2 a b fig2Expr = Real.cos (a + b) + (a + b) ∧
      fig2Expr.toPrefix ∈ prefixGrammarLang 3 ∧
      fig2Expr.toPostfix ∈ postfixGrammarLang 3 := by
  have hdep : fig2Expr.depth = 3 := by
    simp only [fig2Expr, Expr.depth_binary, Expr.depth_unary, Expr.depth_leaf]
    rfl
  have hsz : fig2Expr.size = 8 := by
    simp only [fig2Expr, Expr.size_binary, Expr.size_unary, Expr.size_leaf]
  have hpre : fig2Expr.toPrefix =
      [.binary .add, .unary .cos, .binary .add, .leaf .x₁, .leaf .x₂,
        .binary .add, .leaf .x₁, .leaf .x₂] := by
    simp only [fig2Expr, Expr.toPrefix_binary, Expr.toPrefix_unary, Expr.toPrefix_leaf,
      List.cons_append, List.nil_append]
  have hpost : fig2Expr.toPostfix =
      [.leaf .x₁, .leaf .x₂, .binary .add, .unary .cos,
        .leaf .x₁, .leaf .x₂, .binary .add, .binary .add] := by
    simp only [fig2Expr, Expr.toPostfix_binary, Expr.toPostfix_unary, Expr.toPostfix_leaf,
      List.cons_append, List.nil_append]
  have heval : evalFig2 a b fig2Expr = Real.cos (a + b) + (a + b) := by
    simp only [evalFig2, fig2Expr, Expr.eval_binary, Expr.eval_unary, Expr.eval_leaf]
  exact ⟨hdep, hsz, hpre, hpost, heval,
    prefixGrammar_complete fig2Expr hdep, postfixGrammar_complete fig2Expr hdep⟩

/-- Concrete depth-preserving grasp-bound mutation on `fig2Expr`: replacing the depth-`1`
subexpression `x₁ + x₂` (at pre-order index `5` in prefix notation, and post-order index `6` in
postfix notation) with `cos(x₂)` (also depth `1`) yields valid depth-`3` prefix and postfix
expressions directly on the token lists. -/
theorem fig2Expr_grasp_splice_witness :
    let sub : Expr Fig2Leaf Fig2Unary Fig2Binary := .unary .cos (.leaf .x₂)
    (∃ w', prefixSplice fig2Expr.toPrefix 5 sub.toPrefix = some w' ∧
        w' ∈ prefixGrammarLang 3) ∧
      (∃ w', postfixSplice fig2Expr.toPostfix 6 sub.toPostfix = some w' ∧
        w' ∈ postfixGrammarLang 3) := by
  intro sub
  have hdep : fig2Expr.depth = 3 := by
    simp only [fig2Expr, Expr.depth_binary, Expr.depth_unary, Expr.depth_leaf]
    rfl
  have hsz : fig2Expr.size = 8 := by
    simp only [fig2Expr, Expr.size_binary, Expr.size_unary, Expr.size_leaf]
  have hsub : sub.depth = 1 := by
    simp only [sub, Expr.depth_unary, Expr.depth_leaf]
  have hi5 : 5 < fig2Expr.size := by omega
  have hi6 : 6 < fig2Expr.size := by omega
  have hs5 : (fig2Expr.preorderSubtrees[5]'(by
      rw [fig2Expr.preorderSubtrees_length]; exact hi5)).depth = 1 := by
    simp only [fig2Expr, Expr.preorderSubtrees_binary, Expr.preorderSubtrees_unary,
      Expr.preorderSubtrees_leaf, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.getElem_cons_zero, Expr.depth_binary, Expr.depth_leaf]
    rfl
  have hs6 : (fig2Expr.postorderSubtrees[6]'(by
      rw [fig2Expr.postorderSubtrees_length]; exact hi6)).depth = 1 := by
    simp only [fig2Expr, Expr.postorderSubtrees_binary, Expr.postorderSubtrees_unary,
      Expr.postorderSubtrees_leaf, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.getElem_cons_zero, Expr.depth_binary, Expr.depth_leaf]
    rfl
  refine ⟨prefixMutation_preserves_lang fig2Expr sub hdep 5 hi5 hs5 hsub, ?_⟩
  obtain ⟨w', hsp, hmem, _⟩ := postfixMutation_preserves_lang fig2Expr sub hdep 6 hi6 hs6 hsub
  exact ⟨w', hsp, hmem⟩

/-! ### Table 1 Hemberg Benchmark 1: `8 / (2 + x^2 + y^2)` (`main.tex:542-550`) -/

/-- Leaf tokens of the Hemberg benchmark signature (`{const, x, y}`, `N_L = 3`, `main.tex:542`). -/
inductive HembergLeaf : Type
  | const (val : ℕ)
  | x
  | y
  deriving DecidableEq, Repr

/-- Binary operators of the Hemberg benchmark signature (`{+, -, *, /, ^}`, `N_B = 5`,
`main.tex:542`). -/
inductive HembergBinary : Type
  | add
  | sub
  | mul
  | div
  | pow
  deriving DecidableEq, Repr

/-- Expression tree for Hemberg Benchmark 1 (`main.tex:550`): `8 / ((2 + x^2) + y^2)`, using a
binary-only operator set (`U = Empty`, `N_U = 0`, `N_B = 5`). -/
def hemberg1Expr : Expr HembergLeaf Empty HembergBinary :=
  .binary .div
    (.leaf (.const 8))
    (.binary .add
      (.binary .add
        (.leaf (.const 2))
        (.binary .pow (.leaf .x) (.leaf (.const 2))))
      (.binary .pow (.leaf .y) (.leaf (.const 2))))

/-- Verification of Hemberg Benchmark 1 (Table 1, `main.tex:550`): exact depth `4`, size `11`,
and acceptance by both the depth-`4` prefix grammar and depth-`4` postfix grammar even with
`N_U = 0` (`U = Empty`). -/
theorem hemberg1Expr_depth_and_grammars :
    hemberg1Expr.depth = 4 ∧
      hemberg1Expr.size = 11 ∧
      hemberg1Expr.toPrefix ∈ prefixGrammarLang 4 ∧
      hemberg1Expr.toPostfix ∈ postfixGrammarLang 4 := by
  have hdep : hemberg1Expr.depth = 4 := by
    simp only [hemberg1Expr, Expr.depth_binary, Expr.depth_leaf]
    rfl
  have hsz : hemberg1Expr.size = 11 := by
    simp only [hemberg1Expr, Expr.size_binary, Expr.size_leaf]
  exact ⟨hdep, hsz,
    prefixGrammar_complete hemberg1Expr hdep,
    postfixGrammar_complete hemberg1Expr hdep⟩

/-! ### Non-Degenerate Witnesses for Section 3 Algorithmic Formulas -/

/-- Concrete non-degenerate joint witnesses for the Section 3 scoring, MCTS, PSO, and Simulated
Annealing theorems (`main.tex:359-531`):
1. A non-zero residual pair in `EuclideanSpace ℝ (Fin 3)` achieves `0 < srScore yHat y < 1`.
2. MCTS UCT satisfies `q ≤ uctValue q √2 10 3` and `mctsRunC [false, false, true] = √2`.
3. PSO modular index selection maps `pos = -3.2` into `{0, ..., 7}` (`< 8`).
4. Simulated Annealing raw `exp(Δ / T)` exceeds `1` when `Δ = 0.2 > 0` while the clamped
   acceptance probability lies in `(0, 1]`, and `saCoolRatio 0 * 0.1 < 0.1`. -/
theorem section3_algorithms_nonvacuity :
    (∃ (yHat y : EuclideanSpace ℝ (Fin 3)),
        yHat ≠ y ∧ srScore yHat y ∈ Set.Ioo (0 : ℝ) 1) ∧
      (0.5 ≤ uctValue 0.5 (Real.sqrt 2) 10 3 ∧
        Real.sqrt 2 ≤ mctsRunC [false, false, true]) ∧
      psoSelectIndex (-3.2 : ℝ) 8 < 8 ∧
      (1 < saAcceptProb 0.9 0.7 0.05 ∧
        saClampedAcceptProb 0.9 0.7 0.05 ∈ Set.Ioc (0 : ℝ) 1 ∧
        saCoolRatio 0 * 0.1 < 0.1) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
    have hne_v : v ≠ 0 := by
      intro h
      have h0 : v 0 = (0 : ℝ) := by rw [h]; rfl
      exact one_ne_zero h0
    refine ⟨v, 0, hne_v, ?_⟩
    have hmem := srScore_mem_Icc (by omega : 0 < 3) v 0
    have hpos := srScore_pos (by omega : 0 < 3) v 0
    have hne1 : srScore v 0 ≠ 1 :=
      fun h1 ↦ hne_v ((srScore_eq_one_iff (by omega : 0 < 3) v 0).mp h1)
    exact ⟨hpos, lt_of_le_of_ne hmem.2 hne1⟩
  · exact uctValue_ge_q (Real.sqrt_nonneg 2) 10 3
  · exact sqrt_two_le_mctsRunC [false, false, true]
  · exact psoSelectIndex_lt (-3.2 : ℝ) (by omega)
  · exact one_lt_saAcceptProb_of_gt (by norm_num) (by norm_num)
  · exact saClampedAcceptProb_mem_Ioc 0.9 0.7 0.05
  · exact saCoolStep_lt (by norm_num) 0

end Papers.arxiv_2410_08137
