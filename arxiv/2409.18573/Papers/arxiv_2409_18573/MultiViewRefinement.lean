module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, Abhay
   Sharma, "Optimal Tree-Based Mechanisms for Differentially Private Approximate CDFs",
   arXiv:2409.18573, https://arxiv.org/abs/2409.18573, DOI:
   https://doi.org/10.1109/tit.2026.3704677. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18573.RightCovering
public import Papers.arxiv_2409_18573.TreeError

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-View Tree Refinement and Variance Reduction (Appendix B & Lemma IV.4)

This module formalizes the two-step multi-view variance-reduction refinement of
constant-branching, equal-budget tree-based CDF mechanisms from Appendix B
(`honaker.tex`) and Section IV.2
(`l2-opt.tex`, Lemma IV.4) of Rameshwar,
Tandon, and Sharma (`arXiv:2409.18573`) under standard Lean axioms:

1. **Step 1 (`honaker.tex:9-29`, Proposition B.1)**: bottom-up recursive
   refinement `honakerBottomUp` ($\tilde{M}_{\chi(v)}$) combining each internal non-root node's
   Laplace estimate with the sum of its $\beta$ children's refined estimates via the unique
   variance-minimizing weight `honakerWeight`, achieving variance
   $\mathrm{Var}(\tilde{M}_{\chi(v)}) = (\sum_{j=0}^{m-1-i} \beta^{-j})^{-1} \cdot 8 /
   \widehat{\varepsilon}^2$ (`variance_honakerBottomUp`).
2. **Step 2 (`honaker.tex:30-58`)**: left/right cumulative estimators `honakerLeftCumEst`
   ($\overrightarrow{M}_{\chi, v}$) and `honakerRightCumEst` ($\overleftarrow{M}_{\chi, v}$),
   averaged cumulative estimator `honakerRefinedCumEst` ($M^{\mathrm{ref}}_{\chi, v}$),
   post-processing map `refinedTreeCDFPostProcess`, and the refined mechanism
   `refinedTreeCDFMechanism` ($\mathbf{F}^{\mathrm{tree, ref}}_{\beta, \widehat{\varepsilon}}$),
   with pure $\varepsilon$-differential privacy
   (`refinedTreeCDFMechanism_isDifferentiallyPrivate`) and coordinatewise unbiasedness
   (`integral_eval_refinedTreeCDFMechanism`).
3. **Lemma IV.4 (`\label{lem:honaker}`, `l2-opt.tex:256-262` & `honaker.tex:59-61`)**: exact
   expected squared $\ell_2$-error `sqL2Error_refinedTreeCDFMechanism` (plus the 1-indexed `Icc` /
   `zpow` form `sqL2Error_refinedTreeCDFMechanism_eq_sum_Icc` matching the paper's display
   equation verbatim) and factor-of-2 dominance bounds `sqL2Error_refinedTreeCDFMechanism_le_half`
   and `sqL2Error_refinedTreeCDFMechanism_lt_half`.

## Main declarations

- `Papers.arxiv_2409_18573.honakerGeomSum`, `Papers.arxiv_2409_18573.honakerWeight`,
  `Papers.arxiv_2409_18573.honakerWeight_minimizes_step_variance`,
  `Papers.arxiv_2409_18573.honakerBottomUp`,
  `Papers.arxiv_2409_18573.variance_honakerBottomUp`:
  Step 1 bottom-up estimator and its exact variance.
- `Papers.arxiv_2409_18573.honakerLeftCumEst`, `Papers.arxiv_2409_18573.honakerRightCumEst`,
  `Papers.arxiv_2409_18573.honakerRefinedCumEst`,
  `Papers.arxiv_2409_18573.refinedTreeCDFMechanism`,
  `Papers.arxiv_2409_18573.refinedTreeCDFMechanism_isDifferentiallyPrivate`,
  `Papers.arxiv_2409_18573.integral_eval_refinedTreeCDFMechanism`:
  Step 2 multi-view refined CDF mechanism, differential privacy, and unbiasedness.
- `Papers.arxiv_2409_18573.sqL2Error_refinedTreeCDFMechanism`,
  `Papers.arxiv_2409_18573.sqL2Error_refinedTreeCDFMechanism_eq_sum_Icc`,
  `Papers.arxiv_2409_18573.sqL2Error_refinedTreeCDFMechanism_le_half`,
  `Papers.arxiv_2409_18573.sqL2Error_refinedTreeCDFMechanism_lt_half`:
  exact expected squared $\ell_2$-error and $> 2\times$ reduction.

## Source correspondence

From `honaker.tex` (Appendix B) and `l2-opt.tex` (Section IV.2,
`arXiv:2409.18573`):

- Proposition B.1 (`\label{prop:hon}`, `honaker.tex:12-30`): `honakerGeomSum`, `honakerWeight`,
  `honakerWeight_minimizes_step_variance`, `honakerBottomUp`, `variance_honakerBottomUp`.
- Step 2 & Lemma IV.4 (`\label{lem:honaker}`, `honaker.tex:43-61` & `l2-opt.tex:256-262`):
  `refinedTreeCDFMechanism`, `refinedTreeCDFMechanism_isDifferentiallyPrivate`,
  `integral_eval_refinedTreeCDFMechanism`, `sqL2Error_refinedTreeCDFMechanism`,
  `sqL2Error_refinedTreeCDFMechanism_eq_sum_Icc`, `sqL2Error_refinedTreeCDFMechanism_lt_half`.

## Formalization Notes

See `Papers/arxiv_2409_18573/RightCovering.lean` and `README.md#formalization-notes` Item 7
regarding `honaker.tex:37`.
-/

@[expose] public section

namespace Papers.arxiv_2409_18573

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### Step 1: Geometric Precision Sums, Optimal Weights, and Bottom-Up Refinement -/

section Step1BottomUp

/-- Geometric precision factor $S_d(\beta) = \sum_{j=0}^{d} \beta^{-j}$ (`honaker.tex:16`). -/
noncomputable def honakerGeomSum (β d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ((β : ℝ) ^ j)⁻¹

/-- Unfolding formula for `honakerGeomSum`. -/
lemma honakerGeomSum_def (β d : ℕ) :
    honakerGeomSum β d = ∑ j ∈ Finset.range (d + 1), ((β : ℝ) ^ j)⁻¹ := rfl

/-- Equivalence between `honakerGeomSum` and $\sum_{j=0}^{d} \beta^{-j}$ via `zpow`. -/
lemma honakerGeomSum_eq_sum_neg_zpow (β d : ℕ) :
    honakerGeomSum β d = ∑ j ∈ Finset.range (d + 1), (β : ℝ) ^ (-(j : ℤ)) :=
  Finset.sum_congr rfl fun j _ ↦ by rw [zpow_neg, zpow_natCast]

/-- Base value $S_0(\beta) = 1$ at leaf nodes ($d = 0$). -/
@[simp] lemma honakerGeomSum_zero (β : ℕ) : honakerGeomSum β 0 = 1 := by
  simp [honakerGeomSum_def]

/-- Step recurrence $S_{d+1}(\beta) = 1 + \beta^{-1} S_d(\beta)$. -/
lemma honakerGeomSum_succ (β d : ℕ) :
    honakerGeomSum β (d + 1) = 1 + (β : ℝ)⁻¹ * honakerGeomSum β d := by
  rw [honakerGeomSum_def, Finset.sum_range_succ', pow_zero, inv_one, honakerGeomSum_def,
    Finset.mul_sum, add_comm]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ', mul_inv])

/-- Lower bound $1 \le S_d(\beta)$ for $\beta \ge 1$. -/
lemma one_le_honakerGeomSum {β : ℕ} (hβ : 0 < β) (d : ℕ) : 1 ≤ honakerGeomSum β d := by
  induction d with
  | zero => rw [honakerGeomSum_zero]
  | succ d ih =>
    rw [honakerGeomSum_succ]
    have : (0 : ℝ) < β := Nat.cast_pos.mpr hβ
    linarith [show 0 ≤ (β : ℝ)⁻¹ * honakerGeomSum β d by positivity]

/-- Positivity of `honakerGeomSum` for $\beta \ge 1$. -/
lemma honakerGeomSum_pos {β : ℕ} (hβ : 0 < β) (d : ℕ) : 0 < honakerGeomSum β d :=
  lt_of_lt_of_le zero_lt_one (one_le_honakerGeomSum hβ d)

/-- Strict inequality $1 < S_d(\beta)$ whenever $\beta \ge 1$ and $d \ge 1$. -/
lemma one_lt_honakerGeomSum {β : ℕ} (hβ : 0 < β) {d : ℕ} (hd : 0 < d) :
    1 < honakerGeomSum β d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [honakerGeomSum_succ]
  have : (0 : ℝ) < β := Nat.cast_pos.mpr hβ
  have := honakerGeomSum_pos hβ k
  linarith [show 0 < (β : ℝ)⁻¹ * honakerGeomSum β k by positivity]

/-- Variance-minimizing weight $\alpha_d = S_{d+1}(\beta)^{-1}$ for an internal node at distance
$d + 1$ above the leaves (`honaker.tex:20`). -/
noncomputable def honakerWeight (β d : ℕ) : ℝ := (honakerGeomSum β (d + 1))⁻¹

/-- Unfolding formula for `honakerWeight`. -/
lemma honakerWeight_def (β d : ℕ) : honakerWeight β d = (honakerGeomSum β (d + 1))⁻¹ := rfl

/-- Rational expression $\alpha_d = (1 + \beta^{-1} S_d(\beta))^{-1}$ (`honaker.tex:20`). -/
lemma honakerWeight_eq_inv_one_add (β d : ℕ) :
    honakerWeight β d = (1 + (β : ℝ)⁻¹ * honakerGeomSum β d)⁻¹ := by
  rw [honakerWeight_def, honakerGeomSum_succ]

/-- Quadratic optimality of `honakerWeight` (`honaker.tex:20-23`): combining a direct Laplace
estimate of variance $\sigma^2 = 8 / \widehat{\varepsilon}^2$ with the sum of $\beta$ independent
child estimates each of variance $S_d(\beta)^{-1} \sigma^2$ has variance uniquely minimized over
$\alpha \in \mathbb{R}$ at $\alpha = \mathrm{honakerWeight}\,\beta\,d$. -/
theorem honakerWeight_minimizes_step_variance {β : ℕ} (hβ : 0 < β) (d : ℕ) {εHat : ℝ}
    (hε : 0 < εHat) (α : ℝ) :
    (honakerGeomSum β (d + 1))⁻¹ * (8 / εHat ^ 2) ≤
      (α ^ 2 + (1 - α) ^ 2 * (β : ℝ) * (honakerGeomSum β d)⁻¹) * (8 / εHat ^ 2) ∧
    ((α ^ 2 + (1 - α) ^ 2 * (β : ℝ) * (honakerGeomSum β d)⁻¹) * (8 / εHat ^ 2) =
      (honakerGeomSum β (d + 1))⁻¹ * (8 / εHat ^ 2) ↔ α = honakerWeight β d) := by
  have hβr : (0 : ℝ) < β := Nat.cast_pos.mpr hβ
  have hSd : 0 < honakerGeomSum β d := honakerGeomSum_pos hβ d
  have hSd1 : 0 < honakerGeomSum β (d + 1) := honakerGeomSum_pos hβ (d + 1)
  have hσ : 0 < 8 / εHat ^ 2 := by positivity
  have hident :
      α ^ 2 + (1 - α) ^ 2 * (β : ℝ) * (honakerGeomSum β d)⁻¹ - (honakerGeomSum β (d + 1))⁻¹ =
        (1 + (β : ℝ) * (honakerGeomSum β d)⁻¹) * (α - honakerWeight β d) ^ 2 := by
    rw [honakerWeight_def, honakerGeomSum_succ]
    have hden : 1 + (β : ℝ)⁻¹ * honakerGeomSum β d ≠ 0 := by
      rw [← honakerGeomSum_succ]; exact hSd1.ne'
    field_simp [hβr.ne', hSd.ne', hden]; ring
  have hcoef : 0 < 1 + (β : ℝ) * (honakerGeomSum β d)⁻¹ := by positivity
  refine ⟨mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (α - honakerWeight β d)]) hσ.le,
    ⟨fun hEq ↦ ?_, fun hα ↦ ?_⟩⟩
  · have hEq' := mul_right_cancel₀ hσ.ne' hEq
    have hprod0 : (1 + (β : ℝ) * (honakerGeomSum β d)⁻¹) * (α - honakerWeight β d) ^ 2 = 0 := by
      rw [← hident, hEq', sub_self]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod0).resolve_left hcoef.ne'))
  · subst hα; rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hident; rw [hident]

/-- Step 1 recursive bottom-up refined node count estimator $\tilde{M}_{\chi(u)}$
(`\eqref{eq:hon1}`, `honaker.tex:9-11`). -/
noncomputable def honakerBottomUp {N h β : ℕ} (val : TreeNode h (fun _ ↦ β) → ℝ)
    (u : TreeNode h (fun _ ↦ β)) : ℝ :=
  if _hu0 : u.1.1 = 0 then (N : ℝ)
  else if hi : u.1.1 < h then
    let α := (honakerGeomSum β (h - u.1.1))⁻¹
    α * val u + (1 - α) * ∑ c : Fin β, honakerBottomUp (N := N) val (childNode u hi c)
  else val u
termination_by h - u.1.1
decreasing_by change h - (u.1.1 + 1) < h - u.1.1; omega

/-- At the root node $v_1$, `honakerBottomUp` evaluates to $N$. -/
lemma honakerBottomUp_of_level_zero {N h β : ℕ} (val : TreeNode h (fun _ ↦ β) → ℝ)
    {u : TreeNode h (fun _ ↦ β)} (hu0 : u.1.1 = 0) :
    honakerBottomUp (N := N) val u = (N : ℝ) := by
  rw [honakerBottomUp]; simp [hu0]

/-- At `rootNode`, `honakerBottomUp` evaluates to $N$. -/
@[simp] lemma honakerBottomUp_rootNode {N h β : ℕ} (val : TreeNode h (fun _ ↦ β) → ℝ) :
    honakerBottomUp (N := N) val (rootNode : TreeNode h (fun _ ↦ β)) = (N : ℝ) :=
  honakerBottomUp_of_level_zero val rfl

/-- At any non-root leaf node ($u.1.1 = h$, $u.1.1 \neq 0$), `honakerBottomUp` equals `val u`. -/
lemma honakerBottomUp_of_leaf {N h β : ℕ} (val : TreeNode h (fun _ ↦ β) → ℝ)
    {u : TreeNode h (fun _ ↦ β)} (hu0 : u.1.1 ≠ 0) (huh : u.1.1 = h) :
    honakerBottomUp (N := N) val u = val u := by
  rw [honakerBottomUp]; simp [hu0, show ¬ (u.1.1 < h) by omega]

/-- At any internal non-root node, `honakerBottomUp` satisfies `\eqref{eq:hon1}`. -/
lemma honakerBottomUp_of_internal {N h β : ℕ} (val : TreeNode h (fun _ ↦ β) → ℝ)
    {u : TreeNode h (fun _ ↦ β)} (hu0 : u.1.1 ≠ 0) (hi : u.1.1 < h) :
    honakerBottomUp (N := N) val u =
      (honakerGeomSum β (h - u.1.1))⁻¹ * val u +
        (1 - (honakerGeomSum β (h - u.1.1))⁻¹) *
          ∑ c : Fin β, honakerBottomUp (N := N) val (childNode u hi c) := by
  conv_lhs => rw [honakerBottomUp]
  simp [hu0, hi]

/-- Measurability of `honakerBottomUp` in the node-value vector `val`. -/
lemma measurable_honakerBottomUp {N h β : ℕ} (u : TreeNode h (fun _ ↦ β)) :
    Measurable (fun val : TreeNode h (fun _ ↦ β) → ℝ ↦ honakerBottomUp (N := N) val u) := by
  suffices ∀ d : ℕ, ∀ w : TreeNode h (fun _ ↦ β), h - w.1.1 = d →
      Measurable (fun val : TreeNode h (fun _ ↦ β) → ℝ ↦ honakerBottomUp (N := N) val w) from
    this (h - u.1.1) u rfl
  intro d; induction d with
  | zero =>
    intro w _; by_cases hw0 : w.1.1 = 0
    · simp_rw [honakerBottomUp_of_level_zero _ hw0]; exact measurable_const
    · simp_rw [honakerBottomUp_of_leaf _ hw0 (by have := w.1.2; omega)]
      exact measurable_pi_apply w
  | succ d ih =>
    intro w _; by_cases hw0 : w.1.1 = 0
    · simp_rw [honakerBottomUp_of_level_zero _ hw0]; exact measurable_const
    · have hwh : w.1.1 < h := by omega
      simp_rw [honakerBottomUp_of_internal _ hw0 hwh]
      exact ((measurable_pi_apply w).const_mul _).add
        ((Finset.measurable_fun_sum _ fun c _ ↦
          ih (childNode w hwh c) (by change h - (w.1.1 + 1) = d; omega)).const_mul _)

private lemma sum_childNode_nodeCount {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    (u : TreeNode h (fun _ ↦ β)) (hi : u.1.1 < h) (x : Fin N → ℝ) :
    ∑ c : Fin β, nodeCount a b (childNode u hi c) x = nodeCount a b u x := by
  classical
  simp only [nodeCount_def, ← Nat.cast_sum]; congr 1
  have hfilt : (Finset.univ.filter fun i : Fin N ↦ x i ∈ nodeInterval a b u) =
      Finset.univ.biUnion fun c : Fin β ↦
        Finset.univ.filter fun i : Fin N ↦ x i ∈ nodeInterval a b (childNode u hi c) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      ← nodeInterval_eq_iUnion_childNode (fun _ ↦ hβ) hab u hi, Set.mem_iUnion]
  rw [hfilt, Finset.card_biUnion]; intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_filter]; intro i _ hi₁ hi₂
  have hnode_ne : childNode u hi c₁ ≠ childNode u hi c₂ := fun hEq ↦ hne <| by
    have hf : Fin.snoc (α := fun _ : Fin (u.1.1 + 1) ↦ Fin β) u.2 c₁ =
        Fin.snoc (α := fun _ : Fin (u.1.1 + 1) ↦ Fin β) u.2 c₂ :=
      eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    simpa only [Fin.snoc_last] using congr_fun hf (Fin.last u.1.1)
  have hlvl : (childNode u hi c₁).1 = (childNode u hi c₂).1 := rfl
  exact Set.disjoint_left.mp (disjoint_nodeInterval_of_level_eq hab hlvl hnode_ne) hi₁ hi₂

/-- Exactness of `honakerBottomUp` on noiseless node counts at non-root nodes. -/
theorem honakerBottomUp_nodeCount_nonRoot {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    (x : Fin N → ℝ) {u : TreeNode h (fun _ ↦ β)} (hu0 : u.1.1 ≠ 0) :
    honakerBottomUp (N := N) (fun w ↦ nodeCount a b w x) u = nodeCount a b u x := by
  suffices ∀ d : ℕ, ∀ w : TreeNode h (fun _ ↦ β), w.1.1 ≠ 0 → h - w.1.1 = d →
      honakerBottomUp (N := N) (fun q ↦ nodeCount a b q x) w = nodeCount a b w x from
    this (h - u.1.1) u hu0 rfl
  intro d; induction d with
  | zero => intro w hw0 _; exact honakerBottomUp_of_leaf _ hw0 (by have := w.1.2; omega)
  | succ d ih =>
    intro w hw0 _; have hwh : w.1.1 < h := by omega
    rw [honakerBottomUp_of_internal _ hw0 hwh, Finset.sum_congr rfl fun c _ ↦
      ih (childNode w hwh c) (by simp) (by change h - (w.1.1 + 1) = d; omega),
      sum_childNode_nodeCount hβ hab w hwh x]; ring

private lemma eq_rootNode_of_level_zero {h : ℕ} {n : Fin h → ℕ} {u : TreeNode h n}
    (hu0 : u.1.1 = 0) : u = rootNode := by
  rcases u with ⟨i_u, f_u⟩
  have hi_u : i_u = ⟨0, Nat.zero_lt_succ h⟩ := Fin.ext hu0
  subst hi_u; ext; · rfl
  · simp only [rootNode_def]; exact heq_of_eq (funext fun r ↦ Fin.elim0 r)

/-- Exactness of `honakerBottomUp` on all tree nodes when $x \in [a, b)^N$. -/
theorem honakerBottomUp_nodeCount {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    {x : Fin N → ℝ} (hx : InInterval a b x) (u : TreeNode h (fun _ ↦ β)) :
    honakerBottomUp (N := N) (fun w ↦ nodeCount a b w x) u = nodeCount a b u x := by
  by_cases hu0 : u.1.1 = 0
  · rw [honakerBottomUp_of_level_zero _ hu0, eq_rootNode_of_level_zero hu0,
      nodeCount_rootNode_eq hx]
  · exact honakerBottomUp_nodeCount_nonRoot hβ hab x hu0

private noncomputable def honakerCoeff {h β : ℕ} (u w : NonRootNode h (fun _ ↦ β)) : ℝ := by
  classical
  exact if hi : u.1.1.1 < h then
      let α := (honakerGeomSum β (h - u.1.1.1))⁻¹
      (if u = w then α else 0) +
        (1 - α) * ∑ c : Fin β, honakerCoeff ⟨childNode u.1 hi c, by simp⟩ w
    else if u = w then 1 else 0
termination_by h - u.1.1.1
decreasing_by change h - (u.1.1.1 + 1) < h - u.1.1.1; omega

private lemma honakerCoeff_of_leaf {h β : ℕ} {u : NonRootNode h (fun _ ↦ β)} (huh : u.1.1.1 = h)
    (w : NonRootNode h (fun _ ↦ β)) [DecidableEq (NonRootNode h (fun _ ↦ β))] :
    honakerCoeff u w = (if u = w then 1 else 0) := by
  conv_lhs => rw [honakerCoeff]
  simp [show ¬ (u.1.1.1 < h) by omega]

private lemma honakerCoeff_of_internal {h β : ℕ} {u : NonRootNode h (fun _ ↦ β)}
    (hi : u.1.1.1 < h) (w : NonRootNode h (fun _ ↦ β)) [DecidableEq (NonRootNode h (fun _ ↦ β))] :
    honakerCoeff u w =
      ((if u = w then (honakerGeomSum β (h - u.1.1.1))⁻¹ else 0) +
        (1 - (honakerGeomSum β (h - u.1.1.1))⁻¹) *
          ∑ c : Fin β, honakerCoeff ⟨childNode u.1 hi c, by simp⟩ w) := by
  conv_lhs => rw [honakerCoeff]
  simp [hi]

private lemma honakerCoeff_eq_zero_of_not_isAncestorOrEq {h β : ℕ}
    {u w : NonRootNode h (fun _ ↦ β)} (hnot : ¬ isAncestorOrEq u.1 w.1) :
    honakerCoeff u w = 0 := by
  classical
  suffices ∀ d : ℕ, ∀ q : NonRootNode h (fun _ ↦ β), h - q.1.1.1 = d →
      ¬ isAncestorOrEq q.1 w.1 → honakerCoeff q w = 0 from this (h - u.1.1.1) u rfl hnot
  intro d; induction d with
  | zero =>
    intro q _ hnotq; rw [honakerCoeff_of_leaf (by have := q.1.1.2; omega)]
    simp [show q ≠ w from fun hEq ↦ hnotq (hEq ▸ isAncestorOrEq_refl q.1)]
  | succ d ih =>
    intro q _ hnotq; have hqi : q.1.1.1 < h := by omega
    rw [honakerCoeff_of_internal hqi, Finset.sum_eq_zero fun c _ ↦
      ih ⟨childNode q.1 hqi c, by simp⟩ (by change h - (q.1.1.1 + 1) = d; omega)
        fun hanc ↦ hnotq (isAncestorOrEq_trans (isAncestorOrEq_childNode q.1 hqi c) hanc)]
    simp [show q ≠ w from fun hEq ↦ hnotq (hEq ▸ isAncestorOrEq_refl q.1)]

private lemma honakerBottomUp_sub_nodeCount {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    (x : Fin N → ℝ) (z : NonRootNode h (fun _ ↦ β) → ℝ) (u : NonRootNode h (fun _ ↦ β)) :
    honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x =
      ∑ w : NonRootNode h (fun _ ↦ β), honakerCoeff u w * (z w - nodeCount a b w.1 x) := by
  classical
  suffices ∀ d : ℕ, ∀ q : NonRootNode h (fun _ ↦ β), h - q.1.1.1 = d →
      honakerBottomUp (N := N) (extendRootCount (N := N) z) q.1 - nodeCount a b q.1 x =
        ∑ w : NonRootNode h (fun _ ↦ β), honakerCoeff q w * (z w - nodeCount a b w.1 x) from
    this (h - u.1.1.1) u rfl
  intro d; induction d with
  | zero =>
    intro q _; have hqh : q.1.1.1 = h := by have := q.1.1.2; omega
    rw [honakerBottomUp_of_leaf _ q.2 hqh,
      show extendRootCount (N := N) z q.1 = z q by simp [extendRootCount_def, q.2]]
    simp_rw [honakerCoeff_of_leaf hqh]
    rw [Finset.sum_eq_single q (fun _ _ hne ↦ by simp [hne.symm])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ q)))]; simp
  | succ d ih =>
    intro q _; have hqi : q.1.1.1 < h := by omega
    rw [honakerBottomUp_of_internal _ q.2 hqi,
      show extendRootCount (N := N) z q.1 = z q by simp [extendRootCount_def, q.2]]
    set α := (honakerGeomSum β (h - q.1.1.1))⁻¹
    have htrue : nodeCount a b q.1 x =
        α * nodeCount a b q.1 x +
          (1 - α) * ∑ c : Fin β, nodeCount a b (childNode q.1 hqi c) x := by
      rw [sum_childNode_nodeCount hβ hab q.1 hqi x]; ring
    conv_lhs => rw [htrue]
    rw [show α * z q + (1 - α) * ∑ c : Fin β,
          honakerBottomUp (N := N) (extendRootCount (N := N) z) (childNode q.1 hqi c) -
        (α * nodeCount a b q.1 x + (1 - α) * ∑ c : Fin β, nodeCount a b (childNode q.1 hqi c) x) =
        α * (z q - nodeCount a b q.1 x) + (1 - α) * ∑ c : Fin β,
          (honakerBottomUp (N := N) (extendRootCount (N := N) z) (childNode q.1 hqi c) -
            nodeCount a b (childNode q.1 hqi c) x) by rw [Finset.sum_sub_distrib]; ring]
    simp_rw [fun c : Fin β ↦
      ih ⟨childNode q.1 hqi c, by simp⟩ (by change h - (q.1.1.1 + 1) = d; omega)]
    rw [Finset.sum_comm, Finset.mul_sum, show α * (z q - nodeCount a b q.1 x) =
        ∑ w : NonRootNode h (fun _ ↦ β), (if q = w then α else 0) * (z w - nodeCount a b w.1 x) by
      symm; rw [Finset.sum_eq_single q (fun _ _ hne ↦ by simp [hne.symm])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ q)))]; simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [honakerCoeff_of_internal hqi]; simp_rw [← Finset.sum_mul]; ring

private lemma eval_map_constLaplace {N h β : ℕ} (a b : ℝ) {εHat : ℝ} (hε : 0 < εHat)
    (x : Fin N → ℝ) (w : NonRootNode h (fun _ ↦ β)) :
    (treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x).map (fun z ↦ z w) =
      TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / εHat) := by
  have _ : ∀ q : NonRootNode h (fun _ ↦ β), IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure (nodeCount a b q.1 x) (2 / εHat)) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (div_pos two_pos hε) _
  rw [treeNonRootNoisyCounts_def]; exact (measurePreserving_eval _ w).map_eq

private lemma integrable_centered_coord {N h β : ℕ} (a b : ℝ) {εHat : ℝ} (hε : 0 < εHat)
    (x : Fin N → ℝ) (w : NonRootNode h (fun _ ↦ β)) :
    Integrable (fun z : NonRootNode h (fun _ ↦ β) → ℝ ↦ z w - nodeCount a b w.1 x)
      (treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) := by
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / εHat)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (div_pos two_pos hε)
      (nodeCount a b w.1 x)
  have h1 := (TauCeti.Probability.integrable_id_laplaceMeasure (b := 2 / εHat)
    (nodeCount a b w.1 x)).sub (integrable_const (nodeCount a b w.1 x))
  rw [← eval_map_constLaplace a b hε x w] at h1
  exact (integrable_map_measure h1.aestronglyMeasurable
    (measurable_pi_apply w).aemeasurable).mp h1

private lemma integral_centered_coord {N h β : ℕ} (a b : ℝ) {εHat : ℝ} (hε : 0 < εHat)
    (x : Fin N → ℝ) (w : NonRootNode h (fun _ ↦ β)) :
    ∫ z, (z w - nodeCount a b w.1 x)
      ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) = 0 := by
  have hb : 0 < 2 / εHat := div_pos two_pos hε
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / εHat)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (nodeCount a b w.1 x)
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ y - nodeCount a b w.1 x)
      ((treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x).map
        (fun z ↦ z w)) :=
    (continuous_id.sub continuous_const).measurable.aestronglyMeasurable
  have h1 := (integral_map
    (μ := treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x)
    (measurable_pi_apply w).aemeasurable hm).symm
  change (∫ z : NonRootNode h (fun _ ↦ β) → ℝ, (z w - nodeCount a b w.1 x)
    ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x)) = _ at h1
  rw [h1, eval_map_constLaplace a b hε x w]
  change ∫ y : ℝ, (id y - nodeCount a b w.1 x)
    ∂TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / εHat) = 0
  rw [integral_sub (TauCeti.Probability.integrable_id_laplaceMeasure _) (integrable_const _)]
  change (∫ y : ℝ, y ∂TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / εHat)) -
    ∫ _ : ℝ, nodeCount a b w.1 x
      ∂TauCeti.Probability.laplaceMeasure (nodeCount a b w.1 x) (2 / εHat) = 0
  rw [TauCeti.Probability.integral_id_laplaceMeasure hb _, integral_const, probReal_univ,
    one_smul, sub_self]

private lemma integral_sq_centered_coord {N h β : ℕ} (a b : ℝ) {εHat : ℝ} (hε : 0 < εHat)
    (x : Fin N → ℝ) (w : NonRootNode h (fun _ ↦ β)) :
    ∫ z, (z w - nodeCount a b w.1 x) ^ 2
      ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) =
      8 / εHat ^ 2 := by
  have hb : 0 < 2 / εHat := div_pos two_pos hε
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ (y - nodeCount a b w.1 x) ^ 2)
      ((treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x).map
        (fun z ↦ z w)) :=
    ((continuous_id.sub continuous_const).pow 2).measurable.aestronglyMeasurable
  have h1 := (integral_map
    (μ := treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x)
    (measurable_pi_apply w).aemeasurable hm).symm
  change (∫ z : NonRootNode h (fun _ ↦ β) → ℝ, (z w - nodeCount a b w.1 x) ^ 2
    ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x)) = _ at h1
  rw [h1, eval_map_constLaplace a b hε x w, integral_sq_sub_laplaceMeasure hb _]; ring

private lemma integral_mul_centered_coord {N h β : ℕ} (a b : ℝ) {εHat : ℝ} (hε : 0 < εHat)
    (x : Fin N → ℝ) {w₁ w₂ : NonRootNode h (fun _ ↦ β)} (hne : w₁ ≠ w₂) :
    ∫ z, (z w₁ - nodeCount a b w₁.1 x) * (z w₂ - nodeCount a b w₂.1 x)
      ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) = 0 := by
  have _ : ∀ q : NonRootNode h (fun _ ↦ β), IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure (nodeCount a b q.1 x) (2 / εHat)) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (div_pos two_pos hε) _
  have hindep : (fun z : NonRootNode h (fun _ ↦ β) → ℝ ↦ z w₁)
      ⟂ᵢ[treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x]
      (fun z ↦ z w₂) := by
    rw [treeNonRootNoisyCounts_def]
    exact (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun hne
  have hindep_sub :
      (fun z : NonRootNode h (fun _ ↦ β) → ℝ ↦ z w₁ - nodeCount a b w₁.1 x)
        ⟂ᵢ[treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x]
        (fun z ↦ z w₂ - nodeCount a b w₂.1 x) :=
    hindep.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
  change ∫ z, ((fun q : NonRootNode h (fun _ ↦ β) → ℝ ↦ q w₁ - nodeCount a b w₁.1 x) z *
      (fun q : NonRootNode h (fun _ ↦ β) → ℝ ↦ q w₂ - nodeCount a b w₂.1 x) z)
    ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) = 0
  rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hindep_sub
    ((measurable_pi_apply w₁).sub measurable_const).aestronglyMeasurable
    ((measurable_pi_apply w₂).sub measurable_const).aestronglyMeasurable]
  change (∫ z, (z w₁ - nodeCount a b w₁.1 x)
      ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x)) *
    (∫ z, (z w₂ - nodeCount a b w₂.1 x)
      ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x)) = 0
  rw [integral_centered_coord a b hε x w₁, zero_mul]

private lemma integrable_mul_centered_coord {N h β : ℕ} (a b : ℝ) {εHat : ℝ} (hε : 0 < εHat)
    (x : Fin N → ℝ) (w₁ w₂ : NonRootNode h (fun _ ↦ β)) :
    Integrable (fun z ↦ (z w₁ - nodeCount a b w₁.1 x) * (z w₂ - nodeCount a b w₂.1 x))
      (treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) := by
  have hint_sq : ∀ u : NonRootNode h (fun _ ↦ β),
      Integrable (fun z : NonRootNode h (fun _ ↦ β) → ℝ ↦ (z u - nodeCount a b u.1 x) ^ 2)
        (treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) := fun u ↦ by
    have h2 : Integrable (fun y : ℝ ↦ (y - nodeCount a b u.1 x) ^ 2)
        (TauCeti.Probability.laplaceMeasure (nodeCount a b u.1 x) (2 / εHat)) := by
      simpa [sq_abs] using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure
        (b := 2 / εHat) (nodeCount a b u.1 x) 2
    rw [← eval_map_constLaplace a b hε x u] at h2
    exact (integrable_map_measure h2.aestronglyMeasurable
      (measurable_pi_apply u).aemeasurable).mp h2
  refine Integrable.mono' ((hint_sq w₁).add (hint_sq w₂))
    (((measurable_pi_apply w₁).sub measurable_const).mul
      ((measurable_pi_apply w₂).sub measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|z w₁ - nodeCount a b w₁.1 x| - |z w₂ - nodeCount a b w₂.1 x|),
    sq_abs (z w₁ - nodeCount a b w₁.1 x), sq_abs (z w₂ - nodeCount a b w₂.1 x)]

private lemma integrable_honakerBottomUp_sub {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    {εHat : ℝ} (hε : 0 < εHat) (x : Fin N → ℝ) (u : NonRootNode h (fun _ ↦ β)) :
    Integrable
      (fun z ↦ honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x)
      (treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) := by
  simp_rw [honakerBottomUp_sub_nodeCount hβ hab x _ u]
  exact integrable_finsetSum _ fun w _ ↦
    (integrable_centered_coord a b hε x w).const_mul (honakerCoeff u w)

private lemma honakerBottomUp_mul_sub_expand {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    (x : Fin N → ℝ) (u₁ u₂ : NonRootNode h (fun _ ↦ β)) :
    (fun z ↦
      (honakerBottomUp (N := N) (extendRootCount (N := N) z) u₁.1 - nodeCount a b u₁.1 x) *
        (honakerBottomUp (N := N) (extendRootCount (N := N) z) u₂.1 - nodeCount a b u₂.1 x)) =
    fun z ↦ ∑ w₁ : NonRootNode h (fun _ ↦ β), ∑ w₂ : NonRootNode h (fun _ ↦ β),
      (honakerCoeff u₁ w₁ * honakerCoeff u₂ w₂) *
        ((z w₁ - nodeCount a b w₁.1 x) * (z w₂ - nodeCount a b w₂.1 x)) := by
  funext z; rw [honakerBottomUp_sub_nodeCount hβ hab x z u₁,
    honakerBottomUp_sub_nodeCount hβ hab x z u₂, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w₂ _ ↦ by ring

private lemma integrable_mul_honakerBottomUp_sub {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    {εHat : ℝ} (hε : 0 < εHat) (x : Fin N → ℝ) (u₁ u₂ : NonRootNode h (fun _ ↦ β)) :
    Integrable
      (fun z ↦
        (honakerBottomUp (N := N) (extendRootCount (N := N) z) u₁.1 - nodeCount a b u₁.1 x) *
          (honakerBottomUp (N := N) (extendRootCount (N := N) z) u₂.1 - nodeCount a b u₂.1 x))
      (treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) := by
  rw [honakerBottomUp_mul_sub_expand hβ hab x u₁ u₂]
  exact integrable_finsetSum _ fun w₁ _ ↦ integrable_finsetSum _ fun w₂ _ ↦
    (integrable_mul_centered_coord a b hε x w₁ w₂).const_mul _

/-- Unbiasedness of `honakerBottomUp` at every non-root node (`honaker.tex:9`). -/
theorem integral_honakerBottomUp_sub_nodeCount {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    {εHat : ℝ} (hε : 0 < εHat) (x : Fin N → ℝ) (u : NonRootNode h (fun _ ↦ β)) :
    ∫ z, (honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x)
      ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) = 0 := by
  simp_rw [honakerBottomUp_sub_nodeCount hβ hab x _ u]
  rw [integral_finsetSum _ fun w _ ↦
    (integrable_centered_coord a b hε x w).const_mul (honakerCoeff u w)]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [integral_const_mul, integral_centered_coord a b hε x w, mul_zero]

/-- Zero covariance of `honakerBottomUp` errors across any two non-root nodes whose subtrees have
disjoint leaf sets (`disjoint_subtree_of_disjoint_nodeLeafSet`). -/
theorem integral_mul_honakerBottomUp_of_disjoint_nodeLeafSet {N h β : ℕ} (hβ : 0 < β)
    {a b : ℝ} (hab : a < b) {εHat : ℝ} (hε : 0 < εHat) (x : Fin N → ℝ)
    {u₁ u₂ : NonRootNode h (fun _ ↦ β)}
    (hdisj : Disjoint (nodeLeafSet u₁.1) (nodeLeafSet u₂.1)) :
    ∫ z, (honakerBottomUp (N := N) (extendRootCount (N := N) z) u₁.1 - nodeCount a b u₁.1 x) *
        (honakerBottomUp (N := N) (extendRootCount (N := N) z) u₂.1 - nodeCount a b u₂.1 x)
      ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) = 0 := by
  rw [honakerBottomUp_mul_sub_expand hβ hab x u₁ u₂,
    integral_finsetSum _ fun w₁ _ ↦ integrable_finsetSum _ fun w₂ _ ↦
      (integrable_mul_centered_coord a b hε x w₁ w₂).const_mul _]
  refine Finset.sum_eq_zero fun w₁ _ ↦ ?_
  rw [integral_finsetSum _ fun w₂ _ ↦
    (integrable_mul_centered_coord a b hε x w₁ w₂).const_mul _]
  refine Finset.sum_eq_zero fun w₂ _ ↦ ?_
  rw [integral_const_mul]
  by_cases hne : w₁ = w₂
  · subst hne
    have hsub := disjoint_subtree_of_disjoint_nodeLeafSet (fun _ ↦ hβ) hdisj
    by_cases hanc1 : isAncestorOrEq u₁.1 w₁.1
    · rw [honakerCoeff_eq_zero_of_not_isAncestorOrEq (Set.disjoint_left.mp hsub hanc1),
        mul_zero, zero_mul]
    · rw [honakerCoeff_eq_zero_of_not_isAncestorOrEq hanc1, zero_mul, zero_mul]
  · rw [integral_mul_centered_coord a b hε x hne, mul_zero]

/-- Variance of the Step 1 bottom-up estimator (`\label{prop:hon}`, `honaker.tex:12-25`): for
every non-root node $u$ at level $i \in \{1, \dots, h\}$ ($h = m - 1$),
$\mathrm{Var}(\tilde{M}_{\chi(u)}) = (\sum_{j=0}^{h - i} \beta^{-j})^{-1} \cdot 8 /
\widehat{\varepsilon}^2$. -/
theorem variance_honakerBottomUp {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    {εHat : ℝ} (hε : 0 < εHat) (x : Fin N → ℝ) (u : NonRootNode h (fun _ ↦ β)) :
    ∫ z, (honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x) ^ 2
      ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) =
      (honakerGeomSum β (h - u.1.1.1))⁻¹ * (8 / εHat ^ 2) := by
  classical
  have hdiagonal :
      ∫ z, (honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x) ^ 2
        ∂(treeNonRootNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) =
      (∑ w : NonRootNode h (fun _ ↦ β), (honakerCoeff u w) ^ 2) * (8 / εHat ^ 2) := by
    simp_rw [sq]; rw [honakerBottomUp_mul_sub_expand hβ hab x u u,
      integral_finsetSum _ fun w₁ _ ↦ integrable_finsetSum _ fun w₂ _ ↦
        (integrable_mul_centered_coord a b hε x w₁ w₂).const_mul _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    rw [integral_finsetSum _ fun w₂ _ ↦
      (integrable_mul_centered_coord a b hε x w₁ w₂).const_mul _, Finset.sum_eq_single w₁]
    · simp_rw [← sq]; rw [integral_const_mul, integral_sq_centered_coord a b hε x w₁]
    · intro w₂ _ hne; rw [integral_const_mul, integral_mul_centered_coord a b hε x hne.symm,
        mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ w₁))
  rw [hdiagonal]; congr 1
  suffices ∀ d : ℕ, ∀ q : NonRootNode h (fun _ ↦ β), h - q.1.1.1 = d →
      (∑ w : NonRootNode h (fun _ ↦ β), (honakerCoeff q w) ^ 2) = (honakerGeomSum β d)⁻¹ from
    this (h - u.1.1.1) u rfl
  intro d; induction d with
  | zero =>
    intro q _; have hqh : q.1.1.1 = h := by have := q.1.1.2; omega
    simp_rw [honakerCoeff_of_leaf hqh]
    rw [Finset.sum_eq_single q (fun _ _ hne ↦ by simp [hne.symm])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ q)))]; simp [honakerGeomSum_zero]
  | succ d ih =>
    intro q hqd; have hqi : q.1.1.1 < h := by omega
    let childNR (c : Fin β) : NonRootNode h (fun _ ↦ β) := ⟨childNode q.1 hqi c, by simp⟩
    have hchild_disj : ∀ c₁ c₂ : Fin β, c₁ ≠ c₂ →
        Disjoint {v : TreeNode h (fun _ ↦ β) | isAncestorOrEq (childNR c₁).1 v}
          {v : TreeNode h (fun _ ↦ β) | isAncestorOrEq (childNR c₂).1 v} := by
      intro c₁ c₂ hne; refine disjoint_subtree_of_disjoint_nodeLeafSet (fun _ ↦ hβ) ?_
      rw [Finset.disjoint_left]; intro k hk₁ hk₂
      simp only [nodeLeafSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      rw [nodeLevelEquiv_childNode_val q.1 hqi c₁] at hk₁
      rw [nodeLevelEquiv_childNode_val q.1 hqi c₂] at hk₂
      set idx := (nodeLevelEquiv (n := fun _ ↦ β) q.1.1 q.1.2).1
      set S1 := subtreeLeafCount (fun _ ↦ β) (q.1.1.1 + 1)
      change (idx * β + c₁.1) * S1 ≤ k.1 ∧ k.1 < (idx * β + c₁.1 + 1) * S1 at hk₁
      change (idx * β + c₂.1) * S1 ≤ k.1 ∧ k.1 < (idx * β + c₂.1 + 1) * S1 at hk₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := Nat.mul_le_mul_right S1 (show idx * β + c₁.1 + 1 ≤ idx * β + c₂.1 by omega); omega
      · have := Nat.mul_le_mul_right S1 (show idx * β + c₂.1 + 1 ≤ idx * β + c₁.1 by omega); omega
    have hq_not : ∀ c : Fin β, ¬ isAncestorOrEq (childNR c).1 q.1 := by
      intro c ⟨hle, _⟩; change q.1.1.1 + 1 ≤ q.1.1.1 at hle; omega
    have hterm_sq : ∀ w : NonRootNode h (fun _ ↦ β), (honakerCoeff q w) ^ 2 =
        (if q = w then ((honakerGeomSum β (d + 1))⁻¹) ^ 2 else 0) +
          (1 - (honakerGeomSum β (d + 1))⁻¹) ^ 2 *
            ∑ c : Fin β, (honakerCoeff (childNR c) w) ^ 2 := by
      intro w; rw [honakerCoeff_of_internal hqi, hqd]
      change ((if q = w then (honakerGeomSum β (d + 1))⁻¹ else 0) +
          (1 - (honakerGeomSum β (d + 1))⁻¹) * ∑ c : Fin β, honakerCoeff (childNR c) w) ^ 2 = _
      by_cases hqw : q = w
      · subst hqw
        rw [Finset.sum_eq_zero fun c _ ↦ honakerCoeff_eq_zero_of_not_isAncestorOrEq (hq_not c),
          Finset.sum_eq_zero fun c _ ↦ by
            rw [honakerCoeff_eq_zero_of_not_isAncestorOrEq (hq_not c)]; ring]; simp
      · simp only [hqw, ↓reduceIte, zero_add, mul_pow]; congr 1
        by_cases hex : ∃ c : Fin β, isAncestorOrEq (childNR c).1 w.1
        · rcases hex with ⟨c₀, hc₀⟩
          have h0 : ∀ c : Fin β, c ≠ c₀ → honakerCoeff (childNR c) w = 0 := fun c hne ↦
            honakerCoeff_eq_zero_of_not_isAncestorOrEq
              (Set.disjoint_left.mp (hchild_disj c₀ c hne.symm) hc₀)
          rw [Finset.sum_eq_single c₀ (fun c _ hne ↦ h0 c hne)
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ c₀))),
            Finset.sum_eq_single c₀ (fun c _ hne ↦ by rw [h0 c hne]; ring)
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ c₀)))]
        · push Not at hex
          rw [Finset.sum_eq_zero fun c _ ↦ honakerCoeff_eq_zero_of_not_isAncestorOrEq (hex c),
            Finset.sum_eq_zero fun c _ ↦ by
              rw [honakerCoeff_eq_zero_of_not_isAncestorOrEq (hex c)]; ring]; ring
    simp_rw [hterm_sq]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have hfirst : (∑ w : NonRootNode h (fun _ ↦ β),
        if q = w then ((honakerGeomSum β (d + 1))⁻¹) ^ 2 else 0) =
        ((honakerGeomSum β (d + 1))⁻¹) ^ 2 := by
      rw [Finset.sum_eq_single q (fun _ _ hne ↦ by simp [hne.symm])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ q)))]; simp
    have hch_sum :
        (∑ c : Fin β, ∑ w : NonRootNode h (fun _ ↦ β), (honakerCoeff (childNR c) w) ^ 2) =
          (β : ℝ) * (honakerGeomSum β d)⁻¹ := by
      simp_rw [fun c : Fin β ↦ ih (childNR c) (by change h - (q.1.1.1 + 1) = d; omega)]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hfirst, hch_sum, honakerGeomSum_succ]
    have hβr : (0 : ℝ) < β := Nat.cast_pos.mpr hβ
    have hSd : 0 < honakerGeomSum β d := honakerGeomSum_pos hβ d
    have hden : 1 + (β : ℝ)⁻¹ * honakerGeomSum β d ≠ 0 := by
      rw [← honakerGeomSum_succ]; exact (honakerGeomSum_pos hβ (d + 1)).ne'
    field_simp [hβr.ne', hSd.ne', hden]; ring

end Step1BottomUp

/-! ### Step 2: Left/Right Cumulative Estimators and Refined Tree CDF Mechanism -/

section Step2AndError

/-- Step 2 left cumulative estimator $\overrightarrow{M}_{\chi, v}$ (`\eqref{eq:mright}`,
`honaker.tex:31-34`). -/
noncomputable def honakerLeftCumEst {N h β : ℕ} (val : TreeNode h (fun _ ↦ β) → ℝ)
    (v : TreeLeaf h (fun _ ↦ β)) : ℝ :=
  ∑ u ∈ greedyCovering v, honakerBottomUp (N := N) val u

/-- Unfolding formula for `honakerLeftCumEst`. -/
lemma honakerLeftCumEst_def {N h β : ℕ} (val : TreeNode h (fun _ ↦ β) → ℝ)
    (v : TreeLeaf h (fun _ ↦ β)) :
    honakerLeftCumEst (N := N) val v =
      ∑ u ∈ greedyCovering v, honakerBottomUp (N := N) val u := rfl

/-- Step 2 right cumulative estimator $\overleftarrow{M}_{\chi, v}$ (`\eqref{eq:mleft}`,
`honaker.tex:44-47`). -/
noncomputable def honakerRightCumEst {N h β : ℕ} (val : TreeNode h (fun _ ↦ β) → ℝ)
    (v : TreeLeaf h (fun _ ↦ β)) : ℝ :=
  ∑ u ∈ rightGreedyCovering v, honakerBottomUp (N := N) val u

/-- Unfolding formula for `honakerRightCumEst`. -/
lemma honakerRightCumEst_def {N h β : ℕ} (val : TreeNode h (fun _ ↦ β) → ℝ)
    (v : TreeLeaf h (fun _ ↦ β)) :
    honakerRightCumEst (N := N) val v =
      ∑ u ∈ rightGreedyCovering v, honakerBottomUp (N := N) val u := rfl

/-- Step 2 averaged cumulative estimator $M^{\mathrm{ref}}_{\chi, v} =
(\overrightarrow{M}_{\chi, v} + N - \overleftarrow{M}_{\chi, v}) / 2$ (`\eqref{eq:honav}`,
`honaker.tex:49-53`). -/
noncomputable def honakerRefinedCumEst {N h β : ℕ} (val : TreeNode h (fun _ ↦ β) → ℝ)
    (v : TreeLeaf h (fun _ ↦ β)) : ℝ :=
  (honakerLeftCumEst (N := N) val v + (N : ℝ) - honakerRightCumEst (N := N) val v) / 2

/-- Unfolding formula for `honakerRefinedCumEst`. -/
lemma honakerRefinedCumEst_def {N h β : ℕ} (val : TreeNode h (fun _ ↦ β) → ℝ)
    (v : TreeLeaf h (fun _ ↦ β)) :
    honakerRefinedCumEst (N := N) val v =
      (honakerLeftCumEst (N := N) val v + (N : ℝ) - honakerRightCumEst (N := N) val v) / 2 := rfl

/-- Post-processing map transforming noisy node counts into $\frac{1}{N} M^{\mathrm{ref}}_{\chi}$
(`honaker.tex:54-57`). -/
noncomputable def refinedTreeCDFPostProcess {N h β K : ℕ} (hProd : ∏ _ : Fin h, β = K)
    (val : TreeNode h (fun _ ↦ β) → ℝ) : Fin K → ℝ :=
  fun j ↦ honakerRefinedCumEst (N := N) val ((leafEquiv.trans (finCongr hProd)).symm j) / (N : ℝ)

/-- Unfolding formula for `refinedTreeCDFPostProcess`. -/
lemma refinedTreeCDFPostProcess_def {N h β K : ℕ} (hProd : ∏ _ : Fin h, β = K)
    (val : TreeNode h (fun _ ↦ β) → ℝ) :
    refinedTreeCDFPostProcess (N := N) hProd val = fun j ↦
      honakerRefinedCumEst (N := N) val
        ((leafEquiv.trans (finCongr hProd)).symm j) / (N : ℝ) := rfl

/-- Coordinate evaluation of `refinedTreeCDFPostProcess`. -/
@[simp] lemma refinedTreeCDFPostProcess_apply {N h β K : ℕ} (hProd : ∏ _ : Fin h, β = K)
    (val : TreeNode h (fun _ ↦ β) → ℝ) (j : Fin K) :
    refinedTreeCDFPostProcess (N := N) hProd val j =
      honakerRefinedCumEst (N := N) val ((leafEquiv.trans (finCongr hProd)).symm j) / (N : ℝ) :=
  rfl

/-- Measurability of `refinedTreeCDFPostProcess`. -/
lemma measurable_refinedTreeCDFPostProcess {N h β K : ℕ} (hProd : ∏ _ : Fin h, β = K) :
    Measurable (refinedTreeCDFPostProcess (N := N) hProd) := by
  refine Measurable.of_eval fun j ↦ ?_
  let v : TreeLeaf h (fun _ ↦ β) := (leafEquiv.trans (finCongr hProd)).symm j
  simp only [refinedTreeCDFPostProcess_apply, honakerRefinedCumEst_def, honakerLeftCumEst_def,
    honakerRightCumEst_def]
  have hL : Measurable (fun val : TreeNode h (fun _ ↦ β) → ℝ ↦
      ∑ u ∈ greedyCovering v, honakerBottomUp (N := N) val u) :=
    Finset.measurable_fun_sum _ fun u _ ↦ measurable_honakerBottomUp (N := N) u
  have hR : Measurable (fun val : TreeNode h (fun _ ↦ β) → ℝ ↦
      ∑ u ∈ rightGreedyCovering v, honakerBottomUp (N := N) val u) :=
    Finset.measurable_fun_sum _ fun u _ ↦ measurable_honakerBottomUp (N := N) u
  exact (((hL.add measurable_const).sub hR).div_const 2).div_const (N : ℝ)

/-- Refined tree-based approximate CDF mechanism
$\mathbf{F}^{\mathrm{tree, ref}}_{\beta, \widehat{\varepsilon}}(\mathcal{D})$
(`honaker.tex:54-57`, `l2-opt.tex:254-262`). -/
noncomputable def refinedTreeCDFMechanism {N K : ℕ} (a b : ℝ) (h β : ℕ)
    (hProd : ∏ _ : Fin h, β = K) (εHat : ℝ) (x : Fin N → ℝ) : Measure (Fin K → ℝ) :=
  (treeNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x).map
    (refinedTreeCDFPostProcess (N := N) hProd)

/-- Unfolding formula for `refinedTreeCDFMechanism`. -/
lemma refinedTreeCDFMechanism_def {N K : ℕ} (a b : ℝ) (h β : ℕ)
    (hProd : ∏ _ : Fin h, β = K) (εHat : ℝ) (x : Fin N → ℝ) :
    refinedTreeCDFMechanism a b h β hProd εHat x =
      (treeNoisyCounts (N := N) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x).map
        (refinedTreeCDFPostProcess (N := N) hProd) := rfl

/-- `refinedTreeCDFMechanism` is a probability measure whenever $\widehat{\varepsilon} > 0$. -/
theorem isProbabilityMeasure_refinedTreeCDFMechanism {N K : ℕ} (a b : ℝ) (h β : ℕ)
    (hProd : ∏ _ : Fin h, β = K) {εHat : ℝ} (hε : 0 < εHat) (x : Fin N → ℝ) :
    IsProbabilityMeasure (refinedTreeCDFMechanism a b h β hProd εHat x) := by
  have _ : IsProbabilityMeasure
      (treeNoisyCounts (N := N) (h := h) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) :=
    isProbabilityMeasure_treeNoisyCounts a b (fun _ ↦ hε) x
  have hm := (measurable_refinedTreeCDFPostProcess (N := N) hProd).aemeasurable
    (μ := treeNoisyCounts (N := N) (h := h) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x)
  rw [refinedTreeCDFMechanism_def, Measure.isProbabilityMeasure_map_iff hm]; infer_instance

/-- Pure $(\varepsilon, 0)$-differential privacy of `refinedTreeCDFMechanism` whenever
$\widehat{\varepsilon} > 0$ and $(h : \mathbb{R}) \cdot \widehat{\varepsilon} = \varepsilon$. -/
theorem refinedTreeCDFMechanism_isDifferentiallyPrivate {N K : ℕ} (a b : ℝ) (h β : ℕ)
    (hProd : ∏ _ : Fin h, β = K) {εHat εTotal : ℝ} (hε : 0 < εHat)
    (hε_sum : (h : ℝ) * εHat = εTotal) :
    IsDifferentiallyPrivate (refinedTreeCDFMechanism (N := N) a b h β hProd εHat) εTotal 0 := by
  have hsum : (∑ _ : Fin h, εHat) = εTotal := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hε_sum]
  have hdp := treeNonRootNoisyCounts_isDifferentiallyPrivate
    (N := N) (n := fun _ ↦ β) a b (fun _ ↦ hε) hsum
  convert hdp.map ((measurable_refinedTreeCDFPostProcess (N := N) hProd).comp
    (measurable_extendRootCount (N := N))) using 1
  funext x; rw [refinedTreeCDFMechanism_def, treeNoisyCounts_def,
    Measure.map_map (measurable_refinedTreeCDFPostProcess hProd) measurable_extendRootCount]

/-- Non-root nodes in the right greedy covering $\overline{\mathcal{C}}(v)$ of a leaf $v$. -/
def nonRootRightCovering {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n) :
    Finset (NonRootNode h n) := by
  classical exact Finset.univ.filter fun u : NonRootNode h n ↦ u.1 ∈ rightGreedyCovering v

/-- Membership characterization for `nonRootRightCovering`. -/
lemma mem_nonRootRightCovering_iff {h : ℕ} {n : Fin h → ℕ} (v : TreeLeaf h n)
    (u : NonRootNode h n) :
    u ∈ nonRootRightCovering v ↔ u.1 ∈ rightGreedyCovering v := by
  classical simp [nonRootRightCovering]

private noncomputable def honakerLeafErr {N h β : ℕ} (a b : ℝ) (x : Fin N → ℝ)
    (v : TreeLeaf h (fun _ ↦ β)) (z : NonRootNode h (fun _ ↦ β) → ℝ) : ℝ :=
  ((∑ u ∈ nonRootCovering v,
      (honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x)) -
    (∑ u ∈ nonRootRightCovering v,
      (honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x))) / 2

private lemma honakerRefinedCumEst_sub_cumCount {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    {x : Fin N → ℝ} (hx : InInterval a b x) (z : NonRootNode h (fun _ ↦ β) → ℝ)
    (v : TreeLeaf h (fun _ ↦ β)) :
    honakerRefinedCumEst (N := N) (extendRootCount (N := N) z) v -
      cumCount a b (∏ _ : Fin h, β) x (leafEquiv v) = honakerLeafErr a b x v z := by
  classical
  have hleft_diff : honakerLeftCumEst (N := N) (extendRootCount (N := N) z) v -
      cumCount a b (∏ _ : Fin h, β) x (leafEquiv v) = ∑ u ∈ nonRootCovering v,
        (honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x) := by
    rw [honakerLeftCumEst_def, ← sum_greedyCovering_nodeCount (fun _ ↦ hβ) hab v x,
      ← Finset.sum_sub_distrib, ← Finset.sum_image (f := fun u : TreeNode h (fun _ ↦ β) ↦
        honakerBottomUp (N := N) (extendRootCount (N := N) z) u - nodeCount a b u x)
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq)]
    symm; refine Finset.sum_subset (fun u hu ↦ ?_) (fun u hu_cov hnot_img ↦ ?_)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu; exact (mem_nonRootCovering_iff v w).mp hw
    · have hu0 : u.1.1 = 0 := by
        by_contra hu_ne
        exact hnot_img (Finset.mem_image.mpr
          ⟨(⟨u, hu_ne⟩ : NonRootNode h (fun _ ↦ β)),
            (mem_nonRootCovering_iff v ⟨u, hu_ne⟩).mpr hu_cov, rfl⟩)
      rw [honakerBottomUp_of_level_zero _ hu0, eq_rootNode_of_level_zero hu0,
        nodeCount_rootNode_eq hx, sub_self]
  have hright_diff : honakerRightCumEst (N := N) (extendRootCount (N := N) z) v -
      ((N : ℝ) - cumCount a b (∏ _ : Fin h, β) x (leafEquiv v)) = ∑ u ∈ nonRootRightCovering v,
        (honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x) := by
    rw [honakerRightCumEst_def, ← sum_rightGreedyCovering_nodeCount (fun _ ↦ hβ) hab v hx,
      ← Finset.sum_sub_distrib, ← Finset.sum_image (f := fun u : TreeNode h (fun _ ↦ β) ↦
        honakerBottomUp (N := N) (extendRootCount (N := N) z) u - nodeCount a b u x)
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq)]
    symm; refine Finset.sum_subset (fun u hu ↦ ?_) (fun u hu_cov hnot_img ↦ ?_)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      exact (mem_nonRootRightCovering_iff v w).mp hw
    · have hu0 : u.1.1 = 0 := by
        by_contra hu_ne
        exact hnot_img (Finset.mem_image.mpr
          ⟨(⟨u, hu_ne⟩ : NonRootNode h (fun _ ↦ β)),
            (mem_nonRootRightCovering_iff v ⟨u, hu_ne⟩).mpr hu_cov, rfl⟩)
      rw [eq_rootNode_of_level_zero hu0] at hu_cov
      exact False.elim (rootNode_notMem_rightGreedyCovering v hu_cov)
  rw [honakerRefinedCumEst_def, honakerLeafErr]; linarith

private lemma refinedTreeCDFPostProcess_sub_approxCDF {N h β K : ℕ} (hβ : 0 < β)
    {a b : ℝ} (hab : a < b) (hProd : ∏ _ : Fin h, β = K) {x : Fin N → ℝ} (hx : InInterval a b x)
    (z : NonRootNode h (fun _ ↦ β) → ℝ) (v : TreeLeaf h (fun _ ↦ β)) :
    refinedTreeCDFPostProcess (N := N) hProd (extendRootCount (N := N) z)
        ((leafEquiv.trans (finCongr hProd)) v) -
      approxCDF a b K x ((leafEquiv.trans (finCongr hProd)) v) =
      honakerLeafErr a b x v z / (N : ℝ) := by
  rw [refinedTreeCDFPostProcess_apply, Equiv.symm_apply_apply, approxCDF_def, ← sub_div]; congr 1
  have hcum : cumCount a b K x ((leafEquiv.trans (finCongr hProd)) v) =
      cumCount a b (∏ _ : Fin h, β) x (leafEquiv v) := by subst hProd; rfl
  rw [hcum, honakerRefinedCumEst_sub_cumCount hβ hab hx z v]

/-- Coordinatewise unbiasedness of `refinedTreeCDFMechanism`: for $a < b$,
$\beta \ge 1$, $\widehat{\varepsilon} > 0$, and $x \in [a, b)^N$, each coordinate of
$\mathbf{F}^{\mathrm{tree, ref}}_{\beta, \widehat{\varepsilon}}(x)$ has mean
`approxCDF a b K x j`. -/
theorem integral_eval_refinedTreeCDFMechanism {N K h β : ℕ} {a b : ℝ} (hab : a < b)
    (hβ : 0 < β) (hProd : ∏ _ : Fin h, β = K) {εHat : ℝ} (hε : 0 < εHat)
    {x : Fin N → ℝ} (hx : InInterval a b x) (j : Fin K) :
    ∫ y, y j ∂(refinedTreeCDFMechanism a b h β hProd εHat x) = approxCDF a b K x j := by
  let μ := treeNonRootNoisyCounts (N := N) (h := h) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_treeNonRootNoisyCounts a b (fun _ ↦ hε) x
  let e : TreeLeaf h (fun _ ↦ β) ≃ Fin K := leafEquiv.trans (finCongr hProd)
  let v : TreeLeaf h (fun _ ↦ β) := e.symm j
  let f : (NonRootNode h (fun _ ↦ β) → ℝ) → (Fin K → ℝ) :=
    refinedTreeCDFPostProcess (N := N) hProd ∘ extendRootCount (N := N)
  have hf : Measurable f :=
    (measurable_refinedTreeCDFPostProcess hProd).comp measurable_extendRootCount
  rw [refinedTreeCDFMechanism_def, treeNoisyCounts_def,
    Measure.map_map (measurable_refinedTreeCDFPostProcess hProd) measurable_extendRootCount]
  change ∫ y, (fun w : Fin K → ℝ ↦ w j) y ∂(μ.map f) = _
  rw [integral_map hf.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  have hpoint : ∀ z : NonRootNode h (fun _ ↦ β) → ℝ,
      f z j = approxCDF a b K x j + honakerLeafErr a b x v z / (N : ℝ) := fun z ↦ by
    have hdiff := refinedTreeCDFPostProcess_sub_approxCDF hβ hab hProd hx z v
    change f z (e v) - approxCDF a b K x (e v) = _ at hdiff
    rw [e.apply_symm_apply j] at hdiff; linarith
  simp_rw [hpoint]
  have hint_L : Integrable (fun z ↦ ∑ u ∈ nonRootCovering v,
      (honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x)) μ :=
    integrable_finsetSum _ fun u _ ↦ integrable_honakerBottomUp_sub hβ hab hε x u
  have hint_R : Integrable (fun z ↦ ∑ u ∈ nonRootRightCovering v,
      (honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x)) μ :=
    integrable_finsetSum _ fun u _ ↦ integrable_honakerBottomUp_sub hβ hab hε x u
  have hint_err : Integrable (fun z ↦ honakerLeafErr a b x v z / (N : ℝ)) μ :=
    ((Integrable.sub hint_L hint_R).div_const 2).div_const (N : ℝ)
  rw [integral_add (integrable_const _) hint_err, integral_const, probReal_univ, one_smul,
    integral_div]
  dsimp only [honakerLeafErr]
  rw [integral_div, integral_sub hint_L hint_R,
    integral_finsetSum _ fun u _ ↦ integrable_honakerBottomUp_sub hβ hab hε x u,
    integral_finsetSum _ fun u _ ↦ integrable_honakerBottomUp_sub hβ hab hε x u,
    Finset.sum_eq_zero fun u _ ↦ integral_honakerBottomUp_sub_nodeCount hβ hab hε x u,
    Finset.sum_eq_zero fun u _ ↦ integral_honakerBottomUp_sub_nodeCount hβ hab hε x u,
    sub_self, zero_div, zero_div, add_zero]

private lemma honakerLeafErr_sq_expand {N h β : ℕ} (hβ : 0 < β) (a b : ℝ) (x : Fin N → ℝ)
    (v : TreeLeaf h (fun _ ↦ β)) :
    let S := nonRootCovering v ∪ nonRootRightCovering v
    let sgn (u : NonRootNode h (fun _ ↦ β)) : ℝ :=
      by classical exact if u ∈ nonRootCovering v then 1 else -1
    (fun z ↦ (honakerLeafErr a b x v z) ^ 2) =
      fun z ↦ (1 / 4 : ℝ) * ∑ u₁ ∈ S, ∑ u₂ ∈ S, (sgn u₁ * sgn u₂) *
        ((honakerBottomUp (N := N) (extendRootCount (N := N) z) u₁.1 - nodeCount a b u₁.1 x) *
          (honakerBottomUp (N := N) (extendRootCount (N := N) z) u₂.1 -
            nodeCount a b u₂.1 x)) := by
  classical dsimp only
  let err (u : NonRootNode h (fun _ ↦ β)) (z : NonRootNode h (fun _ ↦ β) → ℝ) : ℝ :=
    honakerBottomUp (N := N) (extendRootCount (N := N) z) u.1 - nodeCount a b u.1 x
  let S := nonRootCovering v ∪ nonRootRightCovering v
  let sgn (u : NonRootNode h (fun _ ↦ β)) : ℝ := if u ∈ nonRootCovering v then 1 else -1
  have hdisj_LR : Disjoint (nonRootCovering v) (nonRootRightCovering v) := by
    rw [Finset.disjoint_left]; intro u huL huR
    exact Finset.disjoint_left.mp (disjoint_greedyCovering_rightGreedyCovering (fun _ ↦ hβ) v)
      ((mem_nonRootCovering_iff v u).mp huL) ((mem_nonRootRightCovering_iff v u).mp huR)
  funext z
  have hdiff_eq :
      ((∑ u ∈ nonRootCovering v, err u z) - (∑ u ∈ nonRootRightCovering v, err u z)) =
        ∑ u ∈ S, sgn u * err u z := by
    rw [Finset.sum_union hdisj_LR,
      show ∑ u ∈ nonRootCovering v, sgn u * err u z = ∑ u ∈ nonRootCovering v, err u z from
        Finset.sum_congr rfl fun u hu ↦ by simp [sgn, hu],
      show ∑ u ∈ nonRootRightCovering v, sgn u * err u z =
          - ∑ u ∈ nonRootRightCovering v, err u z by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u hu ↦ by simp [sgn, Finset.disjoint_right.mp hdisj_LR hu],
      sub_eq_add_neg]
  change
    (((∑ u ∈ nonRootCovering v, err u z) - (∑ u ∈ nonRootRightCovering v, err u z)) / 2) ^ 2 =
      (1 / 4 : ℝ) * ∑ u₁ ∈ S, ∑ u₂ ∈ S, (sgn u₁ * sgn u₂) * (err u₁ z * err u₂ z)
  rw [hdiff_eq, div_pow, sq (∑ u ∈ S, sgn u * err u z), Finset.sum_mul,
    show (∑ u₁ ∈ S, sgn u₁ * err u₁ z * ∑ u₂ ∈ S, sgn u₂ * err u₂ z) =
        ∑ u₁ ∈ S, ∑ u₂ ∈ S, (sgn u₁ * sgn u₂) * (err u₁ z * err u₂ z) from
      Finset.sum_congr rfl fun u₁ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u₂ _ ↦ by ring]
  ring

private lemma integrable_sq_honakerLeafErr {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    {εHat : ℝ} (hε : 0 < εHat) (x : Fin N → ℝ) (v : TreeLeaf h (fun _ ↦ β)) :
    Integrable (fun z ↦ (honakerLeafErr a b x v z) ^ 2)
      (treeNonRootNoisyCounts (N := N) (h := h) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) := by
  rw [honakerLeafErr_sq_expand hβ a b x v]
  exact (integrable_finsetSum _ fun u₁ _ ↦ integrable_finsetSum _ fun u₂ _ ↦
    (integrable_mul_honakerBottomUp_sub hβ hab hε x u₁ u₂).const_mul _).const_mul _

private lemma integral_sq_honakerLeafErr {N h β : ℕ} (hβ : 0 < β) {a b : ℝ} (hab : a < b)
    {εHat : ℝ} (hε : 0 < εHat) (x : Fin N → ℝ) (v : TreeLeaf h (fun _ ↦ β)) :
    ∫ z, (honakerLeafErr a b x v z) ^ 2
      ∂(treeNonRootNoisyCounts (N := N) (h := h) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x) =
      (1 / 4 : ℝ) *
        ((∑ u ∈ nonRootCovering v, (honakerGeomSum β (h - u.1.1.1))⁻¹ * (8 / εHat ^ 2)) +
          (∑ u ∈ nonRootRightCovering v,
            (honakerGeomSum β (h - u.1.1.1))⁻¹ * (8 / εHat ^ 2))) := by
  classical
  let S := nonRootCovering v ∪ nonRootRightCovering v
  have hdisj_LR : Disjoint (nonRootCovering v) (nonRootRightCovering v) := by
    rw [Finset.disjoint_left]; intro u huL huR
    exact Finset.disjoint_left.mp (disjoint_greedyCovering_rightGreedyCovering (fun _ ↦ hβ) v)
      ((mem_nonRootCovering_iff v u).mp huL) ((mem_nonRootRightCovering_iff v u).mp huR)
  have hpair_disj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
      Disjoint (nodeLeafSet u₁.1) (nodeLeafSet u₂.1) := by
    intro u₁ hu₁ u₂ hu₂ hne
    have hne_val : u₁.1 ≠ u₂.1 := Subtype.coe_ne_coe.mpr hne
    rcases Finset.mem_union.mp hu₁ with h1L | h1R <;>
    rcases Finset.mem_union.mp hu₂ with h2L | h2R
    · exact (greedyCovering_disjoint_and_biUnion v).1
        u₁.1 ((mem_nonRootCovering_iff v u₁).mp h1L)
        u₂.1 ((mem_nonRootCovering_iff v u₂).mp h2L) hne_val
    · exact disjoint_nodeLeafSet_greedyCovering_rightGreedyCovering v
        ((mem_nonRootCovering_iff v u₁).mp h1L) ((mem_nonRootRightCovering_iff v u₂).mp h2R)
    · exact (disjoint_nodeLeafSet_greedyCovering_rightGreedyCovering v
        ((mem_nonRootCovering_iff v u₂).mp h2L) ((mem_nonRootRightCovering_iff v u₁).mp h1R)).symm
    · exact (rightGreedyCovering_disjoint_and_biUnion v).1
        u₁.1 ((mem_nonRootRightCovering_iff v u₁).mp h1R)
        u₂.1 ((mem_nonRootRightCovering_iff v u₂).mp h2R) hne_val
  rw [honakerLeafErr_sq_expand hβ a b x v, integral_const_mul,
    integral_finsetSum _ fun u₁ _ ↦ integrable_finsetSum _ fun u₂ _ ↦
      (integrable_mul_honakerBottomUp_sub hβ hab hε x u₁ u₂).const_mul _]
  congr 1; rw [← Finset.sum_union hdisj_LR]
  refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
  rw [integral_finsetSum _ fun u₂ _ ↦
    (integrable_mul_honakerBottomUp_sub hβ hab hε x u₁ u₂).const_mul _,
    Finset.sum_eq_single u₁]
  · have hsgn_sq : (if u₁ ∈ nonRootCovering v then (1 : ℝ) else -1) *
        (if u₁ ∈ nonRootCovering v then (1 : ℝ) else -1) = 1 := by split_ifs <;> ring
    simp_rw [hsgn_sq, one_mul, ← sq]; exact variance_honakerBottomUp hβ hab hε x u₁
  · intro u₂ hu₂ hne; rw [integral_const_mul,
      integral_mul_honakerBottomUp_of_disjoint_nodeLeafSet hβ hab hε x
        (hpair_disj u₁ hu₁ u₂ hu₂ hne.symm), mul_zero]
  · intro hnot; exact False.elim (hnot hu₁)

private lemma sum_leaf_filter_swap {h β : ℕ}
    (cov : TreeLeaf h (fun _ ↦ β) → Finset (TreeNode h (fun _ ↦ β)))
    (subCov : TreeLeaf h (fun _ ↦ β) → Finset (NonRootNode h (fun _ ↦ β)))
    (hmem : ∀ v u, u ∈ subCov v ↔ u.1 ∈ cov v) (w : NonRootNode h (fun _ ↦ β) → ℝ)
    [∀ (u : NonRootNode h (fun _ ↦ β)), DecidablePred fun v ↦ u.1 ∈ cov v] :
    (∑ v : TreeLeaf h (fun _ ↦ β), ∑ u ∈ subCov v, w u) =
      ∑ u : NonRootNode h (fun _ ↦ β),
        ((Finset.univ.filter fun v : TreeLeaf h (fun _ ↦ β) ↦ u.1 ∈ cov v).card : ℝ) * w u := by
  classical
  have hinner : ∀ v : TreeLeaf h (fun _ ↦ β), (∑ u ∈ subCov v, w u) =
      ∑ u : NonRootNode h (fun _ ↦ β), (if u.1 ∈ cov v then (1 : ℝ) else 0) * w u := fun v ↦ by
    rw [show subCov v = Finset.univ.filter fun u ↦ u.1 ∈ cov v by ext u; simp [hmem],
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_mul, Finset.filter_congr_decidable]; simp [Finset.sum_boole]

/-- Exact expected squared $\ell_2$-error of $\mathbf{F}^{\mathrm{tree, ref}}_{\beta,
\widehat{\varepsilon}}$ (`\label{lem:honaker}`, `l2-opt.tex:256-262` & `honaker.tex:59-61`): for a
tree of height $h = m - 1$ with constant branching factor $\beta \ge 1$
($\prod_{r=0}^{h-1} \beta = K$), level privacy budget $\widehat{\varepsilon} > 0$,
and dataset $x \in [a, b)^N$,
$$E_2\bigl(\mathbf{F}^{\mathrm{tree, ref}}_{\beta, \widehat{\varepsilon}}(\mathcal{D})\bigr) =
  \frac{2 K}{N^2} \cdot \frac{\beta - 1}{\widehat{\varepsilon}^2} \cdot
  \sum_{r=0}^{h-1} \Bigl(\sum_{j=0}^{h - 1 - r} \beta^{-j}\Bigr)^{-1}.$$ -/
theorem sqL2Error_refinedTreeCDFMechanism {N K h β : ℕ}
    {a b : ℝ} (hab : a < b) (hβ : 0 < β) (hProd : ∏ _ : Fin h, β = K)
    {εHat : ℝ} (hε : 0 < εHat) {x : Fin N → ℝ} (hx : InInterval a b x) :
    sqL2Error (refinedTreeCDFMechanism a b h β hProd εHat) (approxCDF a b K) x =
      2 * (K : ℝ) / (N : ℝ) ^ 2 * (((β : ℝ) - 1) / εHat ^ 2) *
        ∑ r : Fin h, (∑ j ∈ Finset.range (h - 1 - r.1 + 1), ((β : ℝ) ^ j)⁻¹)⁻¹ := by
  classical
  let μ := treeNonRootNoisyCounts (N := N) (h := h) (n := fun _ ↦ β) a b (fun _ ↦ εHat) x
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_treeNonRootNoisyCounts a b (fun _ ↦ hε) x
  let e : TreeLeaf h (fun _ ↦ β) ≃ Fin K := leafEquiv.trans (finCongr hProd)
  let f : (NonRootNode h (fun _ ↦ β) → ℝ) → (Fin K → ℝ) :=
    refinedTreeCDFPostProcess (N := N) hProd ∘ extendRootCount (N := N)
  have hf : Measurable f :=
    (measurable_refinedTreeCDFPostProcess hProd).comp measurable_extendRootCount
  have hmeas_sum : AEStronglyMeasurable
      (fun y : Fin K → ℝ ↦ ∑ j : Fin K, (y j - approxCDF a b K x j) ^ 2) (μ.map f) :=
    (Finset.measurable_fun_sum _ fun j _ ↦
      ((measurable_pi_apply j).sub measurable_const).pow_const 2).aestronglyMeasurable
  let nodeVar (u : NonRootNode h (fun _ ↦ β)) : ℝ :=
    (honakerGeomSum β (h - u.1.1.1))⁻¹ * (8 / εHat ^ 2)
  have hstep1 : sqL2Error (refinedTreeCDFMechanism a b h β hProd εHat) (approxCDF a b K) x =
      (1 / (4 * (N : ℝ) ^ 2)) * ∑ v : TreeLeaf h (fun _ ↦ β),
        ((∑ u ∈ nonRootCovering v, nodeVar u) + (∑ u ∈ nonRootRightCovering v, nodeVar u)) := by
    rw [sqL2Error_def, refinedTreeCDFMechanism_def, treeNoisyCounts_def,
      Measure.map_map (measurable_refinedTreeCDFPostProcess hProd) measurable_extendRootCount]
    change ∫ y, ∑ j : Fin K, (y j - approxCDF a b K x j) ^ 2 ∂(μ.map f) = _
    rw [integral_map hf.aemeasurable hmeas_sum,
      show (fun z ↦ ∑ j : Fin K, (f z j - approxCDF a b K x j) ^ 2) =
          fun z ↦ (1 / (N : ℝ) ^ 2) *
            ∑ v : TreeLeaf h (fun _ ↦ β), (honakerLeafErr a b x v z) ^ 2 by
        funext z; rw [← Equiv.sum_comp e]
        have hterm : ∀ v : TreeLeaf h (fun _ ↦ β), (f z (e v) - approxCDF a b K x (e v)) ^ 2 =
            (honakerLeafErr a b x v z) ^ 2 / (N : ℝ) ^ 2 := fun v ↦ by
          change (refinedTreeCDFPostProcess (N := N) hProd (extendRootCount (N := N) z) (e v) -
            approxCDF a b K x (e v)) ^ 2 = _
          rw [refinedTreeCDFPostProcess_sub_approxCDF hβ hab hProd hx z v, div_pow]
        simp_rw [hterm, ← Finset.sum_div]; ring,
      integral_const_mul,
      integral_finsetSum _ fun v _ ↦ integrable_sq_honakerLeafErr hβ hab hε x v]
    simp_rw [fun v ↦ integral_sq_honakerLeafErr hβ hab hε x v, ← Finset.mul_sum]; ring
  have hswapL :=
    sum_leaf_filter_swap greedyCovering nonRootCovering mem_nonRootCovering_iff nodeVar
  have hswapR := sum_leaf_filter_swap rightGreedyCovering nonRootRightCovering
    mem_nonRootRightCovering_iff nodeVar
  let multL (u : TreeNode h (fun _ ↦ β)) : ℝ :=
    ((Finset.univ.filter fun v : TreeLeaf h (fun _ ↦ β) ↦ u ∈ greedyCovering v).card : ℝ)
  let multR (u : TreeNode h (fun _ ↦ β)) : ℝ :=
    ((Finset.univ.filter fun v : TreeLeaf h (fun _ ↦ β) ↦ u ∈ rightGreedyCovering v).card : ℝ)
  have hlevel_sum : (∑ u : NonRootNode h (fun _ ↦ β), (multL u.1 + multR u.1) * nodeVar u) =
      8 * (K : ℝ) * (((β : ℝ) - 1) / εHat ^ 2) *
        ∑ r : Fin h, (honakerGeomSum β (h - 1 - r.1))⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := nonRootLevel) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let PrefixType := ∀ _ : Fin r.1, Fin β
    let snocNode (p : PrefixType × Fin β) : ∀ _ : Fin (r.1 + 1), Fin β :=
      Fin.snoc (α := fun _ : Fin (r.1 + 1) ↦ Fin β) p.1 p.2
    have hsum_level :
        (∑ u ∈ Finset.univ.filter (fun u : NonRootNode h (fun _ ↦ β) ↦ nonRootLevel u = r),
          (multL u.1 + multR u.1) * nodeVar u) =
          ∑ _p : PrefixType × Fin β,
            ((β - 1 : ℕ) : ℝ) * (subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) : ℝ) *
              ((honakerGeomSum β (h - 1 - r.1))⁻¹ * (8 / εHat ^ 2)) := by
      symm; refine Finset.sum_bij
        (fun (p : PrefixType × Fin β) _ ↦
          (⟨⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, snocNode p⟩, by simp⟩ : NonRootNode h (fun _ ↦ β)))
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext; simp [nonRootLevel_def]⟩)
        (fun p₁ _ p₂ _ hEq ↦ by
          have hf_eq : snocNode p₁ = snocNode p₂ :=
            eq_of_heq (Sigma.mk.inj_iff.mp (Subtype.ext_iff.mp hEq)).2
          refine Prod.ext (funext fun s ↦ ?_) ?_
          · simpa only [snocNode, Fin.snoc_castSucc] using congr_fun hf_eq s.castSucc
          · simpa only [snocNode, Fin.snoc_last] using congr_fun hf_eq (Fin.last r.1))
        (fun u hu ↦ by
          have hr_val : u.1.1.1 - 1 = r.1 :=
            congrArg Fin.val ((nonRootLevel_def u).symm.trans (Finset.mem_filter.mp hu).2)
          have hu_ne : u.1.1.1 ≠ 0 := u.2
          have hlvl_val : u.1.1.1 = r.1 + 1 := by omega
          rcases u with ⟨⟨lvl, f⟩, _⟩
          have hlvl_eq : lvl = ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ := Fin.ext hlvl_val
          subst hlvl_eq
          refine ⟨(fun s ↦ f s.castSucc, f (Fin.last r.1)), Finset.mem_univ _, ?_⟩
          ext; · rfl
          · simp only [snocNode, heq_eq_eq]; funext s
            exact Fin.lastCases (by simp) (fun _ ↦ by simp) s)
        (fun p _ ↦ by
          dsimp only [multL, multR, nodeVar]
          rw [card_leaf_mem_greedyCovering (n := fun _ : Fin h ↦ β) (fun _ ↦ hβ) r (snocNode p),
            card_leaf_mem_rightGreedyCovering (n := fun _ : Fin h ↦ β)
              (fun _ ↦ hβ) r (snocNode p)]
          have hc_lt : (snocNode p (Fin.last r.1)).1 < β := (snocNode p (Fin.last r.1)).2
          have hsum_nat :
              (β - 1 - (snocNode p (Fin.last r.1)).1) *
                  subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) +
                (snocNode p (Fin.last r.1)).1 *
                  subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) =
              (β - 1) * subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have hcast :
              (((β - 1 - (snocNode p (Fin.last r.1)).1) *
                  subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) : ℕ) : ℝ) +
                (((snocNode p (Fin.last r.1)).1 *
                  subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) : ℕ) : ℝ) =
              ((β - 1 : ℕ) : ℝ) * (subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) : ℝ) := by
            exact_mod_cast hsum_nat
          rw [hcast, show h - (r.1 + 1) = h - 1 - r.1 by omega])
    rw [hsum_level, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_pi]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, nsmul_eq_mul]
    have hnat_prod : β ^ r.1 * β * subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) = K := by
      have hlp :
          levelProd (fun _ : Fin h ↦ β) (r.1 + 1) (Nat.succ_le_of_lt r.2) = β ^ r.1 * β := by
        rw [levelProd_succ (fun _ : Fin h ↦ β) r.1 (Nat.succ_le_of_lt r.2), levelProd_def]; simp
      rw [← hlp, levelProd_mul_subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) _, hProd]
    have hprod_real : ((β ^ r.1 * β : ℕ) : ℝ) *
        (subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) : ℝ) = (K : ℝ) := by
      exact_mod_cast hnat_prod
    push_cast at hprod_real ⊢; rw [Nat.cast_sub hβ, Nat.cast_one]
    calc
      ((β : ℝ) ^ r.1 * (β : ℝ)) *
          (((β : ℝ) - 1) * (subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) : ℝ) *
            ((honakerGeomSum β (h - 1 - r.1))⁻¹ * (8 / εHat ^ 2)))
          = 8 * (((β : ℝ) ^ r.1 * (β : ℝ)) *
              (subtreeLeafCount (fun _ : Fin h ↦ β) (r.1 + 1) : ℝ)) *
              (((β : ℝ) - 1) / εHat ^ 2) * (honakerGeomSum β (h - 1 - r.1))⁻¹ := by ring
      _ = 8 * (K : ℝ) * (((β : ℝ) - 1) / εHat ^ 2) *
            (honakerGeomSum β (h - 1 - r.1))⁻¹ := by rw [hprod_real]
  rw [hstep1, Finset.sum_add_distrib, hswapL, hswapR, ← Finset.sum_add_distrib]
  simp_rw [← add_mul]
  change (1 / (4 * (N : ℝ) ^ 2)) *
      (∑ u : NonRootNode h (fun _ ↦ β), (multL u.1 + multR u.1) * nodeVar u) = _
  rw [hlevel_sum]; simp_rw [honakerGeomSum_def]; ring

/-- Paper-indexed (`1 ≤ i ≤ h`, where $h = m - 1$) and integer-power (`\beta^{-j}`) formulation of
`sqL2Error_refinedTreeCDFMechanism` (`\label{lem:honaker}`, `l2-opt.tex:256-262`). -/
theorem sqL2Error_refinedTreeCDFMechanism_eq_sum_Icc {N K h β : ℕ}
    {a b : ℝ} (hab : a < b) (hβ : 0 < β) (hProd : ∏ _ : Fin h, β = K)
    {εHat : ℝ} (hε : 0 < εHat) {x : Fin N → ℝ} (hx : InInterval a b x) :
    sqL2Error (refinedTreeCDFMechanism a b h β hProd εHat) (approxCDF a b K) x =
      2 * (K : ℝ) / (N : ℝ) ^ 2 * (((β : ℝ) - 1) / εHat ^ 2) *
        ∑ i ∈ Finset.Icc 1 h, (∑ j ∈ Finset.range (h - i + 1), (β : ℝ) ^ (-(j : ℤ)))⁻¹ := by
  rw [sqL2Error_refinedTreeCDFMechanism hab hβ hProd hε hx]; congr 1
  refine Finset.sum_bij (fun (r : Fin h) _ ↦ r.1 + 1)
    (fun r _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt r.2⟩)
    (fun _ _ _ _ hEq ↦ Fin.ext (Nat.succ.inj hEq))
    (fun i hi ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
      exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
    (fun r _ ↦ by rw [show h - 1 - r.1 = h - (r.1 + 1) by omega, ← honakerGeomSum_def,
      honakerGeomSum_eq_sum_neg_zpow])

/-- Variance reduction bound (`honaker.tex:60`): `refinedTreeCDFMechanism` achieves at most half
the expected squared $\ell_2$-error of `treeCDFMechanism`. -/
theorem sqL2Error_refinedTreeCDFMechanism_le_half {N K h β : ℕ}
    {a b : ℝ} (hab : a < b) (hβ : 0 < β) (hProd : ∏ _ : Fin h, β = K)
    {εHat : ℝ} (hε : 0 < εHat) {x : Fin N → ℝ} (hx : InInterval a b x) :
    sqL2Error (refinedTreeCDFMechanism a b h β hProd εHat) (approxCDF a b K) x ≤
      (1 / 2 : ℝ) *
        sqL2Error (treeCDFMechanism a b h (fun _ ↦ β) hProd (fun _ ↦ εHat))
          (approxCDF a b K) x := by
  rw [sqL2Error_refinedTreeCDFMechanism hab hβ hProd hε hx,
    sqL2Error_treeCDFMechanism hab (fun _ ↦ β) (fun _ ↦ hβ) hProd (fun _ ↦ hε) hx]
  simp_rw [← honakerGeomSum_def]
  have hsum_le : (∑ r : Fin h, (honakerGeomSum β (h - 1 - r.1))⁻¹) ≤ (h : ℝ) :=
    (Finset.sum_le_sum fun _ _ ↦ inv_le_one_of_one_le₀ (one_le_honakerGeomSum hβ _)).trans_eq
      (by simp)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    show (1 / 2 : ℝ) * (4 * (K : ℝ) / (N : ℝ) ^ 2 * ((h : ℝ) * (((β : ℝ) - 1) / εHat ^ 2))) =
      2 * (K : ℝ) / (N : ℝ) ^ 2 * (((β : ℝ) - 1) / εHat ^ 2) * (h : ℝ) by ring]
  have : 0 ≤ (β : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hβ)
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- Strict more-than-half variance reduction (`honaker.tex:60` & `l2-opt.tex:254-262`) whenever
$h \ge 2$, $\beta \ge 2$, and $N \ge 1$. -/
theorem sqL2Error_refinedTreeCDFMechanism_lt_half {N K h β : ℕ} (hh : 2 ≤ h) (hN : 0 < N)
    {a b : ℝ} (hab : a < b) (hβ : 2 ≤ β) (hProd : ∏ _ : Fin h, β = K)
    {εHat : ℝ} (hε : 0 < εHat) {x : Fin N → ℝ} (hx : InInterval a b x) :
    sqL2Error (refinedTreeCDFMechanism a b h β hProd εHat) (approxCDF a b K) x <
      (1 / 2 : ℝ) *
        sqL2Error (treeCDFMechanism a b h (fun _ ↦ β) hProd (fun _ ↦ εHat))
          (approxCDF a b K) x := by
  have hh_pos : 0 < h := lt_of_lt_of_le (by decide) hh
  have hβ_pos : 0 < β := lt_of_lt_of_le (by decide) hβ
  have hK_pos : 0 < K := hProd ▸ Finset.prod_pos fun _ _ ↦ hβ_pos
  rw [sqL2Error_refinedTreeCDFMechanism hab hβ_pos hProd hε hx,
    sqL2Error_treeCDFMechanism hab (fun _ ↦ β) (fun _ ↦ hβ_pos) hProd (fun _ ↦ hε) hx]
  simp_rw [← honakerGeomSum_def]
  have hsum_lt : (∑ r : Fin h, (honakerGeomSum β (h - 1 - r.1))⁻¹) < (h : ℝ) := by
    refine (Finset.sum_lt_sum (fun _ _ ↦ inv_le_one_of_one_le₀ (one_le_honakerGeomSum hβ_pos _))
      ⟨⟨0, hh_pos⟩, Finset.mem_univ _, ?_⟩).trans_eq (by simp)
    exact inv_lt_one_of_one_lt₀ (one_lt_honakerGeomSum hβ_pos (show 0 < h - 1 - 0 by omega))
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    show (1 / 2 : ℝ) * (4 * (K : ℝ) / (N : ℝ) ^ 2 * ((h : ℝ) * (((β : ℝ) - 1) / εHat ^ 2))) =
      2 * (K : ℝ) / (N : ℝ) ^ 2 * (((β : ℝ) - 1) / εHat ^ 2) * (h : ℝ) by ring]
  have : 0 < (β : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (lt_of_lt_of_le one_lt_two hβ))
  exact mul_lt_mul_of_pos_left hsum_lt (by positivity)

end Step2AndError

end Papers.arxiv_2409_18573
