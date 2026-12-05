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

public import Papers.arxiv_2409_18573.ConsistencyPostProcess
public import Papers.arxiv_2409_18573.IntegerBranching
public import Papers.arxiv_2409_18573.MultiViewRefinement
public import Papers.arxiv_2409_18573.TreeBudgetOpt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and End-to-End Mechanism Instantiation

This module formalizes compiling counterexample witnesses for every mathematical and indexing
discrepancy recorded in `README.md#formalization-notes` for Rameshwar, Tandon, and Sharma
(`arXiv:2409.18573`), together with a concrete end-to-end instantiation of the level-uniform tree
mechanism, the multi-view refined tree mechanism, and the trellis consistency post-processor under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_18573.errata_optimalBudgetsGivenBranching_zero_at_unit_branching`:
  counterexample to positivity of $\varepsilon_i^\star$ in `\label{thm:e2treeopt1}` Part 1
  (`l2-opt.tex:126-129`) when a branching coordinate satisfies $\overline{n}_i = 1$.
- `Papers.arxiv_2409_18573.errata_optimalBranchingGivenBudgets_zero_at_zero_budget`:
  counterexample to positivity and product-constraint satisfaction of $n_i^\star$ in
  `\label{thm:e2treeopt1}` Part 2 (`l2-opt.tex:130-133`, plus `l2-opt.tex:172`) when a budget
  coordinate satisfies $\overline{\varepsilon}_i = 0$.
- `Papers.arxiv_2409_18573.errata_no_branching_ge_three_for_four`:
  counterexample to feasibility of $n_i \ge 3$ with $\prod_{i=1}^{m-1} n_i = K$ in
  `\label{thm:e2treeopt2}` (`l2-opt.tex:203-210`) when $K < 3^{m-1}$.
- `Papers.arxiv_2409_18573.errata_logTreeTermHessian_not_strictly_posDef_at_log_three`:
  nontrivial null vector $v = (2, 1) \neq 0$ with $v^\top H(\log 3, 1) v = 0$ and
  $\det H(\log 3, 1) = 0$ at the boundary $r = \log 3$ (`app-convex.tex:16-21`).
- `Papers.arxiv_2409_18573.errata_intbranch_paper_index_range_gap`:
  uncovered index $i = 2$ in the $1$-indexed exponent split $m - \rho < i \le \overline{m}$ of
  `\label{thm:intbranch}` (`integer.tex:39`) when $\overline{m} = 2$, $m = 3$, $t = 3$.
- `Papers.arxiv_2409_18573.errata_isOptimalTreeHeight_one_unbounded`:
  degenerate optimal height $\overline{m}_{\mathrm{OPT}} = 2 > 1$ at $\overline{K} = 1$ ($b = 1$)
  in `\label{thm:helperint1}` and `\label{cor:int1}` (`integer.tex:90,106`) without $b \ge 2$ /
  $\overline{K} \ge 2$.
- `Papers.arxiv_2409_18573.errata_intnoncommon_intermediate_step_at_two`:
  failure of the intermediate inequality $(s + 1)^2(15s + 7) < 16s^3 + 48s^2$ at $s = 2$ ($t = 11$)
  in `intnoncommon.tex:28`, alongside validity of $3(s + 1)^2(15s + 7) < (4s + 3)^3$.
- `Papers.arxiv_2409_18573.errata_rightCumInterval_ne_Ico`:
  proof that $\overleftarrow{\mathcal{I}}(v) \neq [a, b)$ for every leaf $v$ (`honaker.tex:37`),
  whereas $\overrightarrow{\mathcal{I}}(v) = [a, b) \iff
  \overleftarrow{\mathcal{I}}(v) = \emptyset$.
- `Papers.arxiv_2409_18573.errata_trellis_unshifted_edge_weight_mismatch`:
  mismatch between the unshifted edge-weight sum $\sum_{i=0}^{K-1} |h_i - \widehat{h}_{i+1}|$
  (`consistency.tex:34`, with $h_0 = 0$) and $\Delta(\mathbf{h}, \widehat{\mathbf{h}})$ on
  $K = 2, N = 1$.
- `Papers.arxiv_2409_18573.example_joint_tree_refined_trellis_pipeline`:
  joint non-vacuity instantiation on $N = 10$, $K = 16$, $h = 2$, $\beta = 4$, $[a, b) = [0, 1)$,
  and $\varepsilon = 1$ simultaneously witnessing differential privacy, unbiasedness, exact squared
  $\ell_2$-errors, strict multi-view variance reduction, and consistent DP post-processing.

## Source correspondence

From `arXiv:2409.18573`:

- Section IV (`l2-opt.tex:26-262`, `app-convex.tex`, `honaker.tex`) & Section VI
  (`consistency.tex`): `example_joint_tree_refined_trellis_pipeline`.
- Boundary and indexing witnesses corresponding 1-to-1 with `README.md#formalization-notes`
  Items #1–#8: `errata_optimalBudgetsGivenBranching_zero_at_unit_branching`,
  `errata_optimalBranchingGivenBudgets_zero_at_zero_budget`,
  `errata_no_branching_ge_three_for_four`,
  `errata_logTreeTermHessian_not_strictly_posDef_at_log_three`,
  `errata_intbranch_paper_index_range_gap`, `errata_isOptimalTreeHeight_one_unbounded`,
  `errata_intnoncommon_intermediate_step_at_two`, `errata_rightCumInterval_ne_Ico`,
  `errata_trellis_unshifted_edge_weight_mismatch`.

## Formalization Notes

See `README.md#formalization-notes` Items #1–#8 for the detailed source citations and boundary
analyses witnessed by the theorems in `ErrataCounterexamples` below.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2409_18573

/-! ### Compiling Witnesses for `README.md#formalization-notes` Items -/

section ErrataCounterexamples

/-- Counterexample for `README.md#formalization-notes` Item 1, Part 1 (`\label{thm:e2treeopt1}`,
`l2-opt.tex:126-129`):
for $h = 2$ ($m = 3$), $K = 2$, $\varepsilon = 1 > 0$, and $\overline{\mathbf{n}} = (1, 2) \ge 0$
with $\prod_{r=0}^1 \overline{n}_r = 2$, the first coordinate of `optimalBudgetsGivenBranching`
equals $0$ rather than a positive real, showing that positivity requires $\overline{n}_r > 1$. -/
theorem errata_optimalBudgetsGivenBranching_zero_at_unit_branching :
    let n : Fin 2 → ℝ := ![1, 2]
    (∀ r : Fin 2, 0 ≤ n r) ∧
      ∏ r : Fin 2, n r = 2 ∧
      optimalBudgetsGivenBranching 1 n 0 = 0 ∧
      ¬ (0 < optimalBudgetsGivenBranching 1 n 0) := by
  dsimp only
  refine ⟨fun r ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases r <;> norm_num
  · rw [Fin.prod_univ_two]; norm_num
  · rw [optimalBudgetsGivenBranching_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
    rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)]
    norm_num
  · rw [optimalBudgetsGivenBranching_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
    rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)]
    norm_num

/-- Counterexample for `README.md#formalization-notes` Item 1, Part 2 (`\label{thm:e2treeopt1}`,
`l2-opt.tex:130-133`;
see also `l2-opt.tex:172`): for $h = 2$ ($m = 3$), $K = 4 > 0$, $\varepsilon = 1 > 0$, and
$\overline{\boldsymbol{\varepsilon}} = (0, 1) \ge 0$ with $\sum_{r=0}^1 \overline{\varepsilon}_r =
1$, the denominator product $\prod_{s=0}^1 \overline{\varepsilon}_s^2$ vanishes, so
`optimalBranchingGivenBudgets 4 ε` evaluates to $0$ on every coordinate (neither strictly positive
nor multiplying to $K = 4$), showing that positivity and feasibility require
$\overline{\varepsilon}_r > 0$. -/
theorem errata_optimalBranchingGivenBudgets_zero_at_zero_budget :
    let ε : Fin 2 → ℝ := ![0, 1]
    (∀ r : Fin 2, 0 ≤ ε r) ∧
      ∑ r : Fin 2, ε r = 1 ∧
      ∏ s : Fin 2, (ε s) ^ 2 = 0 ∧
      (∀ r : Fin 2, optimalBranchingGivenBudgets 4 ε r = 0) ∧
      ¬ (0 < optimalBranchingGivenBudgets 4 ε 0) ∧
      ∏ r : Fin 2, optimalBranchingGivenBudgets 4 ε r ≠ 4 := by
  dsimp only
  have hprod0 : ∏ s : Fin 2, ((![0, 1] : Fin 2 → ℝ) s) ^ 2 = 0 := by
    rw [Fin.prod_univ_two]
    norm_num
  have hzero : ∀ r : Fin 2, optimalBranchingGivenBudgets 4 (![0, 1] : Fin 2 → ℝ) r = 0 := by
    intro r
    rw [optimalBranchingGivenBudgets_apply, hprod0,
      Real.zero_rpow (by norm_num : ((1 : ℝ) / (2 : ℕ)) ≠ 0), div_zero]
  refine ⟨fun r ↦ ?_, ?_, hprod0, hzero, ?_, ?_⟩
  · fin_cases r <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · rw [hzero 0]; norm_num
  · rw [Fin.prod_univ_two, hzero 0, hzero 1]; norm_num

/-- Counterexample for `README.md#formalization-notes` Item 2 (`\label{thm:e2treeopt2}`,
`l2-opt.tex:203-210`): for
$h = 2$ ($m = 3$) and $K = 4 < 3^2$, the feasible set $\{n : \mathrm{Fin}\,2 \to \mathbb{R} \mid
(\forall r, 3 \le n_r) \wedge \prod_r n_r = 4\}$ is empty, and the uniform branching factor
$\beta = 4^{1/2} = 2$ violates $\beta \ge 3$. -/
theorem errata_no_branching_ge_three_for_four :
    (¬ ∃ n : Fin 2 → ℝ, (∀ r : Fin 2, 3 ≤ n r) ∧ ∏ r : Fin 2, n r = 4) ∧
      ((4 : ℝ) ^ ((1 : ℝ) / 2) < 3) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, hprod⟩
    have h0 : 3 ≤ n 0 := hn 0
    have h1 : 3 ≤ n 1 := hn 1
    rw [Fin.prod_univ_two] at hprod
    nlinarith
  · have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- Counterexample for `README.md#formalization-notes` Item 3 (`\label{sec:app-convex}`,
`app-convex.tex:16-21`): at
the domain boundary $r = \log 3$ and $\varepsilon = 1 > 0$, `logTreeTermHessian (Real.log 3) 1` has
strictly positive trace and zero determinant, and the nonzero vector $v = (2, 1)$ satisfies
$v^\top H(\log 3, 1) v = 0$, so $H$ is positive semidefinite rather than strictly positive
definite. -/
theorem errata_logTreeTermHessian_not_strictly_posDef_at_log_three :
    0 < Matrix.trace (logTreeTermHessian (Real.log 3) 1) ∧
      Matrix.det (logTreeTermHessian (Real.log 3) 1) = 0 ∧
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
        v 0 * (logTreeTermHessian (Real.log 3) 1 0 0 * v 0 +
            logTreeTermHessian (Real.log 3) 1 0 1 * v 1) +
          v 1 * (logTreeTermHessian (Real.log 3) 1 1 0 * v 0 +
            logTreeTermHessian (Real.log 3) 1 1 1 * v 1) = 0 := by
  refine ⟨logTreeTermHessian_trace_pos le_rfl zero_lt_one,
    logTreeTermHessian_det_log_three 1, ![2, 1], ?_, ?_⟩
  · intro h0
    have h20 : (![2, 1] : Fin 2 → ℝ) 0 = 0 := congrFun h0 0
    norm_num at h20
  · rw [logTreeTermHessian_quadForm_eq (Real.log 3) one_ne_zero ![2, 1],
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num

/-- Counterexample for `README.md#formalization-notes` Item 4 (`\label{thm:intbranch}`,
`integer.tex:39`): for
$m = 3$, $\overline{m} = m - 1 = 2$, and $t = 3$ ($\tau = \lfloor t / \overline{m} \rfloor = 1$,
$\rho = t \bmod \overline{m} = 1$), the literal $1$-indexed ranges $1 \le i \le \overline{m} - \rho$
and $m - \rho < i \le \overline{m}$ omit $i = 2 \in \{1, 2\}$, whereas the corrected upper range
$\overline{m} - \rho < i \le \overline{m}$ partitions $\{1, \dots, \overline{m}\}$. -/
theorem errata_intbranch_paper_index_range_gap :
    let m := 3
    let mBar := m - 1
    let t := 3
    let ρ := t % mBar
    (2 ∈ Finset.Icc 1 mBar) ∧
      ¬ ((1 ≤ 2 ∧ 2 ≤ mBar - ρ) ∨ (m - ρ < 2 ∧ 2 ≤ mBar)) ∧
      ∀ i ∈ Finset.Icc 1 mBar, (1 ≤ i ∧ i ≤ mBar - ρ) ∨ (mBar - ρ < i ∧ i ≤ mBar) := by
  decide

/-- Counterexample for `README.md#formalization-notes` Item 5 (`\label{thm:helperint1}` &
`\label{cor:int1}`,
`integer.tex:90,106`): at $\overline{K} = 1 = 1^1$ ($b = 1 \le 16$, $\tilde{m} = 1$), every height
$\overline{m} \ge 1$ achieves $h(\overline{m}) = 0$, so $\overline{m}_{\mathrm{OPT}} = 2$ satisfies
`IsOptimalTreeHeight 1 2` while violating $\overline{m}_{\mathrm{OPT}} \le 1$. -/
theorem errata_isOptimalTreeHeight_one_unbounded :
    (1 : ℕ) = 1 ^ 1 ∧ 1 ≤ (16 : ℕ) ∧ IsOptimalTreeHeight 1 2 ∧ ¬ (2 ≤ (1 : ℕ)) := by
  refine ⟨rfl, by decide, ⟨by decide, fun mBar hm ↦ ?_⟩, by decide⟩
  have h2 : minIntHeightObj 1 2 = 0 := by
    simpa using minIntHeightObj_eq_of_pow (KBar := 1) (b := 1) (mBar := 2) le_rfl (by decide) rfl
  have hm0 : minIntHeightObj 1 mBar = 0 := by
    simpa using minIntHeightObj_eq_of_pow (KBar := 1) (b := 1) (mBar := mBar) le_rfl hm
      (one_pow mBar).symm
  rw [h2, hm0]

/-- Counterexample for `README.md#formalization-notes` Item 6 (`\label{lem:intnoncommon}`,
`intnoncommon.tex:28`): at
$s = 2$ (corresponding to prime $t = 4s + 3 = 11$), the intermediate inequality
$(s + 1)^2(15s + 7) < 16s^3 + 48s^2$ fails ($333 > 320$), whereas the target inequality
$3(s + 1)^2(15s + 7) < (4s + 3)^3$ ($999 < 1331$) holds directly. -/
theorem errata_intnoncommon_intermediate_step_at_two :
    let s : ℕ := 2
    Nat.Prime (4 * s + 3) ∧
      ¬ ((s + 1) ^ 2 * (15 * s + 7) < 16 * s ^ 3 + 48 * s ^ 2) ∧
      3 * (s + 1) ^ 2 * (15 * s + 7) < (4 * s + 3) ^ 3 := by
  decide

/-- Counterexample for `README.md#formalization-notes` Item 7 (`honaker.tex:37`): for every $a < b$,
$h \ge 1$,
positive branching vector $n$, and leaf $v$, the right cumulative interval
$\overleftarrow{\mathcal{I}}(v)$ is never equal to $[a, b)$ (since $a \notin
\overleftarrow{\mathcal{I}}(v)$), whereas $\overrightarrow{\mathcal{I}}(v) = [a, b)$ holds if and
only if $\overleftarrow{\mathcal{I}}(v) = \emptyset$. -/
theorem errata_rightCumInterval_ne_Ico {h : ℕ} {n : Fin h → ℕ} (hn : ∀ r : Fin h, 0 < n r)
    {a b : ℝ} (hab : a < b) (v : TreeLeaf h n) :
    rightCumInterval a b v ≠ Set.Ico a b ∧
      (cumInterval a b v = Set.Ico a b ↔ rightCumInterval a b v = ∅) := by
  have hK_pos : 0 < ∏ s : Fin h, n s := Finset.prod_pos fun s _ ↦ hn s
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have ha_mem : a ∈ Set.Ico a b := ⟨le_rfl, hab⟩
    rw [← heq, rightCumInterval_def, Set.mem_sdiff] at ha_mem
    refine ha_mem.2 ?_
    rw [cumInterval_eq_Ico hn hab v]
    refine ⟨le_rfl, ?_⟩
    have hpos : 0 < (((leafEquiv v).1 + 1 : ℕ) : ℝ) * (b - a) /
        ((∏ s : Fin h, n s : ℕ) : ℝ) := by
      have hba : 0 < b - a := sub_pos.mpr hab
      have hKr : (0 : ℝ) < ((∏ s : Fin h, n s : ℕ) : ℝ) := Nat.cast_pos.mpr hK_pos
      positivity
    linarith
  · constructor
    · intro hcum
      rw [rightCumInterval_def, hcum, Set.sdiff_self]
    · intro hempty
      have hsub : cumInterval a b v ⊆ Set.Ico a b := by
        intro y hy
        rw [cumInterval_def, Set.mem_iUnion] at hy
        obtain ⟨r, hr⟩ := hy
        rw [Set.mem_iUnion] at hr
        obtain ⟨_, hr_mem⟩ := hr
        exact binInterval_subset_Ico hab.le _ r hr_mem
      have hsup : Set.Ico a b ⊆ cumInterval a b v := by
        intro y hy
        by_contra hnot
        have hmem : y ∈ rightCumInterval a b v := by
          rw [rightCumInterval_def]
          exact ⟨hy, hnot⟩
        rw [hempty] at hmem
        exact hmem
      exact Set.Subset.antisymm hsub hsup

/-- Counterexample for `README.md#formalization-notes` Item 8 (`consistency.tex:34`): for $K = 2$,
$N = 1$, noisy
counts $\widehat{h} = (0, 1)$, and consistent cumulative count vector $h = (1, 1)$, the unshifted
edge-weight sum $|0 - \widehat{h}_0| + |h_0 - \widehat{h}_1|$ equals $0$, whereas the true $\ell_1$
objective `additiveError (fun a b ↦ |a - b|) h hHat` equals $1$. -/
theorem errata_trellis_unshifted_edge_weight_mismatch :
    let h : Fin 2 → ℕ := ![1, 1]
    let hHat : Fin 2 → ℝ := ![0, 1]
    IsConsistentCumCount 1 2 h ∧
      (|(0 : ℝ) - hHat 0| + |(h 0 : ℝ) - hHat 1| = 0) ∧
      additiveError (fun u v : ℝ ↦ |u - v|) (fun j ↦ (h j : ℝ)) hHat = 1 := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp
  · intro j
    fin_cases j <;> simp
  · intro _
    rfl
  · norm_num
  · rw [additiveError_def, Fin.sum_univ_two]
    norm_num

end ErrataCounterexamples

/-! ### Concrete End-to-End Instantiation of Main Theorems -/

section ConcretePipelineWitness

/-- Concrete end-to-end witness on sample size $N = 10$, bin count $K = 16$, height $h = 2$,
constant branching factor $\beta = 4$ ($4^2 = 16$), interval $[0, 1)$, privacy budget
$\varepsilon = 1$, and dataset $x = (0, \dots, 0) \in [0, 1)^{10}$, jointly instantiating:
1. $(\varepsilon, 0)$-differential privacy of `treeCDFMechanism`,
2. coordinatewise unbiasedness of `treeCDFMechanism`,
3. exact squared $\ell_2$-error $E_2(\mathbf{F}^{\mathrm{tree}}) = \frac{384}{25}$,
4. $(\varepsilon, 0)$-differential privacy and strict variance reduction
   $E_2(\mathbf{F}^{\mathrm{tree, ref}}) < \frac{1}{2} E_2(\mathbf{F}^{\mathrm{tree}})$ of
   `refinedTreeCDFMechanism`, and
5. $(\varepsilon, 0)$-differential privacy of the squared-$\ell_2$ trellis-post-processed
   mechanism. -/
theorem example_joint_tree_refined_trellis_pipeline
    (hProd : ∏ _ : Fin 2, (4 : ℕ) = 16 := by decide) :
    let N : ℕ := 10
    let K : ℕ := 16
    let h : ℕ := 2
    let β : ℕ := 4
    let εVec : Fin h → ℝ := fun _ ↦ (1 : ℝ) / 2
    let x : Fin N → ℝ := fun _ ↦ 0
    InInterval 0 1 x ∧
      IsDifferentiallyPrivate (treeCDFMechanism (N := N) 0 1 h (fun _ ↦ β) hProd εVec)
        1 0 ∧
      (∀ j : Fin K,
        ∫ y, y j ∂(treeCDFMechanism (N := N) 0 1 h (fun _ ↦ β) hProd εVec x) =
          approxCDF 0 1 K x j) ∧
      sqL2Error (treeCDFMechanism (N := N) 0 1 h (fun _ ↦ β) hProd εVec)
          (approxCDF 0 1 K) x = 384 / 25 ∧
      IsDifferentiallyPrivate
        (refinedTreeCDFMechanism (N := N) 0 1 h β hProd ((1 : ℝ) / 2)) 1 0 ∧
      sqL2Error (refinedTreeCDFMechanism (N := N) 0 1 h β hProd ((1 : ℝ) / 2))
          (approxCDF 0 1 K) x <
        (1 / 2 : ℝ) *
          sqL2Error (treeCDFMechanism (N := N) 0 1 h (fun _ ↦ β) hProd εVec)
            (approxCDF 0 1 K) x ∧
      IsDifferentiallyPrivate
        (fun d : Fin N → ℝ ↦
          (refinedTreeCDFMechanism (N := N) 0 1 h β hProd ((1 : ℝ) / 2) d).map
            (trellisOptimalCDF N K (fun u v : ℝ ↦ (u - v) ^ 2))) 1 0 := by
  dsimp only
  have hx : InInterval 0 1 (fun _ : Fin 10 ↦ (0 : ℝ)) := fun _ ↦ ⟨le_rfl, zero_lt_one⟩
  have hεHat : (0 : ℝ) < (1 : ℝ) / 2 := by norm_num
  have hε_pos : ∀ _ : Fin 2, (0 : ℝ) < (1 : ℝ) / 2 := fun _ ↦ hεHat
  have hε_sum : (∑ _ : Fin 2, ((1 : ℝ) / 2)) = 1 := by rw [Finset.sum_const]; norm_num
  have hDP_tree :=
    treeCDFMechanism_isDifferentiallyPrivate (N := 10) 0 1 (fun _ : Fin 2 ↦ 4) hProd
      hε_pos hε_sum
  have hDP_ref :
      IsDifferentiallyPrivate
        (refinedTreeCDFMechanism (N := 10) 0 1 2 4 hProd ((1 : ℝ) / 2)) 1 0 :=
    refinedTreeCDFMechanism_isDifferentiallyPrivate (N := 10) 0 1 2 4 hProd hεHat
      (by norm_num)
  have hsq :
      sqL2Error (treeCDFMechanism (N := 10) 0 1 2 (fun _ ↦ 4) hProd (fun _ ↦ (1 : ℝ) / 2))
          (approxCDF 0 1 16) (fun _ ↦ 0) = 384 / 25 := by
    rw [sqL2Error_treeCDFMechanism (N := 10) (K := 16) (h := 2) (zero_lt_one : (0 : ℝ) < 1)
      (fun _ : Fin 2 ↦ 4) (fun _ ↦ show 0 < 4 by omega) hProd hε_pos hx, Fin.sum_univ_two]
    push_cast
    ring
  refine ⟨hx, hDP_tree,
    fun j ↦ integral_eval_treeCDFMechanism (N := 10) (K := 16) (h := 2)
      (zero_lt_one : (0 : ℝ) < 1) (fun _ ↦ 4) (fun _ ↦ by decide) hProd hε_pos hx j,
    hsq, hDP_ref, ?_,
    trellisOptimalCDF_isDifferentiallyPrivate_sqL2 hDP_ref⟩
  exact sqL2Error_refinedTreeCDFMechanism_lt_half (N := 10) (K := 16) (h := 2) (β := 4)
    (show 2 ≤ 2 by omega) (show 0 < 10 by omega) (zero_lt_one : (0 : ℝ) < 1)
    (show 2 ≤ 4 by omega) hProd hεHat hx

end ConcretePipelineWitness

end Papers.arxiv_2409_18573
