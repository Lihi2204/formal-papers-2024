module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Dunckley and Bryn Davies,
"Hierarchical band gaps in complex periodic systems", arXiv:2401.06689 (v1),
https://arxiv.org/abs/2401.06689. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06689.ProblemSetting

/-!
# Main Results: Parabolic Powers, Entry Dominance, and Hierarchical Band Gaps

This module formalizes Section 3 (`\label{sec:theory}`) of Lucas Dunckley and Bryn Davies,
*Hierarchical band gaps in complex periodic systems*, `arXiv:2401.06689v1`
(`hierarchical_ljd.tex`, lines 145–301), together with the
multiplicative closure, band-gap equivalence, interval-intersection, arrangement-invariance,
pointwise periodic stop-band, and non-necessity consequences established in Sections 1–3:

1. **Standard basis vectors and bilinear entry extraction (Section 3, equation (3.3))**:
- standard basis vectors $\mathbf{e}_1 = (1, 0)^\top$ (`stdBasisOne`) and $\mathbf{e}_2 = (0,
  1)^\top$ (`stdBasisTwo`) in $\mathbb{R}^2$, bilinear entry extraction $\mathbf{e}_i^\dagger M
  \mathbf{e}_j = M_{i-1, j-1}$ via `dotProduct` and `Matrix.mulVec`, left/right range-product
  splitting recurrences (`transferRangeProd_left_split_basis`,
  `transferRangeProd_right_split_basis`), and the trace expansion $\mathrm{tr}\,\Pi_1^n =
  -\mathbf{e}_2^\dagger \Pi_2^n \mathbf{e}_1 + \mathbf{e}_1^\dagger \Pi_2^n \mathbf{e}_2 + t_1
  \mathbf{e}_2^\dagger \Pi_2^n \mathbf{e}_2$ (`trace_transferRangeProd_eq_basis`).
2. **Parabolic boundary power formulas (Propositions 3.1 and 3.2)**:
- inductive closed-form power formula and constant trace $2$ for $T(2)^n$
  (`symplecticTransfer_two_pow`, `trace_symplecticTransfer_two_pow`, `prop_formula_two`), inductive
  closed-form alternating power formula and trace $\pm 2$ (specifically $2(-1)^n$) for $T(-2)^n$
  (`symplecticTransfer_neg_two_pow`, `trace_symplecticTransfer_neg_two_pow_eq`,
  `abs_trace_symplecticTransfer_neg_two_pow`, `prop_formula_neg_two`), and specialization of
  $\Pi_1^n$ on constant sequences (`transferRangeProd_const_one`).
3. **Entry dominance for symplectic transfer products (Lemma 3.1, boundary counterexamples, and
sharp repaired forms)**:
- full inductive proof of weak entrywise dominance $|P_{0,1}| + 1 \le |P_{1,1}|$,
  $|P_{1,0}| + 1 \le |P_{1,1}|$, and $n + 1 \le |P_{1,1}|$ under $|t_i| \ge 2$
  (`symplecticTransferProd_entry_le_of_two_le_abs`, `transferRangeProd_basis_le_of_two_le_abs`,
  `symplecticTransferProd_basis_le_of_two_le_abs`);
- parabolic boundary equality $|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2| = |\mathbf{e}_1^\dagger
  \Pi_1^n \mathbf{e}_2| + 1 = |\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_1| + 1 = n + 1$ at $t_i
  \equiv 2$ and $t_i \equiv -2$, refuting strict inequality under $\min_{1 \le i \le n} |t_i| \ge 2$
  (`symplecticTransferProd_const_two_entries`, `symplecticTransferProd_const_neg_two_entries`,
  `not_lemma_proof2_1_strict_at_two`, `not_lemma_proof2_1_strict_range_at_two`,
  `not_lemma_proof2_1_strict_range_at_neg_two`, `counterexample_lemma_proof2_1_strict`);
- full inductive proof of strict entrywise dominance under $|t_i| \ge 2$ with $|t_{i_0}| > 2$ for
  at least one index $i_0$, and in particular when $|t_i| > 2$ for all $i$
  (`symplecticTransferProd_entry_lt_of_exists_two_lt_abs`,
  `symplecticTransferProd_entry_lt_of_two_lt_abs`,
  `transferRangeProd_basis_lt_of_exists_two_lt_abs`, `transferRangeProd_basis_lt_of_two_lt_abs`,
  `symplecticTransferProd_basis_lt_of_exists_two_lt_abs`,
  `symplecticTransferProd_basis_lt_of_two_lt_abs`).
4. **Hyperbolic trace theorem and hierarchical band-gap consequences (Theorem 3.1)**:
- cyclic-rotation and entry-dominance proof of $|\mathrm{tr}(\prod T(t_i))| > 2$ and
  $|\mathrm{tr}(\prod T_-(t_i))| > 2$ under $|t_i| \ge 2$ everywhere with $|t_{i_0}| > 2$ at one
  site, and in particular when $|t_i| > 2$ for all $i$
  (`abs_trace_symplecticTransferProd_gt_two_of_exists`, `abs_trace_symplecticTransferProd_gt_two`,
  `abs_trace_symplecticTransferNegProd_gt_two_of_exists`,
  `abs_trace_symplecticTransferNegProd_gt_two`, `abs_trace_transferRangeProd_gt_two_of_exists`,
  `abs_trace_transferRangeProd_gt_two`);
- closure of nonempty finite products from $\mathcal{T}$ into $\mathcal{M}$
  (`isHyperbolic_prod_symplecticTransferSL_of_exists`, `isHyperbolic_prod_symplecticTransferSL`,
  `prod_ofFn_mem_hyperbolicSet_of_mem_transferSubset`,
  `list_prod_mem_hyperbolicSet_of_mem_transferSubset`);
- equivalence of `IsHierarchicalBandGap` and `IsHierarchicalBandGapOn` with constituent single-site
  stop-band conditions, signed companion transfer-matrix criteria, reindexing/repetition invariance,
  finite open-interval intersection (`isHierarchicalBandGap_iInter_Ioo`), pointwise single-site
  $|q_j| > 2$ periodic stop-band corollaries (`abs_trace_unitForwardProd_gt_two_of_exists`,
  `abs_trace_unitForwardProd_gt_two`, `not_exists_isBlochMode_of_exists_two_lt_abs`,
  `not_exists_isBlochMode_of_forall_two_lt_abs`, `eq_zero_of_bdd_of_exists_two_lt_abs`,
  `eq_zero_of_complex_bdd_of_exists_two_lt_abs`, `eq_zero_of_bdd_of_forall_two_lt_abs`,
  `eq_zero_of_complex_bdd_of_forall_two_lt_abs`), and $(1, 5)$ non-necessity witnesses
  (`exists_not_forall_two_lt_abs_and_abs_trace_gt_two`,
  `not_necessary_all_sites_gt_two_for_stop_band`).

## Main declarations

- `Papers.«arxiv-2401.06689».stdBasisOne`, `Papers.«arxiv-2401.06689».stdBasisTwo`,
  `Papers.«arxiv-2401.06689».mulVec_stdBasisOne_apply`,
  `Papers.«arxiv-2401.06689».mulVec_stdBasisTwo_apply`,
  `Papers.«arxiv-2401.06689».dotProduct_stdBasisOne_mulVec_stdBasisOne`,
  `Papers.«arxiv-2401.06689».dotProduct_stdBasisOne_mulVec_stdBasisTwo`,
  `Papers.«arxiv-2401.06689».dotProduct_stdBasisTwo_mulVec_stdBasisOne`,
  `Papers.«arxiv-2401.06689».dotProduct_stdBasisTwo_mulVec_stdBasisTwo`: standard basis vectors
  $\mathbf{e}_1, \mathbf{e}_2 \in \mathbb{R}^2$ and bilinear matrix entry extraction.
- `Papers.«arxiv-2401.06689».symplecticTransfer_two_pow`,
  `Papers.«arxiv-2401.06689».trace_symplecticTransfer_two_pow`,
  `Papers.«arxiv-2401.06689».prop_formula_two`,
  `Papers.«arxiv-2401.06689».symplecticTransfer_neg_two_pow`,
  `Papers.«arxiv-2401.06689».trace_symplecticTransfer_neg_two_pow_eq`,
  `Papers.«arxiv-2401.06689».prop_formula_neg_two`,
  `Papers.«arxiv-2401.06689».transferRangeProd_const_one`: closed-form parabolic powers $T(\pm 2)^n$
  and their traces.
- `Papers.«arxiv-2401.06689».symplecticTransferProd_entry_le_of_two_le_abs`,
  `Papers.«arxiv-2401.06689».symplecticTransferProd_const_two_entries`,
  `Papers.«arxiv-2401.06689».symplecticTransferProd_const_neg_two_entries`,
  `Papers.«arxiv-2401.06689».not_lemma_proof2_1_strict_at_two`,
  `Papers.«arxiv-2401.06689».not_lemma_proof2_1_strict_range_at_two`,
  `Papers.«arxiv-2401.06689».not_lemma_proof2_1_strict_range_at_neg_two`,
  `Papers.«arxiv-2401.06689».counterexample_lemma_proof2_1_strict`,
  `Papers.«arxiv-2401.06689».transferRangeProd_basis_le_of_two_le_abs`,
  `Papers.«arxiv-2401.06689».symplecticTransferProd_basis_le_of_two_le_abs`,
  `Papers.«arxiv-2401.06689».symplecticTransferProd_entry_lt_of_exists_two_lt_abs`,
  `Papers.«arxiv-2401.06689».symplecticTransferProd_entry_lt_of_two_lt_abs`,
  `Papers.«arxiv-2401.06689».transferRangeProd_basis_lt_of_exists_two_lt_abs`,
  `Papers.«arxiv-2401.06689».transferRangeProd_basis_lt_of_two_lt_abs`,
  `Papers.«arxiv-2401.06689».symplecticTransferProd_basis_lt_of_exists_two_lt_abs`,
  `Papers.«arxiv-2401.06689».symplecticTransferProd_basis_lt_of_two_lt_abs`: weak and strict
  entrywise dominance for symplectic transfer products, parabolic boundary equalities, and
  counterexamples.
- `Papers.«arxiv-2401.06689».abs_trace_symplecticTransferProd_gt_two_of_exists`,
  `Papers.«arxiv-2401.06689».abs_trace_symplecticTransferProd_gt_two`,
  `Papers.«arxiv-2401.06689».abs_trace_symplecticTransferNegProd_gt_two_of_exists`,
  `Papers.«arxiv-2401.06689».abs_trace_symplecticTransferNegProd_gt_two`,
  `Papers.«arxiv-2401.06689».abs_trace_transferRangeProd_gt_two_of_exists`,
  `Papers.«arxiv-2401.06689».abs_trace_transferRangeProd_gt_two`,
  `Papers.«arxiv-2401.06689».prod_ofFn_mem_hyperbolicSet_of_mem_transferSubset`,
  `Papers.«arxiv-2401.06689».list_prod_mem_hyperbolicSet_of_mem_transferSubset`: main hyperbolic
  product trace theorems and multiplicative mapping of nonempty products from $\mathcal{T}$ into
  $\mathcal{M}$.
- `Papers.«arxiv-2401.06689».isHierarchicalBandGap_iff_forall_single`,
  `Papers.«arxiv-2401.06689».isHierarchicalBandGap_of_forall_abs_gt_two`,
  `Papers.«arxiv-2401.06689».isHierarchicalBandGapOn_iff_forall_single`,
  `Papers.«arxiv-2401.06689».isHierarchicalBandGapOn_of_forall_abs_gt_two`,
  `Papers.«arxiv-2401.06689».isHierarchicalBandGapOn_of_forall_symplecticTransferNeg_gt_two`,
  `Papers.«arxiv-2401.06689».isHierarchicalBandGap_of_forall_symplecticTransferNeg_gt_two`,
  `Papers.«arxiv-2401.06689».isHierarchicalBandGapOn_reindex`,
  `Papers.«arxiv-2401.06689».isHierarchicalBandGap_iInter_Ioo`,
  `Papers.«arxiv-2401.06689».abs_trace_unitForwardProd_gt_two_of_exists`,
  `Papers.«arxiv-2401.06689».abs_trace_unitForwardProd_gt_two`,
  `Papers.«arxiv-2401.06689».not_exists_isBlochMode_of_forall_two_lt_abs`,
  `Papers.«arxiv-2401.06689».eq_zero_of_bdd_of_forall_two_lt_abs`,
  `Papers.«arxiv-2401.06689».exists_not_forall_two_lt_abs_and_abs_trace_gt_two`,
  `Papers.«arxiv-2401.06689».not_necessary_all_sites_gt_two_for_stop_band`: single-site equivalence,
  reindexing invariance, open-interval intersection, pointwise periodic stop-band corollaries, and
  non-necessity of constituent stop-band membership.

## Source correspondence

- Section 3 (`\label{sec:theory}`), equation (3.3) and splitting displays `\label{eq:split}`,
  `\label{eq:proof2_1_1}`, `\label{eq:proof2_1_2}`, `\label{eq:proof2_2_1}`,
  `\label{eq:proof2_2_2}`, and (3.20) (lines 160–162, 233–240, 259–266, 284–287): `stdBasisOne`,
  `stdBasisTwo`, `mulVec_stdBasisOne_apply`, `mulVec_stdBasisTwo_apply`,
  `dotProduct_stdBasisOne_mulVec_stdBasisOne`, `dotProduct_stdBasisOne_mulVec_stdBasisTwo`,
  `dotProduct_stdBasisTwo_mulVec_stdBasisOne`, `dotProduct_stdBasisTwo_mulVec_stdBasisTwo`,
  `transferRangeProd_left_split_basis`, `transferRangeProd_right_split_basis`,
  `trace_transferRangeProd_eq_basis`.
- Section 3, Proposition 3.1 (`\label{formula_2}`, lines 165–188): `symplecticTransfer_two_pow`,
  `trace_symplecticTransfer_two_pow`, `prop_formula_two`, `transferRangeProd_const_one`.
- Section 3, Proposition 3.2 (`\label{formula_-2}`, lines 191–212):
  `symplecticTransfer_neg_two_pow`, `trace_symplecticTransfer_neg_two_pow_eq`,
  `abs_trace_symplecticTransfer_neg_two_pow`, `prop_formula_neg_two`.
- Section 3, Lemma 3.1 (`\label{lem:proof2_1}`, lines 221–276):
  `symplecticTransferProd_entry_le_of_two_le_abs`, `symplecticTransferProd_const_two_entries`,
  `symplecticTransferProd_const_neg_two_entries`, `not_lemma_proof2_1_strict_at_two`,
  `not_lemma_proof2_1_strict_range_at_two`, `not_lemma_proof2_1_strict_range_at_neg_two`,
  `counterexample_lemma_proof2_1_strict`, `transferRangeProd_basis_le_of_two_le_abs`,
  `symplecticTransferProd_basis_le_of_two_le_abs`,
  `symplecticTransferProd_entry_lt_of_exists_two_lt_abs`,
  `symplecticTransferProd_entry_lt_of_two_lt_abs`,
  `transferRangeProd_basis_lt_of_exists_two_lt_abs`, `transferRangeProd_basis_lt_of_two_lt_abs`,
  `symplecticTransferProd_basis_lt_of_exists_two_lt_abs`,
  `symplecticTransferProd_basis_lt_of_two_lt_abs`.
- Section 3, Theorem 3.1 (`\label{thm:general_result}`, lines 278–295):
  `abs_trace_symplecticTransferProd_gt_two_of_exists`, `abs_trace_symplecticTransferProd_gt_two`,
  `abs_trace_symplecticTransferNegProd_gt_two_of_exists`,
  `abs_trace_symplecticTransferNegProd_gt_two`, `abs_trace_transferRangeProd_gt_two`,
  `abs_trace_transferRangeProd_gt_two_of_exists`.
- Section 1 (line 89), Section 2 (line 145), Section 3 (lines 297–300), and Section 4.1 (line 352):
  `isHyperbolic_prod_symplecticTransferSL_of_exists`, `isHyperbolic_prod_symplecticTransferSL`,
  `prod_ofFn_mem_hyperbolicSet_of_mem_transferSubset`,
  `list_prod_mem_hyperbolicSet_of_mem_transferSubset`, `isHierarchicalBandGap_iff_forall_single`,
  `isHierarchicalBandGap_of_forall_abs_gt_two`, `isHierarchicalBandGapOn_iff_forall_single`,
  `isHierarchicalBandGapOn_of_forall_abs_gt_two`,
  `isHierarchicalBandGapOn_of_forall_symplecticTransferNeg_gt_two`,
  `isHierarchicalBandGap_of_forall_symplecticTransferNeg_gt_two`, `isHierarchicalBandGapOn_reindex`,
  `IsHierarchicalBandGapOn.reindex`, `IsHierarchicalBandGap.reindex`,
  `isHierarchicalBandGap_iInter_Ioo`, `abs_trace_unitForwardProd_gt_two_of_exists`,
  `abs_trace_unitForwardProd_gt_two`, `not_exists_isBlochMode_of_exists_two_lt_abs`,
  `not_exists_isBlochMode_of_forall_two_lt_abs`, `eq_zero_of_bdd_of_exists_two_lt_abs`,
  `eq_zero_of_complex_bdd_of_exists_two_lt_abs`, `eq_zero_of_bdd_of_forall_two_lt_abs`,
  `eq_zero_of_complex_bdd_of_forall_two_lt_abs`,
  `exists_not_forall_two_lt_abs_and_abs_trace_gt_two`,
  `not_necessary_all_sites_gt_two_for_stop_band`.
-/

public section

namespace Papers.arxiv_2401_06689

/-! ### 1. Standard Basis Vectors $\mathbf{e}_1, \mathbf{e}_2$ and Bilinear Matrix Entries -/

/-- First standard basis vector $\mathbf{e}_1 = (1, 0)^\top$ in $\mathbb{R}^2$. -/
def stdBasisOne : Fin 2 → ℝ := ![1, 0]

lemma stdBasisOne_def : stdBasisOne = ![1, 0] := by
  rfl

@[simp, grind =] lemma stdBasisOne_apply_zero : stdBasisOne 0 = 1 := by
  rfl

@[simp, grind =] lemma stdBasisOne_apply_one : stdBasisOne 1 = 0 := by
  rfl

/-- Second standard basis vector $\mathbf{e}_2 = (0, 1)^\top$ in $\mathbb{R}^2$. -/
def stdBasisTwo : Fin 2 → ℝ := ![0, 1]

lemma stdBasisTwo_def : stdBasisTwo = ![0, 1] := by
  rfl

@[simp, grind =] lemma stdBasisTwo_apply_zero : stdBasisTwo 0 = 0 := by
  rfl

@[simp, grind =] lemma stdBasisTwo_apply_one : stdBasisTwo 1 = 1 := by
  rfl

/-- Action of a $2 \times 2$ real matrix on $\mathbf{e}_1$ extracts its first column:
$(M \mathbf{e}_1)_i = M_{i,0}$. -/
@[simp, grind =] theorem mulVec_stdBasisOne_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    M.mulVec stdBasisOne i = M i 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Action of a $2 \times 2$ real matrix on $\mathbf{e}_2$ extracts its second column:
$(M \mathbf{e}_2)_i = M_{i,1}$. -/
@[simp, grind =] theorem mulVec_stdBasisTwo_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    M.mulVec stdBasisTwo i = M i 1 := by
  simp [Matrix.mulVec, dotProduct]

/-- Bilinear extraction of the $(0, 0)$ matrix entry:
$\mathbf{e}_1^\dagger M \mathbf{e}_1 = M_{0,0}$. -/
@[grind =] theorem dotProduct_stdBasisOne_mulVec_stdBasisOne
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    dotProduct stdBasisOne (M.mulVec stdBasisOne) = M 0 0 := by
  simp

/-- Bilinear extraction of the $(0, 1)$ matrix entry:
$\mathbf{e}_1^\dagger M \mathbf{e}_2 = M_{0,1}$. -/
@[grind =] theorem dotProduct_stdBasisOne_mulVec_stdBasisTwo
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    dotProduct stdBasisOne (M.mulVec stdBasisTwo) = M 0 1 := by
  simp

/-- Bilinear extraction of the $(1, 0)$ matrix entry:
$\mathbf{e}_2^\dagger M \mathbf{e}_1 = M_{1,0}$. -/
@[grind =] theorem dotProduct_stdBasisTwo_mulVec_stdBasisOne
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    dotProduct stdBasisTwo (M.mulVec stdBasisOne) = M 1 0 := by
  simp

/-- Bilinear extraction of the $(1, 1)$ matrix entry:
$\mathbf{e}_2^\dagger M \mathbf{e}_2 = M_{1,1}$. -/
@[grind =] theorem dotProduct_stdBasisTwo_mulVec_stdBasisTwo
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    dotProduct stdBasisTwo (M.mulVec stdBasisTwo) = M 1 1 := by
  simp

/-- Left-factor bilinear recurrences for $\Pi_k^l = T(T_k) \Pi_{k+1}^l$ ($k \le l$):
$\mathbf{e}_1^\dagger \Pi_k^l \mathbf{e}_2 = -\mathbf{e}_2^\dagger \Pi_{k+1}^l \mathbf{e}_2$ and
$\mathbf{e}_2^\dagger \Pi_k^l \mathbf{e}_2 = \mathbf{e}_1^\dagger \Pi_{k+1}^l \mathbf{e}_2 +
T_k \mathbf{e}_2^\dagger \Pi_{k+1}^l \mathbf{e}_2$. -/
theorem transferRangeProd_left_split_basis (T : ℕ → ℝ) {k l : ℕ} (h : k ≤ l) :
    dotProduct stdBasisOne ((transferRangeProd T k l).mulVec stdBasisTwo) =
        -dotProduct stdBasisTwo ((transferRangeProd T (k + 1) l).mulVec stdBasisTwo) ∧
      dotProduct stdBasisTwo ((transferRangeProd T k l).mulVec stdBasisTwo) =
        dotProduct stdBasisOne ((transferRangeProd T (k + 1) l).mulVec stdBasisTwo) +
          T k * dotProduct stdBasisTwo ((transferRangeProd T (k + 1) l).mulVec stdBasisTwo) := by
  simp only [dotProduct_stdBasisOne_mulVec_stdBasisTwo, dotProduct_stdBasisTwo_mulVec_stdBasisTwo,
    transferRangeProd_cons_left T h, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.symplecticTransfer_apply_zero_zero, Matrix.symplecticTransfer_apply_zero_one,
    Matrix.symplecticTransfer_apply_one_zero, Matrix.symplecticTransfer_apply_one_one]
  exact ⟨by ring, by ring⟩

/-- Right-factor bilinear recurrences for $\Pi_k^{l+1} = \Pi_k^l T(T_{l+1})$ ($k \le l + 1$):
$\mathbf{e}_2^\dagger \Pi_k^{l+1} \mathbf{e}_1 = \mathbf{e}_2^\dagger \Pi_k^l \mathbf{e}_2$ and
$\mathbf{e}_2^\dagger \Pi_k^{l+1} \mathbf{e}_2 = -\mathbf{e}_2^\dagger \Pi_k^l \mathbf{e}_1 +
T_{l+1} \mathbf{e}_2^\dagger \Pi_k^l \mathbf{e}_2$. -/
theorem transferRangeProd_right_split_basis (T : ℕ → ℝ) {k l : ℕ} (h : k ≤ l + 1) :
    dotProduct stdBasisTwo ((transferRangeProd T k (l + 1)).mulVec stdBasisOne) =
        dotProduct stdBasisTwo ((transferRangeProd T k l).mulVec stdBasisTwo) ∧
      dotProduct stdBasisTwo ((transferRangeProd T k (l + 1)).mulVec stdBasisTwo) =
        -dotProduct stdBasisTwo ((transferRangeProd T k l).mulVec stdBasisOne) +
          T (l + 1) * dotProduct stdBasisTwo ((transferRangeProd T k l).mulVec stdBasisTwo) := by
  simp only [dotProduct_stdBasisTwo_mulVec_stdBasisOne, dotProduct_stdBasisTwo_mulVec_stdBasisTwo,
    transferRangeProd_snoc_right T h, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.symplecticTransfer_apply_zero_zero, Matrix.symplecticTransfer_apply_zero_one,
    Matrix.symplecticTransfer_apply_one_zero, Matrix.symplecticTransfer_apply_one_one]
  exact ⟨by ring, by ring⟩

/-- Bilinear trace decomposition for $\Pi_1^n = T(T_1) \Pi_2^n$ ($1 \le n$):
$\mathrm{tr}\,\Pi_1^n = -\mathbf{e}_2^\dagger \Pi_2^n \mathbf{e}_1 +
\mathbf{e}_1^\dagger \Pi_2^n \mathbf{e}_2 +
T_1 \mathbf{e}_2^\dagger \Pi_2^n \mathbf{e}_2$. -/
theorem trace_transferRangeProd_eq_basis (T : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (transferRangeProd T 1 n).trace =
      -dotProduct stdBasisTwo ((transferRangeProd T 2 n).mulVec stdBasisOne) +
        dotProduct stdBasisOne ((transferRangeProd T 2 n).mulVec stdBasisTwo) +
        T 1 * dotProduct stdBasisTwo ((transferRangeProd T 2 n).mulVec stdBasisTwo) := by
  rw [transferRangeProd_cons_left T hn]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.symplecticTransfer_apply_zero_zero, Matrix.symplecticTransfer_apply_zero_one,
    Matrix.symplecticTransfer_apply_one_zero, Matrix.symplecticTransfer_apply_one_one,
    dotProduct_stdBasisTwo_mulVec_stdBasisOne, dotProduct_stdBasisOne_mulVec_stdBasisTwo,
    dotProduct_stdBasisTwo_mulVec_stdBasisTwo]
  ring

/-! ### 2. Parabolic Power Formulas at $t = \pm 2$ -/

/-- Inclusive range product over $\{1, \dots, n\}$ for a constant parameter sequence $T \equiv c$
equals the $n$-th matrix power $T(c)^n$. -/
theorem transferRangeProd_const_one (c : ℝ) (n : ℕ) :
    transferRangeProd (Function.const ℕ c) 1 n = Matrix.symplecticTransfer c ^ n := by
  rw [transferRangeProd_one_eq_symplecticTransferProd]
  exact Matrix.symplecticTransferProd_const n c

/-- Closed-form parabolic power formula at $t = 2$: for every $n \in \mathbb{N}$,
$T(2)^n = T(2) + (n - 1)\begin{pmatrix} -1 & -1 \\ 1 & 1 \end{pmatrix}$. -/
theorem symplecticTransfer_two_pow (n : ℕ) :
    Matrix.symplecticTransfer (2 : ℝ) ^ n =
      Matrix.symplecticTransfer 2 + ((n : ℝ) - 1) • Matrix.of ![![-1, -1], ![1, 1]] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Every natural power $T(2)^n$ ($n \in \mathbb{N}$) has trace $2$. -/
theorem trace_symplecticTransfer_two_pow (n : ℕ) :
    (Matrix.symplecticTransfer (2 : ℝ) ^ n).trace = 2 := by
  rw [symplecticTransfer_two_pow]
  simp [Matrix.trace_fin_two]

/-- Parabolic power formula and trace identity at $t = 2$: for every $n \in \mathbb{N}$,
$T(2)^n = T(2) + (n - 1)\begin{pmatrix} -1 & -1 \\ 1 & 1 \end{pmatrix}$, and
$\mathrm{tr}(T(2)^n) = 2$. -/
theorem prop_formula_two (n : ℕ) :
    Matrix.symplecticTransfer (2 : ℝ) ^ n =
        Matrix.symplecticTransfer 2 + ((n : ℝ) - 1) • Matrix.of ![![-1, -1], ![1, 1]] ∧
      (Matrix.symplecticTransfer (2 : ℝ) ^ n).trace = 2 :=
  ⟨symplecticTransfer_two_pow n, trace_symplecticTransfer_two_pow n⟩

/-- Closed-form parabolic power formula at $t = -2$: for every $n \in \mathbb{N}$,
$T(-2)^n = (-1)^n \bigl((n - 1)\begin{pmatrix} -1 & 1 \\ -1 & 1 \end{pmatrix} - T(-2)\bigr)$. -/
theorem symplecticTransfer_neg_two_pow (n : ℕ) :
    Matrix.symplecticTransfer (-2 : ℝ) ^ n =
      (-1 : ℝ) ^ n • (((n : ℝ) - 1) • Matrix.of ![![-1, 1], ![-1, 1]] -
        Matrix.symplecticTransfer (-2)) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring

/-- Exact parity trace formula at $t = -2$: for every $n \in \mathbb{N}$,
$\mathrm{tr}(T(-2)^n) = 2 (-1)^n$. -/
theorem trace_symplecticTransfer_neg_two_pow_eq (n : ℕ) :
    (Matrix.symplecticTransfer (-2 : ℝ) ^ n).trace = 2 * (-1 : ℝ) ^ n := by
  rw [symplecticTransfer_neg_two_pow]
  simp [Matrix.trace_fin_two]
  ring

/-- Every natural power $T(-2)^n$ ($n \in \mathbb{N}$) has $|\mathrm{tr}(T(-2)^n)| = 2$. -/
theorem abs_trace_symplecticTransfer_neg_two_pow (n : ℕ) :
    |(Matrix.symplecticTransfer (-2 : ℝ) ^ n).trace| = 2 := by
  rw [trace_symplecticTransfer_neg_two_pow_eq, abs_mul]
  simp

/-- Parabolic power formula and trace identity at $t = -2$: for every $n \in \mathbb{N}$,
$T(-2)^n = (-1)^n \bigl((n - 1)\begin{pmatrix} -1 & 1 \\ -1 & 1 \end{pmatrix} - T(-2)\bigr)$, and
$\mathrm{tr}(T(-2)^n) \in \{2, -2\}$. -/
theorem prop_formula_neg_two (n : ℕ) :
    Matrix.symplecticTransfer (-2 : ℝ) ^ n =
        (-1 : ℝ) ^ n •
          (((n : ℝ) - 1) • Matrix.of ![![-1, 1], ![-1, 1]] - Matrix.symplecticTransfer (-2)) ∧
      ((Matrix.symplecticTransfer (-2 : ℝ) ^ n).trace = 2 ∨
        (Matrix.symplecticTransfer (-2 : ℝ) ^ n).trace = -2) := by
  refine ⟨symplecticTransfer_neg_two_pow n, ?_⟩
  rw [trace_symplecticTransfer_neg_two_pow_eq]
  induction n with
  | zero => left; norm_num
  | succ k ih =>
    rw [pow_succ, mul_neg_one, mul_neg]
    rcases ih with h | h
    · right; linarith
    · left; linarith

/-! ### 3. Entry Dominance: Inductive Proof, Boundary Counterexamples, and Sharp Forms -/

private lemma abs_add_ge_abs_mul_sub {a b c : ℝ} : |a| * |c| - |b| ≤ |b + a * c| := by
  have htri : |a * c| ≤ |b + a * c| + |b| := by
    calc |a * c| = |(b + a * c) + (-b)| := by ring_nf
      _ ≤ |b + a * c| + |-b| := abs_add_le _ _
      _ = |b + a * c| + |b| := by rw [abs_neg]
  rw [abs_mul] at htri
  linarith

private lemma symplecticTransferProd_cons_zero_one {n : ℕ} (t : Fin (n + 1) → ℝ) :
    Matrix.symplecticTransferProd t 0 1 =
      -Matrix.symplecticTransferProd (fun i : Fin n ↦ t i.succ) 1 1 := by
  rw [Matrix.symplecticTransferProd_cons]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma symplecticTransferProd_cons_one_one {n : ℕ} (t : Fin (n + 1) → ℝ) :
    Matrix.symplecticTransferProd t 1 1 =
      Matrix.symplecticTransferProd (fun i : Fin n ↦ t i.succ) 0 1 +
        t 0 * Matrix.symplecticTransferProd (fun i : Fin n ↦ t i.succ) 1 1 := by
  rw [Matrix.symplecticTransferProd_cons]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma symplecticTransferProd_snoc_one_zero {n : ℕ} (t : Fin (n + 1) → ℝ) :
    Matrix.symplecticTransferProd t 1 0 =
      Matrix.symplecticTransferProd (fun i : Fin n ↦ t i.castSucc) 1 1 := by
  rw [Matrix.symplecticTransferProd_snoc]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma symplecticTransferProd_snoc_one_one {n : ℕ} (t : Fin (n + 1) → ℝ) :
    Matrix.symplecticTransferProd t 1 1 =
      -Matrix.symplecticTransferProd (fun i : Fin n ↦ t i.castSucc) 1 0 +
        t (Fin.last n) * Matrix.symplecticTransferProd (fun i : Fin n ↦ t i.castSucc) 1 1 := by
  rw [Matrix.symplecticTransferProd_snoc]
  simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- **Weak entrywise dominance for symplectic transfer products**: if $0 < n$ and $|t_i| \ge 2$ for
all $i \in \mathrm{Fin}\,n$, then $P = \prod_{i=0}^{n-1} T(t_i)$ satisfies
$|P_{0,1}| + 1 \le |P_{1,1}|$, $|P_{1,0}| + 1 \le |P_{1,1}|$, and $n + 1 \le |P_{1,1}|$. -/
theorem symplecticTransferProd_entry_le_of_two_le_abs {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : ∀ i, 2 ≤ |t i|) :
    |Matrix.symplecticTransferProd t 0 1| + 1 ≤ |Matrix.symplecticTransferProd t 1 1| ∧
      |Matrix.symplecticTransferProd t 1 0| + 1 ≤ |Matrix.symplecticTransferProd t 1 1| ∧
      (n : ℝ) + 1 ≤ |Matrix.symplecticTransferProd t 1 1| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero =>
    have ht0 : 2 ≤ |t 0| := ht 0
    simp only [Matrix.symplecticTransferProd_one, Matrix.symplecticTransfer_apply_zero_one, abs_neg,
      abs_one, Matrix.symplecticTransfer_apply_one_one, Matrix.symplecticTransfer_apply_one_zero,
      Nat.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  | succ k ih =>
    set Q := Matrix.symplecticTransferProd (fun i : Fin (k + 1) ↦ t i.succ)
    set R := Matrix.symplecticTransferProd (fun i : Fin (k + 1) ↦ t i.castSucc)
    obtain ⟨hQ01, _, hQn⟩ := ih (Nat.succ_pos k) (fun i ↦ ht i.succ)
    obtain ⟨_, hR10, _⟩ := ih (Nat.succ_pos k) (fun i ↦ ht i.castSucc)
    have h1_head : |t 0| * |Q 1 1| - |Q 0 1| ≤ |Matrix.symplecticTransferProd t 1 1| := by
      rw [symplecticTransferProd_cons_one_one]; exact abs_add_ge_abs_mul_sub
    have h1_tail : |t (Fin.last (k + 1))| * |R 1 1| - |R 1 0| ≤
        |Matrix.symplecticTransferProd t 1 1| := by
      rw [symplecticTransferProd_snoc_one_one]
      simpa [abs_neg] using
        (abs_add_ge_abs_mul_sub (a := t (Fin.last (k + 1))) (b := -R 1 0) (c := R 1 1))
    refine ⟨?_, ?_, ?_⟩
    · rw [symplecticTransferProd_cons_zero_one, abs_neg]
      nlinarith [ht 0, abs_nonneg (Q 1 1)]
    · rw [symplecticTransferProd_snoc_one_zero]
      nlinarith [ht (Fin.last (k + 1)), abs_nonneg (R 1 1)]
    · push_cast at hQn ⊢
      nlinarith [ht 0, abs_nonneg (Q 1 1)]

/-- Parabolic boundary sharpness at $t_i \equiv 2$: all three weak dominance bounds achieve
equality $|P_{1,1}| = |P_{0,1}| + 1 = |P_{1,0}| + 1 = n + 1$. -/
theorem symplecticTransferProd_const_two_entries (n : ℕ) :
    |Matrix.symplecticTransferProd (fun _ : Fin n ↦ (2 : ℝ)) 1 1| = (n : ℝ) + 1 ∧
      |Matrix.symplecticTransferProd (fun _ : Fin n ↦ (2 : ℝ)) 0 1| + 1 = (n : ℝ) + 1 ∧
      |Matrix.symplecticTransferProd (fun _ : Fin n ↦ (2 : ℝ)) 1 0| + 1 = (n : ℝ) + 1 := by
  have hpow := symplecticTransfer_two_pow n
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h11 : (Matrix.symplecticTransfer (2 : ℝ) ^ n) 1 1 = (n : ℝ) + 1 := by rw [hpow]; simp; ring
  have h01 : (Matrix.symplecticTransfer (2 : ℝ) ^ n) 0 1 = -(n : ℝ) := by rw [hpow]; simp; ring
  have h10 : (Matrix.symplecticTransfer (2 : ℝ) ^ n) 1 0 = (n : ℝ) := by rw [hpow]; simp
  simp [h11, h01, h10, abs_of_nonneg hn0, abs_of_nonneg hn1]

/-- Parabolic boundary sharpness at $t_i \equiv -2$: all three weak dominance bounds achieve
equality $|P_{1,1}| = |P_{0,1}| + 1 = |P_{1,0}| + 1 = n + 1$. -/
theorem symplecticTransferProd_const_neg_two_entries (n : ℕ) :
    |Matrix.symplecticTransferProd (fun _ : Fin n ↦ (-2 : ℝ)) 1 1| = (n : ℝ) + 1 ∧
      |Matrix.symplecticTransferProd (fun _ : Fin n ↦ (-2 : ℝ)) 0 1| + 1 = (n : ℝ) + 1 ∧
      |Matrix.symplecticTransferProd (fun _ : Fin n ↦ (-2 : ℝ)) 1 0| + 1 = (n : ℝ) + 1 := by
  have hpow := symplecticTransfer_neg_two_pow n
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h11 : (Matrix.symplecticTransfer (-2 : ℝ) ^ n) 1 1 = (-1 : ℝ) ^ n * ((n : ℝ) + 1) := by
    rw [hpow]; simp; ring
  have h01 : (Matrix.symplecticTransfer (-2 : ℝ) ^ n) 0 1 = (-1 : ℝ) ^ n * (n : ℝ) := by
    rw [hpow]; simp
  have h10 : (Matrix.symplecticTransfer (-2 : ℝ) ^ n) 1 0 = (-1 : ℝ) ^ n * (-(n : ℝ)) := by
    rw [hpow]; simp
  simp [h11, h01, h10, abs_mul, abs_of_nonneg hn0, abs_of_nonneg hn1]

/-- At the constant parabolic boundary $t_i = 2$ on $\mathrm{Fin}\,n$, every parameter satisfies
$2 \le |t_i|$, yet $P = \prod_{i=0}^{n-1} T(2)$ achieves exact equality
$|\mathbf{e}_2^\dagger P \mathbf{e}_2| = |\mathbf{e}_1^\dagger P \mathbf{e}_2| + 1 =
|\mathbf{e}_2^\dagger P \mathbf{e}_1| + 1$, refuting strict entrywise dominance. -/
theorem not_lemma_proof2_1_strict_at_two (n : ℕ) :
    (∀ i : Fin n, 2 ≤ |Function.const (Fin n) (2 : ℝ) i|) ∧
      |dotProduct stdBasisTwo
          ((Matrix.symplecticTransferProd (Function.const (Fin n) (2 : ℝ))).mulVec
            stdBasisTwo)| =
        |dotProduct stdBasisOne
          ((Matrix.symplecticTransferProd (Function.const (Fin n) (2 : ℝ))).mulVec
            stdBasisTwo)| + 1 ∧
      |dotProduct stdBasisTwo
          ((Matrix.symplecticTransferProd (Function.const (Fin n) (2 : ℝ))).mulVec
            stdBasisTwo)| =
        |dotProduct stdBasisTwo
          ((Matrix.symplecticTransferProd (Function.const (Fin n) (2 : ℝ))).mulVec
            stdBasisOne)| + 1 ∧
      ¬(|dotProduct stdBasisOne
            ((Matrix.symplecticTransferProd (Function.const (Fin n) (2 : ℝ))).mulVec
              stdBasisTwo)| + 1 <
          |dotProduct stdBasisTwo
            ((Matrix.symplecticTransferProd (Function.const (Fin n) (2 : ℝ))).mulVec
              stdBasisTwo)| ∧
        |dotProduct stdBasisTwo
            ((Matrix.symplecticTransferProd (Function.const (Fin n) (2 : ℝ))).mulVec
              stdBasisOne)| + 1 <
          |dotProduct stdBasisTwo
            ((Matrix.symplecticTransferProd (Function.const (Fin n) (2 : ℝ))).mulVec
              stdBasisTwo)|) := by
  obtain ⟨h11, h01, h10⟩ := symplecticTransferProd_const_two_entries n
  have hconst : Function.const (Fin n) (2 : ℝ) = fun _ ↦ (2 : ℝ) := rfl
  simp only [dotProduct_stdBasisTwo_mulVec_stdBasisTwo, dotProduct_stdBasisOne_mulVec_stdBasisTwo,
    dotProduct_stdBasisTwo_mulVec_stdBasisOne, hconst]
  refine ⟨fun _ ↦ by norm_num, h11.trans h01.symm, h11.trans h10.symm, ?_⟩
  rintro ⟨hlt, -⟩
  linarith

/-- Range-product boundary equality at $T_i = 2$: for every $n \in \mathbb{N}$, all $1 \le i \le n$
satisfy $2 \le |T_i|$, yet $\Pi_1^n = \prod_{i=1}^n T(2)$ satisfies
$|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2| = |\mathbf{e}_1^\dagger \Pi_1^n \mathbf{e}_2| + 1 =
|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_1| + 1$, so strict dominance fails. -/
theorem not_lemma_proof2_1_strict_range_at_two (n : ℕ) :
    (∀ i, 1 ≤ i → i ≤ n → 2 ≤ |Function.const ℕ (2 : ℝ) i|) ∧
      |dotProduct stdBasisTwo
          ((transferRangeProd (Function.const ℕ (2 : ℝ)) 1 n).mulVec stdBasisTwo)| =
        |dotProduct stdBasisOne
          ((transferRangeProd (Function.const ℕ (2 : ℝ)) 1 n).mulVec stdBasisTwo)| + 1 ∧
      |dotProduct stdBasisTwo
          ((transferRangeProd (Function.const ℕ (2 : ℝ)) 1 n).mulVec stdBasisTwo)| =
        |dotProduct stdBasisTwo
          ((transferRangeProd (Function.const ℕ (2 : ℝ)) 1 n).mulVec stdBasisOne)| + 1 ∧
      ¬(|dotProduct stdBasisOne
            ((transferRangeProd (Function.const ℕ (2 : ℝ)) 1 n).mulVec stdBasisTwo)| + 1 <
          |dotProduct stdBasisTwo
            ((transferRangeProd (Function.const ℕ (2 : ℝ)) 1 n).mulVec stdBasisTwo)| ∧
        |dotProduct stdBasisTwo
            ((transferRangeProd (Function.const ℕ (2 : ℝ)) 1 n).mulVec stdBasisOne)| + 1 <
          |dotProduct stdBasisTwo
            ((transferRangeProd (Function.const ℕ (2 : ℝ)) 1 n).mulVec stdBasisTwo)|) := by
  obtain ⟨_, heq1, heq2, hnot⟩ := not_lemma_proof2_1_strict_at_two n
  have hprod :
      transferRangeProd (Function.const ℕ (2 : ℝ)) 1 n =
        Matrix.symplecticTransferProd (Function.const (Fin n) (2 : ℝ)) := by
    rw [transferRangeProd_one_eq_symplecticTransferProd]
    rfl
  rw [hprod]
  exact ⟨fun _ _ _ ↦ by norm_num, heq1, heq2, hnot⟩

/-- Range-product boundary equality at $T_i = -2$: for every $n \in \mathbb{N}$, all $1 \le i \le n$
satisfy $2 \le |T_i|$, yet $\Pi_1^n = \prod_{i=1}^n T(-2)$ satisfies
$|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2| = |\mathbf{e}_1^\dagger \Pi_1^n \mathbf{e}_2| + 1 =
|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_1| + 1 = n + 1$, so strict dominance fails. -/
theorem not_lemma_proof2_1_strict_range_at_neg_two (n : ℕ) :
    (∀ i, 1 ≤ i → i ≤ n → 2 ≤ |Function.const ℕ (-2 : ℝ) i|) ∧
      |dotProduct stdBasisTwo
          ((transferRangeProd (Function.const ℕ (-2 : ℝ)) 1 n).mulVec stdBasisTwo)| =
        |dotProduct stdBasisOne
          ((transferRangeProd (Function.const ℕ (-2 : ℝ)) 1 n).mulVec stdBasisTwo)| + 1 ∧
      |dotProduct stdBasisTwo
          ((transferRangeProd (Function.const ℕ (-2 : ℝ)) 1 n).mulVec stdBasisTwo)| =
        |dotProduct stdBasisTwo
          ((transferRangeProd (Function.const ℕ (-2 : ℝ)) 1 n).mulVec stdBasisOne)| + 1 ∧
      ¬(|dotProduct stdBasisOne
            ((transferRangeProd (Function.const ℕ (-2 : ℝ)) 1 n).mulVec stdBasisTwo)| + 1 <
          |dotProduct stdBasisTwo
            ((transferRangeProd (Function.const ℕ (-2 : ℝ)) 1 n).mulVec stdBasisTwo)| ∧
        |dotProduct stdBasisTwo
            ((transferRangeProd (Function.const ℕ (-2 : ℝ)) 1 n).mulVec stdBasisOne)| + 1 <
          |dotProduct stdBasisTwo
            ((transferRangeProd (Function.const ℕ (-2 : ℝ)) 1 n).mulVec stdBasisTwo)|) := by
  obtain ⟨h11, h01, h10⟩ := symplecticTransferProd_const_neg_two_entries n
  have hprod :
      transferRangeProd (Function.const ℕ (-2 : ℝ)) 1 n =
        Matrix.symplecticTransferProd (fun _ : Fin n ↦ (-2 : ℝ)) := by
    rw [transferRangeProd_one_eq_symplecticTransferProd]
    rfl
  simp only [hprod, dotProduct_stdBasisTwo_mulVec_stdBasisTwo,
    dotProduct_stdBasisOne_mulVec_stdBasisTwo, dotProduct_stdBasisTwo_mulVec_stdBasisOne]
  refine ⟨fun _ _ _ ↦ by norm_num, h11.trans h01.symm, h11.trans h10.symm, ?_⟩
  rintro ⟨hlt, -⟩
  linarith

/-- Concrete counterexample ($n = 2$, $T_i \equiv 2$) showing that the hypothesis
$1 \le n$ and $\forall i \in \{1, \dots, n\},\, 2 \le |T_i|$ does not imply strict entrywise
dominance $|\mathbf{e}_1^\dagger \Pi_1^n \mathbf{e}_2| + 1 <
|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2|$ and
$|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_1| + 1 <
|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2|$. -/
theorem counterexample_lemma_proof2_1_strict :
    ∃ (n : ℕ) (T : ℕ → ℝ),
      1 ≤ n ∧ (∀ i, 1 ≤ i → i ≤ n → 2 ≤ |T i|) ∧
        ¬(|dotProduct stdBasisOne ((transferRangeProd T 1 n).mulVec stdBasisTwo)| + 1 <
            |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisTwo)| ∧
          |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisOne)| + 1 <
            |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisTwo)|) := by
  obtain ⟨hT, _, _, hnot⟩ := not_lemma_proof2_1_strict_range_at_two 2
  exact ⟨2, Function.const ℕ (2 : ℝ), by norm_num, hT, hnot⟩

/-- **Weak bilinear entry dominance on $\{1, \dots, n\}$**: if $1 \le n$ and $2 \le |T_i|$ for all
$1 \le i \le n$, then
$|\mathbf{e}_1^\dagger \Pi_1^n \mathbf{e}_2| + 1 \le
|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2|$ and
$|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_1| + 1 \le
|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2|$. -/
theorem transferRangeProd_basis_le_of_two_le_abs {n : ℕ} (hn : 1 ≤ n) {T : ℕ → ℝ}
    (hT : ∀ i, 1 ≤ i → i ≤ n → 2 ≤ |T i|) :
    |dotProduct stdBasisOne ((transferRangeProd T 1 n).mulVec stdBasisTwo)| + 1 ≤
        |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisTwo)| ∧
      |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisOne)| + 1 ≤
        |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisTwo)| := by
  simp only [dotProduct_stdBasisOne_mulVec_stdBasisTwo, dotProduct_stdBasisTwo_mulVec_stdBasisTwo,
    dotProduct_stdBasisTwo_mulVec_stdBasisOne, transferRangeProd_one_eq_symplecticTransferProd]
  obtain ⟨h01, h10, -⟩ :=
    symplecticTransferProd_entry_le_of_two_le_abs (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      (t := fun i : Fin n ↦ T ((i : ℕ) + 1))
      (fun i ↦ hT ((i : ℕ) + 1) (Nat.le_add_left 1 i) (Nat.succ_le_of_lt i.isLt))
  exact ⟨h01, h10⟩

/-- **Weak bilinear entry dominance on $\mathrm{Fin}\,n$**: if $0 < n$ and $2 \le |t_i|$ for all
$i \in \mathrm{Fin}\,n$, then $P = \prod_{i=0}^{n-1} T(t_i)$ satisfies
$|\mathbf{e}_1^\dagger P \mathbf{e}_2| + 1 \le |\mathbf{e}_2^\dagger P \mathbf{e}_2|$ and
$|\mathbf{e}_2^\dagger P \mathbf{e}_1| + 1 \le |\mathbf{e}_2^\dagger P \mathbf{e}_2|$. -/
theorem symplecticTransferProd_basis_le_of_two_le_abs {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : ∀ i : Fin n, 2 ≤ |t i|) :
    |dotProduct stdBasisOne ((Matrix.symplecticTransferProd t).mulVec stdBasisTwo)| + 1 ≤
        |dotProduct stdBasisTwo ((Matrix.symplecticTransferProd t).mulVec stdBasisTwo)| ∧
      |dotProduct stdBasisTwo ((Matrix.symplecticTransferProd t).mulVec stdBasisOne)| + 1 ≤
        |dotProduct stdBasisTwo ((Matrix.symplecticTransferProd t).mulVec stdBasisTwo)| := by
  simp only [dotProduct_stdBasisOne_mulVec_stdBasisTwo, dotProduct_stdBasisTwo_mulVec_stdBasisTwo,
    dotProduct_stdBasisTwo_mulVec_stdBasisOne]
  obtain ⟨h01, h10, -⟩ := symplecticTransferProd_entry_le_of_two_le_abs hn ht
  exact ⟨h01, h10⟩

/-- **Strict entrywise dominance for symplectic transfer products**: if $0 < n$, $|t_i| \ge 2$ for
all $i \in \mathrm{Fin}\,n$, and $2 < |t_{i_0}|$ for at least one index $i_0$, then both
$|P_{0,1}| + 1 < |P_{1,1}|$ and $|P_{1,0}| + 1 < |P_{1,1}|$. -/
theorem symplecticTransferProd_entry_lt_of_exists_two_lt_abs {n : ℕ} (hn : 0 < n)
    {t : Fin n → ℝ} (ht : ∀ i, 2 ≤ |t i|) (hstrict : ∃ i, 2 < |t i|) :
    |Matrix.symplecticTransferProd t 0 1| + 1 < |Matrix.symplecticTransferProd t 1 1| ∧
      |Matrix.symplecticTransferProd t 1 0| + 1 < |Matrix.symplecticTransferProd t 1 1| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero =>
    obtain ⟨i, hi⟩ := hstrict
    have hi0 : 2 < |t 0| := by rwa [Subsingleton.elim i 0] at hi
    simp only [Matrix.symplecticTransferProd_one, Matrix.symplecticTransfer_apply_zero_one, abs_neg,
      abs_one, Matrix.symplecticTransfer_apply_one_one, Matrix.symplecticTransfer_apply_one_zero]
    exact ⟨by linarith, by linarith⟩
  | succ k ih =>
    set Q := Matrix.symplecticTransferProd (fun i : Fin (k + 1) ↦ t i.succ)
    set R := Matrix.symplecticTransferProd (fun i : Fin (k + 1) ↦ t i.castSucc)
    obtain ⟨hQ01_le, _, hQn⟩ :=
      symplecticTransferProd_entry_le_of_two_le_abs (Nat.succ_pos k) (fun i ↦ ht i.succ)
    obtain ⟨_, hR10_le, hRn⟩ :=
      symplecticTransferProd_entry_le_of_two_le_abs (Nat.succ_pos k) (fun i ↦ ht i.castSucc)
    have hQ_pos : 0 < |Q 1 1| := by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    have hR_pos : 0 < |R 1 1| := by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    have h1_head : |t 0| * |Q 1 1| - |Q 0 1| ≤ |Matrix.symplecticTransferProd t 1 1| := by
      rw [symplecticTransferProd_cons_one_one]; exact abs_add_ge_abs_mul_sub
    have h1_tail : |t (Fin.last (k + 1))| * |R 1 1| - |R 1 0| ≤
        |Matrix.symplecticTransferProd t 1 1| := by
      rw [symplecticTransferProd_snoc_one_one]
      simpa [abs_neg] using
        (abs_add_ge_abs_mul_sub (a := t (Fin.last (k + 1))) (b := -R 1 0) (c := R 1 1))
    obtain ⟨i₀, hi₀⟩ := hstrict
    refine ⟨?_, ?_⟩
    · rw [symplecticTransferProd_cons_zero_one, abs_neg]
      refine Fin.cases
        (motive := fun i ↦ 2 < |t i| → |Q 1 1| + 1 < |Matrix.symplecticTransferProd t 1 1|)
        (fun h0 ↦ ?_) (fun j hj ↦ ?_) i₀ hi₀
      · linarith [mul_pos (by linarith : 0 < |t 0| - 2) hQ_pos]
      · obtain ⟨hQ_strict, _⟩ := ih (Nat.succ_pos k) (fun i ↦ ht i.succ) ⟨j, hj⟩
        nlinarith [ht 0]
    · rw [symplecticTransferProd_snoc_one_zero]
      refine Fin.lastCases
        (motive := fun i ↦ 2 < |t i| → |R 1 1| + 1 < |Matrix.symplecticTransferProd t 1 1|)
        (fun hlast ↦ ?_) (fun j hj ↦ ?_) i₀ hi₀
      · linarith [mul_pos (by linarith : 0 < |t (Fin.last (k + 1))| - 2) hR_pos]
      · obtain ⟨_, hR_strict⟩ := ih (Nat.succ_pos k) (fun i ↦ ht i.castSucc) ⟨j, hj⟩
        nlinarith [ht (Fin.last (k + 1))]

/-- Strict entrywise dominance when every parameter satisfies $2 < |t_i|$ ($0 < n$). -/
theorem symplecticTransferProd_entry_lt_of_two_lt_abs {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : ∀ i, 2 < |t i|) :
    |Matrix.symplecticTransferProd t 0 1| + 1 < |Matrix.symplecticTransferProd t 1 1| ∧
      |Matrix.symplecticTransferProd t 1 0| + 1 < |Matrix.symplecticTransferProd t 1 1| :=
  symplecticTransferProd_entry_lt_of_exists_two_lt_abs hn (fun i ↦ (ht i).le)
    ⟨⟨0, hn⟩, ht ⟨0, hn⟩⟩

/-- **Sharp strict bilinear entry dominance on $\{1, \dots, n\}$**: if $1 \le n$, $2 \le |T_i|$ for
all $1 \le i \le n$, and $2 < |T_{i_0}|$ for at least one index $i_0 \in \{1, \dots, n\}$, then
$|\mathbf{e}_1^\dagger \Pi_1^n \mathbf{e}_2| + 1 <
|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2|$ and
$|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_1| + 1 <
|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2|$. -/
theorem transferRangeProd_basis_lt_of_exists_two_lt_abs {n : ℕ} (hn : 1 ≤ n) {T : ℕ → ℝ}
    (hT : ∀ i, 1 ≤ i → i ≤ n → 2 ≤ |T i|)
    (hstrict : ∃ i, 1 ≤ i ∧ i ≤ n ∧ 2 < |T i|) :
    |dotProduct stdBasisOne ((transferRangeProd T 1 n).mulVec stdBasisTwo)| + 1 <
        |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisTwo)| ∧
      |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisOne)| + 1 <
        |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisTwo)| := by
  obtain ⟨i₀, hi₁, hi₂, hlt⟩ := hstrict
  simp only [dotProduct_stdBasisOne_mulVec_stdBasisTwo, dotProduct_stdBasisTwo_mulVec_stdBasisTwo,
    dotProduct_stdBasisTwo_mulVec_stdBasisOne, transferRangeProd_one_eq_symplecticTransferProd]
  refine symplecticTransferProd_entry_lt_of_exists_two_lt_abs
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    (fun i ↦ hT ((i : ℕ) + 1) (Nat.le_add_left 1 i) (Nat.succ_le_of_lt i.isLt))
    ⟨⟨i₀ - 1, by omega⟩, ?_⟩
  simpa only [Nat.sub_add_cancel hi₁] using hlt

/-- **Strict bilinear entry dominance on $\{1, \dots, n\}$**: if $1 \le n$ and $2 < |T_i|$ for all
$1 \le i \le n$, then
$|\mathbf{e}_1^\dagger \Pi_1^n \mathbf{e}_2| + 1 <
|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2|$ and
$|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_1| + 1 <
|\mathbf{e}_2^\dagger \Pi_1^n \mathbf{e}_2|$. -/
theorem transferRangeProd_basis_lt_of_two_lt_abs {n : ℕ} (hn : 1 ≤ n) {T : ℕ → ℝ}
    (hT : ∀ i, 1 ≤ i → i ≤ n → 2 < |T i|) :
    |dotProduct stdBasisOne ((transferRangeProd T 1 n).mulVec stdBasisTwo)| + 1 <
        |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisTwo)| ∧
      |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisOne)| + 1 <
        |dotProduct stdBasisTwo ((transferRangeProd T 1 n).mulVec stdBasisTwo)| :=
  transferRangeProd_basis_lt_of_exists_two_lt_abs hn (fun i hi₁ hi₂ ↦ (hT i hi₁ hi₂).le)
    ⟨1, le_rfl, hn, hT 1 le_rfl hn⟩

/-- **Sharp strict bilinear entry dominance on $\mathrm{Fin}\,n$**: if $0 < n$, $2 \le |t_i|$ for
all $i \in \mathrm{Fin}\,n$, and $2 < |t_{i_0}|$ for some $i_0 \in \mathrm{Fin}\,n$, then
$P = \prod_{i=0}^{n-1} T(t_i)$ satisfies
$|\mathbf{e}_1^\dagger P \mathbf{e}_2| + 1 < |\mathbf{e}_2^\dagger P \mathbf{e}_2|$ and
$|\mathbf{e}_2^\dagger P \mathbf{e}_1| + 1 < |\mathbf{e}_2^\dagger P \mathbf{e}_2|$. -/
theorem symplecticTransferProd_basis_lt_of_exists_two_lt_abs {n : ℕ} (hn : 0 < n)
    {t : Fin n → ℝ} (ht : ∀ i : Fin n, 2 ≤ |t i|) (hstrict : ∃ i : Fin n, 2 < |t i|) :
    |dotProduct stdBasisOne ((Matrix.symplecticTransferProd t).mulVec stdBasisTwo)| + 1 <
        |dotProduct stdBasisTwo ((Matrix.symplecticTransferProd t).mulVec stdBasisTwo)| ∧
      |dotProduct stdBasisTwo ((Matrix.symplecticTransferProd t).mulVec stdBasisOne)| + 1 <
        |dotProduct stdBasisTwo ((Matrix.symplecticTransferProd t).mulVec stdBasisTwo)| := by
  simp only [dotProduct_stdBasisOne_mulVec_stdBasisTwo, dotProduct_stdBasisTwo_mulVec_stdBasisTwo,
    dotProduct_stdBasisTwo_mulVec_stdBasisOne]
  exact symplecticTransferProd_entry_lt_of_exists_two_lt_abs hn ht hstrict

/-- **Strict bilinear entry dominance on $\mathrm{Fin}\,n$**: if $0 < n$ and $2 < |t_i|$ for all
$i \in \mathrm{Fin}\,n$, then $P = \prod_{i=0}^{n-1} T(t_i)$ satisfies
$|\mathbf{e}_1^\dagger P \mathbf{e}_2| + 1 < |\mathbf{e}_2^\dagger P \mathbf{e}_2|$ and
$|\mathbf{e}_2^\dagger P \mathbf{e}_1| + 1 < |\mathbf{e}_2^\dagger P \mathbf{e}_2|$. -/
theorem symplecticTransferProd_basis_lt_of_two_lt_abs {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : ∀ i : Fin n, 2 < |t i|) :
    |dotProduct stdBasisOne ((Matrix.symplecticTransferProd t).mulVec stdBasisTwo)| + 1 <
        |dotProduct stdBasisTwo ((Matrix.symplecticTransferProd t).mulVec stdBasisTwo)| ∧
      |dotProduct stdBasisTwo ((Matrix.symplecticTransferProd t).mulVec stdBasisOne)| + 1 <
        |dotProduct stdBasisTwo ((Matrix.symplecticTransferProd t).mulVec stdBasisTwo)| := by
  simp only [dotProduct_stdBasisOne_mulVec_stdBasisTwo, dotProduct_stdBasisTwo_mulVec_stdBasisTwo,
    dotProduct_stdBasisTwo_mulVec_stdBasisOne]
  exact symplecticTransferProd_entry_lt_of_two_lt_abs hn ht

/-! ### 4. Hyperbolic Product Theorem and Hierarchical Band-Gap Consequences -/

private lemma trace_list_append_cons_symplecticTransfer (l₁ l₂ : List ℝ) (x : ℝ) :
    (((l₁ ++ x :: l₂).map Matrix.symplecticTransfer).prod).trace =
      (((x :: (l₂ ++ l₁)).map Matrix.symplecticTransfer).prod).trace := by
  rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, Matrix.trace_mul_comm,
    Matrix.mul_assoc, List.map_cons, List.prod_cons, List.map_append, List.prod_append]

/-- **Sharp hyperbolic product theorem for symplectic transfer matrices**: if $0 < n$,
$|t_i| \ge 2$ for all $i \in \mathrm{Fin}\,n$, and $2 < |t_{i_0}|$ for at least one index $i_0$,
then $2 < |\mathrm{tr}(\prod_{i=0}^{n-1} T(t_i))|$. -/
theorem abs_trace_symplecticTransferProd_gt_two_of_exists {n : ℕ} (hn : 0 < n)
    {t : Fin n → ℝ} (ht : ∀ i, 2 ≤ |t i|) (hstrict : ∃ i, 2 < |t i|) :
    2 < |(Matrix.symplecticTransferProd t).trace| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨i₀, hi₀⟩ := hstrict
  let l : List ℝ := List.ofFn t
  have hl_len : l.length = m + 1 := List.length_ofFn
  have hi₀_lt : i₀.1 < l.length := hl_len ▸ i₀.2
  have hdrop : l.drop i₀.1 = t i₀ :: l.drop (i₀.1 + 1) := by
    rw [List.drop_eq_getElem_cons hi₀_lt, List.getElem_ofFn]
  have hl_split : l = l.take i₀.1 ++ t i₀ :: l.drop (i₀.1 + 1) := by
    rw [← hdrop, List.take_append_drop]
  let r : List ℝ := l.drop (i₀.1 + 1) ++ l.take i₀.1
  have hr_len : r.length = m := by
    have hsplit_len := congrArg List.length hl_split
    simp only [List.length_append, List.length_cons, hl_len] at hsplit_len
    simp only [r, List.length_append]; omega
  have htr_rot : (Matrix.symplecticTransferProd t).trace =
      (Matrix.symplecticTransfer (t i₀) * (r.map Matrix.symplecticTransfer).prod).trace := by
    have hmap_l : List.ofFn (fun i ↦ Matrix.symplecticTransfer (t i)) =
        l.map Matrix.symplecticTransfer := List.map_ofFn.symm
    rw [Matrix.symplecticTransferProd_def, hmap_l, hl_split,
      trace_list_append_cons_symplecticTransfer, List.map_cons, List.prod_cons]
  have hr_mem : ∀ y ∈ r, 2 ≤ |y| := by
    intro y hy
    have hyl : y ∈ l := by
      rcases List.mem_append.mp hy with hd | htk
      · exact List.mem_of_mem_drop hd
      · exact List.mem_of_mem_take htk
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hyl
    exact ht j
  rw [htr_rot]
  cases m with
  | zero =>
    rw [List.length_eq_zero_iff.mp hr_len]; simpa using hi₀
  | succ k =>
    have hk_pos : 0 < r.length := hr_len ▸ Nat.succ_pos k
    let u : Fin r.length → ℝ := fun j ↦ r[j]
    have hu_ofFn : List.ofFn u = r := List.ofFn_getElem
    have hmap_u : r.map Matrix.symplecticTransfer =
        List.ofFn (fun i ↦ Matrix.symplecticTransfer (u i)) := by
      simpa only [hu_ofFn, Function.comp_def] using
        (List.map_ofFn (f := u) (g := Matrix.symplecticTransfer))
    have hu_prod : (r.map Matrix.symplecticTransfer).prod = Matrix.symplecticTransferProd u := by
      rw [Matrix.symplecticTransferProd_def, hmap_u]
    have hu_le : ∀ j : Fin r.length, 2 ≤ |u j| := fun j ↦ hr_mem (u j) (List.getElem_mem _)
    rw [hu_prod]
    set Q := Matrix.symplecticTransferProd u
    obtain ⟨hQ01, hQ10, hQn⟩ := symplecticTransferProd_entry_le_of_two_le_abs hk_pos hu_le
    have hQ_pos : 0 < |Q 1 1| := by linarith [Nat.cast_nonneg (α := ℝ) r.length]
    have htr_val :
        (Matrix.symplecticTransfer (t i₀) * Q).trace = -Q 1 0 + Q 0 1 + t i₀ * Q 1 1 := by
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have htri : |t i₀| * |Q 1 1| ≤ |-Q 1 0 + Q 0 1 + t i₀ * Q 1 1| + |Q 1 0| + |Q 0 1| := by
      calc |t i₀| * |Q 1 1| = |t i₀ * Q 1 1| := (abs_mul _ _).symm
        _ = |((-Q 1 0 + Q 0 1 + t i₀ * Q 1 1) + Q 1 0) + (-Q 0 1)| := by ring_nf
        _ ≤ |(-Q 1 0 + Q 0 1 + t i₀ * Q 1 1) + Q 1 0| + |-Q 0 1| := abs_add_le _ _
        _ ≤ |-Q 1 0 + Q 0 1 + t i₀ * Q 1 1| + |Q 1 0| + |Q 0 1| := by
          linarith [abs_add_le (-Q 1 0 + Q 0 1 + t i₀ * Q 1 1) (Q 1 0), abs_neg (Q 0 1)]
    rw [htr_val]
    linarith [mul_pos (by linarith : 0 < |t i₀| - 2) hQ_pos]

/-- **Hyperbolic product theorem for symplectic transfer matrices**: every nonempty product of
symplectic transfer matrices $T(t_i)$ with $2 < |t_i|$ for all $i$ has trace strictly greater than
$2$ in absolute value. -/
theorem abs_trace_symplecticTransferProd_gt_two {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : ∀ i, 2 < |t i|) :
    2 < |(Matrix.symplecticTransferProd t).trace| :=
  abs_trace_symplecticTransferProd_gt_two_of_exists hn (fun i ↦ (ht i).le) ⟨⟨0, hn⟩, ht ⟨0, hn⟩⟩

/-- Sharp signed hyperbolic product theorem under $|t_i| \ge 2$ for all $i$ and $2 < |t_{i_0}|$ for
at least one $i_0$. -/
theorem abs_trace_symplecticTransferNegProd_gt_two_of_exists {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : ∀ i, 2 ≤ |t i|) (hstrict : ∃ i, 2 < |t i|) :
    2 < |(Matrix.symplecticTransferNegProd t).trace| := by
  obtain ⟨i₀, hi₀⟩ := hstrict
  rw [Matrix.symplecticTransferNegProd_eq, Matrix.trace_smul, smul_eq_mul, abs_mul,
    abs_neg_one_pow, one_mul]
  exact abs_trace_symplecticTransferProd_gt_two_of_exists hn (fun i ↦ by simpa using ht i)
    ⟨i₀, by simpa using hi₀⟩

/-- Signed hyperbolic product theorem: every nonempty product of signed symplectic transfer matrices
$T_-(t_i)$ with $2 < |t_i|$ for all $i$ has trace strictly greater than $2$ in absolute value. -/
theorem abs_trace_symplecticTransferNegProd_gt_two {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : ∀ i, 2 < |t i|) :
    2 < |(Matrix.symplecticTransferNegProd t).trace| :=
  abs_trace_symplecticTransferNegProd_gt_two_of_exists hn (fun i ↦ (ht i).le) ⟨⟨0, hn⟩, ht ⟨0, hn⟩⟩

/-- **Sharp hyperbolic range-product trace theorem**: if $1 \le n$, $2 \le |T_i|$ for all
$1 \le i \le n$, and $2 < |T_{i_0}|$ for at least one index $i_0 \in \{1, \dots, n\}$, then
$2 < |\mathrm{tr}(\prod_{i=1}^n T(T_i))|$. -/
theorem abs_trace_transferRangeProd_gt_two_of_exists {n : ℕ} (hn : 1 ≤ n) {T : ℕ → ℝ}
    (hT : ∀ i, 1 ≤ i → i ≤ n → 2 ≤ |T i|)
    (hstrict : ∃ i, 1 ≤ i ∧ i ≤ n ∧ 2 < |T i|) :
    2 < |(transferRangeProd T 1 n).trace| := by
  obtain ⟨i₀, hi₁, hi₂, hlt⟩ := hstrict
  rw [transferRangeProd_one_eq_symplecticTransferProd]
  refine abs_trace_symplecticTransferProd_gt_two_of_exists
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    (fun i ↦ hT ((i : ℕ) + 1) (Nat.le_add_left 1 i) (Nat.succ_le_of_lt i.isLt))
    ⟨⟨i₀ - 1, by omega⟩, ?_⟩
  simpa only [Nat.sub_add_cancel hi₁] using hlt

/-- **Hyperbolic product theorem for symplectic transfer matrices**: if $1 \le n$ and $2 < |T_i|$
for all $1 \le i \le n$, then $2 < |\mathrm{tr}(\prod_{i=1}^n T(T_i))|$. -/
theorem abs_trace_transferRangeProd_gt_two {n : ℕ} (hn : 1 ≤ n) {T : ℕ → ℝ}
    (hT : ∀ i, 1 ≤ i → i ≤ n → 2 < |T i|) :
    2 < |(transferRangeProd T 1 n).trace| :=
  abs_trace_transferRangeProd_gt_two_of_exists hn (fun i hi₁ hi₂ ↦ (hT i hi₁ hi₂).le)
    ⟨1, le_rfl, hn, hT 1 le_rfl hn⟩

/-- Sharp bundled $\mathrm{SL}_2(\mathbb{R})$ hyperbolic product theorem under $|t_i| \ge 2$ for
all $i$ and $2 < |t_{i_0}|$ for at least one $i_0$. -/
theorem isHyperbolic_prod_symplecticTransferSL_of_exists {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : ∀ i, 2 ≤ |t i|) (hstrict : ∃ i, 2 < |t i|) :
    ((List.ofFn (fun i ↦ Matrix.symplecticTransferSL (t i))).prod).IsHyperbolic := by
  rw [Matrix.SpecialLinearGroup.isHyperbolic_iff, Matrix.coe_prod_ofFn_symplecticTransferSL]
  exact abs_trace_symplecticTransferProd_gt_two_of_exists hn ht hstrict

/-- Bundled $\mathrm{SL}_2(\mathbb{R})$ hyperbolic product theorem: every nonempty product of
hyperbolic symplectic transfer matrices `Matrix.symplecticTransferSL (t i)` ($2 < |t_i|$) is
hyperbolic in $\mathrm{SL}_2(\mathbb{R})$. -/
theorem isHyperbolic_prod_symplecticTransferSL {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : ∀ i, 2 < |t i|) :
    ((List.ofFn (fun i ↦ Matrix.symplecticTransferSL (t i))).prod).IsHyperbolic :=
  isHyperbolic_prod_symplecticTransferSL_of_exists hn (fun i ↦ (ht i).le) ⟨⟨0, hn⟩, ht ⟨0, hn⟩⟩

/-- Nonempty finite tuple products of elements of $\mathcal{T}$ lie in the hyperbolic set
$\mathcal{M}$. -/
theorem prod_ofFn_mem_hyperbolicSet_of_mem_transferSubset {n : ℕ} (hn : 0 < n)
    {M : Fin n → Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hM : ∀ i, M i ∈ transferSubset) :
    (List.ofFn M).prod ∈ hyperbolicSet := by
  let t : Fin n → ℝ := fun i ↦ (M i : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hMt : ∀ i : Fin n, 2 < |t i| ∧ M i = Matrix.symplecticTransferSL (t i) := by
    intro i
    obtain ⟨s, hs, hMi⟩ := mem_transferSubset_iff.mp (hM i)
    have hts : t i = s := by
      change (M i : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = s
      rw [hMi, Matrix.coe_symplecticTransferSL, Matrix.symplecticTransfer_apply_one_one]
    exact ⟨hts ▸ hs, hts ▸ hMi⟩
  have hfun : M = fun i ↦ Matrix.symplecticTransferSL (t i) := funext fun i ↦ (hMt i).2
  rw [hfun, mem_hyperbolicSet_iff_isHyperbolic]
  exact isHyperbolic_prod_symplecticTransferSL hn fun i ↦ (hMt i).1

/-- Every nonempty list product of matrices in the symplectic transfer subset $\mathcal{T}$ belongs
to the hyperbolic set $\mathcal{M}$. -/
theorem list_prod_mem_hyperbolicSet_of_mem_transferSubset
    {L : List (Matrix.SpecialLinearGroup (Fin 2) ℝ)} (hL : L ≠ [])
    (hmem : ∀ M ∈ L, M ∈ transferSubset) :
    L.prod ∈ hyperbolicSet := by
  cases L with
  | nil => exact absurd rfl hL
  | cons M₀ Ms =>
    let F : Fin (M₀ :: Ms).length → Matrix.SpecialLinearGroup (Fin 2) ℝ := fun i ↦ (M₀ :: Ms)[i]
    have hofFn : List.ofFn F = M₀ :: Ms := List.ofFn_getElem
    rw [← hofFn]
    exact prod_ofFn_mem_hyperbolicSet_of_mem_transferSubset (Nat.succ_pos Ms.length)
      fun i ↦ hmem (F i) (List.getElem_mem _)

/-- For $0 < n$, the product condition in `IsHierarchicalBandGap` is redundant: $(a, b)$ is a
hierarchical band gap if and only if $a < b$ and every constituent transfer matrix $T(t_i(\omega))$
has trace strictly exceeding $2$ in absolute value on $(a, b)$. -/
theorem isHierarchicalBandGap_iff_forall_single {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ → ℝ)
    (a b : ℝ) :
    IsHierarchicalBandGap t a b ↔
      (a < b ∧ ∀ ω ∈ Set.Ioo a b, ∀ i : Fin n,
        2 < |(Matrix.symplecticTransfer (t i ω)).trace|) := by
  rw [isHierarchicalBandGap_iff]
  refine ⟨fun ⟨hab, hω⟩ ↦ ⟨hab, fun ω hmem ↦ (hω ω hmem).1⟩, fun ⟨hab, hω⟩ ↦ ⟨hab, ?_⟩⟩
  intro ω hmem
  refine ⟨hω ω hmem, abs_trace_symplecticTransferProd_gt_two hn fun i ↦ ?_⟩
  simpa only [Matrix.trace_symplecticTransfer] using hω ω hmem i

/-- Scalar single-site criterion for `IsHierarchicalBandGap`: if $0 < n$, $a < b$, and
$2 < |t_i(\omega)|$ for all $\omega \in (a, b)$ and $i \in \mathrm{Fin}\,n$, then $(a, b)$ is a
hierarchical band gap. -/
theorem isHierarchicalBandGap_of_forall_abs_gt_two {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (h : ∀ ω ∈ Set.Ioo a b, ∀ i : Fin n, 2 < |t i ω|) :
    IsHierarchicalBandGap t a b := by
  rw [isHierarchicalBandGap_iff_forall_single hn]
  refine ⟨hab, fun ω hω i ↦ ?_⟩
  simpa only [Matrix.trace_symplecticTransfer] using h ω hω i

/-- For $0 < n$, `IsHierarchicalBandGapOn t I` holds if and only if $I$ is open and nonempty and
every constituent transfer matrix $T(t_i(\omega))$ has trace strictly exceeding $2$ in absolute
value on $I$. -/
theorem isHierarchicalBandGapOn_iff_forall_single {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ → ℝ)
    (I : Set ℝ) :
    IsHierarchicalBandGapOn t I ↔
      (IsOpen I ∧ I.Nonempty ∧ ∀ ω ∈ I, ∀ i : Fin n,
        2 < |(Matrix.symplecticTransfer (t i ω)).trace|) := by
  rw [isHierarchicalBandGapOn_iff]
  refine ⟨fun ⟨ho, hne, hω⟩ ↦ ⟨ho, hne, fun ω hmem ↦ (hω ω hmem).1⟩,
    fun ⟨ho, hne, hω⟩ ↦ ⟨ho, hne, ?_⟩⟩
  intro ω hmem
  refine ⟨hω ω hmem, abs_trace_symplecticTransferProd_gt_two hn fun i ↦ ?_⟩
  simpa only [Matrix.trace_symplecticTransfer] using hω ω hmem i

/-- Scalar single-site criterion for `IsHierarchicalBandGapOn`: if $0 < n$, $I$ is open and
nonempty, and $2 < |t_i(\omega)|$ for all $\omega \in I$ and $i \in \mathrm{Fin}\,n$, then $I$ is a
hierarchical band gap for $t$. -/
theorem isHierarchicalBandGapOn_of_forall_abs_gt_two {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ → ℝ}
    {I : Set ℝ} (hopen : IsOpen I) (hne : I.Nonempty)
    (h : ∀ ω ∈ I, ∀ i : Fin n, 2 < |t i ω|) :
    IsHierarchicalBandGapOn t I := by
  rw [isHierarchicalBandGapOn_iff_forall_single hn]
  refine ⟨hopen, hne, fun ω hω i ↦ ?_⟩
  simpa only [Matrix.trace_symplecticTransfer] using h ω hω i

/-- Signed transfer-matrix criterion on open sets: if $0 < n$, $I$ is open and nonempty, and every
signed constituent matrix $T_-(s_i(\omega)) = \begin{pmatrix} 0 & 1 \\ -1 & s_i(\omega)
\end{pmatrix}$ satisfies $2 < |\mathrm{tr}\,T_-(s_i(\omega))|$ on $I$, then $-s$ has a hierarchical
band gap on $I$ and the signed product $\prod_{i=0}^{n-1} T_-(s_i(\omega))$ satisfies
$2 < |\mathrm{tr}(\prod_{i=0}^{n-1} T_-(s_i(\omega)))|$ on $I$. -/
theorem isHierarchicalBandGapOn_of_forall_symplecticTransferNeg_gt_two {n : ℕ} (hn : 0 < n)
    {s : Fin n → ℝ → ℝ} {I : Set ℝ} (hopen : IsOpen I) (hne : I.Nonempty)
    (hs : ∀ ω ∈ I, ∀ i : Fin n, 2 < |(Matrix.symplecticTransferNeg (s i ω)).trace|) :
    IsHierarchicalBandGapOn (fun i ω ↦ -s i ω) I ∧
      ∀ ω ∈ I, 2 < |(Matrix.symplecticTransferNegProd (fun i ↦ s i ω)).trace| := by
  have hs_abs : ∀ ω ∈ I, ∀ i : Fin n, 2 < |s i ω| := fun ω hω i ↦ by
    simpa only [Matrix.trace_symplecticTransferNeg] using hs ω hω i
  refine ⟨isHierarchicalBandGapOn_of_forall_abs_gt_two hn hopen hne fun ω hω i ↦ ?_,
    fun ω hω ↦ abs_trace_symplecticTransferNegProd_gt_two hn (hs_abs ω hω)⟩
  simpa only [abs_neg] using hs_abs ω hω i

/-- Bounded open-interval version of
`isHierarchicalBandGapOn_of_forall_symplecticTransferNeg_gt_two`. -/
theorem isHierarchicalBandGap_of_forall_symplecticTransferNeg_gt_two {n : ℕ} (hn : 0 < n)
    {s : Fin n → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ∀ ω ∈ Set.Ioo a b, ∀ i : Fin n, 2 < |(Matrix.symplecticTransferNeg (s i ω)).trace|) :
    IsHierarchicalBandGap (fun i ω ↦ -s i ω) a b ∧
      ∀ ω ∈ Set.Ioo a b, 2 < |(Matrix.symplecticTransferNegProd (fun i ↦ s i ω)).trace| := by
  obtain ⟨hOn, hprod⟩ := isHierarchicalBandGapOn_of_forall_symplecticTransferNeg_gt_two hn
    isOpen_Ioo (Set.nonempty_Ioo.mpr hab) hs
  exact ⟨IsHierarchicalBandGap.isHierarchicalBandGapOn_Ioo.mpr hOn, hprod⟩

/-- **Arrangement and repetition invariance of hierarchical band gaps**: given constituent functions
$t \colon \mathrm{Fin}\,n \to \mathbb{R} \to \mathbb{R}$ satisfying $2 < |t_i(\omega)|$ on an open
nonempty set $I$, any nonempty unit-cell arrangement $\sigma \colon \mathrm{Fin}\,m \to
\mathrm{Fin}\,n$ ($0 < m$, allowing arbitrary permutations, omissions, or repetitions) inherits $I$
as a hierarchical band gap. -/
theorem isHierarchicalBandGapOn_reindex {n m : ℕ} (hm : 0 < m) (σ : Fin m → Fin n)
    {t : Fin n → ℝ → ℝ} {I : Set ℝ} (hopen : IsOpen I) (hne : I.Nonempty)
    (ht : ∀ ω ∈ I, ∀ i : Fin n, 2 < |t i ω|) :
    IsHierarchicalBandGapOn (fun j ω ↦ t (σ j) ω) I :=
  isHierarchicalBandGapOn_of_forall_abs_gt_two hm hopen hne fun ω hω j ↦ ht ω hω (σ j)

/-- Pulling back a hierarchical band-gap region $I$ along any map $\sigma \colon \mathrm{Fin}\,m \to
\mathrm{Fin}\,n$ ($0 < m$) preserves `IsHierarchicalBandGapOn`. -/
theorem IsHierarchicalBandGapOn.reindex {n m : ℕ} (hm : 0 < m) (σ : Fin m → Fin n)
    {t : Fin n → ℝ → ℝ} {I : Set ℝ} (hI : IsHierarchicalBandGapOn t I) :
    IsHierarchicalBandGapOn (fun j ω ↦ t (σ j) ω) I := by
  rw [isHierarchicalBandGapOn_iff_abs_gt_two] at hI
  exact isHierarchicalBandGapOn_reindex hm σ hI.1 hI.2.1 fun ω hω i ↦ (hI.2.2 ω hω).1 i

/-- Pulling back a bounded hierarchical band gap $(a, b)$ along any map
$\sigma \colon \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ ($0 < m$) preserves `IsHierarchicalBandGap`. -/
theorem IsHierarchicalBandGap.reindex {n m : ℕ} (hm : 0 < m) (σ : Fin m → Fin n)
    {t : Fin n → ℝ → ℝ} {a b : ℝ} (hI : IsHierarchicalBandGap t a b) :
    IsHierarchicalBandGap (fun j ω ↦ t (σ j) ω) a b :=
  IsHierarchicalBandGap.isHierarchicalBandGapOn_Ioo.mpr
    ((IsHierarchicalBandGap.isHierarchicalBandGapOn_Ioo.mp hI).reindex hm σ)

/-- **Intersection of single-site open stop-band intervals**: if $0 < n$, each constituent parameter
$t_i$ satisfies $2 < |t_i(\omega)|$ on $(a_i, b_i)$, and $\max_i a_i < \min_i b_i$, then the
nonempty open interval $(\max_i a_i, \min_i b_i)$ equals $\bigcap_{i=0}^{n-1} (a_i, b_i)$ and is a
hierarchical band gap for $t$. -/
theorem isHierarchicalBandGap_iInter_Ioo {n : ℕ} (hn : 0 < n) {a b : Fin n → ℝ}
    {t : Fin n → ℝ → ℝ} (ht : ∀ i : Fin n, ∀ ω ∈ Set.Ioo (a i) (b i), 2 < |t i ω|)
    (hgap :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) a <
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) b) :
    Set.Ioo (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) a)
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) b) =
        (⋂ i : Fin n, Set.Ioo (a i) (b i)) ∧
      IsHierarchicalBandGap t
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) a)
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) b) := by
  let h_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hIoo : Set.Ioo (Finset.univ.sup' h_ne a) (Finset.univ.inf' h_ne b) =
      ⋂ i : Fin n, Set.Ioo (a i) (b i) := by
    ext ω
    simp only [Set.mem_Ioo, Finset.sup'_lt_iff, Finset.lt_inf'_iff, Finset.mem_univ,
      forall_true_left, Set.mem_iInter, forall_and]
  refine ⟨hIoo, isHierarchicalBandGap_of_forall_abs_gt_two hn hgap fun ω hω i ↦ ?_⟩
  rw [hIoo, Set.mem_iInter] at hω
  exact ht i ω (hω i)

/-! ### 5. Pointwise Unit-Cell Stop-Band Corollaries and Non-Necessity Witnesses -/

/-- Pointwise unit-cell hyperbolicity criterion: if $0 < n$, $|q(j + 1)| \ge 2$ for every
$j \in \mathrm{Fin}\,n$, and $|q(j_0 + 1)| > 2$ for at least one index $j_0$, then the forward
unit-cell transfer product satisfies $|\mathrm{tr}(T(q(1)) \cdots T(q(n)))| > 2$. -/
theorem abs_trace_unitForwardProd_gt_two_of_exists {n : ℕ} (hn : 0 < n) {q : ℤ → ℝ}
    (hq_le : ∀ j : Fin n, 2 ≤ |q ((j : ℕ) + 1)|)
    (hq_lt : ∃ j : Fin n, 2 < |q ((j : ℕ) + 1)|) :
    2 < |(JacobiOperator.unitForwardProd q n).trace| := by
  rw [JacobiOperator.unitForwardProd_def]
  exact abs_trace_symplecticTransferProd_gt_two_of_exists hn hq_le hq_lt

/-- Pointwise strict unit-cell hyperbolicity criterion: if $0 < n$ and $|q(j + 1)| > 2$ for all
$j \in \mathrm{Fin}\,n$, then $|\mathrm{tr}(T(q(1)) \cdots T(q(n)))| > 2$. -/
theorem abs_trace_unitForwardProd_gt_two {n : ℕ} (hn : 0 < n) {q : ℤ → ℝ}
    (hgt : ∀ j : Fin n, 2 < |q ((j : ℕ) + 1)|) :
    2 < |(JacobiOperator.unitForwardProd q n).trace| := by
  rw [JacobiOperator.unitForwardProd_def]
  exact abs_trace_symplecticTransferProd_gt_two hn hgt

/-- Sharp pointwise stop-band criterion excluding Floquet–Bloch modes: if $0 < n$, $q$ is
$n$-periodic, $|q(j + 1)| \ge 2$ on the fundamental cell, and $|q(j_0 + 1)| > 2$ at some site, then
no Floquet–Bloch mode exists at any quasimomentum $k \in \mathbb{R}$. -/
theorem not_exists_isBlochMode_of_exists_two_lt_abs {n : ℕ} (hn : 0 < n) {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) (hq_le : ∀ j : Fin n, 2 ≤ |q ((j : ℕ) + 1)|)
    (hq_lt : ∃ j : Fin n, 2 < |q ((j : ℕ) + 1)|) (k : ℝ) :
    ¬∃ g : ℤ → ℂ, JacobiOperator.IsBlochMode q n k g := fun hex ↦
  not_lt_of_ge ((JacobiOperator.exists_real_isBlochMode_iff_abs_trace_le_two hn hq).mp ⟨k, hex⟩)
    (abs_trace_unitForwardProd_gt_two_of_exists hn hq_le hq_lt)

/-- Pointwise stop-band criterion excluding Floquet–Bloch modes when $|q(j + 1)| > 2$ across the
entire fundamental cell $\{1, \dots, n\}$. -/
theorem not_exists_isBlochMode_of_forall_two_lt_abs {n : ℕ} (hn : 0 < n) {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) (hgt : ∀ j : Fin n, 2 < |q ((j : ℕ) + 1)|) (k : ℝ) :
    ¬∃ g : ℤ → ℂ, JacobiOperator.IsBlochMode q n k g :=
  not_exists_isBlochMode_of_exists_two_lt_abs hn hq (fun j ↦ (hgt j).le)
    ⟨⟨0, hn⟩, hgt ⟨0, hn⟩⟩ k

/-- Sharp pointwise stop-band vanishing for bounded real solutions under $|q(j + 1)| \ge 2$ on the
unit cell and $|q(j_0 + 1)| > 2$ at some site. -/
theorem eq_zero_of_bdd_of_exists_two_lt_abs {n : ℕ} (hn : 0 < n) {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) (hq_le : ∀ j : Fin n, 2 ≤ |q ((j : ℕ) + 1)|)
    (hq_lt : ∃ j : Fin n, 2 < |q ((j : ℕ) + 1)|) {g : ℤ → ℝ}
    (hg : JacobiOperator.IsUnitDiffSolution q g)
    (hbdd : Bornology.IsBounded (Set.range g)) (i : ℤ) :
    g i = 0 :=
  JacobiOperator.eq_zero_of_isUnitDiffSolution_of_bdd_of_abs_trace_gt_two hq
    (abs_trace_unitForwardProd_gt_two_of_exists hn hq_le hq_lt) hg hbdd i

/-- Sharp pointwise stop-band vanishing for bounded complex solutions under $|q(j + 1)| \ge 2$ on
the unit cell and $|q(j_0 + 1)| > 2$ at some site. -/
theorem eq_zero_of_complex_bdd_of_exists_two_lt_abs {n : ℕ} (hn : 0 < n) {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) (hq_le : ∀ j : Fin n, 2 ≤ |q ((j : ℕ) + 1)|)
    (hq_lt : ∃ j : Fin n, 2 < |q ((j : ℕ) + 1)|) {g : ℤ → ℂ}
    (hg : JacobiOperator.IsComplexUnitDiffSolution q g)
    (hbdd : Bornology.IsBounded (Set.range g)) (i : ℤ) :
    g i = 0 :=
  JacobiOperator.eq_zero_of_isComplexUnitDiffSolution_of_bdd_of_abs_trace_gt_two hq
    (abs_trace_unitForwardProd_gt_two_of_exists hn hq_le hq_lt) hg hbdd i

/-- Pointwise stop-band vanishing for bounded real solutions when $|q(j + 1)| > 2$ across the
entire fundamental cell $\{1, \dots, n\}$. -/
theorem eq_zero_of_bdd_of_forall_two_lt_abs {n : ℕ} (hn : 0 < n) {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) (hgt : ∀ j : Fin n, 2 < |q ((j : ℕ) + 1)|) {g : ℤ → ℝ}
    (hg : JacobiOperator.IsUnitDiffSolution q g)
    (hbdd : Bornology.IsBounded (Set.range g)) (i : ℤ) :
    g i = 0 :=
  eq_zero_of_bdd_of_exists_two_lt_abs hn hq (fun j ↦ (hgt j).le) ⟨⟨0, hn⟩, hgt ⟨0, hn⟩⟩ hg hbdd i

/-- Pointwise stop-band vanishing for bounded complex solutions when $|q(j + 1)| > 2$ across the
entire fundamental cell $\{1, \dots, n\}$. -/
theorem eq_zero_of_complex_bdd_of_forall_two_lt_abs {n : ℕ} (hn : 0 < n) {q : ℤ → ℝ}
    (hq : Function.Periodic q (n : ℤ)) (hgt : ∀ j : Fin n, 2 < |q ((j : ℕ) + 1)|) {g : ℤ → ℂ}
    (hg : JacobiOperator.IsComplexUnitDiffSolution q g)
    (hbdd : Bornology.IsBounded (Set.range g)) (i : ℤ) :
    g i = 0 :=
  eq_zero_of_complex_bdd_of_exists_two_lt_abs hn hq (fun j ↦ (hgt j).le)
    ⟨⟨0, hn⟩, hgt ⟨0, hn⟩⟩ hg hbdd i

/-- Matrix-level non-necessity witness: at $n = 2$, $t = (1, 5)$ fails $\forall i,\, 2 < |t_i|$
(since $|t_0| = 1 \le 2$), yet $|\mathrm{tr}(T(1) T(5))| = 3 > 2$. -/
theorem exists_not_forall_two_lt_abs_and_abs_trace_gt_two :
    ∃ t : Fin 2 → ℝ, ¬(∀ i, 2 < |t i|) ∧ 2 < |(Matrix.symplecticTransferProd t).trace| := by
  refine ⟨![1, 5], ?_, ?_⟩
  · intro hall; have h0 := hall 0; norm_num at h0
  · have htr : (Matrix.symplecticTransferProd ![(1 : ℝ), 5]).trace = 3 := by
      rw [Matrix.symplecticTransferProd_cons, Matrix.symplecticTransferProd_one]
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [htr]; norm_num

/-- **Sufficiency without necessity for periodic stop bands**: there exists a $2$-periodic modulated
difference equation whose first site lies in its single-site pass band ($|t_1(\omega)| = 1 \le 2$),
while the combined unit cell has $|\mathrm{tr}(\prod_{i=1}^2 T_i)| = 3 > 2$, so no Floquet–Bloch
mode exists at any real quasimomentum and every bounded real solution on $\mathbb{Z}$ vanishes
identically. -/
theorem not_necessary_all_sites_gt_two_for_stop_band :
    ∃ (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ),
      Function.Periodic V ((2 : ℕ) : ℤ) ∧
        Function.Periodic (fun i ↦ F i ω) ((2 : ℕ) : ℤ) ∧
        |siteParam V F ω 1| ≤ 2 ∧
        2 < |(unitCellForwardProd V F ω 2).trace| ∧
        (¬∃ k : ℝ, ∃ g : ℤ → ℂ, IsModulatedBlochMode V F ω 2 k g) ∧
        (∀ g : ℤ → ℝ, IsModulatedDiffSolution V F ω g →
          Bornology.IsBounded (Set.range g) → ∀ i : ℤ, g i = 0) := by
  let V : ℤ → ℝ := fun i ↦ if i % 2 = 1 then 1 else 5
  let F : ℤ → ℝ → ℝ := fun _ _ ↦ 0
  have hV : Function.Periodic V ((2 : ℕ) : ℤ) := by
    intro i
    change (if (i + 2) % 2 = 1 then (1 : ℝ) else 5) = if i % 2 = 1 then 1 else 5
    have hmod : (i + 2) % 2 = i % 2 := by omega
    rw [hmod]
  have hF : Function.Periodic (fun i ↦ F i 0) ((2 : ℕ) : ℤ) := fun _ ↦ rfl
  have hs1 : siteParam V F 0 1 = 1 := by
    rw [siteParam_apply]
    change (if (1 : ℤ) % 2 = 1 then (1 : ℝ) else 5) - 0 = 1
    norm_num
  have hs2 : siteParam V F 0 2 = 5 := by
    rw [siteParam_apply]
    change (if (2 : ℤ) % 2 = 1 then (1 : ℝ) else 5) - 0 = 5
    norm_num
  have htr : 2 < |(unitCellForwardProd V F 0 2).trace| := by
    rw [unitCellForwardProd_def, Matrix.symplecticTransferProd_cons,
      Matrix.symplecticTransferProd_one]
    have hj0 : siteParam V F 0 (((0 : Fin 2) : ℕ) + 1) = 1 := hs1
    have hj1 : siteParam V F 0 (((1 : Fin 2) : ℕ) + 1) = 5 := hs2
    rw [hj0, Fin.succ_zero_eq_one, hj1]
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.symplecticTransfer_apply_zero_zero, Matrix.symplecticTransfer_apply_zero_one,
      Matrix.symplecticTransfer_apply_one_zero, Matrix.symplecticTransfer_apply_one_one]
    norm_num
  refine ⟨V, F, 0, hV, hF, ?_, htr,
    (not_exists_isModulatedBlochMode_iff_gt_two (by decide) hV hF).mpr htr,
    fun g hg hbdd i ↦ eq_zero_of_isModulatedDiffSolution_of_bdd_of_stop_band hV hF htr hg hbdd i⟩
  rw [hs1]
  norm_num

end Papers.arxiv_2401_06689
