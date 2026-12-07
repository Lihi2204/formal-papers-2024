module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runzhong Wang, Yunhao Zhang, Ziao Guo,
   Tianyi Chen, Xiaokang Yang, Junchi Yan, "LinSATNet: The Positive Linear Satisfiability Neural
   Networks", arXiv:2407.13917 (v1), https://arxiv.org/abs/2407.13917, DOI:
   https://doi.org/10.5555/3618408.3619931. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13917.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LinSATNet: KL-Divergence Step Identities and Pinsker Bounds for Sinkhorn

This module formalizes Sason's KL-divergence upper bound, the initial KL divergence bound
(Lemma 3.3), Pinsker's inequality for finite marginal vectors, positivity invariants, and the
repaired multi-set step-difference and telescoping identities (Lemma 3.4) from Wang, Zhang, Guo,
Chen, Yang, and Yan, *"LinSATNet: The Positive Linear Satisfiability Neural Networks"*
(`arXiv:2407.13917v1`). Iteration complexity rates are proved in
`Papers/arxiv_2407_13917/ConvergenceRates.lean`.

All definitions and proofs are carried out under standard Lean axioms.

## Main declarations

- **Sason's KL upper bound**:
  `Papers.arxiv_2407_13917.vecKLDiv_le_log_one_add_sq_div`,
  `Papers.arxiv_2407_13917.vecKLDiv_le_log_one_add_two_div`.
- **Initial KL divergence bound (Lemma 3.3)**:
  `Papers.arxiv_2407_13917.matrixKLDiv_initPlan_le`,
  `Papers.arxiv_2407_13917.matrixKLDiv_initPlan_le_of_pos`.
- **Pinsker's inequality for finite marginal vectors**:
  `Papers.arxiv_2407_13917.three_mul_sq_sub_one_le`,
  `Papers.arxiv_2407_13917.vecKLDiv_nonneg_of_supp`,
  `Papers.arxiv_2407_13917.marginalL1Error_sq_le_two_mul_totalMass_mul_vecKLDiv`,
  `Papers.arxiv_2407_13917.marginalL1Error_sq_le_two_mul_vecKLDiv`.
- **Positivity invariants and repaired step-difference identities (Lemma 3.4)**:
  `Papers.arxiv_2407_13917.multiSinkhornSeq_pos_of_feasible`,
  `Papers.arxiv_2407_13917.multiSinkhornHalfSeq_pos_of_feasible`,
  `Papers.arxiv_2407_13917.sum_col_multiSinkhornSeq_of_feasible`,
  `Papers.arxiv_2407_13917.multiSinkhornSeq_le_one_of_feasible`,
  `Papers.arxiv_2407_13917.matrixKLDiv_multiSinkhornSeq_nonneg_of_pos`,
  `Papers.arxiv_2407_13917.matrixKLDiv_multiSinkhornSeq_nonneg_of_same_support`,
  `Papers.arxiv_2407_13917.matrixKLDiv_multiSinkhornSeq_nonneg_of_feasible`,
  `Papers.arxiv_2407_13917.matrixKLDiv_sub_halfSeq`,
  `Papers.arxiv_2407_13917.matrixKLDiv_sub_halfSeq_of_same_support`,
  `Papers.arxiv_2407_13917.matrixKLDiv_sub_halfSeq_of_feasible`,
  `Papers.arxiv_2407_13917.matrixKLDiv_halfSeq_sub_succ`,
  `Papers.arxiv_2407_13917.matrixKLDiv_telescoping_with_switch`,
  `Papers.arxiv_2407_13917.matrixKLDiv_telescoping_of_const_U`,
  `Papers.arxiv_2407_13917.matrixKLDiv_halfSeq_sub_succ_of_const_U`,
  `Papers.arxiv_2407_13917.unweightedKLDiv`,
  `Papers.arxiv_2407_13917.unweightedKLDiv_telescoping_le_of_binary`.

## Source correspondence

- `example_paper.tex` (`arXiv:2407.13917v1`):
  - Section 3.2 & Appendix B, Lemma 3.3, Eqs. (26)–(27):
    `vecKLDiv_le_log_one_add_sq_div`, `vecKLDiv_le_log_one_add_two_div`,
    `matrixKLDiv_initPlan_le`, `matrixKLDiv_initPlan_le_of_pos`.
  - Section 3.2 & Appendix B, Lemma 3.4, Eqs. (31)–(34):
    `matrixKLDiv_sub_halfSeq`, `matrixKLDiv_sub_halfSeq_of_feasible`,
    `matrixKLDiv_halfSeq_sub_succ`, `matrixKLDiv_telescoping_with_switch`,
    `matrixKLDiv_halfSeq_sub_succ_of_const_U`.
  - Section 3.2, Corollary 3.5:
    `marginalL1Error_sq_le_two_mul_totalMass_mul_vecKLDiv`,
    `marginalL1Error_sq_le_two_mul_vecKLDiv`.
  - Appendix C, Section C.1 (line 859, `u_{η,j} = 0` zero-skipping & binary weights):
    `sum_col_multiSinkhornSeq_of_feasible`, `unweightedKLDiv_telescoping_le_of_binary`.

## Formalization Notes

- **Section 3.2, Lemma 3.4 (`example_paper.tex:330–336`) and Appendix B (Eq. 32,
  `example_paper.tex:801`)**: The column-step identity is stated with
  $\eta' = ((t + 1) \bmod k) + 1$ in the second matrix divergence term,
  $D(\mathbf{Z}, \mathbf{\Gamma}^{\prime(t)}, \eta) - D(\mathbf{Z}, \mathbf{\Gamma}^{(t+1)}, \eta')
  = D_{\mathrm{KL}}(\pi_{\mathbf{u}_\eta} \,\|\, \pi_{\mathbf{u}_\eta^{(t)}})$,
  and telescoped across $t$ without switching terms (Appendix B, Eq. 34). When
  $\mathbf{u}_{\eta'} \neq \mathbf{u}_\eta$, the left-hand side differs from
  $D_{\mathrm{KL}}(\pi_{\mathbf{u}_\eta} \,\|\, \pi_{\mathbf{u}_\eta^{(t)}})$ by the switching term
  $D(\mathbf{Z}, \mathbf{\Gamma}^{(t+1)}, \eta) - D(\mathbf{Z}, \mathbf{\Gamma}^{(t+1)}, \eta')$
  (for example, with $k = 2$, $\mathbf{Z} = I_2$, $\mathbf{S}$ all-ones,
  $\mathbf{u}_1 = \mathbf{v}_1 = (1, 2)$, and $\mathbf{u}_2 = \mathbf{v}_2 = (2, 1)$ at $t = 0$,
  the left-hand side is $-\frac{1}{3}\log 2$ while the right-hand side is $0$). Here
  `matrixKLDiv_halfSeq_sub_succ` states the identity with $\eta$ on both terms,
  `matrixKLDiv_telescoping_with_switch` records the exact switching terms, and
  `ConvergenceRates.lean` establishes convergence both for scale-invariant marginal sets (where
  switching terms vanish) and for binary column weights $u_{\eta, j} \in \{0, c\}$ via
  `unweightedKLDiv_telescoping_le_of_binary`.
- **Section 3.2 & Appendix C.1 (`example_paper.tex:859`)**: Because both `singleRowStep` and
  `singleColStep` leave columns with $u_{\eta, j} = 0$ unchanged, every iterate
  $\mathbf{\Gamma}^{(t)}$ unconditionally preserves $\mathbf{\Gamma}^{(t)} \in [0, 1]^{m \times n}$,
  column-stochasticity $\sum_i \Gamma_{i,j}^{(t)} = 1$, and
  $D(\mathbf{Z}, \mathbf{\Gamma}^{(t)}, \eta) \ge 0$ for all nonnegative feasible inputs
  (`sum_col_multiSinkhornSeq_of_feasible`, `matrixKLDiv_multiSinkhornSeq_nonneg_of_feasible`).
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2407_13917

private lemma feasible_nonneg {m n k : ℕ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : IsFeasiblePlan U V Z) (i : Fin m) (j : Fin n) :
    0 ≤ Z i j :=
  ((isFeasiblePlan_iff U V Z).mp hZ).1 i j

private lemma feasible_colSum {m n k : ℕ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : IsFeasiblePlan U V Z) (j : Fin n) :
    ∑ i, Z i j = 1 :=
  ((isFeasiblePlan_iff U V Z).mp hZ).2.1 j

private lemma feasible_rowMarginal {m n k : ℕ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : IsFeasiblePlan U V Z) (η : Fin k) (i : Fin m) :
    ∑ j, Z i j * U η j = V η i :=
  ((isFeasiblePlan_iff U V Z).mp hZ).2.2 η i

private lemma feasible_balanced {m n k : ℕ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : IsFeasiblePlan U V Z) (η : Fin k) :
    totalMass (V η) = totalMass (U η) :=
  (isBalancedMarginals_iff U V).mp hZ.balanced η

private lemma totalMass_normProb_eq_one {r : ℕ} {w : Fin r → ℝ} (hw : totalMass w ≠ 0) :
    totalMass (normProb w) = 1 := by
  rw [totalMass_apply]
  exact sum_normProb_eq_one hw

/-! ### Sason's KL Upper Bound -/

section SasonBound

/-- Sason's quadratic KL upper bound: for normalized nonnegative vectors `p, q` with
`supp(p) ⊆ supp(q)` and positive minimum `qMin` on `supp(q)`,
`vecKLDiv p q ≤ log (1 + ∑ i, (p i - q i)^2 / qMin)`. -/
theorem vecKLDiv_le_log_one_add_sq_div {r : ℕ} {p q : Fin r → ℝ} {qMin : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp_sum : totalMass p = 1)
    (hq : ∀ i, 0 ≤ q i) (hq_sum : totalMass q = 1)
    (hsupp : ∀ i, 0 < p i → 0 < q i)
    (hqMin_pos : 0 < qMin) (hqMin : ∀ i, 0 < q i → qMin ≤ q i) :
    vecKLDiv p q ≤ Real.log (1 + (∑ i, (p i - q i) ^ 2) / qMin) := by
  classical
  let term : Fin r → ℝ := fun i ↦ if 0 < p i then p i ^ 2 / q i else 0
  let A : ℝ := ∑ i, term i
  have h1_le_A : 1 ≤ A := by
    have hpt : ∀ i, 2 * p i - q i ≤ term i := fun i ↦ by
      dsimp only [term]
      split_ifs with hpi
      · have hqi : 0 < q i := hsupp i hpi
        rw [le_div_iff₀ hqi]
        nlinarith [sq_nonneg (p i - q i)]
      · have hpi0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp i)
        linarith [hq i]
    have hsum : ∑ i, (2 * p i - q i) ≤ A := Finset.sum_le_sum fun i _ ↦ hpt i
    have hlin : ∑ i, (2 * p i - q i) = 2 * totalMass p - totalMass q := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, totalMass_apply]
    linarith [hlin, hp_sum, hq_sum]
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one h1_le_A
  have hA_sub_le : A - 1 ≤ (∑ i, (p i - q i) ^ 2) / qMin := by
    have hpt : ∀ i, term i - 2 * p i + q i ≤ (p i - q i) ^ 2 / qMin := fun i ↦ by
      dsimp only [term]
      split_ifs with hpi
      · have hqi : 0 < q i := hsupp i hpi
        have hid : p i ^ 2 / q i - 2 * p i + q i = (p i - q i) ^ 2 / q i := by
          field_simp [hqi.ne']
          ring
        rw [hid]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hqMin_pos (hqMin i hqi)
      · have hpi0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp i)
        rw [hpi0]
        simp only [mul_zero, sub_zero, zero_add, zero_sub, neg_sq]
        rcases (hq i).eq_or_lt with hqi0 | hqi_pos
        · simp [← hqi0]
        · have hq_ge : qMin ≤ q i := hqMin i hqi_pos
          rw [le_div_iff₀ hqMin_pos]
          nlinarith
    have hsum : ∑ i, (term i - 2 * p i + q i) ≤ ∑ i, (p i - q i) ^ 2 / qMin :=
      Finset.sum_le_sum fun i _ ↦ hpt i
    have hlin : ∑ i, (term i - 2 * p i + q i) = A - 2 * totalMass p + totalMass q := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        totalMass_apply, A]
    rw [← Finset.sum_div] at hsum
    linarith [hlin, hp_sum, hq_sum]
  have hkl_le_logA : vecKLDiv p q ≤ Real.log A := by
    have hpt : ∀ i, p i * Real.log (p i / q i) - p i * Real.log A ≤ term i / A - p i := fun i ↦ by
      dsimp only [term]
      split_ifs with hpi
      · have hqi : 0 < q i := hsupp i hpi
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpi (mul_pos hA_pos hqi))
        have hlog_eq : Real.log (p i / (A * q i)) = Real.log (p i / q i) - Real.log A := by
          have hrew : p i / (A * q i) = (p i / q i) / A := by
            field_simp [hA_pos.ne', hqi.ne']
          rw [hrew, Real.log_div (div_pos hpi hqi).ne' hA_pos.ne']
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpi.le
        have hrhs : p i * (p i / (A * q i) - 1) = (p i ^ 2 / q i) / A - p i := by
          field_simp [hA_pos.ne', hqi.ne']
        linarith
      · have hpi0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp i)
        simp [hpi0]
    have hsum : ∑ i, (p i * Real.log (p i / q i) - p i * Real.log A) ≤
        ∑ i, (term i / A - p i) := Finset.sum_le_sum fun i _ ↦ hpt i
    have hlhs : ∑ i, (p i * Real.log (p i / q i) - p i * Real.log A) =
        vecKLDiv p q - totalMass p * Real.log A := by
      rw [Finset.sum_sub_distrib, ← vecKLDiv_apply, ← Finset.sum_mul, ← totalMass_apply]
    have hrhs : ∑ i, (term i / A - p i) = A / A - totalMass p := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, totalMass_apply]
    rw [hlhs, hrhs, hp_sum, one_mul, div_self hA_pos.ne', sub_self] at hsum
    linarith
  exact hkl_le_logA.trans (Real.log_le_log hA_pos (by linarith))

/-- Sason's uniform KL upper bound: under the hypotheses of `vecKLDiv_le_log_one_add_sq_div`,
`vecKLDiv p q ≤ log (1 + 2 / qMin)`. -/
theorem vecKLDiv_le_log_one_add_two_div {r : ℕ} {p q : Fin r → ℝ} {qMin : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp_sum : totalMass p = 1)
    (hq : ∀ i, 0 ≤ q i) (hq_sum : totalMass q = 1)
    (hsupp : ∀ i, 0 < p i → 0 < q i)
    (hqMin_pos : 0 < qMin) (hqMin : ∀ i, 0 < q i → qMin ≤ q i) :
    vecKLDiv p q ≤ Real.log (1 + 2 / qMin) := by
  have hsq_le : ∑ i, (p i - q i) ^ 2 ≤ 2 := by
    have hpt : ∀ i, (p i - q i) ^ 2 ≤ p i + q i := fun i ↦ by
      have hpi1 : p i ≤ 1 := by
        rw [← hp_sum, totalMass_apply]
        exact Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ i)
      have hqi1 : q i ≤ 1 := by
        rw [← hq_sum, totalMass_apply]
        exact Finset.single_le_sum (fun j _ ↦ hq j) (Finset.mem_univ i)
      nlinarith [hp i, hq i]
    calc ∑ i, (p i - q i) ^ 2 ≤ ∑ i, (p i + q i) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = totalMass p + totalMass q := by
          rw [Finset.sum_add_distrib, ← totalMass_apply, ← totalMass_apply]
      _ = 2 := by linarith [hp_sum, hq_sum]
  have harg_pos : 0 < 1 + (∑ i, (p i - q i) ^ 2) / qMin := by
    have : 0 ≤ (∑ i, (p i - q i) ^ 2) / qMin :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hqMin_pos.le
    linarith
  exact (vecKLDiv_le_log_one_add_sq_div hp hp_sum hq hq_sum hsupp hqMin_pos hqMin).trans
    (Real.log_le_log harg_pos (by linarith [div_le_div_of_nonneg_right hsq_le hqMin_pos.le]))

end SasonBound

/-! ### Initial KL Divergence Bound (Lemma 3.3) -/

section InitialKLBound

/-- Initial matrix KL divergence upper bound: for any feasible plan `Z` supported within `S`,
`matrixKLDiv Z (initPlan S) (U η) ≤ log (1 + 2 * maxColSupport S / scoreRatio S)`. -/
theorem matrixKLDiv_initPlan_le {m n k : ℕ} [NeZero m] [NeZero n]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hU_pos : ∀ η, 0 < totalMass (U η))
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (η : Fin k) :
    matrixKLDiv Z (initPlan S) (U η) ≤
      Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) := by
  have hex : ∃ i j, 0 < S i j := by
    obtain ⟨i₀, hi₀⟩ := hS_col ⟨0, NeZero.pos n⟩
    exact ⟨i₀, ⟨0, NeZero.pos n⟩, hi₀⟩
  have hα_pos : 0 < scoreRatio S := scoreRatio_pos hex
  have hΔ_pos : (0 : ℝ) < (maxColSupport S : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_maxColSupport hS_col)
  let qMin : ℝ := scoreRatio S / (maxColSupport S : ℝ)
  have hqMin_pos : 0 < qMin := div_pos hα_pos hΔ_pos
  have hcol_kl : ∀ j : Fin n,
      vecKLDiv (fun i ↦ Z i j) (fun i ↦ initPlan S i j) ≤
        Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) := fun j ↦ by
    have hcol_ne : ∑ i, S i j ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hS_col j
      exact (lt_of_lt_of_le hi₀
        (Finset.single_le_sum (fun i _ ↦ hS i j) (Finset.mem_univ i₀))).ne'
    have hlog_eq : Real.log (1 + 2 / qMin) =
        Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) := by
      dsimp only [qMin]
      rw [div_div_eq_mul_div]
    rw [← hlog_eq]
    refine vecKLDiv_le_log_one_add_two_div
      (fun i ↦ feasible_nonneg hZ i j)
      (by rw [totalMass_apply]; exact feasible_colSum hZ j)
      (fun i ↦ initPlan_nonneg hS i j)
      (by rw [totalMass_apply]; exact sum_col_initPlan hcol_ne)
      (fun i hZij ↦ initPlan_pos_of_pos hS (hsupp i j hZij))
      hqMin_pos
      (fun i hinit ↦ scoreRatio_div_maxColSupport_le_initPlan hS
        ((initPlan_pos_iff hS i j).mp hinit))
  rw [matrixKLDiv_eq_sum_normProb_vecKLDiv]
  calc ∑ j, normProb (U η) j * vecKLDiv (fun i ↦ Z i j) (fun i ↦ initPlan S i j)
      ≤ ∑ j, normProb (U η) j * Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hcol_kl j) (normProb_nonneg (hU η) j)
    _ = (∑ j, normProb (U η) j) * Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) := by
        rw [← Finset.sum_mul]
    _ = Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) := by
        rw [sum_normProb_eq_one (hU_pos η).ne', one_mul]

/-- Specialization of `matrixKLDiv_initPlan_le` to an entrywise strictly positive score
matrix `S`. -/
theorem matrixKLDiv_initPlan_le_of_pos {m n k : ℕ} [NeZero m] [NeZero n]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hU_pos : ∀ η, 0 < totalMass (U η))
    (hZ : IsFeasiblePlan U V Z) (η : Fin k) :
    matrixKLDiv Z (initPlan S) (U η) ≤
      Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) :=
  matrixKLDiv_initPlan_le (fun i j ↦ (hS i j).le)
    (fun j ↦ ⟨⟨0, NeZero.pos m⟩, hS _ j⟩) hU hU_pos hZ (fun i j _ ↦ hS i j) η

end InitialKLBound

/-! ### Pinsker's Inequality for Finite Marginal Vectors -/

section PinskerInequality

private lemma hasDerivAt_pinskerAux1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ (2 * t + 4) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2)
      ((4 * x + 4) * Real.log x - 8 * x + 8) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t + 4) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).fun_add (hasDerivAt_const x 4)
  have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hx.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.log t - t + 1) (Real.log x) x := by
    have hsub := (hmul.fun_sub (hasDerivAt_id x)).fun_add (hasDerivAt_const x 1)
    have hval : 1 * Real.log x + x * x⁻¹ - 1 + 0 = Real.log x := by
      rw [one_mul, mul_inv_cancel₀ hx.ne', add_sub_cancel_right, add_zero]
    rwa [hval] at hsub
  have hsq : HasDerivAt (fun t : ℝ ↦ 3 * (t - 1) ^ 2) (6 * (x - 1)) x := by
    have hbase : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := by
      simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x 1)
    have hcmul := (hbase.pow 2).const_mul (3 : ℝ)
    convert hcmul using 1
    ring
  have htot := (h1.fun_mul h2).fun_sub hsq
  have hd : 2 * (x * Real.log x - x + 1) + (2 * x + 4) * Real.log x - 6 * (x - 1) =
      (4 * x + 4) * Real.log x - 8 * x + 8 := by ring
  rwa [hd] at htot

private lemma hasDerivAt_pinskerAux2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ (4 * t + 4) * Real.log t - 8 * t + 8)
      (4 * (Real.log x - 1 + x⁻¹)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t + 4) 4 x := by
    simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).fun_add (hasDerivAt_const x 4)
  have hprod := h1.fun_mul (Real.hasDerivAt_log hx.ne')
  have hlin : HasDerivAt (fun t : ℝ ↦ -8 * t + 8) (-8) x := by
    simpa using ((hasDerivAt_id x).const_mul (-8 : ℝ)).fun_add (hasDerivAt_const x 8)
  have htot := hprod.fun_add hlin
  have hfn : (fun t ↦ (4 * t + 4) * Real.log t + (-8 * t + 8)) =
      fun t ↦ (4 * t + 4) * Real.log t - 8 * t + 8 := funext fun t ↦ by ring
  have hd : 4 * Real.log x + (4 * x + 4) * x⁻¹ + -8 = 4 * (Real.log x - 1 + x⁻¹) := by
    field_simp [hx.ne']
    ring
  rw [hfn, hd] at htot
  exact htot

/-- Elementary rational-logarithmic inequality underlying Pinsker's inequality: for all `x > 0`,
`3 * (x - 1) ^ 2 ≤ (2 * x + 4) * (x * Real.log x - x + 1)`. -/
theorem three_mul_sq_sub_one_le {x : ℝ} (hx : 0 < x) :
    3 * (x - 1) ^ 2 ≤ (2 * x + 4) * (x * Real.log x - x + 1) := by
  let f : ℝ → ℝ := fun t ↦ (2 * t + 4) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2
  let g : ℝ → ℝ := fun t ↦ (4 * t + 4) * Real.log t - 8 * t + 8
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) continuousOn_const
    · refine ContinuousOn.mul ?_ (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt ht)
      exact (continuous_const.mul continuous_id |>.add continuous_const).continuousOn
    · exact (continuous_const.mul continuous_id).continuousOn
  have hg_mono : MonotoneOn g (Set.Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hg_cont
      (fun t ht ↦ by rw [interior_Ioi] at ht; exact (hasDerivAt_pinskerAux2 ht).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
        rw [Real.log_inv] at hlog
        linarith)
  have hg1 : g 1 = 0 := by simp [g]
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul ?_ ?_
      · exact (continuous_const.mul continuous_id |>.add continuous_const).continuousOn
      · refine ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_id) continuousOn_const
        exact continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt ht)
    · exact (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn
  have hf1 : f 1 = 0 := by simp [f]
  have h0_le_fx : 0 ≤ f x := by
    rcases le_total 1 x with h1x | hx1
    · have hf_mono : MonotoneOn f (Set.Ici 1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
          (hf_cont.mono fun t ht ↦ lt_of_lt_of_le zero_lt_one ht)
          (fun t ht ↦ by
            rw [interior_Ici] at ht
            exact (hasDerivAt_pinskerAux1 (lt_trans zero_lt_one ht)).hasDerivWithinAt)
          (fun t ht ↦ by
            rw [interior_Ici] at ht; rw [← hg1]
            exact hg_mono zero_lt_one (lt_trans zero_lt_one ht) ht.le)
      rw [← hf1]
      exact hf_mono (le_refl 1) h1x h1x
    · have hf_anti : AntitoneOn f (Set.Ioc 0 1) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
          (hf_cont.mono fun t ht ↦ ht.1)
          (fun t ht ↦ by
            rw [interior_Ioc] at ht
            exact (hasDerivAt_pinskerAux1 ht.1).hasDerivWithinAt)
          (fun t ht ↦ by
            rw [interior_Ioc] at ht; rw [← hg1]
            exact hg_mono ht.1 zero_lt_one ht.2.le)
      rw [← hf1]
      exact hf_anti ⟨hx, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  dsimp only [f] at h0_le_fx
  linarith

private lemma single_klTerm_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - a + b := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hneg : -(Real.log (b / a)) = Real.log (a / b) := by rw [← Real.log_inv, inv_div]
  have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) ha.le
  rw [hneg] at hmul
  have hrhs : a * -(b / a - 1) = a - b := by
    field_simp [ha.ne']
    ring
  linarith

/-- Nonnegativity of `vecKLDiv p q` for nonnegative vectors `p, q` of equal total mass whenever
`supp(p) ⊆ supp(q)`. -/
theorem vecKLDiv_nonneg_of_supp {r : ℕ} {p q : Fin r → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hsupp : ∀ i, 0 < p i → 0 < q i)
    (hmass : totalMass p = totalMass q) : 0 ≤ vecKLDiv p q := by
  have hterm : ∀ i : Fin r, p i - q i ≤ p i * Real.log (p i / q i) := fun i ↦ by
    rcases (hp i).eq_or_lt with h0 | hpos
    · simp [← h0, hq i]
    · linarith [single_klTerm_nonneg hpos (hsupp i hpos)]
  have hsum : ∑ i, (p i - q i) ≤ vecKLDiv p q := by
    rw [vecKLDiv_apply]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  rw [Finset.sum_sub_distrib, ← totalMass_apply, ← totalMass_apply, hmass, sub_self] at hsum
  exact hsum

/-- Mass-weighted Pinsker inequality: for nonnegative vectors `p, q` of equal total mass with
`supp(p) ⊆ supp(q)`, `(marginalL1Error p q) ^ 2 ≤ 2 * totalMass p * vecKLDiv p q`. -/
theorem marginalL1Error_sq_le_two_mul_totalMass_mul_vecKLDiv {r : ℕ} {p q : Fin r → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hsupp : ∀ i, 0 < p i → 0 < q i)
    (hmass : totalMass p = totalMass q) :
    (marginalL1Error p q) ^ 2 ≤ 2 * totalMass p * vecKLDiv p q := by
  classical
  let klTerm : Fin r → ℝ := fun i ↦ if 0 < p i then p i * Real.log (p i / q i) - p i + q i else q i
  have hkl_nonneg : ∀ i, 0 ≤ klTerm i := fun i ↦ by
    dsimp only [klTerm]
    split_ifs with hpi
    · exact single_klTerm_nonneg hpi (hsupp i hpi)
    · exact hq i
  have hkl_sum : ∑ i, klTerm i = vecKLDiv p q := by
    have heq : ∀ i, klTerm i = p i * Real.log (p i / q i) - p i + q i := fun i ↦ by
      dsimp only [klTerm]
      split_ifs with hpi
      · rfl
      · have hpi0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp i)
        simp [hpi0]
    simp_rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← vecKLDiv_apply,
      ← totalMass_apply, hmass, sub_add_cancel]
  have hpt : ∀ i, |q i - p i| ^ 2 ≤ ((2 * p i + 4 * q i) / 3) * klTerm i := fun i ↦ by
    rw [sq_abs]
    dsimp only [klTerm]
    split_ifs with hpi
    · have hqi : 0 < q i := hsupp i hpi
      have hcalc := three_mul_sq_sub_one_le (div_pos hpi hqi)
      have hmul := mul_le_mul_of_nonneg_left hcalc (sq_nonneg (q i))
      have hlhs : q i ^ 2 * (3 * (p i / q i - 1) ^ 2) = 3 * (q i - p i) ^ 2 := by
        field_simp [hqi.ne']
        ring
      have hrhs : q i ^ 2 * ((2 * (p i / q i) + 4) * ((p i / q i) * Real.log (p i / q i) -
          (p i / q i) + 1)) =
          (2 * p i + 4 * q i) * (p i * Real.log (p i / q i) - p i + q i) := by
        field_simp [hqi.ne']
      linarith
    · have hpi0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp i)
      rw [hpi0]
      nlinarith [sq_nonneg (q i)]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun i ↦ (2 * p i + 4 * q i) / 3) (g := klTerm) (r := fun i ↦ |q i - p i|)
    (fun i _ ↦ by linarith [hp i, hq i]) (fun i _ ↦ hkl_nonneg i) (fun i _ ↦ hpt i)
  have hf_sum : ∑ i, (2 * p i + 4 * q i) / 3 = 2 * totalMass p := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← totalMass_apply, ← totalMass_apply, hmass]
    ring
  rw [← marginalL1Error_apply, hf_sum, hkl_sum] at hcs
  exact hcs

/-- Probability-vector Pinsker inequality: for normalized nonnegative vectors `p, q` with
`supp(p) ⊆ supp(q)`, `(marginalL1Error p q) ^ 2 ≤ 2 * vecKLDiv p q`. -/
theorem marginalL1Error_sq_le_two_mul_vecKLDiv {r : ℕ} {p q : Fin r → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp_sum : totalMass p = 1)
    (hq : ∀ i, 0 ≤ q i) (hq_sum : totalMass q = 1)
    (hsupp : ∀ i, 0 < p i → 0 < q i) :
    (marginalL1Error p q) ^ 2 ≤ 2 * vecKLDiv p q := by
  have h := marginalL1Error_sq_le_two_mul_totalMass_mul_vecKLDiv hp hq hsupp
    (hp_sum.trans hq_sum.symm)
  rwa [hp_sum, mul_one] at h

end PinskerInequality

/-! ### Positivity Invariants and Repaired Step-Difference Identities (Lemma 3.4) -/

section PositivityAndLemma34

private lemma exists_pos_of_totalMass_pos {r : ℕ} {w : Fin r → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < totalMass w) : ∃ i, 0 < w i := by
  by_contra h
  push Not at h
  have hsum : totalMass w = 0 := by
    rw [totalMass_apply]
    exact Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (hw i)
  linarith

private lemma singleRowStep_pos_of_nonneg_col {m n : ℕ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Γ : Matrix (Fin m) (Fin n) ℝ} (hΓ : ∀ i j, 0 < Γ i j)
    (hv : ∀ i, 0 < v i) (hu : ∀ j, 0 ≤ u j) (hu_pos : 0 < totalMass u)
    (i : Fin m) (j : Fin n) : 0 < singleRowStep v u Γ i j := by
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_totalMass_pos hu hu_pos
  have hden : 0 < ∑ j', Γ i j' * u j' :=
    lt_of_lt_of_le (mul_pos (hΓ i j₀) hj₀)
      (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hΓ i j').le (hu j')) (Finset.mem_univ j₀))
  rw [singleRowStep_apply]
  split_ifs with huj
  · exact hΓ i j
  · exact div_pos (mul_pos (hΓ i j) (hv i)) hden

private lemma multiSinkhornSeq_invariants_of_feasible {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) (t : ℕ) :
    (∀ i j, 0 ≤ multiSinkhornSeq S U V t i j) ∧
      (∀ j, ∑ i, multiSinkhornSeq S U V t i j = 1) ∧
      (∀ i j, 0 < Z i j → 0 < multiSinkhornSeq S U V t i j) := by
  induction t with
  | zero =>
    rw [multiSinkhornSeq_zero]
    refine ⟨fun i j ↦ initPlan_nonneg hS i j, fun j ↦ ?_, fun i j hZij ↦ ?_⟩
    · obtain ⟨i₀, hi₀⟩ := hS_col j
      exact sum_col_initPlan (lt_of_lt_of_le hi₀
        (Finset.single_le_sum (fun i _ ↦ hS i j) (Finset.mem_univ i₀))).ne'
    · exact initPlan_pos_of_pos hS (hsupp i j hZij)
  | succ t ih =>
    obtain ⟨hΓ_nn, hΓ_col, hΓ_pos⟩ := ih
    let η : Fin k := cyclicIdx k t
    let Γ : Matrix (Fin m) (Fin n) ℝ := multiSinkhornSeq S U V t
    let Γ' : Matrix (Fin m) (Fin n) ℝ := multiSinkhornHalfSeq S U V t
    have hΓ'_nn : ∀ i j, 0 ≤ Γ' i j := fun i j ↦ by
      rw [show Γ' = singleRowStep (V η) (U η) Γ from multiSinkhornHalfSeq_eq S U V t]
      exact singleRowStep_nonneg hΓ_nn (hV η) (hU η) i j
    have hΓ'_pos : ∀ i j, 0 < Z i j → 0 < Γ' i j := by
      intro i j hZij
      rw [show Γ' = singleRowStep (V η) (U η) Γ from multiSinkhornHalfSeq_eq S U V t,
        singleRowStep_apply]
      split_ifs with huj
      · exact hΓ_pos i j hZij
      · have hu_pos : 0 < U η j := lt_of_le_of_ne (hU η j) (Ne.symm huj)
        have hv_i : 0 < V η i := by
          rw [← feasible_rowMarginal hZ η i]
          exact lt_of_lt_of_le (mul_pos hZij hu_pos)
            (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (feasible_nonneg hZ i j') (hU η j'))
              (Finset.mem_univ j))
        have hden : 0 < ∑ j', Γ i j' * U η j' :=
          lt_of_lt_of_le (mul_pos (hΓ_pos i j hZij) hu_pos)
            (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hΓ_nn i j') (hU η j'))
              (Finset.mem_univ j))
        exact div_pos (mul_pos (hΓ_pos i j hZij) hv_i) hden
    rw [multiSinkhornSeq_succ_eq_half]
    refine ⟨fun i j ↦ singleColStep_nonneg hΓ'_nn (hU η) i j, fun j ↦ ?_, fun i j hZij ↦ ?_⟩
    · by_cases huj : U η j = 0
      · have hcol_eq : ∀ i, singleColStep (U η) Γ' i j = Γ i j := fun i ↦ by
          rw [singleColStep_apply_of_zero _ _ _ huj,
            show Γ' = singleRowStep (V η) (U η) Γ from multiSinkhornHalfSeq_eq S U V t,
            singleRowStep_apply_of_zero _ _ _ _ huj]
        exact (Finset.sum_congr rfl fun i _ ↦ hcol_eq i).trans (hΓ_col j)
      · have hu_pos : 0 < U η j := lt_of_le_of_ne (hU η j) (Ne.symm huj)
        have hex_i : ∃ i₀, 0 < Z i₀ j := by
          by_contra h
          push Not at h
          have hsum0 : ∑ i', Z i' j = 0 :=
            Finset.sum_eq_zero fun i' _ ↦ le_antisymm (h i') (feasible_nonneg hZ i' j)
          linarith [feasible_colSum hZ j]
        obtain ⟨i₀, hi₀⟩ := hex_i
        have hden : ∑ i', Γ' i' j * U η j ≠ 0 :=
          (lt_of_lt_of_le (mul_pos (hΓ'_pos i₀ j hi₀) hu_pos)
            (Finset.single_le_sum (fun i' _ ↦ mul_nonneg (hΓ'_nn i' j) hu_pos.le)
              (Finset.mem_univ i₀))).ne'
        exact sum_col_singleColStep huj hden
    · by_cases huj : U η j = 0
      · rw [singleColStep_apply_of_zero _ _ _ huj]
        exact hΓ'_pos i j hZij
      · have hu_pos : 0 < U η j := lt_of_le_of_ne (hU η j) (Ne.symm huj)
        have hden : 0 < ∑ i', Γ' i' j * U η j :=
          lt_of_lt_of_le (mul_pos (hΓ'_pos i j hZij) hu_pos)
            (Finset.single_le_sum (fun i' _ ↦ mul_nonneg (hΓ'_nn i' j) hu_pos.le)
              (Finset.mem_univ i))
        rw [singleColStep_apply_of_ne_zero _ _ _ huj]
        exact div_pos (mul_pos (hΓ'_pos i j hZij) hu_pos) hden

/-- Every full-step iterate `multiSinkhornSeq S U V t` is unconditionally column-stochastic
(`∑ i, Γ^{(t)}_{i,j} = 1`) for all nonnegative feasible inputs (`S, U, V ≥ 0`), even when
zero column weights `U η j = 0` vary across `η`. -/
theorem sum_col_multiSinkhornSeq_of_feasible {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (t : ℕ) (j : Fin n) :
    ∑ i, multiSinkhornSeq S U V t i j = 1 :=
  (multiSinkhornSeq_invariants_of_feasible hS hS_col hU hV hZ hsupp t).2.1 j

/-- Every entry of `multiSinkhornSeq S U V t` lies in `[0, 1]` for all nonnegative feasible
inputs (`S, U, V ≥ 0`). -/
theorem multiSinkhornSeq_le_one_of_feasible {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (t : ℕ) (i : Fin m) (j : Fin n) :
    multiSinkhornSeq S U V t i j ≤ 1 := by
  have hnn := multiSinkhornSeq_nonneg hS hU hV t
  have hcol := sum_col_multiSinkhornSeq_of_feasible hS hS_col hU hV hZ hsupp t j
  calc multiSinkhornSeq S U V t i j
      ≤ ∑ i', multiSinkhornSeq S U V t i' j :=
        Finset.single_le_sum (fun i' _ ↦ hnn i' j) (Finset.mem_univ i)
    _ = 1 := hcol

/-- Every half-step iterate `multiSinkhornHalfSeq S U V t` preserves positivity on the support of
any feasible plan `Z` supported in `S`. -/
theorem multiSinkhornHalfSeq_pos_of_supp {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (t : ℕ) {i : Fin m} {j : Fin n} (hZij : 0 < Z i j) :
    0 < multiSinkhornHalfSeq S U V t i j := by
  obtain ⟨hΓ_nn, _, hΓ_pos⟩ := multiSinkhornSeq_invariants_of_feasible hS hS_col hU hV hZ hsupp t
  rw [multiSinkhornHalfSeq_eq, singleRowStep_apply]
  split_ifs with huj
  · exact hΓ_pos i j hZij
  · have hu_pos : 0 < U (cyclicIdx k t) j := lt_of_le_of_ne (hU _ j) (Ne.symm huj)
    have hv_i : 0 < V (cyclicIdx k t) i := by
      rw [← feasible_rowMarginal hZ (cyclicIdx k t) i]
      exact lt_of_lt_of_le (mul_pos hZij hu_pos)
        (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (feasible_nonneg hZ i j') (hU _ j'))
          (Finset.mem_univ j))
    have hden : 0 < ∑ j', multiSinkhornSeq S U V t i j' * U (cyclicIdx k t) j' :=
      lt_of_lt_of_le (mul_pos (hΓ_pos i j hZij) hu_pos)
        (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hΓ_nn i j') (hU _ j'))
          (Finset.mem_univ j))
    exact div_pos (mul_pos (hΓ_pos i j hZij) hv_i) hden

/-- Every full-step iterate `multiSinkhornSeq S U V t` preserves positivity on the support of any
feasible plan `Z` supported in `S`. -/
theorem multiSinkhornSeq_pos_of_supp {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (t : ℕ) {i : Fin m} {j : Fin n} (hZij : 0 < Z i j) :
    0 < multiSinkhornSeq S U V t i j :=
  (multiSinkhornSeq_invariants_of_feasible hS hS_col hU hV hZ hsupp t).2.2 i j hZij

/-- Every full-step iterate `multiSinkhornSeq S U V t` is entrywise strictly positive when `S` and
`V` are strictly positive, `U` is nonnegative, and a feasible plan `Z` exists. -/
theorem multiSinkhornSeq_pos_of_feasible {m n k : ℕ} [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 ≤ U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z)
    (t : ℕ) (i : Fin m) (j : Fin n) :
    0 < multiSinkhornSeq S U V t i j := by
  have hU_pos : ∀ η, 0 < totalMass (U η) := fun η ↦ by
    rw [← feasible_balanced hZ η]
    exact totalMass_pos (hV η)
  induction t generalizing i j with
  | zero =>
    rw [multiSinkhornSeq_zero]
    exact initPlan_pos hS i j
  | succ t ih =>
    rw [multiSinkhornSeq_succ]
    exact singleColStep_pos
      (singleRowStep_pos_of_nonneg_col ih (hV _) (hU _) (hU_pos _)) (hU _) i j

/-- Every half-step iterate `multiSinkhornHalfSeq S U V t` is entrywise strictly positive when `S`
and `V` are strictly positive, `U` is nonnegative, and a feasible plan `Z` exists. -/
theorem multiSinkhornHalfSeq_pos_of_feasible {m n k : ℕ} [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 ≤ U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z)
    (t : ℕ) (i : Fin m) (j : Fin n) :
    0 < multiSinkhornHalfSeq S U V t i j := by
  have hU_pos : ∀ η, 0 < totalMass (U η) := fun η ↦ by
    rw [← feasible_balanced hZ η]
    exact totalMass_pos (hV η)
  rw [multiSinkhornHalfSeq_eq]
  exact singleRowStep_pos_of_nonneg_col
    (multiSinkhornSeq_pos_of_feasible hS hU hV hZ t) (hV _) (hU _) (hU_pos _) i j

/-- Nonnegativity of `matrixKLDiv Z (multiSinkhornSeq S U V t) (U η)` for all nonnegative feasible
inputs (`S, U, V ≥ 0`) with support-compatible `Z`. -/
theorem matrixKLDiv_multiSinkhornSeq_nonneg_of_feasible {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (t : ℕ) (η : Fin k) :
    0 ≤ matrixKLDiv Z (multiSinkhornSeq S U V t) (U η) := by
  obtain ⟨hΓ_nn, hΓ_col, hΓ_pos⟩ :=
    multiSinkhornSeq_invariants_of_feasible hS hS_col hU hV hZ hsupp t
  rw [matrixKLDiv_eq_sum_normProb_vecKLDiv]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  refine mul_nonneg (normProb_nonneg (hU η) j) ?_
  refine vecKLDiv_nonneg_of_supp (fun i ↦ feasible_nonneg hZ i j) (fun i ↦ hΓ_nn i j)
    (fun i hZij ↦ hΓ_pos i j hZij) ?_
  rw [totalMass_apply, totalMass_apply, feasible_colSum hZ j, hΓ_col j]

/-- Nonnegativity of `matrixKLDiv Z (multiSinkhornSeq S U V t) (U η)` when `U` is entrywise
strictly positive. -/
theorem matrixKLDiv_multiSinkhornSeq_nonneg_of_pos {m n k : ℕ} [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 < U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z)
    (t : ℕ) (η : Fin k) :
    0 ≤ matrixKLDiv Z (multiSinkhornSeq S U V t) (U η) :=
  matrixKLDiv_multiSinkhornSeq_nonneg_of_feasible (fun i j ↦ (hS i j).le)
    (fun j ↦ ⟨⟨0, NeZero.pos m⟩, hS _ j⟩) (fun η' j ↦ (hU η' j).le) (fun η' i ↦ (hV η' i).le)
    hZ (fun i j _ ↦ hS i j) t η

/-- Nonnegativity of `matrixKLDiv Z (multiSinkhornSeq S U V t) (U η)` when `U` is nonnegative and
all marginal vectors `U η` share the same support. -/
theorem matrixKLDiv_multiSinkhornSeq_nonneg_of_same_support {m n k : ℕ}
    [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 ≤ U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z)
    (_hU_supp : ∀ η₁ η₂ j, U η₁ j = 0 ↔ U η₂ j = 0)
    (t : ℕ) (η : Fin k) :
    0 ≤ matrixKLDiv Z (multiSinkhornSeq S U V t) (U η) :=
  matrixKLDiv_multiSinkhornSeq_nonneg_of_feasible (fun i j ↦ (hS i j).le)
    (fun j ↦ ⟨⟨0, NeZero.pos m⟩, hS _ j⟩) hU (fun η' i ↦ (hV η' i).le)
    hZ (fun i j _ ↦ hS i j) t η

private lemma matrixKLDiv_sub_halfSeq_of_colSum {m n k : ℕ} [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 ≤ U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z)
    (t : ℕ) (hcol : ∀ j, U (cyclicIdx k t) j ≠ 0 → ∑ i, multiSinkhornSeq S U V t i j = 1) :
    matrixKLDiv Z (multiSinkhornSeq S U V t) (U (cyclicIdx k t)) -
        matrixKLDiv Z (multiSinkhornHalfSeq S U V t) (U (cyclicIdx k t)) =
      vecKLDiv (normProb (V (cyclicIdx k t)))
        (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) := by
  let η : Fin k := cyclicIdx k t
  let Γ : Matrix (Fin m) (Fin n) ℝ := multiSinkhornSeq S U V t
  let Γ' : Matrix (Fin m) (Fin n) ℝ := multiSinkhornHalfSeq S U V t
  let vHat : Fin m → ℝ := achievedRowMarginal (U η) Γ
  have hΓ_pos : ∀ i j, 0 < Γ i j := multiSinkhornSeq_pos_of_feasible hS hU hV hZ t
  have hΓ'_pos : ∀ i j, 0 < Γ' i j := multiSinkhornHalfSeq_pos_of_feasible hS hU hV hZ t
  have hV_pos : 0 < totalMass (V η) := totalMass_pos (hV η)
  have hU_pos : 0 < totalMass (U η) := by rwa [← feasible_balanced hZ η]
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_totalMass_pos (hU η) hU_pos
  have hvHat_pos : ∀ i, 0 < vHat i := fun i ↦ by
    dsimp only [vHat]
    rw [achievedRowMarginal_apply]
    exact lt_of_lt_of_le (mul_pos (hΓ_pos i j₀) hj₀)
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hΓ_pos i j).le (hU η j)) (Finset.mem_univ j₀))
  have hvHat_mass : totalMass vHat = totalMass (V η) := by
    rw [feasible_balanced hZ η, totalMass_apply, totalMass_apply]
    simp_rw [vHat, achievedRowMarginal_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    by_cases huj : U η j = 0
    · simp [huj]
    · rw [hcol j huj, one_mul]
  have hterm : ∀ i j,
      Z i j * U η j * Real.log (Z i j / Γ i j) - Z i j * U η j * Real.log (Z i j / Γ' i j) =
        Z i j * U η j * Real.log (V η i / vHat i) := fun i j ↦ by
    rcases (feasible_nonneg hZ i j).eq_or_lt with hZ0 | hZpos
    · simp [← hZ0]
    · by_cases huj : U η j = 0
      · simp [huj]
      · have hlog : Real.log (Z i j / Γ i j) - Real.log (Z i j / Γ' i j) =
            Real.log (V η i / vHat i) := by
          rw [← Real.log_div (div_pos hZpos (hΓ_pos i j)).ne' (div_pos hZpos (hΓ'_pos i j)).ne']
          congr 1
          have hΓ'_eq : Γ' i j = Γ i j * V η i / vHat i := by
            dsimp only [Γ', η, vHat, Γ]
            rw [multiSinkhornHalfSeq_eq, singleRowStep_apply_of_ne_zero _ _ _ _ huj,
              achievedRowMarginal_apply]
          rw [hΓ'_eq]
          field_simp [hZpos.ne', (hΓ_pos i j).ne', (hvHat_pos i).ne']
        rw [← mul_sub, hlog]
  dsimp only [Γ, Γ', vHat, η] at hterm hvHat_mass hV_pos ⊢
  rw [matrixKLDiv_apply, matrixKLDiv_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsum_ij :
      ∑ i, (∑ j, Z i j * U (cyclicIdx k t) j *
          Real.log (Z i j / multiSinkhornSeq S U V t i j) -
        ∑ j, Z i j * U (cyclicIdx k t) j *
          Real.log (Z i j / multiSinkhornHalfSeq S U V t i j)) =
      ∑ i, V (cyclicIdx k t) i *
        Real.log (V (cyclicIdx k t) i /
          achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t) i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm i]
    rw [← Finset.sum_mul, feasible_rowMarginal hZ (cyclicIdx k t) i]
  rw [hsum_ij, ← feasible_balanced hZ (cyclicIdx k t), Finset.mul_sum, vecKLDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normProb_apply, normProb_apply, hvHat_mass,
    div_div_div_cancel_right₀ hV_pos.ne' _ _]
  ring

/-- Row-step KL decrease identity for arbitrary nonnegative `U` (without requiring common column
support across `η`). -/
theorem matrixKLDiv_sub_halfSeq_of_feasible {m n k : ℕ} [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 ≤ U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z) (t : ℕ) :
    matrixKLDiv Z (multiSinkhornSeq S U V t) (U (cyclicIdx k t)) -
        matrixKLDiv Z (multiSinkhornHalfSeq S U V t) (U (cyclicIdx k t)) =
      vecKLDiv (normProb (V (cyclicIdx k t)))
        (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) :=
  matrixKLDiv_sub_halfSeq_of_colSum hS hU hV hZ t fun j _ ↦
    sum_col_multiSinkhornSeq_of_feasible (fun i j' ↦ (hS i j').le)
      (fun j' ↦ ⟨⟨0, NeZero.pos m⟩, hS _ j'⟩) hU (fun η' i ↦ (hV η' i).le) hZ
      (fun i j' _ ↦ hS i j') t j

/-- Row-step KL decrease identity for strictly positive column weights `U`. -/
theorem matrixKLDiv_sub_halfSeq {m n k : ℕ} [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 < U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z)
    (t : ℕ) :
    matrixKLDiv Z (multiSinkhornSeq S U V t) (U (cyclicIdx k t)) -
        matrixKLDiv Z (multiSinkhornHalfSeq S U V t) (U (cyclicIdx k t)) =
      vecKLDiv (normProb (V (cyclicIdx k t)))
        (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) :=
  matrixKLDiv_sub_halfSeq_of_feasible hS (fun η j ↦ (hU η j).le) hV hZ t

/-- Row-step KL decrease identity for nonnegative `U` with common support across all marginal
sets. -/
theorem matrixKLDiv_sub_halfSeq_of_same_support {m n k : ℕ} [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 ≤ U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z)
    (_hU_supp : ∀ η₁ η₂ j, U η₁ j = 0 ↔ U η₂ j = 0)
    (t : ℕ) :
    matrixKLDiv Z (multiSinkhornSeq S U V t) (U (cyclicIdx k t)) -
        matrixKLDiv Z (multiSinkhornHalfSeq S U V t) (U (cyclicIdx k t)) =
      vecKLDiv (normProb (V (cyclicIdx k t)))
        (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) :=
  matrixKLDiv_sub_halfSeq_of_feasible hS hU hV hZ t

/-- Column-step KL decrease identity with the active marginal index `η = cyclicIdx k t` on both
matrix divergence terms. -/
theorem matrixKLDiv_halfSeq_sub_succ {m n k : ℕ} [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 ≤ U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z)
    (t : ℕ) :
    matrixKLDiv Z (multiSinkhornHalfSeq S U V t) (U (cyclicIdx k t)) -
        matrixKLDiv Z (multiSinkhornSeq S U V (t + 1)) (U (cyclicIdx k t)) =
      vecKLDiv (normProb (U (cyclicIdx k t)))
        (normProb (achievedColMarginal (U (cyclicIdx k t)) (multiSinkhornHalfSeq S U V t))) := by
  let η : Fin k := cyclicIdx k t
  let Γ : Matrix (Fin m) (Fin n) ℝ := multiSinkhornSeq S U V t
  let Γ' : Matrix (Fin m) (Fin n) ℝ := multiSinkhornHalfSeq S U V t
  let Γ1 : Matrix (Fin m) (Fin n) ℝ := multiSinkhornSeq S U V (t + 1)
  let uHat : Fin n → ℝ := achievedColMarginal (U η) Γ'
  have hΓ_pos : ∀ i j, 0 < Γ i j := multiSinkhornSeq_pos_of_feasible hS hU hV hZ t
  have hΓ'_pos : ∀ i j, 0 < Γ' i j := multiSinkhornHalfSeq_pos_of_feasible hS hU hV hZ t
  have hΓ1_pos : ∀ i j, 0 < Γ1 i j := multiSinkhornSeq_pos_of_feasible hS hU hV hZ (t + 1)
  have hU_pos : 0 < totalMass (U η) := by
    rw [← feasible_balanced hZ η]
    exact totalMass_pos (hV η)
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_totalMass_pos (hU η) hU_pos
  have huHat_mass : totalMass uHat = totalMass (U η) := by
    rw [← feasible_balanced hZ η, totalMass_apply, totalMass_apply]
    simp_rw [uHat, achievedColMarginal_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hden_ne : achievedRowMarginal (U η) Γ i ≠ 0 := by
      rw [achievedRowMarginal_apply]
      exact (lt_of_lt_of_le (mul_pos (hΓ_pos i j₀) hj₀)
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hΓ_pos i j).le (hU η j))
          (Finset.mem_univ j₀))).ne'
    simpa [achievedRowMarginal_apply, Γ', η, Γ, multiSinkhornHalfSeq_eq] using
      achievedRowMarginal_singleRowStep (v := V η) (u := U η) (Γ := Γ) hden_ne
  have hcol_term : ∀ j : Fin n,
      (∑ i, Z i j * U η j * Real.log (Z i j / Γ' i j)) -
        (∑ i, Z i j * U η j * Real.log (Z i j / Γ1 i j)) =
        U η j * Real.log (U η j / uHat j) := fun j ↦ by
    by_cases huj : U η j = 0
    · simp [huj]
    · have hu_pos : 0 < U η j := lt_of_le_of_ne (hU η j) (Ne.symm huj)
      let i₀ : Fin m := ⟨0, NeZero.pos m⟩
      have huHat_pos : 0 < uHat j := by
        dsimp only [uHat]
        rw [achievedColMarginal_apply]
        exact lt_of_lt_of_le (mul_pos (hΓ'_pos i₀ j) hu_pos)
          (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hΓ'_pos i j).le hu_pos.le)
            (Finset.mem_univ i₀))
      have hterm : ∀ i,
          Z i j * U η j * Real.log (Z i j / Γ' i j) -
            Z i j * U η j * Real.log (Z i j / Γ1 i j) =
            Z i j * U η j * Real.log (U η j / uHat j) := fun i ↦ by
        rcases (feasible_nonneg hZ i j).eq_or_lt with hZ0 | hZpos
        · simp [← hZ0]
        · have hlog : Real.log (Z i j / Γ' i j) - Real.log (Z i j / Γ1 i j) =
              Real.log (U η j / uHat j) := by
            rw [← Real.log_div (div_pos hZpos (hΓ'_pos i j)).ne' (div_pos hZpos (hΓ1_pos i j)).ne']
            congr 1
            have hΓ1_eq : Γ1 i j = Γ' i j * U η j / uHat j := by
              dsimp only [Γ1, uHat, Γ', η]
              rw [multiSinkhornSeq_succ_eq_half, singleColStep_apply_of_ne_zero _ _ _ huj,
                achievedColMarginal_apply]
            rw [hΓ1_eq]
            field_simp [hZpos.ne', (hΓ'_pos i j).ne', huHat_pos.ne']
          rw [← mul_sub, hlog]
      rw [← Finset.sum_sub_distrib]
      simp_rw [hterm]
      rw [← Finset.sum_mul, hZ.col_marginal_eq η j]
  dsimp only [Γ', Γ1, uHat, η] at hcol_term huHat_mass ⊢
  rw [matrixKLDiv_apply, matrixKLDiv_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hswap :
      ∑ j, ∑ i, (Z i j * U (cyclicIdx k t) j *
          Real.log (Z i j / multiSinkhornHalfSeq S U V t i j) -
        Z i j * U (cyclicIdx k t) j *
          Real.log (Z i j / multiSinkhornSeq S U V (t + 1) i j)) =
      ∑ j, U (cyclicIdx k t) j *
        Real.log (U (cyclicIdx k t) j /
          achievedColMarginal (U (cyclicIdx k t)) (multiSinkhornHalfSeq S U V t) j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_sub_distrib]
    exact hcol_term j
  rw [hswap, Finset.mul_sum, vecKLDiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [normProb_apply, normProb_apply, huHat_mass,
    div_div_div_cancel_right₀ hU_pos.ne' _ _]
  ring

private lemma sum_range_sub_left (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (f t - f (t + 1)) = f 0 - f T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Exact finite-sum telescoping identity for multi-set Sinkhorn with explicit marginal-switching
terms across `t ∈ Finset.range T`. -/
theorem matrixKLDiv_telescoping_with_switch {m n k : ℕ} [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 < U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z)
    (T : ℕ) :
    matrixKLDiv Z (initPlan S) (U (cyclicIdx k 0)) -
        matrixKLDiv Z (multiSinkhornSeq S U V T) (U (cyclicIdx k T)) =
      (∑ t ∈ Finset.range T,
        (vecKLDiv (normProb (V (cyclicIdx k t)))
            (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) +
          vecKLDiv (normProb (U (cyclicIdx k t)))
            (normProb (achievedColMarginal (U (cyclicIdx k t))
              (multiSinkhornHalfSeq S U V t))))) -
        ∑ t ∈ Finset.range T,
          (matrixKLDiv Z (multiSinkhornSeq S U V (t + 1)) (U (cyclicIdx k (t + 1))) -
            matrixKLDiv Z (multiSinkhornSeq S U V (t + 1)) (U (cyclicIdx k t))) := by
  have hstep : ∀ t : ℕ,
      (matrixKLDiv Z (multiSinkhornSeq S U V t) (U (cyclicIdx k t)) -
          matrixKLDiv Z (multiSinkhornSeq S U V (t + 1)) (U (cyclicIdx k (t + 1)))) +
        (matrixKLDiv Z (multiSinkhornSeq S U V (t + 1)) (U (cyclicIdx k (t + 1))) -
          matrixKLDiv Z (multiSinkhornSeq S U V (t + 1)) (U (cyclicIdx k t))) =
      vecKLDiv (normProb (V (cyclicIdx k t)))
          (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) +
        vecKLDiv (normProb (U (cyclicIdx k t)))
          (normProb (achievedColMarginal (U (cyclicIdx k t))
            (multiSinkhornHalfSeq S U V t))) := fun t ↦ by
    have h1 := matrixKLDiv_sub_halfSeq hS hU hV hZ t
    have h2 := matrixKLDiv_halfSeq_sub_succ hS (fun η j ↦ (hU η j).le) hV hZ t
    linarith
  have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.range T) ↦ hstep t
  rw [Finset.sum_add_distrib,
    sum_range_sub_left (fun t ↦ matrixKLDiv Z (multiSinkhornSeq S U V t) (U (cyclicIdx k t))) T,
    multiSinkhornSeq_zero] at hsum
  linarith

/-- Telescoping KL identity without switching terms when `U` is nonnegative and independent of
`η` (covering single-set Sinkhorn `k = 1`). -/
theorem matrixKLDiv_telescoping_of_const_U {m n k : ℕ} [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 ≤ U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z)
    (hU_const : ∀ η, U η = U 0) (T : ℕ) :
    matrixKLDiv Z (initPlan S) (U 0) -
        matrixKLDiv Z (multiSinkhornSeq S U V T) (U 0) =
      ∑ t ∈ Finset.range T,
        (vecKLDiv (normProb (V (cyclicIdx k t)))
            (normProb (achievedRowMarginal (U 0) (multiSinkhornSeq S U V t))) +
          vecKLDiv (normProb (U 0))
            (normProb (achievedColMarginal (U 0) (multiSinkhornHalfSeq S U V t)))) := by
  have hsupp : ∀ η₁ η₂ j, U η₁ j = 0 ↔ U η₂ j = 0 := fun η₁ η₂ j ↦ by
    rw [hU_const η₁, hU_const η₂]
  have hstep : ∀ t : ℕ,
      matrixKLDiv Z (multiSinkhornSeq S U V t) (U 0) -
        matrixKLDiv Z (multiSinkhornSeq S U V (t + 1)) (U 0) =
      vecKLDiv (normProb (V (cyclicIdx k t)))
          (normProb (achievedRowMarginal (U 0) (multiSinkhornSeq S U V t))) +
        vecKLDiv (normProb (U 0))
          (normProb (achievedColMarginal (U 0) (multiSinkhornHalfSeq S U V t))) := fun t ↦ by
    have h1 := matrixKLDiv_sub_halfSeq_of_same_support hS hU hV hZ hsupp t
    have h2 := matrixKLDiv_halfSeq_sub_succ hS hU hV hZ t
    rw [hU_const (cyclicIdx k t)] at h1 h2
    linarith
  have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.range T) ↦ hstep t
  rw [sum_range_sub_left (fun t ↦ matrixKLDiv Z (multiSinkhornSeq S U V t) (U 0)) T,
    multiSinkhornSeq_zero] at hsum
  exact hsum

/-- When `U` is independent of `η`, the column-step KL identity holds with
`η' = cyclicIdx k (t + 1)` in the second term as well. -/
theorem matrixKLDiv_halfSeq_sub_succ_of_const_U {m n k : ℕ} [NeZero m] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) (hU : ∀ η j, 0 ≤ U η j)
    (hV : ∀ η i, 0 < V η i) (hZ : IsFeasiblePlan U V Z)
    (hU_const : ∀ η, U η = U 0) (t : ℕ) :
    matrixKLDiv Z (multiSinkhornHalfSeq S U V t) (U (cyclicIdx k t)) -
        matrixKLDiv Z (multiSinkhornSeq S U V (t + 1)) (U (cyclicIdx k (t + 1))) =
      vecKLDiv (normProb (U (cyclicIdx k t)))
        (normProb (achievedColMarginal (U (cyclicIdx k t)) (multiSinkhornHalfSeq S U V t))) := by
  have heq : U (cyclicIdx k (t + 1)) = U (cyclicIdx k t) := by
    rw [hU_const (cyclicIdx k (t + 1)), hU_const (cyclicIdx k t)]
  rw [heq]
  exact matrixKLDiv_halfSeq_sub_succ hS hU hV hZ t

end PositivityAndLemma34

/-! ### Unweighted Matrix KL Telescoping for Binary Column Weights -/

section BinaryUnweightedKL

/-- Unweighted columnwise matrix KL divergence `∑ i, ∑ j, Z i j * log (Z i j / Γ i j)`. -/
def unweightedKLDiv {m n : ℕ} (Z Γ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, Z i j * Real.log (Z i j / Γ i j)

/-- Definitional unfolding of `unweightedKLDiv`. -/
theorem unweightedKLDiv_def {m n : ℕ} (Z Γ : Matrix (Fin m) (Fin n) ℝ) :
    unweightedKLDiv Z Γ = ∑ i, ∑ j, Z i j * Real.log (Z i j / Γ i j) := (rfl)

/-- Nonnegativity of `unweightedKLDiv Z (multiSinkhornSeq S U V t)` for all nonnegative feasible
inputs with support-compatible `Z`. -/
theorem unweightedKLDiv_multiSinkhornSeq_nonneg {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) (t : ℕ) :
    0 ≤ unweightedKLDiv Z (multiSinkhornSeq S U V t) := by
  obtain ⟨hΓ_nn, hΓ_col, hΓ_pos⟩ :=
    multiSinkhornSeq_invariants_of_feasible hS hS_col hU hV hZ hsupp t
  rw [unweightedKLDiv_def, Finset.sum_comm]
  simp_rw [← vecKLDiv_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  refine vecKLDiv_nonneg_of_supp (fun i ↦ feasible_nonneg hZ i j) (fun i ↦ hΓ_nn i j)
    (fun i hZij ↦ hΓ_pos i j hZij) ?_
  rw [totalMass_apply, totalMass_apply, feasible_colSum hZ j, hΓ_col j]

/-- Initial unweighted matrix KL divergence upper bound: for any feasible plan `Z` supported within
`S`, `unweightedKLDiv Z (initPlan S) ≤ n * log (1 + 2 * maxColSupport S / scoreRatio S)`. -/
theorem unweightedKLDiv_initPlan_le {m n k : ℕ} [NeZero m] [NeZero n]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) :
    unweightedKLDiv Z (initPlan S) ≤
      (n : ℝ) * Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) := by
  have hex : ∃ i j, 0 < S i j := by
    obtain ⟨i₀, hi₀⟩ := hS_col ⟨0, NeZero.pos n⟩
    exact ⟨i₀, ⟨0, NeZero.pos n⟩, hi₀⟩
  have hα_pos : 0 < scoreRatio S := scoreRatio_pos hex
  have hΔ_pos : (0 : ℝ) < (maxColSupport S : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_maxColSupport hS_col)
  let qMin : ℝ := scoreRatio S / (maxColSupport S : ℝ)
  have hqMin_pos : 0 < qMin := div_pos hα_pos hΔ_pos
  have hcol_kl : ∀ j : Fin n,
      vecKLDiv (fun i ↦ Z i j) (fun i ↦ initPlan S i j) ≤
        Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) := fun j ↦ by
    have hcol_ne : ∑ i, S i j ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hS_col j
      exact (lt_of_lt_of_le hi₀
        (Finset.single_le_sum (fun i _ ↦ hS i j) (Finset.mem_univ i₀))).ne'
    have hlog_eq : Real.log (1 + 2 / qMin) =
        Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) := by
      dsimp only [qMin]
      rw [div_div_eq_mul_div]
    rw [← hlog_eq]
    refine vecKLDiv_le_log_one_add_two_div
      (fun i ↦ feasible_nonneg hZ i j)
      (by rw [totalMass_apply]; exact feasible_colSum hZ j)
      (fun i ↦ initPlan_nonneg hS i j)
      (by rw [totalMass_apply]; exact sum_col_initPlan hcol_ne)
      (fun i hZij ↦ initPlan_pos_of_pos hS (hsupp i j hZij))
      hqMin_pos
      (fun i hinit ↦ scoreRatio_div_maxColSupport_le_initPlan hS
        ((initPlan_pos_iff hS i j).mp hinit))
  rw [unweightedKLDiv_def, Finset.sum_comm]
  simp_rw [← vecKLDiv_apply]
  calc ∑ j : Fin n, vecKLDiv (fun i ↦ Z i j) (fun i ↦ initPlan S i j)
      ≤ ∑ _j : Fin n, Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) :=
        Finset.sum_le_sum fun j _ ↦ hcol_kl j
    _ = (n : ℝ) * Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) := by simp

private lemma unweightedKLDiv_step_le_of_binary {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (hc : 0 < c) (hbin : ∀ η j, U η j = 0 ∨ U η j = c) (t : ℕ) :
    vecKLDiv (normProb (V (cyclicIdx k t)))
        (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) +
      vecKLDiv (normProb (U (cyclicIdx k t)))
        (normProb (achievedColMarginal (U (cyclicIdx k t)) (multiSinkhornHalfSeq S U V t))) ≤
      unweightedKLDiv Z (multiSinkhornSeq S U V t) -
        unweightedKLDiv Z (multiSinkhornSeq S U V (t + 1)) := by
  let η : Fin k := cyclicIdx k t
  let Γ : Matrix (Fin m) (Fin n) ℝ := multiSinkhornSeq S U V t
  let Γ' : Matrix (Fin m) (Fin n) ℝ := multiSinkhornHalfSeq S U V t
  let Γ1 : Matrix (Fin m) (Fin n) ℝ := multiSinkhornSeq S U V (t + 1)
  let vHat : Fin m → ℝ := achievedRowMarginal (U η) Γ
  let uHat : Fin n → ℝ := achievedColMarginal (U η) Γ'
  obtain ⟨hΓ_nn, hΓ_col, hΓ_pos⟩ :=
    multiSinkhornSeq_invariants_of_feasible hS hS_col hU hV hZ hsupp t
  obtain ⟨_, _, hΓ1_pos⟩ :=
    multiSinkhornSeq_invariants_of_feasible hS hS_col hU hV hZ hsupp (t + 1)
  have hΓ'_nn : ∀ i j, 0 ≤ Γ' i j := fun i j ↦ by
    rw [show Γ' = singleRowStep (V η) (U η) Γ from multiSinkhornHalfSeq_eq S U V t]
    exact singleRowStep_nonneg hΓ_nn (hV η) (hU η) i j
  have hΓ'_pos : ∀ i j, 0 < Z i j → 0 < Γ' i j := fun i j hZij ↦
    multiSinkhornHalfSeq_pos_of_supp hS hS_col hU hV hZ hsupp t hZij
  rcases (totalMass_nonneg (hV η)).eq_or_lt with hV0_eq | hV_pos
  · have hV0 : totalMass (V η) = 0 := hV0_eq.symm
    have hU0 : totalMass (U η) = 0 := (feasible_balanced hZ η).symm.trans hV0
    have hV_eq : V η = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hV η i').mp
        (by rwa [← totalMass_apply]) i (Finset.mem_univ i)
    have hU_eq : U η = 0 := funext fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hU η j').mp
        (by rwa [← totalMass_apply]) j (Finset.mem_univ j)
    have hΓ1_eq : Γ1 = Γ := by
      ext i j
      rw [show Γ1 = singleColStep (U η) Γ' from multiSinkhornSeq_succ_eq_half S U V t,
        singleColStep_apply_of_zero _ _ _ (by simp [hU_eq]),
        show Γ' = singleRowStep (V η) (U η) Γ from multiSinkhornHalfSeq_eq S U V t,
        singleRowStep_apply_of_zero _ _ _ _ (by simp [hU_eq])]
    simp only [η] at hV_eq hU_eq hΓ1_eq
    have hkl1 : vecKLDiv (normProb (V (cyclicIdx k t))) (normProb vHat) = 0 := by
      simp [vHat, η, hV_eq, vecKLDiv_apply]
    have hkl2 : vecKLDiv (normProb (U (cyclicIdx k t))) (normProb uHat) = 0 := by
      simp [uHat, η, hU_eq, vecKLDiv_apply]
    dsimp only [Γ, Γ1] at hΓ1_eq
    rw [hkl1, hkl2, hΓ1_eq, sub_self, add_zero]
  · have hU_pos : 0 < totalMass (U η) := by rwa [← feasible_balanced hZ η]
    obtain ⟨j₀, hj₀⟩ := exists_pos_of_totalMass_pos (hU η) hU_pos
    have hj₀_eq : U η j₀ = c := (hbin η j₀).resolve_left hj₀.ne'
    have hc_le_U : c ≤ totalMass (U η) := by
      rw [← hj₀_eq, totalMass_apply]
      exact Finset.single_le_sum (fun j _ ↦ hU η j) (Finset.mem_univ j₀)
    have hc_le_V : 1 ≤ totalMass (U η) / c := (one_le_div hc).mpr hc_le_U
    have hscale_ge : 1 ≤ totalMass (V η) / c := by rwa [feasible_balanced hZ η]
    have hvHat_mass : totalMass vHat = totalMass (V η) := by
      rw [feasible_balanced hZ η, totalMass_apply, totalMass_apply]
      simp_rw [vHat, achievedRowMarginal_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, hΓ_col j, one_mul]
    have hvHat_pos_of_V : ∀ i, 0 < V η i → 0 < vHat i := fun i hvi ↦ by
      have hex : ∃ j, 0 < Z i j ∧ 0 < U η j := by
        by_contra h
        push Not at h
        have hsum0 : ∑ j, Z i j * U η j = 0 := Finset.sum_eq_zero fun j _ ↦ by
          rcases (feasible_nonneg hZ i j).eq_or_lt with h0 | hpos
          · simp [← h0]
          · simp [le_antisymm (h j hpos) (hU η j)]
        linarith [feasible_rowMarginal hZ η i]
      obtain ⟨j, hZij, huj⟩ := hex
      rw [show vHat i = ∑ j', Γ i j' * U η j' from achievedRowMarginal_apply (U η) Γ i]
      exact lt_of_lt_of_le (mul_pos (hΓ_pos i j hZij) huj)
        (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hΓ_nn i j') (hU η j')) (Finset.mem_univ j))
    have hrow_eq : unweightedKLDiv Z Γ - unweightedKLDiv Z Γ' =
        (totalMass (V η) / c) * vecKLDiv (normProb (V η)) (normProb vHat) := by
      have hterm : ∀ i j,
          Z i j * Real.log (Z i j / Γ i j) - Z i j * Real.log (Z i j / Γ' i j) =
            (Z i j * U η j / c) * Real.log (V η i / vHat i) := fun i j ↦ by
        rcases (feasible_nonneg hZ i j).eq_or_lt with hZ0 | hZpos
        · simp [← hZ0]
        · by_cases huj : U η j = 0
          · have hΓ'_eq : Γ' i j = Γ i j := by
              rw [show Γ' = singleRowStep (V η) (U η) Γ from multiSinkhornHalfSeq_eq S U V t,
                singleRowStep_apply_of_zero _ _ _ _ huj]
            simp [huj, hΓ'_eq]
          · have hu_eq : U η j = c := (hbin η j).resolve_left huj
            have hu_pos : 0 < U η j := by rw [hu_eq]; exact hc
            have hvi : 0 < V η i := by
              rw [← feasible_rowMarginal hZ η i]
              exact lt_of_lt_of_le (mul_pos hZpos hu_pos)
                (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (feasible_nonneg hZ i j') (hU η j'))
                  (Finset.mem_univ j))
            have hvHati : 0 < vHat i := hvHat_pos_of_V i hvi
            have hlog : Real.log (Z i j / Γ i j) - Real.log (Z i j / Γ' i j) =
                Real.log (V η i / vHat i) := by
              rw [← Real.log_div (div_pos hZpos (hΓ_pos i j hZpos)).ne'
                (div_pos hZpos (hΓ'_pos i j hZpos)).ne']
              congr 1
              have hΓ'_eq : Γ' i j = Γ i j * V η i / vHat i := by
                rw [show Γ' = singleRowStep (V η) (U η) Γ from multiSinkhornHalfSeq_eq S U V t,
                  singleRowStep_apply_of_ne_zero _ _ _ _ huj,
                  show vHat i = ∑ j', Γ i j' * U η j' from achievedRowMarginal_apply (U η) Γ i]
              dsimp only [Γ', Γ, vHat, η] at hΓ'_eq ⊢
              rw [hΓ'_eq]
              field_simp [hZpos.ne', (hΓ_pos i j hZpos).ne', hvHati.ne']
            rw [← mul_sub, hlog, hu_eq, mul_div_cancel_right₀ _ hc.ne']
      rw [unweightedKLDiv_def, unweightedKLDiv_def, ← Finset.sum_sub_distrib]
      have hsum : ∑ i, (∑ j, Z i j * Real.log (Z i j / Γ i j) -
            ∑ j, Z i j * Real.log (Z i j / Γ' i j)) =
          ∑ i, (V η i / c) * Real.log (V η i / vHat i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        calc ∑ j, (Z i j * Real.log (Z i j / Γ i j) - Z i j * Real.log (Z i j / Γ' i j))
            = ∑ j, (Z i j * U η j / c) * Real.log (V η i / vHat i) :=
              Finset.sum_congr rfl fun j _ ↦ hterm i j
          _ = (∑ j, Z i j * U η j / c) * Real.log (V η i / vHat i) :=
              (Finset.sum_mul _ _ _).symm
          _ = (V η i / c) * Real.log (V η i / vHat i) := by
              rw [← Finset.sum_div, feasible_rowMarginal hZ η i]
      dsimp only [Γ, Γ'] at hsum ⊢
      rw [hsum, vecKLDiv_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [normProb_apply, normProb_apply, hvHat_mass,
        div_div_div_cancel_right₀ hV_pos.ne' _ _]
      field_simp [hc.ne', hV_pos.ne']
    have hrow_nn : 0 ≤ vecKLDiv (normProb (V η)) (normProb vHat) :=
      vecKLDiv_nonneg_of_supp (normProb_nonneg (hV η))
        (normProb_nonneg (achievedRowMarginal_nonneg hΓ_nn (hU η)))
        (fun i hi ↦ by
          rw [normProb_apply] at hi ⊢
          have hvi : 0 < V η i := (div_pos_iff_of_pos_right hV_pos).mp hi
          rw [hvHat_mass]
          exact div_pos (hvHat_pos_of_V i hvi) hV_pos)
        ((totalMass_normProb_eq_one hV_pos.ne').trans
          (totalMass_normProb_eq_one (hvHat_mass ▸ hV_pos).ne').symm)
    have hrow_le : vecKLDiv (normProb (V η)) (normProb vHat) ≤
        unweightedKLDiv Z Γ - unweightedKLDiv Z Γ' := by
      rw [hrow_eq]
      exact le_mul_of_one_le_left hrow_nn hscale_ge
    have huHat_mass : totalMass uHat = totalMass (U η) := by
      rw [← feasible_balanced hZ η, totalMass_apply, totalMass_apply]
      simp_rw [uHat, achievedColMarginal_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv_nn : 0 ≤ vHat i := achievedRowMarginal_nonneg hΓ_nn (hU η) i
      rcases hv_nn.eq_or_lt with hv0 | hvpos
      · have hv_zero : vHat i = 0 := hv0.symm
        have hvHat_sum0 : ∑ j, Γ i j * U η j = 0 := by
          simpa [vHat, achievedRowMarginal_apply] using hv_zero
        have hΓu_zero : ∀ j, Γ i j * U η j = 0 := fun j ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
            mul_nonneg (hΓ_nn i j') (hU η j')).mp hvHat_sum0 j (Finset.mem_univ j)
        have hZu_zero : ∀ j, Z i j * U η j = 0 := fun j ↦ by
          rcases (feasible_nonneg hZ i j).eq_or_lt with h0 | hZpos
          · simp [← h0]
          · have hΓpos := hΓ_pos i j hZpos
            have huj0 : U η j = 0 := (mul_eq_zero.mp (hΓu_zero j)).resolve_left hΓpos.ne'
            simp [huj0]
        have hV_zero : V η i = 0 := by
          rw [← feasible_rowMarginal hZ η i]
          exact Finset.sum_eq_zero fun j _ ↦ hZu_zero j
        have hΓ'u_zero : ∑ j, Γ' i j * U η j = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases huj : U η j = 0
          · simp [huj]
          · have hΓ0 : Γ i j = 0 := (mul_eq_zero.mp (hΓu_zero j)).resolve_right huj
            rw [show Γ' = singleRowStep (V η) (U η) Γ from multiSinkhornHalfSeq_eq S U V t,
              singleRowStep_apply_of_ne_zero _ _ _ _ huj, hΓ0]
            simp
        rw [hΓ'u_zero, hV_zero]
      · have hden_ne : achievedRowMarginal (U η) Γ i ≠ 0 := hvpos.ne'
        simpa [Γ', η, achievedRowMarginal_apply, multiSinkhornHalfSeq_eq] using
          achievedRowMarginal_singleRowStep (v := V η) (u := U η) (Γ := Γ) hden_ne
    have huHat_pos_of_U : ∀ j, 0 < U η j → 0 < uHat j := fun j huj ↦ by
      have hex_i : ∃ i₀, 0 < Z i₀ j := by
        by_contra h
        push Not at h
        have hsum0 : ∑ i', Z i' j = 0 :=
          Finset.sum_eq_zero fun i' _ ↦ le_antisymm (h i') (feasible_nonneg hZ i' j)
        linarith [feasible_colSum hZ j]
      obtain ⟨i₀, hi₀⟩ := hex_i
      rw [show uHat j = ∑ i', Γ' i' j * U η j from achievedColMarginal_apply (U η) Γ' j]
      exact lt_of_lt_of_le (mul_pos (hΓ'_pos i₀ j hi₀) huj)
        (Finset.single_le_sum (fun i' _ ↦ mul_nonneg (hΓ'_nn i' j) (hU η j)) (Finset.mem_univ i₀))
    have hcol_eq : unweightedKLDiv Z Γ' - unweightedKLDiv Z Γ1 =
        (totalMass (U η) / c) * vecKLDiv (normProb (U η)) (normProb uHat) := by
      rw [unweightedKLDiv_def, unweightedKLDiv_def, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      have hswap :
          ∑ j, ∑ i, (Z i j * Real.log (Z i j / Γ' i j) - Z i j * Real.log (Z i j / Γ1 i j)) =
          ∑ j, (U η j / c) * Real.log (U η j / uHat j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases huj : U η j = 0
        · have hΓ1_eq : ∀ i, Γ1 i j = Γ' i j := fun i ↦ by
            rw [show Γ1 = singleColStep (U η) Γ' from multiSinkhornSeq_succ_eq_half S U V t,
              singleColStep_apply_of_zero _ _ _ huj]
          simp [huj, hΓ1_eq]
        · have hu_eq : U η j = c := (hbin η j).resolve_left huj
          have hu_pos : 0 < U η j := by rw [hu_eq]; exact hc
          have huHatj : 0 < uHat j := huHat_pos_of_U j hu_pos
          have hterm : ∀ i,
              Z i j * Real.log (Z i j / Γ' i j) - Z i j * Real.log (Z i j / Γ1 i j) =
                Z i j * Real.log (U η j / uHat j) := fun i ↦ by
            rcases (feasible_nonneg hZ i j).eq_or_lt with hZ0 | hZpos
            · simp [← hZ0]
            · have hlog : Real.log (Z i j / Γ' i j) - Real.log (Z i j / Γ1 i j) =
                  Real.log (U η j / uHat j) := by
                rw [← Real.log_div (div_pos hZpos (hΓ'_pos i j hZpos)).ne'
                  (div_pos hZpos (hΓ1_pos i j hZpos)).ne']
                congr 1
                have hΓ1_eq : Γ1 i j = Γ' i j * U η j / uHat j := by
                  rw [show Γ1 = singleColStep (U η) Γ' from multiSinkhornSeq_succ_eq_half S U V t,
                    singleColStep_apply_of_ne_zero _ _ _ huj,
                    show uHat j = ∑ i', Γ' i' j * U η j from achievedColMarginal_apply (U η) Γ' j]
                have hΓ'_ne : Γ' i j ≠ 0 := (hΓ'_pos i j hZpos).ne'
                have huHat_ne : uHat j ≠ 0 := huHatj.ne'
                dsimp only [Γ1, Γ', uHat, η] at hΓ1_eq hΓ'_ne huHat_ne ⊢
                rw [hΓ1_eq]
                field_simp [hZpos.ne', hΓ'_ne, huHat_ne]
              rw [← mul_sub, hlog]
          rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, feasible_colSum hZ j,
            one_mul, hu_eq, div_self hc.ne', one_mul]
      dsimp only [Γ', Γ1] at hswap ⊢
      rw [hswap, vecKLDiv_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [normProb_apply, normProb_apply, huHat_mass,
        div_div_div_cancel_right₀ hU_pos.ne' _ _]
      field_simp [hc.ne', hU_pos.ne']
    have hcol_nn : 0 ≤ vecKLDiv (normProb (U η)) (normProb uHat) :=
      vecKLDiv_nonneg_of_supp (normProb_nonneg (hU η))
        (normProb_nonneg (achievedColMarginal_nonneg hΓ'_nn (hU η)))
        (fun j hj ↦ by
          rw [normProb_apply] at hj ⊢
          have huj : 0 < U η j := (div_pos_iff_of_pos_right hU_pos).mp hj
          rw [huHat_mass]
          exact div_pos (huHat_pos_of_U j huj) hU_pos)
        ((totalMass_normProb_eq_one hU_pos.ne').trans
          (totalMass_normProb_eq_one (huHat_mass ▸ hU_pos).ne').symm)
    have hcol_le : vecKLDiv (normProb (U η)) (normProb uHat) ≤
        unweightedKLDiv Z Γ' - unweightedKLDiv Z Γ1 := by
      rw [hcol_eq]
      exact le_mul_of_one_le_left hcol_nn hc_le_V
    linarith

/-- Telescoping KL inequality for binary column weights `U η j ∈ {0, c}` (`0 < c`): the sum of
active row and column normalized KL divergences over `t ∈ Finset.range T` is bounded above by
`unweightedKLDiv Z (initPlan S) - unweightedKLDiv Z (multiSinkhornSeq S U V T)`. -/
theorem unweightedKLDiv_telescoping_le_of_binary {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (hc : 0 < c) (hbin : ∀ η j, U η j = 0 ∨ U η j = c) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (vecKLDiv (normProb (V (cyclicIdx k t)))
            (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) +
          vecKLDiv (normProb (U (cyclicIdx k t)))
            (normProb (achievedColMarginal (U (cyclicIdx k t))
              (multiSinkhornHalfSeq S U V t)))) ≤
      unweightedKLDiv Z (initPlan S) - unweightedKLDiv Z (multiSinkhornSeq S U V T) := by
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
    unweightedKLDiv_step_le_of_binary hS hS_col hU hV hZ hsupp hc hbin t
  rwa [sum_range_sub_left (fun t ↦ unweightedKLDiv Z (multiSinkhornSeq S U V t)) T,
    multiSinkhornSeq_zero] at hsum

end BinaryUnweightedKL

end Papers.arxiv_2407_13917
