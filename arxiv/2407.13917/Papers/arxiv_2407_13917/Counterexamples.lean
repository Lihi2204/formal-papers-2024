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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_13917.Convergence

/-!
# LinSATNet: Explicit Counterexamples to Multi-Set Sinkhorn Claims

This module constructs explicit `2 × 2` feasible instances satisfying all standing hypotheses of
Wang, Zhang, Guo, Chen, Yang, and Yan, *"LinSATNet: The Positive Linear Satisfiability Neural
Networks"* (`arXiv:2407.13917v1`), demonstrating exact mathematical boundaries for three statements
in the paper when `k ≥ 2`.

All definitions and proofs are carried out under standard Lean axioms.

## Main declarations

- **Strictly positive `2 × 2` test instance**: `Papers.arxiv_2407_13917.ceS`,
  `Papers.arxiv_2407_13917.ceU`, `Papers.arxiv_2407_13917.ceV`,
  `Papers.arxiv_2407_13917.ceZ`, `Papers.arxiv_2407_13917.ce_balanced`,
  `Papers.arxiv_2407_13917.ceZ_feasible`.
- **Counterexample to the column-step divergence identity with index switching**:
  `Papers.arxiv_2407_13917.lemma34_col_step_counterexample`.
- **Uniform lower bounds refuting global multi-set KL and $L_1$ convergence for `k ≥ 2`**:
  `Papers.arxiv_2407_13917.theorem32_and_corollary35_counterexample`,
  `Papers.arxiv_2407_13917.theorem32_not_universal`,
  `Papers.arxiv_2407_13917.corollary35_not_universal`,
  `Papers.arxiv_2407_13917.ceW`,
  `Papers.arxiv_2407_13917.appendixC3_entropic_nonconvergence_counterexample`.
- **Binary-weight `2 × 2` test instance, rank-1 counterexample, and zero-skipping dichotomy**:
  `Papers.arxiv_2407_13917.binS`, `Papers.arxiv_2407_13917.binU`,
  `Papers.arxiv_2407_13917.binV`, `Papers.arxiv_2407_13917.binZ`,
  `Papers.arxiv_2407_13917.bin_balanced`, `Papers.arxiv_2407_13917.binZ_feasible`,
  `Papers.arxiv_2407_13917.binZ_unique`,
  `Papers.arxiv_2407_13917.appendixC_rankOne_factorization_counterexample`,
  `Papers.arxiv_2407_13917.binS_binU_binV_converges`,
  `Papers.arxiv_2407_13917.unskippedRowStep`,
  `Papers.arxiv_2407_13917.unskippedMultiSinkhornSeq`,
  `Papers.arxiv_2407_13917.binaryU_nonconvergence_counterexample`.

## Source correspondence

- `example_paper.tex` (`arXiv:2407.13917v1`):
  - Section 3.2, Lemma 3.4 (lines 330–336) and Appendix B, Eq. (32) (line 801):
    `lemma34_col_step_counterexample`.
  - Section 3.2, Theorem 3.2, Corollary 3.5, and Appendix C, Section C.3, Eq. (38) (line 895):
    `theorem32_and_corollary35_counterexample`, `theorem32_not_universal`,
    `corollary35_not_universal`, `appendixC3_entropic_nonconvergence_counterexample`.
  - Appendix C, Section C.1 (lines 859–860):
    `appendixC_rankOne_factorization_counterexample`, `binS_binU_binV_converges`,
    `binaryU_nonconvergence_counterexample`.

## Formalization Notes

- **Section 3.2, Lemma 3.4 (`example_paper.tex:330–336`) and Appendix B (Eq. 32,
  `example_paper.tex:801`)**: The column-step identity is stated with
  $\eta' = ((t + 1) \bmod k) + 1$ in the second matrix divergence term,
  $D(\mathbf{Z}, \mathbf{\Gamma}^{\prime(t)}, \eta) - D(\mathbf{Z}, \mathbf{\Gamma}^{(t+1)}, \eta')
  = D_{\mathrm{KL}}(\pi_{\mathbf{u}_\eta} \,\|\, \pi_{\mathbf{u}_\eta^{(t)}})$. On
  `(ceS, ceU, ceV, ceZ)` (where every entry of $\mathbf{S}, \mathbf{U}, \mathbf{V}, \mathbf{Z}$ is
  strictly positive) at $t = 0$ ($\eta = 1, \eta' = 2$ in 1-based indexing), the left-hand side
  equals $\frac{1}{6}\log(1838265625 / 2519337249) < 0$ whereas the right-hand side equals
  $\frac{1}{3}\log(42875 / 42471) > 0$.
- **Section 3.2, Theorem 3.2, Corollary 3.5, and Appendix C, Eq. (38) ($k \ge 2$)**: Global
  convergence to arbitrarily small KL divergence or $L_1$ marginal error does not hold for
  multi-set Sinkhorn with $k \ge 2$ and general positive weights without additional structural
  assumptions (such as scale-invariance across marginal sets or binary column weights). On
  `(ceS, ceU, ceV, ceZ)`, cross-ratio invariance forces every iterate $t \in \mathbb{N}$ to
  satisfy $L_1(\mathbf{\Gamma}^{(t)}) \ge 1/2$, $L_1(\mathbf{\Gamma}^{\prime(t)}) \ge 1/12$,
  $D_{\mathrm{KL}}(\pi_{\mathbf{v}_\eta} \,\|\, \pi_{\mathbf{v}_\eta^{(t)}}) \ge 1/72$, and
  $D_{\mathrm{KL}}(\pi_{\mathbf{u}_\eta} \,\|\, \pi_{\mathbf{u}_\eta^{(t)}}) \ge 1/2592$.
  By contrast, when $u_{\eta, j} \in \{0, c\}$ is binary with symmetric zero-weight skipping in
  both `singleRowStep` and `singleColStep` (Appendix C.1, line 859), `ConvergenceRates.lean`
  proves convergence (`multiSinkhorn_kl_convergence_of_binary`,
  `multiSinkhorn_L1_convergence_of_binary`), and on `(binS, binU, binV, binZ)`
  (`binS_binU_binV_converges`), the iterates reach the exact feasible plan `binZ` at $t = 2$ and
  remain equal to `binZ` for all $t \ge 2$. Conversely, if the row step is implemented literally
  per Eq. (7) without skipping $u_{\eta, j} = 0$ (`unskippedRowStep`), then even on
  `(binS, binU, binV, binZ)` the sequence `unskippedMultiSinkhornSeq` alternates in a period-2
  cycle for all $t \ge 1$ with active row $L_1$ error $1$ and active row KL divergence
  $\frac{1}{2}\log 3 > 0$ (`binaryU_nonconvergence_counterexample`).
- **Appendix C, Section C.1 (lines 859–860)**: When $u_{\eta, j} \in \{0, c\}$ is binary with
  $k \ge 2$, the feasible solution $\mathbf{\Gamma}$ need not have the rank-1 diagonal form
  $\mathrm{diag}(\mathbf{a})\mathbf{S}\mathrm{diag}(\mathbf{b})$: on `(binS, binU, binV)`,
  $\mathbf{Z} = \mathrm{binZ}$ is the unique feasible plan, yet
  $Z_{0,0} Z_{1,1} = 9/16 \ne 1/16 = Z_{0,1} Z_{1,0}$.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2407_13917

/-! ### Strictly Positive `2 × 2` Instance -/

section StrictlyPositiveInstance

/-- Strictly positive symmetric `2 × 2` score matrix `[[3, 1], [1, 3]]`. -/
def ceS : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 3]]

/-- Strictly positive `2 × 2` column-marginal family `u_0 = (2, 1)`, `u_1 = (1, 2)`. -/
def ceU : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 2]]

/-- Strictly positive `2 × 2` row-marginal family `v_0 = (3 / 2, 3 / 2)`, `v_1 = (3 / 2, 3 / 2)`. -/
def ceV : Fin 2 → Fin 2 → ℝ := ![![3 / 2, 3 / 2], ![3 / 2, 3 / 2]]

/-- Strictly positive feasible plan `[[1 / 2, 1 / 2], [1 / 2, 1 / 2]]` for `(ceU, ceV)`. -/
def ceZ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]

private lemma ceS_00 : ceS 0 0 = 3 := rfl
private lemma ceS_01 : ceS 0 1 = 1 := rfl
private lemma ceS_10 : ceS 1 0 = 1 := rfl
private lemma ceS_11 : ceS 1 1 = 3 := rfl

private lemma ceU_00 : ceU 0 0 = 2 := rfl
private lemma ceU_01 : ceU 0 1 = 1 := rfl
private lemma ceU_10 : ceU 1 0 = 1 := rfl
private lemma ceU_11 : ceU 1 1 = 2 := rfl

private lemma ceV_00 : ceV 0 0 = 3 / 2 := rfl
private lemma ceV_01 : ceV 0 1 = 3 / 2 := rfl
private lemma ceV_10 : ceV 1 0 = 3 / 2 := rfl
private lemma ceV_11 : ceV 1 1 = 3 / 2 := rfl

private lemma ceZ_00 : ceZ 0 0 = 1 / 2 := rfl
private lemma ceZ_01 : ceZ 0 1 = 1 / 2 := rfl
private lemma ceZ_10 : ceZ 1 0 = 1 / 2 := rfl
private lemma ceZ_11 : ceZ 1 1 = 1 / 2 := rfl

/-- Every entry of `ceS` is strictly positive. -/
theorem ceS_pos (i j : Fin 2) : 0 < ceS i j := by
  rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
  · change 0 < ceS 0 0; rw [ceS_00]; norm_num
  · change 0 < ceS 0 1; rw [ceS_01]; norm_num
  · omega
  · change 0 < ceS 1 0; rw [ceS_10]; norm_num
  · change 0 < ceS 1 1; rw [ceS_11]; norm_num
  · omega
  · omega
  · omega
  · omega

/-- Every entry of `ceU` is strictly positive. -/
theorem ceU_pos (η j : Fin 2) : 0 < ceU η j := by
  rcases η with ⟨_ | _ | _, hη⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
  · change 0 < ceU 0 0; rw [ceU_00]; norm_num
  · change 0 < ceU 0 1; rw [ceU_01]; norm_num
  · omega
  · change 0 < ceU 1 0; rw [ceU_10]; norm_num
  · change 0 < ceU 1 1; rw [ceU_11]; norm_num
  · omega
  · omega
  · omega
  · omega

/-- Every entry of `ceV` is strictly positive. -/
theorem ceV_pos (η i : Fin 2) : 0 < ceV η i := by
  rcases η with ⟨_ | _ | _, hη⟩ <;> rcases i with ⟨_ | _ | _, hi⟩
  · change 0 < ceV 0 0; rw [ceV_00]; norm_num
  · change 0 < ceV 0 1; rw [ceV_01]; norm_num
  · omega
  · change 0 < ceV 1 0; rw [ceV_10]; norm_num
  · change 0 < ceV 1 1; rw [ceV_11]; norm_num
  · omega
  · omega
  · omega
  · omega

/-- Every entry of `ceZ` is strictly positive. -/
theorem ceZ_pos (i j : Fin 2) : 0 < ceZ i j := by
  rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
  · change 0 < ceZ 0 0; rw [ceZ_00]; norm_num
  · change 0 < ceZ 0 1; rw [ceZ_01]; norm_num
  · omega
  · change 0 < ceZ 1 0; rw [ceZ_10]; norm_num
  · change 0 < ceZ 1 1; rw [ceZ_11]; norm_num
  · omega
  · omega
  · omega
  · omega

/-- The marginal family `(ceU, ceV)` satisfies mass balance. -/
theorem ce_balanced : IsBalancedMarginals ceU ceV := by
  rw [isBalancedMarginals_iff]
  intro η
  rcases η with ⟨_ | _ | _, hη⟩
  · change totalMass (ceV 0) = totalMass (ceU 0)
    rw [totalMass_apply, totalMass_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      ceV_00, ceV_01, ceU_00, ceU_01]
    norm_num
  · change totalMass (ceV 1) = totalMass (ceU 1)
    rw [totalMass_apply, totalMass_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      ceV_10, ceV_11, ceU_10, ceU_11]
    norm_num
  · omega

/-- The matrix `ceZ` is a valid feasible plan for `(ceU, ceV)`. -/
theorem ceZ_feasible : IsFeasiblePlan ceU ceV ceZ := by
  rw [isFeasiblePlan_iff]
  refine ⟨fun i j ↦ (ceZ_pos i j).le, ?_, ?_⟩
  · intro j
    rcases j with ⟨_ | _ | _, hj⟩
    · change ∑ i, ceZ i 0 = 1
      rw [Fin.sum_univ_two, ceZ_00, ceZ_10]; norm_num
    · change ∑ i, ceZ i 1 = 1
      rw [Fin.sum_univ_two, ceZ_01, ceZ_11]; norm_num
    · omega
  · intro η i
    rcases η with ⟨_ | _ | _, hη⟩ <;> rcases i with ⟨_ | _ | _, hi⟩
    · change ∑ j, ceZ 0 j * ceU 0 j = ceV 0 0
      rw [Fin.sum_univ_two, ceZ_00, ceZ_01, ceU_00, ceU_01, ceV_00]; norm_num
    · change ∑ j, ceZ 1 j * ceU 0 j = ceV 0 1
      rw [Fin.sum_univ_two, ceZ_10, ceZ_11, ceU_00, ceU_01, ceV_01]; norm_num
    · omega
    · change ∑ j, ceZ 0 j * ceU 1 j = ceV 1 0
      rw [Fin.sum_univ_two, ceZ_00, ceZ_01, ceU_10, ceU_11, ceV_10]; norm_num
    · change ∑ j, ceZ 1 j * ceU 1 j = ceV 1 1
      rw [Fin.sum_univ_two, ceZ_10, ceZ_11, ceU_10, ceU_11, ceV_11]; norm_num
    · omega
    · omega
    · omega
    · omega

private lemma cyclicIdx_two_even (q : ℕ) : cyclicIdx 2 (2 * q) = 0 := by
  ext
  simp [cyclicIdx_val]

private lemma cyclicIdx_two_odd (q : ℕ) : cyclicIdx 2 (2 * q + 1) = 1 := by
  ext
  simp [cyclicIdx_val]

private lemma ce_seq_zero_00 : multiSinkhornSeq ceS ceU ceV 0 0 0 = 3 / 4 := by
  rw [multiSinkhornSeq_zero, initPlan_apply, Fin.sum_univ_two, ceS_00, ceS_10]; norm_num

private lemma ce_seq_zero_01 : multiSinkhornSeq ceS ceU ceV 0 0 1 = 1 / 4 := by
  rw [multiSinkhornSeq_zero, initPlan_apply, Fin.sum_univ_two, ceS_01, ceS_11]; norm_num

private lemma ce_seq_zero_10 : multiSinkhornSeq ceS ceU ceV 0 1 0 = 1 / 4 := by
  rw [multiSinkhornSeq_zero, initPlan_apply, Fin.sum_univ_two, ceS_10, ceS_00]; norm_num

private lemma ce_seq_zero_11 : multiSinkhornSeq ceS ceU ceV 0 1 1 = 3 / 4 := by
  rw [multiSinkhornSeq_zero, initPlan_apply, Fin.sum_univ_two, ceS_11, ceS_01]; norm_num

private lemma ce_halfSeq_zero_00 : multiSinkhornHalfSeq ceS ceU ceV 0 0 0 = 9 / 14 := by
  rw [multiSinkhornHalfSeq_eq, singleRowStep_apply, Fin.sum_univ_two, cyclicIdx_two_even 0,
    ce_seq_zero_00, ce_seq_zero_01, ceV_00, ceU_00, ceU_01]
  norm_num

private lemma ce_halfSeq_zero_01 : multiSinkhornHalfSeq ceS ceU ceV 0 0 1 = 3 / 14 := by
  rw [multiSinkhornHalfSeq_eq, singleRowStep_apply, Fin.sum_univ_two, cyclicIdx_two_even 0,
    ce_seq_zero_00, ce_seq_zero_01, ceV_00, ceU_00, ceU_01]
  norm_num

private lemma ce_halfSeq_zero_10 : multiSinkhornHalfSeq ceS ceU ceV 0 1 0 = 3 / 10 := by
  rw [multiSinkhornHalfSeq_eq, singleRowStep_apply, Fin.sum_univ_two, cyclicIdx_two_even 0,
    ce_seq_zero_10, ce_seq_zero_11, ceV_01, ceU_00, ceU_01]
  norm_num

private lemma ce_halfSeq_zero_11 : multiSinkhornHalfSeq ceS ceU ceV 0 1 1 = 9 / 10 := by
  rw [multiSinkhornHalfSeq_eq, singleRowStep_apply, Fin.sum_univ_two, cyclicIdx_two_even 0,
    ce_seq_zero_10, ce_seq_zero_11, ceV_01, ceU_00, ceU_01]
  norm_num

private lemma ce_seq_one_00 : multiSinkhornSeq ceS ceU ceV 1 0 0 = 15 / 22 := by
  rw [multiSinkhornSeq_succ_eq_half, singleColStep_apply_of_ne_zero _ _ _
    (by rw [cyclicIdx_two_even 0, ceU_00]; norm_num), Fin.sum_univ_two, cyclicIdx_two_even 0,
    ce_halfSeq_zero_00, ce_halfSeq_zero_10, ceU_00]
  norm_num

private lemma ce_seq_one_01 : multiSinkhornSeq ceS ceU ceV 1 0 1 = 5 / 26 := by
  rw [multiSinkhornSeq_succ_eq_half, singleColStep_apply_of_ne_zero _ _ _
    (by rw [cyclicIdx_two_even 0, ceU_01]; norm_num), Fin.sum_univ_two, cyclicIdx_two_even 0,
    ce_halfSeq_zero_01, ce_halfSeq_zero_11, ceU_01]
  norm_num

private lemma ce_seq_one_10 : multiSinkhornSeq ceS ceU ceV 1 1 0 = 7 / 22 := by
  rw [multiSinkhornSeq_succ_eq_half, singleColStep_apply_of_ne_zero _ _ _
    (by rw [cyclicIdx_two_even 0, ceU_00]; norm_num), Fin.sum_univ_two, cyclicIdx_two_even 0,
    ce_halfSeq_zero_00, ce_halfSeq_zero_10, ceU_00]
  norm_num

private lemma ce_seq_one_11 : multiSinkhornSeq ceS ceU ceV 1 1 1 = 21 / 26 := by
  rw [multiSinkhornSeq_succ_eq_half, singleColStep_apply_of_ne_zero _ _ _
    (by rw [cyclicIdx_two_even 0, ceU_01]; norm_num), Fin.sum_univ_two, cyclicIdx_two_even 0,
    ce_halfSeq_zero_01, ce_halfSeq_zero_11, ceU_01]
  norm_num

private lemma ce_matrixKLDiv_halfSeq_zero :
    matrixKLDiv ceZ (multiSinkhornHalfSeq ceS ceU ceV 0) (ceU (cyclicIdx 2 0)) =
      (1 / 6) * Real.log (42875 / 19683) := by
  rw [matrixKLDiv_apply, totalMass_apply, cyclicIdx_two_even 0]
  simp only [Fin.sum_univ_two, ce_halfSeq_zero_00, ce_halfSeq_zero_01,
    ce_halfSeq_zero_10, ce_halfSeq_zero_11, ceZ_00, ceZ_01, ceZ_10, ceZ_11, ceU_00, ceU_01]
  have hnum : (1 : ℝ) / (2 + 1) = 1 / 3 := by norm_num
  have h1 : (1 / 2 : ℝ) * 2 * Real.log ((1 / 2) / (9 / 14)) = Real.log (7 / 9) := by norm_num
  have h2 : (1 / 2 : ℝ) * 1 * Real.log ((1 / 2) / (3 / 14)) = (1 / 2) * Real.log (7 / 3) := by
    norm_num
  have h3 : (1 / 2 : ℝ) * 2 * Real.log ((1 / 2) / (3 / 10)) = Real.log (5 / 3) := by norm_num
  have h4 : (1 / 2 : ℝ) * 1 * Real.log ((1 / 2) / (9 / 10)) = (1 / 2) * Real.log (5 / 9) := by
    norm_num
  rw [hnum, h1, h2, h3, h4]
  have hp1 : 2 * Real.log (7 / 9) = Real.log ((7 / 9) ^ 2) := (Real.log_pow (7 / 9) 2).symm
  have hp2 : 2 * Real.log (5 / 3) = Real.log ((5 / 3) ^ 2) := (Real.log_pow (5 / 3) 2).symm
  have hm1 : Real.log ((7 / 9) ^ 2) + Real.log (7 / 3) = Real.log ((7 / 9) ^ 2 * (7 / 3)) :=
    (Real.log_mul (by norm_num) (by norm_num)).symm
  have hm2 : Real.log ((5 / 3) ^ 2) + Real.log (5 / 9) = Real.log ((5 / 3) ^ 2 * (5 / 9)) :=
    (Real.log_mul (by norm_num) (by norm_num)).symm
  have hm3 : Real.log ((7 / 9) ^ 2 * (7 / 3)) + Real.log ((5 / 3) ^ 2 * (5 / 9)) =
      Real.log (42875 / 19683) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  linarith

private lemma ce_matrixKLDiv_seq_one :
    matrixKLDiv ceZ (multiSinkhornSeq ceS ceU ceV 1) (ceU (cyclicIdx 2 (0 + 1))) =
      (1 / 6) * Real.log (3455881 / 1157625) := by
  rw [matrixKLDiv_apply, totalMass_apply, cyclicIdx_two_odd 0]
  simp only [Fin.sum_univ_two, ce_seq_one_00, ce_seq_one_01, ce_seq_one_10,
    ce_seq_one_11, ceZ_00, ceZ_01, ceZ_10, ceZ_11, ceU_10, ceU_11]
  have hnum : (1 : ℝ) / (1 + 2) = 1 / 3 := by norm_num
  have h1 : (1 / 2 : ℝ) * 1 * Real.log ((1 / 2) / (15 / 22)) = (1 / 2) * Real.log (11 / 15) := by
    norm_num
  have h2 : (1 / 2 : ℝ) * 2 * Real.log ((1 / 2) / (5 / 26)) = Real.log (13 / 5) := by norm_num
  have h3 : (1 / 2 : ℝ) * 1 * Real.log ((1 / 2) / (7 / 22)) = (1 / 2) * Real.log (11 / 7) := by
    norm_num
  have h4 : (1 / 2 : ℝ) * 2 * Real.log ((1 / 2) / (21 / 26)) = Real.log (13 / 21) := by norm_num
  rw [hnum, h1, h2, h3, h4]
  have hp1 : 2 * Real.log (13 / 5) = Real.log ((13 / 5) ^ 2) := (Real.log_pow (13 / 5) 2).symm
  have hp2 : 2 * Real.log (13 / 21) = Real.log ((13 / 21) ^ 2) := (Real.log_pow (13 / 21) 2).symm
  have hm1 : Real.log (11 / 15) + Real.log ((13 / 5) ^ 2) =
      Real.log ((11 / 15) * (13 / 5) ^ 2) :=
    (Real.log_mul (by norm_num) (by norm_num)).symm
  have hm2 : Real.log (11 / 7) + Real.log ((13 / 21) ^ 2) =
      Real.log ((11 / 7) * (13 / 21) ^ 2) :=
    (Real.log_mul (by norm_num) (by norm_num)).symm
  have hm3 : Real.log ((11 / 15) * (13 / 5) ^ 2) + Real.log ((11 / 7) * (13 / 21) ^ 2) =
      Real.log (3455881 / 1157625) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  linarith

private lemma ce_col_kl_zero :
    vecKLDiv (normProb (ceU (cyclicIdx 2 0)))
        (normProb (achievedColMarginal (ceU (cyclicIdx 2 0))
          (multiSinkhornHalfSeq ceS ceU ceV 0))) =
      (1 / 3) * Real.log (42875 / 42471) := by
  have hach0 : achievedColMarginal (ceU 0) (multiSinkhornHalfSeq ceS ceU ceV 0) 0 = 66 / 35 := by
    rw [achievedColMarginal_apply, Fin.sum_univ_two, ce_halfSeq_zero_00, ce_halfSeq_zero_10, ceU_00]
    norm_num
  have hach1 : achievedColMarginal (ceU 0) (multiSinkhornHalfSeq ceS ceU ceV 0) 1 = 39 / 35 := by
    rw [achievedColMarginal_apply, Fin.sum_univ_two, ce_halfSeq_zero_01, ce_halfSeq_zero_11, ceU_01]
    norm_num
  rw [cyclicIdx_two_even 0, vecKLDiv_apply, Fin.sum_univ_two, normProb_apply, normProb_apply,
    normProb_apply, normProb_apply, totalMass_apply, totalMass_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, ceU_00, ceU_01, hach0, hach1]
  have h1 : (2 : ℝ) / (2 + 1) * Real.log ((2 / (2 + 1)) / (66 / 35 / (66 / 35 + 39 / 35))) =
      (2 / 3) * Real.log (35 / 33) := by norm_num
  have h2 : (1 : ℝ) / (2 + 1) * Real.log ((1 / (2 + 1)) / (39 / 35 / (66 / 35 + 39 / 35))) =
      (1 / 3) * Real.log (35 / 39) := by norm_num
  rw [h1, h2]
  have hp : 2 * Real.log (35 / 33) = Real.log ((35 / 33) ^ 2) := (Real.log_pow (35 / 33) 2).symm
  have hm : Real.log ((35 / 33) ^ 2) + Real.log (35 / 39) = Real.log (42875 / 42471) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  linarith

/-- Counterexample to the column-step KL identity with shifted marginal index `η' = (t + 1) mod k`:
on `(ceS, ceU, ceV, ceZ)` at `t = 0`, the shifted divergence difference is strictly negative
(`(1 / 6) * log (1838265625 / 2519337249) < 0`) whereas the active column KL divergence is
strictly positive (`(1 / 3) * log (42875 / 42471) > 0`). -/
theorem lemma34_col_step_counterexample :
    let η := cyclicIdx 2 0
    let η' := cyclicIdx 2 (0 + 1)
    matrixKLDiv ceZ (multiSinkhornHalfSeq ceS ceU ceV 0) (ceU η) -
        matrixKLDiv ceZ (multiSinkhornSeq ceS ceU ceV 1) (ceU η') =
      (1 / 6) * Real.log (1838265625 / 2519337249) ∧
    vecKLDiv (normProb (ceU η))
        (normProb (achievedColMarginal (ceU η) (multiSinkhornHalfSeq ceS ceU ceV 0))) =
      (1 / 3) * Real.log (42875 / 42471) ∧
    matrixKLDiv ceZ (multiSinkhornHalfSeq ceS ceU ceV 0) (ceU η) -
        matrixKLDiv ceZ (multiSinkhornSeq ceS ceU ceV 1) (ceU η') < 0 ∧
    0 < vecKLDiv (normProb (ceU η))
        (normProb (achievedColMarginal (ceU η) (multiSinkhornHalfSeq ceS ceU ceV 0))) ∧
    matrixKLDiv ceZ (multiSinkhornHalfSeq ceS ceU ceV 0) (ceU η) -
        matrixKLDiv ceZ (multiSinkhornSeq ceS ceU ceV 1) (ceU η') ≠
      vecKLDiv (normProb (ceU η))
        (normProb (achievedColMarginal (ceU η) (multiSinkhornHalfSeq ceS ceU ceV 0))) := by
  dsimp only
  have hlhs :
      matrixKLDiv ceZ (multiSinkhornHalfSeq ceS ceU ceV 0) (ceU (cyclicIdx 2 0)) -
        matrixKLDiv ceZ (multiSinkhornSeq ceS ceU ceV 1) (ceU (cyclicIdx 2 (0 + 1))) =
      (1 / 6) * Real.log (1838265625 / 2519337249) := by
    rw [ce_matrixKLDiv_halfSeq_zero, ce_matrixKLDiv_seq_one]
    have hdiv : Real.log (42875 / 19683) - Real.log (3455881 / 1157625) =
        Real.log (1838265625 / 2519337249) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      congr 1
      norm_num
    linarith
  have hrhs := ce_col_kl_zero
  have hneg : (1 / 6) * Real.log (1838265625 / 2519337249) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  have hpos : 0 < (1 / 3) * Real.log (42875 / 42471) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨hlhs, hrhs, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-! ### All-Time Non-Convergence on `(ceS, ceU, ceV)` -/

private lemma ce_seq_pos (t : ℕ) (i j : Fin 2) : 0 < multiSinkhornSeq ceS ceU ceV t i j :=
  multiSinkhornSeq_pos ceS_pos ceU_pos ceV_pos t i j

private lemma ce_col_sum (t : ℕ) (j : Fin 2) :
    multiSinkhornSeq ceS ceU ceV t 0 j + multiSinkhornSeq ceS ceU ceV t 1 j = 1 := by
  simpa [Fin.sum_univ_two] using sum_col_multiSinkhornSeq ceS_pos ceU_pos ceV_pos t j

private lemma ce_entry_lt_one (t : ℕ) (i j : Fin 2) : multiSinkhornSeq ceS ceU ceV t i j < 1 := by
  have hsum := ce_col_sum t j
  rcases i with ⟨_ | _ | _, hi⟩
  · change multiSinkhornSeq ceS ceU ceV t 0 j < 1
    linarith [ce_seq_pos t 1 j]
  · change multiSinkhornSeq ceS ceU ceV t 1 j < 1
    linarith [ce_seq_pos t 0 j]
  · omega

private lemma ce_b_eq (t : ℕ) :
    multiSinkhornSeq ceS ceU ceV t 0 1 =
      multiSinkhornSeq ceS ceU ceV t 0 0 / (9 - 8 * multiSinkhornSeq ceS ceU ceV t 0 0) := by
  have hcr := multiSinkhornSeq_crossRatio ceS_pos ceU_pos ceV_pos t 0 1 0 1
  have hceS : (ceS 0 0 * ceS 1 1) / (ceS 0 1 * ceS 1 0) = 9 := by
    rw [ceS_00, ceS_11, ceS_01, ceS_10]; norm_num
  rw [hceS] at hcr
  let a : ℝ := multiSinkhornSeq ceS ceU ceV t 0 0
  let b : ℝ := multiSinkhornSeq ceS ceU ceV t 0 1
  have ha0 : 0 < a := ce_seq_pos t 0 0
  have ha1 : a < 1 := ce_entry_lt_one t 0 0
  have hb0 : 0 < b := ce_seq_pos t 0 1
  have h10 : multiSinkhornSeq ceS ceU ceV t 1 0 = 1 - a := by linarith [ce_col_sum t 0]
  have h11 : multiSinkhornSeq ceS ceU ceV t 1 1 = 1 - b := by linarith [ce_col_sum t 1]
  change (a * multiSinkhornSeq ceS ceU ceV t 1 1) /
      (b * multiSinkhornSeq ceS ceU ceV t 1 0) = 9 at hcr
  rw [h10, h11] at hcr
  change b = a / (9 - 8 * a)
  have hden1 : b * (1 - a) ≠ 0 := mul_ne_zero hb0.ne' (by linarith)
  have hden2 : 9 - 8 * a ≠ 0 := by linarith
  have hcross : a * (1 - b) = 9 * (b * (1 - a)) := (div_eq_iff hden1).mp hcr
  rw [eq_div_iff hden2]
  linarith

private lemma twoByTwo_step_even_alg {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hb : b = a / (9 - 8 * a)) :
    ((a * (3 / 2) / (a * 2 + b * 1)) * 2) /
      ((a * (3 / 2) / (a * 2 + b * 1)) * 2 +
        ((1 - a) * (3 / 2) / ((1 - a) * 2 + (1 - b) * 1)) * 2) =
      (27 - 16 * a) / (46 - 32 * a) := by
  have h1ma : 0 < 1 - a := by linarith
  have h1mb : 0 < 1 - b := by linarith
  have hd_outer : 0 < 46 - 32 * a := by linarith
  rw [eq_div_iff hd_outer.ne']
  field_simp
  rw [hb]
  field_simp [show 9 - a * 8 ≠ 0 by linarith]
  ring

private lemma twoByTwo_step_odd_alg {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hb : b = a / (9 - 8 * a)) :
    ((a * (3 / 2) / (a * 1 + b * 2)) * 1) /
      ((a * (3 / 2) / (a * 1 + b * 2)) * 1 +
        ((1 - a) * (3 / 2) / ((1 - a) * 1 + (1 - b) * 2)) * 1) =
      (27 - 8 * a) / (38 - 16 * a) := by
  have h1ma : 0 < 1 - a := by linarith
  have h1mb : 0 < 1 - b := by linarith
  have hd_outer : 0 < 38 - 16 * a := by linarith
  rw [eq_div_iff hd_outer.ne']
  field_simp
  rw [hb]
  field_simp [show 9 - a * 8 ≠ 0 by linarith]
  ring

private lemma ce_step_even (q : ℕ) :
    multiSinkhornSeq ceS ceU ceV (2 * q + 1) 0 0 =
      (27 - 16 * multiSinkhornSeq ceS ceU ceV (2 * q) 0 0) /
        (46 - 32 * multiSinkhornSeq ceS ceU ceV (2 * q) 0 0) := by
  have h10 : multiSinkhornSeq ceS ceU ceV (2 * q) 1 0 =
      1 - multiSinkhornSeq ceS ceU ceV (2 * q) 0 0 := by linarith [ce_col_sum (2 * q) 0]
  have h11 : multiSinkhornSeq ceS ceU ceV (2 * q) 1 1 =
      1 - multiSinkhornSeq ceS ceU ceV (2 * q) 0 1 := by linarith [ce_col_sum (2 * q) 1]
  rw [multiSinkhornSeq_succ,
    singleColStep_apply_of_ne_zero _ _ _ (by rw [cyclicIdx_two_even q, ceU_00]; norm_num)]
  simp only [Fin.sum_univ_two, singleRowStep_apply, cyclicIdx_two_even q,
    ceU_00, ceU_01, ceV_00, ceV_01, h10, h11, OfNat.ofNat_ne_zero, ↓reduceIte]
  exact twoByTwo_step_even_alg (ce_seq_pos (2 * q) 0 0) (ce_entry_lt_one (2 * q) 0 0)
    (ce_seq_pos (2 * q) 0 1) (ce_entry_lt_one (2 * q) 0 1) (ce_b_eq (2 * q))

private lemma ce_step_odd (q : ℕ) :
    multiSinkhornSeq ceS ceU ceV (2 * q + 2) 0 0 =
      (27 - 8 * multiSinkhornSeq ceS ceU ceV (2 * q + 1) 0 0) /
        (38 - 16 * multiSinkhornSeq ceS ceU ceV (2 * q + 1) 0 0) := by
  have h10 : multiSinkhornSeq ceS ceU ceV (2 * q + 1) 1 0 =
      1 - multiSinkhornSeq ceS ceU ceV (2 * q + 1) 0 0 := by
    linarith [ce_col_sum (2 * q + 1) 0]
  have h11 : multiSinkhornSeq ceS ceU ceV (2 * q + 1) 1 1 =
      1 - multiSinkhornSeq ceS ceU ceV (2 * q + 1) 0 1 := by
    linarith [ce_col_sum (2 * q + 1) 1]
  have hsucc : 2 * q + 2 = (2 * q + 1) + 1 := rfl
  rw [hsucc, multiSinkhornSeq_succ,
    singleColStep_apply_of_ne_zero _ _ _ (by rw [cyclicIdx_two_odd q, ceU_10]; norm_num)]
  simp only [Fin.sum_univ_two, singleRowStep_apply, cyclicIdx_two_odd q,
    ceU_10, ceU_11, ceV_10, ceV_11, h10, h11, one_ne_zero, ↓reduceIte]
  exact twoByTwo_step_odd_alg (ce_seq_pos (2 * q + 1) 0 0) (ce_entry_lt_one (2 * q + 1) 0 0)
    (ce_seq_pos (2 * q + 1) 0 1) (ce_entry_lt_one (2 * q + 1) 0 1) (ce_b_eq (2 * q + 1))

private lemma ce_a_bounds (q : ℕ) :
    (3 / 4 ≤ multiSinkhornSeq ceS ceU ceV (2 * q) 0 0 ∧
        multiSinkhornSeq ceS ceU ceV (2 * q) 0 0 ≤ 4 / 5) ∧
      (13 / 20 ≤ multiSinkhornSeq ceS ceU ceV (2 * q + 1) 0 0 ∧
        multiSinkhornSeq ceS ceU ceV (2 * q + 1) 0 0 ≤ 7 / 10) := by
  induction q with
  | zero =>
    have h0 : multiSinkhornSeq ceS ceU ceV (2 * 0) 0 0 = 3 / 4 := ce_seq_zero_00
    have h1 : multiSinkhornSeq ceS ceU ceV (2 * 0 + 1) 0 0 = 15 / 22 := ce_seq_one_00
    rw [h0, h1]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  | succ q ih =>
    obtain ⟨_, hodd_lo, hodd_hi⟩ := ih
    have hev_eq : 2 * (q + 1) = 2 * q + 2 := by ring
    have hev_lo : 3 / 4 ≤ multiSinkhornSeq ceS ceU ceV (2 * (q + 1)) 0 0 := by
      rw [hev_eq, ce_step_odd q, le_div_iff₀ (by linarith)]
      linarith
    have hev_hi : multiSinkhornSeq ceS ceU ceV (2 * (q + 1)) 0 0 ≤ 4 / 5 := by
      rw [hev_eq, ce_step_odd q, div_le_iff₀ (by linarith)]
      linarith
    refine ⟨⟨hev_lo, hev_hi⟩, ?_, ?_⟩
    · rw [ce_step_even (q + 1), le_div_iff₀ (by linarith)]
      linarith
    · rw [ce_step_even (q + 1), div_le_iff₀ (by linarith)]
      linarith

private lemma ce_multiRowL1Error_ge (t : ℕ) : 1 / 2 ≤ multiRowL1Error ceS ceU ceV t := by
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' t
  · obtain ⟨⟨ha_lo, ha_hi⟩, _⟩ := ce_a_bounds q
    set a : ℝ := multiSinkhornSeq ceS ceU ceV (2 * q) 0 0
    set b : ℝ := multiSinkhornSeq ceS ceU ceV (2 * q) 0 1
    have hb_eq : b = a / (9 - 8 * a) := ce_b_eq (2 * q)
    have hb_lo : 1 / 4 ≤ b := by
      rw [hb_eq, le_div_iff₀ (by linarith)]
      linarith
    have h10 : multiSinkhornSeq ceS ceU ceV (2 * q) 1 0 = 1 - a := by
      linarith [ce_col_sum (2 * q) 0]
    have h11 : multiSinkhornSeq ceS ceU ceV (2 * q) 1 1 = 1 - b := by
      linarith [ce_col_sum (2 * q) 1]
    rw [multiRowL1Error_apply, marginalL1Error_apply, Fin.sum_univ_two,
      achievedRowMarginal_apply, achievedRowMarginal_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      cyclicIdx_two_even q]
    simp only [ceU_00, ceU_01, ceV_00, ceV_01, h10, h11]
    have habs0 : 1 / 4 ≤ |a * 2 + b * 1 - 3 / 2| :=
      le_trans (by linarith) (le_abs_self _)
    have habs1 : 1 / 4 ≤ |(1 - a) * 2 + (1 - b) * 1 - 3 / 2| :=
      le_trans (by linarith) (neg_le_abs _)
    linarith
  · obtain ⟨_, ha_lo, ha_hi⟩ := ce_a_bounds q
    set a : ℝ := multiSinkhornSeq ceS ceU ceV (2 * q + 1) 0 0
    set b : ℝ := multiSinkhornSeq ceS ceU ceV (2 * q + 1) 0 1
    have hb_eq : b = a / (9 - 8 * a) := ce_b_eq (2 * q + 1)
    have hb_hi : b ≤ 7 / 34 := by
      rw [hb_eq, div_le_iff₀ (by linarith)]
      linarith
    have h10 : multiSinkhornSeq ceS ceU ceV (2 * q + 1) 1 0 = 1 - a := by
      linarith [ce_col_sum (2 * q + 1) 0]
    have h11 : multiSinkhornSeq ceS ceU ceV (2 * q + 1) 1 1 = 1 - b := by
      linarith [ce_col_sum (2 * q + 1) 1]
    rw [multiRowL1Error_apply, marginalL1Error_apply, Fin.sum_univ_two,
      achievedRowMarginal_apply, achievedRowMarginal_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      cyclicIdx_two_odd q]
    simp only [ceU_10, ceU_11, ceV_10, ceV_11, h10, h11]
    have habs0 : 1 / 4 ≤ |a * 1 + b * 2 - 3 / 2| :=
      le_trans (by linarith) (neg_le_abs _)
    have habs1 : 1 / 4 ≤ |(1 - a) * 1 + (1 - b) * 2 - 3 / 2| :=
      le_trans (by linarith) (le_abs_self _)
    linarith

private lemma twoByTwo_col_even_alg {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (ha_lo : 3 / 4 ≤ a) (ha_hi : a ≤ 4 / 5) (hb : b = a / (9 - 8 * a)) :
    1 / 12 ≤
      |a * (3 / 2) / (a * 2 + b * 1) * 2 +
          (1 - a) * (3 / 2) / ((1 - a) * 2 + (1 - b) * 1) * 2 - 2| +
      |b * (3 / 2) / (a * 2 + b * 1) * 1 +
          (1 - b) * (3 / 2) / ((1 - a) * 2 + (1 - b) * 1) * 1 - 1| := by
  let c0 : ℝ :=
    a * (3 / 2) / (a * 2 + b * 1) * 2 + (1 - a) * (3 / 2) / ((1 - a) * 2 + (1 - b) * 1) * 2
  let c1 : ℝ :=
    b * (3 / 2) / (a * 2 + b * 1) * 1 + (1 - b) * (3 / 2) / ((1 - a) * 2 + (1 - b) * 1) * 1
  change 1 / 12 ≤ |c0 - 2| + |c1 - 1|
  have h1ma : 0 < 1 - a := by linarith
  have h1mb : 0 < 1 - b := by linarith
  have hd6 : 0 < (19 - 16 * a) * (27 - 16 * a) := mul_pos (by linarith) (by linarith)
  have hc0_eq : 2 - c0 =
      8 * (-32 * a ^ 2 + 62 * a - 27) / ((19 - 16 * a) * (27 - 16 * a)) := by
    rw [eq_div_iff hd6.ne']
    dsimp only [c0]
    field_simp
    rw [hb]
    field_simp [show 9 - a * 8 ≠ 0 by linarith]
    ring
  have hc1_eq : c1 - 1 = 2 - c0 := by
    dsimp only [c0, c1]
    field_simp
    rw [hb]
    field_simp [show 9 - a * 8 ≠ 0 by linarith]
    ring
  have hquad : 3 / 2 ≤ -32 * a ^ 2 + 62 * a - 27 := by
    have hprod : 0 ≤ (a - 3 / 4) * (38 - 32 * a) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hden_le : (19 - 16 * a) * (27 - 16 * a) ≤ 105 := by
    have hmul : (19 - 16 * a) * (27 - 16 * a) ≤ 7 * 15 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    linarith
  have hdiff_ge : 1 / 24 ≤ 2 - c0 := by
    rw [hc0_eq]
    calc (1 : ℝ) / 24 ≤ 12 / 105 := by norm_num
      _ ≤ 8 * (-32 * a ^ 2 + 62 * a - 27) / ((19 - 16 * a) * (27 - 16 * a)) :=
        div_le_div₀ (by linarith) (by linarith) hd6 hden_le
  have habs0 : 1 / 24 ≤ |c0 - 2| := by
    rw [abs_sub_comm]
    exact le_trans hdiff_ge (le_abs_self _)
  have habs1 : 1 / 24 ≤ |c1 - 1| := by
    rw [hc1_eq]
    exact le_trans hdiff_ge (le_abs_self _)
  linarith

private lemma twoByTwo_col_odd_alg {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (ha_lo : 13 / 20 ≤ a) (ha_hi : a ≤ 7 / 10) (hb : b = a / (9 - 8 * a)) :
    1 / 12 ≤
      |a * (3 / 2) / (a * 1 + b * 2) * 1 +
          (1 - a) * (3 / 2) / ((1 - a) * 1 + (1 - b) * 2) * 1 - 1| +
      |b * (3 / 2) / (a * 1 + b * 2) * 2 +
          (1 - b) * (3 / 2) / ((1 - a) * 1 + (1 - b) * 2) * 2 - 2| := by
  let c0 : ℝ :=
    a * (3 / 2) / (a * 1 + b * 2) * 1 + (1 - a) * (3 / 2) / ((1 - a) * 1 + (1 - b) * 2) * 1
  let c1 : ℝ :=
    b * (3 / 2) / (a * 1 + b * 2) * 2 + (1 - b) * (3 / 2) / ((1 - a) * 1 + (1 - b) * 2) * 2
  change 1 / 12 ≤ |c0 - 1| + |c1 - 2|
  have h1ma : 0 < 1 - a := by linarith
  have h1mb : 0 < 1 - b := by linarith
  have hd6 : 0 < (11 - 8 * a) * (27 - 8 * a) := mul_pos (by linarith) (by linarith)
  have hc0_eq : c0 - 1 =
      8 * (16 * a ^ 2 - 46 * a + 27) / ((11 - 8 * a) * (27 - 8 * a)) := by
    rw [eq_div_iff hd6.ne']
    dsimp only [c0]
    field_simp
    rw [hb]
    field_simp [show 9 - a * 8 ≠ 0 by linarith]
    ring
  have hc1_eq : 2 - c1 = c0 - 1 := by
    dsimp only [c0, c1]
    field_simp
    rw [hb]
    field_simp [show 9 - a * 8 ≠ 0 by linarith]
    ring
  have hquad : 66 / 25 ≤ 16 * a ^ 2 - 46 * a + 27 := by
    have hprod : 0 ≤ (7 / 10 - a) * (174 / 5 - 16 * a) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hden_le : (11 - 8 * a) * (27 - 8 * a) ≤ 3161 / 25 := by
    have hmul : (11 - 8 * a) * (27 - 8 * a) ≤ (29 / 5) * (109 / 5) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    linarith
  have hdiff_ge : 1 / 24 ≤ c0 - 1 := by
    rw [hc0_eq]
    calc (1 : ℝ) / 24 ≤ (528 / 25) / (3161 / 25) := by norm_num
      _ ≤ 8 * (16 * a ^ 2 - 46 * a + 27) / ((11 - 8 * a) * (27 - 8 * a)) :=
        div_le_div₀ (by linarith) (by linarith) hd6 hden_le
  have habs0 : 1 / 24 ≤ |c0 - 1| := le_trans hdiff_ge (le_abs_self _)
  have habs1 : 1 / 24 ≤ |c1 - 2| := by
    rw [abs_sub_comm, hc1_eq]
    exact le_trans hdiff_ge (le_abs_self _)
  linarith

private lemma ce_multiColL1Error_ge (t : ℕ) : 1 / 12 ≤ multiColL1Error ceS ceU ceV t := by
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' t
  · obtain ⟨⟨ha_lo, ha_hi⟩, _⟩ := ce_a_bounds q
    have h10 : multiSinkhornSeq ceS ceU ceV (2 * q) 1 0 =
        1 - multiSinkhornSeq ceS ceU ceV (2 * q) 0 0 := by linarith [ce_col_sum (2 * q) 0]
    have h11 : multiSinkhornSeq ceS ceU ceV (2 * q) 1 1 =
        1 - multiSinkhornSeq ceS ceU ceV (2 * q) 0 1 := by linarith [ce_col_sum (2 * q) 1]
    rw [multiColL1Error_apply, marginalL1Error_apply, Fin.sum_univ_two,
      achievedColMarginal_apply, achievedColMarginal_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      multiSinkhornHalfSeq_eq, cyclicIdx_two_even q]
    simp only [singleRowStep_apply, Fin.sum_univ_two, ceU_00, ceU_01, ceV_00, ceV_01, h10, h11,
      OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceIte]
    exact twoByTwo_col_even_alg (ce_seq_pos (2 * q) 0 0) (ce_seq_pos (2 * q) 0 1)
      (ce_entry_lt_one (2 * q) 0 1) ha_lo ha_hi (ce_b_eq (2 * q))
  · obtain ⟨_, ha_lo, ha_hi⟩ := ce_a_bounds q
    have h10 : multiSinkhornSeq ceS ceU ceV (2 * q + 1) 1 0 =
        1 - multiSinkhornSeq ceS ceU ceV (2 * q + 1) 0 0 := by
      linarith [ce_col_sum (2 * q + 1) 0]
    have h11 : multiSinkhornSeq ceS ceU ceV (2 * q + 1) 1 1 =
        1 - multiSinkhornSeq ceS ceU ceV (2 * q + 1) 0 1 := by
      linarith [ce_col_sum (2 * q + 1) 1]
    rw [multiColL1Error_apply, marginalL1Error_apply, Fin.sum_univ_two,
      achievedColMarginal_apply, achievedColMarginal_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      multiSinkhornHalfSeq_eq, cyclicIdx_two_odd q]
    simp only [singleRowStep_apply, Fin.sum_univ_two, ceU_10, ceU_11, ceV_10, ceV_11, h10, h11,
      OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceIte]
    exact twoByTwo_col_odd_alg (ce_seq_pos (2 * q + 1) 0 0) (ce_seq_pos (2 * q + 1) 0 1)
      (ce_entry_lt_one (2 * q + 1) 0 1) ha_lo ha_hi (ce_b_eq (2 * q + 1))

private lemma marginalL1Error_normProb_of_totalMass_eq {r : ℕ} {a b : Fin r → ℝ} {h : ℝ}
    (hh : 0 < h) (ha : totalMass a = h) (hb : totalMass b = h) :
    marginalL1Error (normProb a) (normProb b) = marginalL1Error a b / h := by
  rw [marginalL1Error_apply, marginalL1Error_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normProb_apply, normProb_apply, ha, hb, ← sub_div, abs_div, abs_of_pos hh]

private lemma ceU_totalMass (η : Fin 2) : totalMass (ceU η) = 3 := by
  rcases η with ⟨_ | _ | _, hη⟩
  · change totalMass (ceU 0) = 3
    rw [totalMass_apply, Fin.sum_univ_two, ceU_00, ceU_01]; norm_num
  · change totalMass (ceU 1) = 3
    rw [totalMass_apply, Fin.sum_univ_two, ceU_10, ceU_11]; norm_num
  · omega

private lemma ceV_totalMass (η : Fin 2) : totalMass (ceV η) = 3 := by
  rcases η with ⟨_ | _ | _, hη⟩
  · change totalMass (ceV 0) = 3
    rw [totalMass_apply, Fin.sum_univ_two, ceV_00, ceV_01]; norm_num
  · change totalMass (ceV 1) = 3
    rw [totalMass_apply, Fin.sum_univ_two, ceV_10, ceV_11]; norm_num
  · omega

private lemma totalMass_achievedColMarginal_singleRowStep {m n : ℕ}
    {v : Fin m → ℝ} {u : Fin n → ℝ} {Γ : Matrix (Fin m) (Fin n) ℝ}
    (hden : ∀ i, achievedRowMarginal u Γ i ≠ 0) :
    totalMass (achievedColMarginal u (singleRowStep v u Γ)) = totalMass v := by
  rw [totalMass_apply, totalMass_apply]
  simp_rw [achievedColMarginal_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [achievedRowMarginal_apply] using achievedRowMarginal_singleRowStep (v := v) (u := u)
    (Γ := Γ) (hden i)

private lemma ce_row_kl_ge (t : ℕ) :
    1 / 72 ≤ vecKLDiv (normProb (ceV (cyclicIdx 2 t)))
      (normProb (achievedRowMarginal (ceU (cyclicIdx 2 t)) (multiSinkhornSeq ceS ceU ceV t))) := by
  let η := cyclicIdx 2 t
  let v := ceV η
  let vHat := achievedRowMarginal (ceU η) (multiSinkhornSeq ceS ceU ceV t)
  have hv_pos : ∀ i, 0 < v i := fun i ↦ ceV_pos η i
  have hvHat_pos : ∀ i, 0 < vHat i := fun i ↦ by
    dsimp only [vHat]
    rw [achievedRowMarginal_apply, Fin.sum_univ_two]
    exact add_pos (mul_pos (ce_seq_pos t i 0) (ceU_pos η 0))
      (mul_pos (ce_seq_pos t i 1) (ceU_pos η 1))
  have hv_mass : totalMass v = 3 := ceV_totalMass η
  have hvHat_mass : totalMass vHat = 3 := by
    dsimp only [vHat]
    rw [totalMass_achievedRowMarginal (sum_col_multiSinkhornSeq ceS_pos ceU_pos ceV_pos t),
      ceU_totalMass]
  have hp_mass : totalMass (normProb v) = 1 := by
    rw [totalMass_apply]
    exact sum_normProb_eq_one (by rw [hv_mass]; norm_num)
  have hq_mass : totalMass (normProb vHat) = 1 := by
    rw [totalMass_apply]
    exact sum_normProb_eq_one (by rw [hvHat_mass]; norm_num)
  have hpinsker := marginalL1Error_sq_le_two_mul_vecKLDiv
    (fun i ↦ normProb_nonneg (fun i' ↦ (hv_pos i').le) i) hp_mass
    (fun i ↦ normProb_nonneg (fun i' ↦ (hvHat_pos i').le) i) hq_mass
    (fun i _ ↦ normProb_pos hvHat_pos i)
  have hl1 : 1 / 6 ≤ marginalL1Error (normProb v) (normProb vHat) := by
    rw [marginalL1Error_normProb_of_totalMass_eq (by norm_num) hv_mass hvHat_mass]
    have hrow : 1 / 2 ≤ marginalL1Error v vHat := by
      dsimp only [v, vHat, η]
      rw [← multiRowL1Error_apply ceS ceU ceV t]
      exact ce_multiRowL1Error_ge t
    linarith
  have hsq : (1 / 6 : ℝ) ^ 2 ≤ (marginalL1Error (normProb v) (normProb vHat)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hl1 2
  linarith

private lemma ce_col_kl_ge (t : ℕ) :
    1 / 2592 ≤ vecKLDiv (normProb (ceU (cyclicIdx 2 t)))
      (normProb (achievedColMarginal (ceU (cyclicIdx 2 t))
        (multiSinkhornHalfSeq ceS ceU ceV t))) := by
  let η := cyclicIdx 2 t
  let u := ceU η
  let uHat := achievedColMarginal u (multiSinkhornHalfSeq ceS ceU ceV t)
  have hu_pos : ∀ j, 0 < u j := fun j ↦ ceU_pos η j
  have hhalf_pos : ∀ i j, 0 < multiSinkhornHalfSeq ceS ceU ceV t i j :=
    multiSinkhornHalfSeq_pos ceS_pos ceU_pos ceV_pos t
  have huHat_pos : ∀ j, 0 < uHat j := fun j ↦ by
    dsimp only [uHat]
    rw [achievedColMarginal_apply, Fin.sum_univ_two]
    exact add_pos (mul_pos (hhalf_pos 0 j) (hu_pos j)) (mul_pos (hhalf_pos 1 j) (hu_pos j))
  have hden : ∀ i, achievedRowMarginal u (multiSinkhornSeq ceS ceU ceV t) i ≠ 0 := fun i ↦ by
    rw [achievedRowMarginal_apply, Fin.sum_univ_two]
    exact (add_pos (mul_pos (ce_seq_pos t i 0) (hu_pos 0))
      (mul_pos (ce_seq_pos t i 1) (hu_pos 1))).ne'
  have hu_mass : totalMass u = 3 := ceU_totalMass η
  have huHat_mass : totalMass uHat = 3 := by
    dsimp only [uHat]
    rw [multiSinkhornHalfSeq_eq, totalMass_achievedColMarginal_singleRowStep hden, ceV_totalMass]
  have hp_mass : totalMass (normProb u) = 1 := by
    rw [totalMass_apply]
    exact sum_normProb_eq_one (by rw [hu_mass]; norm_num)
  have hq_mass : totalMass (normProb uHat) = 1 := by
    rw [totalMass_apply]
    exact sum_normProb_eq_one (by rw [huHat_mass]; norm_num)
  have hpinsker := marginalL1Error_sq_le_two_mul_vecKLDiv
    (fun j ↦ normProb_nonneg (fun j' ↦ (hu_pos j').le) j) hp_mass
    (fun j ↦ normProb_nonneg (fun j' ↦ (huHat_pos j').le) j) hq_mass
    (fun j _ ↦ normProb_pos huHat_pos j)
  have hl1 : 1 / 36 ≤ marginalL1Error (normProb u) (normProb uHat) := by
    rw [marginalL1Error_normProb_of_totalMass_eq (by norm_num) hu_mass huHat_mass]
    have hcol : 1 / 12 ≤ marginalL1Error u uHat := by
      dsimp only [u, uHat, η]
      rw [← multiColL1Error_apply ceS ceU ceV t]
      exact ce_multiColL1Error_ge t
    linarith
  have hsq : (1 / 36 : ℝ) ^ 2 ≤ (marginalL1Error (normProb u) (normProb uHat)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hl1 2
  linarith

/-- Uniform positive lower bounds on both $L_1$ marginal errors and normalized KL divergences for
all iterations `t : ℕ` on `(ceS, ceU, ceV, ceZ)`: every entry of `ceS`, `ceU`, `ceV` is strictly
positive, `(ceU, ceV)` is balanced and feasible, yet for every `t : ℕ`, `multiRowL1Error ≥ 1 / 2`,
`multiColL1Error ≥ 1 / 12`, and the row and column normalized KL divergences are at least
`1 / 72` and `1 / 2592`. -/
theorem theorem32_and_corollary35_counterexample :
    (∀ i j, 0 < ceS i j) ∧ (∀ η j, 0 < ceU η j) ∧ (∀ η i, 0 < ceV η i) ∧
    IsBalancedMarginals ceU ceV ∧ IsFeasiblePlan ceU ceV ceZ ∧
    ∀ t : ℕ,
      1 / 2 ≤ multiRowL1Error ceS ceU ceV t ∧
      1 / 12 ≤ multiColL1Error ceS ceU ceV t ∧
      1 / 72 ≤ vecKLDiv (normProb (ceV (cyclicIdx 2 t)))
        (normProb (achievedRowMarginal (ceU (cyclicIdx 2 t)) (multiSinkhornSeq ceS ceU ceV t))) ∧
      1 / 2592 ≤ vecKLDiv (normProb (ceU (cyclicIdx 2 t)))
        (normProb (achievedColMarginal (ceU (cyclicIdx 2 t))
          (multiSinkhornHalfSeq ceS ceU ceV t))) :=
  ⟨ceS_pos, ceU_pos, ceV_pos, ce_balanced, ceZ_feasible, fun t ↦
    ⟨ce_multiRowL1Error_ge t, ce_multiColL1Error_ge t, ce_row_kl_ge t, ce_col_kl_ge t⟩⟩

/-- Refutation of the universal multi-set KL convergence claim (Theorem 3.2): even for strictly
positive `S`, `U`, `V` admitting a strictly positive feasible plan `Z`, there exists `δ > 0`
(`δ = 1 / 5184`) for which neither the active row nor the active column normalized KL divergence
is ever `≤ δ`. -/
theorem theorem32_not_universal :
    ¬ (∀ (m n k : ℕ) [NeZero m] [NeZero n] [NeZero k]
        (S : Matrix (Fin m) (Fin n) ℝ) (U : Fin k → Fin n → ℝ)
        (V : Fin k → Fin m → ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ),
        (∀ i j, 0 < S i j) → (∀ η j, 0 < U η j) → (∀ η i, 0 < V η i) →
        IsFeasiblePlan U V Z → 0 < δ →
        ∃ t : ℕ,
          vecKLDiv (normProb (V (cyclicIdx k t)))
            (normProb (achievedRowMarginal (U (cyclicIdx k t))
              (multiSinkhornSeq S U V t))) ≤ δ ∨
          vecKLDiv (normProb (U (cyclicIdx k t)))
            (normProb (achievedColMarginal (U (cyclicIdx k t))
              (multiSinkhornHalfSeq S U V t))) ≤ δ) := by
  intro h
  obtain ⟨t, ht⟩ := h 2 2 2 ceS ceU ceV ceZ (1 / 5184)
    ceS_pos ceU_pos ceV_pos ceZ_feasible (by norm_num)
  have hrow := ce_row_kl_ge t
  have hcol := ce_col_kl_ge t
  rcases ht with h1 | h2 <;> linarith

/-- Refutation of the universal multi-set $L_1$ convergence claim (Corollary 3.5): even for
strictly positive `S`, `U`, `V` admitting a strictly positive feasible plan `Z`, there exists
`ε > 0` (`ε = 1 / 24`) for which neither `multiRowL1Error` nor `multiColL1Error` is ever `≤ ε`. -/
theorem corollary35_not_universal :
    ¬ (∀ (m n k : ℕ) [NeZero m] [NeZero n] [NeZero k]
        (S : Matrix (Fin m) (Fin n) ℝ) (U : Fin k → Fin n → ℝ)
        (V : Fin k → Fin m → ℝ) (Z : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ),
        (∀ i j, 0 < S i j) → (∀ η j, 0 < U η j) → (∀ η i, 0 < V η i) →
        IsFeasiblePlan U V Z → 0 < ε →
        ∃ t : ℕ, multiRowL1Error S U V t ≤ ε ∨ multiColL1Error S U V t ≤ ε) := by
  intro h
  obtain ⟨t, ht⟩ := h 2 2 2 ceS ceU ceV ceZ (1 / 24)
    ceS_pos ceU_pos ceV_pos ceZ_feasible (by norm_num)
  have hrow := ce_multiRowL1Error_ge t
  have hcol := ce_multiColL1Error_ge t
  rcases ht with h1 | h2 <;> linarith

/-- Real-valued pre-score matrix `W = [[τ * log 3, 0], [0, τ * log 3]]` whose entropic
regularization `exp(W / τ)` equals `ceS`. -/
def ceW (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![τ * Real.log 3, 0], ![0, τ * Real.log 3]]

/-- For any temperature `τ > 0`, `exp(ceW τ / τ) = ceS`. -/
theorem ceW_exp_eq_ceS {τ : ℝ} (hτ : 0 < τ) :
    (ceW τ).map (fun w ↦ Real.exp (w / τ)) = ceS := by
  ext i j
  rw [Matrix.map_apply]
  fin_cases i <;> fin_cases j <;>
    simp [ceW, ceS, mul_div_cancel_left₀ _ hτ.ne', Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-- Refutation of general multi-set entropic-regularized $L_1$ convergence (Appendix C.3, Eq. 38)
for `k ≥ 2`: for every temperature `τ > 0`, `S = exp(ceW τ / τ) = ceS`, `(ceU, ceV, ceZ)` is
strictly positive, balanced, and feasible, yet `multiRowL1Error S ceU ceV t ≥ 1 / 2` and
`multiColL1Error S ceU ceV t ≥ 1 / 12` for all `t : ℕ`. -/
theorem appendixC3_entropic_nonconvergence_counterexample {τ : ℝ} (hτ : 0 < τ) :
    let S := (ceW τ).map fun w ↦ Real.exp (w / τ)
    S = ceS ∧ (∀ η j, 0 < ceU η j) ∧ (∀ η i, 0 < ceV η i) ∧
    IsBalancedMarginals ceU ceV ∧ IsFeasiblePlan ceU ceV ceZ ∧
    ∀ t : ℕ, 1 / 2 ≤ multiRowL1Error S ceU ceV t ∧ 1 / 12 ≤ multiColL1Error S ceU ceV t := by
  have hS : (ceW τ).map (fun w ↦ Real.exp (w / τ)) = ceS := ceW_exp_eq_ceS hτ
  refine ⟨hS, ceU_pos, ceV_pos, ce_balanced, ceZ_feasible, fun t ↦ ?_⟩
  rw [hS]
  exact ⟨ce_multiRowL1Error_ge t, ce_multiColL1Error_ge t⟩

end StrictlyPositiveInstance

/-! ### Binary-Weight `2 × 2` Instance -/

section BinaryWeightInstance

/-- All-ones `2 × 2` score matrix `[[1, 1], [1, 1]]`. -/
def binS : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]

/-- Binary `2 × 2` column-marginal family `u_0 = (1, 0)`, `u_1 = (0, 1)`. -/
def binU : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- Strictly positive `2 × 2` row-marginal family `v_0 = (3 / 4, 1 / 4)`, `v_1 = (1 / 4, 3 / 4)`. -/
def binV : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]

/-- Unique feasible plan `[[3 / 4, 1 / 4], [1 / 4, 3 / 4]]` for `(binU, binV)`. -/
def binZ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]

private lemma binS_00 : binS 0 0 = 1 := rfl
private lemma binS_01 : binS 0 1 = 1 := rfl
private lemma binS_10 : binS 1 0 = 1 := rfl
private lemma binS_11 : binS 1 1 = 1 := rfl

private lemma binU_00 : binU 0 0 = 1 := rfl
private lemma binU_01 : binU 0 1 = 0 := rfl
private lemma binU_10 : binU 1 0 = 0 := rfl
private lemma binU_11 : binU 1 1 = 1 := rfl

private lemma binV_00 : binV 0 0 = 3 / 4 := rfl
private lemma binV_01 : binV 0 1 = 1 / 4 := rfl
private lemma binV_10 : binV 1 0 = 1 / 4 := rfl
private lemma binV_11 : binV 1 1 = 3 / 4 := rfl

private lemma binZ_00 : binZ 0 0 = 3 / 4 := rfl
private lemma binZ_01 : binZ 0 1 = 1 / 4 := rfl
private lemma binZ_10 : binZ 1 0 = 1 / 4 := rfl
private lemma binZ_11 : binZ 1 1 = 3 / 4 := rfl

/-- Every entry of `binS` is strictly positive. -/
theorem binS_pos (i j : Fin 2) : 0 < binS i j := by
  rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
  · change 0 < binS 0 0; rw [binS_00]; norm_num
  · change 0 < binS 0 1; rw [binS_01]; norm_num
  · omega
  · change 0 < binS 1 0; rw [binS_10]; norm_num
  · change 0 < binS 1 1; rw [binS_11]; norm_num
  · omega
  · omega
  · omega
  · omega

/-- Every entry of `binU` lies in `{0, 1}`. -/
theorem binU_binary (η j : Fin 2) : binU η j = 0 ∨ binU η j = 1 := by
  rcases η with ⟨_ | _ | _, hη⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
  · exact Or.inr binU_00
  · exact Or.inl binU_01
  · omega
  · exact Or.inl binU_10
  · exact Or.inr binU_11
  · omega
  · omega
  · omega
  · omega

/-- Every entry of `binV` is strictly positive. -/
theorem binV_pos (η i : Fin 2) : 0 < binV η i := by
  rcases η with ⟨_ | _ | _, hη⟩ <;> rcases i with ⟨_ | _ | _, hi⟩
  · change 0 < binV 0 0; rw [binV_00]; norm_num
  · change 0 < binV 0 1; rw [binV_01]; norm_num
  · omega
  · change 0 < binV 1 0; rw [binV_10]; norm_num
  · change 0 < binV 1 1; rw [binV_11]; norm_num
  · omega
  · omega
  · omega
  · omega

/-- The marginal family `(binU, binV)` satisfies mass balance. -/
theorem bin_balanced : IsBalancedMarginals binU binV := by
  rw [isBalancedMarginals_iff]
  intro η
  rcases η with ⟨_ | _ | _, hη⟩
  · change totalMass (binV 0) = totalMass (binU 0)
    rw [totalMass_apply, totalMass_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      binV_00, binV_01, binU_00, binU_01]
    norm_num
  · change totalMass (binV 1) = totalMass (binU 1)
    rw [totalMass_apply, totalMass_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      binV_10, binV_11, binU_10, binU_11]
    norm_num
  · omega

/-- The matrix `binZ` is a valid feasible plan for `(binU, binV)`. -/
theorem binZ_feasible : IsFeasiblePlan binU binV binZ := by
  rw [isFeasiblePlan_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
    · change 0 ≤ binZ 0 0; rw [binZ_00]; norm_num
    · change 0 ≤ binZ 0 1; rw [binZ_01]; norm_num
    · omega
    · change 0 ≤ binZ 1 0; rw [binZ_10]; norm_num
    · change 0 ≤ binZ 1 1; rw [binZ_11]; norm_num
    · omega
    · omega
    · omega
    · omega
  · intro j
    rcases j with ⟨_ | _ | _, hj⟩
    · change ∑ i, binZ i 0 = 1
      rw [Fin.sum_univ_two, binZ_00, binZ_10]; norm_num
    · change ∑ i, binZ i 1 = 1
      rw [Fin.sum_univ_two, binZ_01, binZ_11]; norm_num
    · omega
  · intro η i
    rcases η with ⟨_ | _ | _, hη⟩ <;> rcases i with ⟨_ | _ | _, hi⟩
    · change ∑ j, binZ 0 j * binU 0 j = binV 0 0
      rw [Fin.sum_univ_two, binZ_00, binZ_01, binU_00, binU_01, binV_00]; norm_num
    · change ∑ j, binZ 1 j * binU 0 j = binV 0 1
      rw [Fin.sum_univ_two, binZ_10, binZ_11, binU_00, binU_01, binV_01]; norm_num
    · omega
    · change ∑ j, binZ 0 j * binU 1 j = binV 1 0
      rw [Fin.sum_univ_two, binZ_00, binZ_01, binU_10, binU_11, binV_10]; norm_num
    · change ∑ j, binZ 1 j * binU 1 j = binV 1 1
      rw [Fin.sum_univ_two, binZ_10, binZ_11, binU_10, binU_11, binV_11]; norm_num
    · omega
    · omega
    · omega
    · omega

/-- The matrix `binZ` is the unique feasible plan for `(binU, binV)`. -/
theorem binZ_unique (Z : Matrix (Fin 2) (Fin 2) ℝ) (hZ : IsFeasiblePlan binU binV Z) :
    Z = binZ := by
  rw [isFeasiblePlan_iff] at hZ
  obtain ⟨_, _, hmarg⟩ := hZ
  ext i j
  rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
  · have h := hmarg 0 0
    rw [Fin.sum_univ_two, binU_00, binU_01, binV_00] at h
    change Z 0 0 = binZ 0 0
    rw [binZ_00]
    linarith
  · have h := hmarg 1 0
    rw [Fin.sum_univ_two, binU_10, binU_11, binV_10] at h
    change Z 0 1 = binZ 0 1
    rw [binZ_01]
    linarith
  · omega
  · have h := hmarg 0 1
    rw [Fin.sum_univ_two, binU_00, binU_01, binV_01] at h
    change Z 1 0 = binZ 1 0
    rw [binZ_10]
    linarith
  · have h := hmarg 1 1
    rw [Fin.sum_univ_two, binU_10, binU_11, binV_11] at h
    change Z 1 1 = binZ 1 1
    rw [binZ_11]
    linarith
  · omega
  · omega
  · omega
  · omega

/-- Counterexample to the rank-1 diagonal scaling claim for binary `u_{η, j} ∈ {0, c}`:
on `(binS, binU, binV)`, `binZ` is the unique feasible plan, yet `binZ` cannot be written in the
form `Z i j = a i * binS i j * b j` because `binZ 0 0 * binZ 1 1 ≠ binZ 0 1 * binZ 1 0`. -/
theorem appendixC_rankOne_factorization_counterexample :
    (∀ i j, 0 < binS i j) ∧ (∀ η j, binU η j = 0 ∨ binU η j = 1) ∧
    (∀ η i, 0 < binV η i) ∧ IsBalancedMarginals binU binV ∧
    IsFeasiblePlan binU binV binZ ∧ (∀ Z, IsFeasiblePlan binU binV Z → Z = binZ) ∧
    ¬ ∃ (a b : Fin 2 → ℝ), ∀ i j, binZ i j = a i * binS i j * b j := by
  refine ⟨binS_pos, binU_binary, binV_pos, bin_balanced, binZ_feasible, binZ_unique, ?_⟩
  rintro ⟨a, b, hfac⟩
  have h00 : binZ 0 0 = a 0 * b 0 := by simpa [binS_00] using hfac 0 0
  have h01 : binZ 0 1 = a 0 * b 1 := by simpa [binS_01] using hfac 0 1
  have h10 : binZ 1 0 = a 1 * b 0 := by simpa [binS_10] using hfac 1 0
  have h11 : binZ 1 1 = a 1 * b 1 := by simpa [binS_11] using hfac 1 1
  have hdet : binZ 0 0 * binZ 1 1 = binZ 0 1 * binZ 1 0 := by
    rw [h00, h01, h10, h11]
    ring
  rw [binZ_00, binZ_01, binZ_10, binZ_11] at hdet
  norm_num at hdet

private lemma bin_seq_zero (i j : Fin 2) :
    multiSinkhornSeq binS binU binV 0 i j = 1 / 2 := by
  rw [multiSinkhornSeq_zero, initPlan_apply, Fin.sum_univ_two]
  rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
  · change binS 0 0 / (binS 0 0 + binS 1 0) = 1 / 2
    rw [binS_00, binS_10]; norm_num
  · change binS 0 1 / (binS 0 1 + binS 1 1) = 1 / 2
    rw [binS_01, binS_11]; norm_num
  · omega
  · change binS 1 0 / (binS 0 0 + binS 1 0) = 1 / 2
    rw [binS_10, binS_00]; norm_num
  · change binS 1 1 / (binS 0 1 + binS 1 1) = 1 / 2
    rw [binS_11, binS_01]; norm_num
  · omega
  · omega
  · omega
  · omega

private lemma bin_seq_one :
    multiSinkhornSeq binS binU binV 1 0 0 = 3 / 4 ∧
    multiSinkhornSeq binS binU binV 1 0 1 = 1 / 2 ∧
    multiSinkhornSeq binS binU binV 1 1 0 = 1 / 4 ∧
    multiSinkhornSeq binS binU binV 1 1 1 = 1 / 2 := by
  change multiSinkhornSeq binS binU binV (0 + 1) 0 0 = 3 / 4 ∧
    multiSinkhornSeq binS binU binV (0 + 1) 0 1 = 1 / 2 ∧
    multiSinkhornSeq binS binU binV (0 + 1) 1 0 = 1 / 4 ∧
    multiSinkhornSeq binS binU binV (0 + 1) 1 1 = 1 / 2
  rw [multiSinkhornSeq_succ, cyclicIdx_two_even 0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [singleColStep_apply_of_ne_zero _ _ _ (by rw [binU_00]; norm_num), Fin.sum_univ_two,
      singleRowStep_apply_of_ne_zero _ _ _ _ (by rw [binU_00]; norm_num),
      singleRowStep_apply_of_ne_zero _ _ _ _ (by rw [binU_00]; norm_num),
      Fin.sum_univ_two, Fin.sum_univ_two,
      bin_seq_zero, bin_seq_zero, bin_seq_zero, bin_seq_zero, binU_00, binU_01, binV_00, binV_01]
    norm_num
  · rw [singleColStep_apply_of_zero _ _ _ binU_01,
      singleRowStep_apply_of_zero _ _ _ _ binU_01, bin_seq_zero]
  · rw [singleColStep_apply_of_ne_zero _ _ _ (by rw [binU_00]; norm_num), Fin.sum_univ_two,
      singleRowStep_apply_of_ne_zero _ _ _ _ (by rw [binU_00]; norm_num),
      singleRowStep_apply_of_ne_zero _ _ _ _ (by rw [binU_00]; norm_num),
      Fin.sum_univ_two, Fin.sum_univ_two,
      bin_seq_zero, bin_seq_zero, bin_seq_zero, bin_seq_zero, binU_00, binU_01, binV_00, binV_01]
    norm_num
  · rw [singleColStep_apply_of_zero _ _ _ binU_01,
      singleRowStep_apply_of_zero _ _ _ _ binU_01, bin_seq_zero]

private lemma bin_seq_two : multiSinkhornSeq binS binU binV 2 = binZ := by
  obtain ⟨h00, h01, h10, h11⟩ := bin_seq_one
  change multiSinkhornSeq binS binU binV (1 + 1) = binZ
  rw [multiSinkhornSeq_succ, cyclicIdx_two_odd 0]
  ext i j
  rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
  · change singleColStep (binU 1) (singleRowStep (binV 1) (binU 1) _) 0 0 = binZ 0 0
    rw [singleColStep_apply_of_zero _ _ _ binU_10,
      singleRowStep_apply_of_zero _ _ _ _ binU_10, h00, binZ_00]
  · change singleColStep (binU 1) (singleRowStep (binV 1) (binU 1) _) 0 1 = binZ 0 1
    rw [singleColStep_apply_of_ne_zero _ _ _ (by rw [binU_11]; norm_num), Fin.sum_univ_two,
      singleRowStep_apply_of_ne_zero _ _ _ _ (by rw [binU_11]; norm_num),
      singleRowStep_apply_of_ne_zero _ _ _ _ (by rw [binU_11]; norm_num),
      Fin.sum_univ_two, Fin.sum_univ_two,
      h00, h01, h10, h11, binU_10, binU_11, binV_10, binV_11, binZ_01]
    norm_num
  · omega
  · change singleColStep (binU 1) (singleRowStep (binV 1) (binU 1) _) 1 0 = binZ 1 0
    rw [singleColStep_apply_of_zero _ _ _ binU_10,
      singleRowStep_apply_of_zero _ _ _ _ binU_10, h10, binZ_10]
  · change singleColStep (binU 1) (singleRowStep (binV 1) (binU 1) _) 1 1 = binZ 1 1
    rw [singleColStep_apply_of_ne_zero _ _ _ (by rw [binU_11]; norm_num), Fin.sum_univ_two,
      singleRowStep_apply_of_ne_zero _ _ _ _ (by rw [binU_11]; norm_num),
      singleRowStep_apply_of_ne_zero _ _ _ _ (by rw [binU_11]; norm_num),
      Fin.sum_univ_two, Fin.sum_univ_two,
      h00, h01, h10, h11, binU_10, binU_11, binV_10, binV_11, binZ_11]
    norm_num
  · omega
  · omega
  · omega
  · omega

private lemma bin_fixed_row (η : Fin 2) :
    singleRowStep (binV η) (binU η) binZ = binZ := by
  ext i j
  rw [singleRowStep_apply]
  split_ifs with huj
  · rfl
  · have hrow : ∑ j', binZ i j' * binU η j' = binV η i :=
      ((isFeasiblePlan_iff binU binV binZ).mp binZ_feasible).2.2 η i
    rw [hrow, mul_div_cancel_right₀ _ (binV_pos η i).ne']

private lemma bin_fixed_col (η : Fin 2) :
    singleColStep (binU η) binZ = binZ := by
  ext i j
  rw [singleColStep_apply]
  split_ifs with huj
  · rfl
  · have hcol : ∑ i', binZ i' j * binU η j = binU η j := by
      rw [← Finset.sum_mul, ((isFeasiblePlan_iff binU binV binZ).mp binZ_feasible).2.1 j, one_mul]
    rw [hcol, mul_div_cancel_right₀ _ huj]

private lemma bin_seq_ge_two {t : ℕ} (ht : 2 ≤ t) :
    multiSinkhornSeq binS binU binV t = binZ ∧
      multiSinkhornHalfSeq binS binU binV t = binZ := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, (Nat.sub_add_cancel ht).symm⟩
  have hseq : ∀ m : ℕ, multiSinkhornSeq binS binU binV (m + 2) = binZ := by
    intro m
    induction m with
    | zero => exact bin_seq_two
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 by ring, multiSinkhornSeq_succ, ih,
        bin_fixed_row, bin_fixed_col]
  refine ⟨hseq m, ?_⟩
  rw [multiSinkhornHalfSeq_eq, hseq m, bin_fixed_row]

/-- Under symmetric zero-weight skipping (`u_{η,j} = 0` per Appendix C.1), the binary-weight
instance `(binS, binU, binV)` reaches the unique feasible plan `binZ` in 2 iterations and remains
exact (`multiRowL1Error = 0` and `multiColL1Error = 0`) for all `t ≥ 2`. -/
theorem binS_binU_binV_converges :
    (∀ i j, 0 < binS i j) ∧ (∀ η j, binU η j = 0 ∨ binU η j = 1) ∧
    (∀ η i, 0 < binV η i) ∧ IsBalancedMarginals binU binV ∧ IsFeasiblePlan binU binV binZ ∧
    multiSinkhornSeq binS binU binV 2 = binZ ∧
    ∀ t : ℕ, 2 ≤ t →
      multiSinkhornSeq binS binU binV t = binZ ∧
      multiSinkhornHalfSeq binS binU binV t = binZ ∧
      multiRowL1Error binS binU binV t = 0 ∧
      multiColL1Error binS binU binV t = 0 := by
  refine ⟨binS_pos, binU_binary, binV_pos, bin_balanced, binZ_feasible, bin_seq_two,
    fun t ht ↦ ?_⟩
  obtain ⟨hfull, hhalf⟩ := bin_seq_ge_two ht
  refine ⟨hfull, hhalf, ?_, ?_⟩
  · rw [multiRowL1Error_apply, hfull]
    have hrow : achievedRowMarginal (binU (cyclicIdx 2 t)) binZ = binV (cyclicIdx 2 t) := by
      ext i
      rw [achievedRowMarginal_apply]
      exact ((isFeasiblePlan_iff binU binV binZ).mp binZ_feasible).2.2 (cyclicIdx 2 t) i
    rw [hrow, marginalL1Error_self]
  · rw [multiColL1Error_apply, hhalf]
    have hcol : achievedColMarginal (binU (cyclicIdx 2 t)) binZ = binU (cyclicIdx 2 t) := by
      ext j
      rw [achievedColMarginal_apply]
      exact binZ_feasible.col_marginal_eq (cyclicIdx 2 t) j
    rw [hcol, marginalL1Error_self]

/-- Literal row-normalization step of Eq. (7) / Algorithm 2 without skipping `u j = 0`. -/
def unskippedRowStep {m n : ℕ} (v : Fin m → ℝ) (u : Fin n → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Γ i j * v i / ∑ j', Γ i j' * u j'

private lemma unskippedRowStep_apply {m n : ℕ} (v : Fin m → ℝ) (u : Fin n → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    unskippedRowStep v u Γ i j = Γ i j * v i / ∑ j', Γ i j' * u j' := (rfl)

/-- Multi-set Sinkhorn sequence using `unskippedRowStep` (row normalization without `u j = 0`
skipping) and `singleColStep` (column normalization skipping `u j = 0`). -/
def unskippedMultiSinkhornSeq {m n k : ℕ} [NeZero k]
    (S : Matrix (Fin m) (Fin n) ℝ) (U : Fin k → Fin n → ℝ)
    (V : Fin k → Fin m → ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => initPlan S
  | t + 1 =>
    let η := cyclicIdx k t
    singleColStep (U η) (unskippedRowStep (V η) (U η) (unskippedMultiSinkhornSeq S U V t))

private lemma unskippedMultiSinkhornSeq_zero {m n k : ℕ} [NeZero k]
    (S : Matrix (Fin m) (Fin n) ℝ) (U : Fin k → Fin n → ℝ)
    (V : Fin k → Fin m → ℝ) :
    unskippedMultiSinkhornSeq S U V 0 = initPlan S := (rfl)

private lemma unskippedMultiSinkhornSeq_succ {m n k : ℕ} [NeZero k]
    (S : Matrix (Fin m) (Fin n) ℝ) (U : Fin k → Fin n → ℝ)
    (V : Fin k → Fin m → ℝ) (t : ℕ) :
    unskippedMultiSinkhornSeq S U V (t + 1) =
      singleColStep (U (cyclicIdx k t))
        (unskippedRowStep (V (cyclicIdx k t)) (U (cyclicIdx k t))
          (unskippedMultiSinkhornSeq S U V t)) := (rfl)

private lemma unskipped_bin_seq_zero (i j : Fin 2) :
    unskippedMultiSinkhornSeq binS binU binV 0 i j = 1 / 2 := by
  rw [unskippedMultiSinkhornSeq_zero]
  simpa [multiSinkhornSeq_zero] using bin_seq_zero i j

private lemma unskipped_bin_step_from_two (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : Γ 0 0 = 1 / 4) (h01 : Γ 0 1 = 1 / 4) (h10 : Γ 1 0 = 3 / 4) (h11 : Γ 1 1 = 3 / 4) :
    singleColStep (binU 0) (unskippedRowStep (binV 0) (binU 0) Γ) 0 0 = 3 / 4 ∧
    singleColStep (binU 0) (unskippedRowStep (binV 0) (binU 0) Γ) 0 1 = 3 / 4 ∧
    singleColStep (binU 0) (unskippedRowStep (binV 0) (binU 0) Γ) 1 0 = 1 / 4 ∧
    singleColStep (binU 0) (unskippedRowStep (binV 0) (binU 0) Γ) 1 1 = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [singleColStep_apply_of_ne_zero _ _ _ (by rw [binU_00]; norm_num), Fin.sum_univ_two,
      unskippedRowStep_apply, unskippedRowStep_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      h00, h01, h10, h11, binU_00, binU_01, binV_00, binV_01]
    norm_num
  · rw [singleColStep_apply_of_zero _ _ _ binU_01, unskippedRowStep_apply, Fin.sum_univ_two,
      h00, h01, binU_00, binU_01, binV_00]
    norm_num
  · rw [singleColStep_apply_of_ne_zero _ _ _ (by rw [binU_00]; norm_num), Fin.sum_univ_two,
      unskippedRowStep_apply, unskippedRowStep_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      h00, h01, h10, h11, binU_00, binU_01, binV_00, binV_01]
    norm_num
  · rw [singleColStep_apply_of_zero _ _ _ binU_01, unskippedRowStep_apply, Fin.sum_univ_two,
      h10, h11, binU_00, binU_01, binV_01]
    norm_num

private lemma unskipped_bin_step_from_one (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : Γ 0 0 = 3 / 4) (h01 : Γ 0 1 = 3 / 4) (h10 : Γ 1 0 = 1 / 4) (h11 : Γ 1 1 = 1 / 4) :
    singleColStep (binU 1) (unskippedRowStep (binV 1) (binU 1) Γ) 0 0 = 1 / 4 ∧
    singleColStep (binU 1) (unskippedRowStep (binV 1) (binU 1) Γ) 0 1 = 1 / 4 ∧
    singleColStep (binU 1) (unskippedRowStep (binV 1) (binU 1) Γ) 1 0 = 3 / 4 ∧
    singleColStep (binU 1) (unskippedRowStep (binV 1) (binU 1) Γ) 1 1 = 3 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [singleColStep_apply_of_zero _ _ _ binU_10, unskippedRowStep_apply, Fin.sum_univ_two,
      h00, h01, binU_10, binU_11, binV_10]
    norm_num
  · rw [singleColStep_apply_of_ne_zero _ _ _ (by rw [binU_11]; norm_num), Fin.sum_univ_two,
      unskippedRowStep_apply, unskippedRowStep_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      h00, h01, h10, h11, binU_10, binU_11, binV_10, binV_11]
    norm_num
  · rw [singleColStep_apply_of_zero _ _ _ binU_10, unskippedRowStep_apply, Fin.sum_univ_two,
      h10, h11, binU_10, binU_11, binV_11]
    norm_num
  · rw [singleColStep_apply_of_ne_zero _ _ _ (by rw [binU_11]; norm_num), Fin.sum_univ_two,
      unskippedRowStep_apply, unskippedRowStep_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      h00, h01, h10, h11, binU_10, binU_11, binV_10, binV_11]
    norm_num

private lemma unskipped_bin_seq_one :
    unskippedMultiSinkhornSeq binS binU binV 1 0 0 = 3 / 4 ∧
    unskippedMultiSinkhornSeq binS binU binV 1 0 1 = 3 / 4 ∧
    unskippedMultiSinkhornSeq binS binU binV 1 1 0 = 1 / 4 ∧
    unskippedMultiSinkhornSeq binS binU binV 1 1 1 = 1 / 4 := by
  change unskippedMultiSinkhornSeq binS binU binV (0 + 1) 0 0 = 3 / 4 ∧
    unskippedMultiSinkhornSeq binS binU binV (0 + 1) 0 1 = 3 / 4 ∧
    unskippedMultiSinkhornSeq binS binU binV (0 + 1) 1 0 = 1 / 4 ∧
    unskippedMultiSinkhornSeq binS binU binV (0 + 1) 1 1 = 1 / 4
  rw [unskippedMultiSinkhornSeq_succ, cyclicIdx_two_even 0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [singleColStep_apply_of_ne_zero _ _ _ (by rw [binU_00]; norm_num), Fin.sum_univ_two,
      unskippedRowStep_apply, unskippedRowStep_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      unskipped_bin_seq_zero, unskipped_bin_seq_zero, unskipped_bin_seq_zero,
      unskipped_bin_seq_zero, binU_00, binU_01, binV_00, binV_01]
    norm_num
  · rw [singleColStep_apply_of_zero _ _ _ binU_01, unskippedRowStep_apply, Fin.sum_univ_two,
      unskipped_bin_seq_zero, unskipped_bin_seq_zero, binU_00, binU_01, binV_00]
    norm_num
  · rw [singleColStep_apply_of_ne_zero _ _ _ (by rw [binU_00]; norm_num), Fin.sum_univ_two,
      unskippedRowStep_apply, unskippedRowStep_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      unskipped_bin_seq_zero, unskipped_bin_seq_zero, unskipped_bin_seq_zero,
      unskipped_bin_seq_zero, binU_00, binU_01, binV_00, binV_01]
    norm_num
  · rw [singleColStep_apply_of_zero _ _ _ binU_01, unskippedRowStep_apply, Fin.sum_univ_two,
      unskipped_bin_seq_zero, unskipped_bin_seq_zero, binU_00, binU_01, binV_01]
    norm_num

private lemma unskipped_bin_seq_cycle (q : ℕ) :
    (unskippedMultiSinkhornSeq binS binU binV (2 * q + 1) 0 0 = 3 / 4 ∧
      unskippedMultiSinkhornSeq binS binU binV (2 * q + 1) 0 1 = 3 / 4 ∧
      unskippedMultiSinkhornSeq binS binU binV (2 * q + 1) 1 0 = 1 / 4 ∧
      unskippedMultiSinkhornSeq binS binU binV (2 * q + 1) 1 1 = 1 / 4) ∧
    (unskippedMultiSinkhornSeq binS binU binV (2 * q + 2) 0 0 = 1 / 4 ∧
      unskippedMultiSinkhornSeq binS binU binV (2 * q + 2) 0 1 = 1 / 4 ∧
      unskippedMultiSinkhornSeq binS binU binV (2 * q + 2) 1 0 = 3 / 4 ∧
      unskippedMultiSinkhornSeq binS binU binV (2 * q + 2) 1 1 = 3 / 4) := by
  induction q with
  | zero =>
    obtain ⟨h00, h01, h10, h11⟩ := unskipped_bin_seq_one
    refine ⟨⟨h00, h01, h10, h11⟩, ?_⟩
    have hsucc : 2 * 0 + 2 = 1 + 1 := rfl
    rw [hsucc, unskippedMultiSinkhornSeq_succ, cyclicIdx_two_odd 0]
    exact unskipped_bin_step_from_one _ h00 h01 h10 h11
  | succ q ih =>
    obtain ⟨_, e00, e01, e10, e11⟩ := ih
    have hodd_eq : 2 * (q + 1) + 1 = (2 * q + 2) + 1 := by ring
    have hodd :
        unskippedMultiSinkhornSeq binS binU binV (2 * (q + 1) + 1) 0 0 = 3 / 4 ∧
        unskippedMultiSinkhornSeq binS binU binV (2 * (q + 1) + 1) 0 1 = 3 / 4 ∧
        unskippedMultiSinkhornSeq binS binU binV (2 * (q + 1) + 1) 1 0 = 1 / 4 ∧
        unskippedMultiSinkhornSeq binS binU binV (2 * (q + 1) + 1) 1 1 = 1 / 4 := by
      have hcyc : cyclicIdx 2 (2 * q + 2) = 0 := by
        rw [show 2 * q + 2 = 2 * (q + 1) by ring]
        exact cyclicIdx_two_even (q + 1)
      rw [hodd_eq, unskippedMultiSinkhornSeq_succ (t := 2 * q + 2), hcyc]
      exact unskipped_bin_step_from_two _ e00 e01 e10 e11
    obtain ⟨o00, o01, o10, o11⟩ := hodd
    have hev_eq : 2 * (q + 1) + 2 = (2 * (q + 1) + 1) + 1 := by ring
    refine ⟨⟨o00, o01, o10, o11⟩, ?_⟩
    rw [hev_eq, unskippedMultiSinkhornSeq_succ (t := 2 * (q + 1) + 1), cyclicIdx_two_odd (q + 1)]
    exact unskipped_bin_step_from_one _ o00 o01 o10 o11

/-- Non-convergence for binary weights `u_{η, j} ∈ {0, 1}` when the row step is implemented
literally as Eq. (7) (`unskippedRowStep`, without skipping `u_{η, j} = 0`): on
`(binS, binU, binV, binZ)`, for every `t ≥ 1`, `unskippedMultiSinkhornSeq binS binU binV t`
oscillates in a period-2 cycle with active row `L₁` error `1` and active row normalized KL
divergence `(1 / 2) * Real.log 3 > 0`. (Contrast `binS_binU_binV_converges`, where symmetric
zero-weight skipping in `singleRowStep` achieves exact convergence at `t = 2`.) -/
theorem binaryU_nonconvergence_counterexample :
    (∀ i j, 0 < binS i j) ∧ (∀ η j, binU η j = 0 ∨ binU η j = 1) ∧
    (∀ η i, 0 < binV η i) ∧ IsBalancedMarginals binU binV ∧ IsFeasiblePlan binU binV binZ ∧
    ∀ t : ℕ, 1 ≤ t →
      marginalL1Error (binV (cyclicIdx 2 t))
          (achievedRowMarginal (binU (cyclicIdx 2 t))
            (unskippedMultiSinkhornSeq binS binU binV t)) = 1 ∧
      vecKLDiv (normProb (binV (cyclicIdx 2 t)))
          (normProb (achievedRowMarginal (binU (cyclicIdx 2 t))
            (unskippedMultiSinkhornSeq binS binU binV t))) =
        (1 / 2) * Real.log 3 ∧
      0 < vecKLDiv (normProb (binV (cyclicIdx 2 t)))
        (normProb (achievedRowMarginal (binU (cyclicIdx 2 t))
          (unskippedMultiSinkhornSeq binS binU binV t))) := by
  refine ⟨binS_pos, binU_binary, binV_pos, bin_balanced, binZ_feasible, fun t ht ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨⟨o00, o01, o10, o11⟩, _⟩ := unskipped_bin_seq_cycle q
    have hach0 : achievedRowMarginal (binU 1)
        (unskippedMultiSinkhornSeq binS binU binV (2 * q + 1)) 0 = 3 / 4 := by
      rw [achievedRowMarginal_apply, Fin.sum_univ_two, o00, o01, binU_10, binU_11]; norm_num
    have hach1 : achievedRowMarginal (binU 1)
        (unskippedMultiSinkhornSeq binS binU binV (2 * q + 1)) 1 = 1 / 4 := by
      rw [achievedRowMarginal_apply, Fin.sum_univ_two, o10, o11, binU_10, binU_11]; norm_num
    have hl1 : marginalL1Error (binV (cyclicIdx 2 (2 * q + 1)))
        (achievedRowMarginal (binU (cyclicIdx 2 (2 * q + 1)))
          (unskippedMultiSinkhornSeq binS binU binV (2 * q + 1))) = 1 := by
      rw [cyclicIdx_two_odd q, marginalL1Error_apply, Fin.sum_univ_two,
        hach0, hach1, binV_10, binV_11]
      norm_num
    have hkl : vecKLDiv (normProb (binV (cyclicIdx 2 (2 * q + 1))))
        (normProb (achievedRowMarginal (binU (cyclicIdx 2 (2 * q + 1)))
          (unskippedMultiSinkhornSeq binS binU binV (2 * q + 1)))) = (1 / 2) * Real.log 3 := by
      rw [cyclicIdx_two_odd q, vecKLDiv_apply, Fin.sum_univ_two, normProb_apply, normProb_apply,
        normProb_apply, normProb_apply, totalMass_apply, totalMass_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, hach0, hach1, binV_10, binV_11]
      have h1 : (1 / 4 : ℝ) / (1 / 4 + 3 / 4) *
          Real.log ((1 / 4 / (1 / 4 + 3 / 4)) / (3 / 4 / (3 / 4 + 1 / 4))) =
          (1 / 4) * Real.log (1 / 3) := by norm_num
      have h2 : (3 / 4 : ℝ) / (1 / 4 + 3 / 4) *
          Real.log ((3 / 4 / (1 / 4 + 3 / 4)) / (1 / 4 / (3 / 4 + 1 / 4))) =
          (3 / 4) * Real.log 3 := by norm_num
      have hlog : Real.log ((1 : ℝ) / 3) = -Real.log 3 := by
        rw [one_div, Real.log_inv]
      rw [h1, h2, hlog]
      ring
    exact ⟨hl1, hkl, by rw [hkl]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩
  · obtain ⟨_, e00, e01, e10, e11⟩ := unskipped_bin_seq_cycle q
    have hev_eq : (2 * q + 1) + 1 = 2 * q + 2 := rfl
    have hidx : cyclicIdx 2 ((2 * q + 1) + 1) = 0 := by
      rw [hev_eq]
      exact cyclicIdx_two_even (q + 1)
    have hach0 : achievedRowMarginal (binU 0)
        (unskippedMultiSinkhornSeq binS binU binV ((2 * q + 1) + 1)) 0 = 1 / 4 := by
      rw [achievedRowMarginal_apply, Fin.sum_univ_two, hev_eq, e00, e01, binU_00, binU_01]; norm_num
    have hach1 : achievedRowMarginal (binU 0)
        (unskippedMultiSinkhornSeq binS binU binV ((2 * q + 1) + 1)) 1 = 3 / 4 := by
      rw [achievedRowMarginal_apply, Fin.sum_univ_two, hev_eq, e10, e11, binU_00, binU_01]; norm_num
    have hl1 : marginalL1Error (binV (cyclicIdx 2 ((2 * q + 1) + 1)))
        (achievedRowMarginal (binU (cyclicIdx 2 ((2 * q + 1) + 1)))
          (unskippedMultiSinkhornSeq binS binU binV ((2 * q + 1) + 1))) = 1 := by
      rw [hidx, marginalL1Error_apply, Fin.sum_univ_two,
        hach0, hach1, binV_00, binV_01]
      norm_num
    have hkl : vecKLDiv (normProb (binV (cyclicIdx 2 ((2 * q + 1) + 1))))
        (normProb (achievedRowMarginal (binU (cyclicIdx 2 ((2 * q + 1) + 1)))
          (unskippedMultiSinkhornSeq binS binU binV ((2 * q + 1) + 1)))) =
        (1 / 2) * Real.log 3 := by
      rw [hidx, vecKLDiv_apply, Fin.sum_univ_two, normProb_apply, normProb_apply,
        normProb_apply, normProb_apply, totalMass_apply, totalMass_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, hach0, hach1, binV_00, binV_01]
      have h1 : (3 / 4 : ℝ) / (3 / 4 + 1 / 4) *
          Real.log ((3 / 4 / (3 / 4 + 1 / 4)) / (1 / 4 / (1 / 4 + 3 / 4))) =
          (3 / 4) * Real.log 3 := by norm_num
      have h2 : (1 / 4 : ℝ) / (3 / 4 + 1 / 4) *
          Real.log ((1 / 4 / (3 / 4 + 1 / 4)) / (3 / 4 / (1 / 4 + 3 / 4))) =
          (1 / 4) * Real.log (1 / 3) := by norm_num
      have hlog : Real.log ((1 : ℝ) / 3) = -Real.log 3 := by
        rw [one_div, Real.log_inv]
      rw [h1, h2, hlog]
      ring
    exact ⟨hl1, hkl, by rw [hkl]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩

end BinaryWeightInstance

end Papers.arxiv_2407_13917
