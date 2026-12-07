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
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_13917.Convergence
import Papers.arxiv_2407_13917.LinSATLayer

/-!
# LinSATNet: Iteration Complexity Bounds for Single-Set and Multi-Set Sinkhorn

This module formalizes the KL-divergence and $L_1$ marginal-error iteration complexity bounds for
single-set Sinkhorn (Theorem 3.1), multi-set Sinkhorn for scale-invariant and binary-weighted
marginals (repaired Theorem 3.2 and Corollary 3.5), and entropic-regularized Sinkhorn
(Appendix C.3, Eq. 38) from Wang, Zhang, Guo, Chen, Yang, and Yan, *"LinSATNet: The Positive
Linear Satisfiability Neural Networks"* (`arXiv:2407.13917v1`).

All definitions and proofs are carried out under standard Lean axioms.

## Main declarations

- **Single-set Sinkhorn convergence rates (Theorem 3.1)**:
  `Papers.arxiv_2407_13917.singleSinkhorn_kl_convergence`,
  `Papers.arxiv_2407_13917.singleSinkhorn_L1_convergence`,
  `Papers.arxiv_2407_13917.singleSinkhorn_kl_convergence_of_pos`,
  `Papers.arxiv_2407_13917.singleSinkhorn_L1_convergence_of_pos`.
- **Multi-set scale-invariant reduction and convergence rates (repaired Theorem 3.2 and
  Corollary 3.5)**:
  `Papers.arxiv_2407_13917.multiSinkhornSeq_eq_single_of_scaled`,
  `Papers.arxiv_2407_13917.multiSinkhornHalfSeq_eq_single_of_scaled`,
  `Papers.arxiv_2407_13917.multiSinkhorn_kl_convergence_of_scaled`,
  `Papers.arxiv_2407_13917.multiSinkhorn_kl_convergence_forall_of_scaled`,
  `Papers.arxiv_2407_13917.multiSinkhorn_L1_convergence_of_scaled`,
  `Papers.arxiv_2407_13917.multiSinkhorn_L1_convergence_forall_of_scaled`.
- **Multi-set binary-weight convergence rates (`U η j ∈ {0, c}`)**:
  `Papers.arxiv_2407_13917.multiSinkhorn_kl_convergence_of_binary`,
  `Papers.arxiv_2407_13917.multiSinkhorn_L1_convergence_of_binary`,
  `Papers.arxiv_2407_13917.multiSinkhorn_entropic_L1_convergence_of_binary`.
- **Entropic-regularized Sinkhorn $L_1$ convergence rates (Appendix C.3, Eq. 38)**:
  `Papers.arxiv_2407_13917.singleSinkhorn_entropic_L1_convergence`,
  `Papers.arxiv_2407_13917.multiSinkhorn_entropic_L1_convergence_of_scaled`,
  `Papers.arxiv_2407_13917.multiSinkhorn_entropic_L1_convergence_forall_of_scaled`.

## Source correspondence

- `example_paper.tex` (`arXiv:2407.13917v1`):
  - Section 3.1, Theorem 3.1: `singleSinkhorn_kl_convergence`,
    `singleSinkhorn_L1_convergence`, `singleSinkhorn_kl_convergence_of_pos`,
    `singleSinkhorn_L1_convergence_of_pos`.
  - Section 3.2, Theorem 3.2 & Corollary 3.5: `multiSinkhornSeq_eq_single_of_scaled`,
    `multiSinkhornHalfSeq_eq_single_of_scaled`, `multiSinkhorn_kl_convergence_of_scaled`,
    `multiSinkhorn_kl_convergence_forall_of_scaled`, `multiSinkhorn_L1_convergence_of_scaled`,
    `multiSinkhorn_L1_convergence_forall_of_scaled`, `multiSinkhorn_kl_convergence_of_binary`,
    `multiSinkhorn_L1_convergence_of_binary`.
  - Appendix C, Section C.3, Eq. (38): `singleSinkhorn_entropic_L1_convergence`,
    `multiSinkhorn_entropic_L1_convergence_of_scaled`,
    `multiSinkhorn_entropic_L1_convergence_forall_of_scaled`,
    `multiSinkhorn_entropic_L1_convergence_of_binary`.

## Formalization Notes

- **Section 3.2, Theorem 3.2, Corollary 3.5, and Appendix C, Eq. (38) ($k \ge 2$)**: Multi-set
  Sinkhorn convergence fails in general for $k \ge 2$ without structural conditions eliminating
  or controlling the marginal-switching terms (see `Papers/arxiv_2407_13917/Counterexamples.lean`
  and `README.md#formalization-notes`). Here `multiSinkhorn_kl_convergence_of_scaled`,
  `multiSinkhorn_L1_convergence_of_scaled`, and `multiSinkhorn_entropic_L1_convergence_of_scaled`
  (with their simultaneous `*_forall_of_scaled` variants over all $\eta \in \mathrm{Fin}\,k$)
  prove the exact iteration bounds when all marginal pairs $(\mathbf{u}_\eta, \mathbf{v}_\eta)$
  are positive scalar multiples of a common pair $(\mathbf{u}_0, \mathbf{v}_0)$, assuming only
  nonnegativity $\mathbf{U}, \mathbf{V} \ge 0$. In addition,
  `multiSinkhorn_kl_convergence_of_binary`, `multiSinkhorn_L1_convergence_of_binary`, and
  `multiSinkhorn_entropic_L1_convergence_of_binary` establish active KL and $L_1$ convergence
  without scale-invariance whenever $u_{\eta, j} \in \{0, c\}$ is binary ($c > 0$), using the
  unweighted KL Lyapunov function `unweightedKLDiv`.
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

private lemma sum_range_sub_left (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (f t - f (t + 1)) = f 0 - f T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma singleSinkhorn_inv {m n : ℕ}
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hZ : IsFeasiblePlan (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v) Z)
    (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) (t : ℕ) :
    (∀ i j, 0 ≤ singleSinkhornSeq S v u t i j) ∧
      (∀ j, u j ≠ 0 → ∑ i, singleSinkhornSeq S v u t i j = 1) ∧
      (∀ i j, 0 < Z i j → 0 < u j → 0 < singleSinkhornSeq S v u t i j) := by
  induction t with
  | zero =>
    rw [singleSinkhornSeq_zero]
    refine ⟨fun i j ↦ initPlan_nonneg hS i j, fun j _ ↦ ?_, fun i j hZij _ ↦ ?_⟩
    · obtain ⟨i₀, hi₀⟩ := hS_col j
      exact sum_col_initPlan (lt_of_lt_of_le hi₀
        (Finset.single_le_sum (fun i _ ↦ hS i j) (Finset.mem_univ i₀))).ne'
    · exact initPlan_pos_of_pos hS (hsupp i j hZij)
  | succ t ih =>
    obtain ⟨hΓ_nn, hΓ_col, hΓ_pos⟩ := ih
    have hΓ'_nn : ∀ i j, 0 ≤ singleSinkhornHalfSeq S v u t i j := fun i j ↦ by
      rw [singleSinkhornHalfSeq_eq]
      exact singleRowStep_nonneg hΓ_nn hv hu i j
    have hΓ'_pos : ∀ i j, 0 < Z i j → 0 < u j → 0 < singleSinkhornHalfSeq S v u t i j := by
      intro i j hZij huj
      have hv_i : 0 < v i := by
        rw [← feasible_rowMarginal hZ 0 i]
        exact lt_of_lt_of_le (mul_pos hZij huj)
          (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (feasible_nonneg hZ i j') (hu j'))
            (Finset.mem_univ j))
      have hden : 0 < ∑ j', singleSinkhornSeq S v u t i j' * u j' :=
        lt_of_lt_of_le (mul_pos (hΓ_pos i j hZij huj) huj)
          (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hΓ_nn i j') (hu j'))
            (Finset.mem_univ j))
      rw [singleSinkhornHalfSeq_eq, singleRowStep_apply_of_ne_zero _ _ _ _ huj.ne']
      exact div_pos (mul_pos (hΓ_pos i j hZij huj) hv_i) hden
    have hcol_den : ∀ j, u j ≠ 0 → ∑ i', singleSinkhornHalfSeq S v u t i' j * u j ≠ 0 := by
      intro j huj
      have huj_pos : 0 < u j := lt_of_le_of_ne (hu j) (Ne.symm huj)
      have hex_i : ∃ i₀, 0 < Z i₀ j := by
        by_contra h
        push Not at h
        have hsum0 : ∑ i', Z i' j = 0 :=
          Finset.sum_eq_zero fun i' _ ↦ le_antisymm (h i') (feasible_nonneg hZ i' j)
        linarith [feasible_colSum hZ j]
      obtain ⟨i₀, hi₀⟩ := hex_i
      exact (lt_of_lt_of_le (mul_pos (hΓ'_pos i₀ j hi₀ huj_pos) huj_pos)
        (Finset.single_le_sum (fun i' _ ↦ mul_nonneg (hΓ'_nn i' j) huj_pos.le)
          (Finset.mem_univ i₀))).ne'
    rw [singleSinkhornSeq_succ, ← singleSinkhornHalfSeq_eq]
    refine ⟨fun i j ↦ singleColStep_nonneg hΓ'_nn hu i j, fun j huj ↦ ?_, fun i j hZij huj ↦ ?_⟩
    · exact sum_col_singleColStep huj (hcol_den j huj)
    · rw [singleColStep_apply_of_ne_zero _ _ _ huj.ne']
      exact div_pos (mul_pos (hΓ'_pos i j hZij huj) huj)
        (lt_of_le_of_ne (Finset.sum_nonneg fun i' _ ↦ mul_nonneg (hΓ'_nn i' j) huj.le)
          (Ne.symm (hcol_den j huj.ne')))

private lemma singleSinkhorn_halfSeq_pos_of_supp {m n : ℕ}
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hZ : IsFeasiblePlan (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v) Z)
    (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) (t : ℕ) {i : Fin m} {j : Fin n}
    (hZij : 0 < Z i j) (huj : 0 < u j) :
    0 < singleSinkhornHalfSeq S v u t i j := by
  obtain ⟨hΓ_nn, _, hΓ_pos⟩ := singleSinkhorn_inv hS hS_col hv hu hZ hsupp t
  have hv_i : 0 < v i := by
    rw [← feasible_rowMarginal hZ 0 i]
    exact lt_of_lt_of_le (mul_pos hZij huj)
      (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (feasible_nonneg hZ i j') (hu j'))
        (Finset.mem_univ j))
  have hden : 0 < ∑ j', singleSinkhornSeq S v u t i j' * u j' :=
    lt_of_lt_of_le (mul_pos (hΓ_pos i j hZij huj) huj)
      (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hΓ_nn i j') (hu j')) (Finset.mem_univ j))
  rw [singleSinkhornHalfSeq_eq, singleRowStep_apply_of_ne_zero _ _ _ _ huj.ne']
  exact div_pos (mul_pos (hΓ_pos i j hZij huj) hv_i) hden

private lemma singleSinkhorn_vHat_pos_of_pos {m n : ℕ}
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hZ : IsFeasiblePlan (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v) Z)
    (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) (t : ℕ) {i : Fin m} (hvi : 0 < v i) :
    0 < achievedRowMarginal u (singleSinkhornSeq S v u t) i := by
  have hex : ∃ j₀, 0 < Z i j₀ ∧ 0 < u j₀ := by
    by_contra h
    push Not at h
    have hsum0 : ∑ j, Z i j * u j = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rcases (feasible_nonneg hZ i j).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hu0 : u j = 0 := le_antisymm (h j hpos) (hu j)
        simp [hu0]
    linarith [feasible_rowMarginal hZ 0 i]
  obtain ⟨j₀, hZ0, hu0⟩ := hex
  obtain ⟨hΓ_nn, _, hΓ_pos⟩ := singleSinkhorn_inv hS hS_col hv hu hZ hsupp t
  rw [achievedRowMarginal_apply]
  exact lt_of_lt_of_le (mul_pos (hΓ_pos i j₀ hZ0 hu0) hu0)
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hΓ_nn i j) (hu j)) (Finset.mem_univ j₀))

private lemma singleSinkhorn_uHat_pos_of_pos {m n : ℕ}
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hZ : IsFeasiblePlan (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v) Z)
    (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) (t : ℕ) {j : Fin n} (huj : 0 < u j) :
    0 < achievedColMarginal u (singleSinkhornHalfSeq S v u t) j := by
  have hex : ∃ i₀, 0 < Z i₀ j := by
    by_contra h
    push Not at h
    have hsum0 : ∑ i, Z i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (feasible_nonneg hZ i j)
    linarith [feasible_colSum hZ j]
  obtain ⟨i₀, hZ0⟩ := hex
  have hΓ'_nn : ∀ i j', 0 ≤ singleSinkhornHalfSeq S v u t i j' := fun i j' ↦ by
    rw [singleSinkhornHalfSeq_eq]
    exact singleRowStep_nonneg (singleSinkhorn_inv hS hS_col hv hu hZ hsupp t).1 hv hu i j'
  have hΓ'0 := singleSinkhorn_halfSeq_pos_of_supp hS hS_col hv hu hZ hsupp t hZ0 huj
  rw [achievedColMarginal_apply]
  exact lt_of_lt_of_le (mul_pos hΓ'0 huj)
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hΓ'_nn i j) (hu j)) (Finset.mem_univ i₀))

private lemma singleSinkhorn_vHat_mass {m n : ℕ}
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hZ : IsFeasiblePlan (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v) Z)
    (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) (t : ℕ) :
    totalMass (achievedRowMarginal u (singleSinkhornSeq S v u t)) = totalMass u := by
  have hcol := (singleSinkhorn_inv hS hS_col hv hu hZ hsupp t).2.1
  rw [totalMass_apply]
  simp_rw [achievedRowMarginal_apply]
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, singleSinkhornSeq S v u t i j * u j
      = ∑ j, (∑ i, singleSinkhornSeq S v u t i j) * u j :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j, u j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases huj : u j = 0
        · simp [huj]
        · rw [hcol j huj, one_mul]
    _ = totalMass u := (totalMass_apply u).symm

private lemma singleSinkhorn_uHat_mass {m n : ℕ}
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hZ : IsFeasiblePlan (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v) Z)
    (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) (t : ℕ) :
    totalMass (achievedColMarginal u (singleSinkhornHalfSeq S v u t)) = totalMass u := by
  rw [← feasible_balanced hZ 0, totalMass_apply, totalMass_apply]
  simp_rw [achievedColMarginal_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hv i).eq_or_lt with hvi0 | hvi_pos
  · have hsum_zero : ∑ j, singleSinkhornHalfSeq S v u t i j * u j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases huj : u j = 0
        · simp [huj]
        · simp [singleSinkhornHalfSeq_eq, huj, ← hvi0]
    rw [hsum_zero, ← hvi0]
  · have hvHat := singleSinkhorn_vHat_pos_of_pos hS hS_col hv hu hZ hsupp t hvi_pos
    simpa [singleSinkhornHalfSeq_eq, achievedRowMarginal_apply] using
      achievedRowMarginal_singleRowStep (v := v) (u := u) (Γ := singleSinkhornSeq S v u t)
        hvHat.ne'

private lemma singleSinkhorn_telescoping {m n : ℕ}
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j) (hv_pos : 0 < totalMass v)
    (hZ : IsFeasiblePlan (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v) Z)
    (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) (T : ℕ) :
    matrixKLDiv Z (initPlan S) u - matrixKLDiv Z (singleSinkhornSeq S v u T) u =
      ∑ t ∈ Finset.range T,
        (vecKLDiv (normProb v)
            (normProb (achievedRowMarginal u (singleSinkhornSeq S v u t))) +
          vecKLDiv (normProb u)
            (normProb (achievedColMarginal u (singleSinkhornHalfSeq S v u t)))) := by
  have hu_pos : 0 < totalMass u := by rwa [← feasible_balanced hZ 0]
  have hstep : ∀ t : ℕ,
      matrixKLDiv Z (singleSinkhornSeq S v u t) u -
        matrixKLDiv Z (singleSinkhornSeq S v u (t + 1)) u =
      vecKLDiv (normProb v)
          (normProb (achievedRowMarginal u (singleSinkhornSeq S v u t))) +
        vecKLDiv (normProb u)
          (normProb (achievedColMarginal u (singleSinkhornHalfSeq S v u t))) := fun t ↦ by
    let Γ := singleSinkhornSeq S v u t
    let Γ' := singleSinkhornHalfSeq S v u t
    let Γ1 := singleSinkhornSeq S v u (t + 1)
    let vHat := achievedRowMarginal u Γ
    let uHat := achievedColMarginal u Γ'
    have hΓ_pos : ∀ i j, 0 < Z i j → 0 < u j → 0 < Γ i j :=
      (singleSinkhorn_inv hS hS_col hv hu hZ hsupp t).2.2
    have hΓ'_pos : ∀ i j, 0 < Z i j → 0 < u j → 0 < Γ' i j := fun i j hZij huj ↦
      singleSinkhorn_halfSeq_pos_of_supp hS hS_col hv hu hZ hsupp t hZij huj
    have hΓ1_pos : ∀ i j, 0 < Z i j → 0 < u j → 0 < Γ1 i j :=
      (singleSinkhorn_inv hS hS_col hv hu hZ hsupp (t + 1)).2.2
    have hvHat_mass := singleSinkhorn_vHat_mass hS hS_col hv hu hZ hsupp t
    have huHat_mass := singleSinkhorn_uHat_mass hS hS_col hv hu hZ hsupp t
    have hrow : matrixKLDiv Z Γ u - matrixKLDiv Z Γ' u =
        vecKLDiv (normProb v) (normProb vHat) := by
      rw [matrixKLDiv_apply, matrixKLDiv_apply, ← mul_sub, ← Finset.sum_sub_distrib]
      have hsum_ij :
          ∑ i, (∑ j, Z i j * u j * Real.log (Z i j / Γ i j) -
            ∑ j, Z i j * u j * Real.log (Z i j / Γ' i j)) =
          ∑ i, v i * Real.log (v i / vHat i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ j,
            Z i j * u j * Real.log (Z i j / Γ i j) -
              Z i j * u j * Real.log (Z i j / Γ' i j) =
              Z i j * u j * Real.log (v i / vHat i) := fun j ↦ by
          rcases (feasible_nonneg hZ i j).eq_or_lt with hZ0 | hZpos
          · simp [← hZ0]
          · rcases (hu j).eq_or_lt with hu0 | hupos
            · simp [← hu0]
            · have hvi : 0 < v i := by
                rw [← feasible_rowMarginal hZ 0 i]
                exact lt_of_lt_of_le (mul_pos hZpos hupos)
                  (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (feasible_nonneg hZ i j') (hu j'))
                    (Finset.mem_univ j))
              have hvHati : 0 < vHat i :=
                singleSinkhorn_vHat_pos_of_pos hS hS_col hv hu hZ hsupp t hvi
              have hlog : Real.log (Z i j / Γ i j) - Real.log (Z i j / Γ' i j) =
                  Real.log (v i / vHat i) := by
                rw [← Real.log_div (div_pos hZpos (hΓ_pos i j hZpos hupos)).ne'
                  (div_pos hZpos (hΓ'_pos i j hZpos hupos)).ne']
                congr 1
                have hΓ'_eq : Γ' i j = Γ i j * v i / vHat i := by
                  dsimp only [Γ', vHat, Γ]
                  rw [singleSinkhornHalfSeq_eq, singleRowStep_apply_of_ne_zero _ _ _ _ hupos.ne',
                    achievedRowMarginal_apply]
                rw [hΓ'_eq]
                field_simp [hZpos.ne', (hΓ_pos i j hZpos hupos).ne', hvHati.ne']
              rw [← mul_sub, hlog]
        simp_rw [hterm]
        rw [← Finset.sum_mul, feasible_rowMarginal hZ 0 i]
      rw [hsum_ij, Finset.mul_sum, vecKLDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [normProb_apply, normProb_apply, hvHat_mass, ← feasible_balanced hZ 0,
        div_div_div_cancel_right₀ hv_pos.ne' _ _]
      ring
    have hcol : matrixKLDiv Z Γ' u - matrixKLDiv Z Γ1 u =
        vecKLDiv (normProb u) (normProb uHat) := by
      rw [matrixKLDiv_apply, matrixKLDiv_apply, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      have hswap :
          ∑ j, ∑ i, (Z i j * u j * Real.log (Z i j / Γ' i j) -
            Z i j * u j * Real.log (Z i j / Γ1 i j)) =
          ∑ j, u j * Real.log (u j / uHat j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases (hu j).eq_or_lt with hu0 | hupos
        · simp [← hu0]
        · have huHatj : 0 < uHat j :=
            singleSinkhorn_uHat_pos_of_pos hS hS_col hv hu hZ hsupp t hupos
          have hterm : ∀ i,
              Z i j * u j * Real.log (Z i j / Γ' i j) -
                Z i j * u j * Real.log (Z i j / Γ1 i j) =
                Z i j * u j * Real.log (u j / uHat j) := fun i ↦ by
            rcases (feasible_nonneg hZ i j).eq_or_lt with hZ0 | hZpos
            · simp [← hZ0]
            · have hlog : Real.log (Z i j / Γ' i j) - Real.log (Z i j / Γ1 i j) =
                  Real.log (u j / uHat j) := by
                rw [← Real.log_div (div_pos hZpos (hΓ'_pos i j hZpos hupos)).ne'
                  (div_pos hZpos (hΓ1_pos i j hZpos hupos)).ne']
                congr 1
                have hΓ1_eq : Γ1 i j = Γ' i j * u j / uHat j := by
                  dsimp only [Γ1, uHat, Γ']
                  rw [singleSinkhornSeq_succ, ← singleSinkhornHalfSeq_eq,
                    singleColStep_apply_of_ne_zero _ _ _ hupos.ne', achievedColMarginal_apply]
                rw [hΓ1_eq]
                field_simp [hZpos.ne', (hΓ'_pos i j hZpos hupos).ne', huHatj.ne']
              rw [← mul_sub, hlog]
          simp_rw [hterm]
          rw [← Finset.sum_mul, ← Finset.sum_mul, feasible_colSum hZ j, one_mul]
      rw [hswap, Finset.mul_sum, vecKLDiv_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [normProb_apply, normProb_apply, huHat_mass, div_div_div_cancel_right₀ hu_pos.ne' _ _]
      ring
    linarith
  have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.range T) ↦ hstep t
  rw [sum_range_sub_left (fun t ↦ matrixKLDiv Z (singleSinkhornSeq S v u t) u) T,
    singleSinkhornSeq_zero] at hsum
  exact hsum

private lemma singleSinkhorn_kl_nonneg {m n : ℕ}
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hZ : IsFeasiblePlan (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v) Z)
    (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) (T : ℕ) :
    0 ≤ matrixKLDiv Z (singleSinkhornSeq S v u T) u := by
  obtain ⟨hΓ_nn, hΓ_col, hΓ_pos⟩ := singleSinkhorn_inv hS hS_col hv hu hZ hsupp T
  rw [matrixKLDiv_eq_sum_normProb_vecKLDiv]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rcases (hu j).eq_or_lt with hu0 | hupos
  · simp [normProb_apply, ← hu0]
  · refine mul_nonneg (normProb_nonneg hu j) ?_
    refine vecKLDiv_nonneg_of_supp (fun i ↦ feasible_nonneg hZ i j) (fun i ↦ hΓ_nn i j)
      (fun i hZij ↦ hΓ_pos i j hZij hupos) ?_
    rw [totalMass_apply, totalMass_apply, feasible_colSum hZ j, hΓ_col j hupos.ne']

private lemma singleSinkhorn_zero_mass {m n : ℕ}
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hv0 : totalMass v = 0) (hmass : totalMass v = totalMass u) :
    vecKLDiv (normProb v) (normProb (achievedRowMarginal u (singleSinkhornSeq S v u 0))) = 0 ∧
      vecKLDiv (normProb u)
        (normProb (achievedColMarginal u (singleSinkhornHalfSeq S v u 0))) = 0 ∧
      singleRowL1Error S v u 0 = 0 ∧ singleColL1Error S v u 0 = 0 := by
  have hu0 : totalMass u = 0 := hmass.symm.trans hv0
  have hv_eq : ∀ i, v i = 0 := fun i ↦ by
    have hsum : ∑ i', v i' = 0 := by rwa [← totalMass_apply]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hv i').mp hsum i (Finset.mem_univ i)
  have hu_eq : ∀ j, u j = 0 := fun j ↦ by
    have hsum : ∑ j', u j' = 0 := by rwa [← totalMass_apply]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hu j').mp hsum j (Finset.mem_univ j)
  have hvHat0 : achievedRowMarginal u (singleSinkhornSeq S v u 0) = 0 := by
    ext i
    simp [achievedRowMarginal_apply, hu_eq]
  have huHat0 : achievedColMarginal u (singleSinkhornHalfSeq S v u 0) = 0 := by
    ext j
    simp [achievedColMarginal_apply, hu_eq]
  have hv_zero : v = 0 := funext hv_eq
  have hu_zero : u = 0 := funext hu_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hv_zero, vecKLDiv_apply]
  · simp [hu_zero, vecKLDiv_apply]
  · rw [singleRowL1Error_apply, hvHat0, hv_zero, marginalL1Error_self]
  · rw [singleColL1Error_apply, huHat0, hu_zero, marginalL1Error_self]

/-- Single-set Sinkhorn KL convergence rate for nonnegative score matrices `S` admitting a
support-compatible feasible plan `Z`: within `T = ⌊log(1 + 2 * Δ / α) / δ⌋ + 1` iterations,
there exists `t < T` where both row and column normalized KL divergences are at most `δ`. -/
theorem singleSinkhorn_kl_convergence {m n : ℕ} [NeZero m] [NeZero n]
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hZ : IsFeasiblePlan (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v) Z)
    (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t < Nat.floor (Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / δ) + 1,
      vecKLDiv (normProb v) (normProb (achievedRowMarginal u (singleSinkhornSeq S v u t))) ≤ δ ∧
        vecKLDiv (normProb u)
          (normProb (achievedColMarginal u (singleSinkhornHalfSeq S v u t))) ≤ δ := by
  let B : ℝ := Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S)
  let T : ℕ := Nat.floor (B / δ) + 1
  rcases (totalMass_nonneg hv).eq_or_lt with hv0 | hv_pos
  · obtain ⟨h1, h2, _, _⟩ :=
      singleSinkhorn_zero_mass (S := S) hv hu hv0.symm (feasible_balanced hZ 0)
    exact ⟨0, Nat.succ_pos _, by linarith, by linarith⟩
  · have hu_pos : 0 < totalMass u := by rwa [← feasible_balanced hZ 0]
    have htele := singleSinkhorn_telescoping hS hS_col hv hu hv_pos hZ hsupp T
    have hinit : matrixKLDiv Z (initPlan S) u ≤ B :=
      matrixKLDiv_initPlan_le hS hS_col (fun _ j ↦ hu j) (fun _ ↦ hu_pos) hZ hsupp 0
    have hnonneg_T := singleSinkhorn_kl_nonneg hS hS_col hv hu hZ hsupp T
    have hsum_le :
        ∑ t ∈ Finset.range T,
          (vecKLDiv (normProb v)
              (normProb (achievedRowMarginal u (singleSinkhornSeq S v u t))) +
            vecKLDiv (normProb u)
              (normProb (achievedColMarginal u (singleSinkhornHalfSeq S v u t)))) ≤ B := by
      linarith
    have hB_lt : B < (T : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp (by exact_mod_cast Nat.lt_floor_add_one (B / δ))
    by_contra hcontra
    push Not at hcontra
    have hterm_ge : ∀ t ∈ Finset.range T,
        δ ≤ vecKLDiv (normProb v)
            (normProb (achievedRowMarginal u (singleSinkhornSeq S v u t))) +
          vecKLDiv (normProb u)
            (normProb (achievedColMarginal u (singleSinkhornHalfSeq S v u t))) := by
      intro t ht
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hΓ_nn := (singleSinkhorn_inv hS hS_col hv hu hZ hsupp t).1
      have hΓ'_nn : ∀ i j, 0 ≤ singleSinkhornHalfSeq S v u t i j := fun i j ↦ by
        rw [singleSinkhornHalfSeq_eq]
        exact singleRowStep_nonneg hΓ_nn hv hu i j
      have hvHat_nn := achievedRowMarginal_nonneg hΓ_nn hu
      have huHat_nn := achievedColMarginal_nonneg hΓ'_nn hu
      have hvHat_mass := singleSinkhorn_vHat_mass hS hS_col hv hu hZ hsupp t
      have huHat_mass := singleSinkhorn_uHat_mass hS hS_col hv hu hZ hsupp t
      have hrow_kl : 0 ≤ vecKLDiv (normProb v)
          (normProb (achievedRowMarginal u (singleSinkhornSeq S v u t))) :=
        vecKLDiv_nonneg_of_supp (normProb_nonneg hv) (normProb_nonneg hvHat_nn)
          (fun i hi ↦ by
            rw [normProb_apply] at hi ⊢
            have hvi : 0 < v i := (div_pos_iff_of_pos_right hv_pos).mp hi
            rw [hvHat_mass, ← feasible_balanced hZ 0]
            exact div_pos (singleSinkhorn_vHat_pos_of_pos hS hS_col hv hu hZ hsupp t hvi) hv_pos)
          ((totalMass_normProb_eq_one hv_pos.ne').trans
            (totalMass_normProb_eq_one (hvHat_mass ▸ hu_pos).ne').symm)
      have hcol_kl : 0 ≤ vecKLDiv (normProb u)
          (normProb (achievedColMarginal u (singleSinkhornHalfSeq S v u t))) :=
        vecKLDiv_nonneg_of_supp (normProb_nonneg hu) (normProb_nonneg huHat_nn)
          (fun j hj ↦ by
            rw [normProb_apply] at hj ⊢
            have huj : 0 < u j := (div_pos_iff_of_pos_right hu_pos).mp hj
            rw [huHat_mass]
            exact div_pos (singleSinkhorn_uHat_pos_of_pos hS hS_col hv hu hZ hsupp t huj) hu_pos)
          ((totalMass_normProb_eq_one hu_pos.ne').trans
            (totalMass_normProb_eq_one (huHat_mass ▸ hu_pos).ne').symm)
      by_cases hrow_le :
          vecKLDiv (normProb v)
            (normProb (achievedRowMarginal u (singleSinkhornSeq S v u t))) ≤ δ
      · have hcol_gt := hcontra t ht_lt hrow_le
        linarith
      · push Not at hrow_le
        linarith
    have hsum_ge : (T : ℝ) * δ ≤
        ∑ t ∈ Finset.range T,
          (vecKLDiv (normProb v)
              (normProb (achievedRowMarginal u (singleSinkhornSeq S v u t))) +
            vecKLDiv (normProb u)
              (normProb (achievedColMarginal u (singleSinkhornHalfSeq S v u t)))) := by
      calc (T : ℝ) * δ = ∑ _t ∈ Finset.range T, δ := by simp
        _ ≤ ∑ t ∈ Finset.range T,
              (vecKLDiv (normProb v)
                  (normProb (achievedRowMarginal u (singleSinkhornSeq S v u t))) +
                vecKLDiv (normProb u)
                  (normProb (achievedColMarginal u (singleSinkhornHalfSeq S v u t)))) :=
            Finset.sum_le_sum hterm_ge
    linarith

private lemma marginalL1Error_eq_mul_normProb {r : ℕ} {a b : Fin r → ℝ} {h : ℝ}
    (hh : 0 < h) (ha : totalMass a = h) (hb : totalMass b = h) :
    marginalL1Error a b = h * marginalL1Error (normProb a) (normProb b) := by
  rw [marginalL1Error_apply, marginalL1Error_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normProb_apply, normProb_apply, ha, hb]
  have hid : b i - a i = h * (b i / h - a i / h) := by field_simp [hh.ne']
  rw [hid, abs_mul, abs_of_pos hh]

private lemma L1_le_of_normProb_kl_le {r : ℕ} {a b : Fin r → ℝ} {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (ha : ∀ i, 0 ≤ a i) (ha_mass : totalMass a = h)
    (hb : ∀ i, 0 ≤ b i) (hb_mass : totalMass b = h)
    (hsupp : ∀ i, 0 < normProb a i → 0 < normProb b i)
    (hkl : vecKLDiv (normProb a) (normProb b) ≤ ε ^ 2 / (2 * h ^ 2)) :
    marginalL1Error a b ≤ ε := by
  have hpinsker := marginalL1Error_sq_le_two_mul_vecKLDiv
    (normProb_nonneg ha) (totalMass_normProb_eq_one (ha_mass ▸ hh.ne'))
    (normProb_nonneg hb) (totalMass_normProb_eq_one (hb_mass ▸ hh.ne')) hsupp
  have hL1_eq := marginalL1Error_eq_mul_normProb hh ha_mass hb_mass
  have hsq : (marginalL1Error a b) ^ 2 ≤ ε ^ 2 := by
    rw [hL1_eq, mul_pow]
    calc h ^ 2 * (marginalL1Error (normProb a) (normProb b)) ^ 2
        ≤ h ^ 2 * (2 * vecKLDiv (normProb a) (normProb b)) :=
          mul_le_mul_of_nonneg_left hpinsker (sq_nonneg h)
      _ ≤ h ^ 2 * (2 * (ε ^ 2 / (2 * h ^ 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg h)
      _ = ε ^ 2 := by field_simp [hh.ne']
  nlinarith [marginalL1Error_nonneg a b]

/-- Single-set Sinkhorn $L_1$ convergence rate for nonnegative score matrices `S` admitting a
support-compatible feasible plan `Z`: within
`T = ⌊2 * (totalMass u)^2 * log(1 + 2 * Δ / α) / ε^2⌋ + 1` iterations, there exists `t < T` with
both row and column $L_1$ errors at most `ε`. -/
theorem singleSinkhorn_L1_convergence {m n : ℕ} [NeZero m] [NeZero n]
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hZ : IsFeasiblePlan (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v) Z)
    (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t < Nat.floor
        (2 * (totalMass u) ^ 2 *
          Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2) + 1,
      singleRowL1Error S v u t ≤ ε ∧ singleColL1Error S v u t ≤ ε := by
  let h : ℝ := totalMass u
  have hv_mass : totalMass v = h := feasible_balanced hZ 0
  rcases (totalMass_nonneg hv).eq_or_lt with hv0 | hv_pos
  · obtain ⟨_, _, h3, h4⟩ := singleSinkhorn_zero_mass (S := S) hv hu hv0.symm hv_mass
    exact ⟨0, Nat.succ_pos _, by linarith, by linarith⟩
  · have hh_pos : 0 < h := by rwa [← hv_mass]
    let δ : ℝ := ε ^ 2 / (2 * h ^ 2)
    have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) (by positivity)
    obtain ⟨t, ht, hrow_kl, hcol_kl⟩ := singleSinkhorn_kl_convergence hS hS_col hv hu hZ hsupp hδ
    have hT_eq :
        Nat.floor (Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / δ) + 1 =
          Nat.floor (2 * (totalMass u) ^ 2 *
            Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2) + 1 := by
      congr 2
      dsimp only [δ, h]
      field_simp [hh_pos.ne', hε.ne']
    rw [hT_eq] at ht
    have hΓ_nn := (singleSinkhorn_inv hS hS_col hv hu hZ hsupp t).1
    have hΓ'_nn : ∀ i j, 0 ≤ singleSinkhornHalfSeq S v u t i j := fun i j ↦ by
      rw [singleSinkhornHalfSeq_eq]
      exact singleRowStep_nonneg hΓ_nn hv hu i j
    have hvHat_mass := singleSinkhorn_vHat_mass hS hS_col hv hu hZ hsupp t
    have huHat_mass := singleSinkhorn_uHat_mass hS hS_col hv hu hZ hsupp t
    refine ⟨t, ht, ?_, ?_⟩
    · rw [singleRowL1Error_apply]
      exact L1_le_of_normProb_kl_le hh_pos hε hv hv_mass
        (achievedRowMarginal_nonneg hΓ_nn hu) hvHat_mass
        (fun i hi ↦ by
          rw [normProb_apply] at hi ⊢
          have hvi : 0 < v i := (div_pos_iff_of_pos_right hv_pos).mp hi
          rw [hvHat_mass]
          exact div_pos (singleSinkhorn_vHat_pos_of_pos hS hS_col hv hu hZ hsupp t hvi) hh_pos)
        hrow_kl
    · rw [singleColL1Error_apply]
      exact L1_le_of_normProb_kl_le hh_pos hε hu rfl
        (achievedColMarginal_nonneg hΓ'_nn hu) huHat_mass
        (fun j hj ↦ by
          rw [normProb_apply] at hj ⊢
          have huj : 0 < u j := (div_pos_iff_of_pos_right hh_pos).mp hj
          rw [huHat_mass]
          exact div_pos (singleSinkhorn_uHat_pos_of_pos hS hS_col hv hu hZ hsupp t huj) hh_pos)
        hcol_kl

private lemma isFeasiblePlan_rankOne_of_mass {m n : ℕ}
    {v : Fin m → ℝ} {u : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hv_pos : 0 < totalMass v) (hmass : totalMass v = totalMass u) :
    IsFeasiblePlan (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ v)
      (Matrix.of fun i _ ↦ v i / totalMass v) := by
  rw [isFeasiblePlan_iff]
  refine ⟨fun i _ ↦ div_nonneg (hv i) hv_pos.le, fun _ ↦ ?_, fun _ i ↦ ?_⟩
  · simp only [Matrix.of_apply, ← Finset.sum_div, ← totalMass_apply, div_self hv_pos.ne']
  · simp only [Matrix.of_apply, div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.mul_sum,
      ← totalMass_apply, ← hmass, mul_div_cancel_right₀ _ hv_pos.ne']

/-- Single-set Sinkhorn KL convergence rate for strictly positive score matrices `S` assuming
only marginal mass balance `totalMass v = totalMass u`. -/
theorem singleSinkhorn_kl_convergence_of_pos {m n : ℕ} [NeZero m] [NeZero n]
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    (hS : ∀ i j, 0 < S i j) (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hmass : totalMass v = totalMass u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t < Nat.floor (Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / δ) + 1,
      vecKLDiv (normProb v) (normProb (achievedRowMarginal u (singleSinkhornSeq S v u t))) ≤ δ ∧
        vecKLDiv (normProb u)
          (normProb (achievedColMarginal u (singleSinkhornHalfSeq S v u t))) ≤ δ := by
  rcases (totalMass_nonneg hv).eq_or_lt with hv0 | hv_pos
  · obtain ⟨h1, h2, _, _⟩ := singleSinkhorn_zero_mass (S := S) hv hu hv0.symm hmass
    exact ⟨0, Nat.succ_pos _, by linarith, by linarith⟩
  · exact singleSinkhorn_kl_convergence (fun i j ↦ (hS i j).le)
      (fun j ↦ ⟨⟨0, NeZero.pos m⟩, hS _ j⟩) hv hu
      (isFeasiblePlan_rankOne_of_mass hv hv_pos hmass) (fun i j _ ↦ hS i j) hδ

/-- Single-set Sinkhorn $L_1$ convergence rate for strictly positive score matrices `S` assuming
only marginal mass balance `totalMass v = totalMass u`. -/
theorem singleSinkhorn_L1_convergence_of_pos {m n : ℕ} [NeZero m] [NeZero n]
    {S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    (hS : ∀ i j, 0 < S i j) (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hmass : totalMass v = totalMass u) {ε : ℝ} (hε : 0 < ε) :
    ∃ t < Nat.floor
        (2 * (totalMass u) ^ 2 *
          Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2) + 1,
      singleRowL1Error S v u t ≤ ε ∧ singleColL1Error S v u t ≤ ε := by
  rcases (totalMass_nonneg hv).eq_or_lt with hv0 | hv_pos
  · obtain ⟨_, _, h3, h4⟩ := singleSinkhorn_zero_mass (S := S) hv hu hv0.symm hmass
    exact ⟨0, Nat.succ_pos _, by linarith, by linarith⟩
  · exact singleSinkhorn_L1_convergence (fun i j ↦ (hS i j).le)
      (fun j ↦ ⟨⟨0, NeZero.pos m⟩, hS _ j⟩) hv hu
      (isFeasiblePlan_rankOne_of_mass hv hv_pos hmass) (fun i j _ ↦ hS i j) hε

private lemma singleRowStep_smul {m n : ℕ} {c : ℝ} (hc : 0 < c)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (Γ : Matrix (Fin m) (Fin n) ℝ) :
    singleRowStep (c • v) (c • u) Γ = singleRowStep v u Γ := by
  ext i j
  simp only [singleRowStep_apply, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne', false_or]
  split_ifs with huj
  · rfl
  · have hsum : ∑ j', Γ i j' * (c * u j') = c * ∑ j', Γ i j' * u j' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j' _ ↦ by ring
    rw [hsum]
    have hnum : Γ i j * (c * v i) = c * (Γ i j * v i) := by ring
    rw [hnum, mul_div_mul_left _ _ hc.ne']

private lemma singleColStep_smul {m n : ℕ} {c : ℝ} (hc : 0 < c)
    (u : Fin n → ℝ) (Γ' : Matrix (Fin m) (Fin n) ℝ) :
    singleColStep (c • u) Γ' = singleColStep u Γ' := by
  ext i j
  simp only [singleColStep_apply, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne', false_or]
  split_ifs with huj
  · rfl
  · have hsum : ∑ i', Γ' i' j * (c * u j) = c * ∑ i', Γ' i' j * u j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ ↦ by ring
    rw [hsum]
    have hnum : Γ' i j * (c * u j) = c * (Γ' i j * u j) := by ring
    rw [hnum, mul_div_mul_left _ _ hc.ne']

/-- When every marginal pair `(U η, V η)` is a positive scalar multiple of `(u₀, v₀)`, the
multi-set Sinkhorn full-step sequence coincides identically with `singleSinkhornSeq S v₀ u₀`. -/
theorem multiSinkhornSeq_eq_single_of_scaled {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {u₀ : Fin n → ℝ} {v₀ : Fin m → ℝ}
    (hscale : ∀ η, ∃ c : ℝ, 0 < c ∧ U η = c • u₀ ∧ V η = c • v₀) (t : ℕ) :
    multiSinkhornSeq S U V t = singleSinkhornSeq S v₀ u₀ t := by
  induction t with
  | zero => rw [multiSinkhornSeq_zero, singleSinkhornSeq_zero]
  | succ t ih =>
    obtain ⟨c, hc, hUη, hVη⟩ := hscale (cyclicIdx k t)
    rw [multiSinkhornSeq_succ, singleSinkhornSeq_succ, ih, hUη, hVη,
      singleRowStep_smul hc, singleColStep_smul hc]

/-- When every marginal pair `(U η, V η)` is a positive scalar multiple of `(u₀, v₀)`, the
multi-set Sinkhorn half-step sequence coincides identically with
`singleSinkhornHalfSeq S v₀ u₀`. -/
theorem multiSinkhornHalfSeq_eq_single_of_scaled {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {u₀ : Fin n → ℝ} {v₀ : Fin m → ℝ}
    (hscale : ∀ η, ∃ c : ℝ, 0 < c ∧ U η = c • u₀ ∧ V η = c • v₀) (t : ℕ) :
    multiSinkhornHalfSeq S U V t = singleSinkhornHalfSeq S v₀ u₀ t := by
  obtain ⟨c, hc, hUη, hVη⟩ := hscale (cyclicIdx k t)
  rw [multiSinkhornHalfSeq_eq, singleSinkhornHalfSeq_eq,
    multiSinkhornSeq_eq_single_of_scaled hscale t, hUη, hVη, singleRowStep_smul hc]

private lemma normProb_smul {r : ℕ} {c : ℝ} (hc : 0 < c) (w : Fin r → ℝ) :
    normProb (c • w) = normProb w := by
  ext i
  simp only [normProb_apply, totalMass_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

private lemma achievedRowMarginal_smul {m n : ℕ} (c : ℝ) (u : Fin n → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) :
    achievedRowMarginal (c • u) Γ = c • achievedRowMarginal u Γ := by
  ext i
  simp only [achievedRowMarginal_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma achievedColMarginal_smul {m n : ℕ} (c : ℝ) (u : Fin n → ℝ)
    (Γ' : Matrix (Fin m) (Fin n) ℝ) :
    achievedColMarginal (c • u) Γ' = c • achievedColMarginal u Γ' := by
  ext j
  simp only [achievedColMarginal_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma marginalL1Error_smul {r : ℕ} {c : ℝ} (hc : 0 < c) (a b : Fin r → ℝ) :
    marginalL1Error (c • a) (c • b) = c * marginalL1Error a b := by
  rw [marginalL1Error_apply, marginalL1Error_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc]

private lemma scaled_base_props {m n k : ℕ} [NeZero k]
    {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {u₀ : Fin n → ℝ} {v₀ : Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i) (hZ : IsFeasiblePlan U V Z)
    (hscale : ∀ η, ∃ c : ℝ, 0 < c ∧ U η = c • u₀ ∧ V η = c • v₀) :
    (∀ j, 0 ≤ u₀ j) ∧ (∀ i, 0 ≤ v₀ i) ∧
      IsFeasiblePlan (fun _ : Fin 1 ↦ u₀) (fun _ : Fin 1 ↦ v₀) Z := by
  let η₀ : Fin k := ⟨0, NeZero.pos k⟩
  obtain ⟨c₀, hc₀, hU₀, hV₀⟩ := hscale η₀
  have hu₀ : ∀ j, 0 ≤ u₀ j := fun j ↦ by
    have h0 := hU η₀ j
    rw [hU₀, Pi.smul_apply, smul_eq_mul] at h0
    exact nonneg_of_mul_nonneg_right h0 hc₀
  have hv₀ : ∀ i, 0 ≤ v₀ i := fun i ↦ by
    have h0 := hV η₀ i
    rw [hV₀, Pi.smul_apply, smul_eq_mul] at h0
    exact nonneg_of_mul_nonneg_right h0 hc₀
  have hZ₀ : IsFeasiblePlan (fun _ : Fin 1 ↦ u₀) (fun _ : Fin 1 ↦ v₀) Z := by
    rw [isFeasiblePlan_iff]
    refine ⟨feasible_nonneg hZ, feasible_colSum hZ, fun _ i ↦ ?_⟩
    have hm := feasible_rowMarginal hZ η₀ i
    rw [hU₀, hV₀, Pi.smul_apply, smul_eq_mul] at hm
    have hmul : c₀ * ∑ j, Z i j * u₀ j = c₀ * v₀ i := by
      rw [Finset.mul_sum]
      calc ∑ j, c₀ * (Z i j * u₀ j) = ∑ j, Z i j * (c₀ * u₀ j) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = c₀ * v₀ i := hm
    exact mul_left_cancel₀ hc₀.ne' hmul
  exact ⟨hu₀, hv₀, hZ₀⟩

/-- Multi-set Sinkhorn KL convergence rate for scale-invariant marginal sets
`U η = c_η • u₀`, `V η = c_η • v₀` (`c_η > 0`): within
`T = ⌊log(1 + 2 * Δ / α) / δ⌋ + 1 ≤ k * (⌊log(1 + 2 * Δ / α) / δ⌋ + 1)` steps, there exists
`t < T` with both active normalized KL divergences at most `δ`. -/
theorem multiSinkhorn_kl_convergence_of_scaled {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {u₀ : Fin n → ℝ} {v₀ : Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (hscale : ∀ η, ∃ c : ℝ, 0 < c ∧ U η = c • u₀ ∧ V η = c • v₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t < Nat.floor (Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / δ) + 1,
      vecKLDiv (normProb (V (cyclicIdx k t)))
          (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) ≤ δ ∧
        vecKLDiv (normProb (U (cyclicIdx k t)))
          (normProb (achievedColMarginal (U (cyclicIdx k t))
            (multiSinkhornHalfSeq S U V t))) ≤ δ := by
  obtain ⟨hu₀, hv₀, hZ₀⟩ := scaled_base_props hU hV hZ hscale
  obtain ⟨t, ht, hrow, hcol⟩ :=
    singleSinkhorn_kl_convergence hS hS_col hv₀ hu₀ hZ₀ hsupp hδ
  obtain ⟨c, hc, hUη, hVη⟩ := hscale (cyclicIdx k t)
  refine ⟨t, ht, ?_, ?_⟩
  · rwa [multiSinkhornSeq_eq_single_of_scaled hscale t, hUη, hVη,
      achievedRowMarginal_smul, normProb_smul hc, normProb_smul hc]
  · rwa [multiSinkhornHalfSeq_eq_single_of_scaled hscale t, hUη,
      achievedColMarginal_smul, normProb_smul hc, normProb_smul hc]

/-- Simultaneous multi-set Sinkhorn KL convergence rate for scale-invariant marginal sets
`U η = c_η • u₀`, `V η = c_η • v₀` (`c_η > 0`): within
`T = ⌊log(1 + 2 * Δ / α) / δ⌋ + 1` steps, there exists `t < T` at which every marginal set `η`
simultaneously has both normalized KL divergences at most `δ`. -/
theorem multiSinkhorn_kl_convergence_forall_of_scaled {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {u₀ : Fin n → ℝ} {v₀ : Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (hscale : ∀ η, ∃ c : ℝ, 0 < c ∧ U η = c • u₀ ∧ V η = c • v₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t < Nat.floor (Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / δ) + 1,
      ∀ η : Fin k,
        vecKLDiv (normProb (V η))
            (normProb (achievedRowMarginal (U η) (multiSinkhornSeq S U V t))) ≤ δ ∧
          vecKLDiv (normProb (U η))
            (normProb (achievedColMarginal (U η) (multiSinkhornHalfSeq S U V t))) ≤ δ := by
  obtain ⟨hu₀, hv₀, hZ₀⟩ := scaled_base_props hU hV hZ hscale
  obtain ⟨t, ht, hrow, hcol⟩ :=
    singleSinkhorn_kl_convergence hS hS_col hv₀ hu₀ hZ₀ hsupp hδ
  refine ⟨t, ht, fun η ↦ ?_⟩
  obtain ⟨c, hc, hUη, hVη⟩ := hscale η
  refine ⟨?_, ?_⟩
  · rwa [multiSinkhornSeq_eq_single_of_scaled hscale t, hUη, hVη,
      achievedRowMarginal_smul, normProb_smul hc, normProb_smul hc]
  · rwa [multiSinkhornHalfSeq_eq_single_of_scaled hscale t, hUη,
      achievedColMarginal_smul, normProb_smul hc, normProb_smul hc]

/-- Simultaneous multi-set Sinkhorn $L_1$ convergence rate for scale-invariant marginal sets
`U η = c_η • u₀`, `V η = c_η • v₀` (`c_η > 0`) with `totalMass (V η) ≤ hMax`: within
`T = ⌊2 * hMax^2 * log(1 + 2 * Δ / α) / ε^2⌋ + 1` steps, there exists `t < T` at which every
marginal set `η` simultaneously has row and column $L_1$ errors at most `ε`. -/
theorem multiSinkhorn_L1_convergence_forall_of_scaled {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {u₀ : Fin n → ℝ} {v₀ : Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (hscale : ∀ η, ∃ c : ℝ, 0 < c ∧ U η = c • u₀ ∧ V η = c • v₀)
    {hMax : ℝ} (hhMax_pos : 0 < hMax) (hhMax : ∀ η, totalMass (V η) ≤ hMax)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t < Nat.floor
        (2 * hMax ^ 2 *
          Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2) + 1,
      ∀ η : Fin k,
        marginalL1Error (V η) (achievedRowMarginal (U η) (multiSinkhornSeq S U V t)) ≤ ε ∧
          marginalL1Error (U η)
            (achievedColMarginal (U η) (multiSinkhornHalfSeq S U V t)) ≤ ε := by
  obtain ⟨hu₀, hv₀, hZ₀⟩ := scaled_base_props hU hV hZ hscale
  let h₀ : ℝ := totalMass u₀
  have hh₀_nonneg : 0 ≤ h₀ := totalMass_nonneg hu₀
  rcases eq_or_lt_of_le hh₀_nonneg with hh₀_zero | hh₀_pos
  · have hbal := feasible_balanced hZ₀ 0
    have hv₀_zero : totalMass v₀ = 0 := hbal.trans hh₀_zero.symm
    have hzm := singleSinkhorn_zero_mass (S := S) hv₀ hu₀ hv₀_zero hbal
    have harg_nonneg : 0 ≤ 2 * hMax ^ 2 *
        Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2 := by
      have hex : ∃ i j, 0 < S i j := ⟨(hS_col ⟨0, NeZero.pos n⟩).choose, ⟨0, NeZero.pos n⟩,
        (hS_col ⟨0, NeZero.pos n⟩).choose_spec⟩
      have hα_pos : 0 < scoreRatio S := scoreRatio_pos hex
      have hΔ_nonneg : (0 : ℝ) ≤ maxColSupport S := Nat.cast_nonneg _
      have hlog_nonneg : 0 ≤ Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) :=
        Real.log_nonneg (by linarith [div_nonneg (mul_nonneg zero_le_two hΔ_nonneg) hα_pos.le])
      positivity
    refine ⟨0, Nat.succ_pos _, fun η ↦ ?_⟩
    obtain ⟨c, hc, hUη, hVη⟩ := hscale η
    refine ⟨?_, ?_⟩
    · rw [multiSinkhornSeq_eq_single_of_scaled hscale 0, hUη, hVη,
        achievedRowMarginal_smul, marginalL1Error_smul hc, ← singleRowL1Error_apply, hzm.2.2.1,
        mul_zero]
      exact hε.le
    · rw [multiSinkhornHalfSeq_eq_single_of_scaled hscale 0, hUη,
        achievedColMarginal_smul, marginalL1Error_smul hc, ← singleColL1Error_apply, hzm.2.2.2,
        mul_zero]
      exact hε.le
  · let ε₀ : ℝ := ε * h₀ / hMax
    have hε₀ : 0 < ε₀ := div_pos (mul_pos hε hh₀_pos) hhMax_pos
    obtain ⟨t, ht, hrow, hcol⟩ :=
      singleSinkhorn_L1_convergence hS hS_col hv₀ hu₀ hZ₀ hsupp hε₀
    have hT_eq :
        Nat.floor (2 * (totalMass u₀) ^ 2 *
            Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε₀ ^ 2) + 1 =
          Nat.floor (2 * hMax ^ 2 *
            Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2) + 1 := by
      congr 2
      dsimp only [ε₀, h₀]
      field_simp [hh₀_pos.ne', hhMax_pos.ne', hε.ne']
      exact mul_div_cancel_left₀ _ hh₀_pos.ne'
    rw [hT_eq] at ht
    refine ⟨t, ht, fun η ↦ ?_⟩
    obtain ⟨c, hc, hUη, hVη⟩ := hscale η
    have hc_le : c ≤ hMax / h₀ := by
      rw [le_div_iff₀ hh₀_pos]
      have hmass_c : c * h₀ = totalMass (V η) := by
        rw [feasible_balanced hZ η, hUη, totalMass_apply]
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← totalMass_apply, h₀]
      linarith [hhMax η]
    have hbound : c * ε₀ ≤ ε := by
      calc c * ε₀ ≤ (hMax / h₀) * ε₀ :=
            mul_le_mul_of_nonneg_right hc_le hε₀.le
        _ = ε := by
            dsimp only [ε₀]
            field_simp [hh₀_pos.ne', hhMax_pos.ne']
    refine ⟨?_, ?_⟩
    · rw [multiSinkhornSeq_eq_single_of_scaled hscale t, hUη, hVη,
        achievedRowMarginal_smul, marginalL1Error_smul hc, ← singleRowL1Error_apply]
      exact (mul_le_mul_of_nonneg_left hrow hc.le).trans hbound
    · rw [multiSinkhornHalfSeq_eq_single_of_scaled hscale t, hUη,
        achievedColMarginal_smul, marginalL1Error_smul hc, ← singleColL1Error_apply]
      exact (mul_le_mul_of_nonneg_left hcol hc.le).trans hbound

/-- Multi-set Sinkhorn $L_1$ convergence rate for scale-invariant marginal sets
`U η = c_η • u₀`, `V η = c_η • v₀` (`c_η > 0`) with `totalMass (V η) ≤ hMax`: within
`T = ⌊2 * hMax^2 * log(1 + 2 * Δ / α) / ε^2⌋ + 1` steps (and hence within `k * T` steps),
there exists `t < T` with both `multiRowL1Error S U V t ≤ ε` and
`multiColL1Error S U V t ≤ ε`. -/
theorem multiSinkhorn_L1_convergence_of_scaled {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {u₀ : Fin n → ℝ} {v₀ : Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (hscale : ∀ η, ∃ c : ℝ, 0 < c ∧ U η = c • u₀ ∧ V η = c • v₀)
    {hMax : ℝ} (hhMax_pos : 0 < hMax) (hhMax : ∀ η, totalMass (V η) ≤ hMax)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t < Nat.floor
        (2 * hMax ^ 2 *
          Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2) + 1,
      multiRowL1Error S U V t ≤ ε ∧ multiColL1Error S U V t ≤ ε := by
  obtain ⟨t, ht, hall⟩ :=
    multiSinkhorn_L1_convergence_forall_of_scaled hS hS_col hU hV hZ hsupp hscale hhMax_pos hhMax hε
  refine ⟨t, ht, ?_⟩
  simpa [multiRowL1Error_apply, multiColL1Error_apply] using hall (cyclicIdx k t)

private lemma log_one_add_two_mul_maxColSupport_div_scoreRatio_le {m n : ℕ} [NeZero m] [NeZero n]
    {W S : Matrix (Fin m) (Fin n) ℝ} {τ wMin wMax : ℝ}
    (hτ : 0 < τ) (hW : ∀ i j, wMin ≤ W i j ∧ W i j ≤ wMax)
    (hS : S = W.map fun w ↦ Real.exp (w / τ)) :
    Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) ≤
      Real.log (1 + 2 * (m : ℝ)) + (wMax - wMin) / τ := by
  have hS_pos : ∀ i j, 0 < S i j := fun i j ↦ by
    rw [hS, Matrix.map_apply]
    exact Real.exp_pos _
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  let j₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hex : ∃ i j, 0 < S i j := ⟨i₀, j₀, hS_pos i₀ j₀⟩
  have hsMin_mem : ∃ i j, S i j = minPosScore S := by
    obtain ⟨i₁, j₁, _, hmin⟩ := exists_eq_minPosScore hex
    exact ⟨i₁, j₁, hmin⟩
  have hsMax_mem : ∃ i j, S i j = maxScore S := by
    obtain ⟨⟨i₁, j₁⟩, _, hmax⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset (Fin m × Fin n)))
      ⟨(i₀, j₀), Finset.mem_univ _⟩ (fun p : Fin m × Fin n ↦ S p.1 p.2)
    refine ⟨i₁, j₁, ?_⟩
    rw [maxScore_def]
    exact hmax.symm
  have hrange := log_exp_score_range_le_of_matrix (NeZero.pos m) W S τ wMin wMax
    (minPosScore S) (maxScore S) hτ hW hS hsMin_mem hsMax_mem
  rw [← scoreRatio_apply] at hrange
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hα_pos : 0 < scoreRatio S := scoreRatio_pos hex
  have hα_le : scoreRatio S ≤ 1 := scoreRatio_le_one S
  have hΔ_le : (maxColSupport S : ℝ) ≤ (m : ℝ) := by
    rw [maxColSupport_apply]
    exact_mod_cast Finset.sup_le fun j _ ↦ colSupportCount_le S j
  have h1_le_inv : 1 ≤ 1 / scoreRatio S := (one_le_div hα_pos).mpr hα_le
  have harg_le : 1 + 2 * (maxColSupport S : ℝ) / scoreRatio S ≤
      (1 + 2 * (m : ℝ)) / scoreRatio S := by
    have hdiv : 2 * (maxColSupport S : ℝ) / scoreRatio S ≤ 2 * (m : ℝ) / scoreRatio S :=
      div_le_div_of_nonneg_right (by linarith) hα_pos.le
    rw [add_div]
    linarith
  have harg_pos : 0 < 1 + 2 * (maxColSupport S : ℝ) / scoreRatio S := by positivity
  have h1 := Real.log_le_log harg_pos harg_le
  have hsplit : (1 + 2 * (m : ℝ)) / scoreRatio S =
      ((1 + 2 * (m : ℝ)) / (m : ℝ)) * ((m : ℝ) / scoreRatio S) := by
    field_simp [hm_pos.ne', hα_pos.ne']
  have h2 : Real.log ((1 + 2 * (m : ℝ)) / scoreRatio S) =
      Real.log ((1 + 2 * (m : ℝ)) / (m : ℝ)) + Real.log ((m : ℝ) / scoreRatio S) := by
    rw [hsplit, Real.log_mul (div_pos (by linarith) hm_pos).ne'
      (div_pos hm_pos hα_pos).ne']
  have h3 : Real.log ((1 + 2 * (m : ℝ)) / (m : ℝ)) + Real.log (m : ℝ) =
      Real.log (1 + 2 * (m : ℝ)) := by
    rw [← Real.log_mul (div_pos (by linarith) hm_pos).ne' hm_pos.ne',
      div_mul_cancel₀ _ hm_pos.ne']
  linarith

/-- Entropic-regularized single-set Sinkhorn $L_1$ convergence rate: for
`S = W.map (fun w ↦ Real.exp (w / τ))` with `0 < τ` and `wMin ≤ W i j ≤ wMax`, assuming only
marginal mass balance `totalMass v = totalMass u`, single-set Sinkhorn achieves row and column
$L_1$ errors at most `ε` within
`T = ⌊2 * (totalMass u)^2 * (log(1 + 2 * m) + (wMax - wMin) / τ) / ε^2⌋ + 1` steps. -/
theorem singleSinkhorn_entropic_L1_convergence {m n : ℕ} [NeZero m] [NeZero n]
    {W S : Matrix (Fin m) (Fin n) ℝ} {v : Fin m → ℝ} {u : Fin n → ℝ}
    {τ wMin wMax ε : ℝ}
    (hτ : 0 < τ) (hW : ∀ i j, wMin ≤ W i j ∧ W i j ≤ wMax)
    (hS : S = W.map fun w ↦ Real.exp (w / τ))
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ j, 0 ≤ u j)
    (hmass : totalMass v = totalMass u)
    (hε : 0 < ε) :
    ∃ t < Nat.floor
        (2 * (totalMass u) ^ 2 *
          (Real.log (1 + 2 * (m : ℝ)) + (wMax - wMin) / τ) / ε ^ 2) + 1,
      singleRowL1Error S v u t ≤ ε ∧ singleColL1Error S v u t ≤ ε := by
  have hS_pos : ∀ i j, 0 < S i j := fun i j ↦ by
    rw [hS, Matrix.map_apply]
    exact Real.exp_pos _
  have hlog_le := log_one_add_two_mul_maxColSupport_div_scoreRatio_le hτ hW hS
  obtain ⟨t, ht, hrow, hcol⟩ := singleSinkhorn_L1_convergence_of_pos hS_pos hv hu hmass hε
  have hT_le :
      Nat.floor (2 * (totalMass u) ^ 2 *
          Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2) + 1 ≤
        Nat.floor (2 * (totalMass u) ^ 2 *
          (Real.log (1 + 2 * (m : ℝ)) + (wMax - wMin) / τ) / ε ^ 2) + 1 := by
    refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (sq_nonneg ε)
  exact ⟨t, lt_of_lt_of_le ht hT_le, hrow, hcol⟩

/-- Simultaneous entropic-regularized multi-set Sinkhorn $L_1$ convergence rate for
scale-invariant marginal sets `U η = c_η • u₀`, `V η = c_η • v₀` (`c_η > 0`) with
`totalMass (V η) ≤ hMax`: within
`T = ⌊2 * hMax^2 * (log(1 + 2 * m) + (wMax - wMin) / τ) / ε^2⌋ + 1` steps, there exists `t < T`
at which every marginal set `η` simultaneously has row and column $L_1$ errors at most `ε`. -/
theorem multiSinkhorn_entropic_L1_convergence_forall_of_scaled {m n k : ℕ}
    [NeZero m] [NeZero n] [NeZero k]
    {W S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {u₀ : Fin n → ℝ} {v₀ : Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    {τ wMin wMax hMax ε : ℝ}
    (hτ : 0 < τ) (hW : ∀ i j, wMin ≤ W i j ∧ W i j ≤ wMax)
    (hS : S = W.map fun w ↦ Real.exp (w / τ))
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z)
    (hscale : ∀ η, ∃ c : ℝ, 0 < c ∧ U η = c • u₀ ∧ V η = c • v₀)
    (hhMax_pos : 0 < hMax) (hhMax : ∀ η, totalMass (V η) ≤ hMax)
    (hε : 0 < ε) :
    ∃ t < Nat.floor
        (2 * hMax ^ 2 *
          (Real.log (1 + 2 * (m : ℝ)) + (wMax - wMin) / τ) / ε ^ 2) + 1,
      ∀ η : Fin k,
        marginalL1Error (V η) (achievedRowMarginal (U η) (multiSinkhornSeq S U V t)) ≤ ε ∧
          marginalL1Error (U η)
            (achievedColMarginal (U η) (multiSinkhornHalfSeq S U V t)) ≤ ε := by
  have hS_pos : ∀ i j, 0 < S i j := fun i j ↦ by
    rw [hS, Matrix.map_apply]
    exact Real.exp_pos _
  have hlog_le := log_one_add_two_mul_maxColSupport_div_scoreRatio_le hτ hW hS
  obtain ⟨t, ht, hall⟩ := multiSinkhorn_L1_convergence_forall_of_scaled
    (fun i j ↦ (hS_pos i j).le) (fun j ↦ ⟨⟨0, NeZero.pos m⟩, hS_pos _ j⟩)
    hU hV hZ (fun i j _ ↦ hS_pos i j) hscale hhMax_pos hhMax hε
  have hT_le :
      Nat.floor (2 * hMax ^ 2 *
          Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2) + 1 ≤
        Nat.floor (2 * hMax ^ 2 *
          (Real.log (1 + 2 * (m : ℝ)) + (wMax - wMin) / τ) / ε ^ 2) + 1 := by
    refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (sq_nonneg ε)
  exact ⟨t, lt_of_lt_of_le ht hT_le, hall⟩

/-- Entropic-regularized multi-set Sinkhorn $L_1$ convergence rate for scale-invariant marginal
sets `U η = c_η • u₀`, `V η = c_η • v₀` (`c_η > 0`) with `totalMass (V η) ≤ hMax`: within
`T = ⌊2 * hMax^2 * (log(1 + 2 * m) + (wMax - wMin) / τ) / ε^2⌋ + 1` steps (and hence within
`k * T` steps), there exists `t < T` with both `multiRowL1Error S U V t ≤ ε` and
`multiColL1Error S U V t ≤ ε`. -/
theorem multiSinkhorn_entropic_L1_convergence_of_scaled {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    {W S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {u₀ : Fin n → ℝ} {v₀ : Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    {τ wMin wMax hMax ε : ℝ}
    (hτ : 0 < τ) (hW : ∀ i j, wMin ≤ W i j ∧ W i j ≤ wMax)
    (hS : S = W.map fun w ↦ Real.exp (w / τ))
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z)
    (hscale : ∀ η, ∃ c : ℝ, 0 < c ∧ U η = c • u₀ ∧ V η = c • v₀)
    (hhMax_pos : 0 < hMax) (hhMax : ∀ η, totalMass (V η) ≤ hMax)
    (hε : 0 < ε) :
    ∃ t < Nat.floor
        (2 * hMax ^ 2 *
          (Real.log (1 + 2 * (m : ℝ)) + (wMax - wMin) / τ) / ε ^ 2) + 1,
      multiRowL1Error S U V t ≤ ε ∧ multiColL1Error S U V t ≤ ε := by
  obtain ⟨t, ht, hall⟩ :=
    multiSinkhorn_entropic_L1_convergence_forall_of_scaled
      hτ hW hS hU hV hZ hscale hhMax_pos hhMax hε
  refine ⟨t, ht, ?_⟩
  simpa [multiRowL1Error_apply, multiColL1Error_apply] using hall (cyclicIdx k t)

/-! ### Binary-Weight Multi-Set Sinkhorn Convergence Rates -/

section BinaryWeightMultiSet

private lemma multiSinkhorn_vHat_mass_of_feasible {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (t : ℕ) (η : Fin k) :
    totalMass (achievedRowMarginal (U η) (multiSinkhornSeq S U V t)) = totalMass (V η) := by
  have hcol := sum_col_multiSinkhornSeq_of_feasible hS hS_col hU hV hZ hsupp t
  rw [feasible_balanced hZ η, totalMass_apply, totalMass_apply]
  simp_rw [achievedRowMarginal_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, hcol j, one_mul]

private lemma multiSinkhorn_uHat_mass_of_feasible {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (t : ℕ) :
    totalMass (achievedColMarginal (U (cyclicIdx k t)) (multiSinkhornHalfSeq S U V t)) =
      totalMass (U (cyclicIdx k t)) := by
  let η : Fin k := cyclicIdx k t
  let Γ : Matrix (Fin m) (Fin n) ℝ := multiSinkhornSeq S U V t
  let Γ' : Matrix (Fin m) (Fin n) ℝ := multiSinkhornHalfSeq S U V t
  have hΓ_nn := multiSinkhornSeq_nonneg hS hU hV t
  rw [← feasible_balanced hZ η, totalMass_apply, totalMass_apply]
  simp_rw [achievedColMarginal_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden_nn : 0 ≤ ∑ j, Γ i j * U η j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hΓ_nn i j) (hU η j)
  rcases hden_nn.eq_or_lt with h0 | hpos
  · have hΓu_zero : ∀ j, Γ i j * U η j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        mul_nonneg (hΓ_nn i j') (hU η j')).mp h0.symm j (Finset.mem_univ j)
    have hZu_zero : ∀ j, Z i j * U η j = 0 := fun j ↦ by
      rcases (feasible_nonneg hZ i j).eq_or_lt with hZ0 | hZpos
      · simp [← hZ0]
      · have hΓpos := multiSinkhornSeq_pos_of_supp hS hS_col hU hV hZ hsupp t hZpos
        simp [(mul_eq_zero.mp (hΓu_zero j)).resolve_left hΓpos.ne']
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
  · have hden_ne : achievedRowMarginal (U η) Γ i ≠ 0 := by
      rw [achievedRowMarginal_apply]; exact hpos.ne'
    simpa [Γ', η, Γ, achievedRowMarginal_apply, multiSinkhornHalfSeq_eq] using
      achievedRowMarginal_singleRowStep (v := V η) (u := U η) (Γ := Γ) hden_ne

private lemma multiSinkhorn_vHat_pos_of_pos {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (t : ℕ) (η : Fin k) {i : Fin m} (hvi : 0 < V η i) :
    0 < achievedRowMarginal (U η) (multiSinkhornSeq S U V t) i := by
  have hex : ∃ j, 0 < Z i j ∧ 0 < U η j := by
    by_contra h
    push Not at h
    have hsum0 : ∑ j, Z i j * U η j = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rcases (feasible_nonneg hZ i j).eq_or_lt with h0 | hpos
      · simp [← h0]
      · simp [le_antisymm (h j hpos) (hU η j)]
    linarith [feasible_rowMarginal hZ η i]
  obtain ⟨j, hZij, huj⟩ := hex
  have hΓ_nn := multiSinkhornSeq_nonneg hS hU hV t
  have hΓ_pos := multiSinkhornSeq_pos_of_supp hS hS_col hU hV hZ hsupp t hZij
  rw [achievedRowMarginal_apply]
  exact lt_of_lt_of_le (mul_pos hΓ_pos huj)
    (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hΓ_nn i j') (hU η j')) (Finset.mem_univ j))

private lemma multiSinkhorn_uHat_pos_of_pos {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (t : ℕ) {j : Fin n} (huj : 0 < U (cyclicIdx k t) j) :
    0 < achievedColMarginal (U (cyclicIdx k t)) (multiSinkhornHalfSeq S U V t) j := by
  have hex : ∃ i₀, 0 < Z i₀ j := by
    by_contra h
    push Not at h
    have hsum0 : ∑ i, Z i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (feasible_nonneg hZ i j)
    linarith [feasible_colSum hZ j]
  obtain ⟨i₀, hZ0⟩ := hex
  have hΓ'_nn := multiSinkhornHalfSeq_nonneg hS hU hV t
  have hΓ'0 := multiSinkhornHalfSeq_pos_of_supp hS hS_col hU hV hZ hsupp t hZ0
  rw [achievedColMarginal_apply]
  exact lt_of_lt_of_le (mul_pos hΓ'0 huj)
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hΓ'_nn i j) (hU _ j)) (Finset.mem_univ i₀))

private lemma multiSinkhorn_active_kl_nonneg {m n k : ℕ} [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ}
    {V : Fin k → Fin m → ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j) (t : ℕ) :
    0 ≤ vecKLDiv (normProb (V (cyclicIdx k t)))
        (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) ∧
      0 ≤ vecKLDiv (normProb (U (cyclicIdx k t)))
        (normProb (achievedColMarginal (U (cyclicIdx k t)) (multiSinkhornHalfSeq S U V t))) := by
  let η : Fin k := cyclicIdx k t
  rcases (totalMass_nonneg (hV η)).eq_or_lt with hV0_eq | hV_pos
  · have hV0 : totalMass (V η) = 0 := hV0_eq.symm
    have hU0 : totalMass (U η) = 0 := (feasible_balanced hZ η).symm.trans hV0
    have hV_eq : V η = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hV η i').mp
        (by rwa [← totalMass_apply]) i (Finset.mem_univ i)
    have hU_eq : U η = 0 := funext fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hU η j').mp
        (by rwa [← totalMass_apply]) j (Finset.mem_univ j)
    exact ⟨by simp [η, hV_eq, vecKLDiv_apply], by simp [η, hU_eq, vecKLDiv_apply]⟩
  · have hU_pos : 0 < totalMass (U η) := by rwa [← feasible_balanced hZ η]
    have hvHat_mass := multiSinkhorn_vHat_mass_of_feasible hS hS_col hU hV hZ hsupp t η
    have huHat_mass := multiSinkhorn_uHat_mass_of_feasible hS hS_col hU hV hZ hsupp t
    have hΓ_nn := multiSinkhornSeq_nonneg hS hU hV t
    have hΓ'_nn := multiSinkhornHalfSeq_nonneg hS hU hV t
    refine ⟨?_, ?_⟩
    · refine vecKLDiv_nonneg_of_supp (normProb_nonneg (hV η))
        (normProb_nonneg (achievedRowMarginal_nonneg hΓ_nn (hU η))) (fun i hi ↦ ?_)
        ((totalMass_normProb_eq_one hV_pos.ne').trans
          (totalMass_normProb_eq_one (hvHat_mass ▸ hV_pos).ne').symm)
      rw [normProb_apply] at hi ⊢
      have hvi : 0 < V η i := (div_pos_iff_of_pos_right hV_pos).mp hi
      rw [hvHat_mass]
      exact div_pos (multiSinkhorn_vHat_pos_of_pos hS hS_col hU hV hZ hsupp t η hvi) hV_pos
    · refine vecKLDiv_nonneg_of_supp (normProb_nonneg (hU η))
        (normProb_nonneg (achievedColMarginal_nonneg hΓ'_nn (hU η))) (fun j hj ↦ ?_)
        ((totalMass_normProb_eq_one hU_pos.ne').trans
          (totalMass_normProb_eq_one (huHat_mass ▸ hU_pos).ne').symm)
      rw [normProb_apply] at hj ⊢
      have huj : 0 < U η j := (div_pos_iff_of_pos_right hU_pos).mp hj
      rw [huHat_mass]
      exact div_pos (multiSinkhorn_uHat_pos_of_pos hS hS_col hU hV hZ hsupp t huj) hU_pos

/-- Multi-set Sinkhorn KL convergence rate for binary column weights `U η j ∈ {0, c}` (`0 < c`)
without scale-invariance: within `T = ⌊n * log(1 + 2 * Δ / α) / δ⌋ + 1` steps, there exists
`t < T` with both active normalized KL divergences at most `δ`. -/
theorem multiSinkhorn_kl_convergence_of_binary {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (hc : 0 < c) (hbin : ∀ η j, U η j = 0 ∨ U η j = c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t < Nat.floor
        ((n : ℝ) * Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / δ) + 1,
      vecKLDiv (normProb (V (cyclicIdx k t)))
          (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) ≤ δ ∧
        vecKLDiv (normProb (U (cyclicIdx k t)))
          (normProb (achievedColMarginal (U (cyclicIdx k t))
            (multiSinkhornHalfSeq S U V t))) ≤ δ := by
  let B : ℝ := (n : ℝ) * Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S)
  let T : ℕ := Nat.floor (B / δ) + 1
  have htele := unweightedKLDiv_telescoping_le_of_binary hS hS_col hU hV hZ hsupp hc hbin T
  have hinit := unweightedKLDiv_initPlan_le hS hS_col hZ hsupp
  have hnonneg_T := unweightedKLDiv_multiSinkhornSeq_nonneg hS hS_col hU hV hZ hsupp T
  have hsum_le :
      ∑ t ∈ Finset.range T,
        (vecKLDiv (normProb (V (cyclicIdx k t)))
            (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) +
          vecKLDiv (normProb (U (cyclicIdx k t)))
            (normProb (achievedColMarginal (U (cyclicIdx k t))
              (multiSinkhornHalfSeq S U V t)))) ≤ B := by
    linarith
  have hB_lt : B < (T : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (by exact_mod_cast Nat.lt_floor_add_one (B / δ))
  by_contra hcontra
  push Not at hcontra
  have hterm_ge : ∀ t ∈ Finset.range T,
      δ ≤ vecKLDiv (normProb (V (cyclicIdx k t)))
          (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) +
        vecKLDiv (normProb (U (cyclicIdx k t)))
          (normProb (achievedColMarginal (U (cyclicIdx k t))
            (multiSinkhornHalfSeq S U V t))) := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp ht
    obtain ⟨hrow_kl, hcol_kl⟩ := multiSinkhorn_active_kl_nonneg hS hS_col hU hV hZ hsupp t
    by_cases hrow_le :
        vecKLDiv (normProb (V (cyclicIdx k t)))
          (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) ≤ δ
    · have hcol_gt := hcontra t ht_lt hrow_le
      linarith
    · push Not at hrow_le
      linarith
  have hsum_ge : (T : ℝ) * δ ≤
      ∑ t ∈ Finset.range T,
        (vecKLDiv (normProb (V (cyclicIdx k t)))
            (normProb (achievedRowMarginal (U (cyclicIdx k t)) (multiSinkhornSeq S U V t))) +
          vecKLDiv (normProb (U (cyclicIdx k t)))
            (normProb (achievedColMarginal (U (cyclicIdx k t))
              (multiSinkhornHalfSeq S U V t)))) := by
    calc (T : ℝ) * δ = ∑ _t ∈ Finset.range T, δ := by simp
      _ ≤ _ := Finset.sum_le_sum hterm_ge
  linarith

/-- Multi-set Sinkhorn $L_1$ convergence rate for binary column weights `U η j ∈ {0, c}` (`0 < c`)
with `totalMass (V η) ≤ hMax`: within
`T = ⌊2 * hMax^2 * n * log(1 + 2 * Δ / α) / ε^2⌋ + 1` steps, there exists `t < T` with both
`multiRowL1Error S U V t ≤ ε` and `multiColL1Error S U V t ≤ ε`. -/
theorem multiSinkhorn_L1_convergence_of_binary {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]
    {S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} {c hMax ε : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hS_col : ∀ j, ∃ i, 0 < S i j)
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z) (hsupp : ∀ i j, 0 < Z i j → 0 < S i j)
    (hc : 0 < c) (hbin : ∀ η j, U η j = 0 ∨ U η j = c)
    (hhMax_pos : 0 < hMax) (hhMax : ∀ η, totalMass (V η) ≤ hMax)
    (hε : 0 < ε) :
    ∃ t < Nat.floor
        (2 * hMax ^ 2 * (n : ℝ) *
          Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2) + 1,
      multiRowL1Error S U V t ≤ ε ∧ multiColL1Error S U V t ≤ ε := by
  let δ : ℝ := ε ^ 2 / (2 * hMax ^ 2)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) (by positivity)
  obtain ⟨t, ht, hrow_kl, hcol_kl⟩ :=
    multiSinkhorn_kl_convergence_of_binary hS hS_col hU hV hZ hsupp hc hbin hδ
  have hT_eq :
      Nat.floor ((n : ℝ) * Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / δ) + 1 =
        Nat.floor (2 * hMax ^ 2 * (n : ℝ) *
          Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2) + 1 := by
    congr 2
    dsimp only [δ]
    field_simp [hhMax_pos.ne', hε.ne']
  rw [hT_eq] at ht
  let η : Fin k := cyclicIdx k t
  rcases (totalMass_nonneg (hV η)).eq_or_lt with hV0_eq | hV_pos
  · have hV0 : totalMass (V η) = 0 := hV0_eq.symm
    have hU0 : totalMass (U η) = 0 := (feasible_balanced hZ η).symm.trans hV0
    have hV_eq : V η = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hV η i').mp
        (by rwa [← totalMass_apply]) i (Finset.mem_univ i)
    have hU_eq : U η = 0 := funext fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hU η j').mp
        (by rwa [← totalMass_apply]) j (Finset.mem_univ j)
    have hvHat0 : achievedRowMarginal (U η) (multiSinkhornSeq S U V t) = 0 := by
      ext i
      simp [achievedRowMarginal_apply, hU_eq]
    have huHat0 : achievedColMarginal (U η) (multiSinkhornHalfSeq S U V t) = 0 := by
      ext j
      simp [achievedColMarginal_apply, hU_eq]
    refine ⟨t, ht, ?_, ?_⟩
    · rw [multiRowL1Error_apply]
      change marginalL1Error (V η) (achievedRowMarginal (U η) (multiSinkhornSeq S U V t)) ≤ ε
      rw [hvHat0, hV_eq, marginalL1Error_self]
      exact hε.le
    · rw [multiColL1Error_apply]
      change marginalL1Error (U η) (achievedColMarginal (U η) (multiSinkhornHalfSeq S U V t)) ≤ ε
      rw [huHat0, hU_eq, marginalL1Error_self]
      exact hε.le
  · let h : ℝ := totalMass (V η)
    have hh_pos : 0 < h := hV_pos
    have hU_mass : totalMass (U η) = h := (feasible_balanced hZ η).symm
    have hU_pos : 0 < totalMass (U η) := by rwa [hU_mass]
    have hδ_le : δ ≤ ε ^ 2 / (2 * h ^ 2) := by
      refine div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_
      nlinarith [hhMax η, hh_pos]
    have hvHat_mass := multiSinkhorn_vHat_mass_of_feasible hS hS_col hU hV hZ hsupp t η
    have huHat_mass := multiSinkhorn_uHat_mass_of_feasible hS hS_col hU hV hZ hsupp t
    have hΓ_nn := multiSinkhornSeq_nonneg hS hU hV t
    have hΓ'_nn := multiSinkhornHalfSeq_nonneg hS hU hV t
    refine ⟨t, ht, ?_, ?_⟩
    · rw [multiRowL1Error_apply]
      exact L1_le_of_normProb_kl_le hh_pos hε (hV η) rfl
        (achievedRowMarginal_nonneg hΓ_nn (hU η)) hvHat_mass
        (fun i hi ↦ by
          rw [normProb_apply] at hi ⊢
          have hvi : 0 < V η i := (div_pos_iff_of_pos_right hh_pos).mp hi
          rw [hvHat_mass]
          exact div_pos (multiSinkhorn_vHat_pos_of_pos hS hS_col hU hV hZ hsupp t η hvi) hh_pos)
        (hrow_kl.trans hδ_le)
    · rw [multiColL1Error_apply]
      exact L1_le_of_normProb_kl_le hh_pos hε (hU η) hU_mass
        (achievedColMarginal_nonneg hΓ'_nn (hU η)) (huHat_mass.trans hU_mass)
        (fun j hj ↦ by
          rw [normProb_apply] at hj ⊢
          have huj : 0 < U η j := (div_pos_iff_of_pos_right hU_pos).mp hj
          rw [huHat_mass, hU_mass]
          exact div_pos (multiSinkhorn_uHat_pos_of_pos hS hS_col hU hV hZ hsupp t huj) hh_pos)
        (hcol_kl.trans hδ_le)

/-- Entropic-regularized multi-set Sinkhorn $L_1$ convergence rate for binary column weights
`U η j ∈ {0, c}` (`0 < c`) with `totalMass (V η) ≤ hMax`: within
`T = ⌊2 * hMax^2 * n * (log(1 + 2 * m) + (wMax - wMin) / τ) / ε^2⌋ + 1` steps, there exists
`t < T` with both `multiRowL1Error S U V t ≤ ε` and `multiColL1Error S U V t ≤ ε`. -/
theorem multiSinkhorn_entropic_L1_convergence_of_binary {m n k : ℕ}
    [NeZero m] [NeZero n] [NeZero k]
    {W S : Matrix (Fin m) (Fin n) ℝ} {U : Fin k → Fin n → ℝ} {V : Fin k → Fin m → ℝ}
    {Z : Matrix (Fin m) (Fin n) ℝ} {τ wMin wMax c hMax ε : ℝ}
    (hτ : 0 < τ) (hW : ∀ i j, wMin ≤ W i j ∧ W i j ≤ wMax)
    (hS : S = W.map fun w ↦ Real.exp (w / τ))
    (hU : ∀ η j, 0 ≤ U η j) (hV : ∀ η i, 0 ≤ V η i)
    (hZ : IsFeasiblePlan U V Z)
    (hc : 0 < c) (hbin : ∀ η j, U η j = 0 ∨ U η j = c)
    (hhMax_pos : 0 < hMax) (hhMax : ∀ η, totalMass (V η) ≤ hMax)
    (hε : 0 < ε) :
    ∃ t < Nat.floor
        (2 * hMax ^ 2 * (n : ℝ) *
          (Real.log (1 + 2 * (m : ℝ)) + (wMax - wMin) / τ) / ε ^ 2) + 1,
      multiRowL1Error S U V t ≤ ε ∧ multiColL1Error S U V t ≤ ε := by
  have hS_pos : ∀ i j, 0 < S i j := fun i j ↦ by
    rw [hS, Matrix.map_apply]
    exact Real.exp_pos _
  have hlog_le := log_one_add_two_mul_maxColSupport_div_scoreRatio_le hτ hW hS
  obtain ⟨t, ht, hrow, hcol⟩ := multiSinkhorn_L1_convergence_of_binary
    (fun i j ↦ (hS_pos i j).le) (fun j ↦ ⟨⟨0, NeZero.pos m⟩, hS_pos _ j⟩)
    hU hV hZ (fun i j _ ↦ hS_pos i j) hc hbin hhMax_pos hhMax hε
  have hT_le :
      Nat.floor (2 * hMax ^ 2 * (n : ℝ) *
          Real.log (1 + 2 * (maxColSupport S : ℝ) / scoreRatio S) / ε ^ 2) + 1 ≤
        Nat.floor (2 * hMax ^ 2 * (n : ℝ) *
          (Real.log (1 + 2 * (m : ℝ)) + (wMax - wMin) / τ) / ε ^ 2) + 1 := by
    refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (sq_nonneg ε)
  exact ⟨t, lt_of_lt_of_le ht hT_le, hrow, hcol⟩

end BinaryWeightMultiSet

end Papers.arxiv_2407_13917
