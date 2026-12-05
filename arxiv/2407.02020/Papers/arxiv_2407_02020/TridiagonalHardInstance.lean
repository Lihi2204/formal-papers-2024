module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin,
   Nikita Kiselev, Daniil Dorin, Alexander Gasnikov, Dmitry Kovalev,
   "Decentralized Optimization with Coupled Constraints", arXiv:2407.02020,
   https://arxiv.org/abs/2407.02020. Original paper copyright (c) 2024-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2407_02020.DecentralizedModel
public import Papers.arxiv_2407_02020.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tridiagonal Hard Instance, Lemma 6, and Geometric Tail Lower Bounds

Hilbert-space shift-difference operators `E1Op`, `E2Op`, Gram blocks `M1Op`, `M2Op`, and the
discrete Neumann-Dirichlet tridiagonal Laplacian `tridiagOp` on `ℓ₂(ℕ, ℝ)`, together with the
Appendix C primal-dual hard instance, spectral parameter verification, Lemma 6 geometric
minimizer `geomSeqHilbert`, coupled-feasible primal solution `hardPrimalSol`, geometric tail
lower bound, and Appendix C.5 unconstrained gradient-complexity block objective.

## Main declarations

* `E1Op`, `E2Op`, `M1Op`, `M2Op`, `tridiagOp`, `isSymmetric_tridiagOp`,
  `inner_tridiagOp_nonneg`, `norm_E1Op_sq_le`, `norm_E2Op_sq_le`, `norm_M1Op_le`, `norm_M2Op_le`,
  `norm_tridiagOp_le`.
* `hardPrimalObj`, `hardPrimalGrad`, `isSmoothStronglyConvex_hardPrimalObj`, `hardDualConj`,
  `inner_sub_hardPrimalObj_le_hardDualConj`, `inner_sub_hardPrimalObj_eq_hardDualConj_iff`.
* `hatLA`, `hatMuA`, `hardConstraintOp`, `hardShift`,
  `norm_hardConstraintOp_sq_le`, `norm_hardConstraintOp_sq_eq_of_not_middle`,
  `avgGram_hardConstraintOp_apply`, `sum_hardDualConj_hardConstraintOp_adjoint`.
* `geomDecayRatio`, `geomDecayRatio_mem_Ioo`, `geomDecayRatio_quad_eq`,
  `one_sub_three_mul_sqrt_le_geomDecayRatio`, `one_sub_three_mul_sqrt_hard_le_geomDecayRatio`,
  `geomSeqHilbert`, `tridiagQuadObj`, `isMinOn_tridiagQuadObj_geomSeqHilbert`,
  `eq_geomSeqHilbert_of_tridiagQuadObj_le`.
* `hardPrimalSol`, `sum_hardConstraintOp_hardPrimalSol`, `isMinOn_hardPrimalSol`,
  `norm_sq_ge_geom_tail_of_support_bound`.
* `unconstrainedHardObj`, `isSmoothStronglyConvex_unconstrainedHardObj`,
  `isMinOn_unconstrainedHardObj_geomSeqHilbert`,
  `not_isSmoothStronglyConvex_paperUnconstrainedHardObj`.

## Source correspondence

* Appendix C.3: `E1Op`, `E2Op`, `M1Op`, `M2Op`, `tridiagOp`,
  `hardPrimalObj`, `hardDualConj`, `hatLA`, `hatMuA`, `hardConstraintOp`, `hardShift`,
  `norm_hardConstraintOp_sq_eq_of_not_middle`, `avgGram_hardConstraintOp_apply`,
  `sum_hardDualConj_hardConstraintOp_adjoint`.
* Appendix C.4 Lemma 6 & primal tail estimate: `geomDecayRatio`,
  `one_sub_three_mul_sqrt_hard_le_geomDecayRatio`, `geomSeqHilbert`, `tridiagQuadObj`,
  `isMinOn_tridiagQuadObj_geomSeqHilbert`, `hardPrimalSol`, `sum_hardConstraintOp_hardPrimalSol`,
  `isMinOn_hardPrimalSol`, `norm_sq_ge_geom_tail_of_support_bound`.
* Appendix C.5: `unconstrainedHardObj`,
  `isSmoothStronglyConvex_unconstrainedHardObj`, `isMinOn_unconstrainedHardObj_geomSeqHilbert`,
  `not_isSmoothStronglyConvex_paperUnconstrainedHardObj`.

## Formalization Notes

* In Appendix C.3, `(E_2 z)_0 = z_0 - z_1` (0-indexed), so a
  uniform primal shift `c_i = \sqrt{\hat{L}_A}/(2\mu_f)` produces an extra `+(1/2) z_1` term in
  `\sum_{i=1}^n g_i(z)`, and `\label{eq:lower_bound_functions_f}` uses
  `c = \sqrt{\hat{L}_A}/(2\mu_f)` whereas Appendix C.4 (`x_i^*(z^*)`) uses
  `\sqrt{\hat{L}_A}/\mu_f` on `\mathcal{V}_1` and `0` on `\mathcal{V}_2 \cup \mathcal{V}_3`;
  `hardShift` aligns both formulas with exact coupled primal feasibility
  (`sum_hardConstraintOp_hardPrimalSol`) and `\label{eq:lower_bound_sum_g_i}`.
* In Appendix C.5,
  `(L_f / 8) u^\top M u + (\mu_f / 2) \|u\|^2` has directional curvature
  `(3 / 4) L_f + \mu_f > L_f / 2` along `e_0 - e_1` (since `\|M\| = 4`), violating
  `L_f`-smoothness (`not_isSmoothStronglyConvex_paperUnconstrainedHardObj`); scaling `M` and the
  linear term by `(L_f - \mu_f)` yields exact `L_f`-smoothness and `\mu_f`-strong convexity
  (`isSmoothStronglyConvex_unconstrainedHardObj`).
-/

public section

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2407_02020

/-! ### 1. Hilbert-Space Shift-Difference and Tridiagonal Operators on `ℓ₂(ℕ, ℝ)` -/

private def e1Seq (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => z 0
  | n + 1 => if Even n then z (n + 1) - z (n + 2) else 0
private def e2Seq (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Even n then z n - z (n + 1) else 0
private lemma two_toReal_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
private lemma two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by rw [two_toReal_eq]; norm_num
private lemma norm_rpow_two_real (x : ℝ) : ‖x‖ ^ (2 : ℝ≥0∞).toReal = x ^ 2 := by
  rw [two_toReal_eq, Real.rpow_two, Real.norm_eq_abs, sq_abs]
private lemma e1Seq_sum_range_le (z : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), ‖e1Seq z j‖ ^ (2 : ℝ≥0∞).toReal ≤
      2 * ∑ j ∈ Finset.range (2 * m + 1), ‖z j‖ ^ (2 : ℝ≥0∞).toReal := by
  simp_rw [norm_rpow_two_real]
  induction m with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, e1Seq]
    nlinarith [sq_nonneg (z 0)]
  | succ m ih =>
    have hsum_e : ∑ j ∈ Finset.range (2 * (m + 1) + 1), e1Seq z j ^ 2 =
        ∑ j ∈ Finset.range (2 * m + 1), e1Seq z j ^ 2 +
          e1Seq z (2 * m + 1) ^ 2 + e1Seq z (2 * m + 2) ^ 2 := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, Finset.sum_range_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by ring, Finset.sum_range_succ]
    have hsum_z : ∑ j ∈ Finset.range (2 * (m + 1) + 1), z j ^ 2 =
        ∑ j ∈ Finset.range (2 * m + 1), z j ^ 2 + z (2 * m + 1) ^ 2 + z (2 * m + 2) ^ 2 := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, Finset.sum_range_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by ring, Finset.sum_range_succ]
    have hev : Even (2 * m) := ⟨m, by ring⟩
    have hodd : ¬ Even (2 * m + 1) := by intro ⟨k, hk⟩; omega
    have hterm1 : e1Seq z (2 * m + 1) = z (2 * m + 1) - z (2 * m + 2) := by simp [e1Seq, hev]
    have hterm2 : e1Seq z (2 * m + 2) = 0 := by
      change (if Even (2 * m + 1) then _ else 0) = 0; simp [hodd]
    have hsq : (z (2 * m + 1) - z (2 * m + 2)) ^ 2 ≤
        2 * (z (2 * m + 1) ^ 2 + z (2 * m + 2) ^ 2) := by
      nlinarith [sq_nonneg (z (2 * m + 1) + z (2 * m + 2))]
    rw [hsum_e, hsum_z, hterm1, hterm2]; linarith
private lemma e2Seq_sum_range_le (z : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), ‖e2Seq z j‖ ^ (2 : ℝ≥0∞).toReal ≤
      2 * ∑ j ∈ Finset.range (2 * m), ‖z j‖ ^ (2 : ℝ≥0∞).toReal := by
  simp_rw [norm_rpow_two_real]
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [h1]
    simp only [Finset.sum_range_succ]
    have hev : Even (2 * m) := ⟨m, by ring⟩
    have hodd : ¬ Even (2 * m + 1) := by intro ⟨k, hk⟩; omega
    have hterm0 : e2Seq z (2 * m) = z (2 * m) - z (2 * m + 1) := by
      simp [e2Seq, hev]
    have hterm1 : e2Seq z (2 * m + 1) = 0 := by
      simp [e2Seq, hodd]
    rw [hterm0, hterm1]
    have hsq : (z (2 * m) - z (2 * m + 1)) ^ 2 ≤
        2 * (z (2 * m) ^ 2 + z (2 * m + 1) ^ 2) := by
      nlinarith [sq_nonneg (z (2 * m) + z (2 * m + 1))]
    linarith
private lemma e1Seq_finset_sum_le (z : SeqHilbert) (s : Finset ℕ) :
    ∑ j ∈ s, ‖e1Seq (⇑z) j‖ ^ (2 : ℝ≥0∞).toReal ≤ (Real.sqrt 2 * ‖z‖) ^ (2 : ℝ≥0∞).toReal := by
  let m : ℕ := s.sup id
  have hsub : s ⊆ Finset.range (2 * m + 1) := fun j hj ↦
    Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hj; dsimp [id] at this; omega)
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (e1Seq_sum_range_le (⇑z) m)
  have h2 := mul_le_mul_of_nonneg_left
    (lp.sum_rpow_le_norm_rpow two_toReal_pos z (Finset.range (2 * m + 1))) zero_le_two
  refine (h1.trans h2).trans_eq ?_
  rw [two_toReal_eq, Real.rpow_two, Real.rpow_two, mul_pow, Real.sq_sqrt zero_le_two]
private lemma e2Seq_finset_sum_le (z : SeqHilbert) (s : Finset ℕ) :
    ∑ j ∈ s, ‖e2Seq (⇑z) j‖ ^ (2 : ℝ≥0∞).toReal ≤ (Real.sqrt 2 * ‖z‖) ^ (2 : ℝ≥0∞).toReal := by
  let m : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range (2 * m) := fun j hj ↦
    Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hj; dsimp [id] at this; omega)
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (e2Seq_sum_range_le (⇑z) m)
  have h2 := mul_le_mul_of_nonneg_left
    (lp.sum_rpow_le_norm_rpow two_toReal_pos z (Finset.range (2 * m))) zero_le_two
  refine (h1.trans h2).trans_eq ?_
  rw [two_toReal_eq, Real.rpow_two, Real.rpow_two, mul_pow, Real.sq_sqrt zero_le_two]
private noncomputable def e1LinearMap : SeqHilbert →ₗ[ℝ] SeqHilbert where
  toFun z := ⟨e1Seq (⇑z), memℓp_gen' (e1Seq_finset_sum_le z)⟩
  map_add' z₁ z₂ := lp.ext <| funext fun n ↦ by
    change e1Seq (⇑(z₁ + z₂)) n = e1Seq (⇑z₁) n + e1Seq (⇑z₂) n
    rw [lp.coeFn_add]
    cases n with
    | zero => rfl
    | succ n => dsimp [e1Seq]; split_ifs <;> ring
  map_smul' c z := lp.ext <| funext fun n ↦ by
    change e1Seq (⇑(c • z)) n = c * e1Seq (⇑z) n
    rw [lp.coeFn_smul]
    cases n with
    | zero => rfl
    | succ n => dsimp [e1Seq]; split_ifs <;> ring
private noncomputable def e2LinearMap : SeqHilbert →ₗ[ℝ] SeqHilbert where
  toFun z := ⟨e2Seq (⇑z), memℓp_gen' (e2Seq_finset_sum_le z)⟩
  map_add' z₁ z₂ := lp.ext <| funext fun n ↦ by
    change e2Seq (⇑(z₁ + z₂)) n = e2Seq (⇑z₁) n + e2Seq (⇑z₂) n
    rw [lp.coeFn_add]; dsimp [e2Seq]; split_ifs <;> ring
  map_smul' c z := lp.ext <| funext fun n ↦ by
    change e2Seq (⇑(c • z)) n = c * e2Seq (⇑z) n
    rw [lp.coeFn_smul]; dsimp [e2Seq]; split_ifs <;> ring
/-- First block-difference operator `E_1 : ℓ₂(ℕ, ℝ) →L[ℝ] ℓ₂(ℕ, ℝ)` mapping
`(z_0, z_1, z_2, …) ↦ (z_0, z_1 - z_2, 0, z_3 - z_4, 0, …)`. -/
noncomputable def E1Op : SeqHilbert →L[ℝ] SeqHilbert :=
  e1LinearMap.mkContinuous (Real.sqrt 2) fun z ↦
    lp.norm_le_of_forall_sum_le two_toReal_pos (by positivity) (e1Seq_finset_sum_le z)
theorem E1Op_def (z : SeqHilbert) (n : ℕ) :
    E1Op z n = match n with
      | 0 => z 0
      | m + 1 => if Even m then z (m + 1) - z (m + 2) else 0 := by
  simp only [E1Op]; cases n <;> rfl
@[simp, grind =]
theorem E1Op_apply_zero (z : SeqHilbert) : E1Op z 0 = z 0 := by simp only [E1Op]; rfl
@[simp, grind =]
theorem E1Op_apply_odd (z : SeqHilbert) (k : ℕ) :
    E1Op z (2 * k + 1) = z (2 * k + 1) - z (2 * k + 2) := by
  change e1Seq (⇑z) (2 * k + 1) = _
  have hev : Even (2 * k) := ⟨k, by ring⟩
  simp [e1Seq, hev]
@[simp, grind =]
theorem E1Op_apply_even_succ (z : SeqHilbert) (k : ℕ) : E1Op z (2 * k + 2) = 0 := by
  change e1Seq (⇑z) (2 * k + 2) = 0
  have hodd : ¬ Even (2 * k + 1) := by intro ⟨m, hm⟩; omega
  simp [e1Seq, hodd]
/-- Second block-difference operator `E_2 : ℓ₂(ℕ, ℝ) →L[ℝ] ℓ₂(ℕ, ℝ)` mapping
`(z_0, z_1, z_2, …) ↦ (z_0 - z_1, 0, z_2 - z_3, 0, …)`. -/
noncomputable def E2Op : SeqHilbert →L[ℝ] SeqHilbert :=
  e2LinearMap.mkContinuous (Real.sqrt 2) fun z ↦
    lp.norm_le_of_forall_sum_le two_toReal_pos (by positivity) (e2Seq_finset_sum_le z)
theorem E2Op_def (z : SeqHilbert) (n : ℕ) :
    E2Op z n = if Even n then z n - z (n + 1) else 0 := by
  simp only [E2Op]; rfl
@[simp, grind =]
theorem E2Op_apply_even (z : SeqHilbert) (k : ℕ) : E2Op z (2 * k) = z (2 * k) - z (2 * k + 1) := by
  change e2Seq (⇑z) (2 * k) = _
  have hev : Even (2 * k) := ⟨k, by ring⟩
  simp [e2Seq, hev]
@[simp, grind =]
theorem E2Op_apply_odd (z : SeqHilbert) (k : ℕ) : E2Op z (2 * k + 1) = 0 := by
  change e2Seq (⇑z) (2 * k + 1) = 0
  have hodd : ¬ Even (2 * k + 1) := by intro ⟨m, hm⟩; omega
  simp [e2Seq, hodd]

theorem norm_E1Op_sq_le : ‖E1Op‖ ^ 2 ≤ 2 := by
  have h := LinearMap.mkContinuous_norm_le e1LinearMap (Real.sqrt_nonneg 2)
    (fun z ↦ lp.norm_le_of_forall_sum_le two_toReal_pos (by positivity) (e1Seq_finset_sum_le z))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt zero_le_two)

theorem norm_E2Op_sq_le : ‖E2Op‖ ^ 2 ≤ 2 := by
  have h := LinearMap.mkContinuous_norm_le e2LinearMap (Real.sqrt_nonneg 2)
    (fun z ↦ lp.norm_le_of_forall_sum_le two_toReal_pos (by positivity) (e2Seq_finset_sum_le z))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt zero_le_two)

private lemma E1Op_single_zero : E1Op (lp.single 2 0 1) = lp.single 2 0 1 := by
  refine lp.ext <| funext fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, E1Op_apply_odd]; simp
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, E1Op_apply_even_succ]; simp

private lemma E1Op_single_odd (k : ℕ) :
    E1Op (lp.single 2 (2 * k + 1) 1) = lp.single 2 (2 * k + 1) 1 := by
  refine lp.ext <| funext fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m + 1 = 2 * m + 1 by omega, E1Op_apply_odd]
      by_cases hm : m = k
      · subst hm; simp [lp.single_apply]
      · simp [lp.single_apply, show 2 * m + 2 ≠ 2 * k + 1 by omega]
    · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, E1Op_apply_even_succ]
      simp [lp.single_apply, show 2 * m + 2 ≠ 2 * k + 1 by omega]

private lemma E1Op_single_even_succ (k : ℕ) :
    E1Op (lp.single 2 (2 * k + 2) 1) = -lp.single 2 (2 * k + 1) 1 := by
  refine lp.ext <| funext fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m + 1 = 2 * m + 1 by omega, E1Op_apply_odd]
      by_cases hm : m = k
      · subst hm; simp [lp.single_apply]
      · simp only [lp.coeFn_neg, Pi.neg_apply, lp.single_apply, Pi.single_apply,
          show 2 * m + 1 ≠ 2 * k + 2 by omega, show 2 * m + 2 ≠ 2 * k + 2 by omega,
          show 2 * m + 1 ≠ 2 * k + 1 by omega, ↓reduceIte, sub_self, neg_zero]
    · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, E1Op_apply_even_succ]
      simp [lp.single_apply, show 2 * m + 2 ≠ 2 * k + 1 by omega]

private lemma E2Op_single_even (k : ℕ) :
    E2Op (lp.single 2 (2 * k) 1) = lp.single 2 (2 * k) 1 := by
  refine lp.ext <| funext fun n ↦ ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, E2Op_apply_even]
    by_cases hm : m = k
    · subst hm; simp [lp.single_apply]
    · simp [lp.single_apply, show 2 * m ≠ 2 * k by omega, show 2 * m + 1 ≠ 2 * k by omega]
  · rw [E2Op_apply_odd]; simp [lp.single_apply, show 2 * m + 1 ≠ 2 * k by omega]

private lemma E2Op_single_odd (k : ℕ) :
    E2Op (lp.single 2 (2 * k + 1) 1) = -lp.single 2 (2 * k) 1 := by
  refine lp.ext <| funext fun n ↦ ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, E2Op_apply_even]
    by_cases hm : m = k
    · subst hm; simp [lp.single_apply]
    · simp [lp.single_apply, show 2 * m ≠ 2 * k + 1 by omega, show 2 * m ≠ 2 * k by omega]
  · rw [E2Op_apply_odd]; simp [lp.single_apply, show 2 * m + 1 ≠ 2 * k by omega]

@[simp, grind =]
theorem E1Op_adjoint_apply_zero (y : SeqHilbert) : (E1Op.adjoint y) 0 = y 0 := by
  have h := lp.inner_single_left (𝕜 := ℝ) 0 (1 : ℝ) (E1Op.adjoint y)
  rw [ContinuousLinearMap.adjoint_inner_right, E1Op_single_zero, lp.inner_single_left] at h
  simpa using h.symm

@[simp, grind =]
theorem E1Op_adjoint_apply_odd (y : SeqHilbert) (k : ℕ) :
    (E1Op.adjoint y) (2 * k + 1) = y (2 * k + 1) := by
  have h := lp.inner_single_left (𝕜 := ℝ) (2 * k + 1) (1 : ℝ) (E1Op.adjoint y)
  rw [ContinuousLinearMap.adjoint_inner_right, E1Op_single_odd, lp.inner_single_left] at h
  simpa using h.symm

@[simp, grind =]
theorem E1Op_adjoint_apply_even_succ (y : SeqHilbert) (k : ℕ) :
    (E1Op.adjoint y) (2 * k + 2) = -y (2 * k + 1) := by
  have h := lp.inner_single_left (𝕜 := ℝ) (2 * k + 2) (1 : ℝ) (E1Op.adjoint y)
  rw [ContinuousLinearMap.adjoint_inner_right, E1Op_single_even_succ, inner_neg_left,
    lp.inner_single_left] at h
  simpa using h.symm

@[simp, grind =]
theorem E2Op_adjoint_apply_even (y : SeqHilbert) (k : ℕ) :
    (E2Op.adjoint y) (2 * k) = y (2 * k) := by
  have h := lp.inner_single_left (𝕜 := ℝ) (2 * k) (1 : ℝ) (E2Op.adjoint y)
  rw [ContinuousLinearMap.adjoint_inner_right, E2Op_single_even, lp.inner_single_left] at h
  simpa using h.symm

@[simp, grind =]
theorem E2Op_adjoint_apply_odd (y : SeqHilbert) (k : ℕ) :
    (E2Op.adjoint y) (2 * k + 1) = -y (2 * k) := by
  have h := lp.inner_single_left (𝕜 := ℝ) (2 * k + 1) (1 : ℝ) (E2Op.adjoint y)
  rw [ContinuousLinearMap.adjoint_inner_right, E2Op_single_odd, inner_neg_left,
    lp.inner_single_left] at h
  simpa using h.symm

/-- Support preservation of `E1Op` on tail coordinates `s ≤ l`. -/
theorem E1Op_eq_zero_of_ge {z : SeqHilbert} {s : ℕ} (hz : ∀ l, s ≤ l → z l = 0)
    {l : ℕ} (hl : s ≤ l) : E1Op z l = 0 := by
  cases l with
  | zero => simp [hz 0 hl]
  | succ n =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, E1Op_apply_odd,
        hz (2 * k + 1) (by omega), hz (2 * k + 2) (by omega), sub_self]
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, E1Op_apply_even_succ]

/-- Support preservation of `E2Op` on tail coordinates `s ≤ l`. -/
theorem E2Op_eq_zero_of_ge {z : SeqHilbert} {s : ℕ} (hz : ∀ l, s ≤ l → z l = 0)
    {l : ℕ} (hl : s ≤ l) : E2Op z l = 0 := by
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, E2Op_apply_even,
      hz (2 * k) (by omega), hz (2 * k + 1) (by omega), sub_self]
  · rw [E2Op_apply_odd]

/-- One-step support shift of `E1Op.adjoint` on tail coordinates `s + 1 ≤ l`. -/
theorem E1Op_adjoint_eq_zero_of_ge {z : SeqHilbert} {s : ℕ} (hz : ∀ l, s ≤ l → z l = 0)
    {l : ℕ} (hl : s + 1 ≤ l) : (E1Op.adjoint z) l = 0 := by
  cases l with
  | zero => omega
  | succ n =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, E1Op_adjoint_apply_odd, hz (2 * k + 1) (by omega)]
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, E1Op_adjoint_apply_even_succ,
        hz (2 * k + 1) (by omega), neg_zero]

/-- One-step support shift of `E2Op.adjoint` on tail coordinates `s + 1 ≤ l`. -/
theorem E2Op_adjoint_eq_zero_of_ge {z : SeqHilbert} {s : ℕ} (hz : ∀ l, s ≤ l → z l = 0)
    {l : ℕ} (hl : s + 1 ≤ l) : (E2Op.adjoint z) l = 0 := by
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, E2Op_adjoint_apply_even, hz (2 * k) (by omega)]
  · rw [E2Op_adjoint_apply_odd, hz (2 * k) (by omega), neg_zero]

/-- Block-diagonal Gram operator `M_1 = E_1^\dagger E_1` on `ℓ₂(ℕ, ℝ)`. -/
noncomputable def M1Op : SeqHilbert →L[ℝ] SeqHilbert := E1Op.adjoint.comp E1Op

theorem M1Op_def : M1Op = E1Op.adjoint.comp E1Op := by simp only [M1Op]

@[simp, grind =]
theorem M1Op_apply_zero (z : SeqHilbert) : M1Op z 0 = z 0 := by
  rw [M1Op_def, ContinuousLinearMap.comp_apply, E1Op_adjoint_apply_zero, E1Op_apply_zero]

@[simp, grind =]
theorem M1Op_apply_odd (z : SeqHilbert) (k : ℕ) :
    M1Op z (2 * k + 1) = z (2 * k + 1) - z (2 * k + 2) := by
  rw [M1Op_def, ContinuousLinearMap.comp_apply, E1Op_adjoint_apply_odd, E1Op_apply_odd]

@[simp, grind =]
theorem M1Op_apply_even_succ (z : SeqHilbert) (k : ℕ) :
    M1Op z (2 * k + 2) = z (2 * k + 2) - z (2 * k + 1) := by
  rw [M1Op_def, ContinuousLinearMap.comp_apply, E1Op_adjoint_apply_even_succ, E1Op_apply_odd]; ring

/-- Block-diagonal Gram operator `M_2 = E_2^\dagger E_2` on `ℓ₂(ℕ, ℝ)`. -/
noncomputable def M2Op : SeqHilbert →L[ℝ] SeqHilbert := E2Op.adjoint.comp E2Op

theorem M2Op_def : M2Op = E2Op.adjoint.comp E2Op := by simp only [M2Op]

@[simp, grind =]
theorem M2Op_apply_even (z : SeqHilbert) (k : ℕ) : M2Op z (2 * k) = z (2 * k) - z (2 * k + 1) := by
  rw [M2Op_def, ContinuousLinearMap.comp_apply, E2Op_adjoint_apply_even, E2Op_apply_even]

@[simp, grind =]
theorem M2Op_apply_odd (z : SeqHilbert) (k : ℕ) :
    M2Op z (2 * k + 1) = z (2 * k + 1) - z (2 * k) := by
  rw [M2Op_def, ContinuousLinearMap.comp_apply, E2Op_adjoint_apply_odd, E2Op_apply_even]; ring

/-- Tridiagonal discrete Laplacian `M = M_1 + M_2` on `ℓ₂(ℕ, ℝ)`. -/
noncomputable def tridiagOp : SeqHilbert →L[ℝ] SeqHilbert := M1Op + M2Op

theorem tridiagOp_def : tridiagOp = M1Op + M2Op := by simp only [tridiagOp]

@[simp, grind =]
theorem tridiagOp_apply_zero (z : SeqHilbert) : tridiagOp z 0 = 2 * z 0 - z 1 := by
  have hM2 : M2Op z 0 = z 0 - z 1 := M2Op_apply_even z 0
  rw [tridiagOp_def, add_apply, lp.coeFn_add, Pi.add_apply, M1Op_apply_zero, hM2]; ring

@[simp, grind =]
theorem tridiagOp_apply_succ (z : SeqHilbert) (k : ℕ) :
    tridiagOp z (k + 1) = -z k + 2 * z (k + 1) - z (k + 2) := by
  rw [tridiagOp_def, add_apply, lp.coeFn_add, Pi.add_apply]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, M1Op_apply_odd, M2Op_apply_odd]; ring
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, M1Op_apply_even_succ,
      show 2 * m + 2 = 2 * (m + 1) by ring, M2Op_apply_even,
      show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring]; ring

theorem norm_M1Op_le : ‖M1Op‖ ≤ 2 := by
  rw [M1Op_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by rw [ContinuousLinearMap.adjoint.norm_map, ← sq]; exact norm_E1Op_sq_le)

theorem norm_M2Op_le : ‖M2Op‖ ≤ 2 := by
  rw [M2Op_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by rw [ContinuousLinearMap.adjoint.norm_map, ← sq]; exact norm_E2Op_sq_le)

theorem norm_tridiagOp_le : ‖tridiagOp‖ ≤ 4 := by
  rw [tridiagOp_def]; exact (norm_add_le _ _).trans (by linarith [norm_M1Op_le, norm_M2Op_le])

theorem isSymmetric_tridiagOp : tridiagOp.toLinearMap.IsSymmetric := fun x y ↦ by
  change ⟪tridiagOp x, y⟫_ℝ = ⟪x, tridiagOp y⟫_ℝ
  rw [tridiagOp_def, M1Op_def, M2Op_def, add_apply, add_apply, inner_add_left, inner_add_right]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]

theorem inner_tridiagOp_eq (z : SeqHilbert) : ⟪z, tridiagOp z⟫_ℝ = ‖E1Op z‖ ^ 2 + ‖E2Op z‖ ^ 2 := by
  rw [tridiagOp_def, M1Op_def, M2Op_def, add_apply, inner_add_right]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

theorem inner_tridiagOp_nonneg (z : SeqHilbert) : 0 ≤ ⟪z, tridiagOp z⟫_ℝ := by
  rw [inner_tridiagOp_eq]; positivity

/-! ### 2. Hard-Instance Objectives, Fenchel Conjugate, and Coupled Constraints -/

/-- Local primal objective `f_i(p, t) = (\mu_f / 2) \|p + c e_0\|^2 + (L_f / 2) \|t\|^2` on
`WithLp 2 (SeqHilbert × SeqHilbert)`. -/
noncomputable def hardPrimalObj (μ_f L_f c : ℝ) (u : WithLp 2 (SeqHilbert × SeqHilbert)) : ℝ :=
  (μ_f / 2) * ‖u.ofLp.1 + lp.single 2 0 c‖ ^ 2 + (L_f / 2) * ‖u.ofLp.2‖ ^ 2

theorem hardPrimalObj_def (μ_f L_f c : ℝ) (u : WithLp 2 (SeqHilbert × SeqHilbert)) :
    hardPrimalObj μ_f L_f c u =
      (μ_f / 2) * ‖u.ofLp.1 + lp.single 2 0 c‖ ^ 2 + (L_f / 2) * ‖u.ofLp.2‖ ^ 2 := by
  simp only [hardPrimalObj]

/-- Gradient of `hardPrimalObj μ_f L_f c` at `u : WithLp 2 (SeqHilbert × SeqHilbert)`. -/
noncomputable def hardPrimalGrad (μ_f L_f c : ℝ) (u : WithLp 2 (SeqHilbert × SeqHilbert)) :
    WithLp 2 (SeqHilbert × SeqHilbert) :=
  WithLp.toLp 2 (μ_f • (u.ofLp.1 + lp.single 2 0 c), L_f • u.ofLp.2)

theorem hardPrimalGrad_def (μ_f L_f c : ℝ) (u : WithLp 2 (SeqHilbert × SeqHilbert)) :
    hardPrimalGrad μ_f L_f c u =
      WithLp.toLp 2 (μ_f • (u.ofLp.1 + lp.single 2 0 c), L_f • u.ofLp.2) := by
  simp only [hardPrimalGrad]

private lemma hasGradientAt_hardPrimalObj (μ_f L_f c : ℝ) (u : WithLp 2 (SeqHilbert × SeqHilbert)) :
    HasGradientAt (hardPrimalObj μ_f L_f c) (hardPrimalGrad μ_f L_f c u) u := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let pL := WithLp.fstL 2 ℝ SeqHilbert SeqHilbert
  let tL := WithLp.sndL 2 ℝ SeqHilbert SeqHilbert
  have h1 := ((hasFDerivAt_half_norm_sq (u.ofLp.1 + lp.single 2 0 c)).comp u
    (pL.hasFDerivAt.add_const (lp.single 2 0 c))).const_mul μ_f
  have h2 := ((hasFDerivAt_half_norm_sq u.ofLp.2).comp u tL.hasFDerivAt).const_mul L_f
  convert h1.add h2 using 1
  · ext x; simp only [hardPrimalObj_def, Pi.add_apply, Function.comp_apply, pL, tL,
      WithLp.fstL_apply, WithLp.sndL_apply, WithLp.fst, WithLp.snd]; ring
  · ext h
    simp only [hardPrimalGrad_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, WithLp.prod_inner_apply, inner_smul_left, RCLike.conj_to_real,
      smul_eq_mul, pL, tL, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.fst, WithLp.snd]

private lemma contDiff_hardPrimalObj (μ_f L_f c : ℝ) :
    ContDiff ℝ 1 (hardPrimalObj μ_f L_f c) := by
  let pL := WithLp.fstL 2 ℝ SeqHilbert SeqHilbert
  let tL := WithLp.sndL 2 ℝ SeqHilbert SeqHilbert
  have h1 : ContDiff ℝ 1 fun x : WithLp 2 (SeqHilbert × SeqHilbert) ↦
      (μ_f / 2) * ‖x.ofLp.1 + lp.single 2 0 c‖ ^ 2 :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp (pL.contDiff.add contDiff_const))
  have h2 : ContDiff ℝ 1 fun x : WithLp 2 (SeqHilbert × SeqHilbert) ↦
      (L_f / 2) * ‖x.ofLp.2‖ ^ 2 :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp tL.contDiff)
  exact h1.add h2

theorem isSmoothStronglyConvex_hardPrimalObj {μ_f L_f : ℝ} (c : ℝ)
    (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f) :
    IsSmoothStronglyConvex μ_f L_f (hardPrimalObj μ_f L_f c) := by
  refine ⟨hμ, hμL, contDiff_hardPrimalObj μ_f L_f c, fun u₁ u₂ ↦ ?_⟩
  have hfd := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_hardPrimalObj μ_f L_f c u₁)
  have hbreg : bregmanDivergence (hardPrimalObj μ_f L_f c) u₂ u₁ =
      (μ_f / 2) * ‖u₂.ofLp.1 - u₁.ofLp.1‖ ^ 2 + (L_f / 2) * ‖u₂.ofLp.2 - u₁.ofLp.2‖ ^ 2 := by
    rw [hfd.bregmanDivergence_eq, hardPrimalObj_def, hardPrimalObj_def, hardPrimalGrad_def]
    simp only [innerSL_apply_apply, WithLp.prod_inner_apply, inner_smul_left,
      RCLike.conj_to_real, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    set e := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 c
    have hp : ‖u₂.ofLp.1 + e‖ ^ 2 =
        ‖u₁.ofLp.1 + e‖ ^ 2 + 2 * ⟪u₁.ofLp.1 + e, u₂.ofLp.1 - u₁.ofLp.1⟫_ℝ +
          ‖u₂.ofLp.1 - u₁.ofLp.1‖ ^ 2 := by
      have := norm_add_sq_real (u₁.ofLp.1 + e) (u₂.ofLp.1 - u₁.ofLp.1)
      rwa [show u₁.ofLp.1 + e + (u₂.ofLp.1 - u₁.ofLp.1) = u₂.ofLp.1 + e by abel] at this
    have ht : ‖u₂.ofLp.2‖ ^ 2 =
        ‖u₁.ofLp.2‖ ^ 2 + 2 * ⟪u₁.ofLp.2, u₂.ofLp.2 - u₁.ofLp.2⟫_ℝ +
          ‖u₂.ofLp.2 - u₁.ofLp.2‖ ^ 2 := by
      have := norm_add_sq_real u₁.ofLp.2 (u₂.ofLp.2 - u₁.ofLp.2)
      rwa [add_sub_cancel] at this
    rw [hp, ht]; ring
  rw [hbreg, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.fst, WithLp.snd, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by nlinarith [sq_nonneg ‖u₂.ofLp.2 - u₁.ofLp.2‖],
    by nlinarith [sq_nonneg ‖u₂.ofLp.1 - u₁.ofLp.1‖]⟩

/-- Fenchel conjugate
`f_i^*(v_1, v_2) = (1/(2\mu_f)) \|v_1\|^2 + (1/(2L_f)) \|v_2\|^2 - c (v_1)_0`
of `hardPrimalObj μ_f L_f c`. -/
noncomputable def hardDualConj (μ_f L_f c : ℝ) (v : WithLp 2 (SeqHilbert × SeqHilbert)) : ℝ :=
  (1 / (2 * μ_f)) * ‖v.ofLp.1‖ ^ 2 + (1 / (2 * L_f)) * ‖v.ofLp.2‖ ^ 2 - c * v.ofLp.1 0

theorem hardDualConj_def (μ_f L_f c : ℝ) (v : WithLp 2 (SeqHilbert × SeqHilbert)) :
    hardDualConj μ_f L_f c v =
      (1 / (2 * μ_f)) * ‖v.ofLp.1‖ ^ 2 + (1 / (2 * L_f)) * ‖v.ofLp.2‖ ^ 2 - c * v.ofLp.1 0 := by
  simp only [hardDualConj]

private lemma hardDualConj_sub_fenchel_eq {μ_f L_f : ℝ} (c : ℝ) (hμ : μ_f ≠ 0) (hL : L_f ≠ 0)
    (u v : WithLp 2 (SeqHilbert × SeqHilbert)) :
    hardDualConj μ_f L_f c v - (⟪v, u⟫_ℝ - hardPrimalObj μ_f L_f c u) =
      (μ_f / 2) * ‖u.ofLp.1 - ((1 / μ_f) • v.ofLp.1 - lp.single 2 0 c)‖ ^ 2 +
        (L_f / 2) * ‖u.ofLp.2 - (1 / L_f) • v.ofLp.2‖ ^ 2 := by
  rw [hardDualConj_def, hardPrimalObj_def, WithLp.prod_inner_apply]
  set e := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 c
  have hev : ⟪e, v.ofLp.1⟫_ℝ = c * v.ofLp.1 0 := by
    simpa [e, mul_comm] using lp.inner_single_left (𝕜 := ℝ) 0 c v.ofLp.1
  have hp : ‖u.ofLp.1 - ((1 / μ_f) • v.ofLp.1 - e)‖ ^ 2 =
      ‖u.ofLp.1 + e‖ ^ 2 - (2 / μ_f) * (⟪v.ofLp.1, u.ofLp.1⟫_ℝ + c * v.ofLp.1 0) +
        (1 / μ_f ^ 2) * ‖v.ofLp.1‖ ^ 2 := by
    rw [show u.ofLp.1 - ((1 / μ_f) • v.ofLp.1 - e) = (u.ofLp.1 + e) - (1 / μ_f) • v.ofLp.1 by abel,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      inner_add_left, real_inner_comm (u.ofLp.1) (v.ofLp.1), hev]
    ring
  have ht : ‖u.ofLp.2 - (1 / L_f) • v.ofLp.2‖ ^ 2 =
      ‖u.ofLp.2‖ ^ 2 - (2 / L_f) * ⟪v.ofLp.2, u.ofLp.2⟫_ℝ + (1 / L_f ^ 2) * ‖v.ofLp.2‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      real_inner_comm u.ofLp.2 v.ofLp.2]
    ring
  rw [hp, ht]; field_simp; ring

theorem inner_sub_hardPrimalObj_le_hardDualConj {μ_f L_f : ℝ} (c : ℝ) (hμ : 0 < μ_f) (hL : 0 < L_f)
    (u v : WithLp 2 (SeqHilbert × SeqHilbert)) :
    ⟪v, u⟫_ℝ - hardPrimalObj μ_f L_f c u ≤ hardDualConj μ_f L_f c v := by
  have h := hardDualConj_sub_fenchel_eq c hμ.ne' hL.ne' u v
  linarith [show 0 ≤ (μ_f / 2) * ‖u.ofLp.1 - ((1 / μ_f) • v.ofLp.1 - lp.single 2 0 c)‖ ^ 2 +
    (L_f / 2) * ‖u.ofLp.2 - (1 / L_f) • v.ofLp.2‖ ^ 2 by positivity]

theorem inner_sub_hardPrimalObj_eq_hardDualConj_iff {μ_f L_f : ℝ} (c : ℝ) (hμ : 0 < μ_f)
    (hL : 0 < L_f) (u v : WithLp 2 (SeqHilbert × SeqHilbert)) :
    ⟪v, u⟫_ℝ - hardPrimalObj μ_f L_f c u = hardDualConj μ_f L_f c v ↔
      u = WithLp.toLp 2 ((1 / μ_f) • v.ofLp.1 - lp.single 2 0 c, (1 / L_f) • v.ofLp.2) := by
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, hardDualConj_sub_fenchel_eq c hμ.ne' hL.ne' u v]
  constructor
  · intro h0
    have h1 : (μ_f / 2) * ‖u.ofLp.1 - ((1 / μ_f) • v.ofLp.1 - lp.single 2 0 c)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖u.ofLp.2 - (1 / L_f) • v.ofLp.2‖]
    have h2 : (L_f / 2) * ‖u.ofLp.2 - (1 / L_f) • v.ofLp.2‖ ^ 2 = 0 := by linarith
    have hp : u.ofLp.1 = (1 / μ_f) • v.ofLp.1 - lp.single 2 0 c := sub_eq_zero.mp <|
      norm_eq_zero.mp <| sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by positivity))
    have ht : u.ofLp.2 = (1 / L_f) • v.ofLp.2 := sub_eq_zero.mp <|
      norm_eq_zero.mp <| sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (by positivity))
    exact WithLp.ofLp_injective 2 (Prod.ext hp ht)
  · rintro rfl; simp

/-- Shifted constraint smoothness parameter `\hat{L}_A = (1/2) L_A - (3/4) \mu_A`. -/
noncomputable def hatLA (μ_A L_A : ℝ) : ℝ := (1 / 2 : ℝ) * L_A - (3 / 4 : ℝ) * μ_A

theorem hatLA_def (μ_A L_A : ℝ) : hatLA μ_A L_A = (1 / 2 : ℝ) * L_A - (3 / 4 : ℝ) * μ_A := by
  simp only [hatLA]

/-- Shifted constraint strong-convexity parameter `\hat{\mu}_A = (3/2) \mu_A`. -/
noncomputable def hatMuA (μ_A : ℝ) : ℝ := (3 / 2 : ℝ) * μ_A

theorem hatMuA_def (μ_A : ℝ) : hatMuA μ_A = (3 / 2 : ℝ) * μ_A := by simp only [hatMuA]

/-- Node-`i` coupled-constraint operator `A_i : WithLp 2 (SeqHilbert × SeqHilbert) →L[ℝ] SeqHilbert`
across the `3 m`-vertex partition `\mathcal{V}_1, \mathcal{V}_2, \mathcal{V}_3`. -/
noncomputable def hardConstraintOp (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m)) :
    WithLp 2 (SeqHilbert × SeqHilbert) →L[ℝ] SeqHilbert :=
  if i.val < m then
    Real.sqrt (hatLA μ_A L_A) • E1Op.adjoint.comp (WithLp.fstL 2 ℝ SeqHilbert SeqHilbert) +
      Real.sqrt (hatMuA μ_A) • WithLp.sndL 2 ℝ SeqHilbert SeqHilbert
  else if i.val < 2 * m then
    0
  else
    Real.sqrt (hatLA μ_A L_A) • E2Op.adjoint.comp (WithLp.fstL 2 ℝ SeqHilbert SeqHilbert) +
      Real.sqrt (hatMuA μ_A) • WithLp.sndL 2 ℝ SeqHilbert SeqHilbert

theorem hardConstraintOp_def (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m)) :
    hardConstraintOp m μ_A L_A i =
      if i.val < m then
        Real.sqrt (hatLA μ_A L_A) • E1Op.adjoint.comp (WithLp.fstL 2 ℝ SeqHilbert SeqHilbert) +
          Real.sqrt (hatMuA μ_A) • WithLp.sndL 2 ℝ SeqHilbert SeqHilbert
      else if i.val < 2 * m then
        0
      else
        Real.sqrt (hatLA μ_A L_A) • E2Op.adjoint.comp (WithLp.fstL 2 ℝ SeqHilbert SeqHilbert) +
          Real.sqrt (hatMuA μ_A) • WithLp.sndL 2 ℝ SeqHilbert SeqHilbert := by
  simp only [hardConstraintOp]

@[simp, grind =]
theorem hardConstraintOp_apply_left (m : ℕ) (μ_A L_A : ℝ) {i : Fin (3 * m)} (hi : i.val < m)
    (u : WithLp 2 (SeqHilbert × SeqHilbert)) :
    hardConstraintOp m μ_A L_A i u =
      Real.sqrt (hatLA μ_A L_A) • E1Op.adjoint u.ofLp.1 + Real.sqrt (hatMuA μ_A) • u.ofLp.2 := by
  simp [hardConstraintOp_def, hi]

@[simp, grind =]
theorem hardConstraintOp_apply_middle (m : ℕ) (μ_A L_A : ℝ) {i : Fin (3 * m)}
    (hi₁ : m ≤ i.val) (hi₂ : i.val < 2 * m) (u : WithLp 2 (SeqHilbert × SeqHilbert)) :
    hardConstraintOp m μ_A L_A i u = 0 := by
  simp [hardConstraintOp_def, show ¬ i.val < m by omega, hi₂]

@[simp, grind =]
theorem hardConstraintOp_apply_right (m : ℕ) (μ_A L_A : ℝ) {i : Fin (3 * m)}
    (hi : 2 * m ≤ i.val) (u : WithLp 2 (SeqHilbert × SeqHilbert)) :
    hardConstraintOp m μ_A L_A i u =
      Real.sqrt (hatLA μ_A L_A) • E2Op.adjoint u.ofLp.1 + Real.sqrt (hatMuA μ_A) • u.ofLp.2 := by
  simp [hardConstraintOp_def, show ¬ i.val < m by omega, show ¬ i.val < 2 * m by omega]

private lemma fstL_adjoint_apply (z : SeqHilbert) :
    (WithLp.fstL 2 ℝ SeqHilbert SeqHilbert).adjoint z = WithLp.toLp 2 (z, 0) :=
  ext_inner_right ℝ fun u ↦ by rw [ContinuousLinearMap.adjoint_inner_left]; simp

private lemma sndL_adjoint_apply (z : SeqHilbert) :
    (WithLp.sndL 2 ℝ SeqHilbert SeqHilbert).adjoint z = WithLp.toLp 2 (0, z) :=
  ext_inner_right ℝ fun u ↦ by rw [ContinuousLinearMap.adjoint_inner_left]; simp

@[simp, grind =]
theorem hardConstraintOp_adjoint_apply_left (m : ℕ) (μ_A L_A : ℝ) {i : Fin (3 * m)}
    (hi : i.val < m) (z : SeqHilbert) :
    (hardConstraintOp m μ_A L_A i).adjoint z =
      WithLp.toLp 2 (Real.sqrt (hatLA μ_A L_A) • E1Op z, Real.sqrt (hatMuA μ_A) • z) := by
  simp only [hardConstraintOp_def, hi, ↓reduceIte, map_add, map_smul,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, fstL_adjoint_apply, sndL_adjoint_apply]
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

@[simp, grind =]
theorem hardConstraintOp_adjoint_apply_middle (m : ℕ) (μ_A L_A : ℝ) {i : Fin (3 * m)}
    (hi₁ : m ≤ i.val) (hi₂ : i.val < 2 * m) (z : SeqHilbert) :
    (hardConstraintOp m μ_A L_A i).adjoint z = 0 := by
  simp only [hardConstraintOp_def, show ¬ i.val < m by omega, hi₂, ↓reduceIte, map_zero,
    zero_apply]

@[simp, grind =]
theorem hardConstraintOp_adjoint_apply_right (m : ℕ) (μ_A L_A : ℝ) {i : Fin (3 * m)}
    (hi : 2 * m ≤ i.val) (z : SeqHilbert) :
    (hardConstraintOp m μ_A L_A i).adjoint z =
      WithLp.toLp 2 (Real.sqrt (hatLA μ_A L_A) • E2Op z, Real.sqrt (hatMuA μ_A) • z) := by
  simp only [hardConstraintOp_def, show ¬ i.val < m by omega, show ¬ i.val < 2 * m by omega,
    ↓reduceIte, map_add, map_smul, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    fstL_adjoint_apply, sndL_adjoint_apply]
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

private lemma weighted_cauchy_schwarz_half {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a * x + Real.sqrt b * y) ^ 2 ≤ (2 * a + b) * (x ^ 2 / 2 + y ^ 2) := by
  have hsq : 0 ≤ (Real.sqrt (b / 2) * x - Real.sqrt (2 * a) * y) ^ 2 := sq_nonneg _
  have hs1 : Real.sqrt (b / 2) ^ 2 = b / 2 := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hs12 : Real.sqrt (b / 2) * Real.sqrt (2 * a) = Real.sqrt a * Real.sqrt b := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul ha]; congr 1; ring
  have hexp : (Real.sqrt (b / 2) * x - Real.sqrt (2 * a) * y) ^ 2 +
      (Real.sqrt a * x + Real.sqrt b * y) ^ 2 = (2 * a + b) * (x ^ 2 / 2 + y ^ 2) := by
    calc _ = Real.sqrt (b / 2) ^ 2 * x ^ 2 -
          2 * (Real.sqrt (b / 2) * Real.sqrt (2 * a)) * (x * y) +
          Real.sqrt (2 * a) ^ 2 * y ^ 2 +
          (Real.sqrt a ^ 2 * x ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) * (x * y) +
            Real.sqrt b ^ 2 * y ^ 2) := by ring
      _ = (2 * a + b) * (x ^ 2 / 2 + y ^ 2) := by
          rw [hs1, hs2, hs12, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
  linarith

theorem norm_hardConstraintOp_sq_le (m : ℕ) {μ_A L_A : ℝ} (hμA : 0 < μ_A)
    (hLA : (3 / 2 : ℝ) * μ_A < L_A) (i : Fin (3 * m)) :
    ‖hardConstraintOp m μ_A L_A i‖ ^ 2 ≤ L_A := by
  have hhatL : 0 ≤ hatLA μ_A L_A := by rw [hatLA_def]; linarith
  have hhatμ : 0 ≤ hatMuA μ_A := by rw [hatMuA_def]; linarith
  have hLpos : 0 < L_A := by linarith
  have hL_id : 2 * hatLA μ_A L_A + hatMuA μ_A = L_A := by rw [hatLA_def, hatMuA_def]; ring
  refine (pow_le_pow_left₀ (norm_nonneg _) ((hardConstraintOp m μ_A L_A i).opNorm_le_bound
    (Real.sqrt_nonneg L_A) fun u ↦ ?_) 2).trans_eq (Real.sq_sqrt hLpos.le)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hLpos.le, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.fst, WithLp.snd]
  by_cases hi₁ : i.val < m
  · rw [hardConstraintOp_apply_left m μ_A L_A hi₁]
    have htri := norm_add_le (Real.sqrt (hatLA μ_A L_A) • E1Op.adjoint u.ofLp.1)
      (Real.sqrt (hatMuA μ_A) • u.ofLp.2)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at htri
    have hadj : ‖E1Op.adjoint u.ofLp.1‖ ^ 2 ≤ 2 * ‖u.ofLp.1‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (E1Op.adjoint.le_opNorm u.ofLp.1) 2
      rw [ContinuousLinearMap.adjoint.norm_map, mul_pow] at this
      exact this.trans (mul_le_mul_of_nonneg_right norm_E1Op_sq_le (sq_nonneg _))
    have hcs := weighted_cauchy_schwarz_half (x := ‖E1Op.adjoint u.ofLp.1‖) (y := ‖u.ofLp.2‖)
      hhatL hhatμ
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hcs.trans (by nlinarith))
  · by_cases hi₂ : i.val < 2 * m
    · rw [hardConstraintOp_apply_middle m μ_A L_A (by omega) hi₂]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        WithLp.ofLp_fst, WithLp.ofLp_snd]
      positivity
    · rw [hardConstraintOp_apply_right m μ_A L_A (by omega)]
      have htri := norm_add_le (Real.sqrt (hatLA μ_A L_A) • E2Op.adjoint u.ofLp.1)
        (Real.sqrt (hatMuA μ_A) • u.ofLp.2)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)] at htri
      have hadj : ‖E2Op.adjoint u.ofLp.1‖ ^ 2 ≤ 2 * ‖u.ofLp.1‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (E2Op.adjoint.le_opNorm u.ofLp.1) 2
        rw [ContinuousLinearMap.adjoint.norm_map, mul_pow] at this
        exact this.trans (mul_le_mul_of_nonneg_right norm_E2Op_sq_le (sq_nonneg _))
      have hcs := weighted_cauchy_schwarz_half (x := ‖E2Op.adjoint u.ofLp.1‖) (y := ‖u.ofLp.2‖)
        hhatL hhatμ
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hcs.trans (by nlinarith))

private lemma norm_sq_single_sub_single_succ (k : ℕ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 - lp.single 2 (k + 1) 1‖ ^ 2 = 2 := by
  rw [norm_sub_sq_real, lp.norm_single (by norm_num), lp.norm_single (by norm_num),
    lp.inner_single_left, lp.single_apply_ne _ _ _ (by omega)]
  norm_num

private lemma norm_hardConstraintOp_sq_ge_of_witness (m : ℕ) {μ_A L_A : ℝ}
    (hhatL : 0 < hatLA μ_A L_A) (hhatμ : 0 < hatMuA μ_A)
    (hL_id : 2 * hatLA μ_A L_A + hatMuA μ_A = L_A) {i : Fin (3 * m)}
    (T : SeqHilbert →L[ℝ] SeqHilbert)
    (hop : ∀ u : WithLp 2 (SeqHilbert × SeqHilbert),
      hardConstraintOp m μ_A L_A i u =
        Real.sqrt (hatLA μ_A L_A) • T u.ofLp.1 + Real.sqrt (hatMuA μ_A) • u.ofLp.2)
    (w v : SeqHilbert) (hw : ‖w‖ = 1) (hv : ‖v‖ ^ 2 = 2) (hTw : T w = v) :
    L_A ≤ ‖hardConstraintOp m μ_A L_A i‖ ^ 2 := by
  have hLpos : 0 < L_A := by linarith
  let u : WithLp 2 (SeqHilbert × SeqHilbert) :=
    WithLp.toLp 2 (Real.sqrt (2 * hatLA μ_A L_A) • w, Real.sqrt (hatMuA μ_A / 2) • v)
  have hu_norm : ‖u‖ ^ 2 = L_A := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [u, WithLp.fst, WithLp.snd, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * hatLA μ_A L_A),
      Real.sq_sqrt (by positivity : 0 ≤ hatMuA μ_A / 2), hw, one_pow, hv]
    linarith
  have hAu : hardConstraintOp m μ_A L_A i u = (L_A / Real.sqrt 2) • v := by
    rw [hop]; simp only [u, map_smul, hTw, smul_smul, ← add_smul]; congr 1
    have hs1 : Real.sqrt (hatLA μ_A L_A) * Real.sqrt (2 * hatLA μ_A L_A) =
        Real.sqrt 2 * hatLA μ_A L_A := by
      rw [Real.sqrt_mul (by positivity), ← mul_assoc, mul_comm (Real.sqrt (hatLA μ_A L_A)),
        mul_assoc, Real.mul_self_sqrt hhatL.le]
    have hs2 : Real.sqrt (hatMuA μ_A) * Real.sqrt (hatMuA μ_A / 2) =
        hatMuA μ_A / Real.sqrt 2 := by
      rw [Real.sqrt_div hhatμ.le, ← mul_div_assoc, Real.mul_self_sqrt hhatμ.le]
    rw [hs1, hs2]; nth_rw 2 [← hL_id]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp; rw [hsq2]; ring
  have hle := pow_le_pow_left₀ (norm_nonneg _) ((hardConstraintOp m μ_A L_A i).le_opNorm u) 2
  rw [hAu, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
    Real.sq_sqrt zero_le_two, hv, mul_pow, hu_norm] at hle
  nlinarith

theorem norm_hardConstraintOp_sq_eq_of_not_middle (m : ℕ) {μ_A L_A : ℝ} (hμA : 0 < μ_A)
    (hLA : (3 / 2 : ℝ) * μ_A < L_A) {i : Fin (3 * m)} (hi : i.val < m ∨ 2 * m ≤ i.val) :
    ‖hardConstraintOp m μ_A L_A i‖ ^ 2 = L_A := by
  refine le_antisymm (norm_hardConstraintOp_sq_le m hμA hLA i) ?_
  have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
  have hhatμ : 0 < hatMuA μ_A := by rw [hatMuA_def]; linarith
  have hL_id : 2 * hatLA μ_A L_A + hatMuA μ_A = L_A := by rw [hatLA_def, hatMuA_def]; ring
  rcases hi with hi₁ | hi₂
  · have hw1 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 1‖ = 1 := by
      rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_one]
    refine norm_hardConstraintOp_sq_ge_of_witness m hhatL hhatμ hL_id E1Op.adjoint
      (hardConstraintOp_apply_left m μ_A L_A hi₁) (lp.single 2 1 1)
      (lp.single 2 1 1 - lp.single 2 2 1) hw1 (norm_sq_single_sub_single_succ 1) ?_
    refine lp.ext <| funext fun n ↦ ?_
    rcases n with _ | _ | _ | n
    · simp only [E1Op_adjoint_apply_zero, lp.coeFn_sub, Pi.sub_apply, lp.single_apply,
        Pi.single_apply]; norm_num
    · have h1 := E1Op_adjoint_apply_odd (lp.single 2 1 1) 0
      simp only [Nat.mul_zero, zero_add, lp.coeFn_sub, Pi.sub_apply, lp.single_apply,
        Pi.single_apply, ↓reduceIte] at h1 ⊢
      rw [h1]; norm_num
    · have h2 := E1Op_adjoint_apply_even_succ (lp.single 2 1 1) 0
      simp only [Nat.mul_zero, zero_add, lp.coeFn_sub, Pi.sub_apply, lp.single_apply,
        Pi.single_apply, ↓reduceIte] at h2 ⊢
      rw [h2]; norm_num
    · rw [E1Op_adjoint_eq_zero_of_ge (s := 2) (fun l hl ↦ by
        simp only [lp.single_apply, Pi.single_apply, ite_eq_right_iff]; intro h; omega) (by omega)]
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_apply,
        show n + 3 ≠ 1 by omega, show n + 3 ≠ 2 by omega, ↓reduceIte, sub_self]
  · have hw0 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1‖ = 1 := by
      rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_one]
    refine norm_hardConstraintOp_sq_ge_of_witness m hhatL hhatμ hL_id E2Op.adjoint
      (hardConstraintOp_apply_right m μ_A L_A hi₂) (lp.single 2 0 1)
      (lp.single 2 0 1 - lp.single 2 1 1) hw0 (norm_sq_single_sub_single_succ 0) ?_
    refine lp.ext <| funext fun n ↦ ?_
    rcases n with _ | _ | n
    · have h0 := E2Op_adjoint_apply_even (lp.single 2 0 1) 0
      simp only [Nat.mul_zero, lp.coeFn_sub, Pi.sub_apply, lp.single_apply,
        Pi.single_apply, ↓reduceIte] at h0 ⊢
      rw [h0]; norm_num
    · have h1 := E2Op_adjoint_apply_odd (lp.single 2 0 1) 0
      simp only [Nat.mul_zero, zero_add, lp.coeFn_sub, Pi.sub_apply, lp.single_apply,
        Pi.single_apply, ↓reduceIte] at h1 ⊢
      rw [h1]; norm_num
    · rw [E2Op_adjoint_eq_zero_of_ge (s := 1) (fun l hl ↦ by
        simp only [lp.single_apply, Pi.single_apply, ite_eq_right_iff]; intro h; omega) (by omega)]
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, Pi.single_apply,
        show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, ↓reduceIte, sub_self]

private lemma sum_three_block {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (3 * m) → α)
    (v₁ v₂ v₃ : α) (h₁ : ∀ i : Fin (3 * m), i.val < m → f i = v₁)
    (h₂ : ∀ i : Fin (3 * m), m ≤ i.val → i.val < 2 * m → f i = v₂)
    (h₃ : ∀ i : Fin (3 * m), 2 * m ≤ i.val → f i = v₃) :
    ∑ i : Fin (3 * m), f i = (m • v₁ + m • v₂) + m • v₃ := by
  let e : (Fin m ⊕ Fin m) ⊕ Fin m ≃ Fin (3 * m) :=
    ((finSumFinEquiv.sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv).trans
      (finCongr (by ring))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have s₁ : ∑ a : Fin m, f (e (.inl (.inl a))) = m • v₁ := by
    rw [Finset.sum_congr rfl fun a _ ↦ h₁ _ (by simp [e]), Finset.sum_const, Finset.card_fin]
  have s₂ : ∑ a : Fin m, f (e (.inl (.inr a))) = m • v₂ := by
    rw [Finset.sum_congr rfl fun a _ ↦ h₂ _ (by simp [e]) (by simp [e]; omega),
      Finset.sum_const, Finset.card_fin]
  have s₃ : ∑ a : Fin m, f (e (.inr a)) = m • v₃ := by
    rw [Finset.sum_congr rfl fun a _ ↦ h₃ _ (by simp [e]; omega), Finset.sum_const, Finset.card_fin]
  rw [s₁, s₂, s₃]

theorem avgGram_hardConstraintOp_apply {m : ℕ} (hm : 0 < m) {μ_A L_A : ℝ} (hμA : 0 ≤ μ_A)
    (hLA : (3 / 2 : ℝ) * μ_A ≤ L_A) (z : SeqHilbert) :
    (1 / (3 * (m : ℝ))) •
        ∑ i : Fin (3 * m),
          (hardConstraintOp m μ_A L_A i) ((hardConstraintOp m μ_A L_A i).adjoint z) =
      (hatLA μ_A L_A / 3) • tridiagOp z + μ_A • z := by
  have hhatL : 0 ≤ hatLA μ_A L_A := by rw [hatLA_def]; linarith
  have hhatμ : 0 ≤ hatMuA μ_A := by rw [hatMuA_def]; linarith
  have hsum := sum_three_block m
    (fun i : Fin (3 * m) ↦
      (hardConstraintOp m μ_A L_A i) ((hardConstraintOp m μ_A L_A i).adjoint z))
    (hatLA μ_A L_A • M1Op z + hatMuA μ_A • z) 0 (hatLA μ_A L_A • M2Op z + hatMuA μ_A • z)
    (fun i hi ↦ by
      rw [hardConstraintOp_adjoint_apply_left m μ_A L_A hi,
        hardConstraintOp_apply_left m μ_A L_A hi]
      simp [map_smul, smul_smul, Real.mul_self_sqrt hhatL, Real.mul_self_sqrt hhatμ, M1Op_def])
    (fun i hi₁ hi₂ ↦ by rw [hardConstraintOp_apply_middle m μ_A L_A hi₁ hi₂])
    (fun i hi ↦ by
      rw [hardConstraintOp_adjoint_apply_right m μ_A L_A hi,
        hardConstraintOp_apply_right m μ_A L_A hi]
      simp [map_smul, smul_smul, Real.mul_self_sqrt hhatL, Real.mul_self_sqrt hhatμ, M2Op_def])
  rw [hsum, nsmul_zero, add_zero]
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  ext n
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tridiagOp_def,
    add_apply, hatMuA_def]
  field_simp; ring

/-- Node-specific primal shift `c_i = \sqrt{\hat{L}_A} / \mu_f` on `\mathcal{V}_1` and `0` on
`\mathcal{V}_2 \cup \mathcal{V}_3` ensuring exact coupled primal feasibility. -/
noncomputable def hardShift (μ_f μ_A L_A : ℝ) (m : ℕ) (i : Fin (3 * m)) : ℝ :=
  if i.val < m then Real.sqrt (hatLA μ_A L_A) / μ_f else 0

theorem hardShift_def (μ_f μ_A L_A : ℝ) (m : ℕ) (i : Fin (3 * m)) :
    hardShift μ_f μ_A L_A m i = if i.val < m then Real.sqrt (hatLA μ_A L_A) / μ_f else 0 := by
  simp only [hardShift]

theorem sum_hardDualConj_hardConstraintOp_adjoint (m : ℕ) {μ_f L_f μ_A L_A : ℝ}
    (hμf : μ_f ≠ 0) (hLf : L_f ≠ 0) (hμA : 0 ≤ μ_A) (hLA : (3 / 2 : ℝ) * μ_A < L_A)
    (z : SeqHilbert) :
    ∑ i : Fin (3 * m),
      hardDualConj μ_f L_f (hardShift μ_f μ_A L_A m i) ((hardConstraintOp m μ_A L_A i).adjoint z) =
      (m : ℝ) * (hatLA μ_A L_A / μ_f) *
        ((1 / 2 : ℝ) * ⟪z, tridiagOp z⟫_ℝ - z 0 +
          (hatMuA μ_A * μ_f / (hatLA μ_A L_A * L_f)) * ‖z‖ ^ 2) := by
  have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
  have hhatμ : 0 ≤ hatMuA μ_A := by rw [hatMuA_def]; linarith
  have hsum := sum_three_block m
    (fun i : Fin (3 * m) ↦ hardDualConj μ_f L_f (hardShift μ_f μ_A L_A m i)
      ((hardConstraintOp m μ_A L_A i).adjoint z))
    ((hatLA μ_A L_A / (2 * μ_f)) * ‖E1Op z‖ ^ 2 + (hatMuA μ_A / (2 * L_f)) * ‖z‖ ^ 2 -
      (hatLA μ_A L_A / μ_f) * z 0)
    0
    ((hatLA μ_A L_A / (2 * μ_f)) * ‖E2Op z‖ ^ 2 + (hatMuA μ_A / (2 * L_f)) * ‖z‖ ^ 2)
    (fun i hi ↦ by
      rw [hardConstraintOp_adjoint_apply_left m μ_A L_A hi, hardDualConj_def, hardShift_def]
      simp only [hi, ↓reduceIte, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hhatL.le, Real.sq_sqrt hhatμ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        E1Op_apply_zero]
      field_simp; rw [Real.sq_sqrt hhatL.le]; ring)
    (fun i hi₁ hi₂ ↦ by
      rw [hardConstraintOp_adjoint_apply_middle m μ_A L_A hi₁ hi₂, hardDualConj_def]; simp)
    (fun i hi ↦ by
      rw [hardConstraintOp_adjoint_apply_right m μ_A L_A hi, hardDualConj_def, hardShift_def]
      simp only [show ¬ i.val < m by omega, ↓reduceIte, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hhatL.le,
        Real.sq_sqrt hhatμ, zero_mul, sub_zero]; ring)
  rw [hsum, inner_tridiagOp_eq]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]; field_simp; ring

/-! ### 3. Geometric Minimizer and Primal Geometric Tail Lower Bound -/

/-- Geometric decay ratio `\rho(\eta) = (\sqrt{2/\eta + 1} - 1) / (\sqrt{2/\eta + 1} + 1)`
solving `\rho^2 - (2 + 2\eta)\rho + 1 = 0`. -/
noncomputable def geomDecayRatio (η : ℝ) : ℝ :=
  (Real.sqrt (2 / η + 1) - 1) / (Real.sqrt (2 / η + 1) + 1)

theorem geomDecayRatio_def (η : ℝ) :
    geomDecayRatio η = (Real.sqrt (2 / η + 1) - 1) / (Real.sqrt (2 / η + 1) + 1) := by
  simp only [geomDecayRatio]

theorem geomDecayRatio_mem_Ioo {η : ℝ} (hη : 0 < η) : geomDecayRatio η ∈ Set.Ioo 0 1 := by
  have ht : 1 < Real.sqrt (2 / η + 1) :=
    Real.lt_sqrt_of_sq_lt (by rw [one_pow]; linarith [div_pos zero_lt_two hη])
  rw [geomDecayRatio_def, Set.mem_Ioo]
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem geomDecayRatio_quad_eq {η : ℝ} (hη : 0 < η) :
    geomDecayRatio η ^ 2 - (2 + 2 * η) * geomDecayRatio η + 1 = 0 := by
  rw [geomDecayRatio_def]
  set t := Real.sqrt (2 / η + 1)
  have ht2 : t ^ 2 = 2 / η + 1 := Real.sq_sqrt (by positivity)
  have htpos : 0 < t + 1 := by linarith [Real.sqrt_nonneg (2 / η + 1)]
  have hnum : (t - 1) * (t - 1 - (t + 1) * 2 * (1 + η)) + (t + 1) ^ 2 =
      -2 * η * (t ^ 2 - (2 / η + 1)) := by field_simp [hη.ne']; ring
  field_simp [htpos.ne']
  rw [hnum, ht2, sub_self, mul_zero, mul_zero]

private lemma one_sub_geomDecayRatio_le {η : ℝ} (hη : 0 < η) :
    1 - geomDecayRatio η ≤ 2 * Real.sqrt (η / 2) := by
  rw [geomDecayRatio_def]
  set t := Real.sqrt (2 / η + 1)
  have htpos : 0 < t + 1 := by linarith [Real.sqrt_nonneg (2 / η + 1)]
  have heq : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp [htpos.ne']; ring
  rw [heq]
  have hs_pos : 0 < Real.sqrt (2 / η) := Real.sqrt_pos.mpr (by positivity)
  have hs_le : Real.sqrt (2 / η) ≤ t + 1 := by
    have h1 : Real.sqrt (2 / η) ≤ t := Real.sqrt_le_sqrt (by linarith); linarith
  have hprod : Real.sqrt (2 / η) * Real.sqrt (η / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (2 / η) * (η / 2) = 1 by field_simp [hη.ne'],
      Real.sqrt_one]
  calc 2 / (t + 1) ≤ 2 / Real.sqrt (2 / η) := div_le_div_of_nonneg_left zero_le_two hs_pos hs_le
    _ = 2 * Real.sqrt (η / 2) := by field_simp [hs_pos.ne']; linarith

theorem one_sub_three_mul_sqrt_le_geomDecayRatio {η : ℝ} (hη : 0 < η) :
    1 - 3 * Real.sqrt (η / 2) ≤ geomDecayRatio η := by
  linarith [one_sub_geomDecayRatio_le hη, Real.sqrt_nonneg (η / 2)]

theorem one_sub_three_mul_sqrt_hard_le_geomDecayRatio {μ_f L_f μ_A L_A : ℝ}
    (hμf : 0 < μ_f) (hLf : 0 < L_f) (hμA : 0 < μ_A) (hLA : 3 * μ_A ≤ L_A) :
    1 - 3 * Real.sqrt (2 * μ_A * μ_f / (L_A * L_f)) ≤
      geomDecayRatio (hatMuA μ_A * μ_f / (hatLA μ_A L_A * L_f)) := by
  have hhatL : (1 / 4 : ℝ) * L_A ≤ hatLA μ_A L_A := by rw [hatLA_def]; linarith
  have hhatL_pos : 0 < hatLA μ_A L_A := by linarith
  have hL_pos : 0 < L_A := by linarith
  set η := hatMuA μ_A * μ_f / (hatLA μ_A L_A * L_f)
  have hη : 0 < η := by dsimp [η]; rw [hatMuA_def]; positivity
  have hη_le : η / 2 ≤ 3 * (μ_A * μ_f / (L_A * L_f)) := by
    dsimp [η]; rw [hatMuA_def]
    calc ((3 / 2) * μ_A * μ_f / (hatLA μ_A L_A * L_f)) / 2
        ≤ ((3 / 2) * μ_A * μ_f / ((1 / 4) * L_A * L_f)) / 2 := by gcongr
      _ = 3 * (μ_A * μ_f / (L_A * L_f)) := by field_simp [hL_pos.ne', hLf.ne']; ring
  have hsqrt : 2 * Real.sqrt (η / 2) ≤ 3 * Real.sqrt (2 * μ_A * μ_f / (L_A * L_f)) := by
    calc 2 * Real.sqrt (η / 2)
        ≤ 2 * Real.sqrt (3 * (μ_A * μ_f / (L_A * L_f))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hη_le) zero_le_two
      _ = Real.sqrt 6 * Real.sqrt (2 * μ_A * μ_f / (L_A * L_f)) := by
          have h2 : (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          conv_lhs => rw [h2]
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
      _ ≤ 3 * Real.sqrt (2 * μ_A * μ_f / (L_A * L_f)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact (Real.sqrt_le_sqrt (by norm_num : (6 : ℝ) ≤ 9)).trans_eq
            (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  linarith [one_sub_geomDecayRatio_le hη]

/-- Geometric sequence `z^* \in \ell₂(ℕ, ℝ)` with `(z^*)_k = \rho^{k+1}` (`|\rho| < 1`). -/
noncomputable def geomSeqHilbert (ρ : ℝ) (hρ : |ρ| < 1) : SeqHilbert :=
  ⟨fun k : ℕ ↦ ρ ^ (k + 1), by
    refine memℓp_gen ?_
    have hsq : |ρ ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
    have hsum : Summable fun k : ℕ ↦ (ρ ^ 2) ^ k :=
      summable_geometric_of_lt_one (sq_nonneg ρ) (by rwa [abs_of_nonneg (sq_nonneg ρ)] at hsq)
    refine (hsum.mul_left (ρ ^ 2)).congr fun k ↦ ?_
    rw [norm_rpow_two_real]; ring⟩

@[simp, grind =]
theorem geomSeqHilbert_apply (ρ : ℝ) (hρ : |ρ| < 1) (k : ℕ) :
    geomSeqHilbert ρ hρ k = ρ ^ (k + 1) := by simp only [geomSeqHilbert]

private lemma tridiagOp_add_smul_geomSeqHilbert_eq_single {η : ℝ} (hη : 0 < η) :
    let ρ := geomDecayRatio η
    let hρ : |ρ| < 1 := by
      have h := geomDecayRatio_mem_Ioo hη; rw [abs_of_pos h.1]; exact h.2
    tridiagOp (geomSeqHilbert ρ hρ) + (2 * η) • geomSeqHilbert ρ hρ = lp.single 2 0 1 := by
  intro ρ hρ
  have hquad := geomDecayRatio_quad_eq hη
  ext k; cases k with
  | zero =>
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tridiagOp_apply_zero, geomSeqHilbert_apply, lp.single_apply_self]
    linear_combination -hquad
  | succ k =>
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tridiagOp_apply_succ, geomSeqHilbert_apply, lp.single_apply_ne _ _ _ (Nat.succ_ne_zero k)]
    have hfactor : -(ρ ^ (k + 1)) + 2 * ρ ^ (k + 1 + 1) - ρ ^ (k + 1 + 2) +
        2 * η * ρ ^ (k + 1 + 1) =
        -(ρ ^ (k + 1) * (ρ ^ 2 - (2 + 2 * η) * ρ + 1)) := by ring
    rw [hfactor, hquad, mul_zero, neg_zero]

/-- Dual tridiagonal quadratic objective
`h_\eta(z) = (1/2) \langle z, M z\rangle - z_0 + \eta \|z\|^2`. -/
noncomputable def tridiagQuadObj (η : ℝ) (z : SeqHilbert) : ℝ :=
  (1 / 2 : ℝ) * ⟪z, tridiagOp z⟫_ℝ - z 0 + η * ‖z‖ ^ 2

theorem tridiagQuadObj_def (η : ℝ) (z : SeqHilbert) :
    tridiagQuadObj η z = (1 / 2 : ℝ) * ⟪z, tridiagOp z⟫_ℝ - z 0 + η * ‖z‖ ^ 2 := by
  simp only [tridiagQuadObj]

private lemma tridiagQuadObj_sub_eq (η : ℝ) (z w : SeqHilbert) :
    tridiagQuadObj η z - tridiagQuadObj η w =
      ⟪tridiagOp w + (2 * η) • w - lp.single 2 0 1, z - w⟫_ℝ +
        (1 / 2 : ℝ) * ⟪z - w, tridiagOp (z - w)⟫_ℝ + η * ‖z - w‖ ^ 2 := by
  simp only [tridiagQuadObj_def, inner_sub_left, inner_sub_right, inner_add_left,
    inner_smul_left, RCLike.conj_to_real, map_sub, norm_sub_sq_real, real_inner_comm w z,
    real_inner_self_eq_norm_sq]
  have hsymm1 : ⟪w, tridiagOp z⟫_ℝ = ⟪tridiagOp w, z⟫_ℝ := (isSymmetric_tridiagOp w z).symm
  have hsymm2 : ⟪z, tridiagOp w⟫_ℝ = ⟪tridiagOp w, z⟫_ℝ := real_inner_comm (tridiagOp w) z
  have hsymm3 : ⟪w, tridiagOp w⟫_ℝ = ⟪tridiagOp w, w⟫_ℝ := real_inner_comm (tridiagOp w) w
  have hsingle : ∀ u : SeqHilbert, ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, u⟫_ℝ = u 0 := fun u ↦ by
    simpa using lp.inner_single_left (𝕜 := ℝ) 0 (1 : ℝ) u
  rw [hsymm1, hsymm2, hsymm3, hsingle z, hsingle w]; ring

/-- `geomSeqHilbert ρ hρ` globally minimizes `tridiagQuadObj η` on `SeqHilbert`. -/
theorem isMinOn_tridiagQuadObj_geomSeqHilbert {η : ℝ} (hη : 0 < η) :
    let ρ := geomDecayRatio η
    let hρ : |ρ| < 1 := by
      have h := geomDecayRatio_mem_Ioo hη; rw [abs_of_pos h.1]; exact h.2
    IsMinOn (tridiagQuadObj η) Set.univ (geomSeqHilbert ρ hρ) := by
  intro ρ hρ z _; rw [Set.mem_ofPred_eq]
  have hstat : tridiagOp (geomSeqHilbert ρ hρ) + (2 * η) • geomSeqHilbert ρ hρ =
      lp.single 2 0 1 := tridiagOp_add_smul_geomSeqHilbert_eq_single hη
  have hexp := tridiagQuadObj_sub_eq η z (geomSeqHilbert ρ hρ)
  rw [hstat, sub_self, inner_zero_left, zero_add] at hexp
  have hpsd := inner_tridiagOp_nonneg (z - geomSeqHilbert ρ hρ)
  have hsq : 0 ≤ η * ‖z - geomSeqHilbert ρ hρ‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the global minimizer of `tridiagQuadObj η` on `SeqHilbert`. -/
theorem eq_geomSeqHilbert_of_tridiagQuadObj_le {η : ℝ} (hη : 0 < η) {z : SeqHilbert}
    (hle : tridiagQuadObj η z ≤
      tridiagQuadObj η (geomSeqHilbert (geomDecayRatio η) (by
        have h := geomDecayRatio_mem_Ioo hη; rw [abs_of_pos h.1]; exact h.2))) :
    z = geomSeqHilbert (geomDecayRatio η) (by
      have h := geomDecayRatio_mem_Ioo hη; rw [abs_of_pos h.1]; exact h.2) := by
  set w := geomSeqHilbert (geomDecayRatio η) (by
    have h := geomDecayRatio_mem_Ioo hη; rw [abs_of_pos h.1]; exact h.2)
  have hstat : tridiagOp w + (2 * η) • w = lp.single 2 0 1 :=
    tridiagOp_add_smul_geomSeqHilbert_eq_single hη
  have hexp := tridiagQuadObj_sub_eq η z w
  rw [hstat, sub_self, inner_zero_left, zero_add] at hexp
  have hpsd := inner_tridiagOp_nonneg (z - w)
  have h0 : η * ‖z - w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z - w‖]
  exact sub_eq_zero.mp <| norm_eq_zero.mp <|
    sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hη.ne')

/-- Coupled-feasible primal solution `x_i^*(z^*)` reconstructed from the dual optimizer `z^*`. -/
noncomputable def hardPrimalSol (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (zStar : SeqHilbert)
    (i : Fin (3 * m)) : WithLp 2 (SeqHilbert × SeqHilbert) :=
  if i.val < m then
    WithLp.toLp 2 ((Real.sqrt (hatLA μ_A L_A) / μ_f) • (E1Op zStar - lp.single 2 0 1),
      (Real.sqrt (hatMuA μ_A) / L_f) • zStar)
  else if i.val < 2 * m then
    0
  else
    WithLp.toLp 2 ((Real.sqrt (hatLA μ_A L_A) / μ_f) • E2Op zStar,
      (Real.sqrt (hatMuA μ_A) / L_f) • zStar)

theorem hardPrimalSol_def (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (zStar : SeqHilbert)
    (i : Fin (3 * m)) :
    hardPrimalSol m μ_f L_f μ_A L_A zStar i =
      if i.val < m then
        WithLp.toLp 2 ((Real.sqrt (hatLA μ_A L_A) / μ_f) • (E1Op zStar - lp.single 2 0 1),
          (Real.sqrt (hatMuA μ_A) / L_f) • zStar)
      else if i.val < 2 * m then
        0
      else
        WithLp.toLp 2 ((Real.sqrt (hatLA μ_A L_A) / μ_f) • E2Op zStar,
          (Real.sqrt (hatMuA μ_A) / L_f) • zStar) := by
  simp only [hardPrimalSol]

theorem sum_hardConstraintOp_hardPrimalSol (m : ℕ) {μ_f L_f μ_A L_A : ℝ}
    (hμf : μ_f ≠ 0) (hLf : L_f ≠ 0) (hμA : 0 ≤ μ_A) (hLA : (3 / 2 : ℝ) * μ_A < L_A)
    {zStar : SeqHilbert}
    (hz : tridiagOp zStar + (2 * (hatMuA μ_A * μ_f / (hatLA μ_A L_A * L_f))) • zStar =
      lp.single 2 0 1) :
    ∑ i : Fin (3 * m),
      hardConstraintOp m μ_A L_A i (hardPrimalSol m μ_f L_f μ_A L_A zStar i) = 0 := by
  have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
  have hhatμ : 0 ≤ hatMuA μ_A := by rw [hatMuA_def]; linarith
  have hadj0 : E1Op.adjoint (lp.single 2 0 1) = lp.single 2 0 1 := by
    ext n; rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · cases k with
      | zero => simp
      | succ k => rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, E1Op_adjoint_apply_even_succ]; simp
    · simp
  have hs1 : Real.sqrt (hatLA μ_A L_A) * (Real.sqrt (hatLA μ_A L_A) / μ_f) =
      hatLA μ_A L_A / μ_f := by
    rw [← mul_div_assoc, Real.mul_self_sqrt hhatL.le]
  have hs2 : Real.sqrt (hatMuA μ_A) * (Real.sqrt (hatMuA μ_A) / L_f) =
      hatMuA μ_A / L_f := by
    rw [← mul_div_assoc, Real.mul_self_sqrt hhatμ]
  have hsum := sum_three_block m
    (fun i : Fin (3 * m) ↦
      hardConstraintOp m μ_A L_A i (hardPrimalSol m μ_f L_f μ_A L_A zStar i))
    ((hatLA μ_A L_A / μ_f) • (M1Op zStar - lp.single 2 0 1) + (hatMuA μ_A / L_f) • zStar)
    0
    ((hatLA μ_A L_A / μ_f) • M2Op zStar + (hatMuA μ_A / L_f) • zStar)
    (fun i hi ↦ by
      rw [hardConstraintOp_apply_left m μ_A L_A hi, hardPrimalSol_def]
      simp only [hi, ↓reduceIte, map_smul, map_sub, hadj0, smul_smul, hs1, hs2, M1Op_def,
        ContinuousLinearMap.comp_apply])
    (fun i hi₁ hi₂ ↦ hardConstraintOp_apply_middle m μ_A L_A hi₁ hi₂ _)
    (fun i hi ↦ by
      rw [hardConstraintOp_apply_right m μ_A L_A hi, hardPrimalSol_def]
      simp only [show ¬ i.val < m by omega, show ¬ i.val < 2 * m by omega, ↓reduceIte,
        map_smul, smul_smul, hs1, hs2, M2Op_def, ContinuousLinearMap.comp_apply])
  rw [hsum]
  ext n
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  have hz_n := congr_arg (fun y : SeqHilbert ↦ y n) hz
  simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, tridiagOp_def, add_apply, lp.coeFn_zero,
    Pi.zero_apply] at hz_n ⊢
  field_simp [hμf, hLf, hhatL.ne'] at hz_n ⊢
  linear_combination (m : ℝ) * hz_n

/-- Global constrained primal optimality of `hardPrimalSol` via Lagrangian Fenchel-Young duality. -/
theorem isMinOn_hardPrimalSol (m : ℕ) {μ_f L_f μ_A L_A : ℝ}
    (hμf : 0 < μ_f) (hLf : 0 < L_f) (hμA : 0 ≤ μ_A) (hLA : (3 / 2 : ℝ) * μ_A < L_A)
    {zStar : SeqHilbert}
    (hz : tridiagOp zStar + (2 * (hatMuA μ_A * μ_f / (hatLA μ_A L_A * L_f))) • zStar =
      lp.single 2 0 1) :
    IsMinOn
      (fun x : Fin (3 * m) → WithLp 2 (SeqHilbert × SeqHilbert) ↦
        ∑ i : Fin (3 * m), hardPrimalObj μ_f L_f (hardShift μ_f μ_A L_A m i) (x i))
      {x : Fin (3 * m) → WithLp 2 (SeqHilbert × SeqHilbert) |
        ∑ i : Fin (3 * m), hardConstraintOp m μ_A L_A i (x i) = 0}
      (hardPrimalSol m μ_f L_f μ_A L_A zStar) := by
  intro x hx; rw [Set.mem_ofPred_eq] at hx ⊢
  set xStar := hardPrimalSol m μ_f L_f μ_A L_A zStar
  have hfeasStar := sum_hardConstraintOp_hardPrimalSol m hμf.ne' hLf.ne' hμA hLA hz
  have htight : ∀ i : Fin (3 * m),
      ⟪(hardConstraintOp m μ_A L_A i).adjoint zStar, xStar i⟫_ℝ -
        hardPrimalObj μ_f L_f (hardShift μ_f μ_A L_A m i) (xStar i) =
      hardDualConj μ_f L_f (hardShift μ_f μ_A L_A m i)
        ((hardConstraintOp m μ_A L_A i).adjoint zStar) :=
    fun i ↦ (inner_sub_hardPrimalObj_eq_hardDualConj_iff (hardShift μ_f μ_A L_A m i) hμf hLf
      (xStar i) ((hardConstraintOp m μ_A L_A i).adjoint zStar)).mpr <| by
      by_cases hi₁ : i.val < m
      · rw [hardConstraintOp_adjoint_apply_left m μ_A L_A hi₁, hardShift_def]
        simp only [xStar, hardPrimalSol_def, hi₁, ↓reduceIte, smul_smul, smul_sub]
        refine WithLp.ofLp_injective 2 (Prod.ext (lp.ext <| funext fun n ↦ ?_)
          (lp.ext <| funext fun n ↦ ?_))
        · simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            lp.coeFn_single, Pi.single_apply]
          split_ifs <;> [field_simp [hμf.ne']; ring]
        · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; field_simp [hLf.ne']
      · by_cases hi₂ : i.val < 2 * m
        · rw [hardConstraintOp_adjoint_apply_middle m μ_A L_A (by omega) hi₂, hardShift_def]
          simp only [xStar, hardPrimalSol_def, show ¬ i.val < m by omega, hi₂, ↓reduceIte,
            lp.single_zero, sub_zero]
          exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
        · rw [hardConstraintOp_adjoint_apply_right m μ_A L_A (by omega), hardShift_def]
          simp only [xStar, hardPrimalSol_def, show ¬ i.val < m by omega,
            show ¬ i.val < 2 * m by omega, ↓reduceIte, smul_smul]
          refine WithLp.ofLp_injective 2 (Prod.ext (lp.ext <| funext fun n ↦ ?_)
            (lp.ext <| funext fun n ↦ ?_))
          · simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              lp.coeFn_single, Pi.single_apply, ite_self, sub_zero]
            field_simp [hμf.ne']
          · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; field_simp [hLf.ne']
  have hdual_x :
      ∑ i : Fin (3 * m),
        (⟪(hardConstraintOp m μ_A L_A i).adjoint zStar, x i⟫_ℝ -
          hardPrimalObj μ_f L_f (hardShift μ_f μ_A L_A m i) (x i)) =
      -(∑ i : Fin (3 * m), hardPrimalObj μ_f L_f (hardShift μ_f μ_A L_A m i) (x i)) := by
    simp_rw [Finset.sum_sub_distrib, ContinuousLinearMap.adjoint_inner_left, ← inner_sum, hx,
      inner_zero_right, zero_sub]
  have hdual_xStar :
      ∑ i : Fin (3 * m),
        (⟪(hardConstraintOp m μ_A L_A i).adjoint zStar, xStar i⟫_ℝ -
          hardPrimalObj μ_f L_f (hardShift μ_f μ_A L_A m i) (xStar i)) =
      -(∑ i : Fin (3 * m), hardPrimalObj μ_f L_f (hardShift μ_f μ_A L_A m i) (xStar i)) := by
    dsimp only [xStar]
    simp_rw [Finset.sum_sub_distrib, ContinuousLinearMap.adjoint_inner_left, ← inner_sum,
      hfeasStar, inner_zero_right, zero_sub]
  have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (inner_sub_hardPrimalObj_le_hardDualConj (hardShift μ_f μ_A L_A m i) hμf hLf (x i)
      ((hardConstraintOp m μ_A L_A i).adjoint zStar)).trans_eq (htight i).symm
  rw [hdual_x, hdual_xStar] at hle; linarith

/-- Geometric tail lower bound: if the `t`-block of node `i \in \mathcal{V}_1 \cup \mathcal{V}_3`
is supported on `{0, …, s - 1}`, then its squared distance to `hardPrimalSol` is at least
`(\hat{\mu}_A / L_f^2) \rho^{2s + 2} / (1 - \rho^2)`. -/
theorem norm_sq_ge_geom_tail_of_support_bound (m : ℕ) {μ_f L_f μ_A L_A ρ : ℝ}
    (_ : 0 < L_f) (hμA : 0 ≤ μ_A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {i : Fin (3 * m)} (hi : i.val < m ∨ 2 * m ≤ i.val)
    (x : WithLp 2 (SeqHilbert × SeqHilbert)) {s : ℕ}
    (hsupp : ∀ l : ℕ, s ≤ l → x.ofLp.2 l = 0) :
    let hρ : |ρ| < 1 := by rwa [abs_of_pos hρ0]
    (hatMuA μ_A / L_f ^ 2) * (ρ ^ (2 * s + 2) / (1 - ρ ^ 2)) ≤
      ‖x - hardPrimalSol m μ_f L_f μ_A L_A (geomSeqHilbert ρ hρ) i‖ ^ 2 := by
  intro hρ; set zStar := geomSeqHilbert ρ hρ; set c := Real.sqrt (hatMuA μ_A) / L_f
  have hsol_snd : (hardPrimalSol m μ_f L_f μ_A L_A zStar i).ofLp.2 = c • zStar := by
    rcases hi with hi₁ | hi₂
    · simp [hardPrimalSol_def, hi₁, c]
    · simp [hardPrimalSol_def, show ¬ i.val < m by omega, show ¬ i.val < 2 * m by omega, c]
  have hprod : ‖(x - hardPrimalSol m μ_f L_f μ_A L_A zStar i).ofLp.2‖ ^ 2 ≤
      ‖x - hardPrimalSol m μ_f L_f μ_A L_A zStar i‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
  refine le_trans ?_ hprod; rw [WithLp.ofLp_sub, Prod.snd_sub, hsol_snd]
  have hnorm_tsum : ‖x.ofLp.2 - c • zStar‖ ^ 2 = ∑' l : ℕ, (x.ofLp.2 l - c * zStar l) ^ 2 := by
    have h := lp.norm_rpow_eq_tsum two_toReal_pos (x.ofLp.2 - c • zStar)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h; exact h
  have hsum_lhs : Summable fun l : ℕ ↦ (x.ofLp.2 l - c * zStar l) ^ 2 := by
    have h := (lp.memℓp (x.ofLp.2 - c • zStar)).summable two_toReal_pos
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h; exact h
  have hρ2_lt : ρ ^ 2 < 1 := pow_lt_one₀ hρ0.le hρ1 two_ne_zero
  have hgeom : Summable fun k : ℕ ↦ (c ^ 2 * ρ ^ (2 * s + 2)) * (ρ ^ 2) ^ k :=
    (summable_geometric_of_lt_one (sq_nonneg ρ) hρ2_lt).mul_left _
  have htail_sum : Summable fun l : ℕ ↦ if s ≤ l then c ^ 2 * (ρ ^ 2) ^ (l + 1) else 0 := by
    rw [← summable_nat_add_iff s]; refine hgeom.congr fun k ↦ ?_
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte]; ring
  have hpoint : ∀ l : ℕ, (if s ≤ l then c ^ 2 * (ρ ^ 2) ^ (l + 1) else 0) ≤
      (x.ofLp.2 l - c * zStar l) ^ 2 := fun l ↦ by
    split_ifs with hl
    · rw [hsupp l hl, zero_sub, neg_sq]; simp only [zStar, geomSeqHilbert_apply]; ring_nf; rfl
    · exact sq_nonneg _
  have htsum_le := htail_sum.tsum_le_tsum hpoint hsum_lhs
  have hprefix : ∑ l ∈ Finset.range s, (if s ≤ l then c ^ 2 * (ρ ^ 2) ^ (l + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      simp [show ¬ s ≤ l by have := Finset.mem_range.mp hl; omega]
  have hshift := htail_sum.sum_add_tsum_nat_add s; rw [hprefix, zero_add] at hshift
  have heval : (∑' l : ℕ, if s ≤ l then c ^ 2 * (ρ ^ 2) ^ (l + 1) else 0) =
      (hatMuA μ_A / L_f ^ 2) * (ρ ^ (2 * s + 2) / (1 - ρ ^ 2)) := by
    rw [← hshift]
    have hcongr : (∑' k : ℕ, if s ≤ k + s then c ^ 2 * (ρ ^ 2) ^ (k + s + 1) else 0) =
        ∑' k : ℕ, (c ^ 2 * ρ ^ (2 * s + 2)) * (ρ ^ 2) ^ k :=
      tsum_congr fun k ↦ by simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte]; ring
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2_lt, ← div_eq_mul_inv]
    have hc2 : c ^ 2 = hatMuA μ_A / L_f ^ 2 := by
      dsimp [c]; rw [div_pow, Real.sq_sqrt (by rw [hatMuA_def]; linarith)]
    rw [hc2, mul_div_assoc]
  rw [hnorm_tsum, ← heval]; exact htsum_le

/-! ### 4. Unconstrained Gradient-Complexity Block Objective -/

/-- Unconstrained local block objective
`v_i(u) = ((L_f - \mu_f) / 8) \langle u, M u\rangle + (\mu_f / 2) \|u\|^2 - ((L_f - \mu_f) / 4) u_0`
with exact smoothness `L_f` and strong convexity `\mu_f`. -/
noncomputable def unconstrainedHardObj (μ_f L_f : ℝ) (u : SeqHilbert) : ℝ :=
  ((L_f - μ_f) / 8) * ⟪u, tridiagOp u⟫_ℝ + (μ_f / 2) * ‖u‖ ^ 2 - ((L_f - μ_f) / 4) * u 0
theorem unconstrainedHardObj_def (μ_f L_f : ℝ) (u : SeqHilbert) :
    unconstrainedHardObj μ_f L_f u =
      ((L_f - μ_f) / 8) * ⟪u, tridiagOp u⟫_ℝ + (μ_f / 2) * ‖u‖ ^ 2 - ((L_f - μ_f) / 4) * u 0 := by
  simp only [unconstrainedHardObj]
private lemma coordZeroCLM_eq (c : ℝ) :
    (fun x : SeqHilbert ↦ c * x 0) = ⇑(c • innerSL ℝ (lp.single 2 0 1)) := by
  ext x; simp [lp.inner_single_left]

private lemma hasGradientAt_unconstrainedHardObj (μ_f L_f : ℝ) (u : SeqHilbert) :
    HasGradientAt (unconstrainedHardObj μ_f L_f)
      (((L_f - μ_f) / 4) • tridiagOp u + μ_f • u - ((L_f - μ_f) / 4) • lp.single 2 0 1) u := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h1 : HasFDerivAt (fun x : SeqHilbert ↦ ((L_f - μ_f) / 8) * ⟪x, tridiagOp x⟫_ℝ)
      (((L_f - μ_f) / 4) • innerSL ℝ (tridiagOp u)) u := by
    have hinner := (hasFDerivAt_id u).inner ℝ (tridiagOp.hasFDerivAt (x := u))
    convert hinner.const_mul ((L_f - μ_f) / 8) using 1
    · ext x; simp only [id_eq]
    · ext h
      have hsym : ⟪tridiagOp u, h⟫_ℝ = ⟪u, tridiagOp h⟫_ℝ := isSymmetric_tridiagOp u h
      have hcomm : ⟪h, tridiagOp u⟫_ℝ = ⟪tridiagOp u, h⟫_ℝ := (real_inner_comm h (tridiagOp u)).symm
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, id_eq, smul_eq_mul]
      linear_combination ((L_f - μ_f) / 8) * (hsym - hcomm)
  have h2 : HasFDerivAt (fun x : SeqHilbert ↦ μ_f * ((1 / 2 : ℝ) * ‖x‖ ^ 2))
      (μ_f • innerSL ℝ u) u := (hasFDerivAt_half_norm_sq u).const_mul μ_f
  have h3 : HasFDerivAt (fun x : SeqHilbert ↦ ((L_f - μ_f) / 4) * x 0)
      (((L_f - μ_f) / 4) • innerSL ℝ (lp.single 2 0 1)) u := by
    rw [coordZeroCLM_eq]; exact ContinuousLinearMap.hasFDerivAt _
  convert (h1.add h2).sub h3 using 1
  · ext x; simp only [unconstrainedHardObj_def, Pi.sub_apply, Pi.add_apply]; ring
  · ext h
    simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply, inner_sub_left,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]

theorem isSmoothStronglyConvex_unconstrainedHardObj {μ_f L_f : ℝ}
    (hμ : 0 < μ_f) (hμL : μ_f ≤ L_f) :
    IsSmoothStronglyConvex μ_f L_f (unconstrainedHardObj μ_f L_f) := by
  have hcd : ContDiff ℝ 1 (unconstrainedHardObj μ_f L_f) := by
    have h1 : ContDiff ℝ 1 fun x : SeqHilbert ↦ ((L_f - μ_f) / 8) * ⟪x, tridiagOp x⟫_ℝ :=
      contDiff_const.mul (contDiff_id.inner ℝ tridiagOp.contDiff)
    have h2 : ContDiff ℝ 1 fun x : SeqHilbert ↦ (μ_f / 2) * ‖x‖ ^ 2 :=
      contDiff_const.mul (contDiff_norm_sq ℝ)
    have h3 : ContDiff ℝ 1 fun x : SeqHilbert ↦ ((L_f - μ_f) / 4) * x 0 := by
      rw [coordZeroCLM_eq]; exact ContinuousLinearMap.contDiff _
    exact (h1.add h2).sub h3
  refine ⟨hμ, hμL, hcd, fun u₁ u₂ ↦ ?_⟩
  have hfd :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_unconstrainedHardObj μ_f L_f u₁)
  have hbreg : bregmanDivergence (unconstrainedHardObj μ_f L_f) u₂ u₁ =
      ((L_f - μ_f) / 8) * ⟪u₂ - u₁, tridiagOp (u₂ - u₁)⟫_ℝ + (μ_f / 2) * ‖u₂ - u₁‖ ^ 2 := by
    have hsymm : ⟪u₁, tridiagOp u₂⟫_ℝ = ⟪tridiagOp u₁, u₂⟫_ℝ := (isSymmetric_tridiagOp u₁ u₂).symm
    have hsingle2 : ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, u₂⟫_ℝ = u₂ 0 := by
      simpa using lp.inner_single_left (𝕜 := ℝ) 0 (1 : ℝ) u₂
    have hsingle1 : ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, u₁⟫_ℝ = u₁ 0 := by
      simpa using lp.inner_single_left (𝕜 := ℝ) 0 (1 : ℝ) u₁
    rw [hfd.bregmanDivergence_eq, unconstrainedHardObj_def, unconstrainedHardObj_def,
      innerSL_apply_apply]
    simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_sub_right, map_sub, norm_sub_sq_real, real_inner_comm u₂ u₁,
      real_inner_comm u₂ (tridiagOp u₁), real_inner_comm (tridiagOp u₁) u₁,
      real_inner_self_eq_norm_sq, hsymm, hsingle2, hsingle1]; ring
  rw [hbreg]; have hpsd := inner_tridiagOp_nonneg (u₂ - u₁)
  have hupp : ⟪u₂ - u₁, tridiagOp (u₂ - u₁)⟫_ℝ ≤ 4 * ‖u₂ - u₁‖ ^ 2 :=
    calc ⟪u₂ - u₁, tridiagOp (u₂ - u₁)⟫_ℝ ≤ ‖u₂ - u₁‖ * ‖tridiagOp (u₂ - u₁)‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖u₂ - u₁‖ * (4 * ‖u₂ - u₁‖) :=
          mul_le_mul_of_nonneg_left ((tridiagOp.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right norm_tridiagOp_le (norm_nonneg _))) (norm_nonneg _)
      _ = 4 * ‖u₂ - u₁‖ ^ 2 := by ring
  exact ⟨by nlinarith, by nlinarith⟩

theorem isMinOn_unconstrainedHardObj_geomSeqHilbert {μ_f L_f : ℝ} (hμ : 0 < μ_f) (hμL : μ_f < L_f) :
    ∃ hν : |geomDecayRatio (2 * μ_f / (L_f - μ_f))| < 1,
      IsMinOn (unconstrainedHardObj μ_f L_f) Set.univ
        (geomSeqHilbert (geomDecayRatio (2 * μ_f / (L_f - μ_f))) hν) ∧
      1 - 3 * Real.sqrt (μ_f / (L_f - μ_f)) ≤ geomDecayRatio (2 * μ_f / (L_f - μ_f)) := by
  set η := 2 * μ_f / (L_f - μ_f)
  have hη : 0 < η := by dsimp [η]; positivity
  have hν : |geomDecayRatio η| < 1 := by
    have h := geomDecayRatio_mem_Ioo hη; rw [abs_of_pos h.1]; exact h.2
  have hscale : ∀ u : SeqHilbert,
      unconstrainedHardObj μ_f L_f u = ((L_f - μ_f) / 4) * tridiagQuadObj η u := fun u ↦ by
    rw [unconstrainedHardObj_def, tridiagQuadObj_def]
    dsimp [η]; field_simp [show L_f - μ_f ≠ 0 by linarith]; ring
  refine ⟨hν, fun u _ ↦ ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, hscale u, hscale (geomSeqHilbert (geomDecayRatio η) hν)]
    exact mul_le_mul_of_nonneg_left (isMinOn_tridiagQuadObj_geomSeqHilbert hη (Set.mem_univ u))
      (by linarith)
  · simpa [η, show (2 * μ_f / (L_f - μ_f)) / 2 = μ_f / (L_f - μ_f) by ring] using
      one_sub_three_mul_sqrt_le_geomDecayRatio hη

private noncomputable def altSeq (N : ℕ) : SeqHilbert :=
  ⟨fun k : ℕ ↦ if k < N then (-1 : ℝ) ^ k else 0,
    (memℓp_zero ((Set.finite_lt_nat N).subset fun k hk ↦ by
      simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
      exact hk.1)).of_exponent_ge zero_le⟩

private lemma altSeq_norm_sq (N : ℕ) : ‖altSeq N‖ ^ 2 = (N : ℝ) := by
  have h : ‖altSeq N‖ ^ 2 = ∑' k : ℕ, (altSeq N k) ^ 2 := by
    simpa [norm_rpow_two_real] using lp.norm_rpow_eq_tsum two_toReal_pos (altSeq N)
  rw [h, tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
    simp only [Finset.mem_range, not_lt] at hk; simp [altSeq, show ¬ k < N by omega]]
  have hsum1 : (∑ k ∈ Finset.range N, altSeq N k ^ 2) = ∑ _k ∈ Finset.range N, (1 : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp only [altSeq, Finset.mem_range.mp hk, ↓reduceIte]
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hsum1]; simp

private lemma neg_one_pow_sq (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma altSeq_tridiagOp_inner (N : ℕ) (hN : 1 ≤ N) :
    ⟪altSeq N, tridiagOp (altSeq N)⟫_ℝ = 4 * (N : ℝ) - 2 := by
  have hfin : (∑' n : ℕ, tridiagOp (altSeq N) n * altSeq N n) =
      ∑ n ∈ Finset.range N, altSeq N n * tridiagOp (altSeq N) n := by
    rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn; simp [altSeq, show ¬ n < N by omega]]
    exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  rw [lp.inner_eq_tsum]; simp only [RCLike.inner_apply, conj_trivial, hfin]
  have h_rec : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∑ n ∈ Finset.range m, altSeq N n * tridiagOp (altSeq N) n =
        if m = N then 4 * (m : ℝ) - 2 else 4 * (m : ℝ) - 1 := by
    intro m hm1 hmN; induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · by_cases h1N : 1 = N
        · subst h1N; simp [altSeq, tridiagOp_apply_zero]; norm_num
        · simp [altSeq, tridiagOp_apply_zero, h1N, show 0 < N by omega, show 1 < N by omega]
          norm_num
      · rw [Finset.sum_range_succ, ih (by omega) (by omega)]
        simp only [show ¬ k = N by omega, ↓reduceIte]
        have hklt : k < N := by omega
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have htrid : tridiagOp (altSeq N) (j + 1) =
            -((-1 : ℝ) ^ j) + 2 * (-1 : ℝ) ^ (j + 1) -
              (if j + 2 < N then (-1 : ℝ) ^ (j + 2) else 0) := by
          rw [tridiagOp_apply_succ]; simp [altSeq, show j < N by omega, show j + 1 < N by omega]
        have hs1 : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j = -1 := by
          rw [pow_succ, mul_right_comm, neg_one_pow_sq]; norm_num
        have hs2 : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1) = 1 := neg_one_pow_sq (j + 1)
        have hs3 : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 2) = -1 := by
          rw [pow_succ (-1 : ℝ) (j + 1), ← mul_assoc, hs2]; norm_num
        rw [htrid]; simp only [altSeq, hklt, Nat.succ_eq_add_one, ↓reduceIte]
        split_ifs with hkp1 hkN
        · omega
        · push_cast; linear_combination -hs1 + 2 * hs2 - hs3
        · push_cast; linear_combination -hs1 + 2 * hs2
        · omega
  simpa using h_rec N hN le_rfl

/-- Smoothness counterexample for the unscaled objective
`(L_f / 8) \langle u, M u\rangle + (\mu_f / 2) \|u\|^2 - (L_f / 4) u_0`: its directional
curvature exceeds `L_f / 2` on alternating vectors `u_k = (-1)^k` (`k < N` with `N > L_f / \mu_f`),
so it fails `L_f`-smoothness for all `L_f > 0, \mu_f > 0`. -/
theorem not_isSmoothStronglyConvex_paperUnconstrainedHardObj {μ_f L_f : ℝ}
    (hμ : 0 < μ_f) (hL : 0 < L_f) :
    ¬ IsSmoothStronglyConvex μ_f L_f
      (fun u : SeqHilbert ↦
        (L_f / 8) * ⟪u, tridiagOp u⟫_ℝ + (μ_f / 2) * ‖u‖ ^ 2 - (L_f / 4) * u 0) := by
  intro hh; obtain ⟨N0, hN0⟩ := exists_nat_gt (L_f / μ_f)
  let N : ℕ := N0 + 1; have hN1 : 1 ≤ N := by omega
  have hNgt : L_f / μ_f < (N : ℝ) := hN0.trans (by exact_mod_cast Nat.lt_succ_self N0)
  let d : SeqHilbert := altSeq N
  have hfd : HasFDerivAt
      (fun u : SeqHilbert ↦ (L_f / 8) * ⟪u, tridiagOp u⟫_ℝ + (μ_f / 2) * ‖u‖ ^ 2 - (L_f / 4) * u 0)
      (-((L_f / 4) • innerSL ℝ (lp.single 2 0 1))) 0 := by
    have h1 := ((hasFDerivAt_id (0 : SeqHilbert)).inner ℝ
      (tridiagOp.hasFDerivAt (x := 0))).const_mul (L_f / 8)
    have h2 := (hasFDerivAt_half_norm_sq (0 : SeqHilbert)).const_mul μ_f
    have h3 : HasFDerivAt (fun x : SeqHilbert ↦ (L_f / 4) * x 0)
        ((L_f / 4) • innerSL ℝ (lp.single 2 0 1)) 0 := by
      rw [coordZeroCLM_eq]; exact ContinuousLinearMap.hasFDerivAt _
    convert (h1.add h2).sub h3 using 1
    · ext x; simp only [Pi.sub_apply, Pi.add_apply, id_eq]; ring
    · ext h; simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply]
  have hupp := (hh.2.2.2 0 d).2; rw [hfd.bregmanDivergence_eq] at hupp
  simp only [sub_zero, map_zero, inner_zero_right, mul_zero, zero_add, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, lp.coeFn_zero, Pi.zero_apply, neg_apply,
    smul_apply, innerSL_apply_apply, lp.inner_single_left, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, mul_one] at hupp
  rw [altSeq_norm_sq N, altSeq_tridiagOp_inner N hN1] at hupp
  have hμN : L_f < μ_f * (N : ℝ) := by have h := (div_lt_iff₀ hμ).mp hNgt; linarith
  linarith
end Papers.arxiv_2407_02020
