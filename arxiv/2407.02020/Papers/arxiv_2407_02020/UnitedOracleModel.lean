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

public import Papers.arxiv_2407_02020.CoupledTridiagonalSplit
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# United Dual-Friendly Hard Instance and Support-Propagation Model

Constructs the united coupled optimization hard instance on `UnitedPrimalSpace = WithLp 2
(ProdSeqHilbert × SeqHilbert)` and `UnitedDualSpace = WithLp 2 (SeqHilbert × SeqHilbert)` across all
`0 < μ_f < L_f` and `0 < μ_A ≤ L_A`, together with its full dual-friendly oracle specification
`{∇ \tilde{f}_i, ∇ \tilde{f}_i^*}` and prefix support-propagation invariants for Yarmoshik, Rogozin,
Kiselev, Dorin, Gasnikov, and Kovalev, *Decentralized Optimization with Coupled Constraints*
(`arXiv:2407.02020`).

## Main declarations

* `coupledLB`, `coupledBeta`, `firstBlockShift`, `coupledDecayParam`, `fullHardObj`,
  `fullHardGrad`, `fullHardConj`, `fullHardConjGrad`, `fullConstraintOp`, `fullHardSol`,
  `fullDualFriendlyOracleSpec`: united local objectives, exact Fenchel conjugates, block-diagonal
  coupled constraint operators, optimal primal solution, and full `{∇ \tilde{f}_i, ∇ \tilde{f}_i^*}`
  decentralized oracle specification across all `0 < μ_f < L_f` and `0 < μ_A ≤ L_A`.
* `isSmoothStronglyConvex_fullHardObj`, `isGreatest_inner_sub_fullHardObj`,
  `hasGradientAt_fullHardObj`, `hasGradientAt_fullHardConj`, `sup_sigmaMaxSq_fullConstraintOp`,
  `avgGram_fullConstraintOp_coercive`, `exists_avgGram_fullConstraintOp_eigenvec`,
  `sum_fullConstraintOp_fullHardSol`, `isMinOn_fullHardSol`: regularity, duality, spectral, and
  constrained-optimality verifications.
* `iterate_snd_eq_zero_of_gradRoundCount_le`, `iterate_snd_eq_zero_of_one_add_matMul_le`,
  `iterate_snd_eq_zero_of_two_add_comm_div_le`, `iterate_snd_eq_zero_of_one_add_two_mul_comm_le`,
  `projectAlgFst`: support-propagation bounds on the coupled tridiagonal block under full primal
  and conjugate gradient access, and first-block algorithm projection for `(3/2) μ_A < L_A`.

## Source correspondence

* Section 5.2 (`\label{sec:lower_bounds}`, lines 601–626): `fullDualFriendlyOracleSpec`.
* Appendix C.4–C.5 (`\label{prob:lower_united_function}`, lines 1219–1276): `fullHardObj`,
  `fullHardConj`, `fullConstraintOp`, `fullHardSol`, `isMinOn_fullHardSol`,
  `iterate_snd_eq_zero_of_gradRoundCount_le`, `iterate_snd_eq_zero_of_one_add_matMul_le`,
  `iterate_snd_eq_zero_of_two_add_comm_div_le`.

## Formalization Notes

* Under Section 5.2's dual-friendly `.grad` oracle (`{∇ \tilde{f}_i, ∇ \tilde{f}_i^*}`), Appendix
  C.5's unconstrained block `v_i(u_i)` is solved in 1 gradient call `∇ v_i^*(0) = u^*`
  (`exists_one_gradRound_unconstrained_of_dualFriendlyOracle` in `CoupledTridiagonalSplit`).
  Replacing `v_i(u_i)` by the coupled two-group tridiagonal split (`coupledBlockObj` +
  `coupledBlockConstraintOp`) preserves `Ω(√κ_f log(1/ε))` gradient complexity under full
  `{∇ \tilde{f}_i, ∇ \tilde{f}_i^*}` access and extends the coupled hard instance across the full
  domain `1 ≤ κ_A` (including `1 ≤ κ_A ≤ 3/2`, where Appendix C.3's `\hat{L}_A ≤ 0`).
-/

public section

open Filter PaperLib.Optimization.FirstOrder Set SimpleGraph
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2407_02020

/-! ### 1. Block-Diagonal Operators and United Hard Instance Across All `1 ≤ κ_A` -/

private lemma inlL2_apply {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂] (y₁ : F₁) :
    (WithLp.fstL 2 ℝ F₁ F₂).adjoint y₁ = WithLp.toLp 2 (y₁, 0) :=
  ext_inner_right ℝ fun z ↦ by rw [ContinuousLinearMap.adjoint_inner_left]; simp

private lemma inrL2_apply {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂] (y₂ : F₂) :
    (WithLp.sndL 2 ℝ F₁ F₂).adjoint y₂ = WithLp.toLp 2 (0, y₂) :=
  ext_inner_right ℝ fun z ↦ by rw [ContinuousLinearMap.adjoint_inner_left]; simp

private noncomputable def prodMapL2 {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]
    (T₁ : E₁ →L[ℝ] F₁) (T₂ : E₂ →L[ℝ] F₂) :
    WithLp 2 (E₁ × E₂) →L[ℝ] WithLp 2 (F₁ × F₂) :=
  (WithLp.fstL 2 ℝ F₁ F₂).adjoint.comp (T₁.comp (WithLp.fstL 2 ℝ E₁ E₂)) +
    (WithLp.sndL 2 ℝ F₁ F₂).adjoint.comp (T₂.comp (WithLp.sndL 2 ℝ E₁ E₂))

private lemma prodMapL2_apply {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]
    (T₁ : E₁ →L[ℝ] F₁) (T₂ : E₂ →L[ℝ] F₂) (w : WithLp 2 (E₁ × E₂)) :
    prodMapL2 T₁ T₂ w = WithLp.toLp 2 (T₁ w.ofLp.1, T₂ w.ofLp.2) := by
  simp only [prodMapL2, add_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
    WithLp.sndL_apply, WithLp.fst, WithLp.snd, inlL2_apply, inrL2_apply]
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

private lemma prodMapL2_adjoint_apply {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]
    (T₁ : E₁ →L[ℝ] F₁) (T₂ : E₂ →L[ℝ] F₂) (z : WithLp 2 (F₁ × F₂)) :
    (prodMapL2 T₁ T₂).adjoint z = WithLp.toLp 2 (T₁.adjoint z.ofLp.1, T₂.adjoint z.ofLp.2) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, prodMapL2_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp only [ContinuousLinearMap.adjoint_inner_left]

private lemma norm_prodMapL2_sq {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]
    (T₁ : E₁ →L[ℝ] F₁) (T₂ : E₂ →L[ℝ] F₂) :
    ‖prodMapL2 T₁ T₂‖ ^ 2 = max (‖T₁‖ ^ 2) (‖T₂‖ ^ 2) := by
  have hM0 : 0 ≤ max ‖T₁‖ ‖T₂‖ := le_max_of_le_left (norm_nonneg T₁)
  have hnorm : ‖prodMapL2 T₁ T₂‖ = max ‖T₁‖ ‖T₂‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hM0 fun w ↦ ?_) (max_le ?_ ?_)
    · refine le_of_sq_le_sq ?_ (mul_nonneg hM0 (norm_nonneg w))
      rw [prodMapL2_apply, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.fst, WithLp.snd]
      have h1 : ‖T₁ w.ofLp.1‖ ^ 2 ≤ max ‖T₁‖ ‖T₂‖ ^ 2 * ‖w.ofLp.1‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((T₁.le_opNorm w.ofLp.1).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
      have h2 : ‖T₂ w.ofLp.2‖ ^ 2 ≤ max ‖T₁‖ ‖T₂‖ ^ 2 * ‖w.ofLp.2‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((T₂.le_opNorm w.ofLp.2).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
      linarith
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      let w : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (x, 0)
      have hw : ‖w‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [w, WithLp.fst, WithLp.snd])
      have hTw : ‖prodMapL2 T₁ T₂ w‖ = ‖T₁ x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [prodMapL2_apply, WithLp.prod_norm_sq_eq_of_L2]; simp [w, WithLp.fst, WithLp.snd])
      have hle := (prodMapL2 T₁ T₂).le_opNorm w
      rwa [hTw, hw] at hle
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
      let w : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (0, u)
      have hw : ‖w‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [w, WithLp.fst, WithLp.snd])
      have hTw : ‖prodMapL2 T₁ T₂ w‖ = ‖T₂ u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [prodMapL2_apply, WithLp.prod_norm_sq_eq_of_L2]; simp [w, WithLp.fst, WithLp.snd])
      have hle := (prodMapL2 T₁ T₂).le_opNorm w
      rwa [hTw, hw] at hle
  rcases le_total ‖T₁‖ ‖T₂‖ with h | h
  · rw [hnorm, max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  · rw [hnorm, max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]

/-- Coupled-block spectral scale `L_B = min(L_A, (3/2) μ_A)` across all `0 < μ_A ≤ L_A`. -/
noncomputable def coupledLB (μ_A L_A : ℝ) : ℝ :=
  if (3 / 2 : ℝ) * μ_A < L_A then (3 / 2 : ℝ) * μ_A else L_A

/-- Middle-group spectral weight `β = 0` when `(3/2) μ_A < L_A`, and `3 μ_A - 2 L_A` when
`L_A ≤ (3/2) μ_A`, ensuring `(2 L_B + β) / 3 = μ_A` across all `0 < μ_A ≤ L_A`. -/
noncomputable def coupledBeta (μ_A L_A : ℝ) : ℝ :=
  if (3 / 2 : ℝ) * μ_A < L_A then 0 else 3 * μ_A - 2 * L_A

/-- First-block node shift (`hardShift` when `(3/2) μ_A < L_A`, and `0` when `L_A ≤ (3/2) μ_A`). -/
noncomputable def firstBlockShift (m : ℕ) (μ_f μ_A L_A : ℝ) (i : Fin (3 * m)) : ℝ :=
  if (3 / 2 : ℝ) * μ_A < L_A then hardShift μ_f μ_A L_A m i else 0

/-- Coupled-block tridiagonal regularization parameter `η_u = 3 μ_A μ_f / (L_B (L_f - μ_f))`. -/
noncomputable def coupledDecayParam (μ_f L_f μ_A L_A : ℝ) : ℝ :=
  3 * μ_A * μ_f / (coupledLB μ_A L_A * (L_f - μ_f))

private lemma coupledDecayParam_def_aux (μ_f L_f μ_A L_A : ℝ) :
    coupledDecayParam μ_f L_f μ_A L_A =
      3 * μ_A * μ_f / (coupledLB μ_A L_A * (L_f - μ_f)) := rfl

/-- Definitional unfolding of `coupledDecayParam`. -/
theorem coupledDecayParam_def (μ_f L_f μ_A L_A : ℝ) :
    coupledDecayParam μ_f L_f μ_A L_A =
      3 * μ_A * μ_f / (coupledLB μ_A L_A * (L_f - μ_f)) :=
  coupledDecayParam_def_aux μ_f L_f μ_A L_A

/-- Positivity of `coupledLB μ_A L_A` when `0 < μ_A ≤ L_A`. -/
theorem coupledLB_pos {μ_A L_A : ℝ} (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A) :
    0 < coupledLB μ_A L_A := by
  unfold coupledLB; split_ifs <;> linarith

private lemma coupledLB_le_LA (μ_A L_A : ℝ) : coupledLB μ_A L_A ≤ L_A := by
  unfold coupledLB; split_ifs <;> linarith

/-- Lower bound `μ_A ≤ coupledLB μ_A L_A` when `0 < μ_A ≤ L_A`. -/
theorem muA_le_coupledLB {μ_A L_A : ℝ} (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A) :
    μ_A ≤ coupledLB μ_A L_A := by
  unfold coupledLB; split_ifs <;> linarith

/-- Lower bound `(1 / 2) * L_A ≤ coupledLB μ_A L_A` when `0 ≤ L_A < 3 * μ_A`. -/
theorem half_LA_le_coupledLB_of_lt_three {μ_A L_A : ℝ} (hLA0 : 0 ≤ L_A)
    (hLA3 : L_A < 3 * μ_A) : (1 / 2 : ℝ) * L_A ≤ coupledLB μ_A L_A := by
  unfold coupledLB; split_ifs <;> linarith

private lemma coupledBeta_nonneg (μ_A L_A : ℝ) : 0 ≤ coupledBeta μ_A L_A := by
  unfold coupledBeta; split_ifs <;> linarith

private lemma coupledBeta_le_LA {μ_A L_A : ℝ} (hLA0 : 0 ≤ L_A) (hμLA : μ_A ≤ L_A) :
    coupledBeta μ_A L_A ≤ L_A := by
  unfold coupledBeta; split_ifs <;> linarith

private lemma two_mul_coupledLB_add_beta (μ_A L_A : ℝ) :
    2 * coupledLB μ_A L_A + coupledBeta μ_A L_A = 3 * μ_A := by
  unfold coupledLB coupledBeta; split_ifs <;> ring

/-- Positivity of `coupledDecayParam` for `0 < μ_f < L_f` and `0 < μ_A ≤ L_A`. -/
theorem coupledDecayParam_pos {μ_f L_f μ_A L_A : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A) :
    0 < coupledDecayParam μ_f L_f μ_A L_A := by
  have hLB := coupledLB_pos hμA hμLA
  have hgap : 0 < L_f - μ_f := sub_pos.mpr hμLf
  unfold coupledDecayParam; positivity

/-- United local primal objective `\tilde{f}_i(x, u) = f_i^{(1)}(x) + v_i^{(2)}(u)` on
`UnitedPrimalSpace = WithLp 2 (ProdSeqHilbert × SeqHilbert)`. -/
noncomputable def fullHardObj (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : UnitedPrimalSpace) : ℝ :=
  hardPrimalObj μ_f L_f (firstBlockShift m μ_f μ_A L_A i) w.ofLp.1 +
    coupledBlockObj m μ_f L_f (coupledLB μ_A L_A) i w.ofLp.2

private lemma fullHardObj_def_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : UnitedPrimalSpace) :
    fullHardObj m μ_f L_f μ_A L_A i w =
      hardPrimalObj μ_f L_f (firstBlockShift m μ_f μ_A L_A i) w.ofLp.1 +
        coupledBlockObj m μ_f L_f (coupledLB μ_A L_A) i w.ofLp.2 := rfl

/-- Definitional unfolding of `fullHardObj`. -/
theorem fullHardObj_def (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : UnitedPrimalSpace) :
    fullHardObj m μ_f L_f μ_A L_A i w =
      hardPrimalObj μ_f L_f (firstBlockShift m μ_f μ_A L_A i) w.ofLp.1 +
        coupledBlockObj m μ_f L_f (coupledLB μ_A L_A) i w.ofLp.2 :=
  fullHardObj_def_aux m μ_f L_f μ_A L_A i w

/-- Primal gradient `∇ \tilde{f}_i(x, u)` of `fullHardObj`. -/
noncomputable def fullHardGrad (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : UnitedPrimalSpace) : UnitedPrimalSpace :=
  WithLp.toLp 2 (hardPrimalGrad μ_f L_f (firstBlockShift m μ_f μ_A L_A i) w.ofLp.1,
    coupledBlockGrad m μ_f L_f (coupledLB μ_A L_A) i w.ofLp.2)

private lemma fullHardGrad_def_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : UnitedPrimalSpace) :
    fullHardGrad m μ_f L_f μ_A L_A i w =
      WithLp.toLp 2 (hardPrimalGrad μ_f L_f (firstBlockShift m μ_f μ_A L_A i) w.ofLp.1,
        coupledBlockGrad m μ_f L_f (coupledLB μ_A L_A) i w.ofLp.2) := rfl

/-- Definitional unfolding of `fullHardGrad`. -/
theorem fullHardGrad_def (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : UnitedPrimalSpace) :
    fullHardGrad m μ_f L_f μ_A L_A i w =
      WithLp.toLp 2 (hardPrimalGrad μ_f L_f (firstBlockShift m μ_f μ_A L_A i) w.ofLp.1,
        coupledBlockGrad m μ_f L_f (coupledLB μ_A L_A) i w.ofLp.2) :=
  fullHardGrad_def_aux m μ_f L_f μ_A L_A i w

/-- Exact Fenchel conjugate `\tilde{f}_i^*(z_1, z_2)` of `fullHardObj`. -/
noncomputable def fullHardConj (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (z : UnitedPrimalSpace) : ℝ :=
  hardDualConj μ_f L_f (firstBlockShift m μ_f μ_A L_A i) z.ofLp.1 +
    coupledBlockConj m μ_f L_f (coupledLB μ_A L_A) i z.ofLp.2

private lemma fullHardConj_def_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (z : UnitedPrimalSpace) :
    fullHardConj m μ_f L_f μ_A L_A i z =
      hardDualConj μ_f L_f (firstBlockShift m μ_f μ_A L_A i) z.ofLp.1 +
        coupledBlockConj m μ_f L_f (coupledLB μ_A L_A) i z.ofLp.2 := rfl

/-- Definitional unfolding of `fullHardConj`. -/
theorem fullHardConj_def (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (z : UnitedPrimalSpace) :
    fullHardConj m μ_f L_f μ_A L_A i z =
      hardDualConj μ_f L_f (firstBlockShift m μ_f μ_A L_A i) z.ofLp.1 +
        coupledBlockConj m μ_f L_f (coupledLB μ_A L_A) i z.ofLp.2 :=
  fullHardConj_def_aux m μ_f L_f μ_A L_A i z

/-- Conjugate gradient `∇ \tilde{f}_i^*(z_1, z_2)` of `fullHardConj`. -/
noncomputable def fullHardConjGrad (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (z : UnitedPrimalSpace) : UnitedPrimalSpace :=
  WithLp.toLp 2 (hardDualConjGrad μ_f L_f (firstBlockShift m μ_f μ_A L_A i) z.ofLp.1,
    coupledBlockConjGrad m μ_f L_f (coupledLB μ_A L_A) i z.ofLp.2)

private lemma fullHardConjGrad_def_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (z : UnitedPrimalSpace) :
    fullHardConjGrad m μ_f L_f μ_A L_A i z =
      WithLp.toLp 2 (hardDualConjGrad μ_f L_f (firstBlockShift m μ_f μ_A L_A i) z.ofLp.1,
        coupledBlockConjGrad m μ_f L_f (coupledLB μ_A L_A) i z.ofLp.2) := rfl

/-- Definitional unfolding of `fullHardConjGrad`. -/
theorem fullHardConjGrad_def (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (z : UnitedPrimalSpace) :
    fullHardConjGrad m μ_f L_f μ_A L_A i z =
      WithLp.toLp 2 (hardDualConjGrad μ_f L_f (firstBlockShift m μ_f μ_A L_A i) z.ofLp.1,
        coupledBlockConjGrad m μ_f L_f (coupledLB μ_A L_A) i z.ofLp.2) :=
  fullHardConjGrad_def_aux m μ_f L_f μ_A L_A i z

/-- Every node objective `fullHardObj m μ_f L_f μ_A L_A i` is `L_f`-smooth and `μ_f`-strongly
convex (Assumption 1). -/
theorem isSmoothStronglyConvex_fullHardObj (m : ℕ) {μ_f L_f : ℝ} (μ_A L_A : ℝ)
    (hμf : 0 < μ_f) (hμLf : μ_f ≤ L_f) (i : Fin (3 * m)) :
    IsSmoothStronglyConvex μ_f L_f (fullHardObj m μ_f L_f μ_A L_A i) := by
  have hf := isSmoothStronglyConvex_hardPrimalObj (firstBlockShift m μ_f μ_A L_A i) hμf hμLf
  have hv := isSmoothStronglyConvex_coupledBlockObj m (coupledLB μ_A L_A) hμf hμLf i
  let p1 := WithLp.fstL 2 ℝ ProdSeqHilbert SeqHilbert
  let p2 := WithLp.sndL 2 ℝ ProdSeqHilbert SeqHilbert
  have hcd : ContDiff ℝ 1 (fullHardObj m μ_f L_f μ_A L_A i) :=
    (hf.2.2.1.comp p1.contDiff).add (hv.2.2.1.comp p2.contDiff)
  refine ⟨hμf, hμLf, hcd, fun w₁ w₂ ↦ ?_⟩
  have hfd1' := (hf.2.2.1.differentiable one_ne_zero w₁.ofLp.1).hasFDerivAt
  have hfd2' := (hv.2.2.1.differentiable one_ne_zero w₁.ofLp.2).hasFDerivAt
  have hfd1 := hfd1'.comp w₁ p1.hasFDerivAt
  have hfd2 := hfd2'.comp w₁ p2.hasFDerivAt
  have heq : fullHardObj m μ_f L_f μ_A L_A i =
      (hardPrimalObj μ_f L_f (firstBlockShift m μ_f μ_A L_A i) ∘ ⇑p1) +
        (coupledBlockObj m μ_f L_f (coupledLB μ_A L_A) i ∘ ⇑p2) :=
    funext fun w ↦ fullHardObj_def m μ_f L_f μ_A L_A i w
  have hbreg : bregmanDivergence (fullHardObj m μ_f L_f μ_A L_A i) w₂ w₁ =
      bregmanDivergence (hardPrimalObj μ_f L_f (firstBlockShift m μ_f μ_A L_A i))
        w₂.ofLp.1 w₁.ofLp.1 +
        bregmanDivergence (coupledBlockObj m μ_f L_f (coupledLB μ_A L_A) i)
          w₂.ofLp.2 w₁.ofLp.2 := by
    rw [heq, (hfd1.add hfd2).bregmanDivergence_eq, hfd1'.bregmanDivergence_eq,
      hfd2'.bregmanDivergence_eq]
    simp only [Pi.add_apply, Function.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
      p1, p2, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.fst, WithLp.snd, WithLp.ofLp_sub,
      Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hbreg, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.fst, WithLp.snd, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by linarith [(hf.2.2.2 w₁.ofLp.1 w₂.ofLp.1).1, (hv.2.2.2 w₁.ofLp.2 w₂.ofLp.2).1],
    by linarith [(hf.2.2.2 w₁.ofLp.1 w₂.ofLp.1).2, (hv.2.2.2 w₁.ofLp.2 w₂.ofLp.2).2]⟩

/-- Exact Fenchel-Legendre supremum verification for `fullHardConj`. -/
theorem isGreatest_inner_sub_fullHardObj (m : ℕ) {μ_f L_f : ℝ} (μ_A L_A : ℝ)
    (hμf : 0 < μ_f) (hμLf : μ_f ≤ L_f) (i : Fin (3 * m)) (z : UnitedPrimalSpace) :
    IsGreatest (Set.range fun w : UnitedPrimalSpace ↦
      ⟪z, w⟫_ℝ - fullHardObj m μ_f L_f μ_A L_A i w)
      (fullHardConj m μ_f L_f μ_A L_A i z) := by
  have hLf : 0 < L_f := hμf.trans_le hμLf
  set c := firstBlockShift m μ_f μ_A L_A i
  set L_B := coupledLB μ_A L_A
  obtain ⟨⟨u₀, hu₀⟩, hub⟩ := isGreatest_inner_sub_coupledBlockObj m L_B hμf hμLf i z.ofLp.2
  dsimp only at hu₀
  let x₀ : ProdSeqHilbert := hardDualConjGrad μ_f L_f c z.ofLp.1
  have hx₀_tight :
      ⟪z.ofLp.1, x₀⟫_ℝ - hardPrimalObj μ_f L_f c x₀ = hardDualConj μ_f L_f c z.ofLp.1 :=
    (inner_sub_hardPrimalObj_eq_hardDualConj_iff c hμf hLf x₀ z.ofLp.1).mpr <| by
      refine WithLp.ofLp_injective 2 (Prod.ext (lp.ext <| funext fun n ↦ ?_)
        (lp.ext <| funext fun n ↦ ?_))
      · dsimp only [x₀]; rw [hardDualConjGrad_apply_fst]
        simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      · dsimp only [x₀]; rw [hardDualConjGrad_apply_snd]
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨⟨WithLp.toLp 2 (x₀, u₀), ?_⟩, ?_⟩
  · change ⟪z, WithLp.toLp 2 (x₀, u₀)⟫_ℝ -
        fullHardObj m μ_f L_f μ_A L_A i (WithLp.toLp 2 (x₀, u₀)) =
      fullHardConj m μ_f L_f μ_A L_A i z
    rw [WithLp.prod_inner_apply, fullHardObj_def, fullHardConj_def]
    dsimp only [WithLp.ofLp_toLp]
    linarith
  · rintro _ ⟨w, rfl⟩
    change ⟪z, w⟫_ℝ - fullHardObj m μ_f L_f μ_A L_A i w ≤ fullHardConj m μ_f L_f μ_A L_A i z
    rw [WithLp.prod_inner_apply, fullHardObj_def, fullHardConj_def]
    have h1 := inner_sub_hardPrimalObj_le_hardDualConj c hμf hLf w.ofLp.1 z.ofLp.1
    have h2 : ⟪z.ofLp.2, w.ofLp.2⟫_ℝ - coupledBlockObj m μ_f L_f L_B i w.ofLp.2 ≤
        coupledBlockConj m μ_f L_f L_B i z.ofLp.2 := hub ⟨w.ofLp.2, rfl⟩
    linarith

/-- Fréchet gradient verification for `fullHardObj`. -/
theorem hasGradientAt_fullHardObj (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : UnitedPrimalSpace) :
    HasGradientAt (fullHardObj m μ_f L_f μ_A L_A i) (fullHardGrad m μ_f L_f μ_A L_A i w) w := by
  set c := firstBlockShift m μ_f μ_A L_A i
  have hp : HasGradientAt (hardPrimalObj μ_f L_f c) (hardPrimalGrad μ_f L_f c w.ofLp.1)
      w.ofLp.1 := by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    let pL := WithLp.fstL 2 ℝ SeqHilbert SeqHilbert
    let tL := WithLp.sndL 2 ℝ SeqHilbert SeqHilbert
    have h1 := ((hasFDerivAt_half_norm_sq (w.ofLp.1.ofLp.1 + lp.single 2 0 c)).comp w.ofLp.1
      (pL.hasFDerivAt.add_const (lp.single 2 0 c))).const_mul μ_f
    have h2 := ((hasFDerivAt_half_norm_sq w.ofLp.1.ofLp.2).comp w.ofLp.1
      tL.hasFDerivAt).const_mul L_f
    have hf : HasFDerivAt
        (fun x : ProdSeqHilbert ↦
          μ_f * ((1 / 2 : ℝ) * ‖x.ofLp.1 + lp.single 2 0 c‖ ^ 2) +
            L_f * ((1 / 2 : ℝ) * ‖x.ofLp.2‖ ^ 2))
        (μ_f • (innerSL ℝ (w.ofLp.1.ofLp.1 + lp.single 2 0 c)).comp pL +
          L_f • (innerSL ℝ w.ofLp.1.ofLp.2).comp tL) w.ofLp.1 := h1.add h2
    have hfun : (fun x : ProdSeqHilbert ↦
          μ_f * ((1 / 2 : ℝ) * ‖x.ofLp.1 + lp.single 2 0 c‖ ^ 2) +
            L_f * ((1 / 2 : ℝ) * ‖x.ofLp.2‖ ^ 2)) =
        hardPrimalObj μ_f L_f c := by
      ext x; rw [hardPrimalObj_def]; ring
    have hdf : μ_f • (innerSL ℝ (w.ofLp.1.ofLp.1 + lp.single 2 0 c)).comp pL +
          L_f • (innerSL ℝ w.ofLp.1.ofLp.2).comp tL =
        innerSL ℝ (hardPrimalGrad μ_f L_f c w.ofLp.1) := by
      ext h
      rw [hardPrimalGrad_def]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        WithLp.prod_inner_apply, pL, tL, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.fst,
        WithLp.snd, inner_smul_left, inner_add_left, RCLike.conj_to_real, smul_eq_mul]
    rwa [hfun, hdf] at hf
  have hv := hasGradientAt_coupledBlockObj m μ_f L_f (coupledLB μ_A L_A) i w.ofLp.2
  have hsum := hasGradientAt_prod_add w hp hv
  rw [show fullHardObj m μ_f L_f μ_A L_A i =
      fun z : UnitedPrimalSpace ↦ hardPrimalObj μ_f L_f c z.ofLp.1 +
        coupledBlockObj m μ_f L_f (coupledLB μ_A L_A) i z.ofLp.2 from
      funext (fullHardObj_def m μ_f L_f μ_A L_A i),
    fullHardGrad_def]
  exact hsum

/-- Fréchet gradient verification for `fullHardConj`. -/
theorem hasGradientAt_fullHardConj (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (z : UnitedPrimalSpace) :
    HasGradientAt (fullHardConj m μ_f L_f μ_A L_A i)
      (fullHardConjGrad m μ_f L_f μ_A L_A i z) z := by
  have hsum := hasGradientAt_prod_add z
    (hasGradientAt_hardDualConj μ_f L_f (firstBlockShift m μ_f μ_A L_A i) z.ofLp.1)
    (hasGradientAt_coupledBlockConj m μ_f L_f (coupledLB μ_A L_A) i z.ofLp.2)
  rw [show fullHardConj m μ_f L_f μ_A L_A i =
      fun w : UnitedPrimalSpace ↦
        hardDualConj μ_f L_f (firstBlockShift m μ_f μ_A L_A i) w.ofLp.1 +
          coupledBlockConj m μ_f L_f (coupledLB μ_A L_A) i w.ofLp.2 from
      funext (fullHardConj_def m μ_f L_f μ_A L_A i),
    fullHardConjGrad_def]
  exact hsum

/-- First-block coupled constraint operator (`hardConstraintOp` when `(3/2) μ_A < L_A`, and
diagonal scalar operator when `L_A ≤ (3/2) μ_A`). -/
noncomputable def firstConstraintOp (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m)) :
    ProdSeqHilbert →L[ℝ] SeqHilbert :=
  if (3 / 2 : ℝ) * μ_A < L_A then hardConstraintOp m μ_A L_A i
  else (coupledBlockConstraintOp m L_A (3 * μ_A - 2 * L_A) i).comp
    (WithLp.fstL 2 ℝ SeqHilbert SeqHilbert)

/-- United coupled constraint operator `\tilde{A}_i : UnitedPrimalSpace →L[ℝ] UnitedDualSpace`
covering all `0 < μ_A ≤ L_A`. -/
noncomputable def fullConstraintOp (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m)) :
    UnitedPrimalSpace →L[ℝ] UnitedDualSpace :=
  prodMapL2 (firstConstraintOp m μ_A L_A i)
    (coupledBlockConstraintOp m (coupledLB μ_A L_A) (coupledBeta μ_A L_A) i)

private lemma fullConstraintOp_apply_aux (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : UnitedPrimalSpace) :
    fullConstraintOp m μ_A L_A i w =
      WithLp.toLp 2 (firstConstraintOp m μ_A L_A i w.ofLp.1,
        coupledBlockConstraintOp m (coupledLB μ_A L_A) (coupledBeta μ_A L_A) i w.ofLp.2) :=
  prodMapL2_apply _ _ w

/-- Evaluation of `fullConstraintOp` on `(x, u) ∈ UnitedPrimalSpace`. -/
theorem fullConstraintOp_apply (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m)) (w : UnitedPrimalSpace) :
    fullConstraintOp m μ_A L_A i w =
      WithLp.toLp 2 (firstConstraintOp m μ_A L_A i w.ofLp.1,
        coupledBlockConstraintOp m (coupledLB μ_A L_A) (coupledBeta μ_A L_A) i w.ofLp.2) :=
  fullConstraintOp_apply_aux m μ_A L_A i w

/-- Adjoint evaluation of `fullConstraintOp` on `(y_1, y_2) ∈ UnitedDualSpace`. -/
theorem fullConstraintOp_adjoint_apply (m : ℕ) (μ_A L_A : ℝ) (i : Fin (3 * m))
    (y : UnitedDualSpace) :
    (fullConstraintOp m μ_A L_A i).adjoint y =
      WithLp.toLp 2 ((firstConstraintOp m μ_A L_A i).adjoint y.ofLp.1,
        (coupledBlockConstraintOp m (coupledLB μ_A L_A) (coupledBeta μ_A L_A) i).adjoint
          y.ofLp.2) :=
  prodMapL2_adjoint_apply _ _ y

private lemma norm_comp_fstL_eq (T : SeqHilbert →L[ℝ] SeqHilbert) :
    ‖T.comp (WithLp.fstL 2 ℝ SeqHilbert SeqHilbert)‖ = ‖T‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦ ?_)
  · calc ‖T x.ofLp.1‖ ≤ ‖T‖ * ‖x.ofLp.1‖ := T.le_opNorm x.ofLp.1
      _ ≤ ‖T‖ * ‖x‖ := by
          refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_ (norm_nonneg x)) (norm_nonneg T)
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [WithLp.fst, WithLp.snd]
          exact le_add_of_nonneg_right (sq_nonneg _)
  · let x : ProdSeqHilbert := WithLp.toLp 2 (p, 0)
    have hx : ‖x‖ = ‖p‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [x, WithLp.fst, WithLp.snd])
    have hle := (T.comp (WithLp.fstL 2 ℝ SeqHilbert SeqHilbert)).le_opNorm x
    simpa [x, hx] using hle

/-- Exact maximum squared singular value `max_i σ_max²(\tilde{A}_i) = L_A` across all
`0 < μ_A ≤ L_A` (`1 ≤ m`). -/
theorem sup_sigmaMaxSq_fullConstraintOp {m : ℕ} (hm : 1 ≤ m) {μ_A L_A : ℝ}
    (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A) :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin (3 * m) ↦ sigmaMaxSq (fullConstraintOp m μ_A L_A i)) = L_A := by
  have hLA_pos : 0 < L_A := hμA.trans_le hμLA
  have hLB_pos := coupledLB_pos hμA hμLA
  have hβ_nn := coupledBeta_nonneg μ_A L_A
  have hLB_le := coupledLB_le_LA μ_A L_A
  have hβ_le := coupledBeta_le_LA hLA_pos.le hμLA
  let i₀ : Fin (3 * m) := ⟨0, by omega⟩
  have hi₀ : i₀.val < m := by simp [i₀]; omega
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [sigmaMaxSq_def, fullConstraintOp, norm_prodMapL2_sq]
    refine max_le ?_ ?_
    · unfold firstConstraintOp
      split_ifs with hgt
      · by_cases h1 : i.val < m
        · rw [norm_hardConstraintOp_sq_eq_of_not_middle m hμA hgt (Or.inl h1)]
        · by_cases h2 : i.val < 2 * m
          · have h0 : hardConstraintOp m μ_A L_A i = 0 := by
              ext x n; simp [hardConstraintOp_apply_middle m μ_A L_A (by omega) h2]
            rw [h0, norm_zero, zero_pow two_ne_zero]; exact hLA_pos.le
          · rw [norm_hardConstraintOp_sq_eq_of_not_middle m hμA hgt (Or.inr (by omega))]
      · rw [norm_comp_fstL_eq, norm_coupledBlockConstraintOp_sq, coupledBlockWeight_def]
        split_ifs
        · rw [Real.sq_sqrt hLA_pos.le]
        · rw [Real.sq_sqrt (by linarith)]; linarith
        · rw [Real.sq_sqrt hLA_pos.le]
    · rw [norm_coupledBlockConstraintOp_sq, coupledBlockWeight_def]
      split_ifs
      · rw [Real.sq_sqrt hLB_pos.le]; exact hLB_le
      · rw [Real.sq_sqrt hβ_nn]; exact hβ_le
      · rw [Real.sq_sqrt hLB_pos.le]; exact hLB_le
  · refine le_trans ?_ (Finset.le_sup'
      (fun i : Fin (3 * m) ↦ sigmaMaxSq (fullConstraintOp m μ_A L_A i)) (Finset.mem_univ i₀))
    rw [sigmaMaxSq_def, fullConstraintOp, norm_prodMapL2_sq]
    unfold firstConstraintOp
    split_ifs with hgt
    · rw [norm_hardConstraintOp_sq_eq_of_not_middle m hμA hgt (Or.inl hi₀)]
      exact le_max_left _ _
    · rw [norm_comp_fstL_eq, norm_coupledBlockConstraintOp_sq, coupledBlockWeight_def]
      simp only [hi₀, ↓reduceIte, Real.sq_sqrt hLA_pos.le]
      exact le_max_left _ _

/-- Average Gram operator action of `fullConstraintOp` on `UnitedDualSpace`. -/
noncomputable def avgGramFullConstraintOp (m : ℕ) (μ_A L_A : ℝ) (y : UnitedDualSpace) :
    UnitedDualSpace :=
  (1 / (3 * (m : ℝ))) •
    ∑ i : Fin (3 * m), fullConstraintOp m μ_A L_A i ((fullConstraintOp m μ_A L_A i).adjoint y)

private lemma avgGramFullConstraintOp_eq {m : ℕ} (hm : 1 ≤ m) {μ_A L_A : ℝ}
    (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A) (y : UnitedDualSpace) :
    avgGramFullConstraintOp m μ_A L_A y =
      WithLp.toLp 2
        (if (3 / 2 : ℝ) * μ_A < L_A then (hatLA μ_A L_A / 3) • tridiagOp y.ofLp.1 + μ_A • y.ofLp.1
         else μ_A • y.ofLp.1,
         μ_A • y.ofLp.2) := by
  have hm0 : 0 < m := by omega
  have hLB_pos := coupledLB_pos hμA hμLA
  have hβ_nn := coupledBeta_nonneg μ_A L_A
  have h2B := two_mul_coupledLB_add_beta μ_A L_A
  have hsnd : (1 / (3 * (m : ℝ))) •
      ∑ i : Fin (3 * m),
        coupledBlockConstraintOp m (coupledLB μ_A L_A) (coupledBeta μ_A L_A) i
          ((coupledBlockConstraintOp m (coupledLB μ_A L_A) (coupledBeta μ_A L_A) i).adjoint
            y.ofLp.2) = μ_A • y.ofLp.2 := by
    rw [avgGram_coupledBlockConstraintOp_apply hm0 hLB_pos.le hβ_nn y.ofLp.2, h2B]
    congr 1; ring
  have hfst : (1 / (3 * (m : ℝ))) •
      ∑ i : Fin (3 * m),
        firstConstraintOp m μ_A L_A i ((firstConstraintOp m μ_A L_A i).adjoint y.ofLp.1) =
      if (3 / 2 : ℝ) * μ_A < L_A then (hatLA μ_A L_A / 3) • tridiagOp y.ofLp.1 + μ_A • y.ofLp.1
      else μ_A • y.ofLp.1 := by
    unfold firstConstraintOp
    split_ifs with hgt
    · exact avgGram_hardConstraintOp_apply hm0 hμA.le hgt.le y.ofLp.1
    · have hadj : ∀ i : Fin (3 * m),
          ((coupledBlockConstraintOp m L_A (3 * μ_A - 2 * L_A) i).comp
              (WithLp.fstL 2 ℝ SeqHilbert SeqHilbert)).adjoint y.ofLp.1 =
            WithLp.toLp 2
              ((coupledBlockConstraintOp m L_A (3 * μ_A - 2 * L_A) i).adjoint y.ofLp.1, 0) :=
        fun i ↦ by
          rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, inlL2_apply]
      simp_rw [hadj, ContinuousLinearMap.comp_apply, WithLp.fstL_apply, WithLp.fst]
      rw [avgGram_coupledBlockConstraintOp_apply hm0 (hμA.trans_le hμLA).le (by linarith) y.ofLp.1]
      congr 1; ring
  unfold avgGramFullConstraintOp
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · have hproj : ((1 / (3 * (m : ℝ))) •
        ∑ i : Fin (3 * m),
          fullConstraintOp m μ_A L_A i ((fullConstraintOp m μ_A L_A i).adjoint y)).ofLp.1 =
        (1 / (3 * (m : ℝ))) •
          ∑ i : Fin (3 * m),
            firstConstraintOp m μ_A L_A i ((firstConstraintOp m μ_A L_A i).adjoint y.ofLp.1) := by
      change WithLp.fstL 2 ℝ SeqHilbert SeqHilbert ((1 / (3 * (m : ℝ))) •
          ∑ i : Fin (3 * m),
            fullConstraintOp m μ_A L_A i ((fullConstraintOp m μ_A L_A i).adjoint y)) = _
      rw [map_smul, map_sum]
      simp only [WithLp.fstL_apply, WithLp.fst, fullConstraintOp_adjoint_apply,
        fullConstraintOp_apply]
    rw [hproj, hfst]
  · have hproj : ((1 / (3 * (m : ℝ))) •
        ∑ i : Fin (3 * m),
          fullConstraintOp m μ_A L_A i ((fullConstraintOp m μ_A L_A i).adjoint y)).ofLp.2 =
        (1 / (3 * (m : ℝ))) •
          ∑ i : Fin (3 * m),
            coupledBlockConstraintOp m (coupledLB μ_A L_A) (coupledBeta μ_A L_A) i
              ((coupledBlockConstraintOp m (coupledLB μ_A L_A) (coupledBeta μ_A L_A) i).adjoint
                y.ofLp.2) := by
      change WithLp.sndL 2 ℝ SeqHilbert SeqHilbert ((1 / (3 * (m : ℝ))) •
          ∑ i : Fin (3 * m),
            fullConstraintOp m μ_A L_A i ((fullConstraintOp m μ_A L_A i).adjoint y)) = _
      rw [map_smul, map_sum]
      simp only [WithLp.sndL_apply, WithLp.snd, fullConstraintOp_adjoint_apply,
        fullConstraintOp_apply]
    rw [hproj, hsnd]

/-- Coercivity `(1 / (3m)) ∑_i ⟪\tilde{A}_i \tilde{A}_i^⊤ y, y⟫ ≥ μ_A ‖y‖²` across all
`0 < μ_A ≤ L_A` (Assumption 2 lower spectral bound). -/
theorem avgGram_fullConstraintOp_coercive {m : ℕ} (hm : 1 ≤ m) {μ_A L_A : ℝ}
    (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A) (y : UnitedDualSpace) :
    μ_A * ‖y‖ ^ 2 ≤ ⟪avgGramFullConstraintOp m μ_A L_A y, y⟫_ℝ := by
  rw [avgGramFullConstraintOp_eq hm hμA hμLA y, WithLp.prod_inner_apply,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.fst, WithLp.snd, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  split_ifs with hgt
  · simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
    have htr : 0 ≤ ⟪tridiagOp y.ofLp.1, y.ofLp.1⟫_ℝ := by
      rw [real_inner_comm]; exact inner_tridiagOp_nonneg y.ofLp.1
    have hnn : 0 ≤ (hatLA μ_A L_A / 3) * ⟪tridiagOp y.ofLp.1, y.ofLp.1⟫_ℝ :=
      mul_nonneg (by positivity) htr
    linarith
  · simp only [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    linarith

/-- Tightness of the smallest eigenvalue `μ_A` of `avgGramFullConstraintOp`: the unit vector
`y = (0, e_0)` is an exact eigenvector with eigenvalue `μ_A` across all `0 < μ_A ≤ L_A`. -/
theorem exists_avgGram_fullConstraintOp_eigenvec {m : ℕ} (hm : 1 ≤ m) {μ_A L_A : ℝ}
    (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A) :
    ∃ y : UnitedDualSpace, y ≠ 0 ∧ avgGramFullConstraintOp m μ_A L_A y = μ_A • y := by
  let y : UnitedDualSpace := WithLp.toLp 2 (0, seqBasisVec 0)
  refine ⟨y, ?_, ?_⟩
  · intro hy
    have h0 : (y.ofLp.2 : SeqHilbert) 0 = 0 := by rw [hy]; rfl
    simp [y, seqBasisVec_def] at h0
  · rw [avgGramFullConstraintOp_eq hm hμA hμLA y]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ (by simp [y]))
    simp only [y, WithLp.ofLp_smul, Prod.smul_fst, smul_zero, map_zero, add_zero, ite_self]

/-- Totalized geometric sequence `geomSeqHilbert (geomDecayRatio η)` for `η > 0` (`0` otherwise). -/
noncomputable def geomSeqOfPos (η : ℝ) : SeqHilbert :=
  if h : 0 < η then
    geomSeqHilbert (geomDecayRatio η) (by
      have hmem := geomDecayRatio_mem_Ioo h; rw [abs_of_pos hmem.1]; exact hmem.2)
  else 0

private lemma geomSeqOfPos_of_pos {η : ℝ} (hη : 0 < η) :
    geomSeqOfPos η = geomSeqHilbert (geomDecayRatio η) (by
      have hmem := geomDecayRatio_mem_Ioo hη; rw [abs_of_pos hmem.1]; exact hmem.2) := by
  simp only [geomSeqOfPos, hη, ↓reduceDIte]

private noncomputable def firstHardSol (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m)) :
    ProdSeqHilbert :=
  if (3 / 2 : ℝ) * μ_A < L_A then
    hardPrimalSol m μ_f L_f μ_A L_A (geomSeqOfPos (hardDecayParam μ_f L_f μ_A L_A)) i
  else 0

/-- Optimal primal solution `w_i^* = (x_i^*, u_i^*) ∈ UnitedPrimalSpace` of the united coupled
problem across all `0 < μ_f < L_f` and `0 < μ_A ≤ L_A`. -/
noncomputable def fullHardSol (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m)) :
    UnitedPrimalSpace :=
  WithLp.toLp 2 (firstHardSol m μ_f L_f μ_A L_A i,
    coupledBlockSol m μ_f L_f (coupledLB μ_A L_A) (coupledBeta μ_A L_A)
      (geomSeqOfPos (coupledDecayParam μ_f L_f μ_A L_A)) i)

/-- Second-block squared-error bound from `fullHardSol`. -/
theorem norm_sq_coupled_le_of_fullHardSol {m : ℕ} {μ_f L_f μ_A L_A : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A)
    (w : UnitedPrimalSpace) (i : Fin (3 * m)) :
    let hρ : |geomDecayRatio (coupledDecayParam μ_f L_f μ_A L_A)| < 1 := by
      have h := geomDecayRatio_mem_Ioo (coupledDecayParam_pos hμf hμLf hμA hμLA)
      rw [abs_of_pos h.1]; exact h.2
    ‖w.ofLp.2 - coupledBlockSol m μ_f L_f (coupledLB μ_A L_A) (coupledBeta μ_A L_A)
        (geomSeqHilbert (geomDecayRatio (coupledDecayParam μ_f L_f μ_A L_A)) hρ) i‖ ^ 2 ≤
      ‖w - fullHardSol m μ_f L_f μ_A L_A i‖ ^ 2 := by
  intro hρ
  have hηu := coupledDecayParam_pos hμf hμLf hμA hμLA
  have hnorm := WithLp.prod_norm_sq_eq_of_L2 (w - fullHardSol m μ_f L_f μ_A L_A i)
  rw [hnorm]
  simp only [WithLp.fst, WithLp.snd, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, fullHardSol,
    geomSeqOfPos_of_pos hηu]
  linarith [sq_nonneg ‖w.ofLp.1 - firstHardSol m μ_f L_f μ_A L_A i‖]

/-- First-block squared-error bound from `fullHardSol` when `(3 / 2) * μ_A < L_A`. -/
theorem norm_sq_hard_le_of_fullHardSol {m : ℕ} {μ_f L_f μ_A L_A : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f ≤ L_f) (hμA : 0 < μ_A) (hgt : (3 / 2 : ℝ) * μ_A < L_A)
    (w : UnitedPrimalSpace) (i : Fin (3 * m)) :
    let hρ : |geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A)| < 1 := by
      have hLf : 0 < L_f := hμf.trans_le hμLf
      have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
      have hηx : 0 < hardDecayParam μ_f L_f μ_A L_A := by
        rw [hardDecayParam_def, hatMuA_def]; positivity
      have h := geomDecayRatio_mem_Ioo hηx
      rw [abs_of_pos h.1]; exact h.2
    ‖w.ofLp.1 - hardPrimalSol m μ_f L_f μ_A L_A
        (geomSeqHilbert (geomDecayRatio (hardDecayParam μ_f L_f μ_A L_A)) hρ) i‖ ^ 2 ≤
      ‖w - fullHardSol m μ_f L_f μ_A L_A i‖ ^ 2 := by
  intro hρ
  have hLf : 0 < L_f := hμf.trans_le hμLf
  have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
  have hηx : 0 < hardDecayParam μ_f L_f μ_A L_A := by
    rw [hardDecayParam_def, hatMuA_def]; positivity
  have hnorm := WithLp.prod_norm_sq_eq_of_L2 (w - fullHardSol m μ_f L_f μ_A L_A i)
  rw [hnorm]
  simp only [WithLp.fst, WithLp.snd, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, fullHardSol,
    firstHardSol, hgt, ↓reduceIte, geomSeqOfPos_of_pos hηx]
  linarith [sq_nonneg ‖w.ofLp.2 -
    coupledBlockSol m μ_f L_f (coupledLB μ_A L_A) (coupledBeta μ_A L_A)
      (geomSeqOfPos (coupledDecayParam μ_f L_f μ_A L_A)) i‖]

/-- Coupled primal feasibility `∑_{i=1}^{3m} \tilde{A}_i w_i^* = 0` of `fullHardSol`. -/
theorem sum_fullConstraintOp_fullHardSol (m : ℕ) {μ_f L_f μ_A L_A : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A) :
    ∑ i : Fin (3 * m), fullConstraintOp m μ_A L_A i (fullHardSol m μ_f L_f μ_A L_A i) = 0 := by
  have hLf : 0 < L_f := hμf.trans hμLf
  have hLB_pos := coupledLB_pos hμA hμLA
  have hβ_nn := coupledBeta_nonneg μ_A L_A
  have hηu_pos := coupledDecayParam_pos hμf hμLf hμA hμLA
  have hηu_eq : (2 * coupledLB μ_A L_A + coupledBeta μ_A L_A) * μ_f /
      (coupledLB μ_A L_A * (L_f - μ_f)) = coupledDecayParam μ_f L_f μ_A L_A := by
    rw [two_mul_coupledLB_add_beta]; rfl
  have hzu : tridiagOp (geomSeqOfPos (coupledDecayParam μ_f L_f μ_A L_A)) +
      (2 * ((2 * coupledLB μ_A L_A + coupledBeta μ_A L_A) * μ_f /
        (coupledLB μ_A L_A * (L_f - μ_f)))) •
        geomSeqOfPos (coupledDecayParam μ_f L_f μ_A L_A) = lp.single 2 0 1 := by
    rw [hηu_eq, geomSeqOfPos_of_pos hηu_pos]
    exact tridiagQuadObj_stationarity hηu_pos
  have hsnd := sum_coupledBlockConstraintOp_coupledBlockSol m hμf hμLf hLB_pos hβ_nn hzu
  have hfst : ∑ i : Fin (3 * m), firstConstraintOp m μ_A L_A i (firstHardSol m μ_f L_f μ_A L_A i) =
      0 := by
    unfold firstConstraintOp firstHardSol
    split_ifs with hgt
    · have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
      have hηx_pos : 0 < hardDecayParam μ_f L_f μ_A L_A := by
        rw [hardDecayParam_def, hatMuA_def]; positivity
      have hzx : tridiagOp (geomSeqOfPos (hardDecayParam μ_f L_f μ_A L_A)) +
          (2 * (hatMuA μ_A * μ_f / (hatLA μ_A L_A * L_f))) •
            geomSeqOfPos (hardDecayParam μ_f L_f μ_A L_A) = lp.single 2 0 1 := by
        rw [← hardDecayParam_def, geomSeqOfPos_of_pos hηx_pos]
        exact tridiagQuadObj_stationarity hηx_pos
      exact sum_hardConstraintOp_hardPrimalSol m hμf.ne' hLf.ne' hμA.le hgt hzx
    · simp
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change WithLp.fstL 2 ℝ SeqHilbert SeqHilbert
        (∑ i : Fin (3 * m), fullConstraintOp m μ_A L_A i (fullHardSol m μ_f L_f μ_A L_A i)) = 0
    rw [map_sum]
    simpa only [WithLp.fstL_apply, WithLp.fst, fullConstraintOp_apply, fullHardSol] using hfst
  · change WithLp.sndL 2 ℝ SeqHilbert SeqHilbert
        (∑ i : Fin (3 * m), fullConstraintOp m μ_A L_A i (fullHardSol m μ_f L_f μ_A L_A i)) = 0
    rw [map_sum]
    simpa only [WithLp.sndL_apply, WithLp.snd, fullConstraintOp_apply, fullHardSol] using hsnd

/-- Global constrained optimality of `fullHardSol` for the united coupled problem across all
`0 < μ_f < L_f` and `0 < μ_A ≤ L_A`. -/
theorem isMinOn_fullHardSol (m : ℕ) {μ_f L_f μ_A L_A : ℝ}
    (hμf : 0 < μ_f) (hμLf : μ_f < L_f) (hμA : 0 < μ_A) (hμLA : μ_A ≤ L_A) :
    IsMinOn
      (fun w : Fin (3 * m) → UnitedPrimalSpace ↦
        ∑ i : Fin (3 * m), fullHardObj m μ_f L_f μ_A L_A i (w i))
      {w : Fin (3 * m) → UnitedPrimalSpace |
        ∑ i : Fin (3 * m), fullConstraintOp m μ_A L_A i (w i) = 0}
      (fullHardSol m μ_f L_f μ_A L_A) := by
  intro w hw; rw [Set.mem_ofPred_eq] at hw ⊢
  have hLf : 0 < L_f := hμf.trans hμLf
  have hLB_pos := coupledLB_pos hμA hμLA
  have hβ_nn := coupledBeta_nonneg μ_A L_A
  have hηu_pos := coupledDecayParam_pos hμf hμLf hμA hμLA
  have hηu_eq : (2 * coupledLB μ_A L_A + coupledBeta μ_A L_A) * μ_f /
      (coupledLB μ_A L_A * (L_f - μ_f)) = coupledDecayParam μ_f L_f μ_A L_A := by
    rw [two_mul_coupledLB_add_beta]; rfl
  have hzu : tridiagOp (geomSeqOfPos (coupledDecayParam μ_f L_f μ_A L_A)) +
      (2 * ((2 * coupledLB μ_A L_A + coupledBeta μ_A L_A) * μ_f /
        (coupledLB μ_A L_A * (L_f - μ_f)))) •
        geomSeqOfPos (coupledDecayParam μ_f L_f μ_A L_A) = lp.single 2 0 1 := by
    rw [hηu_eq, geomSeqOfPos_of_pos hηu_pos]
    exact tridiagQuadObj_stationarity hηu_pos
  have hw1 : ∑ i : Fin (3 * m), firstConstraintOp m μ_A L_A i (w i).ofLp.1 = 0 := by
    have h1 := congr_arg (WithLp.fstL 2 ℝ SeqHilbert SeqHilbert) hw
    rw [map_sum, map_zero] at h1
    simpa [fullConstraintOp_apply] using h1
  have hw2 : ∑ i : Fin (3 * m),
      coupledBlockConstraintOp m (coupledLB μ_A L_A) (coupledBeta μ_A L_A) i (w i).ofLp.2 = 0 := by
    have h2 := congr_arg (WithLp.sndL 2 ℝ SeqHilbert SeqHilbert) hw
    rw [map_sum, map_zero] at h2
    simpa [fullConstraintOp_apply] using h2
  have hmin_u : ∑ i : Fin (3 * m),
      coupledBlockObj m μ_f L_f (coupledLB μ_A L_A) i
        (coupledBlockSol m μ_f L_f (coupledLB μ_A L_A) (coupledBeta μ_A L_A)
          (geomSeqOfPos (coupledDecayParam μ_f L_f μ_A L_A)) i) ≤
      ∑ i : Fin (3 * m), coupledBlockObj m μ_f L_f (coupledLB μ_A L_A) i (w i).ofLp.2 :=
    isMinOn_coupledBlockSol m hμf hμLf hLB_pos hβ_nn hzu hw2
  have hmin_x : ∑ i : Fin (3 * m),
      hardPrimalObj μ_f L_f (firstBlockShift m μ_f μ_A L_A i)
        (firstHardSol m μ_f L_f μ_A L_A i) ≤
      ∑ i : Fin (3 * m),
        hardPrimalObj μ_f L_f (firstBlockShift m μ_f μ_A L_A i) (w i).ofLp.1 := by
    unfold firstBlockShift firstHardSol
    split_ifs with hgt
    · have hhatL : 0 < hatLA μ_A L_A := by rw [hatLA_def]; linarith
      have hηx_pos : 0 < hardDecayParam μ_f L_f μ_A L_A := by
        rw [hardDecayParam_def, hatMuA_def]; positivity
      have hzx : tridiagOp (geomSeqOfPos (hardDecayParam μ_f L_f μ_A L_A)) +
          (2 * (hatMuA μ_A * μ_f / (hatLA μ_A L_A * L_f))) •
            geomSeqOfPos (hardDecayParam μ_f L_f μ_A L_A) = lp.single 2 0 1 := by
        rw [← hardDecayParam_def, geomSeqOfPos_of_pos hηx_pos]
        exact tridiagQuadObj_stationarity hηx_pos
      have hw1' : ∑ i : Fin (3 * m), hardConstraintOp m μ_A L_A i (w i).ofLp.1 = 0 := by
        simpa [firstConstraintOp, hgt] using hw1
      exact isMinOn_hardPrimalSol m hμf hLf hμA.le hgt hzx hw1'
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hardPrimalObj_def, hardPrimalObj_def]
      simp only [lp.single_zero, add_zero, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  simp_rw [fullHardObj_def, fullHardSol, Finset.sum_add_distrib]
  exact add_le_add hmin_x hmin_u

/-- Full dual-friendly decentralized oracle specification (`{∇ \tilde{f}_i, ∇ \tilde{f}_i^*}` in
`.grad` rounds, `\tilde{A}_i^⊤` and `\tilde{A}_i` in `.matMul` rounds, `\tilde{b}_i = 0`) matching
Section 5.2 (`main.tex:609-611`). -/
noncomputable def fullDualFriendlyOracleSpec (m : ℕ) (μ_f L_f μ_A L_A : ℝ) :
    FirstOrderOracleSpec (3 * m) UnitedPrimalSpace UnitedDualSpace where
  gradSet i w :=
    {fullHardGrad m μ_f L_f μ_A L_A i w, fullHardConjGrad m μ_f L_f μ_A L_A i w}
  matMulPrimal i y := (fullConstraintOp m μ_A L_A i).adjoint y
  matMulDual i w := fullConstraintOp m μ_A L_A i w
  b _ := 0

private lemma fullDualFriendlyOracleSpec_gradSet_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ)
    (i : Fin (3 * m)) (w : UnitedPrimalSpace) :
    (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A).gradSet i w =
      {fullHardGrad m μ_f L_f μ_A L_A i w, fullHardConjGrad m μ_f L_f μ_A L_A i w} := rfl

@[simp, grind =]
theorem fullDualFriendlyOracleSpec_gradSet (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : UnitedPrimalSpace) :
    (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A).gradSet i w =
      {fullHardGrad m μ_f L_f μ_A L_A i w, fullHardConjGrad m μ_f L_f μ_A L_A i w} :=
  fullDualFriendlyOracleSpec_gradSet_aux m μ_f L_f μ_A L_A i w

private lemma fullDualFriendlyOracleSpec_matMulPrimal_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ)
    (i : Fin (3 * m)) (y : UnitedDualSpace) :
    (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A).matMulPrimal i y =
      (fullConstraintOp m μ_A L_A i).adjoint y := rfl

@[simp, grind =]
theorem fullDualFriendlyOracleSpec_matMulPrimal (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (y : UnitedDualSpace) :
    (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A).matMulPrimal i y =
      (fullConstraintOp m μ_A L_A i).adjoint y :=
  fullDualFriendlyOracleSpec_matMulPrimal_aux m μ_f L_f μ_A L_A i y

private lemma fullDualFriendlyOracleSpec_matMulDual_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ)
    (i : Fin (3 * m)) (w : UnitedPrimalSpace) :
    (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A).matMulDual i w =
      fullConstraintOp m μ_A L_A i w := rfl

@[simp, grind =]
theorem fullDualFriendlyOracleSpec_matMulDual (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m))
    (w : UnitedPrimalSpace) :
    (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A).matMulDual i w =
      fullConstraintOp m μ_A L_A i w :=
  fullDualFriendlyOracleSpec_matMulDual_aux m μ_f L_f μ_A L_A i w

private lemma fullDualFriendlyOracleSpec_b_aux (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m)) :
    (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A).b i = 0 := rfl

@[simp, grind =]
theorem fullDualFriendlyOracleSpec_b (m : ℕ) (μ_f L_f μ_A L_A : ℝ) (i : Fin (3 * m)) :
    (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A).b i = 0 :=
  fullDualFriendlyOracleSpec_b_aux m μ_f L_f μ_A L_A i

/-! ### 2. Subspace Projections and Prefix Support Propagation Under Dual-Friendly Oracles -/

private noncomputable def sndPrimalSubspace (S : Submodule ℝ SeqHilbert) :
    Submodule ℝ UnitedPrimalSpace :=
  S.comap (WithLp.sndL 2 ℝ ProdSeqHilbert SeqHilbert).toLinearMap

private noncomputable def sndDualSubspace (S : Submodule ℝ SeqHilbert) :
    Submodule ℝ UnitedDualSpace :=
  S.comap (WithLp.sndL 2 ℝ SeqHilbert SeqHilbert).toLinearMap

private lemma sndPrimalSubspace_mono {S₁ S₂ : Submodule ℝ SeqHilbert} (h : S₁ ≤ S₂) :
    sndPrimalSubspace S₁ ≤ sndPrimalSubspace S₂ := Submodule.comap_mono h

private lemma sndDualSubspace_mono {S₁ S₂ : Submodule ℝ SeqHilbert} (h : S₁ ≤ S₂) :
    sndDualSubspace S₁ ≤ sndDualSubspace S₂ := Submodule.comap_mono h

private lemma coupledGradStep_le_succ (m : ℕ) (i : Fin (3 * m)) (s : ℕ) :
    (if i.val < m then max s 1 + (1 - (max s 1) % 2)
     else if i.val < 2 * m then s else s + s % 2) ≤ s + 1 := by
  split_ifs <;> omega

private theorem mem_snd_le_gradRoundCount {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    (μ_f L_f μ_A L_A : ℝ) (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin (3 * m)) :
    localMem G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A) sched k i ≤
        sndPrimalSubspace (seqPrefixSubspace (gradRoundCount sched k)) ∧
      sharedMem G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A) sched k i ≤
        sndDualSubspace (seqPrefixSubspace (gradRoundCount sched k)) := by
  set spec := fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases hsched : sched k
    · have hg : gradRoundCount sched (k + 1) = gradRoundCount sched k + 1 := by simp [hsched]
      rw [localMem_succ_grad G spec hsched i, sharedMem_succ_grad G spec hsched i, hg]
      refine ⟨Submodule.span_le.mpr ?_,
        (ih i).2.trans (sndDualSubspace_mono (seqPrefixSubspace_mono (Nat.le_succ _)))⟩
      rintro w (hw | hw)
      · exact sndPrimalSubspace_mono (seqPrefixSubspace_mono (Nat.le_succ _)) ((ih i).1 hw)
      · rw [Set.mem_iUnion₂] at hw
        obtain ⟨v, hv, hv_grad⟩ := hw
        have hv2 : v.ofLp.2 ∈ seqPrefixSubspace (gradRoundCount sched k) := (ih i).1 hv
        have hstep := coupledBlockGrad_and_conjGrad_mem_prefix μ_f L_f (coupledLB μ_A L_A) i
          (gradRoundCount sched k) hv2
        have hle := coupledGradStep_le_succ m i (gradRoundCount sched k)
        rcases hv_grad with rfl | rfl
        · exact seqPrefixSubspace_mono hle hstep.1
        · exact seqPrefixSubspace_mono hle hstep.2
    · have hg : gradRoundCount sched (k + 1) = gradRoundCount sched k := by simp [hsched]
      rw [localMem_succ_matMul G spec hsched i, sharedMem_succ_matMul G spec hsched i, hg]
      refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
      · rintro w (hw | rfl | ⟨y, hy, rfl⟩)
        · exact (ih i).1 hw
        · simp [spec]
        · have hy2 : y.ofLp.2 ∈ seqPrefixSubspace (gradRoundCount sched k) := (ih i).2 hy
          change ((fullConstraintOp m μ_A L_A i).adjoint y).ofLp.2 ∈
            seqPrefixSubspace (gradRoundCount sched k)
          rw [fullConstraintOp_adjoint_apply]
          simp only [coupledBlockConstraintOp_adjoint_apply]
          exact Submodule.smul_mem _ _ hy2
      · rintro y (hy | rfl | ⟨w, hw, rfl⟩)
        · exact (ih i).2 hy
        · simp [spec]
        · have hw2 : w.ofLp.2 ∈ seqPrefixSubspace (gradRoundCount sched k) := (ih i).1 hw
          change (fullConstraintOp m μ_A L_A i w).ofLp.2 ∈
            seqPrefixSubspace (gradRoundCount sched k)
          rw [fullConstraintOp_apply]
          simp only [coupledBlockConstraintOp_apply]
          exact Submodule.smul_mem _ _ hw2
    · have hg : gradRoundCount sched (k + 1) = gradRoundCount sched k := by simp [hsched]
      rw [localMem_succ_comm G spec hsched i, sharedMem_succ_comm G spec hsched i, hg]
      exact ⟨(ih i).1, iSup₂_le fun j _ ↦ (ih j).2⟩

/-- Coordinate vanishing on the coupled `u`-block after `r_f = gradRoundCount` gradient rounds on
any `3 * m`-vertex graph, even under full `{∇ \tilde{f}_i, ∇ \tilde{f}_i^*}` access. -/
theorem iterate_snd_eq_zero_of_gradRoundCount_le {m : ℕ} {G : SimpleGraph (Fin (3 * m))}
    {μ_f L_f μ_A L_A : ℝ}
    (alg : FirstOrderDecentralizedAlg (3 * m) G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A))
    (k : ℕ) (i : Fin (3 * m)) {l : ℕ} (hl : gradRoundCount alg.sched k ≤ l) :
    (alg.iterate k i).ofLp.2 l = 0 := by
  have hmem : (alg.iterate k i).ofLp.2 ∈ seqPrefixSubspace (gradRoundCount alg.sched k) :=
    (mem_snd_le_gradRoundCount G μ_f L_f μ_A L_A alg.sched k i).1 (alg.adapted k i)
  exact mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem l hl

private def matMulLocalBound (m r : ℕ) (i : Fin (3 * m)) : ℕ :=
  if i.val < m then r + (1 - r % 2)
  else if i.val < 2 * m then r
  else r + r % 2

private theorem mem_snd_le_matMulBound {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    (μ_f L_f μ_A L_A : ℝ) (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin (3 * m)) :
    localMem G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A) sched k i ≤
        sndPrimalSubspace (seqPrefixSubspace (matMulLocalBound m (matMulRoundCount sched k) i)) ∧
      sharedMem G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A) sched k i ≤
        sndDualSubspace (seqPrefixSubspace (matMulRoundCount sched k)) := by
  set spec := fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    set r := matMulRoundCount sched k
    cases hsched : sched k
    · have hmm : matMulRoundCount sched (k + 1) = r := by simp [r, hsched]
      rw [localMem_succ_grad G spec hsched i, sharedMem_succ_grad G spec hsched i, hmm]
      refine ⟨Submodule.span_le.mpr ?_, (ih i).2⟩
      rintro w (hw | hw)
      · exact (ih i).1 hw
      · rw [Set.mem_iUnion₂] at hw
        obtain ⟨v, hv, hv_grad⟩ := hw
        have hv2 : v.ofLp.2 ∈ seqPrefixSubspace (matMulLocalBound m r i) := (ih i).1 hv
        have hstep := coupledBlockGrad_and_conjGrad_mem_prefix μ_f L_f (coupledLB μ_A L_A) i
          (matMulLocalBound m r i) hv2
        have hstab : (if i.val < m then
            max (matMulLocalBound m r i) 1 + (1 - (max (matMulLocalBound m r i) 1) % 2)
          else if i.val < 2 * m then matMulLocalBound m r i
          else matMulLocalBound m r i + (matMulLocalBound m r i) % 2) ≤ matMulLocalBound m r i := by
          unfold matMulLocalBound; split_ifs <;> omega
        rcases hv_grad with rfl | rfl
        · exact seqPrefixSubspace_mono hstab hstep.1
        · exact seqPrefixSubspace_mono hstab hstep.2
    · have hmm : matMulRoundCount sched (k + 1) = r + 1 := by simp [r, hsched]
      rw [localMem_succ_matMul G spec hsched i, sharedMem_succ_matMul G spec hsched i, hmm]
      have hloc_mono : matMulLocalBound m r i ≤ matMulLocalBound m (r + 1) i := by
        unfold matMulLocalBound; split_ifs <;> omega
      have hr_le_loc : r ≤ matMulLocalBound m (r + 1) i := by
        unfold matMulLocalBound; split_ifs <;> omega
      have hloc_le_succ : matMulLocalBound m r i ≤ r + 1 := by
        unfold matMulLocalBound; split_ifs <;> omega
      refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
      · rintro w (hw | rfl | ⟨y, hy, rfl⟩)
        · exact sndPrimalSubspace_mono (seqPrefixSubspace_mono hloc_mono) ((ih i).1 hw)
        · simp [spec]
        · have hy2 : y.ofLp.2 ∈ seqPrefixSubspace r := (ih i).2 hy
          change ((fullConstraintOp m μ_A L_A i).adjoint y).ofLp.2 ∈
            seqPrefixSubspace (matMulLocalBound m (r + 1) i)
          rw [fullConstraintOp_adjoint_apply]
          simp only [coupledBlockConstraintOp_adjoint_apply]
          exact seqPrefixSubspace_mono hr_le_loc (Submodule.smul_mem _ _ hy2)
      · rintro y (hy | rfl | ⟨w, hw, rfl⟩)
        · exact sndDualSubspace_mono (seqPrefixSubspace_mono (Nat.le_succ _)) ((ih i).2 hy)
        · simp [spec]
        · have hw2 : w.ofLp.2 ∈ seqPrefixSubspace (matMulLocalBound m r i) := (ih i).1 hw
          change (fullConstraintOp m μ_A L_A i w).ofLp.2 ∈ seqPrefixSubspace (r + 1)
          rw [fullConstraintOp_apply]
          simp only [coupledBlockConstraintOp_apply]
          exact seqPrefixSubspace_mono hloc_le_succ (Submodule.smul_mem _ _ hw2)
    · have hmm : matMulRoundCount sched (k + 1) = r := by simp [r, hsched]
      rw [localMem_succ_comm G spec hsched i, sharedMem_succ_comm G spec hsched i, hmm]
      exact ⟨(ih i).1, iSup₂_le fun j _ ↦ (ih j).2⟩

/-- Coordinate vanishing on the coupled `u`-block after `r_mm = matMulRoundCount` matrix
multiplications on any `3 * m`-vertex graph (`l ≥ 1 + r_mm`). -/
theorem iterate_snd_eq_zero_of_one_add_matMul_le {m : ℕ} {G : SimpleGraph (Fin (3 * m))}
    {μ_f L_f μ_A L_A : ℝ}
    (alg : FirstOrderDecentralizedAlg (3 * m) G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A))
    (k : ℕ) (i : Fin (3 * m)) {l : ℕ} (hl : 1 + matMulRoundCount alg.sched k ≤ l) :
    (alg.iterate k i).ofLp.2 l = 0 := by
  have hmem : (alg.iterate k i).ofLp.2 ∈
      seqPrefixSubspace (matMulLocalBound m (matMulRoundCount alg.sched k) i) :=
    (mem_snd_le_matMulBound G μ_f L_f μ_A L_A alg.sched k i).1 (alg.adapted k i)
  have hle : matMulLocalBound m (matMulRoundCount alg.sched k) i ≤ l := by
    unfold matMulLocalBound; split_ifs <;> omega
  exact mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem l hle

private theorem mem_snd_le_waveFrontBound {m : ℕ} (μ_f L_f μ_A L_A : ℝ)
    (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin (3 * m)) :
    let G := SimpleGraph.pathGraph (3 * m)
    localMem G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A) sched k i ≤
        sndPrimalSubspace (seqPrefixSubspace (waveFrontBound m (commRoundCount sched k) i.val)) ∧
      sharedMem G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A) sched k i ≤
        sndDualSubspace (seqPrefixSubspace (waveFrontBound m (commRoundCount sched k) i.val)) := by
  dsimp only
  set G := SimpleGraph.pathGraph (3 * m)
  set spec := fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    set q := commRoundCount sched k
    cases hsched : sched k
    · have hcomm : commRoundCount sched (k + 1) = q := by simp [q, hsched]
      rw [localMem_succ_grad G spec hsched i, sharedMem_succ_grad G spec hsched i, hcomm]
      refine ⟨Submodule.span_le.mpr ?_, (ih i).2⟩
      rintro w (hw | hw)
      · exact (ih i).1 hw
      · rw [Set.mem_iUnion₂] at hw
        obtain ⟨v, hv, hv_grad⟩ := hw
        have hv2 : v.ofLp.2 ∈ seqPrefixSubspace (waveFrontBound m q i.val) := (ih i).1 hv
        have hstep := coupledBlockGrad_and_conjGrad_mem_prefix μ_f L_f (coupledLB μ_A L_A) i
          (waveFrontBound m q i.val) hv2
        have hstab : (if i.val < m then
            max (waveFrontBound m q i.val) 1 + (1 - (max (waveFrontBound m q i.val) 1) % 2)
          else if i.val < 2 * m then waveFrontBound m q i.val
          else waveFrontBound m q i.val + (waveFrontBound m q i.val) % 2) ≤
            waveFrontBound m q i.val := by
          have h1 := waveFrontBound_ge_one m q i.val
          split_ifs with hi1 hi2
          · have hodd := waveFrontBound_odd_groupOne m q i.val hi1; omega
          · omega
          · have heven := waveFrontBound_even_groupThree m q i.val (by omega); omega
        rcases hv_grad with rfl | rfl
        · exact seqPrefixSubspace_mono hstab hstep.1
        · exact seqPrefixSubspace_mono hstab hstep.2
    · have hcomm : commRoundCount sched (k + 1) = q := by simp [q, hsched]
      rw [localMem_succ_matMul G spec hsched i, sharedMem_succ_matMul G spec hsched i, hcomm]
      refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
      · rintro w (hw | rfl | ⟨y, hy, rfl⟩)
        · exact (ih i).1 hw
        · simp [spec]
        · have hy2 : y.ofLp.2 ∈ seqPrefixSubspace (waveFrontBound m q i.val) := (ih i).2 hy
          change ((fullConstraintOp m μ_A L_A i).adjoint y).ofLp.2 ∈
            seqPrefixSubspace (waveFrontBound m q i.val)
          rw [fullConstraintOp_adjoint_apply]
          simp only [coupledBlockConstraintOp_adjoint_apply]
          exact Submodule.smul_mem _ _ hy2
      · rintro y (hy | rfl | ⟨w, hw, rfl⟩)
        · exact (ih i).2 hy
        · simp [spec]
        · have hw2 : w.ofLp.2 ∈ seqPrefixSubspace (waveFrontBound m q i.val) := (ih i).1 hw
          change (fullConstraintOp m μ_A L_A i w).ofLp.2 ∈
            seqPrefixSubspace (waveFrontBound m q i.val)
          rw [fullConstraintOp_apply]
          simp only [coupledBlockConstraintOp_apply]
          exact Submodule.smul_mem _ _ hw2
    · have hcomm : commRoundCount sched (k + 1) = q + 1 := by simp [q, hsched]
      rw [localMem_succ_comm G spec hsched i, sharedMem_succ_comm G spec hsched i, hcomm]
      have hself := waveFrontBound_comm_step m q i.val i.val (by omega)
      refine ⟨(ih i).1.trans (sndPrimalSubspace_mono (seqPrefixSubspace_mono hself)),
        iSup₂_le fun j hj ↦ ?_⟩
      have hij : i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
        rcases Set.mem_insert_iff.mp hj with rfl | hadj
        · omega
        · rw [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj] at hadj; omega
      exact (ih j).2.trans (sndDualSubspace_mono
        (seqPrefixSubspace_mono (waveFrontBound_comm_step m q i.val j.val hij)))

/-- Path-graph communication coordinate vanishing on the coupled `u`-block
(`l ≥ 2 + commRoundCount / (m + 1)`). -/
theorem iterate_snd_eq_zero_of_two_add_comm_div_le {m : ℕ} {μ_f L_f μ_A L_A : ℝ}
    (alg : FirstOrderDecentralizedAlg (3 * m) (SimpleGraph.pathGraph (3 * m))
      (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A))
    (k : ℕ) (i : Fin (3 * m)) {l : ℕ}
    (hl : 2 + commRoundCount alg.sched k / (m + 1) ≤ l) :
    (alg.iterate k i).ofLp.2 l = 0 := by
  have hmem : (alg.iterate k i).ofLp.2 ∈
      seqPrefixSubspace (waveFrontBound m (commRoundCount alg.sched k) i.val) :=
    (mem_snd_le_waveFrontBound μ_f L_f μ_A L_A alg.sched k i).1 (alg.adapted k i)
  have hle := (waveFrontBound_le_two_add_div m (commRoundCount alg.sched k) i.val).trans hl
  exact mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem l hle

private def anyGraphSndWave (m q : ℕ) (i : Fin (3 * m)) : ℕ :=
  if i.val < m then 1 + 2 * q else 2 + 2 * q

private theorem mem_snd_le_anyGraphWave {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    (μ_f L_f μ_A L_A : ℝ) (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin (3 * m)) :
    localMem G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A) sched k i ≤
        sndPrimalSubspace (seqPrefixSubspace (anyGraphSndWave m (commRoundCount sched k) i)) ∧
      sharedMem G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A) sched k i ≤
        sndDualSubspace (seqPrefixSubspace (anyGraphSndWave m (commRoundCount sched k) i)) := by
  set spec := fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    set q := commRoundCount sched k
    cases hsched : sched k
    · have hcomm : commRoundCount sched (k + 1) = q := by simp [q, hsched]
      rw [localMem_succ_grad G spec hsched i, sharedMem_succ_grad G spec hsched i, hcomm]
      refine ⟨Submodule.span_le.mpr ?_, (ih i).2⟩
      rintro w (hw | hw)
      · exact (ih i).1 hw
      · rw [Set.mem_iUnion₂] at hw
        obtain ⟨v, hv, hv_grad⟩ := hw
        have hv2 : v.ofLp.2 ∈ seqPrefixSubspace (anyGraphSndWave m q i) := (ih i).1 hv
        have hstep := coupledBlockGrad_and_conjGrad_mem_prefix μ_f L_f (coupledLB μ_A L_A) i
          (anyGraphSndWave m q i) hv2
        have hstab : (if i.val < m then
            max (anyGraphSndWave m q i) 1 + (1 - (max (anyGraphSndWave m q i) 1) % 2)
          else if i.val < 2 * m then anyGraphSndWave m q i
          else anyGraphSndWave m q i + (anyGraphSndWave m q i) % 2) ≤ anyGraphSndWave m q i := by
          unfold anyGraphSndWave; split_ifs <;> omega
        rcases hv_grad with rfl | rfl
        · exact seqPrefixSubspace_mono hstab hstep.1
        · exact seqPrefixSubspace_mono hstab hstep.2
    · have hcomm : commRoundCount sched (k + 1) = q := by simp [q, hsched]
      rw [localMem_succ_matMul G spec hsched i, sharedMem_succ_matMul G spec hsched i, hcomm]
      refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
      · rintro w (hw | rfl | ⟨y, hy, rfl⟩)
        · exact (ih i).1 hw
        · simp [spec]
        · have hy2 : y.ofLp.2 ∈ seqPrefixSubspace (anyGraphSndWave m q i) := (ih i).2 hy
          change ((fullConstraintOp m μ_A L_A i).adjoint y).ofLp.2 ∈
            seqPrefixSubspace (anyGraphSndWave m q i)
          rw [fullConstraintOp_adjoint_apply]
          simp only [coupledBlockConstraintOp_adjoint_apply]
          exact Submodule.smul_mem _ _ hy2
      · rintro y (hy | rfl | ⟨w, hw, rfl⟩)
        · exact (ih i).2 hy
        · simp [spec]
        · have hw2 : w.ofLp.2 ∈ seqPrefixSubspace (anyGraphSndWave m q i) := (ih i).1 hw
          change (fullConstraintOp m μ_A L_A i w).ofLp.2 ∈
            seqPrefixSubspace (anyGraphSndWave m q i)
          rw [fullConstraintOp_apply]
          simp only [coupledBlockConstraintOp_apply]
          exact Submodule.smul_mem _ _ hw2
    · have hcomm : commRoundCount sched (k + 1) = q + 1 := by simp [q, hsched]
      rw [localMem_succ_comm G spec hsched i, sharedMem_succ_comm G spec hsched i, hcomm]
      have hself : anyGraphSndWave m q i ≤ anyGraphSndWave m (q + 1) i := by
        unfold anyGraphSndWave; split_ifs <;> omega
      refine ⟨(ih i).1.trans (sndPrimalSubspace_mono (seqPrefixSubspace_mono hself)),
        iSup₂_le fun j _ ↦ ?_⟩
      have hstep : anyGraphSndWave m q j ≤ anyGraphSndWave m (q + 1) i := by
        unfold anyGraphSndWave; split_ifs <;> omega
      exact (ih j).2.trans (sndDualSubspace_mono (seqPrefixSubspace_mono hstep))

/-- General-graph communication coordinate vanishing on group `V_1` for the coupled `u`-block
(`l ≥ 1 + 2 * commRoundCount`). -/
theorem iterate_snd_eq_zero_of_one_add_two_mul_comm_le {m : ℕ} {G : SimpleGraph (Fin (3 * m))}
    {μ_f L_f μ_A L_A : ℝ}
    (alg : FirstOrderDecentralizedAlg (3 * m) G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A))
    (k : ℕ) {i : Fin (3 * m)} (hi : i.val < m) {l : ℕ}
    (hl : 1 + 2 * commRoundCount alg.sched k ≤ l) :
    (alg.iterate k i).ofLp.2 l = 0 := by
  have hmem : (alg.iterate k i).ofLp.2 ∈
      seqPrefixSubspace (anyGraphSndWave m (commRoundCount alg.sched k) i) :=
    (mem_snd_le_anyGraphWave G μ_f L_f μ_A L_A alg.sched k i).1 (alg.adapted k i)
  have hle : anyGraphSndWave m (commRoundCount alg.sched k) i ≤ l := by
    simp [anyGraphSndWave, hi, hl]
  exact mem_seqPrefixSubspace_iff_eq_zero_of_le.mp hmem l hle

private theorem mem_fst_le_hardOracle {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    {μ_f L_f μ_A L_A : ℝ} (hgt : (3 / 2 : ℝ) * μ_A < L_A)
    (sched : ℕ → DecentralizedRound) (k : ℕ) (i : Fin (3 * m)) :
    localMem G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A) sched k i ≤
        (localMem G (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A) sched k i).comap
          (WithLp.fstL 2 ℝ ProdSeqHilbert SeqHilbert).toLinearMap ∧
      sharedMem G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A) sched k i ≤
        (sharedMem G (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A) sched k i).comap
          (WithLp.fstL 2 ℝ SeqHilbert SeqHilbert).toLinearMap := by
  set fullSpec := fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A
  set hardSpec := hardFirstOrderOracleSpec m μ_f L_f μ_A L_A
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases hsched : sched k
    · rw [localMem_succ_grad G fullSpec hsched i, sharedMem_succ_grad G fullSpec hsched i,
        localMem_succ_grad G hardSpec hsched i, sharedMem_succ_grad G hardSpec hsched i]
      refine ⟨Submodule.span_le.mpr ?_, (ih i).2⟩
      rintro w (hw | hw)
      · exact Submodule.subset_span (Or.inl ((ih i).1 hw))
      · rw [Set.mem_iUnion₂] at hw
        obtain ⟨v, hv, hv_grad⟩ := hw
        have hv1 : v.ofLp.1 ∈ localMem G hardSpec sched k i := (ih i).1 hv
        rcases hv_grad with rfl | rfl
        · refine Submodule.subset_span (Or.inr (Set.mem_iUnion₂.mpr ⟨v.ofLp.1, hv1, ?_⟩))
          simp [hardSpec, fullHardGrad_def, firstBlockShift, hgt]
        · refine Submodule.subset_span (Or.inr (Set.mem_iUnion₂.mpr ⟨v.ofLp.1, hv1, ?_⟩))
          simp [hardSpec, fullHardConjGrad_def, firstBlockShift, hgt]
    · rw [localMem_succ_matMul G fullSpec hsched i, sharedMem_succ_matMul G fullSpec hsched i,
        localMem_succ_matMul G hardSpec hsched i, sharedMem_succ_matMul G hardSpec hsched i]
      refine ⟨Submodule.span_le.mpr ?_, Submodule.span_le.mpr ?_⟩
      · rintro w (hw | rfl | ⟨y, hy, rfl⟩)
        · exact Submodule.subset_span (Or.inl ((ih i).1 hw))
        · simp [fullSpec]
        · refine Submodule.subset_span (Or.inr (Or.inr ⟨y.ofLp.1, (ih i).2 hy, ?_⟩))
          simp [fullSpec, hardSpec, fullConstraintOp_adjoint_apply, firstConstraintOp, hgt]
      · rintro y (hy | rfl | ⟨w, hw, rfl⟩)
        · exact Submodule.subset_span (Or.inl ((ih i).2 hy))
        · simp [fullSpec]
        · refine Submodule.subset_span (Or.inr (Or.inr ⟨w.ofLp.1, (ih i).1 hw, ?_⟩))
          simp [fullSpec, hardSpec, fullConstraintOp_apply, firstConstraintOp, hgt]
    · rw [localMem_succ_comm G fullSpec hsched i, sharedMem_succ_comm G fullSpec hsched i,
        localMem_succ_comm G hardSpec hsched i, sharedMem_succ_comm G hardSpec hsched i]
      refine ⟨(ih i).1, iSup₂_le fun j hj ↦ (ih j).2.trans (Submodule.comap_mono ?_)⟩
      exact le_iSup₂ (f := fun j (_ : j ∈ insert i (G.neighborSet i)) ↦
        sharedMem G hardSpec sched k j) j hj

/-- First-coordinate algorithm projection from `fullDualFriendlyOracleSpec` onto
`hardFirstOrderOracleSpec` when `(3 / 2) * μ_A < L_A`, preserving the round schedule `alg.sched`. -/
def projectAlgFst {m : ℕ} {G : SimpleGraph (Fin (3 * m))} {μ_f L_f μ_A L_A : ℝ}
    (hgt : (3 / 2 : ℝ) * μ_A < L_A)
    (alg : FirstOrderDecentralizedAlg (3 * m) G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A)) :
    FirstOrderDecentralizedAlg (3 * m) G (hardFirstOrderOracleSpec m μ_f L_f μ_A L_A) where
  sched := alg.sched
  iterate k i := (alg.iterate k i).ofLp.1
  adapted k i := (mem_fst_le_hardOracle G hgt alg.sched k i).1 (alg.adapted k i)

private lemma projectAlgFst_sched_aux {m : ℕ} {G : SimpleGraph (Fin (3 * m))} {μ_f L_f μ_A L_A : ℝ}
    (hgt : (3 / 2 : ℝ) * μ_A < L_A)
    (alg : FirstOrderDecentralizedAlg (3 * m) G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A)) :
    (projectAlgFst hgt alg).sched = alg.sched := rfl

@[simp, grind =]
theorem projectAlgFst_sched {m : ℕ} {G : SimpleGraph (Fin (3 * m))} {μ_f L_f μ_A L_A : ℝ}
    (hgt : (3 / 2 : ℝ) * μ_A < L_A)
    (alg : FirstOrderDecentralizedAlg (3 * m) G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A)) :
    (projectAlgFst hgt alg).sched = alg.sched :=
  projectAlgFst_sched_aux hgt alg

private lemma projectAlgFst_iterate_aux {m : ℕ} {G : SimpleGraph (Fin (3 * m))}
    {μ_f L_f μ_A L_A : ℝ} (hgt : (3 / 2 : ℝ) * μ_A < L_A)
    (alg : FirstOrderDecentralizedAlg (3 * m) G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A))
    (k : ℕ) (i : Fin (3 * m)) :
    (projectAlgFst hgt alg).iterate k i = (alg.iterate k i).ofLp.1 := rfl

@[simp, grind =]
theorem projectAlgFst_iterate {m : ℕ} {G : SimpleGraph (Fin (3 * m))} {μ_f L_f μ_A L_A : ℝ}
    (hgt : (3 / 2 : ℝ) * μ_A < L_A)
    (alg : FirstOrderDecentralizedAlg (3 * m) G (fullDualFriendlyOracleSpec m μ_f L_f μ_A L_A))
    (k : ℕ) (i : Fin (3 * m)) :
    (projectAlgFst hgt alg).iterate k i = (alg.iterate k i).ofLp.1 :=
  projectAlgFst_iterate_aux hgt alg k i

end Papers.arxiv_2407_02020
