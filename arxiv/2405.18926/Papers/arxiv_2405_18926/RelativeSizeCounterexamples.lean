module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.RelativeSizeLinear

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Counterexamples for Section 6 and Appendix G Discrepancies

Genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 1)` witnessing every statement
discrepancy in Section 6 and Appendix G of `UN.tex`
(`arXiv:2405.18926v2`):

- `exists_counterexample_lemma_nine_next_norm`: refutes the next-point dual norm
  `‖∇f(x_{k+1})‖_{x_{k+1}}^{*2}` in Lemma 10 (`\label{le:strictly_one_step}`, line 1285).
- `exists_counterexample_theorem_seven_gamma_numerator` and
  `exists_counterexample_theorem_seven_gt_gamma_numerator`: refute placing `γ` in the numerator of
  Theorem 9 (`\label{th:linrate_1}`, lines 1319 and 1324).
- `exists_counterexample_theorem_eight_gamma_numerator`: refutes placing `γ` in the numerator of
  Theorem 10 (`\label{th:linrate2}`, line 1355).

The three Theorem 10 counterexamples with exact `levelSetDiam`, `bregmanMax`, and
`relativeSize` (`exists_counterexample_theorem_eight_eps_gt_fm_star`,
`exists_counterexample_theorem_eight_inverted_bracket`, and
`exists_counterexample_theorem_eight_limit_missing_stage_one`) live in
`TheoremEightCounterexamples.lean`.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Shared quadratic helper on `EuclideanSpace ℝ (Fin 1)` -/

section QuadraticHelpers

private noncomputable def ceE0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma ceE0_norm : ‖ceE0‖ = 1 := by simp [ceE0]

private lemma fin1_eq_smul_ceE0 (v : EuclideanSpace ℝ (Fin 1)) : v = (v 0) • ceE0 := by
  ext i; rw [Fin.fin_one_eq_zero i]; simp [ceE0]

private lemma inner_ceE0_right (v : EuclideanSpace ℝ (Fin 1)) : ⟪v, ceE0⟫_ℝ = v 0 := by
  conv_lhs => rw [fin1_eq_smul_ceE0 v]
  rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, ceE0_norm]; ring

private lemma inner_ceE0_left (v : EuclideanSpace ℝ (Fin 1)) : ⟪ceE0, v⟫_ℝ = v 0 := by
  rw [real_inner_comm, inner_ceE0_right]

private noncomputable def ceHalfSq (z : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * ‖z‖ ^ 2

private lemma ceHalfSq_hasPosDefHessian : HasPosDefHessian ceHalfSq :=
  hasPosDefHessian_half_norm_sq

private lemma ceHalfSq_gradHessian (y : EuclideanSpace ℝ (Fin 1)) :
    gradHessian ceHalfSq y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (gradHessian_half_norm_sq y).2

private lemma ceHalfSq_grad (y : EuclideanSpace ℝ (Fin 1)) : gradient ceHalfSq y = y :=
  (gradHessian_half_norm_sq y).1

private lemma ceHalfSq_min : IsMinOn ceHalfSq Set.univ 0 := fun y _ ↦ by
  change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2
  rw [norm_zero]; nlinarith [sq_nonneg ‖y‖]

private lemma ceHalfSq_localNorm (y v : EuclideanSpace ℝ (Fin 1)) :
    localNorm ceHalfSq y v = ‖v‖ := by
  rw [localNorm_def, ceHalfSq_gradHessian y, opNormCLM_id]

private lemma ceHalfSq_localDualNorm (y g : EuclideanSpace ℝ (Fin 1)) :
    localDualNorm ceHalfSq y g = ‖g‖ := by
  rw [localDualNorm_def, ceHalfSq_gradHessian y, dualOpNormCLM_id]

private lemma ceHalfSq_bregmanSymm (x y : EuclideanSpace ℝ (Fin 1)) :
    bregmanSymm ceHalfSq x y = ‖x - y‖ ^ 2 := by
  rw [bregmanSymm_def, ceHalfSq_grad, ceHalfSq_grad, real_inner_self_eq_norm_sq]

private lemma ceHalfSq_hasBoundedLevelSet : HasBoundedLevelSet ceHalfSq ceE0 2 := by
  rw [hasBoundedLevelSet_iff]; refine ⟨by norm_num, fun y hy z hz ↦ ?_⟩
  rw [mem_initialLevelSet_iff, show ceHalfSq ceE0 = 1 / 2 by simp [ceHalfSq, ceE0_norm]] at hy hz
  have hy_le : ‖y‖ ≤ 1 := by dsimp only [ceHalfSq] at hy; nlinarith [norm_nonneg y]
  have hz_le : ‖z‖ ≤ 1 := by dsimp only [ceHalfSq] at hz; nlinarith [norm_nonneg z]
  rw [ceHalfSq_localNorm]; linarith [norm_sub_le y z]

private lemma ceHalfSq_levelSetDiam : (2 : ℝ) = levelSetDiam ceHalfSq ceE0 := by
  have hge : 2 ≤ levelSetDiam ceHalfSq ceE0 := by
    have hbdd := ceHalfSq_hasBoundedLevelSet.bddAbove_localLevelDiamSet
    have hpair := (hasBoundedLevelSet_levelSetDiam hbdd).localNorm_sub_le
      (self_mem_initialLevelSet ceHalfSq ceE0)
      (mem_initialLevelSet_iff.mpr (by simp [ceHalfSq] : ceHalfSq (-ceE0) ≤ ceHalfSq ceE0))
    rw [ceHalfSq_localNorm, sub_neg_eq_add, ← two_smul ℝ ceE0, norm_smul, ceE0_norm] at hpair
    norm_num at hpair; exact hpair
  linarith [ceHalfSq_hasBoundedLevelSet.levelSetDiam_le]

private lemma ceHalfSq_hasBoundedBregman : HasBoundedBregman ceHalfSq ceE0 4 := by
  rw [hasBoundedBregman_iff]; refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
  rw [ceHalfSq_bregmanSymm]
  have hd := ceHalfSq_hasBoundedLevelSet.localNorm_sub_le hx hy
  rw [ceHalfSq_localNorm] at hd
  nlinarith [norm_nonneg (x - y)]

private lemma ceHalfSq_bregmanMax : (4 : ℝ) = bregmanMax ceHalfSq ceE0 := by
  have hmem : (4 : ℝ) ∈ bregmanMaxSet ceHalfSq ceE0 := by
    rw [bregmanMaxSet_def]
    refine ⟨ceE0, self_mem_initialLevelSet ceHalfSq ceE0, -ceE0,
      mem_initialLevelSet_iff.mpr (by simp [ceHalfSq]), ?_⟩
    rw [ceHalfSq_bregmanSymm, sub_neg_eq_add, ← two_smul ℝ ceE0, norm_smul, ceE0_norm]
    norm_num
  have hge : 4 ≤ bregmanMax ceHalfSq ceE0 := by
    rw [bregmanMax_def]
    exact le_csSup ceHalfSq_hasBoundedBregman.bddAbove_bregmanMaxSet hmem
  linarith [ceHalfSq_hasBoundedBregman.bregmanMax_le]

private lemma ceHalfSq_hasBoundedRelativeSize {s D_s : ℝ} (hs : 2 ≤ s) (hDs : 2 ≤ D_s) :
    HasBoundedRelativeSize ceHalfSq ceE0 s 4 D_s := by
  rw [hasBoundedRelativeSize_iff]
  refine ⟨hs, by linarith, ceHalfSq_hasBoundedBregman, fun x hx y hy ↦ ?_⟩
  rw [ceHalfSq_localNorm, ceHalfSq_bregmanSymm]
  have hd := ceHalfSq_hasBoundedLevelSet.localNorm_sub_le hx hy
  rw [ceHalfSq_localNorm] at hd
  have hnn : 0 ≤ ‖x - y‖ := norm_nonneg (x - y)
  have hsplit : ‖x - y‖ ^ s = ‖x - y‖ ^ (s - 2) * ‖x - y‖ ^ 2 := by
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith : s ≠ 0), zero_pow two_ne_zero, mul_zero]
    · rw [← Real.rpow_two ‖x - y‖, ← Real.rpow_add hpos, sub_add_cancel]
  have h2s : (2 : ℝ) ^ s ≤ D_s ^ s := Real.rpow_le_rpow (by norm_num) hDs (by linarith)
  have h2pow : (4 : ℝ) * ‖x - y‖ ^ (s - 2) ≤ 4 * 2 ^ (s - 2) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hd (by linarith)) (by norm_num)
  have h4_eq : (4 : ℝ) * (2 : ℝ) ^ (s - 2) = (2 : ℝ) ^ s := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]; congr 1; ring
  have hle : 4 * ‖x - y‖ ^ s ≤ (2 : ℝ) ^ s * ‖x - y‖ ^ 2 := by
    rw [hsplit, ← mul_assoc, ← h4_eq]
    exact mul_le_mul_of_nonneg_right h2pow (sq_nonneg _)
  exact hle.trans (mul_le_mul_of_nonneg_right h2s (sq_nonneg _))

private lemma ceHalfSq_relativeSize {s : ℝ} (hs : 2 ≤ s) :
    (2 : ℝ) = relativeSize ceHalfSq ceE0 s := by
  have hrel := ceHalfSq_hasBoundedRelativeSize hs le_rfl
  have hle : relativeSize ceHalfSq ceE0 s ≤ 2 :=
    ceHalfSq_hasPosDefHessian.relativeSize_le_of_hasBoundedRelativeSize hrel
  have hbdd : BddAbove (relativeSizeSet ceHalfSq ceE0 s) := by
    refine ⟨2, ?_⟩
    rintro r hr; rw [relativeSizeSet_def] at hr; rcases hr with ⟨x, hx, y, hy, hxy, rfl⟩
    have hβ : 0 < bregmanSymm ceHalfSq x y :=
      ceHalfSq_hasPosDefHessian.bregmanSymm_pos_iff.mpr hxy
    have hs_pos : 0 < s := by linarith
    have hV_nn := ceHalfSq_hasPosDefHessian.bregmanMax_nonneg ceE0
    have hlhs_nn : 0 ≤ localNorm ceHalfSq x (x - y) *
        (bregmanMax ceHalfSq ceE0 / bregmanSymm ceHalfSq x y) ^ (1 / s) :=
      mul_nonneg (localNorm_nonneg _ _ _) (Real.rpow_nonneg (div_nonneg hV_nn hβ.le) _)
    have hpow : (localNorm ceHalfSq x (x - y) *
        (bregmanMax ceHalfSq ceE0 / bregmanSymm ceHalfSq x y) ^ (1 / s)) ^ s ≤ (2 : ℝ) ^ s := by
      rw [Real.mul_rpow (localNorm_nonneg _ _ _) (Real.rpow_nonneg (div_nonneg hV_nn hβ.le) _),
        ← Real.rpow_mul (div_nonneg hV_nn hβ.le), one_div_mul_cancel hs_pos.ne', Real.rpow_one,
        ← ceHalfSq_bregmanMax, mul_div_assoc']
      exact (div_le_iff₀ hβ).mpr (by linarith [hrel.mul_localNorm_rpow_le hx hy])
    calc _ = ((localNorm ceHalfSq x (x - y) *
          (bregmanMax ceHalfSq ceE0 / bregmanSymm ceHalfSq x y) ^ (1 / s)) ^ s) ^ (1 / s) := by
          rw [← Real.rpow_mul hlhs_nn, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
      _ ≤ ((2 : ℝ) ^ s) ^ (1 / s) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hlhs_nn s) hpow (by positivity)
      _ = 2 := by rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  have hmem : (2 : ℝ) ∈ relativeSizeSet ceHalfSq ceE0 s := by
    rw [relativeSizeSet_def]
    refine ⟨ceE0, self_mem_initialLevelSet ceHalfSq ceE0, -ceE0,
      mem_initialLevelSet_iff.mpr (by simp [ceHalfSq]), fun h ↦ ?_, ?_⟩
    · have h01 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      simp [ceE0] at h01; norm_num at h01
    · rw [ceHalfSq_localNorm, sub_neg_eq_add, ← two_smul ℝ ceE0, norm_smul, ceE0_norm,
        ← ceHalfSq_bregmanMax, ceHalfSq_bregmanSymm, sub_neg_eq_add, ← two_smul ℝ ceE0,
        norm_smul, ceE0_norm]
      norm_num
  have hge : 2 ≤ relativeSize ceHalfSq ceE0 s := by
    rw [relativeSize_def]; exact le_csSup hbdd hmem
  linarith

private lemma ceHalfSq_isLocalHolderSmoothQ_two : IsLocalHolderSmoothQ ceHalfSq 2 10 := by
  refine isLocalHolderSmoothQ_iff.mpr
    ⟨2, 0, Or.inl rfl, (isLocalHolderSmooth_two ceHalfSq 0 10).mpr ?_, by norm_num⟩
  refine isLocalHessianHolder_iff.mpr ⟨ceHalfSq_hasPosDefHessian, ⟨le_rfl, zero_le_one⟩,
    by norm_num, fun x y h ↦ ?_⟩
  rw [ceHalfSq_gradHessian x, ceHalfSq_gradHessian y, ContinuousLinearMap.id_apply, sub_self,
    localDualNorm_zero]
  positivity [localNorm_nonneg ceHalfSq x (x - y), localNorm_nonneg ceHalfSq x h]

private lemma ceHalfSq_isLocalHolderSmoothQ_three : IsLocalHolderSmoothQ ceHalfSq 3 1 := by
  refine isLocalHolderSmoothQ_iff.mpr
    ⟨3, 0, Or.inr rfl, (isLocalHolderSmooth_three ceHalfSq 0 1).mpr ?_, by norm_num⟩
  have hcd : ContDiff ℝ 3 ceHalfSq := (contDiff_const.mul (contDiff_norm_sq ℝ)).of_le le_top
  refine isLocalThirdDerivHolder_iff.mpr
    ⟨hcd, ceHalfSq_hasPosDefHessian, ⟨le_rfl, zero_le_one⟩, zero_le_one, fun x y h₁ h₂ ↦ ?_⟩
  have hgradH : gradHessian ceHalfSq = fun _ ↦ ContinuousLinearMap.id ℝ _ :=
    funext ceHalfSq_gradHessian
  have htd : ∀ z, thirdDerivVec ceHalfSq z h₁ h₂ = 0 := fun z ↦ by
    rw [thirdDerivVec_def, hgradH]; simp
  rw [htd x, htd y, sub_self, localDualNorm_zero]
  positivity [localNorm_nonneg ceHalfSq x (x - y), localNorm_nonneg ceHalfSq x h₁,
    localNorm_nonneg ceHalfSq x h₂]

private lemma ceHalfSq_hasBoundedHessianChange (seq : ℕ → EuclideanSpace ℝ (Fin 1))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    HasBoundedHessianChange ceHalfSq seq γ := by
  rw [hasBoundedHessianChange_iff]; refine ⟨hγ0, fun k ↦ ?_⟩
  rw [ceHalfSq_localDualNorm, ceHalfSq_localDualNorm]
  nlinarith [sq_nonneg ‖gradient ceHalfSq (seq (k + 1))‖]

private lemma ceHalfSq_rnSeq_two (k : ℕ) :
    rnSeq ceHalfSq 2 10 ceE0 k = ((90 / 91 : ℝ) ^ k) • ceE0 := by
  induction k with
  | zero => simp [rnSeq_zero]
  | succ m ih =>
    rw [rnSeq_succ, ih, rnStep_def, rnStepsize_def, rnTheta_def]
    have hθ : (9 * (10 : ℝ)) ^ (1 / (2 - 1 : ℝ)) *
        localDualNorm ceHalfSq (((90 / 91 : ℝ) ^ m) • ceE0)
          (gradient ceHalfSq (((90 / 91 : ℝ) ^ m) • ceE0)) ^ ((2 - 2) / (2 - 1) : ℝ) = 90 := by
      norm_num
    have hnd : newtonDir ceHalfSq (((90 / 91 : ℝ) ^ m) • ceE0) = ((90 / 91 : ℝ) ^ m) • ceE0 := by
      rw [newtonDir_def, ceHalfSq_grad, ceHalfSq_gradHessian, invCLM_id,
        ContinuousLinearMap.id_apply]
    rw [hθ, hnd, smul_smul, ← sub_smul]; congr 1; ring

private lemma ceHalfSq_rnSeq_three_one :
    rnSeq ceHalfSq 3 1 ceE0 1 = (3 / 4 : ℝ) • ceE0 := by
  rw [rnSeq_succ, rnSeq_zero, rnStep_def, rnStepsize_def, rnTheta_def, ceHalfSq_localDualNorm,
    ceHalfSq_grad, ceE0_norm, show ((3 : ℝ) - 1) = 2 by norm_num,
    show ((3 : ℝ) - 2) / 2 = 1 / 2 by norm_num, Real.one_rpow, mul_one,
    show (9 * (1 : ℝ)) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_three,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, newtonDir_def, ceHalfSq_grad,
    ceHalfSq_gradHessian, invCLM_id, ContinuousLinearMap.id_apply]
  calc ceE0 - (1 / (1 + 3 : ℝ)) • ceE0
      = (1 - 1 / (1 + 3 : ℝ)) • ceE0 := by rw [sub_smul, one_smul]
    _ = (3 / 4 : ℝ) • ceE0 := by norm_num

private lemma ceHalfSq_rnSeq_two_ge (k : ℕ) :
    ∀ t ≤ k, (1 / 2 : ℝ) * (90 / 91 : ℝ) ^ (2 * k) ≤
      ceHalfSq (rnSeq ceHalfSq 2 10 ceE0 t) - ceHalfSq 0 := by
  intro t ht
  rw [ceHalfSq_rnSeq_two t]
  dsimp only [ceHalfSq]
  rw [norm_smul, ceE0_norm, mul_one, Real.norm_of_nonneg (by positivity), norm_zero,
    zero_pow two_ne_zero, mul_zero, sub_zero]
  have hpow : (90 / 91 : ℝ) ^ (2 * k) ≤ ((90 / 91 : ℝ) ^ t) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  nlinarith

private lemma ceHalfSq_rnSeq_three_sub_min :
    ∀ t ≤ 1, (9 / 32 : ℝ) ≤ ceHalfSq (rnSeq ceHalfSq 3 1 ceE0 t) - ceHalfSq 0 := by
  intro t ht
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · rw [rnSeq_zero]; simp [ceHalfSq, ceE0_norm]; norm_num
  · rw [ceHalfSq_rnSeq_three_one]; dsimp [ceHalfSq]
    rw [norm_smul, ceE0_norm, mul_one, Real.norm_of_nonneg (by norm_num), norm_zero]; norm_num

private lemma ceHalfSq_rnSeq_three_dualNorm :
    ∀ t ≤ 1, (3 / 4 : ℝ) ≤
      localDualNorm ceHalfSq (rnSeq ceHalfSq 3 1 ceE0 t)
        (gradient ceHalfSq (rnSeq ceHalfSq 3 1 ceE0 t)) := by
  intro t ht
  rw [ceHalfSq_localDualNorm, ceHalfSq_grad]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · rw [rnSeq_zero, ceE0_norm]; norm_num
  · rw [ceHalfSq_rnSeq_three_one, norm_smul, ceE0_norm, mul_one,
      Real.norm_of_nonneg (by norm_num)]

end QuadraticHelpers

/-! ### Smooth 1D witness for Lemma 10 next-point norm discrepancy -/

section LemmaNineWitness

private noncomputable def ceA : ℝ := (2 : ℝ) ^ (-50 : ℤ)
private noncomputable def ceEta : ℝ := (2 : ℝ) ^ (-130 : ℤ)
private noncomputable def ceDelta : ℝ := (2 : ℝ) ^ (-102 : ℤ)
private noncomputable def ceMq : ℝ := (2 : ℝ) ^ 80

private noncomputable def ceS (t : ℝ) : ℝ := Real.sqrt (ceEta ^ 2 + (t - 1) ^ 2)
private noncomputable def ceS1 : ℝ := Real.sqrt (ceEta ^ 2 + 1)

private noncomputable def cePhi (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * t ^ 2 + ceA * (ceS t - ceS1 + t / ceS1)

private noncomputable def cePhi' (t : ℝ) : ℝ :=
  t + ceA * ((t - 1) / ceS t + 1 / ceS1)

private noncomputable def cePhi'' (t : ℝ) : ℝ :=
  1 + ceA * ceEta ^ 2 / ceS t ^ 3

private noncomputable def ceF (z : EuclideanSpace ℝ (Fin 1)) : ℝ := cePhi (z 0)

private lemma ceA_pos : 0 < ceA := by unfold ceA; positivity
private lemma ceEta_pos : 0 < ceEta := by unfold ceEta; positivity
private lemma ceDelta_pos : 0 < ceDelta := by unfold ceDelta; positivity
private lemma ceMq_pos : 0 < ceMq := by unfold ceMq; positivity

private lemma ceMq_eq_zpow : ceMq = (2 : ℝ) ^ (80 : ℤ) := by
  unfold ceMq; exact (zpow_natCast (2 : ℝ) 80).symm

private lemma ceMq_ge_one : 1 ≤ ceMq := by
  unfold ceMq; exact one_le_pow₀ (by norm_num)

private lemma two_mul_ceMq : 2 * ceMq = 2 * ((2 : ℝ) ^ 40) ^ 2 := by
  unfold ceMq; ring

private lemma ceA_le_quarter : ceA ≤ 1 / 4 := by
  rw [ceA, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private lemma ceDelta_le_quarter : ceDelta ≤ 1 / 4 := by
  rw [ceDelta, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private lemma ceA_mul_ceEta_le : ceA * ceEta ≤ 1 / 16 := by
  have h1 : ceA * ceEta = (2 : ℝ) ^ (-180 : ℤ) := by
    rw [ceA, ceEta, ← zpow_add₀ two_ne_zero]; congr 1
  rw [h1, show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private lemma ceA_mul_ceEta_sq_div_ceEta_cube :
    ceA * ceEta ^ 2 / ceEta ^ 3 = ceMq := by
  have h1 : ceA * ceEta ^ 2 / ceEta ^ 3 = ceA * ceEta⁻¹ := by
    field_simp [ceEta_pos.ne']
  rw [h1, ceA, ceEta, ← zpow_neg, ← zpow_add₀ two_ne_zero, ceMq_eq_zpow]
  congr 1

private lemma ceA_mul_ceEta_sq_div_ceDelta_cube :
    ceA * ceEta ^ 2 / ceDelta ^ 3 = 1 / 16 := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hpow : ceA * ceEta ^ 2 / ceDelta ^ 3 = (2 : ℝ) ^ (-4 : ℤ) := by
    rw [ceA, ceEta, ceDelta, ← zpow_natCast ((2 : ℝ) ^ (-130 : ℤ)) 2,
      ← zpow_natCast ((2 : ℝ) ^ (-102 : ℤ)) 3, ← zpow_mul, ← zpow_mul, ← zpow_add₀ h2,
      ← zpow_sub₀ h2]
    congr 1
  rw [hpow]; norm_num

private lemma ce_inv_nine_ceMq_sq_le_ceDelta :
    (1 / 2 : ℝ) * (1 / (9 * ceMq)) * (4 / ceMq) ≤ (1 / 2 : ℝ) * ceDelta := by
  have h1 : (1 / 2 : ℝ) * (1 / (9 * ceMq)) * (4 / ceMq) = (2 / 9 : ℝ) * (ceMq ^ 2)⁻¹ := by
    field_simp [ceMq_pos.ne']; ring
  have h2 : (ceMq ^ 2)⁻¹ = (2 : ℝ) ^ (-160 : ℤ) := by
    rw [ceMq_eq_zpow, ← zpow_natCast ((2 : ℝ) ^ (80 : ℤ)) 2, ← zpow_mul, ← zpow_neg]
    congr 1
  have h3 : (1 / 2 : ℝ) * ceDelta = (2 : ℝ) ^ (-103 : ℤ) := by
    rw [ceDelta, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
    congr 1
  have hle : (2 : ℝ) ^ (-160 : ℤ) ≤ (2 : ℝ) ^ (-103 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [h1, h2, h3]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-160 : ℤ) by positivity]

private lemma ce_gap_zpow : 16 * ceDelta < 1 / (14400 * (2 : ℝ) ^ 80) := by
  have hlhs : 16 * ceDelta = (2 : ℝ) ^ (-98 : ℤ) := by
    rw [ceDelta, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
    congr 1
  have hlt_exp : (14400 : ℝ) < (2 : ℝ) ^ 14 := by norm_num
  have hmul : 14400 * (2 : ℝ) ^ 80 < (2 : ℝ) ^ (94 : ℤ) := by
    have h94 : (2 : ℝ) ^ 14 * (2 : ℝ) ^ 80 = (2 : ℝ) ^ (94 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) 14, ← zpow_natCast (2 : ℝ) 80, ← zpow_add₀ two_ne_zero]
      congr 1
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 80 by positivity]
  have hinv : (2 : ℝ) ^ (-94 : ℤ) < 1 / (14400 * (2 : ℝ) ^ 80) := by
    rw [show (-94 : ℤ) = -(94 : ℤ) by rfl, zpow_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hmul
  have hpow : (2 : ℝ) ^ (-98 : ℤ) < (2 : ℝ) ^ (-94 : ℤ) :=
    zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  calc 16 * ceDelta = (2 : ℝ) ^ (-98 : ℤ) := hlhs
    _ < (2 : ℝ) ^ (-94 : ℤ) := hpow
    _ < 1 / (14400 * (2 : ℝ) ^ 80) := hinv

private lemma ceS_pos (t : ℝ) : 0 < ceS t :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos ceEta_pos) (sq_nonneg _))

private lemma ceS1_pos : 0 < ceS1 :=
  Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos ceEta_pos) one_pos)

private lemma ceEta_le_ceS (t : ℝ) : ceEta ≤ ceS t :=
  (Real.sqrt_sq ceEta_pos.le).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

private lemma abs_sub_one_le_ceS (t : ℝ) : |t - 1| ≤ ceS t := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma one_le_ceS1 : 1 ≤ ceS1 :=
  Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

private lemma ceS_sq (t : ℝ) : ceS t ^ 2 = ceEta ^ 2 + (t - 1) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma ceS1_sq : ceS1 ^ 2 = ceEta ^ 2 + 1 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) zero_le_one)

private lemma hasDerivAt_ceS (t : ℝ) : HasDerivAt ceS ((t - 1) / ceS t) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ ceEta ^ 2 + (τ - 1) ^ 2) (2 * (t - 1)) t :=
    ((((hasDerivAt_id t).sub_const (1 : ℝ)).pow 2).const_add (ceEta ^ 2)).congr_deriv (by simp)
  have hsq := h1.sqrt (add_pos_of_pos_of_nonneg (sq_pos_of_pos ceEta_pos) (sq_nonneg _)).ne'
  refine hsq.congr_deriv ?_
  have hne : ceS t ≠ 0 := (ceS_pos t).ne'
  change (2 * (t - 1)) / (2 * ceS t) = (t - 1) / ceS t
  field_simp [hne]

private lemma hasDerivAt_cePhi (t : ℝ) : HasDerivAt cePhi (cePhi' t) t := by
  have hq : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ ^ 2) t t :=
    (((hasDerivAt_id t).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by simp)
  have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / ceS1) (1 / ceS1) t :=
    (hasDerivAt_id t).div_const ceS1
  have hlin := (((hasDerivAt_ceS t).sub_const ceS1).add hdiv).const_mul ceA
  exact (hq.add hlin).congr_deriv (by unfold cePhi'; simp)

private lemma hasDerivAt_cePhi' (t : ℝ) : HasDerivAt cePhi' (cePhi'' t) t := by
  have hq : HasDerivAt (fun τ : ℝ ↦ (τ - 1) / ceS τ)
      ((1 * ceS t - (t - 1) * ((t - 1) / ceS t)) / ceS t ^ 2) t :=
    ((hasDerivAt_id t).sub_const 1).div (hasDerivAt_ceS t) (ceS_pos t).ne'
  have hq' : HasDerivAt (fun τ : ℝ ↦ (τ - 1) / ceS τ) (ceEta ^ 2 / ceS t ^ 3) t := by
    refine hq.congr_deriv ?_
    have hne : ceS t ≠ 0 := (ceS_pos t).ne'
    have hsq := ceS_sq t
    field_simp [hne]; nlinarith [hsq]
  have hlin := ((hq'.add_const (1 / ceS1)).const_mul ceA)
  exact ((hasDerivAt_id t).add hlin).congr_deriv (by unfold cePhi''; ring)

private lemma contDiff_cePhi : ContDiff ℝ 2 cePhi := by
  have hS : ContDiff ℝ 2 ceS :=
    (contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)).sqrt
      (fun t ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos ceEta_pos) (sq_nonneg _)).ne')
  exact (contDiff_const.mul (contDiff_id.pow 2)).add
    (contDiff_const.mul ((hS.sub contDiff_const).add (contDiff_id.div_const ceS1)))

private lemma cePhi''_ge_one (t : ℝ) : 1 ≤ cePhi'' t := by
  unfold cePhi''
  linarith [div_nonneg (mul_nonneg ceA_pos.le (sq_nonneg ceEta)) (pow_nonneg (ceS_pos t).le 3)]

private lemma cePhi''_le (t : ℝ) : cePhi'' t ≤ 1 + ceMq := by
  unfold cePhi''
  have hpow : ceEta ^ 3 ≤ ceS t ^ 3 := pow_le_pow_left₀ ceEta_pos.le (ceEta_le_ceS t) 3
  have hdiv : ceA * ceEta ^ 2 / ceS t ^ 3 ≤ ceA * ceEta ^ 2 / ceEta ^ 3 :=
    div_le_div_of_nonneg_left (mul_nonneg ceA_pos.le (sq_nonneg _)) (pow_pos ceEta_pos 3) hpow
  have hval : ceA * ceEta ^ 2 / ceEta ^ 3 = ceMq := ceA_mul_ceEta_sq_div_ceEta_cube
  linarith

private lemma ceF_contDiff : ContDiff ℝ 2 ceF := by
  have heq : ceF = cePhi ∘ (innerSL ℝ ceE0) := by ext z; simp [ceF, inner_ceE0_left]
  rw [heq]; exact contDiff_cePhi.comp (innerSL ℝ ceE0).contDiff

private lemma ceF_grad (z : EuclideanSpace ℝ (Fin 1)) :
    gradient ceF z = cePhi' (z 0) • ceE0 := by
  have heq : ceF = cePhi ∘ (innerSL ℝ ceE0) := by ext w; simp [ceF, inner_ceE0_left]
  have hfd : HasFDerivAt ceF (cePhi' (z 0) • innerSL ℝ ceE0) z := by
    rw [heq]
    simpa [inner_ceE0_left] using
      (hasDerivAt_cePhi ((innerSL ℝ ceE0) z)).comp_hasFDerivAt z (innerSL ℝ ceE0).hasFDerivAt
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (cePhi' (z 0) • ceE0) =
      cePhi' (z 0) • innerSL ℝ ceE0 := by
    rw [map_smul]; rfl
  rw [← hdual] at hfd
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma ceF_gradHessian (z h : EuclideanSpace ℝ (Fin 1)) :
    gradHessian ceF z h = cePhi'' (z 0) • h := by
  have heq : gradient ceF = (fun t : ℝ ↦ cePhi' t • ceE0) ∘ (innerSL ℝ ceE0) := by
    ext w; simp [ceF_grad, inner_ceE0_left]
  have hfd := (((hasDerivAt_cePhi' ((innerSL ℝ ceE0) z)).smul_const ceE0).hasFDerivAt).comp z
    (innerSL ℝ ceE0).hasFDerivAt
  rw [← heq] at hfd
  rw [gradHessian_eq_of_hasFDerivAt hfd]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_ceE0_left,
    ContinuousLinearMap.toSpanSingleton_apply]
  rw [smul_smul, mul_comm (h 0) (cePhi'' (z 0)), ← smul_smul, ← fin1_eq_smul_ceE0 h]

private lemma ceF_hasPosDefHessian : HasPosDefHessian ceF := by
  refine hasPosDefHessian_iff.mpr
    ⟨ceF_contDiff, ?_, fun x ↦ isPosDefCLM_iff.mpr ⟨?_, fun v hv ↦ ?_⟩⟩
  · have hstrict : StrictConvexOn ℝ Set.univ cePhi := by
      refine strictConvexOn_univ_of_deriv2_pos contDiff_cePhi.continuous fun t ↦ ?_
      have hd1 : deriv cePhi = cePhi' := funext fun τ ↦ (hasDerivAt_cePhi τ).deriv
      rw [Function.iterate_succ_apply', Function.iterate_one, hd1, (hasDerivAt_cePhi' t).deriv]
      linarith [cePhi''_ge_one t]
    have hconv := hstrict.convexOn
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    change cePhi ((a • x + b • y) 0) ≤ a * cePhi (x 0) + b * cePhi (y 0)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact hconv.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab
  · intro u v
    change ⟪gradHessian ceF x u, v⟫_ℝ = ⟪u, gradHessian ceF x v⟫_ℝ
    rw [ceF_gradHessian, ceF_gradHessian, inner_smul_left, inner_smul_right, conj_trivial]
  · rw [ceF_gradHessian, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    exact mul_pos (by linarith [cePhi''_ge_one (x 0)]) (sq_pos_of_pos (norm_pos_iff.mpr hv))

private lemma ceF_localNorm_sq (x h : EuclideanSpace ℝ (Fin 1)) :
    localNorm ceF x h ^ 2 = cePhi'' (x 0) * (h 0) ^ 2 := by
  rw [ceF_hasPosDefHessian.localNorm_sq, ceF_gradHessian, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [fin1_eq_smul_ceE0 h, norm_smul, ceE0_norm, mul_one, Real.norm_eq_abs,
    sq_abs]

private lemma ceF_localDualNorm_sq (x g : EuclideanSpace ℝ (Fin 1)) :
    localDualNorm ceF x g ^ 2 = (g 0) ^ 2 / cePhi'' (x 0) := by
  have hpos : 0 < cePhi'' (x 0) := by linarith [cePhi''_ge_one (x 0)]
  have hinv : invCLM (gradHessian ceF x) g = (cePhi'' (x 0))⁻¹ • g := by
    have h := (ceF_hasPosDefHessian.isPosDefCLM x).apply_invCLM g
    rw [ceF_gradHessian] at h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ (cePhi'' (x 0))⁻¹ • v) h
    simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using h1
  rw [ceF_hasPosDefHessian.localDualNorm_sq, hinv, inner_smul_right, real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [fin1_eq_smul_ceE0 g, norm_smul, ceE0_norm, mul_one, Real.norm_eq_abs,
    sq_abs]
  ring

private lemma ceF_localNorm (x h : EuclideanSpace ℝ (Fin 1)) :
    localNorm ceF x h = Real.sqrt (cePhi'' (x 0)) * |h 0| := by
  rw [← Real.sqrt_sq (localNorm_nonneg ceF x h), ceF_localNorm_sq,
    Real.sqrt_mul (by linarith [cePhi''_ge_one (x 0)]), Real.sqrt_sq_eq_abs]

private lemma ceF_localDualNorm (x g : EuclideanSpace ℝ (Fin 1)) :
    localDualNorm ceF x g = |g 0| / Real.sqrt (cePhi'' (x 0)) := by
  rw [← Real.sqrt_sq (localDualNorm_nonneg ceF x g), ceF_localDualNorm_sq,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

private lemma ceF_isLocalHolderSmoothQ : IsLocalHolderSmoothQ ceF 2 ceMq := by
  refine isLocalHolderSmoothQ_iff.mpr
    ⟨2, 0, Or.inl rfl, (isLocalHolderSmooth_two ceF 0 ceMq).mpr ?_, by norm_num⟩
  refine isLocalHessianHolder_iff.mpr ⟨ceF_hasPosDefHessian, ⟨le_rfl, zero_le_one⟩,
    ceMq_pos.le, fun x y h ↦ ?_⟩
  rw [ceF_gradHessian, ceF_gradHessian, ← sub_smul, ceF_localDualNorm, Real.rpow_zero, mul_one,
    ceF_localNorm x h, PiLp.smul_apply, smul_eq_mul, abs_mul]
  have hsqrt_ge : 1 ≤ Real.sqrt (cePhi'' (x 0)) := by
    simpa using Real.sqrt_le_sqrt (cePhi''_ge_one (x 0))
  have habs : |cePhi'' (x 0) - cePhi'' (y 0)| ≤ ceMq :=
    abs_sub_le_iff.mpr ⟨by linarith [cePhi''_le (x 0), cePhi''_ge_one (y 0)],
      by linarith [cePhi''_le (y 0), cePhi''_ge_one (x 0)]⟩
  calc |cePhi'' (x 0) - cePhi'' (y 0)| * |h 0| / Real.sqrt (cePhi'' (x 0))
      ≤ (ceMq * |h 0|) / 1 :=
        div_le_div₀ (mul_nonneg ceMq_pos.le (abs_nonneg _))
          (mul_le_mul_of_nonneg_right habs (abs_nonneg _)) zero_lt_one hsqrt_ge
    _ ≤ ceMq * (Real.sqrt (cePhi'' (x 0)) * |h 0|) := by
        rw [div_one]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hsqrt_ge)
          ceMq_pos.le

private lemma cePhi_ge_half_sq (t : ℝ) : (1 / 2 : ℝ) * t ^ 2 ≤ cePhi t := by
  unfold cePhi
  have hsq : ((ceEta ^ 2 + 1 - t) / ceS1) ^ 2 ≤ ceEta ^ 2 + (t - 1) ^ 2 := by
    rw [div_pow, ceS1_sq, div_le_iff₀ (add_pos (sq_pos_of_pos ceEta_pos) one_pos)]
    have hid : (ceEta ^ 2 + 1 - t) ^ 2 + ceEta ^ 2 * t ^ 2 =
        (ceEta ^ 2 + (t - 1) ^ 2) * (ceEta ^ 2 + 1) := by ring
    nlinarith [sq_nonneg (ceEta * t)]
  have hle : (ceEta ^ 2 + 1 - t) / ceS1 ≤ ceS t := Real.le_sqrt_of_sq_le hsq
  have hdiff : ceS1 - t / ceS1 = (ceEta ^ 2 + 1 - t) / ceS1 := by
    have hne : ceS1 ≠ 0 := ceS1_pos.ne'
    have hsq1 := ceS1_sq
    field_simp [hne]; linarith
  have hbr : 0 ≤ ceS t - ceS1 + t / ceS1 := by linarith
  linarith [mul_nonneg ceA_pos.le hbr]

private lemma cePhi_zero : cePhi 0 = 0 := by unfold cePhi ceS ceS1; simp

private lemma cePhi'_zero : cePhi' 0 = 0 := by
  have hS0 : ceS 0 = ceS1 := by unfold ceS ceS1; ring_nf
  unfold cePhi'; rw [hS0]; ring

private lemma ceF_min : IsMinOn ceF Set.univ 0 := fun y _ ↦ by
  change cePhi ((0 : EuclideanSpace ℝ (Fin 1)) 0) ≤ cePhi (y 0)
  simp only [PiLp.zero_apply, cePhi_zero]
  exact (mul_nonneg (by norm_num) (sq_nonneg (y 0))).trans (cePhi_ge_half_sq (y 0))

private lemma cePhi_one_le : cePhi 1 ≤ 9 / 16 := by
  have h1 : 1 / ceS1 ≤ ceS1 := (div_le_iff₀ ceS1_pos).mpr (by nlinarith [one_le_ceS1])
  have hsub : ceS 1 = ceEta := by unfold ceS; simp [Real.sqrt_sq ceEta_pos.le]
  have h2 : cePhi 1 ≤ 1 / 2 + ceA * ceEta := by unfold cePhi; rw [hsub]; nlinarith [ceA_pos]
  have hAE : ceA * ceEta ≤ 1 / 16 := ceA_mul_ceEta_le
  linarith

private lemma cePhi_one_ge : (1 / 2 : ℝ) ≤ cePhi 1 := by simpa using cePhi_ge_half_sq 1

private lemma cePhi_sub_delta_ge : (1 / 4 : ℝ) ≤ cePhi (1 - ceDelta) := by
  have h1 := cePhi_ge_half_sq (1 - ceDelta)
  have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 - ceDelta) ^ 2 := by
    have := ceDelta_le_quarter
    nlinarith [ceDelta_pos]
  linarith

private lemma cePhi_one_sub_delta_bounds :
    (1 / 2 : ℝ) * ceDelta ≤ cePhi 1 - cePhi (1 - ceDelta) ∧
      cePhi 1 - cePhi (1 - ceDelta) ≤ 2 * ceDelta := by
  have hS_one : ceS 1 = ceEta := by unfold ceS; simp [Real.sqrt_sq ceEta_pos.le]
  have hS_d : ceS (1 - ceDelta) = Real.sqrt (ceEta ^ 2 + ceDelta ^ 2) := by
    unfold ceS; congr 1; ring
  have hS_lo : ceEta ≤ ceS (1 - ceDelta) := ceEta_le_ceS (1 - ceDelta)
  have hS_hi : ceS (1 - ceDelta) ≤ ceEta + ceDelta := by
    rw [hS_d]
    refine Real.sqrt_le_iff.mpr ⟨by positivity [ceEta_pos, ceDelta_pos], ?_⟩
    nlinarith [mul_nonneg ceEta_pos.le ceDelta_pos.le]
  have hdiff : cePhi 1 - cePhi (1 - ceDelta) =
      (ceDelta - (1 / 2 : ℝ) * ceDelta ^ 2) +
        ceA * (ceEta - ceS (1 - ceDelta) + ceDelta / ceS1) := by
    unfold cePhi; rw [hS_one]; ring
  have hd_div : ceDelta / ceS1 ≤ ceDelta := div_le_self ceDelta_pos.le one_le_ceS1
  have hAd : ceA ≤ 1 / 4 := ceA_le_quarter
  have hd_small : ceDelta ≤ 1 / 4 := ceDelta_le_quarter
  refine ⟨?_, ?_⟩
  · have hbr : -ceDelta ≤ ceEta - ceS (1 - ceDelta) + ceDelta / ceS1 := by
      linarith [div_nonneg ceDelta_pos.le ceS1_pos.le]
    nlinarith [ceA_pos, ceDelta_pos]
  · have hbr : ceEta - ceS (1 - ceDelta) + ceDelta / ceS1 ≤ ceDelta := by linarith
    nlinarith [ceA_pos, ceDelta_pos, sq_nonneg ceDelta]

private lemma ceF_initialLevelSet_abs_le {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ initialLevelSet ceF ceE0) : |y 0| ≤ 3 / 2 := by
  rw [mem_initialLevelSet_iff] at hy
  change cePhi (y 0) ≤ cePhi (ceE0 0) at hy
  have he0 : ceE0 0 = 1 := by simp [ceE0]
  rw [he0] at hy
  have hsq : (y 0) ^ 2 ≤ 9 / 4 := by linarith [cePhi_ge_half_sq (y 0), cePhi_one_le]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma cePhi'_abs_le {t : ℝ} (ht : |t| ≤ 3 / 2) : |cePhi' t| ≤ 2 := by
  unfold cePhi'
  have h1 : |(t - 1) / ceS t| ≤ 1 := by
    rw [abs_div, abs_of_pos (ceS_pos t)]
    exact (div_le_one (ceS_pos t)).mpr (abs_sub_one_le_ceS t)
  have h2 : |1 / ceS1| ≤ 1 := by
    rw [abs_div, abs_one, abs_of_pos ceS1_pos]
    exact (div_le_one ceS1_pos).mpr one_le_ceS1
  have h3 : |(t - 1) / ceS t + 1 / ceS1| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have hA : ceA ≤ 1 / 4 := ceA_le_quarter
  calc |cePhi' t| ≤ |t| + |ceA * ((t - 1) / ceS t + 1 / ceS1)| := abs_add_le _ _
    _ = |t| + ceA * |(t - 1) / ceS t + 1 / ceS1| := by rw [abs_mul, abs_of_pos ceA_pos]
    _ ≤ 3 / 2 + (1 / 4) * 2 := by linarith [mul_le_mul hA h3 (abs_nonneg _) (by norm_num)]
    _ = 2 := by norm_num

private lemma cePhi'_one_bounds : 1 ≤ cePhi' 1 ∧ cePhi' 1 ≤ 2 := by
  refine ⟨?_, (le_abs_self _).trans (cePhi'_abs_le (by norm_num))⟩
  unfold cePhi'
  have hpos : 0 ≤ ceA * ((1 - 1) / ceS 1 + 1 / ceS1) := by
    rw [sub_self, zero_div, zero_add]
    exact mul_nonneg ceA_pos.le (div_nonneg zero_le_one ceS1_pos.le)
  linarith

private lemma cePhi'_sub_delta_bounds :
    (1 / 2 : ℝ) ≤ cePhi' (1 - ceDelta) ∧ cePhi' (1 - ceDelta) ≤ 2 := by
  have hd_abs : |1 - ceDelta| ≤ 3 / 2 :=
    abs_le.mpr ⟨by linarith [ceDelta_le_quarter], by linarith [ceDelta_pos]⟩
  refine ⟨?_, (le_abs_self _).trans (cePhi'_abs_le hd_abs)⟩
  unfold cePhi'
  have h1 : -1 ≤ ((1 - ceDelta) - 1) / ceS (1 - ceDelta) := by
    rw [le_div_iff₀ (ceS_pos _), neg_one_mul]
    linarith [neg_le.mp (abs_le.mp (abs_sub_one_le_ceS (1 - ceDelta))).1]
  have h2 : 0 ≤ 1 / ceS1 := div_nonneg zero_le_one ceS1_pos.le
  have hA : ceA ≤ 1 / 4 := ceA_le_quarter
  have hAd : ceDelta ≤ 1 / 4 := ceDelta_le_quarter
  nlinarith [ceA_pos]

private lemma cePhi''_one_ge : ceMq ≤ cePhi'' 1 := by
  unfold cePhi''
  have hS : ceS 1 = ceEta := by unfold ceS; simp [Real.sqrt_sq ceEta_pos.le]
  have hval : ceA * ceEta ^ 2 / ceEta ^ 3 = ceMq := ceA_mul_ceEta_sq_div_ceEta_cube
  rw [hS, hval]; linarith

private lemma cePhi''_sub_delta_le : cePhi'' (1 - ceDelta) ≤ 2 := by
  unfold cePhi''
  have hS : ceDelta ≤ ceS (1 - ceDelta) := by
    unfold ceS
    refine (Real.sqrt_sq ceDelta_pos.le).symm.trans_le (Real.sqrt_le_sqrt ?_)
    nlinarith [sq_nonneg ceEta]
  have hdiv : ceA * ceEta ^ 2 / ceS (1 - ceDelta) ^ 3 ≤ ceA * ceEta ^ 2 / ceDelta ^ 3 :=
    div_le_div_of_nonneg_left (mul_nonneg ceA_pos.le (sq_nonneg _))
      (pow_pos ceDelta_pos 3) (pow_le_pow_left₀ ceDelta_pos.le hS 3)
  have hval : ceA * ceEta ^ 2 / ceDelta ^ 3 = 1 / 16 := ceA_mul_ceEta_sq_div_ceDelta_cube
  linarith

private lemma ceF_bregmanSymm_ge_sq (x y : EuclideanSpace ℝ (Fin 1)) :
    (x 0 - y 0) ^ 2 ≤ bregmanSymm ceF x y := by
  rw [bregmanSymm_def, ceF_grad, ceF_grad, ← sub_smul, inner_smul_left, conj_trivial,
    inner_ceE0_left, PiLp.sub_apply]
  have hder : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ cePhi' τ - τ) (cePhi'' t - 1) t :=
    fun t ↦ (hasDerivAt_cePhi' t).sub (hasDerivAt_id t)
  have hmono : Monotone (fun t : ℝ ↦ cePhi' t - t) :=
    monotone_of_deriv_nonneg (fun t ↦ (hder t).differentiableAt) fun t ↦ by
      rw [(hder t).deriv]; linarith [cePhi''_ge_one t]
  rcases le_total (y 0) (x 0) with hyx | hxy
  · have hm := hmono hyx
    have hmul : 0 ≤ ((cePhi' (x 0) - cePhi' (y 0)) - (x 0 - y 0)) * (x 0 - y 0) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hyx)
    linarith
  · have hm := hmono hxy
    have hmul : 0 ≤ ((cePhi' (y 0) - cePhi' (x 0)) - (y 0 - x 0)) * (y 0 - x 0) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hxy)
    linarith

private lemma ceF_bregmanMax_bounds :
    1 ≤ bregmanMax ceF ceE0 ∧ HasBoundedBregman ceF ceE0 12 := by
  have hV12 : HasBoundedBregman ceF ceE0 12 := by
    rw [hasBoundedBregman_iff]; refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
    rw [bregmanSymm_def, ceF_grad, ceF_grad, ← sub_smul, inner_smul_left, conj_trivial,
      inner_ceE0_left, PiLp.sub_apply]
    have hpx := cePhi'_abs_le (ceF_initialLevelSet_abs_le hx)
    have hpy := cePhi'_abs_le (ceF_initialLevelSet_abs_le hy)
    have h1 : |cePhi' (x 0) - cePhi' (y 0)| ≤ 4 := (abs_sub _ _).trans (by linarith)
    have h2 : |x 0 - y 0| ≤ 3 := (abs_sub _ _).trans
      (by linarith [ceF_initialLevelSet_abs_le hx, ceF_initialLevelSet_abs_le hy])
    calc (cePhi' (x 0) - cePhi' (y 0)) * (x 0 - y 0)
        ≤ |(cePhi' (x 0) - cePhi' (y 0)) * (x 0 - y 0)| := le_abs_self _
      _ = |cePhi' (x 0) - cePhi' (y 0)| * |x 0 - y 0| := abs_mul _ _
      _ ≤ 4 * 3 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 12 := by norm_num
  have hmem : bregmanSymm ceF ceE0 0 ∈ bregmanMaxSet ceF ceE0 := by
    rw [bregmanMaxSet_def]
    exact ⟨ceE0, self_mem_initialLevelSet ceF ceE0, 0,
      mem_initialLevelSet_iff.mpr (ceF_min (mem_univ ceE0)), rfl⟩
  have h1 : 1 ≤ bregmanSymm ceF ceE0 0 := by
    rw [bregmanSymm_def, ceF_grad, ceF_grad, ← sub_smul, inner_smul_left, conj_trivial,
      inner_ceE0_left]
    have he0 : ceE0 0 = 1 := by simp [ceE0]
    simp only [sub_zero, PiLp.zero_apply, he0, cePhi'_zero, mul_one]
    exact cePhi'_one_bounds.1
  have hmax : bregmanSymm ceF ceE0 0 ≤ bregmanMax ceF ceE0 := by
    rw [bregmanMax_def]; exact le_csSup hV12.bddAbove_bregmanMaxSet hmem
  exact ⟨h1.trans hmax, hV12⟩

private lemma ceF_relativeSize_three_bounds :
    HasBoundedRelativeSize ceF ceE0 3 (bregmanMax ceF ceE0) (relativeSize ceF ceE0 3) ∧
      0 < relativeSize ceF ceE0 3 ∧ relativeSize ceF ceE0 3 ≤ 5 * (2 : ℝ) ^ 40 := by
  have ⟨hV1, hV12⟩ := ceF_bregmanMax_bounds
  have hbddV := hV12.bddAbove_bregmanMaxSet
  have hV_le : bregmanMax ceF ceE0 ≤ 12 := hV12.bregmanMax_le
  have hrel_up : HasBoundedRelativeSize ceF ceE0 3 12 (5 * (2 : ℝ) ^ 40) := by
    rw [hasBoundedRelativeSize_iff]
    refine ⟨by norm_num, by positivity, hV12, fun x hx y hy ↦ ?_⟩
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      ceF_localNorm, mul_pow]
    have hφ2 : cePhi'' (x 0) ≤ 2 * ceMq := by
      have h1 := ceMq_ge_one
      linarith [cePhi''_le (x 0)]
    have hsqrt_le : Real.sqrt (cePhi'' (x 0)) ≤ Real.sqrt 2 * (2 : ℝ) ^ 40 := by
      calc Real.sqrt (cePhi'' (x 0))
          ≤ Real.sqrt (2 * ((2 : ℝ) ^ 40) ^ 2) := Real.sqrt_le_sqrt (two_mul_ceMq ▸ hφ2)
        _ = Real.sqrt 2 * (2 : ℝ) ^ 40 := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]
    have hsqrt3 : Real.sqrt (cePhi'' (x 0)) ^ 3 ≤ 3 * (2 : ℝ) ^ 120 := by
      have hpow3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3
      have h2_3 : (Real.sqrt 2 * (2 : ℝ) ^ 40) ^ 3 = (2 * Real.sqrt 2) * (2 : ℝ) ^ 120 := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        calc (Real.sqrt 2 * (2 : ℝ) ^ 40) ^ 3
            = (Real.sqrt 2 ^ 2 * Real.sqrt 2) * ((2 : ℝ) ^ 40) ^ 3 := by ring
          _ = (2 * Real.sqrt 2) * (2 : ℝ) ^ 120 := by rw [hsq2, ← pow_mul]
      have h2sqrt : 2 * Real.sqrt 2 ≤ 3 := by
        nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
      exact hpow3.trans (h2_3 ▸ mul_le_mul_of_nonneg_right h2sqrt (by positivity))
    have hd_abs : |x 0 - y 0| ≤ 3 := (abs_sub _ _).trans
      (by linarith [ceF_initialLevelSet_abs_le hx, ceF_initialLevelSet_abs_le hy])
    have hxy3 : |x 0 - y 0| ^ 3 ≤ 3 * bregmanSymm ceF x y := by
      calc |x 0 - y 0| ^ 3 = |x 0 - y 0| * |x 0 - y 0| ^ 2 := by ring
        _ ≤ 3 * (x 0 - y 0) ^ 2 := by
            rw [sq_abs]; exact mul_le_mul_of_nonneg_right hd_abs (sq_nonneg _)
        _ ≤ 3 * bregmanSymm ceF x y :=
            mul_le_mul_of_nonneg_left (ceF_bregmanSymm_ge_sq x y) (by norm_num)
    calc 12 * (Real.sqrt (cePhi'' (x 0)) ^ 3 * |(x - y) 0| ^ 3)
        = 12 * (Real.sqrt (cePhi'' (x 0)) ^ 3 * |x 0 - y 0| ^ 3) := by simp
      _ ≤ 12 * ((3 * (2 : ℝ) ^ 120) * (3 * bregmanSymm ceF x y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsqrt3 hxy3 (by positivity) (by positivity))
            (by norm_num)
      _ ≤ (5 * (2 : ℝ) ^ 40) ^ 3 * bregmanSymm ceF x y := by
          have hnn := ceF_hasPosDefHessian.bregmanSymm_nonneg x y
          have heq : (5 * (2 : ℝ) ^ 40) ^ 3 = 125 * (2 : ℝ) ^ 120 := by ring
          rw [heq]; nlinarith
  have hbddD : BddAbove (relativeSizeSet ceF ceE0 3) := by
    refine ⟨5 * (2 : ℝ) ^ 40, ?_⟩
    rintro r hr; rw [relativeSizeSet_def] at hr; rcases hr with ⟨x, hx, y, hy, hxy, rfl⟩
    have hβ := ceF_hasPosDefHessian.bregmanSymm_pos_iff.mpr hxy
    have hV_nn := ceF_hasPosDefHessian.bregmanMax_nonneg ceE0
    have hnn : 0 ≤ localNorm ceF x (x - y) *
        (bregmanMax ceF ceE0 / bregmanSymm ceF x y) ^ (1 / 3 : ℝ) :=
      mul_nonneg (localNorm_nonneg ceF x (x - y)) (Real.rpow_nonneg (div_nonneg hV_nn hβ.le) _)
    have hpow3 : (localNorm ceF x (x - y) *
        (bregmanMax ceF ceE0 / bregmanSymm ceF x y) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) ≤
        (5 * (2 : ℝ) ^ 40) ^ (3 : ℝ) := by
      rw [Real.mul_rpow (localNorm_nonneg _ _ _) (Real.rpow_nonneg (div_nonneg hV_nn hβ.le) _),
        ← Real.rpow_mul (div_nonneg hV_nn hβ.le), show (1 / 3 : ℝ) * 3 = 1 by norm_num,
        Real.rpow_one, mul_div_assoc', div_le_iff₀ hβ]
      have h1 := mul_le_mul_of_nonneg_right hV_le
        (Real.rpow_nonneg (localNorm_nonneg ceF x (x - y)) 3)
      have h2 := hrel_up.mul_localNorm_rpow_le hx hy
      linarith
    calc _ = ((localNorm ceF x (x - y) *
          (bregmanMax ceF ceE0 / bregmanSymm ceF x y) ^ (1 / 3 : ℝ)) ^ (3 : ℝ)) ^
          (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul hnn, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ ((5 * (2 : ℝ) ^ 40) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hnn 3) hpow3 (by norm_num)
      _ = 5 * (2 : ℝ) ^ 40 := by
          rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
            Real.rpow_one]
  have hrel_exact :=
    ceF_hasPosDefHessian.hasBoundedRelativeSize_relativeSize (by norm_num) hbddV hbddD
  have hD_le : relativeSize ceF ceE0 3 ≤ 5 * (2 : ℝ) ^ 40 :=
    ceF_hasPosDefHessian.relativeSize_le_of_hasBoundedRelativeSize hrel_up
  have hD_pos : 0 < relativeSize ceF ceE0 3 := by
    have hm := hrel_exact.mul_localNorm_rpow_le (self_mem_initialLevelSet ceF ceE0)
      (mem_initialLevelSet_iff.mpr (ceF_min (mem_univ ceE0)))
    have hln_pos : 0 < localNorm ceF ceE0 (ceE0 - 0) :=
      (ceF_hasPosDefHessian.localNorm_pos_iff ceE0).mpr (by
        intro h; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
        simp [ceE0] at h0)
    have hprod_pos : 0 < bregmanMax ceF ceE0 * localNorm ceF ceE0 (ceE0 - 0) ^ (3 : ℝ) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos hln_pos 3)
    have hpow_pos : 0 < relativeSize ceF ceE0 3 ^ (3 : ℝ) :=
      pos_of_mul_pos_left (lt_of_lt_of_le hprod_pos hm)
        (ceF_hasPosDefHessian.bregmanSymm_nonneg ceE0 0)
    by_contra hle
    have h0 : relativeSize ceF ceE0 3 = 0 :=
      le_antisymm (not_lt.mp hle) (ceF_hasPosDefHessian.relativeSize_nonneg ceE0 3)
    rw [h0, Real.zero_rpow (by norm_num)] at hpow_pos
    exact lt_irrefl 0 hpow_pos
  exact ⟨hrel_exact, hD_pos, hD_le⟩

private noncomputable def ceSeq : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => ceE0
  | 1 => (1 - ceDelta) • ceE0
  | _ + 2 => 0

private lemma ceSeq_zero_coord : (ceSeq 0) 0 = 1 := by simp [ceSeq, ceE0]

private lemma ceSeq_one_coord : (ceSeq 1) 0 = 1 - ceDelta := by simp [ceSeq, ceE0]

private lemma ceSeq_ge_two {n : ℕ} (hn : 2 ≤ n) : ceSeq n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

private lemma ceSeq_hasOneStepDecrease :
    HasOneStepDecrease ceF ceSeq 2 ((1 / 2 : ℝ) * (1 / (9 * ceMq)) ^ (1 / (2 - 1 : ℝ))) := by
  rw [hasOneStepDecrease_iff]; intro k
  rw [show ((2 : ℝ) - 2) / (2 - 1) = 0 by norm_num, Real.rpow_zero, div_one,
    show ((2 : ℝ) - 1) = 1 by norm_num, div_one, Real.rpow_one]
  rcases k with _ | _ | m
  · rw [ceF_localDualNorm_sq, ceF_grad, ceSeq_one_coord, ceSeq_zero_coord]
    simp only [PiLp.smul_apply, smul_eq_mul, show ceE0 0 = 1 by simp [ceE0], mul_one]
    have hg_sq : cePhi' (1 - ceDelta) ^ 2 ≤ 4 := by
      nlinarith [cePhi'_sub_delta_bounds.1, cePhi'_sub_delta_bounds.2]
    have hdiv : cePhi' (1 - ceDelta) ^ 2 / cePhi'' 1 ≤ 4 / ceMq :=
      div_le_div₀ (by norm_num) hg_sq ceMq_pos cePhi''_one_ge
    have hstep_le :
        (1 / 2 : ℝ) * (1 / (9 * ceMq)) * (cePhi' (1 - ceDelta) ^ 2 / cePhi'' 1) ≤
          (1 / 2 : ℝ) * ceDelta :=
      (mul_le_mul_of_nonneg_left hdiv (by positivity [ceMq_pos])).trans
        ce_inv_nine_ceMq_sq_le_ceDelta
    have hf_diff : (1 / 2 : ℝ) * ceDelta ≤ ceF (ceSeq 0) - ceF (ceSeq 1) := by
      change (1 / 2 : ℝ) * ceDelta ≤ cePhi ((ceSeq 0) 0) - cePhi ((ceSeq 1) 0)
      rw [ceSeq_zero_coord, ceSeq_one_coord]; exact cePhi_one_sub_delta_bounds.1
    linarith
  · rw [ceSeq_ge_two (by decide : 2 ≤ 0 + 1 + 1), ceF_grad,
      show (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 by simp, cePhi'_zero, zero_smul,
      localDualNorm_zero, zero_pow two_ne_zero, mul_zero]
    exact sub_nonneg.mpr (ceF_min (mem_univ _))
  · rw [ceSeq_ge_two (by omega : 2 ≤ m + 2), ceSeq_ge_two (by omega : 2 ≤ m + 2 + 1), ceF_grad,
      show (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 by simp, cePhi'_zero, zero_smul,
      localDualNorm_zero, zero_pow two_ne_zero, mul_zero, sub_self]

end LemmaNineWitness

/-! ### Discrepancy counterexamples (`UN.tex`, lines 1285, 1319, 1324, 1351–1363) -/

section DiscrepancyCounterexamples

/-- Counterexample refuting the next-point dual norm `‖∇f(x_{k+1})‖_{x_{k+1}}^{*2}` in Lemma 10
(`\label{le:strictly_one_step}`, `UN.tex`, line 1285, `arXiv:2405.18926v2`). -/
theorem exists_counterexample_lemma_nine_next_norm :
    ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin d)) (x_star : EuclideanSpace ℝ (Fin d))
      (k : ℕ) (q M_q s V D_s : ℝ),
      IsLocalHolderSmoothQ f q M_q ∧ 0 < M_q ∧ IsMinOn f Set.univ x_star ∧
      V = bregmanMax f (x 0) ∧ D_s = relativeSize f (x 0) s ∧
      HasBoundedRelativeSize f (x 0) s V D_s ∧
      2 ≤ q ∧ q ≤ 4 ∧ q < s ∧
      HasOneStepDecrease f x q ((1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1))) ∧
      0 < f (x (k + 1)) - f x_star ∧
      1 / ((relRateExp q s - 1) * (f (x (k + 1)) - f x_star) ^ (relRateExp q s - 1)) -
          1 / ((relRateExp q s - 1) * (f (x k) - f x_star) ^ (relRateExp q s - 1)) <
        relRateConst q s V M_q D_s 1 *
          (localDualNorm f (x (k + 1)) (gradient f (x (k + 1))) ^ 2 /
            localDualNorm f (x k) (gradient f (x k)) ^ 2) := by
  have hg0 : (gradient ceF (ceSeq 0)) 0 = cePhi' 1 := by
    rw [ceF_grad, ceSeq_zero_coord]; simp [ceE0]
  have hg1 : (gradient ceF (ceSeq 1)) 0 = cePhi' (1 - ceDelta) := by
    rw [ceF_grad, ceSeq_one_coord]; simp [ceE0]
  let V := bregmanMax ceF ceE0
  let D_s := relativeSize ceF ceE0 3
  have ⟨hV1, _⟩ := ceF_bregmanMax_bounds
  obtain ⟨hrel, hDs_pos, hDs_le⟩ := ceF_relativeSize_three_bounds
  have hf1_pos : 0 < ceF (ceSeq 1) - ceF 0 := by
    change 0 < cePhi ((ceSeq 1) 0) - cePhi 0; rw [ceSeq_one_coord, cePhi_zero, sub_zero]
    linarith [cePhi_sub_delta_ge]
  refine ⟨1, ceF, ceSeq, 0, 0, 2, ceMq, 3, V, D_s, ceF_isLocalHolderSmoothQ, ceMq_pos, ceF_min,
    rfl, rfl, hrel, le_rfl, by norm_num, by norm_num, ceSeq_hasOneStepDecrease, hf1_pos, ?_⟩
  let f0 := ceF (ceSeq 0) - ceF 0
  let f1 := ceF (ceSeq 1) - ceF 0
  have hf0_val : f0 = cePhi 1 := by
    change cePhi ((ceSeq 0) 0) - cePhi 0 = cePhi 1; rw [ceSeq_zero_coord, cePhi_zero, sub_zero]
  have hf1_val : f1 = cePhi (1 - ceDelta) := by
    change cePhi ((ceSeq 1) 0) - cePhi 0 = cePhi (1 - ceDelta)
    rw [ceSeq_one_coord, cePhi_zero, sub_zero]
  have hf0_ge : (1 / 2 : ℝ) ≤ f0 := hf0_val ▸ cePhi_one_ge
  have hf1_ge : (1 / 4 : ℝ) ≤ f1 := hf1_val ▸ cePhi_sub_delta_ge
  have hf1_lt_f0 : f1 ≤ f0 := by
    rw [hf0_val, hf1_val]; linarith [cePhi_one_sub_delta_bounds.1, ceDelta_pos]
  have hdiff_le : f0 - f1 ≤ 2 * ceDelta := by
    rw [hf0_val, hf1_val]; exact cePhi_one_sub_delta_bounds.2
  have hexp : relRateExp 2 3 - 1 = 1 / 3 := by rw [relRateExp_def]; norm_num
  have hexp' : relRateExp 2 3 = 4 / 3 := by rw [relRateExp_def]; norm_num
  rw [hexp]
  have h0_pos : 0 < f0 := by linarith
  have h1_pos : 0 < f1 := by linarith
  let a := f0 ^ (1 / 3 : ℝ)
  let b := f1 ^ (1 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos h0_pos _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos h1_pos _
  have ha3 : a ^ 3 = f0 := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul h0_pos.le]; norm_num
  have hb3 : b ^ 3 = f1 := by
    dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1_pos.le]; norm_num
  have hba : b ≤ a := Real.rpow_le_rpow h1_pos.le hf1_lt_f0 (by norm_num)
  have hdiff_fac : 3 * b ^ 2 * (a - b) ≤ f0 - f1 := by
    have hfac : f0 - f1 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by rw [← ha3, ← hb3]; ring
    have hpoly : 3 * b ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [ha_pos, hb_pos]
    have hmul := mul_le_mul_of_nonneg_right hpoly (sub_nonneg.mpr hba)
    linarith
  have ha_ge : (1 / 2 : ℝ) ≤ a := by
    have h18 : (1 / 8 : ℝ) ≤ f0 := by linarith
    have h := Real.rpow_le_rpow (by norm_num) h18 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hid : ((1 / 8 : ℝ) ^ (1 / 3 : ℝ)) = 1 / 2 := by
      rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith [hid]
  have hlhs_le : 1 / ((1 / 3 : ℝ) * b) - 1 / ((1 / 3 : ℝ) * a) ≤ 16 * ceDelta := by
    have heq : 1 / ((1 / 3 : ℝ) * b) - 1 / ((1 / 3 : ℝ) * a) = 3 * (a - b) / (a * b) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [heq]
    have hnum : 3 * (a - b) * b ^ 2 ≤ 2 * ceDelta := by linarith [hdiff_fac, hdiff_le]
    have hmul : 3 * (a - b) * (a * b ^ 3) ≤ 2 * ceDelta * (a * b) := by
      have hid : 3 * (a - b) * (a * b ^ 3) = (3 * (a - b) * b ^ 2) * (a * b) := by ring
      rw [hid]; exact mul_le_mul_of_nonneg_right hnum (mul_pos ha_pos hb_pos).le
    have hden_ge : 1 / 8 ≤ a * f1 := by nlinarith [ha_ge, hf1_ge]
    have hdiv_1 : 3 * (a - b) / (a * b) ≤ 2 * ceDelta / (a * f1) := by
      rw [div_le_div_iff₀ (mul_pos ha_pos hb_pos) (mul_pos ha_pos h1_pos), ← hb3]; exact hmul
    have hdiv_2 : 2 * ceDelta / (a * f1) ≤ 16 * ceDelta := by
      rw [div_le_iff₀ (mul_pos ha_pos h1_pos)]; nlinarith [hden_ge, ceDelta_pos]
    exact hdiv_1.trans hdiv_2
  have hω_ge : 1 / (450 * (2 : ℝ) ^ 160) ≤ relRateConst 2 3 V ceMq D_s 1 := by
    rw [relRateConst_def, hexp', mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
      div_one, Real.rpow_one, mul_assoc]
    have h1 : (1 : ℝ) ≤ (3 / (3 - 1 : ℝ)) ^ (4 / 3 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hV_pow : (1 : ℝ) ≤ V ^ ((2 : ℝ) / 3) := Real.one_le_rpow hV1 (by norm_num)
    have hDs_sq : D_s ^ (2 : ℝ) ≤ (5 * (2 : ℝ) ^ 40) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hDs_pos.le hDs_le 2
    have hden_le : 9 * ceMq * D_s ^ (2 : ℝ) ≤ 9 * ceMq * (5 * (2 : ℝ) ^ 40) ^ 2 :=
      mul_le_mul_of_nonneg_left hDs_sq (by positivity [ceMq_pos])
    have hfrac_ge : 1 / (9 * ceMq * (5 * (2 : ℝ) ^ 40) ^ 2) ≤
        V ^ ((2 : ℝ) / 3) / (9 * ceMq * D_s ^ (2 : ℝ)) :=
      div_le_div₀ (by positivity) hV_pow (by positivity [ceMq_pos, hDs_pos]) hden_le
    have hprod : 1 / (9 * ceMq * (5 * (2 : ℝ) ^ 40) ^ 2) ≤
        (3 / (3 - 1 : ℝ)) ^ (4 / 3 : ℝ) * (V ^ ((2 : ℝ) / 3) / (9 * ceMq * D_s ^ (2 : ℝ))) := by
      calc _ ≤ 1 * (V ^ ((2 : ℝ) / 3) / (9 * ceMq * D_s ^ (2 : ℝ))) := by simpa using hfrac_ge
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity [ceMq_pos, hDs_pos])
    have hval : (1 / 2 : ℝ) * (1 / (9 * ceMq * (5 * (2 : ℝ) ^ 40) ^ 2)) =
        1 / (450 * (2 : ℝ) ^ 160) := by unfold ceMq; ring
    rw [← hval]
    exact mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hrat_ge : (2 : ℝ) ^ 80 / 32 ≤
      localDualNorm ceF (ceSeq 1) (gradient ceF (ceSeq 1)) ^ 2 /
        localDualNorm ceF (ceSeq 0) (gradient ceF (ceSeq 0)) ^ 2 := by
    rw [ceF_localDualNorm_sq, ceF_localDualNorm_sq, hg0, hg1, ceSeq_zero_coord, ceSeq_one_coord]
    have hnum_ge : (1 / 8 : ℝ) ≤ cePhi' (1 - ceDelta) ^ 2 / cePhi'' (1 - ceDelta) := by
      have hsq : (1 / 4 : ℝ) ≤ cePhi' (1 - ceDelta) ^ 2 := by
        nlinarith [cePhi'_sub_delta_bounds.1]
      rw [le_div_iff₀ (by linarith [cePhi''_ge_one (1 - ceDelta)])]
      nlinarith [cePhi''_sub_delta_le]
    have hden_le : cePhi' 1 ^ 2 / cePhi'' 1 ≤ 4 / (2 : ℝ) ^ 80 := by
      have hsq : cePhi' 1 ^ 2 ≤ 4 := by nlinarith [cePhi'_one_bounds.1, cePhi'_one_bounds.2]
      exact div_le_div₀ (by norm_num) hsq ceMq_pos cePhi''_one_ge
    have hden_pos : 0 < cePhi' 1 ^ 2 / cePhi'' 1 :=
      div_pos (sq_pos_of_pos (by linarith [cePhi'_one_bounds.1]))
        (by linarith [cePhi''_ge_one 1])
    have hnum_nn : 0 ≤ cePhi' (1 - ceDelta) ^ 2 / cePhi'' (1 - ceDelta) :=
      div_nonneg (sq_nonneg _) (by linarith [cePhi''_ge_one (1 - ceDelta)])
    calc (2 : ℝ) ^ 80 / 32 = (1 / 8 : ℝ) / (4 / (2 : ℝ) ^ 80) := by ring
      _ ≤ (cePhi' (1 - ceDelta) ^ 2 / cePhi'' (1 - ceDelta)) / (cePhi' 1 ^ 2 / cePhi'' 1) :=
          div_le_div₀ hnum_nn hnum_ge hden_pos hden_le
  have hrhs_ge : 1 / (14400 * (2 : ℝ) ^ 80) ≤
      relRateConst 2 3 V ceMq D_s 1 *
        (localDualNorm ceF (ceSeq 1) (gradient ceF (ceSeq 1)) ^ 2 /
          localDualNorm ceF (ceSeq 0) (gradient ceF (ceSeq 0)) ^ 2) := by
    have hval : (1 / (450 * (2 : ℝ) ^ 160)) * ((2 : ℝ) ^ 80 / 32) =
        1 / (14400 * (2 : ℝ) ^ 80) := by ring
    exact hval ▸ mul_le_mul hω_ge hrat_ge (by positivity) (relRateConst_nonneg (by norm_num)
      (by linarith) ceMq_pos.le hDs_pos.le zero_le_one)
  have hgap : 16 * ceDelta < 1 / (14400 * (2 : ℝ) ^ 80) := ce_gap_zpow
  change 1 / ((1 / 3 : ℝ) * b) - 1 / ((1 / 3 : ℝ) * a) < _
  linarith

private lemma log_div_le_sub_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / b) ≤ a / b - 1 :=
  Real.log_le_sub_one_of_pos (div_pos ha hb)

private lemma log_four_lt_two : Real.log 4 < 2 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h4 : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) < (3 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp (1 / 2 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      _ = Real.exp ((4 : ℕ) * (1 / 2 : ℝ)) := (Real.exp_nat_mul (1 / 2 : ℝ) 4).symm
      _ = Real.exp 2 := by norm_num
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4

/-- Counterexample refuting placing `γ` in the numerator of Theorem 9 (`\label{th:linrate_1}`,
`s = q`, `UN.tex`, line 1324, `arXiv:2405.18926v2`). -/
theorem exists_counterexample_theorem_seven_gamma_numerator :
    ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x₀ x_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) (q M_q V D D_q γ ε : ℝ),
      IsLocalHolderSmoothQ f q M_q ∧ 0 < M_q ∧ IsMinOn f Set.univ x_star ∧
      D = levelSetDiam f x₀ ∧ HasBoundedLevelSet f x₀ D ∧
      V = bregmanMax f x₀ ∧ D_q = relativeSize f x₀ q ∧
      HasBoundedRelativeSize f x₀ q V D_q ∧
      HasBoundedHessianChange f (rnSeq f q M_q x₀) γ ∧
      1 ≤ k ∧ 0 < ε ∧
      (∀ t ≤ k, ε ≤ f (rnSeq f q M_q x₀ t) - f x_star) ∧
      2 * γ * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          Real.log ((f x₀ - f x_star) / ε) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) * D / ε) < (k : ℝ) := by
  let ε : ℝ := (1 / 2 : ℝ) * (90 / 91 : ℝ) ^ 20
  refine ⟨1, ceHalfSq, ceE0, 0, 10, 2, 10, 4, 2, 2, 1 / 1000, ε,
    ceHalfSq_isLocalHolderSmoothQ_two, by norm_num, ceHalfSq_min, ceHalfSq_levelSetDiam,
    ceHalfSq_hasBoundedLevelSet, ceHalfSq_bregmanMax, ceHalfSq_relativeSize le_rfl,
    ceHalfSq_hasBoundedRelativeSize le_rfl le_rfl,
    ceHalfSq_hasBoundedHessianChange _ (by norm_num) (by norm_num), by decide,
    by dsimp [ε]; positivity, ceHalfSq_rnSeq_two_ge 10, ?_⟩
  rw [ceHalfSq_localDualNorm, ceHalfSq_grad, ceE0_norm]
  have hfx0 : ceHalfSq ceE0 - ceHalfSq 0 = 1 / 2 := by simp [ceHalfSq, ceE0_norm]
  rw [hfx0]
  have hlog1 : Real.log ((1 / 2 : ℝ) / ε) = 20 * Real.log (91 / 90) := by
    have heq : (1 / 2 : ℝ) / ε = (91 / 90 : ℝ) ^ 20 := by
      dsimp [ε]; rw [div_mul_cancel_left₀ (by norm_num), ← inv_pow, inv_div]
    rw [heq, Real.log_pow]; norm_num
  have hlog2 : Real.log (1 * (2 : ℝ) / ε) = Real.log 4 + 20 * Real.log (91 / 90) := by
    have heq : 1 * (2 : ℝ) / ε = 4 * (91 / 90 : ℝ) ^ 20 := by
      dsimp [ε]; rw [one_mul, div_mul_eq_div_div, show (2 : ℝ) / (1 / 2) = 4 by norm_num,
        div_eq_mul_inv, ← inv_pow, inv_div]
    rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have hlog_step : Real.log (91 / 90 : ℝ) ≤ 1 / 90 := by
    linarith [log_div_le_sub_one (by norm_num : (0 : ℝ) < 91) (by norm_num : (0 : ℝ) < 90)]
  rw [hlog1, hlog2, show ((2 : ℝ) - 1) = 1 by norm_num, div_one, Real.rpow_one, Real.rpow_two]
  linarith [log_four_lt_two]

/-- Counterexample refuting placing `γ` in the numerator of Theorem 9 (`\label{th:linrate_1}`,
`q < s`, `UN.tex`, line 1319, `arXiv:2405.18926v2`). -/
theorem exists_counterexample_theorem_seven_gt_gamma_numerator :
    ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x₀ x_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) (q M_q s V D D_s γ ε : ℝ),
      IsLocalHolderSmoothQ f q M_q ∧ 0 < M_q ∧ IsMinOn f Set.univ x_star ∧
      D = levelSetDiam f x₀ ∧ HasBoundedLevelSet f x₀ D ∧
      V = bregmanMax f x₀ ∧ D_s = relativeSize f x₀ s ∧
      HasBoundedRelativeSize f x₀ s V D_s ∧
      HasBoundedHessianChange f (rnSeq f q M_q x₀) γ ∧
      q < s ∧ 1 ≤ k ∧ 0 < ε ∧
      (∀ t ≤ k, ε ≤ f (rnSeq f q M_q x₀ t) - f x_star) ∧
      2 * γ * (s * (q - 1) / (s - q)) * ((s - 1) / s) ^ relRateExp q s *
          (9 * M_q * D_s ^ q / V ^ (q / s)) ^ (1 / (q - 1)) *
          (ε ^ (-(s - q) / (s * (q - 1))) - (f x₀ - f x_star) ^ (-(s - q) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) * D / ε) < (k : ℝ) := by
  let ε : ℝ := (1 / 2 : ℝ) * (90 / 91 : ℝ) ^ 20
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  refine ⟨1, ceHalfSq, ceE0, 0, 10, 2, 10, 3, 4, 2, 2, 1 / 1000, ε,
    ceHalfSq_isLocalHolderSmoothQ_two, by norm_num, ceHalfSq_min, ceHalfSq_levelSetDiam,
    ceHalfSq_hasBoundedLevelSet, ceHalfSq_bregmanMax, ceHalfSq_relativeSize (by norm_num),
    ceHalfSq_hasBoundedRelativeSize (by norm_num) le_rfl,
    ceHalfSq_hasBoundedHessianChange _ (by norm_num) (by norm_num), by norm_num, by decide,
    hε_pos, ceHalfSq_rnSeq_two_ge 10, ?_⟩
  rw [ceHalfSq_localDualNorm, ceHalfSq_grad, ceE0_norm]
  have hfx0 : ceHalfSq ceE0 - ceHalfSq 0 = 1 / 2 := by simp [ceHalfSq, ceE0_norm]
  rw [hfx0, show ((2 : ℝ) - 1) = 1 by norm_num, div_one, Real.rpow_one, Real.rpow_two]
  have hV_ge : 1 ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hfrac : 9 * (10 : ℝ) * 4 / (4 : ℝ) ^ ((2 : ℝ) / 3) ≤ 360 :=
    (div_le_self (by norm_num) hV_ge).trans (by norm_num)
  have heps_pow : ε ^ (-((3 : ℝ) - 2) / (3 * 1)) ≤ 2 := by
    have h1 : ε ^ (-((3 : ℝ) - 2) / (3 * 1)) = (1 / ε) ^ (1 / 3 : ℝ) := by
      rw [show -((3 : ℝ) - 2) / (3 * 1) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hε_pos.le,
        ← Real.inv_rpow hε_pos.le, ← one_div]
    have hle : 1 / ε ≤ 8 := by dsimp [ε]; norm_num
    rw [h1]
    calc (1 / ε) ^ (1 / 3 : ℝ) ≤ (8 : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = 2 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num
  have hdiff_pow :
      ε ^ (-((3 : ℝ) - 2) / (3 * 1)) - (1 / 2 : ℝ) ^ (-((3 : ℝ) - 2) / (3 * 1)) ≤ 2 := by
    linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (-((3 : ℝ) - 2) / (3 * 1))]
  have hterm1 : 2 * (1 / 1000 : ℝ) * (3 * 1 / (3 - 2)) *
      ((3 - 1) / 3 : ℝ) ^ relRateExp 2 3 * (9 * 10 * 4 / (4 : ℝ) ^ ((2 : ℝ) / 3)) *
      (ε ^ (-((3 : ℝ) - 2) / (3 * 1)) - (1 / 2 : ℝ) ^ (-((3 : ℝ) - 2) / (3 * 1))) ≤ 5 := by
    have hA : 2 * (1 / 1000 : ℝ) * (3 * 1 / (3 - 2)) * ((3 - 1) / 3 : ℝ) ^ relRateExp 2 3 ≤
        6 / 1000 := by
      have hpos : 0 ≤ 2 * (1 / 1000 : ℝ) * (3 * 1 / (3 - 2)) := by norm_num
      have hpow : ((3 - 1 : ℝ) / 3) ^ relRateExp 2 3 ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) (relRateExp_pos le_rfl (by norm_num)).le
      nlinarith
    have hAB : 2 * (1 / 1000 : ℝ) * (3 * 1 / (3 - 2)) * ((3 - 1) / 3 : ℝ) ^ relRateExp 2 3 *
        (9 * 10 * 4 / (4 : ℝ) ^ ((2 : ℝ) / 3)) ≤ (6 / 1000) * 360 :=
      mul_le_mul hA hfrac (by positivity) (by norm_num)
    have hdiff_nn : 0 ≤ ε ^ (-((3 : ℝ) - 2) / (3 * 1)) -
        (1 / 2 : ℝ) ^ (-((3 : ℝ) - 2) / (3 * 1)) := by
      have hsub : ε ≤ 1 / 2 := by dsimp [ε]; norm_num
      rw [show -((3 : ℝ) - 2) / (3 * 1) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hε_pos.le,
        Real.rpow_neg (by norm_num)]
      exact sub_nonneg.mpr (inv_anti₀ (Real.rpow_pos_of_pos hε_pos _)
        (Real.rpow_le_rpow hε_pos.le hsub (by norm_num)))
    nlinarith [mul_le_mul hAB hdiff_pow hdiff_nn (by norm_num)]
  have hlog2 : Real.log (1 * (2 : ℝ) / ε) = Real.log 4 + 20 * Real.log (91 / 90) := by
    have heq : 1 * (2 : ℝ) / ε = 4 * (91 / 90 : ℝ) ^ 20 := by
      dsimp [ε]; rw [one_mul, div_mul_eq_div_div, show (2 : ℝ) / (1 / 2) = 4 by norm_num,
        div_eq_mul_inv, ← inv_pow, inv_div]
    rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have hlog_step : Real.log (91 / 90 : ℝ) ≤ 1 / 90 := by
    linarith [log_div_le_sub_one (by norm_num : (0 : ℝ) < 91) (by norm_num : (0 : ℝ) < 90)]
  rw [hlog2]; linarith [log_four_lt_two]

/-- Counterexample refuting placing `γ` in the numerator of Theorem 10 (`\label{th:linrate2}`,
`UN.tex`, line 1355, `arXiv:2405.18926v2`), both with the repaired bracket and the literal
`(s / (s - 1)) ^ (s - 1)` bracket. -/
theorem exists_counterexample_theorem_eight_gamma_numerator :
    ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x₀ x_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) (q M_q s V D D_s γ ε δ : ℝ),
      IsLocalHolderSmoothQ f q M_q ∧ 0 < M_q ∧ IsMinOn f Set.univ x_star ∧
      D = levelSetDiam f x₀ ∧ HasBoundedLevelSet f x₀ D ∧
      V = bregmanMax f x₀ ∧ D_s = relativeSize f x₀ s ∧
      HasBoundedRelativeSize f x₀ s V D_s ∧
      HasBoundedHessianChange f (rnSeq f q M_q x₀) γ ∧
      s < q ∧ 1 ≤ k ∧ 0 < ε ∧ ε ≤ linrateThreshold s V D D_s ∧
      (∀ t ≤ k, ε ≤ f (rnSeq f q M_q x₀ t) - f x_star) ∧
      0 < δ ∧ (∀ t ≤ k, δ ≤ localDualNorm f (rnSeq f q M_q x₀ t)
        (gradient f (rnSeq f q M_q x₀ t))) ∧
      2 * γ * (q / s) * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
          (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1)) * (s * (q - 1) / (q - s)) *
          (1 - (s / q) *
            (((s - 1) / s) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s)) ^ ((q - s) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) / δ) < (k : ℝ) ∧
      2 * γ * (q / s) * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
          (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1)) * (s * (q - 1) / (q - s)) *
          (1 - (s / q) *
            ((s / (s - 1)) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s)) ^ ((q - s) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) / δ) < (k : ℝ) := by
  have hthresh : (9 / 32 : ℝ) ≤ linrateThreshold 2 4 2 2 := by
    rw [linrateThreshold_def]; norm_num
  refine ⟨1, ceHalfSq, ceE0, 0, 1, 3, 1, 2, 4, 2, 2, 1 / 10000, 9 / 32, 3 / 4,
    ceHalfSq_isLocalHolderSmoothQ_three, one_pos, ceHalfSq_min, ceHalfSq_levelSetDiam,
    ceHalfSq_hasBoundedLevelSet, ceHalfSq_bregmanMax, ceHalfSq_relativeSize le_rfl,
    ceHalfSq_hasBoundedRelativeSize le_rfl le_rfl,
    ceHalfSq_hasBoundedHessianChange _ (by norm_num) (by norm_num), by norm_num, le_rfl,
    by norm_num, hthresh, ceHalfSq_rnSeq_three_sub_min, by norm_num, ceHalfSq_rnSeq_three_dualNorm,
    ?_⟩
  rw [ceHalfSq_localDualNorm, ceHalfSq_grad, ceE0_norm]
  have hpref : 2 * (1 / 10000 : ℝ) * ((3 : ℝ) / 2) *
      (((2 : ℝ) - 1) / 2) ^ (((2 : ℝ) - 1) / (3 - 1)) *
      (9 * 1 * (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) - 2) / 4) ^ (1 / ((3 : ℝ) - 1)) *
      (2 * (3 - 1) / (3 - 2)) = 9 / 2500 := by
    have hmul_pow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (18 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) * 18 = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_three]
      norm_num
    have heq : (9 * 1 * (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) - 2) / 4 : ℝ) = 18 := by norm_num
    rw [heq, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
      show ((2 : ℝ) - 1) / ((3 : ℝ) - 1) = 1 / 2 by norm_num,
      show (1 : ℝ) / ((3 : ℝ) - 1) = 1 / 2 by norm_num]
    calc _ = 2 * (1 / 10000 : ℝ) * (3 / 2) *
          ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (18 : ℝ) ^ (1 / 2 : ℝ)) * 4 := by norm_num; ring
      _ = 9 / 2500 := by rw [hmul_pow]; norm_num
  have hlog : Real.log ((1 : ℝ) / (3 / 4)) ≤ 1 / 3 := by
    rw [one_div, inv_div]
    linarith [log_div_le_sub_one (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 3)]
  have hb1 : 1 - (2 / 3 : ℝ) * (((2 - 1) / 2 : ℝ) ^ (2 - 1 : ℝ) * (2 : ℝ) ^ (2 : ℝ) * (9 / 32) /
      (4 * (2 : ℝ) ^ (2 : ℝ))) ^ ((3 - 2 : ℝ) / (2 * (3 - 1))) ≤ 1 :=
    sub_le_self _ (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
  have hb2 : 1 - (2 / 3 : ℝ) * ((2 / (2 - 1 : ℝ)) ^ (2 - 1 : ℝ) * (2 : ℝ) ^ (2 : ℝ) * (9 / 32) /
      (4 * (2 : ℝ) ^ (2 : ℝ))) ^ ((3 - 2 : ℝ) / (2 * (3 - 1))) ≤ 1 :=
    sub_le_self _ (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
  have hm1 := mul_le_mul_of_nonneg_left hb1 (by norm_num : (0 : ℝ) ≤ 9 / 2500)
  have hm2 := mul_le_mul_of_nonneg_left hb2 (by norm_num : (0 : ℝ) ≤ 9 / 2500)
  rw [hpref]; push_cast
  exact ⟨by linarith, by linarith⟩

end DiscrepancyCounterexamples

end Papers.arxiv_2405_18926
