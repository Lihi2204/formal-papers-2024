module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06778.QuasiNewtonWitnesses

import Mathlib.Analysis.Matrix.PosDef

/-!
# Formalization Counterexamples for `arXiv:2402.06778v1`

Proves explicit standard-Lean-axioms counterexamples justifying each repaired condition documented
in `Papers/arxiv-2402.06778/README.md` (`## Formalization Notes`), while re-exporting all
quasi-Newton bridges and joint non-vacuity witnesses from `QuasiNewtonWitnesses.lean`:

* `metropolisHastings_self_inclusive_diag_counterexample` (`sections/problem.tex:48`),
* `dqn_printed_bound_diverges_counterexample` (`sections/convergence_analysis.tex:6,28`),
* `dqn_nonuniform_mu_stalling_counterexample` (`sections/distributed_algorithm.tex:49`),
* `dqn_theorem2_normalization_counterexample` (`sections/convergence_analysis.tex:62`),
* `ecdqn_rank_deficient_kkt_counterexample` & `ecdqn_large_stepsize_diverges_counterexample`
  (`sections/distributed_constrained_optimization.tex:149-154`).
-/

namespace Papers.arxiv_2402_06778

open Filter Topology
open scoped InnerProductSpace Matrix

public section

/-! ### Standard-Lean-Axioms Formalization Counterexamples -/

section FormalizationCounterexamples

private lemma kronIdMap_const_of_mem_doublyStochastic {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (u : EuclideanSpace ℝ κ) :
    kronIdMap W (WithLp.toLp 2 fun _ : ι ↦ u) = WithLp.toLp 2 fun _ : ι ↦ u := by
  ext i r
  have hrow := sum_row_of_mem_doublyStochastic hW i
  simp [kronIdMap_apply, ← Finset.sum_smul, hrow]

private lemma isConsensusMixing_meanProjMatrix_two :
    IsConsensusMixing (meanProjMatrix (Fin 2)) := by
  have hds : meanProjMatrix (Fin 2) ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by simp [meanProjMatrix_apply],
      fun i ↦ by simp [meanProjMatrix_apply],
      fun j ↦ by simp [meanProjMatrix_apply]⟩
  exact (isConsensusMixing_iff _).mpr
    ⟨hds, by rw [mixingRate_def, sub_self, Matrix.spectralNorm_zero]; norm_num⟩

/-- **Formalization Note 1 (`sections/problem.tex:48`, `arXiv:2402.06778v1`)**: if the
Metropolis–Hastings diagonal literally sums over all vertices `r : Fin 2` including `r = i`, then
on `⊤ : SimpleGraph (Fin 2)` with `ε = 1` the off-diagonal weight is `1 / 2`, the self-inclusive
diagonal relation `w i i = 1 - ∑ r : Fin 2, w i r` forces `w 0 0 = 1 / 4`, and row sum `3 / 4 ≠ 1`,
violating `doublyStochastic ℝ (Fin 2)`. -/
theorem metropolisHastings_self_inclusive_diag_counterexample
    (w : Fin 2 → Fin 2 → ℝ)
    (hoff : ∀ i j : Fin 2, i ≠ j →
      w i j = if (⊤ : SimpleGraph (Fin 2)).Adj i j then
        (max ((⊤ : SimpleGraph (Fin 2)).degree i : ℝ)
          ((⊤ : SimpleGraph (Fin 2)).degree j : ℝ) + 1)⁻¹ else 0)
    (hdiag : ∀ i : Fin 2, w i i = 1 - ∑ r : Fin 2, w i r) :
    ∑ j : Fin 2, w 0 j = 3 / 4 ∧ Matrix.of w ∉ doublyStochastic ℝ (Fin 2) := by
  have h01 : w 0 1 = 1 / 2 := by
    have h := hoff 0 1 (by decide)
    have hdeg0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
    have hdeg1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    simp only [hadj, ↓reduceIte, hdeg0, hdeg1, Nat.cast_one, max_self] at h
    norm_num [h]
  have hd0 := hdiag 0
  rw [Fin.sum_univ_two, h01] at hd0
  have hw00 : w 0 0 = 1 / 4 := by linarith
  have hrow : ∑ j : Fin 2, w 0 j = 3 / 4 := by
    rw [Fin.sum_univ_two, hw00, h01]; norm_num
  refine ⟨hrow, fun hds ↦ ?_⟩
  have h1 := sum_row_of_mem_doublyStochastic hds 0
  simp only [Matrix.of_apply] at h1
  linarith

/-- **Formalization Note 3 (`sections/convergence_analysis.tex:6,28` &
`appendices/appendix.tex:115,159`, `arXiv:2402.06778v1`)**:
1. On consensus `W = meanProjMatrix (Fin 2)`, `mixingRate W = 0`, making the printed denominator
   `λ ^ 3` vanish.
2. On `W = !![5/8, 3/8; 3/8, 5/8]` (`mixingRate W = 1 / 4 < 1`), `α_const = 3` satisfies both
   printed thresholds in Lemma 1 and Remark 1, yet the DQN sequence on `f_i(x) = (1/2) ‖x‖^2` with
   `C k i = 1` diverges exponentially (`x k i = (-2)^k • e₀`). -/
theorem dqn_printed_bound_diverges_counterexample :
    let W0 := meanProjMatrix (Fin 2)
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 8, 3 / 8; 3 / 8, 5 / 8]
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
    let C : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let α : ℕ → Fin 2 → ℝ := fun _ _ ↦ 3
    IsConsensusMixing W0 ∧ mixingRate W0 = 0 ∧
    IsConsensusMixing W ∧ mixingRate W = 1 / 4 ∧
    IsSmoothConvexCoercive f g (fun _ ↦ 1) ∧
    (∀ k i, HasSpectralBounds (C k i) 1 1) ∧
    IsBoundedStepSchedule α 3 1 ∧
    (3 : ℝ) < (1 - mixingRate W) / (2 * mixingRate W ^ 3 * 1 * Real.sqrt 2) ∧
    (3 : ℝ) < (1 - mixingRate W) / (mixingRate W ^ 3 * 1 * (1 + 1) * Real.sqrt 2) ∧
    ∃ x v z d : ℕ → AgentState (Fin 2) (Fin 2),
      IsDQNSequence W g x v z d C α ∧
      (∀ k i, ‖x k i‖ = (2 : ℝ) ^ k) ∧
      ¬ Tendsto (fun k ↦ ‖agentMeanVec (jointGrad g (x k))‖) atTop (nhds 0) := by
  intro W0 W f g C α
  have hW0_ds : W0 ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by simp [W0, meanProjMatrix_apply],
      fun i ↦ by simp [W0, meanProjMatrix_apply],
      fun j ↦ by simp [W0, meanProjMatrix_apply]⟩
  have hW0_lam : mixingRate W0 = 0 := by
    rw [mixingRate_def, sub_self, Matrix.spectralNorm_zero]
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num,
      fun i ↦ by fin_cases i <;> simp [W, Fin.sum_univ_two] <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [W, Fin.sum_univ_two] <;> norm_num⟩
  have hW_lam : mixingRate W = 1 / 4 := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := W - meanProjMatrix (Fin 2)
    have hM_val : M 0 0 = 1 / 8 ∧ M 0 1 = -1 / 8 ∧ M 1 0 = -1 / 8 ∧ M 1 1 = 1 / 8 := by
      simp [M, W, meanProjMatrix_apply]; norm_num
    have hle : mixingRate W ≤ 1 / 4 := by
      rw [mixingRate_def, Matrix.spectralNorm_le_iff (by norm_num)]
      intro u
      have hsq : ‖M.toEuclideanLin u‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖u‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
          Fin.sum_univ_two]
        have hu0 : (M.toEuclideanLin u) 0 = (1 / 8 : ℝ) * (u 0 - u 1) := by
          change (M *ᵥ u.ofLp) 0 = _
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM_val.1, hM_val.2.1]; ring
        have hu1 : (M.toEuclideanLin u) 1 = -(1 / 8 : ℝ) * (u 0 - u 1) := by
          change (M *ᵥ u.ofLp) 1 = _
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM_val.2.2.1, hM_val.2.2.2]; ring
        simp only [Real.norm_eq_abs, sq_abs, hu0, hu1]
        nlinarith [sq_nonneg (u 0 + u 1)]
      nlinarith [norm_nonneg (M.toEuclideanLin u), norm_nonneg u]
    have hge : 1 / 4 ≤ mixingRate W := by
      let u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
      have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm M u0
      have hu0_sq : ‖u0‖ ^ 2 = 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [u0]; norm_num
      have hMu0_sq : ‖M.toEuclideanLin u0‖ ^ 2 = 1 / 8 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have h0 : (M.toEuclideanLin u0) 0 = 1 / 4 := by
          change (M *ᵥ u0.ofLp) 0 = _
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM_val.1, hM_val.2.1, u0]; norm_num
        have h1 : (M.toEuclideanLin u0) 1 = -1 / 4 := by
          change (M *ᵥ u0.ofLp) 1 = _
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM_val.2.2.1, hM_val.2.2.2, u0]
          norm_num
        simp only [Real.norm_eq_abs, sq_abs, h0, h1]; norm_num
      have hsq : (1 / 4 : ℝ) ^ 2 * ‖u0‖ ^ 2 ≤ (mixingRate W) ^ 2 * ‖u0‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hbd 2
        rw [mul_pow, ← mixingRate_def] at this
        linarith [hu0_sq, hMu0_sq]
      nlinarith [mixingRate_nonneg W, hu0_sq]
    exact le_antisymm hle hge
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hrem_lt : (3 : ℝ) < (1 - mixingRate W) / (2 * mixingRate W ^ 3 * 1 * Real.sqrt 2) := by
    rw [hW_lam]
    have hden_pos : 0 < 2 * (1 / 4 : ℝ) ^ 3 * 1 * Real.sqrt 2 := by positivity
    rw [lt_div_iff₀ hden_pos]
    nlinarith [hsqrt2_lt]
  have hf : IsSmoothConvexCoercive f g (fun _ ↦ 1) := by
    simpa only [sub_zero] using
      quad_isSmoothConvexCoercive (ι := Fin 2) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0_norm : ‖e0‖ = 1 := by
    have h : ‖e0‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e0]
    nlinarith [norm_nonneg e0]
  let x : ℕ → AgentState (Fin 2) (Fin 2) := fun k ↦ WithLp.toLp 2 fun _ ↦ (-2 : ℝ) ^ k • e0
  let v := x; let d : ℕ → AgentState (Fin 2) (Fin 2) := fun k ↦ -x k; let z := d
  have hWfix := kronIdMap_const_of_mem_doublyStochastic (κ := Fin 2) hW_ds
  have hd_eq : ∀ m, d m = WithLp.toLp 2 fun _ : Fin 2 ↦ -((-2 : ℝ) ^ m • e0) := fun m ↦ by
    ext i r; simp [d, x]
  have hdqn : IsDQNSequence W g x v z d C α := by
    rw [isDQNSequence_iff]
    refine ⟨by ext i r; simp [v, x, jointGrad_apply, g],
      by dsimp only [z]; rw [hd_eq, hWfix],
      fun k i ↦ by ext r; simp [d, v, C],
      fun k ↦ by
        have hstep : x k + scaleAgents (α k) (z k) =
            WithLp.toLp 2 fun _ : Fin 2 ↦ (-2 : ℝ) ^ (k + 1) • e0 := by
          ext i r
          simp only [PiLp.add_apply, scaleAgents_apply, α, z, d, PiLp.neg_apply, x,
            PiLp.smul_apply, pow_succ, smul_eq_mul]
          ring
        rw [hstep, hWfix],
      fun k ↦ by
        have hstep : v k + jointGrad g (x (k + 1)) - jointGrad g (x k) = x (k + 1) := by
          ext i r; simp [v, jointGrad_apply, g]
        rw [hstep, hWfix],
      fun k ↦ by dsimp only [z]; rw [hd_eq, hWfix]⟩
  have hnorm_x : ∀ k i, ‖x k i‖ = (2 : ℝ) ^ k := fun k i ↦ by
    change ‖(-2 : ℝ) ^ k • e0‖ = (2 : ℝ) ^ k
    rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_pow, abs_neg, abs_two]
  have hno_tend : ¬ Tendsto (fun k ↦ ‖agentMeanVec (jointGrad g (x k))‖) atTop (nhds 0) := by
    intro ht
    have h1 := (Metric.tendsto_atTop.mp ht 1 zero_lt_one)
    obtain ⟨K, hK⟩ := h1
    have hK' := hK K le_rfl
    have hmean : agentMeanVec (jointGrad g (x K)) = (-2 : ℝ) ^ K • e0 := by
      rw [agentMeanVec_def]
      simp only [jointGrad_apply, g, x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1; ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hmean, norm_smul, he0_norm, mul_one,
      Real.norm_eq_abs, abs_pow, abs_neg, abs_two] at hK'
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    linarith
  exact ⟨(isConsensusMixing_iff W0).mpr ⟨hW0_ds, by rw [hW0_lam]; norm_num⟩, hW0_lam,
    (isConsensusMixing_iff W).mpr ⟨hW_ds, by rw [hW_lam]; norm_num⟩,
    hW_lam, hf, fun _ _ ↦ hasSpectralBounds_one, isBoundedStepSchedule_const (by norm_num),
    hrem_lt, by simpa only [show (2 : ℝ) * mixingRate W ^ 3 * 1 =
      mixingRate W ^ 3 * 1 * (1 + 1) by ring] using hrem_lt, x, v, z, d, hdqn, hnorm_x, hno_tend⟩

/-- **Formalization Note 2 (`sections/distributed_algorithm.tex:49`, `arXiv:2402.06778v1`)**: if the
inverse Hessian estimates `C k i` are merely pointwise positive definite and bounded above
(`C k i ⪯ 1`) without a uniform positive lower bound `μ > 0`, DQN iterates can stall strictly
bounded away from optimality (`‖aggAvgGrad g (agentMeanVec (x k))‖ ≥ 5` for all `k`). -/
theorem dqn_nonuniform_mu_stalling_counterexample :
    let W := meanProjMatrix (Fin 2)
    let c0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x - c0‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x - c0
    let C : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k _ ↦ ((2 : ℝ) ^ (-((k : ℤ) + 3))) • 1
    let α : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
    IsConsensusMixing W ∧
    IsSmoothConvexCoercive f g (fun _ ↦ 1) ∧
    (∀ k i, (C k i).PosDef ∧ ∀ u : EuclideanSpace ℝ (Fin 2),
      ⟪u, (C k i).toEuclideanLin u⟫_ℝ ≤ 1 * ‖u‖ ^ 2) ∧
    ∃ x v z d : ℕ → AgentState (Fin 2) (Fin 2),
      IsDQNSequence W g x v z d C α ∧
      (∀ k, 5 ≤ ‖aggAvgGrad g (agentMeanVec (x k))‖) ∧
      ¬ Tendsto (fun k ↦ ‖agentMeanVec (jointGrad g (x k))‖) atTop (nhds 0) := by
  intro W c0 f g C α
  have hW : IsConsensusMixing W := isConsensusMixing_meanProjMatrix_two
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 2) := ((isConsensusMixing_iff W).mp hW).1
  have hf : IsSmoothConvexCoercive f g (fun _ ↦ 1) := quad_isSmoothConvexCoercive (fun _ ↦ c0)
  have hC : ∀ k i, (C k i).PosDef ∧ ∀ u : EuclideanSpace ℝ (Fin 2),
      ⟪u, (C k i).toEuclideanLin u⟫_ℝ ≤ 1 * ‖u‖ ^ 2 := fun k i ↦ by
    have hk_pos : 0 < (2 : ℝ) ^ (-((k : ℤ) + 3)) := zpow_pos (by norm_num) _
    have hk_le : (2 : ℝ) ^ (-((k : ℤ) + 3)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    refine ⟨Matrix.PosDef.one.smul hk_pos, fun u ↦ ?_⟩
    have hu : (C k i).toEuclideanLin u = ((2 : ℝ) ^ (-((k : ℤ) + 3))) • u := by
      ext r; simp [C]
    rw [hu, inner_smul_right, real_inner_self_eq_norm_sq, one_mul]
    exact (mul_le_mul_of_nonneg_right hk_le (sq_nonneg ‖u‖)).trans_eq (one_mul _)
  let s : ℕ → ℝ := Nat.rec 0 (fun k sk ↦ sk + (2 : ℝ) ^ (-((k : ℤ) + 3)) * (10 - sk))
  have hs_le : ∀ k : ℕ, 5 + 10 * (2 : ℝ) ^ (-((k : ℤ) + 2)) ≤ 10 - s k := fun k ↦ by
    induction k with
    | zero => dsimp only [s]; norm_num
    | succ k ih =>
      have hk_nn : 0 ≤ 1 - (2 : ℝ) ^ (-((k : ℤ) + 3)) :=
        sub_nonneg.mpr (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
      have hstep : 10 - s (k + 1) = (1 - (2 : ℝ) ^ (-((k : ℤ) + 3))) * (10 - s k) := by
        change 10 - (s k + (2 : ℝ) ^ (-((k : ℤ) + 3)) * (10 - s k)) = _; ring
      have hmul := (mul_le_mul_of_nonneg_left ih hk_nn).trans_eq hstep.symm
      have hid1 : (2 : ℝ) ^ (-((k : ℤ) + 2)) = 2 * (2 : ℝ) ^ (-((k : ℤ) + 3)) := by
        rw [show (-((k : ℤ) + 2)) = 1 + (-((k : ℤ) + 3)) by omega, zpow_add₀ (by norm_num)]
        norm_num
      have hid3 : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 2)) = (2 : ℝ) ^ (-((k : ℤ) + 3)) := by
        congr 1
      have hk_half : (2 : ℝ) ^ (-((k : ℤ) + 2)) ≤ 1 / 4 := by
        have h : (-((k : ℤ) + 2)) ≤ (-2 : ℤ) := by omega
        calc (2 : ℝ) ^ (-((k : ℤ) + 2)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) h
          _ = 1 / 4 := by norm_num
      have hk3_nn : 0 ≤ (2 : ℝ) ^ (-((k : ℤ) + 3)) := zpow_nonneg (by norm_num) _
      rw [hid3]
      nlinarith
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0_eq : c0 = (10 : ℝ) • e0 := by ext r; fin_cases r <;> simp [c0, e0]
  let x : ℕ → AgentState (Fin 2) (Fin 2) := fun k ↦ WithLp.toLp 2 fun _ ↦ s k • e0
  let v : ℕ → AgentState (Fin 2) (Fin 2) := fun k ↦ jointGrad g (x k)
  let d : ℕ → AgentState (Fin 2) (Fin 2) := fun k ↦
    WithLp.toLp 2 fun _ ↦ -((2 : ℝ) ^ (-((k : ℤ) + 3)) * (s k - 10)) • e0
  let z := d
  have hWfix := kronIdMap_const_of_mem_doublyStochastic (κ := Fin 2) hW_ds
  have hv_eq : ∀ m, v m = WithLp.toLp 2 fun _ : Fin 2 ↦ s m • e0 - c0 := fun m ↦ by
    ext i r; simp [v, x, jointGrad_apply, g]
  have hdqn : IsDQNSequence W g x v z d C α := by
    rw [isDQNSequence_iff]
    refine ⟨rfl, by dsimp only [z]; rw [hWfix],
      fun k i ↦ by
        ext r
        have hC_lin : (C k i).toEuclideanLin (v k i) =
            ((2 : ℝ) ^ (-((k : ℤ) + 3))) • v k i := by
          ext j; simp [C]
        rw [hC_lin]
        fin_cases r <;> simp [d, v, x, jointGrad_apply, g, he0_eq, e0],
      fun k ↦ by
        have hstep : x k + scaleAgents (α k) (z k) = x (k + 1) := by
          ext i r
          simp only [PiLp.add_apply, scaleAgents_apply, α, z, d, x, PiLp.smul_apply, one_smul]
          change s k * e0 r + -((2 : ℝ) ^ (-((k : ℤ) + 3)) * (s k - 10)) * e0 r =
            (s k + (2 : ℝ) ^ (-((k : ℤ) + 3)) * (10 - s k)) * e0 r
          ring
        rw [hstep, hWfix],
      fun k ↦ by
        have hstep : v k + jointGrad g (x (k + 1)) - jointGrad g (x k) = v (k + 1) := by
          ext i r; simp [v, jointGrad_apply, g]
        rw [hstep, hv_eq (k + 1), hWfix],
      fun k ↦ by dsimp only [z]; rw [hWfix]⟩
  have hgrad_ge : ∀ k, 5 ≤ ‖aggAvgGrad g (agentMeanVec (x k))‖ := fun k ↦ by
    have hmean_x : agentMeanVec (x k) = s k • e0 := by
      rw [agentMeanVec_def]
      simp [x, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hg_eq : aggAvgGrad g (agentMeanVec (x k)) = (s k - 10) • e0 := by
      rw [aggAvgGrad_def, hmean_x]
      simp only [g, he0_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
      ext r; simp; ring
    have he0_norm : ‖e0‖ = 1 := by
      have h : ‖e0‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e0]
      nlinarith [norm_nonneg e0]
    rw [hg_eq, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
    have h5 : 5 ≤ 10 - s k :=
      le_trans (by linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((k : ℤ) + 2))]) (hs_le k)
    exact le_trans h5 (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  have hno_tend : ¬ Tendsto (fun k ↦ ‖agentMeanVec (jointGrad g (x k))‖) atTop (nhds 0) := by
    intro ht
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    have hK' := hK K le_rfl
    have heq : agentMeanVec (jointGrad g (x K)) = aggAvgGrad g (agentMeanVec (x K)) := by
      ext r; simp [agentMeanVec_def, aggAvgGrad_def, jointGrad_apply, g, x]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), heq] at hK'
    linarith [hgrad_ge K]
  exact ⟨hW, hf, hC, x, v, z, d, hdqn, hgrad_ge, hno_tend⟩

/-- **Formalization Note 4 (`sections/convergence_analysis.tex:62`, `arXiv:2402.06778v1`)**:
Theorem 2 prints `lim_{k → ∞} f(x^{(k)}) = f⋆` where `jointObj f (x) = ∑ i, f i (x i)` while
`aggAvgObj f x = (1 / N) ∑ i, f i x`. Under all standing assumptions on `Fin 2` with
`f i x = (1 / 2) ‖x‖^2 + 1`, `aggAvgObj f xStar = 1`, whereas `jointObj f (x k)` converges to
`aggSumObj f xStar = 2 ≠ 1` (and does not converge to `aggAvgObj f xStar`). -/
theorem dqn_theorem2_normalization_counterexample :
    let W := meanProjMatrix (Fin 2)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 1
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
    let C : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let α_const := dqnStepBound (mixingRate W) 1 1 1 1 2 / 2
    let α : ℕ → Fin 2 → ℝ := fun _ _ ↦ α_const
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    IsConsensusMixing W ∧
    IsSmoothConvexCoercive f g (fun _ ↦ 1) ∧
    IsMinOn (aggAvgObj f) Set.univ xStar ∧
    aggAvgObj f xStar = 1 ∧
    aggSumObj f xStar = 2 ∧
    ∃ x v z d : ℕ → AgentState (Fin 2) (Fin 2),
      IsDQNSequence W g x v z d C α ∧
      IsBoundedStepSchedule α α_const 1 ∧
      α_const < dqnStepBound (mixingRate W) 1 1 1 1 (Fintype.card (Fin 2)) ∧
      Tendsto (fun k ↦ jointObj f (x k)) atTop (nhds (aggSumObj f xStar)) ∧
      ¬ Tendsto (fun k ↦ jointObj f (x k)) atTop (nhds (aggAvgObj f xStar)) := by
  intro W f g C α_const α xStar
  have hW : IsConsensusMixing W := isConsensusMixing_meanProjMatrix_two
  have hf : IsSmoothConvexCoercive f g (fun _ ↦ 1) := by
    rw [isSmoothConvexCoercive_iff]
    intro i
    have hq := (isSmoothConvexCoercive_iff _ _ _).mp
      (quad_isSmoothConvexCoercive (ι := Fin 2) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))) i
    refine ⟨?_, ?_, zero_lt_one, ?_⟩
    · have hf_eq : f i = (fun x ↦ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2) + fun _ ↦ (1 : ℝ) := by
        ext x; simp [f]
      rw [hf_eq]
      exact hq.1.add (convexOn_const 1 convex_univ)
    · simpa only [sub_zero] using hq.2.1.atTop_add tendsto_const_nhds
    · rw [TauCeti.hasLipschitzGrad_iff]
      refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
      · simpa only [sub_zero, g] using (hq.2.2.2.hasFDerivAt x).add_const (1 : ℝ)
      · have hl := hq.2.2.2.lipschitz x y
        simpa only [sub_zero, g] using hl
  have hxStar : IsMinOn (aggAvgObj f) Set.univ xStar := fun y _ ↦ by
    change aggAvgObj f xStar ≤ aggAvgObj f y
    rw [aggAvgObj_def, aggAvgObj_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ ?_) (by positivity)
    simp only [f, xStar, norm_zero, sq, mul_zero, zero_add]
    linarith [sq_nonneg ‖y‖]
  have hAvg : aggAvgObj f xStar = 1 := by
    simp [aggAvgObj_def, f, xStar, Finset.sum_const, Finset.card_univ]
  have hSum : aggSumObj f xStar = 2 := by
    simp [aggSumObj_def, f, xStar]
  have hsb_pos : 0 < dqnStepBound (mixingRate W) 1 1 1 1 2 :=
    dqnStepBound_pos (mixingRate_nonneg W) ((isConsensusMixing_iff W).mp hW).2
      zero_le_one zero_lt_one zero_le_one le_rfl 2
  have hα0 : 0 < α_const := half_pos hsb_pos
  have hα_lt : α_const < dqnStepBound (mixingRate W) 1 1 1 1 (Fintype.card (Fin 2)) :=
    (half_lt_self hsb_pos).trans_eq (by rw [Fintype.card_fin])
  have hdqn : IsDQNSequence W g (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) C α := by
    rw [isDQNSequence_iff]
    refine ⟨by ext i r; simp [g, jointGrad_apply],
      by simp,
      fun k i ↦ by simp,
      fun k ↦ by ext i r; simp [kronIdMap_apply, scaleAgents_apply],
      fun k ↦ by ext i r; simp [g],
      fun k ↦ by simp⟩
  have htend : Tendsto (fun k : ℕ ↦ jointObj f 0) atTop (nhds (aggSumObj f xStar)) := by
    have h0 : jointObj f (0 : AgentState (Fin 2) (Fin 2)) = aggSumObj f xStar := by
      simp [jointObj_def, aggSumObj_def, f, xStar]
    simpa only [h0] using tendsto_const_nhds
  have hno : ¬ Tendsto (fun k : ℕ ↦ jointObj f 0) atTop (nhds (aggAvgObj f xStar)) := by
    intro h
    have heq := tendsto_nhds_unique htend h
    linarith [hAvg, hSum]
  exact ⟨hW, hf, hxStar, hAvg, hSum, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    hdqn, isBoundedStepSchedule_const hα0, hα_lt, htend, hno⟩

/-- **Formalization Note 5a (`sections/distributed_constrained_optimization.tex:149-154`,
`arXiv:2402.06778v1`)**: under all standing assumptions (Assumptions 1–3, including solvable
feasible set `{x | A x = b}` with global minimizer `xStar = 0`) and `B k i = 1`, omitting full
row-rank of `A` (`A = !![1, 0; 1, 0]`, `b = 0`) causes `¬ Function.Injective Aᵀ.mulVec`, makes
the local Schur complement `A * B⁻¹ * Aᵀ` singular (`det = 0`, breaking `kktSchurStep`), and
yields non-unique KKT Lagrange multipliers (`0` and `![1, -1]`). -/
theorem ecdqn_rank_deficient_kkt_counterexample :
    let W := meanProjMatrix (Fin 2)
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
    let B : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    IsConsensusMixing W ∧
    IsSmoothConvexCoercive f g (fun _ ↦ 1) ∧
    StrongConvexOn Set.univ 1 (aggAvgObj f) ∧
    A.toEuclideanLin 0 = b ∧
    IsMinOn (aggSumObj f) {x | A.toEuclideanLin x = b} 0 ∧
    (∀ k i, HasSpectralBounds (B k i) 1 1) ∧
    ¬ Function.Injective Aᵀ.mulVec ∧
    (A * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * Aᵀ).det = 0 ∧
    IsConstrainedKKT g A b 0 0 ∧
    IsConstrainedKKT g A b 0 (WithLp.toLp 2 ![1, -1]) := by
  intro W A b f g B
  have hW : IsConsensusMixing W := isConsensusMixing_meanProjMatrix_two
  have hf : IsSmoothConvexCoercive f g (fun _ ↦ 1) := by
    simpa only [sub_zero] using
      quad_isSmoothConvexCoercive (ι := Fin 2) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
  have hStrong : StrongConvexOn Set.univ 1 (aggAvgObj f) := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ aggAvgObj f x - 1 / 2 * ‖x‖ ^ 2) =
        fun _ ↦ 0 := by
      ext x; simp [aggAvgObj_def, f, Finset.sum_const, Finset.card_univ]
    rw [heq]; exact convexOn_const 0 convex_univ
  have hmin : IsMinOn (aggSumObj f) {x | A.toEuclideanLin x = b} 0 := fun y _ ↦ by
    change aggSumObj f 0 ≤ aggSumObj f y
    rw [aggSumObj_def, aggSumObj_def]
    refine Finset.sum_le_sum fun _ _ ↦ ?_
    simp only [f, norm_zero, sq, mul_zero]
    positivity
  have hnot_inj : ¬ Function.Injective Aᵀ.mulVec := by
    intro hinj
    have heq : Aᵀ *ᵥ ![1, -1] = Aᵀ *ᵥ 0 := by
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
    have h0 := congrFun (hinj heq) 0
    norm_num at h0
  have hdet : (A * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * Aᵀ).det = 0 := by
    have heq : A * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * Aᵀ = !![1, 1; 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
    rw [heq, Matrix.det_fin_two_of]; norm_num
  have hkkt0 : IsConstrainedKKT g A b 0 0 := by
    rw [isConstrainedKKT_iff]
    exact ⟨by simp [g], by simp [b]⟩
  have hkkt1 : IsConstrainedKKT g A b 0 (WithLp.toLp 2 ![1, -1]) := by
    rw [isConstrainedKKT_iff]
    refine ⟨?_, by simp [b]⟩
    ext i; fin_cases i <;> simp [g, A, Matrix.toEuclideanLin]
  exact ⟨hW, hf, hStrong, by simp [b], hmin, fun _ _ ↦ hasSpectralBounds_one,
    hnot_inj, hdet, hkkt0, hkkt1⟩

/-- **Formalization Note 5b (`sections/distributed_constrained_optimization.tex:149-154`,
`arXiv:2402.06778v1`)**: even with consensus mixing `W = meanProjMatrix (Fin 2)`, full row-rank
`A = !![1, 1]`, `b = 0`, `1`-strongly convex `1`-smooth coercive `f_i(x) = (1/2) ‖x‖^2`, and
constant `B k i = 1`, omitting the step-size smallness bound (`α_const = 3`) causes the EC-DQN
iterates `x k i = (-2)^k • e₀` to diverge exponentially. -/
theorem ecdqn_large_stepsize_diverges_counterexample :
    let W := meanProjMatrix (Fin 2)
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ x
    let B : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    let α : ℕ → Fin 2 → ℝ := fun _ _ ↦ 3
    IsConsensusMixing W ∧
    Function.Injective Aᵀ.mulVec ∧
    IsSmoothConvexCoercive f g (fun _ ↦ 1) ∧
    (∀ k i, HasSpectralBounds (B k i) 1 1) ∧
    ∃ (x v dx d : ℕ → AgentState (Fin 2) (Fin 2)) (β : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      IsECDQNSequence W A b g x v dx d β B α ∧
      (∀ k i, ‖x k i‖ = (2 : ℝ) ^ k) ∧
      ¬ ∃ xInf : EuclideanSpace ℝ (Fin 2), Tendsto (fun k ↦ x k 0) atTop (nhds xInf) := by
  intro W A b f g B α
  have hW : IsConsensusMixing W := isConsensusMixing_meanProjMatrix_two
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 2) := ((isConsensusMixing_iff W).mp hW).1
  have hA : Function.Injective Aᵀ.mulVec := rankOneRow_injective_transpose
  have hf : IsSmoothConvexCoercive f g (fun _ ↦ 1) := by
    simpa only [sub_zero] using
      quad_isSmoothConvexCoercive (ι := Fin 2) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0_norm : ‖e0‖ = 1 := by
    have h : ‖e0‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e0]
    nlinarith [norm_nonneg e0]
  let x : ℕ → AgentState (Fin 2) (Fin 2) := fun k ↦ WithLp.toLp 2 fun _ ↦ (-2 : ℝ) ^ k • e0
  let v := x; let dx : ℕ → AgentState (Fin 2) (Fin 2) := fun k ↦ -x k; let d := dx
  let β : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  have hWfix := kronIdMap_const_of_mem_doublyStochastic (κ := Fin 2) hW_ds
  have hd_eq : ∀ m, dx m = WithLp.toLp 2 fun _ : Fin 2 ↦ -((-2 : ℝ) ^ m • e0) := fun m ↦ by
    ext i r; simp [dx, x]
  have hseq : IsECDQNSequence W A b g x v dx d β B α := by
    rw [isECDQNSequence_iff]
    refine ⟨by ext i r; simp [v, x, jointGrad_apply, g],
      fun k i ↦ ?_,
      fun k ↦ by change dx k = kronIdMap W (dx k); rw [hd_eq k, hWfix],
      fun k ↦ by
        have hstep : x k + scaleAgents (α k) (d k) = x (k + 1) := by
          ext i r
          simp only [PiLp.add_apply, scaleAgents_apply, α, d, dx, PiLp.neg_apply, x,
            PiLp.smul_apply, pow_succ, smul_eq_mul]
          ring
        rw [hstep, hWfix],
      fun k ↦ by
        have hstep : v k + jointGrad g (x (k + 1)) - jointGrad g (x k) = v (k + 1) := by
          ext i r; simp [v, jointGrad_apply, g]
        rw [hstep, hWfix]⟩
    rw [isLocalKKTStep_iff]
    refine ⟨by ext r; simp [B, dx, v, β, Matrix.toEuclideanLin],
      by ext r; simp [dx, b, map_neg]⟩
  have hnorm_x : ∀ k i, ‖x k i‖ = (2 : ℝ) ^ k := fun k i ↦ by
    change ‖(-2 : ℝ) ^ k • e0‖ = (2 : ℝ) ^ k
    rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_pow, abs_neg, abs_two]
  have hno_lim :
      ¬ ∃ xInf : EuclideanSpace ℝ (Fin 2), Tendsto (fun k ↦ x k 0) atTop (nhds xInf) := by
    rintro ⟨xInf, ht⟩
    have hnorm := (continuous_norm.tendsto xInf).comp ht
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hnorm 1 zero_lt_one
    have h1 : dist ((2 : ℝ) ^ (K + 1)) ‖xInf‖ < 1 := by
      simpa [hnorm_x] using hK (K + 1) (Nat.le_succ K)
    have h2 : dist ((2 : ℝ) ^ (K + 2)) ‖xInf‖ < 1 := by
      simpa [hnorm_x] using hK (K + 2) (by omega)
    rw [Real.dist_eq] at h1 h2
    have hpow : (2 : ℝ) ^ (K + 2) = (2 : ℝ) ^ (K + 1) + (2 : ℝ) ^ (K + 1) := by
      rw [pow_succ]; ring
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by rw [pow_succ]; linarith
    have hdist : |(2 : ℝ) ^ (K + 2) - (2 : ℝ) ^ (K + 1)| < 2 := by
      have htri := abs_sub_le ((2 : ℝ) ^ (K + 2)) ‖xInf‖ ((2 : ℝ) ^ (K + 1))
      rw [abs_sub_comm ‖xInf‖ ((2 : ℝ) ^ (K + 1))] at htri
      linarith
    rw [hpow, add_sub_cancel_left, abs_of_pos (pow_pos (by norm_num) (K + 1))] at hdist
    linarith [hge2]
  exact ⟨hW, hA, hf, fun _ _ ↦ hasSpectralBounds_one, x, v, dx, d, β, hseq, hnorm_x, hno_lim⟩

end FormalizationCounterexamples

end

end Papers.arxiv_2402_06778
