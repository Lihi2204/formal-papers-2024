module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sajad Faramarzi, Farzan Haddadi,
Sajjad Amini, Masoud Ahookhosh, and Symeon Chatzinotas, "Over-fitting Control in Deep
Nonlinear Matrix Completion via Gradual Nonsmooth Regularization" (compiled TeX title:
"Matrix Completion via Nonsmooth Regularization of Fully Connected Neural Networks"),
arXiv:2403.10232 (v1), https://arxiv.org/abs/2403.10232. Original paper copyright (c)
2026 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See Papers/arxiv_2403_10232/README.md.
-/

public import Papers.arxiv_2403_10232.StepSubgradientBound

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Subsequence Convergence and Stationarity (Theorem 1)

This module formalizes Theorem 1(a)–(d) and the Appendix D subsequence
limit identities of Faramarzi, Haddadi, Amini, Ahookhosh, and Chatzinotas (`arXiv:2403.10232v1`)
under standard Lean axioms:

- **Theorem 1(a)**: existence of cluster points (`theorem_1_a_exists_clusterPoint_of_isBounded`,
  `theorem_1_a_exists_clusterPoint`).
- **Theorem 1(b)**: subsequence convergence of all nonsmooth regularizers
  (`theorem_1_b_regularizer_tendsto`) and the limit proximal-majorizer inequality
  (`theorem_1_b_rTheta_eq94`).
- **Theorem 1(c)**: limiting-subdifferential stationarity of every cluster point
  (`theorem_1_c_clusterPoint_isCriticalPoint`).
- **Theorem 1(d)**: subsequence convergence of the total objective `Q`
  (`theorem_1_d_objective_tendsto`).

## Source correspondence

Read against `main.tex`:
- Section IV-A, Theorem 1(a)–(d) (`\label{theorem1}`,
  lines 807–827) and Appendix D (`\label{eq94}`,
  lines 1507–1577):
  `theorem_1_a_exists_clusterPoint_of_isBounded`, `theorem_1_a_exists_clusterPoint`,
  `theorem_1_b_regularizer_tendsto`, `theorem_1_b_rTheta_eq94`,
  `theorem_1_c_clusterPoint_isCriticalPoint`, `theorem_1_d_objective_tendsto`.
-/

public section

namespace Papers.arxiv_2403_10232

open Set Filter Matrix Optimization
open scoped Topology NNReal ENNReal Matrix InnerProductSpace RealInnerProductSpace

section Theorem1Subsequence

private lemma clusterPoint_paramsLinfNorm_le {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (hM : 0 ≤ M)
    {σ : ℕ → ℕ} {ξ_bar : DNNNSRState l n d} (hlim : Tendsto (ξ ∘ σ) atTop (𝓝 ξ_bar)) :
    paramsLinfNorm ξ_bar.snd.snd ≤ M := by
  have hθ_cont : Continuous (fun ζ : DNNNSRState l n d ↦ ζ.snd.snd) :=
    ((WithLp.prod_continuous_ofLp 2 (WeightSlackSpace l d) (FCNNParams l d)).comp
      (WithLp.prod_continuous_ofLp 2 (HiddenSlackSpace l n d)
        (WithLp 2 (WeightSlackSpace l d × FCNNParams l d))).snd).snd
  have hlim_θ : Tendsto (fun m ↦ (ξ (σ m)).snd.snd) atTop (𝓝 ξ_bar.snd.snd) :=
    (hθ_cont.tendsto ξ_bar).comp hlim
  exact (isClosed_paramsLinfBall M).mem_of_tendsto hlim_θ
    (Eventually.of_forall fun m ↦ R.paramsLinfNorm_le hM (σ m))

/-- **Theorem 1(a) (`arXiv:2403.10232v1`)** for any bounded sequence `ξ`:
the cluster-point set `TauCeti.omegaLimitSet ξ` is nonempty. -/
theorem theorem_1_a_exists_clusterPoint_of_isBounded {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {ξ : ℕ → DNNNSRState l n d} (hbdd : Bornology.IsBounded (Set.range ξ)) :
    (TauCeti.omegaLimitSet ξ).Nonempty :=
  TauCeti.nonempty_omegaLimitSet_of_isBounded hbdd

/-- **Theorem 1(a) (`arXiv:2403.10232v1`)** for any `DNNNSRRun` under standard
nonnegative parameters: the cluster-point set `TauCeti.omegaLimitSet ξ` is nonempty. -/
theorem theorem_1_a_exists_clusterPoint {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) (hact : ∀ j, ContDiff ℝ 1 (act j)) :
    (TauCeti.omegaLimitSet ξ).Nonempty :=
  TauCeti.nonempty_omegaLimitSet_of_isBounded
    (proposition_3_isBounded_range R hM hlam hα hβ hμ_h hμ_v hact)

/-- **Theorem 1(b) (`arXiv:2403.10232v1`)**: along any convergent
subsequence `ξ ∘ σ → ξ_bar`, all regularizer terms `r_h`, `r_v`, and `r_θ` converge to their
values at `ξ_bar`. -/
theorem theorem_1_b_regularizer_tendsto {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ) (hM : 0 ≤ M)
    {σ : ℕ → ℕ} {ξ_bar : DNNNSRState l n d} (hlim : Tendsto (ξ ∘ σ) atTop (𝓝 ξ_bar)) :
    (∀ (q : Fin n) (i : Fin l),
        Tendsto (fun m ↦ rH α i ((ξ (σ m)).fst q i)) atTop (𝓝 (rH α i (ξ_bar.fst q i)))) ∧
      (∀ j : Fin (l + 1),
        Tendsto (fun m ↦ rV β j (slackMatrix (ξ (σ m)).snd.fst j)) atTop
          (𝓝 (rV β j (slackMatrix ξ_bar.snd.fst j)))) ∧
      Tendsto (fun m ↦ rTheta M (ξ (σ m)).snd.snd) atTop (𝓝 (rTheta M ξ_bar.snd.snd)) := by
  have hh_cont : ∀ (q : Fin n) (i : Fin l),
      Continuous (fun ζ : DNNNSRState l n d ↦ ζ.fst q i) := fun q i ↦
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _ |>.comp
      ((continuous_apply q).comp (PiLp.continuous_ofLp 2 _ |>.comp
        ((WithLp.prod_continuous_ofLp 2 (HiddenSlackSpace l n d)
          (WithLp 2 (WeightSlackSpace l d × FCNNParams l d))).fst))))
  have hv_cont : Continuous (fun ζ : DNNNSRState l n d ↦ ζ.snd.fst) :=
    ((WithLp.prod_continuous_ofLp 2 (WeightSlackSpace l d) (FCNNParams l d)).comp
      (WithLp.prod_continuous_ofLp 2 (HiddenSlackSpace l n d)
        (WithLp 2 (WeightSlackSpace l d × FCNNParams l d))).snd).fst
  refine ⟨fun q i ↦ ((continuous_rH α i).comp (hh_cont q i) |>.tendsto ξ_bar).comp hlim,
    fun j ↦ ((continuous_rV β j).comp hv_cont |>.tendsto ξ_bar).comp hlim, ?_⟩
  have hbox_bar : paramsLinfNorm ξ_bar.snd.snd ≤ M := clusterPoint_paramsLinfNorm_le R hM hlim
  rw [rTheta_of_le hbox_bar]
  exact tendsto_const_nhds.congr fun m ↦ (rTheta_of_le (R.paramsLinfNorm_le hM (σ m))).symm

/-- **Appendix D proximal-majorizer limit (`arXiv:2403.10232v1`)**:
for any cluster point `ξ_bar` along `σ` under uniform `L_θ` and `δ` bounds, `r_θ(θ_bar)` satisfies
the quadratic majorizer variational inequality with modulus `μ_bar = 1 / (R.γ * L_max)`. -/
theorem theorem_1_b_rTheta_eq94 {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) (hact : ∀ j, ContDiff ℝ 1 (act j))
    {L_min L_max δ_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k)
    (hL_ub : ∀ k, R.L_θ k ≤ L_max) (hδ_max : δ_max < 1) (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {ξ_bar : DNNNSRState l n d}
    (hlim : Tendsto (ξ ∘ σ) atTop (𝓝 ξ_bar)) (θ : FCNNParams l d) :
    let μ_bar : ℝ := 1 / (R.γ * L_max)
    rTheta M ξ_bar.snd.snd ≤
      ((⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
            ξ_bar.fst ξ_bar.snd.fst) ξ_bar.snd.snd, θ - ξ_bar.snd.snd⟫_ℝ +
          (1 / (2 * μ_bar)) * ‖θ - ξ_bar.snd.snd‖ ^ 2 : ℝ) : EReal) + rTheta M θ := by
  intro μ_bar
  have hbox_bar : paramsLinfNorm ξ_bar.snd.snd ≤ M := clusterPoint_paramsLinfNorm_le R hM hlim
  rw [rTheta_of_le hbox_bar]
  by_cases hθ : paramsLinfNorm θ ≤ M
  · rw [rTheta_of_le hθ, add_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hstep0 := (tendsto_step_diff_zero_of_bounds R hM hlam hα hβ hμ_h hμ_v
      hL_min (fun k ↦ hL_lb (k + 1)) hδ_max hδ_ub).1
    have hσ_succ : ∀ m, ∃ k, σ (m + 1) = k + 1 := fun m ↦
      Nat.exists_eq_succ_of_ne_zero
        ((Nat.zero_le (σ 0)).trans_lt (hσ (Nat.succ_pos m))).ne'
    choose k hk using hσ_succ
    have hk_tendsto : Tendsto k atTop atTop := by
      rw [tendsto_atTop_atTop]; intro N
      obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.1 hσ.tendsto_atTop (N + 1)
      refine ⟨J, fun m hm ↦ ?_⟩
      have h1 : N + 1 ≤ σ (m + 1) := hJ (m + 1) (hm.trans (Nat.le_succ m))
      rw [hk m] at h1; omega
    have hlim_next : Tendsto (fun m ↦ ξ (k m + 1)) atTop (𝓝 ξ_bar) :=
      (hlim.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by simp [Function.comp_apply, hk m]
    have hstep_sub : Tendsto (fun m ↦ ξ (k m + 1) - ξ (k m)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hstep0.comp hk_tendsto)
    have hlim_curr : Tendsto (fun m ↦ ξ (k m)) atTop (𝓝 ξ_bar) := by
      simpa only [sub_zero] using (hlim_next.sub hstep_sub).congr fun m ↦ by abel
    have hprev_tendsto : Tendsto (fun m ↦ thetaPrev ξ (k m)) atTop (𝓝 ξ_bar.snd.snd) := by
      have hθ_cont : Continuous (fun ζ : DNNNSRState l n d ↦ ζ.snd.snd) :=
        ((WithLp.prod_continuous_ofLp 2 (WeightSlackSpace l d) (FCNNParams l d)).comp
          (WithLp.prod_continuous_ofLp 2 (HiddenSlackSpace l n d)
            (WithLp 2 (WeightSlackSpace l d × FCNNParams l d))).snd).snd
      have hθ_curr : Tendsto (fun m ↦ (ξ (k m)).snd.snd) atTop (𝓝 ξ_bar.snd.snd) :=
        (hθ_cont.tendsto ξ_bar).comp hlim_curr
      have hstep_prev : Tendsto (fun m ↦ (ξ (k m)).snd.snd - thetaPrev ξ (k m)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ le_rfl) ?_
        have hstep_θ := (tendsto_step_diff_zero_of_bounds R hM hlam hα hβ hμ_h hμ_v
          hL_min (fun j ↦ hL_lb (j + 1)) hδ_max hδ_ub).2.2.2
        have hsub : Tendsto (fun n ↦ ‖(ξ n).snd.snd - thetaPrev ξ n‖) atTop (𝓝 0) := by
          rw [← tendsto_add_atTop_iff_nat 1]
          exact hstep_θ.congr fun n ↦ by simp only [thetaPrev_succ]
        exact hsub.comp hk_tendsto
      simpa only [sub_zero] using (hθ_curr.sub hstep_prev).congr fun m ↦ by abel
    let θ_hat : ℕ → FCNNParams l d := fun m ↦
      extrapolateTheta (R.ω (k m + 1)) (ξ (k m)).snd.snd (thetaPrev ξ (k m))
    have hθhat_lim : Tendsto θ_hat atTop (𝓝 ξ_bar.snd.snd) := by
      have hθ_cont : Continuous (fun ζ : DNNNSRState l n d ↦ ζ.snd.snd) :=
        ((WithLp.prod_continuous_ofLp 2 (WeightSlackSpace l d) (FCNNParams l d)).comp
          (WithLp.prod_continuous_ofLp 2 (HiddenSlackSpace l n d)
            (WithLp 2 (WeightSlackSpace l d × FCNNParams l d))).snd).snd
      have hθ_curr : Tendsto (fun m ↦ (ξ (k m)).snd.snd) atTop (𝓝 ξ_bar.snd.snd) :=
        (hθ_cont.tendsto ξ_bar).comp hlim_curr
      have hdiff0 : Tendsto (fun m ↦ θ_hat m - (ξ (k m)).snd.snd) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hL_max_pos : 0 < L_max := hL_min.trans_le ((hL_lb 0).trans (hL_ub 0))
        let W_max : ℝ := ((R.γ - 1) / (2 * (R.γ + 1))) * Real.sqrt (L_max / L_min)
        have hW_nn : 0 ≤ W_max := by have hγ := R.hγ_gt_one; positivity
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (by simpa using (tendsto_norm.comp (hθ_curr.sub hprev_tendsto)).const_mul W_max)
        rw [show θ_hat m - (ξ (k m)).snd.snd =
            R.ω (k m + 1) • ((ξ (k m)).snd.snd - thetaPrev ξ (k m)) from
          extrapolateTheta_sub_self _ _ _, norm_smul, Real.norm_of_nonneg (R.hω_nonneg (k m + 1))]
        have hω_le : R.ω (k m + 1) ≤ W_max := by
          have h1 := R.hω_bound (k m + 1) (Nat.succ_pos _)
          rw [Nat.add_sub_cancel] at h1
          have hdiv : R.δ (k m + 1) * (R.L_θ (k m) / R.L_θ (k m + 1)) ≤ L_max / L_min := by
            have hd := div_le_div₀ ((hL_min.le.trans (hL_lb (k m))).trans (hL_ub (k m)))
              (hL_ub (k m)) hL_min (hL_lb (k m + 1))
            exact (mul_le_of_le_one_left (div_nonneg (R.hL_pos _).le (R.hL_pos _).le)
              (R.hδ_lt_one _).le).trans hd
          exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv)
            (div_nonneg (by linarith [R.hγ_gt_one]) (by linarith [R.hγ_gt_one])))
        exact mul_le_mul_of_nonneg_right hω_le (norm_nonneg _)
      simpa only [add_zero] using (hθ_curr.add hdiff0).congr fun m ↦ by abel
    have hineq : ∀ m : ℕ,
        ⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
            (ξ (k m + 1)).fst (ξ (k m + 1)).snd.fst) (θ_hat m),
          (ξ (k m + 1)).snd.snd - θ_hat m⟫_ℝ +
          (1 / (2 * (1 / (R.γ * R.L_θ (k m + 1))))) * ‖(ξ (k m + 1)).snd.snd - θ_hat m‖ ^ 2 ≤
        ⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
            (ξ (k m + 1)).fst (ξ (k m + 1)).snd.fst) (θ_hat m), θ - θ_hat m⟫_ℝ +
          (1 / (2 * μ_bar)) * ‖θ - θ_hat m‖ ^ 2 := fun m ↦ by
      have hμ_pos : 0 < 1 / (R.γ * R.L_θ (k m + 1)) :=
        one_div_pos.mpr (mul_pos (by linarith [R.hγ_gt_one]) (R.hL_pos (k m + 1)))
      have hprox := thetaProxMajorizer_updateThetaExtrapolated_le (act := act) hμ_pos hM Ω X hdim
        lam μ_h μ_v (ξ (k m + 1)).fst (ξ (k m + 1)).snd.fst (θ_hat m) hθ
      rw [← R.hTheta (k m)] at hprox
      have hcoef : 1 / (2 * (1 / (R.γ * R.L_θ (k m + 1)))) ≤ 1 / (2 * μ_bar) := by
        have hγ_pos : 0 < R.γ := by linarith [R.hγ_gt_one]
        have hL1 := R.hL_pos (k m + 1)
        have hL_max_pos : 0 < L_max := hL_min.trans_le ((hL_lb 0).trans (hL_ub 0))
        have heq1 : 1 / (2 * (1 / (R.γ * R.L_θ (k m + 1)))) = R.γ * R.L_θ (k m + 1) / 2 := by
          field_simp
        have heq2 : 1 / (2 * μ_bar) = R.γ * L_max / 2 := by
          dsimp only [μ_bar]; field_simp
        rw [heq1, heq2]
        nlinarith [hL_ub (k m + 1)]
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖θ - θ_hat m‖)
      linarith
    have hgrad_cont : Continuous (fun p : (HiddenSlackSpace l n d × WeightSlackSpace l d) ×
          FCNNParams l d ↦
        gradient (fun θ' ↦ smoothCoupling l d act Ω X hdim lam μ_h μ_v p.1.1 p.1.2 θ') p.2) := by
      let F : (HiddenSlackSpace l n d × WeightSlackSpace l d) × FCNNParams l d → ℝ := fun p ↦
        smoothCoupling l d act Ω X hdim lam μ_h μ_v p.1.1 p.1.2 p.2
      have hF1 : ContDiff ℝ 1 F := contDiff_smoothCoupling_prod hact
      have hf_cont : Continuous (fderiv ℝ F) := hF1.continuous_fderiv one_ne_zero
      let J : FCNNParams l d →L[ℝ] (HiddenSlackSpace l n d × WeightSlackSpace l d) ×
          FCNNParams l d := ContinuousLinearMap.inr ℝ _ _
      have heq : (fun p : (HiddenSlackSpace l n d × WeightSlackSpace l d) × FCNNParams l d ↦
            gradient (fun θ' ↦ F (p.1, θ')) p.2) =
          fun p ↦ (InnerProductSpace.toDual ℝ (FCNNParams l d)).symm ((fderiv ℝ F p).comp J) := by
        funext p
        rw [gradient]
        congr 1
        have hdiff_F : Differentiable ℝ F := hF1.differentiable one_ne_zero
        have hemb : HasFDerivAt (fun θ' : FCNNParams l d ↦ (p.1, θ')) J p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
        exact ((hdiff_F p).hasFDerivAt.comp p.2 hemb).fderiv
      rw [heq]
      exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hf_cont.clm_comp continuous_const)
    have h_pair_lim : Tendsto (fun m ↦ (((ξ (k m + 1)).fst, (ξ (k m + 1)).snd.fst), θ_hat m))
        atTop (𝓝 ((ξ_bar.fst, ξ_bar.snd.fst), ξ_bar.snd.snd)) := by
      have h1 : Continuous (fun ζ : DNNNSRState l n d ↦ ζ.fst) :=
        (WithLp.prod_continuous_ofLp 2 _ _).fst
      have h2 : Continuous (fun ζ : DNNNSRState l n d ↦ ζ.snd.fst) :=
        ((WithLp.prod_continuous_ofLp 2 _ _).comp (WithLp.prod_continuous_ofLp 2 _ _).snd).fst
      exact (((h1.tendsto ξ_bar).comp hlim_next).prodMk_nhds
        ((h2.tendsto ξ_bar).comp hlim_next)).prodMk_nhds hθhat_lim
    have hgrad_lim : Tendsto (fun m ↦ gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
          (ξ (k m + 1)).fst (ξ (k m + 1)).snd.fst) (θ_hat m))
        atTop (𝓝 (gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
          ξ_bar.fst ξ_bar.snd.fst) ξ_bar.snd.snd)) :=
      (hgrad_cont.tendsto _).comp h_pair_lim
    have hθ_next_lim : Tendsto (fun m ↦ (ξ (k m + 1)).snd.snd) atTop (𝓝 ξ_bar.snd.snd) := by
      have hθ_cont : Continuous (fun ζ : DNNNSRState l n d ↦ ζ.snd.snd) :=
        ((WithLp.prod_continuous_ofLp 2 _ _).comp (WithLp.prod_continuous_ofLp 2 _ _).snd).snd
      exact (hθ_cont.tendsto ξ_bar).comp hlim_next
    have hlhs_1 : Tendsto (fun m ↦ ⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
          (ξ (k m + 1)).fst (ξ (k m + 1)).snd.fst) (θ_hat m),
        (ξ (k m + 1)).snd.snd - θ_hat m⟫_ℝ) atTop (𝓝 0) := by
      simpa only [sub_self, inner_zero_right] using hgrad_lim.inner (hθ_next_lim.sub hθhat_lim)
    have hlhs_2 : Tendsto (fun m ↦ ‖(ξ (k m + 1)).snd.snd - θ_hat m‖ ^ 2) atTop (𝓝 0) := by
      have h2 := (tendsto_norm.comp (hθ_next_lim.sub hθhat_lim)).pow 2
      simpa only [Function.comp_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] using h2
    have hlhs_le : ∀ m, ⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
            (ξ (k m + 1)).fst (ξ (k m + 1)).snd.fst) (θ_hat m),
          (ξ (k m + 1)).snd.snd - θ_hat m⟫_ℝ ≤
        ⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
            (ξ (k m + 1)).fst (ξ (k m + 1)).snd.fst) (θ_hat m), θ - θ_hat m⟫_ℝ +
          (1 / (2 * μ_bar)) * ‖θ - θ_hat m‖ ^ 2 := fun m ↦ by
      have hnn : 0 ≤ (1 / (2 * (1 / (R.γ * R.L_θ (k m + 1))))) *
          ‖(ξ (k m + 1)).snd.snd - θ_hat m‖ ^ 2 := by
        have hpos : 0 < 1 / (R.γ * R.L_θ (k m + 1)) :=
          one_div_pos.mpr (mul_pos (by linarith [R.hγ_gt_one]) (R.hL_pos (k m + 1)))
        positivity
      linarith [hineq m]
    have hrhs_lim : Tendsto (fun m ↦
          ⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
              (ξ (k m + 1)).fst (ξ (k m + 1)).snd.fst) (θ_hat m), θ - θ_hat m⟫_ℝ +
            (1 / (2 * μ_bar)) * ‖θ - θ_hat m‖ ^ 2) atTop
        (𝓝 (⟪gradient (smoothCoupling l d act Ω X hdim lam μ_h μ_v
              ξ_bar.fst ξ_bar.snd.fst) ξ_bar.snd.snd, θ - ξ_bar.snd.snd⟫_ℝ +
            (1 / (2 * μ_bar)) * ‖θ - ξ_bar.snd.snd‖ ^ 2)) :=
      (hgrad_lim.inner (tendsto_const_nhds.sub hθhat_lim)).add
        (tendsto_const_nhds.mul ((tendsto_norm.comp (tendsto_const_nhds.sub hθhat_lim)).pow 2))
    exact le_of_tendsto_of_tendsto' hlhs_1 hrhs_lim hlhs_le
  · rw [rTheta_of_gt (lt_of_not_ge hθ), EReal.coe_add_top]; exact le_top

/-- **Theorem 1(c) (`arXiv:2403.10232v1`)**: every cluster point `ξ_bar`
of a `DNNNSRRun` with bounded `L_θ` (`0 < L_min ≤ R.L_θ k ≤ L_max`) and bounded extrapolation
factor (`R.δ (k + 2) ≤ δ_max < 1`) is a limiting-subdifferential critical point of
`totalObjectiveEReal`. -/
theorem theorem_1_c_clusterPoint_isCriticalPoint {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) (hact : ∀ j, ContDiff ℝ 1 (act j))
    {L_min L_max δ_max : ℝ} (hL_min : 0 < L_min) (hL_lb : ∀ k, L_min ≤ R.L_θ k)
    (hL_ub : ∀ k, R.L_θ k ≤ L_max) (hδ_max : δ_max < 1) (hδ_ub : ∀ k, R.δ (k + 2) ≤ δ_max)
    {ξ_bar : DNNNSRState l n d} (hξ_bar : ξ_bar ∈ TauCeti.omegaLimitSet ξ) :
    IsCriticalPoint (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) ξ_bar := by
  let Q := totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M
  obtain ⟨σ, hσ, hlim⟩ := TauCeti.mem_omegaLimitSet_iff_exists_subseq.mp hξ_bar
  have hbox_bar : paramsLinfNorm ξ_bar.snd.snd ≤ M := clusterPoint_paramsLinfNorm_le R hM hlim
  have hQ_bar : Q ξ_bar = (totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
      ξ_bar.fst ξ_bar.snd.fst ξ_bar.snd.snd : EReal) :=
    totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v hbox_bar
  obtain ⟨b, hb_pos, hstep⟩ := exists_limitingSubdiff_totalObjectiveEReal_step_of_bounds R hM hα hβ
    hμ_h hμ_v hact hL_min hL_lb hL_ub
  choose w hw_mem hw_norm using hstep
  have hσ_succ : ∀ j, ∃ m, σ (j + 1) = m + 1 := fun j ↦
    Nat.exists_eq_succ_of_ne_zero
      ((Nat.zero_le (σ 0)).trans_lt (hσ (Nat.succ_pos j))).ne'
  choose m hm using hσ_succ
  have hm_tendsto : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]; intro N
    obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.1 hσ.tendsto_atTop (N + 1)
    refine ⟨J, fun j hj ↦ ?_⟩
    have h1 : N + 1 ≤ σ (j + 1) := hJ (j + 1) (hj.trans (Nat.le_succ j))
    rw [hm j] at h1; omega
  have hstep_full := (tendsto_step_diff_zero_of_bounds R hM hlam hα hβ hμ_h hμ_v
    hL_min (fun k ↦ hL_lb (k + 1)) hδ_max hδ_ub).1
  have hstep_θ := (tendsto_step_diff_zero_of_bounds R hM hlam hα hβ hμ_h hμ_v
    hL_min (fun k ↦ hL_lb (k + 1)) hδ_max hδ_ub).2.2.2
  have hprev_zero : Tendsto (fun k ↦ ‖(ξ k).snd.snd - thetaPrev ξ k‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hstep_θ.congr fun k ↦ by simp only [thetaPrev_succ]
  have hw_zero : Tendsto (fun j ↦ w (m j)) atTop (𝓝 (0 : DNNNSRState l n d →L[ℝ] ℝ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hw_norm (m j)) ?_
    have hsum := ((hstep_full.add hprev_zero).comp hm_tendsto).const_mul b
    simpa only [Function.comp_apply, add_zero, mul_zero] using hsum
  have hu_lim : Tendsto (fun j ↦ ξ (m j + 1)) atTop (𝓝 ξ_bar) :=
    (hlim.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by simp [Function.comp_apply, hm j]
  have hcont_Qreal : Continuous (fun ζ : DNNNSRState l n d ↦
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v ζ.fst ζ.snd.fst ζ.snd.snd) :=
    continuous_totalObjectiveReal (fun j ↦ (hact j).continuous)
  have hval_lim : Tendsto (fun j ↦ (Q (ξ (m j + 1))).toReal) atTop (𝓝 (Q ξ_bar).toReal) := by
    rw [hQ_bar, EReal.toReal_coe]
    exact ((hcont_Qreal.tendsto ξ_bar).comp hu_lim).congr fun j ↦ by
      dsimp only [Q, Function.comp_apply]
      rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v
        (R.paramsLinfNorm_le hM (m j + 1)), EReal.toReal_coe]
  have hQ_bot : totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ_bar ≠ ⊥ := by
    dsimp only [Q] at hQ_bar; rw [hQ_bar]; exact EReal.coe_ne_bot _
  have hQ_top : totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ_bar ≠ ⊤ := by
    dsimp only [Q] at hQ_bar; rw [hQ_bar]; exact EReal.coe_ne_top _
  exact isCriticalPoint_iff.mpr (VariationalAnalysis.mem_limitingSubdiff_of_tendsto
    hQ_bot hQ_top (fun j ↦ hw_mem (m j)) hu_lim hval_lim hw_zero)

/-- **Theorem 1(d) (`arXiv:2403.10232v1`)**: along any convergent
subsequence `ξ ∘ σ → ξ_bar`, the total objective `Q` converges to `Q(ξ_bar)` in both `EReal` and
`.toReal`. -/
theorem theorem_1_d_objective_tendsto {l n : ℕ} {d : Fin (l + 2) → ℕ}
    {act : Fin (l + 1) → ℝ → ℝ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
    {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
    {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ} {ξ : ℕ → DNNNSRState l n d}
    (R : DNNNSRRun l d act Ω X hdim lam α β μ_h μ_v M ξ)
    (hM : 0 ≤ M) (hact : ∀ j, Continuous (act j))
    {σ : ℕ → ℕ} {ξ_bar : DNNNSRState l n d} (hlim : Tendsto (ξ ∘ σ) atTop (𝓝 ξ_bar)) :
    Tendsto (fun m ↦ totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M (ξ (σ m)))
        atTop (𝓝 (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ_bar)) ∧
      Tendsto (fun m ↦ (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M (ξ (σ m))).toReal)
        atTop (𝓝 (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ_bar).toReal) := by
  have hbox_bar : paramsLinfNorm ξ_bar.snd.snd ≤ M := clusterPoint_paramsLinfNorm_le R hM hlim
  have hcont_Qreal : Continuous (fun ζ : DNNNSRState l n d ↦
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v ζ.fst ζ.snd.fst ζ.snd.snd) :=
    continuous_totalObjectiveReal hact
  have hreal_lim : Tendsto (fun m ↦ totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
      (ξ (σ m)).fst (ξ (σ m)).snd.fst (ξ (σ m)).snd.snd) atTop
      (𝓝 (totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        ξ_bar.fst ξ_bar.snd.fst ξ_bar.snd.snd)) :=
    (hcont_Qreal.tendsto ξ_bar).comp hlim
  refine ⟨?_, ?_⟩
  · rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v hbox_bar]
    exact (EReal.continuous_coe_iff.mpr continuous_id |>.tendsto _ |>.comp hreal_lim).congr fun m ↦
      (totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v
        (R.paramsLinfNorm_le hM (σ m))).symm
  · rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v hbox_bar, EReal.toReal_coe]
    exact hreal_lim.congr fun m ↦ by
      rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v
        (R.paramsLinfNorm_le hM (σ m)), EReal.toReal_coe]

end Theorem1Subsequence

end Papers.arxiv_2403_10232
