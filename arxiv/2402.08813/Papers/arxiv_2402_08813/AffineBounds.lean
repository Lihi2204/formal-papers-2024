module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813, https://arxiv.org/abs/2402.08813. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08813.AffineTransform

/-!
# Generalized Approximation Bounds under Affine Cost Transformations

Generalized approximation bounds (`thm:alpha_beta`, `thm:alpha_beta_openloop`), exactness when
`\hat M = M_{(α₁, α₂)}`, and a direct pointwise `ε`-greedy proof of `thm:alpha_beta_openloop` that
does not invoke `AssmN1Alt` or `AssmN2Alt`.

## Main declarations

* `Papers.arxiv_2402_08813.thm_alpha_beta_part1_hat`,
  `Papers.arxiv_2402_08813.thm_alpha_beta_part1_orig`,
  `Papers.arxiv_2402_08813.thm_alpha_beta_part2`,
  `Papers.arxiv_2402_08813.thm_alpha_beta_part3`: generalized affine approximation bounds
  (`thm:alpha_beta` parts 1–3).
* `Papers.arxiv_2402_08813.norm_policyValueFun_sub_optVal_eq_zero_of_hat_eq_affineMDP`:
  exactness when `\hat M = M_{(α₁, α₂)}` (`main.tex:700`).
* `Papers.arxiv_2402_08813.thm_alpha_beta_openloop_hat`,
  `Papers.arxiv_2402_08813.thm_alpha_beta_openloop_hat_of_ne_top`,
  `Papers.arxiv_2402_08813.thm_alpha_beta_openloop_orig`,
  `Papers.arxiv_2402_08813.thm_alpha_beta_openloop_orig_of_ne_top`: open-loop affine bounds
  (`thm:alpha_beta_openloop`).

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813`, Section 3.4 and
Appendix C):
* `main.tex:630-672`, `1692-1731` (`thm:alpha_beta`, `app:alpha_beta`): `thm_alpha_beta_part1_hat`,
  `thm_alpha_beta_part1_orig`, `thm_alpha_beta_part2`, `thm_alpha_beta_part3`.
* `main.tex:675-692` (`thm:alpha_beta_openloop`): `thm_alpha_beta_openloop_hat`,
  `thm_alpha_beta_openloop_orig`.
* `main.tex:694-704` (Section 3.4 remarks):
  `norm_policyValueFun_sub_optVal_eq_zero_of_hat_eq_affineMDP`.

## Formalization notes

* At `main.tex:691`, the proof of `thm:alpha_beta_openloop` notes that `AssmOpenloop` implies
  `AssmN1Alt` and `AssmN2Alt`; for infinite action spaces this implication can fail (see
  `AffineCounterexample.lean`), so `thm_alpha_beta_openloop_hat` and
  `thm_alpha_beta_openloop_orig` are proved here directly via pointwise `ε`-greedy open-loop
  actions without invoking `AssmN1Alt` or `AssmN2Alt`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_08813

section AffineBounds

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

private lemma bellmanMismatchPair_eq_of_eq' (M Mhat : MDP S A) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {κ κhat : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πhat]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w πhat)
    {v₁ v₂ : WeightedSupFun S w} (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) (heq : v₁ = v₂) :
    bellmanMismatchPair M Mhat hw hπ hπhat v₁ hv₁ =
      bellmanMismatchPair M Mhat hw hπ hπhat v₂ hv₂ := by
  subst heq; rfl

private lemma measurable_smul_add_const {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {v : WeightedSupFun S w} (hv : Measurable v) (α₁ c : ℝ) :
    Measurable (α₁ • v + constWeightedSupFun hw c : WeightedSupFun S w) := by
  have hc : Measurable (constWeightedSupFun hw c : WeightedSupFun S w) := by
    have heq : (constWeightedSupFun hw c : S → ℝ) = fun _ ↦ c :=
      funext (constWeightedSupFun_apply hw c)
    exact heq ▸ measurable_const
  exact (hv.const_smul α₁).add hc

private lemma affine_hatOptVal_eq {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hDP : AssmDPSolvable M Mhat w) :
    (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).hatOptVal = hDP.hatOptVal := by
  rw [AssmDPSolvable.hatOptVal_def, AssmDPSolvable.hatOptVal_def]

private lemma affine_scale_norm_eq {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar] (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stM_α : IsPolicyStable (affineMDP M α₁ α₂ hα₁) κ w πhatstar) :
    α₁ * ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ =
      ‖policyValueFun (affineMDP M α₁ α₂ hα₁) hw hπhat_stM_α -
        (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).origOptVal‖ := by
  rw [AssmDPSolvable.origOptVal_def, AssmDPSolvable.origOptVal_def]
  exact (norm_policyValueFun_affineMDP_sub_optValueFun hw α₁ α₂ hα₁ hDP.origDP
    hπhat_stM).symm

private lemma affine_mismatchPair_hatOptVal_eq {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {π πhat : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πhat]
    (hπ : IsPolicyStable M κ w π) (hπ_α : IsPolicyStable (affineMDP M α₁ α₂ hα₁) κ w π)
    (hπhat : IsPolicyStable Mhat κ w πhat) :
    bellmanMismatchPair (affineMDP M α₁ α₂ hα₁) Mhat hw hπ_α hπhat
        (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).hatOptVal
        (mem_valueSet_iff.mp (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).hatOptVal_mem).1 =
      bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat hDP.hatOptVal
        (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 := by
  rw [bellmanMismatchPairAlpha_def]
  exact bellmanMismatchPair_eq_of_eq' _ _ hw hπ_α hπhat _ _
    (affine_hatOptVal_eq hw α₁ α₂ hα₁ hDP)

private lemma affine_origOptVal_eq {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hDP : AssmDPSolvable M Mhat w) :
    (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).origOptVal =
      α₁ • hDP.origOptVal + constWeightedSupFun hw (α₂ / (1 - M.γ)) := by
  rw [AssmDPSolvable.origOptVal_def, hDP.origOptVal_def]
  exact optValueFun_affineMDP hw α₁ α₂ hα₁ hDP.origDP

private lemma affine_mismatchPair_origOptVal_eq {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {π πhat : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πhat]
    (hπ : IsPolicyStable M κ w π) (hπ_α : IsPolicyStable (affineMDP M α₁ α₂ hα₁) κ w π)
    (hπhat : IsPolicyStable Mhat κ w πhat) :
    bellmanMismatchPair (affineMDP M α₁ α₂ hα₁) Mhat hw hπ_α hπhat
        (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).origOptVal
        (mem_valueSet_iff.mp (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).origOptVal_mem).1 =
      bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat (α₁ • hDP.origOptVal)
        ((mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁) := by
  set hDP_α := assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP
  have hsmul_m : Measurable (α₁ • hDP.origOptVal : WeightedSupFun S w) :=
    (mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁
  have horig_m := measurable_smul_add_const hw (mem_valueSet_iff.mp hDP.origOptVal_mem).1
    α₁ (α₂ / (1 - M.γ))
  have hV_α_m : Measurable (hDP_α.origOptVal : WeightedSupFun S w) :=
    (mem_valueSet_iff.mp hDP_α.origOptVal_mem).1
  rw [bellmanMismatchPairAlpha_def,
    bellmanMismatchPair_eq_of_eq' _ _ hw hπ_α hπhat hV_α_m horig_m
      (affine_origOptVal_eq hw α₁ α₂ hα₁ hDP)]
  exact bellmanMismatchPair_add_const (affineMDP M α₁ α₂ hα₁) Mhat hw hDP_α.γ_eq
    hπ_α hπhat hsmul_m (α₂ / (1 - M.γ)) horig_m

private lemma affine_mismatchPolicy_hatOptVal_eq {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπ_α : IsPolicyStable (affineMDP M α₁ α₂ hα₁) κ w π)
    (hπhat : IsPolicyStable Mhat κ w π) :
    bellmanMismatchPolicy (affineMDP M α₁ α₂ hα₁) Mhat hw hπ_α hπhat
        (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).hatOptVal
        (mem_valueSet_iff.mp (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).hatOptVal_mem).1 =
      bellmanMismatchPolicyAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat hDP.hatOptVal
        (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 := by
  rw [bellmanMismatchPolicyAlpha_def, bellmanMismatchPolicy_eq_pair,
    bellmanMismatchPolicy_eq_pair]
  exact bellmanMismatchPair_eq_of_eq' _ _ hw hπ_α hπhat _ _
    (affine_hatOptVal_eq hw α₁ α₂ hα₁ hDP)

private lemma affine_mismatchPolicy_origOptVal_eq {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπ_α : IsPolicyStable (affineMDP M α₁ α₂ hα₁) κ w π)
    (hπhat : IsPolicyStable Mhat κ w π) :
    bellmanMismatchPolicy (affineMDP M α₁ α₂ hα₁) Mhat hw hπ_α hπhat
        (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).origOptVal
        (mem_valueSet_iff.mp (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).origOptVal_mem).1 =
      bellmanMismatchPolicyAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat (α₁ • hDP.origOptVal)
        ((mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁) := by
  have h := affine_mismatchPair_origOptVal_eq hw α₁ α₂ hα₁ hDP hπ hπ_α hπhat
  rw [bellmanMismatchPairAlpha_def] at h
  rw [bellmanMismatchPolicyAlpha_def, bellmanMismatchPolicy_eq_pair,
    bellmanMismatchPolicy_eq_pair]
  exact h

private lemma affine_div_one_le {α₁ r d x : ℝ} (hα₁ : 0 < α₁) (hr : 1 - r ≠ 0)
    (hle : α₁ * d ≤ (1 / (1 - r)) * x) :
    d ≤ (1 / (α₁ * (1 - r))) * x := by
  have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hα₁).le
  have hlhs : α₁⁻¹ * (α₁ * d) = d := by field_simp [hα₁.ne']
  have hrhs : α₁⁻¹ * ((1 / (1 - r)) * x) = (1 / (α₁ * (1 - r))) * x := by
    field_simp [hα₁.ne', hr]
  rwa [hlhs, hrhs] at hmul

private lemma affine_div_two_le {α₁ r d x y : ℝ} (hα₁ : 0 < α₁) (hr : 1 - r ≠ 0)
    (hle : α₁ * d ≤ (1 / (1 - r)) * x + ((1 + r) / (1 - r) ^ 2) * y) :
    d ≤ (1 / (α₁ * (1 - r))) * x + ((1 + r) / (α₁ * (1 - r) ^ 2)) * y := by
  have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hα₁).le
  have hlhs : α₁⁻¹ * (α₁ * d) = d := by field_simp [hα₁.ne']
  have hc1 : α₁⁻¹ * ((1 / (1 - r)) * x) = (1 / (α₁ * (1 - r))) * x := by
    field_simp [hα₁.ne', hr]
  have hc2 : α₁⁻¹ * (((1 + r) / (1 - r) ^ 2) * y) =
      ((1 + r) / (α₁ * (1 - r) ^ 2)) * y := by
    field_simp [hα₁.ne', hr]
  rwa [hlhs, mul_add, hc1, hc2] at hmul

/-- `Theorem \ref{thm:alpha_beta}`, part 1 (bound in terms of `\hat V^\star`, `main.tex:633-640`):
`‖V^{\hat π^\star} - V^\star‖_w ≤
(1 / (α₁ (1 - γ κ))) (D_{(α₁, α₂)}^{\hat π^\star} \hat V^\star +
D_{(α₁, α₂)}^{π^\star, \hat π^\star} \hat V^\star)`. -/
theorem thm_alpha_beta_part1_hat {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (α₁ * (1 - M.γ * κ))) *
        (bellmanMismatchPolicyAlpha M Mhat α₁ α₂ hα₁ hw hπhat_stM hπhat_stH hDP.hatOptVal
            (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 +
          bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπstar_st hπhat_stH hDP.hatOptVal
            (mem_valueSet_iff.mp hDP.hatOptVal_mem).1) := by
  have hπstar_st_α := (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ πstar).mpr hπstar_st
  have hπhat_stM_α := (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ πhatstar).mpr hπhat_stM
  have hb := thm_bound_part1_hat hw (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP)
    (by rwa [greedySet_affineMDP_origOptVal hw α₁ α₂ hα₁ hDP]) hπstar_st_α
    (by rwa [affine_hatOptVal_eq hw α₁ α₂ hα₁ hDP]) hπhat_stM_α hπhat_stH
  rw [← affine_scale_norm_eq hw α₁ α₂ hα₁ hDP hπhat_stM hπhat_stM_α, affineMDP_γ,
    affine_mismatchPolicy_hatOptVal_eq hw α₁ α₂ hα₁ hDP hπhat_stM hπhat_stM_α hπhat_stH,
    affine_mismatchPair_hatOptVal_eq hw α₁ α₂ hα₁ hDP hπstar_st hπstar_st_α hπhat_stH] at hb
  exact affine_div_one_le hα₁ (sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one).ne' hb

/-- `Theorem \ref{thm:alpha_beta}`, part 1 (bound in terms of `α₁ V^\star`, `main.tex:642-650`). -/
theorem thm_alpha_beta_part1_orig {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (α₁ * (1 - M.γ * κ))) *
          bellmanMismatchPolicyAlpha M Mhat α₁ α₂ hα₁ hw hπhat_stM hπhat_stH
            (α₁ • hDP.origOptVal) ((mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁) +
        ((1 + M.γ * κ) / (α₁ * (1 - M.γ * κ) ^ 2)) *
          bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπstar_st hπhat_stH
            (α₁ • hDP.origOptVal) ((mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁) := by
  have hπstar_st_α := (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ πstar).mpr hπstar_st
  have hπhat_stM_α := (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ πhatstar).mpr hπhat_stM
  have hb := thm_bound_part1_orig hw (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP)
    (by rwa [greedySet_affineMDP_origOptVal hw α₁ α₂ hα₁ hDP]) hπstar_st_α
    (by rwa [affine_hatOptVal_eq hw α₁ α₂ hα₁ hDP]) hπhat_stM_α hπhat_stH
  rw [← affine_scale_norm_eq hw α₁ α₂ hα₁ hDP hπhat_stM hπhat_stM_α, affineMDP_γ,
    affine_mismatchPolicy_origOptVal_eq hw α₁ α₂ hα₁ hDP hπhat_stM hπhat_stM_α hπhat_stH,
    affine_mismatchPair_origOptVal_eq hw α₁ α₂ hα₁ hDP hπstar_st hπstar_st_α hπhat_stH] at hb
  exact affine_div_two_le hα₁ (sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one).ne' hb

/-- `Theorem \ref{thm:alpha_beta}`, part 2 (`main.tex:651-659`): under `AssmDPSolvable`,
`AssmStability`, and `AssmN1Alt`. -/
theorem thm_alpha_beta_part2 {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hN1 : AssmN1Alt M Mhat α₁ α₂ κ hα₁ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (α₁ * (1 - M.γ * κ))) *
        (bellmanMismatchPolicyAlpha M Mhat α₁ α₂ hα₁ hw hπhat_stM hπhat_stH hDP.hatOptVal
            (mem_valueSet_iff.mp hDP.hatOptVal_mem).1 +
          (bellmanOptMismatchERealAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal) := by
  have hπhat_stM_α := (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ πhatstar).mpr hπhat_stM
  have hb := thm_bound_part2 hw (assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP)
    (assmStability_affineMDP hw α₁ α₂ hα₁ hDP hStab)
    ((assmN1Alt_iff_assmN1_affineMDP hw α₁ α₂ κ hα₁ hDP).mp hN1)
    (by rwa [affine_hatOptVal_eq hw α₁ α₂ hα₁ hDP]) hπhat_stM_α hπhat_stH
  rw [← affine_scale_norm_eq hw α₁ α₂ hα₁ hDP hπhat_stM hπhat_stM_α, affineMDP_γ,
    affine_mismatchPolicy_hatOptVal_eq hw α₁ α₂ hα₁ hDP hπhat_stM hπhat_stM_α hπhat_stH,
    affine_hatOptVal_eq hw α₁ α₂ hα₁ hDP, ← bellmanOptMismatchERealAlpha_def] at hb
  exact affine_div_one_le hα₁ (sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one).ne' hb

/-- `Theorem \ref{thm:alpha_beta}`, part 3 (`main.tex:660-671`): under `AssmDPSolvable`,
`AssmStability`, and `AssmN2Alt`. -/
theorem thm_alpha_beta_part3 {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hN2 : AssmN2Alt M Mhat α₁ α₂ κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (α₁ * (1 - M.γ * κ))) *
          bellmanMismatchPolicyAlpha M Mhat α₁ α₂ hα₁ hw hπhat_stM hπhat_stH
            (α₁ • hDP.origOptVal) ((mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁) +
        ((1 + M.γ * κ) / (α₁ * (1 - M.γ * κ) ^ 2)) *
          (bellmanOptMismatchERealAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal := by
  set hDP_α := assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP
  have hπhat_stM_α := (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ πhatstar).mpr hπhat_stM
  have hb := thm_bound_part3 hw hDP_α
    (assmStability_affineMDP hw α₁ α₂ hα₁ hDP hStab)
    ((assmN2Alt_iff_assmN2_affineMDP hw α₁ α₂ κ hα₁ hDP).mp hN2)
    (by rwa [affine_hatOptVal_eq hw α₁ α₂ hα₁ hDP]) hπhat_stM_α hπhat_stH
  have hsmul_m : Measurable (α₁ • hDP.origOptVal : WeightedSupFun S w) :=
    (mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁
  have hsmul_lb : ∀ s', α₁ * M.cMinDiv ≤ (α₁ • hDP.origOptVal : WeightedSupFun S w) s' :=
    fun s' ↦ mul_le_mul_of_nonneg_left ((mem_valueSet_iff.mp hDP.origOptVal_mem).2 s') hα₁.le
  have hopt_fun : (hDP_α.origOptVal : S → ℝ) =
      fun s' ↦ (α₁ • hDP.origOptVal : WeightedSupFun S w) s' + α₂ / (1 - M.γ) := by
    funext s'; simp [affine_origOptVal_eq hw α₁ α₂ hα₁ hDP, WeightedSupFun.coe_add]
  have hopt_eq : bellmanOptMismatchEReal (affineMDP M α₁ α₂ hα₁) Mhat w hDP_α.origOptVal =
      bellmanOptMismatchERealAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal) := by
    rw [bellmanOptMismatchERealAlpha_def, hopt_fun]
    exact bellmanOptMismatchEReal_add_const (affineMDP M α₁ α₂ hα₁) Mhat w hDP_α.γ_eq
      hsmul_m hsmul_lb (α₂ / (1 - M.γ))
  rw [← affine_scale_norm_eq hw α₁ α₂ hα₁ hDP hπhat_stM hπhat_stM_α, affineMDP_γ,
    affine_mismatchPolicy_origOptVal_eq hw α₁ α₂ hα₁ hDP hπhat_stM hπhat_stM_α hπhat_stH,
    hopt_eq] at hb
  exact affine_div_two_le hα₁ (sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one).ne' hb

/-- Section 3.4 remark (`main.tex:700`): if `Mhat = affineMDP M α₁ α₂ hα₁`, then `πhatstar`
achieves zero approximation error `‖V^{\hat π^\star} - V^\star‖_w = 0`. -/
theorem norm_policyValueFun_sub_optVal_eq_zero_of_hat_eq_affineMDP {M Mhat : MDP S A}
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ}
    (hDP : AssmDPSolvable M Mhat w) (hhat : Mhat = affineMDP M α₁ α₂ hα₁)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ = 0 := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  subst hhat
  have hDP_α := isDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP.origDP
  have hπhat_gr' : πhatstar ∈ greedySet (affineMDP M α₁ α₂ hα₁) (optValueFun hDP_α) := by
    have heq : optValueFun hDP_α = hDP.hatOptVal := by
      rw [AssmDPSolvable.hatOptVal_def]
    rwa [heq]
  have heq_val : policyValueFun (affineMDP M α₁ α₂ hα₁) hw hπhat_stH = optValueFun hDP_α :=
    policyValueFun_eq_optValueFun_of_greedy hw hDP_α hπhat_gr' hπhat_stH
  have hscale := norm_policyValueFun_affineMDP_sub_optValueFun hw α₁ α₂ hα₁ hDP.origDP
    hπhat_stM
  rw [heq_val, sub_self, norm_zero, ← hDP.origOptVal_def] at hscale
  exact (mul_eq_zero.mp hscale.symm).resolve_left hα₁.ne'

private lemma nonempty_action_of_markovKernel {π : Kernel S A} [IsMarkovKernel π] (s : S) :
    Nonempty A := by
  by_contra hno
  have hAe : IsEmpty A := not_nonempty_iff.mp hno
  have hu : (univ : Set A) = ∅ := univ_eq_empty_iff.mpr hAe
  have h1 : (π s) univ = 1 := measure_univ
  rw [hu, measure_empty] at h1
  exact zero_ne_one h1

private lemma openLoop_eps_action {M : MDP S A} {w : S → ℝ} {κ : ℝ}
    (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    {v : WeightedSupFun S w} (hv : Measurable v) {b : ℝ} (hb : ∀ s', b ≤ v s')
    (s : S) (htop : bellmanOptOpEReal M v s ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, bellmanOpReal M (openLoopPolicy a) v s < bellmanOptOpReal M v s + ε := by
  set r : ℝ := bellmanOptOpReal M v s
  have hbot : bellmanOptOpEReal M v s ≠ ⊥ := bellmanOptOpEReal_ne_bot_of_bddBelow M hb s
  have hcoe : (r : EReal) = bellmanOptOpEReal M v s := coe_bellmanOptOpReal_eq_of_ne_top M hb htop
  have hlt : bellmanOptOpEReal M v s < ((r + ε : ℝ) : EReal) := by
    rw [← hcoe, EReal.coe_lt_coe_iff]
    linarith
  rw [bellmanOptOpEReal_def] at hlt
  have hex : ∃ a : A, bellmanActionEReal M v s a < ((r + ε : ℝ) : EReal) := by
    by_contra hno
    push Not at hno
    exact (not_le_of_gt hlt) (le_iInf hno)
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ?_⟩
  have hint : Integrable v (M.kernel (s, a)) := by
    simpa only [policyNextKernel_openLoopPolicy] using
      integrable_of_measurable_weightedSupFun ((h1 a).integrable_weight s) hv
  have hact : bellmanActionEReal M v s a = (bellmanOpReal M (openLoopPolicy a) v s : EReal) := by
    rw [bellmanActionEReal_def, bellmanOpReal_def, policyCost_openLoopPolicy,
      policyNextKernel_openLoopPolicy, extIntegral_eq_coe_integral hint,
      ← EReal.coe_mul, ← EReal.coe_add]
  rw [hact, EReal.coe_lt_coe_iff] at ha
  exact ha

private lemma norm_optVal_sub_hatOptVal_le_maxMismatch_hat_of_openLoop {M Mhat : MDP S A}
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP)
    (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    (h2 : ∀ a : A, IsPolicyStable Mhat κ w (openLoopPolicy a))
    (hfin : bellmanMaxMismatch M Mhat w hDP.hatOptVal ≠ ⊤) :
    ‖hDP.origOptVal - hDP.hatOptVal‖ ≤
      (1 / (1 - M.γ * κ)) * (bellmanMaxMismatch M Mhat w hDP.hatOptVal).toReal := by
  obtain ⟨πstar, hπstar_gr, hπstar_st_mem⟩ := hStab.orig_nonempty
  obtain ⟨hπstar_mk, hπstar_st⟩ := mem_policyStableSet_iff.mp hπstar_st_mem
  obtain ⟨πhatstar, ⟨hπhat_gr, _⟩, hπhat_st_mem⟩ := hStab.hat_nonempty
  obtain ⟨hπhat_mk, hπhat_st⟩ := mem_policyStableSet_iff.mp hπhat_st_mem
  have hA : S → Nonempty A := fun s ↦ nonempty_action_of_markovKernel (π := πhatstar) s
  set Vstar := hDP.origOptVal
  set Vhat := hDP.hatOptVal
  have hVstar_mem := hDP.origOptVal_mem
  have hVhat_mem := hDP.hatOptVal_mem
  have hVstar_m : Measurable Vstar := (mem_valueSet_iff.mp hVstar_mem).1
  have hVhat_m : Measurable Vhat := (mem_valueSet_iff.mp hVhat_mem).1
  have hVhat_lb : ∀ s', Mhat.cMinDiv ≤ Vhat s' := (mem_valueSet_iff.mp hVhat_mem).2
  have hm_le := bellmanOptMismatchEReal_le_bellmanMaxMismatch_of_openLoop hw h1 h2 hA
    hVhat_m hVhat_lb
  have hm_fin : bellmanOptMismatchEReal M Mhat w Vhat ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hm_le
  set d : ℝ := (bellmanMaxMismatch M Mhat w Vhat).toReal
  have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
  have hm_real : (bellmanOptMismatchEReal M Mhat w Vhat).toReal ≤ d :=
    ENNReal.toReal_mono hfin hm_le
  have hr0 : 0 ≤ M.γ * κ := mul_nonneg M.γ_nonneg hπstar_st.κ_pos.le
  have hbound : ‖Vstar - Vhat‖ ≤ d / (1 - M.γ * κ) := by
    refine norm_sub_le_div_of_abs_le hw hr0 hπstar_st.γ_mul_κ_lt_one hd_nn fun ε hε s ↦ ?_
    have hVstar_eq : Vstar s = bellmanOptOpReal M Vstar s := by
      change hDP.origOptVal s = bellmanOptOpReal M hDP.origOptVal s
      rw [hDP.origOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.origDP s).symm
    have hVhat_eq : Vhat s = bellmanOptOpReal Mhat Vhat s := by
      change hDP.hatOptVal s = bellmanOptOpReal Mhat hDP.hatOptVal s
      rw [hDP.hatOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.hatDP s).symm
    have hopt_nt : bellmanOptOpEReal M Vhat s ≠ ⊤ := by
      have hle_s := le_iSup (fun s' ↦
        if bellmanOptOpEReal M Vhat s' = ⊤ ∨ bellmanOptOpEReal M Vhat s' = ⊥ ∨
            bellmanOptOpEReal Mhat Vhat s' = ⊤ ∨ bellmanOptOpEReal Mhat Vhat s' = ⊥ ∨ w s' ≤ 0
        then ⊤
        else ENNReal.ofReal (|bellmanOptOpReal M Vhat s' - bellmanOptOpReal Mhat Vhat s'| / w s'))
        s
      rw [← bellmanOptMismatchEReal_def] at hle_s
      intro htop
      simp only [htop, true_or, ↓reduceIte] at hle_s
      exact hm_fin (top_unique hle_s)
    obtain ⟨a, ha⟩ := openLoop_eps_action h1 hVhat_m hVhat_lb s hopt_nt hε
    have ha_le_opt : Vstar s ≤ bellmanOpReal M (openLoopPolicy a) Vstar s := by
      rw [hVstar_eq]
      exact bellmanOptOpReal_le_bellmanOpReal M (openLoopPolicy a) hVstar_m
        (mem_valueSet_iff.mp hVstar_mem).2 ((h1 a).integrable_cost s)
        (integrable_of_measurable_weightedSupFun ((h1 a).integrable_weight s) hVstar_m)
    have hopt_le_π : bellmanOptOpReal M Vhat s ≤ bellmanOpReal M πstar Vhat s :=
      bellmanOptOpReal_le_bellmanOpReal M πstar hVhat_m hVhat_lb (hπstar_st.integrable_cost s)
        (integrable_of_measurable_weightedSupFun (hπstar_st.integrable_weight s) hVhat_m)
    have hπ_eq : Vstar s = bellmanOpReal M πstar Vstar s := by
      have hint := integrable_of_measurable_weightedSupFun (hπstar_st.integrable_weight s) hVstar_m
      have hg := (mem_greedySet_iff.mp hπstar_gr).2 s
      rw [bellmanOpEReal_eq_coe_real M πstar (hπstar_st.integrable_cost s) hint] at hg
      rw [hVstar_eq, bellmanOptOpReal_def, ← hg, EReal.toReal_coe]
    have hcontr_a :
        |bellmanOpReal M (openLoopPolicy a) Vstar s - bellmanOpReal M (openLoopPolicy a) Vhat s| ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s :=
      abs_bellmanOpReal_sub_le M hw (h1 a) hVstar_m hVhat_m s
    have hcontr_π : |bellmanOpReal M πstar Vhat s - bellmanOpReal M πstar Vstar s| ≤
        M.γ * κ * ‖Vstar - Vhat‖ * w s := by
      have : IsPosWeight w := isPosWeight_of_one_le hw
      simpa only [norm_sub_rev Vhat Vstar] using
        abs_bellmanOpReal_sub_le M hw hπstar_st hVhat_m hVstar_m s
    have hmis0 := abs_bellmanOptOpReal_sub_le_bellmanOptMismatchEReal_mul M Mhat hw hm_fin s
    have hmis : |bellmanOptOpReal M Vhat s - bellmanOptOpReal Mhat Vhat s| ≤ d * w s :=
      hmis0.trans (mul_le_mul_of_nonneg_right hm_real (zero_le_one.trans (hw s)))
    have hpos_dir : Vstar s - Vhat s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1' : Vstar s - bellmanOptOpReal M Vhat s ≤
          bellmanOpReal M (openLoopPolicy a) Vstar s -
            bellmanOpReal M (openLoopPolicy a) Vhat s + ε := by linarith
      have h2' : bellmanOpReal M (openLoopPolicy a) Vstar s -
          bellmanOpReal M (openLoopPolicy a) Vhat s ≤ M.γ * κ * ‖Vstar - Vhat‖ * w s :=
        (le_abs_self _).trans hcontr_a
      have h3' : bellmanOptOpReal M Vhat s - Vhat s ≤ d * w s := by
        rw [hVhat_eq]; exact (le_abs_self _).trans hmis
      linarith
    have hneg_dir : Vhat s - Vstar s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1' : bellmanOptOpReal M Vhat s - Vstar s ≤
          bellmanOpReal M πstar Vhat s - bellmanOpReal M πstar Vstar s := by linarith
      have h2' : bellmanOpReal M πstar Vhat s - bellmanOpReal M πstar Vstar s ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s := (le_abs_self _).trans hcontr_π
      have h3' : Vhat s - bellmanOptOpReal M Vhat s ≤ d * w s := by
        rw [hVhat_eq]; exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact hmis)
      linarith
    exact abs_le.mpr ⟨by linarith, hpos_dir⟩
  rw [div_eq_mul_inv, mul_comm, ← one_div] at hbound
  exact hbound

private lemma norm_optVal_sub_hatOptVal_le_maxMismatch_orig_of_openLoop {M Mhat : MDP S A}
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP)
    (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    (h2 : ∀ a : A, IsPolicyStable Mhat κ w (openLoopPolicy a))
    (hfin : bellmanMaxMismatch M Mhat w hDP.origOptVal ≠ ⊤) :
    ‖hDP.origOptVal - hDP.hatOptVal‖ ≤
      (1 / (1 - M.γ * κ)) * (bellmanMaxMismatch M Mhat w hDP.origOptVal).toReal := by
  obtain ⟨πstar, hπstar_gr, hπstar_st_mem⟩ := hStab.orig_nonempty
  obtain ⟨hπstar_mk, hπstar_st⟩ := mem_policyStableSet_iff.mp hπstar_st_mem
  obtain ⟨πhatstar, ⟨hπhat_gr, _⟩, hπhat_st_mem⟩ := hStab.hat_nonempty
  obtain ⟨hπhat_mk, hπhat_st⟩ := mem_policyStableSet_iff.mp hπhat_st_mem
  have hA : S → Nonempty A := fun s ↦ nonempty_action_of_markovKernel (π := πstar) s
  set Vstar := hDP.origOptVal
  set Vhat := hDP.hatOptVal
  have hVstar_mem := hDP.origOptVal_mem
  have hVhat_mem := hDP.hatOptVal_mem
  have hVstar_m : Measurable Vstar := (mem_valueSet_iff.mp hVstar_mem).1
  have hVhat_m : Measurable Vhat := (mem_valueSet_iff.mp hVhat_mem).1
  have hVstar_lb : ∀ s', M.cMinDiv ≤ Vstar s' := (mem_valueSet_iff.mp hVstar_mem).2
  have hm_le := bellmanOptMismatchEReal_le_bellmanMaxMismatch_of_openLoop hw h1 h2 hA
    hVstar_m hVstar_lb
  have hm_fin : bellmanOptMismatchEReal M Mhat w Vstar ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hm_le
  set d : ℝ := (bellmanMaxMismatch M Mhat w Vstar).toReal
  have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
  have hm_real : (bellmanOptMismatchEReal M Mhat w Vstar).toReal ≤ d :=
    ENNReal.toReal_mono hfin hm_le
  have hr0 : 0 ≤ M.γ * κ := mul_nonneg M.γ_nonneg hπstar_st.κ_pos.le
  have hbound : ‖Vstar - Vhat‖ ≤ d / (1 - M.γ * κ) := by
    refine norm_sub_le_div_of_abs_le hw hr0 hπstar_st.γ_mul_κ_lt_one hd_nn fun ε hε s ↦ ?_
    have hVstar_eq : Vstar s = bellmanOptOpReal M Vstar s := by
      change hDP.origOptVal s = bellmanOptOpReal M hDP.origOptVal s
      rw [hDP.origOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.origDP s).symm
    have hVhat_eq : Vhat s = bellmanOptOpReal Mhat Vhat s := by
      change hDP.hatOptVal s = bellmanOptOpReal Mhat hDP.hatOptVal s
      rw [hDP.hatOptVal_def]
      exact (bellmanOptOpReal_optValueFun hDP.hatDP s).symm
    have hopt_nt : bellmanOptOpEReal Mhat Vstar s ≠ ⊤ := by
      have hle_s := le_iSup (fun s' ↦
        if bellmanOptOpEReal M Vstar s' = ⊤ ∨ bellmanOptOpEReal M Vstar s' = ⊥ ∨
            bellmanOptOpEReal Mhat Vstar s' = ⊤ ∨ bellmanOptOpEReal Mhat Vstar s' = ⊥ ∨ w s' ≤ 0
        then ⊤
        else ENNReal.ofReal
          (|bellmanOptOpReal M Vstar s' - bellmanOptOpReal Mhat Vstar s'| / w s'))
        s
      rw [← bellmanOptMismatchEReal_def] at hle_s
      intro htop
      simp only [htop, true_or, or_true, ↓reduceIte] at hle_s
      exact hm_fin (top_unique hle_s)
    obtain ⟨a, ha⟩ := openLoop_eps_action h2 hVstar_m hVstar_lb s hopt_nt hε
    have ha_le_opt : Vhat s ≤ bellmanOpReal Mhat (openLoopPolicy a) Vhat s := by
      rw [hVhat_eq]
      exact bellmanOptOpReal_le_bellmanOpReal Mhat (openLoopPolicy a) hVhat_m
        (mem_valueSet_iff.mp hVhat_mem).2 ((h2 a).integrable_cost s)
        (integrable_of_measurable_weightedSupFun ((h2 a).integrable_weight s) hVhat_m)
    have hopt_le_πhat :
        bellmanOptOpReal Mhat Vstar s ≤ bellmanOpReal Mhat πhatstar Vstar s :=
      bellmanOptOpReal_le_bellmanOpReal Mhat πhatstar hVstar_m hVstar_lb
        (hπhat_st.integrable_cost s)
        (integrable_of_measurable_weightedSupFun (hπhat_st.integrable_weight s) hVstar_m)
    have hπhat_eq : Vhat s = bellmanOpReal Mhat πhatstar Vhat s := by
      have hint := integrable_of_measurable_weightedSupFun (hπhat_st.integrable_weight s) hVhat_m
      have hg := (mem_greedySet_iff.mp hπhat_gr).2 s
      rw [bellmanOpEReal_eq_coe_real Mhat πhatstar (hπhat_st.integrable_cost s) hint] at hg
      rw [hVhat_eq, bellmanOptOpReal_def, ← hg, EReal.toReal_coe]
    have hcontr_πhat : |bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s| ≤
        M.γ * κ * ‖Vstar - Vhat‖ * w s := by
      simpa only [hDP.γ_eq] using abs_bellmanOpReal_sub_le Mhat hw hπhat_st hVstar_m hVhat_m s
    have hcontr_a :
        |bellmanOpReal Mhat (openLoopPolicy a) Vhat s -
            bellmanOpReal Mhat (openLoopPolicy a) Vstar s| ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s := by
      have : IsPosWeight w := isPosWeight_of_one_le hw
      simpa only [hDP.γ_eq, norm_sub_rev Vhat Vstar] using
        abs_bellmanOpReal_sub_le Mhat hw (h2 a) hVhat_m hVstar_m s
    have hmis0 := abs_bellmanOptOpReal_sub_le_bellmanOptMismatchEReal_mul M Mhat hw hm_fin s
    have hmis : |bellmanOptOpReal M Vstar s - bellmanOptOpReal Mhat Vstar s| ≤ d * w s :=
      hmis0.trans (mul_le_mul_of_nonneg_right hm_real (zero_le_one.trans (hw s)))
    have hpos_dir : Vstar s - Vhat s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1' : Vstar s - bellmanOptOpReal Mhat Vstar s ≤ d * w s := by
        rw [hVstar_eq]; exact (le_abs_self _).trans hmis
      have h2' : bellmanOptOpReal Mhat Vstar s - Vhat s ≤
          bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s := by linarith
      have h3' : bellmanOpReal Mhat πhatstar Vstar s - bellmanOpReal Mhat πhatstar Vhat s ≤
          M.γ * κ * ‖Vstar - Vhat‖ * w s := (le_abs_self _).trans hcontr_πhat
      linarith
    have hneg_dir : Vhat s - Vstar s ≤ (M.γ * κ * ‖Vstar - Vhat‖ + d) * w s + ε := by
      have h1' : Vhat s - bellmanOptOpReal Mhat Vstar s ≤
          bellmanOpReal Mhat (openLoopPolicy a) Vhat s -
            bellmanOpReal Mhat (openLoopPolicy a) Vstar s + ε := by linarith
      have h2' : bellmanOpReal Mhat (openLoopPolicy a) Vhat s -
          bellmanOpReal Mhat (openLoopPolicy a) Vstar s ≤ M.γ * κ * ‖Vstar - Vhat‖ * w s :=
        (le_abs_self _).trans hcontr_a
      have h3' : bellmanOptOpReal Mhat Vstar s - Vstar s ≤ d * w s := by
        rw [hVstar_eq]; exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact hmis)
      linarith
    exact abs_le.mpr ⟨by linarith, hpos_dir⟩
  rw [div_eq_mul_inv, mul_comm, ← one_div] at hbound
  exact hbound

/-- `Theorem \ref{thm:alpha_beta_openloop}`, part 1 (`main.tex:678-682`, in `ℝ≥0∞`):
under `AssmDPSolvable`, `AssmStability`, and `AssmOpenloop` (without `AssmN1Alt`!),
`‖V^{\hat π^\star} - V^\star‖_w ≤ (2 / (α₁ (1 - γ κ))) D_{(α₁, α₂)}^{max} \hat V^\star`. -/
theorem thm_alpha_beta_openloop_hat {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (α₁ * (1 - M.γ * κ))) *
        bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal := by
  have h1γ_pos : 0 < 1 - M.γ * κ := sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one
  have hc_pos : 0 < 2 / (α₁ * (1 - M.γ * κ)) := div_pos two_pos (mul_pos hα₁ h1γ_pos)
  by_cases hfin : bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal = ⊤
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']; exact le_top
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have hDP_α := assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP
  have hStab_α := assmStability_affineMDP hw α₁ α₂ hα₁ hDP hStab
  have h1_α : ∀ a : A, IsPolicyStable (affineMDP M α₁ α₂ hα₁) κ w (openLoopPolicy a) :=
    fun a ↦ (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ (openLoopPolicy a)).mpr
      (hopen.openLoop_orig a)
  have hπhat_stM_α := (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ πhatstar).mpr hπhat_stM
  have hhat_eq : hDP_α.hatOptVal = hDP.hatOptVal := by
    rw [AssmDPSolvable.hatOptVal_def, AssmDPSolvable.hatOptVal_def]
  have hπhat_gr_α : πhatstar ∈ greedySet Mhat hDP_α.hatOptVal := by
    rw [hhat_eq]; exact hπhat_gr
  have hπhat_gr' : πhatstar ∈ greedySet Mhat (optValueFun hDP_α.hatDP) := by
    simpa only [← hDP_α.hatOptVal_def] using hπhat_gr_α
  have hVhat_eq : policyValueFun Mhat hw hπhat_stH = hDP_α.hatOptVal := by
    rw [hDP_α.hatOptVal_def]
    exact policyValueFun_eq_optValueFun_of_greedy hw hDP_α.hatDP hπhat_gr' hπhat_stH
  have hpol := norm_policyValueFun_sub_le_right (affineMDP M α₁ α₂ hα₁) Mhat hw
    hπhat_stM_α hπhat_stH
  have hVhat_m : Measurable (hDP.hatOptVal : S → ℝ) := (mem_valueSet_iff.mp hDP.hatOptVal_mem).1
  have hpol_max := ofReal_bellmanMismatchPolicy_le_bellmanMaxMismatch (affineMDP M α₁ α₂ hα₁) Mhat
    hw hπhat_stM_α hπhat_stH h1_α hopen.openLoop_hat hVhat_m
  have hpol_le : bellmanMismatchPolicy (affineMDP M α₁ α₂ hα₁) Mhat hw hπhat_stM_α hπhat_stH
      (policyValueFun Mhat hw hπhat_stH) (measurable_policyValueFun Mhat hw hπhat_stH) ≤
      (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal := by
    rw [bellmanMismatchPolicy_eq_pair,
      bellmanMismatchPair_eq_of_eq' _ _ hw hπhat_stM_α hπhat_stH _ hVhat_m
        (hVhat_eq.trans hhat_eq),
      ← bellmanMismatchPolicy_eq_pair, bellmanMaxMismatchAlpha_def]
    exact (ENNReal.ofReal_le_iff_le_toReal
      (by simpa only [bellmanMaxMismatchAlpha_def] using hfin)).mp hpol_max
  have hval := norm_optVal_sub_hatOptVal_le_maxMismatch_hat_of_openLoop hw hDP_α hStab_α h1_α
    hopen.openLoop_hat (by simpa only [hhat_eq, ← bellmanMaxMismatchAlpha_def] using hfin)
  rw [affineMDP_γ, hhat_eq, ← bellmanMaxMismatchAlpha_def] at hval
  have htri : ‖policyValueFun (affineMDP M α₁ α₂ hα₁) hw hπhat_stM_α - hDP_α.origOptVal‖ ≤
      ‖policyValueFun (affineMDP M α₁ α₂ hα₁) hw hπhat_stM_α - policyValueFun Mhat hw hπhat_stH‖ +
        ‖hDP_α.origOptVal - hDP.hatOptVal‖ := by
    rw [hVhat_eq, hhat_eq, norm_sub_rev hDP_α.origOptVal hDP.hatOptVal]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hscale : α₁ * ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ =
      ‖policyValueFun (affineMDP M α₁ α₂ hα₁) hw hπhat_stM_α - hDP_α.origOptVal‖ := by
    rw [AssmDPSolvable.origOptVal_def, AssmDPSolvable.origOptVal_def]
    exact (norm_policyValueFun_affineMDP_sub_optValueFun hw α₁ α₂ hα₁ hDP.origDP
      hπhat_stM).symm
  set c : ℝ := 1 / (1 - M.γ * κ)
  have hc0 : 0 ≤ c := (div_pos zero_lt_one h1γ_pos).le
  have hcomb : α₁ * ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (1 - M.γ * κ)) * (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal := by
    rw [hscale]
    rw [affineMDP_γ, ← bellmanMismatchPolicy_eq_pair] at hpol
    have h1 := hpol.trans (mul_le_mul_of_nonneg_left hpol_le hc0)
    have hsum : c * (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal +
        c * (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal =
        (2 / (1 - M.γ * κ)) *
          (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal := by
      dsimp only [c]; ring
    linarith
  have hreal : ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (α₁ * (1 - M.γ * κ))) *
        (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hα₁).le
    have hlhs : α₁⁻¹ * (α₁ * ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖) =
        ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ := by field_simp [hα₁.ne']
    have hrhs : α₁⁻¹ * ((2 / (1 - M.γ * κ)) *
          (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal) =
        (2 / (α₁ * (1 - M.γ * κ))) *
          (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal := by
      field_simp [hα₁.ne', h1γ_pos.ne']
    rwa [hlhs, hrhs] at hmul
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
  exact hreal

/-- `Theorem \ref{thm:alpha_beta_openloop}`, part 1 in `ℝ` when `bellmanMaxMismatchAlpha ≠ ⊤`. -/
theorem thm_alpha_beta_openloop_hat_of_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (hfin : bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (α₁ * (1 - M.γ * κ))) *
        (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal := by
  have h := thm_alpha_beta_openloop_hat hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH
  have h1γ_pos : 0 < 1 - M.γ * κ := sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one
  have hc_nn : 0 ≤ 2 / (α₁ * (1 - M.γ * κ)) := div_nonneg zero_le_two (mul_pos hα₁ h1γ_pos).le
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn] at h
  exact h

/-- `Theorem \ref{thm:alpha_beta_openloop}`, part 2 (`main.tex:683-687`, in `ℝ≥0∞`):
under `AssmDPSolvable`, `AssmStability`, and `AssmOpenloop` (without `AssmN2Alt`!),
`‖V^{\hat π^\star} - V^\star‖_w ≤ (2 / (α₁ (1 - γ κ)^2)) D_{(α₁, α₂)}^{max} (α₁ V^\star)`. -/
theorem thm_alpha_beta_openloop_orig {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (α₁ * (1 - M.γ * κ) ^ 2)) *
        bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal) := by
  have h1γ_pos : 0 < 1 - M.γ * κ := sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one
  have hc_pos : 0 < 2 / (α₁ * (1 - M.γ * κ) ^ 2) :=
    div_pos two_pos (mul_pos hα₁ (sq_pos_of_pos h1γ_pos))
  by_cases hfin : bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal) = ⊤
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']; exact le_top
  have : IsPosWeight w := isPosWeight_of_one_le hw
  have hDP_α := assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP
  have hStab_α := assmStability_affineMDP hw α₁ α₂ hα₁ hDP hStab
  have h1_α : ∀ a : A, IsPolicyStable (affineMDP M α₁ α₂ hα₁) κ w (openLoopPolicy a) :=
    fun a ↦ (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ (openLoopPolicy a)).mpr
      (hopen.openLoop_orig a)
  have hπhat_stM_α := (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ πhatstar).mpr hπhat_stM
  have hhat_eq := affine_hatOptVal_eq hw α₁ α₂ hα₁ hDP
  have hπhat_gr_α : πhatstar ∈ greedySet Mhat hDP_α.hatOptVal := by
    rw [hhat_eq]; exact hπhat_gr
  have horig_eq := affine_origOptVal_eq hw α₁ α₂ hα₁ hDP
  have hsmul_m : Measurable (α₁ • hDP.origOptVal : WeightedSupFun S w) :=
    (mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁
  have hsmul_lb : ∀ s', α₁ * M.cMinDiv ≤ (α₁ • hDP.origOptVal : WeightedSupFun S w) s' :=
    fun s' ↦ mul_le_mul_of_nonneg_left ((mem_valueSet_iff.mp hDP.origOptVal_mem).2 s') hα₁.le
  have horig_m := measurable_smul_add_const hw (mem_valueSet_iff.mp hDP.origOptVal_mem).1
    α₁ (α₂ / (1 - M.γ))
  have hV_α_m : Measurable (hDP_α.origOptVal : WeightedSupFun S w) :=
    (mem_valueSet_iff.mp hDP_α.origOptVal_mem).1
  have hmax_shift : bellmanMaxMismatch (affineMDP M α₁ α₂ hα₁) Mhat w hDP_α.origOptVal =
      bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal) := by
    have hfun : (hDP_α.origOptVal : S → ℝ) =
        fun s' ↦ (α₁ • hDP.origOptVal : WeightedSupFun S w) s' + α₂ / (1 - M.γ) := by
      funext s'; simp [horig_eq, WeightedSupFun.coe_add]
    rw [bellmanMaxMismatchAlpha_def, hfun]
    exact bellmanMaxMismatch_add_const (affineMDP M α₁ α₂ hα₁) Mhat w hDP_α.γ_eq
      hsmul_m hsmul_lb (α₂ / (1 - M.γ))
  have hfin_α : bellmanMaxMismatch (affineMDP M α₁ α₂ hα₁) Mhat w hDP_α.origOptVal ≠ ⊤ := by
    rwa [hmax_shift]
  have hpol_shift : bellmanMismatchPolicy (affineMDP M α₁ α₂ hα₁) Mhat hw hπhat_stM_α hπhat_stH
      hDP_α.origOptVal hV_α_m =
      bellmanMismatchPolicy (affineMDP M α₁ α₂ hα₁) Mhat hw hπhat_stM_α hπhat_stH
        (α₁ • hDP.origOptVal) hsmul_m := by
    rw [bellmanMismatchPolicy_eq_pair, bellmanMismatchPolicy_eq_pair]
    have h1 := bellmanMismatchPair_eq_of_eq' (affineMDP M α₁ α₂ hα₁) Mhat hw hπhat_stM_α
      hπhat_stH hV_α_m horig_m horig_eq
    rw [h1]
    exact bellmanMismatchPair_add_const (affineMDP M α₁ α₂ hα₁) Mhat hw hDP_α.γ_eq
      hπhat_stM_α hπhat_stH hsmul_m (α₂ / (1 - M.γ)) horig_m
  have hpol_max := ofReal_bellmanMismatchPolicy_le_bellmanMaxMismatch (affineMDP M α₁ α₂ hα₁) Mhat
    hw hπhat_stM_α hπhat_stH h1_α hopen.openLoop_hat hsmul_m
  have hpol_le : bellmanMismatchPolicy (affineMDP M α₁ α₂ hα₁) Mhat hw hπhat_stM_α hπhat_stH
      hDP_α.origOptVal hV_α_m ≤
      (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal := by
    rw [hpol_shift]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp
      (by rwa [← bellmanMaxMismatchAlpha_def] at hpol_max)
  have h1 := norm_policySub_optVal_le_add_norm_optVal_sub hw hDP_α hπhat_gr_α hπhat_stM_α hπhat_stH
  have h2 := norm_optVal_sub_hatOptVal_le_maxMismatch_orig_of_openLoop hw hDP_α hStab_α h1_α
    hopen.openLoop_hat hfin_α
  rw [affineMDP_γ, hmax_shift] at h2
  rw [norm_sub_rev hDP_α.origOptVal hDP_α.hatOptVal] at h2
  rw [affineMDP_γ] at h1
  have hscale := affine_scale_norm_eq hw α₁ α₂ hα₁ hDP hπhat_stM hπhat_stM_α
  have h1γ_ne : 1 - M.γ * κ ≠ 0 := h1γ_pos.ne'
  have hc1_nn : 0 ≤ 1 / (1 - M.γ * κ) := (div_pos zero_lt_one h1γ_pos).le
  have hmul_c : 0 ≤ (1 + M.γ * κ) / (1 - M.γ * κ) :=
    div_nonneg (by linarith [mul_nonneg M.γ_nonneg hπhat_stM.κ_pos.le]) h1γ_pos.le
  have hmul2 : (1 + M.γ * κ) / (1 - M.γ * κ) * ‖hDP_α.hatOptVal - hDP_α.origOptVal‖ ≤
      ((1 + M.γ * κ) / (1 - M.γ * κ) ^ 2) *
        (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal := by
    have ha := mul_le_mul_of_nonneg_left h2 hmul_c
    have halg : (1 + M.γ * κ) / (1 - M.γ * κ) * (1 / (1 - M.γ * κ) *
          (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal) =
        ((1 + M.γ * κ) / (1 - M.γ * κ) ^ 2) *
          (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal := by
      field_simp [h1γ_ne]
    rwa [halg] at ha
  have hcomb : α₁ * ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (1 - M.γ * κ) ^ 2) *
        (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal := by
    have halg1 : 1 / (1 - M.γ * κ) *
        (bellmanMismatchPolicy (affineMDP M α₁ α₂ hα₁) Mhat hw hπhat_stM_α hπhat_stH
          hDP_α.origOptVal hV_α_m + (1 + M.γ * κ) * ‖hDP_α.hatOptVal - hDP_α.origOptVal‖) =
        1 / (1 - M.γ * κ) * bellmanMismatchPolicy (affineMDP M α₁ α₂ hα₁) Mhat hw hπhat_stM_α
          hπhat_stH hDP_α.origOptVal hV_α_m +
        (1 + M.γ * κ) / (1 - M.γ * κ) * ‖hDP_α.hatOptVal - hDP_α.origOptVal‖ := by ring
    have ha1 := mul_le_mul_of_nonneg_left hpol_le hc1_nn
    have halg2 : 1 / (1 - M.γ * κ) *
          (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal +
        (1 + M.γ * κ) / (1 - M.γ * κ) ^ 2 *
          (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal =
        (2 / (1 - M.γ * κ) ^ 2) *
          (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal := by
      field_simp [h1γ_ne]; ring
    rw [hscale]
    linarith
  have hreal : ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (α₁ * (1 - M.γ * κ) ^ 2)) *
        (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hα₁).le
    have hlhs : α₁⁻¹ * (α₁ * ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖) =
        ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ := by field_simp [hα₁.ne']
    have hrhs : α₁⁻¹ * ((2 / (1 - M.γ * κ) ^ 2) *
          (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal) =
        (2 / (α₁ * (1 - M.γ * κ) ^ 2)) *
          (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal := by
      field_simp [hα₁.ne', h1γ_ne]
    rwa [hlhs, hrhs] at hmul
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
  exact hreal

/-- `Theorem \ref{thm:alpha_beta_openloop}`, part 2 in `ℝ` when `bellmanMaxMismatchAlpha ≠ ⊤`. -/
theorem thm_alpha_beta_openloop_orig_of_ne_top {M Mhat : MDP S A} {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar)
    (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (hfin : bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal) ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (α₁ * (1 - M.γ * κ) ^ 2)) *
        (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal := by
  have h := thm_alpha_beta_openloop_orig hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH
  have h1γ_pos : 0 < 1 - M.γ * κ := sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one
  have hc_nn : 0 ≤ 2 / (α₁ * (1 - M.γ * κ) ^ 2) :=
    div_nonneg zero_le_two (mul_pos hα₁ (sq_pos_of_pos h1γ_pos)).le
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn] at h
  exact h

end AffineBounds

end Papers.arxiv_2402_08813

end
