module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heshan Fernando, Han Shen, Parikshit Ram,
   Yi Zhou, Horst Samulowitz, Nathalie Baracaldo, Tianyi Chen, "Understanding Forgetting in LLM
   Supervised Fine-Tuning and Preference Learning -- A Convex Optimization Perspective",
   arXiv:2410.15483 (v4), https://arxiv.org/abs/2410.15483. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_15483.BasicClaims

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Convergence Upper Bound for Alternating DPO and SFT (`ALRIGHT`)

Establishes the convex first-order tangent inequality, Orabona's last-iterate weighted-average
comparison inequality, the coordinate-splitting one-step stochastic gradient descent recursion for
`ALRIGHT`, the repaired non-asymptotic `O(log T / sqrt T)` convergence bound and asymptotic
vanishing of the mixture optimality gap, together with genuine softmax counterexamples to the two
discrepancies in the source appendix, all verified under standard Lean axioms.

## Main declarations

- **Convexity & last-iterate comparison**: `lemma_convex`, `lemma_orabona`.
- **Product-space expectation & one-step recursion**: `integral_alrightMeasure_eq_sum_otherTypes`,
  `sum_alrightStepPMF_smul_alrightStepGrad`, `sum_alrightStepPMF_mul_norm_sq_le`,
  `lemma_one_step_sgd_prefix`, `lemma_one_step_sgd`, `lem_one_step_sgd_literal_counterexample`.
- **Convergence upper bounds**: `thm_alt_upper_bound_repaired`,
  `thm_alt_upper_bound_restated_literal_counterexample`, `thm_alt_upper_bound`,
  `thm_alt_upper_bound_tendsto_zero`, `thm_alt_upper_bound_nonvacuous`.

## Source correspondence

- `main.tex` (`arXiv:2410.15483v4`):
  - Section 4.1: Theorem 4.1 (lines 471–476) and Remark (lines 477–479).
  - Appendix A.3 (lines 1018–1137): Lemma A.5, Lemma A.6, Lemma A.7, and the restated
    Theorem A.8.
-/

public section

open Set Finset BigOperators MeasureTheory PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2410_15483

/-! ### 1. First-order convexity and Orabona's last-iterate comparison lemma -/

section OrabonaAndConvex

/-- First-order tangent lower bound for a convex differentiable function on a convex set `Θ`:
`f θ + ⟪g θ, θ' - θ⟫_ℝ ≤ f θ'`. -/
theorem lemma_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Θ : Set E} (hΘ : Convex ℝ Θ) {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Θ f) (hg : ∀ θ ∈ Θ, HasGradientAt f (g θ) θ)
    {θ θ' : E} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    f θ + ⟪g θ, θ' - θ⟫_ℝ ≤ f θ' :=
  (convexOn_iff_tangent_le_of_hasGradientAt hΘ hg).mp hf θ hθ θ' hθ'

/-- Last-iterate weighted-average comparison inequality: for `1 ≤ T`, `η : ℕ → ℝ`
non-increasing on `{1, ..., T}`, and `0 ≤ q t` on `{1, ..., T}`, `η T * q T` is bounded by the
weighted average plus the double-sum difference terms. -/
theorem lemma_orabona {T : ℕ} (hT : 1 ≤ T) {η q : ℕ → ℝ}
    (hη : ∀ i j, 1 ≤ i → i ≤ j → j ≤ T → η j ≤ η i)
    (hq : ∀ t ∈ Finset.Icc 1 T, 0 ≤ q t) :
    η T * q T ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, η t * q t +
        ∑ k ∈ Finset.Icc 1 (T - 1),
          (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
            ∑ t ∈ Finset.Icc (T - k + 1) T, η t * (q t - q (T - k)) := by
  let S : ℕ → ℝ := fun k ↦ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc (T - k + 1) T, η t * q t
  have hS1 : S 1 = η T * q T := by
    have hsub : T - 1 + 1 = T := by omega
    simp [S, hsub]
  have hST : S T = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, η t * q t := by
    have hsub : T - T + 1 = 1 := by omega
    dsimp [S]
    rw [hsub]
  have htele :
      ∑ k ∈ Finset.Icc 1 (T - 1), (S k - S (k + 1)) = S 1 - S T := by
    have hIcc : Finset.Icc 1 (T - 1) = Finset.Ico 1 T := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub' (fun k ↦ S (k + 1)) (T - 1)
    have hTsub : T - 1 + 1 = T := by omega
    rw [hTsub] at h
    convert h using 2 with k _
    ac_rfl
  have hstep :
      ∑ k ∈ Finset.Icc 1 (T - 1), (S k - S (k + 1)) ≤
        ∑ k ∈ Finset.Icc 1 (T - 1),
          (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
            ∑ t ∈ Finset.Icc (T - k + 1) T, η t * (q t - q (T - k)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hk2 : k ≤ T - 1 := hk.2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hIcc_ins :
        Finset.Icc (T - (k + 1) + 1) T = insert (T - k) (Finset.Icc (T - k + 1) T) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : T - k ∉ Finset.Icc (T - k + 1) T := by
      simp only [Finset.mem_Icc, not_and]
      intro h
      omega
    have hcard : (Finset.Icc (T - k + 1) T).card = k := by
      rw [Nat.card_Icc]
      omega
    have hsum_next :
        ∑ t ∈ Finset.Icc (T - (k + 1) + 1) T, η t * q t =
          η (T - k) * q (T - k) + ∑ t ∈ Finset.Icc (T - k + 1) T, η t * q t := by
      rw [hIcc_ins, Finset.sum_insert hnotmem]
    have hdiff_eq :
        S k - S (k + 1) =
          (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
            ∑ t ∈ Finset.Icc (T - k + 1) T, (η t * q t - η (T - k) * q (T - k)) := by
      dsimp [S]
      rw [hsum_next, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      field_simp [hk_pos.ne', hk1_pos.ne']
      ring
    rw [hdiff_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) (by positivity)
    simp only [Finset.mem_Icc] at ht
    have h_eta : η t ≤ η (T - k) := hη (T - k) t (by omega) (by omega) ht.2
    have hq_nonneg : 0 ≤ q (T - k) := hq (T - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    nlinarith
  linarith [hS1, hST, htele, hstep]

end OrabonaAndConvex

/-! ### 2. Product-space expectation splitting and one-step SGD recursion for `ALRIGHT` -/

section OneStepSgd

variable {d N₁ N₂ : ℕ} {X Y : Type*}

/-- Coordinate-splitting expectation formula for `alrightMeasure` at iteration index `i : Fin T`,
separating the step outcome at coordinate `i` from all complementary coordinates `OtherTypes`. -/
theorem integral_alrightMeasure_eq_sum_otherTypes [NeZero N₁] [NeZero N₂]
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) {T : ℕ} (i : Fin T)
    (F : AlrightOutcome N₁ N₂ T → ℝ) :
    ∫ ω, F ω ∂(alrightMeasure lam hlam₀ hlam₁ N₁ N₂ T) =
      ∑ ωo : ProbabilityTheory.OtherTypes
          (fun _ : Fin T ↦ AlrightStepOutcome N₁ N₂) i,
        ProbabilityTheory.otherTypeDist
          (fun _ ↦ (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂).toProbDist) i ωo *
          ∑ s : AlrightStepOutcome N₁ N₂,
            (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ s).toReal *
              F (ProbabilityTheory.extendProfile i s ωo) := by
  rw [alrightMeasure_def, PMF.integral_eq_sum, alrightPMF_def,
    ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ωo _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_eq_mul, ← PMF.toProbDist_apply, ProbabilityTheory.toProbDist_prodPMF,
    ProbabilityTheory.prodTypeDist_extendProfile, PMF.toProbDist_apply]
  ring

/-- Conditional expectation of the `ALRIGHT` step direction equals the exact gradient of
`mixObj` under softmax parameterization. -/
theorem sum_alrightStepPMF_smul_alrightStepGrad [Fintype Y] [Nonempty Y]
    [NeZero N₁] [NeZero N₂] (φ : Y → X → EuclideanSpace ℝ (Fin d))
    (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∑ s : AlrightStepOutcome N₁ N₂,
      (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ s).toReal •
        alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ) D_DPO D_SFT s θ =
      gradient (mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam) θ := by
  have hN₁ : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₁)
  have hN₂ : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₂)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue :
      ∑ p : Fin N₁ × Fin N₂,
        (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ (true, p)).toReal •
          alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
            D_DPO D_SFT (true, p) θ =
        lam • gradient (softmaxDpoObj φ θ_ref β D_DPO) θ := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin N₁,
        (∑ j : Fin N₂,
          (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ (true, i, j)).toReal •
            alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
              D_DPO D_SFT (true, i, j) θ) =
          (lam * (N₁ : ℝ)⁻¹) •
            softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ := fun i ↦ by
      simp only [toReal_alrightStepPMF_apply, alrightStepGrad_def, ↓reduceIte]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
      congr 1
      field_simp [hN₂]
    simp_rw [hinner, ← smul_smul, ← Finset.smul_sum, gradient_softmaxDpoObj, smul_smul,
      one_div]
  have hfalse :
      ∑ p : Fin N₁ × Fin N₂,
        (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ (false, p)).toReal •
          alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
            D_DPO D_SFT (false, p) θ =
        (1 - lam) • gradient (softmaxSftObj φ D_SFT) θ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ j : Fin N₂,
        (∑ i : Fin N₁,
          (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ (false, i, j)).toReal •
            alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
              D_DPO D_SFT (false, i, j) θ) =
          ((1 - lam) * (N₂ : ℝ)⁻¹) •
            softmaxSftGrad φ (D_SFT j).1 (D_SFT j).2 θ := fun j ↦ by
      simp only [toReal_alrightStepPMF_apply, alrightStepGrad_def, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
      congr 1
      field_simp [hN₁]
    simp_rw [hinner, ← smul_smul, ← Finset.smul_sum, gradient_softmaxSftObj, smul_smul,
      one_div]
  rw [htrue, hfalse, ← gradient_mixObj_softmax]

private lemma toReal_uniformFintype_fin (N : ℕ) [NeZero N] (i : Fin N) :
    (PMF.uniformFintype (Fin N) i).toReal = (N : ℝ)⁻¹ := by
  simp [PMF.uniformFintype_apply, ENNReal.toReal_inv]

/-- Conditional second moment of `alrightStepGrad` is bounded by
`lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2` whenever `g₁` and `g₂` have second moments bounded by
`M₁ ^ 2` and `M₂ ^ 2` respectively. -/
theorem sum_alrightStepPMF_mul_norm_sq_le [NeZero N₁] [NeZero N₂]
    {g₁ : X → Y → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g₂ : X → Y → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    {M₁ M₂ : ℝ} (θ : EuclideanSpace ℝ (Fin d))
    (hM₁ : ∫ i, ‖g₁ (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ‖ ^ 2
      ∂(PMF.uniformFintype (Fin N₁)).toMeasure ≤ M₁ ^ 2)
    (hM₂ : ∫ j, ‖g₂ (D_SFT j).1 (D_SFT j).2 θ‖ ^ 2
      ∂(PMF.uniformFintype (Fin N₂)).toMeasure ≤ M₂ ^ 2) :
    ∑ s : AlrightStepOutcome N₁ N₂,
      (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ s).toReal *
        ‖alrightStepGrad g₁ g₂ D_DPO D_SFT s θ‖ ^ 2 ≤
      lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2 := by
  have hN₁ : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₁)
  have hN₂ : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₂)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue :
      ∑ p : Fin N₁ × Fin N₂,
        (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ (true, p)).toReal *
          ‖alrightStepGrad g₁ g₂ D_DPO D_SFT (true, p) θ‖ ^ 2 =
        lam * ∫ i, ‖g₁ (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ‖ ^ 2
          ∂(PMF.uniformFintype (Fin N₁)).toMeasure := by
    rw [Fintype.sum_prod_type, PMF.integral_eq_sum]
    have hinner : ∀ i : Fin N₁,
        (∑ j : Fin N₂,
          (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ (true, i, j)).toReal *
            ‖alrightStepGrad g₁ g₂ D_DPO D_SFT (true, i, j) θ‖ ^ 2) =
          lam * ((PMF.uniformFintype (Fin N₁) i).toReal •
            ‖g₁ (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 θ‖ ^ 2) := fun i ↦ by
      simp only [toReal_alrightStepPMF_apply, alrightStepGrad_def, ↓reduceIte,
        toReal_uniformFintype_fin, smul_eq_mul]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN₂]
    simp_rw [hinner, ← Finset.mul_sum]
  have hfalse :
      ∑ p : Fin N₁ × Fin N₂,
        (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ (false, p)).toReal *
          ‖alrightStepGrad g₁ g₂ D_DPO D_SFT (false, p) θ‖ ^ 2 =
        (1 - lam) * ∫ j, ‖g₂ (D_SFT j).1 (D_SFT j).2 θ‖ ^ 2
          ∂(PMF.uniformFintype (Fin N₂)).toMeasure := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, PMF.integral_eq_sum]
    have hinner : ∀ j : Fin N₂,
        (∑ i : Fin N₁,
          (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ (false, i, j)).toReal *
            ‖alrightStepGrad g₁ g₂ D_DPO D_SFT (false, i, j) θ‖ ^ 2) =
          (1 - lam) * ((PMF.uniformFintype (Fin N₂) j).toReal •
            ‖g₂ (D_SFT j).1 (D_SFT j).2 θ‖ ^ 2) := fun j ↦ by
      simp only [toReal_alrightStepPMF_apply, alrightStepGrad_def, Bool.false_eq_true, ↓reduceIte,
        toReal_uniformFintype_fin, smul_eq_mul]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN₁]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [htrue, hfalse]
  exact add_le_add (mul_le_mul_of_nonneg_left hM₁ hlam₀)
    (mul_le_mul_of_nonneg_left hM₂ (by linarith))

private lemma norm_projSubgradStep_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Θ : Set E} (α : ℝ) (g u v : E) (hv : v ∈ Θ) :
    ‖Optimization.projSubgradStep Θ α g u - v‖ ^ 2 ≤
      ‖u - v‖ ^ 2 - 2 * α * ⟪g, u - v⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
  have h1 : ‖Optimization.projSubgradStep Θ α g u - v‖ ≤ ‖u - α • g - v‖ :=
    Optimization.norm_projSubgradStep_sub_le α g u hv
  have h2 : ‖Optimization.projSubgradStep Θ α g u - v‖ ^ 2 ≤ ‖(u - v) - α • g‖ ^ 2 := by
    rw [sub_right_comm] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : ‖(u - v) - α • g‖ ^ 2 = ‖u - v‖ ^ 2 - 2 * α * ⟪g, u - v⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (u - v) g, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  linarith

/-- Repaired prefix-measurable one-step stochastic gradient descent recursion for `ALRIGHT`, using
the exact second-moment variance bound `lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2` and allowing any
reference point `θ'` depending only on step outcomes strictly before index `t - 1`. -/
theorem lemma_one_step_sgd_prefix [Fintype Y] [Nonempty Y] [NeZero N₁] [NeZero N₂]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (φ : Y → X → EuclideanSpace ℝ (Fin d)) (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (α : ℕ → ℝ) {T t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) (hαt : 0 < α t)
    {θ_init : EuclideanSpace ℝ (Fin d)} (hinit : θ_init ∈ Θ)
    {M₁ M₂ : ℝ}
    (hM₁ : ∀ u ∈ Θ,
      ∫ i, ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 u‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₁)).toMeasure ≤ M₁ ^ 2)
    (hM₂ : ∀ u ∈ Θ,
      ∫ j, ‖softmaxSftGrad φ (D_SFT j).1 (D_SFT j).2 u‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₂)).toMeasure ≤ M₂ ^ 2)
    (θ' : AlrightOutcome N₁ N₂ T → EuclideanSpace ℝ (Fin d))
    (hθ'_mem : ∀ ω, θ' ω ∈ Θ)
    (hθ'_pref : ∀ ω₁ ω₂, (∀ j : Fin T, j.1 < t - 1 → ω₁ j = ω₂ j) → θ' ω₁ = θ' ω₂) :
    let θ := alrightIterate Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
      D_DPO D_SFT α T θ_init
    let f := mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
    let μ := alrightMeasure lam hlam₀ hlam₁ N₁ N₂ T
    ∫ ω, (f (θ ω t) - f (θ' ω)) ∂μ ≤
      (1 / (2 * α t)) * ∫ ω, ‖θ ω t - θ' ω‖ ^ 2 ∂μ -
        (1 / (2 * α t)) * ∫ ω, ‖θ ω (t + 1) - θ' ω‖ ^ 2 ∂μ +
        (α t / 2) * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2) := by
  intro θ f μ
  let i : Fin T := ⟨t - 1, by omega⟩
  let s₀ : AlrightStepOutcome N₁ N₂ := (true, 0, 0)
  let p : AlrightStepOutcome N₁ N₂ → ℝ := fun s ↦
    (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂ s).toReal
  let w := ProbabilityTheory.otherTypeDist
    (fun _ : Fin T ↦ (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂).toProbDist) i
  have hp_nonneg : ∀ s, 0 ≤ p s := fun _ ↦ ENNReal.toReal_nonneg
  have hp_sum : ∑ s : AlrightStepOutcome N₁ N₂, p s = 1 :=
    (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂).isProbDist_toProbDist.sum_eq_one
  have hw_nonneg : ∀ ωo, 0 ≤ w ωo := ProbabilityTheory.otherTypeDist_nonneg
    (fun _ s ↦ (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂).toProbDist_nonneg s) i
  have hw_sum : ∑ ωo, w ωo = 1 := ProbabilityTheory.sum_otherTypeDist
    (fun _ ↦ (alrightStepPMF lam hlam₀ hlam₁ N₁ N₂).isProbDist_toProbDist) i
  have hprefix_ext : ∀ (ωo : ProbabilityTheory.OtherTypes
      (fun _ : Fin T ↦ AlrightStepOutcome N₁ N₂) i) (s : AlrightStepOutcome N₁ N₂),
      ∀ j : Fin T, j.1 < t - 1 →
        ProbabilityTheory.extendProfile i s ωo j =
          ProbabilityTheory.extendProfile i s₀ ωo j := by
    intro ωo s j hj
    have hne : j ≠ i := fun h ↦ by
      have hi : i.1 = t - 1 := rfl
      have : j.1 = i.1 := congrArg Fin.val h
      omega
    rw [ProbabilityTheory.extendProfile_ne hne, ProbabilityTheory.extendProfile_ne hne]
  have hf_conv : ConvexOn ℝ Θ f :=
    convexOn_mixObj_softmax hconv φ θ_ref β D_DPO D_SFT hlam₀ hlam₁
  have hf_grad : ∀ u ∈ Θ, HasGradientAt f (gradient f u) u := fun u _ ↦ by
    have hg := hasGradientAt_mixObj_softmax φ θ_ref β D_DPO D_SFT lam u
    rwa [← gradient_mixObj_softmax φ θ_ref β D_DPO D_SFT lam u] at hg
  have hcond : ∀ ωo : ProbabilityTheory.OtherTypes
      (fun _ : Fin T ↦ AlrightStepOutcome N₁ N₂) i,
      let ω₀ := ProbabilityTheory.extendProfile i s₀ ωo
      let u := θ ω₀ t
      let v := θ' ω₀
      (∑ s : AlrightStepOutcome N₁ N₂, p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) (t + 1) -
          θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2) ≤
        (∑ s : AlrightStepOutcome N₁ N₂, p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) t -
            θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2) -
          2 * α t * (∑ s : AlrightStepOutcome N₁ N₂,
            p s * (f (θ (ProbabilityTheory.extendProfile i s ωo) t) -
              f (θ' (ProbabilityTheory.extendProfile i s ωo)))) +
          (α t) ^ 2 * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2) := by
    intro ωo ω₀ u v
    have hu_mem : u ∈ Θ := alrightIterate_mem hclosed hconv _ _ _ _ α T hinit ω₀ t
    have hv_mem : v ∈ Θ := hθ'_mem ω₀
    have hθ_eq : ∀ s, θ (ProbabilityTheory.extendProfile i s ωo) t = u := fun s ↦
      alrightIterate_congr_prefix Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
        D_DPO D_SFT α T θ_init (hprefix_ext ωo s)
    have hθ'_eq : ∀ s, θ' (ProbabilityTheory.extendProfile i s ωo) = v := fun s ↦
      hθ'_pref _ _ (hprefix_ext ωo s)
    have hstep_eq : ∀ s,
        θ (ProbabilityTheory.extendProfile i s ωo) (t + 1) =
          Optimization.projSubgradStep Θ (α t)
            (alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ) D_DPO D_SFT s u)
            u := fun s ↦ by
      dsimp [θ]
      rw [alrightIterate_step _ _ _ _ _ _ ht₁ ht₂]
      change Optimization.projSubgradStep Θ (α t)
        (alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ) D_DPO D_SFT
          (ProbabilityTheory.extendProfile i s ωo ⟨t - 1, _⟩)
          (θ (ProbabilityTheory.extendProfile i s ωo) t))
        (θ (ProbabilityTheory.extendProfile i s ωo) t) = _
      rw [hθ_eq s]
      congr 2
      exact ProbabilityTheory.extendProfile_self i s ωo
    have hpt : ∀ s : AlrightStepOutcome N₁ N₂,
        p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) (t + 1) -
            θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2 ≤
          p s * ‖u - v‖ ^ 2 -
            2 * α t * (p s * ⟪alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
              D_DPO D_SFT s u, u - v⟫_ℝ) +
            (α t) ^ 2 * (p s * ‖alrightStepGrad (softmaxDpoGrad φ θ_ref β)
              (softmaxSftGrad φ) D_DPO D_SFT s u‖ ^ 2) := fun s ↦ by
      rw [hstep_eq s, hθ'_eq s]
      have hsub := norm_projSubgradStep_sub_sq_le (α t)
        (alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ) D_DPO D_SFT s u)
        u v hv_mem
      have hmul := mul_le_mul_of_nonneg_left hsub (hp_nonneg s)
      linarith
    have hsum_ineq := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hpt s
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_ineq
    have hterm1 : (∑ s : AlrightStepOutcome N₁ N₂,
        p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) t -
          θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2) =
        ∑ s : AlrightStepOutcome N₁ N₂, p s * ‖u - v‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hθ_eq s, hθ'_eq s]
    have hterm_grad : (∑ s : AlrightStepOutcome N₁ N₂,
        p s * ⟪alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
          D_DPO D_SFT s u, u - v⟫_ℝ) = ⟪gradient f u, u - v⟫_ℝ := by
      calc (∑ s : AlrightStepOutcome N₁ N₂,
            p s * ⟪alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
              D_DPO D_SFT s u, u - v⟫_ℝ)
          = ∑ s : AlrightStepOutcome N₁ N₂,
              ⟪p s • alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
                D_DPO D_SFT s u, u - v⟫_ℝ := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [real_inner_smul_left]
        _ = ⟪∑ s : AlrightStepOutcome N₁ N₂,
              p s • alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
                D_DPO D_SFT s u, u - v⟫_ℝ := (sum_inner _ _ _).symm
        _ = ⟪gradient f u, u - v⟫_ℝ := by
            rw [sum_alrightStepPMF_smul_alrightStepGrad]
    have hconv_uv : f u - f v ≤ ⟪gradient f u, u - v⟫_ℝ := by
      have htan := lemma_convex hconv hf_conv hf_grad hu_mem hv_mem
      have hneg : -⟪gradient f u, v - u⟫_ℝ = ⟪gradient f u, u - v⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hterm_f : (∑ s : AlrightStepOutcome N₁ N₂,
        p s * (f (θ (ProbabilityTheory.extendProfile i s ωo) t) -
          f (θ' (ProbabilityTheory.extendProfile i s ωo)))) = f u - f v := by
      calc (∑ s : AlrightStepOutcome N₁ N₂,
            p s * (f (θ (ProbabilityTheory.extendProfile i s ωo) t) -
              f (θ' (ProbabilityTheory.extendProfile i s ωo))))
          = ∑ s : AlrightStepOutcome N₁ N₂, p s * (f u - f v) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [hθ_eq s, hθ'_eq s]
        _ = (∑ s : AlrightStepOutcome N₁ N₂, p s) * (f u - f v) :=
            (Finset.sum_mul _ _ _).symm
        _ = f u - f v := by rw [hp_sum, one_mul]
    have hsec : ∑ s : AlrightStepOutcome N₁ N₂,
        p s * ‖alrightStepGrad (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
          D_DPO D_SFT s u‖ ^ 2 ≤ lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2 :=
      sum_alrightStepPMF_mul_norm_sq_le D_DPO D_SFT hlam₀ hlam₁ u (hM₁ u hu_mem) (hM₂ u hu_mem)
    have h2α_nonneg : 0 ≤ 2 * α t := by linarith
    have hαsq_nonneg : 0 ≤ (α t) ^ 2 := sq_nonneg (α t)
    nlinarith [mul_le_mul_of_nonneg_left hconv_uv h2α_nonneg,
      mul_le_mul_of_nonneg_left hsec hαsq_nonneg]
  have hweighted :
      (∑ ωo, w ωo * ∑ s : AlrightStepOutcome N₁ N₂,
          p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) (t + 1) -
            θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2) ≤
        (∑ ωo, w ωo * ∑ s : AlrightStepOutcome N₁ N₂,
          p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) t -
            θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2) -
          2 * α t * (∑ ωo, w ωo * ∑ s : AlrightStepOutcome N₁ N₂,
            p s * (f (θ (ProbabilityTheory.extendProfile i s ωo) t) -
              f (θ' (ProbabilityTheory.extendProfile i s ωo)))) +
          (α t) ^ 2 * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2) := by
    have hsum_w := Finset.sum_le_sum fun ωo (_ : ωo ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hcond ωo) (hw_nonneg ωo)
    have hconst_w : (∑ ωo, w ωo * ((α t) ^ 2 * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2))) =
        (α t) ^ 2 * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2) := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    have hdist : ∀ ωo, w ωo *
        ((∑ s, p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) t -
            θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2) -
          2 * α t * (∑ s, p s * (f (θ (ProbabilityTheory.extendProfile i s ωo) t) -
            f (θ' (ProbabilityTheory.extendProfile i s ωo)))) +
          (α t) ^ 2 * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2)) =
        w ωo * (∑ s, p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) t -
            θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2) -
          2 * α t * (w ωo * ∑ s, p s * (f (θ (ProbabilityTheory.extendProfile i s ωo) t) -
            f (θ' (ProbabilityTheory.extendProfile i s ωo)))) +
          w ωo * ((α t) ^ 2 * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2)) := fun ωo ↦ by ring
    simp_rw [hdist, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_w
    linarith [hsum_w, hconst_w]
  rw [integral_alrightMeasure_eq_sum_otherTypes hlam₀ hlam₁ i (fun ω ↦ f (θ ω t) - f (θ' ω)),
    integral_alrightMeasure_eq_sum_otherTypes hlam₀ hlam₁ i (fun ω ↦ ‖θ ω t - θ' ω‖ ^ 2),
    integral_alrightMeasure_eq_sum_otherTypes hlam₀ hlam₁ i (fun ω ↦ ‖θ ω (t + 1) - θ' ω‖ ^ 2)]
  have h2α_pos : 0 < 2 * α t := by linarith
  have hrearr :
      2 * α t * (∑ ωo, w ωo * ∑ s, p s * (f (θ (ProbabilityTheory.extendProfile i s ωo) t) -
        f (θ' (ProbabilityTheory.extendProfile i s ωo)))) ≤
      (∑ ωo, w ωo * ∑ s, p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) t -
          θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2) -
        (∑ ωo, w ωo * ∑ s, p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) (t + 1) -
          θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2) +
        (α t) ^ 2 * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2) := by
    linarith [hweighted]
  have hdiv := div_le_div_of_nonneg_right hrearr h2α_pos.le
  rw [mul_div_cancel_left₀ _ h2α_pos.ne'] at hdiv
  calc (∑ ωo, w ωo * ∑ s, p s * (f (θ (ProbabilityTheory.extendProfile i s ωo) t) -
          f (θ' (ProbabilityTheory.extendProfile i s ωo))))
      ≤ ((∑ ωo, w ωo * ∑ s, p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) t -
            θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2) -
          (∑ ωo, w ωo * ∑ s, p s * ‖θ (ProbabilityTheory.extendProfile i s ωo) (t + 1) -
            θ' (ProbabilityTheory.extendProfile i s ωo)‖ ^ 2) +
          (α t) ^ 2 * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2)) / (2 * α t) := hdiv
    _ = _ := by
        field_simp [hαt.ne']
        ring

/-- Repaired one-step stochastic gradient descent recursion for `ALRIGHT` at any deterministic
reference parameter `θ' ∈ Θ`. -/
theorem lemma_one_step_sgd [Fintype Y] [Nonempty Y] [NeZero N₁] [NeZero N₂]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (φ : Y → X → EuclideanSpace ℝ (Fin d)) (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (α : ℕ → ℝ) {T t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) (hαt : 0 < α t)
    {θ_init : EuclideanSpace ℝ (Fin d)} (hinit : θ_init ∈ Θ)
    {M₁ M₂ : ℝ}
    (hM₁ : ∀ u ∈ Θ,
      ∫ i, ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 u‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₁)).toMeasure ≤ M₁ ^ 2)
    (hM₂ : ∀ u ∈ Θ,
      ∫ j, ‖softmaxSftGrad φ (D_SFT j).1 (D_SFT j).2 u‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₂)).toMeasure ≤ M₂ ^ 2)
    {θ' : EuclideanSpace ℝ (Fin d)} (hθ' : θ' ∈ Θ) :
    let θ := alrightIterate Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
      D_DPO D_SFT α T θ_init
    let f := mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
    let μ := alrightMeasure lam hlam₀ hlam₁ N₁ N₂ T
    ∫ ω, (f (θ ω t) - f θ') ∂μ ≤
      (1 / (2 * α t)) * ∫ ω, ‖θ ω t - θ'‖ ^ 2 ∂μ -
        (1 / (2 * α t)) * ∫ ω, ‖θ ω (t + 1) - θ'‖ ^ 2 ∂μ +
        (α t / 2) * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2) :=
  lemma_one_step_sgd_prefix hclosed hconv φ θ_ref β D_DPO D_SFT hlam₀ hlam₁ α ht₁ ht₂ hαt
    hinit hM₁ hM₂ (fun _ ↦ θ') (fun _ ↦ hθ') (fun _ _ _ ↦ rfl)

end OneStepSgd

/-! ### 3. Shared 1D softmax witness and literal counterexamples -/

section SoftmaxCounterexamples

private noncomputable def cexPhi : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1)
  | 0, _ => WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  | 1, _ => WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

private lemma norm_cexPhi_le_one (x : Fin 1) (y : Fin 2) : ‖cexPhi y x‖ ≤ 1 := by
  fin_cases y
  · change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))‖ ≤ 1
    rw [EuclideanSpace.norm_eq]
    simp
  · change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ≤ 1
    rw [EuclideanSpace.norm_eq]
    simp

private lemma boundedFeatureWith_cexPhi : BoundedFeatureWith cexPhi 1 :=
  boundedFeatureWith_iff.mpr ⟨zero_lt_one, norm_cexPhi_le_one⟩

private lemma boundedFeature_cexPhi : BoundedFeature cexPhi :=
  boundedFeature_iff.mpr ⟨1, zero_lt_one, norm_cexPhi_le_one⟩

private noncomputable def cexDpoData : Fin 1 → Fin 1 × Fin 2 × Fin 2 :=
  fun _ ↦ (0, 1, 0)

private noncomputable def cexSftData0 : Fin 1 → Fin 1 × Fin 2 :=
  fun _ ↦ (0, 0)

private noncomputable def cexSftData1 : Fin 1 → Fin 1 × Fin 2 :=
  fun _ ↦ (0, 1)

private lemma cexPhi_one_sub_zero :
    cexPhi 1 0 - cexPhi 0 0 = WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) := by
  ext i
  fin_cases i
  simp [cexPhi]
  norm_num

private lemma inner_fin1 (a b : EuclideanSpace ℝ (Fin 1)) : ⟪a, b⟫_ℝ = a 0 * b 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  ring

private lemma norm_cexPhi_one_sub_zero : ‖cexPhi 1 0 - cexPhi 0 0‖ = 2 := by
  rw [cexPhi_one_sub_zero, EuclideanSpace.norm_eq]
  simp

/-- Genuine softmax counterexample to the literal one-step inequality using
`(lam * M₁ + (1 - lam) * M₂) ^ 2`: under valid second-moment bounds `M₁ = 20, M₂ = 2`, the
literal inequality fails strictly at `t = 1` with `T = 2`. -/
theorem lem_one_step_sgd_literal_counterexample :
    ∃ (Θ : Set (EuclideanSpace ℝ (Fin 1)))
      (φ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (θ_ref : EuclideanSpace ℝ (Fin 1)) (β : ℝ)
      (D_DPO : Fin 1 → Fin 1 × Fin 2 × Fin 2) (D_SFT : Fin 1 → Fin 1 × Fin 2)
      (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
      (α : ℕ → ℝ) (T t : ℕ) (θ_init θ' : EuclideanSpace ℝ (Fin 1)) (M₁ M₂ : ℝ),
      IsClosed Θ ∧ Convex ℝ Θ ∧ θ_init ∈ Θ ∧ θ' ∈ Θ ∧
      BoundedFeature φ ∧ 0 < β ∧ 1 ≤ t ∧ t ≤ T - 1 ∧ 0 < α t ∧ 0 < M₁ ∧ 0 < M₂ ∧
      (∀ u ∈ Θ,
        ∫ i, ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 u‖ ^ 2
          ∂(PMF.uniformFintype (Fin 1)).toMeasure ≤ M₁ ^ 2) ∧
      (∀ u ∈ Θ,
        ∫ j, ‖softmaxSftGrad φ (D_SFT j).1 (D_SFT j).2 u‖ ^ 2
          ∂(PMF.uniformFintype (Fin 1)).toMeasure ≤ M₂ ^ 2) ∧
      (let θ := alrightIterate Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
        D_DPO D_SFT α T θ_init
       let f := mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
       let μ := alrightMeasure lam hlam₀ hlam₁ 1 1 T
       let M_lam := lam * M₁ + (1 - lam) * M₂
       (1 / (2 * α t)) * ∫ ω, ‖θ ω t - θ'‖ ^ 2 ∂μ -
         (1 / (2 * α t)) * ∫ ω, ‖θ ω (t + 1) - θ'‖ ^ 2 ∂μ +
         (α t / 2) * M_lam ^ 2 <
         ∫ ω, (f (θ ω t) - f θ') ∂μ) := by
  let θ_ref : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (10 : ℝ))
  let lam : ℝ := 1 / 2
  have hlam₀ : 0 ≤ lam := by norm_num
  have hlam₁ : lam ≤ 1 := by norm_num
  refine ⟨Set.univ, cexPhi, θ_ref, 10, cexDpoData, cexSftData1, lam, hlam₀, hlam₁,
    fun _ ↦ 1, 2, 1, 0, 0, 20, 2, isClosed_univ, convex_univ, trivial, trivial,
    boundedFeature_cexPhi, by norm_num, le_rfl, le_rfl, one_pos, by norm_num, by norm_num, ?_, ?_,
    ?_⟩
  · intro u _
    have h := integral_norm_softmaxDpoGrad_sq_le boundedFeatureWith_cexPhi θ_ref 10 cexDpoData u
    calc ∫ i, ‖softmaxDpoGrad cexPhi θ_ref 10 (cexDpoData i).1 (cexDpoData i).2.1
            (cexDpoData i).2.2 u‖ ^ 2 ∂(PMF.uniformFintype (Fin 1)).toMeasure
        ≤ (2 * |10| * 1) ^ 2 := h
      _ = 20 ^ 2 := by norm_num
  · intro u _
    have h := integral_norm_softmaxSftGrad_sq_le boundedFeatureWith_cexPhi cexSftData1 u
    simpa using h
  · dsimp only
    let θ := alrightIterate Set.univ (softmaxDpoGrad cexPhi θ_ref 10) (softmaxSftGrad cexPhi)
      cexDpoData cexSftData1 (fun _ ↦ 1) 2 0
    let f := mixObj (softmaxDpoObj cexPhi θ_ref 10 cexDpoData)
      (softmaxSftObj cexPhi cexSftData1) lam
    let μ := alrightMeasure lam hlam₀ hlam₁ 1 1 2
    have h_lhs : ∫ ω, (f (θ ω 1) - f 0) ∂μ = 0 := by
      simp [θ, alrightIterate_one]
    have h_t1 : ∫ ω, ‖θ ω 1 - 0‖ ^ 2 ∂μ = 0 := by
      simp [θ, alrightIterate_one]
    have h_dpo_norm :
        396 ≤ ‖softmaxDpoGrad cexPhi θ_ref 10 0 1 0 0‖ ^ 2 := by
      rw [softmaxDpoGrad_eq, norm_neg, norm_smul, norm_cexPhi_one_sub_zero]
      have hinner :
          ⟪(0 : EuclideanSpace ℝ (Fin 1)) - θ_ref, cexPhi 1 0 - cexPhi 0 0⟫_ℝ = -20 := by
        rw [inner_fin1, cexPhi_one_sub_zero]
        simp [θ_ref]
        norm_num
      rw [hinner]
      have hexp200 : (201 : ℝ) ≤ Real.exp 200 := by
        linarith [Real.add_one_le_exp (200 : ℝ)]
      have hsig_le : Real.sigmoid (-200) ≤ 1 / 202 := by
        rw [Real.sigmoid_def, neg_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h1sub : 201 / 202 ≤ 1 - Real.sigmoid (-200) := by linarith
      have hcoeff : 10 * (201 / 202) ≤ ‖10 * (1 - Real.sigmoid (10 * -20))‖ := by
        rw [Real.norm_of_nonneg (by linarith [Real.sigmoid_le_one (10 * -20)])]
        nlinarith
      have hprod : 10 * (201 / 202) * 2 ≤ ‖10 * (1 - Real.sigmoid (10 * -20))‖ * 2 := by
        linarith
      have hsq : (10 * (201 / 202) * 2) ^ 2 ≤
          (‖10 * (1 - Real.sigmoid (10 * -20))‖ * 2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hprod 2
      have hnum : (396 : ℝ) ≤ (10 * (201 / 202) * 2) ^ 2 := by norm_num
      exact hnum.trans hsq
    have h_t2 : 198 ≤ ∫ ω, ‖θ ω 2 - 0‖ ^ 2 ∂μ := by
      let i0 : Fin 2 := 0
      rw [integral_alrightMeasure_eq_sum_otherTypes hlam₀ hlam₁ i0 (fun ω ↦ ‖θ ω 2 - 0‖ ^ 2)]
      let w := ProbabilityTheory.otherTypeDist
        (fun _ : Fin 2 ↦ (alrightStepPMF lam hlam₀ hlam₁ 1 1).toProbDist) i0
      have hw_nonneg : ∀ ωo, 0 ≤ w ωo := ProbabilityTheory.otherTypeDist_nonneg
        (fun _ s ↦ (alrightStepPMF lam hlam₀ hlam₁ 1 1).toProbDist_nonneg s) i0
      have hw_sum : ∑ ωo, w ωo = 1 := ProbabilityTheory.sum_otherTypeDist
        (fun _ ↦ (alrightStepPMF lam hlam₀ hlam₁ 1 1).isProbDist_toProbDist) i0
      have hinner_ge : ∀ ωo,
          198 ≤ ∑ s : AlrightStepOutcome 1 1,
            (alrightStepPMF lam hlam₀ hlam₁ 1 1 s).toReal *
              ‖θ (ProbabilityTheory.extendProfile i0 s ωo) 2 - 0‖ ^ 2 := by
        intro ωo
        let s_t : AlrightStepOutcome 1 1 := (true, 0, 0)
        have hterm_nonneg : ∀ s : AlrightStepOutcome 1 1,
            0 ≤ (alrightStepPMF lam hlam₀ hlam₁ 1 1 s).toReal *
              ‖θ (ProbabilityTheory.extendProfile i0 s ωo) 2 - 0‖ ^ 2 := fun _ ↦
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
        have hsingle := Finset.single_le_sum (fun s _ ↦ hterm_nonneg s) (Finset.mem_univ s_t)
        have hstep_val :
            θ (ProbabilityTheory.extendProfile i0 s_t ωo) 2 =
              -(softmaxDpoGrad cexPhi θ_ref 10 0 1 0 0) := by
          dsimp [θ]
          rw [alrightIterate_step _ _ _ _ _ _ le_rfl (by norm_num), alrightIterate_one,
            Optimization.projSubgradStep_univ, zero_sub, one_smul]
          have hidx : (⟨1 - 1, by omega⟩ : Fin 2) = i0 := rfl
          rw [hidx, ProbabilityTheory.extendProfile_self, alrightStepGrad_def]
          simp [s_t, cexDpoData]
        have hp_st : (alrightStepPMF lam hlam₀ hlam₁ 1 1 s_t).toReal = 1 / 2 := by
          rw [toReal_alrightStepPMF_apply]
          simp [s_t, lam]
        rw [hstep_val, hp_st, sub_zero, norm_neg] at hsingle
        linarith
      calc 198 = (∑ ωo, w ωo) * 198 := by rw [hw_sum, one_mul]
        _ = ∑ ωo, w ωo * 198 := Finset.sum_mul _ _ _
        _ ≤ ∑ ωo, w ωo * ∑ s : AlrightStepOutcome 1 1,
              (alrightStepPMF lam hlam₀ hlam₁ 1 1 s).toReal *
                ‖θ (ProbabilityTheory.extendProfile i0 s ωo) 2 - 0‖ ^ 2 :=
            Finset.sum_le_sum fun ωo _ ↦ mul_le_mul_of_nonneg_left (hinner_ge ωo) (hw_nonneg ωo)
    rw [h_lhs, h_t1]
    have hM : (lam * 20 + (1 - lam) * 2) ^ 2 = 121 := by norm_num [lam]
    rw [hM]
    linarith

private lemma isMinOn_cex_thetaStar :
    let θ_ref : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-10 : ℝ))
    let θ_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-5 : ℝ))
    IsMinOn (mixObj (softmaxDpoObj cexPhi θ_ref 1 cexDpoData)
      (softmaxSftObj cexPhi cexSftData0) (1 / 2)) Set.univ θ_star := by
  intro θ_ref θ_star
  let f := mixObj (softmaxDpoObj cexPhi θ_ref 1 cexDpoData)
    (softmaxSftObj cexPhi cexSftData0) (1 / 2)
  have hf_conv : ConvexOn ℝ Set.univ f :=
    convexOn_mixObj_softmax convex_univ cexPhi θ_ref 1 cexDpoData cexSftData0
      (by norm_num) (by norm_num)
  have hf_grad : ∀ u : EuclideanSpace ℝ (Fin 1), HasGradientAt f (gradient f u) u := fun u ↦ by
    have hg := hasGradientAt_mixObj_softmax cexPhi θ_ref 1 cexDpoData cexSftData0 (1 / 2) u
    rwa [← gradient_mixObj_softmax cexPhi θ_ref 1 cexDpoData cexSftData0 (1 / 2) u] at hg
  rw [isMinOn_iff_gradient_eq_zero_of_convexOn hf_conv hf_grad θ_star]
  rw [gradient_mixObj_softmax, gradient_softmaxDpoObj, gradient_softmaxSftObj]
  ext k
  fin_cases k
  have h1 : (softmaxDpoGrad cexPhi θ_ref 1 0 1 0 θ_star) 0 = -(2 / (1 + Real.exp 10)) := by
    rw [softmaxDpoGrad_eq]
    have hinner : ⟪θ_star - θ_ref, cexPhi 1 0 - cexPhi 0 0⟫_ℝ = 10 := by
      rw [inner_fin1, cexPhi_one_sub_zero]
      simp [θ_star, θ_ref]
      norm_num
    rw [hinner, one_mul, one_mul, ← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, inv_eq_one_div,
      cexPhi_one_sub_zero]
    simp
    ring
  have h2 : (softmaxSftGrad cexPhi 0 0 θ_star) 0 = 2 / (1 + Real.exp 10) := by
    rw [softmaxSftGrad_eq, meanFeature_def]
    have h0 : ⟪θ_star, cexPhi 0 0⟫_ℝ = 5 := by
      rw [inner_fin1]
      simp [θ_star, cexPhi]
    have h1' : ⟪θ_star, cexPhi 1 0⟫_ℝ = -5 := by
      rw [inner_fin1]
      simp [θ_star, cexPhi]
    have hsum_exp : (∑ y' : Fin 2, Real.exp ⟪θ_star, cexPhi y' 0⟫_ℝ) =
        Real.exp 5 + Real.exp (-5) := by
      rw [Fin.sum_univ_two, h0, h1']
    have hsum_feat :
        (∑ y' : Fin 2, Real.exp ⟪θ_star, cexPhi y' 0⟫_ℝ • cexPhi y' 0) 0 =
          -(Real.exp 5) + Real.exp (-5) := by
      rw [Fin.sum_univ_two, h0, h1']
      simp [cexPhi]
    have hexp_pos : 0 < Real.exp 5 + Real.exp (-5) := by positivity
    have hexp10 : Real.exp 10 * Real.exp (-5) = Real.exp 5 := by
      rw [← Real.exp_add]
      norm_num
    have hexp5 : Real.exp 5 * Real.exp (-5) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsum_exp, hsum_feat]
    have hphi0 : (cexPhi 0 0) 0 = -1 := by simp [cexPhi]
    rw [hphi0]
    field_simp [hexp_pos.ne', (by positivity : 0 < 1 + Real.exp 10)]
    nlinarith [hexp10, hexp5]
  simp [cexDpoData, cexSftData0, h1, h2]
  ring

/-- Genuine softmax counterexample to the literal restated bound with `α₀ / (2 * Real.sqrt T)` in
the first-term numerator: even when `M₁ = M₂ = 2`, the literal inequality fails strictly at
`T = 2`. -/
theorem thm_alt_upper_bound_restated_literal_counterexample :
    ∃ (Θ : Set (EuclideanSpace ℝ (Fin 1)))
      (φ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (θ_ref : EuclideanSpace ℝ (Fin 1)) (β : ℝ)
      (D_DPO : Fin 1 → Fin 1 × Fin 2 × Fin 2) (D_SFT : Fin 1 → Fin 1 × Fin 2)
      (lam α₀ : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (T : ℕ)
      (θ_init θ_star : EuclideanSpace ℝ (Fin 1)) (M₁ M₂ : ℝ),
      IsClosed Θ ∧ Convex ℝ Θ ∧ θ_init ∈ Θ ∧ θ_star ∈ Θ ∧
      IsMinOn (mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam) Θ θ_star ∧
      BoundedFeature φ ∧ 0 < β ∧ 0 < α₀ ∧ 2 ≤ T ∧ 0 < M₁ ∧ 0 < M₂ ∧
      (∀ u ∈ Θ,
        ∫ i, ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 u‖ ^ 2
          ∂(PMF.uniformFintype (Fin 1)).toMeasure ≤ M₁ ^ 2) ∧
      (∀ u ∈ Θ,
        ∫ j, ‖softmaxSftGrad φ (D_SFT j).1 (D_SFT j).2 u‖ ^ 2
          ∂(PMF.uniformFintype (Fin 1)).toMeasure ≤ M₂ ^ 2) ∧
      (let M_lam := lam * M₁ + (1 - lam) * M₂
       α₀ / (2 * Real.sqrt (T : ℝ)) * ‖θ_init - θ_star‖ ^ 2 +
         ((2 + Real.log ((T : ℝ) - 1)) * M_lam ^ 2 * α₀) / (2 * Real.sqrt (T : ℝ)) <
         ∫ ω, mixGap Θ (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
             (alrightOutput Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ) D_DPO D_SFT
               (fun _ ↦ α₀ / Real.sqrt (T : ℝ)) T θ_init ω)
           ∂(alrightMeasure lam hlam₀ hlam₁ 1 1 T)) := by
  let θ_ref : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-10 : ℝ))
  let θ_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-5 : ℝ))
  let lam : ℝ := 1 / 2
  let α₀ : ℝ := 1 / 100
  have hlam₀ : 0 ≤ lam := by norm_num
  have hlam₁ : lam ≤ 1 := by norm_num
  refine ⟨Set.univ, cexPhi, θ_ref, 1, cexDpoData, cexSftData0, lam, α₀, hlam₀, hlam₁, 2,
    0, θ_star, 2, 2, isClosed_univ, convex_univ, trivial, trivial, isMinOn_cex_thetaStar,
    boundedFeature_cexPhi, one_pos, by norm_num, le_rfl, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro u _
    have h := integral_norm_softmaxDpoGrad_sq_le boundedFeatureWith_cexPhi θ_ref 1 cexDpoData u
    simpa using h
  · intro u _
    have h := integral_norm_softmaxSftGrad_sq_le boundedFeatureWith_cexPhi cexSftData0 u
    simpa using h
  · dsimp only
    let μ := alrightMeasure lam hlam₀ hlam₁ 1 1 2
    let θ := alrightIterate Set.univ (softmaxDpoGrad cexPhi θ_ref 1) (softmaxSftGrad cexPhi)
      cexDpoData cexSftData0 (fun _ ↦ α₀ / Real.sqrt 2) 2 0
    have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h_norm_star : ‖(0 : EuclideanSpace ℝ (Fin 1)) - θ_star‖ ^ 2 = 25 := by
      rw [zero_sub, norm_neg, EuclideanSpace.norm_eq]
      simp [θ_star]
      norm_num
    have h_rhs_le :
        α₀ / (2 * Real.sqrt ((2 : ℕ) : ℝ)) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - θ_star‖ ^ 2 +
          ((2 + Real.log (((2 : ℕ) : ℝ) - 1)) * (lam * 2 + (1 - lam) * 2) ^ 2 * α₀) /
            (2 * Real.sqrt ((2 : ℕ) : ℝ)) ≤ 33 / 200 := by
      calc α₀ / (2 * Real.sqrt ((2 : ℕ) : ℝ)) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - θ_star‖ ^ 2 +
            ((2 + Real.log (((2 : ℕ) : ℝ) - 1)) * (lam * 2 + (1 - lam) * 2) ^ 2 * α₀) /
              (2 * Real.sqrt ((2 : ℕ) : ℝ))
          = 33 / (200 * Real.sqrt 2) := by
            rw [h_norm_star]
            norm_num [lam, α₀]
            ring
        _ ≤ 33 / 200 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h_star_val :
        mixObj (softmaxDpoObj cexPhi θ_ref 1 cexDpoData) (softmaxSftObj cexPhi cexSftData0) lam
          θ_star ≤ 1 / 36 := by
      have hdpo_star :
          softmaxDpoObj cexPhi θ_ref 1 cexDpoData θ_star = Real.log (1 + Real.exp (-10)) := by
        rw [softmaxDpoObj_def, dpoObj_eq_avg_dpoSampleLoss]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
          div_one, one_mul, dpoSampleLoss_softmaxPolicy, cexDpoData]
        have hinner : ⟪θ_star - θ_ref, cexPhi 1 0 - cexPhi 0 0⟫_ℝ = 10 := by
          rw [inner_fin1, cexPhi_one_sub_zero]
          simp [θ_star, θ_ref]
          norm_num
        rw [hinner]
      have hsft_star :
          softmaxSftObj cexPhi cexSftData0 θ_star = Real.log (1 + Real.exp (-10)) := by
        rw [softmaxSftObj_def, sftObj_eq_avg_sftSampleLoss]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
          div_one, one_mul, sftSampleLoss_softmaxPolicy, cexSftData0]
        rw [Fin.sum_univ_two]
        have h0 : ⟪θ_star, cexPhi 0 0⟫_ℝ = 5 := by
          rw [inner_fin1]
          simp [θ_star, cexPhi]
        have h1 : ⟪θ_star, cexPhi 1 0⟫_ℝ = -5 := by
          rw [inner_fin1]
          simp [θ_star, cexPhi]
        rw [h0, h1]
        have hexp_eq : Real.exp 5 + Real.exp (-5) = Real.exp 5 * (1 + Real.exp (-10)) := by
          rw [mul_add, mul_one, ← Real.exp_add]
          norm_num
        rw [hexp_eq, Real.log_mul (Real.exp_pos 5).ne' (by positivity), Real.log_exp]
        ring
      have hlog_le : Real.log (1 + Real.exp (-10)) ≤ Real.exp (-10) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-10))]
      have hexp5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
      have hexp10 : (36 : ℝ) ≤ Real.exp 10 := by
        have hsq : Real.exp 10 = Real.exp 5 * Real.exp 5 := by
          rw [← Real.exp_add]
          norm_num
        rw [hsq]
        nlinarith
      have hexp_neg10 : Real.exp (-10) ≤ 1 / 36 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hexp10
      rw [mixObj_apply, hdpo_star, hsft_star]
      dsimp [lam]
      linarith
    have h_pt_ge : ∀ ω : AlrightOutcome 1 1 2,
        383 / 1764 ≤
          mixGap Set.univ (softmaxDpoObj cexPhi θ_ref 1 cexDpoData)
            (softmaxSftObj cexPhi cexSftData0) lam (alrightOutput Set.univ
              (softmaxDpoGrad cexPhi θ_ref 1) (softmaxSftGrad cexPhi) cexDpoData cexSftData0
              (fun _ ↦ α₀ / Real.sqrt ((2 : ℕ) : ℝ)) 2 0 ω) := by
      intro ω
      rw [mixGap_eq_sub_of_isMinOn trivial isMinOn_cex_thetaStar, alrightOutput_def]
      have hout_eq :
          alrightIterate Set.univ (softmaxDpoGrad cexPhi θ_ref 1) (softmaxSftGrad cexPhi)
            cexDpoData cexSftData0 (fun _ ↦ α₀ / Real.sqrt ((2 : ℕ) : ℝ)) 2 0 ω 2 =
            -((α₀ / Real.sqrt 2) • alrightStepGrad (softmaxDpoGrad cexPhi θ_ref 1)
              (softmaxSftGrad cexPhi) cexDpoData cexSftData0 (ω ⟨0, by norm_num⟩) 0) := by
        rw [alrightIterate_step _ _ _ _ _ _ le_rfl (by norm_num), alrightIterate_one,
          Optimization.projSubgradStep_univ, zero_sub]
        norm_num
      have hgrad_le :
          ‖alrightStepGrad (softmaxDpoGrad cexPhi θ_ref 1) (softmaxSftGrad cexPhi)
            cexDpoData cexSftData0 (ω ⟨0, by norm_num⟩) 0‖ ≤ 2 := by
        rw [alrightStepGrad_def]
        split_ifs
        · simp only [cexDpoData]
          have h := norm_softmaxDpoGrad_sq_le boundedFeatureWith_cexPhi θ_ref 1 0 1 0 0
          nlinarith [norm_nonneg (softmaxDpoGrad cexPhi θ_ref 1 0 1 0 0)]
        · simp only [cexSftData0]
          have h := norm_softmaxSftGrad_sq_le boundedFeatureWith_cexPhi 0 0 0
          nlinarith [norm_nonneg (softmaxSftGrad cexPhi 0 0 0)]
      have hcoord :
          -(1 / 50 : ℝ) ≤
            (alrightIterate Set.univ (softmaxDpoGrad cexPhi θ_ref 1) (softmaxSftGrad cexPhi)
              cexDpoData cexSftData0 (fun _ ↦ α₀ / Real.sqrt ((2 : ℕ) : ℝ)) 2 0 ω 2) 0 := by
        rw [hout_eq]
        let g0 := alrightStepGrad (softmaxDpoGrad cexPhi θ_ref 1) (softmaxSftGrad cexPhi)
          cexDpoData cexSftData0 (ω ⟨0, by norm_num⟩) 0
        have hnorm_le : ‖-((α₀ / Real.sqrt 2) • g0)‖ ≤ 1 / 50 := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hdiv : (1 / 100 : ℝ) / Real.sqrt 2 ≤ (1 / 100 : ℝ) / 1 :=
            div_le_div_of_nonneg_left (by norm_num) one_pos hsqrt2_ge
          have hstep : α₀ / Real.sqrt 2 ≤ 1 / 100 := by
            dsimp [α₀]
            linarith
          have hmul : (α₀ / Real.sqrt 2) * ‖g0‖ ≤ (1 / 100) * 2 :=
            mul_le_mul hstep hgrad_le (norm_nonneg g0) (by positivity)
          linarith
        have hcomp : |(-((α₀ / Real.sqrt 2) • g0)) 0| ≤ ‖-((α₀ / Real.sqrt 2) • g0)‖ := by
          have h := PiLp.norm_apply_le (-((α₀ / Real.sqrt 2) • g0)) 0
          rwa [Real.norm_eq_abs] at h
        exact neg_le_of_abs_le (hcomp.trans hnorm_le)
      set u := alrightIterate Set.univ (softmaxDpoGrad cexPhi θ_ref 1) (softmaxSftGrad cexPhi)
        cexDpoData cexSftData0 (fun _ ↦ α₀ / Real.sqrt ((2 : ℕ) : ℝ)) 2 0 ω 2
      have hdpo_nn : 0 ≤ softmaxDpoObj cexPhi θ_ref 1 cexDpoData u :=
        softmaxDpoObj_nonneg cexPhi θ_ref 1 cexDpoData u
      have hsft_ge : 24 / 49 ≤ softmaxSftObj cexPhi cexSftData0 u := by
        rw [softmaxSftObj_def, sftObj_eq_avg_sftSampleLoss]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
          div_one, one_mul, sftSampleLoss_softmaxPolicy, cexSftData0]
        rw [Fin.sum_univ_two]
        have h0 : ⟪u, cexPhi 0 0⟫_ℝ = -u 0 := by
          rw [inner_fin1]
          simp [cexPhi]
        have h1 : ⟪u, cexPhi 1 0⟫_ℝ = u 0 := by
          rw [inner_fin1]
          simp [cexPhi]
        rw [h0, h1]
        have hexp_eq : Real.exp (-u 0) + Real.exp (u 0) =
            Real.exp (-u 0) * (1 + Real.exp (2 * u 0)) := by
          rw [mul_add, mul_one, ← Real.exp_add]
          congr 2
          ring
        rw [hexp_eq, Real.log_mul (Real.exp_pos (-u 0)).ne' (by positivity), Real.log_exp]
        have hexp_ge : 24 / 25 ≤ Real.exp (2 * u 0) := by
          have h1 : 24 / 25 ≤ Real.exp (-1 / 25) := by
            linarith [Real.add_one_le_exp (-1 / 25 : ℝ)]
          exact h1.trans (Real.exp_le_exp.mpr (by linarith))
        have hlog49 : 24 / 49 ≤ Real.log (49 / 25) := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 49)
          rw [show (25 / 49 : ℝ) = (49 / 25)⁻¹ by norm_num, Real.log_inv] at h
          linarith
        have hlog_mono : Real.log (49 / 25) ≤ Real.log (1 + Real.exp (2 * u 0)) :=
          Real.log_le_log (by norm_num) (by linarith)
        linarith
      have hmix_ge : 12 / 49 ≤
          mixObj (softmaxDpoObj cexPhi θ_ref 1 cexDpoData) (softmaxSftObj cexPhi cexSftData0) lam
            u := by
        rw [mixObj_apply]
        dsimp [lam]
        nlinarith
      linarith
    have hint_ge : 383 / 1764 ≤
        ∫ ω, mixGap Set.univ (softmaxDpoObj cexPhi θ_ref 1 cexDpoData)
            (softmaxSftObj cexPhi cexSftData0) lam (alrightOutput Set.univ
              (softmaxDpoGrad cexPhi θ_ref 1) (softmaxSftGrad cexPhi) cexDpoData cexSftData0
              (fun _ ↦ α₀ / Real.sqrt ((2 : ℕ) : ℝ)) 2 0 ω)
          ∂μ := by
      have hconst :
          ∫ _ : AlrightOutcome 1 1 2, (383 / 1764 : ℝ) ∂μ = 383 / 1764 := by
        simp [integral_const, probReal_univ]
      rw [← hconst]
      exact integral_mono (Integrable.of_finite) (Integrable.of_finite) h_pt_ge
    linarith

end SoftmaxCounterexamples

/-! ### 4. Repaired non-asymptotic bound, `O(log T / sqrt T)` rate, and non-vacuity -/

section UpperBound

variable {d N₁ N₂ : ℕ} {X Y : Type*}

/-- Repaired non-asymptotic convergence upper bound for `ALRIGHT` with constant step size
`α_t = α₀ / √T`: bounds the expected mixture optimality gap by
`‖θ_init - θ_star‖ ^ 2 / (2 * α₀ * √T)` plus
`((2 + log (T - 1)) * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2) * α₀) / (2 * √T)`. -/
theorem thm_alt_upper_bound_repaired [Fintype Y] [Nonempty Y] [NeZero N₁] [NeZero N₂]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (φ : Y → X → EuclideanSpace ℝ (Fin d)) (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    {lam α₀ : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hα₀ : 0 < α₀)
    {T : ℕ} (hT : 2 ≤ T)
    {θ_init θ_star : EuclideanSpace ℝ (Fin d)} (hinit : θ_init ∈ Θ)
    (hstar_mem : θ_star ∈ Θ)
    (hstar_min : IsMinOn (mixObj (softmaxDpoObj φ θ_ref β D_DPO)
      (softmaxSftObj φ D_SFT) lam) Θ θ_star)
    {M₁ M₂ : ℝ} (hM₁_pos : 0 < M₁) (hM₂_pos : 0 < M₂)
    (hM₁ : ∀ u ∈ Θ,
      ∫ i, ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 u‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₁)).toMeasure ≤ M₁ ^ 2)
    (hM₂ : ∀ u ∈ Θ,
      ∫ j, ‖softmaxSftGrad φ (D_SFT j).1 (D_SFT j).2 u‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₂)).toMeasure ≤ M₂ ^ 2) :
    ∫ ω, mixGap Θ (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
        (alrightOutput Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ) D_DPO D_SFT
          (fun _ ↦ α₀ / Real.sqrt (T : ℝ)) T θ_init ω)
      ∂(alrightMeasure lam hlam₀ hlam₁ N₁ N₂ T) ≤
      ‖θ_init - θ_star‖ ^ 2 / (2 * α₀ * Real.sqrt (T : ℝ)) +
        ((2 + Real.log ((T : ℝ) - 1)) * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2) * α₀) /
          (2 * Real.sqrt (T : ℝ)) := by
  have hT1 : 1 ≤ T := by omega
  let α_const : ℝ := α₀ / Real.sqrt (T : ℝ)
  let α : ℕ → ℝ := fun _ ↦ α_const
  let θ := alrightIterate Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
    D_DPO D_SFT α T θ_init
  let f := mixObj (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
  let G := mixGap Θ (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
  let μ := alrightMeasure lam hlam₀ hlam₁ N₁ N₂ T
  let M_sq : ℝ := lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hα_pos : 0 < α_const := div_pos hα₀ hsqrt_pos
  have hM_sq_nn : 0 ≤ M_sq := add_nonneg (mul_nonneg hlam₀ (pow_nonneg hM₁_pos.le 2))
    (mul_nonneg (by linarith) (pow_nonneg hM₂_pos.le 2))
  let q : ℕ → ℝ := fun t ↦ ∫ ω, G (θ ω t) ∂μ
  have hq_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ q t := fun t _ ↦
    integral_nonneg fun ω ↦ mixGap_softmax_nonneg φ θ_ref β D_DPO D_SFT hlam₀ hlam₁
      (alrightIterate_mem hclosed hconv _ _ _ _ α T hinit ω t)
  have horabona := lemma_orabona hT1 (η := fun _ ↦ (1 : ℝ)) (q := q)
    (fun _ _ _ _ _ ↦ le_rfl) hq_nn
  simp only [one_mul] at horabona
  have hfirst_sum :
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, q t ≤
        ‖θ_init - θ_star‖ ^ 2 / (2 * α₀ * Real.sqrt (T : ℝ)) +
          (M_sq * α₀) / (2 * Real.sqrt (T : ℝ)) := by
    have hstep_sum : ∀ t ∈ Finset.Icc 1 T,
        q t ≤ (1 / (2 * α_const)) *
            (∫ ω, ‖θ ω t - θ_star‖ ^ 2 ∂μ - ∫ ω, ‖θ ω (t + 1) - θ_star‖ ^ 2 ∂μ) +
            (α_const / 2) * M_sq := by
      intro t ht
      simp only [Finset.mem_Icc] at ht
      have hq_eq : q t = ∫ ω, (f (θ ω t) - f θ_star) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact mixGap_eq_sub_of_isMinOn hstar_mem hstar_min (θ ω t)
      rw [hq_eq]
      have hs := lemma_one_step_sgd hclosed hconv φ θ_ref β D_DPO D_SFT hlam₀ hlam₁ α
        ht.1 ht.2 hα_pos hinit hM₁ hM₂ hstar_mem
      have hsub_int :
          (∫ ω, ‖θ ω t - θ_star‖ ^ 2 ∂μ - ∫ ω, ‖θ ω (t + 1) - θ_star‖ ^ 2 ∂μ) =
            (∫ ω, ‖θ ω t - θ_star‖ ^ 2 ∂μ) - (∫ ω, ‖θ ω (t + 1) - θ_star‖ ^ 2 ∂μ) := rfl
      linarith [hs, hsub_int]
    have hsum_le :
        ∑ t ∈ Finset.Icc 1 T, q t ≤
          (1 / (2 * α_const)) *
            (∑ t ∈ Finset.Icc 1 T,
              (∫ ω, ‖θ ω t - θ_star‖ ^ 2 ∂μ - ∫ ω, ‖θ ω (t + 1) - θ_star‖ ^ 2 ∂μ)) +
            (T : ℝ) * ((α_const / 2) * M_sq) := by
      calc ∑ t ∈ Finset.Icc 1 T, q t
          ≤ ∑ t ∈ Finset.Icc 1 T,
              ((1 / (2 * α_const)) *
                (∫ ω, ‖θ ω t - θ_star‖ ^ 2 ∂μ - ∫ ω, ‖θ ω (t + 1) - θ_star‖ ^ 2 ∂μ) +
                (α_const / 2) * M_sq) := Finset.sum_le_sum hstep_sum
        _ = (1 / (2 * α_const)) *
              (∑ t ∈ Finset.Icc 1 T,
                (∫ ω, ‖θ ω t - θ_star‖ ^ 2 ∂μ - ∫ ω, ‖θ ω (t + 1) - θ_star‖ ^ 2 ∂μ)) +
              (T : ℝ) * ((α_const / 2) * M_sq) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
            have hcard : T + 1 - 1 = T := by omega
            rw [hcard, nsmul_eq_mul]
    have htele_norm :
        ∑ t ∈ Finset.Icc 1 T,
          (∫ ω, ‖θ ω t - θ_star‖ ^ 2 ∂μ - ∫ ω, ‖θ ω (t + 1) - θ_star‖ ^ 2 ∂μ) =
          ∫ ω, ‖θ ω 1 - θ_star‖ ^ 2 ∂μ - ∫ ω, ‖θ ω (T + 1) - θ_star‖ ^ 2 ∂μ := by
      have hIcc : Finset.Icc 1 T = Finset.Ico 1 (T + 1) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      have h := Finset.sum_range_sub'
        (fun k ↦ ∫ ω, ‖θ ω (k + 1) - θ_star‖ ^ 2 ∂μ) T
      have hsub : T + 1 - 1 = T := by omega
      rw [hsub]
      convert h using 2 with k _
      ring_nf
    have h1_eq : ∫ ω, ‖θ ω 1 - θ_star‖ ^ 2 ∂μ = ‖θ_init - θ_star‖ ^ 2 := by
      have hfn : (fun ω ↦ ‖θ ω 1 - θ_star‖ ^ 2) = fun _ ↦ ‖θ_init - θ_star‖ ^ 2 := by
        funext ω
        simp [θ, alrightIterate_one]
      rw [hfn, integral_const, probReal_univ, one_smul]
    have hTp1_nn : 0 ≤ ∫ ω, ‖θ ω (T + 1) - θ_star‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsum_bound :
        ∑ t ∈ Finset.Icc 1 T, q t ≤
          (1 / (2 * α_const)) * ‖θ_init - θ_star‖ ^ 2 + (T : ℝ) * ((α_const / 2) * M_sq) := by
      have h1 : (1 / (2 * α_const)) *
          (∫ ω, ‖θ ω 1 - θ_star‖ ^ 2 ∂μ - ∫ ω, ‖θ ω (T + 1) - θ_star‖ ^ 2 ∂μ) ≤
          (1 / (2 * α_const)) * ‖θ_init - θ_star‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith [h1_eq, hTp1_nn]) (by positivity)
      rw [htele_norm] at hsum_le
      linarith [hsum_le, h1]
    have hmulT := mul_le_mul_of_nonneg_left hsum_bound (by positivity : 0 ≤ 1 / (T : ℝ))
    have hsqrt_sq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    calc (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, q t
        ≤ (1 / (T : ℝ)) *
            ((1 / (2 * α_const)) * ‖θ_init - θ_star‖ ^ 2 +
              (T : ℝ) * ((α_const / 2) * M_sq)) := hmulT
      _ = ‖θ_init - θ_star‖ ^ 2 / (2 * α₀ * Real.sqrt (T : ℝ)) +
            (M_sq * α₀) / (2 * Real.sqrt (T : ℝ)) := by
          dsimp [α_const]
          field_simp [hT_pos.ne', hα₀.ne', hsqrt_pos.ne']
          rw [hsqrt_sq]
          ring
  have hsecond_sum :
      ∑ k ∈ Finset.Icc 1 (T - 1),
        (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
          ∑ t ∈ Finset.Icc (T - k + 1) T, (q t - q (T - k)) ≤
        ((1 + Real.log ((T : ℝ) - 1)) * M_sq * α₀) / (2 * Real.sqrt (T : ℝ)) := by
    have hk_bound : ∀ k ∈ Finset.Icc 1 (T - 1),
        (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
            ∑ t ∈ Finset.Icc (T - k + 1) T, (q t - q (T - k)) ≤
          (k : ℝ)⁻¹ * ((α_const / 2) * M_sq) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
      have hIcc_ins :
          Finset.Icc (T - k) T = insert (T - k) (Finset.Icc (T - k + 1) T) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : T - k ∉ Finset.Icc (T - k + 1) T := by
        simp only [Finset.mem_Icc, not_and]
        intro h
        omega
      have hsum_ins :
          ∑ t ∈ Finset.Icc (T - k + 1) T, (q t - q (T - k)) =
            ∑ t ∈ Finset.Icc (T - k) T, (q t - q (T - k)) := by
        rw [hIcc_ins, Finset.sum_insert hnotmem, sub_self, zero_add]
      have hstep_k : ∀ t ∈ Finset.Icc (T - k) T,
          q t - q (T - k) ≤
            (1 / (2 * α_const)) *
              (∫ ω, ‖θ ω t - θ ω (T - k)‖ ^ 2 ∂μ -
                ∫ ω, ‖θ ω (t + 1) - θ ω (T - k)‖ ^ 2 ∂μ) +
              (α_const / 2) * M_sq := by
        intro t ht
        simp only [Finset.mem_Icc] at ht
        have hqt_eq : q t - q (T - k) = ∫ ω, (f (θ ω t) - f (θ ω (T - k))) ∂μ := by
          rw [← integral_sub (Integrable.of_finite) (Integrable.of_finite)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          exact mixGap_sub_mixGap Θ _ _ lam (θ ω t) (θ ω (T - k))
        rw [hqt_eq]
        have hpref : ∀ ω₁ ω₂,
            (∀ j : Fin T, j.1 < t - 1 → ω₁ j = ω₂ j) →
              θ ω₁ (T - k) = θ ω₂ (T - k) := fun ω₁ ω₂ hj ↦
          alrightIterate_congr_prefix Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
            D_DPO D_SFT α T θ_init (fun j hj' ↦ hj j (by omega))
        have hs := lemma_one_step_sgd_prefix hclosed hconv φ θ_ref β D_DPO D_SFT hlam₀ hlam₁ α
          (by omega) ht.2 hα_pos hinit hM₁ hM₂ (fun ω ↦ θ ω (T - k))
          (fun ω ↦ alrightIterate_mem hclosed hconv _ _ _ _ α T hinit ω (T - k)) hpref
        have hsub_int :
            (∫ ω, ‖θ ω t - θ ω (T - k)‖ ^ 2 ∂μ - ∫ ω, ‖θ ω (t + 1) - θ ω (T - k)‖ ^ 2 ∂μ) =
              (∫ ω, ‖θ ω t - θ ω (T - k)‖ ^ 2 ∂μ) -
                (∫ ω, ‖θ ω (t + 1) - θ ω (T - k)‖ ^ 2 ∂μ) := rfl
        linarith [hs, hsub_int]
      have htele_k :
          ∑ t ∈ Finset.Icc (T - k) T,
            (∫ ω, ‖θ ω t - θ ω (T - k)‖ ^ 2 ∂μ -
              ∫ ω, ‖θ ω (t + 1) - θ ω (T - k)‖ ^ 2 ∂μ) =
            ∫ ω, ‖θ ω (T - k) - θ ω (T - k)‖ ^ 2 ∂μ -
              ∫ ω, ‖θ ω (T + 1) - θ ω (T - k)‖ ^ 2 ∂μ := by
        have hIcc : Finset.Icc (T - k) T = Finset.Ico (T - k) (T + 1) := by
          ext t
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
        rw [hIcc, Finset.sum_Ico_eq_sum_range]
        have h := Finset.sum_range_sub'
          (fun m ↦ ∫ ω, ‖θ ω (T - k + m) - θ ω (T - k)‖ ^ 2 ∂μ) (T + 1 - (T - k))
        have hadd : T - k + (T + 1 - (T - k)) = T + 1 := by omega
        rw [hadd, add_zero] at h
        convert h using 2 with m _
      have hzero_k : ∫ ω, ‖θ ω (T - k) - θ ω (T - k)‖ ^ 2 ∂μ = 0 := by simp
      have hTp1_nn : 0 ≤ ∫ ω, ‖θ ω (T + 1) - θ ω (T - k)‖ ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hsum_k :
          ∑ t ∈ Finset.Icc (T - k + 1) T, (q t - q (T - k)) ≤
            ((k : ℝ) + 1) * ((α_const / 2) * M_sq) := by
        rw [hsum_ins]
        calc ∑ t ∈ Finset.Icc (T - k) T, (q t - q (T - k))
            ≤ ∑ t ∈ Finset.Icc (T - k) T,
                ((1 / (2 * α_const)) *
                  (∫ ω, ‖θ ω t - θ ω (T - k)‖ ^ 2 ∂μ -
                    ∫ ω, ‖θ ω (t + 1) - θ ω (T - k)‖ ^ 2 ∂μ) +
                  (α_const / 2) * M_sq) := Finset.sum_le_sum hstep_k
          _ = (1 / (2 * α_const)) *
                (∑ t ∈ Finset.Icc (T - k) T,
                  (∫ ω, ‖θ ω t - θ ω (T - k)‖ ^ 2 ∂μ -
                    ∫ ω, ‖θ ω (t + 1) - θ ω (T - k)‖ ^ 2 ∂μ)) +
                ((k : ℝ) + 1) * ((α_const / 2) * M_sq) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
              have hcard : T + 1 - (T - k) = k + 1 := by omega
              rw [hcard, nsmul_eq_mul]
              push_cast
              ring
          _ ≤ ((k : ℝ) + 1) * ((α_const / 2) * M_sq) := by
              rw [htele_k, hzero_k]
              have h1 : (1 / (2 * α_const)) * (0 - ∫ ω, ‖θ ω (T + 1) - θ ω (T - k)‖ ^ 2 ∂μ) ≤
                  0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
              linarith
      calc (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
              ∑ t ∈ Finset.Icc (T - k + 1) T, (q t - q (T - k))
          ≤ (1 / ((k : ℝ) * ((k : ℝ) + 1))) * (((k : ℝ) + 1) * ((α_const / 2) * M_sq)) :=
            mul_le_mul_of_nonneg_left hsum_k (by positivity)
        _ = (k : ℝ)⁻¹ * ((α_const / 2) * M_sq) := by
            field_simp [hk_pos.ne', (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hharm : (∑ k ∈ Finset.Icc 1 (T - 1), (k : ℝ)⁻¹) ≤ 1 + Real.log ((T : ℝ) - 1) := by
      have heq : (∑ k ∈ Finset.Icc 1 (T - 1), (k : ℝ)⁻¹) = ((harmonic (T - 1) : ℚ) : ℝ) := by
        simp [harmonic_eq_sum_Icc]
      have hle : ((harmonic (T - 1) : ℚ) : ℝ) ≤ 1 + Real.log ((T - 1 : ℕ) : ℝ) :=
        harmonic_le_one_add_log (T - 1)
      rw [Nat.cast_sub hT1] at hle
      exact heq.trans_le (by simpa using hle)
    calc ∑ k ∈ Finset.Icc 1 (T - 1),
          (1 / ((k : ℝ) * ((k : ℝ) + 1))) *
            ∑ t ∈ Finset.Icc (T - k + 1) T, (q t - q (T - k))
        ≤ ∑ k ∈ Finset.Icc 1 (T - 1), (k : ℝ)⁻¹ * ((α_const / 2) * M_sq) :=
          Finset.sum_le_sum hk_bound
      _ = (∑ k ∈ Finset.Icc 1 (T - 1), (k : ℝ)⁻¹) * ((α_const / 2) * M_sq) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + Real.log ((T : ℝ) - 1)) * ((α_const / 2) * M_sq) :=
          mul_le_mul_of_nonneg_right hharm (by positivity)
      _ = ((1 + Real.log ((T : ℝ) - 1)) * M_sq * α₀) / (2 * Real.sqrt (T : ℝ)) := by
          dsimp [α_const]
          ring
  have hqT_eq : q T = ∫ ω, G (alrightOutput Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ)
      D_DPO D_SFT (fun _ ↦ α₀ / Real.sqrt (T : ℝ)) T θ_init ω) ∂μ := by
    simp only [q, θ, α, α_const, alrightOutput_def]
  have hcombine :
      ‖θ_init - θ_star‖ ^ 2 / (2 * α₀ * Real.sqrt (T : ℝ)) +
          (M_sq * α₀) / (2 * Real.sqrt (T : ℝ)) +
          ((1 + Real.log ((T : ℝ) - 1)) * M_sq * α₀) / (2 * Real.sqrt (T : ℝ)) =
        ‖θ_init - θ_star‖ ^ 2 / (2 * α₀ * Real.sqrt (T : ℝ)) +
          ((2 + Real.log ((T : ℝ) - 1)) * M_sq * α₀) / (2 * Real.sqrt (T : ℝ)) := by
    ring
  linarith [horabona, hfirst_sum, hsecond_sum, hqT_eq, hcombine]

/-- **Upper bound for alternating method performance**: under bounded features and existence of a
minimizer `θ_star ∈ Θ` of `f_{Mix, λ}` on closed convex `Θ`, `ALRIGHT` with step size
`α_t = α₀ / √T` achieves `O(log T / √T)` expected mixture optimality gap for every
`λ ∈ [0, 1]`. -/
theorem thm_alt_upper_bound [Fintype Y] [Nonempty Y] [NeZero N₁] [NeZero N₂]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (φ : Y → X → EuclideanSpace ℝ (Fin d)) (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    {lam α₀ : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hα₀ : 0 < α₀)
    {θ_init : EuclideanSpace ℝ (Fin d)} (hinit : θ_init ∈ Θ)
    (hφ : BoundedFeature φ)
    (hmin : ∃ θ_star ∈ Θ, IsMinOn (mixObj (softmaxDpoObj φ θ_ref β D_DPO)
      (softmaxSftObj φ D_SFT) lam) Θ θ_star) :
    Asymptotics.IsBigO Filter.atTop
      (fun T : ℕ ↦
        ∫ ω, mixGap Θ (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
            (alrightOutput Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ) D_DPO D_SFT
              (fun _ ↦ α₀ / Real.sqrt (T : ℝ)) T θ_init ω)
          ∂(alrightMeasure lam hlam₀ hlam₁ N₁ N₂ T))
      (fun T : ℕ ↦ Real.log (T : ℝ) / Real.sqrt (T : ℝ)) := by
  obtain ⟨θ_star, hstar_mem, hstar_min⟩ := hmin
  rw [boundedFeature_def] at hφ
  obtain ⟨Φ, hΦ⟩ := hφ
  have hΦ_pos : 0 < Φ := (boundedFeatureWith_iff.mp hΦ).1
  let M₁ : ℝ := 2 * |β| * Φ + 1
  let M₂ : ℝ := 2 * Φ
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  have hM₁ : ∀ u ∈ Θ,
      ∫ i, ‖softmaxDpoGrad φ θ_ref β (D_DPO i).1 (D_DPO i).2.1 (D_DPO i).2.2 u‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₁)).toMeasure ≤ M₁ ^ 2 := fun u _ ↦ by
    have h := integral_norm_softmaxDpoGrad_sq_le hΦ θ_ref β D_DPO u
    have hsq : (2 * |β| * Φ) ^ 2 ≤ M₁ ^ 2 := by
      dsimp [M₁]
      nlinarith [mul_nonneg (abs_nonneg β) hΦ_pos.le]
    exact h.trans hsq
  have hM₂ : ∀ u ∈ Θ,
      ∫ j, ‖softmaxSftGrad φ (D_SFT j).1 (D_SFT j).2 u‖ ^ 2
        ∂(PMF.uniformFintype (Fin N₂)).toMeasure ≤ M₂ ^ 2 := fun u _ ↦
    integral_norm_softmaxSftGrad_sq_le hΦ D_SFT u
  let A : ℝ := ‖θ_init - θ_star‖ ^ 2 / (2 * α₀)
  let B : ℝ := (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2) * α₀ / 2
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg
    (add_nonneg (mul_nonneg hlam₀ (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _)))
    hα₀.le) (by norm_num)
  rw [Asymptotics.isBigO_iff]
  refine ⟨A + 3 * B, Filter.eventually_atTop.mpr ⟨3, fun T hT ↦ ?_⟩⟩
  have hT1 : 1 ≤ T := by omega
  have hT_real : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hlog_ge_one : 1 ≤ Real.log (T : ℝ) := by
    have hexp : Real.exp 1 < (T : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp.le
  have hlog_mono : Real.log ((T : ℝ) - 1) ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have h_nn : 0 ≤
      ∫ ω, mixGap Θ (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
          (alrightOutput Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ) D_DPO D_SFT
            (fun _ ↦ α₀ / Real.sqrt (T : ℝ)) T θ_init ω)
        ∂(alrightMeasure lam hlam₀ hlam₁ N₁ N₂ T) := by
    refine integral_nonneg fun ω ↦ ?_
    rw [alrightOutput_def]
    exact mixGap_softmax_nonneg φ θ_ref β D_DPO D_SFT hlam₀ hlam₁
      (alrightIterate_mem hclosed hconv _ _ _ _ _ T hinit ω T)
  have hrep := thm_alt_upper_bound_repaired hclosed hconv φ θ_ref β D_DPO D_SFT hlam₀ hlam₁
    hα₀ (by omega : 2 ≤ T) hinit hstar_mem hstar_min hM₁_pos hM₂_pos hM₁ hM₂
  have h_le :
      ‖θ_init - θ_star‖ ^ 2 / (2 * α₀ * Real.sqrt (T : ℝ)) +
          ((2 + Real.log ((T : ℝ) - 1)) * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2) * α₀) /
            (2 * Real.sqrt (T : ℝ)) ≤
        (A + 3 * B) * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) := by
    have hnum : A + (2 + Real.log ((T : ℝ) - 1)) * B ≤ (A + 3 * B) * Real.log (T : ℝ) := by
      have h1 : A ≤ A * Real.log (T : ℝ) := le_mul_of_one_le_right hA_nn hlog_ge_one
      have h2 : 2 + Real.log ((T : ℝ) - 1) ≤ 3 * Real.log (T : ℝ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 hB_nn]
    have hdiv := div_le_div_of_nonneg_right hnum hsqrt_pos.le
    calc ‖θ_init - θ_star‖ ^ 2 / (2 * α₀ * Real.sqrt (T : ℝ)) +
          ((2 + Real.log ((T : ℝ) - 1)) * (lam * M₁ ^ 2 + (1 - lam) * M₂ ^ 2) * α₀) /
            (2 * Real.sqrt (T : ℝ))
        = (A + (2 + Real.log ((T : ℝ) - 1)) * B) / Real.sqrt (T : ℝ) := by
          dsimp [A, B]
          ring
      _ ≤ ((A + 3 * B) * Real.log (T : ℝ)) / Real.sqrt (T : ℝ) := hdiv
      _ = (A + 3 * B) * (Real.log (T : ℝ) / Real.sqrt (T : ℝ)) := by ring
  rw [Real.norm_of_nonneg h_nn, Real.norm_of_nonneg (div_nonneg (by linarith) hsqrt_pos.le)]
  exact hrep.trans h_le

/-- The expected mixture optimality gap of `ALRIGHT` with `α_t = α₀ / √T` converges to `0` as
`T → ∞` for every trade-off parameter `λ ∈ [0, 1]`. -/
theorem thm_alt_upper_bound_tendsto_zero [Fintype Y] [Nonempty Y] [NeZero N₁] [NeZero N₂]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (φ : Y → X → EuclideanSpace ℝ (Fin d)) (θ_ref : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (D_DPO : Fin N₁ → X × Y × Y) (D_SFT : Fin N₂ → X × Y)
    {lam α₀ : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hα₀ : 0 < α₀)
    {θ_init : EuclideanSpace ℝ (Fin d)} (hinit : θ_init ∈ Θ)
    (hφ : BoundedFeature φ)
    (hmin : ∃ θ_star ∈ Θ, IsMinOn (mixObj (softmaxDpoObj φ θ_ref β D_DPO)
      (softmaxSftObj φ D_SFT) lam) Θ θ_star) :
    Filter.Tendsto
      (fun T : ℕ ↦
        ∫ ω, mixGap Θ (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
            (alrightOutput Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ) D_DPO D_SFT
              (fun _ ↦ α₀ / Real.sqrt (T : ℝ)) T θ_init ω)
          ∂(alrightMeasure lam hlam₀ hlam₁ N₁ N₂ T))
      Filter.atTop (nhds 0) := by
  have hbigO := thm_alt_upper_bound hclosed hconv φ θ_ref β D_DPO D_SFT hlam₀ hlam₁ hα₀ hinit
    hφ hmin
  have h_log_sqrt : Filter.Tendsto
      (fun T : ℕ ↦ Real.log (T : ℝ) / Real.sqrt (T : ℝ)) Filter.atTop (nhds 0) := by
    have h_u_top :
        Filter.Tendsto (fun T : ℕ ↦ Real.sqrt (Real.sqrt (T : ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h_four_div :
        Filter.Tendsto (fun T : ℕ ↦ 4 / Real.sqrt (Real.sqrt (T : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h_u_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_four_div ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hT_ge : (1 : ℝ) ≤ T := by exact_mod_cast hT
      exact div_nonneg (Real.log_nonneg hT_ge) (Real.sqrt_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hT_pos : (0 : ℝ) < T := by positivity
      let u := Real.sqrt (Real.sqrt (T : ℝ))
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hT_pos)
      have hu4 : u ^ 4 = (T : ℝ) := by
        dsimp [u]
        calc (Real.sqrt (Real.sqrt (T : ℝ))) ^ 4
            = ((Real.sqrt (Real.sqrt (T : ℝ))) ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (T : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
          _ = (T : ℝ) := Real.sq_sqrt hT_pos.le
      have hu2 : Real.sqrt (T : ℝ) = u ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
      have hlog_le : Real.log (T : ℝ) ≤ 4 * u := by
        rw [← hu4, Real.log_pow]
        push_cast
        linarith [Real.log_le_sub_one_of_pos hu_pos]
      calc Real.log (T : ℝ) / Real.sqrt (T : ℝ)
          = Real.log (T : ℝ) / u ^ 2 := by rw [hu2]
        _ ≤ (4 * u) / u ^ 2 := div_le_div_of_nonneg_right hlog_le (sq_nonneg u)
        _ = 4 / u := by field_simp [hu_pos.ne']
        _ = 4 / Real.sqrt (Real.sqrt (T : ℝ)) := rfl
  exact hbigO.trans_tendsto h_log_sqrt

/-- Non-vacuity witness: an explicit 1D softmax instance jointly satisfies all standing hypotheses
of the alternating upper bound theorems, achieving the repaired `O(log T / √T)` rate and
vanishing expected mixture optimality gap. -/
theorem thm_alt_upper_bound_nonvacuous :
    ∃ (Θ : Set (EuclideanSpace ℝ (Fin 1)))
      (φ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (θ_ref : EuclideanSpace ℝ (Fin 1)) (β : ℝ)
      (D_DPO : Fin 1 → Fin 1 × Fin 2 × Fin 2) (D_SFT : Fin 1 → Fin 1 × Fin 2)
      (lam α₀ : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
      (θ_init : EuclideanSpace ℝ (Fin 1)),
      IsClosed Θ ∧ Convex ℝ Θ ∧ θ_init ∈ Θ ∧ BoundedFeature φ ∧ 0 < α₀ ∧
      (∃ θ_star ∈ Θ, IsMinOn (mixObj (softmaxDpoObj φ θ_ref β D_DPO)
        (softmaxSftObj φ D_SFT) lam) Θ θ_star) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun T : ℕ ↦
          ∫ ω, mixGap Θ (softmaxDpoObj φ θ_ref β D_DPO) (softmaxSftObj φ D_SFT) lam
              (alrightOutput Θ (softmaxDpoGrad φ θ_ref β) (softmaxSftGrad φ) D_DPO D_SFT
                (fun _ ↦ α₀ / Real.sqrt (T : ℝ)) T θ_init ω)
            ∂(alrightMeasure lam hlam₀ hlam₁ 1 1 T))
        (fun T : ℕ ↦ Real.log (T : ℝ) / Real.sqrt (T : ℝ)) := by
  let θ_ref : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-10 : ℝ))
  let θ_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-5 : ℝ))
  have hlam₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hlam₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hmin : ∃ θ_s ∈ Set.univ, IsMinOn (mixObj (softmaxDpoObj cexPhi θ_ref 1 cexDpoData)
      (softmaxSftObj cexPhi cexSftData0) (1 / 2)) Set.univ θ_s :=
    ⟨θ_star, trivial, isMinOn_cex_thetaStar⟩
  refine ⟨Set.univ, cexPhi, θ_ref, 1, cexDpoData, cexSftData0, 1 / 2, 1, hlam₀, hlam₁, 0,
    isClosed_univ, convex_univ, trivial, boundedFeature_cexPhi, one_pos, hmin, ?_⟩
  exact thm_alt_upper_bound isClosed_univ convex_univ cexPhi θ_ref 1 cexDpoData cexSftData0
    hlam₀ hlam₁ one_pos trivial boundedFeature_cexPhi hmin

end UpperBound

end Papers.arxiv_2410_15483
