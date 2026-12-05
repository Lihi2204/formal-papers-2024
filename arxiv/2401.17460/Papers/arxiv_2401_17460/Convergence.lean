module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elissa Mhanna, Mohamad Assaad, "Rendering
   Wireless Environments Useful for Gradient Estimators: A Zero-Order Stochastic Federated
   Learning Method", arXiv:2401.17460 (v3), https://arxiv.org/abs/2401.17460. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17460.Descent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Almost-Sure Convergence and Nonconvex Convergence Rate of 1P-ZOFL (Theorems 1 & 2)

This module formalizes Section III (`\label{th-ncvx}`, eq. `(4)`
`\label{cv-rate}`) and Appendix C.2–C.3 of `arXiv:2401.17460v3`, establishing:

1. **Almost-sure convergence (`gradient_norm_tendsto_zero_ae`, Theorem 1 `\label{th-ncvx}`)**:
   combining almost-sure summability of
   $\sum_{k=0}^\infty \alpha_k \gamma_k \|\nabla F(\theta_k)\|^2$
   (`summable_weighted_grad_norm_sq_ae`) with Doob's martingale tail bound
   (`weightedError_cauchy_and_bdd_ae`) via a contradiction/upcrossing argument yields
   $\lim_{k \to \infty} \|\nabla F(\theta_k)\| = 0$ almost surely.
2. **Expected gradient-energy bound (`expected_weighted_grad_norm_sq_sum_le`, Appendix C.3
   eq. `(16)` `\label{nablaF_}`)**: taking expectations in `condExp_suboptimalityGap_le` yields
   $\sum_{k=0}^K \alpha_k \gamma_k \mathbb{E}[\|\nabla F(\theta_k)\|^2] \le
   \frac{2}{c_1} \mathbb{E}[\delta_0] + (c_3^{\sharp})^2 \sum_{k=0}^K \alpha_k \gamma_k^3 +
   \frac{L c_2}{c_1} \sum_{k=0}^K \alpha_k^2$ (and `appendix_c3_eq16_counterexample` refutes the
   printed linear $c_3$ factor).
3. **Nonconvex convergence rate (`weighted_expected_grad_norm_sq_le`, eq. `(17)` `\label{sth}`,
   and `weighted_expected_grad_norm_sq_isBigO`, Theorem 2 `\label{th-ncvx-rate}`)**: for
   power-law step sizes $\alpha_k = \alpha_0 (1 + k)^{-\upsilon_1}$ and
   $\gamma_k = \gamma_0 (1 + k)^{-\upsilon_2}$ with $\upsilon_1 = 1/2 + \epsilon/2$ and
   $\upsilon_2 = 1/6 + \epsilon/2$ ($0 < \epsilon < 1/3$), the weighted average expected squared
   gradient norm decays as $O(K^{-(1/3 - \epsilon)})$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real InnerProductSpace Asymptotics

namespace Papers.arxiv_2401_17460

/-! ### Theorem 1: Almost-Sure Convergence of $\|\nabla F(\theta_k)\|$ -/

section AlmostSureConvergence

variable {N d : ℕ} {S Ω : Type*} [MeasurableSpace S] {mΩ : MeasurableSpace Ω}

/-- **Theorem 1 (`\label{th-ncvx}`, Appendix C.2 `\label{th-ncvx-proof}`)**:
Under Assumptions 1–5 (`NoiseAssumption`, `PerturbationAssumption`, `LocalLossAssumption`,
`ObjectiveSmoothnessAssumption`, `StepSizeAssumption`, `ChannelModelAssumption`, and
`RoundIndependenceAssumption`), the gradient norm vanishes almost surely:
$\lim_{k \to \infty} \|\nabla F(\theta_k)\| = 0$ almost surely. -/
theorem gradient_norm_tendsto_zero_ae [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ)
    (hstep : StepSizeAssumption α γ) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ ‖gradient F (θ k ω)‖) atTop (nhds 0) := by
  have hadapt := zoflIterate_stronglyAdapted hloss hind hiter
  have hg_L2_all := gradientEstimate_memLp_two hnoise hpert hloss hchan hind hiter
  have hg_sq_all := integral_gradientEstimate_norm_sq_le hnoise hpert hloss hchan hind hiter
  have he_md := stochasticError_isMartingaleDifference hadapt.2
    fun j ↦ (hg_L2_all j).integrable one_le_two
  have he_L2 := stochasticError_memLp_two (ℱ := ℱ) hg_L2_all
  have he_sq : ∀ k, ∫ ω,
      ‖stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω‖ ^ 2 ∂P ≤
      gradNormSqBound N β₂ C σ_h σ_n :=
    fun k ↦ stochasticError_integral_norm_sq_le hadapt.2 hg_L2_all hg_sq_all k
  have hc₂_nn : 0 ≤ gradNormSqBound N β₂ C σ_h σ_n := by
    rw [gradNormSqBound_def]
    have hβ₂ := hpert.2.1; have hC := hloss.1; have hσ := hchan.1; have hσn := hnoise.1
    positivity
  have hc₁_pos : 0 < estimatorScale β₁ K_hh σ_h := by
    rw [estimatorScale_def]
    have hσ := hchan.1; have hK := hchan.2.1; have hβ₁ := hpert.1
    positivity
  have hc₃_nn : 0 ≤ sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n :=
    (sharpBiasNormConst_pos hchan.1 hchan.2.1 hpert.1 hpert.2.1 hsmooth.1).le
  have hsum_ae := summable_weighted_grad_norm_sq_ae hnoise hpert hloss hsmooth hchan hind hiter
    hstep
  have herr_ae := weightedError_cauchy_and_bdd_ae hc₂_nn he_md he_L2 he_sq hstep.2.2.2.2.2.2
  have hce_all : ∀ᵐ ω ∂P, ∀ k : ℕ,
      (P[gradientEstimate f σ_h γ h n sData Φ θ k | ℱ k]) ω =
        (estimatorScale β₁ K_hh σ_h * γ k) •
          (gradient F (θ k ω) + estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω) := by
    rw [ae_all_iff]
    exact fun k ↦ condExp_gradientEstimate_eq hnoise hpert hloss hsmooth hchan hind hiter k
      (hstep.2.1 k).ne'
  have hbias_all : ∀ᵐ ω ∂P, ∀ k : ℕ,
      ‖estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω‖ ≤
        sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n * γ k := by
    rw [ae_all_iff]
    intro k
    filter_upwards [estimatorBias_norm_le_ae hnoise hpert hloss hsmooth hchan hind hiter k
      (hstep.2.1 k).ne'] with ω hω
    rwa [abs_of_pos (hstep.2.1 k)] at hω
  filter_upwards [hsum_ae, herr_ae, hce_all, hbias_all] with ω hsum_ω ⟨hcauchy_ω, _⟩ hce_ω hbias_ω
  let x : ℕ → ℝ := fun k ↦ ‖gradient F (θ k ω)‖
  change Tendsto x atTop (nhds 0)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀_pos, hfreq₀⟩ := hnot
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have h_inf_ge : ∀ M : ℕ, ∃ m ≥ M, 2 * ε ≤ x m := by
    intro M
    obtain ⟨m, hmM, hxm⟩ := hfreq₀ M
    refine ⟨m, hmM, ?_⟩
    have hx_nn : 0 ≤ x m := norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx_nn] at hxm
    dsimp only [ε]
    linarith
  have h_inf_lt : ∀ M : ℕ, ∃ n ≥ M, x n < ε := by
    intro M
    by_contra hnone
    push Not at hnone
    have htail_sum : Summable (fun k : ℕ ↦ α (k + M) * γ (k + M)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hstep.1 _).le (hstep.2.1 _).le)
        (fun k ↦ ?_) ((summable_nat_add_iff M).mpr (hsum_ω.mul_left (ε ^ 2)⁻¹))
      have hxk : ε ≤ x (k + M) := hnone (k + M) (Nat.le_add_left M k)
      have hsq : ε ^ 2 ≤ x (k + M) ^ 2 := pow_le_pow_left₀ hε_pos.le hxk 2
      have hmul : α (k + M) * γ (k + M) * ε ^ 2 ≤
          α (k + M) * γ (k + M) * x (k + M) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (hstep.1 _).le (hstep.2.1 _).le)
      calc
        α (k + M) * γ (k + M) = (ε ^ 2)⁻¹ * (α (k + M) * γ (k + M) * ε ^ 2) := by
          field_simp [hε_pos.ne']
        _ ≤ (ε ^ 2)⁻¹ * (α (k + M) * γ (k + M) * x (k + M) ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
    exact hstep.2.2.2.2.1 ((summable_nat_add_iff M).mp htail_sum)
  let c₁ := estimatorScale β₁ K_hh σ_h
  let c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
  let L := (N : ℝ) * β₃
  have hβ₃_pos : 0 < β₃ := hsmooth.1
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hδ₁_pos : 0 < ε / (8 * (L + 1)) := by positivity
  obtain ⟨K₁, hK₁⟩ := hcauchy_ω (ε / (8 * (L + 1))) hδ₁_pos
  obtain ⟨K₂, hK₂_raw⟩ := Metric.tendsto_atTop.mp hstep.2.2.2.1 1 zero_lt_one
  have hK₂ : ∀ k ≥ K₂, γ k ≤ 1 := fun k hk ↦ by
    have h := hK₂_raw k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hstep.2.1 k)] at h
    linarith
  let fNN : ℕ → ℝ≥0 := fun k ↦
    ⟨α k * γ k * x k ^ 2, mul_nonneg (mul_nonneg (hstep.1 k).le (hstep.2.1 k).le) (sq_nonneg _)⟩
  have htail_nn : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, fNN (j + K)) atTop (nhds 0) :=
    NNReal.tendsto_sum_nat_add fNN
  have htail_real : Tendsto (fun K : ℕ ↦ ∑' j : ℕ, α (K + j) * γ (K + j) * x (K + j) ^ 2)
      atTop (nhds 0) := by
    have h := NNReal.tendsto_coe.mpr htail_nn
    refine h.congr fun K ↦ ?_
    have hshift : (∑' j : ℕ, fNN (j + K)) = ∑' j : ℕ, fNN (K + j) := by
      simp_rw [Nat.add_comm]
    rw [hshift, NNReal.coe_tsum]
    rfl
  let B_thresh : ℝ := min (ε ^ 2 / (4 * (L + 1) * (c₁ + 1)))
    (ε ^ 3 / (4 * (L + 1) * (c₁ * c₃ + 1)))
  have hB_pos : 0 < B_thresh := by
    dsimp only [B_thresh]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨K₃, hK₃_raw⟩ := Metric.tendsto_atTop.mp htail_real B_thresh hB_pos
  have hK₃ : ∀ K ≥ K₃, ∑' j : ℕ, α (K + j) * γ (K + j) * x (K + j) ^ 2 < B_thresh :=
    fun K hK ↦ by
      have h := hK₃_raw K hK
      have hnn : 0 ≤ ∑' j : ℕ, α (K + j) * γ (K + j) * x (K + j) ^ 2 :=
        tsum_nonneg fun j ↦
          mul_nonneg (mul_nonneg (hstep.1 _).le (hstep.2.1 _).le) (sq_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
      exact h
  let K₀ : ℕ := max K₁ (max K₂ K₃)
  have hK₀_1 : K₁ ≤ K₀ := le_max_left _ _
  have hK₀_2 : K₂ ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₀_3 : K₃ ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨m, hmK₀, hxm⟩ := h_inf_ge K₀
  obtain ⟨n₀, hn₀m, hxn₀⟩ := h_inf_lt (m + 1)
  let S_lt : Finset ℕ := (Finset.Icc (m + 1) n₀).filter (fun r ↦ x r < ε)
  have hS_lt_ne : S_lt.Nonempty :=
    ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn₀m, le_rfl⟩, hxn₀⟩⟩
  let n₁ : ℕ := S_lt.min' hS_lt_ne
  have hn₁_mem : n₁ ∈ S_lt := Finset.min'_mem S_lt hS_lt_ne
  have hn₁_bounds : m + 1 ≤ n₁ ∧ n₁ ≤ n₀ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁_mem).1
  have hxn₁ : x n₁ < ε := (Finset.mem_filter.mp hn₁_mem).2
  have h_ge_eps_m : ∀ k ∈ Finset.Ico m n₁, ε ≤ x k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rcases eq_or_lt_of_le hk.1 with rfl | hmk
    · linarith
    · by_contra hlt
      push Not at hlt
      have hk_mem : k ∈ S_lt :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmk, hk.2.le.trans hn₁_bounds.2⟩, hlt⟩
      exact absurd (Finset.min'_le S_lt k hk_mem) (not_le.mpr hk.2)
  let S_ge : Finset ℕ := (Finset.Ico m n₁).filter (fun r ↦ 2 * ε ≤ x r)
  have hS_ge_ne : S_ge.Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hxm⟩⟩
  let m₁ : ℕ := S_ge.max' hS_ge_ne
  have hm₁_mem : m₁ ∈ S_ge := Finset.max'_mem S_ge hS_ge_ne
  have hm₁_bounds : m ≤ m₁ ∧ m₁ < n₁ := Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁_mem).1
  have hxm₁ : 2 * ε ≤ x m₁ := (Finset.mem_filter.mp hm₁_mem).2
  have h_ge_eps : ∀ k ∈ Finset.Ico m₁ n₁, ε ≤ x k := fun k hk ↦
    h_ge_eps_m k (Finset.Ico_subset_Ico_left hm₁_bounds.1 hk)
  have hsum_block_le_tail :
      ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k ^ 2 ≤
        ∑' j : ℕ, α (K₀ + j) * γ (K₀ + j) * x (K₀ + j) ^ 2 := by
    have hsub : Finset.Ico m₁ n₁ ⊆ Finset.image (fun j ↦ K₀ + j) (Finset.range (n₁ - K₀)) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_image]
      refine ⟨k - K₀, Finset.mem_range.mpr (by omega), by omega⟩
    calc
      ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k ^ 2
        ≤ ∑ k ∈ Finset.image (fun j ↦ K₀ + j) (Finset.range (n₁ - K₀)),
            α k * γ k * x k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            mul_nonneg (mul_nonneg (hstep.1 k).le (hstep.2.1 k).le) (sq_nonneg _)
      _ = ∑ j ∈ Finset.range (n₁ - K₀), α (K₀ + j) * γ (K₀ + j) * x (K₀ + j) ^ 2 :=
          Finset.sum_image fun a _ b _ hab ↦ by omega
      _ ≤ ∑' j : ℕ, α (K₀ + j) * γ (K₀ + j) * x (K₀ + j) ^ 2 := by
          have hsumm_shift : Summable (fun j : ℕ ↦ α (K₀ + j) * γ (K₀ + j) * x (K₀ + j) ^ 2) :=
            ((summable_nat_add_iff K₀).mpr hsum_ω).congr fun j ↦ by simp [x, Nat.add_comm]
          exact hsumm_shift.sum_le_tsum (Finset.range (n₁ - K₀)) fun j _ ↦
            mul_nonneg (mul_nonneg (hstep.1 _).le (hstep.2.1 _).le) (sq_nonneg _)
  have htail_lt_B : ∑' j : ℕ, α (K₀ + j) * γ (K₀ + j) * x (K₀ + j) ^ 2 < B_thresh :=
    hK₃ K₀ hK₀_3
  have htel_θ :
      θ n₁ ω - θ m₁ ω =
        -(∑ k ∈ Finset.Ico m₁ n₁,
            α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω) -
          (∑ k ∈ Finset.Ico m₁ n₁,
            (c₁ * α k * γ k) •
              (gradient F (θ k ω) + estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω)) := by
    have hdiff_sum : θ n₁ ω - θ m₁ ω =
        ∑ k ∈ Finset.Ico m₁ n₁, (θ (k + 1) ω - θ k ω) :=
      (Finset.sum_Ico_sub (fun k ↦ θ k ω) hm₁_bounds.2.le).symm
    have hterm : ∀ k, θ (k + 1) ω - θ k ω =
        -(α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω) -
          (c₁ * α k * γ k) •
            (gradient F (θ k ω) + estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω) := by
      intro k
      have hg_eq : gradientEstimate f σ_h γ h n sData Φ θ k ω =
          stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω +
            (c₁ * γ k) •
              (gradient F (θ k ω) + estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω) := by
        rw [← hce_ω k]
        simp [stochasticError_apply]
      rw [hiter.2 k ω, hg_eq, smul_add, smul_smul]
      have hmul_assoc : α k * (c₁ * γ k) = c₁ * α k * γ k := by ring
      rw [hmul_assoc]
      abel
    rw [hdiff_sum]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h_err_bound :
      ‖∑ k ∈ Finset.Ico m₁ n₁,
          α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω‖ <
        ε / (4 * (L + 1)) := by
    have hK₁_m₁ : K₁ ≤ m₁ := hK₀_1.trans (hmK₀.trans hm₁_bounds.1)
    have hunion := Finset.sum_union
      (f := fun k ↦ α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω)
      (Finset.Ico_disjoint_Ico_consecutive K₁ m₁ n₁)
    rw [Finset.Ico_union_Ico_eq_Ico hK₁_m₁ hm₁_bounds.2.le] at hunion
    have hIco_n₁ : Finset.Ico K₁ n₁ = Finset.Icc K₁ (n₁ - 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have htail_n₁ :
        ‖∑ k ∈ Finset.Ico K₁ n₁,
            α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω‖ <
          ε / (8 * (L + 1)) := by
      rw [hIco_n₁]
      exact hK₁ (n₁ - 1) (by omega)
    have htail_m₁ :
        ‖∑ k ∈ Finset.Ico K₁ m₁,
            α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω‖ <
          ε / (8 * (L + 1)) := by
      rcases eq_or_lt_of_le hK₁_m₁ with rfl | hlt_m₁
      · simp [hδ₁_pos]
      · have hIco_m₁ : Finset.Ico K₁ m₁ = Finset.Icc K₁ (m₁ - 1) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hIco_m₁]
        exact hK₁ (m₁ - 1) (by omega)
    have hdiff_eq :
        ∑ k ∈ Finset.Ico m₁ n₁,
            α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω =
          (∑ k ∈ Finset.Ico K₁ n₁,
            α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω) -
          (∑ k ∈ Finset.Ico K₁ m₁,
            α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω) := by
      rw [hunion, add_sub_cancel_left]
    rw [hdiff_eq]
    have htri := norm_sub_le
      (∑ k ∈ Finset.Ico K₁ n₁,
        α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω)
      (∑ k ∈ Finset.Ico K₁ m₁,
        α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω)
    have hhalf : ε / (8 * (L + 1)) + ε / (8 * (L + 1)) = ε / (4 * (L + 1)) := by
      field_simp [(show L + 1 ≠ 0 by positivity)]
      ring
    linarith
  have h_grad_bound :
      c₁ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k < ε / (4 * (L + 1)) := by
    have hsum_le : ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k ≤
        ε⁻¹ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hxk : ε ≤ x k := h_ge_eps k hk
      have h1 : x k ≤ ε⁻¹ * x k ^ 2 := by
        have h2 : ε * x k ≤ x k * x k := mul_le_mul_of_nonneg_right hxk (norm_nonneg _)
        calc
          x k = ε⁻¹ * (ε * x k) := by field_simp [hε_pos.ne']
          _ ≤ ε⁻¹ * (x k * x k) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = ε⁻¹ * x k ^ 2 := by ring
      calc
        α k * γ k * x k ≤ α k * γ k * (ε⁻¹ * x k ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hstep.1 k).le (hstep.2.1 k).le)
        _ = ε⁻¹ * (α k * γ k * x k ^ 2) := by ring
    have hlt1 : ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k ^ 2 <
        ε ^ 2 / (4 * (L + 1) * (c₁ + 1)) :=
      (hsum_block_le_tail.trans_lt htail_lt_B).trans_le (min_le_left _ _)
    calc
      c₁ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k
        ≤ (c₁ + 1) * (ε⁻¹ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k ^ 2) := by
          refine mul_le_mul (by linarith) hsum_le ?_ (by positivity)
          exact Finset.sum_nonneg fun k _ ↦
            mul_nonneg (mul_nonneg (hstep.1 k).le (hstep.2.1 k).le) (norm_nonneg _)
      _ < (c₁ + 1) * (ε⁻¹ * (ε ^ 2 / (4 * (L + 1) * (c₁ + 1)))) := by
          exact mul_lt_mul_of_pos_left
            (mul_lt_mul_of_pos_left hlt1 (by positivity)) (by positivity)
      _ = ε / (4 * (L + 1)) := by
          field_simp [hε_pos.ne', (show (c₁ + 1) ≠ 0 by positivity),
            (show (L + 1) ≠ 0 by positivity)]
  have h_bias_bound :
      c₁ * c₃ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k ^ 2 < ε / (4 * (L + 1)) := by
    have hsum_le : ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k ^ 2 ≤
        (ε ^ 2)⁻¹ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_ge_K₂ : K₂ ≤ k :=
        hK₀_2.trans (hmK₀.trans (hm₁_bounds.1.trans (Finset.mem_Ico.mp hk).1))
      have hγ_le1 : γ k ≤ 1 := hK₂ k hk_ge_K₂
      have hxk : ε ≤ x k := h_ge_eps k hk
      have hsq : ε ^ 2 ≤ x k ^ 2 := pow_le_pow_left₀ hε_pos.le hxk 2
      have hγ_sq : γ k ^ 2 ≤ γ k := by nlinarith [hstep.2.1 k]
      calc
        α k * γ k ^ 2 ≤ α k * γ k :=
          mul_le_mul_of_nonneg_left hγ_sq (hstep.1 k).le
        _ = (ε ^ 2)⁻¹ * (α k * γ k * ε ^ 2) := by field_simp [hε_pos.ne']
        _ ≤ (ε ^ 2)⁻¹ * (α k * γ k * x k ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq (mul_nonneg (hstep.1 k).le (hstep.2.1 k).le))
            (by positivity)
    have hlt2 : ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k ^ 2 <
        ε ^ 3 / (4 * (L + 1) * (c₁ * c₃ + 1)) :=
      (hsum_block_le_tail.trans_lt htail_lt_B).trans_le (min_le_right _ _)
    calc
      c₁ * c₃ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k ^ 2
        ≤ (c₁ * c₃ + 1) * ((ε ^ 2)⁻¹ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k ^ 2) := by
          refine mul_le_mul (by linarith) hsum_le ?_ (by positivity)
          exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hstep.1 k).le (sq_nonneg _)
      _ < (c₁ * c₃ + 1) * ((ε ^ 2)⁻¹ * (ε ^ 3 / (4 * (L + 1) * (c₁ * c₃ + 1)))) := by
          exact mul_lt_mul_of_pos_left
            (mul_lt_mul_of_pos_left hlt2 (by positivity)) (by positivity)
      _ = ε / (4 * (L + 1)) := by
          field_simp [hε_pos.ne', (show (c₁ * c₃ + 1) ≠ 0 by positivity),
            (show (L + 1) ≠ 0 by positivity)]
  have h_drift_bound :
      ‖∑ k ∈ Finset.Ico m₁ n₁,
          (c₁ * α k * γ k) •
            (gradient F (θ k ω) + estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω)‖ ≤
        c₁ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k +
          c₁ * c₃ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k ^ 2 := by
    calc
      ‖∑ k ∈ Finset.Ico m₁ n₁,
            (c₁ * α k * γ k) •
              (gradient F (θ k ω) + estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω)‖
        ≤ ∑ k ∈ Finset.Ico m₁ n₁,
            ‖(c₁ * α k * γ k) •
              (gradient F (θ k ω) + estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico m₁ n₁,
            (c₁ * α k * γ k) * (x k + c₃ * γ k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hcoeff : 0 ≤ c₁ * α k * γ k := by
            have := hstep.1 k; have := hstep.2.1 k; positivity
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
          refine mul_le_mul_of_nonneg_left ?_ hcoeff
          exact (norm_add_le _ _).trans (add_le_add_right (hbias_ω k) (x k))
      _ = c₁ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k * x k +
            c₁ * c₃ * ∑ k ∈ Finset.Ico m₁ n₁, α k * γ k ^ 2 := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hθ_diff_lt : ‖θ m₁ ω - θ n₁ ω‖ < 3 * ε / (4 * (L + 1)) := by
    rw [norm_sub_rev, htel_θ]
    have htri := norm_sub_le
      (-(∑ k ∈ Finset.Ico m₁ n₁,
          α k • stochasticError P ℱ (gradientEstimate f σ_h γ h n sData Φ θ) k ω))
      (∑ k ∈ Finset.Ico m₁ n₁,
          (c₁ * α k * γ k) •
            (gradient F (θ k ω) + estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω))
    rw [norm_neg] at htri
    have hsum_eps : ε / (4 * (L + 1)) + (ε / (4 * (L + 1)) + ε / (4 * (L + 1))) =
        3 * ε / (4 * (L + 1)) := by ring
    linarith
  have hgrad_diff : ε < L * ‖θ m₁ ω - θ n₁ ω‖ := by
    have htri : x m₁ ≤ ‖gradient F (θ m₁ ω) - gradient F (θ n₁ ω)‖ + x n₁ := by
      dsimp only [x]
      have heq : gradient F (θ m₁ ω) =
          (gradient F (θ m₁ ω) - gradient F (θ n₁ ω)) + gradient F (θ n₁ ω) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    have hlip := globalObjective_gradient_lipschitz hsmooth (θ m₁ ω) (θ n₁ ω)
    dsimp only [L]
    linarith
  have hL_lt : L * ‖θ m₁ ω - θ n₁ ω‖ < ε := by
    calc
      L * ‖θ m₁ ω - θ n₁ ω‖ ≤ (L + 1) * ‖θ m₁ ω - θ n₁ ω‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (3 * ε / (4 * (L + 1))) :=
        mul_lt_mul_of_pos_left hθ_diff_lt (by linarith)
      _ = 3 * ε / 4 := by field_simp [(show L + 1 ≠ 0 by positivity)]
      _ < ε := by linarith
  linarith

end AlmostSureConvergence

/-! ### Theorem 2: Nonconvex Convergence Rate $O(K^{-(1/3 - \epsilon)})$ -/

section ConvergenceRate

variable {N d : ℕ} {S Ω : Type*} [MeasurableSpace S] {mΩ : MeasurableSpace Ω}

private lemma sum_rpow_neg_le_of_one_lt {p : ℝ} (hp : 1 < p) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (1 + (k : ℝ)) ^ (-p) ≤ p / (p - 1) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h1p_ne : (1 - p) ≠ 0 := by linarith
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (1 + (k : ℝ)) ^ (-p) ≤
        ((k : ℝ) ^ (1 - p) - ((k : ℝ) + 1) ^ (1 - p)) / (p - 1) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    let lhsFn : ℝ → ℝ := fun t ↦ (1 + (k : ℝ)) ^ (-p) * (t - (k : ℝ))
    let rhsFn : ℝ → ℝ := fun t ↦ (t ^ (1 - p) - (k : ℝ) ^ (1 - p)) / (1 - p)
    have hlhs_deriv : ∀ t : ℝ, HasDerivAt lhsFn ((1 + (k : ℝ)) ^ (-p)) t := by
      intro t
      have hd := ((hasDerivAt_id t).sub_const (k : ℝ)).const_mul ((1 + (k : ℝ)) ^ (-p))
      simpa [lhsFn] using hd
    have hrhs_deriv : ∀ t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), HasDerivAt rhsFn (t ^ (-p)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
      have hd := ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := 1 - p)).sub_const
        ((k : ℝ) ^ (1 - p))).div_const (1 - p)
      convert hd using 1
      have hexp : 1 - p - 1 = -p := by ring
      rw [hexp, mul_div_cancel_left₀ _ h1p_ne]
    have hle_b : lhsFn ((k : ℝ) + 1) ≤ rhsFn ((k : ℝ) + 1) :=
      image_le_of_deriv_right_le_deriv_boundary
        (fun t _ ↦ (hlhs_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hlhs_deriv t).hasDerivWithinAt)
        (by simp [lhsFn, rhsFn])
        (fun t ht ↦ (hrhs_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hrhs_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
          rw [Real.rpow_neg (by positivity), Real.rpow_neg ht_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos p)
            (Real.rpow_le_rpow ht_pos.le (by linarith [ht.2]) hp_pos.le))
        (Set.right_mem_Icc.mpr (by linarith : (k : ℝ) ≤ (k : ℝ) + 1))
    dsimp only [lhsFn, rhsFn] at hle_b
    have hmul1 : (1 + (k : ℝ)) ^ (-p) * ((k : ℝ) + 1 - (k : ℝ)) = (1 + (k : ℝ)) ^ (-p) := by ring
    have halg : (((k : ℝ) + 1) ^ (1 - p) - (k : ℝ) ^ (1 - p)) / (1 - p) =
        ((k : ℝ) ^ (1 - p) - ((k : ℝ) + 1) ^ (1 - p)) / (p - 1) := by
      field_simp [h1p_ne, hp1_pos.ne']
      ring
    linarith
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero, Real.one_rpow]
  have hsum_tail : ∑ k ∈ Finset.range K, (1 + ((k + 1 : ℕ) : ℝ)) ^ (-p) ≤
      (1 - ((K : ℝ) + 1) ^ (1 - p)) / (p - 1) := by
    calc
      ∑ k ∈ Finset.range K, (1 + ((k + 1 : ℕ) : ℝ)) ^ (-p)
        ≤ ∑ k ∈ Finset.range K,
            (((k + 1 : ℕ) : ℝ) ^ (1 - p) - (((k + 1 : ℕ) : ℝ) + 1) ^ (1 - p)) / (p - 1) :=
          Finset.sum_le_sum fun k _ ↦ hstep (k + 1) (by omega)
      _ = (∑ k ∈ Finset.range K,
            (((k + 1 : ℕ) : ℝ) ^ (1 - p) - ((k + 2 : ℕ) : ℝ) ^ (1 - p))) / (p - 1) := by
          rw [← Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Nat.cast_add, Nat.cast_one, add_assoc]
          norm_num
      _ = (((1 : ℕ) : ℝ) ^ (1 - p) - ((K + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
          congr 1
          exact Finset.sum_range_sub' (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (1 - p)) K
      _ = (1 - ((K : ℝ) + 1) ^ (1 - p)) / (p - 1) := by
          push_cast; simp
  have hrem_nn : 0 ≤ ((K : ℝ) + 1) ^ (1 - p) := Real.rpow_nonneg (by positivity) _
  have hdiv_le : (1 - ((K : ℝ) + 1) ^ (1 - p)) / (p - 1) ≤ 1 / (p - 1) :=
    div_le_div_of_nonneg_right (by linarith) hp1_pos.le
  have h1_eq : (1 : ℝ) + 1 / (p - 1) = p / (p - 1) := by
    field_simp [hp1_pos.ne']
    ring
  linarith

private lemma sum_rpow_neg_ge_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (K : ℕ) :
    ((K : ℝ) + 2) ^ (1 - q) - 1 ≤
      (1 - q) * ∑ k ∈ Finset.range (K + 1), (1 + (k : ℝ)) ^ (-q) := by
  have h1q_pos : 0 < 1 - q := by linarith
  have hstep : ∀ k : ℕ,
      (((k : ℝ) + 2) ^ (1 - q) - ((k : ℝ) + 1) ^ (1 - q)) / (1 - q) ≤
        (1 + (k : ℝ)) ^ (-q) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let lhsFn : ℝ → ℝ := fun t ↦ (t ^ (1 - q) - ((k : ℝ) + 1) ^ (1 - q)) / (1 - q)
    let rhsFn : ℝ → ℝ := fun t ↦ (1 + (k : ℝ)) ^ (-q) * (t - ((k : ℝ) + 1))
    have hlhs_deriv : ∀ t ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2), HasDerivAt lhsFn (t ^ (-q)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
      have hd := ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := 1 - q)).sub_const
        (((k : ℝ) + 1) ^ (1 - q))).div_const (1 - q)
      convert hd using 1
      have hexp : 1 - q - 1 = -q := by ring
      rw [hexp, mul_div_cancel_left₀ _ h1q_pos.ne']
    have hrhs_deriv : ∀ t : ℝ, HasDerivAt rhsFn ((1 + (k : ℝ)) ^ (-q)) t := by
      intro t
      have hd := ((hasDerivAt_id t).sub_const ((k : ℝ) + 1)).const_mul ((1 + (k : ℝ)) ^ (-q))
      simpa [rhsFn] using hd
    have hle_b : lhsFn ((k : ℝ) + 2) ≤ rhsFn ((k : ℝ) + 2) :=
      image_le_of_deriv_right_le_deriv_boundary
        (fun t ht ↦ (hlhs_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hlhs_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
        (by simp [lhsFn, rhsFn])
        (fun t _ ↦ (hrhs_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hrhs_deriv t).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
          rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) q)
            (Real.rpow_le_rpow (by positivity) (by linarith [ht.1]) hq0.le))
        (Set.right_mem_Icc.mpr (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2))
    dsimp only [lhsFn, rhsFn] at hle_b
    have hmul1 : (1 + (k : ℝ)) ^ (-q) * ((k : ℝ) + 2 - ((k : ℝ) + 1)) = (1 + (k : ℝ)) ^ (-q) := by
      ring
    linarith
  have hsum_ge :
      (((K : ℝ) + 2) ^ (1 - q) - 1) / (1 - q) ≤
        ∑ k ∈ Finset.range (K + 1), (1 + (k : ℝ)) ^ (-q) := by
    have htel := Finset.sum_range_sub (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (1 - q)) (K + 1)
    have htel_eq :
        (∑ k ∈ Finset.range (K + 1),
            (((k : ℝ) + 2) ^ (1 - q) - ((k : ℝ) + 1) ^ (1 - q))) / (1 - q) =
          (((K : ℝ) + 2) ^ (1 - q) - 1) / (1 - q) := by
      congr 1
      have hcast :
          (∑ k ∈ Finset.range (K + 1),
              (((k : ℝ) + 2) ^ (1 - q) - ((k : ℝ) + 1) ^ (1 - q))) =
            ∑ k ∈ Finset.range (K + 1),
              (((k + 1 + 1 : ℕ) : ℝ) ^ (1 - q) - ((k + 1 : ℕ) : ℝ) ^ (1 - q)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Nat.cast_add, Nat.cast_one, add_assoc]
        norm_num
      rw [hcast, htel]
      simp only [Nat.cast_add, Nat.cast_one, zero_add, Real.one_rpow, add_assoc]
      norm_num
    calc
      (((K : ℝ) + 2) ^ (1 - q) - 1) / (1 - q)
        = (∑ k ∈ Finset.range (K + 1),
            (((k : ℝ) + 2) ^ (1 - q) - ((k : ℝ) + 1) ^ (1 - q))) / (1 - q) := htel_eq.symm
      _ = ∑ k ∈ Finset.range (K + 1),
            (((k : ℝ) + 2) ^ (1 - q) - ((k : ℝ) + 1) ^ (1 - q)) / (1 - q) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ k ∈ Finset.range (K + 1), (1 + (k : ℝ)) ^ (-q) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
  exact ((div_le_iff₀ h1q_pos).mp hsum_ge).trans_eq (mul_comm _ _)

/-- **Expected gradient-energy bound (Appendix C.3 eq. `(16)`)**:
Taking expectations in `condExp_suboptimalityGap_le` and summing from $k = 0$ to $K$ yields
$\sum_{k=0}^K \alpha_k \gamma_k \mathbb{E}[\|\nabla F(\theta_k)\|^2] \le
\frac{2}{c_1}\mathbb{E}[\delta_0] + (c_3^{\sharp})^2 \sum_{k=0}^K \alpha_k \gamma_k^3 +
\frac{L c_2}{c_1} \sum_{k=0}^K \alpha_k^2$. -/
theorem expected_weighted_grad_norm_sq_sum_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ)
    (hα_pos : ∀ k, 0 < α k) (hγ_pos : ∀ k, 0 < γ k) (K : ℕ) :
    let c₁ := estimatorScale β₁ K_hh σ_h
    let c₂ := gradNormSqBound N β₂ C σ_h σ_n
    let c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
    let L := (N : ℝ) * β₃
    ∑ k ∈ Finset.range (K + 1),
        α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P ≤
      (2 / c₁) * ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
        c₃ ^ 2 * ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 +
        (L * c₂ / c₁) * ∑ k ∈ Finset.range (K + 1), α k ^ 2 := by
  dsimp only
  set c₁ := estimatorScale β₁ K_hh σ_h
  set c₂ := gradNormSqBound N β₂ C σ_h σ_n
  set c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
  set L := (N : ℝ) * β₃
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]; rw [estimatorScale_def]
    have hσ := hchan.1; have hK := hchan.2.1; have hβ₁ := hpert.1
    positivity
  have hstep_int : ∀ k : ℕ,
      (c₁ * α k * γ k / 2) * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P ≤
        ∫ ω, suboptimalityGap F θ θStar k ω ∂P -
          ∫ ω, suboptimalityGap F θ θStar (k + 1) ω ∂P +
          c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2 +
          L * c₂ * α k ^ 2 / 2 := by
    intro k
    have hL2_k := suboptimalityGap_and_grad_norm_sq_integrable hloss hsmooth hind hiter k
    have hL2_succ :=
      suboptimalityGap_and_grad_norm_sq_integrable hloss hsmooth hind hiter (k + 1)
    have hce := condExp_suboptimalityGap_le hnoise hpert hloss hsmooth hchan hind hiter k
      (hα_pos k) (hγ_pos k)
    let f1 : Ω → ℝ := fun ω ↦
      suboptimalityGap F θ θStar k ω - (c₁ * α k * γ k / 2) * ‖gradient F (θ k ω)‖ ^ 2
    let f2 : Ω → ℝ := fun _ ↦ c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2
    let f3 : Ω → ℝ := fun _ ↦ L * c₂ * α k ^ 2 / 2
    have hf1_int : Integrable f1 P := hL2_k.1.sub (hL2_k.2.2.const_mul _)
    have hrhs_int : Integrable (f1 + f2 + f3) P :=
      (hf1_int.add (integrable_const _)).add (integrable_const _)
    have hmono := integral_mono_ae integrable_condExp hrhs_int hce
    rw [integral_condExp (ℱ.le k)] at hmono
    have hrhs_eq : ∫ ω, (f1 + f2 + f3) ω ∂P =
        ∫ ω, suboptimalityGap F θ θStar k ω ∂P -
          (c₁ * α k * γ k / 2) * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P +
          (c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2) +
          (L * c₂ * α k ^ 2 / 2) := by
      have hadd1 := integral_add (hf1_int.add (integrable_const (μ := P)
        (c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2))) (integrable_const (μ := P) (L * c₂ * α k ^ 2 / 2))
      have hadd2 : ∫ ω, (f1 + f2) ω ∂P = ∫ ω, f1 ω ∂P + ∫ ω, f2 ω ∂P :=
        integral_add hf1_int (integrable_const _)
      have hf1_eq : ∫ ω, f1 ω ∂P =
          ∫ ω, suboptimalityGap F θ θStar k ω ∂P -
            (c₁ * α k * γ k / 2) * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P := by
        dsimp only [f1]
        rw [integral_sub hL2_k.1 (hL2_k.2.2.const_mul _), integral_const_mul]
      have hf2_eq : ∫ ω, f2 ω ∂P = c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2 := by
        dsimp only [f2]; rw [integral_const, probReal_univ, one_smul]
      have hf3_eq : ∫ ω, f3 ω ∂P = L * c₂ * α k ^ 2 / 2 := by
        dsimp only [f3]; rw [integral_const, probReal_univ, one_smul]
      calc
        ∫ ω, (f1 + f2 + f3) ω ∂P
          = ∫ ω, (f1 + f2) ω ∂P + ∫ ω, f3 ω ∂P := hadd1
        _ = (∫ ω, f1 ω ∂P + ∫ ω, f2 ω ∂P) + ∫ ω, f3 ω ∂P :=
              congrArg (· + ∫ ω, f3 ω ∂P) hadd2
        _ = ∫ ω, suboptimalityGap F θ θStar k ω ∂P -
              (c₁ * α k * γ k / 2) * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P +
              (c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2) +
              (L * c₂ * α k ^ 2 / 2) := by rw [hf1_eq, hf2_eq, hf3_eq]
    linarith
  have hsum : (c₁ / 2) * ∑ k ∈ Finset.range (K + 1),
      α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P ≤
      ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
        (c₁ * c₃ ^ 2 / 2) * ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 +
        (L * c₂ / 2) * ∑ k ∈ Finset.range (K + 1), α k ^ 2 := by
    have htel := Finset.sum_range_sub'
      (fun k : ℕ ↦ ∫ ω, suboptimalityGap F θ θStar k ω ∂P) (K + 1)
    have hδ_succ_nn : 0 ≤ ∫ ω, suboptimalityGap F θ θStar (K + 1) ω ∂P :=
      integral_nonneg fun ω ↦ by
        simp only [suboptimalityGap_apply]
        exact sub_nonneg.mpr (hsmooth.2.2.2.2 (Set.mem_univ (θ (K + 1) ω)))
    have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (K + 1)) ↦ hstep_int k
    have hlhs_eq :
        ∑ k ∈ Finset.range (K + 1),
            (c₁ * α k * γ k / 2) * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P =
          (c₁ / 2) * ∑ k ∈ Finset.range (K + 1),
            α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs_sum :
        ∑ k ∈ Finset.range (K + 1),
            (∫ ω, suboptimalityGap F θ θStar k ω ∂P -
              ∫ ω, suboptimalityGap F θ θStar (k + 1) ω ∂P +
              c₁ * c₃ ^ 2 * α k * γ k ^ 3 / 2 +
              L * c₂ * α k ^ 2 / 2) =
          (∫ ω, suboptimalityGap F θ θStar 0 ω ∂P -
              ∫ ω, suboptimalityGap F θ θStar (K + 1) ω ∂P) +
            (c₁ * c₃ ^ 2 / 2) * ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 +
            (L * c₂ / 2) * ∑ k ∈ Finset.range (K + 1), α k ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, htel, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 / c₁ by positivity)
  have hl : (2 / c₁) * ((c₁ / 2) * ∑ k ∈ Finset.range (K + 1),
      α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P) =
      ∑ k ∈ Finset.range (K + 1), α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P := by
    field_simp [hc₁_pos.ne']
  have hr : (2 / c₁) * (∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
        (c₁ * c₃ ^ 2 / 2) * ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 +
        (L * c₂ / 2) * ∑ k ∈ Finset.range (K + 1), α k ^ 2) =
      (2 / c₁) * ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
        c₃ ^ 2 * ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 +
        (L * c₂ / c₁) * ∑ k ∈ Finset.range (K + 1), α k ^ 2 := by
    field_simp [hc₁_pos.ne']
  linarith

/-- **Explicit nonconvex rate bound (Appendix C.3 eq. `(17)` `\label{sth}` and Theorem 2
`\label{th-ncvx-rate}`, eq. `(4)` `\label{cv-rate}`)**:
For power-law step sizes $\alpha_k = \alpha_0 (1 + k)^{-\upsilon_1}$ and
$\gamma_k = \gamma_0 (1 + k)^{-\upsilon_2}$ with $\upsilon_1 = 1/2 + \epsilon/2$ and
$\upsilon_2 = 1/6 + \epsilon/2$ ($0 < \epsilon < 1/3$), the weighted average of
$\mathbb{E}[\|\nabla F(\theta_k)\|^2]$ satisfies
$\frac{\sum_{k=0}^K \alpha_k \gamma_k \mathbb{E}[\|\nabla F(\theta_k)\|^2]}
{\sum_{k=0}^K \alpha_k \gamma_k} \le \frac{A (1/3 - \epsilon)}{(K + 2)^{1/3 - \epsilon} - 1}$. -/
theorem weighted_expected_grad_norm_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ α₀ γ₀ ε : ℝ}
    {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 3)
    (hiter : IsZoflIterate f σ_h
      (fun k : ℕ ↦ α₀ * (1 + (k : ℝ)) ^ (-(1 / 2 + ε / 2)))
      (fun k : ℕ ↦ γ₀ * (1 + (k : ℝ)) ^ (-(1 / 6 + ε / 2))) h n sData Φ θInit θ)
    (K : ℕ) :
    let α : ℕ → ℝ := fun k ↦ α₀ * (1 + (k : ℝ)) ^ (-(1 / 2 + ε / 2))
    let γ : ℕ → ℝ := fun k ↦ γ₀ * (1 + (k : ℝ)) ^ (-(1 / 6 + ε / 2))
    let c₁ := estimatorScale β₁ K_hh σ_h
    let c₂ := gradNormSqBound N β₂ C σ_h σ_n
    let c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
    let L := (N : ℝ) * β₃
    let υ₁ : ℝ := 1 / 2 + ε / 2
    let υ₂ : ℝ := 1 / 6 + ε / 2
    let A : ℝ :=
      (2 / (c₁ * α₀ * γ₀)) * ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
        c₃ ^ 2 * γ₀ ^ 2 * ((υ₁ + 3 * υ₂) / (υ₁ + 3 * υ₂ - 1)) +
        (L * c₂ * α₀ / (c₁ * γ₀)) * ((2 * υ₁) / (2 * υ₁ - 1))
    (∑ k ∈ Finset.range (K + 1), α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P) /
        (∑ k ∈ Finset.range (K + 1), α k * γ k) ≤
      A * (1 / 3 - ε) / (((K : ℝ) + 2) ^ (1 / 3 - ε) - 1) := by
  dsimp only
  set υ₁ : ℝ := 1 / 2 + ε / 2
  set υ₂ : ℝ := 1 / 6 + ε / 2
  let α : ℕ → ℝ := fun k ↦ α₀ * (1 + (k : ℝ)) ^ (-υ₁)
  let γ : ℕ → ℝ := fun k ↦ γ₀ * (1 + (k : ℝ)) ^ (-υ₂)
  set c₁ := estimatorScale β₁ K_hh σ_h
  set c₂ := gradNormSqBound N β₂ C σ_h σ_n
  set c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
  set L := (N : ℝ) * β₃
  have hβ₃_pos : 0 < β₃ := hsmooth.1
  have hα_pos : ∀ k, 0 < α k := fun k ↦
    mul_pos hα₀ (Real.rpow_pos_of_pos (by positivity) _)
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦
    mul_pos hγ₀ (Real.rpow_pos_of_pos (by positivity) _)
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]; rw [estimatorScale_def]
    have hσ := hchan.1; have hK := hchan.2.1; have hβ₁ := hpert.1
    positivity
  have hc₂_nn : 0 ≤ c₂ := by
    dsimp only [c₂]; rw [gradNormSqBound_def]
    have hβ₂ := hpert.2.1; have hC := hloss.1; have hσ := hchan.1; have hσn := hnoise.1
    positivity
  have hsum_αγ3 : ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 ≤
      α₀ * γ₀ ^ 3 * ((υ₁ + 3 * υ₂) / (υ₁ + 3 * υ₂ - 1)) := by
    have heq : ∑ k ∈ Finset.range (K + 1), α k * γ k ^ 3 =
        (α₀ * γ₀ ^ 3) * ∑ k ∈ Finset.range (K + 1), (1 + (k : ℝ)) ^ (-(υ₁ + 3 * υ₂)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      have hp3 : ((1 + (k : ℝ)) ^ (-υ₂)) ^ 3 = (1 + (k : ℝ)) ^ (-(3 * υ₂)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
        congr 1; push_cast; ring
      have hadd : (1 + (k : ℝ)) ^ (-υ₁) * (1 + (k : ℝ)) ^ (-(3 * υ₂)) =
          (1 + (k : ℝ)) ^ (-(υ₁ + 3 * υ₂)) := by
        rw [← Real.rpow_add hb]
        congr 1; ring
      dsimp only [α, γ]
      calc
        α₀ * (1 + (k : ℝ)) ^ (-υ₁) * (γ₀ * (1 + (k : ℝ)) ^ (-υ₂)) ^ 3
          = (α₀ * γ₀ ^ 3) * ((1 + (k : ℝ)) ^ (-υ₁) * ((1 + (k : ℝ)) ^ (-υ₂)) ^ 3) := by ring
        _ = (α₀ * γ₀ ^ 3) * (1 + (k : ℝ)) ^ (-(υ₁ + 3 * υ₂)) := by rw [hp3, hadd]
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (sum_rpow_neg_le_of_one_lt (by dsimp only [υ₁, υ₂]; linarith) K) (by positivity)
  have hsum_α2 : ∑ k ∈ Finset.range (K + 1), α k ^ 2 ≤
      α₀ ^ 2 * ((2 * υ₁) / (2 * υ₁ - 1)) := by
    have heq : ∑ k ∈ Finset.range (K + 1), α k ^ 2 =
        α₀ ^ 2 * ∑ k ∈ Finset.range (K + 1), (1 + (k : ℝ)) ^ (-(2 * υ₁)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      have hp2 : ((1 + (k : ℝ)) ^ (-υ₁)) ^ 2 = (1 + (k : ℝ)) ^ (-(2 * υ₁)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
        congr 1; push_cast; ring
      dsimp only [α]
      rw [mul_pow, hp2]
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (sum_rpow_neg_le_of_one_lt (by dsimp only [υ₁]; linarith) K) (sq_nonneg α₀)
  have hsum_αγ_ge :
      (α₀ * γ₀ / (1 / 3 - ε)) * (((K : ℝ) + 2) ^ (1 / 3 - ε) - 1) ≤
        ∑ k ∈ Finset.range (K + 1), α k * γ k := by
    have hq_eq : 1 - (υ₁ + υ₂) = 1 / 3 - ε := by dsimp only [υ₁, υ₂]; ring
    have hq_pos : 0 < υ₁ + υ₂ := by dsimp only [υ₁, υ₂]; linarith
    have hq_lt1 : υ₁ + υ₂ < 1 := by dsimp only [υ₁, υ₂]; linarith
    have heq : ∑ k ∈ Finset.range (K + 1), α k * γ k =
        (α₀ * γ₀) * ∑ k ∈ Finset.range (K + 1), (1 + (k : ℝ)) ^ (-(υ₁ + υ₂)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      have hadd : (1 + (k : ℝ)) ^ (-υ₁) * (1 + (k : ℝ)) ^ (-υ₂) =
          (1 + (k : ℝ)) ^ (-(υ₁ + υ₂)) := by
        rw [← Real.rpow_add hb]
        congr 1; ring
      dsimp only [α, γ]
      calc
        α₀ * (1 + (k : ℝ)) ^ (-υ₁) * (γ₀ * (1 + (k : ℝ)) ^ (-υ₂))
          = (α₀ * γ₀) * ((1 + (k : ℝ)) ^ (-υ₁) * (1 + (k : ℝ)) ^ (-υ₂)) := by ring
        _ = (α₀ * γ₀) * (1 + (k : ℝ)) ^ (-(υ₁ + υ₂)) := by rw [hadd]
    have hlow := sum_rpow_neg_ge_of_lt_one hq_pos hq_lt1 K
    rw [hq_eq] at hlow
    have h13_pos : (0 : ℝ) < 1 / 3 - ε := by linarith
    have hlow' : (((K : ℝ) + 2) ^ (1 / 3 - ε) - 1) / (1 / 3 - ε) ≤
        ∑ k ∈ Finset.range (K + 1), (1 + (k : ℝ)) ^ (-(υ₁ + υ₂)) :=
      (div_le_iff₀ h13_pos).mpr (hlow.trans_eq (mul_comm _ _))
    rw [heq]
    calc
      (α₀ * γ₀ / (1 / 3 - ε)) * (((K : ℝ) + 2) ^ (1 / 3 - ε) - 1)
        = (α₀ * γ₀) * ((((K : ℝ) + 2) ^ (1 / 3 - ε) - 1) / (1 / 3 - ε)) := by ring
      _ ≤ (α₀ * γ₀) * ∑ k ∈ Finset.range (K + 1), (1 + (k : ℝ)) ^ (-(υ₁ + υ₂)) :=
          mul_le_mul_of_nonneg_left hlow' (by positivity)
  have hden_pos : 0 < ∑ k ∈ Finset.range (K + 1), α k * γ k :=
    Finset.sum_pos (fun k _ ↦ mul_pos (hα_pos k) (hγ_pos k))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
  have hK2_gt1 : (1 : ℝ) < ((K : ℝ) + 2) ^ (1 / 3 - ε) :=
    Real.one_lt_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by linarith)
  have hK2_sub_pos : 0 < ((K : ℝ) + 2) ^ (1 / 3 - ε) - 1 := by linarith
  have hnum_le :
      ∑ k ∈ Finset.range (K + 1), α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P ≤
        (α₀ * γ₀) *
          ((2 / (c₁ * α₀ * γ₀)) * ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
            c₃ ^ 2 * γ₀ ^ 2 * ((υ₁ + 3 * υ₂) / (υ₁ + 3 * υ₂ - 1)) +
            (L * c₂ * α₀ / (c₁ * γ₀)) * ((2 * υ₁) / (2 * υ₁ - 1))) := by
    have hmain := expected_weighted_grad_norm_sq_sum_le hnoise hpert hloss hsmooth hchan hind
      hiter hα_pos hγ_pos K
    dsimp only at hmain
    have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
    have h1 := mul_le_mul_of_nonneg_left hsum_αγ3 (sq_nonneg c₃)
    have h2 := mul_le_mul_of_nonneg_left hsum_α2 (show (0 : ℝ) ≤ L * c₂ / c₁ by positivity)
    have halg :
        (2 / c₁) * ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
          c₃ ^ 2 * (α₀ * γ₀ ^ 3 * ((υ₁ + 3 * υ₂) / (υ₁ + 3 * υ₂ - 1))) +
          (L * c₂ / c₁) * (α₀ ^ 2 * ((2 * υ₁) / (2 * υ₁ - 1))) =
        (α₀ * γ₀) *
          ((2 / (c₁ * α₀ * γ₀)) * ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
            c₃ ^ 2 * γ₀ ^ 2 * ((υ₁ + 3 * υ₂) / (υ₁ + 3 * υ₂ - 1)) +
            (L * c₂ * α₀ / (c₁ * γ₀)) * ((2 * υ₁) / (2 * υ₁ - 1))) := by
      field_simp [hc₁_pos.ne', hα₀.ne', hγ₀.ne']
    linarith
  set A : ℝ :=
    (2 / (c₁ * α₀ * γ₀)) * ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
      c₃ ^ 2 * γ₀ ^ 2 * ((υ₁ + 3 * υ₂) / (υ₁ + 3 * υ₂ - 1)) +
      (L * c₂ * α₀ / (c₁ * γ₀)) * ((2 * υ₁) / (2 * υ₁ - 1))
  have hA_nn : 0 ≤ A := by
    have hnum_nn : 0 ≤ ∑ k ∈ Finset.range (K + 1),
        α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hα_pos k).le (hγ_pos k).le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hprod_nn : 0 ≤ (α₀ * γ₀) * A := le_trans hnum_nn hnum_le
    exact nonneg_of_mul_nonneg_right hprod_nn (mul_pos hα₀ hγ₀)
  calc
    (∑ k ∈ Finset.range (K + 1), α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P) /
          (∑ k ∈ Finset.range (K + 1), α k * γ k)
      ≤ ((α₀ * γ₀) * A) / ((α₀ * γ₀ / (1 / 3 - ε)) * (((K : ℝ) + 2) ^ (1 / 3 - ε) - 1)) :=
        div_le_div₀ (mul_nonneg (mul_pos hα₀ hγ₀).le hA_nn) hnum_le
          (mul_pos (div_pos (mul_pos hα₀ hγ₀) (by linarith)) hK2_sub_pos) hsum_αγ_ge
    _ = A * (1 / 3 - ε) / (((K : ℝ) + 2) ^ (1 / 3 - ε) - 1) := by
        field_simp [hα₀.ne', hγ₀.ne', (show (1 / 3 - ε) ≠ 0 by linarith), hK2_sub_pos.ne']

/-- **Theorem 2 (`\label{th-ncvx-rate}`, eq. `(4)` `\label{cv-rate}` — Big-$O$ rate)**:
Under the hypotheses of `weighted_expected_grad_norm_sq_le`, the weighted average expected squared
gradient norm is $O(K^{-(1/3 - \epsilon)})$ as $K \to \infty$. -/
theorem weighted_expected_grad_norm_sq_isBigO {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ α₀ γ₀ ε : ℝ}
    {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 3)
    (hiter : IsZoflIterate f σ_h
      (fun k : ℕ ↦ α₀ * (1 + (k : ℝ)) ^ (-(1 / 2 + ε / 2)))
      (fun k : ℕ ↦ γ₀ * (1 + (k : ℝ)) ^ (-(1 / 6 + ε / 2))) h n sData Φ θInit θ) :
    (fun K : ℕ ↦
      (∑ k ∈ Finset.range (K + 1),
          (α₀ * (1 + (k : ℝ)) ^ (-(1 / 2 + ε / 2))) *
            (γ₀ * (1 + (k : ℝ)) ^ (-(1 / 6 + ε / 2))) *
            ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P) /
        (∑ k ∈ Finset.range (K + 1),
          (α₀ * (1 + (k : ℝ)) ^ (-(1 / 2 + ε / 2))) *
            (γ₀ * (1 + (k : ℝ)) ^ (-(1 / 6 + ε / 2)))))
      =O[atTop] (fun K : ℕ ↦ ((K : ℝ)) ^ (-(1 / 3 - ε))) := by
  let α : ℕ → ℝ := fun k ↦ α₀ * (1 + (k : ℝ)) ^ (-(1 / 2 + ε / 2))
  let γ : ℕ → ℝ := fun k ↦ γ₀ * (1 + (k : ℝ)) ^ (-(1 / 6 + ε / 2))
  let c₁ := estimatorScale β₁ K_hh σ_h
  let c₂ := gradNormSqBound N β₂ C σ_h σ_n
  let c₃ := sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n
  let L := (N : ℝ) * β₃
  let υ₁ : ℝ := 1 / 2 + ε / 2
  let υ₂ : ℝ := 1 / 6 + ε / 2
  let A : ℝ :=
    (2 / (c₁ * α₀ * γ₀)) * ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
      c₃ ^ 2 * γ₀ ^ 2 * ((υ₁ + 3 * υ₂) / (υ₁ + 3 * υ₂ - 1)) +
      (L * c₂ * α₀ / (c₁ * γ₀)) * ((2 * υ₁) / (2 * υ₁ - 1))
  have h13_pos : (0 : ℝ) < 1 / 3 - ε := by linarith
  have h13_lt1 : 1 / 3 - ε < 1 := by linarith
  have hK₀_ev : ∀ᶠ K : ℕ in atTop,
      (1 : ℝ) ≤ (K : ℝ) ∧ 2 ≤ ((K : ℝ) + 2) ^ (1 / 3 - ε) := by
    have htend : Tendsto (fun K : ℕ ↦ ((K : ℝ) + 2) ^ (1 / 3 - ε)) atTop atTop :=
      (tendsto_rpow_atTop h13_pos).comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1, htend.eventually_ge_atTop 2] with K hK1 hK2
    exact ⟨Nat.one_le_cast.mpr hK1, hK2⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (A * (1 / 3 - ε)), ?_⟩
  filter_upwards [hK₀_ev] with K ⟨hK1, hK2⟩
  have hbound := weighted_expected_grad_norm_sq_le hnoise hpert hloss hsmooth hchan hind
    hα₀ hγ₀ hε_pos hε_lt hiter K
  dsimp only at hbound
  have hnum_nn : 0 ≤
      (∑ k ∈ Finset.range (K + 1), α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P) /
        (∑ k ∈ Finset.range (K + 1), α k * γ k) := by
    refine div_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (mul_nonneg (mul_pos hα₀ (Real.rpow_pos_of_pos (by positivity) _)).le
          (mul_pos hγ₀ (Real.rpow_pos_of_pos (by positivity) _)).le)
        (integral_nonneg fun _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_pos hα₀ (Real.rpow_pos_of_pos (by positivity) _)).le
          (mul_pos hγ₀ (Real.rpow_pos_of_pos (by positivity) _)).le)
  have hA_nn : 0 ≤ A * (1 / 3 - ε) := by
    have hden_pos : 0 < ((K : ℝ) + 2) ^ (1 / 3 - ε) - 1 := by linarith
    exact nonneg_of_mul_nonneg_left (hnum_nn.trans hbound) (inv_pos.mpr hden_pos)
  have hsub_ge : (1 / 2 : ℝ) * ((K : ℝ) + 2) ^ (1 / 3 - ε) ≤
      ((K : ℝ) + 2) ^ (1 / 3 - ε) - 1 := by linarith
  have hpow_ge : (K : ℝ) ^ (1 / 3 - ε) ≤ ((K : ℝ) + 2) ^ (1 / 3 - ε) :=
    Real.rpow_le_rpow (by linarith) (by linarith) h13_pos.le
  have hK_pow_pos : 0 < (K : ℝ) ^ (1 / 3 - ε) := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_eq_abs, abs_of_nonneg hnum_nn, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_neg (by linarith)]
  calc
    (∑ k ∈ Finset.range (K + 1), α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P) /
          (∑ k ∈ Finset.range (K + 1), α k * γ k)
      ≤ A * (1 / 3 - ε) / (((K : ℝ) + 2) ^ (1 / 3 - ε) - 1) := hbound
    _ ≤ A * (1 / 3 - ε) / ((1 / 2 : ℝ) * (K : ℝ) ^ (1 / 3 - ε)) :=
        div_le_div_of_nonneg_left hA_nn (by positivity) (by linarith)
    _ = 2 * (A * (1 / 3 - ε)) * ((K : ℝ) ^ (1 / 3 - ε))⁻¹ := by ring

/-- **Counterexample to printed Appendix C.3 eq. `(16)`**:
Constructs a genuine 1P-ZOFL system satisfying every standing assumption (`N = 1, d = 1`,
`σ_h = K_hh = 1`, `σ_n = 0`, `β₁ = β₂ = 1`, `C = 1`, `β₃ = 10000`, $f_1(\theta, s) =
\sin(100\theta)$, $\theta_0 = 0$, $\alpha_0 = 1/100$, $\gamma_0 = 1/10$) for which at $K = 0$
the printed RHS of eq. `(16)` with $c_3$ instead of $c_3^2$ (note `biasNormConst` and
`sharpBiasNormConst` agree here since $\sigma_h = 1$) evaluates to strictly less than the LHS
$\alpha_0 \gamma_0 \mathbb{E}[\|\nabla F(\theta_0)\|^2] = 10$. -/
theorem appendix_c3_eq16_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ)
      (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → Unit → ℝ) (D : Fin 1 → Measure Unit)
      (Fᵢ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ) (θStar : EuclideanSpace ℝ (Fin 1))
      (α γ : ℕ → ℝ) (h n : Fin 1 → ℕ → Ω → ℝ) (sData : Fin 1 → ℕ → Ω → Unit)
      (Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (θInit : Ω → EuclideanSpace ℝ (Fin 1)),
      NoiseAssumption P n 0 ∧
      PerturbationAssumption P Φ 1 1 ∧
      LocalLossAssumption f D Fᵢ 1 ∧
      ObjectiveSmoothnessAssumption Fᵢ F θStar 10000 ∧
      StepSizeAssumption α γ ∧
      ChannelModelAssumption P h 1 1 ∧
      RoundIndependenceAssumption P ℱ D h n sData Φ θInit ∧
      IsZoflIterate f 1 α γ h n sData Φ θInit θ ∧
      MemLp θInit 2 P ∧
      let c₁ := estimatorScale 1 1 1
      let c₂ := gradNormSqBound 1 1 1 1 0
      let c₃ := sharpBiasNormConst 1 1 1 10000 1 1 0
      let L := (1 : ℝ) * 10000
      (2 / c₁) * ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P +
          c₃ * ∑ k ∈ Finset.range 1, α k * γ k ^ 3 +
          (L * c₂ / c₁) * ∑ k ∈ Finset.range 1, α k ^ 2 <
        ∑ k ∈ Finset.range 1, α k * γ k * ∫ ω, ‖gradient F (θ k ω)‖ ^ 2 ∂P := by
  let φ : ℝ → ℝ := fun x ↦ Real.sin (100 * x)
  have hφ_bdd : ∀ x, |φ x| ≤ 1 := fun x ↦ Real.abs_sin_le_one (100 * x)
  have hφ_lip : LipschitzWith 100 φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h1 := Real.lipschitzWith_sin.dist_le_mul (100 * x) (100 * y)
    simp only [φ, Real.dist_eq, NNReal.coe_one, one_mul, NNReal.coe_ofNat] at h1 ⊢
    rw [show 100 * x - 100 * y = 100 * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 100)] at h1
    exact h1
  have hφ_c2 : ContDiff ℝ 2 φ := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hderiv_φ : deriv φ = fun x ↦ 100 * Real.cos (100 * x) := by
    ext z
    have hz : HasDerivAt (fun t : ℝ ↦ 100 * t) 100 z := by
      simpa using (hasDerivAt_id z).const_mul (100 : ℝ)
    exact (((Real.hasDerivAt_sin (100 * z)).comp z hz).congr_deriv (by ring)).deriv
  have hφ_d2 : ∀ x, |deriv (deriv φ) x| ≤ 10000 := fun x ↦ by
    have hd2 : deriv (deriv φ) x = -(10000 * Real.sin (100 * x)) := by
      rw [hderiv_φ]
      have hx : HasDerivAt (fun t : ℝ ↦ 100 * t) 100 x := by
        simpa using (hasDerivAt_id x).const_mul (100 : ℝ)
      exact ((((Real.hasDerivAt_cos (100 * x)).comp x hx).const_mul 100).congr_deriv
        (by ring)).deriv
    rw [hd2, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10000)]
    linarith [Real.abs_sin_le_one (100 * x)]
  have hφ_min : ∀ x, φ (-(Real.pi / 200)) ≤ φ x := fun x ↦ by
    have harg : 100 * -(Real.pi / 200) = -(Real.pi / 2) := by ring
    simp only [φ, harg, Real.sin_neg, Real.sin_pi_div_two]
    exact Real.neg_one_le_sin (100 * x)
  obtain ⟨Ω, mΩ, P, _, ℱ, f, D, Fᵢ, F, θStar, α, γ, h, n, sData, Φ, θ, θInit,
    hnoise, hpert, hloss, hsmooth, hstep, hchan, hind, hiter,
    _, ⟨hα0, hγ0⟩, _, _, hθ0_val, hδ0_eq, hgrad0_eq, _, _, _⟩ :=
    exists_oneDevice_zofl_system φ (-(Real.pi / 200)) 0 1 10000 1 1 (1 / 100) (1 / 10) 100
      zero_lt_one (by norm_num) zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      hφ_bdd hφ_lip hφ_c2 hφ_d2 hφ_min
  have hθ₀_const : θInit = fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ (0 : ℝ) := by
    ext ω j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have h0 := congrFun hiter.1 ω
    simpa [h0] using hθ0_val ω
  have hθ₀ : MemLp θInit 2 P := by
    rw [hθ₀_const]
    exact memLp_const _
  have hpert1 : PerturbationAssumption P Φ 1 1 := by simpa using hpert
  have hchan1 : ChannelModelAssumption P h 1 1 := by simpa using hchan
  refine ⟨Ω, mΩ, P, inferInstance, ℱ, f, D, Fᵢ, F, θStar, α, γ, h, n, sData, Φ, θ, θInit,
    hnoise, hpert1, hloss, hsmooth, hstep, hchan1, hind, hiter, hθ₀, ?_⟩
  dsimp only
  simp only [Finset.range_one, Finset.sum_singleton]
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hs0 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hgrad_vec : ∀ ω, gradient F (θ 0 ω) = (100 : ℝ) • e0 := fun ω ↦ by
    have hθ_eq : θ 0 ω = (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 0 := by
      ext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [hθ0_val ω]
    rw [hθ_eq, hgrad0_eq, hderiv_φ]
    dsimp only
    rw [mul_zero, Real.cos_zero, mul_one]
    ext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [hs0]
  have hgrad_sq : ∀ ω, ‖gradient F (θ 0 ω)‖ ^ 2 = 10000 := fun ω ↦ by
    rw [hgrad_vec ω, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    norm_num
  have hint_grad : ∫ ω, ‖gradient F (θ 0 ω)‖ ^ 2 ∂P = 10000 := by
    simp_rw [hgrad_sq]
    rw [integral_const, probReal_univ, one_smul]
  have hδ0_val : ∫ ω, suboptimalityGap F θ θStar 0 ω ∂P = 1 := by
    rw [hδ0_eq, integral_const, probReal_univ, one_smul]
    have harg : 100 * -(Real.pi / 200) = -(Real.pi / 2) := by ring
    simp only [φ, mul_zero, Real.sin_zero, harg, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have hc₁_eq : estimatorScale 1 1 1 = 1 := by rw [estimatorScale_def]; ring
  have hc₂_eq : gradNormSqBound 1 1 1 1 0 = 1 := by rw [gradNormSqBound_def]; ring
  have hpi_gt : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hsqrt_lt : Real.sqrt (2 / Real.pi) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]
    exact hpi_gt
  have hc₃_eq : sharpBiasNormConst 1 1 1 10000 1 1 0 = 40000 * Real.sqrt (2 / Real.pi) := by
    rw [sharpBiasNormConst_def]
    have h0 : (1 : ℝ) ^ 4 - 1 ^ 2 = 0 := by norm_num
    rw [h0, Real.sqrt_zero]
    push_cast
    ring
  rw [hδ0_val, hint_grad, hc₁_eq, hc₂_eq, hc₃_eq, hα0, hγ0]
  nlinarith

end ConvergenceRate

end Papers.arxiv_2401_17460
