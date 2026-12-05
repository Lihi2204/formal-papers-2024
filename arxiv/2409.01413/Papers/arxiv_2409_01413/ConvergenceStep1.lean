module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.DriftTheorem

import Papers.arxiv_2409_01413.ConvergenceAzuma

/-!
# Almost-Sure Subspace Gradient Liminf Convergence (Theorem 4, Step 1)

This module formalizes Step 1 of Theorem 4 (`\eqref{eq:limconv}`) in Section 4 of
Bergamaschi–Cristofari–Kungurtsev–Rinaldi (`arXiv:2409.01413`) in
Lean with standard axioms:

- **Step 1 (Unconditional liminf convergence)**:
  `Papers.arxiv_2409_01413.ae_frequently_norm_subspaceProj_gradient_lt` and
  `Papers.arxiv_2409_01413.ae_liminf_norm_subspaceProj_gradient_eq_zero` establish unconditionally
  from Theorem 3 and the conditional Azuma–Hoeffding / first
  Borel–Cantelli bound (`Papers.arxiv_2409_01413.ae_frequently_sum_ge_of_condExp_ge`) that
  almost surely $\liminf_{k \to \infty} \|[\nabla f(X_k)]_{I_k}\| = 0$.

## Source correspondence

Corresponds to `main_rev_coap.tex` (`arXiv:2409.01413`), Section 4,
Theorem 4 Step 1 (lines 1049–1057).
-/

public section

namespace Papers.arxiv_2409_01413

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### 1. Step 1: Conditional Azuma–Hoeffding lower tail and unconditional liminf convergence -/

section Step1

private def shiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : TwoStageFiltration mΩ) (K₁ : ℕ) : Filtration ℕ mΩ where
  seq m := F.start (K₁ + m)
  mono' _ _ hij := F.start.mono (Nat.add_le_add_left hij K₁)
  le' m := F.start.le (K₁ + m)

private lemma ae_frequently_joint_accuracy_half {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : TwoStageFiltration mΩ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)}
    {α θ β εf κf' κg : ℝ}
    (hProb : HasProbabilisticSubspaceAccuracy μ F f X G Δ I F0 Fs α θ β εf κf' κg)
    (hβ0 : 0 ≤ β) (hprob_half : 1 / 2 < θ * β) (K₁ : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ T : ℕ in atTop,
      (1 / 2 : ℝ) * (T : ℝ) <
        ∑ m ∈ Finset.range T,
          ({ω' | IsSubspaceFirstOrderAccurate κf' κg (Δ (K₁ + m) ω') (I (K₁ + m) ω')
              f (X (K₁ + m) ω') (G (K₁ + m) ω')} ∩
            {ω' | IsFuncEstimateAccurate εf (Δ (K₁ + m) ω') f (X (K₁ + m) ω')
              (subspaceClippedTrialPoint α (Δ (K₁ + m) ω') (I (K₁ + m) ω')
                (X (K₁ + m) ω') (G (K₁ + m) ω'))
              (F0 (K₁ + m) ω') (Fs (K₁ + m) ω')}).indicator (fun _ ↦ (1 : ℝ)) ω := by
  let A : ℕ → Set Ω := fun k ↦
    {ω | IsSubspaceFirstOrderAccurate κf' κg (Δ k ω) (I k ω) f (X k ω) (G k ω)}
  let B : ℕ → Set Ω := fun k ↦
    {ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
      (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)}
  let ℱ := shiftedFiltration F K₁
  have hAB_m : ∀ m : ℕ, MeasurableSet[ℱ (m + 1)] (A (K₁ + m) ∩ B (K₁ + m)) := fun m ↦ by
    obtain ⟨hAm, hBm, -, -⟩ :=
      (hasProbabilisticSubspaceAccuracy_def μ F f X G Δ I F0 Fs α θ β εf κf' κg).mp hProb
        (K₁ + m)
    have hAm' : MeasurableSet[F.start (K₁ + (m + 1))] (A (K₁ + m)) := by
      simpa only [Nat.add_assoc] using F.mid_le_succ (K₁ + m) _ hAm
    have hBm' : MeasurableSet[F.start (K₁ + (m + 1))] (B (K₁ + m)) := by
      simpa only [Nat.add_assoc] using hBm
    exact hAm'.inter hBm'
  have hge : ∀ m : ℕ, (fun _ ↦ θ * β) ≤ᵐ[μ]
      μ[(A (K₁ + m) ∩ B (K₁ + m)).indicator (fun _ ↦ (1 : ℝ)) | ℱ m] := fun m ↦ by
    obtain ⟨hAm, hBm, hA_prob, hB_prob⟩ :=
      (hasProbabilisticSubspaceAccuracy_def μ F f X G Δ I F0 Fs α θ β εf κf' κg).mp hProb
        (K₁ + m)
    exact condExp_inter_indicator_ge F (K₁ + m) hAm hBm hβ0 hA_prob hB_prob
  exact ae_frequently_sum_ge_of_condExp_ge ℱ hprob_half hAB_m hge

/-- **Theorem 4, Step 1 (frequent small projected gradient)**: under the hypotheses of Theorem 3
(`ae_summable_sq_radius_of_subspaceAccuracy`), almost surely
$\inf_{k \ge K_0} \|[\nabla f(X_k)]_{I_k}\| = 0$ (equivalently, $\forall \varepsilon > 0,
\forall K_0,\, \exists k \ge K_0,\, \|[\nabla f(X_k)]_{I_k}\| < \varepsilon$). -/
theorem ae_frequently_norm_subspaceProj_gradient_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (F : TwoStageFiltration mΩ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ L θ β εf κf' κg : ℝ}
    (hAlg : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂)
    (hSmooth : HasBoundedSmoothTrajectory L f X δmax)
    (hProb : HasProbabilisticSubspaceAccuracy μ F f X G Δ I F0 Fs α θ β εf κf' κg)
    (hκg : 0 ≤ κg)
    (hεf_lt : εf < η₁ * η₂ / 2) (hη₂_ge : 2 * κf' ≤ η₂)
    (hα_ge : 1 - η₁ ≤ (2 * εf + κf') * α)
    (hθ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ θ) (hθ1 : θ ≤ 1)
    (hβ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ β) (hβ1 : β ≤ 1) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ K₀ : ℕ,
      ∃ k ≥ K₀, ‖subspaceProj (I k ω) (gradient f (X k ω))‖ < ε := by
  have hΔ_tend : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Δ k ω) atTop (𝓝 0) :=
    (ae_summable_sq_radius_of_subspaceAccuracy F hAlg hSmooth hProb hκg hεf_lt hη₂_ge
      hα_ge hθ_ge hθ1 hβ_ge hβ1).2.1
  have hα := hAlg.alpha_pos
  have hγ := hAlg.gamma_gt_one
  have hδmax := hAlg.deltaMax_pos
  have hη₁_lt := hAlg.eta1_lt_one
  have hη₂ := hAlg.eta2_pos
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_inv_le : γ⁻¹ ≤ γ := (inv_le_one_of_one_le₀ hγ.le).trans hγ.le
  obtain ⟨θ₀, ⟨hθ0_pos, -⟩, hθ₀_eq, hθ₀_prop⟩ :=
    exists_prob_thresholds (κf' := κf') hSmooth.L_pos hα hγ hη₂ hκg hεf_lt
  rw [← hθ₀_eq] at hθ_ge hβ_ge
  have hβ_pos : 0 < β := lt_of_lt_of_le hθ0_pos hβ_ge
  obtain ⟨hprob_half, -⟩ := hθ₀_prop θ β hθ_ge hθ1 hβ_ge hβ1
  have hζ_pos : 0 < driftZeta η₁ η₂ εf κf' κg := driftZeta_pos hη₂ hκg
  let ζ := driftZeta η₁ η₂ εf κf' κg
  let A : ℕ → Set Ω := fun k ↦
    {ω | IsSubspaceFirstOrderAccurate κf' κg (Δ k ω) (I k ω) f (X k ω) (G k ω)}
  let B : ℕ → Set Ω := fun k ↦
    {ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
      (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)}
  have hall : ∀ᵐ ω ∂μ, ∀ K₁ : ℕ, ∀ᶠ T : ℕ in atTop,
      (1 / 2 : ℝ) * (T : ℝ) <
        ∑ m ∈ Finset.range T, (A (K₁ + m) ∩ B (K₁ + m)).indicator (fun _ ↦ (1 : ℝ)) ω :=
    ae_all_iff.mpr fun K₁ ↦ ae_frequently_joint_accuracy_half F hProb hβ_pos.le hprob_half K₁
  filter_upwards [hΔ_tend, hall] with ω hΔω hfreqω
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, K₀, hK₀⟩ := hnot
  let η : ℝ := min (ε / ζ) (δmax / γ)
  have hη : 0 < η := lt_min (div_pos hε hζ_pos) (div_pos hδmax hγ_pos)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hΔω η hη
  let K₁ : ℕ := max K₀ K₂
  have hΔ_small : ∀ k ≥ K₁, Δ k ω ≤ η := fun k hk ↦ by
    have hd := hK₂ k (le_trans (le_max_right K₀ K₂) hk)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hAlg.delta_pos k ω)] at hd
    exact hd.le
  have hLarge : ∀ k ≥ K₁, ζ * Δ k ω ≤ ‖subspaceProj (I k ω) (gradient f (X k ω))‖ :=
    fun k hk ↦ by
      have h1 : Δ k ω ≤ ε / ζ := (hΔ_small k hk).trans (min_le_left _ _)
      have h2 : ζ * Δ k ω ≤ ε := by
        have hm := mul_le_mul_of_nonneg_left h1 hζ_pos.le
        have hid : ζ * (ε / ζ) = ε := mul_div_cancel₀ ε hζ_pos.ne'
        linarith
      exact h2.trans (hK₀ k (le_trans (le_max_left K₀ K₂) hk))
  have hγΔ_le : ∀ k ≥ K₁, γ * Δ k ω ≤ δmax := fun k hk ↦ by
    have h1 : Δ k ω ≤ δmax / γ := (hΔ_small k hk).trans (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left h1 hγ_pos.le
    have hid : γ * (δmax / γ) = δmax := mul_div_cancel₀ δmax hγ_pos.ne'
    linarith
  have hΔ_good : ∀ k ≥ K₁, ω ∈ A k ∩ B k → Δ (k + 1) ω = γ * Δ k ω :=
    fun k hk ⟨hAω, hBω⟩ ↦ by
      obtain ⟨hLit, -⟩ := subspaceClippedTrialPoint_accepted_of_large_grad hα
        (hAlg.delta_pos k ω) hη₁_lt hη₂ hκg hα_ge
        (hAlg.inactive_subset k ω) hAω hBω (hLarge k hk)
      have htrue : Acc k ω = true := (hAlg.acc_iff k ω).mpr hLit
      rw [hAlg.delta_succ k ω, htrue, nextRadius_true, min_eq_left (hγΔ_le k hk)]
  have hΔ_any : ∀ k ≥ K₁, γ⁻¹ * Δ k ω ≤ Δ (k + 1) ω := fun k hk ↦ by
    rw [hAlg.delta_succ k ω]
    cases hacc : Acc k ω
    · rw [nextRadius_false]
    · rw [nextRadius_true, min_eq_left (hγΔ_le k hk)]
      exact mul_le_mul_of_nonneg_right hγ_inv_le (hAlg.delta_pos k ω).le
  let s : ℕ → ℕ := fun T ↦
    ∑ m ∈ Finset.range T, if ω ∈ A (K₁ + m) ∩ B (K₁ + m) then 1 else 0
  have hs_le : ∀ T : ℕ, s T ≤ T := fun T ↦ by
    induction T with
    | zero => simp [s]
    | succ T ih =>
      dsimp only [s] at ih ⊢
      rw [Finset.sum_range_succ]
      split_ifs <;> omega
  have hs_cast : ∀ T : ℕ, (s T : ℝ) =
      ∑ m ∈ Finset.range T, (A (K₁ + m) ∩ B (K₁ + m)).indicator (fun _ ↦ (1 : ℝ)) ω :=
    fun T ↦ by
      dsimp only [s]
      push_cast
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : ω ∈ A (K₁ + m) ∩ B (K₁ + m) <;> simp [hm]
  have hpow_le : ∀ T : ℕ, γ ^ s T * γ⁻¹ ^ (T - s T) * Δ K₁ ω ≤ Δ (K₁ + T) ω := fun T ↦ by
    induction T with
    | zero => simp [s]
    | succ T ih =>
      have hk_ge : K₁ ≤ K₁ + T := Nat.le_add_right K₁ T
      have hle_T : s T ≤ T := hs_le T
      by_cases hm : ω ∈ A (K₁ + T) ∩ B (K₁ + T)
      · have hs_succ : s (T + 1) = s T + 1 := by
          dsimp only [s]; rw [Finset.sum_range_succ, ite_eq_left hm]
        have hf_succ : T + 1 - s (T + 1) = T - s T := by rw [hs_succ]; omega
        rw [hf_succ, hs_succ, ← Nat.add_assoc, hΔ_good (K₁ + T) hk_ge hm]
        calc γ ^ (s T + 1) * γ⁻¹ ^ (T - s T) * Δ K₁ ω
            = γ * (γ ^ s T * γ⁻¹ ^ (T - s T) * Δ K₁ ω) := by ring
          _ ≤ γ * Δ (K₁ + T) ω := mul_le_mul_of_nonneg_left ih hγ_pos.le
      · have hs_succ : s (T + 1) = s T := by
          dsimp only [s]; rw [Finset.sum_range_succ, ite_eq_right hm, add_zero]
        have hf_succ : T + 1 - s (T + 1) = (T - s T) + 1 := by rw [hs_succ]; omega
        rw [hf_succ, hs_succ, ← Nat.add_assoc]
        calc γ ^ s T * γ⁻¹ ^ ((T - s T) + 1) * Δ K₁ ω
            = γ⁻¹ * (γ ^ s T * γ⁻¹ ^ (T - s T) * Δ K₁ ω) := by ring
          _ ≤ γ⁻¹ * Δ (K₁ + T) ω :=
              mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hγ_pos.le)
          _ ≤ Δ (K₁ + T + 1) ω := hΔ_any (K₁ + T) hk_ge
  have hΔ_shift : Tendsto (fun T : ℕ ↦ Δ (K₁ + T) ω) atTop (𝓝 0) := by
    have hcomp : (fun T : ℕ ↦ Δ (K₁ + T) ω) = fun T : ℕ ↦ Δ (T + K₁) ω := by
      ext T; rw [Nat.add_comm]
    rw [hcomp]
    exact hΔω.comp (tendsto_add_atTop_nat K₁)
  have hev_lt : ∀ᶠ T : ℕ in atTop, Δ (K₁ + T) ω < Δ K₁ ω :=
    hΔ_shift.eventually (gt_mem_nhds (hAlg.delta_pos K₁ ω))
  obtain ⟨T, hTs, hΔT⟩ := ((hfreqω K₁).and hev_lt).exists
  rw [← hs_cast T] at hTs
  have hT_lt : T < 2 * s T := by
    have hreal : (T : ℝ) < ((2 * s T : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp hreal
  have hf_le_s : T - s T ≤ s T := by omega
  have hprod_ge : (1 : ℝ) ≤ γ ^ s T * γ⁻¹ ^ (T - s T) := by
    have hpow_split : γ ^ s T = γ ^ (T - s T) * γ ^ (s T - (T - s T)) := by
      have hs_split : s T = (T - s T) + (s T - (T - s T)) := by omega
      conv_lhs => rw [hs_split, pow_add]
    rw [hpow_split]
    have hinv_one : γ ^ (T - s T) * γ⁻¹ ^ (T - s T) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hγ_pos.ne', one_pow]
    calc (1 : ℝ) ≤ γ ^ (s T - (T - s T)) := one_le_pow₀ hγ.le
      _ = (γ ^ (T - s T) * γ⁻¹ ^ (T - s T)) * γ ^ (s T - (T - s T)) := by rw [hinv_one, one_mul]
      _ = γ ^ (T - s T) * γ ^ (s T - (T - s T)) * γ⁻¹ ^ (T - s T) := by ring
  have hcontr : Δ K₁ ω ≤ Δ (K₁ + T) ω :=
    (le_mul_of_one_le_left (hAlg.delta_pos K₁ ω).le hprod_ge).trans (hpow_le T)
  linarith

/-- **Theorem 4, Step 1 (liminf formulation)**: under the hypotheses of Theorem 3, almost surely
$\liminf_{k \to \infty} \|[\nabla f(X_k)]_{I_k}\| = 0$. -/
theorem ae_liminf_norm_subspaceProj_gradient_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (F : TwoStageFiltration mΩ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ L θ β εf κf' κg : ℝ}
    (hAlg : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂)
    (hSmooth : HasBoundedSmoothTrajectory L f X δmax)
    (hProb : HasProbabilisticSubspaceAccuracy μ F f X G Δ I F0 Fs α θ β εf κf' κg)
    (hκg : 0 ≤ κg)
    (hεf_lt : εf < η₁ * η₂ / 2) (hη₂_ge : 2 * κf' ≤ η₂)
    (hα_ge : 1 - η₁ ≤ (2 * εf + κf') * α)
    (hθ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ θ) (hθ1 : θ ≤ 1)
    (hβ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ β) (hβ1 : β ≤ 1) :
    ∀ᵐ ω ∂μ, Filter.liminf (fun k ↦ ‖subspaceProj (I k ω) (gradient f (X k ω))‖) atTop = 0 := by
  have hfreq := ae_frequently_norm_subspaceProj_gradient_lt F hAlg hSmooth hProb hκg
    hεf_lt hη₂_ge hα_ge hθ_ge hθ1 hβ_ge hβ1
  filter_upwards [hfreq] with ω hω
  let u : ℕ → ℝ := fun k ↦ ‖subspaceProj (I k ω) (gradient f (X k ω))‖
  have hu_bdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop u :=
    Filter.isBoundedUnder_of ⟨0, fun k ↦ show u k ≥ 0 from norm_nonneg _⟩
  have hu_cobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) atTop u :=
    (Filter.isBoundedUnder_of ⟨L, fun k ↦
      (norm_subspaceProj_le _ _).trans (hSmooth.norm_gradient_le hAlg.deltaMax_pos k ω)⟩
    ).isCoboundedUnder_ge
  have h0_le : 0 ≤ Filter.liminf u atTop :=
    Filter.le_liminf_of_le hu_cobdd_ge (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have h_le_eps : ∀ ε : ℝ, 0 < ε → Filter.liminf u atTop ≤ ε := fun ε hε ↦ by
    have hfr : ∃ᶠ k in atTop, u k ≤ ε := Filter.frequently_atTop.mpr fun K₀ ↦ by
      obtain ⟨k, hk, hlt⟩ := hω ε hε K₀
      exact ⟨k, hk, hlt.le⟩
    exact Filter.liminf_le_of_frequently_le hfr hu_bdd_ge
  by_contra hne
  have hpos : 0 < Filter.liminf u atTop := lt_of_le_of_ne h0_le (Ne.symm hne)
  have hle := h_le_eps (Filter.liminf u atTop / 2) (half_pos hpos)
  linarith

end Step1

end Papers.arxiv_2409_01413
