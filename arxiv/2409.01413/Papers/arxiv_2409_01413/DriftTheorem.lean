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

public import Papers.arxiv_2409_01413.DriftTheoremStep

/-!
# Lyapunov Supermartingale Drift and Radius Summability (Theorem 3)

This module proves Theorem 3 of
Bergamaschi–Cristofari–Kungurtsev–Rinaldi (`arXiv:2409.01413`) in Lean with standard axioms,
building on `DriftTheoremSetup` and `DriftTheoremStep` (both transitively re-exported).

## Main declarations

- **Theorem 3**:
  `Papers.arxiv_2409_01413.ae_summable_sq_radius_of_subspaceAccuracy`,
  `Papers.arxiv_2409_01413.ae_summable_sq_radius_of_firstOrderAccuracy`.

## Source correspondence

Corresponds to `main_rev_coap.tex` (`arXiv:2409.01413`), Section 4
(`\label{sec:convergence}`, lines 869–1039):
- Theorem 3 (`\label{thm:4.11_equivalent}`, lines 869–1039):
  `ae_summable_sq_radius_of_subspaceAccuracy` (including the Lyapunov drift bound on
  `\sum_k \delta_k^2` and large-gradient drift `\sum_{k : \|[\nabla f]_I\| \ge \zeta \delta_k}
  \|[\nabla f]_I\| \delta_k < \infty`) and `ae_summable_sq_radius_of_firstOrderAccuracy`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_01413

/-! ### Theorem 3: Lyapunov drift and radius summability -/

section Theorem3

private lemma subspacePIHT_condExp_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (F : TwoStageFiltration mΩ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ L θ β εf κf' κg fLow : ℝ}
    (hAlg : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂)
    (hSmooth : HasBoundedSmoothTrajectory L f X δmax)
    (hProb : HasProbabilisticSubspaceAccuracy μ F f X G Δ I F0 Fs α θ β εf κf' κg)
    (hκg : 0 ≤ κg)
    (hεf_lt : εf < η₁ * η₂ / 2) (hη₂_ge : 2 * κf' ≤ η₂)
    (hα_ge : 1 - η₁ ≤ (2 * εf + κf') * α)
    (hθ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ θ) (hθ1 : θ ≤ 1)
    (hβ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ β) (hβ1 : β ≤ 1)
    (hν_bnds :
      let ζ := driftZeta η₁ η₂ εf κf' κg
      let ν := driftNu α γ η₁ η₂ εf κf' κg
      let cAcc := η₁ * η₂ - 2 * εf
      let cA := min 1 (α * η₂) * (η₂ / 2)
      0 < ν ∧ ν < 1 ∧
        (1 - ν) * (γ ^ 2 - 1) ≤ (ν / 8) * ζ ∧
        -ν * cAcc + (1 - ν) * (γ ^ 2 - 1) ≤ -(1 - ν) * (1 - γ⁻¹ ^ 2) ∧
        -ν * cA + (1 - ν) * (γ ^ 2 - 1) ≤ -(1 - ν) * (1 - γ⁻¹ ^ 2))
    {V dMid dGood dBad D : ℕ → Ω → ℝ}
    (hV_eq : V = fun j ω ↦ shiftedLyapunov f fLow (driftNu α γ η₁ η₂ εf κf' κg) (X j ω) (Δ j ω))
    (hdM_eq : dMid = fun j ω ↦ (1 - driftNu α γ η₁ η₂ εf κf' κg) * (1 - γ⁻¹ ^ 2) * (Δ j ω) ^ 2)
    (hdG_eq : dGood = fun j ω ↦
      if driftZeta η₁ η₂ εf κf' κg * Δ j ω ≤ ‖subspaceProj (I j ω) (gradient f (X j ω))‖
      then (driftNu α γ η₁ η₂ εf κf' κg / 8) *
        ‖subspaceProj (I j ω) (gradient f (X j ω))‖ * Δ j ω
      else dMid j ω)
    (hdB_eq : dBad = fun j ω ↦
      (if driftZeta η₁ η₂ εf κf' κg * Δ j ω ≤ ‖subspaceProj (I j ω) (gradient f (X j ω))‖
      then driftNu α γ η₁ η₂ εf κf' κg * (1 + L / (2 * driftZeta η₁ η₂ εf κf' κg)) *
        ‖subspaceProj (I j ω) (gradient f (X j ω))‖ * Δ j ω
      else driftNu α γ η₁ η₂ εf κf' κg * (1 + L / (2 * driftZeta η₁ η₂ εf κf' κg)) *
        driftZeta η₁ η₂ εf κf' κg * (Δ j ω) ^ 2) + γ ^ 2 * dMid j ω)
    (hD_eq : D = fun j ω ↦ (1 / 2 : ℝ) * dMid j ω +
      if driftZeta η₁ η₂ εf κf' κg * Δ j ω ≤ ‖subspaceProj (I j ω) (gradient f (X j ω))‖
      then (driftNu α γ η₁ η₂ εf κf' κg / 128) *
        ‖subspaceProj (I j ω) (gradient f (X j ω))‖ * Δ j ω
      else 0)
    (hV_adp : StronglyAdapted F.start V) (hV_int : ∀ j, Integrable (V j) μ)
    (hdM_adp : StronglyAdapted F.start dMid) (hdG_adp : StronglyAdapted F.start dGood)
    (hdB_adp : StronglyAdapted F.start dBad)
    (hdM_int : ∀ j, Integrable (dMid j) μ) (hdG_int : ∀ j, Integrable (dGood j) μ)
    (hdB_int : ∀ j, Integrable (dBad j) μ)
    (hdM_nonneg : ∀ j ω, 0 ≤ dMid j ω) (hdB_nonneg : ∀ j ω, 0 ≤ dBad j ω)
    (hdM_le_hdG : ∀ j ω, dMid j ω ≤ dGood j ω) (k : ℕ) :
    μ[V (k + 1) | F.start k] ≤ᵐ[μ] fun ω ↦ V k ω - D k ω := by
  obtain ⟨hα, hγ, hδmax, hη₁, hη₁_lt, hη₂, _, _, _, _, _, _, _, _, _, hsub, hΔ_bnd,
    hAcc_iff, hX_next, hΔ_next⟩ := isAdaptedSubspacePIHT_iff.mp hAlg
  have hζ_pos : 0 < driftZeta η₁ η₂ εf κf' κg := driftZeta_pos hη₂ hκg
  set ζ := driftZeta η₁ η₂ εf κf' κg
  set ν := driftNu α γ η₁ η₂ εf κf' κg
  obtain ⟨hν0, hν1, hν_case1, hν_cAcc, hν_cA⟩ := hν_bnds
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_inv_sq_lt : γ⁻¹ ^ 2 < 1 :=
    pow_lt_one₀ (inv_pos.mpr hγ_pos).le (inv_lt_one_of_one_lt₀ hγ) (by norm_num)
  set CL := 1 + L / (2 * ζ)
  have hCL_pos : 0 < CL := add_pos zero_lt_one (div_pos hSmooth.L_pos (mul_pos two_pos hζ_pos))
  set Mp := 8 * CL + (ν * CL * ζ) / ((1 - ν) * (1 - γ⁻¹ ^ 2)) + γ ^ 2 + 1
  obtain ⟨θ₀, -, hθ₀_eq, hθ₀_prop⟩ :=
    exists_prob_thresholds (κf' := κf') hSmooth.L_pos hα hγ hη₂ hκg hεf_lt
  have hθ_78 : 7 / 8 ≤ θ := by
    have h := hθ_ge
    rw [driftThreshold_def] at h
    exact (le_max_left (7 / 8 : ℝ) _).trans h
  have hβ_78 : 7 / 8 ≤ β := by
    have h := hβ_ge
    rw [driftThreshold_def] at h
    exact (le_max_left (7 / 8 : ℝ) _).trans h
  rw [← hθ₀_eq] at hθ_ge hβ_ge
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ_78
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) hβ_78
  obtain ⟨hprob_half, hprob_Mp⟩ := hθ₀_prop θ β hθ_ge hθ1 hβ_ge hβ1
  have hprob_Mp' : (1 - θ) * (1 - β) * Mp ≤ 1 / 16 := by dsimp only [Mp, CL, ν, ζ]; exact hprob_Mp
  let A_k : Set Ω :=
    {ω | IsSubspaceFirstOrderAccurate κf' κg (Δ k ω) (I k ω) f (X k ω) (G k ω)}
  let B_k : Set Ω :=
    {ω | IsFuncEstimateAccurate εf (Δ k ω) f (X k ω)
      (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (F0 k ω) (Fs k ω)}
  obtain ⟨hAm, hBm, hA_prob, hB_prob⟩ :=
    (hasProbabilisticSubspaceAccuracy_def μ F f X G Δ I F0 Fs α θ β εf κf' κg).mp hProb k
  let W : Ω → ℝ := fun ω ↦ V (k + 1) ω - V k ω
  have hW_int : Integrable W μ := (hV_int (k + 1)).sub (hV_int k)
  have hW_eq : ∀ ω, W ω =
      lyapunovPotential f ν
        (nextIterate (X k ω)
          (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) (Acc k ω))
        (nextRadius γ δmax (Δ k ω) (Acc k ω)) -
      lyapunovPotential f ν (X k ω) (Δ k ω) := fun ω ↦ by
    dsimp only [W]; rw [hV_eq]; dsimp only
    rw [← hX_next k ω, ← hΔ_next k ω, shiftedLyapunov_sub_shiftedLyapunov]
  have hW_rej : ∀ ω, Acc k ω = false → W ω ≤ -dMid k ω := fun ω hfalse ↦ by
    rw [hW_eq ω, hfalse, lyapunovPotential_sub_of_rejected, hdM_eq]; exact le_of_eq (by ring)
  have hW_acc_of_dec : ∀ {ω : Ω} {c : ℝ}, Acc k ω = true →
      -ν * c + (1 - ν) * (γ ^ 2 - 1) ≤ -(1 - ν) * (1 - γ⁻¹ ^ 2) →
      f (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω)) - f (X k ω) ≤
        -c * (Δ k ω) ^ 2 →
      W ω ≤ -dMid k ω := fun {ω c} htrue hνc hdec ↦ by
    rw [hW_eq ω, htrue]
    have hpot := lyapunovPotential_sub_of_accepted f hν1.le hγ_pos.le (hΔ_bnd k ω).1.le hδmax.le
      (X k ω) (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω))
    have h1 := mul_le_mul_of_nonneg_left hdec hν0.le
    have h2 := mul_le_mul_of_nonneg_right hνc (sq_nonneg (Δ k ω))
    rw [hdM_eq]; dsimp only [ν] at h1 h2 ⊢; linarith only [hpot, h1, h2]
  have hW_acc_B : ∀ ω, Acc k ω = true → ω ∈ B_k → W ω ≤ -dMid k ω := fun ω htrue hBω ↦
    hW_acc_of_dec htrue hν_cAcc (objective_decrease_of_isAcceptedLiteral (hΔ_bnd k ω).1 hη₁ hη₂
      hεf_lt hBω ((hAcc_iff k ω).mp htrue)).2
  have hW_acc_A : ∀ ω, Acc k ω = true → ω ∈ A_k → W ω ≤ -dMid k ω := fun ω htrue hAω ↦
    hW_acc_of_dec htrue hν_cA (subspaceClippedTrialPoint_sub_le_of_accepted_accurate hα
      (hΔ_bnd k ω).1 hη₂ hη₂_ge (hsub k ω) hAω ((hAcc_iff k ω).mp htrue))
  have h_good : ∀ ω, ω ∈ A_k → ω ∈ B_k → W ω ≤ -dGood k ω := fun ω hAω hBω ↦ by
    by_cases hE : ζ * Δ k ω ≤ ‖subspaceProj (I k ω) (gradient f (X k ω))‖
    · obtain ⟨hLit, hdec_grad⟩ := subspaceClippedTrialPoint_accepted_of_large_grad hα
        (hΔ_bnd k ω).1 hη₁_lt hη₂ hκg hα_ge (hsub k ω) hAω hBω hE
      rw [hW_eq ω, (hAcc_iff k ω).mpr hLit]
      have hpot := lyapunovPotential_sub_of_accepted f hν1.le hγ_pos.le (hΔ_bnd k ω).1.le
        hδmax.le (X k ω) (subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω))
      have h1 := mul_le_mul_of_nonneg_left hdec_grad hν0.le
      have h2 : (1 - ν) * (γ ^ 2 - 1) * (Δ k ω) ^ 2 ≤
          (ν / 8) * ‖subspaceProj (I k ω) (gradient f (X k ω))‖ * Δ k ω := by
        calc (1 - ν) * (γ ^ 2 - 1) * (Δ k ω) ^ 2
            ≤ ((ν / 8) * ζ) * (Δ k ω) ^ 2 := mul_le_mul_of_nonneg_right hν_case1 (sq_nonneg _)
          _ = (ν / 8) * (ζ * Δ k ω) * Δ k ω := by ring
          _ ≤ (ν / 8) * ‖subspaceProj (I k ω) (gradient f (X k ω))‖ * Δ k ω :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hE (div_nonneg hν0.le (by norm_num)))
                (hΔ_bnd k ω).1.le
      rw [hdG_eq]; dsimp only
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hE hn)]; linarith only [hpot, h1, h2]
    · rw [hdG_eq]; dsimp only; rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hE)]
      cases hacc : Acc k ω
      · exact hW_rej ω hacc
      · exact hW_acc_B ω hacc hBω
  have h_mid₁ : ∀ ω, ω ∈ A_k → ω ∉ B_k → W ω ≤ -dMid k ω := fun ω hAω _ ↦ by
    cases hacc : Acc k ω
    · exact hW_rej ω hacc
    · exact hW_acc_A ω hacc hAω
  have h_mid₂ : ∀ ω, ω ∉ A_k → ω ∈ B_k → W ω ≤ -dMid k ω := fun ω _ hBω ↦ by
    cases hacc : Acc k ω
    · exact hW_rej ω hacc
    · exact hW_acc_B ω hacc hBω
  have h_bad : ∀ ω, ω ∉ A_k → ω ∉ B_k → W ω ≤ dBad k ω := fun ω _ _ ↦ by
    cases hacc : Acc k ω
    · exact (hW_rej ω hacc).trans (by linarith only [hdM_nonneg k ω, hdB_nonneg k ω])
    · rw [hW_eq ω, hacc, hdB_eq, hdM_eq]
      exact subspacePIHT_bad_accepted_le hα hγ_pos hSmooth hν0.le hν1.le hζ_pos rfl
        (hΔ_bnd k ω).1 (hΔ_bnd k ω).2 (hsub k ω)
  have hdrift := condExp_drift_four_event_le F k hAm hBm hβ_pos.le hβ1 hA_prob hB_prob
    hW_int (hdG_adp k) (hdM_adp k) (hdB_adp k) (hdG_int k) (hdM_int k) (hdB_int k)
    (hdM_nonneg k) (hdM_le_hdG k) (hdB_nonneg k) h_good h_mid₁ h_mid₂ h_bad
  have hce_sub : μ[W | F.start k] =ᵐ[μ] μ[V (k + 1) | F.start k] - μ[V k | F.start k] :=
    condExp_sub (hV_int (k + 1)) (hV_int k) (F.start k)
  have hce_self : μ[V k | F.start k] = V k :=
    condExp_of_stronglyMeasurable (F.start.le k) (hV_adp k) (hV_int k)
  filter_upwards [hdrift, hce_sub] with ω h1 h2
  rw [Pi.sub_apply, hce_self] at h2
  have hdMG_w : (1 - ν) * (1 - γ⁻¹ ^ 2) * (Δ k ω) ^ 2 ≤
      if ζ * Δ k ω ≤ ‖subspaceProj (I k ω) (gradient f (X k ω))‖
      then (ν / 8) * ‖subspaceProj (I k ω) (gradient f (X k ω))‖ * Δ k ω
      else (1 - ν) * (1 - γ⁻¹ ^ 2) * (Δ k ω) ^ 2 := by
    have h0 := hdM_le_hdG k ω
    rw [hdG_eq, hdM_eq] at h0
    dsimp only at h0
    exact h0
  have hpt := subspacePIHT_drift_pointwise_le hν0.le hν1 hζ_pos hCL_pos hγ_inv_sq_lt
    (hΔ_bnd k ω).1.le (norm_nonneg (subspaceProj (I k ω) (gradient f (X k ω))))
    hθ_pos.le hθ_78 hθ1 hβ_78 hβ1 hprob_half hprob_Mp' rfl hdMG_w
  have hD_bound :
      -(θ * β) * dGood k ω - (θ * (1 - β) + (1 - θ) * β) * dMid k ω +
        (1 - θ) * (1 - β) * dBad k ω ≤ -D k ω := by
    rw [hdG_eq, hdB_eq, hD_eq, hdM_eq]
    dsimp only
    exact hpt
  linarith only [h1, h2, hD_bound]

/-- **Theorem 3 (`\label{thm:4.11_equivalent}`, unified subspace form)**: under adapted
subspace-clipped PIHT (`IsAdaptedSubspacePIHT`), `HasBoundedSmoothTrajectory`, and probabilistic
subspace first-order accuracy (`HasProbabilisticSubspaceAccuracy`) with `εf < η₁ * η₂ / 2`,
`2 * κf' ≤ η₂`, `1 - η₁ ≤ (2 * εf + κf') * α`, and `θ, β ∈ [driftThreshold ..., 1]`,
almost surely both `∑ k, (Δ k ω) ^ 2 < ∞` (hence `Δ k ω → 0`) and the large-gradient drift
sum `∑ k, (if ζ * Δ k ω ≤ ‖P_{I_k} ∇f(X_k)‖ then ‖P_{I_k} ∇f(X_k)‖ * Δ k ω else 0)` converges.
-/
theorem ae_summable_sq_radius_of_subspaceAccuracy {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    (∀ᵐ ω ∂μ, Summable (fun k ↦ (Δ k ω) ^ 2)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ Δ k ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦
        if driftZeta η₁ η₂ εf κf' κg * Δ k ω ≤ ‖subspaceProj (I k ω) (gradient f (X k ω))‖
        then ‖subspaceProj (I k ω) (gradient f (X k ω))‖ * Δ k ω else 0)) := by
  have ⟨hα, hγ, hδmax, _, _, hη₂, hX_sm, _, hΔ_sm, hI_m, _, _, _, _, _, _, hΔ_bnd,
    _, _, _⟩ := isAdaptedSubspacePIHT_iff.mp hAlg
  have hζ_pos : 0 < driftZeta η₁ η₂ εf κf' κg := driftZeta_pos hη₂ hκg
  set ζ := driftZeta η₁ η₂ εf κf' κg
  set ν := driftNu α γ η₁ η₂ εf κf' κg
  have hν_bnds := driftNu_bounds (κf' := κf') hα hγ hη₂ hκg hεf_lt
  have ⟨hν0, hν1, hν_case1, _, _⟩ := hν_bnds
  have h1mν_pos : 0 < 1 - ν := sub_pos.mpr hν1
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_inv_sq_lt : γ⁻¹ ^ 2 < 1 :=
    pow_lt_one₀ (inv_pos.mpr hγ_pos).le (inv_lt_one_of_one_lt₀ hγ) (by norm_num)
  have hγ_inv_diff_pos : 0 < 1 - γ⁻¹ ^ 2 := sub_pos.mpr hγ_inv_sq_lt
  have hγ_sq_diff_le : 1 - γ⁻¹ ^ 2 ≤ γ ^ 2 - 1 := by
    have hsq : 0 ≤ (γ - γ⁻¹) ^ 2 := sq_nonneg (γ - γ⁻¹)
    have hid : (γ - γ⁻¹) ^ 2 = (γ ^ 2 - 1) - (1 - γ⁻¹ ^ 2) := by
      rw [sub_sq, mul_assoc, mul_inv_cancel₀ hγ_pos.ne']; ring
    linarith only [hsq, hid]
  set CL := 1 + L / (2 * ζ)
  have hL_pos : 0 < L := hSmooth.L_pos
  have hCL_pos : 0 < CL := add_pos zero_lt_one (div_pos hL_pos (mul_pos two_pos hζ_pos))
  obtain ⟨fBound, _hfBound0, hfBound⟩ := hSmooth.exists_bound
  let fLow : ℝ := -fBound
  let V : ℕ → Ω → ℝ := fun k ω ↦ shiftedLyapunov f fLow ν (X k ω) (Δ k ω)
  let gradI : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    subspaceProj (I k ω) (gradient f (X k ω))
  let E₁ : ℕ → Set Ω := fun k ↦ {ω | ζ * Δ k ω ≤ ‖gradI k ω‖}
  let dMid : ℕ → Ω → ℝ := fun k ω ↦ (1 - ν) * (1 - γ⁻¹ ^ 2) * (Δ k ω) ^ 2
  let dGood : ℕ → Ω → ℝ := fun k ω ↦
    if ω ∈ E₁ k then (ν / 8) * ‖gradI k ω‖ * Δ k ω else dMid k ω
  let dBad : ℕ → Ω → ℝ := fun k ω ↦
    (if ω ∈ E₁ k then ν * CL * ‖gradI k ω‖ * Δ k ω else ν * CL * ζ * (Δ k ω) ^ 2) +
      γ ^ 2 * dMid k ω
  let D : ℕ → Ω → ℝ := fun k ω ↦
    (1 / 2 : ℝ) * dMid k ω + if ω ∈ E₁ k then (ν / 128) * ‖gradI k ω‖ * Δ k ω else 0
  have hgradI_le : ∀ k ω, ‖gradI k ω‖ ≤ L := fun k ω ↦
    (norm_subspaceProj_le _ _).trans (hSmooth.norm_gradient_le hδmax k ω)
  have hgradI_meas : ∀ k, Measurable[F.start k] (fun ω ↦ ‖gradI k ω‖) := fun k ↦
    measurable_norm_subspaceProj (F.start k) (hI_m k)
      (hSmooth.continuous_grad.measurable.comp (hX_sm k).measurable)
  have hE₁_meas : ∀ k, MeasurableSet[F.start k] (E₁ k) := fun k ↦
    measurableSet_le (measurable_const.mul (hΔ_sm k).measurable) (hgradI_meas k)
  have hV_adp : StronglyAdapted F.start V := fun k ↦ by
    have hV_eq : V k = fun ω ↦ ν * (f (X k ω) - fLow) + (1 - ν) * (Δ k ω) ^ 2 :=
      funext fun ω ↦ shiftedLyapunov_def f fLow ν (X k ω) (Δ k ω)
    have hf_m : Measurable[F.start k] (fun ω ↦ f (X k ω) - fLow) :=
      (hSmooth.continuous.measurable.comp (hX_sm k).measurable).sub measurable_const
    have hΔ_m : Measurable[F.start k] (fun ω ↦ (Δ k ω) ^ 2) := (hΔ_sm k).measurable.pow_const 2
    exact (by rw [hV_eq]; exact (measurable_const.mul hf_m).add (measurable_const.mul hΔ_m) :
      Measurable[F.start k] (V k)).stronglyMeasurable
  have hV_nonneg : ∀ k ω, 0 ≤ V k ω := fun k ω ↦ by
    have hlow : fLow ≤ f (X k ω) := by
      have hab := (abs_le.mp (hfBound k ω)).1
      linarith only [hab]
    exact shiftedLyapunov_nonneg hν0.le hν1.le hlow (Δ k ω)
  have hV_int : ∀ k, Integrable (V k) μ := fun k ↦ by
    refine Integrable.of_bound ((hV_adp k).mono (F.start.le k)).aestronglyMeasurable
      (ν * (2 * fBound) + (1 - ν) * δmax ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hV_nonneg k ω)]
    have hfx_le : f (X k ω) - fLow ≤ 2 * fBound := by
      have hab := (abs_le.mp (hfBound k ω)).2
      linarith only [hab]
    have hδ_sq : (Δ k ω) ^ 2 ≤ δmax ^ 2 :=
      (sq_le_sq₀ (hΔ_bnd k ω).1.le hδmax.le).mpr (hΔ_bnd k ω).2
    dsimp only [V]; rw [shiftedLyapunov_def]
    exact add_le_add (mul_le_mul_of_nonneg_left hfx_le hν0.le)
      (mul_le_mul_of_nonneg_left hδ_sq h1mν_pos.le)
  have hdM_adp : StronglyAdapted F.start dMid := fun k ↦
    (measurable_const.mul ((hΔ_sm k).measurable.pow_const 2)).stronglyMeasurable
  have hdG_adp : StronglyAdapted F.start dGood := fun k ↦
    (((measurable_const.mul (hgradI_meas k)).mul (hΔ_sm k).measurable).ite
      (hE₁_meas k) (hdM_adp k).measurable).stronglyMeasurable
  have hdB_adp : StronglyAdapted F.start dBad := fun k ↦
    (((((measurable_const.mul (hgradI_meas k)).mul (hΔ_sm k).measurable).ite
      (hE₁_meas k) (measurable_const.mul ((hΔ_sm k).measurable.pow_const 2))).add
      (measurable_const.mul (hdM_adp k).measurable))).stronglyMeasurable
  have hD_adp : StronglyAdapted F.start D := fun k ↦
    ((measurable_const.mul (hdM_adp k).measurable).add
      (((measurable_const.mul (hgradI_meas k)).mul (hΔ_sm k).measurable).ite
        (hE₁_meas k) measurable_const)).stronglyMeasurable
  have hdM_nonneg : ∀ k ω, 0 ≤ dMid k ω := fun k ω ↦
    mul_nonneg (mul_nonneg h1mν_pos.le hγ_inv_diff_pos.le) (sq_nonneg _)
  have hdB_nonneg : ∀ k ω, 0 ≤ dBad k ω := fun k ω ↦ by
    dsimp only [dBad]; refine add_nonneg ?_ (mul_nonneg (sq_nonneg γ) (hdM_nonneg k ω))
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hν0.le hCL_pos.le) (norm_nonneg _))
        (hΔ_bnd k ω).1.le
    · exact mul_nonneg (mul_nonneg (mul_nonneg hν0.le hCL_pos.le) hζ_pos.le) (sq_nonneg _)
  have hD_nonneg : ∀ k ω, 0 ≤ D k ω := fun k ω ↦ by
    dsimp only [D]; refine add_nonneg (mul_nonneg (by norm_num) (hdM_nonneg k ω)) ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (div_nonneg hν0.le (by norm_num)) (norm_nonneg _))
        (hΔ_bnd k ω).1.le
    · exact le_rfl
  have hδ_sq_bnd : ∀ k ω, (Δ k ω) ^ 2 ≤ δmax ^ 2 := fun k ω ↦
    (sq_le_sq₀ (hΔ_bnd k ω).1.le hδmax.le).mpr (hΔ_bnd k ω).2
  have hdM_le_max : ∀ k ω, dMid k ω ≤ (1 - ν) * (1 - γ⁻¹ ^ 2) * δmax ^ 2 := fun k ω ↦
    mul_le_mul_of_nonneg_left (hδ_sq_bnd k ω) (mul_nonneg h1mν_pos.le hγ_inv_diff_pos.le)
  have hdM_int : ∀ k, Integrable (dMid k) μ := fun k ↦ by
    refine Integrable.of_bound ((hdM_adp k).mono (F.start.le k)).aestronglyMeasurable
      ((1 - ν) * (1 - γ⁻¹ ^ 2) * δmax ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hdM_nonneg k ω)]; exact hdM_le_max k ω
  have hdG_nonneg : ∀ k ω, 0 ≤ dGood k ω := fun k ω ↦ by
    dsimp only [dGood]; split_ifs
    · exact mul_nonneg (mul_nonneg (div_nonneg hν0.le (by norm_num)) (norm_nonneg _))
        (hΔ_bnd k ω).1.le
    · exact hdM_nonneg k ω
  have hdG_int : ∀ k, Integrable (dGood k) μ := fun k ↦ by
    refine Integrable.of_bound ((hdG_adp k).mono (F.start.le k)).aestronglyMeasurable
      ((ν / 8) * L * δmax + (1 - ν) * (1 - γ⁻¹ ^ 2) * δmax ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hdG_nonneg k ω)]; dsimp only [dGood]; split_ifs
    · exact le_add_of_le_of_nonneg
        (mul_le_mul (mul_le_mul_of_nonneg_left (hgradI_le k ω) (div_nonneg hν0.le (by norm_num)))
          (hΔ_bnd k ω).2 (hΔ_bnd k ω).1.le (mul_nonneg (div_nonneg hν0.le (by norm_num)) hL_pos.le))
        (mul_nonneg (mul_nonneg h1mν_pos.le hγ_inv_diff_pos.le) (sq_nonneg δmax))
    · exact le_add_of_nonneg_of_le
        (mul_nonneg (mul_nonneg (div_nonneg hν0.le (by norm_num)) hL_pos.le) hδmax.le)
        (hdM_le_max k ω)
  have hdB_int : ∀ k, Integrable (dBad k) μ := fun k ↦ by
    refine Integrable.of_bound ((hdB_adp k).mono (F.start.le k)).aestronglyMeasurable
      (ν * CL * L * δmax + ν * CL * ζ * δmax ^ 2 + γ ^ 2 * (1 - ν) * (1 - γ⁻¹ ^ 2) * δmax ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hdB_nonneg k ω)]
    have hM : γ ^ 2 * dMid k ω ≤ γ ^ 2 * (1 - ν) * (1 - γ⁻¹ ^ 2) * δmax ^ 2 :=
      (mul_le_mul_of_nonneg_left (hdM_le_max k ω) (sq_nonneg γ)).trans_eq (by ring)
    dsimp only [dBad]; refine add_le_add ?_ hM; split_ifs
    · exact le_add_of_le_of_nonneg
        (mul_le_mul (mul_le_mul_of_nonneg_left (hgradI_le k ω) (mul_nonneg hν0.le hCL_pos.le))
          (hΔ_bnd k ω).2 (hΔ_bnd k ω).1.le
          (mul_nonneg (mul_nonneg hν0.le hCL_pos.le) hL_pos.le))
        (mul_nonneg (mul_nonneg (mul_nonneg hν0.le hCL_pos.le) hζ_pos.le) (sq_nonneg δmax))
    · exact le_add_of_nonneg_of_le
        (mul_nonneg (mul_nonneg (mul_nonneg hν0.le hCL_pos.le) hL_pos.le) hδmax.le)
        (mul_le_mul_of_nonneg_left (hδ_sq_bnd k ω)
          (mul_nonneg (mul_nonneg hν0.le hCL_pos.le) hζ_pos.le))
  have hdM_le_hdG : ∀ k ω, dMid k ω ≤ dGood k ω := fun k ω ↦ by
    dsimp only [dGood]; split_ifs with hE
    · have h1 : dMid k ω ≤ (1 - ν) * (γ ^ 2 - 1) * (Δ k ω) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hγ_sq_diff_le h1mν_pos.le) (sq_nonneg _)
      have h2 : (1 - ν) * (γ ^ 2 - 1) * (Δ k ω) ^ 2 ≤ (ν / 8) * (ζ * Δ k ω) * Δ k ω :=
        (mul_le_mul_of_nonneg_right hν_case1 (sq_nonneg _)).trans_eq (by ring)
      have h3 : (ν / 8) * (ζ * Δ k ω) * Δ k ω ≤ (ν / 8) * ‖gradI k ω‖ * Δ k ω :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hE (div_nonneg hν0.le (by norm_num))) (hΔ_bnd k ω).1.le
      exact h1.trans (h2.trans h3)
    · exact le_rfl
  have hD_int : ∀ k, Integrable (D k) μ := fun k ↦ by
    refine Integrable.of_bound ((hD_adp k).mono (F.start.le k)).aestronglyMeasurable
      ((1 / 2 : ℝ) * ((1 - ν) * (1 - γ⁻¹ ^ 2) * δmax ^ 2) + (ν / 128) * L * δmax)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hD_nonneg k ω)]
    dsimp only [D]; refine add_le_add (mul_le_mul_of_nonneg_left (hdM_le_max k ω) (by norm_num)) ?_
    split_ifs
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hgradI_le k ω) (div_nonneg hν0.le (by norm_num)))
        (hΔ_bnd k ω).2 (hΔ_bnd k ω).1.le
        (mul_nonneg (div_nonneg hν0.le (by norm_num)) hL_pos.le)
    · exact mul_nonneg (mul_nonneg (div_nonneg hν0.le (by norm_num)) hL_pos.le) hδmax.le
  have hstep : ∀ k, μ[V (k + 1) | F.start k] ≤ᵐ[μ] fun ω ↦ V k ω - D k ω :=
    subspacePIHT_condExp_step F hAlg hSmooth hProb hκg hεf_lt hη₂_ge hα_ge hθ_ge hθ1
      hβ_ge hβ1 hν_bnds rfl rfl rfl rfl rfl hV_adp hV_int hdM_adp hdG_adp hdB_adp hdM_int hdG_int
      hdB_int hdM_nonneg hdB_nonneg hdM_le_hdG
  have hRS : ∀ᵐ ω ∂μ, Summable (fun k ↦ D k ω) :=
    ae_summable_of_nonneg_condExp_sub_le F.start hV_int hD_int hV_nonneg hD_nonneg hstep
  have hsq_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ (Δ k ω) ^ 2) := by
    have hc_pos : 0 < (1 / 2 : ℝ) * ((1 - ν) * (1 - γ⁻¹ ^ 2)) :=
      mul_pos (by norm_num) (mul_pos h1mν_pos hγ_inv_diff_pos)
    filter_upwards [hRS] with ω hDω
    have hscaled : Summable (fun k ↦ ((1 / 2 : ℝ) * ((1 - ν) * (1 - γ⁻¹ ^ 2))) * (Δ k ω) ^ 2) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hc_pos.le (sq_nonneg _)) (fun k ↦ by
        have h1 : (1 / 2 : ℝ) * dMid k ω ≤ D k ω := by
          dsimp only [D]; refine le_add_of_nonneg_right ?_; split_ifs
          · exact mul_nonneg (mul_nonneg (div_nonneg hν0.le (by norm_num)) (norm_nonneg _))
              (hΔ_bnd k ω).1.le
          · exact le_rfl
        dsimp only [dMid] at h1; rw [mul_assoc]; exact h1) hDω
    exact (summable_mul_left_iff hc_pos.ne').mp hscaled
  have hΔ_tend : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Δ k ω) atTop (𝓝 0) := by
    filter_upwards [hsq_sum] with ω hsum
    exact ae_tendsto_zero_of_summable_sq (fun k ↦ (hΔ_bnd k ω).1) hsum
  have hgrad_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦
      if ζ * Δ k ω ≤ ‖gradI k ω‖ then ‖gradI k ω‖ * Δ k ω else 0) := by
    have hc_pos : 0 < ν / 128 := div_pos hν0 (by norm_num)
    filter_upwards [hRS] with ω hDω
    refine summable_largeGrad_of_drift_bound hc_pos (fun k ↦ norm_nonneg _)
      (fun k ↦ (hΔ_bnd k ω).1.le) (fun k ↦ ?_) hDω
    by_cases hE : ζ * Δ k ω ≤ ‖gradI k ω‖
    · have hE' : ω ∈ E₁ k := hE
      have h1 : 0 ≤ (1 / 2 : ℝ) * dMid k ω := mul_nonneg (by norm_num) (hdM_nonneg k ω)
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hE hn)]
      dsimp only [D]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hE' hn), ← mul_assoc]
      exact le_add_of_nonneg_left h1
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hE)]
      exact hD_nonneg k ω
  exact ⟨hsq_sum, hΔ_tend, hgrad_sum⟩

/-- **Theorem 3 (`\label{thm:4.11_equivalent}`, smooth-compatible first-order form)**:
reduces `HasProbabilisticFirstOrderAccuracy` to `ae_summable_sq_radius_of_subspaceAccuracy`. -/
theorem ae_summable_sq_radius_of_firstOrderAccuracy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (F : TwoStageFiltration mΩ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ L θ β εf κf κg : ℝ}
    (hAlg : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂)
    (hSmooth : HasBoundedSmoothTrajectory L f X δmax)
    (hProb : HasProbabilisticFirstOrderAccuracy μ F f X G Δ I F0 Fs α θ β εf κf κg)
    (hεf : 0 ≤ εf) (hκf : 0 < κf) (hκg : 0 ≤ κg)
    (hεf_lt : εf < η₁ * η₂ / 2) (hη₂_ge : 2 * κf ≤ η₂)
    (hα_ge : (1 - η₁) / (2 * εf + κf) ≤ α)
    (hθ_ge : driftThreshold L α γ η₁ η₂ εf κf κg ≤ θ) (hθ1 : θ ≤ 1)
    (hβ_ge : driftThreshold L α γ η₁ η₂ εf κf κg ≤ β) (hβ1 : β ≤ 1) :
    (∀ᵐ ω ∂μ, Summable (fun k ↦ (Δ k ω) ^ 2)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ Δ k ω) atTop (𝓝 0)) := by
  have hX_sm := hAlg.stronglyMeasurable_X
  have hG_sm := hAlg.stronglyMeasurable_G
  have hΔ_sm := hAlg.stronglyMeasurable_delta
  have hI_m := hAlg.measurable_I
  have hSub : HasProbabilisticSubspaceAccuracy μ F f X G Δ I F0 Fs α θ β εf κf κg := by
    rw [hasProbabilisticSubspaceAccuracy_def]
    intro k
    obtain ⟨hAm, hBm, hA_prob, hB_prob⟩ :=
      (hasProbabilisticFirstOrderAccuracy_def μ F f X G Δ I F0 Fs α θ β εf κf κg).mp hProb k
    have hAm' : MeasurableSet[F.mid k]
        {ω | IsSubspaceFirstOrderAccurate κf κg (Δ k ω) (I k ω) f (X k ω) (G k ω)} :=
      measurableSet_isSubspaceFirstOrderAccurate F (hX_sm k) (hG_sm k) (hΔ_sm k) (hI_m k)
        hSmooth.continuous hSmooth.continuous_grad κf κg
    have hle_ind :
        {ω | IsFirstOrderAccurate κf κg (Δ k ω) f (X k ω) (G k ω)}.indicator (fun _ ↦ (1 : ℝ)) ≤
        {ω | IsSubspaceFirstOrderAccurate κf κg (Δ k ω) (I k ω) f (X k ω)
          (G k ω)}.indicator (fun _ ↦ (1 : ℝ)) :=
      Set.indicator_le_indicator_of_subset
        (fun ω hω ↦ isSubspaceFirstOrderAccurate_of_isFirstOrderAccurate
          (I := I k ω) (hAlg.delta_pos k ω).le hω)
        (fun _ ↦ zero_le_one)
    have hA_int1 : Integrable
        ({ω | IsFirstOrderAccurate κf κg (Δ k ω) f (X k ω) (G k ω)}.indicator
          (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (F.mid_le k _ hAm)
    have hA_int2 : Integrable
        ({ω | IsSubspaceFirstOrderAccurate κf κg (Δ k ω) (I k ω) f (X k ω)
          (G k ω)}.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (F.mid_le k _ hAm')
    have hmono := condExp_mono (m := F.start k) hA_int1 hA_int2 (Eventually.of_forall hle_ind)
    exact ⟨hAm', hBm, hA_prob.trans hmono, hB_prob⟩
  have hden_pos : 0 < 2 * εf + κf := by linarith only [hεf, hκf]
  have hα_mul : 1 - η₁ ≤ (2 * εf + κf) * α := by
    have hm := mul_le_mul_of_nonneg_left hα_ge hden_pos.le
    have hid : (2 * εf + κf) * ((1 - η₁) / (2 * εf + κf)) = 1 - η₁ :=
      mul_div_cancel₀ _ hden_pos.ne'
    linarith only [hm, hid]
  have hres := ae_summable_sq_radius_of_subspaceAccuracy F hAlg hSmooth hSub hκg
    hεf_lt hη₂_ge hα_mul hθ_ge hθ1 hβ_ge hβ1
  exact ⟨hres.1, hres.2.1⟩

end Theorem3

end Papers.arxiv_2409_01413
