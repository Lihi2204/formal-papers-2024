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

public import Papers.arxiv_2409_01413.ConvergenceStep1

/-!
# Almost-Sure Subspace Gradient Convergence (Theorem 4, Steps 2–3)

This module formalizes Steps 2–3 of Theorem 4 (`\eqref{eq:limconv}`) in Section 4 of
Bergamaschi–Cristofari–Kungurtsev–Rinaldi (`arXiv:2409.01413`) in
Lean with standard axioms, building on `ConvergenceStep1` (which transitively exports
`DriftTheorem` and Step 1): `Papers.arxiv_2409_01413.ae_summable_radius_on_large_grad` (Step 2),
`eventually_const_of_subset_succ`, `norm_X_succ_sub_le`, and
`ae_tendsto_norm_subspaceProj_gradient_zero_of_eventually_subset` (Step 3, with first-order
accuracy and constant-support corollaries).

## Source correspondence

Corresponds to `main_rev_coap.tex` (`arXiv:2409.01413`), Section 4,
Theorem 4 Steps 2–3 (lines 1058–1067).
-/

public section

namespace Papers.arxiv_2409_01413

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### 2. Step 2: Unconditional large-gradient trust-region radius summability -/

section Step2

/-- **Theorem 4, Step 2**: under the hypotheses of Theorem 3, almost surely for every
$\varepsilon > 0$, $\sum_{k : \|[\nabla f(X_k)]_{I_k}\| \ge \varepsilon} \Delta_k < \infty$. -/
theorem ae_summable_radius_on_large_grad {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      Summable (fun k ↦
        if ε ≤ ‖subspaceProj (I k ω) (gradient f (X k ω))‖ then Δ k ω else 0) := by
  obtain ⟨-, hΔ_tend, hgrad_sum⟩ := ae_summable_sq_radius_of_subspaceAccuracy F hAlg hSmooth hProb
    hκg hεf_lt hη₂_ge hα_ge hθ_ge hθ1 hβ_ge hβ1
  have hζ_pos : 0 < driftZeta η₁ η₂ εf κf' κg :=
    driftZeta_pos hAlg.eta2_pos hκg
  let ζ := driftZeta η₁ η₂ εf κf' κg
  filter_upwards [hΔ_tend, hgrad_sum] with ω hΔω hsumω ε hε
  obtain ⟨Kε, hKε⟩ := Metric.tendsto_atTop.mp hΔω (ε / ζ) (div_pos hε hζ_pos)
  have hshift_drift : Summable (fun m : ℕ ↦
      if ζ * Δ (m + Kε) ω ≤ ‖subspaceProj (I (m + Kε) ω) (gradient f (X (m + Kε) ω))‖
      then ‖subspaceProj (I (m + Kε) ω) (gradient f (X (m + Kε) ω))‖ * Δ (m + Kε) ω else 0) :=
    (summable_nat_add_iff Kε).mpr hsumω
  have hshift_scaled : Summable (fun m : ℕ ↦
      ε⁻¹ * (if ζ * Δ (m + Kε) ω ≤
          ‖subspaceProj (I (m + Kε) ω) (gradient f (X (m + Kε) ω))‖
        then ‖subspaceProj (I (m + Kε) ω) (gradient f (X (m + Kε) ω))‖ * Δ (m + Kε) ω else 0)) :=
    hshift_drift.mul_left ε⁻¹
  have hshift : Summable (fun m : ℕ ↦
      if ε ≤ ‖subspaceProj (I (m + Kε) ω) (gradient f (X (m + Kε) ω))‖
      then Δ (m + Kε) ω else 0) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by
      split_ifs
      · exact (hAlg.delta_pos (m + Kε) ω).le
      · exact le_rfl) (fun m ↦ ?_) hshift_scaled
    by_cases hm : ε ≤ ‖subspaceProj (I (m + Kε) ω) (gradient f (X (m + Kε) ω))‖
    · have hΔ_lt : Δ (m + Kε) ω < ε / ζ := by
        have hd := hKε (m + Kε) (Nat.le_add_left Kε m)
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hAlg.delta_pos (m + Kε) ω)] at hd
      have hζΔ_le : ζ * Δ (m + Kε) ω ≤ ε :=
        (mul_le_mul_of_nonneg_left hΔ_lt.le hζ_pos.le).trans_eq (mul_div_cancel₀ ε hζ_pos.ne')
      have hcond : ζ * Δ (m + Kε) ω ≤
          ‖subspaceProj (I (m + Kε) ω) (gradient f (X (m + Kε) ω))‖ :=
        hζΔ_le.trans hm
      rw [ite_eq_left hm, ite_eq_left hcond]
      calc Δ (m + Kε) ω = ε⁻¹ * (ε * Δ (m + Kε) ω) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * (‖subspaceProj (I (m + Kε) ω) (gradient f (X (m + Kε) ω))‖ * Δ (m + Kε) ω) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hm (hAlg.delta_pos (m + Kε) ω).le)
              (inv_nonneg.mpr hε.le)
    · rw [ite_eq_right hm]
      refine mul_nonneg (inv_nonneg.mpr hε.le) ?_
      split_ifs
      · exact mul_nonneg (norm_nonneg _) (hAlg.delta_pos (m + Kε) ω).le
      · exact le_rfl
  exact (summable_nat_add_iff Kε).mp hshift

end Step2

/-! ### 3. Step 3: Repaired Theorem 4 Part 1 under eventual support stabilization -/

section Step3

/-- If a sequence of finite sets `I : ℕ → Finset α` satisfies `I (k + 1) ⊆ I k` for all `k ≥ K_I`,
then `I` is eventually constant. -/
theorem eventually_const_of_subset_succ {α : Type*} {I : ℕ → Finset α}
    (h : ∃ K_I : ℕ, ∀ k ≥ K_I, I (k + 1) ⊆ I k) :
    ∃ K_S : ℕ, ∃ S : Finset α, ∀ k ≥ K_S, I k = S := by
  classical
  obtain ⟨K_I, hI⟩ := h
  have hmono : ∀ a b : ℕ, K_I ≤ a → a ≤ b → I b ⊆ I a := fun a b ha hab ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact Subset.rfl
    | succ d ih => exact (hI (a + d) (by omega)).trans (ih (Nat.le_add_right a d))
  have hex : ∃ m : ℕ, ∃ k ≥ K_I, (I k).card = m := ⟨(I K_I).card, K_I, le_rfl, rfl⟩
  let m₀ : ℕ := Nat.find hex
  obtain ⟨K_S, hKS_ge, hKS_card⟩ := Nat.find_spec hex
  refine ⟨K_S, I K_S, fun k hk ↦ ?_⟩
  have hsub : I k ⊆ I K_S := hmono K_S k hKS_ge hk
  have hm₀_le : m₀ ≤ (I k).card := Nat.find_min' hex ⟨k, hKS_ge.trans hk, rfl⟩
  exact Finset.eq_of_subset_of_card_le hsub (hKS_card.symm ▸ hm₀_le)

/-- Under `IsAdaptedSubspacePIHT`, every iterate step moves by at most `Δ k ω`:
`‖X (k + 1) ω - X k ω‖ ≤ Δ k ω`. -/
theorem norm_X_succ_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ}
    {F : TwoStageFiltration mΩ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ : ℝ}
    (hAlg : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂)
    (k : ℕ) (ω : Ω) :
    ‖X (k + 1) ω - X k ω‖ ≤ Δ k ω := by
  rw [hAlg.X_succ k ω]
  cases hacc : Acc k ω
  · rw [nextIterate_false, sub_self, norm_zero]; exact (hAlg.delta_pos k ω).le
  · rw [nextIterate_true]
    have hdiff : subspaceClippedTrialPoint α (Δ k ω) (I k ω) (X k ω) (G k ω) - X k ω =
        -(clippedStepScale α (Δ k ω) (subspaceProj (I k ω) (G k ω)) •
          subspaceProj (I k ω) (G k ω)) := by
      ext i
      by_cases hi : i ∈ I k ω
      · simp [subspaceClippedTrialPoint_apply, hi]
      · have hxi : X k ω i = 0 := by
          by_contra hnz; exact hi (hAlg.inactive_subset k ω (mem_inactiveSet_iff.mpr hnz))
        simp [subspaceClippedTrialPoint_apply, hi, hxi]
    rw [hdiff, norm_neg]
    exact norm_clippedStepScale_smul_le hAlg.alpha_pos.le (hAlg.delta_pos k ω).le _

/-- **Repaired Theorem 4, Part 1 (subspace form)**: under the hypotheses of Theorem 3 together
with almost-sure eventual support stabilization
`∀ᵐ ω ∂μ, ∃ K_I, ∀ k ≥ K_I, I (k + 1) ω ⊆ I k ω`, almost surely
$\lim_{k \to \infty} \|[\nabla f(X_k)]_{I_k}\| = 0$. -/
theorem ae_tendsto_norm_subspaceProj_gradient_zero_of_eventually_subset
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : TwoStageFiltration mΩ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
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
    (hβ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ β) (hβ1 : β ≤ 1)
    (hSupp : ∀ᵐ ω ∂μ, ∃ K_I : ℕ, ∀ k ≥ K_I, I (k + 1) ω ⊆ I k ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖subspaceProj (I k ω) (gradient f (X k ω))‖) atTop (𝓝 0) := by
  classical
  have hΔ_tend := (ae_summable_sq_radius_of_subspaceAccuracy F hAlg hSmooth hProb hκg
    hεf_lt hη₂_ge hα_ge hθ_ge hθ1 hβ_ge hβ1).2.1
  have hfreq := ae_frequently_norm_subspaceProj_gradient_lt F hAlg hSmooth hProb hκg
    hεf_lt hη₂_ge hα_ge hθ_ge hθ1 hβ_ge hβ1
  have hsum_large := ae_summable_radius_on_large_grad F hAlg hSmooth hProb hκg hεf_lt
    hη₂_ge hα_ge hθ_ge hθ1 hβ_ge hβ1
  have hL := hSmooth.L_pos; have hδmax := hAlg.deltaMax_pos
  filter_upwards [hΔ_tend, hfreq, hsum_large, hSupp] with ω hΔω hfreqω hsumω hSuppω
  obtain ⟨K_S, S, hS⟩ := eventually_const_of_subset_succ (I := fun k ↦ I k ω) hSuppω
  let g : ℕ → ℝ := fun k ↦ ‖subspaceProj (I k ω) (gradient f (X k ω))‖
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨δ, hδ_pos, hk_δ⟩ := hnot
  let ε : ℝ := δ / 2; have hε_pos : 0 < ε := half_pos hδ_pos
  have hk_2ε : ∀ M : ℕ, ∃ k ≥ M, 2 * ε ≤ g k := fun M ↦ by
    obtain ⟨k, hk, hle⟩ := hk_δ M
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hle
    exact ⟨k, hk, by dsimp only [ε]; linarith⟩
  let a : ℕ → ℝ := fun j ↦ if ε ≤ g j then Δ j ω else 0
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ by
    dsimp only [a]; split_ifs
    · exact (hAlg.delta_pos j ω).le
    · exact le_rfl
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hΔω (ε / (2 * L)) (by positivity)
  have hLΔ : ∀ j ≥ N₁, L * Δ j ω ≤ ε / 2 := fun j hj ↦ by
    have hd := hN₁ j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (hAlg.delta_pos j ω)] at hd
    exact (mul_le_mul_of_nonneg_left hd.le hL.le).trans_eq (by field_simp [hL.ne'])
  have hsum_a : Summable a := hsumω ε hε_pos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsum_a.hasSum.tendsto_sum_nat
    (ε / (4 * L)) (by positivity)
  have hIco_lt : ∀ b ≥ N₂, ∑ j ∈ Finset.Ico N₂ b, a j < ε / (2 * L) := fun b hb ↦ by
    rw [Finset.sum_Ico_eq_sub _ hb]
    have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hN₂ b hb)
    have h2 := abs_lt.mp (by simpa only [Real.dist_eq] using hN₂ N₂ le_rfl)
    calc ∑ j ∈ Finset.range b, a j - ∑ j ∈ Finset.range N₂, a j
        = (∑ i ∈ Finset.range b, a i - ∑' i, a i) -
          (∑ i ∈ Finset.range N₂, a i - ∑' i, a i) := by simp only [sub_sub_sub_cancel_right]
      _ < ε / (4 * L) - -(ε / (4 * L)) := sub_lt_sub h1.2 h2.1
      _ = ε / (2 * L) := by ring
  let N : ℕ := max K_S (max N₁ N₂)
  obtain ⟨m₁, hm₁_ge, hm₁_lt⟩ := hfreqω ε hε_pos N
  obtain ⟨k_hi, hk_hi_ge, hk_hi_large⟩ := hk_2ε (m₁ + 1)
  let s_low : Finset ℕ := (Finset.Ico m₁ k_hi).filter (fun j ↦ g j < ε)
  have hm₁_mem : m₁ ∈ s_low := Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hm₁_lt⟩
  let l : ℕ := s_low.max' ⟨m₁, hm₁_mem⟩
  have hl_mem : l ∈ s_low := Finset.max'_mem s_low ⟨m₁, hm₁_mem⟩
  have hl_Ico : l ∈ Finset.Ico m₁ k_hi := (Finset.mem_filter.mp hl_mem).1
  have hl_lt_k : l < k_hi := (Finset.mem_Ico.mp hl_Ico).2
  have hl_ge_m₁ : m₁ ≤ l := (Finset.mem_Ico.mp hl_Ico).1
  have hl_lt_ε : g l < ε := (Finset.mem_filter.mp hl_mem).2
  have h_mid_ge : ∀ j ∈ Finset.Ico (l + 1) k_hi, ε ≤ g j := fun j hj ↦ by
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    by_contra hj_lt; push Not at hj_lt
    have hj_mem : j ∈ s_low := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hl_ge_m₁.trans (by omega), hj2⟩, hj_lt⟩
    exact absurd (Finset.le_max' s_low j hj_mem) (by omega)
  have hstep_lip : ∀ j : ℕ, K_S ≤ j → g (j + 1) - g j ≤ L * Δ j ω := fun j hj ↦ by
    have hnorm1 : |g (j + 1) - g j| ≤
        ‖subspaceProj S (gradient f (X (j + 1) ω)) - subspaceProj S (gradient f (X j ω))‖ := by
      dsimp only [g]; rw [hS j hj, hS (j + 1) (hj.trans (Nat.le_succ j))]
      exact abs_norm_sub_norm_le _ _
    have hnorm2 :
        ‖subspaceProj S (gradient f (X (j + 1) ω)) - subspaceProj S (gradient f (X j ω))‖ ≤
          ‖gradient f (X (j + 1) ω) - gradient f (X j ω)‖ := by
      rw [← subspaceProj_sub]; exact norm_subspaceProj_le S _
    have hx_mem1 : X (j + 1) ω ∈ iterateNeighborhood X δmax :=
      closedBall_subset_iterateNeighborhood X δmax (j + 1) ω (Metric.mem_closedBall_self hδmax.le)
    have hx_mem0 : X j ω ∈ iterateNeighborhood X δmax :=
      closedBall_subset_iterateNeighborhood X δmax j ω (Metric.mem_closedBall_self hδmax.le)
    have hlip := hSmooth.lipschitzOn_grad.dist_le_mul (X (j + 1) ω) hx_mem1 (X j ω) hx_mem0
    rw [Real.coe_toNNReal L hL.le, dist_eq_norm, dist_eq_norm] at hlip
    have hΔstep : L * ‖X (j + 1) ω - X j ω‖ ≤ L * Δ j ω :=
      mul_le_mul_of_nonneg_left (norm_X_succ_sub_le hAlg j ω) hL.le
    exact (le_abs_self _).trans (hnorm1.trans (hnorm2.trans (hlip.trans hΔstep)))
  have htele : g k_hi - g l = ∑ j ∈ Finset.Ico l k_hi, (g (j + 1) - g j) := by
    rw [Finset.sum_Ico_eq_sub _ hl_lt_k.le, Finset.sum_range_sub, Finset.sum_range_sub]; ring
  have hdiff_le : g k_hi - g l ≤ ∑ j ∈ Finset.Ico l k_hi, (L * Δ j ω) := by
    rw [htele]
    refine Finset.sum_le_sum fun j hj ↦ hstep_lip j ?_
    exact (le_max_left K_S (max N₁ N₂)).trans
      (hm₁_ge.trans (hl_ge_m₁.trans (Finset.mem_Ico.mp hj).1))
  have hsplit_sum : ∑ j ∈ Finset.Ico l k_hi, (L * Δ j ω) =
      L * Δ l ω + L * ∑ j ∈ Finset.Ico (l + 1) k_hi, Δ j ω := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hl_lt_k, Finset.mul_sum]
  have hN₂_le : N₂ ≤ N := (le_max_right _ _).trans (le_max_right K_S _)
  have htail_lt : L * ∑ j ∈ Finset.Ico (l + 1) k_hi, Δ j ω < ε / 2 := by
    have hsum_eq : ∑ j ∈ Finset.Ico (l + 1) k_hi, Δ j ω = ∑ j ∈ Finset.Ico (l + 1) k_hi, a j :=
      Finset.sum_congr rfl fun j hj ↦ by dsimp only [a]; rw [ite_eq_left (h_mid_ge j hj)]
    have hsub_Ico : Finset.Ico (l + 1) k_hi ⊆ Finset.Ico N₂ k_hi :=
      Finset.Ico_subset_Ico_left (by omega)
    have hle_N₂ : ∑ j ∈ Finset.Ico (l + 1) k_hi, a j ≤ ∑ j ∈ Finset.Ico N₂ k_hi, a j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun j _ _ ↦ ha_nonneg j
    have hlt_eps : ∑ j ∈ Finset.Ico (l + 1) k_hi, Δ j ω < ε / (2 * L) :=
      hsum_eq.symm ▸ hle_N₂.trans_lt (hIco_lt k_hi (by omega))
    exact (mul_lt_mul_of_pos_left hlt_eps hL).trans_eq (by field_simp [hL.ne'])
  have hl_ge_N₁ : N₁ ≤ l :=
    ((le_max_left N₁ N₂).trans (le_max_right K_S _)).trans (hm₁_ge.trans hl_ge_m₁)
  have hhead_le : L * Δ l ω ≤ ε / 2 := hLΔ l hl_ge_N₁
  linarith

private lemma hasProbabilisticSubspaceAccuracy_of_firstOrderAccuracy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : TwoStageFiltration mΩ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ L θ β εf κf κg : ℝ}
    (hAlg : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂)
    (hSmooth : HasBoundedSmoothTrajectory L f X δmax)
    (hProb : HasProbabilisticFirstOrderAccuracy μ F f X G Δ I F0 Fs α θ β εf κf κg) :
    HasProbabilisticSubspaceAccuracy μ F f X G Δ I F0 Fs α θ β εf κf κg := by
  rw [hasProbabilisticSubspaceAccuracy_def]; intro k
  obtain ⟨hAm, hBm, hA_prob, hB_prob⟩ :=
    (hasProbabilisticFirstOrderAccuracy_def μ F f X G Δ I F0 Fs α θ β εf κf κg).mp hProb k
  have hAm' : MeasurableSet[F.mid k]
      {ω | IsSubspaceFirstOrderAccurate κf κg (Δ k ω) (I k ω) f (X k ω) (G k ω)} :=
    measurableSet_isSubspaceFirstOrderAccurate F (hAlg.stronglyMeasurable_X k)
      (hAlg.stronglyMeasurable_G k) (hAlg.stronglyMeasurable_delta k) (hAlg.measurable_I k)
      hSmooth.continuous hSmooth.continuous_grad κf κg
  have hle_ind :
      {ω | IsFirstOrderAccurate κf κg (Δ k ω) f (X k ω) (G k ω)}.indicator (fun _ ↦ (1 : ℝ)) ≤
      {ω | IsSubspaceFirstOrderAccurate κf κg (Δ k ω) (I k ω) f (X k ω)
        (G k ω)}.indicator (fun _ ↦ (1 : ℝ)) :=
    Set.indicator_le_indicator_of_subset
      (fun ω hω ↦ isSubspaceFirstOrderAccurate_of_isFirstOrderAccurate
        (I := I k ω) (hAlg.delta_pos k ω).le hω)
      (fun _ ↦ zero_le_one)
  have hmono := condExp_mono (m := F.start k)
    ((integrable_const (μ := μ) (1 : ℝ)).indicator (F.mid_le k _ hAm))
    ((integrable_const (μ := μ) (1 : ℝ)).indicator (F.mid_le k _ hAm'))
    (Eventually.of_forall hle_ind)
  exact ⟨hAm', hBm, hA_prob.trans hmono, hB_prob⟩

/-- **Repaired Theorem 4, Part 1 (smooth-compatible `HasProbabilisticFirstOrderAccuracy` form)**:
under the hypotheses of `ae_summable_sq_radius_of_firstOrderAccuracy` plus eventual support
stabilization, almost surely $\lim_{k \to \infty} \|[\nabla f(X_k)]_{I_k}\| = 0$. -/
theorem ae_tendsto_norm_subspaceProj_gradient_zero_of_firstOrderAccuracy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : TwoStageFiltration mΩ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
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
    (hβ_ge : driftThreshold L α γ η₁ η₂ εf κf κg ≤ β) (hβ1 : β ≤ 1)
    (hSupp : ∀ᵐ ω ∂μ, ∃ K_I : ℕ, ∀ k ≥ K_I, I (k + 1) ω ⊆ I k ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖subspaceProj (I k ω) (gradient f (X k ω))‖) atTop (𝓝 0) := by
  have hSub := hasProbabilisticSubspaceAccuracy_of_firstOrderAccuracy F hAlg hSmooth hProb
  have hden : 0 < 2 * εf + κf := by positivity
  have hα_mul : 1 - η₁ ≤ (2 * εf + κf) * α := by
    have hm := mul_le_mul_of_nonneg_left hα_ge hden.le
    have hid : (2 * εf + κf) * ((1 - η₁) / (2 * εf + κf)) = 1 - η₁ := by field_simp [hden.ne']
    linarith
  exact ae_tendsto_norm_subspaceProj_gradient_zero_of_eventually_subset F hAlg hSmooth hSub
    hκg hεf_lt hη₂_ge hα_mul hθ_ge hθ1 hβ_ge hβ1 hSupp

/-- **Repaired Theorem 4, Part 1 (constant-support specialization)**: when the selected support
`I k ω` is constant in `k` (`I k ω = I₀ ω`), eventual support stabilization holds trivially and
almost surely $\lim_{k \to \infty} \|[\nabla f(X_k)]_{I_k}\| = 0$. -/
theorem ae_tendsto_norm_subspaceProj_gradient_zero_of_const_support
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n K : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : TwoStageFiltration mΩ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X G : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Δ F0 Fs : ℕ → Ω → ℝ}
    {I : ℕ → Ω → Finset (Fin n)} {I₀ : Ω → Finset (Fin n)} {Acc : ℕ → Ω → Bool}
    {α γ δmax η₁ η₂ L θ β εf κf' κg : ℝ}
    (hAlg : IsAdaptedSubspacePIHT K F X G Δ F0 Fs I Acc α γ δmax η₁ η₂)
    (hSmooth : HasBoundedSmoothTrajectory L f X δmax)
    (hProb : HasProbabilisticSubspaceAccuracy μ F f X G Δ I F0 Fs α θ β εf κf' κg)
    (hκg : 0 ≤ κg)
    (hεf_lt : εf < η₁ * η₂ / 2) (hη₂_ge : 2 * κf' ≤ η₂)
    (hα_ge : 1 - η₁ ≤ (2 * εf + κf') * α)
    (hθ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ θ) (hθ1 : θ ≤ 1)
    (hβ_ge : driftThreshold L α γ η₁ η₂ εf κf' κg ≤ β) (hβ1 : β ≤ 1)
    (hConst : ∀ k ω, I k ω = I₀ ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖subspaceProj (I k ω) (gradient f (X k ω))‖) atTop (𝓝 0) :=
  ae_tendsto_norm_subspaceProj_gradient_zero_of_eventually_subset F hAlg hSmooth hProb hκg
    hεf_lt hη₂_ge hα_ge hθ_ge hθ1 hβ_ge hβ1
    (Eventually.of_forall fun ω ↦ ⟨0, fun k _ ↦ by rw [hConst (k + 1) ω, hConst k ω]⟩)

end Step3

end Papers.arxiv_2409_01413
