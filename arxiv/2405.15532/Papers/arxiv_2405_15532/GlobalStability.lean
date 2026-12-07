module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.EndemicLocalStability
public import Papers.arxiv_2405_15532.InstabilityCounterexamples
public import Papers.arxiv_2405_15532.LocalStability
public import Papers.arxiv_2405_15532.ParabolicDissipation
public import Papers.arxiv_2405_15532.VolterraAveraging

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Asymptotic Stability Dichotomy for the 4-Compartment SCHR Model (Section 6, Theorem 4)

This module formalizes Section 6 (Theorem 4) of `arXiv:2405.15532v1` under standard Lean axioms:
1. Subcritical `E_f` global asymptotic stability
   `isGloballyAsymptoticallyStableL2_drugFree_of_lt_one` (`R₀ < 1`) over all non-negative
   `(H²(𝒰))⁴` initial data.
2. Supercritical `E*` global asymptotic stability
   `isEndemicGloballyAsymptoticallyStableL2_endemic_of_one_lt` (`1 < R₀`,
   `¬ (ψ₀ 1 =ᵐ[μ] 0)`) via Neumann heat-kernel positivity mixing to a positive essential floor,
   uniform `S`/`C`-floors, `[1, T]` Volterra dissipation, one-sided Lipschitz Barbălat decay for
   `S - S*`, shifted integral balance + Poincaré–Wirtinger averaging for `C - C*`, and damped
   decay for `(H, R)`.
3. Complete dichotomy `schr_global_stability_theorem`.

## Main declarations

- `Papers.arxiv_2405_15532.isGloballyAsymptoticallyStableL2_drugFree_of_lt_one`
- `Papers.arxiv_2405_15532.isEndemicGloballyAsymptoticallyStableL2_endemic_of_one_lt`
- `Papers.arxiv_2405_15532.schr_global_stability_theorem`

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`): Section 6 (Eqs. (12)–(13), Theorem 4).
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_gs (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma w1p_val_sub_const_ae_gs {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (w : W1p volume 𝒰 2) (c : ℝ) :
    (W1p.value (w - W1p.const c) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ W1p.value w x - c := by
  filter_upwards [W1p.value_sub_ae w (W1p.const c),
    Lp.coeFn_const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) c] with x hx hc
  rw [hx, Pi.sub_apply, W1p.value_const, hc, Function.const_apply]

private lemma continuousOn_w1p_value_sub_gs {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    {u : ℝ → W1p volume 𝒰 2} {s : Set ℝ} (hu : ContinuousOn u s) (c : ℝ) :
    ContinuousOn (fun t ↦ W1p.value (u t - W1p.const c)) s :=
  ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
    (hu.sub continuousOn_const)).congr fun _ _ ↦ (W1p.valueL_apply _).symm

private lemma continuousOn_w1p_gradient_gs {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : ℝ → W1p volume 𝒰 2} {s : Set ℝ} (hu : ContinuousOn u s) :
    ContinuousOn (fun t ↦ W1p.gradient (u t)) s :=
  ((W1p.gradientL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
    hu).congr fun _ _ ↦ (W1p.gradientL_apply _).symm

/-! ### Shared Uniform Bounds, Componentwise Decay, and Lip-Energy Increments -/

private lemma schr_global_uniform_bounds
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2} {u : Fin 4 → ℝ → W1p volume 𝒰 2}
    (hψ₀ : ∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u) :
    ∃ K_max : ℝ, 0 < K_max ∧ r.Λ / r.η₁ ≤ K_max ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i : Fin 4,
        0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)
          ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K_max) ∧
      (∀ i : Fin 4, u i 0 = Wkp.firstOrder 1 (ψ₀ i)) ∧
      (∀ i : Fin 4, ContinuousOn (u i) (Ici 0)) := by
  obtain ⟨M₀, hM₀, hinv⟩ := exists_sum_bound_of_isGlobalStrongSCHRSolution r h𝒰 hψ₀
    (isGlobalStrongSCHRSolution_iff.mpr hu)
  let K_max : ℝ := r.Λ / schrMinDeathRate r + M₀
  have hK_pos : 0 < K_max := by have := div_pos r.Λ_pos (schrMinDeathRate_pos r); positivity
  have hΛ_le : r.Λ / r.η₁ ≤ K_max := by
    have h1 : r.Λ / r.η₁ ≤ r.Λ / schrMinDeathRate r :=
      div_le_div_of_nonneg_left r.Λ_pos.le (schrMinDeathRate_pos r)
        (by rw [schrMinDeathRate_def]; exact (min_le_left _ _).trans (min_le_left _ _))
    dsimp only [K_max]; linarith
  refine ⟨K_max, hK_pos, hΛ_le, fun t ht i ↦ ⟨(hinv t ht).1 i, ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr (hinv t ht).1, (hinv t ht).2] with x hnnx hsumx
    simp only [Pi.zero_apply] at hnnx
    have h1 := Finset.single_le_sum (fun k _ ↦ hnnx k) (Finset.mem_univ i)
    have h2 : M₀ * Real.exp (-schrMinDeathRate r * t) ≤ M₀ :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (by nlinarith [schrMinDeathRate_pos r])) hM₀).trans_eq (mul_one _)
    dsimp only [K_max]; linarith
  · obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu 1 zero_lt_one
    exact ((isStrongReactionDiffusionSolution_iff.mp hs).1 i).2
  · intro t₀ ht₀
    have hb : 0 < t₀ + 1 := by have := mem_Ici.mp ht₀; linarith
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu (t₀ + 1) hb
    obtain ⟨_, _, _, hsol, _, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb r.d_pos hs
    have hnhds : Icc (0 : ℝ) (t₀ + 1) ∈ 𝓝[Ici 0] t₀ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀)),
        self_mem_nhdsWithin] with y hy1 hy2
      exact ⟨mem_Ici.mp hy2, hy1.le⟩
    exact ((isLinearNeumannParabolicSolution_iff.mp (hsol i)).1.continuousWithinAt
      ⟨mem_Ici.mp ht₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds

private lemma tendsto_u2_u3_of_tendsto_u1
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (eqPt : Fin 4 → ℝ)
    (heq2 : -(r.η₃ + r.γ₂) * eqPt 2 + r.σ * eqPt 1 = 0)
    (heq3 : r.γ₁ * eqPt 1 + r.γ₂ * eqPt 2 - r.η₄ * eqPt 3 = 0)
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2} {u : Fin 4 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u)
    (ht1 : Tendsto (fun t ↦ ‖W1p.value (u 1 t - W1p.const (eqPt 1))‖) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖W1p.value (u 2 t - W1p.const (eqPt 2))‖) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ ‖W1p.value (u 3 t - W1p.const (eqPt 3))‖) atTop (𝓝 0) := by
  let w : Fin 4 → ℝ → W1p volume 𝒰 2 := fun i t ↦ u i t - W1p.const (eqPt i)
  let g₂ : ℝ → SpatialL2 𝒰 := fun s ↦ r.σ • W1p.value (w 1 s)
  have hg₂_tend : Tendsto (fun t ↦ ‖g₂ t‖) atTop (𝓝 0) := by
    simpa only [g₂, norm_smul, Real.norm_of_nonneg r.σ_pos.le, mul_zero] using ht1.const_mul r.σ
  have hsol₂ : ∀ b : ℝ, 0 < b → MemLp g₂ 2 (volume.restrict (Ioo 0 b)) ∧
      ∃ w' : ℝ → SpatialL2 𝒰, IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹
        (Wkp.firstOrder 1 (ψ₀ 2) - W1p.const (eqPt 2))
        (fun s ↦ r.d⁻¹ • (-((r.η₃ + r.γ₂) • W1p.value (w 2 s)) + g₂ s)) (w 2) w' :=
    fun b hb ↦ damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 2 (eqPt 2) (r.η₃ + r.γ₂)
      g₂ hb (by
        filter_upwards with s
        filter_upwards [Lp.coeFn_smul r.σ (W1p.value (w 1 s)),
          w1p_val_sub_const_ae_gs (u 1 s) (eqPt 1)] with x hsm hw1x
        rw [hsm, Pi.smul_apply, smul_eq_mul, hw1x, schrReaction_two]; linarith)
  have ht2 := tendsto_norm_zero_of_damped_linear_parabolic r.d_pos
    (by linarith [r.η₃_pos, r.γ₂_pos]) (fun b hb ↦ (hsol₂ b hb).2)
    (fun b hb ↦ (hsol₂ b hb).1) hg₂_tend
  let g₃ : ℝ → SpatialL2 𝒰 := fun s ↦ r.γ₁ • W1p.value (w 1 s) + r.γ₂ • W1p.value (w 2 s)
  have ht1' : Tendsto (fun t ↦ ‖W1p.value (w 1 t)‖) atTop (𝓝 0) := ht1
  have hg₃_sum_tend :
      Tendsto (fun t ↦ r.γ₁ * ‖W1p.value (w 1 t)‖ + r.γ₂ * ‖W1p.value (w 2 t)‖) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (ht1'.const_mul r.γ₁).add (ht2.const_mul r.γ₂)
  have hg₃_tend : Tendsto (fun t ↦ ‖g₃ t‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg₃_sum_tend
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun t ↦ (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg r.γ₁_pos.le,
          Real.norm_of_nonneg r.γ₂_pos.le]))
  have hsol₃ : ∀ b : ℝ, 0 < b → MemLp g₃ 2 (volume.restrict (Ioo 0 b)) ∧
      ∃ w' : ℝ → SpatialL2 𝒰, IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹
        (Wkp.firstOrder 1 (ψ₀ 3) - W1p.const (eqPt 3))
        (fun s ↦ r.d⁻¹ • (-(r.η₄ • W1p.value (w 3 s)) + g₃ s)) (w 3) w' := fun b hb ↦
    damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 3 (eqPt 3) r.η₄ g₃ hb (by
      filter_upwards with s
      filter_upwards [Lp.coeFn_add (r.γ₁ • W1p.value (w 1 s)) (r.γ₂ • W1p.value (w 2 s)),
        Lp.coeFn_smul r.γ₁ (W1p.value (w 1 s)), Lp.coeFn_smul r.γ₂ (W1p.value (w 2 s)),
        w1p_val_sub_const_ae_gs (u 1 s) (eqPt 1),
        w1p_val_sub_const_ae_gs (u 2 s) (eqPt 2)] with x ha3 hsm1 hsm2 hw1x hw2x
      rw [ha3, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hw1x, hw2x, schrReaction_three]; linarith)
  exact ⟨ht2, tendsto_norm_zero_of_damped_linear_parabolic r.d_pos r.η₄_pos
    (fun b hb ↦ (hsol₃ b hb).2) (fun b hb ↦ (hsol₃ b hb).1) hg₃_tend⟩

private lemma tendsto_l2EquilibriumDist_of_components
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (u : Fin 4 → ℝ → W1p volume 𝒰 2) (eqPt : Fin 4 → ℝ)
    (hcomp : ∀ i : Fin 4,
      Tendsto (fun t ↦ ‖W1p.value (u i t - W1p.const (eqPt i))‖) atTop (𝓝 0)) :
    Tendsto (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 4 (fun i ↦ W1p.value (u i t)) eqPt)
      atTop (𝓝 0) := by
  have hdist_eq : (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 4 (fun i ↦ W1p.value (u i t)) eqPt) =
      fun t ↦ Real.sqrt (∑ i : Fin 4, ‖W1p.value (u i t - W1p.const (eqPt i))‖ ^ 2) :=
    funext fun t ↦ by
      rw [l2EquilibriumDist_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [w1p_value_sub_const_eq]
  have hsum_tend : Tendsto
      (fun t ↦ ∑ i : Fin 4, ‖W1p.value (u i t - W1p.const (eqPt i))‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [Fin.sum_univ_four]
    have hz : ((0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 : ℝ) = 0 := by norm_num
    rw [← hz]
    exact ((((hcomp 0).pow 2).add ((hcomp 1).pow 2)).add ((hcomp 2).pow 2)).add ((hcomp 3).pow 2)
  rw [hdist_eq]
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsum_tend

private lemma setIntegral_Ioo_const_eq {b c : ℝ} (hb : 0 ≤ b) :
    ∫ _ in Ioo 0 b, c = b * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hb]

private lemma schrReaction_abs_le_of_bounds (r : EpidemicRates) {K_max : ℝ}
    (y : Fin 4 → ℝ) (hy : ∀ j : Fin 4, 0 ≤ y j ∧ y j ≤ K_max) (i : Fin 4) :
    |schrReaction r y i| ≤ r.Λ + r.β * K_max ^ 2 +
      (r.η₁ + r.η₂ + r.η₃ + r.η₄ + r.σ + r.γ₁ + r.γ₂) * K_max := by
  have hprod_le : r.β * y 0 * y 1 ≤ r.β * K_max ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (by nlinarith [(hy 0).1, (hy 0).2, (hy 1).1, (hy 1).2]) r.β_pos.le
  have hprod_nn : 0 ≤ r.β * y 0 * y 1 := mul_nonneg (mul_nonneg r.β_pos.le (hy 0).1) (hy 1).1
  have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3
  have hK : 0 ≤ K_max := (hy 0).1.trans (hy 0).2
  have := r.Λ_pos; have := r.β_pos; have := r.η₁_pos; have := r.η₂_pos
  have := r.η₃_pos; have := r.η₄_pos; have := r.σ_pos; have := r.γ₁_pos; have := r.γ₂_pos
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    schrReaction_zero, schrReaction_one, schrReaction_two, schrReaction_three] <;>
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma upper_lip_norm_sq_sub_const_of_ae_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) {K_max : ℝ} (hK : 0 < K_max)
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2} {u : Fin 4 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u)
    (hbds : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 4,
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K_max)
    (hcont : ∀ i : Fin 4, ContinuousOn (u i) (Ici 0)) (i : Fin 4) (c : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      ‖W1p.value (u i t - W1p.const c)‖ ^ 2 - ‖W1p.value (u i s - W1p.const c)‖ ^ 2 ≤
        M * (t - s) := by
  let vol : ℝ := volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let B_F : ℝ := r.Λ + r.β * K_max ^ 2 +
    (r.η₁ + r.η₂ + r.η₃ + r.η₄ + r.σ + r.γ₁ + r.γ₂) * K_max
  have hBF_nn : 0 ≤ B_F := by
    have := r.Λ_pos; have := r.β_pos; have := r.η₁_pos; have := r.η₂_pos
    have := r.η₃_pos; have := r.η₄_pos; have := r.σ_pos; have := r.γ₁_pos; have := r.γ₂_pos
    positivity
  let M : ℝ := 2 * (B_F * (K_max + |c|) * vol)
  have hvol_nn : 0 ≤ vol := measureReal_nonneg
  refine ⟨M, mul_nonneg two_pos.le (mul_nonneg (mul_nonneg hBF_nn (by positivity)) hvol_nn),
    fun s t hs hst ↦ ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  let b : ℝ := t - s
  have hb : 0 < b := sub_pos.mpr hst_lt
  have hsb : s + b = t := by dsimp only [b]; ring
  have := isFiniteMeasure_restrict_Ioo_gs 0 b
  obtain ⟨h_f, _, hh_mem, hsol_shift, hF_ae⟩ :=
    exists_linear_shift_sub_const_of_isGlobalStrong h𝒰 r.d_pos (schrReaction r) hu hs hb
      (fun _ ↦ c)
  let w : ℝ → W1p volume 𝒰 2 := fun τ ↦ u i τ - W1p.const c
  have hen := linearNeumannParabolic_polarized_energy_eq hb.le r.d_pos (hsol_shift i)
    (hsol_shift i) ⟨hb.le, le_rfl⟩
  simp only [hsb, real_inner_self_eq_norm_sq] at hen
  have hgrad_nn : 0 ≤ 2 * r.d * ∫ τ in (0 : ℝ)..b, ‖W1p.gradient (w (s + τ))‖ ^ 2 :=
    mul_nonneg (mul_pos two_pos r.d_pos).le
      (intervalIntegral.integral_nonneg hb.le fun _ _ ↦ sq_nonneg _)
  have hw_mem : MemLp (fun τ ↦ W1p.value (w (s + τ))) 2 (volume.restrict (Ioo 0 b)) :=
    ((continuousOn_w1p_value_sub_gs (hcont i) c).comp
      (continuous_const.add continuous_id).continuousOn fun τ hτ ↦
        mem_Ici.mpr (by change 0 ≤ s + τ; linarith [hτ.1])).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hin_int : IntervalIntegrable (fun τ ↦ ⟪h_f i τ, W1p.value (w (s + τ))⟫_ℝ) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr ((hh_mem i).integrable_inner hw_mem)
  have hinner_bd : ∀ᵐ τ ∂volume.restrict (Ioo 0 b),
      ⟪h_f i τ, W1p.value (w (s + τ))⟫_ℝ ≤ B_F * (K_max + |c|) * vol := by
    filter_upwards [hF_ae i, ae_restrict_mem measurableSet_Ioo] with τ hFτ hτ_oo
    have hhf_norm : ‖h_f i τ‖ ≤ B_F * Real.sqrt vol := by
      refine norm_spatialL2_le_const_mul_sqrt_vol hBF_nn ?_
      filter_upwards [hFτ, ae_all_iff.mpr fun j ↦ (hbds (s + τ) (by linarith [hτ_oo.1]) j).1,
        ae_all_iff.mpr fun j ↦ (hbds (s + τ) (by linarith [hτ_oo.1]) j).2] with x hx hnn hle
      rw [hx]; exact schrReaction_abs_le_of_bounds r _ (fun j ↦ ⟨hnn j, hle j⟩) i
    have hww_norm : ‖W1p.value (w (s + τ))‖ ≤ (K_max + |c|) * Real.sqrt vol := by
      refine norm_spatialL2_le_const_mul_sqrt_vol (by positivity) ?_
      filter_upwards [(hbds (s + τ) (by linarith [hτ_oo.1]) i).1,
        (hbds (s + τ) (by linarith [hτ_oo.1]) i).2,
        w1p_val_sub_const_ae_gs (u i (s + τ)) c] with x hx1 hx2 hsub
      rw [hsub]; exact (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg hx1]) le_rfl)
    calc ⟪h_f i τ, W1p.value (w (s + τ))⟫_ℝ ≤ ‖h_f i τ‖ * ‖W1p.value (w (s + τ))‖ :=
        real_inner_le_norm _ _
      _ ≤ (B_F * Real.sqrt vol) * ((K_max + |c|) * Real.sqrt vol) :=
        mul_le_mul hhf_norm hww_norm (norm_nonneg _) (by positivity)
      _ = B_F * (K_max + |c|) * vol := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt measureReal_nonneg]
  have hint_le : ∫ τ in (0 : ℝ)..b, ⟪h_f i τ, W1p.value (w (s + τ))⟫_ℝ ≤
      b * (B_F * (K_max + |c|) * vol) := by
    rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo,
      ← setIntegral_Ioo_const_eq hb.le]
    exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hin_int)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hinner_bd
  have hsum_int : ∫ τ in (0 : ℝ)..b,
      (⟪h_f i τ, W1p.value (w (s + τ))⟫_ℝ + ⟪h_f i τ, W1p.value (w (s + τ))⟫_ℝ) =
      2 * ∫ τ in (0 : ℝ)..b, ⟪h_f i τ, W1p.value (w (s + τ))⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsum_int] at hen; dsimp only [M, b] at hint_le ⊢; linarith

/-! ### Volterra Endemic Dissipation Bound -/

private lemma volterra_schr_pointwise_identity (r : EpidemicRates) {S C : ℝ}
    (hS : S ≠ 0) (hC : C ≠ 0) :
    let SStar := endemicEquilibrium r 0
    let CStar := endemicEquilibrium r 1
    (1 - SStar / S) * (r.Λ - r.β * S * C - r.η₁ * S) +
      (1 - CStar / C) * (r.β * S * C - (r.η₂ + r.σ + r.γ₁) * C) =
      -((r.η₁ + r.β * CStar) / S) * (S - SStar) ^ 2 := by
  rw [recruitment_eq_endemicEquilibrium r, ← mul_endemicEquilibrium_zero r]
  field_simp [hS, hC]; ring

private lemma endemic_volterra_integral_bound
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r)
    {K_max c₀ : ℝ} (hK : 0 < K_max) (hΛ_le : r.Λ / r.η₁ ≤ K_max) (hc₀ : 0 < c₀)
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2} {u : Fin 4 → ℝ → W1p volume 𝒰 2}
    (hψ₀ : ∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hc₀_le : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ 1) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u)
    (hbds : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 4,
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K_max)
    (hu0_init : ∀ i : Fin 4, u i 0 = Wkp.firstOrder 1 (ψ₀ i))
    (hcont : ∀ i : Fin 4, ContinuousOn (u i) (Ici 0)) :
    IntegrableOn (fun t ↦ ‖W1p.value (u 0 t - W1p.const (endemicEquilibrium r 0))‖ ^ 2)
      (Ici 1) volume ∧
    IntegrableOn (fun t ↦ ‖W1p.gradient (u 1 t)‖ ^ 2) (Ici 1) volume := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let SStar := endemicEquilibrium r 0
  let CStar := endemicEquilibrium r 1
  have hSStar_pos : 0 < SStar := (endemicEquilibrium_pos_iff r).mpr hR0 0
  have hCStar_pos : 0 < CStar := (endemicEquilibrium_pos_iff r).mpr hR0 1
  have hμ0 : μ ≠ 0 := fun h ↦ h𝒰.measure_pos.ne' (by simpa [μ, Measure.restrict_eq_zero] using h)
  have hc₀_le_K : c₀ ≤ K_max := by
    by_contra hgt; push Not at hgt
    have hfalse : ∀ᵐ _ ∂μ, False := by
      filter_upwards [hc₀_le, (hbds 0 le_rfl 1).2] with x hx1 hx2
      rw [← Wkp.value_firstOrder 1 (ψ₀ 1), ← hu0_init 1] at hx1
      exact absurd (hx1.trans hx2) (not_le.mpr hgt)
    exact hμ0 (Measure.measure_univ_eq_zero.mp ((ae_iff.mp hfalse).symm ▸ by simp))
  let α_S : ℝ := r.β * K_max + r.η₁
  have hαS_pos : 0 < α_S := by have := r.β_pos; have := r.η₁_pos; positivity
  let m_S : ℝ := (r.Λ / α_S) * (1 - Real.exp (-α_S))
  have hmS_pos : 0 < m_S :=
    mul_pos (div_pos r.Λ_pos hαS_pos) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hmS_le_K : m_S ≤ K_max := by
    have h1 : r.Λ / α_S ≤ r.Λ / r.η₁ := div_le_div_of_nonneg_left r.Λ_pos.le r.η₁_pos
      (by dsimp only [α_S]; linarith [mul_nonneg r.β_pos.le hK.le])
    have h2 : 1 - Real.exp (-α_S) ≤ 1 := by linarith [Real.exp_pos (-α_S)]
    exact (mul_le_mul_of_nonneg_left h2 (div_pos r.Λ_pos hαS_pos).le).trans
      ((mul_one _).le.trans (h1.trans hΛ_le))
  have hu0_floor : ∀ t : ℝ, 1 ≤ t → (fun _ : EuclideanSpace ℝ (Fin 2) ↦ m_S) ≤ᵐ[μ]
      (W1p.value (u 0 t) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu t ht_pos
    obtain ⟨h_f, _, _, hsol, hF, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰.isSmoothBoundedDomain ht_pos r.d_pos hs
    have hu0_nn : (fun _ ↦ (0 : ℝ)) ≤ᵐ[μ] W1p.value (Wkp.firstOrder 1 (ψ₀ 0)) := by
      rw [Wkp.value_firstOrder 1]; exact hψ₀ 0
    have hh0_low : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
        (fun x ↦ r.Λ - α_S * W1p.value (u 0 s) x) ≤ᵐ[μ] h_f 0 s := by
      filter_upwards [hF 0, ae_restrict_mem measurableSet_Ioo] with s hs_F hs_oo
      filter_upwards [hs_F, (hbds s hs_oo.1.le 0).1, (hbds s hs_oo.1.le 1).2] with x hx_F h0 h1
      rw [hx_F, schrReaction_zero]
      have hmul : r.β * W1p.value (u 0 s) x * W1p.value (u 1 s) x ≤
          (r.β * K_max) * W1p.value (u 0 s) x := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 r.β_pos.le) h0
      dsimp only [α_S]; linarith
    have hcmp := ae_ge_recruitment_floor_of_linear_lower h𝒰.isBounded ht_pos.le r.d_pos hαS_pos
      (hsol 0) hu0_nn hh0_low ⟨ht_pos.le, le_rfl⟩
    have hm_le : m_S ≤ (r.Λ / α_S) * (1 - Real.exp (-α_S * t)) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.mpr (by nlinarith : -α_S * t ≤ -α_S)])
        (div_pos r.Λ_pos hαS_pos).le
    exact hcmp.mono fun _ hx ↦ hm_le.trans hx
  let α_C : ℝ := r.η₂ + r.σ + r.γ₁
  have hαC_pos : 0 < α_C := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  have hu1_floor : ∀ T : ℝ, 1 ≤ T → ∀ t ∈ Icc 0 T,
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀ * Real.exp (-α_C * T)) ≤ᵐ[μ]
        (W1p.value (u 1 t) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun T hT t ht ↦ by
    have hT_pos : 0 < T := by linarith
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu T hT_pos
    obtain ⟨h_f, _, _, hsol, hF, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰.isSmoothBoundedDomain hT_pos r.d_pos hs
    have hu1_c0 : (fun _ ↦ c₀) ≤ᵐ[μ] W1p.value (Wkp.firstOrder 1 (ψ₀ 1)) := by
      rw [Wkp.value_firstOrder 1]; exact hc₀_le
    have hh1_low : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
        (fun x ↦ -α_C * W1p.value (u 1 s) x) ≤ᵐ[μ] h_f 1 s := by
      filter_upwards [hF 1, ae_restrict_mem measurableSet_Ioo] with s hs_F hs_oo
      filter_upwards [hs_F, (hbds s hs_oo.1.le 0).1, (hbds s hs_oo.1.le 1).1] with x hx_F h0 h1
      rw [hx_F, schrReaction_one]
      have := mul_nonneg (mul_nonneg r.β_pos.le h0) h1
      dsimp only [α_C]; linarith
    have hcmp := ae_ge_exp_mul_of_linear_lower h𝒰.isBounded hT_pos.le r.d_pos (hsol 1)
      hu1_c0 hh1_low ht
    have hle : c₀ * Real.exp (-α_C * T) ≤ c₀ * Real.exp (-α_C * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hc₀.le
    exact hcmp.mono fun _ hx ↦ hle.trans hx
  let W₁ : ℝ := (∫ x in ↑𝒰, volterraFun SStar (W1p.value (u 0 1) x)) +
    ∫ x in ↑𝒰, volterraFun CStar (W1p.value (u 1 1) x)
  have hW₁_nn : 0 ≤ W₁ := add_nonneg
    (integral_nonneg_of_ae ((hu0_floor 1 le_rfl).mono fun _ hx ↦
      volterraFun_nonneg hSStar_pos (hmS_pos.trans_le hx)))
    (integral_nonneg_of_ae ((hu1_floor 1 le_rfl 1 ⟨zero_le_one, le_rfl⟩).mono fun _ hx ↦
      volterraFun_nonneg hCStar_pos ((mul_pos hc₀ (Real.exp_pos _)).trans_le hx)))
  let k_S : ℝ := (r.η₁ + r.β * CStar) / K_max
  let k_grad : ℝ := r.d * CStar / K_max ^ 2
  have hkS_pos : 0 < k_S := by have := r.η₁_pos; have := r.β_pos; positivity
  have hkGrad_pos : 0 < k_grad := by have := r.d_pos; positivity
  have hvolt_bd : ∀ T : ℝ, 1 ≤ T → ∫ τ in (1 : ℝ)..T,
      (k_S * ‖W1p.value (u 0 τ - W1p.const SStar)‖ ^ 2 +
        k_grad * ‖W1p.gradient (u 1 τ)‖ ^ 2) ≤ W₁ := by
    intro T hT
    rcases eq_or_lt_of_le hT with rfl | hT_gt
    · simpa using hW₁_nn
    let b : ℝ := T - 1
    have hb : 0 < b := sub_pos.mpr hT_gt
    have h1b : 1 + b = T := by dsimp only [b]; ring
    have := isFiniteMeasure_restrict_Ioo_gs 0 b
    obtain ⟨h_f, u', hh_mem, hsol_shift, hF_ae⟩ :=
      exists_linear_shift_sub_const_of_isGlobalStrong h𝒰.isSmoothBoundedDomain r.d_pos
        (schrReaction r) hu zero_le_one hb 0
    have hsol0 : IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (u 0 1) (fun s ↦ r.d⁻¹ • h_f 0 s)
        (fun s ↦ u 0 (1 + s)) (u' 0) := by
      simpa only [Pi.zero_apply, w1p_const_zero_eq, sub_zero] using hsol_shift 0
    have hsol1 : IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (u 1 1) (fun s ↦ r.d⁻¹ • h_f 1 s)
        (fun s ↦ u 1 (1 + s)) (u' 1) := by
      simpa only [Pi.zero_apply, w1p_const_zero_eq, sub_zero] using hsol_shift 1
    let m_C : ℝ := c₀ * Real.exp (-α_C * T)
    have hmC_pos : 0 < m_C := mul_pos hc₀ (Real.exp_pos _)
    have hmC_le_K : m_C ≤ K_max :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hc₀.le).trans
        ((mul_one _).le.trans hc₀_le_K)
    have hbds0 : ∀ s ∈ Icc 0 b, ∀ᵐ x ∂μ,
        m_S ≤ W1p.value (u 0 (1 + s)) x ∧ W1p.value (u 0 (1 + s)) x ≤ K_max := fun s hs ↦
      (hu0_floor (1 + s) (by linarith [hs.1])).and (hbds (1 + s) (by linarith [hs.1]) 0).2
    have hbds1 : ∀ s ∈ Icc 0 b, ∀ᵐ x ∂μ,
        m_C ≤ W1p.value (u 1 (1 + s)) x ∧ W1p.value (u 1 (1 + s)) x ≤ K_max := fun s hs ↦
      (hu1_floor T hT (1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).and
        (hbds (1 + s) (by linarith [hs.1]) 1).2
    let A0 : ℝ → ℝ := fun s ↦ ∫ x in ↑𝒰, (1 - SStar / W1p.value (u 0 (1 + s)) x) * h_f 0 s x
    let D0 : ℝ → ℝ := fun s ↦ r.d * SStar * ∫ x in ↑𝒰,
      ‖W1p.gradient (u 0 (1 + s)) x‖ ^ 2 / (W1p.value (u 0 (1 + s)) x) ^ 2
    let A1 : ℝ → ℝ := fun s ↦ ∫ x in ↑𝒰, (1 - CStar / W1p.value (u 1 (1 + s)) x) * h_f 1 s x
    let D1 : ℝ → ℝ := fun s ↦ r.d * CStar * ∫ x in ↑𝒰,
      ‖W1p.gradient (u 1 (1 + s)) x‖ ^ 2 / (W1p.value (u 1 (1 + s)) x) ^ 2
    have hv0 := volterra_parabolic_dissipation_eq h𝒰.isBounded hb.le r.d_pos hSStar_pos
      hmS_pos hmS_le_K hsol0 hbds0 ⟨hb.le, le_rfl⟩
    have hv1 := volterra_parabolic_dissipation_eq h𝒰.isBounded hb.le r.d_pos hCStar_pos
      hmC_pos hmC_le_K hsol1 hbds1 ⟨hb.le, le_rfl⟩
    simp only [h1b] at hv0 hv1
    have hT0_nn : 0 ≤ ∫ x in ↑𝒰, volterraFun SStar (W1p.value (u 0 T) x) :=
      integral_nonneg_of_ae ((hbds0 b ⟨hb.le, le_rfl⟩).mono fun _ hx ↦
        volterraFun_nonneg hSStar_pos (hmS_pos.trans_le (by simpa [h1b] using hx.1)))
    have hT1_nn : 0 ≤ ∫ x in ↑𝒰, volterraFun CStar (W1p.value (u 1 T) x) :=
      integral_nonneg_of_ae ((hbds1 b ⟨hb.le, le_rfl⟩).mono fun _ hx ↦
        volterraFun_nonneg hCStar_pos (hmC_pos.trans_le (by simpa [h1b] using hx.1)))
    have hsc : ∀ i : Fin 4, ContinuousOn (fun s ↦ u i (1 + s)) (Icc 0 b) := fun i ↦
      (hcont i).comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
        mem_Ici.mpr (by change 0 ≤ 1 + s; linarith [hs.1])
    have hi_A0 := intervalIntegrable_volterra_forcing hb.le hSStar_pos hmS_pos (hh_mem 0) (hsc 0)
      fun s hs ↦ (hbds0 s hs).mono fun _ h ↦ h.1
    have hi_A1 := intervalIntegrable_volterra_forcing hb.le hCStar_pos hmC_pos (hh_mem 1) (hsc 1)
      fun s hs ↦ (hbds1 s hs).mono fun _ h ↦ h.1
    have hw_c : ∀ i : Fin 4, ContinuousOn (fun s ↦ W1p.value (u i (1 + s))) (Icc 0 b) := fun i ↦
      ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
        (hsc i)).congr fun _ _ ↦ (W1p.valueL_apply _).symm
    have hg_c : ∀ i : Fin 4, ContinuousOn (fun s ↦ W1p.gradient (u i (1 + s))) (Icc 0 b) :=
      fun i ↦ continuousOn_w1p_gradient_gs (hsc i)
    have hi_D0 : IntervalIntegrable D0 volume 0 b :=
      (continuousOn_const.mul (continuousOn_norm_sq_div_sq_of_continuousOn hmS_pos
        (hw_c 0) (hg_c 0) fun s hs ↦ (hbds0 s hs).mono fun _ h ↦ h.1)).intervalIntegrable_of_Icc
        hb.le
    have hi_D1 : IntervalIntegrable D1 volume 0 b :=
      (continuousOn_const.mul (continuousOn_norm_sq_div_sq_of_continuousOn hmC_pos
        (hw_c 1) (hg_c 1) fun s hs ↦ (hbds1 s hs).mono fun _ h ↦ h.1)).intervalIntegrable_of_Icc
        hb.le
    let lhsFn : ℝ → ℝ := fun s ↦
      k_S * ‖W1p.value (u 0 (1 + s) - W1p.const SStar)‖ ^ 2 +
        k_grad * ‖W1p.gradient (u 1 (1 + s))‖ ^ 2
    have hi_lhs : IntervalIntegrable lhsFn volume 0 b :=
      ((continuousOn_const.mul ((continuousOn_w1p_value_sub_gs (hsc 0) SStar).norm.pow 2)).add
        (continuousOn_const.mul ((hg_c 1).norm.pow 2))).intervalIntegrable_of_Icc hb.le
    have hpt_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 b), lhsFn s ≤ -((A0 s - D0 s) + (A1 s - D1 s)) := by
      filter_upwards [hF_ae 0, hF_ae 1, ae_restrict_mem measurableSet_Ioo] with s hs0 hs1 hs_oo
      have hs_icc : s ∈ Icc 0 b := Ioo_subset_Icc_self hs_oo
      have hA_eq : -(A0 s + A1 s) = ∫ x in ↑𝒰, ((r.η₁ + r.β * CStar) / W1p.value (u 0 (1 + s)) x) *
            (W1p.value (u 0 (1 + s)) x - SStar) ^ 2 := by
        dsimp only [A0, A1]
        rw [← integral_add
            (integrable_volterra_forcing_spatial hSStar_pos hmS_pos _ _
              ((hbds0 s hs_icc).mono fun _ h ↦ h.1))
            (integrable_volterra_forcing_spatial hCStar_pos hmC_pos _ _
              ((hbds1 s hs_icc).mono fun _ h ↦ h.1)), ← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [hs0, hs1, hbds0 s hs_icc, hbds1 s hs_icc] with x hx0 hx1 hb0 hb1
        rw [hx0, hx1, schrReaction_zero, schrReaction_one]
        have hid := volterra_schr_pointwise_identity r
          (hmS_pos.trans_le hb0.1).ne' (hmC_pos.trans_le hb1.1).ne'
        change -((1 - SStar / W1p.value (u 0 (1 + s)) x) * _ +
          (1 - CStar / W1p.value (u 1 (1 + s)) x) * _) = _
        rw [hid]; ring
      have hA_ge : k_S * ‖W1p.value (u 0 (1 + s) - W1p.const SStar)‖ ^ 2 ≤
          ∫ x in ↑𝒰, ((r.η₁ + r.β * CStar) / W1p.value (u 0 (1 + s)) x) *
            (W1p.value (u 0 (1 + s)) x - SStar) ^ 2 := by
        have hsq_eq : ‖W1p.value (u 0 (1 + s) - W1p.const SStar)‖ ^ 2 =
            ∫ x in ↑𝒰, (W1p.value (u 0 (1 + s)) x - SStar) ^ 2 := by
          rw [← W1p.integral_value_sq_eq_norm_value_sq]
          exact integral_congr_ae ((w1p_val_sub_const_ae_gs (u 0 (1 + s)) SStar).mono fun _ h ↦
            by dsimp only; rw [h])
        rw [hsq_eq, ← integral_const_mul]
        have hm2 := ((Lp.memLp (W1p.value (u 0 (1 + s)))).sub (memLp_const SStar)).integrable_sq
        have hbd_r : ∀ᵐ x ∂μ, ‖(r.η₁ + r.β * CStar) / W1p.value (u 0 (1 + s)) x‖ ≤
            (r.η₁ + r.β * CStar) / m_S := (hbds0 s hs_icc).mono fun x hx ↦ by
          have hnum : 0 < r.η₁ + r.β * CStar := by
            have := r.η₁_pos; have := r.β_pos; positivity
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hnum, abs_of_pos (hmS_pos.trans_le hx.1)]
          exact div_le_div_of_nonneg_left hnum.le hmS_pos hx.1
        have hint_rhs : Integrable (fun x ↦ ((r.η₁ + r.β * CStar) / W1p.value (u 0 (1 + s)) x) *
            (W1p.value (u 0 (1 + s)) x - SStar) ^ 2) μ := hm2.bdd_mul
          (((measurable_const.div measurable_id).comp_aemeasurable
            (Lp.aestronglyMeasurable (W1p.value (u 0 (1 + s)))).aemeasurable).aestronglyMeasurable)
          hbd_r
        refine integral_mono_ae (hm2.const_mul _) hint_rhs ((hbds0 s hs_icc).mono fun _ hx ↦ ?_)
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
          (by have := r.η₁_pos; have := r.β_pos; positivity) (hmS_pos.trans_le hx.1) hx.2)
          (sq_nonneg _)
      have hD0_nn : 0 ≤ D0 s := mul_nonneg (by have := r.d_pos; positivity)
        (integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      have hD1_ge : k_grad * ‖W1p.gradient (u 1 (1 + s))‖ ^ 2 ≤ D1 s := by
        dsimp only [D1]
        have hkeq : k_grad * ∫ x in ↑𝒰, ‖W1p.gradient (u 1 (1 + s)) x‖ ^ 2 = r.d * CStar *
            ∫ x in ↑𝒰, ‖W1p.gradient (u 1 (1 + s)) x‖ ^ 2 / K_max ^ 2 := by
          rw [← integral_const_mul, ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [k_grad]; ring)
        rw [← Lp.integral_norm_sq_eq_norm_sq, hkeq]
        refine mul_le_mul_of_nonneg_left (integral_mono_ae
          (((Lp.memLp (W1p.gradient (u 1 (1 + s)))).integrable_norm_pow two_ne_zero).div_const _)
          ((((Lp.memLp (W1p.gradient (u 1 (1 + s)))).integrable_norm_pow
              two_ne_zero).const_mul (m_C⁻¹ ^ 2)).mono'
            ((((Lp.aestronglyMeasurable _).norm.pow 2).aemeasurable.div
              ((Lp.aestronglyMeasurable (W1p.value (u 1 (1 + s)))).aemeasurable.pow_const
                2)).aestronglyMeasurable) ((hbds1 s hs_icc).mono fun _ hx ↦ by
              rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), div_eq_mul_inv,
                mul_comm, ← inv_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr
                (hmC_pos.le.trans hx.1)) (inv_anti₀ hmC_pos hx.1) 2) (sq_nonneg _)))
          ((hbds1 s hs_icc).mono fun _ hx ↦ div_le_div_of_nonneg_left (sq_nonneg _)
            (pow_pos (hmC_pos.trans_le hx.1) 2) (pow_le_pow_left₀ (hmC_pos.le.trans hx.1) hx.2 2)))
          (by have := r.d_pos; positivity)
      dsimp only [lhsFn]; linarith [hA_eq]
    have hrhs_int : IntervalIntegrable (fun s ↦ -((A0 s - D0 s) + (A1 s - D1 s))) volume 0 b :=
      ((hi_A0.sub hi_D0).add (hi_A1.sub hi_D1)).neg
    have hle_rhs : ∫ s in (0 : ℝ)..b, lhsFn s ≤ W₁ := by
      rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
      have hmono := integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hi_lhs)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hrhs_int) hpt_ae
      have hrhs_eq : ∫ s in Ioo 0 b, -((A0 s - D0 s) + (A1 s - D1 s)) =
          -((∫ s in (0 : ℝ)..b, (A0 s - D0 s)) + (∫ s in (0 : ℝ)..b, (A1 s - D1 s))) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le,
          intervalIntegral.integral_neg, intervalIntegral.integral_add (hi_A0.sub hi_D0)
            (hi_A1.sub hi_D1)]
      change (∫ x in ↑𝒰, volterraFun SStar (W1p.value (u 0 T) x)) -
          (∫ x in ↑𝒰, volterraFun SStar (W1p.value (u 0 1) x)) = ∫ s in (0 : ℝ)..b, (A0 s - D0 s)
        at hv0
      change (∫ x in ↑𝒰, volterraFun CStar (W1p.value (u 1 T) x)) -
          (∫ x in ↑𝒰, volterraFun CStar (W1p.value (u 1 1) x)) = ∫ s in (0 : ℝ)..b, (A1 s - D1 s)
        at hv1
      linarith
    have hshift := intervalIntegral.integral_comp_add_left (fun τ ↦
      k_S * ‖W1p.value (u 0 τ - W1p.const SStar)‖ ^ 2 + k_grad * ‖W1p.gradient (u 1 τ)‖ ^ 2)
      1 (a := 0) (b := b)
    rw [add_zero, h1b] at hshift; exact hshift.symm.le.trans hle_rhs
  have hf0_c : ContinuousOn (fun t ↦ ‖W1p.value (u 0 t - W1p.const SStar)‖ ^ 2) (Ici 1) :=
    (continuousOn_w1p_value_sub_gs ((hcont 0).mono (Ici_subset_Ici.mpr zero_le_one))
      SStar).norm.pow 2
  have hg1_c : ContinuousOn (fun t ↦ ‖W1p.gradient (u 1 t)‖ ^ 2) (Ici 1) :=
    (continuousOn_w1p_gradient_gs ((hcont 1).mono (Ici_subset_Ici.mpr zero_le_one))).norm.pow 2
  have hsplit : ∀ T : ℝ, 1 ≤ T →
      k_S * (∫ τ in (1 : ℝ)..T, ‖W1p.value (u 0 τ - W1p.const SStar)‖ ^ 2) +
        k_grad * (∫ τ in (1 : ℝ)..T, ‖W1p.gradient (u 1 τ)‖ ^ 2) ≤ W₁ := fun T hT ↦ by
    have hle := hvolt_bd T hT
    rwa [intervalIntegral.integral_add
        ((hf0_c.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT |>.const_mul k_S)
        ((hg1_c.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT |>.const_mul k_grad),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  refine ⟨integrableOn_Ici_of_nonneg_integral_le (B := W₁ / k_S) (fun _ _ ↦ sq_nonneg _)
      (fun T _ ↦ IntegrableOn.mono_set ((hf0_c.mono Icc_subset_Ici_self).integrableOn_Icc
        (μ := volume)) Ioc_subset_Icc_self) (fun T hT ↦ ?_),
    integrableOn_Ici_of_nonneg_integral_le (B := W₁ / k_grad) (fun _ _ ↦ sq_nonneg _)
      (fun T _ ↦ IntegrableOn.mono_set ((hg1_c.mono Icc_subset_Ici_self).integrableOn_Icc
        (μ := volume)) Ioc_subset_Icc_self) (fun T hT ↦ ?_)⟩
  · have hnn : 0 ≤ k_grad * ∫ τ in (1 : ℝ)..T, ‖W1p.gradient (u 1 τ)‖ ^ 2 :=
      mul_nonneg hkGrad_pos.le (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    exact (le_div_iff₀' hkS_pos).mpr (by linarith [hsplit T hT])
  · have hnn : 0 ≤ k_S * ∫ τ in (1 : ℝ)..T, ‖W1p.value (u 0 τ - W1p.const SStar)‖ ^ 2 :=
      mul_nonneg hkS_pos.le (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    exact (le_div_iff₀' hkGrad_pos).mpr (by linarith [hsplit T hT])

private lemma endemic_u1_mean_tendsto_zero
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r) {K_max : ℝ} (hK : 0 < K_max)
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2} {u : Fin 4 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u)
    (hbds : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 4,
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K_max)
    (hcont : ∀ i : Fin 4, ContinuousOn (u i) (Ici 0))
    (hu0_tend : Tendsto (fun t ↦ ‖W1p.value (u 0 t - W1p.const (endemicEquilibrium r 0))‖)
      atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      W1p.value (u 1 t - W1p.const (endemicEquilibrium r 1)) x) atTop (𝓝 0) := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let SStar := endemicEquilibrium r 0
  let CStar := endemicEquilibrium r 1
  have hSStar_pos : 0 < SStar := (endemicEquilibrium_pos_iff r).mpr hR0 0
  have hCStar_pos : 0 < CStar := (endemicEquilibrium_pos_iff r).mpr hR0 1
  let w₀ : ℝ → W1p volume 𝒰 2 := fun t ↦ u 0 t - W1p.const SStar
  let w₁ : ℝ → W1p volume 𝒰 2 := fun t ↦ u 1 t - W1p.const CStar
  let X : ℝ → ℝ := fun t ↦ ∫ x in ↑𝒰, W1p.value (w₀ t) x
  let Y : ℝ → ℝ := fun t ↦ ∫ x in ↑𝒰, W1p.value (w₁ t) x
  let vol : ℝ := volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let C₁ : ℝ := ‖Lp.const 2 μ (1 : ℝ)‖
  have hY_cont : ContinuousOn Y (Ici 0) := by
    rw [show Y = (innerSL ℝ (Lp.const 2 μ (1 : ℝ))) ∘ fun t ↦ W1p.value (w₁ t) from
      funext fun t ↦ (inner_spatialL2_const_one _).symm]
    exact (innerSL ℝ _).continuous.comp_continuousOn (continuousOn_w1p_value_sub_gs (hcont 1) CStar)
  let B_F : ℝ := r.Λ + r.β * K_max ^ 2 +
    (r.η₁ + r.η₂ + r.η₃ + r.η₄ + r.σ + r.γ₁ + r.γ₂) * K_max
  have hBF_nn : 0 ≤ B_F := by
    have := r.Λ_pos; have := r.β_pos; have := r.η₁_pos; have := r.η₂_pos
    have := r.η₃_pos; have := r.η₄_pos; have := r.σ_pos; have := r.γ₁_pos; have := r.γ₂_pos
    positivity
  have hY_lip : ∀ s t : ℝ, 0 ≤ s → s ≤ t → |Y t - Y s| ≤ (B_F * vol) * (t - s) := by
    intro s t hs hst
    rcases eq_or_lt_of_le hst with rfl | hst_lt; · simp
    let b : ℝ := t - s
    have hb : 0 < b := sub_pos.mpr hst_lt
    have hsb : s + b = t := by dsimp only [b]; ring
    have := isFiniteMeasure_restrict_Ioo_gs 0 b
    obtain ⟨h_f, _, hh_mem, hsol_shift, hF_ae⟩ := exists_linear_shift_sub_const_of_isGlobalStrong
      h𝒰 r.d_pos (schrReaction r) hu hs hb (endemicEquilibrium r)
    have heq := integral_linearNeumannParabolic_eq h𝒰.isBounded hb.le r.d_pos (hsol_shift 1)
      le_rfl hb.le le_rfl
    simp only [add_zero, hsb] at heq
    change Y t - Y s = ∫ τ in (0 : ℝ)..b, ∫ x in ↑𝒰, h_f 1 τ x at heq
    have hi_int := intervalIntegrable_spatialIntegral_of_memLp hb.le (hh_mem 1)
    have hbd_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 b), |∫ x in ↑𝒰, h_f 1 τ x| ≤ B_F * vol := by
      filter_upwards [hF_ae 1, ae_restrict_mem measurableSet_Ioo] with τ hFτ hτ_oo
      have hpt : ∀ᵐ x ∂μ, |h_f 1 τ x| ≤ B_F := by
        filter_upwards [hFτ, ae_all_iff.mpr fun j ↦ (hbds (s + τ) (by linarith [hτ_oo.1]) j).1,
          ae_all_iff.mpr fun j ↦ (hbds (s + τ) (by linarith [hτ_oo.1]) j).2] with x hx hnn hle
        rw [hx]; exact schrReaction_abs_le_of_bounds r _ (fun j ↦ ⟨hnn j, hle j⟩) 1
      calc |∫ x in ↑𝒰, h_f 1 τ x| = ‖∫ x in ↑𝒰, h_f 1 τ x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in ↑𝒰, ‖h_f 1 τ x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in ↑𝒰, B_F := integral_mono_ae ((Lp.memLp (h_f 1 τ)).integrable one_le_two).norm
            (integrable_const _) (hpt.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
        _ = B_F * vol := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [heq, ← Real.norm_eq_abs]
    calc ‖∫ τ in (0 : ℝ)..b, ∫ x in ↑𝒰, h_f 1 τ x‖
        ≤ ∫ τ in (0 : ℝ)..b, ‖∫ x in ↑𝒰, h_f 1 τ x‖ :=
          intervalIntegral.norm_integral_le_integral_norm hb.le
      _ ≤ b * (B_F * vol) := by
          rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo,
            ← setIntegral_Ioo_const_eq hb.le]
          exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp
            hi_int.norm) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            (hbd_ae.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
      _ = (B_F * vol) * (t - s) := by dsimp only [b]; ring
  refine tendsto_zero_of_intervalIntegral_tendsto_and_lip (mul_nonneg hBF_nn measureReal_nonneg)
    hY_cont hY_lip fun h hh ↦ ?_
  let A : ℝ := r.β * SStar
  have hA_pos : 0 < A := mul_pos r.β_pos hSStar_pos
  let M₂ : ℝ := (r.η₁ + r.β * CStar) * C₁ + r.β * ((K_max + CStar) * Real.sqrt vol)
  have hM₂_nn : 0 ≤ M₂ := by have := r.η₁_pos; have := r.β_pos; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (A * ε) / (2 * (2 * C₁ + h * M₂) + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hu0_tend δ hδ_pos
  refine ⟨max 0 T₁, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht1 : T₁ ≤ t := (le_max_right _ _).trans ht
  have := isFiniteMeasure_restrict_Ioo_gs 0 h
  obtain ⟨h_f, _, hh_mem, hsol_shift, hF_ae⟩ :=
    exists_linear_shift_sub_const_of_isGlobalStrong h𝒰 r.d_pos (schrReaction r) hu ht0 hh
      (endemicEquilibrium r)
  have heq_X := integral_linearNeumannParabolic_eq h𝒰.isBounded hh.le r.d_pos (hsol_shift 0)
    le_rfl hh.le le_rfl
  simp only [add_zero] at heq_X
  change X (t + h) - X t = ∫ τ in (0 : ℝ)..h, ∫ x in ↑𝒰, h_f 0 τ x at heq_X
  have hw0_c : ContinuousOn (fun τ ↦ W1p.value (w₀ (t + τ))) (Icc 0 h) :=
    (continuousOn_w1p_value_sub_gs (hcont 0) SStar).comp
      (continuous_const.add continuous_id).continuousOn fun τ hτ ↦
        mem_Ici.mpr (by change 0 ≤ t + τ; linarith [hτ.1])
  have hw1_c : ContinuousOn (fun τ ↦ W1p.value (w₁ (t + τ))) (Icc 0 h) :=
    (continuousOn_w1p_value_sub_gs (hcont 1) CStar).comp
      (continuous_const.add continuous_id).continuousOn fun τ hτ ↦
        mem_Ici.mpr (by change 0 ≤ t + τ; linarith [hτ.1])
  have hi_X : IntervalIntegrable (fun τ ↦ X (t + τ)) volume 0 h := by
    have heq : (fun τ ↦ X (t + τ)) = (innerSL ℝ (Lp.const 2 μ (1 : ℝ))) ∘
        fun τ ↦ W1p.value (w₀ (t + τ)) := funext fun τ ↦ (inner_spatialL2_const_one _).symm
    rw [heq]
    exact ((innerSL ℝ _).continuous.comp_continuousOn hw0_c).intervalIntegrable_of_Icc hh.le
  have hi_XY : IntervalIntegrable
      (fun τ ↦ ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ) volume 0 h :=
    (hw0_c.inner hw1_c).intervalIntegrable_of_Icc hh.le
  have hhf0_int := intervalIntegrable_spatialIntegral_of_memLp hh.le (hh_mem 0)
  have hid_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 h), A * Y (t + τ) =
      -(∫ x in ↑𝒰, h_f 0 τ x) - (r.η₁ + r.β * CStar) * X (t + τ) -
        r.β * ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ := by
    filter_upwards [hF_ae 0] with τ hFτ
    have hi0 : Integrable (fun x ↦ h_f 0 τ x) μ := (Lp.memLp _).integrable one_le_two
    have hi1 : Integrable (fun x ↦ (r.η₁ + r.β * CStar) * W1p.value (w₀ (t + τ)) x) μ :=
      ((Lp.memLp _).integrable one_le_two).const_mul _
    have hi2 : Integrable (fun x ↦ A * W1p.value (w₁ (t + τ)) x) μ :=
      ((Lp.memLp _).integrable one_le_two).const_mul _
    have hi3 : Integrable (fun x ↦ r.β * (W1p.value (w₀ (t + τ)) x *
        W1p.value (w₁ (t + τ)) x)) μ := ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _
    have hi01 : Integrable (fun x ↦ h_f 0 τ x +
        (r.η₁ + r.β * CStar) * W1p.value (w₀ (t + τ)) x) μ := hi0.add hi1
    have hi012 : Integrable (fun x ↦ h_f 0 τ x +
        (r.η₁ + r.β * CStar) * W1p.value (w₀ (t + τ)) x + A * W1p.value (w₁ (t + τ)) x) μ :=
      hi01.add hi2
    have hzero : ∫ x, (h_f 0 τ x + (r.η₁ + r.β * CStar) * W1p.value (w₀ (t + τ)) x +
        A * W1p.value (w₁ (t + τ)) x +
        r.β * (W1p.value (w₀ (t + τ)) x * W1p.value (w₁ (t + τ)) x)) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hFτ, w1p_val_sub_const_ae_gs (u 0 (t + τ)) SStar,
        w1p_val_sub_const_ae_gs (u 1 (t + τ)) CStar] with x hx hw0x hw1x
      simp only [Pi.zero_apply]
      rw [hx, schrReaction_zero, hw0x, hw1x, recruitment_eq_endemicEquilibrium r]
      dsimp only [A, SStar, CStar]; ring
    rw [integral_add hi012 hi3, integral_add hi01 hi2, integral_add hi0 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul] at hzero
    have hinner_w : ∫ x in ↑𝒰, W1p.value (w₀ (t + τ)) x * W1p.value (w₁ (t + τ)) x =
        ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun _ ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hinner_w] at hzero
    change (∫ x in ↑𝒰, h_f 0 τ x) + (r.η₁ + r.β * CStar) * X (t + τ) + A * Y (t + τ) +
      r.β * ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ = 0 at hzero
    linarith
  have hA_int : A * ∫ τ in (0 : ℝ)..h, Y (t + τ) =
      -(X (t + h) - X t) - (r.η₁ + r.β * CStar) * (∫ τ in (0 : ℝ)..h, X (t + τ)) -
        r.β * ∫ τ in (0 : ℝ)..h, ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ := by
    have h1 : ∫ τ in (0 : ℝ)..h, A * Y (t + τ) =
        ∫ τ in (0 : ℝ)..h, (-(∫ x in ↑𝒰, h_f 0 τ x) - (r.η₁ + r.β * CStar) * X (t + τ) -
          r.β * ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ) := by
      rw [intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_of_le hh.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hid_ae
    have hi_neg : IntervalIntegrable (fun τ ↦ -∫ x in ↑𝒰, h_f 0 τ x) volume 0 h := hhf0_int.neg
    have hi_c1 : IntervalIntegrable (fun τ ↦ (r.η₁ + r.β * CStar) * X (t + τ)) volume 0 h :=
      hi_X.const_mul _
    have hi_c2 : IntervalIntegrable
        (fun τ ↦ r.β * ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ) volume 0 h :=
      hi_XY.const_mul _
    rwa [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hi_neg.sub hi_c1) hi_c2,
      intervalIntegral.integral_sub hi_neg hi_c1, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← heq_X] at h1
  have hw0_lt : ∀ s : ℝ, t ≤ s → ‖W1p.value (w₀ s)‖ < δ := fun s hs ↦ by
    have hlt := hT₁ s (ht1.trans hs)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  have hX_bd : ∀ s : ℝ, t ≤ s → |X s| ≤ C₁ * δ := fun s hs ↦
    (abs_integral_spatialL2_le_const_mul_norm _).trans
      (mul_le_mul_of_nonneg_left (hw0_lt s hs).le (norm_nonneg _))
  have hXY_bd : ∀ s : ℝ, t ≤ s →
      |⟪W1p.value (w₀ s), W1p.value (w₁ s)⟫_ℝ| ≤ δ * ((K_max + CStar) * Real.sqrt vol) :=
    fun s hs ↦ by
      have hw1_norm : ‖W1p.value (w₁ s)‖ ≤ (K_max + CStar) * Real.sqrt vol := by
        refine norm_spatialL2_le_const_mul_sqrt_vol (by positivity) ?_
        filter_upwards [(hbds s (ht0.trans hs) 1).1, (hbds s (ht0.trans hs) 1).2,
          w1p_val_sub_const_ae_gs (u 1 s) CStar] with x h1n h1l hsub
        rw [hsub]; exact (abs_sub _ _).trans
          (add_le_add (by rwa [abs_of_nonneg h1n]) (abs_of_pos hCStar_pos).le)
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hw0_lt s hs).le hw1_norm (norm_nonneg _) hδ_pos.le)
  have hint_X_bd : |∫ τ in (0 : ℝ)..h, X (t + τ)| ≤ h * (C₁ * δ) :=
    ((Real.norm_eq_abs _).symm.le.trans
      (intervalIntegral.norm_integral_le_integral_norm hh.le)).trans
      ((intervalIntegral.integral_mono_on hh.le hi_X.norm intervalIntegrable_const
        fun τ hτ ↦ hX_bd (t + τ) (by linarith [hτ.1])).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]))
  have hint_XY_bd : |∫ τ in (0 : ℝ)..h, ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ| ≤
      h * (δ * ((K_max + CStar) * Real.sqrt vol)) :=
    ((Real.norm_eq_abs _).symm.le.trans
      (intervalIntegral.norm_integral_le_integral_norm hh.le)).trans
      ((intervalIntegral.integral_mono_on hh.le hi_XY.norm intervalIntegrable_const
        fun τ hτ ↦ hXY_bd (t + τ) (by linarith [hτ.1])).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]))
  have hA_abs : A * |∫ τ in (0 : ℝ)..h, Y (t + τ)| < A * ε := by
    have hηC_pos : 0 < r.η₁ + r.β * CStar := by have := r.η₁_pos; have := r.β_pos; positivity
    have hXdiff : |X (t + h) - X t| ≤ 2 * C₁ * δ :=
      (abs_sub _ _).trans (by linarith [hX_bd (t + h) (by linarith), hX_bd t le_rfl])
    have htri : |A * ∫ τ in (0 : ℝ)..h, Y (t + τ)| ≤ |X (t + h) - X t| +
        (r.η₁ + r.β * CStar) * |∫ τ in (0 : ℝ)..h, X (t + τ)| +
          r.β * |∫ τ in (0 : ℝ)..h, ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ| := by
      rw [hA_int, sub_eq_add_neg, sub_eq_add_neg]
      have h1 := abs_add_le (-(X (t + h) - X t) +
          -((r.η₁ + r.β * CStar) * ∫ τ in (0 : ℝ)..h, X (t + τ)))
        (-(r.β * ∫ τ in (0 : ℝ)..h, ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ))
      have h2 := abs_add_le (-(X (t + h) - X t))
        (-((r.η₁ + r.β * CStar) * ∫ τ in (0 : ℝ)..h, X (t + τ)))
      rw [abs_neg, abs_mul, abs_of_pos r.β_pos] at h1
      rw [abs_neg, abs_neg, abs_mul, abs_of_pos hηC_pos] at h2; linarith
    have hm1 := mul_le_mul_of_nonneg_left hint_X_bd hηC_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hint_XY_bd r.β_pos.le
    have hden : 0 < 2 * (2 * C₁ + h * M₂) + 1 := by positivity
    have hle_M : |X (t + h) - X t| + (r.η₁ + r.β * CStar) * |∫ τ in (0 : ℝ)..h, X (t + τ)| +
        r.β * |∫ τ in (0 : ℝ)..h, ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ| ≤
        (2 * C₁ + h * M₂) * δ := by
      have halg : 2 * C₁ * δ + (r.η₁ + r.β * CStar) * (h * (C₁ * δ)) +
          r.β * (h * (δ * ((K_max + CStar) * Real.sqrt vol))) = (2 * C₁ + h * M₂) * δ := by
        dsimp only [M₂]; ring
      linarith
    have hlt_eps : (2 * C₁ + h * M₂) * δ < A * ε := by
      calc (2 * C₁ + h * M₂) * δ
          ≤ (2 * (2 * C₁ + h * M₂) + 1) * δ / 2 := by
            rw [le_div_iff₀ two_pos]
            nlinarith [norm_nonneg (Lp.const 2 μ (1 : ℝ)), mul_nonneg hh.le hM₂_nn, hδ_pos.le]
        _ = (A * ε) / 2 := by dsimp only [δ]; field_simp [hden.ne']
        _ < A * ε := half_lt_self (mul_pos hA_pos hε)
    nth_rw 1 [← abs_of_pos hA_pos]; rw [← abs_mul]; exact (htri.trans hle_M).trans_lt hlt_eps
  have hshift_Y := intervalIntegral.integral_comp_add_left Y t (a := 0) (b := h)
  rw [add_zero] at hshift_Y; rw [Real.dist_eq, sub_zero, ← hshift_Y]
  exact (mul_lt_mul_iff_right₀ hA_pos).mp hA_abs

/-! ### Theorem 4: Global Asymptotic Stability -/

/-- Subcritical `(L²(𝒰))⁴` global asymptotic stability of the drug-free equilibrium `E_f` over
all non-negative `(H²(𝒰))⁴` initial data whenever `R₀ < 1`. -/
theorem isGloballyAsymptoticallyStableL2_drugFree_of_lt_one
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : basicReproductionNumber r < 1) :
    IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
      (drugFreeEquilibrium r) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  rw [isGloballyAsymptoticallyStableL2_iff]
  refine ⟨isLyapunovStableL2_drugFree_of_lt_one h𝒰 r hR0, fun ψ₀ u hψ₀ hu ↦ ?_⟩
  obtain ⟨K_max, hK_pos, _, hbds, hu0_init, _⟩ := schr_global_uniform_bounds h𝒰 r hψ₀ hu
  have hS_upper : ∀ t : ℝ, 0 ≤ t → (W1p.value (u 0 t) : EuclideanSpace ℝ (Fin 2) → ℝ)
      ≤ᵐ[μ] fun _ ↦ r.Λ / r.η₁ + K_max * Real.exp (-r.η₁ * t) := fun t ht ↦ by
    have hb : 0 < t + 1 := by linarith
    obtain ⟨_, _, _, _, hstrong⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu (t + 1) hb
    obtain ⟨h, _, _, hsol, hF, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb r.d_pos hstrong
    have hu0_le : (W1p.value (Wkp.firstOrder 1 (ψ₀ 0)) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[μ] fun _ ↦ r.Λ / r.η₁ + K_max := by
      rw [← hu0_init 0]
      exact (hbds 0 le_rfl 0).2.mono fun _ hx ↦ by linarith [(div_pos r.Λ_pos r.η₁_pos).le]
    have hh0_le : ∀ᵐ s ∂volume.restrict (Ioo 0 (t + 1)),
        (h 0 s : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[μ] fun x ↦ r.Λ - r.η₁ * W1p.value (u 0 s) x := by
      filter_upwards [hF 0, ae_restrict_mem measurableSet_Ioo] with s hs_F hs_oo
      filter_upwards [hs_F, (hbds s hs_oo.1.le 0).1, (hbds s hs_oo.1.le 1).1] with x hx_F h0 h1
      rw [hx_F, schrReaction_zero]; linarith [mul_nonneg (mul_nonneg r.β_pos.le h0) h1]
    exact ae_le_const_add_exp_of_linear_reaction h𝒰.isBounded hb.le r.d_pos r.η₁_pos
      (hsol 0) hu0_le hh0_le ⟨ht, by linarith⟩
  have ha_pos : 0 < r.η₂ + r.σ + r.γ₁ := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  have h1R0 : 0 < 1 - basicReproductionNumber r := sub_pos.mpr hR0
  let δ_S : ℝ := (r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r) / (2 * r.β)
  let κ : ℝ := (r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r) / 2
  have hδS_pos : 0 < δ_S := div_pos (mul_pos ha_pos h1R0) (mul_pos two_pos r.β_pos)
  have hκ_pos : 0 < κ := half_pos (mul_pos ha_pos h1R0)
  let t₀ : ℝ := max 0 (Real.log ((K_max + 1) / δ_S) / r.η₁)
  have ht₀ : 0 ≤ t₀ := le_max_left _ _
  have hS_le : ∀ t : ℝ, t₀ ≤ t → (W1p.value (u 0 t) : EuclideanSpace ℝ (Fin 2) → ℝ)
      ≤ᵐ[μ] fun _ ↦ r.Λ / r.η₁ + δ_S := fun t ht ↦ by
    have hlog : Real.log ((K_max + 1) / δ_S) ≤ r.η₁ * t := by
      have h1 := (div_le_iff₀ r.η₁_pos).mp ((le_max_right _ _).trans ht); linarith
    have hexp_le : Real.exp (-r.η₁ * t) ≤ δ_S / (K_max + 1) := by
      rw [show -r.η₁ * t = -(r.η₁ * t) by ring, Real.exp_neg, ← inv_div (K_max + 1) δ_S]
      exact inv_anti₀ (div_pos (by linarith) hδS_pos)
        (by rwa [← Real.log_le_iff_le_exp (div_pos (by linarith) hδS_pos)])
    have hmul : K_max * Real.exp (-r.η₁ * t) ≤ δ_S :=
      ((mul_le_mul_of_nonneg_left hexp_le hK_pos.le).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).trans_eq
        (mul_div_cancel₀ δ_S (by linarith))
    exact (hS_upper t (ht₀.trans ht)).mono fun _ hx ↦ by linarith
  have hu1_exp : ∀ s : ℝ, 0 ≤ s →
      ‖W1p.value (u 1 (t₀ + s))‖ ≤ Real.exp (-κ * s) * ‖W1p.value (u 1 t₀)‖ := fun s hs ↦ by
    let b : ℝ := s + 1
    have hb : 0 < b := by linarith
    obtain ⟨h_f, u', _, hsol_shift, hF_ae⟩ :=
      exists_linear_shift_sub_const_of_isGlobalStrong h𝒰 r.d_pos (schrReaction r) hu ht₀ hb 0
    have hsol1 : IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (u 1 t₀) (fun τ ↦ r.d⁻¹ • h_f 1 τ)
        (fun τ ↦ u 1 (t₀ + τ)) (u' 1) := by
      simpa only [Pi.zero_apply, w1p_const_zero_eq, sub_zero] using hsol_shift 1
    have hen := linearNeumannParabolic_l2_energy_identity hb.le
      (isLinearNeumannParabolicSolution_exp_mul hb.le κ hsol1) ⟨hs, by linarith⟩
    have hv_val : ∀ τ, W1p.value (Real.exp (κ * τ) • u 1 (t₀ + τ)) =
        Real.exp (κ * τ) • W1p.value (u 1 (t₀ + τ)) := fun τ ↦ by
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    let H : ℝ → SpatialL2 𝒰 :=
      fun τ ↦ Real.exp (κ * τ) • (r.d⁻¹ • h_f 1 τ + (r.d⁻¹ * κ) • W1p.value (u 1 (t₀ + τ)))
    have hH_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 b),
        ⟪H τ, W1p.value (Real.exp (κ * τ) • u 1 (t₀ + τ))⟫_ℝ ≤ 0 := by
      filter_upwards [hF_ae 1, ae_restrict_mem measurableSet_Ioo] with τ hτ_F hτ_oo
      rw [hv_val τ, L2.inner_def]
      refine integral_nonpos_of_ae ?_
      have hsub_zero : r.β * (r.Λ / r.η₁ + δ_S) - (r.η₂ + r.σ + r.γ₁) + κ = 0 := by
        dsimp only [δ_S, κ]; rw [basicReproductionNumber_def]
        have hη₁ := r.η₁_pos.ne'; have hβ := r.β_pos.ne'; have ha0 := ha_pos.ne'; field_simp; ring
      filter_upwards [hτ_F, hS_le (t₀ + τ) (by linarith [hτ_oo.1]),
        (hbds (t₀ + τ) (by linarith [hτ_oo.1]) 1).1,
        Lp.coeFn_smul (Real.exp (κ * τ)) (r.d⁻¹ • h_f 1 τ + (r.d⁻¹ * κ) • W1p.value (u 1 (t₀ + τ))),
        Lp.coeFn_add (r.d⁻¹ • h_f 1 τ) ((r.d⁻¹ * κ) • W1p.value (u 1 (t₀ + τ))),
        Lp.coeFn_smul r.d⁻¹ (h_f 1 τ),
        Lp.coeFn_smul (r.d⁻¹ * κ) (W1p.value (u 1 (t₀ + τ))),
        Lp.coeFn_smul (Real.exp (κ * τ)) (W1p.value (u 1 (t₀ + τ)))]
        with x hx hu0x hu1x hs1 ha hsA hsB hs2
      rw [RCLike.inner_apply, conj_trivial, hs1, hs2, Pi.smul_apply, Pi.smul_apply, ha,
        Pi.add_apply, hsA, hsB, Pi.smul_apply, Pi.smul_apply, hx, schrReaction_one,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, show r.d⁻¹ * (r.β *
            W1p.value (u 0 (t₀ + τ)) x * W1p.value (u 1 (t₀ + τ)) x - (r.η₂ + r.σ + r.γ₁) *
            W1p.value (u 1 (t₀ + τ)) x) + r.d⁻¹ * κ * W1p.value (u 1 (t₀ + τ)) x =
          -(r.d⁻¹ * (-(r.β * W1p.value (u 0 (t₀ + τ)) x - (r.η₂ + r.σ + r.γ₁) + κ)) *
            W1p.value (u 1 (t₀ + τ)) x) by ring]
      have hcoeff : 0 ≤ -(r.β * W1p.value (u 0 (t₀ + τ)) x - (r.η₂ + r.σ + r.γ₁) + κ) := by
        have := mul_le_mul_of_nonneg_left hu0x r.β_pos.le; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hu1x)
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr
          (mul_nonneg (mul_nonneg (inv_pos.mpr r.d_pos).le hcoeff) hu1x)))
    have hint_le : ∫ τ in (0 : ℝ)..s, ⟪H τ, W1p.value (Real.exp (κ * τ) • u 1 (t₀ + τ))⟫_ℝ ≤ 0 := by
      rw [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
      exact integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right (by linarith)) hH_ae)
    have hgrad_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, ‖W1p.gradient (Real.exp (κ * τ) • u 1 (t₀ + τ))‖ ^ 2 :=
      intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _
    change (r.d⁻¹ / 2) * ‖W1p.value (Real.exp (κ * s) • u 1 (t₀ + s))‖ ^ 2 +
        ∫ τ in (0 : ℝ)..s, ‖W1p.gradient (Real.exp (κ * τ) • u 1 (t₀ + τ))‖ ^ 2 =
      (r.d⁻¹ / 2) * ‖W1p.value (u 1 t₀)‖ ^ 2 +
        ∫ τ in (0 : ℝ)..s, ⟪H τ, W1p.value (Real.exp (κ * τ) • u 1 (t₀ + τ))⟫_ℝ at hen
    have hsq : ‖W1p.value (Real.exp (κ * s) • u 1 (t₀ + s))‖ ^ 2 ≤ ‖W1p.value (u 1 t₀)‖ ^ 2 :=
      (mul_le_mul_iff_right₀ (div_pos (inv_pos.mpr r.d_pos) two_pos)).mp (by linarith)
    have hnorm : Real.exp (κ * s) * ‖W1p.value (u 1 (t₀ + s))‖ ≤ ‖W1p.value (u 1 t₀)‖ := by
      have h1 : ‖W1p.value (Real.exp (κ * s) • u 1 (t₀ + s))‖ =
          Real.exp (κ * s) * ‖W1p.value (u 1 (t₀ + s))‖ := by
        rw [hv_val s, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [← h1, ← Real.sqrt_sq (norm_nonneg _)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos (-κ * s)).le
    rwa [← mul_assoc, ← Real.exp_add, show -κ * s + κ * s = 0 by ring, Real.exp_zero, one_mul]
      at hmul
  have hu1_tend_raw : Tendsto (fun t ↦ ‖W1p.value (u 1 t)‖) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t ↦ Real.exp (-κ * (t - t₀)) * ‖W1p.value (u 1 t₀)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, sub_eq_add_neg, zero_mul] using
        (Real.tendsto_exp_atBot.comp
          ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
            (neg_neg_of_pos hκ_pos))).mul_const _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    simpa only [add_sub_cancel] using hu1_exp (t - t₀) (sub_nonneg.mpr ht)
  have hu1_tend : Tendsto (fun t ↦ ‖W1p.value (u 1 t - W1p.const (drugFreeEquilibrium r 1))‖)
      atTop (𝓝 0) := by
    simpa only [drugFreeEquilibrium_one, w1p_const_zero_eq, sub_zero] using hu1_tend_raw
  have hg0_mem : ∀ s : ℝ, MemLp (fun x ↦ -(r.β * (min (max (W1p.value (u 0 s) x) 0) K_max) *
      W1p.value (u 1 s) x)) 2 μ := fun s ↦
    ((Lp.memLp (W1p.value (u 1 s))).const_mul (r.β * K_max)).mono
      (((((Lp.aestronglyMeasurable _).sup aestronglyMeasurable_const).inf
        aestronglyMeasurable_const).const_mul r.β).mul (Lp.aestronglyMeasurable _)).neg
      (.of_forall fun x ↦ by
        have h1 : 0 ≤ min (max (W1p.value (u 0 s) x) 0) K_max := le_min (le_max_right _ _) hK_pos.le
        have h2 : min (max (W1p.value (u 0 s) x) 0) K_max ≤ K_max := min_le_right _ _
        simp only [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos r.β_pos, abs_of_nonneg h1,
          abs_of_nonneg hK_pos.le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 r.β_pos.le) (abs_nonneg _))
  let g₀ : ℝ → SpatialL2 𝒰 := fun s ↦ (hg0_mem s).toLp _
  have hg₀_bd : ∀ s : ℝ, ‖g₀ s‖ ≤ r.β * K_max * ‖W1p.value (u 1 s)‖ := fun s ↦ by
    refine (Lp.norm_le_norm_of_ae_le (f := g₀ s)
      (g := (r.β * K_max) • W1p.value (u 1 s)) ?_).trans_eq
      (by rw [norm_smul, Real.norm_of_nonneg (mul_nonneg r.β_pos.le hK_pos.le)])
    filter_upwards [(hg0_mem s).coeFn_toLp,
      Lp.coeFn_smul (r.β * K_max) (W1p.value (u 1 s))] with x hx1 hx2
    have h1 : 0 ≤ min (max (W1p.value (u 0 s) x) 0) K_max := le_min (le_max_right _ _) hK_pos.le
    have h2 : min (max (W1p.value (u 0 s) x) 0) K_max ≤ K_max := min_le_right _ _
    rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_mul, abs_mul, abs_of_pos r.β_pos, abs_of_nonneg h1, abs_mul,
      abs_of_nonneg (mul_nonneg r.β_pos.le hK_pos.le)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 r.β_pos.le) (abs_nonneg _)
  have hg₀_tend : Tendsto (fun t ↦ ‖g₀ t‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hu1_tend_raw.const_mul (r.β * K_max))
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hg₀_bd)
  have hsol₀ : ∀ b : ℝ, 0 < b → MemLp g₀ 2 (volume.restrict (Ioo 0 b)) ∧
      ∃ w' : ℝ → SpatialL2 𝒰, IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹
        (Wkp.firstOrder 1 (ψ₀ 0) - W1p.const (drugFreeEquilibrium r 0))
        (fun s ↦ r.d⁻¹ • (-(r.η₁ • W1p.value (u 0 s - W1p.const (drugFreeEquilibrium r 0))) +
          g₀ s)) (fun s ↦ u 0 s - W1p.const (drugFreeEquilibrium r 0)) w' := fun b hb ↦ by
    refine damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 0 (drugFreeEquilibrium r 0)
      r.η₁ g₀ hb ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs_oo
    filter_upwards [(hg0_mem s).coeFn_toLp, (hbds s hs_oo.1.le 0).1,
      (hbds s hs_oo.1.le 0).2] with x hg hx0 hx1
    simp only [Pi.zero_apply] at hx0
    have hcl : min (max (W1p.value (u 0 s) x) 0) K_max = W1p.value (u 0 s) x := by
      rw [max_eq_left hx0]; exact min_eq_left hx1
    rw [hg, hcl, schrReaction_zero, drugFreeEquilibrium_zero]
    have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'; field_simp; ring
  have hu0_tend := tendsto_norm_zero_of_damped_linear_parabolic r.d_pos r.η₁_pos
    (fun b hb ↦ (hsol₀ b hb).2) (fun b hb ↦ (hsol₀ b hb).1) hg₀_tend
  obtain ⟨hu2_tend, hu3_tend⟩ := tendsto_u2_u3_of_tendsto_u1 h𝒰 r (drugFreeEquilibrium r)
    (by simp) (by simp) hu hu1_tend
  exact tendsto_l2EquilibriumDist_of_components h𝒰 u (drugFreeEquilibrium r) fun i ↦ by
    fin_cases i <;> dsimp only <;> assumption

private lemma schr_endemic_tendsto_of_pos_lower
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r)
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2} {u : Fin 4 → ℝ → W1p volume 𝒰 2}
    (hψ₀ : ∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₀_le : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ 1) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u) :
    Tendsto (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 4
      (fun i ↦ W1p.value (u i t)) (endemicEquilibrium r)) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨K_max, hK_pos, hΛ_le, hbds, hu0_init, hcont⟩ :=
    schr_global_uniform_bounds h𝒰.isSmoothBoundedDomain r hψ₀ hu
  obtain ⟨hint_u0, hint_grad1⟩ := endemic_volterra_integral_bound h𝒰 r hR0 hK_pos hΛ_le hc₀
    hψ₀ hc₀_le hu hbds hu0_init hcont
  obtain ⟨M₀, hM₀_nn, hlip0⟩ := upper_lip_norm_sq_sub_const_of_ae_le h𝒰.isSmoothBoundedDomain r
    hK_pos hu hbds hcont 0 (endemicEquilibrium r 0)
  have hu0_sq_tend : Tendsto (fun t ↦ ‖W1p.value (u 0 t - W1p.const (endemicEquilibrium r 0))‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_zero_of_integrableOn_Ici_of_upper_lip hM₀_nn (fun _ _ ↦ sq_nonneg _) hint_u0
      fun s t hs hst ↦ hlip0 s t (by linarith) hst
  have hu0_tend : Tendsto (fun t ↦ ‖W1p.value (u 0 t - W1p.const (endemicEquilibrium r 0))‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hu0_sq_tend).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  have hY_tend := endemic_u1_mean_tendsto_zero h𝒰.isSmoothBoundedDomain r hR0 hK_pos hu hbds hcont
    hu0_tend
  obtain ⟨C_P, _, hPW⟩ := exists_mean_poincare_w1p_dim2 h𝒰
  have hvol_pos : 0 < volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) :=
    volume_real_pos_of_smoothConnected h𝒰
  let w₁ : ℝ → W1p volume 𝒰 2 := fun t ↦ u 1 t - W1p.const (endemicEquilibrium r 1)
  let φ₁ : ℝ → ℝ := fun t ↦ C_P ^ 2 * ‖W1p.gradient (u 1 t)‖ ^ 2
  let φ₂ : ℝ → ℝ := fun t ↦ (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))⁻¹ *
    (∫ x in ↑𝒰, W1p.value (w₁ t) x) ^ 2
  have hφ_le : ∀ t : ℝ, ‖W1p.value (w₁ t)‖ ^ 2 ≤ φ₁ t + φ₂ t := fun t ↦ by
    have hgrad_eq : W1p.gradient (w₁ t) = W1p.gradient (u 1 t) := by
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
        W1p.gradient_const, sub_zero]
    have hpw := pow_le_pow_left₀ (norm_nonneg _) ((hPW (w₁ t)).trans_eq (by rw [hgrad_eq])) 2
    rw [mul_pow] at hpw
    have hpyth := w1p_value_sub_mean_sq_eq hvol_pos (w₁ t)
    dsimp only [φ₁, φ₂]; linarith
  have hφ₂_cont : ContinuousOn φ₂ (Ici 1) := by
    have hY_c : ContinuousOn (fun t ↦ ∫ x in ↑𝒰, W1p.value (w₁ t) x) (Ici 1) := by
      rw [show (fun t ↦ ∫ x in ↑𝒰, W1p.value (w₁ t) x) =
          (innerSL ℝ (Lp.const 2 μ (1 : ℝ))) ∘ fun t ↦ W1p.value (w₁ t) from
        funext fun t ↦ (inner_spatialL2_const_one _).symm]
      exact (innerSL ℝ _).continuous.comp_continuousOn
        (continuousOn_w1p_value_sub_gs ((hcont 1).mono (Ici_subset_Ici.mpr zero_le_one)) _)
    exact continuousOn_const.mul (hY_c.pow 2)
  have hw1_sq_c : ContinuousOn (fun t ↦ ‖W1p.value (w₁ t)‖ ^ 2) (Ici 1) :=
    (continuousOn_w1p_value_sub_gs ((hcont 1).mono (Ici_subset_Ici.mpr zero_le_one)) _).norm.pow 2
  have havg1 : ∀ h : ℝ, 0 < h →
      Tendsto (fun t ↦ ∫ τ in t..(t + h), ‖W1p.value (w₁ τ)‖ ^ 2) atTop (𝓝 0) := by
    intro h hh
    have ht1 := tendsto_intervalIntegral_zero_of_integrableOn_Ici
      (hint_grad1.const_mul (C_P ^ 2)) h hh
    have hφ₂_tend : Tendsto φ₂ atTop (𝓝 0) := by
      simpa only [φ₂, w₁, zero_pow two_ne_zero, mul_zero] using
        ((hY_tend.pow 2).const_mul (volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))⁻¹)
    have ht2 := tendsto_intervalIntegral_zero_of_tendsto_zero
      (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hvol_pos.le) (sq_nonneg _))
      (fun a _ ha hab ↦ (hφ₂_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc (μ := volume) hab) hφ₂_tend h hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using ht1.add ht2)
      (.of_forall fun t ↦ intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hi_w : IntervalIntegrable (fun τ ↦ ‖W1p.value (w₁ τ)‖ ^ 2) volume t (t + h) :=
      (hw1_sq_c.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ht))).intervalIntegrable_of_Icc (by linarith)
    have hi_φ1 : IntervalIntegrable φ₁ volume t (t + h) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (IntegrableOn.mono_set (hint_grad1.const_mul (C_P ^ 2))
          (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))))
    have hi_φ2 : IntervalIntegrable φ₂ volume t (t + h) :=
      (hφ₂_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ht))).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_add hi_φ1 hi_φ2]
    exact intervalIntegral.integral_mono_on (by linarith) hi_w (hi_φ1.add hi_φ2) fun τ _ ↦ hφ_le τ
  obtain ⟨M₁, hM₁_nn, hlip1⟩ := upper_lip_norm_sq_sub_const_of_ae_le h𝒰.isSmoothBoundedDomain r
    hK_pos hu hbds hcont 1 (endemicEquilibrium r 1)
  have hu1_sq_tend : Tendsto (fun t ↦ ‖W1p.value (w₁ t)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_intervalIntegral_tendsto_and_upper_lip hM₁_nn (fun _ _ ↦ sq_nonneg _)
      (fun a _ ha hab ↦ (hw1_sq_c.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc (μ := volume) hab)
      (fun s t hs hst ↦ hlip1 s t (by linarith) hst) havg1
  have hu1_tend : Tendsto (fun t ↦ ‖W1p.value (u 1 t - W1p.const (endemicEquilibrium r 1))‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hu1_sq_tend).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  have heq2 : -(r.η₃ + r.γ₂) * endemicEquilibrium r 2 + r.σ * endemicEquilibrium r 1 = 0 := by
    simpa only [schrReaction_two, Pi.zero_apply] using
      congrFun (schrReaction_endemicEquilibrium r) 2
  have heq3 : r.γ₁ * endemicEquilibrium r 1 + r.γ₂ * endemicEquilibrium r 2 -
      r.η₄ * endemicEquilibrium r 3 = 0 := by
    simpa only [schrReaction_three, Pi.zero_apply] using
      congrFun (schrReaction_endemicEquilibrium r) 3
  obtain ⟨hu2_tend, hu3_tend⟩ := tendsto_u2_u3_of_tendsto_u1 h𝒰.isSmoothBoundedDomain r
    (endemicEquilibrium r) heq2 heq3 hu hu1_tend
  exact tendsto_l2EquilibriumDist_of_components h𝒰.isSmoothBoundedDomain u
    (endemicEquilibrium r) fun i ↦ by fin_cases i <;> dsimp only <;> assumption

/-- Supercritical `(L²(𝒰))⁴` global asymptotic stability of the endemic equilibrium `E*` over
all non-negative `(H²(𝒰))⁴` initial data with non-vanishing active cocaine compartment
(`¬ (ψ₀ 1 =ᵐ[μ] 0)`), whenever `1 < R₀`. -/
theorem isEndemicGloballyAsymptoticallyStableL2_endemic_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r) :
    IsEndemicGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
      1 (endemicEquilibrium r) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  rw [isEndemicGloballyAsymptoticallyStableL2_iff]
  refine ⟨isLyapunovStableL2_endemic_of_one_lt h𝒰.isSmoothBoundedDomain r hR0,
    fun ψ₀ u hψ₀ hψ₀_ne hu ↦ ?_⟩
  obtain ⟨_, _, hinv⟩ := exists_sum_bound_of_isGlobalStrongSCHRSolution r
    h𝒰.isSmoothBoundedDomain hψ₀ (isGlobalStrongSCHRSolution_iff.mpr hu)
  have hnn : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 4,
      0 ≤ᵐ[μ] (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun t ht ↦ (hinv t ht).1
  have hF_low : ∀ y : Fin 4 → ℝ, (∀ j, 0 ≤ y j) →
      -(r.η₂ + r.σ + r.γ₁) * y 1 ≤ schrReaction r y 1 := fun y hy ↦ by
    rw [schrReaction_one]
    linarith [mul_nonneg (mul_nonneg r.β_pos.le (hy 0)) (hy 1)]
  obtain ⟨T₂, c₁, ψ₀', u', _, hc₁, hψ₀', hc₁_le, hu', hu'_eq⟩ :=
    exists_pos_lower_shift_of_ne_ae_zero h𝒰 r.d_pos
      (by positivity [r.η₂_pos, r.σ_pos, r.γ₁_pos]) (schrReaction r) 1
      hu hnn hF_low (hψ₀ 1) hψ₀_ne
  have htend' := schr_endemic_tendsto_of_pos_lower h𝒰 r hR0 hψ₀' hc₁ hc₁_le hu'
  have hshift_eq : (fun t : ℝ ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 4
      (fun i ↦ W1p.value (u' i t)) (endemicEquilibrium r))
      =ᶠ[atTop] fun t : ℝ ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 4
        (fun i ↦ W1p.value (u i (T₂ + t))) (endemicEquilibrium r) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    congr 1; ext i; rw [hu'_eq i t ht]
  have htend_shift : Tendsto (fun t : ℝ ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 4
      (fun i ↦ W1p.value (u i (T₂ + t))) (endemicEquilibrium r)) atTop (𝓝 0) :=
    htend'.congr' hshift_eq
  have hsub_top : Tendsto (fun s : ℝ ↦ s - T₂) atTop atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨B + T₂, fun s hs ↦ by linarith⟩
  exact (htend_shift.comp hsub_top).congr' (by
    filter_upwards [eventually_ge_atTop T₂] with s hs
    simp only [Function.comp_def, add_sub_cancel])

/-- **Theorem 4 (Global asymptotic stability dichotomy in `(L²(𝒰))⁴`)**: on any smooth bounded
connected planar domain `𝒰 ⊂ ℝ²`:
- If `R₀ < 1`, the drug-free equilibrium `E_f` is globally asymptotically stable in `(L²(𝒰))⁴`
  over all non-negative `(H²(𝒰))⁴` initial data.
- If `1 < R₀`, `E_f` is neither Lyapunov nor globally asymptotically stable, unconditional global
  asymptotic stability of `E*` fails on the `C⁰ = 0` invariant boundary, and `E*` is globally
  asymptotically stable over all non-negative `(H²(𝒰))⁴` initial data with `¬ (ψ₀ 1 =ᵐ[μ] 0)`. -/
theorem schr_global_stability_theorem
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : EpidemicRates) :
    (basicReproductionNumber r < 1 →
      IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
        (drugFreeEquilibrium r)) ∧
    (1 < basicReproductionNumber r →
      ¬ IsLyapunovStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r) (drugFreeEquilibrium r) ∧
      ¬ IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
        (drugFreeEquilibrium r) ∧
      ¬ IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
        (endemicEquilibrium r) ∧
      IsEndemicGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 4 r.d (schrReaction r)
        1 (endemicEquilibrium r)) :=
  ⟨fun hR0 ↦ isGloballyAsymptoticallyStableL2_drugFree_of_lt_one h𝒰.isSmoothBoundedDomain r hR0,
    fun hR0 ↦ ⟨not_isLyapunovStableL2_drugFree_of_one_lt h𝒰 r hR0,
      not_isGloballyAsymptoticallyStableL2_drugFree_of_one_lt h𝒰 r hR0,
      not_isGloballyAsymptoticallyStableL2_endemic_of_one_lt h𝒰 r hR0,
      isEndemicGloballyAsymptoticallyStableL2_endemic_of_one_lt h𝒰 r hR0⟩⟩

end Papers.arxiv_2405_15532
