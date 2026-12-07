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

public import Papers.arxiv_2405_15532.ExtendedEndemicLocal
public import Papers.arxiv_2405_15532.ExtendedLyapunov
public import Papers.arxiv_2405_15532.ExtendedWellPosedness
public import Papers.arxiv_2405_15532.InstabilityCounterexamples
public import Papers.arxiv_2405_15532.ParabolicDissipation
public import Papers.arxiv_2405_15532.VolterraAveraging

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Asymptotic Stability of the Extended Endemic Equilibrium (Section 7.2.2)

This module formalizes Section 7.2.2 endemic global asymptotic stability in `(L²(𝒰))⁶` for the
extended 6-compartment cocaine-heroin treatment model (`arXiv:2405.15532v1`) under standard Lean
axioms whenever `1 < extBasicReproductionNumber r`:

1. Uniform `L^∞` upper bounds and recruitment/exponential lower floors for `(S, C, U_c)`.
2. Three-component Volterra dissipation on `[1, T]` via `extVolterraCocaine_deriv_eq`, yielding
   `L²([1, ∞))` integrability of `‖S(t) - S*‖` and `‖∇C(t)‖`.
3. One-sided Lipschitz Barbălat decay for `S - S*`, shifted integral balance plus
   Poincaré–Wirtinger averaging for `C - C*`, damped parabolic decay for `U_c - U_c*`, weighted
   exponentially-scaled quadratic energy decay for `(H - H*, U_h - U_h*)` via
   `extHeroinQuad_deriv_eq`, and damped decay for `R - R*`.
4. Combined Section 7.2.2 summary theorem `ext_endemic_stability_theorem`.

## Main declarations

- `Papers.arxiv_2405_15532.isEndemicGloballyAsymptoticallyStableL2_extEndemic_of_one_lt`
- `Papers.arxiv_2405_15532.ext_endemic_stability_theorem`

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`): Section 7.2.2 (Section 7, Eq. (17)).
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_eg (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma w1p_val_sub_const_ae_eg {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (w : W1p volume 𝒰 2) (c : ℝ) :
    (W1p.value (w - W1p.const c) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ W1p.value w x - c := by
  filter_upwards [W1p.value_sub_ae w (W1p.const c),
    Lp.coeFn_const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) c] with x hx hc
  rw [hx, Pi.sub_apply, W1p.value_const, hc, Function.const_apply]

private lemma continuousOn_w1p_value_sub_eg {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    {u : ℝ → W1p volume 𝒰 2} {s : Set ℝ} (hu : ContinuousOn u s) (c : ℝ) :
    ContinuousOn (fun t ↦ W1p.value (u t - W1p.const c)) s :=
  ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
    (hu.sub continuousOn_const)).congr fun _ _ ↦ (W1p.valueL_apply _).symm

private lemma continuousOn_w1p_gradient_eg {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : ℝ → W1p volume 𝒰 2} {s : Set ℝ} (hu : ContinuousOn u s) :
    ContinuousOn (fun t ↦ W1p.gradient (u t)) s :=
  ((W1p.gradientL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
    hu).congr fun _ _ ↦ (W1p.gradientL_apply _).symm

private lemma setIntegral_Ioo_const_eq_eg {b c : ℝ} (hb : 0 ≤ b) :
    ∫ _ in Ioo 0 b, c = b * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hb]

/-! ### Uniform Bounds, Reaction Estimates, and Upper-Lipschitz Increments -/

private lemma extSchr_global_uniform_bounds
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hϑ₀ : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u) :
    ∃ K_max : ℝ, 0 < K_max ∧ r.Λ / r.η₁ ≤ K_max ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6,
        0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)
          ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K_max) ∧
      (∀ i : Fin 6, u i 0 = Wkp.firstOrder 1 (ϑ₀ i)) ∧
      (∀ i : Fin 6, ContinuousOn (u i) (Ici 0)) := by
  obtain ⟨M₀, hM₀, hinv⟩ := exists_sum_bound_of_isGlobalStrongExtSCHRSolution r h𝒰 hϑ₀
    (isGlobalStrongExtSCHRSolution_iff.mpr hu)
  let K_max : ℝ := r.Λ / extSchrMinDeathRate r + M₀
  have hK_pos : 0 < K_max := by have := div_pos r.Λ_pos (extSchrMinDeathRate_pos r); positivity
  have hΛ_le : r.Λ / r.η₁ ≤ K_max := by
    have hmin : extSchrMinDeathRate r ≤ r.η₁ := by
      rw [extSchrMinDeathRate_def, schrMinDeathRate_def]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h1 := div_le_div_of_nonneg_left r.Λ_pos.le (extSchrMinDeathRate_pos r) hmin
    dsimp only [K_max]; linarith
  refine ⟨K_max, hK_pos, hΛ_le, fun t ht i ↦ ⟨(hinv t ht).1 i, ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr (hinv t ht).1, (hinv t ht).2] with x hnnx hsumx
    simp only [Pi.zero_apply] at hnnx
    have h1 := Finset.single_le_sum (fun k _ ↦ hnnx k) (Finset.mem_univ i)
    have h2 : M₀ * Real.exp (-extSchrMinDeathRate r * t) ≤ M₀ :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (by nlinarith [extSchrMinDeathRate_pos r])) hM₀).trans_eq (mul_one _)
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

private noncomputable def extReactionBound (r : ExtEpidemicRates) (K_max : ℝ) : ℝ :=
  r.Λ + r.β * K_max ^ 2 +
    (r.η₁ + r.η₂ + r.η₃ + r.η₄ + r.η₅ + r.η₆ + r.σ +
      r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄ + r.μ₁ + r.μ₂ + r.κ₁ + r.κ₂) * K_max

private lemma extReactionBound_nonneg (r : ExtEpidemicRates) {K_max : ℝ} (hK : 0 ≤ K_max) :
    0 ≤ extReactionBound r K_max := by
  have := r.Λ_pos; have := r.β_pos; have := r.η₁_pos; have := r.η₂_pos; have := r.η₃_pos
  have := r.η₄_pos; have := r.η₅_pos; have := r.η₆_pos; have := r.σ_pos; have := r.γ₁_pos
  have := r.γ₂_pos; have := r.γ₃_pos; have := r.γ₄_pos; have := r.μ₁_pos; have := r.μ₂_pos
  have := r.κ₁_pos; have := r.κ₂_pos
  rw [extReactionBound]; positivity

private lemma extSchrReaction_abs_le_of_bounds (r : ExtEpidemicRates) {K_max : ℝ}
    (y : Fin 6 → ℝ) (hy : ∀ j : Fin 6, 0 ≤ y j ∧ y j ≤ K_max) (i : Fin 6) :
    |extSchrReaction r y i| ≤ extReactionBound r K_max := by
  have hprod_le : r.β * y 0 * y 1 ≤ r.β * K_max ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (by nlinarith [(hy 0).1, (hy 0).2, (hy 1).1, (hy 1).2]) r.β_pos.le
  have hprod_nn : 0 ≤ r.β * y 0 * y 1 := mul_nonneg (mul_nonneg r.β_pos.le (hy 0).1) (hy 1).1
  have hK : 0 ≤ K_max := (hy 0).1.trans (hy 0).2
  have hlin : ∀ {c : ℝ}, 0 ≤ c → ∀ j : Fin 6, 0 ≤ c * y j ∧ c * y j ≤ c * K_max :=
    fun hc j ↦ ⟨mul_nonneg hc (hy j).1, mul_le_mul_of_nonneg_left (hy j).2 hc⟩
  have hK_mul : ∀ {c : ℝ}, 0 ≤ c → 0 ≤ c * K_max := fun hc ↦ mul_nonneg hc hK
  have hβK : 0 ≤ r.β * K_max ^ 2 := mul_nonneg r.β_pos.le (sq_nonneg _)
  have hΛ : 0 ≤ r.Λ := r.Λ_pos.le
  have hL : ∀ c : ℝ, 0 ≤ c → c ≤ r.η₁ + r.η₂ + r.η₃ + r.η₄ + r.η₅ + r.η₆ + r.σ +
      r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄ + r.μ₁ + r.μ₂ + r.κ₁ + r.κ₂ →
      c * K_max ≤ (r.η₁ + r.η₂ + r.η₃ + r.η₄ + r.η₅ + r.η₆ + r.σ +
        r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄ + r.μ₁ + r.μ₂ + r.κ₁ + r.κ₂) * K_max :=
    fun _ _ hle ↦ mul_le_mul_of_nonneg_right hle hK
  have hpos_all : 0 ≤ r.η₁ ∧ 0 ≤ r.η₂ ∧ 0 ≤ r.η₃ ∧ 0 ≤ r.η₄ ∧ 0 ≤ r.η₅ ∧ 0 ≤ r.η₆ ∧ 0 ≤ r.σ ∧
      0 ≤ r.γ₁ ∧ 0 ≤ r.γ₂ ∧ 0 ≤ r.γ₃ ∧ 0 ≤ r.γ₄ ∧ 0 ≤ r.μ₁ ∧ 0 ≤ r.μ₂ ∧ 0 ≤ r.κ₁ ∧ 0 ≤ r.κ₂ :=
    ⟨r.η₁_pos.le, r.η₂_pos.le, r.η₃_pos.le, r.η₄_pos.le, r.η₅_pos.le, r.η₆_pos.le, r.σ_pos.le,
      r.γ₁_pos.le, r.γ₂_pos.le, r.γ₃_pos.le, r.γ₄_pos.le, r.μ₁_pos.le, r.μ₂_pos.le,
      r.κ₁_pos.le, r.κ₂_pos.le⟩
  rcases hpos_all with ⟨hη₁, hη₂, hη₃, hη₄, hη₅, hη₆, hσ, hγ₁, hγ₂, hγ₃, hγ₄, hμ₁, hμ₂, hκ₁, hκ₂⟩
  rw [extReactionBound]
  fin_cases i
  · simp only [Fin.zero_eta, extSchrReaction_zero]
    have h0 := hlin hη₁ 0; have hM := hL r.η₁ hη₁ (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [Fin.mk_one, extSchrReaction_one]
    have ha : 0 ≤ r.η₂ + r.σ + r.γ₁ + r.μ₁ := by linarith
    have h1 := hlin ha 1; have h2 := hlin hμ₂ 2
    have hM1 := hL (r.η₂ + r.σ + r.γ₁ + r.μ₁) ha (by linarith)
    have hM2 := hL r.μ₂ hμ₂ (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [Fin.reduceFinMk, extSchrReaction_two]
    have ha : 0 ≤ r.η₅ + r.γ₃ + r.μ₂ := by linarith
    have h1 := hlin hμ₁ 1; have h2 := hlin ha 2
    have hM1 := hL r.μ₁ hμ₁ (by linarith)
    have hM2 := hL (r.η₅ + r.γ₃ + r.μ₂) ha (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [Fin.reduceFinMk, extSchrReaction_three]
    have ha : 0 ≤ r.η₃ + r.γ₂ + r.κ₁ := by linarith
    have h1 := hlin hσ 1; have h3 := hlin ha 3; have h4 := hlin hκ₂ 4
    have hM1 := hL (r.σ + r.κ₂) (by linarith) (by linarith)
    have hM2 := hL (r.η₃ + r.γ₂ + r.κ₁) ha (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [Fin.reduceFinMk, extSchrReaction_four]
    have ha : 0 ≤ r.η₆ + r.γ₄ + r.κ₂ := by linarith
    have h3 := hlin hκ₁ 3; have h4 := hlin ha 4
    have hM1 := hL r.κ₁ hκ₁ (by linarith)
    have hM2 := hL (r.η₆ + r.γ₄ + r.κ₂) ha (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [Fin.reduceFinMk, extSchrReaction_five]
    have h1 := hlin hγ₁ 1; have h2 := hlin hγ₃ 2; have h3 := hlin hγ₂ 3
    have h4 := hlin hγ₄ 4; have h5 := hlin hη₄ 5
    have hM1 := hL (r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄) (by linarith) (by linarith)
    have hM2 := hL r.η₄ hη₄ (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma ext_upper_lip_norm_sq_sub_const_of_ae_le
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) {K_max : ℝ} (hK : 0 < K_max)
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u)
    (hbds : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6,
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K_max)
    (hcont : ∀ i : Fin 6, ContinuousOn (u i) (Ici 0)) (i : Fin 6) (c : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      ‖W1p.value (u i t - W1p.const c)‖ ^ 2 - ‖W1p.value (u i s - W1p.const c)‖ ^ 2 ≤
        M * (t - s) := by
  let vol : ℝ := volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let B_F : ℝ := extReactionBound r K_max
  have hBF_nn : 0 ≤ B_F := extReactionBound_nonneg r hK.le
  let M : ℝ := 2 * (B_F * (K_max + |c|) * vol)
  refine ⟨M, mul_nonneg two_pos.le (mul_nonneg (mul_nonneg hBF_nn (by positivity))
    measureReal_nonneg), fun s t hs hst ↦ ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  let b : ℝ := t - s
  have hb : 0 < b := sub_pos.mpr hst_lt
  have hsb : s + b = t := by dsimp only [b]; ring
  have := isFiniteMeasure_restrict_Ioo_eg 0 b
  obtain ⟨h_f, _, hh_mem, hsol_shift, hF_ae⟩ :=
    exists_linear_shift_sub_const_of_isGlobalStrong h𝒰 r.d_pos (extSchrReaction r) hu hs hb
      (fun _ ↦ c)
  let w : ℝ → W1p volume 𝒰 2 := fun τ ↦ u i τ - W1p.const c
  have hen := linearNeumannParabolic_polarized_energy_eq hb.le r.d_pos (hsol_shift i)
    (hsol_shift i) ⟨hb.le, le_rfl⟩
  simp only [hsb, real_inner_self_eq_norm_sq] at hen
  have hgrad_nn : 0 ≤ 2 * r.d * ∫ τ in (0 : ℝ)..b, ‖W1p.gradient (w (s + τ))‖ ^ 2 :=
    mul_nonneg (mul_pos two_pos r.d_pos).le
      (intervalIntegral.integral_nonneg hb.le fun _ _ ↦ sq_nonneg _)
  have hw_mem : MemLp (fun τ ↦ W1p.value (w (s + τ))) 2 (volume.restrict (Ioo 0 b)) :=
    ((continuousOn_w1p_value_sub_eg (hcont i) c).comp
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
      rw [hx]; exact extSchrReaction_abs_le_of_bounds r _ (fun j ↦ ⟨hnn j, hle j⟩) i
    have hww_norm : ‖W1p.value (w (s + τ))‖ ≤ (K_max + |c|) * Real.sqrt vol := by
      refine norm_spatialL2_le_const_mul_sqrt_vol (by positivity) ?_
      filter_upwards [(hbds (s + τ) (by linarith [hτ_oo.1]) i).1,
        (hbds (s + τ) (by linarith [hτ_oo.1]) i).2,
        w1p_val_sub_const_ae_eg (u i (s + τ)) c] with x hx1 hx2 hsub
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
      ← setIntegral_Ioo_const_eq_eg hb.le]
    exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hin_int)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hinner_bd
  have hsum_int : ∫ τ in (0 : ℝ)..b,
      (⟪h_f i τ, W1p.value (w (s + τ))⟫_ℝ + ⟪h_f i τ, W1p.value (w (s + τ))⟫_ℝ) =
      2 * ∫ τ in (0 : ℝ)..b, ⟪h_f i τ, W1p.value (w (s + τ))⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsum_int] at hen; dsimp only [M, b] at hint_le ⊢; linarith

/-! ### Three-Component Volterra Dissipation for `(S, C, U_c)` -/

private lemma ext_endemic_volterra_integral_bound
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r)
    {K_max c₀ : ℝ} (hK : 0 < K_max) (hΛ_le : r.Λ / r.η₁ ≤ K_max) (hc₀ : 0 < c₀)
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hϑ₀ : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hc₀_le : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ 1) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u)
    (hbds : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6,
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K_max)
    (hu0_init : ∀ i : Fin 6, u i 0 = Wkp.firstOrder 1 (ϑ₀ i))
    (hcont : ∀ i : Fin 6, ContinuousOn (u i) (Ici 0)) :
    IntegrableOn (fun t ↦ ‖W1p.value (u 0 t - W1p.const (extEndemicEquilibrium r 0))‖ ^ 2)
      (Ici 1) volume ∧
    IntegrableOn (fun t ↦ ‖W1p.gradient (u 1 t)‖ ^ 2) (Ici 1) volume := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let sStar := extEndemicEquilibrium r 0
  let cStar := extEndemicEquilibrium r 1
  let ucStar := extEndemicEquilibrium r 2
  have hpos := (extEndemicEquilibrium_pos_iff r).mpr hR0
  have hSStar_pos : 0 < sStar := hpos 0
  have hCStar_pos : 0 < cStar := hpos 1
  have hUcStar_pos : 0 < ucStar := hpos 2
  let α_Uc : ℝ := r.μ₂ + r.η₅ + r.γ₃
  have hαUc_pos : 0 < α_Uc := by dsimp only [α_Uc]; linarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
  let wUc : ℝ := r.μ₂ / α_Uc
  have hwUc_pos : 0 < wUc := div_pos r.μ₂_pos hαUc_pos
  have hμ0 : μ ≠ 0 := fun h ↦ h𝒰.measure_pos.ne' (by simpa [μ, Measure.restrict_eq_zero] using h)
  have ae_le_of_sandwiched : ∀ {a b : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ},
      (fun _ ↦ a) ≤ᵐ[μ] f → f ≤ᵐ[μ] (fun _ ↦ b) → a ≤ b := fun {a b f} h1 h2 ↦ by
    by_contra hgt; push Not at hgt
    have hfalse : ∀ᵐ _ ∂μ, False := by
      filter_upwards [h1, h2] with x hx1 hx2
      exact absurd (hx1.trans hx2) (not_le.mpr hgt)
    exact hμ0 (Measure.measure_univ_eq_zero.mp ((ae_iff.mp hfalse).symm ▸ by simp))
  have hc₀_le_K : c₀ ≤ K_max := ae_le_of_sandwiched (by
    rw [hu0_init 1, Wkp.value_firstOrder 1]; exact hc₀_le) (hbds 0 le_rfl 1).2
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
    have hu0_nn : (fun _ ↦ (0 : ℝ)) ≤ᵐ[μ] W1p.value (Wkp.firstOrder 1 (ϑ₀ 0)) := by
      rw [Wkp.value_firstOrder 1]; exact hϑ₀ 0
    have hh0_low : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
        (fun x ↦ r.Λ - α_S * W1p.value (u 0 s) x) ≤ᵐ[μ] h_f 0 s := by
      filter_upwards [hF 0, ae_restrict_mem measurableSet_Ioo] with s hs_F hs_oo
      filter_upwards [hs_F, (hbds s hs_oo.1.le 0).1, (hbds s hs_oo.1.le 1).2] with x hx_F h0 h1
      rw [hx_F, extSchrReaction_zero]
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
  let α_C : ℝ := r.η₂ + r.σ + r.γ₁ + r.μ₁
  have hαC_pos : 0 < α_C := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos, r.μ₁_pos]
  have hu1_floor : ∀ T : ℝ, 1 ≤ T → ∀ t ∈ Icc 0 T,
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀ * Real.exp (-α_C * T)) ≤ᵐ[μ]
        (W1p.value (u 1 t) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun T hT t ht ↦ by
    have hT_pos : 0 < T := by linarith
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu T hT_pos
    obtain ⟨h_f, _, _, hsol, hF, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰.isSmoothBoundedDomain hT_pos r.d_pos hs
    have hu1_c0 : (fun _ ↦ c₀) ≤ᵐ[μ] W1p.value (Wkp.firstOrder 1 (ϑ₀ 1)) := by
      rw [Wkp.value_firstOrder 1]; exact hc₀_le
    have hh1_low : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
        (fun x ↦ -α_C * W1p.value (u 1 s) x) ≤ᵐ[μ] h_f 1 s := by
      filter_upwards [hF 1, ae_restrict_mem measurableSet_Ioo] with s hs_F hs_oo
      filter_upwards [hs_F, (hbds s hs_oo.1.le 0).1, (hbds s hs_oo.1.le 1).1,
        (hbds s hs_oo.1.le 2).1] with x hx_F h0 h1 h2
      rw [hx_F, extSchrReaction_one]
      have := mul_nonneg (mul_nonneg r.β_pos.le h0) h1
      have := mul_nonneg r.μ₂_pos.le h2
      dsimp only [α_C]; linarith
    have hcmp := ae_ge_exp_mul_of_linear_lower h𝒰.isBounded hT_pos.le r.d_pos (hsol 1)
      hu1_c0 hh1_low ht
    have hle : c₀ * Real.exp (-α_C * T) ≤ c₀ * Real.exp (-α_C * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hc₀.le
    exact hcmp.mono fun _ hx ↦ hle.trans hx
  let mUcFn : ℝ → ℝ := fun T ↦
    (r.μ₁ * (c₀ * Real.exp (-α_C * T)) / α_Uc) * (1 - Real.exp (-α_Uc))
  have hmUc_pos : ∀ T : ℝ, 0 < mUcFn T := fun T ↦
    mul_pos (div_pos (mul_pos r.μ₁_pos (mul_pos hc₀ (Real.exp_pos _))) hαUc_pos)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hu2_floor : ∀ T : ℝ, 1 ≤ T → ∀ t ∈ Icc 1 T,
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ mUcFn T) ≤ᵐ[μ]
        (W1p.value (u 2 t) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun T hT t ht ↦ by
    have hT_pos : 0 < T := by linarith
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu T hT_pos
    obtain ⟨h_f, _, _, hsol, hF, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰.isSmoothBoundedDomain hT_pos r.d_pos hs
    have hu2_nn : (fun _ ↦ (0 : ℝ)) ≤ᵐ[μ] W1p.value (Wkp.firstOrder 1 (ϑ₀ 2)) := by
      rw [Wkp.value_firstOrder 1]; exact hϑ₀ 2
    have hh2_low : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
        (fun x ↦ r.μ₁ * (c₀ * Real.exp (-α_C * T)) - α_Uc * W1p.value (u 2 s) x) ≤ᵐ[μ]
          h_f 2 s := by
      filter_upwards [hF 2, ae_restrict_mem measurableSet_Ioo] with s hs_F hs_oo
      filter_upwards [hs_F, hu1_floor T hT s (Ioo_subset_Icc_self hs_oo)] with x hx_F h1
      rw [hx_F, extSchrReaction_two]
      have hmul := mul_le_mul_of_nonneg_left h1 r.μ₁_pos.le
      dsimp only [α_Uc]; linarith
    have hcmp := ae_ge_recruitment_floor_of_linear_lower h𝒰.isBounded hT_pos.le r.d_pos hαUc_pos
      (hsol 2) hu2_nn hh2_low ⟨by linarith [ht.1], ht.2⟩
    have hm_le : mUcFn T ≤
        (r.μ₁ * (c₀ * Real.exp (-α_C * T)) / α_Uc) * (1 - Real.exp (-α_Uc * t)) :=
      mul_le_mul_of_nonneg_left
        (by linarith [Real.exp_le_exp.mpr (by nlinarith [ht.1] : -α_Uc * t ≤ -α_Uc)])
        (div_pos (mul_pos r.μ₁_pos (mul_pos hc₀ (Real.exp_pos _))) hαUc_pos).le
    exact hcmp.mono fun _ hx ↦ hm_le.trans hx
  let W₁ : ℝ := (∫ x in ↑𝒰, volterraFun sStar (W1p.value (u 0 1) x)) +
    (∫ x in ↑𝒰, volterraFun cStar (W1p.value (u 1 1) x)) +
    wUc * ∫ x in ↑𝒰, volterraFun ucStar (W1p.value (u 2 1) x)
  have hW₁_nn : 0 ≤ W₁ := add_nonneg (add_nonneg
    (integral_nonneg_of_ae ((hu0_floor 1 le_rfl).mono fun _ hx ↦
      volterraFun_nonneg hSStar_pos (hmS_pos.trans_le hx)))
    (integral_nonneg_of_ae ((hu1_floor 1 le_rfl 1 ⟨zero_le_one, le_rfl⟩).mono fun _ hx ↦
      volterraFun_nonneg hCStar_pos ((mul_pos hc₀ (Real.exp_pos _)).trans_le hx))))
    (mul_nonneg hwUc_pos.le (integral_nonneg_of_ae ((hu2_floor 1 le_rfl 1 ⟨le_rfl, le_rfl⟩).mono
      fun _ hx ↦ volterraFun_nonneg hUcStar_pos ((hmUc_pos 1).trans_le hx))))
  let k_S : ℝ := (r.η₁ + r.β * cStar) / K_max
  let k_grad : ℝ := r.d * cStar / K_max ^ 2
  have hkS_pos : 0 < k_S := by have := r.η₁_pos; have := r.β_pos; positivity
  have hkGrad_pos : 0 < k_grad := by have := r.d_pos; positivity
  have hvolt_bd : ∀ T : ℝ, 1 ≤ T → ∫ τ in (1 : ℝ)..T,
      (k_S * ‖W1p.value (u 0 τ - W1p.const sStar)‖ ^ 2 +
        k_grad * ‖W1p.gradient (u 1 τ)‖ ^ 2) ≤ W₁ := by
    intro T hT
    rcases eq_or_lt_of_le hT with rfl | hT_gt
    · simpa using hW₁_nn
    let b : ℝ := T - 1
    have hb : 0 < b := sub_pos.mpr hT_gt
    have h1b : 1 + b = T := by dsimp only [b]; ring
    have := isFiniteMeasure_restrict_Ioo_eg 0 b
    obtain ⟨h_f, u', hh_mem, hsol_shift, hF_ae⟩ :=
      exists_linear_shift_sub_const_of_isGlobalStrong h𝒰.isSmoothBoundedDomain r.d_pos
        (extSchrReaction r) hu zero_le_one hb 0
    have hsol0 : IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (u 0 1) (fun s ↦ r.d⁻¹ • h_f 0 s)
        (fun s ↦ u 0 (1 + s)) (u' 0) := by
      simpa only [Pi.zero_apply, w1p_const_zero_eq, sub_zero] using hsol_shift 0
    have hsol1 : IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (u 1 1) (fun s ↦ r.d⁻¹ • h_f 1 s)
        (fun s ↦ u 1 (1 + s)) (u' 1) := by
      simpa only [Pi.zero_apply, w1p_const_zero_eq, sub_zero] using hsol_shift 1
    have hsol2 : IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹ (u 2 1) (fun s ↦ r.d⁻¹ • h_f 2 s)
        (fun s ↦ u 2 (1 + s)) (u' 2) := by
      simpa only [Pi.zero_apply, w1p_const_zero_eq, sub_zero] using hsol_shift 2
    let m_C : ℝ := c₀ * Real.exp (-α_C * T)
    have hmC_pos : 0 < m_C := mul_pos hc₀ (Real.exp_pos _)
    have hmC_le_K : m_C ≤ K_max :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hc₀.le).trans
        ((mul_one _).le.trans hc₀_le_K)
    let m_Uc : ℝ := mUcFn T
    have hmUc_le_K : m_Uc ≤ K_max :=
      ae_le_of_sandwiched (hu2_floor T hT 1 ⟨le_rfl, hT⟩) (hbds 1 zero_le_one 2).2
    have hbds0 : ∀ s ∈ Icc 0 b, ∀ᵐ x ∂μ,
        m_S ≤ W1p.value (u 0 (1 + s)) x ∧ W1p.value (u 0 (1 + s)) x ≤ K_max := fun s hs ↦
      (hu0_floor (1 + s) (by linarith [hs.1])).and (hbds (1 + s) (by linarith [hs.1]) 0).2
    have hbds1 : ∀ s ∈ Icc 0 b, ∀ᵐ x ∂μ,
        m_C ≤ W1p.value (u 1 (1 + s)) x ∧ W1p.value (u 1 (1 + s)) x ≤ K_max := fun s hs ↦
      (hu1_floor T hT (1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).and
        (hbds (1 + s) (by linarith [hs.1]) 1).2
    have hbds2 : ∀ s ∈ Icc 0 b, ∀ᵐ x ∂μ,
        m_Uc ≤ W1p.value (u 2 (1 + s)) x ∧ W1p.value (u 2 (1 + s)) x ≤ K_max := fun s hs ↦
      (hu2_floor T hT (1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).and
        (hbds (1 + s) (by linarith [hs.1]) 2).2
    let A0 : ℝ → ℝ := fun s ↦ ∫ x in ↑𝒰, (1 - sStar / W1p.value (u 0 (1 + s)) x) * h_f 0 s x
    let D0 : ℝ → ℝ := fun s ↦ r.d * sStar * ∫ x in ↑𝒰,
      ‖W1p.gradient (u 0 (1 + s)) x‖ ^ 2 / (W1p.value (u 0 (1 + s)) x) ^ 2
    let A1 : ℝ → ℝ := fun s ↦ ∫ x in ↑𝒰, (1 - cStar / W1p.value (u 1 (1 + s)) x) * h_f 1 s x
    let D1 : ℝ → ℝ := fun s ↦ r.d * cStar * ∫ x in ↑𝒰,
      ‖W1p.gradient (u 1 (1 + s)) x‖ ^ 2 / (W1p.value (u 1 (1 + s)) x) ^ 2
    let A2 : ℝ → ℝ := fun s ↦ ∫ x in ↑𝒰, (1 - ucStar / W1p.value (u 2 (1 + s)) x) * h_f 2 s x
    let D2 : ℝ → ℝ := fun s ↦ r.d * ucStar * ∫ x in ↑𝒰,
      ‖W1p.gradient (u 2 (1 + s)) x‖ ^ 2 / (W1p.value (u 2 (1 + s)) x) ^ 2
    have hv0 := volterra_parabolic_dissipation_eq h𝒰.isBounded hb.le r.d_pos hSStar_pos
      hmS_pos hmS_le_K hsol0 hbds0 ⟨hb.le, le_rfl⟩
    have hv1 := volterra_parabolic_dissipation_eq h𝒰.isBounded hb.le r.d_pos hCStar_pos
      hmC_pos hmC_le_K hsol1 hbds1 ⟨hb.le, le_rfl⟩
    have hv2 := volterra_parabolic_dissipation_eq h𝒰.isBounded hb.le r.d_pos hUcStar_pos
      (hmUc_pos T) hmUc_le_K hsol2 hbds2 ⟨hb.le, le_rfl⟩
    simp only [h1b] at hv0 hv1 hv2
    have hT0_nn : 0 ≤ ∫ x in ↑𝒰, volterraFun sStar (W1p.value (u 0 T) x) :=
      integral_nonneg_of_ae ((hbds0 b ⟨hb.le, le_rfl⟩).mono fun _ hx ↦
        volterraFun_nonneg hSStar_pos (hmS_pos.trans_le (by simpa [h1b] using hx.1)))
    have hT1_nn : 0 ≤ ∫ x in ↑𝒰, volterraFun cStar (W1p.value (u 1 T) x) :=
      integral_nonneg_of_ae ((hbds1 b ⟨hb.le, le_rfl⟩).mono fun _ hx ↦
        volterraFun_nonneg hCStar_pos (hmC_pos.trans_le (by simpa [h1b] using hx.1)))
    have hT2_nn : 0 ≤ ∫ x in ↑𝒰, volterraFun ucStar (W1p.value (u 2 T) x) :=
      integral_nonneg_of_ae ((hbds2 b ⟨hb.le, le_rfl⟩).mono fun _ hx ↦
        volterraFun_nonneg hUcStar_pos ((hmUc_pos T).trans_le (by simpa [h1b] using hx.1)))
    have hsc : ∀ i : Fin 6, ContinuousOn (fun s ↦ u i (1 + s)) (Icc 0 b) := fun i ↦
      (hcont i).comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
        mem_Ici.mpr (by change 0 ≤ 1 + s; linarith [hs.1])
    have hi_A0 := intervalIntegrable_volterra_forcing hb.le hSStar_pos hmS_pos (hh_mem 0) (hsc 0)
      fun s hs ↦ (hbds0 s hs).mono fun _ h ↦ h.1
    have hi_A1 := intervalIntegrable_volterra_forcing hb.le hCStar_pos hmC_pos (hh_mem 1) (hsc 1)
      fun s hs ↦ (hbds1 s hs).mono fun _ h ↦ h.1
    have hi_A2 := intervalIntegrable_volterra_forcing hb.le hUcStar_pos (hmUc_pos T) (hh_mem 2)
      (hsc 2) fun s hs ↦ (hbds2 s hs).mono fun _ h ↦ h.1
    have hw_c : ∀ i : Fin 6, ContinuousOn (fun s ↦ W1p.value (u i (1 + s))) (Icc 0 b) := fun i ↦
      ((W1p.valueL (mu := volume) (Omega := 𝒰) (p := 2)).continuous.comp_continuousOn
        (hsc i)).congr fun _ _ ↦ (W1p.valueL_apply _).symm
    have hg_c : ∀ i : Fin 6, ContinuousOn (fun s ↦ W1p.gradient (u i (1 + s))) (Icc 0 b) :=
      fun i ↦ continuousOn_w1p_gradient_eg (hsc i)
    have hi_D0 : IntervalIntegrable D0 volume 0 b :=
      (continuousOn_const.mul (continuousOn_norm_sq_div_sq_of_continuousOn hmS_pos
        (hw_c 0) (hg_c 0) fun s hs ↦ (hbds0 s hs).mono fun _ h ↦ h.1)).intervalIntegrable_of_Icc
        hb.le
    have hi_D1 : IntervalIntegrable D1 volume 0 b :=
      (continuousOn_const.mul (continuousOn_norm_sq_div_sq_of_continuousOn hmC_pos
        (hw_c 1) (hg_c 1) fun s hs ↦ (hbds1 s hs).mono fun _ h ↦ h.1)).intervalIntegrable_of_Icc
        hb.le
    have hi_D2 : IntervalIntegrable D2 volume 0 b :=
      (continuousOn_const.mul (continuousOn_norm_sq_div_sq_of_continuousOn (hmUc_pos T)
        (hw_c 2) (hg_c 2) fun s hs ↦ (hbds2 s hs).mono fun _ h ↦ h.1)).intervalIntegrable_of_Icc
        hb.le
    let lhsFn : ℝ → ℝ := fun s ↦
      k_S * ‖W1p.value (u 0 (1 + s) - W1p.const sStar)‖ ^ 2 +
        k_grad * ‖W1p.gradient (u 1 (1 + s))‖ ^ 2
    have hi_lhs : IntervalIntegrable lhsFn volume 0 b :=
      ((continuousOn_const.mul ((continuousOn_w1p_value_sub_eg (hsc 0) sStar).norm.pow 2)).add
        (continuousOn_const.mul ((hg_c 1).norm.pow 2))).intervalIntegrable_of_Icc hb.le
    have hpt_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 b),
        lhsFn s ≤ -((A0 s - D0 s) + (A1 s - D1 s) + wUc * (A2 s - D2 s)) := by
      filter_upwards [hF_ae 0, hF_ae 1, hF_ae 2, ae_restrict_mem measurableSet_Ioo]
        with s hs0 hs1 hs2 hs_oo
      have hs_icc : s ∈ Icc 0 b := Ioo_subset_Icc_self hs_oo
      have hi0 := integrable_volterra_forcing_spatial hSStar_pos hmS_pos _ (h_f 0 s)
        ((hbds0 s hs_icc).mono fun _ h ↦ h.1)
      have hi1 := integrable_volterra_forcing_spatial hCStar_pos hmC_pos _ (h_f 1 s)
        ((hbds1 s hs_icc).mono fun _ h ↦ h.1)
      have hi2 := (integrable_volterra_forcing_spatial hUcStar_pos (hmUc_pos T) _ (h_f 2 s)
        ((hbds2 s hs_icc).mono fun _ h ↦ h.1)).const_mul wUc
      have hA_ge : k_S * ‖W1p.value (u 0 (1 + s) - W1p.const sStar)‖ ^ 2 ≤
          -(A0 s + A1 s + wUc * A2 s) := by
        have hsq_eq : ‖W1p.value (u 0 (1 + s) - W1p.const sStar)‖ ^ 2 =
            ∫ x in ↑𝒰, (W1p.value (u 0 (1 + s)) x - sStar) ^ 2 := by
          rw [← W1p.integral_value_sq_eq_norm_value_sq]
          exact integral_congr_ae ((w1p_val_sub_const_ae_eg (u 0 (1 + s)) sStar).mono fun _ h ↦
            by dsimp only; rw [h])
        have hi01 : Integrable (fun x ↦
            (1 - sStar / W1p.value (u 0 (1 + s)) x) * h_f 0 s x +
              (1 - cStar / W1p.value (u 1 (1 + s)) x) * h_f 1 s x) μ := hi0.add hi1
        have hi012 : Integrable (fun x ↦
            (1 - sStar / W1p.value (u 0 (1 + s)) x) * h_f 0 s x +
              (1 - cStar / W1p.value (u 1 (1 + s)) x) * h_f 1 s x +
              wUc * ((1 - ucStar / W1p.value (u 2 (1 + s)) x) * h_f 2 s x)) μ := hi01.add hi2
        have hsum_eq : -(A0 s + A1 s + wUc * A2 s) = ∫ x in ↑𝒰,
            -((1 - sStar / W1p.value (u 0 (1 + s)) x) * h_f 0 s x +
              (1 - cStar / W1p.value (u 1 (1 + s)) x) * h_f 1 s x +
              wUc * ((1 - ucStar / W1p.value (u 2 (1 + s)) x) * h_f 2 s x)) := by
          dsimp only [A0, A1, A2]
          rw [← integral_const_mul, ← integral_add hi0 hi1, ← integral_add hi01 hi2,
            ← integral_neg]
        rw [hsq_eq, ← integral_const_mul, hsum_eq]
        have hm2 := ((Lp.memLp (W1p.value (u 0 (1 + s)))).sub (memLp_const sStar)).integrable_sq
        refine integral_mono_ae (hm2.const_mul k_S) hi012.neg ?_
        filter_upwards [hs0, hs1, hs2, hbds0 s hs_icc, hbds1 s hs_icc, hbds2 s hs_icc]
          with x hx0 hx1 hx2 hb0 hb1 hb2
        have h0p : 0 < W1p.value (u 0 (1 + s)) x := hmS_pos.trans_le hb0.1
        have h1p : 0 < W1p.value (u 1 (1 + s)) x := hmC_pos.trans_le hb1.1
        have h2p : 0 < W1p.value (u 2 (1 + s)) x := (hmUc_pos T).trans_le hb2.1
        have hid := extVolterraCocaine_deriv_eq r hR0
          (y := fun j ↦ W1p.value (u j (1 + s)) x) h0p h1p h2p
        have hpen_nn : 0 ≤ r.μ₂ * ucStar *
            (W1p.value (u 1 (1 + s)) x / cStar - W1p.value (u 2 (1 + s)) x / ucStar) ^ 2 /
            ((W1p.value (u 1 (1 + s)) x / cStar) * (W1p.value (u 2 (1 + s)) x / ucStar)) :=
          div_nonneg (mul_nonneg (mul_pos r.μ₂_pos hUcStar_pos).le (sq_nonneg _))
            (mul_pos (div_pos h1p hCStar_pos) (div_pos h2p hUcStar_pos)).le
        have hcoeff_le : k_S * (W1p.value (u 0 (1 + s)) x - sStar) ^ 2 ≤
            ((r.η₁ + r.β * cStar) / W1p.value (u 0 (1 + s)) x) *
              (W1p.value (u 0 (1 + s)) x - sStar) ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
            (by have := r.η₁_pos; have := r.β_pos; positivity) h0p hb0.2) (sq_nonneg _)
        rw [hx0, hx1, hx2, ← mul_assoc]
        change k_S * (W1p.value (u 0 (1 + s)) x - sStar) ^ 2 ≤
          -((1 - sStar / W1p.value (u 0 (1 + s)) x) * _ +
            (1 - cStar / W1p.value (u 1 (1 + s)) x) * _ +
            wUc * (1 - ucStar / W1p.value (u 2 (1 + s)) x) * _)
        dsimp only [sStar, cStar, ucStar, wUc, α_Uc] at hid hcoeff_le hpen_nn ⊢
        rw [hid]; linarith
      have hD0_nn : 0 ≤ D0 s := mul_nonneg (by have := r.d_pos; positivity)
        (integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      have hD2_nn : 0 ≤ wUc * D2 s := mul_nonneg hwUc_pos.le
        (mul_nonneg (by have := r.d_pos; positivity)
          (integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)))
      have hD1_ge : k_grad * ‖W1p.gradient (u 1 (1 + s))‖ ^ 2 ≤ D1 s := by
        dsimp only [D1]
        have hkeq : k_grad * ∫ x in ↑𝒰, ‖W1p.gradient (u 1 (1 + s)) x‖ ^ 2 = r.d * cStar *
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
      dsimp only [lhsFn]; linarith
    have hrhs_int : IntervalIntegrable
        (fun s ↦ -((A0 s - D0 s) + (A1 s - D1 s) + wUc * (A2 s - D2 s))) volume 0 b :=
      (((hi_A0.sub hi_D0).add (hi_A1.sub hi_D1)).add ((hi_A2.sub hi_D2).const_mul wUc)).neg
    have hle_rhs : ∫ s in (0 : ℝ)..b, lhsFn s ≤ W₁ := by
      rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
      have hmono := integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hi_lhs)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hrhs_int) hpt_ae
      have hrhs_eq : ∫ s in Ioo 0 b, -((A0 s - D0 s) + (A1 s - D1 s) + wUc * (A2 s - D2 s)) =
          -((∫ s in (0 : ℝ)..b, (A0 s - D0 s)) + (∫ s in (0 : ℝ)..b, (A1 s - D1 s)) +
            wUc * ∫ s in (0 : ℝ)..b, (A2 s - D2 s)) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le,
          intervalIntegral.integral_neg,
          intervalIntegral.integral_add ((hi_A0.sub hi_D0).add (hi_A1.sub hi_D1))
            ((hi_A2.sub hi_D2).const_mul wUc),
          intervalIntegral.integral_add (hi_A0.sub hi_D0) (hi_A1.sub hi_D1),
          intervalIntegral.integral_const_mul]
      change (∫ x in ↑𝒰, volterraFun sStar (W1p.value (u 0 T) x)) -
          (∫ x in ↑𝒰, volterraFun sStar (W1p.value (u 0 1) x)) = ∫ s in (0 : ℝ)..b, (A0 s - D0 s)
        at hv0
      change (∫ x in ↑𝒰, volterraFun cStar (W1p.value (u 1 T) x)) -
          (∫ x in ↑𝒰, volterraFun cStar (W1p.value (u 1 1) x)) = ∫ s in (0 : ℝ)..b, (A1 s - D1 s)
        at hv1
      change (∫ x in ↑𝒰, volterraFun ucStar (W1p.value (u 2 T) x)) -
          (∫ x in ↑𝒰, volterraFun ucStar (W1p.value (u 2 1) x)) = ∫ s in (0 : ℝ)..b, (A2 s - D2 s)
        at hv2
      have hT2_w : 0 ≤ wUc * ∫ x in ↑𝒰, volterraFun ucStar (W1p.value (u 2 T) x) :=
        mul_nonneg hwUc_pos.le hT2_nn
      have hv2_w := congrArg (wUc * ·) hv2
      dsimp only [W₁]; linarith
    have hshift := intervalIntegral.integral_comp_add_left (fun τ ↦
      k_S * ‖W1p.value (u 0 τ - W1p.const sStar)‖ ^ 2 + k_grad * ‖W1p.gradient (u 1 τ)‖ ^ 2)
      1 (a := 0) (b := b)
    rw [add_zero, h1b] at hshift; exact hshift.symm.le.trans hle_rhs
  have hf0_c : ContinuousOn (fun t ↦ ‖W1p.value (u 0 t - W1p.const sStar)‖ ^ 2) (Ici 1) :=
    (continuousOn_w1p_value_sub_eg ((hcont 0).mono (Ici_subset_Ici.mpr zero_le_one))
      sStar).norm.pow 2
  have hg1_c : ContinuousOn (fun t ↦ ‖W1p.gradient (u 1 t)‖ ^ 2) (Ici 1) :=
    (continuousOn_w1p_gradient_eg ((hcont 1).mono (Ici_subset_Ici.mpr zero_le_one))).norm.pow 2
  have hsplit : ∀ T : ℝ, 1 ≤ T →
      k_S * (∫ τ in (1 : ℝ)..T, ‖W1p.value (u 0 τ - W1p.const sStar)‖ ^ 2) +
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
  · have hnn : 0 ≤ k_S * ∫ τ in (1 : ℝ)..T, ‖W1p.value (u 0 τ - W1p.const sStar)‖ ^ 2 :=
      mul_nonneg hkS_pos.le (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    exact (le_div_iff₀' hkGrad_pos).mpr (by linarith [hsplit T hT])

/-! ### Spatial-Mean Averaging for `C - C*` and Downstream Subsystem Decay -/

private lemma ext_endemic_u1_mean_tendsto_zero
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) {K_max : ℝ} (hK : 0 < K_max)
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u)
    (hbds : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6,
      0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ K_max)
    (hcont : ∀ i : Fin 6, ContinuousOn (u i) (Ici 0))
    (hu0_tend : Tendsto (fun t ↦ ‖W1p.value (u 0 t - W1p.const (extEndemicEquilibrium r 0))‖)
      atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ x in (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
      W1p.value (u 1 t - W1p.const (extEndemicEquilibrium r 1)) x) atTop (𝓝 0) := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let sStar := extEndemicEquilibrium r 0
  let cStar := extEndemicEquilibrium r 1
  have hSStar_pos : 0 < sStar := (extEndemicEquilibrium_pos_iff r).mpr hR0 0
  have hCStar_pos : 0 < cStar := (extEndemicEquilibrium_pos_iff r).mpr hR0 1
  have hΛ_eq : r.Λ = r.β * sStar * cStar + r.η₁ * sStar := by
    have h := congrFun (extSchrReaction_extEndemicEquilibrium r) 0
    simp only [extSchrReaction_zero, Pi.zero_apply] at h; dsimp only [sStar, cStar]; linarith
  let w₀ : ℝ → W1p volume 𝒰 2 := fun t ↦ u 0 t - W1p.const sStar
  let w₁ : ℝ → W1p volume 𝒰 2 := fun t ↦ u 1 t - W1p.const cStar
  let X : ℝ → ℝ := fun t ↦ ∫ x in ↑𝒰, W1p.value (w₀ t) x
  let Y : ℝ → ℝ := fun t ↦ ∫ x in ↑𝒰, W1p.value (w₁ t) x
  let vol : ℝ := volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let C₁ : ℝ := ‖Lp.const 2 μ (1 : ℝ)‖
  have hY_cont : ContinuousOn Y (Ici 0) := by
    rw [show Y = (innerSL ℝ (Lp.const 2 μ (1 : ℝ))) ∘ fun t ↦ W1p.value (w₁ t) from
      funext fun t ↦ (inner_spatialL2_const_one _).symm]
    exact (innerSL ℝ _).continuous.comp_continuousOn (continuousOn_w1p_value_sub_eg (hcont 1) cStar)
  let B_F : ℝ := extReactionBound r K_max
  have hBF_nn : 0 ≤ B_F := extReactionBound_nonneg r hK.le
  have hY_lip : ∀ s t : ℝ, 0 ≤ s → s ≤ t → |Y t - Y s| ≤ (B_F * vol) * (t - s) := by
    intro s t hs hst
    rcases eq_or_lt_of_le hst with rfl | hst_lt; · simp
    let b : ℝ := t - s
    have hb : 0 < b := sub_pos.mpr hst_lt
    have hsb : s + b = t := by dsimp only [b]; ring
    have := isFiniteMeasure_restrict_Ioo_eg 0 b
    obtain ⟨h_f, _, hh_mem, hsol_shift, hF_ae⟩ := exists_linear_shift_sub_const_of_isGlobalStrong
      h𝒰 r.d_pos (extSchrReaction r) hu hs hb (extEndemicEquilibrium r)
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
        rw [hx]; exact extSchrReaction_abs_le_of_bounds r _ (fun j ↦ ⟨hnn j, hle j⟩) 1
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
            ← setIntegral_Ioo_const_eq_eg hb.le]
          exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp
            hi_int.norm) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            (hbd_ae.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
      _ = (B_F * vol) * (t - s) := by dsimp only [b]; ring
  refine tendsto_zero_of_intervalIntegral_tendsto_and_lip (mul_nonneg hBF_nn measureReal_nonneg)
    hY_cont hY_lip fun h hh ↦ ?_
  let A : ℝ := r.β * sStar
  have hA_pos : 0 < A := mul_pos r.β_pos hSStar_pos
  let M₂ : ℝ := (r.η₁ + r.β * cStar) * C₁ + r.β * ((K_max + cStar) * Real.sqrt vol)
  have hM₂_nn : 0 ≤ M₂ := by have := r.η₁_pos; have := r.β_pos; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (A * ε) / (2 * (2 * C₁ + h * M₂) + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hu0_tend δ hδ_pos
  refine ⟨max 0 T₁, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht1 : T₁ ≤ t := (le_max_right _ _).trans ht
  have := isFiniteMeasure_restrict_Ioo_eg 0 h
  obtain ⟨h_f, _, hh_mem, hsol_shift, hF_ae⟩ :=
    exists_linear_shift_sub_const_of_isGlobalStrong h𝒰 r.d_pos (extSchrReaction r) hu ht0 hh
      (extEndemicEquilibrium r)
  have heq_X := integral_linearNeumannParabolic_eq h𝒰.isBounded hh.le r.d_pos (hsol_shift 0)
    le_rfl hh.le le_rfl
  simp only [add_zero] at heq_X
  change X (t + h) - X t = ∫ τ in (0 : ℝ)..h, ∫ x in ↑𝒰, h_f 0 τ x at heq_X
  have hw0_c : ContinuousOn (fun τ ↦ W1p.value (w₀ (t + τ))) (Icc 0 h) :=
    (continuousOn_w1p_value_sub_eg (hcont 0) sStar).comp
      (continuous_const.add continuous_id).continuousOn fun τ hτ ↦
        mem_Ici.mpr (by change 0 ≤ t + τ; linarith [hτ.1])
  have hw1_c : ContinuousOn (fun τ ↦ W1p.value (w₁ (t + τ))) (Icc 0 h) :=
    (continuousOn_w1p_value_sub_eg (hcont 1) cStar).comp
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
      -(∫ x in ↑𝒰, h_f 0 τ x) - (r.η₁ + r.β * cStar) * X (t + τ) -
        r.β * ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ := by
    filter_upwards [hF_ae 0] with τ hFτ
    have hi0 : Integrable (fun x ↦ h_f 0 τ x) μ := (Lp.memLp _).integrable one_le_two
    have hi1 : Integrable (fun x ↦ (r.η₁ + r.β * cStar) * W1p.value (w₀ (t + τ)) x) μ :=
      ((Lp.memLp _).integrable one_le_two).const_mul _
    have hi2 : Integrable (fun x ↦ A * W1p.value (w₁ (t + τ)) x) μ :=
      ((Lp.memLp _).integrable one_le_two).const_mul _
    have hi3 : Integrable (fun x ↦ r.β * (W1p.value (w₀ (t + τ)) x *
        W1p.value (w₁ (t + τ)) x)) μ := ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _
    have hi01 : Integrable (fun x ↦ h_f 0 τ x +
        (r.η₁ + r.β * cStar) * W1p.value (w₀ (t + τ)) x) μ := hi0.add hi1
    have hi012 : Integrable (fun x ↦ h_f 0 τ x +
        (r.η₁ + r.β * cStar) * W1p.value (w₀ (t + τ)) x + A * W1p.value (w₁ (t + τ)) x) μ :=
      hi01.add hi2
    have hzero : ∫ x, (h_f 0 τ x + (r.η₁ + r.β * cStar) * W1p.value (w₀ (t + τ)) x +
        A * W1p.value (w₁ (t + τ)) x +
        r.β * (W1p.value (w₀ (t + τ)) x * W1p.value (w₁ (t + τ)) x)) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hFτ, w1p_val_sub_const_ae_eg (u 0 (t + τ)) sStar,
        w1p_val_sub_const_ae_eg (u 1 (t + τ)) cStar] with x hx hw0x hw1x
      simp only [Pi.zero_apply]
      rw [hx, extSchrReaction_zero, hw0x, hw1x, hΛ_eq]; dsimp only [A]; ring
    rw [integral_add hi012 hi3, integral_add hi01 hi2, integral_add hi0 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul] at hzero
    have hinner_w : ∫ x in ↑𝒰, W1p.value (w₀ (t + τ)) x * W1p.value (w₁ (t + τ)) x =
        ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun _ ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hinner_w] at hzero
    change (∫ x in ↑𝒰, h_f 0 τ x) + (r.η₁ + r.β * cStar) * X (t + τ) + A * Y (t + τ) +
      r.β * ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ = 0 at hzero
    linarith
  have hA_int : A * ∫ τ in (0 : ℝ)..h, Y (t + τ) =
      -(X (t + h) - X t) - (r.η₁ + r.β * cStar) * (∫ τ in (0 : ℝ)..h, X (t + τ)) -
        r.β * ∫ τ in (0 : ℝ)..h, ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ := by
    have h1 : ∫ τ in (0 : ℝ)..h, A * Y (t + τ) =
        ∫ τ in (0 : ℝ)..h, (-(∫ x in ↑𝒰, h_f 0 τ x) - (r.η₁ + r.β * cStar) * X (t + τ) -
          r.β * ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ) := by
      rw [intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_of_le hh.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hid_ae
    have hi_neg : IntervalIntegrable (fun τ ↦ -∫ x in ↑𝒰, h_f 0 τ x) volume 0 h := hhf0_int.neg
    have hi_c1 : IntervalIntegrable (fun τ ↦ (r.η₁ + r.β * cStar) * X (t + τ)) volume 0 h :=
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
      |⟪W1p.value (w₀ s), W1p.value (w₁ s)⟫_ℝ| ≤ δ * ((K_max + cStar) * Real.sqrt vol) :=
    fun s hs ↦ by
      have hw1_norm : ‖W1p.value (w₁ s)‖ ≤ (K_max + cStar) * Real.sqrt vol := by
        refine norm_spatialL2_le_const_mul_sqrt_vol (by positivity) ?_
        filter_upwards [(hbds s (ht0.trans hs) 1).1, (hbds s (ht0.trans hs) 1).2,
          w1p_val_sub_const_ae_eg (u 1 s) cStar] with x h1n h1l hsub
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
      h * (δ * ((K_max + cStar) * Real.sqrt vol)) :=
    ((Real.norm_eq_abs _).symm.le.trans
      (intervalIntegral.norm_integral_le_integral_norm hh.le)).trans
      ((intervalIntegral.integral_mono_on hh.le hi_XY.norm intervalIntegrable_const
        fun τ hτ ↦ hXY_bd (t + τ) (by linarith [hτ.1])).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]))
  have hA_abs : A * |∫ τ in (0 : ℝ)..h, Y (t + τ)| < A * ε := by
    have hηC_pos : 0 < r.η₁ + r.β * cStar := by have := r.η₁_pos; have := r.β_pos; positivity
    have hXdiff : |X (t + h) - X t| ≤ 2 * C₁ * δ :=
      (abs_sub _ _).trans (by linarith [hX_bd (t + h) (by linarith), hX_bd t le_rfl])
    have htri : |A * ∫ τ in (0 : ℝ)..h, Y (t + τ)| ≤ |X (t + h) - X t| +
        (r.η₁ + r.β * cStar) * |∫ τ in (0 : ℝ)..h, X (t + τ)| +
          r.β * |∫ τ in (0 : ℝ)..h, ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ| := by
      rw [hA_int, sub_eq_add_neg, sub_eq_add_neg]
      have h1 := abs_add_le (-(X (t + h) - X t) +
          -((r.η₁ + r.β * cStar) * ∫ τ in (0 : ℝ)..h, X (t + τ)))
        (-(r.β * ∫ τ in (0 : ℝ)..h, ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ))
      have h2 := abs_add_le (-(X (t + h) - X t))
        (-((r.η₁ + r.β * cStar) * ∫ τ in (0 : ℝ)..h, X (t + τ)))
      rw [abs_neg, abs_mul, abs_of_pos r.β_pos] at h1
      rw [abs_neg, abs_neg, abs_mul, abs_of_pos hηC_pos] at h2; linarith
    have hm1 := mul_le_mul_of_nonneg_left hint_X_bd hηC_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hint_XY_bd r.β_pos.le
    have hden : 0 < 2 * (2 * C₁ + h * M₂) + 1 := by positivity
    have hle_M : |X (t + h) - X t| + (r.η₁ + r.β * cStar) * |∫ τ in (0 : ℝ)..h, X (t + τ)| +
        r.β * |∫ τ in (0 : ℝ)..h, ⟪W1p.value (w₀ (t + τ)), W1p.value (w₁ (t + τ))⟫_ℝ| ≤
        (2 * C₁ + h * M₂) * δ := by
      have halg : 2 * C₁ * δ + (r.η₁ + r.β * cStar) * (h * (C₁ * δ)) +
          r.β * (h * (δ * ((K_max + cStar) * Real.sqrt vol))) = (2 * C₁ + h * M₂) * δ := by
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

private lemma extHeroinQuad_pointwise_le (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    let yStar := extEndemicEquilibrium r
    let wH := r.κ₂ / r.κ₁
    let α_H := min (r.η₃ + r.γ₂) (2 * (r.η₆ + r.γ₄))
    let C_σ := r.σ ^ 2 / (r.η₃ + r.γ₂)
    2 * ((y 3 - yStar 3) * extSchrReaction r y 3) + α_H * (y 3 - yStar 3) ^ 2 +
      (2 * wH * ((y 4 - yStar 4) * extSchrReaction r y 4) +
        wH * α_H * (y 4 - yStar 4) ^ 2) ≤
      C_σ * (y 1 - yStar 1) ^ 2 := by
  intro yStar wH α_H C_σ
  have hid := extHeroinQuad_deriv_eq r y
  have hη₃γ₂ : 0 < r.η₃ + r.γ₂ := by linarith [r.η₃_pos, r.γ₂_pos]
  have hwH_pos : 0 < wH := div_pos r.κ₂_pos r.κ₁_pos
  have hsq_pen : 0 ≤ 2 * r.κ₁ * ((y 3 - yStar 3) - wH * (y 4 - yStar 4)) ^ 2 :=
    mul_nonneg (mul_pos two_pos r.κ₁_pos).le (sq_nonneg _)
  have hyoung : 2 * r.σ * (y 3 - yStar 3) * (y 1 - yStar 1) ≤
      (r.η₃ + r.γ₂) * (y 3 - yStar 3) ^ 2 + C_σ * (y 1 - yStar 1) ^ 2 := by
    have hsq := div_nonneg (sq_nonneg ((r.η₃ + r.γ₂) * (y 3 - yStar 3) - r.σ * (y 1 - yStar 1)))
      hη₃γ₂.le
    have heq : ((r.η₃ + r.γ₂) * (y 3 - yStar 3) - r.σ * (y 1 - yStar 1)) ^ 2 / (r.η₃ + r.γ₂) =
        (r.η₃ + r.γ₂) * (y 3 - yStar 3) ^ 2 + C_σ * (y 1 - yStar 1) ^ 2 -
          2 * r.σ * (y 3 - yStar 3) * (y 1 - yStar 1) := by
      dsimp only [C_σ]; field_simp [hη₃γ₂.ne']; ring
    linarith
  have h1_le : α_H * (y 3 - yStar 3) ^ 2 ≤ (r.η₃ + r.γ₂) * (y 3 - yStar 3) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2_le : wH * α_H * (y 4 - yStar 4) ^ 2 ≤
      2 * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) * (y 4 - yStar 4) ^ 2 := by
    have hco : wH * α_H ≤ 2 * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) := by
      have := mul_le_mul_of_nonneg_left (min_le_right (r.η₃ + r.γ₂) (2 * (r.η₆ + r.γ₄))) hwH_pos.le
      have halg : wH * (2 * (r.η₆ + r.γ₄)) = 2 * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) := by
        dsimp only [wH]; ring
      linarith
    exact mul_le_mul_of_nonneg_right hco (sq_nonneg _)
  have hre : 2 * ((y 3 - yStar 3) * extSchrReaction r y 3) +
      2 * wH * ((y 4 - yStar 4) * extSchrReaction r y 4) =
      2 * (y 3 - yStar 3) * extSchrReaction r y 3 +
      2 * (r.κ₂ / r.κ₁) * (y 4 - yStar 4) * extSchrReaction r y 4 := by dsimp only [wH]; ring
  dsimp only [yStar, wH] at hid hsq_pen hre ⊢
  linarith

private lemma ext_tendsto_u3_u4_of_tendsto_u1
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u)
    (hu0_init : ∀ i : Fin 6, u i 0 = Wkp.firstOrder 1 (ϑ₀ i))
    (hcont : ∀ i : Fin 6, ContinuousOn (u i) (Ici 0))
    (ht1 : Tendsto (fun t ↦ ‖W1p.value (u 1 t - W1p.const (extEndemicEquilibrium r 1))‖)
      atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖W1p.value (u 3 t - W1p.const (extEndemicEquilibrium r 3))‖) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ ‖W1p.value (u 4 t - W1p.const (extEndemicEquilibrium r 4))‖) atTop (𝓝 0) := by
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let yStar := extEndemicEquilibrium r
  let w : Fin 6 → ℝ → W1p volume 𝒰 2 := fun i t ↦ u i t - W1p.const (yStar i)
  let wH : ℝ := r.κ₂ / r.κ₁
  have hwH_pos : 0 < wH := div_pos r.κ₂_pos r.κ₁_pos
  let α_H : ℝ := min (r.η₃ + r.γ₂) (2 * (r.η₆ + r.γ₄))
  have hη₃γ₂_pos : 0 < r.η₃ + r.γ₂ := by linarith [r.η₃_pos, r.γ₂_pos]
  have hαH_pos : 0 < α_H := lt_min hη₃γ₂_pos (by linarith [r.η₆_pos, r.γ₄_pos])
  let C_σ : ℝ := r.σ ^ 2 / (r.η₃ + r.γ₂)
  have hCσ_nn : 0 ≤ C_σ := div_nonneg (sq_nonneg _) hη₃γ₂_pos.le
  let Q_H : ℝ → ℝ := fun t ↦ ‖W1p.value (w 3 t)‖ ^ 2 + wH * ‖W1p.value (w 4 t)‖ ^ 2
  let g_C : ℝ → ℝ := fun t ↦ C_σ * ‖W1p.value (w 1 t)‖ ^ 2
  have hQ_bd : ∀ t : ℝ, 0 < t → Q_H t ≤ Real.exp (-α_H * t) * Q_H 0 +
      ∫ s in (0 : ℝ)..t, Real.exp (-α_H * (t - s)) * g_C s := by
    intro t ht_pos
    have := isFiniteMeasure_restrict_Ioo_eg 0 t
    obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu t ht_pos
    obtain ⟨h_f, u', hh_mem, hsol, hF_ae, _⟩ :=
      exists_linear_of_isStrongReactionDiffusionSolution h𝒰 ht_pos r.d_pos hs
    have hw3_sol : IsLinearNeumannParabolicSolution 𝒰 t r.d⁻¹ (w 3 0)
        (fun s ↦ r.d⁻¹ • h_f 3 s) (w 3) (u' 3) := by
      simpa only [w, hu0_init 3] using linearNeumannParabolic_sub_const (yStar 3) (hsol 3)
    have hw4_sol : IsLinearNeumannParabolicSolution 𝒰 t r.d⁻¹ (w 4 0)
        (fun s ↦ r.d⁻¹ • h_f 4 s) (w 4) (u' 4) := by
      simpa only [w, hu0_init 4] using linearNeumannParabolic_sub_const (yStar 4) (hsol 4)
    have hv3_sol := isLinearNeumannParabolicSolution_exp_mul ht_pos.le (α_H / 2) hw3_sol
    have hv4_sol := isLinearNeumannParabolicSolution_exp_mul ht_pos.le (α_H / 2) hw4_sol
    have hen3 := linearNeumannParabolic_l2_energy_identity ht_pos.le hv3_sol ⟨ht_pos.le, le_rfl⟩
    have hen4 := linearNeumannParabolic_l2_energy_identity ht_pos.le hv4_sol ⟨ht_pos.le, le_rfl⟩
    let v : Fin 6 → ℝ → W1p volume 𝒰 2 := fun i s ↦ Real.exp ((α_H / 2) * s) • w i s
    let H : Fin 6 → ℝ → SpatialL2 𝒰 := fun i s ↦ Real.exp ((α_H / 2) * s) •
      (r.d⁻¹ • h_f i s + (r.d⁻¹ * (α_H / 2)) • W1p.value (w i s))
    have hv_val : ∀ i s, W1p.value (v i s) = Real.exp ((α_H / 2) * s) • W1p.value (w i s) :=
      fun i s ↦ by rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    have hexp_sq : ∀ s, Real.exp ((α_H / 2) * s) ^ 2 = Real.exp (α_H * s) := fun s ↦ by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_bdd : ∀ c : ℝ, MemLp (fun s ↦ Real.exp (c * s)) ∞ (volume.restrict (Ioo 0 t)) :=
      fun c ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self ∞
    have hi_H : ∀ i : Fin 6, IntervalIntegrable
        (fun s ↦ ⟪H i s, W1p.value (v i s)⟫_ℝ) volume 0 t := fun i ↦ by
      have hwi := memLp_w1p_value_sub_const_of_isGlobalStrong h𝒰 r.d_pos hu i (yStar i) ht_pos
      have hHi : MemLp (H i) 2 (volume.restrict (Ioo 0 t)) := (hexp_bdd (α_H / 2)).smul
        (((hh_mem i).const_smul r.d⁻¹).add (hwi.const_smul (r.d⁻¹ * (α_H / 2))))
      have hvi : MemLp (fun s ↦ W1p.value (v i s)) 2 (volume.restrict (Ioo 0 t)) :=
        (funext (hv_val i) : (fun s ↦ W1p.value (v i s)) = _) ▸ (hexp_bdd (α_H / 2)).smul hwi
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mpr
        (hHi.integrable_inner hvi)
    have hpt_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
        ⟪H 3 s, W1p.value (v 3 s)⟫_ℝ + wH * ⟪H 4 s, W1p.value (v 4 s)⟫_ℝ ≤
          (r.d⁻¹ / 2) * (Real.exp (α_H * s) * g_C s) := by
      filter_upwards [hF_ae 3, hF_ae 4] with s hs3 hs4
      have hexp_fact : ⟪H 3 s, W1p.value (v 3 s)⟫_ℝ + wH * ⟪H 4 s, W1p.value (v 4 s)⟫_ℝ =
          (r.d⁻¹ / 2) * Real.exp (α_H * s) *
            ((2 * ⟪h_f 3 s, W1p.value (w 3 s)⟫_ℝ + α_H * ‖W1p.value (w 3 s)‖ ^ 2) +
              wH * (2 * ⟪h_f 4 s, W1p.value (w 4 s)⟫_ℝ + α_H * ‖W1p.value (w 4 s)‖ ^ 2)) := by
        simp only [H, hv_val, inner_add_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, ← hexp_sq s]
        ring
      rw [hexp_fact, ← mul_assoc (r.d⁻¹ / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (inv_pos.mpr r.d_pos).le
        two_pos.le) (Real.exp_pos _).le)
      have h3i : Integrable (fun x ↦ 2 * (W1p.value (w 3 s) x * h_f 3 s x)) μ :=
        ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul 2
      have h4i : Integrable (fun x ↦ 2 * wH * (W1p.value (w 4 s) x * h_f 4 s x)) μ :=
        ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul (2 * wH)
      have h3q : Integrable (fun x ↦ α_H * (W1p.value (w 3 s) x) ^ 2) μ :=
        (Lp.memLp _).integrable_sq.const_mul α_H
      have h4q : Integrable (fun x ↦ wH * α_H * (W1p.value (w 4 s) x) ^ 2) μ :=
        (Lp.memLp _).integrable_sq.const_mul (wH * α_H)
      have h1q : Integrable (fun x ↦ C_σ * (W1p.value (w 1 s) x) ^ 2) μ :=
        (Lp.memLp _).integrable_sq.const_mul C_σ
      have h3iq : Integrable (fun x ↦ 2 * (W1p.value (w 3 s) x * h_f 3 s x) +
          α_H * (W1p.value (w 3 s) x) ^ 2) μ := h3i.add h3q
      have h4iq : Integrable (fun x ↦ 2 * wH * (W1p.value (w 4 s) x * h_f 4 s x) +
          wH * α_H * (W1p.value (w 4 s) x) ^ 2) μ := h4i.add h4q
      have h34iq : Integrable (fun x ↦ (2 * (W1p.value (w 3 s) x * h_f 3 s x) +
          α_H * (W1p.value (w 3 s) x) ^ 2) +
          (2 * wH * (W1p.value (w 4 s) x * h_f 4 s x) +
            wH * α_H * (W1p.value (w 4 s) x) ^ 2)) μ := h3iq.add h4iq
      have hlhs_int : (2 * ⟪h_f 3 s, W1p.value (w 3 s)⟫_ℝ + α_H * ‖W1p.value (w 3 s)‖ ^ 2) +
          wH * (2 * ⟪h_f 4 s, W1p.value (w 4 s)⟫_ℝ + α_H * ‖W1p.value (w 4 s)‖ ^ 2) =
          ∫ x in ↑𝒰, ((2 * (W1p.value (w 3 s) x * h_f 3 s x) +
              α_H * (W1p.value (w 3 s) x) ^ 2) +
            (2 * wH * (W1p.value (w 4 s) x * h_f 4 s x) +
              wH * α_H * (W1p.value (w 4 s) x) ^ 2)) := by
        rw [integral_add h3iq h4iq, integral_add h3i h3q, integral_add h4i h4q,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          W1p.integral_value_sq_eq_norm_value_sq, W1p.integral_value_sq_eq_norm_value_sq]
        have hi_eq : ∀ i : Fin 6, ∫ x in ↑𝒰, W1p.value (w i s) x * h_f i s x =
            ⟪h_f i s, W1p.value (w i s)⟫_ℝ := fun i ↦ by
          rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun _ ↦ by
            dsimp only; rw [RCLike.inner_apply, conj_trivial])
        rw [hi_eq 3, hi_eq 4]; ring
      have hrhs_int : g_C s = ∫ x in ↑𝒰, C_σ * (W1p.value (w 1 s) x) ^ 2 := by
        rw [integral_const_mul, W1p.integral_value_sq_eq_norm_value_sq]
      rw [hlhs_int, hrhs_int]
      refine integral_mono_ae h34iq h1q ?_
      filter_upwards [hs3, hs4, w1p_val_sub_const_ae_eg (u 1 s) (yStar 1),
        w1p_val_sub_const_ae_eg (u 3 s) (yStar 3),
        w1p_val_sub_const_ae_eg (u 4 s) (yStar 4)] with x hx3 hx4 hw1x hw3x hw4x
      rw [hx3, hx4, hw1x, hw3x, hw4x]
      exact extHeroinQuad_pointwise_le r (fun j ↦ W1p.value (u j s) x)
    have hg_cont_t : ContinuousOn (fun s ↦ (r.d⁻¹ / 2) * (Real.exp (α_H * s) * g_C s)) (Icc 0 t) :=
      continuousOn_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn.mul (continuousOn_const.mul
        ((continuousOn_w1p_value_sub_eg ((hcont 1).mono Icc_subset_Ici_self) _).norm.pow 2)))
    have hint_le : (∫ s in (0 : ℝ)..t, ⟪H 3 s, W1p.value (v 3 s)⟫_ℝ) +
        wH * (∫ s in (0 : ℝ)..t, ⟪H 4 s, W1p.value (v 4 s)⟫_ℝ) ≤
        (r.d⁻¹ / 2) * ∫ s in (0 : ℝ)..t, Real.exp (α_H * s) * g_C s := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi_H 3) ((hi_H 4).const_mul wH),
        ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp
          ((hi_H 3).add ((hi_H 4).const_mul wH)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp
          (hg_cont_t.intervalIntegrable_of_Icc ht_pos.le)) hpt_ae
    have hgrad_nn : 0 ≤ (∫ s in (0 : ℝ)..t, ‖W1p.gradient (v 3 s)‖ ^ 2) +
        wH * ∫ s in (0 : ℝ)..t, ‖W1p.gradient (v 4 s)‖ ^ 2 :=
      add_nonneg (intervalIntegral.integral_nonneg ht_pos.le fun _ _ ↦ sq_nonneg _)
        (mul_nonneg hwH_pos.le (intervalIntegral.integral_nonneg ht_pos.le fun _ _ ↦ sq_nonneg _))
    have hvt_norm : ∀ i : Fin 6,
        ‖W1p.value (v i t)‖ ^ 2 = Real.exp (α_H * t) * ‖W1p.value (w i t)‖ ^ 2 := fun i ↦ by
      rw [hv_val i t, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hexp_sq t]
    change (r.d⁻¹ / 2) * ‖W1p.value (v 3 t)‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ‖W1p.gradient (v 3 s)‖ ^ 2 =
      (r.d⁻¹ / 2) * ‖W1p.value (w 3 0)‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ⟪H 3 s, W1p.value (v 3 s)⟫_ℝ at hen3
    change (r.d⁻¹ / 2) * ‖W1p.value (v 4 t)‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ‖W1p.gradient (v 4 s)‖ ^ 2 =
      (r.d⁻¹ / 2) * ‖W1p.value (w 4 0)‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ⟪H 4 s, W1p.value (v 4 s)⟫_ℝ at hen4
    rw [hvt_norm 3] at hen3; rw [hvt_norm 4] at hen4
    have hcomb : (r.d⁻¹ / 2) * (Real.exp (α_H * t) * Q_H t) ≤
        (r.d⁻¹ / 2) * Q_H 0 + (r.d⁻¹ / 2) * ∫ s in (0 : ℝ)..t, Real.exp (α_H * s) * g_C s := by
      have h1 := congrArg (wH * ·) hen4
      dsimp only [Q_H]; linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg (mul_pos two_pos r.d_pos).le (Real.exp_pos (-α_H * t)).le)
    have hexp0 : Real.exp (-α_H * t) * Real.exp (α_H * t) = 1 := by
      rw [← Real.exp_add, show -α_H * t + α_H * t = 0 by ring, Real.exp_zero]
    have hlhs : (2 * r.d * Real.exp (-α_H * t)) *
        ((r.d⁻¹ / 2) * (Real.exp (α_H * t) * Q_H t)) = Q_H t := by
      calc (2 * r.d * Real.exp (-α_H * t)) * ((r.d⁻¹ / 2) * (Real.exp (α_H * t) * Q_H t))
          = (r.d * r.d⁻¹) * (Real.exp (-α_H * t) * Real.exp (α_H * t)) * Q_H t := by ring
        _ = Q_H t := by rw [mul_inv_cancel₀ r.d_pos.ne', hexp0]; ring
    have hrhs : (2 * r.d * Real.exp (-α_H * t)) *
        ((r.d⁻¹ / 2) * Q_H 0 + (r.d⁻¹ / 2) * ∫ s in (0 : ℝ)..t, Real.exp (α_H * s) * g_C s) =
        Real.exp (-α_H * t) * Q_H 0 +
          ∫ s in (0 : ℝ)..t, Real.exp (-α_H * (t - s)) * g_C s := by
      have hd1 : (2 * r.d * Real.exp (-α_H * t)) * ((r.d⁻¹ / 2) * Q_H 0) =
          Real.exp (-α_H * t) * Q_H 0 := by field_simp [r.d_pos.ne']
      have hd2 : (2 * r.d * Real.exp (-α_H * t)) *
          ((r.d⁻¹ / 2) * ∫ s in (0 : ℝ)..t, Real.exp (α_H * s) * g_C s) =
          Real.exp (-α_H * t) * ∫ s in (0 : ℝ)..t, Real.exp (α_H * s) * g_C s := by
        field_simp [r.d_pos.ne']
      rw [mul_add, hd1, hd2, ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rwa [hlhs, hrhs] at hmul
  have hQ_tend : Tendsto Q_H atTop (𝓝 0) :=
    tendsto_zero_of_exp_integral_bound hαH_pos
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg hwH_pos.le (sq_nonneg _)))
      (fun _ _ ↦ mul_nonneg hCσ_nn (sq_nonneg _))
      (fun T hT ↦ (continuousOn_const.mul
        ((continuousOn_w1p_value_sub_eg ((hcont 1).mono Icc_subset_Ici_self) _).norm.pow 2)
        ).intervalIntegrable_of_Icc hT.le)
      (by simpa only [g_C, w, yStar, zero_pow two_ne_zero, mul_zero] using
        (ht1.pow 2).const_mul C_σ)
      hQ_bd
  have h3_sq : Tendsto (fun t ↦ ‖W1p.value (w 3 t)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ_tend
      (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun t ↦ le_add_of_nonneg_right (mul_nonneg hwH_pos.le (sq_nonneg _)))
  have h4_sq : Tendsto (fun t ↦ ‖W1p.value (w 4 t)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hQ_tend.const_mul wH⁻¹)
      (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun t ↦ by
        rw [le_inv_mul_iff₀ hwH_pos]
        exact le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨by simpa only [Function.comp_def, Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp h3_sq).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _),
    by simpa only [Function.comp_def, Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp h4_sq).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)⟩

private lemma ext_tendsto_u2_u5_of_tendsto
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u)
    (ht1 : Tendsto (fun t ↦ ‖W1p.value (u 1 t - W1p.const (extEndemicEquilibrium r 1))‖)
      atTop (𝓝 0))
    (ht3 : Tendsto (fun t ↦ ‖W1p.value (u 3 t - W1p.const (extEndemicEquilibrium r 3))‖)
      atTop (𝓝 0))
    (ht4 : Tendsto (fun t ↦ ‖W1p.value (u 4 t - W1p.const (extEndemicEquilibrium r 4))‖)
      atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖W1p.value (u 2 t - W1p.const (extEndemicEquilibrium r 2))‖) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ ‖W1p.value (u 5 t - W1p.const (extEndemicEquilibrium r 5))‖) atTop (𝓝 0) := by
  let yStar := extEndemicEquilibrium r
  let w : Fin 6 → ℝ → W1p volume 𝒰 2 := fun i t ↦ u i t - W1p.const (yStar i)
  have heq2 : r.μ₁ * yStar 1 - (r.η₅ + r.γ₃ + r.μ₂) * yStar 2 = 0 := by
    simpa only [extSchrReaction_two, Pi.zero_apply] using
      congrFun (extSchrReaction_extEndemicEquilibrium r) 2
  have heq5 : r.γ₁ * yStar 1 + r.γ₂ * yStar 3 + r.γ₃ * yStar 2 + r.γ₄ * yStar 4 -
      r.η₄ * yStar 5 = 0 := by
    simpa only [extSchrReaction_five, Pi.zero_apply] using
      congrFun (extSchrReaction_extEndemicEquilibrium r) 5
  let g₂ : ℝ → SpatialL2 𝒰 := fun s ↦ r.μ₁ • W1p.value (w 1 s)
  have hg₂_tend : Tendsto (fun t ↦ ‖g₂ t‖) atTop (𝓝 0) := by
    simpa only [g₂, norm_smul, Real.norm_of_nonneg r.μ₁_pos.le, mul_zero] using ht1.const_mul r.μ₁
  have hsol₂ : ∀ b : ℝ, 0 < b → MemLp g₂ 2 (volume.restrict (Ioo 0 b)) ∧
      ∃ w' : ℝ → SpatialL2 𝒰, IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹
        (Wkp.firstOrder 1 (ϑ₀ 2) - W1p.const (yStar 2))
        (fun s ↦ r.d⁻¹ • (-((r.η₅ + r.γ₃ + r.μ₂) • W1p.value (w 2 s)) + g₂ s)) (w 2) w' :=
    fun b hb ↦ damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 2 (yStar 2)
      (r.η₅ + r.γ₃ + r.μ₂) g₂ hb (by
        filter_upwards with s
        filter_upwards [Lp.coeFn_smul r.μ₁ (W1p.value (w 1 s)),
          w1p_val_sub_const_ae_eg (u 1 s) (yStar 1)] with x hsm hw1x
        rw [hsm, Pi.smul_apply, smul_eq_mul, hw1x, extSchrReaction_two]; linarith)
  have ht2 := tendsto_norm_zero_of_damped_linear_parabolic r.d_pos
    (by linarith [r.η₅_pos, r.γ₃_pos, r.μ₂_pos]) (fun b hb ↦ (hsol₂ b hb).2)
    (fun b hb ↦ (hsol₂ b hb).1) hg₂_tend
  let g₅ : ℝ → SpatialL2 𝒰 := fun s ↦ r.γ₁ • W1p.value (w 1 s) + r.γ₂ • W1p.value (w 3 s) +
    r.γ₃ • W1p.value (w 2 s) + r.γ₄ • W1p.value (w 4 s)
  have ht1' : Tendsto (fun t ↦ ‖W1p.value (w 1 t)‖) atTop (𝓝 0) := ht1
  have ht3' : Tendsto (fun t ↦ ‖W1p.value (w 3 t)‖) atTop (𝓝 0) := ht3
  have ht4' : Tendsto (fun t ↦ ‖W1p.value (w 4 t)‖) atTop (𝓝 0) := ht4
  have hg₅_tend : Tendsto (fun t ↦ ‖g₅ t‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, add_zero] using (((ht1'.const_mul r.γ₁).add
        (ht3'.const_mul r.γ₂)).add (ht2.const_mul r.γ₃)).add (ht4'.const_mul r.γ₄))
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun t ↦ by
        have h1 := norm_add_le (r.γ₁ • W1p.value (w 1 t) + r.γ₂ • W1p.value (w 3 t) +
          r.γ₃ • W1p.value (w 2 t)) (r.γ₄ • W1p.value (w 4 t))
        have h2 := norm_add_le (r.γ₁ • W1p.value (w 1 t) + r.γ₂ • W1p.value (w 3 t))
          (r.γ₃ • W1p.value (w 2 t))
        have h3 := norm_add_le (r.γ₁ • W1p.value (w 1 t)) (r.γ₂ • W1p.value (w 3 t))
        simp only [norm_smul, Real.norm_of_nonneg r.γ₁_pos.le, Real.norm_of_nonneg r.γ₂_pos.le,
          Real.norm_of_nonneg r.γ₃_pos.le, Real.norm_of_nonneg r.γ₄_pos.le] at h1 h2 h3
        dsimp only [g₅]; linarith)
  have hsol₅ : ∀ b : ℝ, 0 < b → MemLp g₅ 2 (volume.restrict (Ioo 0 b)) ∧
      ∃ w' : ℝ → SpatialL2 𝒰, IsLinearNeumannParabolicSolution 𝒰 b r.d⁻¹
        (Wkp.firstOrder 1 (ϑ₀ 5) - W1p.const (yStar 5))
        (fun s ↦ r.d⁻¹ • (-(r.η₄ • W1p.value (w 5 s)) + g₅ s)) (w 5) w' := fun b hb ↦
    damped_component_sol_of_isGlobalStrong h𝒰 r.d_pos hu 5 (yStar 5) r.η₄ g₅ hb (by
      filter_upwards with s
      filter_upwards [Lp.coeFn_add (r.γ₁ • W1p.value (w 1 s) + r.γ₂ • W1p.value (w 3 s) +
          r.γ₃ • W1p.value (w 2 s)) (r.γ₄ • W1p.value (w 4 s)),
        Lp.coeFn_add (r.γ₁ • W1p.value (w 1 s) + r.γ₂ • W1p.value (w 3 s))
          (r.γ₃ • W1p.value (w 2 s)),
        Lp.coeFn_add (r.γ₁ • W1p.value (w 1 s)) (r.γ₂ • W1p.value (w 3 s)),
        Lp.coeFn_smul r.γ₁ (W1p.value (w 1 s)), Lp.coeFn_smul r.γ₂ (W1p.value (w 3 s)),
        Lp.coeFn_smul r.γ₃ (W1p.value (w 2 s)), Lp.coeFn_smul r.γ₄ (W1p.value (w 4 s)),
        w1p_val_sub_const_ae_eg (u 1 s) (yStar 1), w1p_val_sub_const_ae_eg (u 2 s) (yStar 2),
        w1p_val_sub_const_ae_eg (u 3 s) (yStar 3), w1p_val_sub_const_ae_eg (u 4 s) (yStar 4)]
        with x ha1 ha2 ha3 hsm1 hsm2 hsm3 hsm4 hw1 hw2 hw3 hw4
      rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, hsm1, hsm2, hsm3, hsm4,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hw1, hw2, hw3, hw4,
        extSchrReaction_five]; linarith)
  exact ⟨ht2, tendsto_norm_zero_of_damped_linear_parabolic r.d_pos r.η₄_pos
    (fun b hb ↦ (hsol₅ b hb).2) (fun b hb ↦ (hsol₅ b hb).1) hg₅_tend⟩

private lemma ext_tendsto_l2EquilibriumDist_of_components
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))]
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (u : Fin 6 → ℝ → W1p volume 𝒰 2) (eqPt : Fin 6 → ℝ)
    (hcomp : ∀ i : Fin 6,
      Tendsto (fun t ↦ ‖W1p.value (u i t - W1p.const (eqPt i))‖) atTop (𝓝 0)) :
    Tendsto (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 6 (fun i ↦ W1p.value (u i t)) eqPt)
      atTop (𝓝 0) := by
  have hdist_eq : (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 6 (fun i ↦ W1p.value (u i t)) eqPt) =
      fun t ↦ Real.sqrt (∑ i : Fin 6, ‖W1p.value (u i t - W1p.const (eqPt i))‖ ^ 2) :=
    funext fun t ↦ by
      rw [l2EquilibriumDist_def]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [w1p_value_sub_const_eq]
  have hsum_tend : Tendsto
      (fun t ↦ ∑ i : Fin 6, ‖W1p.value (u i t - W1p.const (eqPt i))‖ ^ 2) atTop (𝓝 0) := by
    have hsq : ∀ i : Fin 6,
        Tendsto (fun t ↦ ‖W1p.value (u i t - W1p.const (eqPt i))‖ ^ 2) atTop (𝓝 0) := fun i ↦ by
      simpa only [zero_pow two_ne_zero] using (hcomp i).pow 2
    simp_rw [Fin.sum_univ_six]
    simpa only [add_zero] using
      (((((hsq 0).add (hsq 1)).add (hsq 2)).add (hsq 3)).add (hsq 4)).add (hsq 5)
  rw [hdist_eq]
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsum_tend

/-! ### Section 7.2.2 Endemic Global Asymptotic Stability Theorems -/

private lemma ext_endemic_tendsto_of_pos_lower
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r)
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2} {u : Fin 6 → ℝ → W1p volume 𝒰 2}
    (hϑ₀ : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₀_le : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ 1) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 6 r.d (extSchrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ϑ₀ i)) u) :
    Tendsto (fun t ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 6
      (fun i ↦ W1p.value (u i t)) (extEndemicEquilibrium r)) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨K_max, hK_pos, hΛ_le, hbds, hu0_init, hcont⟩ :=
    extSchr_global_uniform_bounds h𝒰.isSmoothBoundedDomain r hϑ₀ hu
  obtain ⟨hint_u0, hint_grad1⟩ := ext_endemic_volterra_integral_bound h𝒰 r hR0 hK_pos hΛ_le hc₀
    hϑ₀ hc₀_le hu hbds hu0_init hcont
  obtain ⟨M₀, hM₀_nn, hlip0⟩ := ext_upper_lip_norm_sq_sub_const_of_ae_le h𝒰.isSmoothBoundedDomain r
    hK_pos hu hbds hcont 0 (extEndemicEquilibrium r 0)
  have hu0_sq_tend : Tendsto (fun t ↦
      ‖W1p.value (u 0 t - W1p.const (extEndemicEquilibrium r 0))‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_integrableOn_Ici_of_upper_lip hM₀_nn (fun _ _ ↦ sq_nonneg _) hint_u0
      fun s t hs hst ↦ hlip0 s t (by linarith) hst
  have hu0_tend : Tendsto (fun t ↦ ‖W1p.value (u 0 t - W1p.const (extEndemicEquilibrium r 0))‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hu0_sq_tend).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  have hY_tend := ext_endemic_u1_mean_tendsto_zero h𝒰.isSmoothBoundedDomain r hR0 hK_pos hu hbds
    hcont hu0_tend
  obtain ⟨C_P, _, hPW⟩ := exists_mean_poincare_w1p_dim2 h𝒰
  have hvol_pos : 0 < volume.real (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) :=
    volume_real_pos_of_smoothConnected h𝒰
  let w₁ : ℝ → W1p volume 𝒰 2 := fun t ↦ u 1 t - W1p.const (extEndemicEquilibrium r 1)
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
        (continuousOn_w1p_value_sub_eg ((hcont 1).mono (Ici_subset_Ici.mpr zero_le_one)) _)
    exact continuousOn_const.mul (hY_c.pow 2)
  have hw1_sq_c : ContinuousOn (fun t ↦ ‖W1p.value (w₁ t)‖ ^ 2) (Ici 1) :=
    (continuousOn_w1p_value_sub_eg ((hcont 1).mono (Ici_subset_Ici.mpr zero_le_one)) _).norm.pow 2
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
  obtain ⟨M₁, hM₁_nn, hlip1⟩ := ext_upper_lip_norm_sq_sub_const_of_ae_le h𝒰.isSmoothBoundedDomain r
    hK_pos hu hbds hcont 1 (extEndemicEquilibrium r 1)
  have hu1_sq_tend : Tendsto (fun t ↦ ‖W1p.value (w₁ t)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_intervalIntegral_tendsto_and_upper_lip hM₁_nn (fun _ _ ↦ sq_nonneg _)
      (fun a _ ha hab ↦ (hw1_sq_c.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc (μ := volume) hab)
      (fun s t hs hst ↦ hlip1 s t (by linarith) hst) havg1
  have hu1_tend : Tendsto (fun t ↦ ‖W1p.value (u 1 t - W1p.const (extEndemicEquilibrium r 1))‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hu1_sq_tend).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨hu3_tend, hu4_tend⟩ := ext_tendsto_u3_u4_of_tendsto_u1 h𝒰.isSmoothBoundedDomain r hu
    hu0_init hcont hu1_tend
  obtain ⟨hu2_tend, hu5_tend⟩ := ext_tendsto_u2_u5_of_tendsto h𝒰.isSmoothBoundedDomain r hu
    hu1_tend hu3_tend hu4_tend
  exact ext_tendsto_l2EquilibriumDist_of_components h𝒰.isSmoothBoundedDomain u
    (extEndemicEquilibrium r) fun i ↦ by fin_cases i <;> dsimp only <;> assumption

/-- Supercritical `(L²(𝒰))⁶` global asymptotic stability of the extended endemic equilibrium `E*`
over all non-negative `(H²(𝒰))⁶` initial data with non-vanishing active cocaine compartment
(`¬ (ϑ₀ 1 =ᵐ[μ] 0)`), whenever `1 < extBasicReproductionNumber r`. -/
theorem isEndemicGloballyAsymptoticallyStableL2_extEndemic_of_one_lt
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    IsEndemicGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      1 (extEndemicEquilibrium r) := by
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  rw [isEndemicGloballyAsymptoticallyStableL2_iff]
  refine ⟨isLyapunovStableL2_extEndemic_of_one_lt h𝒰.isSmoothBoundedDomain r hR0,
    fun ϑ₀ u hϑ₀ hϑ₀_ne hu ↦ ?_⟩
  obtain ⟨_, _, hinv⟩ := exists_sum_bound_of_isGlobalStrongExtSCHRSolution r
    h𝒰.isSmoothBoundedDomain hϑ₀ (isGlobalStrongExtSCHRSolution_iff.mpr hu)
  have hnn : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 6,
      0 ≤ᵐ[μ] (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun t ht ↦ (hinv t ht).1
  have hF_low : ∀ y : Fin 6 → ℝ, (∀ j, 0 ≤ y j) →
      -(r.η₂ + r.σ + r.γ₁ + r.μ₁) * y 1 ≤ extSchrReaction r y 1 := fun y hy ↦ by
    rw [extSchrReaction_one]
    linarith [mul_nonneg (mul_nonneg r.β_pos.le (hy 0)) (hy 1), mul_nonneg r.μ₂_pos.le (hy 2)]
  obtain ⟨T₂, c₁, ϑ₀', u', _, hc₁, hϑ₀', hc₁_le, hu', hu'_eq⟩ :=
    exists_pos_lower_shift_of_ne_ae_zero h𝒰 r.d_pos
      (by positivity [r.η₂_pos, r.σ_pos, r.γ₁_pos, r.μ₁_pos]) (extSchrReaction r) 1
      hu hnn hF_low (hϑ₀ 1) hϑ₀_ne
  have htend' := ext_endemic_tendsto_of_pos_lower h𝒰 r hR0 hϑ₀' hc₁ hc₁_le hu'
  have hshift_eq : (fun t : ℝ ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 6
      (fun i ↦ W1p.value (u' i t)) (extEndemicEquilibrium r))
      =ᶠ[atTop] fun t : ℝ ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 6
        (fun i ↦ W1p.value (u i (T₂ + t))) (extEndemicEquilibrium r) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    congr 1; ext i; rw [hu'_eq i t ht]
  have htend_shift : Tendsto (fun t : ℝ ↦ l2EquilibriumDist 𝒰 h𝒰.isBounded 6
      (fun i ↦ W1p.value (u i (T₂ + t))) (extEndemicEquilibrium r)) atTop (𝓝 0) :=
    htend'.congr' hshift_eq
  have hsub_top : Tendsto (fun s : ℝ ↦ s - T₂) atTop atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨B + T₂, fun s hs ↦ by linarith⟩
  exact (htend_shift.comp hsub_top).congr' (by
    filter_upwards [eventually_ge_atTop T₂] with s hs
    simp only [Function.comp_def, add_sub_cancel])

/-- **Section 7.2.2 extended endemic stability theorem**: on any smooth bounded connected planar
domain `𝒰 ⊂ ℝ²`, whenever `1 < extBasicReproductionNumber r`, the extended endemic equilibrium `E*`
is locally asymptotically stable in `(L²(𝒰))⁶`, fails unconditional global asymptotic stability on
the `C⁰ = 0` invariant boundary, and is globally asymptotically stable in `(L²(𝒰))⁶` over all
non-negative `(H²(𝒰))⁶` initial data with `¬ (ϑ₀ 1 =ᵐ[μ] 0)`. -/
theorem ext_endemic_stability_theorem
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothConnectedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ExtEpidemicRates) (hR0 : 1 < extBasicReproductionNumber r) :
    IsLocallyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      (extEndemicEquilibrium r) ∧
    ¬ IsGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      (extEndemicEquilibrium r) ∧
    IsEndemicGloballyAsymptoticallyStableL2 𝒰 h𝒰.isBounded 6 r.d (extSchrReaction r)
      1 (extEndemicEquilibrium r) :=
  ⟨isLocallyAsymptoticallyStableL2_extEndemic_of_one_lt h𝒰.isSmoothBoundedDomain r hR0,
    not_isGloballyAsymptoticallyStableL2_extEndemic_of_one_lt h𝒰 r hR0,
    isEndemicGloballyAsymptoticallyStableL2_extEndemic_of_one_lt h𝒰 r hR0⟩

end Papers.arxiv_2405_15532
