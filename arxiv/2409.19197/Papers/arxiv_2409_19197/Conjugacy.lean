module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "Smoothness of linearization by mixing parameters of dichotomy, bounded growth and
   perturbation", arXiv:2409.19197, https://arxiv.org/abs/2409.19197, DOI:
   https://doi.org/10.1007/s00030-026-01264-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19197.GreenMap

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Continuity, Alternative Characterizations, and Half-Line Topological Conjugacy

Completion of the proof of Theorem 1 on $[0, \infty)$ over an arbitrary real Banach space `E`:
continuity of the conjugacy maps `(TC1)` via dominated convergence and two-tail uniform weighted
norm approximation, alternative fixed-point and zero-time characterizations (`\eqref{caeq}`), and
the half-line nonuniform topological conjugacy theorem.

## Main declarations

- `Papers.arxiv_2409_19197.continuous_conjW_state`, `Papers.arxiv_2409_19197.continuous_conjG`,
  `Papers.arxiv_2409_19197.continuous_conjZElem`,
  `Papers.arxiv_2409_19197.continuous_conjZ_state`,
  `Papers.arxiv_2409_19197.continuous_conjH`: continuity of `conjW`, `conjG`, `conjZElem`,
  `conjZ`, and `conjH` with respect to initial state.
- `Papers.arxiv_2409_19197.conjW_add_conjZ_conjG`,
  `Papers.arxiv_2409_19197.conjW_conjH_add_conjZ`,
  `Papers.arxiv_2409_19197.conjG_eq_sub_conjZ`, `Papers.arxiv_2409_19197.conjH_eq_sub_conjW`,
  `Papers.arxiv_2409_19197.conjG_eq_linEvol_zero`: alternative characterizations of $G$ and $H$.
- `Papers.arxiv_2409_19197.isTopConjHalfLine_conjH_conjG`,
  `Papers.arxiv_2409_19197.exists_isTopConjHalfLine_of_dichotomy_boundedGrowth`:
  half-line nonuniform topological conjugacy theorem (`Theorem 1`).

## Source correspondence

Corresponds to `arXiv:2409.19197` (`Version_2025_nuevo.tex`):
- Section 2.2 (`\label{Teo1}`, `lines 785–833`): `isTopConjHalfLine_conjH_conjG`,
  `exists_isTopConjHalfLine_of_dichotomy_boundedGrowth`.
- Subsection 3.6 (`lines 1161–1281`): `(TC1)` continuity (`continuous_conjG`, `continuous_conjH`).
- Subsection 3.7 (`\eqref{caeq}`, `lines 1283–1313`): alternative characterizations.

## Formalization Notes

None (`continuous_conjZElem` uses a two-tail uniform approximation in `ExpWeightedHalfLine` norm
rather than pointwise dominated convergence).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2409_19197

open Dynamics

/-! ### 3.6 Continuity -/

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Continuity of `η ↦ conjW A f P t τ η` for fixed `t, τ ≥ 0` via dominated convergence and
flow Lipschitz continuity. -/
theorem continuous_conjW_state {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ M δ t τ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hδμα : δ + μ < α) (hεθ : ε < θ) (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    Continuous (fun η : E ↦ conjW A f P t τ η) := by
  let F : E → ℝ → E := fun η s ↦ greenOp A P t s (f s (nonlinFlow A f s τ η))
  let bound : ℝ → ℝ := fun s ↦
    if s ≤ t then (K * M * Real.exp (-α * t)) * Real.exp ((α + μ + δ) * s)
    else (K * M * Real.exp (α * t)) * Real.exp (-(α - (δ + μ)) * s)
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have hF_meas : ∀ η : E, AEStronglyMeasurable (F η) (volume.restrict (Ioi 0)) := fun η ↦
    (integrableOn_greenOp_f_nonlinFlow hA hf_cont hd hP1 hP2 hδμα ht τ η).aestronglyMeasurable
  have h_bound : ∀ η : E, ∀ᵐ s ∂volume.restrict (Ioi 0), ‖F η s‖ ≤ bound s := fun η ↦ by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun s (hs : 0 < s) ↦ ?_
    by_cases hst : s ≤ t
    · simp only [F, bound, hst, ↓reduceIte]
      have h1 := hd.norm_greenOp_le_of_le hs.le hst
      have h2 := hP2.bound hs.le (nonlinFlow A f s τ η)
      calc ‖greenOp A P t s (f s (nonlinFlow A f s τ η))‖
          ≤ ‖greenOp A P t s‖ * ‖f s (nonlinFlow A f s τ η)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (-α * (t - s) + μ * s)) * (M * Real.exp (δ * s)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hK0 (Real.exp_nonneg _))
        _ = (K * M * Real.exp (-α * t)) * Real.exp ((α + μ + δ) * s) := by
            rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (K * M), ← Real.exp_add]
            congr 2; ring
    · simp only [F, bound, hst, ↓reduceIte]
      have h1 := hd.norm_greenOp_le_of_gt ht (lt_of_not_ge hst)
      have h2 := hP2.bound hs.le (nonlinFlow A f s τ η)
      calc ‖greenOp A P t s (f s (nonlinFlow A f s τ η))‖
          ≤ ‖greenOp A P t s‖ * ‖f s (nonlinFlow A f s τ η)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (α * (t - s) + μ * s)) * (M * Real.exp (δ * s)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hK0 (Real.exp_nonneg _))
        _ = (K * M * Real.exp (α * t)) * Real.exp (-(α - (δ + μ)) * s) := by
            rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (K * M), ← Real.exp_add]
            congr 2; ring
  have h_bound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    change IntegrableOn bound (Ioi 0) volume
    rw [← Ioc_union_Ioi_eq_Ioi ht, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hc : IntegrableOn (fun s ↦ (K * M * Real.exp (-α * t)) * Real.exp ((α + μ + δ) * s))
          (Ioc 0 t) volume :=
        (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
      exact hc.congr_fun (fun s hs ↦ by simp only [bound, hs.2, ↓reduceIte]) measurableSet_Ioc
    · have hi : IntegrableOn
          (fun s ↦ (K * M * Real.exp (α * t)) * Real.exp (-(α - (δ + μ)) * s)) (Ioi t) volume :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hδμα)) t).const_mul _
      exact hi.congr_fun (fun s (hs : t < s) ↦ by
        simp only [bound, not_le.mpr hs, ↓reduceIte]) measurableSet_Ioi
  have h_cont : ∀ᵐ s ∂volume.restrict (Ioi 0), Continuous fun η ↦ F η s := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun s (hs : 0 < s) ↦ ?_
    let C_flow : ℝ := K₀ * Real.exp (a * |τ - s| + ε * τ) * Real.exp (K₀ * L_f / (θ - ε))
    have h_flow_lip : LipschitzWith ⟨max C_flow 0, le_max_right _ _⟩
        (fun η : E ↦ nonlinFlow A f s τ η) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun η₁ η₂ ↦ ?_
      have hbd := norm_nonlinFlow_sub_le hA hf_cont hNUBG hP1 hεθ hs.le hτ η₁ η₂
      calc dist (nonlinFlow A f s τ η₁) (nonlinFlow A f s τ η₂)
          ≤ C_flow * dist η₁ η₂ := by
            simpa only [dist_eq_norm, C_flow] using hbd.trans_eq (by ring)
        _ ≤ max C_flow 0 * dist η₁ η₂ :=
            mul_le_mul_of_nonneg_right (le_max_left C_flow 0) dist_nonneg
    have h_f_lip : LipschitzWith ⟨max (L_f * Real.exp (-θ * s)) 0, le_max_right _ _⟩
        (fun y : E ↦ f s y) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ ?_
      calc dist (f s y₁) (f s y₂)
          ≤ (L_f * Real.exp (-θ * s)) * dist y₁ y₂ := by
            simpa only [dist_eq_norm] using hP1.lip hs.le y₁ y₂
        _ ≤ max (L_f * Real.exp (-θ * s)) 0 * dist y₁ y₂ :=
            mul_le_mul_of_nonneg_right (le_max_left _ 0) dist_nonneg
    exact ((greenOp A P t s).continuous.comp (h_f_lip.continuous.comp h_flow_lip.continuous))
  have hint_cont : Continuous (fun η : E ↦ ∫ s in Ioi (0 : ℝ), F η s) :=
    continuous_of_dominated hF_meas h_bound h_bound_int h_cont
  simp_rw [conjW_def]
  exact hint_cont.neg

/-- Continuity of `η ↦ conjG A f P t η` for fixed `t ≥ 0`. -/
theorem continuous_conjG {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ K₀ a ε L_f θ M δ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hδμα : δ + μ < α) (hεθ : ε < θ) (ht : 0 ≤ t) :
    Continuous (fun η : E ↦ conjG A f P t η) := by
  simp_rw [conjG_def]
  exact continuous_id.add (continuous_conjW_state hA hf_cont hd hNUBG hP1 hP2 hδμα hεθ ht ht)

omit [CompleteSpace E] in
private lemma norm_greenOp_le_exp_mu {A P : ℝ → E →L[ℝ] E} {K α μ p s L : ℝ}
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hp : 0 ≤ p) (hs0 : 0 ≤ s) (hsL : s ≤ L) :
    ‖greenOp A P p s‖ ≤ K * Real.exp (μ * L) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  by_cases hsp : s ≤ p
  · refine (hd.norm_greenOp_le_of_le hs0 hsp).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK0
    nlinarith [hd.alpha_pos, hd.mu_nonneg]
  · refine (hd.norm_greenOp_le_of_gt hp (lt_of_not_ge hsp)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK0
    nlinarith [hd.alpha_pos, hd.mu_nonneg, lt_of_not_ge hsp]

private lemma gammaCurve_sub_norm_le_tail {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b τ P₀ L C_Φ p : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hp : 0 ≤ p) (hpP : p ≤ P₀)
    (hPL : P₀ ≤ L) (hL0 : 0 ≤ L) (hC_Φ : ∀ s ∈ Icc 0 L, ‖linEvol A s τ‖ ≤ C_Φ)
    (φ : ExpWeightedHalfLine b E) (ξ ξ' : E) :
    ‖gammaCurve A f P b τ ξ' φ p - gammaCurve A f P b τ ξ φ p‖ ≤
      (K * Real.exp (μ * L) * L_f * C_Φ * L) * ‖ξ' - ξ‖ +
        2 * (K * M / (α - (δ + μ))) * Real.exp (α * P₀) * Real.exp (-(α - (δ + μ)) * L) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have hM0 : 0 ≤ M := hP2.M_pos.le
  have hL_pos : 0 ≤ L_f := hP1.L_f_pos.le
  have hpL : p ≤ L := hpP.trans hPL
  let g' : ℝ → E := fun s ↦ greenOp A P p s (f s (linEvol A s τ ξ' + φ.eval s))
  let g : ℝ → E := fun s ↦ greenOp A P p s (f s (linEvol A s τ ξ + φ.eval s))
  have hi'_full := hd.greenOp_apply_integrableOn_of_norm_le hA
    (continuousOn_f_linEvol_add hA hf_cont τ ξ' φ) hδμα (fun _ hs ↦ hP2.bound hs _) hp
  have hi_full := hd.greenOp_apply_integrableOn_of_norm_le hA
    (continuousOn_f_linEvol_add hA hf_cont τ ξ φ) hδμα (fun _ hs ↦ hP2.bound hs _) hp
  have hsplit : ∀ h : ℝ → E, IntegrableOn h (Ioi 0) volume →
      ∫ s in Ioi (0 : ℝ), h s = (∫ s in Ioc 0 L, h s) + ∫ s in Ioi L, h s := fun h hi ↦ by
    rw [← Ioc_union_Ioi_eq_Ioi hL0, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hL0))]
  have htail_le : ∀ ξ₁ : E,
      ‖∫ s in Ioi L, greenOp A P p s (f s (linEvol A s τ ξ₁ + φ.eval s))‖ ≤
        (K * M / (α - (δ + μ))) * Real.exp (α * P₀) * Real.exp (-(α - (δ + μ)) * L) :=
    fun ξ₁ ↦ by
      have hbd := hd.norm_integral_Ioi_greenOp_le hA
        (continuousOn_f_linEvol_add hA hf_cont τ ξ₁ φ) hδμα (fun _ hs ↦ hP2.bound hs _) hp hpL
      have hexp_p : Real.exp (α * p - (α - (δ + μ)) * L) ≤
          Real.exp (α * P₀) * Real.exp (-(α - (δ + μ)) * L) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [hd.alpha_pos])
      have hcoeff_nn : 0 ≤ K * M / (α - (δ + μ)) :=
        div_nonneg (mul_nonneg hK0 hM0) (sub_pos.mpr hδμα).le
      exact hbd.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hexp_p hcoeff_nn)
  have hioc_bd : ∀ s ∈ Ioc 0 L, ‖g' s - g s‖ ≤ K * Real.exp (μ * L) * L_f * C_Φ * ‖ξ' - ξ‖ :=
    fun s ⟨hs0, hsL⟩ ↦ by
      have hG_bd := norm_greenOp_le_exp_mu hd hp hs0.le hsL
      have hlip := hP1.lip hs0.le (linEvol A s τ ξ' + φ.eval s) (linEvol A s τ ξ + φ.eval s)
      rw [add_sub_add_right_eq_sub, ← map_sub] at hlip
      have hexp_th : Real.exp (-θ * s) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP1.theta_nonneg) hs0.le)
      have hC_Φ_nn : 0 ≤ C_Φ := (norm_nonneg _).trans (hC_Φ 0 ⟨le_rfl, hL0⟩)
      have hlin_bd : ‖linEvol A s τ (ξ' - ξ)‖ ≤ C_Φ * ‖ξ' - ξ‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hC_Φ s ⟨hs0.le, hsL⟩) (norm_nonneg _))
      calc ‖g' s - g s‖
          = ‖greenOp A P p s (f s (linEvol A s τ ξ' + φ.eval s) -
                f s (linEvol A s τ ξ + φ.eval s))‖ := by simp only [g', g, map_sub]
        _ ≤ ‖greenOp A P p s‖ *
              ‖f s (linEvol A s τ ξ' + φ.eval s) - f s (linEvol A s τ ξ + φ.eval s)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (μ * L)) * (L_f * Real.exp (-θ * s) * (C_Φ * ‖ξ' - ξ‖)) :=
            mul_le_mul hG_bd (hlip.trans (mul_le_mul_of_nonneg_left hlin_bd
              (mul_nonneg hL_pos (Real.exp_nonneg _))))
              (norm_nonneg _) (mul_nonneg hK0 (Real.exp_nonneg _))
        _ ≤ (K * Real.exp (μ * L)) * (L_f * 1 * (C_Φ * ‖ξ' - ξ‖)) := by
            have : 0 ≤ C_Φ * ‖ξ' - ξ‖ := mul_nonneg hC_Φ_nn (norm_nonneg _)
            gcongr
        _ = K * Real.exp (μ * L) * L_f * C_Φ * ‖ξ' - ξ‖ := by ring
  have hioc_diff :
      ‖(∫ s in Ioc 0 L, g' s) - ∫ s in Ioc 0 L, g s‖ ≤
        (K * Real.exp (μ * L) * L_f * C_Φ * L) * ‖ξ' - ξ‖ := by
    rw [← integral_sub (hi'_full.mono_set Ioc_subset_Ioi_self)
      (hi_full.mono_set Ioc_subset_Ioi_self)]
    have hvol : volume.real (Ioc (0 : ℝ) L) = L := by simp [Real.volume_real_Ioc_of_le hL0]
    calc ‖∫ s in Ioc 0 L, (g' s - g s)‖
        ≤ (K * Real.exp (μ * L) * L_f * C_Φ * ‖ξ' - ξ‖) * volume.real (Ioc (0 : ℝ) L) :=
          norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hioc_bd
      _ = (K * Real.exp (μ * L) * L_f * C_Φ * L) * ‖ξ' - ξ‖ := by rw [hvol]; ring
  calc ‖gammaCurve A f P b τ ξ' φ p - gammaCurve A f P b τ ξ φ p‖
      = ‖((∫ s in Ioc 0 L, g' s) - ∫ s in Ioc 0 L, g s) +
          ((∫ s in Ioi L, g' s) - ∫ s in Ioi L, g s)‖ := by
        simp only [gammaCurve_def]
        rw [hsplit g' hi'_full, hsplit g hi_full]
        congr 1; abel
    _ ≤ ‖(∫ s in Ioc 0 L, g' s) - ∫ s in Ioc 0 L, g s‖ +
          (‖∫ s in Ioi L, g' s‖ + ‖∫ s in Ioi L, g s‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ (K * Real.exp (μ * L) * L_f * C_Φ * L) * ‖ξ' - ξ‖ +
          2 * (K * M / (α - (δ + μ))) * Real.exp (α * P₀) * Real.exp (-(α - (δ + μ)) * L) := by
        gcongr
        calc ‖∫ s in Ioi L, g' s‖ + ‖∫ s in Ioi L, g s‖
            ≤ _ := add_le_add (htail_le ξ') (htail_le ξ)
          _ = _ := by ring

private lemma continuous_gammaMap_state {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hb0 : 0 < b) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ < b)
    (τ : ℝ) (φ : ExpWeightedHalfLine b E) :
    Continuous (fun ξ : E ↦ gammaMap A f P b τ ξ φ) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have hM0 : 0 ≤ M := hP2.M_pos.le
  have hL0 : 0 ≤ L_f := hP1.L_f_pos.le
  rw [Metric.continuous_iff]
  intro ξ ρ hρ
  let C_KM : ℝ := K * M / (α + δ + μ) + K * M / (α - (δ + μ))
  have hP₀_lim : Tendsto (fun p : ℝ ↦ 2 * C_KM * Real.exp ((δ + μ - b) * p)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hδμb)
        tendsto_id)).const_mul (2 * C_KM)
  obtain ⟨P₀, hP₀_lt, _⟩ :=
    (((tendsto_order.1 hP₀_lim).2 (ρ / 4) (by positivity)).and (eventually_ge_atTop 0)).exists
  let C_tail : ℝ := 2 * (K * M / (α - (δ + μ))) * Real.exp (α * P₀)
  have hL_lim : Tendsto (fun L : ℝ ↦ C_tail * Real.exp (-(α - (δ + μ)) * L)) atTop (𝓝 0) := by
    have hneg : -(α - (δ + μ)) < 0 := neg_lt_zero.mpr (sub_pos.mpr hδμα)
    simpa only [mul_zero, Function.comp_def, id_eq] using
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)).const_mul
        C_tail
  obtain ⟨L, hL_lt, hL_ge⟩ :=
    (((tendsto_order.1 hL_lim).2 (ρ / 4) (by positivity)).and
      (eventually_ge_atTop (max P₀ 1))).exists
  have hPL : P₀ ≤ L := (le_max_left P₀ 1).trans hL_ge
  have hL0' : 0 ≤ L := zero_le_one.trans ((le_max_right P₀ 1).trans hL_ge)
  obtain ⟨C_Φ, hC_Φ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_linEvol hA).comp (continuous_id.prodMk continuous_const) |>.continuousOn :
      ContinuousOn (fun s : ℝ ↦ linEvol A s τ) (Icc 0 L))
  have hC_Φ_nn : 0 ≤ C_Φ := (norm_nonneg _).trans (hC_Φ 0 ⟨le_rfl, hL0'⟩)
  let M_lip : ℝ := K * Real.exp (μ * L) * L_f * C_Φ * L
  have hM_lip_nn : 0 ≤ M_lip := by positivity
  let δ₀ : ℝ := (ρ / 4) / (M_lip + 1)
  refine ⟨δ₀, by positivity, fun ξ' hξ' ↦ ?_⟩
  have hdist_le : dist (gammaMap A f P b τ ξ' φ) (gammaMap A f P b τ ξ φ) ≤ ρ / 2 := by
    rw [ExpWeightedHalfLine.dist_le]
    intro p hp
    rw [eval_gammaMap hA hf_cont hd hP2 hδμα hδμb.le hp τ ξ' φ,
      eval_gammaMap hA hf_cont hd hP2 hδμα hδμb.le hp τ ξ φ, dist_eq_norm]
    by_cases hpP : P₀ ≤ p
    · have hexp_mono : Real.exp ((δ + μ - b) * p) ≤ Real.exp ((δ + μ - b) * P₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpP (by linarith))
      have h_single : ∀ ξ₁ : E,
          Real.exp (-b * p) * ‖gammaCurve A f P b τ ξ₁ φ p‖ ≤
            C_KM * Real.exp ((δ + μ - b) * P₀) := fun ξ₁ ↦ by
        have hC_KM_nn : 0 ≤ C_KM := by
          have h1 : 0 < α + δ + μ := by linarith [hd.alpha_pos, hd.mu_nonneg, hP2.delta_nonneg]
          have h2 : 0 < α - (δ + μ) := sub_pos.mpr hδμα
          positivity
        calc Real.exp (-b * p) * ‖gammaCurve A f P b τ ξ₁ φ p‖
            ≤ Real.exp (-b * p) * (C_KM * Real.exp ((μ + δ) * p)) :=
              mul_le_mul_of_nonneg_left
                (norm_gammaCurve_le hA hf_cont hd hP2 hδμα hp τ ξ₁ φ) (Real.exp_nonneg _)
          _ = C_KM * Real.exp ((δ + μ - b) * p) := by
              rw [mul_left_comm, ← Real.exp_add,
                show -b * p + (μ + δ) * p = (δ + μ - b) * p by ring]
          _ ≤ C_KM * Real.exp ((δ + μ - b) * P₀) := mul_le_mul_of_nonneg_left hexp_mono hC_KM_nn
      calc Real.exp (-b * p) * ‖gammaCurve A f P b τ ξ' φ p - gammaCurve A f P b τ ξ φ p‖
          ≤ Real.exp (-b * p) * ‖gammaCurve A f P b τ ξ' φ p‖ +
              Real.exp (-b * p) * ‖gammaCurve A f P b τ ξ φ p‖ := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_nonneg _)
        _ ≤ 2 * C_KM * Real.exp ((δ + μ - b) * P₀) := by linarith [h_single ξ', h_single ξ]
        _ ≤ ρ / 2 := by linarith
    · have htail := gammaCurve_sub_norm_le_tail hA hf_cont hd hP1 hP2 hδμα hp
        (lt_of_not_ge hpP).le hPL hL0' hC_Φ φ ξ ξ'
      have hM_lt : M_lip * ‖ξ' - ξ‖ < ρ / 4 := by
        rw [dist_eq_norm] at hξ'
        have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
        have h1 : M_lip * ‖ξ' - ξ‖ ≤ M_lip * δ₀ := mul_le_mul_of_nonneg_left hξ'.le hM_lip_nn
        have h2 : M_lip * δ₀ < (M_lip + 1) * δ₀ := by nlinarith
        have h3 : (M_lip + 1) * δ₀ = ρ / 4 := by dsimp only [δ₀]; field_simp
        linarith
      have hexp_bp : Real.exp (-b * p) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb0.le) hp)
      have hdiff_curve : ‖gammaCurve A f P b τ ξ' φ p - gammaCurve A f P b τ ξ φ p‖ ≤ ρ / 2 :=
        htail.trans (by dsimp only [M_lip, C_tail] at hM_lt hL_lt ⊢; linarith)
      calc Real.exp (-b * p) * ‖gammaCurve A f P b τ ξ' φ p - gammaCurve A f P b τ ξ φ p‖
          ≤ 1 * (ρ / 2) := mul_le_mul hexp_bp hdiff_curve (norm_nonneg _) zero_le_one
        _ = ρ / 2 := one_mul _
  exact hdist_le.trans_lt (half_lt_self hρ)

private lemma continuous_conjZElem_aux {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hb : 0 < b) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ < b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1) (τ : ℝ) :
    Continuous (fun ξ : E ↦ conjZElem A f P b τ ξ) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  let z := conjZElem A f P b τ ξ
  have hfix : ∀ ξ', Function.IsFixedPt (gammaMap A f P b τ ξ') (conjZElem A f P b τ ξ') :=
    fun ξ' ↦ gammaMap_conjZElem hA hf_cont hd hP1 hP2 hδμα hδμb.le hμθ hpos_add hpos_sub hq τ ξ'
  have hc0 := contractingWith_gammaMap hA hf_cont hd hP1 hP2 hδμα hδμb.le hμθ hpos_add hpos_sub hq
  let q_val : ℝ := K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)
  have h1q : 0 < 1 - q_val := sub_pos.mpr hq
  have hcont_at : ContinuousAt (fun ξ' ↦ gammaMap A f P b τ ξ' z) ξ :=
    (continuous_gammaMap_state hb hA hf_cont hd hP1 hP2 hδμα hδμb τ z).continuousAt
  have h_le : ∀ ξ' : E, dist (conjZElem A f P b τ ξ') z ≤
      dist (gammaMap A f P b τ ξ' z) (gammaMap A f P b τ ξ z) / (1 - q_val) := fun ξ' ↦ by
    have hbd := (hc0 τ ξ').dist_le_of_fixedPoint z (hfix ξ')
    rw [dist_comm, dist_comm z] at hbd
    rw [(hfix ξ).eq]
    exact hbd
  rw [Metric.continuousAt_iff]
  intro ρ hρ
  obtain ⟨δ₀, hδ₀, hcont_δ⟩ :=
    Metric.continuousAt_iff.mp hcont_at (ρ * (1 - q_val)) (mul_pos hρ h1q)
  refine ⟨δ₀, hδ₀, fun {ξ'} hξ' ↦ ?_⟩
  calc dist (conjZElem A f P b τ ξ') z
      ≤ dist (gammaMap A f P b τ ξ' z) (gammaMap A f P b τ ξ z) / (1 - q_val) := h_le ξ'
    _ < (ρ * (1 - q_val)) / (1 - q_val) := div_lt_div_of_pos_right (hcont_δ hξ') h1q
    _ = ρ := mul_div_cancel_right₀ ρ h1q.ne'

/-- Continuity of `ξ ↦ conjZElem A f P b τ ξ` in `ExpWeightedHalfLine b E`. -/
theorem continuous_conjZElem {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ < b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1) (τ : ℝ) :
    Continuous (fun ξ : E ↦ conjZElem A f P b τ ξ) :=
  continuous_conjZElem_aux (by linarith [hd.mu_nonneg, hP2.delta_nonneg])
    hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq τ

omit [CompleteSpace E] in
private lemma continuous_eval_at (b t : ℝ) :
    Continuous (fun φ : ExpWeightedHalfLine b E ↦ φ.eval t) := by
  have heval_lip : LipschitzWith ⟨Real.exp (b * max t 0), (Real.exp_pos _).le⟩
      (fun φ : ExpWeightedHalfLine b E ↦ φ.eval t) :=
    lipschitzWith_iff_dist_le_mul.mpr fun φ₁ φ₂ ↦ by
      rw [show φ₁.eval t = φ₁.eval (max t 0) by simp [ExpWeightedHalfLine.eval_def],
        show φ₂.eval t = φ₂.eval (max t 0) by simp [ExpWeightedHalfLine.eval_def]]
      exact ExpWeightedHalfLine.dist_eval_le_exp_mul_dist φ₁ φ₂ (le_max_right t 0)
  exact heval_lip.continuous

/-- Continuity of `ξ ↦ conjZ A f P b t τ ξ` for fixed `t, τ : ℝ`. -/
theorem continuous_conjZ_state {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ < b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1) (t τ : ℝ) :
    Continuous (fun ξ : E ↦ conjZ A f P b t τ ξ) := by
  simp_rw [conjZ_def]
  exact (continuous_eval_at b t).comp
    (continuous_conjZElem hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq τ)

/-- Continuity of `ξ ↦ conjH A f P b t ξ` for fixed `t : ℝ`. -/
theorem continuous_conjH {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ < b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1) (t : ℝ) :
    Continuous (fun ξ : E ↦ conjH A f P b t ξ) := by
  simp_rw [conjH_def]
  exact continuous_id.add (continuous_conjZ_state hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add
    hpos_sub hq t t)

end Continuity

/-! ### 3.7 Alternative Characterizations and Main Conjugacy Theorem -/

section AlternativeAndTheorem1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Complementary perturbation identity `w*(τ; (τ, η)) + z*(τ; (τ, G(τ, η))) = 0` for `0 ≤ τ`. -/
theorem conjW_add_conjZ_conjG {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b τ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (hτ : 0 ≤ τ) (η : E) :
    conjW A f P τ τ η + conjZ A f P b τ τ (conjG A f P τ η) = 0 := by
  have h := conjH_conjG hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq hτ η
  rw [conjH_def] at h
  nth_rw 1 [conjG_def] at h
  rw [add_assoc] at h
  exact add_left_cancel (a := η) (by simpa only [add_zero] using h)

/-- Complementary perturbation identity `w*(τ; (τ, H(τ, ξ))) + z*(τ; (τ, ξ)) = 0` for `0 ≤ τ`. -/
theorem conjW_conjH_add_conjZ {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b τ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (hτ : 0 ≤ τ) (ξ : E) :
    conjW A f P τ τ (conjH A f P b τ ξ) + conjZ A f P b τ τ ξ = 0 := by
  have h := conjG_conjH hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq hτ ξ
  rw [conjG_def] at h
  nth_rw 1 [conjH_def] at h
  rw [add_assoc, add_comm (conjZ A f P b τ τ ξ)] at h
  exact add_left_cancel (a := ξ) (by simpa only [add_zero] using h)

/-- Fixed-point characterization `G(τ, η) = η - z*(τ; (τ, G(τ, η)))` for `0 ≤ τ`. -/
theorem conjG_eq_sub_conjZ {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b τ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (hτ : 0 ≤ τ) (η : E) :
    conjG A f P τ η = η - conjZ A f P b τ τ (conjG A f P τ η) := by
  have h := conjH_conjG hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq hτ η
  rw [conjH_def] at h
  exact eq_sub_of_add_eq h

/-- Fixed-point characterization `H(τ, ξ) = ξ - w*(τ; (τ, H(τ, ξ)))` for `0 ≤ τ`. -/
theorem conjH_eq_sub_conjW {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b τ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (hτ : 0 ≤ τ) (ξ : E) :
    conjH A f P b τ ξ = ξ - conjW A f P τ τ (conjH A f P b τ ξ) := by
  have h := conjG_conjH hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq hτ ξ
  rw [conjG_def] at h
  exact eq_sub_of_add_eq h

/-- Propagated zero-time representation
`G(s, η) = Φ(s, 0) (y(0, s, η) + w*(0; (s, η)))` for `0 ≤ s`. -/
theorem conjG_eq_linEvol_zero {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ s : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hs : 0 ≤ s) (η : E) :
    conjG A f P s η = linEvol A s 0 (nonlinFlow A f 0 s η + conjW A f P 0 s η) := by
  have h := conjG_nonlinFlow hA hf_cont hd hP1 hP2 hδμα le_rfl hs η
  rw [conjG_def, conjW_cocycle hA hf_cont hP1 0 0 s η] at h
  have hlin := congrArg (linEvol A s 0) h
  simpa only [linEvol_comp_symm_apply hA s 0] using hlin.symm

private lemma isTopConjHalfLine_conjH_conjG_aux {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {b K α μ K₀ a ε L_f θ M δ : ℝ} (hb : 0 < b) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hcond1 : δ + μ < min b α)
    (hcond2 : μ ≤ θ ∧ ε < θ ∧ 0 < α + μ - θ + b ∧ 0 < α - μ + θ - b)
    (hcond3 : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1) :
    IsTopConjHalfLine A f (conjH A f P b) (conjG A f P) := by
  have hδμb : δ + μ < b := (lt_min_iff.mp hcond1).1
  have hδμα : δ + μ < α := (lt_min_iff.mp hcond1).2
  rcases hcond2 with ⟨hμθ, hεθ, hpos_add, hpos_sub⟩
  rw [isTopConjHalfLine_iff]
  refine ⟨fun t ht ↦ ⟨?_, ?_, ?_, ?_⟩, fun t ht τ hτ ξ ↦ ?_, fun t ht τ hτ η ↦ ?_,
    fun t ht ↦ ?_⟩
  · exact conjG_conjH hA hf_cont hd hP1 hP2 hδμα hδμb.le hμθ hpos_add hpos_sub hcond3 ht
  · exact conjH_conjG hA hf_cont hd hP1 hP2 hδμα hδμb.le hμθ hpos_add hpos_sub hcond3 ht
  · change Continuous (fun ξ ↦ conjH A f P b t ξ)
    simp_rw [conjH_def, conjZ_def]
    exact continuous_id.add ((continuous_eval_at b t).comp (continuous_conjZElem_aux hb hA hf_cont
      hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hcond3 t))
  · exact continuous_conjG hA hf_cont hd hNUBG hP1 hP2 hδμα hεθ ht
  · exact conjH_linEvol hA hf_cont hd hP1 hP2 hδμα hδμb.le hμθ hpos_add hpos_sub hcond3 ht hτ ξ
  · exact conjG_nonlinFlow hA hf_cont hd hP1 hP2 hδμα ht hτ η
  · exact tendsto_norm_conjH_atTop hA hf_cont hd hP1 hP2 hδμα hδμb.le hμθ hpos_add hpos_sub
      hcond3 ht

/-- Explicit-projector half-line topological conjugacy theorem: under nonuniform exponential
dichotomy with projector `P`, nonuniform bounded growth, `HasExpDecayLipOn`, `HasExpGrowthBoundOn`,
and the three rate/contraction inequalities, `(conjH A f P b, conjG A f P)` is a topological
conjugacy between `x' = A(t) x` and `y' = A(t) y + f(t, y)` on `[0, ∞)`. -/
theorem isTopConjHalfLine_conjH_conjG {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {b K α μ K₀ a ε L_f θ M δ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hcond1 : δ + μ < min b α)
    (hcond2 : μ ≤ θ ∧ ε < θ ∧ 0 < α + μ - θ + b ∧ 0 < α - μ + θ - b)
    (hcond3 : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1) :
    IsTopConjHalfLine A f (conjH A f P b) (conjG A f P) :=
  isTopConjHalfLine_conjH_conjG_aux (b_pos_of_cond1 hd.mu_nonneg hP2.delta_nonneg hcond1)
    hA hf_cont hd hNUBG hP1 hP2 hcond1 hcond2 hcond3

/-- Main topological conjugacy theorem: for `b > 0`, if `x' = A(t) x` has a nonuniform
exponential dichotomy and nonuniform bounded growth on `[0, ∞)` and `f` satisfies
`HasExpDecayLipOn` and `HasExpGrowthBoundOn` with exponents satisfying the rate and contraction
inequalities, then there exists an invariant dichotomy projector `P` such that
`(conjH A f P b, conjG A f P)` is a topological conjugacy on `[0, ∞)`. -/
theorem exists_isTopConjHalfLine_of_dichotomy_boundedGrowth {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {b K α μ K₀ a ε L_f θ M δ : ℝ} (hb : 0 < b) (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hNUED : HasNonuniformExpDichotomyHalfLine A K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hcond1 : δ + μ < min b α)
    (hcond2 : μ ≤ θ ∧ ε < θ ∧ 0 < α + μ - θ + b ∧ 0 < α - μ + θ - b)
    (hcond3 : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1) :
    ∃ P : ℝ → E →L[ℝ] E,
      HasNonuniformExpDichotomyWith A P K α μ ∧
        IsTopConjHalfLine A f (conjH A f P b) (conjG A f P) := by
  obtain ⟨P, hd⟩ := hasNonuniformExpDichotomyHalfLine_iff.mp hNUED
  exact ⟨P, hd, isTopConjHalfLine_conjH_conjG_aux hb hA hf_cont hd hNUBG hP1 hP2 hcond1 hcond2
    hcond3⟩

end AlternativeAndTheorem1

end Papers.arxiv_2409_19197
