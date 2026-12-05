module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v1,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12343.GreenLeibnizOne

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Second-Order Leibniz $C^2$ Regularity for Green's Function Integral Operators

This module establishes the second-order Leibniz differentiation rule and $C^2$ norm estimates
(`Eq: 3`) for the Fredholm integral operator `Papers.arxiv_2406_12343.greenFredholmCLM` on
$C([0, 1], \mathbb{R})$:

1. **Second-order differentiability (`2 ≤ α`)**:
   `Papers.arxiv_2406_12343.hasDerivWithinAt_derivWithin_greenFredholmCLM`,
   `Papers.arxiv_2406_12343.contDiffOn_two_greenFredholmCLM`, and
   `Papers.arxiv_2406_12343.iteratedDerivWithin_two_greenFredholmCLM`, showing that for a
   $C^\alpha$
   Green kernel (`2 ≤ α`) and $x \in C([0, 1], \mathbb{R})$, the image $K x$ belongs to
   $C^2([0, 1])$ with jump term $(\partial_1 \kappa_1(s, s) - \partial_1 \kappa_2(s, s)) x(s)$.
2. **$C^2$ norm estimates (`Eq: 3`)**:
   `Papers.arxiv_2406_12343.derivSupNormIcc_two_greenFredholmCLM_le`
   ($\lVert (K x)'' \rVert_\infty \le 3 C_1 \lVert x \rVert_\infty$) and
   `Papers.arxiv_2406_12343.cNormIcc_two_greenFredholmCLM_le`
   ($\lVert K x \rVert_{2, \infty} \le \max(1, 3 C_1) \lVert x \rVert_\infty$).

## Main declarations

* `Papers.arxiv_2406_12343.hasDerivWithinAt_derivWithin_greenFredholmCLM`,
  `Papers.arxiv_2406_12343.contDiffOn_two_greenFredholmCLM`,
  `Papers.arxiv_2406_12343.iteratedDerivWithin_two_greenFredholmCLM`.
* `Papers.arxiv_2406_12343.derivSupNormIcc_two_greenFredholmCLM_le`,
  `Papers.arxiv_2406_12343.cNormIcc_two_greenFredholmCLM_le`.

## Source correspondence

* Section 2: $C^2([0, 1])$ Leibniz differentiation of $K x$ for Green's function
  type kernels and second-order supremum norm bounds in terms of $C_1$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2406_12343


/-! ### 1. Second-order MVT and continuity helpers -/

private lemma mvt_lowerTriangle_d10_fst {α : ℕ} {κ₁ : ℝ × ℝ → ℝ}
    (hκ₁ : ContDiffOn ℝ α κ₁ lowerTriangle) (hα : 2 ≤ α) {t s₁ s₂ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Set.Icc t 1) (hs₂ : s₂ ∈ Set.Icc t 1)
    (hlt : s₁ < s₂) :
    ∃ ξ ∈ Set.Ioo s₁ s₂,
      partialDeriv2D 1 0 κ₁ lowerTriangle (s₂, t) -
          partialDeriv2D 1 0 κ₁ lowerTriangle (s₁, t) =
        partialDeriv2D 2 0 κ₁ lowerTriangle (ξ, t) * (s₂ - s₁) := by
  let φ : ℝ → ℝ := fun u ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (u, t)
  have hcont : ContinuousOn φ (Set.Icc s₁ s₂) :=
    (continuousOn_partialDeriv2D hκ₁ uniqueDiffOn_lowerTriangle (by omega : 1 + 0 ≤ α)).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun u hu ↦ ⟨ht.1, hs₁.1.trans hu.1, hu.2.trans hs₂.2⟩
  have hderiv : ∀ u ∈ Set.Ioo s₁ s₂,
      HasDerivAt φ (partialDeriv2D 2 0 κ₁ lowerTriangle (u, t)) u := fun u hu ↦ by
    have hdw := hasDerivWithinAt_partialDeriv2D_lowerTriangle_fst hκ₁ (j := 1) (k := 0) hα ht
      ⟨hs₁.1.trans hu.1.le, hu.2.le.trans hs₂.2⟩
    have hnhds : Set.Icc t 1 ∈ 𝓝 u :=
      Icc_mem_nhds (hs₁.1.trans_lt hu.1) (hu.2.trans_le hs₂.2)
    simpa [φ] using hdw.hasDerivAt hnhds
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun u ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (u, t)) hlt hcont hderiv
  exact ⟨ξ, hξ, by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩

private lemma mvt_upperTriangle_d10_fst {α : ℕ} {κ₂ : ℝ × ℝ → ℝ}
    (hκ₂ : ContDiffOn ℝ α κ₂ upperTriangle) (hα : 2 ≤ α) {t s₁ s₂ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) t) (hs₂ : s₂ ∈ Set.Icc (0 : ℝ) t)
    (hlt : s₁ < s₂) :
    ∃ ξ ∈ Set.Ioo s₁ s₂,
      partialDeriv2D 1 0 κ₂ upperTriangle (s₂, t) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s₁, t) =
        partialDeriv2D 2 0 κ₂ upperTriangle (ξ, t) * (s₂ - s₁) := by
  let φ : ℝ → ℝ := fun u ↦ partialDeriv2D 1 0 κ₂ upperTriangle (u, t)
  have hcont : ContinuousOn φ (Set.Icc s₁ s₂) :=
    (continuousOn_partialDeriv2D hκ₂ uniqueDiffOn_upperTriangle (by omega : 1 + 0 ≤ α)).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun u hu ↦ ⟨hs₁.1.trans hu.1, hu.2.trans hs₂.2, ht.2⟩
  have hderiv : ∀ u ∈ Set.Ioo s₁ s₂,
      HasDerivAt φ (partialDeriv2D 2 0 κ₂ upperTriangle (u, t)) u := fun u hu ↦ by
    have hdw := hasDerivWithinAt_partialDeriv2D_upperTriangle_fst hκ₂ (j := 1) (k := 0) hα ht
      ⟨hs₁.1.trans hu.1.le, hu.2.le.trans hs₂.2⟩
    have hnhds : Set.Icc (0 : ℝ) t ∈ 𝓝 u :=
      Icc_mem_nhds (hs₁.1.trans_lt hu.1) (hu.2.trans_le hs₂.2)
    simpa [φ] using hdw.hasDerivAt hnhds
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun u ↦ partialDeriv2D 2 0 κ₂ upperTriangle (u, t)) hlt hcont hderiv
  exact ⟨ξ, hξ, by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩

private lemma continuousOn_greenSecondDeriv {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ContinuousOn
      (fun s : ℝ ↦
        (partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * Set.IccExtend zero_le_one x s +
        (∫ t in (0 : ℝ)..s,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t) +
        ∫ t in s..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t)
      (Set.Icc (0 : ℝ) 1) := by
  have hdiag1 : ContinuousOn (fun s ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s, s))
      (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle (by omega : 1 + 0 ≤ α)).comp
      (continuous_id.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hs.1, le_rfl, hs.2⟩
  have hdiag2 : ContinuousOn (fun s ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s, s))
      (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle (by omega : 1 + 0 ≤ α)).comp
      (continuous_id.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hs.1, le_rfl, hs.2⟩
  have hjump : ContinuousOn
      (fun s ↦ (partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * Set.IccExtend zero_le_one x s)
      (Set.Icc (0 : ℝ) 1) :=
    (hdiag1.sub hdiag2).mul x.continuous.Icc_extend'.continuousOn
  have hcont21 : ContinuousOn (partialDeriv2D 2 0 κ₁ lowerTriangle) lowerTriangle :=
    continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle (by omega : 2 + 0 ≤ α)
  have hcont22 : ContinuousOn (partialDeriv2D 2 0 κ₂ upperTriangle) upperTriangle :=
    continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle (by omega : 2 + 0 ≤ α)
  have hunif1 :
      UniformContinuous (fun p : lowerTriangle ↦ partialDeriv2D 2 0 κ₁ lowerTriangle p.1) :=
    have : CompactSpace lowerTriangle := isCompact_iff_compactSpace.mp isCompact_lowerTriangle
    CompactSpace.uniformContinuous_of_continuous hcont21.domRestrict
  have hunif2 :
      UniformContinuous (fun p : upperTriangle ↦ partialDeriv2D 2 0 κ₂ upperTriangle p.1) :=
    have : CompactSpace upperTriangle := isCompact_iff_compactSpace.mp isCompact_upperTriangle
    CompactSpace.uniformContinuous_of_continuous hcont22.domRestrict
  obtain ⟨B1, hB1_nn, hB1⟩ :=
    continuousOn_partialDeriv_bounds isCompact_lowerTriangle lowerTriangle_nonempty hcont21
  obtain ⟨B2, hB2_nn, hB2⟩ :=
    continuousOn_partialDeriv_bounds isCompact_upperTriangle upperTriangle_nonempty hcont22
  have hint_cont1 : ContinuousOn
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s,
        partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t)
      (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    obtain ⟨δ1, hδ1, hb1⟩ :=
      Metric.uniformContinuous_iff.mp hunif1 (ε / (2 * (‖x‖ + 1))) (by positivity)
    let δ := min δ1 (ε / (2 * ((B1 + 1) * (‖x‖ + 1))))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    wlog hle : s₀ ≤ s generalizing s₀ s
    · rw [abs_sub_comm]; exact this s hs s₀ hs₀ (by rwa [abs_sub_comm]) (le_of_not_ge hle)
    have hicc_s : ContinuousOn
        (fun t ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t)
        (Set.Icc 0 s) :=
      (hcont21.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s) ↦ ⟨ht.1, ht.2, hs.2⟩).mul
        x.continuous.Icc_extend'.continuousOn
    have hicc_s₀ : ContinuousOn
        (fun t ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (s₀, t) * Set.IccExtend zero_le_one x t)
        (Set.Icc 0 s₀) :=
      (hcont21.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s₀) ↦ ⟨ht.1, ht.2, hs₀.2⟩).mul
        x.continuous.Icc_extend'.continuousOn
    have hint_s₀ := hicc_s₀.intervalIntegrable_of_Icc hs₀.1 (μ := volume)
    have hsplit : (∫ t in (0 : ℝ)..s,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t) =
        (∫ t in (0 : ℝ)..s₀,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t) +
        ∫ t in s₀..s,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hicc_s.mono (Set.Icc_subset_Icc_right hle)).intervalIntegrable_of_Icc hs₀.1)
        ((hicc_s.mono (Set.Icc_subset_Icc_left hs₀.1)).intervalIntegrable_of_Icc hle)).symm
    have hsub_int : (∫ t in (0 : ℝ)..s₀,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t) -
        ∫ t in (0 : ℝ)..s₀,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s₀, t) * Set.IccExtend zero_le_one x t =
        ∫ t in (0 : ℝ)..s₀,
          (partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) -
            partialDeriv2D 2 0 κ₁ lowerTriangle (s₀, t)) * Set.IccExtend zero_le_one x t := by
      rw [← intervalIntegral.integral_sub
        ((hicc_s.mono (Set.Icc_subset_Icc_right hle)).intervalIntegrable_of_Icc hs₀.1) hint_s₀]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsplit, add_sub_right_comm, hsub_int]
    have ht1 : ‖∫ t in (0 : ℝ)..s₀,
        (partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) -
          partialDeriv2D 2 0 κ₁ lowerTriangle (s₀, t)) *
          Set.IccExtend zero_le_one x t‖ < ε / 2 := by
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s₀)
        (f := fun t ↦ (partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) -
          partialDeriv2D 2 0 κ₁ lowerTriangle (s₀, t)) * Set.IccExtend zero_le_one x t)
        (C := (ε / (2 * (‖x‖ + 1))) * ‖x‖) fun t ht ↦ by
        rw [Set.uIoc_of_le hs₀.1] at ht
        have ht0 : t ∈ Set.Icc (0 : ℝ) s₀ := ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        have hd : dist (⟨(s, t), ⟨ht0.1, ht0.2.trans hle, hs.2⟩⟩ : lowerTriangle)
            ⟨(s₀, t), ⟨ht0.1, ht0.2, hs₀.2⟩⟩ < δ1 := by
          have h1 : dist (s, t) (s₀, t) < δ1 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            exact hdist.trans_le (min_le_left _ _)
          exact h1
        have hsub : |partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) -
            partialDeriv2D 2 0 κ₁ lowerTriangle (s₀, t)| ≤ ε / (2 * (‖x‖ + 1)) := by
          simpa [Real.dist_eq] using (hb1 hd).le
        have hx : |Set.IccExtend zero_le_one x t| ≤ ‖x‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
        exact mul_le_mul hsub hx (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg (sub_nonneg.mpr hs₀.1), sub_zero] at hle_int
      calc ‖_‖ ≤ (ε / (2 * (‖x‖ + 1)) * ‖x‖) * s₀ := hle_int
        _ ≤ (ε / (2 * (‖x‖ + 1)) * ‖x‖) * 1 := mul_le_mul_of_nonneg_left hs₀.2 (by positivity)
        _ = (ε / 2) * (‖x‖ / (‖x‖ + 1)) := by field_simp
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
            (by positivity)
        _ = ε / 2 := mul_one _
    have ht2 : ‖∫ t in s₀..s,
        partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t‖ < ε / 2 := by
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀) (b := s)
        (C := B1 * ‖x‖) fun t ht ↦ by
        rw [Set.uIoc_of_le hle] at ht
        rw [Real.norm_eq_abs, abs_mul]
        have hx := ContinuousMap.norm_coe_le_norm x (Set.projIcc 0 1 zero_le_one t)
        rw [Real.norm_eq_abs] at hx
        exact mul_le_mul (hB1 (s, t) ⟨hs₀.1.trans ht.1.le, ht.2, hs.2⟩) hx (abs_nonneg _) hB1_nn
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hle_int
      have hss₀ : s - s₀ < ε / (2 * ((B1 + 1) * (‖x‖ + 1))) := by
        have ha : |s - s₀| = s - s₀ := abs_of_nonneg (sub_nonneg.mpr hle)
        rw [← ha]; exact hdist.trans_le (min_le_right _ _)
      calc ‖_‖ ≤ (B1 * ‖x‖) * (s - s₀) := hle_int
        _ ≤ ((B1 + 1) * (‖x‖ + 1)) * (s - s₀) := by
            refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hle)
            nlinarith [norm_nonneg x, hB1_nn]
        _ < ((B1 + 1) * (‖x‖ + 1)) * (ε / (2 * ((B1 + 1) * (‖x‖ + 1)))) :=
            mul_lt_mul_of_pos_left hss₀ (by positivity)
        _ = ε / 2 := by field_simp
    rw [← Real.norm_eq_abs]
    calc ‖_‖ ≤ _ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
      _ = ε := add_halves ε
  have hint_cont2 : ContinuousOn
      (fun s : ℝ ↦ ∫ t in s..1,
        partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t)
      (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    obtain ⟨δ2, hδ2, hb2⟩ :=
      Metric.uniformContinuous_iff.mp hunif2 (ε / (2 * (‖x‖ + 1))) (by positivity)
    let δ := min δ2 (ε / (2 * ((B2 + 1) * (‖x‖ + 1))))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    wlog hle : s₀ ≤ s generalizing s₀ s
    · rw [abs_sub_comm]; exact this s hs s₀ hs₀ (by rwa [abs_sub_comm]) (le_of_not_ge hle)
    have hicc_s : ContinuousOn
        (fun t ↦ partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t)
        (Set.Icc s 1) :=
      (hcont22.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc s 1) ↦ ⟨hs.1, ht.1, ht.2⟩).mul
        x.continuous.Icc_extend'.continuousOn
    have hicc_s₀ : ContinuousOn
        (fun t ↦ partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t) * Set.IccExtend zero_le_one x t)
        (Set.Icc s₀ 1) :=
      (hcont22.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc s₀ 1) ↦ ⟨hs₀.1, ht.1, ht.2⟩).mul
        x.continuous.Icc_extend'.continuousOn
    have hint_s := hicc_s.intervalIntegrable_of_Icc hs.2 (μ := volume)
    have hsplit : (∫ t in s₀..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t) * Set.IccExtend zero_le_one x t) =
        (∫ t in s₀..s,
          partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t) * Set.IccExtend zero_le_one x t) +
        ∫ t in s..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t) * Set.IccExtend zero_le_one x t :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hicc_s₀.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hle)
        ((hicc_s₀.mono (Set.Icc_subset_Icc_left hle)).intervalIntegrable_of_Icc hs.2)).symm
    have hsub_int : (∫ t in s..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t) -
        ∫ t in s..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t) * Set.IccExtend zero_le_one x t =
        ∫ t in s..1,
          (partialDeriv2D 2 0 κ₂ upperTriangle (s, t) -
            partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t)) * Set.IccExtend zero_le_one x t := by
      rw [← intervalIntegral.integral_sub hint_s
        ((hicc_s₀.mono (Set.Icc_subset_Icc_left hle)).intervalIntegrable_of_Icc hs.2)]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hsplit_sub : (∫ t in s..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t) -
        ∫ t in s₀..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t) * Set.IccExtend zero_le_one x t =
        (∫ t in s..1,
          (partialDeriv2D 2 0 κ₂ upperTriangle (s, t) -
            partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t)) * Set.IccExtend zero_le_one x t) +
        -(∫ t in s₀..s,
          partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t) * Set.IccExtend zero_le_one x t) := by
      rw [hsplit, ← hsub_int]; ring
    rw [hsplit_sub]
    have ht1 : ‖∫ t in s..1,
        (partialDeriv2D 2 0 κ₂ upperTriangle (s, t) -
          partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t)) *
          Set.IccExtend zero_le_one x t‖ < ε / 2 := by
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := (1 : ℝ))
        (f := fun t ↦ (partialDeriv2D 2 0 κ₂ upperTriangle (s, t) -
          partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t)) * Set.IccExtend zero_le_one x t)
        (C := (ε / (2 * (‖x‖ + 1))) * ‖x‖) fun t ht ↦ by
        rw [Set.uIoc_of_le hs.2] at ht
        have hts : t ∈ Set.Icc s 1 := ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        have hd : dist (⟨(s, t), ⟨hs.1, hts.1, hts.2⟩⟩ : upperTriangle)
            ⟨(s₀, t), ⟨hs₀.1, hle.trans hts.1, hts.2⟩⟩ < δ2 := by
          have h1 : dist (s, t) (s₀, t) < δ2 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            exact hdist.trans_le (min_le_left _ _)
          exact h1
        have hsub : |partialDeriv2D 2 0 κ₂ upperTriangle (s, t) -
            partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t)| ≤ ε / (2 * (‖x‖ + 1)) := by
          simpa [Real.dist_eq] using (hb2 hd).le
        have hx : |Set.IccExtend zero_le_one x t| ≤ ‖x‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
        exact mul_le_mul hsub hx (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at hle_int
      have h1s : 1 - s ≤ 1 := by linarith [hs.1]
      calc ‖_‖ ≤ (ε / (2 * (‖x‖ + 1)) * ‖x‖) * (1 - s) := hle_int
        _ ≤ (ε / (2 * (‖x‖ + 1)) * ‖x‖) * 1 := mul_le_mul_of_nonneg_left h1s (by positivity)
        _ = (ε / 2) * (‖x‖ / (‖x‖ + 1)) := by field_simp
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
            (by positivity)
        _ = ε / 2 := mul_one _
    have ht2 : ‖-(∫ t in s₀..s,
        partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t) * Set.IccExtend zero_le_one x t)‖ < ε / 2 := by
      rw [norm_neg]
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀) (b := s)
        (C := B2 * ‖x‖) fun t ht ↦ by
        rw [Set.uIoc_of_le hle] at ht
        rw [Real.norm_eq_abs, abs_mul]
        have hx := ContinuousMap.norm_coe_le_norm x (Set.projIcc 0 1 zero_le_one t)
        rw [Real.norm_eq_abs] at hx
        exact mul_le_mul (hB2 (s₀, t) ⟨hs₀.1, ht.1.le, ht.2.trans hs.2⟩) hx (abs_nonneg _) hB2_nn
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hle_int
      have hss₀ : s - s₀ < ε / (2 * ((B2 + 1) * (‖x‖ + 1))) := by
        have ha : |s - s₀| = s - s₀ := abs_of_nonneg (sub_nonneg.mpr hle)
        rw [← ha]; exact hdist.trans_le (min_le_right _ _)
      calc ‖_‖ ≤ (B2 * ‖x‖) * (s - s₀) := hle_int
        _ ≤ ((B2 + 1) * (‖x‖ + 1)) * (s - s₀) := by
            refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hle)
            nlinarith [norm_nonneg x, hB2_nn]
        _ < ((B2 + 1) * (‖x‖ + 1)) * (ε / (2 * ((B2 + 1) * (‖x‖ + 1)))) :=
            mul_lt_mul_of_pos_left hss₀ (by positivity)
        _ = ε / 2 := by field_simp
    rw [← Real.norm_eq_abs]
    calc ‖_‖ ≤ ‖_‖ + ‖-(∫ t in s₀..s,
          partialDeriv2D 2 0 κ₂ upperTriangle (s₀, t) * Set.IccExtend zero_le_one x t)‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
      _ = ε := add_halves ε
  exact (hjump.add hint_cont1).add hint_cont2

private lemma continuousOn_d20_d10 {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) :
    ContinuousOn (partialDeriv2D 2 0 κ₁ lowerTriangle) lowerTriangle ∧
      ContinuousOn (partialDeriv2D 2 0 κ₂ upperTriangle) upperTriangle ∧
      ContinuousOn (partialDeriv2D 1 0 κ₁ lowerTriangle) lowerTriangle ∧
      ContinuousOn (partialDeriv2D 1 0 κ₂ upperTriangle) upperTriangle :=
  ⟨continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle (by omega : 2 + 0 ≤ α),
    continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle (by omega : 2 + 0 ≤ α),
    continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle (by omega : 1 + 0 ≤ α),
    continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle (by omega : 1 + 0 ≤ α)⟩

private lemma continuousOn_slice_lower_mul {j : ℕ} {κ₁ : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn (partialDeriv2D j 0 κ₁ lowerTriangle) lowerTriangle)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn
      (fun t ↦ partialDeriv2D j 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t)
      (Set.Icc 0 s) :=
  (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
    fun t (ht : t ∈ Set.Icc (0 : ℝ) s) ↦ ⟨ht.1, ht.2, hs.2⟩).mul
    x.continuous.Icc_extend'.continuousOn

private lemma continuousOn_slice_upper_mul {j : ℕ} {κ₂ : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn (partialDeriv2D j 0 κ₂ upperTriangle) upperTriangle)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn
      (fun t ↦ partialDeriv2D j 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t)
      (Set.Icc s 1) :=
  (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
    fun t (ht : t ∈ Set.Icc s 1) ↦ ⟨hs.1, ht.1, ht.2⟩).mul
    x.continuous.Icc_extend'.continuousOn

private lemma hasDerivWithinAt_derivWithin_greenFredholmCLM_lt {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (x : C(Set.Icc (0 : ℝ) 1, ℝ))
    {s s' ε : ℝ} (hε : 0 < ε) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hlt : s' < s) {B1 B2 M1 M2 δ1 δ2 δ3 δ4 δ5 : ℝ}
    (hB1_nn : 0 ≤ B1) (hB2_nn : 0 ≤ B2) (hM1_nn : 0 ≤ M1) (hM2_nn : 0 ≤ M2)
    (hB1 : ∀ p ∈ lowerTriangle, |partialDeriv2D 1 0 κ₁ lowerTriangle p| ≤ B1)
    (hB2 : ∀ p ∈ upperTriangle, |partialDeriv2D 1 0 κ₂ upperTriangle p| ≤ B2)
    (hM1 : ∀ p ∈ lowerTriangle, |partialDeriv2D 2 0 κ₁ lowerTriangle p| ≤ M1)
    (hb1 : ∀ ⦃a b : lowerTriangle⦄, dist a b < δ1 →
      dist (partialDeriv2D 2 0 κ₁ lowerTriangle a.1)
        (partialDeriv2D 2 0 κ₁ lowerTriangle b.1) < ε / (4 * (‖x‖ + 1)))
    (hb2 : ∀ ⦃a b : upperTriangle⦄, dist a b < δ2 →
      dist (partialDeriv2D 2 0 κ₂ upperTriangle a.1)
        (partialDeriv2D 2 0 κ₂ upperTriangle b.1) < ε / (4 * (‖x‖ + 1)))
    (hb3 : ∀ ⦃a b : lowerTriangle⦄, dist a b < δ3 →
      dist (partialDeriv2D 1 0 κ₁ lowerTriangle a.1)
        (partialDeriv2D 1 0 κ₁ lowerTriangle b.1) < ε / (16 * (‖x‖ + 1)))
    (hb4 : ∀ ⦃a b : upperTriangle⦄, dist a b < δ4 →
      dist (partialDeriv2D 1 0 κ₂ upperTriangle a.1)
        (partialDeriv2D 1 0 κ₂ upperTriangle b.1) < ε / (16 * (‖x‖ + 1)))
    (hb5 : ∀ ⦃a b : Set.Icc (0 : ℝ) 1⦄, dist a b < δ5 → dist (x a) (x b) < ε / (8 * (B1 + B2 + 1)))
    (hd1 : s - s' < δ1) (hd2 : s - s' < δ2) (hd3 : s - s' < δ3) (hd4 : s - s' < δ4)
    (hd5 : s - s' < δ5) (hd6 : s - s' < ε / (4 * ((M1 + M2 + 1) * (‖x‖ + 1)))) :
    ‖slope (derivWithin (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
        (Set.Icc (0 : ℝ) 1)) s s' -
      ((partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩ +
        (∫ t in (0 : ℝ)..s,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t) +
        ∫ t in s..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t)‖ < ε := by
  let DF := derivWithin (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
    (Set.Icc (0 : ℝ) 1)
  let xExt := Set.IccExtend zero_le_one x
  obtain ⟨hcont21, hcont22, hcont11, hcont12⟩ := continuousOn_d20_d10 hκ hα
  have hDF_s := derivWithin_greenFredholmCLM hκ (by omega) x hs
  have hDF_s' := derivWithin_greenFredholmCLM hκ (by omega) x hs'
  have hcont1_s := continuousOn_slice_lower_mul hcont11 x hs
  have hcont2_s := continuousOn_slice_upper_mul hcont12 x hs
  have hcont1_s' := continuousOn_slice_lower_mul hcont11 x hs'
  have hcont2_s' := continuousOn_slice_upper_mul hcont12 x hs'
  have hcont2_1s := continuousOn_slice_lower_mul hcont21 x hs
  have hcont2_2s := continuousOn_slice_upper_mul hcont22 x hs
  have hsplit_s :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont1_s.mono (Set.Icc_subset_Icc_right hlt.le)).intervalIntegrable_of_Icc hs'.1
        (μ := volume))
      ((hcont1_s.mono (Set.Icc_subset_Icc_left hs'.1)).intervalIntegrable_of_Icc hlt.le
        (μ := volume))).symm
  have hsplit_s' :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont2_s'.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hlt.le
        (μ := volume))
      ((hcont2_s'.mono (Set.Icc_subset_Icc_left hlt.le)).intervalIntegrable_of_Icc hs.2
        (μ := volume))).symm
  have hsplit_G1 :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont2_1s.mono (Set.Icc_subset_Icc_right hlt.le)).intervalIntegrable_of_Icc hs'.1
        (μ := volume))
      ((hcont2_1s.mono (Set.Icc_subset_Icc_left hs'.1)).intervalIntegrable_of_Icc hlt.le
        (μ := volume))).symm
  have hne : s' - s ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hint_diff1 : IntervalIntegrable
      (fun t ↦ (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
        partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) volume 0 s' :=
    ((hcont1_s'.sub (hcont1_s.mono (Set.Icc_subset_Icc_right hlt.le))).congr fun t _ ↦
      by dsimp [Pi.sub_apply]; ring).intervalIntegrable_of_Icc hs'.1
  have hint_diff2 : IntervalIntegrable
      (fun t ↦ (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) volume s 1 :=
    (((hcont2_s'.mono (Set.Icc_subset_Icc_left hlt.le)).sub hcont2_s).congr fun t _ ↦
      by dsimp [Pi.sub_apply]; ring).intervalIntegrable_of_Icc hs.2
  have hterm1 : ‖(s' - s)⁻¹ * (∫ t in (0 : ℝ)..s',
        (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
          partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) -
      ∫ t in (0 : ℝ)..s', partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * xExt t‖ < ε / 4 := by
    have hsub_eq : (s' - s)⁻¹ * (∫ t in (0 : ℝ)..s',
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) -
        ∫ t in (0 : ℝ)..s', partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * xExt t =
        ∫ t in (0 : ℝ)..s',
          ((s' - s)⁻¹ * (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) -
            partialDeriv2D 2 0 κ₁ lowerTriangle (s, t)) * xExt t := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint_diff1.const_mul _)
          ((hcont2_1s.mono (Set.Icc_subset_Icc_right hlt.le)).intervalIntegrable_of_Icc hs'.1)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
    rw [hsub_eq]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s')
      (f := fun t ↦ ((s' - s)⁻¹ * (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
        partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) -
        partialDeriv2D 2 0 κ₁ lowerTriangle (s, t)) * xExt t)
      (C := (ε / (4 * (‖x‖ + 1))) * ‖x‖) fun t ht ↦ by
      rw [Set.uIoc_of_le hs'.1] at ht
      have ht0 : t ∈ Set.Icc (0 : ℝ) s' := ⟨ht.1.le, ht.2⟩
      obtain ⟨ξ, hξ, hmvt⟩ := mvt_lowerTriangle_d10_fst hκ.1 hα ⟨ht0.1, ht0.2.trans hs'.2⟩
        ⟨ht0.2, hs'.2⟩ ⟨ht0.2.trans hlt.le, hs.2⟩ hlt
      have hslope_eq : (s' - s)⁻¹ * (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) =
          partialDeriv2D 2 0 κ₁ lowerTriangle (ξ, t) := by
        have : partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) =
            -(partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) -
              partialDeriv2D 1 0 κ₁ lowerTriangle (s', t)) := by ring
        rw [this, hmvt]; field_simp; ring
      rw [Real.norm_eq_abs, abs_mul]
      have hd : dist (⟨(ξ, t), ⟨ht0.1, ht0.2.trans hξ.1.le, hξ.2.le.trans hs.2⟩⟩ : lowerTriangle)
          ⟨(s, t), ⟨ht0.1, ht0.2.trans hlt.le, hs.2⟩⟩ < δ1 := by
        have h1 : dist (ξ, t) (s, t) < δ1 := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            abs_of_neg (sub_neg.mpr hξ.2)]
          linarith [hξ.1]
        exact h1
      have hsub : |(s' - s)⁻¹ * (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
          partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) -
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t)| ≤ ε / (4 * (‖x‖ + 1)) := by
        rw [hslope_eq]; simpa [Real.dist_eq] using (hb1 hd).le
      have hx : |xExt t| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
      exact mul_le_mul hsub hx (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hs'.1), sub_zero] at hle_int
    calc ‖_‖ ≤ (ε / (4 * (‖x‖ + 1)) * ‖x‖) * s' := hle_int
      _ ≤ (ε / (4 * (‖x‖ + 1)) * ‖x‖) * 1 := mul_le_mul_of_nonneg_left hs'.2 (by positivity)
      _ = (ε / 4) * (‖x‖ / (‖x‖ + 1)) := by field_simp
      _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
          (by positivity)
      _ = ε / 4 := mul_one _
  have hterm2 : ‖(s' - s)⁻¹ * (∫ t in s..1,
        (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) -
      ∫ t in s..1, partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * xExt t‖ < ε / 4 := by
    have hsub_eq : (s' - s)⁻¹ * (∫ t in s..1,
          (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) -
        ∫ t in s..1, partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * xExt t =
        ∫ t in s..1,
          ((s' - s)⁻¹ * (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) -
            partialDeriv2D 2 0 κ₂ upperTriangle (s, t)) * xExt t := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint_diff2.const_mul _)
          (hcont2_2s.intervalIntegrable_of_Icc hs.2)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
    rw [hsub_eq]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := (1 : ℝ))
      (f := fun t ↦ ((s' - s)⁻¹ * (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) -
        partialDeriv2D 2 0 κ₂ upperTriangle (s, t)) * xExt t)
      (C := (ε / (4 * (‖x‖ + 1))) * ‖x‖) fun t ht ↦ by
      rw [Set.uIoc_of_le hs.2] at ht
      have hts : t ∈ Set.Icc s 1 := ⟨ht.1.le, ht.2⟩
      obtain ⟨ξ, hξ, hmvt⟩ := mvt_upperTriangle_d10_fst hκ.2.1 hα ⟨hs.1.trans hts.1, hts.2⟩
        ⟨hs'.1, hlt.le.trans hts.1⟩ ⟨hs.1, hts.1⟩ hlt
      have hslope_eq : (s' - s)⁻¹ * (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) =
          partialDeriv2D 2 0 κ₂ upperTriangle (ξ, t) := by
        have : partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t) =
            -(partialDeriv2D 1 0 κ₂ upperTriangle (s, t) -
              partialDeriv2D 1 0 κ₂ upperTriangle (s', t)) := by ring
        rw [this, hmvt]; field_simp; ring
      rw [Real.norm_eq_abs, abs_mul]
      have hd :
          dist (⟨(ξ, t), ⟨hs'.1.trans hξ.1.le, hξ.2.le.trans hts.1, hts.2⟩⟩ : upperTriangle)
            ⟨(s, t), ⟨hs.1, hts.1, hts.2⟩⟩ < δ2 := by
        have h1 : dist (ξ, t) (s, t) < δ2 := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            abs_of_neg (sub_neg.mpr hξ.2)]
          linarith [hξ.1]
        exact h1
      have hsub : |(s' - s)⁻¹ * (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) -
          partialDeriv2D 2 0 κ₂ upperTriangle (s, t)| ≤ ε / (4 * (‖x‖ + 1)) := by
        rw [hslope_eq]; simpa [Real.dist_eq] using (hb2 hd).le
      have hx : |xExt t| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
      exact mul_le_mul hsub hx (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at hle_int
    have h1s : 1 - s ≤ 1 := by linarith [hs.1]
    calc ‖_‖ ≤ (ε / (4 * (‖x‖ + 1)) * ‖x‖) * (1 - s) := hle_int
      _ ≤ (ε / (4 * (‖x‖ + 1)) * ‖x‖) * 1 := mul_le_mul_of_nonneg_left h1s (by positivity)
      _ = (ε / 4) * (‖x‖ / (‖x‖ + 1)) := by field_simp
      _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
          (by positivity)
      _ = ε / 4 := mul_one _
  have hterm3 : ‖(s' - s)⁻¹ * (∫ t in s'..s,
        (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
          partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) -
      (partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩‖ < ε / 4 := by
    let J : ℝ := partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
      partialDeriv2D 1 0 κ₂ upperTriangle (s, s)
    have hconst_id : -((partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩) =
        (s' - s)⁻¹ * (∫ _ in s'..s, J * x ⟨s, hs⟩) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have h1 : s - s' = -(s' - s) := by ring
      rw [h1]; dsimp [J]; field_simp
    have hmid_int : IntervalIntegrable
        (fun t ↦ (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
          partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) volume s' s :=
      (((hcont2_s'.mono (Set.Icc_subset_Icc_right hs.2)).sub
        (hcont1_s.mono (Set.Icc_subset_Icc_left hs'.1))).congr
          (fun t _ ↦ by dsimp [Pi.sub_apply]; ring)).intervalIntegrable_of_Icc hlt.le
    have hsum_int : (s' - s)⁻¹ * (∫ t in s'..s,
          (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) +
          (s' - s)⁻¹ * (∫ _ in s'..s, J * x ⟨s, hs⟩) =
        ∫ t in s'..s,
          (s' - s)⁻¹ * ((partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) +
            (s' - s)⁻¹ * (J * x ⟨s, hs⟩) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hmid_int.const_mul _)
          ((intervalIntegrable_const (c := J * x ⟨s, hs⟩)).const_mul _)]
    rw [sub_eq_add_neg, hconst_id, hsum_int]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := s') (b := s)
      (f := fun t ↦ (s' - s)⁻¹ * ((partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
        partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) +
        (s' - s)⁻¹ * (J * x ⟨s, hs⟩))
      (C := (s - s')⁻¹ *
        ((ε / (8 * (‖x‖ + 1))) * ‖x‖ + (B1 + B2) * (ε / (8 * (B1 + B2 + 1))))) fun t ht ↦ by
      rw [Set.uIoc_of_le hlt.le] at ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hs'.1.trans ht.1.le, ht.2.trans hs.2⟩
      have hx_eq : xExt t = x ⟨t, htIcc⟩ := Set.IccExtend_of_mem zero_le_one x htIcc
      have hrew : (s' - s)⁻¹ * ((partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) +
            (s' - s)⁻¹ * (J * x ⟨s, hs⟩) =
          (s' - s)⁻¹ *
            (((partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
              partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) -
              (partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) -
                partialDeriv2D 1 0 κ₁ lowerTriangle (s, s))) * xExt t +
              J * (x ⟨s, hs⟩ - xExt t)) := by
        dsimp [J]; ring
      rw [hrew, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_neg (sub_neg.mpr hlt), neg_sub]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
      have hd2_dist : dist (⟨(s', t), ⟨hs'.1, ht.1.le, htIcc.2⟩⟩ : upperTriangle)
          ⟨(s, s), ⟨hs.1, le_rfl, hs.2⟩⟩ < δ4 := by
        have h1 : dist (s', t) (s, s) < δ4 := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
            abs_of_neg (sub_neg.mpr hlt), abs_sub_comm t s,
            abs_of_nonneg (sub_nonneg.mpr ht.2)]
          exact ⟨by linarith, by linarith [ht.1]⟩
        exact h1
      have hd1_dist : dist (⟨(s, t), ⟨htIcc.1, ht.2, hs.2⟩⟩ : lowerTriangle)
          ⟨(s, s), ⟨hs.1, le_rfl, hs.2⟩⟩ < δ3 := by
        have h1 : dist (s, t) (s, s) < δ3 := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
            abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          linarith [ht.1]
        exact h1
      have hdx_dist : dist (⟨t, htIcc⟩ : Set.Icc (0 : ℝ) 1) ⟨s, hs⟩ < δ5 := by
        change dist t s < δ5
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        linarith [ht.1]
      have hk2_diff : |partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)| ≤ ε / (16 * (‖x‖ + 1)) := by
        simpa [Real.dist_eq] using (hb4 hd2_dist).le
      have hk1_diff : |partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) -
          partialDeriv2D 1 0 κ₁ lowerTriangle (s, s)| ≤ ε / (16 * (‖x‖ + 1)) := by
        simpa [Real.dist_eq] using (hb3 hd1_dist).le
      have hx_diff : |x ⟨s, hs⟩ - xExt t| ≤ ε / (8 * (B1 + B2 + 1)) := by
        rw [abs_sub_comm, hx_eq]; simpa [Real.dist_eq] using (hb5 hdx_dist).le
      have hJ : |J| ≤ B1 + B2 := by
        dsimp [J]
        calc |partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
              partialDeriv2D 1 0 κ₂ upperTriangle (s, s)|
            ≤ |partialDeriv2D 1 0 κ₁ lowerTriangle (s, s)| +
                |partialDeriv2D 1 0 κ₂ upperTriangle (s, s)| := abs_sub _ _
          _ ≤ B1 + B2 := add_le_add (hB1 (s, s) ⟨hs.1, le_rfl, hs.2⟩)
              (hB2 (s, s) ⟨hs.1, le_rfl, hs.2⟩)
      have hx_bd : |xExt t| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
      calc |((partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
              partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) -
            (partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) -
              partialDeriv2D 1 0 κ₁ lowerTriangle (s, s))) * xExt t +
            J * (x ⟨s, hs⟩ - xExt t)|
          ≤ |(partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
              partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) -
            (partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) -
              partialDeriv2D 1 0 κ₁ lowerTriangle (s, s))| * |xExt t| +
            |J| * |x ⟨s, hs⟩ - xExt t| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ (ε / (16 * (‖x‖ + 1)) + ε / (16 * (‖x‖ + 1))) * ‖x‖ +
              (B1 + B2) * (ε / (8 * (B1 + B2 + 1))) := by
            gcongr; exact (abs_sub _ _).trans (add_le_add hk2_diff hk1_diff)
        _ = (ε / (8 * (‖x‖ + 1))) * ‖x‖ + (B1 + B2) * (ε / (8 * (B1 + B2 + 1))) := by
            field_simp; ring
    rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hle_int
    have hpos : s - s' ≠ 0 := sub_ne_zero.mpr hlt.ne'
    calc ‖_‖ ≤ (ε / (8 * (‖x‖ + 1)) * ‖x‖ + (B1 + B2) * (ε / (8 * (B1 + B2 + 1)))) := by
          calc ‖_‖ ≤ _ := hle_int
            _ = _ := by field_simp
      _ = (ε / 8) * (‖x‖ / (‖x‖ + 1)) + (ε / 8) * ((B1 + B2) / (B1 + B2 + 1)) := by field_simp
      _ < (ε / 8) * 1 + (ε / 8) * 1 := by
          refine add_lt_add
            (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
              (by positivity))
            (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
              (by positivity))
      _ = ε / 4 := by ring
  have hterm4 : ‖-(∫ t in s'..s, partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * xExt t)‖ < ε / 4 := by
    rw [norm_neg]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := s') (b := s)
      (f := fun t ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * xExt t)
      (C := M1 * ‖x‖) fun t ht ↦ by
      rw [Set.uIoc_of_le hlt.le] at ht
      rw [Real.norm_eq_abs, abs_mul]
      have hx : |xExt t| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
      exact mul_le_mul (hM1 (s, t) ⟨hs'.1.trans ht.1.le, ht.2, hs.2⟩) hx (abs_nonneg _) hM1_nn
    rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hle_int
    calc ‖_‖ ≤ (M1 * ‖x‖) * (s - s') := hle_int
      _ ≤ ((M1 + M2 + 1) * (‖x‖ + 1)) * (s - s') := by
          refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hlt.le)
          nlinarith [norm_nonneg x, hM1_nn, hM2_nn]
      _ < ((M1 + M2 + 1) * (‖x‖ + 1)) * (ε / (4 * ((M1 + M2 + 1) * (‖x‖ + 1)))) :=
          mul_lt_mul_of_pos_left hd6 (by positivity)
      _ = ε / 4 := by field_simp
  have hsl : slope DF s s' -
      ((partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩ +
        (∫ t in (0 : ℝ)..s, partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * xExt t) +
        ∫ t in s..1, partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * xExt t) =
      ((s' - s)⁻¹ * (∫ t in (0 : ℝ)..s',
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) -
        ∫ t in (0 : ℝ)..s', partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * xExt t) +
      ((s' - s)⁻¹ * (∫ t in s..1,
          (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) -
        ∫ t in s..1, partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * xExt t) +
      (((s' - s)⁻¹ * (∫ t in s'..s,
          (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) -
        (partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩) +
        -(∫ t in s'..s, partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * xExt t)) := by
    have hi1 : (∫ t in (0 : ℝ)..s', partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) * xExt t) -
          ∫ t in (0 : ℝ)..s', partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * xExt t =
        ∫ t in (0 : ℝ)..s',
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t := by
      rw [← intervalIntegral.integral_sub (hcont1_s'.intervalIntegrable_of_Icc hs'.1)
        ((hcont1_s.mono (Set.Icc_subset_Icc_right hlt.le)).intervalIntegrable_of_Icc hs'.1)]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hi2 : (∫ t in s..1, partialDeriv2D 1 0 κ₂ upperTriangle (s', t) * xExt t) -
          ∫ t in s..1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * xExt t =
        ∫ t in s..1,
          (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t := by
      rw [← intervalIntegral.integral_sub
        ((hcont2_s'.mono (Set.Icc_subset_Icc_left hlt.le)).intervalIntegrable_of_Icc hs.2)
        (hcont2_s.intervalIntegrable_of_Icc hs.2)]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hi3 : (∫ t in s'..s, partialDeriv2D 1 0 κ₂ upperTriangle (s', t) * xExt t) -
          ∫ t in s'..s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * xExt t =
        ∫ t in s'..s,
          (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t := by
      rw [← intervalIntegral.integral_sub
        ((hcont2_s'.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hlt.le)
        ((hcont1_s.mono (Set.Icc_subset_Icc_left hs'.1)).intervalIntegrable_of_Icc hlt.le)]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    dsimp [DF, xExt] at hi1 hi2 hi3 ⊢
    rw [slope_def_field, hDF_s, hDF_s', hsplit_s, hsplit_s', hsplit_G1, ← hi1, ← hi2, ← hi3]
    field_simp
    ring
  rw [hsl]
  calc ‖_‖ ≤ (‖_‖ + ‖_‖) + (‖_‖ + ‖_‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ < (ε / 4 + ε / 4) + (ε / 4 + ε / 4) :=
        add_lt_add (add_lt_add hterm1 hterm2) (add_lt_add hterm3 hterm4)
    _ = ε := by ring

private lemma hasDerivWithinAt_derivWithin_greenFredholmCLM_gt {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (x : C(Set.Icc (0 : ℝ) 1, ℝ))
    {s s' ε : ℝ} (hε : 0 < ε) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hlt : s < s') {B1 B2 M1 M2 δ1 δ2 δ3 δ4 δ5 : ℝ}
    (hB1_nn : 0 ≤ B1) (hB2_nn : 0 ≤ B2) (hM1_nn : 0 ≤ M1) (hM2_nn : 0 ≤ M2)
    (hB1 : ∀ p ∈ lowerTriangle, |partialDeriv2D 1 0 κ₁ lowerTriangle p| ≤ B1)
    (hB2 : ∀ p ∈ upperTriangle, |partialDeriv2D 1 0 κ₂ upperTriangle p| ≤ B2)
    (hM2 : ∀ p ∈ upperTriangle, |partialDeriv2D 2 0 κ₂ upperTriangle p| ≤ M2)
    (hb1 : ∀ ⦃a b : lowerTriangle⦄, dist a b < δ1 →
      dist (partialDeriv2D 2 0 κ₁ lowerTriangle a.1)
        (partialDeriv2D 2 0 κ₁ lowerTriangle b.1) < ε / (4 * (‖x‖ + 1)))
    (hb2 : ∀ ⦃a b : upperTriangle⦄, dist a b < δ2 →
      dist (partialDeriv2D 2 0 κ₂ upperTriangle a.1)
        (partialDeriv2D 2 0 κ₂ upperTriangle b.1) < ε / (4 * (‖x‖ + 1)))
    (hb3 : ∀ ⦃a b : lowerTriangle⦄, dist a b < δ3 →
      dist (partialDeriv2D 1 0 κ₁ lowerTriangle a.1)
        (partialDeriv2D 1 0 κ₁ lowerTriangle b.1) < ε / (16 * (‖x‖ + 1)))
    (hb4 : ∀ ⦃a b : upperTriangle⦄, dist a b < δ4 →
      dist (partialDeriv2D 1 0 κ₂ upperTriangle a.1)
        (partialDeriv2D 1 0 κ₂ upperTriangle b.1) < ε / (16 * (‖x‖ + 1)))
    (hb5 : ∀ ⦃a b : Set.Icc (0 : ℝ) 1⦄, dist a b < δ5 → dist (x a) (x b) < ε / (8 * (B1 + B2 + 1)))
    (hd1 : s' - s < δ1) (hd2 : s' - s < δ2) (hd3 : s' - s < δ3) (hd4 : s' - s < δ4)
    (hd5 : s' - s < δ5) (hd6 : s' - s < ε / (4 * ((M1 + M2 + 1) * (‖x‖ + 1)))) :
    ‖slope (derivWithin (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
        (Set.Icc (0 : ℝ) 1)) s s' -
      ((partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩ +
        (∫ t in (0 : ℝ)..s,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t) +
        ∫ t in s..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t)‖ < ε := by
  let DF := derivWithin (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
    (Set.Icc (0 : ℝ) 1)
  let xExt := Set.IccExtend zero_le_one x
  obtain ⟨hcont21, hcont22, hcont11, hcont12⟩ := continuousOn_d20_d10 hκ hα
  have hDF_s := derivWithin_greenFredholmCLM hκ (by omega) x hs
  have hDF_s' := derivWithin_greenFredholmCLM hκ (by omega) x hs'
  have hcont1_s := continuousOn_slice_lower_mul hcont11 x hs
  have hcont2_s := continuousOn_slice_upper_mul hcont12 x hs
  have hcont1_s' := continuousOn_slice_lower_mul hcont11 x hs'
  have hcont2_s' := continuousOn_slice_upper_mul hcont12 x hs'
  have hcont2_1s := continuousOn_slice_lower_mul hcont21 x hs
  have hcont2_2s := continuousOn_slice_upper_mul hcont22 x hs
  have hsplit_s' :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont1_s'.mono (Set.Icc_subset_Icc_right hlt.le)).intervalIntegrable_of_Icc hs.1
        (μ := volume))
      ((hcont1_s'.mono (Set.Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hlt.le
        (μ := volume))).symm
  have hsplit_s :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont2_s.mono (Set.Icc_subset_Icc_right hs'.2)).intervalIntegrable_of_Icc hlt.le
        (μ := volume))
      ((hcont2_s.mono (Set.Icc_subset_Icc_left hlt.le)).intervalIntegrable_of_Icc hs'.2
        (μ := volume))).symm
  have hsplit_G2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont2_2s.mono (Set.Icc_subset_Icc_right hs'.2)).intervalIntegrable_of_Icc hlt.le
        (μ := volume))
      ((hcont2_2s.mono (Set.Icc_subset_Icc_left hlt.le)).intervalIntegrable_of_Icc hs'.2
        (μ := volume))).symm
  have hne : s' - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hint_diff1 : IntervalIntegrable
      (fun t ↦ (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
        partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) volume 0 s :=
    (((hcont1_s'.mono (Set.Icc_subset_Icc_right hlt.le)).sub hcont1_s).congr fun t _ ↦
      by dsimp [Pi.sub_apply]; ring).intervalIntegrable_of_Icc hs.1
  have hint_diff2 : IntervalIntegrable
      (fun t ↦ (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) volume s' 1 :=
    ((hcont2_s'.sub (hcont2_s.mono (Set.Icc_subset_Icc_left hlt.le))).congr fun t _ ↦
      by dsimp [Pi.sub_apply]; ring).intervalIntegrable_of_Icc hs'.2
  have hterm1 : ‖(s' - s)⁻¹ * (∫ t in (0 : ℝ)..s,
        (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
          partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) -
      ∫ t in (0 : ℝ)..s, partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * xExt t‖ < ε / 4 := by
    have hsub_eq : (s' - s)⁻¹ * (∫ t in (0 : ℝ)..s,
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) -
        ∫ t in (0 : ℝ)..s, partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * xExt t =
        ∫ t in (0 : ℝ)..s,
          ((s' - s)⁻¹ * (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) -
            partialDeriv2D 2 0 κ₁ lowerTriangle (s, t)) * xExt t := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint_diff1.const_mul _)
          (hcont2_1s.intervalIntegrable_of_Icc hs.1)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
    rw [hsub_eq]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (f := fun t ↦ ((s' - s)⁻¹ * (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
        partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) -
        partialDeriv2D 2 0 κ₁ lowerTriangle (s, t)) * xExt t)
      (C := (ε / (4 * (‖x‖ + 1))) * ‖x‖) fun t ht ↦ by
      rw [Set.uIoc_of_le hs.1] at ht
      have ht0 : t ∈ Set.Icc (0 : ℝ) s := ⟨ht.1.le, ht.2⟩
      obtain ⟨ξ, hξ, hmvt⟩ := mvt_lowerTriangle_d10_fst hκ.1 hα ⟨ht0.1, ht0.2.trans hs.2⟩
        ⟨ht0.2, hs.2⟩ ⟨ht0.2.trans hlt.le, hs'.2⟩ hlt
      have hslope_eq : (s' - s)⁻¹ * (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) =
          partialDeriv2D 2 0 κ₁ lowerTriangle (ξ, t) := by
        rw [hmvt]; field_simp
      rw [Real.norm_eq_abs, abs_mul]
      have hd :
          dist (⟨(ξ, t), ⟨ht0.1, ht0.2.trans hξ.1.le, hξ.2.le.trans hs'.2⟩⟩ : lowerTriangle)
            ⟨(s, t), ⟨ht0.1, ht0.2, hs.2⟩⟩ < δ1 := by
        have h1 : dist (ξ, t) (s, t) < δ1 := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            abs_of_pos (sub_pos.mpr hξ.1)]
          linarith [hξ.2]
        exact h1
      have hsub : |(s' - s)⁻¹ * (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
          partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) -
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t)| ≤ ε / (4 * (‖x‖ + 1)) := by
        rw [hslope_eq]; simpa [Real.dist_eq] using (hb1 hd).le
      have hx : |xExt t| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
      exact mul_le_mul hsub hx (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1), sub_zero] at hle_int
    calc ‖_‖ ≤ (ε / (4 * (‖x‖ + 1)) * ‖x‖) * s := hle_int
      _ ≤ (ε / (4 * (‖x‖ + 1)) * ‖x‖) * 1 := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = (ε / 4) * (‖x‖ / (‖x‖ + 1)) := by field_simp
      _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
          (by positivity)
      _ = ε / 4 := mul_one _
  have hterm2 : ‖(s' - s)⁻¹ * (∫ t in s'..1,
        (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) -
      ∫ t in s'..1, partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * xExt t‖ < ε / 4 := by
    have hsub_eq : (s' - s)⁻¹ * (∫ t in s'..1,
          (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) -
        ∫ t in s'..1, partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * xExt t =
        ∫ t in s'..1,
          ((s' - s)⁻¹ * (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) -
            partialDeriv2D 2 0 κ₂ upperTriangle (s, t)) * xExt t := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint_diff2.const_mul _)
          ((hcont2_2s.mono (Set.Icc_subset_Icc_left hlt.le)).intervalIntegrable_of_Icc hs'.2)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
    rw [hsub_eq]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := s') (b := (1 : ℝ))
      (f := fun t ↦ ((s' - s)⁻¹ * (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) -
        partialDeriv2D 2 0 κ₂ upperTriangle (s, t)) * xExt t)
      (C := (ε / (4 * (‖x‖ + 1))) * ‖x‖) fun t ht ↦ by
      rw [Set.uIoc_of_le hs'.2] at ht
      have hts : t ∈ Set.Icc s' 1 := ⟨ht.1.le, ht.2⟩
      obtain ⟨ξ, hξ, hmvt⟩ := mvt_upperTriangle_d10_fst hκ.2.1 hα ⟨hs'.1.trans hts.1, hts.2⟩
        ⟨hs.1, hlt.le.trans hts.1⟩ ⟨hs'.1, hts.1⟩ hlt
      have hslope_eq : (s' - s)⁻¹ * (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) =
          partialDeriv2D 2 0 κ₂ upperTriangle (ξ, t) := by
        rw [hmvt]; field_simp
      rw [Real.norm_eq_abs, abs_mul]
      have hd :
          dist (⟨(ξ, t), ⟨hs.1.trans hξ.1.le, hξ.2.le.trans hts.1, hts.2⟩⟩ : upperTriangle)
            ⟨(s, t), ⟨hs.1, hlt.le.trans hts.1, hts.2⟩⟩ < δ2 := by
        have h1 : dist (ξ, t) (s, t) < δ2 := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
            abs_of_pos (sub_pos.mpr hξ.1)]
          linarith [hξ.2]
        exact h1
      have hsub : |(s' - s)⁻¹ * (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) -
          partialDeriv2D 2 0 κ₂ upperTriangle (s, t)| ≤ ε / (4 * (‖x‖ + 1)) := by
        rw [hslope_eq]; simpa [Real.dist_eq] using (hb2 hd).le
      have hx : |xExt t| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
      exact mul_le_mul hsub hx (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hs'.2)] at hle_int
    have h1s' : 1 - s' ≤ 1 := by linarith [hs'.1]
    calc ‖_‖ ≤ (ε / (4 * (‖x‖ + 1)) * ‖x‖) * (1 - s') := hle_int
      _ ≤ (ε / (4 * (‖x‖ + 1)) * ‖x‖) * 1 := mul_le_mul_of_nonneg_left h1s' (by positivity)
      _ = (ε / 4) * (‖x‖ / (‖x‖ + 1)) := by field_simp
      _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
          (by positivity)
      _ = ε / 4 := mul_one _
  have hterm3 : ‖(s' - s)⁻¹ * (∫ t in s..s',
        (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) -
      (partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩‖ < ε / 4 := by
    let J : ℝ := -(partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
      partialDeriv2D 1 0 κ₂ upperTriangle (s, s))
    have hconst_id : -((partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩) =
        (s' - s)⁻¹ * (∫ _ in s..s', J * x ⟨s, hs⟩) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp [J]; field_simp
    have hmid_int : IntervalIntegrable
        (fun t ↦ (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) volume s s' :=
      (((hcont1_s'.mono (Set.Icc_subset_Icc_left hs.1)).sub
        (hcont2_s.mono (Set.Icc_subset_Icc_right hs'.2))).congr
          (fun t _ ↦ by dsimp [Pi.sub_apply]; ring)).intervalIntegrable_of_Icc hlt.le
    have hsum_int : (s' - s)⁻¹ * (∫ t in s..s',
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) +
          (s' - s)⁻¹ * (∫ _ in s..s', J * x ⟨s, hs⟩) =
        ∫ t in s..s',
          (s' - s)⁻¹ * ((partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) +
            (s' - s)⁻¹ * (J * x ⟨s, hs⟩) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hmid_int.const_mul _)
          ((intervalIntegrable_const (c := J * x ⟨s, hs⟩)).const_mul _)]
    rw [sub_eq_add_neg, hconst_id, hsum_int]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s')
      (f := fun t ↦ (s' - s)⁻¹ * ((partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) +
        (s' - s)⁻¹ * (J * x ⟨s, hs⟩))
      (C := (s' - s)⁻¹ *
        ((ε / (8 * (‖x‖ + 1))) * ‖x‖ + (B1 + B2) * (ε / (8 * (B1 + B2 + 1))))) fun t ht ↦ by
      rw [Set.uIoc_of_le hlt.le] at ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.trans ht.1.le, ht.2.trans hs'.2⟩
      have hx_eq : xExt t = x ⟨t, htIcc⟩ := Set.IccExtend_of_mem zero_le_one x htIcc
      have hrew : (s' - s)⁻¹ * ((partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) +
            (s' - s)⁻¹ * (J * x ⟨s, hs⟩) =
          (s' - s)⁻¹ *
            (((partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
              partialDeriv2D 1 0 κ₁ lowerTriangle (s, s)) -
              (partialDeriv2D 1 0 κ₂ upperTriangle (s, t) -
                partialDeriv2D 1 0 κ₂ upperTriangle (s, s))) * xExt t +
              J * (x ⟨s, hs⟩ - xExt t)) := by
        dsimp [J]; ring
      rw [hrew, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (sub_pos.mpr hlt)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
      have hd1_dist : dist (⟨(s', t), ⟨htIcc.1, ht.2, hs'.2⟩⟩ : lowerTriangle)
          ⟨(s, s), ⟨hs.1, le_rfl, hs.2⟩⟩ < δ3 := by
        have h1 : dist (s', t) (s, s) < δ3 := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
            abs_of_pos (sub_pos.mpr hlt), abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
          exact ⟨hd3, by linarith [ht.2]⟩
        exact h1
      have hd2_dist : dist (⟨(s, t), ⟨hs.1, ht.1.le, htIcc.2⟩⟩ : upperTriangle)
          ⟨(s, s), ⟨hs.1, le_rfl, hs.2⟩⟩ < δ4 := by
        have h1 : dist (s, t) (s, s) < δ4 := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
          linarith [ht.2]
        exact h1
      have hdx_dist : dist (⟨t, htIcc⟩ : Set.Icc (0 : ℝ) 1) ⟨s, hs⟩ < δ5 := by
        change dist t s < δ5
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        linarith [ht.2]
      have hk1_diff : |partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
          partialDeriv2D 1 0 κ₁ lowerTriangle (s, s)| ≤ ε / (16 * (‖x‖ + 1)) := by
        simpa [Real.dist_eq] using (hb3 hd1_dist).le
      have hk2_diff : |partialDeriv2D 1 0 κ₂ upperTriangle (s, t) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)| ≤ ε / (16 * (‖x‖ + 1)) := by
        simpa [Real.dist_eq] using (hb4 hd2_dist).le
      have hx_diff : |x ⟨s, hs⟩ - xExt t| ≤ ε / (8 * (B1 + B2 + 1)) := by
        rw [abs_sub_comm, hx_eq]; simpa [Real.dist_eq] using (hb5 hdx_dist).le
      have hJ : |J| ≤ B1 + B2 := by
        dsimp [J]; rw [abs_neg]
        calc |partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
              partialDeriv2D 1 0 κ₂ upperTriangle (s, s)|
            ≤ |partialDeriv2D 1 0 κ₁ lowerTriangle (s, s)| +
                |partialDeriv2D 1 0 κ₂ upperTriangle (s, s)| := abs_sub _ _
          _ ≤ B1 + B2 := add_le_add (hB1 (s, s) ⟨hs.1, le_rfl, hs.2⟩)
              (hB2 (s, s) ⟨hs.1, le_rfl, hs.2⟩)
      have hx_bd : |xExt t| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
      calc |((partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
              partialDeriv2D 1 0 κ₁ lowerTriangle (s, s)) -
            (partialDeriv2D 1 0 κ₂ upperTriangle (s, t) -
              partialDeriv2D 1 0 κ₂ upperTriangle (s, s))) * xExt t +
            J * (x ⟨s, hs⟩ - xExt t)|
          ≤ |(partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
              partialDeriv2D 1 0 κ₁ lowerTriangle (s, s)) -
            (partialDeriv2D 1 0 κ₂ upperTriangle (s, t) -
              partialDeriv2D 1 0 κ₂ upperTriangle (s, s))| * |xExt t| +
            |J| * |x ⟨s, hs⟩ - xExt t| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ (ε / (16 * (‖x‖ + 1)) + ε / (16 * (‖x‖ + 1))) * ‖x‖ +
              (B1 + B2) * (ε / (8 * (B1 + B2 + 1))) := by
            gcongr; exact (abs_sub _ _).trans (add_le_add hk1_diff hk2_diff)
        _ = (ε / (8 * (‖x‖ + 1))) * ‖x‖ + (B1 + B2) * (ε / (8 * (B1 + B2 + 1))) := by
            field_simp; ring
    rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hle_int
    calc ‖_‖ ≤ (ε / (8 * (‖x‖ + 1)) * ‖x‖ + (B1 + B2) * (ε / (8 * (B1 + B2 + 1)))) := by
          calc ‖_‖ ≤ _ := hle_int
            _ = _ := by field_simp
      _ = (ε / 8) * (‖x‖ / (‖x‖ + 1)) + (ε / 8) * ((B1 + B2) / (B1 + B2 + 1)) := by field_simp
      _ < (ε / 8) * 1 + (ε / 8) * 1 := by
          refine add_lt_add
            (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
              (by positivity))
            (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
              (by positivity))
      _ = ε / 4 := by ring
  have hterm4 : ‖-(∫ t in s..s', partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * xExt t)‖ < ε / 4 := by
    rw [norm_neg]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s')
      (f := fun t ↦ partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * xExt t)
      (C := M2 * ‖x‖) fun t ht ↦ by
      rw [Set.uIoc_of_le hlt.le] at ht
      rw [Real.norm_eq_abs, abs_mul]
      have hx : |xExt t| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
      exact mul_le_mul (hM2 (s, t) ⟨hs.1, ht.1.le, ht.2.trans hs'.2⟩) hx (abs_nonneg _) hM2_nn
    rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hle_int
    calc ‖_‖ ≤ (M2 * ‖x‖) * (s' - s) := hle_int
      _ ≤ ((M1 + M2 + 1) * (‖x‖ + 1)) * (s' - s) := by
          refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hlt.le)
          nlinarith [norm_nonneg x, hM1_nn, hM2_nn]
      _ < ((M1 + M2 + 1) * (‖x‖ + 1)) * (ε / (4 * ((M1 + M2 + 1) * (‖x‖ + 1)))) :=
          mul_lt_mul_of_pos_left hd6 (by positivity)
      _ = ε / 4 := by field_simp
  have hsl : slope DF s s' -
      ((partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩ +
        (∫ t in (0 : ℝ)..s, partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * xExt t) +
        ∫ t in s..1, partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * xExt t) =
      ((s' - s)⁻¹ * (∫ t in (0 : ℝ)..s,
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t) -
        ∫ t in (0 : ℝ)..s, partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * xExt t) +
      ((s' - s)⁻¹ * (∫ t in s'..1,
          (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) -
        ∫ t in s'..1, partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * xExt t) +
      (((s' - s)⁻¹ * (∫ t in s..s',
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t) -
        (partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩) +
        -(∫ t in s..s', partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * xExt t)) := by
    have hi1 : (∫ t in (0 : ℝ)..s, partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) * xExt t) -
          ∫ t in (0 : ℝ)..s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * xExt t =
        ∫ t in (0 : ℝ)..s,
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * xExt t := by
      rw [← intervalIntegral.integral_sub
        ((hcont1_s'.mono (Set.Icc_subset_Icc_right hlt.le)).intervalIntegrable_of_Icc hs.1)
        (hcont1_s.intervalIntegrable_of_Icc hs.1)]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hi2 : (∫ t in s'..1, partialDeriv2D 1 0 κ₂ upperTriangle (s', t) * xExt t) -
          ∫ t in s'..1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * xExt t =
        ∫ t in s'..1,
          (partialDeriv2D 1 0 κ₂ upperTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t := by
      rw [← intervalIntegral.integral_sub (hcont2_s'.intervalIntegrable_of_Icc hs'.2)
        ((hcont2_s.mono (Set.Icc_subset_Icc_left hlt.le)).intervalIntegrable_of_Icc hs'.2)]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hi3 : (∫ t in s..s', partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) * xExt t) -
          ∫ t in s..s', partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * xExt t =
        ∫ t in s..s',
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s', t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * xExt t := by
      rw [← intervalIntegral.integral_sub
        ((hcont1_s'.mono (Set.Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hlt.le)
        ((hcont2_s.mono (Set.Icc_subset_Icc_right hs'.2)).intervalIntegrable_of_Icc hlt.le)]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    dsimp [DF, xExt] at hi1 hi2 hi3 ⊢
    rw [slope_def_field, hDF_s, hDF_s', hsplit_s', hsplit_s, hsplit_G2, ← hi1, ← hi2, ← hi3]
    field_simp
    ring
  rw [hsl]
  calc ‖_‖ ≤ (‖_‖ + ‖_‖) + (‖_‖ + ‖_‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ < (ε / 4 + ε / 4) + (ε / 4 + ε / 4) :=
        add_lt_add (add_lt_add hterm1 hterm2) (add_lt_add hterm3 hterm4)
    _ = ε := by ring

/-- Second-order Leibniz rule for
`F := Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x)` with `2 ≤ α` and
`x ∈ C([0, 1], ℝ)`. -/
theorem hasDerivWithinAt_derivWithin_greenFredholmCLM {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (x : C(Set.Icc (0 : ℝ) 1, ℝ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (derivWithin (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
        (Set.Icc (0 : ℝ) 1))
      ((partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩ +
        (∫ t in (0 : ℝ)..s,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t) +
        ∫ t in s..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t)
      (Set.Icc (0 : ℝ) 1) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨hcont21, hcont22, hcont11, hcont12⟩ := continuousOn_d20_d10 hκ hα
  have hunif21 :
      UniformContinuous (fun p : lowerTriangle ↦ partialDeriv2D 2 0 κ₁ lowerTriangle p.1) :=
    have : CompactSpace lowerTriangle := isCompact_iff_compactSpace.mp isCompact_lowerTriangle
    CompactSpace.uniformContinuous_of_continuous hcont21.domRestrict
  have hunif22 :
      UniformContinuous (fun p : upperTriangle ↦ partialDeriv2D 2 0 κ₂ upperTriangle p.1) :=
    have : CompactSpace upperTriangle := isCompact_iff_compactSpace.mp isCompact_upperTriangle
    CompactSpace.uniformContinuous_of_continuous hcont22.domRestrict
  have hunif11 :
      UniformContinuous (fun p : lowerTriangle ↦ partialDeriv2D 1 0 κ₁ lowerTriangle p.1) :=
    have : CompactSpace lowerTriangle := isCompact_iff_compactSpace.mp isCompact_lowerTriangle
    CompactSpace.uniformContinuous_of_continuous hcont11.domRestrict
  have hunif12 :
      UniformContinuous (fun p : upperTriangle ↦ partialDeriv2D 1 0 κ₂ upperTriangle p.1) :=
    have : CompactSpace upperTriangle := isCompact_iff_compactSpace.mp isCompact_upperTriangle
    CompactSpace.uniformContinuous_of_continuous hcont12.domRestrict
  have hunif_x : UniformContinuous x :=
    have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    CompactSpace.uniformContinuous_of_continuous x.continuous
  obtain ⟨B1, hB1_nn, hB1⟩ :=
    continuousOn_partialDeriv_bounds isCompact_lowerTriangle lowerTriangle_nonempty hcont11
  obtain ⟨B2, hB2_nn, hB2⟩ :=
    continuousOn_partialDeriv_bounds isCompact_upperTriangle upperTriangle_nonempty hcont12
  obtain ⟨M1, hM1_nn, hM1⟩ :=
    continuousOn_partialDeriv_bounds isCompact_lowerTriangle lowerTriangle_nonempty hcont21
  obtain ⟨M2, hM2_nn, hM2⟩ :=
    continuousOn_partialDeriv_bounds isCompact_upperTriangle upperTriangle_nonempty hcont22
  obtain ⟨δ1, hδ1, hb1⟩ :=
    Metric.uniformContinuous_iff.mp hunif21 (ε / (4 * (‖x‖ + 1))) (by positivity)
  obtain ⟨δ2, hδ2, hb2⟩ :=
    Metric.uniformContinuous_iff.mp hunif22 (ε / (4 * (‖x‖ + 1))) (by positivity)
  obtain ⟨δ3, hδ3, hb3⟩ :=
    Metric.uniformContinuous_iff.mp hunif11 (ε / (16 * (‖x‖ + 1))) (by positivity)
  obtain ⟨δ4, hδ4, hb4⟩ :=
    Metric.uniformContinuous_iff.mp hunif12 (ε / (16 * (‖x‖ + 1))) (by positivity)
  obtain ⟨δ5, hδ5, hb5⟩ :=
    Metric.uniformContinuous_iff.mp hunif_x (ε / (8 * (B1 + B2 + 1))) (by positivity)
  let δ6 : ℝ := ε / (4 * ((M1 + M2 + 1) * (‖x‖ + 1)))
  let δ := min (min δ1 δ2) (min (min δ3 δ4) (min δ5 δ6))
  have hδ6 : 0 < δ6 := by positivity
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun s' ⟨hs'Icc, hs'_ne⟩ hs'_dist ↦ ?_⟩
  rw [Real.dist_eq] at hs'_dist
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hs'_ne with hlt | hlt
  · have ha : s - s' < δ := by
      have habs : |s' - s| = s - s' := by
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      linarith
    exact hasDerivWithinAt_derivWithin_greenFredholmCLM_lt hκ hα x hε hs hs'Icc hlt
      hB1_nn hB2_nn hM1_nn hM2_nn hB1 hB2 hM1 hb1 hb2 hb3 hb4 hb5
      (ha.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (ha.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (ha.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      (ha.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      (ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  · have ha : s' - s < δ := by rwa [← abs_of_pos (sub_pos.mpr hlt)]
    exact hasDerivWithinAt_derivWithin_greenFredholmCLM_gt hκ hα x hε hs hs'Icc hlt
      hB1_nn hB2_nn hM1_nn hM2_nn hB1 hB2 hM2 hb1 hb2 hb3 hb4 hb5
      (ha.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (ha.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (ha.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      (ha.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      (ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))

/-- `C^2([0, 1])` regularity of `Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x)` for
`2 ≤ α` and `x ∈ C([0, 1], ℝ)`. -/
theorem contDiffOn_two_greenFredholmCLM {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ContDiffOn ℝ 2 (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
      (Set.Icc (0 : ℝ) 1) := by
  have h2 : (2 : WithTop ℕ∞) = ((1 + 1 : ℕ) : WithTop ℕ∞) := rfl
  rw [h2, contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (uniqueDiffOn_Icc zero_lt_one)]
  refine ⟨contDiffOn_one_greenFredholmCLM hκ (by omega) x, ?_⟩
  rw [iteratedDerivWithin_one, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  refine ⟨fun s hs ↦
      (hasDerivWithinAt_derivWithin_greenFredholmCLM hκ hα x hs).differentiableWithinAt,
    (continuousOn_greenSecondDeriv hκ hα x).congr fun s hs ↦ ?_⟩
  rw [(hasDerivWithinAt_derivWithin_greenFredholmCLM hκ hα x hs).derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)]
  simp only [Set.IccExtend_of_mem zero_le_one _ hs]

/-- Exact second-derivative formula for
`Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x)` within `[0, 1]`. -/
theorem iteratedDerivWithin_two_greenFredholmCLM {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (x : C(Set.Icc (0 : ℝ) 1, ℝ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2
        (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
        (Set.Icc (0 : ℝ) 1) s =
      (partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩ +
        (∫ t in (0 : ℝ)..s,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t) +
        ∫ t in s..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact (hasDerivWithinAt_derivWithin_greenFredholmCLM hκ hα x hs).derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)

/-- Second-derivative norm bound `‖(K x)''‖_∞ ≤ 3 C_1 ‖x‖_∞` for `2 ≤ α` and `x ∈ C([0, 1], ℝ)`. -/
theorem derivSupNormIcc_two_greenFredholmCLM_le {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    derivSupNormIcc 2 (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x)) ≤
      3 * greenConstC1 κ₁ κ₂ * ‖x‖ := by
  refine derivSupNormIcc_le_of_forall fun s hs ↦ ?_
  rw [iteratedDerivWithin_two_greenFredholmCLM hκ hα x hs, ← Real.norm_eq_abs]
  have hjump : ‖(partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩‖ ≤
      2 * greenConstC1 κ₁ κ₂ * ‖x‖ := by
    rw [norm_mul, Real.norm_eq_abs]
    have h1 := abs_partialDeriv2D_lowerTriangle_le_greenConstC1 κ₁ κ₂ hκ.1
      (j := 1) (k := 0) (p := (s, s)) (by norm_num) (by norm_num) (by omega) ⟨hs.1, le_rfl, hs.2⟩
    have h2 := abs_partialDeriv2D_upperTriangle_le_greenConstC1 κ₁ κ₂ hκ.2.1
      (j := 1) (k := 0) (p := (s, s)) (by norm_num) (by norm_num) (by omega) ⟨hs.1, le_rfl, hs.2⟩
    have hdiff : |partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, s)| ≤ 2 * greenConstC1 κ₁ κ₂ :=
      (abs_sub _ _).trans (by linarith)
    exact mul_le_mul hdiff (ContinuousMap.norm_coe_le_norm x ⟨s, hs⟩) (norm_nonneg _)
      (mul_nonneg two_pos.le (greenConstC1_nonneg κ₁ κ₂))
  have hint1 : ‖∫ t in (0 : ℝ)..s,
        partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t‖ ≤
      greenConstC1 κ₁ κ₂ * ‖x‖ * s := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (f := fun t ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t)
      (C := greenConstC1 κ₁ κ₂ * ‖x‖) fun t ht ↦ by
      rw [Set.uIoc_of_le hs.1] at ht
      rw [Real.norm_eq_abs, abs_mul]
      have hx : |Set.IccExtend zero_le_one x t| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
      exact mul_le_mul
        (abs_partialDeriv2D_lowerTriangle_le_greenConstC1 κ₁ κ₂ hκ.1
          (j := 2) (k := 0) (p := (s, t)) (by norm_num) (by norm_num) hα ⟨ht.1.le, ht.2, hs.2⟩)
        hx (abs_nonneg _) (greenConstC1_nonneg κ₁ κ₂)
    rwa [abs_of_nonneg (sub_nonneg.mpr hs.1), sub_zero] at hle
  have hint2 : ‖∫ t in s..1,
        partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t‖ ≤
      greenConstC1 κ₁ κ₂ * ‖x‖ * (1 - s) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := (1 : ℝ))
      (f := fun t ↦ partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t)
      (C := greenConstC1 κ₁ κ₂ * ‖x‖) fun t ht ↦ by
      rw [Set.uIoc_of_le hs.2] at ht
      rw [Real.norm_eq_abs, abs_mul]
      have hx : |Set.IccExtend zero_le_one x t| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
      exact mul_le_mul
        (abs_partialDeriv2D_upperTriangle_le_greenConstC1 κ₁ κ₂ hκ.2.1
          (j := 2) (k := 0) (p := (s, t)) (by norm_num) (by norm_num) hα ⟨hs.1, ht.1.le, ht.2⟩)
        hx (abs_nonneg _) (greenConstC1_nonneg κ₁ κ₂)
    rwa [abs_of_nonneg (sub_nonneg.mpr hs.2)] at hle
  calc ‖(partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩ +
        (∫ t in (0 : ℝ)..s,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t) +
        ∫ t in s..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t‖
      ≤ ‖(partialDeriv2D 1 0 κ₁ lowerTriangle (s, s) -
          partialDeriv2D 1 0 κ₂ upperTriangle (s, s)) * x ⟨s, hs⟩‖ +
        (‖∫ t in (0 : ℝ)..s,
          partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t‖ +
        ‖∫ t in s..1,
          partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t‖) := by
        rw [add_assoc]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 2 * greenConstC1 κ₁ κ₂ * ‖x‖ +
        (greenConstC1 κ₁ κ₂ * ‖x‖ * s + greenConstC1 κ₁ κ₂ * ‖x‖ * (1 - s)) :=
      add_le_add hjump (add_le_add hint1 hint2)
    _ = 3 * greenConstC1 κ₁ κ₂ * ‖x‖ := by ring

/-- `C^2([0, 1])` norm bound `‖K x‖_{2, ∞} ≤ max 1 (3 C_1) ‖x‖_∞` for `2 ≤ α` and
`x ∈ C([0, 1], ℝ)`. -/
theorem cNormIcc_two_greenFredholmCLM_le {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    cNormIcc 2 (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x)) ≤
      max 1 (3 * greenConstC1 κ₁ κ₂) * ‖x‖ := by
  refine cNormIcc_le_of_forall fun i hi ↦ ?_
  have hC1 : 0 ≤ greenConstC1 κ₁ κ₂ := greenConstC1_nonneg κ₁ κ₂
  interval_cases i
  · rw [derivSupNormIcc_zero_iccExtend]
    have hop : ‖greenFredholmCLM κ₁ κ₂ hκ.of_ge x‖ ≤ greenConstC1 κ₁ κ₂ * ‖x‖ := by
      refine (ContinuousMap.norm_le _ (mul_nonneg hC1 (norm_nonneg x))).mpr fun s ↦ ?_
      rw [greenFredholmCLM_apply_eq_split hκ.of_ge x s.2]
      have h1 : ‖∫ t in (0 : ℝ)..s.1, κ₁ (s.1, t) * Set.IccExtend zero_le_one x t‖ ≤
          greenConstC1 κ₁ κ₂ * ‖x‖ * s.1 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s.1)
          (f := fun t ↦ κ₁ (s.1, t) * Set.IccExtend zero_le_one x t)
          (C := greenConstC1 κ₁ κ₂ * ‖x‖) fun t ht ↦ by
          rw [Set.uIoc_of_le s.2.1] at ht
          rw [Real.norm_eq_abs, abs_mul]
          have hk := abs_partialDeriv2D_lowerTriangle_le_greenConstC1 κ₁ κ₂ hκ.1
            (j := 0) (k := 0) (p := (s.1, t)) (by norm_num) (by norm_num) (Nat.zero_le α)
            ⟨ht.1.le, ht.2, s.2.2⟩
          rw [partialDeriv2D_zero_zero] at hk
          have hx : |Set.IccExtend zero_le_one x t| ≤ ‖x‖ := by
            rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
          exact mul_le_mul hk hx (abs_nonneg _) hC1
        rwa [abs_of_nonneg (sub_nonneg.mpr s.2.1), sub_zero] at hle
      have h2 : ‖∫ t in s.1..1, κ₂ (s.1, t) * Set.IccExtend zero_le_one x t‖ ≤
          greenConstC1 κ₁ κ₂ * ‖x‖ * (1 - s.1) := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := s.1) (b := (1 : ℝ))
          (f := fun t ↦ κ₂ (s.1, t) * Set.IccExtend zero_le_one x t)
          (C := greenConstC1 κ₁ κ₂ * ‖x‖) fun t ht ↦ by
          rw [Set.uIoc_of_le s.2.2] at ht
          rw [Real.norm_eq_abs, abs_mul]
          have hk := abs_partialDeriv2D_upperTriangle_le_greenConstC1 κ₁ κ₂ hκ.2.1
            (j := 0) (k := 0) (p := (s.1, t)) (by norm_num) (by norm_num) (Nat.zero_le α)
            ⟨s.2.1, ht.1.le, ht.2⟩
          rw [partialDeriv2D_zero_zero] at hk
          have hx : |Set.IccExtend zero_le_one x t| ≤ ‖x‖ := by
            rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm x _
          exact mul_le_mul hk hx (abs_nonneg _) hC1
        rwa [abs_of_nonneg (sub_nonneg.mpr s.2.2)] at hle
      calc ‖(∫ t in (0 : ℝ)..s.1, κ₁ (s.1, t) * Set.IccExtend zero_le_one x t) +
            ∫ t in s.1..1, κ₂ (s.1, t) * Set.IccExtend zero_le_one x t‖
          ≤ ‖∫ t in (0 : ℝ)..s.1, κ₁ (s.1, t) * Set.IccExtend zero_le_one x t‖ +
              ‖∫ t in s.1..1, κ₂ (s.1, t) * Set.IccExtend zero_le_one x t‖ := norm_add_le _ _
        _ ≤ greenConstC1 κ₁ κ₂ * ‖x‖ * s.1 + greenConstC1 κ₁ κ₂ * ‖x‖ * (1 - s.1) :=
            add_le_add h1 h2
        _ = greenConstC1 κ₁ κ₂ * ‖x‖ := by ring
    exact hop.trans <| mul_le_mul_of_nonneg_right
      ((by linarith : greenConstC1 κ₁ κ₂ ≤ 3 * greenConstC1 κ₁ κ₂).trans (le_max_right _ _))
      (norm_nonneg x)
  · exact (derivSupNormIcc_one_greenFredholmCLM_le hκ (by omega) x).trans <|
      mul_le_mul_of_nonneg_right
        ((by linarith : greenConstC1 κ₁ κ₂ ≤ 3 * greenConstC1 κ₁ κ₂).trans (le_max_right _ _))
        (norm_nonneg x)
  · exact (derivSupNormIcc_two_greenFredholmCLM_le hκ hα x).trans <|
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)

end Papers.arxiv_2406_12343
