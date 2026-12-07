module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v2,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12343.GreenFredholm

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# First-Order Leibniz $C^1$ Regularity for Green's Function Integral Operators

This module establishes the first-order Leibniz differentiation rule and $C^1$ norm estimates
(`Eq: 3`) for the Fredholm integral operators defined in `Papers.arxiv_2406_12343.GreenFredholm`:

1. **First-order differentiability (`1 ≤ α`)**:
   `Papers.arxiv_2406_12343.hasDerivWithinAt_greenFredholmFromLpCLM`,
   `Papers.arxiv_2406_12343.contDiffOn_one_greenFredholmFromLpCLM`, and
   `Papers.arxiv_2406_12343.derivWithin_greenFredholmFromLpCLM`, together with their
   specializations
   `Papers.arxiv_2406_12343.contDiffOn_one_greenFredholmCLM` and
   `Papers.arxiv_2406_12343.derivWithin_greenFredholmCLM`.
2. **$C^1$ norm estimates (`Eq: 3`)**:
   `Papers.arxiv_2406_12343.derivSupNormIcc_one_greenFredholmFromLpCLM_le`
   ($\lVert (K y)' \rVert_\infty \le C_1 \lVert y \rVert_\infty$) and
   `Papers.arxiv_2406_12343.derivSupNormIcc_one_greenFredholmCLM_le`
   ($\lVert (K x)' \rVert_\infty \le C_1 \lVert x \rVert_\infty$).

## Main declarations

* `Papers.arxiv_2406_12343.hasDerivWithinAt_greenFredholmFromLpCLM`,
  `Papers.arxiv_2406_12343.contDiffOn_one_greenFredholmFromLpCLM`,
  `Papers.arxiv_2406_12343.derivWithin_greenFredholmFromLpCLM`,
  `Papers.arxiv_2406_12343.contDiffOn_one_greenFredholmCLM`,
  `Papers.arxiv_2406_12343.derivWithin_greenFredholmCLM`.
* `Papers.arxiv_2406_12343.derivSupNormIcc_one_greenFredholmFromLpCLM_le`,
  `Papers.arxiv_2406_12343.derivSupNormIcc_one_greenFredholmCLM_le`.

## Source correspondence

* Section 2: $C^1([0, 1])$ Leibniz differentiation of $K x$ for Green's function
  type kernels and the bound $\lVert (K x)' \rVert_\infty \le C_1 \lVert x \rVert_\infty$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2406_12343


/-! ### 1. First-order kernel derivative helpers -/

/-- Integrability on `[0, s]` of `t ↦ ∂_1 κ₁ (s, t) * y t` for `1 ≤ α`. -/
theorem integrableOn_partialDeriv2D_lower_mul {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun t ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t)
      (Set.Icc (0 : ℝ) s) volume := by
  have hcont : ContinuousOn (fun t ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s, t))
      (Set.Icc (0 : ℝ) s) :=
    (continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle hα).comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨ht.1, ht.2, hs.2⟩
  exact IntegrableOn.continuousOn_mul hcont ((integrableOn_icc_of_memLp y).mono_set
    fun t (ht : t ∈ Set.Icc (0 : ℝ) s) ↦ ⟨ht.1, ht.2.trans hs.2⟩) isCompact_Icc

/-- Integrability on `[s, 1]` of `t ↦ ∂_1 κ₂ (s, t) * y t` for `1 ≤ α`. -/
theorem integrableOn_partialDeriv2D_upper_mul {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun t ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t)
      (Set.Icc s 1) volume := by
  have hcont : ContinuousOn (fun t ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s, t))
      (Set.Icc s 1) :=
    (continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle hα).comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hs.1, ht.1, ht.2⟩
  exact IntegrableOn.continuousOn_mul hcont ((integrableOn_icc_of_memLp y).mono_set
    fun t (ht : t ∈ Set.Icc s 1) ↦ ⟨hs.1.trans ht.1, ht.2⟩) isCompact_Icc

/-- Uniform bound on a compact nonempty set `Ω` for `partialDeriv2D j 0 g Ω`. -/
theorem continuousOn_partialDeriv_bounds {j : ℕ} {g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩc : IsCompact Ω) (hΩn : Ω.Nonempty) (hcont : ContinuousOn (partialDeriv2D j 0 g Ω) Ω) :
    ∃ B ≥ 0, ∀ p ∈ Ω, |partialDeriv2D j 0 g Ω p| ≤ B := by
  obtain ⟨p₀, _, hp_max⟩ := hΩc.exists_isMaxOn hΩn hcont.abs
  exact ⟨|partialDeriv2D j 0 g Ω p₀|, abs_nonneg _, fun p hp ↦ hp_max hp⟩

private lemma continuousOn_greenDeriv_lp {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ContinuousOn
      (fun s : ℝ ↦ (∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) +
        ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t)
      (Set.Icc (0 : ℝ) 1) := by
  have hcont1 : ContinuousOn (partialDeriv2D 1 0 κ₁ lowerTriangle) lowerTriangle :=
    continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle hα
  have hcont2 : ContinuousOn (partialDeriv2D 1 0 κ₂ upperTriangle) upperTriangle :=
    continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle hα
  have hunif1 :
      UniformContinuous (fun p : lowerTriangle ↦ partialDeriv2D 1 0 κ₁ lowerTriangle p.1) :=
    have : CompactSpace lowerTriangle := isCompact_iff_compactSpace.mp isCompact_lowerTriangle
    CompactSpace.uniformContinuous_of_continuous hcont1.domRestrict
  have hunif2 :
      UniformContinuous (fun p : upperTriangle ↦ partialDeriv2D 1 0 κ₂ upperTriangle p.1) :=
    have : CompactSpace upperTriangle := isCompact_iff_compactSpace.mp isCompact_upperTriangle
    CompactSpace.uniformContinuous_of_continuous hcont2.domRestrict
  obtain ⟨B1, hB1_nn, hB1⟩ :=
    continuousOn_partialDeriv_bounds isCompact_lowerTriangle lowerTriangle_nonempty hcont1
  obtain ⟨B2, hB2_nn, hB2⟩ :=
    continuousOn_partialDeriv_bounds isCompact_upperTriangle upperTriangle_nonempty hcont2
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨δ1, hδ1, hb1⟩ :=
    Metric.uniformContinuous_iff.mp hunif1 (ε / (3 * (‖y‖ + 1))) (by positivity)
  obtain ⟨δ2, hδ2, hb2⟩ :=
    Metric.uniformContinuous_iff.mp hunif2 (ε / (3 * (‖y‖ + 1))) (by positivity)
  let δ := min (min δ1 δ2) (ε / (3 * ((B1 + B2 + 1) * (‖y‖ + 1))))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  wlog hle : s₀ ≤ s generalizing s₀ s
  · rw [abs_sub_comm]; exact this s hs s₀ hs₀ (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  have hint1_s := integrableOn_partialDeriv2D_lower_mul hκ hα y hs
  have hint1_s₀ := integrableOn_partialDeriv2D_lower_mul hκ hα y hs₀
  have hint2_s := integrableOn_partialDeriv2D_upper_mul hκ hα y hs
  have hint2_s₀ := integrableOn_partialDeriv2D_upper_mul hκ hα y hs₀
  have hsplit1 := split_setIntegral_Icc_left hs₀.1 hle hint1_s
  have hsplit2 := split_setIntegral_Icc_left hle hs.2 hint2_s₀
  have hdiff_eq :
      ((∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) +
        ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t) -
      ((∫ t in Set.Icc (0 : ℝ) s₀, partialDeriv2D 1 0 κ₁ lowerTriangle (s₀, t) * y t) +
        ∫ t in Set.Icc s₀ 1, partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t) * y t) =
      ((∫ t in Set.Icc (0 : ℝ) s₀,
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s₀, t)) * y t) +
        ∫ t in Set.Icc s 1,
          (partialDeriv2D 1 0 κ₂ upperTriangle (s, t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t)) * y t) +
      ((∫ t in Set.Icc s₀ s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) -
        ∫ t in Set.Icc s₀ s, partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t) * y t) := by
    have hsub1 : (∫ t in Set.Icc (0 : ℝ) s₀, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) -
          ∫ t in Set.Icc (0 : ℝ) s₀, partialDeriv2D 1 0 κ₁ lowerTriangle (s₀, t) * y t =
        ∫ t in Set.Icc (0 : ℝ) s₀,
          (partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s₀, t)) * y t := by
      rw [← integral_sub (hint1_s.mono_set (Set.Icc_subset_Icc_right hle)).integrable
        hint1_s₀.integrable]
      refine setIntegral_congr_ae measurableSet_Icc (ae_of_all _ fun t _ ↦ by ring)
    have hsub2 : (∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t) -
          ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t) * y t =
        ∫ t in Set.Icc s 1,
          (partialDeriv2D 1 0 κ₂ upperTriangle (s, t) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t)) * y t := by
      rw [← integral_sub hint2_s.integrable
        (hint2_s₀.mono_set (Set.Icc_subset_Icc_left hle)).integrable]
      refine setIntegral_congr_ae measurableSet_Icc (ae_of_all _ fun t _ ↦ by ring)
    rw [hsplit1, hsplit2]
    linear_combination hsub1 + hsub2
  have hbnd1 : ‖∫ t in Set.Icc (0 : ℝ) s₀,
      (partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) -
        partialDeriv2D 1 0 κ₁ lowerTriangle (s₀, t)) * y t‖ < ε / 3 := by
    have hle_int := norm_setIntegral_Icc_le_of_ae_lp_le hs₀.1 le_rfl hs₀.2 y
      (f := fun t ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) -
        partialDeriv2D 1 0 κ₁ lowerTriangle (s₀, t))
      (fun t ht ↦ by
        have hd_sub : dist (⟨(s, t), ⟨ht.1, ht.2.trans hle, hs.2⟩⟩ : lowerTriangle)
            ⟨(s₀, t), ⟨ht.1, ht.2, hs₀.2⟩⟩ < δ1 := by
          have h1 : dist (s, t) (s₀, t) < δ1 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          exact h1
        simpa [Real.dist_eq] using (hb1 hd_sub).le)
      (by positivity)
    rw [sub_zero] at hle_int
    calc ‖_‖ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * s₀ := hle_int
      _ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * 1 := mul_le_mul_of_nonneg_left hs₀.2 (by positivity)
      _ = (ε / 3) * (‖y‖ / (‖y‖ + 1)) := by field_simp
      _ < (ε / 3) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
          (by positivity)
      _ = ε / 3 := mul_one _
  have hbnd2 : ‖∫ t in Set.Icc s 1,
      (partialDeriv2D 1 0 κ₂ upperTriangle (s, t) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t)) * y t‖ < ε / 3 := by
    have hle_int := norm_setIntegral_Icc_le_of_ae_lp_le hs.2 hs.1 le_rfl y
      (f := fun t ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s, t) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t))
      (fun t ht ↦ by
        have hd_sub : dist (⟨(s, t), ⟨hs.1, ht.1, ht.2⟩⟩ : upperTriangle)
            ⟨(s₀, t), ⟨hs₀.1, hle.trans ht.1, ht.2⟩⟩ < δ2 := by
          have h1 : dist (s, t) (s₀, t) < δ2 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            exact hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
          exact h1
        simpa [Real.dist_eq] using (hb2 hd_sub).le)
      (by positivity)
    have h1s : 1 - s ≤ 1 := by linarith [hs.1]
    calc ‖_‖ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * (1 - s) := hle_int
      _ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * 1 := mul_le_mul_of_nonneg_left h1s (by positivity)
      _ = (ε / 3) * (‖y‖ / (‖y‖ + 1)) := by field_simp
      _ < (ε / 3) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
          (by positivity)
      _ = ε / 3 := mul_one _
  have hbnd3a := norm_setIntegral_Icc_le_of_ae_lp_le hle hs₀.1 hs.2 y
    (f := fun t ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s, t))
    (fun t ht ↦ hB1 (s, t) ⟨hs₀.1.trans ht.1, ht.2, hs.2⟩) hB1_nn
  have hbnd3b := norm_setIntegral_Icc_le_of_ae_lp_le hle hs₀.1 hs.2 y
    (f := fun t ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t))
    (fun t ht ↦ hB2 (s₀, t) ⟨hs₀.1, ht.1, ht.2.trans hs.2⟩) hB2_nn
  have hs0_s_lt : s - s₀ < ε / (3 * ((B1 + B2 + 1) * (‖y‖ + 1))) := by
    have ha : |s - s₀| = s - s₀ := abs_of_nonneg (sub_nonneg.mpr hle)
    rw [← ha]; exact hdist.trans_le (min_le_right _ _)
  have hbnd3 : ‖(∫ t in Set.Icc s₀ s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) -
      ∫ t in Set.Icc s₀ s, partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t) * y t‖ < ε / 3 := by
    calc ‖(∫ t in Set.Icc s₀ s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) -
          ∫ t in Set.Icc s₀ s, partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t) * y t‖
        ≤ ‖∫ t in Set.Icc s₀ s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t‖ +
            ‖∫ t in Set.Icc s₀ s, partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t) * y t‖ :=
          norm_sub_le _ _
      _ ≤ B1 * ‖y‖ * (s - s₀) + B2 * ‖y‖ * (s - s₀) := add_le_add hbnd3a hbnd3b
      _ ≤ (B1 + B2 + 1) * (‖y‖ + 1) * (s - s₀) := by
          have hlin : B1 * ‖y‖ + B2 * ‖y‖ ≤ (B1 + B2 + 1) * (‖y‖ + 1) := by
            nlinarith [norm_nonneg y, hB1_nn, hB2_nn]
          calc B1 * ‖y‖ * (s - s₀) + B2 * ‖y‖ * (s - s₀)
              = (B1 * ‖y‖ + B2 * ‖y‖) * (s - s₀) := by ring
            _ ≤ (B1 + B2 + 1) * (‖y‖ + 1) * (s - s₀) :=
                mul_le_mul_of_nonneg_right hlin (sub_nonneg.mpr hle)
      _ < ((B1 + B2 + 1) * (‖y‖ + 1)) * (ε / (3 * ((B1 + B2 + 1) * (‖y‖ + 1)))) :=
          mul_lt_mul_of_pos_left hs0_s_lt (by positivity)
      _ = ε / 3 := by field_simp
  rw [hdiff_eq, ← Real.norm_eq_abs]
  calc ‖_‖ ≤ (‖∫ t in Set.Icc (0 : ℝ) s₀,
            (partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) -
              partialDeriv2D 1 0 κ₁ lowerTriangle (s₀, t)) * y t‖ +
          ‖∫ t in Set.Icc s 1,
            (partialDeriv2D 1 0 κ₂ upperTriangle (s, t) -
              partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t)) * y t‖) +
        ‖(∫ t in Set.Icc s₀ s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) -
          ∫ t in Set.Icc s₀ s, partialDeriv2D 1 0 κ₂ upperTriangle (s₀, t) * y t‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add (add_lt_add hbnd1 hbnd2) hbnd3
    _ = ε := by ring

private lemma mvt_lowerTriangle_fst {α : ℕ} {κ₁ : ℝ × ℝ → ℝ}
    (hκ₁ : ContDiffOn ℝ α κ₁ lowerTriangle) (hα : 1 ≤ α) {t s₁ s₂ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Set.Icc t 1) (hs₂ : s₂ ∈ Set.Icc t 1)
    (hlt : s₁ < s₂) :
    ∃ ξ ∈ Set.Ioo s₁ s₂,
      κ₁ (s₂, t) - κ₁ (s₁, t) =
        partialDeriv2D 1 0 κ₁ lowerTriangle (ξ, t) * (s₂ - s₁) := by
  let φ : ℝ → ℝ := fun u ↦ κ₁ (u, t)
  have hcont : ContinuousOn φ (Set.Icc s₁ s₂) :=
    hκ₁.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun u hu ↦ ⟨ht.1, hs₁.1.trans hu.1, hu.2.trans hs₂.2⟩
  have hderiv : ∀ u ∈ Set.Ioo s₁ s₂,
      HasDerivAt φ (partialDeriv2D 1 0 κ₁ lowerTriangle (u, t)) u := fun u hu ↦ by
    have hdw := hasDerivWithinAt_partialDeriv2D_lowerTriangle_fst hκ₁ (j := 0) (k := 0) hα ht
      ⟨hs₁.1.trans hu.1.le, hu.2.le.trans hs₂.2⟩
    have hnhds : Set.Icc t 1 ∈ 𝓝 u :=
      Icc_mem_nhds (hs₁.1.trans_lt hu.1) (hu.2.trans_le hs₂.2)
    simpa [φ] using hdw.hasDerivAt hnhds
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun u ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (u, t)) hlt hcont hderiv
  exact ⟨ξ, hξ, by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩

private lemma mvt_upperTriangle_fst {α : ℕ} {κ₂ : ℝ × ℝ → ℝ}
    (hκ₂ : ContDiffOn ℝ α κ₂ upperTriangle) (hα : 1 ≤ α) {t s₁ s₂ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) t) (hs₂ : s₂ ∈ Set.Icc (0 : ℝ) t)
    (hlt : s₁ < s₂) :
    ∃ ξ ∈ Set.Ioo s₁ s₂,
      κ₂ (s₂, t) - κ₂ (s₁, t) =
        partialDeriv2D 1 0 κ₂ upperTriangle (ξ, t) * (s₂ - s₁) := by
  let φ : ℝ → ℝ := fun u ↦ κ₂ (u, t)
  have hcont : ContinuousOn φ (Set.Icc s₁ s₂) :=
    hκ₂.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun u hu ↦ ⟨hs₁.1.trans hu.1, hu.2.trans hs₂.2, ht.2⟩
  have hderiv : ∀ u ∈ Set.Ioo s₁ s₂,
      HasDerivAt φ (partialDeriv2D 1 0 κ₂ upperTriangle (u, t)) u := fun u hu ↦ by
    have hdw := hasDerivWithinAt_partialDeriv2D_upperTriangle_fst hκ₂ (j := 0) (k := 0) hα ht
      ⟨hs₁.1.trans hu.1.le, hu.2.le.trans hs₂.2⟩
    have hnhds : Set.Icc (0 : ℝ) t ∈ 𝓝 u :=
      Icc_mem_nhds (hs₁.1.trans_lt hu.1) (hu.2.trans_le hs₂.2)
    simpa [φ] using hdw.hasDerivAt hnhds
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun u ↦ partialDeriv2D 1 0 κ₂ upperTriangle (u, t)) hlt hcont hderiv
  exact ⟨ξ, hξ, by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩

private lemma hasDerivWithinAt_greenFredholmFromLpCLM_lt {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {s s' ε : ℝ} (hε : 0 < ε) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hlt : s' < s) {B1 B2 δ1 δ2 : ℝ} (hB1_nn : 0 ≤ B1) (hB2_nn : 0 ≤ B2)
    (hB1 : ∀ p ∈ lowerTriangle, |partialDeriv2D 1 0 κ₁ lowerTriangle p| ≤ B1)
    (hB2 : ∀ p ∈ upperTriangle, |partialDeriv2D 1 0 κ₂ upperTriangle p| ≤ B2)
    (hb1 : ∀ ⦃a b : lowerTriangle⦄, dist a b < δ1 →
      dist (partialDeriv2D 1 0 κ₁ lowerTriangle a.1)
        (partialDeriv2D 1 0 κ₁ lowerTriangle b.1) < ε / (3 * (‖y‖ + 1)))
    (hb2 : ∀ ⦃a b : upperTriangle⦄, dist a b < δ2 →
      dist (partialDeriv2D 1 0 κ₂ upperTriangle a.1)
        (partialDeriv2D 1 0 κ₂ upperTriangle b.1) < ε / (3 * (‖y‖ + 1)))
    (hdist1 : s - s' < δ1) (hdist2 : s - s' < δ2)
    (hdist3 : s - s' < ε / (3 * ((2 * B1 + 2 * B2 + 1) * (‖y‖ + 1)))) :
    ‖slope (Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y)) s s' -
      ((∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) +
        ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t)‖ < ε := by
  let F := Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y)
  have hF_s : F s = (∫ t in Set.Icc (0 : ℝ) s, κ₁ (s, t) * y t) +
      ∫ t in Set.Icc s 1, κ₂ (s, t) * y t := by
    dsimp [F]; rw [Set.IccExtend_of_mem zero_le_one _ hs]
    exact greenFredholmFromLpCLM_apply_eq_split hκ.of_ge y hs
  have hF_s' : F s' = (∫ t in Set.Icc (0 : ℝ) s', κ₁ (s', t) * y t) +
      ∫ t in Set.Icc s' 1, κ₂ (s', t) * y t := by
    dsimp [F]; rw [Set.IccExtend_of_mem zero_le_one _ hs']
    exact greenFredholmFromLpCLM_apply_eq_split hκ.of_ge y hs'
  have hint1_s : IntegrableOn (fun t ↦ κ₁ (s, t) * y t) (Set.Icc 0 s) volume :=
    IntegrableOn.continuousOn_mul
      (hκ.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s) ↦ ⟨ht.1, ht.2, hs.2⟩)
      ((integrableOn_icc_of_memLp y).mono_set
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s) ↦ ⟨ht.1, ht.2.trans hs.2⟩) isCompact_Icc
  have hint2_s : IntegrableOn (fun t ↦ κ₂ (s, t) * y t) (Set.Icc s 1) volume :=
    IntegrableOn.continuousOn_mul
      (hκ.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc s 1) ↦ ⟨hs.1, ht.1, ht.2⟩)
      ((integrableOn_icc_of_memLp y).mono_set
        fun t (ht : t ∈ Set.Icc s 1) ↦ ⟨hs.1.trans ht.1, ht.2⟩) isCompact_Icc
  have hint1_s' : IntegrableOn (fun t ↦ κ₁ (s', t) * y t) (Set.Icc 0 s') volume :=
    IntegrableOn.continuousOn_mul
      (hκ.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s') ↦ ⟨ht.1, ht.2, hs'.2⟩)
      ((integrableOn_icc_of_memLp y).mono_set
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s') ↦ ⟨ht.1, ht.2.trans hs'.2⟩) isCompact_Icc
  have hint2_s' : IntegrableOn (fun t ↦ κ₂ (s', t) * y t) (Set.Icc s' 1) volume :=
    IntegrableOn.continuousOn_mul
      (hκ.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc s' 1) ↦ ⟨hs'.1, ht.1, ht.2⟩)
      ((integrableOn_icc_of_memLp y).mono_set
        fun t (ht : t ∈ Set.Icc s' 1) ↦ ⟨hs'.1.trans ht.1, ht.2⟩) isCompact_Icc
  have hintG1 := integrableOn_partialDeriv2D_lower_mul hκ hα y hs
  have hsplit_s := split_setIntegral_Icc_left hs'.1 hlt.le hint1_s
  have hsplit_s' := split_setIntegral_Icc_left hlt.le hs.2 hint2_s'
  have hsplit_G1 := split_setIntegral_Icc_left hs'.1 hlt.le hintG1
  have hne : s' - s ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hsl : slope F s s' -
      ((∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) +
        ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t) =
      ((s' - s)⁻¹ * ((∫ t in Set.Icc (0 : ℝ) s', κ₁ (s', t) * y t) -
          ∫ t in Set.Icc (0 : ℝ) s', κ₁ (s, t) * y t) -
        ∫ t in Set.Icc (0 : ℝ) s', partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) +
      ((s' - s)⁻¹ * ((∫ t in Set.Icc s 1, κ₂ (s', t) * y t) -
          ∫ t in Set.Icc s 1, κ₂ (s, t) * y t) -
        ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t) +
      ((s' - s)⁻¹ * ((∫ t in Set.Icc s' s, κ₂ (s', t) * y t) -
          ∫ t in Set.Icc s' s, κ₁ (s, t) * y t) -
        ∫ t in Set.Icc s' s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) := by
    rw [slope_def_field, hF_s, hF_s', hsplit_s, hsplit_s', hsplit_G1]
    field_simp
    ring
  have hbnd1 : ‖(s' - s)⁻¹ * ((∫ t in Set.Icc (0 : ℝ) s', κ₁ (s', t) * y t) -
        ∫ t in Set.Icc (0 : ℝ) s', κ₁ (s, t) * y t) -
      ∫ t in Set.Icc (0 : ℝ) s', partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t‖ < ε / 3 := by
    have hrew : (s' - s)⁻¹ * ((∫ t in Set.Icc (0 : ℝ) s', κ₁ (s', t) * y t) -
          ∫ t in Set.Icc (0 : ℝ) s', κ₁ (s, t) * y t) -
        ∫ t in Set.Icc (0 : ℝ) s', partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t =
        ∫ t in Set.Icc (0 : ℝ) s',
          ((s' - s)⁻¹ * (κ₁ (s', t) - κ₁ (s, t)) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * y t := by
      have hsub := integral_sub hint1_s'.integrable
        (hint1_s.mono_set (Set.Icc_subset_Icc_right hlt.le)).integrable
      have hsmul := integral_const_mul (μ := volume.restrict (Set.Icc (0 : ℝ) s')) (s' - s)⁻¹
        (fun t ↦ κ₁ (s', t) * y t - κ₁ (s, t) * y t)
      have hsub2 := integral_sub
        (f := fun t ↦ (s' - s)⁻¹ * (κ₁ (s', t) * y t - κ₁ (s, t) * y t))
        (g := fun t ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t)
        ((hint1_s'.sub (hint1_s.mono_set (Set.Icc_subset_Icc_right hlt.le))).const_mul (s' - s)⁻¹)
        (hintG1.mono_set (Set.Icc_subset_Icc_right hlt.le)).integrable
      rw [← hsub, ← hsmul, ← hsub2]
      refine setIntegral_congr_ae measurableSet_Icc (ae_of_all _ fun t _ ↦ by ring)
    rw [hrew]
    have hle_int := norm_setIntegral_Icc_le_of_ae_lp_le hs'.1 le_rfl hs'.2 y
      (f := fun t ↦ (s' - s)⁻¹ * (κ₁ (s', t) - κ₁ (s, t)) -
        partialDeriv2D 1 0 κ₁ lowerTriangle (s, t))
      (fun t ht ↦ by
        obtain ⟨ξ, hξ, hmvt⟩ := mvt_lowerTriangle_fst hκ.1 hα ⟨ht.1, ht.2.trans hs'.2⟩
          ⟨ht.2, hs'.2⟩ ⟨ht.2.trans hlt.le, hs.2⟩ hlt
        have hslope_eq : (s' - s)⁻¹ * (κ₁ (s', t) - κ₁ (s, t)) =
            partialDeriv2D 1 0 κ₁ lowerTriangle (ξ, t) := by
          have : κ₁ (s', t) - κ₁ (s, t) = -(κ₁ (s, t) - κ₁ (s', t)) := by ring
          rw [this, hmvt]; field_simp; ring
        rw [hslope_eq]
        have hd_sub :
            dist (⟨(ξ, t), ⟨ht.1, ht.2.trans hξ.1.le, hξ.2.le.trans hs.2⟩⟩ : lowerTriangle)
              ⟨(s, t), ⟨ht.1, ht.2.trans hlt.le, hs.2⟩⟩ < δ1 := by
          have h1 : dist (ξ, t) (s, t) < δ1 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
              abs_of_neg (sub_neg.mpr hξ.2)]
            linarith [hξ.1]
          exact h1
        simpa [Real.dist_eq] using (hb1 hd_sub).le)
      (by positivity)
    rw [sub_zero] at hle_int
    calc ‖_‖ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * s' := hle_int
      _ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * 1 := mul_le_mul_of_nonneg_left hs'.2 (by positivity)
      _ = (ε / 3) * (‖y‖ / (‖y‖ + 1)) := by field_simp
      _ < (ε / 3) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
          (by positivity)
      _ = ε / 3 := mul_one _
  have hbnd2 : ‖(s' - s)⁻¹ * ((∫ t in Set.Icc s 1, κ₂ (s', t) * y t) -
        ∫ t in Set.Icc s 1, κ₂ (s, t) * y t) -
      ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t‖ < ε / 3 := by
    have hintG2 := integrableOn_partialDeriv2D_upper_mul hκ hα y hs
    have hrew : (s' - s)⁻¹ * ((∫ t in Set.Icc s 1, κ₂ (s', t) * y t) -
          ∫ t in Set.Icc s 1, κ₂ (s, t) * y t) -
        ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t =
        ∫ t in Set.Icc s 1,
          ((s' - s)⁻¹ * (κ₂ (s', t) - κ₂ (s, t)) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * y t := by
      have hsub := integral_sub
        (hint2_s'.mono_set (Set.Icc_subset_Icc_left hlt.le)).integrable hint2_s.integrable
      have hsmul := integral_const_mul (μ := volume.restrict (Set.Icc s 1)) (s' - s)⁻¹
        (fun t ↦ κ₂ (s', t) * y t - κ₂ (s, t) * y t)
      have hsub2 := integral_sub
        (f := fun t ↦ (s' - s)⁻¹ * (κ₂ (s', t) * y t - κ₂ (s, t) * y t))
        (g := fun t ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t)
        (((hint2_s'.mono_set (Set.Icc_subset_Icc_left hlt.le)).sub hint2_s).const_mul (s' - s)⁻¹)
        hintG2.integrable
      rw [← hsub, ← hsmul, ← hsub2]
      refine setIntegral_congr_ae measurableSet_Icc (ae_of_all _ fun t _ ↦ by ring)
    rw [hrew]
    have hle_int := norm_setIntegral_Icc_le_of_ae_lp_le hs.2 hs.1 le_rfl y
      (f := fun t ↦ (s' - s)⁻¹ * (κ₂ (s', t) - κ₂ (s, t)) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, t))
      (fun t ht ↦ by
        obtain ⟨ξ, hξ, hmvt⟩ := mvt_upperTriangle_fst hκ.2.1 hα ⟨hs.1.trans ht.1, ht.2⟩
          ⟨hs'.1, hlt.le.trans ht.1⟩ ⟨hs.1, ht.1⟩ hlt
        have hslope_eq : (s' - s)⁻¹ * (κ₂ (s', t) - κ₂ (s, t)) =
            partialDeriv2D 1 0 κ₂ upperTriangle (ξ, t) := by
          have : κ₂ (s', t) - κ₂ (s, t) = -(κ₂ (s, t) - κ₂ (s', t)) := by ring
          rw [this, hmvt]; field_simp; ring
        rw [hslope_eq]
        have hd_sub :
            dist (⟨(ξ, t), ⟨hs'.1.trans hξ.1.le, hξ.2.le.trans ht.1, ht.2⟩⟩ : upperTriangle)
              ⟨(s, t), ⟨hs.1, ht.1, ht.2⟩⟩ < δ2 := by
          have h1 : dist (ξ, t) (s, t) < δ2 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
              abs_of_neg (sub_neg.mpr hξ.2)]
            linarith [hξ.1]
          exact h1
        simpa [Real.dist_eq] using (hb2 hd_sub).le)
      (by positivity)
    have h1s : 1 - s ≤ 1 := by linarith [hs.1]
    calc ‖_‖ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * (1 - s) := hle_int
      _ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * 1 := mul_le_mul_of_nonneg_left h1s (by positivity)
      _ = (ε / 3) * (‖y‖ / (‖y‖ + 1)) := by field_simp
      _ < (ε / 3) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
          (by positivity)
      _ = ε / 3 := mul_one _
  have hbnd3 : ‖(s' - s)⁻¹ * ((∫ t in Set.Icc s' s, κ₂ (s', t) * y t) -
        ∫ t in Set.Icc s' s, κ₁ (s, t) * y t) -
      ∫ t in Set.Icc s' s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t‖ < ε / 3 := by
    have hsub_eq : (∫ t in Set.Icc s' s, κ₂ (s', t) * y t) -
          ∫ t in Set.Icc s' s, κ₁ (s, t) * y t =
        ∫ t in Set.Icc s' s, (κ₂ (s', t) - κ₁ (s, t)) * y t := by
      rw [← integral_sub (hint2_s'.mono_set (Set.Icc_subset_Icc_right hs.2)).integrable
        (hint1_s.mono_set (Set.Icc_subset_Icc_left hs'.1)).integrable]
      refine setIntegral_congr_ae measurableSet_Icc (ae_of_all _ fun t _ ↦ by ring)
    have hm1 := norm_setIntegral_Icc_le_of_ae_lp_le hlt.le hs'.1 hs.2 y
      (f := fun t ↦ κ₂ (s', t) - κ₁ (s, t))
      (fun t ht ↦ by
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hs'.1.trans ht.1, ht.2.trans hs.2⟩
        have hdiag : κ₂ (s', t) - κ₁ (s, t) =
            (κ₂ (s', t) - κ₂ (t, t)) + (κ₁ (t, t) - κ₁ (s, t)) := by
          rw [hκ.2.2 t htIcc]; ring
        have hk2_bd : |κ₂ (s', t) - κ₂ (t, t)| ≤ B2 * (t - s') := by
          rcases eq_or_lt_of_le ht.1 with hts' | hts'
          · rw [← hts', sub_self, abs_zero]
            exact mul_nonneg hB2_nn (sub_nonneg.mpr le_rfl)
          · obtain ⟨ξ, hξ, hmvt⟩ := mvt_upperTriangle_fst hκ.2.1 hα htIcc
              ⟨hs'.1, ht.1⟩ ⟨htIcc.1, le_rfl⟩ hts'
            rw [abs_sub_comm, hmvt, abs_mul, abs_of_pos (sub_pos.mpr hts')]
            exact mul_le_mul_of_nonneg_right
              (hB2 (ξ, t) ⟨hs'.1.trans hξ.1.le, hξ.2.le, htIcc.2⟩) (sub_nonneg.mpr ht.1)
        have hk1_bd : |κ₁ (t, t) - κ₁ (s, t)| ≤ B1 * (s - t) := by
          rcases eq_or_lt_of_le ht.2 with hts | hts
          · rw [hts, sub_self, abs_zero]
            exact mul_nonneg hB1_nn (sub_nonneg.mpr le_rfl)
          · obtain ⟨ξ, hξ, hmvt⟩ := mvt_lowerTriangle_fst hκ.1 hα htIcc
              ⟨le_rfl, htIcc.2⟩ ⟨ht.2, hs.2⟩ hts
            rw [abs_sub_comm, hmvt, abs_mul, abs_of_pos (sub_pos.mpr hts)]
            exact mul_le_mul_of_nonneg_right
              (hB1 (ξ, t) ⟨htIcc.1, hξ.1.le, hξ.2.le.trans hs.2⟩) (sub_nonneg.mpr ht.2)
        rw [hdiag]
        calc |(κ₂ (s', t) - κ₂ (t, t)) + (κ₁ (t, t) - κ₁ (s, t))|
            ≤ |κ₂ (s', t) - κ₂ (t, t)| + |κ₁ (t, t) - κ₁ (s, t)| := abs_add_le _ _
          _ ≤ B2 * (t - s') + B1 * (s - t) := add_le_add hk2_bd hk1_bd
          _ ≤ B2 * (s - s') + B1 * (s - s') := by
              gcongr
              · linarith [ht.2]
              · linarith [ht.1]
          _ = (B1 + B2) * (s - s') := by ring)
      (mul_nonneg (add_nonneg hB1_nn hB2_nn) (sub_nonneg.mpr hlt.le))
    have hm2 := norm_setIntegral_Icc_le_of_ae_lp_le hlt.le hs'.1 hs.2 y
      (f := fun t ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s, t))
      (fun t ht ↦ hB1 (s, t) ⟨hs'.1.trans ht.1, ht.2, hs.2⟩) hB1_nn
    have hnorm_smul : ‖(s' - s)⁻¹ * ∫ t in Set.Icc s' s, (κ₂ (s', t) - κ₁ (s, t)) * y t‖ ≤
        (B1 + B2) * ‖y‖ * (s - s') := by
      rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hlt), neg_sub]
      calc (s - s')⁻¹ * ‖∫ t in Set.Icc s' s, (κ₂ (s', t) - κ₁ (s, t)) * y t‖
          ≤ (s - s')⁻¹ * (((B1 + B2) * (s - s') * ‖y‖) * (s - s')) :=
            mul_le_mul_of_nonneg_left hm1 (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
        _ = (B1 + B2) * ‖y‖ * (s - s') := by
            have hne' : s - s' ≠ 0 := sub_ne_zero.mpr hlt.ne'; field_simp
    rw [hsub_eq]
    calc ‖((s' - s)⁻¹ * ∫ t in Set.Icc s' s, (κ₂ (s', t) - κ₁ (s, t)) * y t) -
          ∫ t in Set.Icc s' s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t‖
        ≤ ‖(s' - s)⁻¹ * ∫ t in Set.Icc s' s, (κ₂ (s', t) - κ₁ (s, t)) * y t‖ +
            ‖∫ t in Set.Icc s' s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t‖ :=
          norm_sub_le _ _
      _ ≤ (B1 + B2) * ‖y‖ * (s - s') + B1 * ‖y‖ * (s - s') := add_le_add hnorm_smul hm2
      _ ≤ (2 * B1 + 2 * B2 + 1) * (‖y‖ + 1) * (s - s') := by
          have hlin : (B1 + B2) * ‖y‖ + B1 * ‖y‖ ≤ (2 * B1 + 2 * B2 + 1) * (‖y‖ + 1) := by
            nlinarith [norm_nonneg y, hB1_nn, hB2_nn]
          calc (B1 + B2) * ‖y‖ * (s - s') + B1 * ‖y‖ * (s - s')
              = ((B1 + B2) * ‖y‖ + B1 * ‖y‖) * (s - s') := by ring
            _ ≤ (2 * B1 + 2 * B2 + 1) * (‖y‖ + 1) * (s - s') :=
                mul_le_mul_of_nonneg_right hlin (sub_nonneg.mpr hlt.le)
      _ < ((2 * B1 + 2 * B2 + 1) * (‖y‖ + 1)) *
            (ε / (3 * ((2 * B1 + 2 * B2 + 1) * (‖y‖ + 1)))) :=
          mul_lt_mul_of_pos_left hdist3 (by positivity)
      _ = ε / 3 := by field_simp
  rw [hsl]
  calc ‖_‖ ≤ (‖_‖ + ‖_‖) + ‖_‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add (add_lt_add hbnd1 hbnd2) hbnd3
    _ = ε := by ring

private lemma hasDerivWithinAt_greenFredholmFromLpCLM_gt {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {s s' ε : ℝ} (hε : 0 < ε) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hlt : s < s') {B1 B2 δ1 δ2 : ℝ} (hB1_nn : 0 ≤ B1) (hB2_nn : 0 ≤ B2)
    (hB1 : ∀ p ∈ lowerTriangle, |partialDeriv2D 1 0 κ₁ lowerTriangle p| ≤ B1)
    (hB2 : ∀ p ∈ upperTriangle, |partialDeriv2D 1 0 κ₂ upperTriangle p| ≤ B2)
    (hb1 : ∀ ⦃a b : lowerTriangle⦄, dist a b < δ1 →
      dist (partialDeriv2D 1 0 κ₁ lowerTriangle a.1)
        (partialDeriv2D 1 0 κ₁ lowerTriangle b.1) < ε / (3 * (‖y‖ + 1)))
    (hb2 : ∀ ⦃a b : upperTriangle⦄, dist a b < δ2 →
      dist (partialDeriv2D 1 0 κ₂ upperTriangle a.1)
        (partialDeriv2D 1 0 κ₂ upperTriangle b.1) < ε / (3 * (‖y‖ + 1)))
    (hdist1 : s' - s < δ1) (hdist2 : s' - s < δ2)
    (hdist3 : s' - s < ε / (3 * ((2 * B1 + 2 * B2 + 1) * (‖y‖ + 1)))) :
    ‖slope (Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y)) s s' -
      ((∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) +
        ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t)‖ < ε := by
  let F := Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y)
  have hF_s : F s = (∫ t in Set.Icc (0 : ℝ) s, κ₁ (s, t) * y t) +
      ∫ t in Set.Icc s 1, κ₂ (s, t) * y t := by
    dsimp [F]; rw [Set.IccExtend_of_mem zero_le_one _ hs]
    exact greenFredholmFromLpCLM_apply_eq_split hκ.of_ge y hs
  have hF_s' : F s' = (∫ t in Set.Icc (0 : ℝ) s', κ₁ (s', t) * y t) +
      ∫ t in Set.Icc s' 1, κ₂ (s', t) * y t := by
    dsimp [F]; rw [Set.IccExtend_of_mem zero_le_one _ hs']
    exact greenFredholmFromLpCLM_apply_eq_split hκ.of_ge y hs'
  have hint1_s : IntegrableOn (fun t ↦ κ₁ (s, t) * y t) (Set.Icc 0 s) volume :=
    IntegrableOn.continuousOn_mul
      (hκ.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s) ↦ ⟨ht.1, ht.2, hs.2⟩)
      ((integrableOn_icc_of_memLp y).mono_set
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s) ↦ ⟨ht.1, ht.2.trans hs.2⟩) isCompact_Icc
  have hint2_s : IntegrableOn (fun t ↦ κ₂ (s, t) * y t) (Set.Icc s 1) volume :=
    IntegrableOn.continuousOn_mul
      (hκ.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc s 1) ↦ ⟨hs.1, ht.1, ht.2⟩)
      ((integrableOn_icc_of_memLp y).mono_set
        fun t (ht : t ∈ Set.Icc s 1) ↦ ⟨hs.1.trans ht.1, ht.2⟩) isCompact_Icc
  have hint1_s' : IntegrableOn (fun t ↦ κ₁ (s', t) * y t) (Set.Icc 0 s') volume :=
    IntegrableOn.continuousOn_mul
      (hκ.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s') ↦ ⟨ht.1, ht.2, hs'.2⟩)
      ((integrableOn_icc_of_memLp y).mono_set
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s') ↦ ⟨ht.1, ht.2.trans hs'.2⟩) isCompact_Icc
  have hint2_s' : IntegrableOn (fun t ↦ κ₂ (s', t) * y t) (Set.Icc s' 1) volume :=
    IntegrableOn.continuousOn_mul
      (hκ.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc s' 1) ↦ ⟨hs'.1, ht.1, ht.2⟩)
      ((integrableOn_icc_of_memLp y).mono_set
        fun t (ht : t ∈ Set.Icc s' 1) ↦ ⟨hs'.1.trans ht.1, ht.2⟩) isCompact_Icc
  have hintG2 := integrableOn_partialDeriv2D_upper_mul hκ hα y hs
  have hsplit_s' := split_setIntegral_Icc_left hs.1 hlt.le hint1_s'
  have hsplit_s := split_setIntegral_Icc_left hlt.le hs'.2 hint2_s
  have hsplit_G2 := split_setIntegral_Icc_left hlt.le hs'.2 hintG2
  have hne : s' - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hsl : slope F s s' -
      ((∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) +
        ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t) =
      ((s' - s)⁻¹ * ((∫ t in Set.Icc (0 : ℝ) s, κ₁ (s', t) * y t) -
          ∫ t in Set.Icc (0 : ℝ) s, κ₁ (s, t) * y t) -
        ∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) +
      ((s' - s)⁻¹ * ((∫ t in Set.Icc s' 1, κ₂ (s', t) * y t) -
          ∫ t in Set.Icc s' 1, κ₂ (s, t) * y t) -
        ∫ t in Set.Icc s' 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t) +
      ((s' - s)⁻¹ * ((∫ t in Set.Icc s s', κ₁ (s', t) * y t) -
          ∫ t in Set.Icc s s', κ₂ (s, t) * y t) -
        ∫ t in Set.Icc s s', partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t) := by
    rw [slope_def_field, hF_s, hF_s', hsplit_s', hsplit_s, hsplit_G2]
    field_simp
    ring
  have hbnd1 : ‖(s' - s)⁻¹ * ((∫ t in Set.Icc (0 : ℝ) s, κ₁ (s', t) * y t) -
        ∫ t in Set.Icc (0 : ℝ) s, κ₁ (s, t) * y t) -
      ∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t‖ < ε / 3 := by
    have hintG1 := integrableOn_partialDeriv2D_lower_mul hκ hα y hs
    have hrew : (s' - s)⁻¹ * ((∫ t in Set.Icc (0 : ℝ) s, κ₁ (s', t) * y t) -
          ∫ t in Set.Icc (0 : ℝ) s, κ₁ (s, t) * y t) -
        ∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t =
        ∫ t in Set.Icc (0 : ℝ) s,
          ((s' - s)⁻¹ * (κ₁ (s', t) - κ₁ (s, t)) -
            partialDeriv2D 1 0 κ₁ lowerTriangle (s, t)) * y t := by
      have hsub := integral_sub
        (hint1_s'.mono_set (Set.Icc_subset_Icc_right hlt.le)).integrable hint1_s.integrable
      have hsmul := integral_const_mul (μ := volume.restrict (Set.Icc (0 : ℝ) s)) (s' - s)⁻¹
        (fun t ↦ κ₁ (s', t) * y t - κ₁ (s, t) * y t)
      have hsub2 := integral_sub
        (f := fun t ↦ (s' - s)⁻¹ * (κ₁ (s', t) * y t - κ₁ (s, t) * y t))
        (g := fun t ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t)
        (((hint1_s'.mono_set (Set.Icc_subset_Icc_right hlt.le)).sub hint1_s).const_mul (s' - s)⁻¹)
        hintG1.integrable
      rw [← hsub, ← hsmul, ← hsub2]
      refine setIntegral_congr_ae measurableSet_Icc (ae_of_all _ fun t _ ↦ by ring)
    rw [hrew]
    have hle_int := norm_setIntegral_Icc_le_of_ae_lp_le hs.1 le_rfl hs.2 y
      (f := fun t ↦ (s' - s)⁻¹ * (κ₁ (s', t) - κ₁ (s, t)) -
        partialDeriv2D 1 0 κ₁ lowerTriangle (s, t))
      (fun t ht ↦ by
        obtain ⟨ξ, hξ, hmvt⟩ := mvt_lowerTriangle_fst hκ.1 hα ⟨ht.1, ht.2.trans hs.2⟩
          ⟨ht.2, hs.2⟩ ⟨ht.2.trans hlt.le, hs'.2⟩ hlt
        have hslope_eq : (s' - s)⁻¹ * (κ₁ (s', t) - κ₁ (s, t)) =
            partialDeriv2D 1 0 κ₁ lowerTriangle (ξ, t) := by
          rw [hmvt]; field_simp
        rw [hslope_eq]
        have hd_sub :
            dist (⟨(ξ, t), ⟨ht.1, ht.2.trans hξ.1.le, hξ.2.le.trans hs'.2⟩⟩ : lowerTriangle)
              ⟨(s, t), ⟨ht.1, ht.2, hs.2⟩⟩ < δ1 := by
          have h1 : dist (ξ, t) (s, t) < δ1 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
              abs_of_pos (sub_pos.mpr hξ.1)]
            linarith [hξ.2]
          exact h1
        simpa [Real.dist_eq] using (hb1 hd_sub).le)
      (by positivity)
    rw [sub_zero] at hle_int
    calc ‖_‖ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * s := hle_int
      _ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * 1 := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = (ε / 3) * (‖y‖ / (‖y‖ + 1)) := by field_simp
      _ < (ε / 3) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
          (by positivity)
      _ = ε / 3 := mul_one _
  have hbnd2 : ‖(s' - s)⁻¹ * ((∫ t in Set.Icc s' 1, κ₂ (s', t) * y t) -
        ∫ t in Set.Icc s' 1, κ₂ (s, t) * y t) -
      ∫ t in Set.Icc s' 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t‖ < ε / 3 := by
    have hrew : (s' - s)⁻¹ * ((∫ t in Set.Icc s' 1, κ₂ (s', t) * y t) -
          ∫ t in Set.Icc s' 1, κ₂ (s, t) * y t) -
        ∫ t in Set.Icc s' 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t =
        ∫ t in Set.Icc s' 1,
          ((s' - s)⁻¹ * (κ₂ (s', t) - κ₂ (s, t)) -
            partialDeriv2D 1 0 κ₂ upperTriangle (s, t)) * y t := by
      have hsub := integral_sub hint2_s'.integrable
        (hint2_s.mono_set (Set.Icc_subset_Icc_left hlt.le)).integrable
      have hsmul := integral_const_mul (μ := volume.restrict (Set.Icc s' 1)) (s' - s)⁻¹
        (fun t ↦ κ₂ (s', t) * y t - κ₂ (s, t) * y t)
      have hsub2 := integral_sub
        (f := fun t ↦ (s' - s)⁻¹ * (κ₂ (s', t) * y t - κ₂ (s, t) * y t))
        (g := fun t ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t)
        ((hint2_s'.sub (hint2_s.mono_set (Set.Icc_subset_Icc_left hlt.le))).const_mul (s' - s)⁻¹)
        (hintG2.mono_set (Set.Icc_subset_Icc_left hlt.le)).integrable
      rw [← hsub, ← hsmul, ← hsub2]
      refine setIntegral_congr_ae measurableSet_Icc (ae_of_all _ fun t _ ↦ by ring)
    rw [hrew]
    have hle_int := norm_setIntegral_Icc_le_of_ae_lp_le hs'.2 hs'.1 le_rfl y
      (f := fun t ↦ (s' - s)⁻¹ * (κ₂ (s', t) - κ₂ (s, t)) -
        partialDeriv2D 1 0 κ₂ upperTriangle (s, t))
      (fun t ht ↦ by
        obtain ⟨ξ, hξ, hmvt⟩ := mvt_upperTriangle_fst hκ.2.1 hα ⟨hs'.1.trans ht.1, ht.2⟩
          ⟨hs.1, hlt.le.trans ht.1⟩ ⟨hs'.1, ht.1⟩ hlt
        have hslope_eq : (s' - s)⁻¹ * (κ₂ (s', t) - κ₂ (s, t)) =
            partialDeriv2D 1 0 κ₂ upperTriangle (ξ, t) := by
          rw [hmvt]; field_simp
        rw [hslope_eq]
        have hd_sub :
            dist (⟨(ξ, t), ⟨hs.1.trans hξ.1.le, hξ.2.le.trans ht.1, ht.2⟩⟩ : upperTriangle)
              ⟨(s, t), ⟨hs.1, hlt.le.trans ht.1, ht.2⟩⟩ < δ2 := by
          have h1 : dist (ξ, t) (s, t) < δ2 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
              abs_of_pos (sub_pos.mpr hξ.1)]
            linarith [hξ.2]
          exact h1
        simpa [Real.dist_eq] using (hb2 hd_sub).le)
      (by positivity)
    have h1s' : 1 - s' ≤ 1 := by linarith [hs'.1]
    calc ‖_‖ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * (1 - s') := hle_int
      _ ≤ (ε / (3 * (‖y‖ + 1)) * ‖y‖) * 1 := mul_le_mul_of_nonneg_left h1s' (by positivity)
      _ = (ε / 3) * (‖y‖ / (‖y‖ + 1)) := by field_simp
      _ < (ε / 3) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _))
          (by positivity)
      _ = ε / 3 := mul_one _
  have hbnd3 : ‖(s' - s)⁻¹ * ((∫ t in Set.Icc s s', κ₁ (s', t) * y t) -
        ∫ t in Set.Icc s s', κ₂ (s, t) * y t) -
      ∫ t in Set.Icc s s', partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t‖ < ε / 3 := by
    have hsub_eq : (∫ t in Set.Icc s s', κ₁ (s', t) * y t) -
          ∫ t in Set.Icc s s', κ₂ (s, t) * y t =
        ∫ t in Set.Icc s s', (κ₁ (s', t) - κ₂ (s, t)) * y t := by
      rw [← integral_sub (hint1_s'.mono_set (Set.Icc_subset_Icc_left hs.1)).integrable
        (hint2_s.mono_set (Set.Icc_subset_Icc_right hs'.2)).integrable]
      refine setIntegral_congr_ae measurableSet_Icc (ae_of_all _ fun t _ ↦ by ring)
    have hm1 := norm_setIntegral_Icc_le_of_ae_lp_le hlt.le hs.1 hs'.2 y
      (f := fun t ↦ κ₁ (s', t) - κ₂ (s, t))
      (fun t ht ↦ by
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.trans ht.1, ht.2.trans hs'.2⟩
        have hdiag : κ₁ (s', t) - κ₂ (s, t) =
            (κ₁ (s', t) - κ₁ (t, t)) + (κ₂ (t, t) - κ₂ (s, t)) := by
          rw [hκ.2.2 t htIcc]; ring
        have hk1_bd : |κ₁ (s', t) - κ₁ (t, t)| ≤ B1 * (s' - t) := by
          rcases eq_or_lt_of_le ht.2 with hts' | hts'
          · rw [hts', sub_self, abs_zero]
            exact mul_nonneg hB1_nn (sub_nonneg.mpr le_rfl)
          · obtain ⟨ξ, hξ, hmvt⟩ := mvt_lowerTriangle_fst hκ.1 hα htIcc
              ⟨le_rfl, htIcc.2⟩ ⟨ht.2, hs'.2⟩ hts'
            rw [hmvt, abs_mul, abs_of_pos (sub_pos.mpr hts')]
            exact mul_le_mul_of_nonneg_right
              (hB1 (ξ, t) ⟨htIcc.1, hξ.1.le, hξ.2.le.trans hs'.2⟩) (sub_nonneg.mpr ht.2)
        have hk2_bd : |κ₂ (t, t) - κ₂ (s, t)| ≤ B2 * (t - s) := by
          rcases eq_or_lt_of_le ht.1 with hts | hts
          · rw [← hts, sub_self, abs_zero]
            exact mul_nonneg hB2_nn (sub_nonneg.mpr le_rfl)
          · obtain ⟨ξ, hξ, hmvt⟩ := mvt_upperTriangle_fst hκ.2.1 hα htIcc
              ⟨hs.1, ht.1⟩ ⟨htIcc.1, le_rfl⟩ hts
            rw [hmvt, abs_mul, abs_of_pos (sub_pos.mpr hts)]
            exact mul_le_mul_of_nonneg_right
              (hB2 (ξ, t) ⟨hs.1.trans hξ.1.le, hξ.2.le, htIcc.2⟩) (sub_nonneg.mpr ht.1)
        rw [hdiag]
        calc |(κ₁ (s', t) - κ₁ (t, t)) + (κ₂ (t, t) - κ₂ (s, t))|
            ≤ |κ₁ (s', t) - κ₁ (t, t)| + |κ₂ (t, t) - κ₂ (s, t)| := abs_add_le _ _
          _ ≤ B1 * (s' - t) + B2 * (t - s) := add_le_add hk1_bd hk2_bd
          _ ≤ B1 * (s' - s) + B2 * (s' - s) := by
              gcongr
              · linarith [ht.1]
              · linarith [ht.2]
          _ = (B1 + B2) * (s' - s) := by ring)
      (mul_nonneg (add_nonneg hB1_nn hB2_nn) (sub_nonneg.mpr hlt.le))
    have hm2 := norm_setIntegral_Icc_le_of_ae_lp_le hlt.le hs.1 hs'.2 y
      (f := fun t ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s, t))
      (fun t ht ↦ hB2 (s, t) ⟨hs.1, ht.1, ht.2.trans hs'.2⟩) hB2_nn
    have hnorm_smul : ‖(s' - s)⁻¹ * ∫ t in Set.Icc s s', (κ₁ (s', t) - κ₂ (s, t)) * y t‖ ≤
        (B1 + B2) * ‖y‖ * (s' - s) := by
      rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)]
      calc (s' - s)⁻¹ * ‖∫ t in Set.Icc s s', (κ₁ (s', t) - κ₂ (s, t)) * y t‖
          ≤ (s' - s)⁻¹ * (((B1 + B2) * (s' - s) * ‖y‖) * (s' - s)) :=
            mul_le_mul_of_nonneg_left hm1 (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
        _ = (B1 + B2) * ‖y‖ * (s' - s) := by
            have hne' : s' - s ≠ 0 := sub_ne_zero.mpr hlt.ne'; field_simp
    rw [hsub_eq]
    calc ‖((s' - s)⁻¹ * ∫ t in Set.Icc s s', (κ₁ (s', t) - κ₂ (s, t)) * y t) -
          ∫ t in Set.Icc s s', partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t‖
        ≤ ‖(s' - s)⁻¹ * ∫ t in Set.Icc s s', (κ₁ (s', t) - κ₂ (s, t)) * y t‖ +
            ‖∫ t in Set.Icc s s', partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t‖ :=
          norm_sub_le _ _
      _ ≤ (B1 + B2) * ‖y‖ * (s' - s) + B2 * ‖y‖ * (s' - s) := add_le_add hnorm_smul hm2
      _ ≤ (2 * B1 + 2 * B2 + 1) * (‖y‖ + 1) * (s' - s) := by
          have hlin : (B1 + B2) * ‖y‖ + B2 * ‖y‖ ≤ (2 * B1 + 2 * B2 + 1) * (‖y‖ + 1) := by
            nlinarith [norm_nonneg y, hB1_nn, hB2_nn]
          calc (B1 + B2) * ‖y‖ * (s' - s) + B2 * ‖y‖ * (s' - s)
              = ((B1 + B2) * ‖y‖ + B2 * ‖y‖) * (s' - s) := by ring
            _ ≤ (2 * B1 + 2 * B2 + 1) * (‖y‖ + 1) * (s' - s) :=
                mul_le_mul_of_nonneg_right hlin (sub_nonneg.mpr hlt.le)
      _ < ((2 * B1 + 2 * B2 + 1) * (‖y‖ + 1)) *
            (ε / (3 * ((2 * B1 + 2 * B2 + 1) * (‖y‖ + 1)))) :=
          mul_lt_mul_of_pos_left hdist3 (by positivity)
      _ = ε / 3 := by field_simp
  rw [hsl]
  calc ‖_‖ ≤ (‖_‖ + ‖_‖) + ‖_‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add (add_lt_add hbnd1 hbnd2) hbnd3
    _ = ε := by ring

/-- First-order Leibniz rule for
`Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y)` with `1 ≤ α` and arbitrary
`y : L^∞([0, 1])`. -/
theorem hasDerivWithinAt_greenFredholmFromLpCLM {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y))
      ((∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) +
        ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t)
      (Set.Icc (0 : ℝ) 1) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont1 : ContinuousOn (partialDeriv2D 1 0 κ₁ lowerTriangle) lowerTriangle :=
    continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle hα
  have hcont2 : ContinuousOn (partialDeriv2D 1 0 κ₂ upperTriangle) upperTriangle :=
    continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle hα
  have hunif1 :
      UniformContinuous (fun p : lowerTriangle ↦ partialDeriv2D 1 0 κ₁ lowerTriangle p.1) :=
    have : CompactSpace lowerTriangle := isCompact_iff_compactSpace.mp isCompact_lowerTriangle
    CompactSpace.uniformContinuous_of_continuous hcont1.domRestrict
  have hunif2 :
      UniformContinuous (fun p : upperTriangle ↦ partialDeriv2D 1 0 κ₂ upperTriangle p.1) :=
    have : CompactSpace upperTriangle := isCompact_iff_compactSpace.mp isCompact_upperTriangle
    CompactSpace.uniformContinuous_of_continuous hcont2.domRestrict
  obtain ⟨B1, hB1_nn, hB1⟩ :=
    continuousOn_partialDeriv_bounds isCompact_lowerTriangle lowerTriangle_nonempty hcont1
  obtain ⟨B2, hB2_nn, hB2⟩ :=
    continuousOn_partialDeriv_bounds isCompact_upperTriangle upperTriangle_nonempty hcont2
  obtain ⟨δ1, hδ1, hb1⟩ :=
    Metric.uniformContinuous_iff.mp hunif1 (ε / (3 * (‖y‖ + 1))) (by positivity)
  obtain ⟨δ2, hδ2, hb2⟩ :=
    Metric.uniformContinuous_iff.mp hunif2 (ε / (3 * (‖y‖ + 1))) (by positivity)
  let δ := min (min δ1 δ2) (ε / (3 * ((2 * B1 + 2 * B2 + 1) * (‖y‖ + 1))))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun s' ⟨hs'Icc, hs'_ne⟩ hs'_dist ↦ ?_⟩
  rw [Real.dist_eq] at hs'_dist
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hs'_ne with hlt | hlt
  · have ha : s - s' < δ := by
      have habs : |s' - s| = s - s' := by
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      linarith
    exact hasDerivWithinAt_greenFredholmFromLpCLM_lt hκ hα y hε hs hs'Icc hlt hB1_nn hB2_nn
      hB1 hB2 hb1 hb2 (ha.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (ha.trans_le (min_le_right _ _))
  · have ha : s' - s < δ := by rwa [← abs_of_pos (sub_pos.mpr hlt)]
    exact hasDerivWithinAt_greenFredholmFromLpCLM_gt hκ hα y hε hs hs'Icc hlt hB1_nn hB2_nn
      hB1 hB2 hb1 hb2 (ha.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (ha.trans_le (min_le_right _ _))

/-- `C^1([0, 1])` regularity of
`Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y)` for `1 ≤ α` and
`y ∈ L^∞([0, 1])`. -/
theorem contDiffOn_one_greenFredholmFromLpCLM {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ContDiffOn ℝ 1 (Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y))
      (Set.Icc (0 : ℝ) 1) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  refine ⟨fun s hs ↦ (hasDerivWithinAt_greenFredholmFromLpCLM hκ hα y hs).differentiableWithinAt,
    (continuousOn_greenDeriv_lp hκ hα y).congr fun s hs ↦ ?_⟩
  exact (hasDerivWithinAt_greenFredholmFromLpCLM hκ hα y hs).derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)

/-- Exact first-derivative formula for
`Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y)` within `[0, 1]`. -/
theorem derivWithin_greenFredholmFromLpCLM {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y))
        (Set.Icc (0 : ℝ) 1) s =
      (∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) +
        ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t :=
  (hasDerivWithinAt_greenFredholmFromLpCLM hκ hα y hs).derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)

/-- `C^1([0, 1])` regularity of `Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x)`. -/
theorem contDiffOn_one_greenFredholmCLM {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ContDiffOn ℝ 1 (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
      (Set.Icc (0 : ℝ) 1) :=
  contDiffOn_one_greenFredholmFromLpCLM hκ hα (continuousToLpInftyIcc x)

/-- Exact first-derivative formula for
`Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x)` within `[0, 1]`. -/
theorem derivWithin_greenFredholmCLM {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (x : C(Set.Icc (0 : ℝ) 1, ℝ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x))
        (Set.Icc (0 : ℝ) 1) s =
      (∫ t in (0 : ℝ)..s,
          partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * Set.IccExtend zero_le_one x t) +
        ∫ t in s..1,
          partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * Set.IccExtend zero_le_one x t := by
  change derivWithin (Set.IccExtend zero_le_one
    (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge (continuousToLpInftyIcc x))) (Set.Icc (0 : ℝ) 1) s = _
  rw [derivWithin_greenFredholmFromLpCLM hκ hα (continuousToLpInftyIcc x) hs]
  have hae : (continuousToLpInftyIcc x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Set.IccExtend zero_le_one x :=
    coeFn_continuousToLpInftyIcc x
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae
  congr 1
  · rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [hae] with t ht hmem
    rw [ht ⟨hmem.1, hmem.2.trans hs.2⟩]
  · rw [intervalIntegral.integral_of_le hs.2, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [hae] with t ht hmem
    rw [ht ⟨hs.1.trans hmem.1, hmem.2⟩]

/-- First-derivative norm bound (`Eq: 3` for `L^∞` inputs):
`‖(K y)'‖_∞ ≤ C_1 ‖y‖_∞`. -/
theorem derivSupNormIcc_one_greenFredholmFromLpCLM_le {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    derivSupNormIcc 1 (Set.IccExtend zero_le_one (greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge y)) ≤
      greenConstC1 κ₁ κ₂ * ‖y‖ := by
  refine derivSupNormIcc_le_of_forall fun s hs ↦ ?_
  rw [iteratedDerivWithin_one, derivWithin_greenFredholmFromLpCLM hκ hα y hs, ← Real.norm_eq_abs]
  have h1 := norm_setIntegral_Icc_le_of_ae_lp_le hs.1 le_rfl hs.2 y
    (f := fun t ↦ partialDeriv2D 1 0 κ₁ lowerTriangle (s, t))
    (fun t ht ↦ abs_partialDeriv2D_lowerTriangle_le_greenConstC1 κ₁ κ₂ hκ.1 (j := 1) (k := 0)
      (by norm_num) (by norm_num) hα ⟨ht.1, ht.2, hs.2⟩)
    (greenConstC1_nonneg κ₁ κ₂)
  have h2 := norm_setIntegral_Icc_le_of_ae_lp_le hs.2 hs.1 le_rfl y
    (f := fun t ↦ partialDeriv2D 1 0 κ₂ upperTriangle (s, t))
    (fun t ht ↦ abs_partialDeriv2D_upperTriangle_le_greenConstC1 κ₁ κ₂ hκ.2.1 (j := 1) (k := 0)
      (by norm_num) (by norm_num) hα ⟨hs.1, ht.1, ht.2⟩)
    (greenConstC1_nonneg κ₁ κ₂)
  rw [sub_zero] at h1
  calc ‖(∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t) +
        ∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t‖
      ≤ ‖∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 1 0 κ₁ lowerTriangle (s, t) * y t‖ +
          ‖∫ t in Set.Icc s 1, partialDeriv2D 1 0 κ₂ upperTriangle (s, t) * y t‖ := norm_add_le _ _
    _ ≤ (greenConstC1 κ₁ κ₂ * ‖y‖) * s + (greenConstC1 κ₁ κ₂ * ‖y‖) * (1 - s) :=
        add_le_add h1 h2
    _ = greenConstC1 κ₁ κ₂ * ‖y‖ := by ring

/-- First-derivative norm bound (`Eq: 3`):
`‖(K x)'‖_∞ ≤ C_1 ‖x‖_∞` for `x ∈ C([0, 1], ℝ)`. -/
theorem derivSupNormIcc_one_greenFredholmCLM_le {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (x : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    derivSupNormIcc 1 (Set.IccExtend zero_le_one (greenFredholmCLM κ₁ κ₂ hκ.of_ge x)) ≤
      greenConstC1 κ₁ κ₂ * ‖x‖ := by
  simpa [greenFredholmCLM_def, norm_continuousToLpInftyIcc] using
    derivSupNormIcc_one_greenFredholmFromLpCLM_le hκ hα (continuousToLpInftyIcc x)

end Papers.arxiv_2406_12343
