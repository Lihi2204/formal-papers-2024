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

public import Papers.arxiv_2406_12343.DividedDifferenceEstimates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Zero-Degree Third-Order Kernel Bounds and Midpoint Second-Derivative Cancellation

This module provides the third-order kernel supremum constant $C_{1,3}$, set-integral Leibniz
differentiation helpers against $L^\infty([0, 1])$ densities, and the $O(h^2)$ midpoint
second-derivative cancellation estimate needed for the $r = 0$ case of Proposition 3 of Rakshit,
Shukla, and Rane (`arXiv:2406.12343v1`).

## Main declarations

* `Papers.arxiv_2406_12343.greenConstC13`: third-order kernel derivative supremum constant
  $C_{1,3} = \max_{0 \le j, k \le 3} \max(\sup_{\Omega_1} |D^{(j,k)} \kappa_1|,
  \sup_{\Omega_2} |D^{(j,k)} \kappa_2|)$.
* `Papers.arxiv_2406_12343.hasDerivWithinAt_setIntegral_Icc_mul_lp`: Leibniz differentiation
  under a fixed-domain integral against an $L^\infty([0, 1])$ test function.
* `Papers.arxiv_2406_12343.midpoint_secondDeriv_bound`: $O(h^2)$ midpoint cancellation estimate
  for the smooth second-derivative integral of $K (I - P_{n, 0}) x$.

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v1`), Section 3 (`\label{p3}`,
  lines 695--758): midpoint orthogonality cancellation for $r = 0$ and $x \in C^2([0, 1])$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal Polynomial

namespace Papers.arxiv_2406_12343

private abbrev LpUnitIcc : Type := Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))

/-! ### 1. Third-order kernel constant and set-integral calculus helpers -/

/-- Third-order kernel derivative supremum constant
`C_{1,3} = max_{j, k ∈ {0, 1, 2, 3}} max(sup_{Ω₁} |D^{(j, k)} κ₁|, sup_{Ω₂} |D^{(j, k)} κ₂|)`. -/
def greenConstC13 (κ₁ κ₂ : ℝ × ℝ → ℝ) : ℝ :=
  (Finset.range 4 ×ˢ Finset.range 4).sup' ⟨(0, 0), by simp⟩ fun jk ↦
    max (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₁ lowerTriangle p|) '' lowerTriangle))
      (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₂ upperTriangle p|) '' upperTriangle))

/-- Definitional formula for `Papers.arxiv_2406_12343.greenConstC13`. -/
theorem greenConstC13_def (κ₁ κ₂ : ℝ × ℝ → ℝ) :
    greenConstC13 κ₁ κ₂ =
      (Finset.range 4 ×ˢ Finset.range 4).sup' ⟨(0, 0), by simp⟩ fun jk ↦
        max (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₁ lowerTriangle p|) '' lowerTriangle))
          (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₂ upperTriangle p|) '' upperTriangle)) := by
  rfl

/-- Nonnegativity of `greenConstC13 κ₁ κ₂`. -/
theorem greenConstC13_nonneg (κ₁ κ₂ : ℝ × ℝ → ℝ) : 0 ≤ greenConstC13 κ₁ κ₂ := by
  have h0 : 0 ≤ sSup ((fun p ↦ |partialDeriv2D 0 0 κ₁ lowerTriangle p|) '' lowerTriangle) :=
    Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _
  exact (h0.trans (le_max_left _ _)).trans <|
    Finset.le_sup'
      (fun jk : ℕ × ℕ ↦
        max (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₁ lowerTriangle p|) '' lowerTriangle))
          (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₂ upperTriangle p|) '' upperTriangle)))
      (by simp : ((0 : ℕ), (0 : ℕ)) ∈ Finset.range 4 ×ˢ Finset.range 4)

/-- Dominance `greenConstC1 κ₁ κ₂ ≤ greenConstC13 κ₁ κ₂`. -/
theorem greenConstC1_le_greenConstC13 (κ₁ κ₂ : ℝ × ℝ → ℝ) :
    greenConstC1 κ₁ κ₂ ≤ greenConstC13 κ₁ κ₂ := by
  refine Finset.sup'_le _ _ fun jk hjk ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range] at hjk
  have hmem : jk ∈ Finset.range 4 ×ˢ Finset.range 4 := by
    simp only [Finset.mem_product, Finset.mem_range]; omega
  exact Finset.le_sup'
    (fun jk : ℕ × ℕ ↦
      max (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₁ lowerTriangle p|) '' lowerTriangle))
        (sSup ((fun p ↦ |partialDeriv2D jk.1 jk.2 κ₂ upperTriangle p|) '' upperTriangle)))
    hmem

/-- Uniform bound on partial derivatives `partialDeriv2D j k κ₁` (`j, k ≤ 3`) on `lowerTriangle`
by `greenConstC13 κ₁ κ₂`. -/
theorem abs_partialDeriv2D_lowerTriangle_le_greenConstC13 {α j k : ℕ} (κ₁ κ₂ : ℝ × ℝ → ℝ)
    (hκ₁ : ContDiffOn ℝ α κ₁ lowerTriangle) (hj : j ≤ 3) (hk : k ≤ 3) (hjk : j + k ≤ α)
    {p : ℝ × ℝ} (hp : p ∈ lowerTriangle) :
    |partialDeriv2D j k κ₁ lowerTriangle p| ≤ greenConstC13 κ₁ κ₂ := by
  have hcont : ContinuousOn (fun q ↦ |partialDeriv2D j k κ₁ lowerTriangle q|) lowerTriangle :=
    (continuousOn_partialDeriv2D hκ₁ uniqueDiffOn_lowerTriangle hjk).abs
  have hle1 : |partialDeriv2D j k κ₁ lowerTriangle p| ≤
      sSup ((fun q ↦ |partialDeriv2D j k κ₁ lowerTriangle q|) '' lowerTriangle) :=
    le_csSup (isCompact_lowerTriangle.image_of_continuousOn hcont).bddAbove ⟨p, hp, rfl⟩
  have hmem : (j, k) ∈ Finset.range 4 ×ˢ Finset.range 4 := by
    simp only [Finset.mem_product, Finset.mem_range]; omega
  exact (hle1.trans (le_max_left _ _)).trans <|
    Finset.le_sup'
      (fun jk : ℕ × ℕ ↦
        max (sSup ((fun q ↦ |partialDeriv2D jk.1 jk.2 κ₁ lowerTriangle q|) '' lowerTriangle))
          (sSup ((fun q ↦ |partialDeriv2D jk.1 jk.2 κ₂ upperTriangle q|) '' upperTriangle)))
      hmem

/-- Uniform bound on partial derivatives `partialDeriv2D j k κ₂` (`j, k ≤ 3`) on `upperTriangle`
by `greenConstC13 κ₁ κ₂`. -/
theorem abs_partialDeriv2D_upperTriangle_le_greenConstC13 {α j k : ℕ} (κ₁ κ₂ : ℝ × ℝ → ℝ)
    (hκ₂ : ContDiffOn ℝ α κ₂ upperTriangle) (hj : j ≤ 3) (hk : k ≤ 3) (hjk : j + k ≤ α)
    {p : ℝ × ℝ} (hp : p ∈ upperTriangle) :
    |partialDeriv2D j k κ₂ upperTriangle p| ≤ greenConstC13 κ₁ κ₂ := by
  have hcont : ContinuousOn (fun q ↦ |partialDeriv2D j k κ₂ upperTriangle q|) upperTriangle :=
    (continuousOn_partialDeriv2D hκ₂ uniqueDiffOn_upperTriangle hjk).abs
  have hle1 : |partialDeriv2D j k κ₂ upperTriangle p| ≤
      sSup ((fun q ↦ |partialDeriv2D j k κ₂ upperTriangle q|) '' upperTriangle) :=
    le_csSup (isCompact_upperTriangle.image_of_continuousOn hcont).bddAbove ⟨p, hp, rfl⟩
  have hmem : (j, k) ∈ Finset.range 4 ×ˢ Finset.range 4 := by
    simp only [Finset.mem_product, Finset.mem_range]; omega
  exact (hle1.trans (le_max_right _ _)).trans <|
    Finset.le_sup'
      (fun jk : ℕ × ℕ ↦
        max (sSup ((fun q ↦ |partialDeriv2D jk.1 jk.2 κ₁ lowerTriangle q|) '' lowerTriangle))
          (sSup ((fun q ↦ |partialDeriv2D jk.1 jk.2 κ₂ upperTriangle q|) '' upperTriangle)))
      hmem

/-- Differentiation under a fixed `[c, d] ⊆ [0, 1]` set integral against an `L^∞([0, 1])`
function when the kernel slice and its `s`-derivative are jointly continuous on
`[a, b] × [c, d]`. -/
theorem hasDerivWithinAt_setIntegral_Icc_mul_lp
    {a b c d : ℝ} (hcd : c ≤ d) (hc0 : 0 ≤ c) (hd1 : d ≤ 1)
    {Φ Φ' : ℝ × ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Icc a b ×ˢ Set.Icc c d))
    (hΦ'_cont : ContinuousOn Φ' (Set.Icc a b ×ˢ Set.Icc c d))
    (hΦ_deriv : ∀ t ∈ Set.Icc c d, ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt (fun u ↦ Φ (u, t)) (Φ' (s, t)) (Set.Icc a b) s)
    (v : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ t in Set.Icc c d, Φ (u, t) * v t)
      (∫ t in Set.Icc c d, Φ' (s, t) * v t) (Set.Icc a b) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let Kbox := Set.Icc a b ×ˢ Set.Icc c d
  have hunif : UniformContinuous (fun p : Kbox ↦ Φ' p.1) :=
    have : CompactSpace Kbox := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    CompactSpace.uniformContinuous_of_continuous hΦ'_cont.domRestrict
  let D : ℝ := (‖v‖ + 1) * (d - c + 1)
  have hD : 0 < D := by
    have : 0 ≤ d - c := sub_nonneg.mpr hcd
    positivity
  obtain ⟨δ, hδ, hb⟩ := Metric.uniformContinuous_iff.mp hunif (ε / D) (div_pos hε hD)
  refine ⟨δ, hδ, fun s' hs'_mem hs'_dist ↦ ?_⟩
  rcases hs'_mem with ⟨hs'_ab, hs'_ne⟩
  have hne : s' - s ≠ 0 := sub_ne_zero.mpr hs'_ne
  have hint_s : IntegrableOn (fun t ↦ Φ (s, t) * v t) (Set.Icc c d) volume :=
    IntegrableOn.continuousOn_mul
      (hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hs, ht⟩)
      ((integrableOn_icc_of_memLp v).mono_set
        fun t (ht : t ∈ Set.Icc c d) ↦ ⟨hc0.trans ht.1, ht.2.trans hd1⟩) isCompact_Icc
  have hint_s' : IntegrableOn (fun t ↦ Φ (s', t) * v t) (Set.Icc c d) volume :=
    IntegrableOn.continuousOn_mul
      (hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hs'_ab, ht⟩)
      ((integrableOn_icc_of_memLp v).mono_set
        fun t (ht : t ∈ Set.Icc c d) ↦ ⟨hc0.trans ht.1, ht.2.trans hd1⟩) isCompact_Icc
  have hint_d : IntegrableOn (fun t ↦ Φ' (s, t) * v t) (Set.Icc c d) volume :=
    IntegrableOn.continuousOn_mul
      (hΦ'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hs, ht⟩)
      ((integrableOn_icc_of_memLp v).mono_set
        fun t (ht : t ∈ Set.Icc c d) ↦ ⟨hc0.trans ht.1, ht.2.trans hd1⟩) isCompact_Icc
  have hrew : slope (fun u ↦ ∫ t in Set.Icc c d, Φ (u, t) * v t) s s' -
      ∫ t in Set.Icc c d, Φ' (s, t) * v t =
      ∫ t in Set.Icc c d, ((s' - s)⁻¹ * (Φ (s', t) - Φ (s, t)) - Φ' (s, t)) * v t := by
    rw [slope_def_field]
    have h1 := integral_sub hint_s'.integrable hint_s.integrable
    have h2 := integral_const_mul (μ := volume.restrict (Set.Icc c d)) (s' - s)⁻¹
      (fun t ↦ Φ (s', t) * v t - Φ (s, t) * v t)
    have h3 := integral_sub
      (f := fun t ↦ (s' - s)⁻¹ * (Φ (s', t) * v t - Φ (s, t) * v t))
      (g := fun t ↦ Φ' (s, t) * v t)
      ((hint_s'.sub hint_s).const_mul (s' - s)⁻¹) hint_d.integrable
    rw [div_eq_mul_inv, mul_comm _ (s' - s)⁻¹, ← h1, ← h2, ← h3]
    refine setIntegral_congr_ae measurableSet_Icc (ae_of_all _ fun t _ ↦ by ring)
  rw [dist_eq_norm, hrew]
  have hpt : ∀ t ∈ Set.Icc c d,
      |(s' - s)⁻¹ * (Φ (s', t) - Φ (s, t)) - Φ' (s, t)| ≤ ε / D := fun t ht ↦ by
    have hmin_le : min s s' < max s s' := min_lt_max.mpr (Ne.symm hs'_ne)
    have hsub_seg : Set.Icc (min s s') (max s s') ⊆ Set.Icc a b := fun u hu ↦
      ⟨(le_min hs.1 hs'_ab.1).trans hu.1, hu.2.trans (max_le hs.2 hs'_ab.2)⟩
    have hcont_seg : ContinuousOn (fun u ↦ Φ (u, t)) (Set.Icc (min s s') (max s s')) :=
      (hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu ↦ ⟨hu, ht⟩).mono hsub_seg
    have hder_seg : ∀ u ∈ Set.Ioo (min s s') (max s s'),
        HasDerivAt (fun w ↦ Φ (w, t)) (Φ' (u, t)) u := fun u hu ↦ by
      have hu_ab : u ∈ Set.Icc a b := hsub_seg ⟨hu.1.le, hu.2.le⟩
      exact ((hΦ_deriv t ht u hu_ab).mono hsub_seg).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun u ↦ Φ (u, t))
      (fun u ↦ Φ' (u, t)) hmin_le hcont_seg hder_seg
    have hξ_ab : ξ ∈ Set.Icc a b := hsub_seg ⟨hξ.1.le, hξ.2.le⟩
    have hslope_eq : (s' - s)⁻¹ * (Φ (s', t) - Φ (s, t)) = Φ' (ξ, t) := by
      rcases lt_or_gt_of_ne hs'_ne with hlt | hgt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hmvt
        have h1 : (s - s')⁻¹ * (Φ (s, t) - Φ (s', t)) = Φ' (ξ, t) := by
          rw [hmvt]; field_simp [sub_ne_zero.mpr hlt.ne']
        calc (s' - s)⁻¹ * (Φ (s', t) - Φ (s, t))
            = (s - s')⁻¹ * (Φ (s, t) - Φ (s', t)) := by
                field_simp [hne, sub_ne_zero.mpr hlt.ne']; ring
          _ = Φ' (ξ, t) := h1
      · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hmvt
        rw [hmvt]; field_simp [hne]
    rw [hslope_eq]
    have hξ_dist : dist (⟨(ξ, t), ⟨hξ_ab, ht⟩⟩ : Kbox) ⟨(s, t), ⟨hs, ht⟩⟩ < δ := by
      have h1 : dist (ξ, t) (s, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have habs_le : |ξ - s| ≤ |s' - s| := by
          rcases lt_or_gt_of_ne hs'_ne with hlt | hgt
          · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hξ
            rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hlt)]
            linarith [hξ.1]
          · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hξ
            rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hgt)]
            linarith [hξ.2]
        exact habs_le.trans_lt (by simpa [Real.dist_eq] using hs'_dist)
      exact h1
    simpa [Real.dist_eq] using (hb hξ_dist).le
  have hle := norm_setIntegral_Icc_le_of_ae_lp_le hcd hc0 hd1 v hpt (div_pos hε hD).le
  calc ‖∫ t in Set.Icc c d, ((s' - s)⁻¹ * (Φ (s', t) - Φ (s, t)) - Φ' (s, t)) * v t‖
      ≤ (ε / D * ‖v‖) * (d - c) := hle
    _ = ε * ((‖v‖ * (d - c)) / ((‖v‖ + 1) * (d - c + 1))) := by dsimp [D]; ring
    _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one hD]
        exact mul_lt_mul'' (lt_add_one _) (lt_add_one _) (norm_nonneg v) (sub_nonneg.mpr hcd)
    _ = ε := mul_one ε

/-! ### 2. Cellwise residual representation and midpoint second-derivative cancellation -/

/-- Pointwise bound `|greenGlue κ₁ κ₂ p| ≤ greenConstC13 κ₁ κ₂` on `[0, 1] × [0, 1]`. -/
theorem abs_greenGlue_le_greenConstC13 {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    |greenGlue κ₁ κ₂ p| ≤ greenConstC13 κ₁ κ₂ := by
  rw [greenGlue_def]
  split_ifs with hle
  · have h := abs_partialDeriv2D_lowerTriangle_le_greenConstC13 κ₁ κ₂ hκ.1
      (j := 0) (k := 0) (p := p) (by norm_num) (by norm_num) (Nat.zero_le α)
      ⟨hp.2.1, hle, hp.1.2⟩
    rwa [partialDeriv2D_zero_zero] at h
  · have h := abs_partialDeriv2D_upperTriangle_le_greenConstC13 κ₁ κ₂ hκ.2.1
      (j := 0) (k := 0) (p := p) (by norm_num) (by norm_num) (Nat.zero_le α)
      ⟨hp.1.1, (not_le.mp hle).le, hp.2.2⟩
    rwa [partialDeriv2D_zero_zero] at h

/-- First-order `L^∞` error bound `‖x - P_{n,0} x‖_∞ ≤ ‖x‖_{2,∞} h` for `x ∈ C^2([0, 1])`. -/
theorem norm_sub_piecewiseInterpProj_zero_le_cNormIcc {n : ℕ} (hn : 0 < n)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    ‖continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)‖ ≤
      cNormIcc 2 (Set.IccExtend zero_le_one x) * meshStep n := by
  let xExt := Set.IccExtend zero_le_one x
  have hproj := norm_sub_piecewiseInterpProj_le_of_contDiffOn_one (r := 0) hn
    (hx.of_le (by norm_num)) (coeFn_continuousToLpInftyIcc x)
  rw [refLebesgueConst_zero, one_mul] at hproj
  have hsup : sSup ((fun t ↦ |derivWithin xExt (Set.Icc (0 : ℝ) 1) t|) '' Set.Icc (0 : ℝ) 1) =
      derivSupNormIcc 1 xExt := by
    rw [derivSupNormIcc_def]; simp only [iteratedDerivWithin_one]
  rw [hsup] at hproj
  exact hproj.trans (mul_le_mul_of_nonneg_right
    (derivSupNormIcc_le_cNormIcc (by omega) xExt) (meshStep_nonneg n))

/-- Cellwise a.e. identity `(x - P_{n, 0} x)(t) = x(t) - x(m_j)` on `uniformSubinterval n j`. -/
theorem ae_eq_sub_piecewiseInterpProj_zero {n : ℕ} (j : Fin n)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
      (continuousToLpInftyIcc g - piecewiseInterpProj n 0 (continuousToLpInftyIcc g)) t =
        Set.IccExtend zero_le_one g t - Set.IccExtend zero_le_one g (uniformMidpoint n j) := by
  let gExt := Set.IccExtend zero_le_one g
  let m := uniformMidpoint n j
  filter_upwards [ae_eq_sub_piecewiseInterpProj_nodalPoly_mul (r := 0) j g] with t ht
  rw [ht]
  have hnod : nodalPoly n 0 j t = t - m := by
    rw [nodalPoly_def, Fin.prod_univ_one]
    have hmid : collocationNode n 0 j 0 = m := collocationNode_mid n 0 j
    rw [hmid]
  have hlist : List.ofFn (collocationNode n 0 j) ++ [t] = [m, t] := by
    simp [List.ofFn_succ, m]
  rw [hnod, hlist]
  rcases eq_or_ne t m with rfl | hne
  · simp [m]
  · rw [confluentDivDiff_pair_of_ne _ _ (Ne.symm hne),
      mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]

private lemma cell_secondDeriv_integral_le_of_lt {α n : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α) (hn : 0 < n) {j k : Fin n} (hkj : k.val < j.val)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    ‖∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)),
        partialDeriv2D 2 0 κ₁ lowerTriangle (uniformMidpoint n j, t) *
          (continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)) t‖ ≤
      greenConstC13 κ₁ κ₂ * cNormIcc 2 (Set.IccExtend zero_le_one x) * (meshStep n) ^ 3 := by
  let a := uniformGridNode n k.val; let b := uniformGridNode n (k.val + 1)
  let mk := uniformMidpoint n k; let mj := uniformMidpoint n j
  let xExt := Set.IccExtend zero_le_one x; let C := cNormIcc 2 xExt
  have hab : a ≤ b := (uniformGridNode_lt_succ hn k.val).le
  have hmk_ab : mk ∈ Set.Icc a b :=
    mem_uniformSubinterval_iff.mp (uniformMidpoint_mem_uniformSubinterval n k)
  have hsub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← uniformSubinterval_def]; exact uniformSubinterval_subset_Icc n k
  have hmj_Icc : mj ∈ Set.Icc (0 : ℝ) 1 :=
    uniformSubinterval_subset_Icc n j (uniformMidpoint_mem_uniformSubinterval n j)
  have hbmj : b ≤ mj := by
    have h1 : b ≤ uniformGridNode n j.val := monotone_uniformGridNode n (Nat.succ_le_of_lt hkj)
    have h2 := (mem_uniformSubinterval_iff.mp (uniformMidpoint_mem_uniformSubinterval n j)).1
    exact h1.trans h2
  have hC13 : 0 ≤ greenConstC13 κ₁ κ₂ := greenConstC13_nonneg κ₁ κ₂
  have hC : 0 ≤ C := cNormIcc_nonneg 2 xExt
  let D : ℝ → ℝ := fun t ↦ confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
    (List.ofFn (collocationNode n 0 k) ++ [t])
  let D' : ℝ → ℝ := fun t ↦ confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
    (List.ofFn (collocationNode n 0 k) ++ [t, t])
  let g : ℝ → ℝ := fun t ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (mj, t) * D t
  have hae_eq : (∫ t in a..b, partialDeriv2D 2 0 κ₁ lowerTriangle (mj, t) *
        (continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)) t) =
      ∫ t in a..b, g t * nodalPoly n 0 k t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← uniformSubinterval_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_sub_piecewiseInterpProj_nodalPoly_mul (r := 0) k x] with t ht
    simp only [ht, g, D, xExt]; ring
  rw [hae_eq]
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    ((continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle (by omega : 2 + 0 ≤ α)).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun t (ht : t ∈ Set.Icc a b) ↦ ⟨(hsub_ab ht).1, ht.2.trans hbmj, hmj_Icc.2⟩).mul
    ((continuousOn_confluentDivDiff_ofFn_append_singleton zero_lt_one
      (injective_collocationNode n 0 k) (collocationNode_mem_Icc n 0 k)
      (hx.of_le (by norm_num))).mono hsub_ab)
  refine cell_centered_nodalPoly_zero_integral_le hn k hg_cont (mul_nonneg hC13 hC)
    fun t ht_ab ↦ ?_
  refine (abs_sub_of_hasDerivWithinAt_Icc_le
    (g' := fun w ↦ partialDeriv2D 2 1 κ₁ lowerTriangle (mj, w) * D w +
      partialDeriv2D 2 0 κ₁ lowerTriangle (mj, w) * D' w)
    (M := (3 / 2 : ℝ) * (greenConstC13 κ₁ κ₂ * C))
    (fun w hw ↦ ?_) (fun w hw ↦ ?_)).trans_eq (by ring)
  · have hw_ab : w ∈ Set.Icc a b :=
      ⟨(le_min ht_ab.1 hmk_ab.1).trans hw.1, hw.2.trans (max_le ht_ab.2 hmk_ab.2)⟩
    have hw_Icc := hsub_ab hw_ab
    have hw_0m : w ∈ Set.Icc (0 : ℝ) mj := ⟨hw_Icc.1, hw_ab.2.trans hbmj⟩
    have hsub_0m : Set.Icc (min t mk) (max t mk) ⊆ Set.Icc (0 : ℝ) mj := fun z hz ↦
      ⟨(uniformGridNode_nonneg n k.val).trans ((le_min ht_ab.1 hmk_ab.1).trans hz.1),
        (hz.2.trans (max_le ht_ab.2 hmk_ab.2)).trans hbmj⟩
    have hk := (hasDerivWithinAt_partialDeriv2D_lowerTriangle_snd hκ.1 (j := 2) (k := 0)
      (by omega : 2 + 0 + 1 ≤ α) hmj_Icc hw_0m).mono hsub_0m
    have hd := (hasDerivWithinAt_confluentDivDiff_ofFn_append_singleton zero_lt_one
      (injective_collocationNode n 0 k) (collocationNode_mem_Icc n 0 k) hx hw_Icc).mono
        (hsub_0m.trans (Set.Icc_subset_Icc_right hmj_Icc.2))
    exact hk.mul hd
  · have hw_ab : w ∈ Set.Icc a b :=
      ⟨(le_min ht_ab.1 hmk_ab.1).trans hw.1, hw.2.trans (max_le ht_ab.2 hmk_ab.2)⟩
    have hw_Icc := hsub_ab hw_ab
    have hw_lt : (mj, w) ∈ lowerTriangle := ⟨hw_Icc.1, hw_ab.2.trans hbmj, hmj_Icc.2⟩
    obtain ⟨hd0, hd1⟩ := confluentDivDiff_zero_bounds k hx hw_Icc
    have hk21 := abs_partialDeriv2D_lowerTriangle_le_greenConstC13 κ₁ κ₂ hκ.1
      (j := 2) (k := 1) (p := (mj, w)) (by norm_num) (by norm_num) hα hw_lt
    have hk20 := abs_partialDeriv2D_lowerTriangle_le_greenConstC13 κ₁ κ₂ hκ.1
      (j := 2) (k := 0) (p := (mj, w)) (by norm_num) (by norm_num) (by omega) hw_lt
    calc |partialDeriv2D 2 1 κ₁ lowerTriangle (mj, w) * D w +
          partialDeriv2D 2 0 κ₁ lowerTriangle (mj, w) * D' w|
        ≤ |partialDeriv2D 2 1 κ₁ lowerTriangle (mj, w) * D w| +
            |partialDeriv2D 2 0 κ₁ lowerTriangle (mj, w) * D' w| := abs_add_le _ _
      _ = |partialDeriv2D 2 1 κ₁ lowerTriangle (mj, w)| * |D w| +
            |partialDeriv2D 2 0 κ₁ lowerTriangle (mj, w)| * |D' w| := by rw [abs_mul, abs_mul]
      _ ≤ greenConstC13 κ₁ κ₂ * C + greenConstC13 κ₁ κ₂ * ((1 / 2 : ℝ) * C) :=
          add_le_add (mul_le_mul hk21 hd0 (abs_nonneg _) hC13)
            (mul_le_mul hk20 hd1 (abs_nonneg _) hC13)
      _ = (3 / 2 : ℝ) * (greenConstC13 κ₁ κ₂ * C) := by ring

private lemma cell_secondDeriv_integral_le_of_gt {α n : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α) (hn : 0 < n) {j k : Fin n} (hjk : j.val < k.val)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1)) :
    ‖∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)),
        partialDeriv2D 2 0 κ₂ upperTriangle (uniformMidpoint n j, t) *
          (continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)) t‖ ≤
      greenConstC13 κ₁ κ₂ * cNormIcc 2 (Set.IccExtend zero_le_one x) * (meshStep n) ^ 3 := by
  let a := uniformGridNode n k.val; let b := uniformGridNode n (k.val + 1)
  let mk := uniformMidpoint n k; let mj := uniformMidpoint n j
  let xExt := Set.IccExtend zero_le_one x; let C := cNormIcc 2 xExt
  have hab : a ≤ b := (uniformGridNode_lt_succ hn k.val).le
  have hmk_ab : mk ∈ Set.Icc a b :=
    mem_uniformSubinterval_iff.mp (uniformMidpoint_mem_uniformSubinterval n k)
  have hsub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← uniformSubinterval_def]; exact uniformSubinterval_subset_Icc n k
  have hmj_Icc : mj ∈ Set.Icc (0 : ℝ) 1 :=
    uniformSubinterval_subset_Icc n j (uniformMidpoint_mem_uniformSubinterval n j)
  have hmja : mj ≤ a := by
    have h1 := (mem_uniformSubinterval_iff.mp (uniformMidpoint_mem_uniformSubinterval n j)).2
    have h2 : uniformGridNode n (j.val + 1) ≤ a :=
      monotone_uniformGridNode n (Nat.succ_le_of_lt hjk)
    exact h1.trans h2
  have hC13 : 0 ≤ greenConstC13 κ₁ κ₂ := greenConstC13_nonneg κ₁ κ₂
  have hC : 0 ≤ C := cNormIcc_nonneg 2 xExt
  let D : ℝ → ℝ := fun t ↦ confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
    (List.ofFn (collocationNode n 0 k) ++ [t])
  let D' : ℝ → ℝ := fun t ↦ confluentDivDiff (Set.Icc (0 : ℝ) 1) xExt
    (List.ofFn (collocationNode n 0 k) ++ [t, t])
  let g : ℝ → ℝ := fun t ↦ partialDeriv2D 2 0 κ₂ upperTriangle (mj, t) * D t
  have hae_eq : (∫ t in a..b, partialDeriv2D 2 0 κ₂ upperTriangle (mj, t) *
        (continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)) t) =
      ∫ t in a..b, g t * nodalPoly n 0 k t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← uniformSubinterval_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_sub_piecewiseInterpProj_nodalPoly_mul (r := 0) k x] with t ht
    simp only [ht, g, D, xExt]; ring
  rw [hae_eq]
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    ((continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle (by omega : 2 + 0 ≤ α)).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun t (ht : t ∈ Set.Icc a b) ↦ ⟨hmj_Icc.1, hmja.trans ht.1, (hsub_ab ht).2⟩).mul
    ((continuousOn_confluentDivDiff_ofFn_append_singleton zero_lt_one
      (injective_collocationNode n 0 k) (collocationNode_mem_Icc n 0 k)
      (hx.of_le (by norm_num))).mono hsub_ab)
  refine cell_centered_nodalPoly_zero_integral_le hn k hg_cont (mul_nonneg hC13 hC)
    fun t ht_ab ↦ ?_
  refine (abs_sub_of_hasDerivWithinAt_Icc_le
    (g' := fun w ↦ partialDeriv2D 2 1 κ₂ upperTriangle (mj, w) * D w +
      partialDeriv2D 2 0 κ₂ upperTriangle (mj, w) * D' w)
    (M := (3 / 2 : ℝ) * (greenConstC13 κ₁ κ₂ * C))
    (fun w hw ↦ ?_) (fun w hw ↦ ?_)).trans_eq (by ring)
  · have hw_ab : w ∈ Set.Icc a b :=
      ⟨(le_min ht_ab.1 hmk_ab.1).trans hw.1, hw.2.trans (max_le ht_ab.2 hmk_ab.2)⟩
    have hw_Icc := hsub_ab hw_ab
    have hw_m1 : w ∈ Set.Icc mj 1 := ⟨hmja.trans hw_ab.1, hw_Icc.2⟩
    have hsub_m1 : Set.Icc (min t mk) (max t mk) ⊆ Set.Icc mj 1 := fun z hz ↦
      ⟨hmja.trans ((le_min ht_ab.1 hmk_ab.1).trans hz.1),
        (hsub_ab ⟨(le_min ht_ab.1 hmk_ab.1).trans hz.1,
          hz.2.trans (max_le ht_ab.2 hmk_ab.2)⟩).2⟩
    have hk := (hasDerivWithinAt_partialDeriv2D_upperTriangle_snd hκ.2.1 (j := 2) (k := 0)
      (by omega : 2 + 0 + 1 ≤ α) hmj_Icc hw_m1).mono hsub_m1
    have hd := (hasDerivWithinAt_confluentDivDiff_ofFn_append_singleton zero_lt_one
      (injective_collocationNode n 0 k) (collocationNode_mem_Icc n 0 k) hx hw_Icc).mono
        (hsub_m1.trans (Set.Icc_subset_Icc_left hmj_Icc.1))
    exact hk.mul hd
  · have hw_ab : w ∈ Set.Icc a b :=
      ⟨(le_min ht_ab.1 hmk_ab.1).trans hw.1, hw.2.trans (max_le ht_ab.2 hmk_ab.2)⟩
    have hw_Icc := hsub_ab hw_ab
    have hw_ut : (mj, w) ∈ upperTriangle := ⟨hmj_Icc.1, hmja.trans hw_ab.1, hw_Icc.2⟩
    obtain ⟨hd0, hd1⟩ := confluentDivDiff_zero_bounds k hx hw_Icc
    have hk21 := abs_partialDeriv2D_upperTriangle_le_greenConstC13 κ₁ κ₂ hκ.2.1
      (j := 2) (k := 1) (p := (mj, w)) (by norm_num) (by norm_num) hα hw_ut
    have hk20 := abs_partialDeriv2D_upperTriangle_le_greenConstC13 κ₁ κ₂ hκ.2.1
      (j := 2) (k := 0) (p := (mj, w)) (by norm_num) (by norm_num) (by omega) hw_ut
    calc |partialDeriv2D 2 1 κ₂ upperTriangle (mj, w) * D w +
          partialDeriv2D 2 0 κ₂ upperTriangle (mj, w) * D' w|
        ≤ |partialDeriv2D 2 1 κ₂ upperTriangle (mj, w) * D w| +
            |partialDeriv2D 2 0 κ₂ upperTriangle (mj, w) * D' w| := abs_add_le _ _
      _ = |partialDeriv2D 2 1 κ₂ upperTriangle (mj, w)| * |D w| +
            |partialDeriv2D 2 0 κ₂ upperTriangle (mj, w)| * |D' w| := by rw [abs_mul, abs_mul]
      _ ≤ greenConstC13 κ₁ κ₂ * C + greenConstC13 κ₁ κ₂ * ((1 / 2 : ℝ) * C) :=
          add_le_add (mul_le_mul hk21 hd0 (abs_nonneg _) hC13)
            (mul_le_mul hk20 hd1 (abs_nonneg _) hC13)
      _ = (3 / 2 : ℝ) * (greenConstC13 κ₁ κ₂ * C) := by ring

/-- Midpoint `O(h^2)` cancellation estimate for the smooth second-derivative integral of
`K (I - P_{n, 0}) x` when `3 ≤ α` and `x ∈ C^2([0, 1])`. -/
theorem midpoint_secondDeriv_bound {α n : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α) (hn : 0 < n)
    {x : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hx : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1))
    (j : Fin n) :
    let u := continuousToLpInftyIcc x - piecewiseInterpProj n 0 (continuousToLpInftyIcc x)
    let s := uniformMidpoint n j
    |(∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * u t) +
      ∫ t in Set.Icc s 1, partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * u t| ≤
      2 * greenConstC13 κ₁ κ₂ * cNormIcc 2 (Set.IccExtend zero_le_one x) *
        (meshStep n) ^ 2 := by
  intro u s
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    uniformSubinterval_subset_Icc n j (uniformMidpoint_mem_uniformSubinterval n j)
  let xExt := Set.IccExtend zero_le_one x
  let C13 := greenConstC13 κ₁ κ₂
  let Cx := cNormIcc 2 xExt
  have hC13 : 0 ≤ C13 := greenConstC13_nonneg κ₁ κ₂
  have hCx : 0 ≤ Cx := cNormIcc_nonneg 2 xExt
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  let Φ : ℝ → ℝ := fun t ↦ if t ≤ s then partialDeriv2D 2 0 κ₁ lowerTriangle (s, t)
    else partialDeriv2D 2 0 κ₂ upperTriangle (s, t)
  have hint1 : IntegrableOn (fun t ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * u t)
      (Set.Icc (0 : ℝ) s) volume :=
    IntegrableOn.continuousOn_mul
      ((continuousOn_partialDeriv2D hκ.1 uniqueDiffOn_lowerTriangle (by omega : 2 + 0 ≤ α)).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s) ↦ ⟨ht.1, ht.2, hs.2⟩)
      ((integrableOn_icc_of_memLp u).mono_set
        fun t (ht : t ∈ Set.Icc (0 : ℝ) s) ↦ ⟨ht.1, ht.2.trans hs.2⟩) isCompact_Icc
  have hint2 : IntegrableOn (fun t ↦ partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * u t)
      (Set.Icc s 1) volume :=
    IntegrableOn.continuousOn_mul
      ((continuousOn_partialDeriv2D hκ.2.1 uniqueDiffOn_upperTriangle (by omega : 2 + 0 ≤ α)).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun t (ht : t ∈ Set.Icc s 1) ↦ ⟨hs.1, ht.1, ht.2⟩)
      ((integrableOn_icc_of_memLp u).mono_set
        fun t (ht : t ∈ Set.Icc s 1) ↦ ⟨hs.1.trans ht.1, ht.2⟩) isCompact_Icc
  have h1_eq : Set.EqOn (fun t ↦ Φ t * u t)
      (fun t ↦ partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * u t) (Set.Icc (0 : ℝ) s) :=
    fun t ht ↦ by simp [Φ, ht.2]
  have h2_ae : (fun t ↦ partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * u t)
      =ᵐ[volume.restrict (Set.Icc s 1)] fun t ↦ Φ t * u t := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    have hsing : ({s} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; simp
    filter_upwards [hsing] with t hne ht
    have hlt : s < t := lt_of_le_of_ne ht.1 (Ne.symm (by simpa using hne))
    simp [Φ, not_le.mpr hlt]
  have hint_all : IntegrableOn (fun t ↦ Φ t * u t) (Set.Icc (0 : ℝ) 1) volume := by
    have hu := (hint1.congr_fun h1_eq.symm measurableSet_Icc).union (hint2.congr_fun_ae h2_ae)
    rwa [Set.Icc_union_Icc_eq_Icc hs.1 hs.2] at hu
  have hsplit : (∫ t in Set.Icc (0 : ℝ) s, partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * u t) +
      (∫ t in Set.Icc s 1, partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * u t) =
      ∫ t in (0 : ℝ)..1, Φ t * u t := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      split_setIntegral_Icc_left hs.1 hs.2 hint_all]
    exact congrArg₂ (· + ·) (setIntegral_congr_fun measurableSet_Icc h1_eq).symm
      (integral_congr_ae h2_ae)
  rw [hsplit, ← Real.norm_eq_abs,
    intervalIntegral_eq_sum_uniformGridNode hn
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hint_all),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hdiag : ‖∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)), Φ t * u t‖ ≤
      C13 * Cx * (meshStep n) ^ 2 := by
    let aj := uniformGridNode n j.val
    let bj := uniformGridNode n (j.val + 1)
    have haj : aj ≤ bj := (uniformGridNode_lt_succ hn j.val).le
    have hsub_j : Set.Icc aj bj ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [← uniformSubinterval_def]; exact uniformSubinterval_subset_Icc n j
    have hu_norm := norm_sub_piecewiseInterpProj_zero_le_cNormIcc hn hx
    rw [intervalIntegral.integral_of_le haj, ← integral_Icc_eq_integral_Ioc]
    have hle := norm_setIntegral_Icc_le_of_ae_lp_le haj (uniformGridNode_nonneg n j.val)
      (uniformGridNode_le_one (Nat.succ_le_of_lt j.isLt)) u
      (f := Φ) (fun t ht ↦ by
        dsimp [Φ]; split_ifs with hts
        · exact abs_partialDeriv2D_lowerTriangle_le_greenConstC13 κ₁ κ₂ hκ.1
            (j := 2) (k := 0) (p := (s, t)) (by norm_num) (by norm_num) (by omega)
            ⟨(hsub_j ht).1, hts, hs.2⟩
        · exact abs_partialDeriv2D_upperTriangle_le_greenConstC13 κ₁ κ₂ hκ.2.1
            (j := 2) (k := 0) (p := (s, t)) (by norm_num) (by norm_num) (by omega)
            ⟨hs.1, (not_le.mp hts).le, (hsub_j ht).2⟩) hC13
    rw [uniformGridNode_succ_sub hn j.val] at hle
    calc ‖∫ t in Set.Icc aj bj, Φ t * u t‖
        ≤ C13 * ‖u‖ * meshStep n := hle
      _ ≤ C13 * (Cx * meshStep n) * meshStep n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_norm hC13) hh
      _ = C13 * Cx * (meshStep n) ^ 2 := by ring
  have hoff : ∀ k ∈ Finset.univ.erase j,
      ‖∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)), Φ t * u t‖ ≤
        C13 * Cx * (meshStep n) ^ 3 := fun k hk ↦ by
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    let ak := uniformGridNode n k.val
    let bk := uniformGridNode n (k.val + 1)
    have hak : ak ≤ bk := (uniformGridNode_lt_succ hn k.val).le
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hkj | hjk
    · have hbk_s : bk ≤ s :=
        (monotone_uniformGridNode n (Nat.succ_le_of_lt hkj)).trans
          (mem_uniformSubinterval_iff.mp (uniformMidpoint_mem_uniformSubinterval n j)).1
      have heq_k : (∫ t in ak..bk, Φ t * u t) =
          ∫ t in ak..bk, partialDeriv2D 2 0 κ₁ lowerTriangle (s, t) * u t := by
        rw [intervalIntegral.integral_of_le hak, intervalIntegral.integral_of_le hak,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        simp [Φ, ht.2.trans hbk_s]
      rw [heq_k]
      exact cell_secondDeriv_integral_le_of_lt hκ hα hn hkj hx
    · have hs_ak : s ≤ ak :=
        (mem_uniformSubinterval_iff.mp (uniformMidpoint_mem_uniformSubinterval n j)).2.trans
          (monotone_uniformGridNode n (Nat.succ_le_of_lt hjk))
      have heq_k : (∫ t in ak..bk, Φ t * u t) =
          ∫ t in ak..bk, partialDeriv2D 2 0 κ₂ upperTriangle (s, t) * u t := by
        rw [intervalIntegral.integral_of_le hak, intervalIntegral.integral_of_le hak,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_ae measurableSet_Icc ?_
        have hsing : ({ak} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; simp
        filter_upwards [hsing] with t hne_a ht
        have hlt : s < t := hs_ak.trans_lt (lt_of_le_of_ne ht.1 (Ne.symm (by simpa using hne_a)))
        simp [Φ, not_le.mpr hlt]
      rw [heq_k]
      exact cell_secondDeriv_integral_le_of_gt hκ hα hn hjk hx
  have hsum_off : ‖∑ k ∈ Finset.univ.erase j,
        ∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)), Φ t * u t‖ ≤
      C13 * Cx * (meshStep n) ^ 2 := by
    have hcard : (Finset.univ.erase j).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    calc ‖∑ k ∈ Finset.univ.erase j,
            ∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)), Φ t * u t‖
        ≤ ∑ k ∈ Finset.univ.erase j,
            ‖∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)), Φ t * u t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase j, C13 * Cx * (meshStep n) ^ 3 := Finset.sum_le_sum hoff
      _ = ((Finset.univ.erase j).card : ℝ) * (C13 * Cx * (meshStep n) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (C13 * Cx * (meshStep n) ^ 3) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (mul_nonneg (mul_nonneg hC13 hCx) (pow_nonneg hh 3))
      _ = C13 * Cx * (meshStep n) ^ 2 := by
          rw [pow_succ, meshStep_def]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp [hn_ne]
  calc ‖(∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)), Φ t * u t) +
          ∑ k ∈ Finset.univ.erase j,
            ∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)), Φ t * u t‖
      ≤ _ := norm_add_le _ _
    _ ≤ C13 * Cx * (meshStep n) ^ 2 + C13 * Cx * (meshStep n) ^ 2 := add_le_add hdiag hsum_off
    _ = 2 * C13 * Cx * (meshStep n) ^ 2 := by ring

end Papers.arxiv_2406_12343
