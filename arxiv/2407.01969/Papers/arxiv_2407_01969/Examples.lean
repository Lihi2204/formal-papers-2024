module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z.S. Boxonov, "Global Dynamics of a
   Discrete Mosquito Model with Allee Effect", arXiv:2407.01969 (v1),
   https://arxiv.org/abs/2407.01969v1. Original paper copyright (c) 2024 Z.S. Boxonov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2407_01969.GlobalDynamics

/-!
# Discrete Mosquito Model with Allee Effect: Concrete Parameter Regimes and Examples

This module verifies concrete non-degenerate parameter witnesses across all three bifurcation
regimes of `Papers.arxiv_2407_01969.mosquitoAlleeMap` (`arXiv:2407.01969v1`, Subsection 4.2):

- **Critical regime ($\beta = \nu$)**: $\alpha = 2/5$, $\beta = \frac{9}{4}(2 + \sqrt{3})$,
  $\gamma = 1$, $\mu = 3/5$, $d_0 = 1/2$, with coalesced tangent equilibrium
  $(x_1^*, y_1^*) = \left(\frac{3\sqrt{3}}{5}, 9 - 5\sqrt{3}\right)$, verifying initial points in
  $\Omega \setminus (\Omega_1 \cup \Omega_2)$ and convergence of $z_1^{(0)}, z_2^{(0)}$ to
  $(0, 0)$ and of $z_3^{(0)}, z_4^{(0)}$ to $(x_1^*, y_1^*)$.
- **Superthreshold bistable regime ($\beta > \nu$)**: $\alpha = 2/5$, $\beta = 9$, $\gamma = 1$,
  $\mu = 3/5$, $d_0 = 1/2$, with coexistence equilibria $(x_2^*, y_2^*) = (3/5, 1/4)$ and
  $(x_3^*, y_3^*) = (9/5, 3/7)$, verifying convergence of $z_1^{(0)}, z_2^{(0)}$ to $(0, 0)$ and
  of $z_3^{(0)}, z_4^{(0)}, z_5^{(0)}, z_6^{(0)}$ to $(9/5, 3/7)$.
- **Subthreshold extinction regime ($\beta < \nu$)**: $\alpha = 2/5$, $\beta = 1$, $\gamma = 1$,
  $\mu = 3/5$, $d_0 = 1/2$, proving global convergence to $(0, 0)$ from every initial point in
  `Papers.arxiv_2407_01969.nonnegQuadrant`.

## Main declarations

- `Papers.arxiv_2407_01969.example1_params_valid`, `Papers.arxiv_2407_01969.example1_threshold_eq`,
  `Papers.arxiv_2407_01969.example1_coexistencePtTan_eq`,
  `Papers.arxiv_2407_01969.example1_initPts_mem_diff`,
  `Papers.arxiv_2407_01969.example1_tendsto_z1`, `Papers.arxiv_2407_01969.example1_tendsto_z2`,
  `Papers.arxiv_2407_01969.example1_tendsto_z3`, `Papers.arxiv_2407_01969.example1_tendsto_z4`,
  `Papers.arxiv_2407_01969.example1_snd_limit_ne_alpha_div_mu`: exact threshold, equilibrium,
  set-membership, orbit-convergence, and limit-discrepancy results for the critical example.
- `Papers.arxiv_2407_01969.example2_params_valid`, `Papers.arxiv_2407_01969.example2_threshold_lt`,
  `Papers.arxiv_2407_01969.example2_coexistencePtLower_eq`,
  `Papers.arxiv_2407_01969.example2_coexistencePtUpper_eq`,
  `Papers.arxiv_2407_01969.example2_initPts_mem_diff`,
  `Papers.arxiv_2407_01969.example2_z6_mem_upperInvariantRegion`,
  `Papers.arxiv_2407_01969.example2_tendsto_z1`, `Papers.arxiv_2407_01969.example2_tendsto_z2`,
  `Papers.arxiv_2407_01969.example2_tendsto_z3`, `Papers.arxiv_2407_01969.example2_tendsto_z4`,
  `Papers.arxiv_2407_01969.example2_tendsto_z5`, `Papers.arxiv_2407_01969.example2_tendsto_z6`:
  exact threshold, equilibrium, region-membership, and orbit-convergence results for the bistable
  example.
- `Papers.arxiv_2407_01969.subthreshold_benchmark_lt`,
  `Papers.arxiv_2407_01969.subthreshold_benchmark_tendsto_zero`: concrete subthreshold
  ($\beta < \nu$) witness demonstrating global extinction across
  `Papers.arxiv_2407_01969.nonnegQuadrant`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.01969v1`, Subsection 4.2):

- Example 1 (critical regime, see `README.md`):
  `Papers.arxiv_2407_01969.example1_params_valid`, `Papers.arxiv_2407_01969.example1_threshold_eq`,
  `Papers.arxiv_2407_01969.example1_coexistencePtTan_eq`,
  `Papers.arxiv_2407_01969.example1_initPts_mem_diff`,
  `Papers.arxiv_2407_01969.example1_tendsto_z1`, `Papers.arxiv_2407_01969.example1_tendsto_z2`,
  `Papers.arxiv_2407_01969.example1_tendsto_z3`, `Papers.arxiv_2407_01969.example1_tendsto_z4`,
  `Papers.arxiv_2407_01969.example1_snd_limit_ne_alpha_div_mu`.
- Example 2 (bistable regime, see `README.md`):
  `Papers.arxiv_2407_01969.example2_params_valid`, `Papers.arxiv_2407_01969.example2_threshold_lt`,
  `Papers.arxiv_2407_01969.example2_coexistencePtLower_eq`,
  `Papers.arxiv_2407_01969.example2_coexistencePtUpper_eq`,
  `Papers.arxiv_2407_01969.example2_initPts_mem_diff`,
  `Papers.arxiv_2407_01969.example2_z6_mem_upperInvariantRegion`,
  `Papers.arxiv_2407_01969.example2_tendsto_z1`, `Papers.arxiv_2407_01969.example2_tendsto_z2`,
  `Papers.arxiv_2407_01969.example2_tendsto_z3`, `Papers.arxiv_2407_01969.example2_tendsto_z4`,
  `Papers.arxiv_2407_01969.example2_tendsto_z5`, `Papers.arxiv_2407_01969.example2_tendsto_z6`.
- Subthreshold benchmark ($\beta < \nu$):
  `Papers.arxiv_2407_01969.subthreshold_benchmark_lt`,
  `Papers.arxiv_2407_01969.subthreshold_benchmark_tendsto_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2407_01969

open PaperLib.Dynamics

section SharedHelpers

private lemma sqrt_three_bounds : (433 / 250 : ℝ) < √3 ∧ √3 < (17321 / 10000 : ℝ) := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 433 / 250)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17321 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma mosquitoAlleeMap_le_of_beta_le {α β₁ β₂ γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (hγ : 0 < γ) (hμ₁ : μ ≤ 1)
    (hαd₀ : α + d₀ ≤ 1) {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ nonnegQuadrant) (hz₂ : z₂ ∈ nonnegQuadrant) (hle : NorthEastLE z₁ z₂) :
    NorthEastLE (mosquitoAlleeMap α β₁ γ μ d₀ z₁) (mosquitoAlleeMap α β₂ γ μ d₀ z₂) := by
  have hcoop :=
    isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant hα hβ₁ hγ hμ₁ hαd₀ hz₁ hz₂ hle
  rcases northEastLE_iff.mp hcoop with ⟨hfst_le, hsnd_le⟩
  rcases mem_nonnegQuadrant_iff.mp hz₂ with ⟨_, hy₂⟩
  have hγy₂ : 0 < γ + z₂.2 := by linarith
  have hβ_fst :
      (mosquitoAlleeMap α β₁ γ μ d₀ z₂).1 ≤ (mosquitoAlleeMap α β₂ γ μ d₀ z₂).1 := by
    simp only [mosquitoAlleeMap_fst]
    have hdiff : 0 ≤ (β₂ - β₁) * z₂.2 ^ 2 / (γ + z₂.2) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hβ) (sq_nonneg _)) hγy₂.le
    have hid : β₂ * z₂.2 ^ 2 / (γ + z₂.2) - β₁ * z₂.2 ^ 2 / (γ + z₂.2) =
        (β₂ - β₁) * z₂.2 ^ 2 / (γ + z₂.2) := by ring
    linarith
  have hβ_snd :
      (mosquitoAlleeMap α β₁ γ μ d₀ z₂).2 = (mosquitoAlleeMap α β₂ γ μ d₀ z₂).2 := by
    simp only [mosquitoAlleeMap_snd]
  exact northEastLE_iff.mpr ⟨hfst_le.trans hβ_fst, hsnd_le.trans hβ_snd.le⟩

end SharedHelpers

/-! ### 1. Critical Regime Example (`β = ν`) -/

section Example1

/-- Standing parameter positivity and survival hypotheses hold for the critical parameter tuple
$\alpha = 2/5$, $\beta = \frac{9}{4}(2 + \sqrt{3})$, $\gamma = 1$, $\mu = 3/5$, $d_0 = 1/2$. -/
theorem example1_params_valid :
    (0 : ℝ) < 2 / 5 ∧ (0 : ℝ) < (9 / 4 : ℝ) * (2 + √3) ∧ (0 : ℝ) < 1 ∧
      (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧ (2 / 5 : ℝ) + 1 / 2 ≤ 1 := by
  have hsqrt : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  refine ⟨by norm_num, by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- For $\alpha = 2/5$, $\gamma = 1$, $\mu = 3/5$, and $d_0 = 1/2$, the critical Allee threshold
`Dynamics.alleeThreshold` equals $\frac{9}{4}(2 + \sqrt{3})$. -/
theorem example1_threshold_eq :
    alleeThreshold (2 / 5) 1 (3 / 5) (1 / 2) = (9 / 4 : ℝ) * (2 + √3) := by
  rw [alleeThreshold_def]
  have h1 : (1 / 2 : ℝ) * 1 * (3 / 5) = 3 / 10 := by norm_num
  have h2 : ((2 / 5 : ℝ) + 1 / 2) * (2 / 5 + 1 * (3 / 5)) = 9 / 10 := by norm_num
  rw [h1, h2, Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num)]
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h10_sq : (√(10 : ℝ)) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h3_sq : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h10_ne : √(10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [h9]
  field_simp [h10_ne]
  ring_nf
  rw [h10_sq, h3_sq]
  ring

/-- At $\alpha = 2/5$, $\gamma = 1$, $\mu = 3/5$, and $d_0 = 1/2$, the tangent coexistence fixed
point `Dynamics.coexistencePtTan` equals $\left(\frac{3\sqrt{3}}{5}, 9 - 5\sqrt{3}\right)$. -/
theorem example1_coexistencePtTan_eq :
    coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2) = (3 * √3 / 5, 9 - 5 * √3) := by
  have hfst : coexistenceCoordTan (2 / 5) 1 (3 / 5) (1 / 2) = 3 * √3 / 5 := by
    rw [coexistenceCoordTan_def]
    have harg : (1 : ℝ) * (3 / 5) * (2 / 5 + 1 / 2) / (1 / 2 * (2 / 5 + 1 * (3 / 5))) =
        (3 / 5) ^ 2 * 3 := by norm_num
    rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring
  have hsnd : adultEquilibriumOfLarvae (2 / 5) (3 / 5) (3 * √3 / 5) = 9 - 5 * √3 := by
    rw [adultEquilibriumOfLarvae_apply, div_eq_iff (by positivity)]
    have h3_sq : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h3_sq]
    ring
  rw [coexistencePtTan_def, hfst, hsnd]

private lemma example1_upperX_bounds :
    (447 / 100 : ℝ) < absorbingUpperX (2 / 5) ((9 / 4 : ℝ) * (2 + √3)) 1 (3 / 5) (1 / 2) := by
  rw [absorbingUpperX_def]
  have hlo := sqrt_three_bounds.1
  have hsimp : (2 / 5 : ℝ) ^ 2 * ((9 / 4 : ℝ) * (2 + √3)) /
      ((3 / 5) * (1 / 2) * (2 / 5 + 1 * (3 / 5))) = (6 / 5 : ℝ) * (2 + √3) := by
    ring
  rw [hsimp]
  linarith

private lemma example1_not_mem_regions {z : ℝ × ℝ}
    (hx0 : 0 ≤ z.1) (hy0 : 0 ≤ z.2)
    (hx_hi : z.1 ≤ 4) (hy_hi : z.2 ≤ 2 / 3)
    (hsplit : (z.1 < 3 * √3 / 5 ∧ 9 - 5 * √3 < z.2) ∨
      (3 * √3 / 5 < z.1 ∧ z.2 < 9 - 5 * √3)) :
    z ∈ absorbingBox (2 / 5) ((9 / 4 : ℝ) * (2 + √3)) 1 (3 / 5) (1 / 2) \
      (lowerInvariantRegion (2 / 5) ((9 / 4 : ℝ) * (2 + √3)) 1 (3 / 5) (1 / 2)
          (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2)) ∪
        upperInvariantRegion (2 / 5) ((9 / 4 : ℝ) * (2 + √3)) 1 (3 / 5) (1 / 2)
          (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2))) := by
  have hω₁ : z.1 ≤ absorbingUpperX (2 / 5) ((9 / 4 : ℝ) * (2 + √3)) 1 (3 / 5) (1 / 2) :=
    hx_hi.trans (by linarith [example1_upperX_bounds])
  have hω₂ : z.2 ≤ absorbingUpperY (2 / 5) (3 / 5) := by
    rw [absorbingUpperY_def]
    linarith
  refine ⟨mem_absorbingBox_iff.mpr ⟨⟨hx0, hω₁⟩, ⟨hy0, hω₂⟩⟩, ?_⟩
  rw [example1_coexistencePtTan_eq]
  rintro (hlow | hup)
  · have h1 := (mem_lowerInvariantRegion_iff.mp hlow).1.2
    rcases hsplit with ⟨hx_lt, hy_gt⟩ | ⟨hx_gt, _⟩
    · linarith
    · linarith
  · have h2 := (mem_upperInvariantRegion_iff.mp hup).1.2
    rcases hsplit with ⟨hx_lt, _⟩ | ⟨_, hy_lt⟩
    · linarith
    · linarith

/-- All four initial states $z_1^{(0)} = (1/10, 1/2)$, $z_2^{(0)} = (5/2, 1/10)$,
$z_3^{(0)} = (1/10, 3/5)$, and $z_4^{(0)} = (3, 1/10)$ lie in
$\Omega \setminus (\Omega_1(x_1^*, y_1^*) \cup \Omega_2(x_1^*, y_1^*))$. -/
theorem example1_initPts_mem_diff :
    let β := (9 / 4 : ℝ) * (2 + √3)
    let O1 := lowerInvariantRegion (2 / 5) β 1 (3 / 5) (1 / 2)
      (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2))
    let O2 := upperInvariantRegion (2 / 5) β 1 (3 / 5) (1 / 2)
      (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2))
    let Ω := absorbingBox (2 / 5) β 1 (3 / 5) (1 / 2)
    ((1 / 10 : ℝ), (1 / 2 : ℝ)) ∈ Ω \ (O1 ∪ O2) ∧
      ((5 / 2 : ℝ), (1 / 10 : ℝ)) ∈ Ω \ (O1 ∪ O2) ∧
      ((1 / 10 : ℝ), (3 / 5 : ℝ)) ∈ Ω \ (O1 ∪ O2) ∧
      ((3 : ℝ), (1 / 10 : ℝ)) ∈ Ω \ (O1 ∪ O2) := by
  have hlo := sqrt_three_bounds.1
  have hhi := sqrt_three_bounds.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact example1_not_mem_regions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by linarith, by linarith⟩)
  · exact example1_not_mem_regions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by linarith, by linarith⟩)
  · exact example1_not_mem_regions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by linarith, by linarith⟩)
  · exact example1_not_mem_regions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by linarith, by linarith⟩)

private lemma example1_tendsto_zero_of_step2_upper {z₀ z₁Bound : ℝ × ℝ}
    (hz₀ : z₀ ∈ nonnegQuadrant) (hz₁ : z₁Bound ∈ nonnegQuadrant)
    (hstep1 : NorthEastLE
      (mosquitoAlleeMap (2 / 5) ((9 / 4 : ℝ) * (2 + 17321 / 10000)) 1 (3 / 5) (1 / 2) z₀)
      z₁Bound)
    (hstep2 :
      (mosquitoAlleeMap (2 / 5) ((9 / 4 : ℝ) * (2 + 17321 / 10000)) 1 (3 / 5) (1 / 2) z₁Bound).1 <
        3 * (433 / 250 : ℝ) / 5 ∧
      (mosquitoAlleeMap (2 / 5) ((9 / 4 : ℝ) * (2 + 17321 / 10000)) 1 (3 / 5) (1 / 2) z₁Bound).2 <
        9 - 5 * (17321 / 10000 : ℝ))
    (hz₀_box : z₀ ∈ absorbingBox (2 / 5) ((9 / 4 : ℝ) * (2 + √3)) 1 (3 / 5) (1 / 2)) :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) ((9 / 4 : ℝ) * (2 + √3)) 1 (3 / 5) (1 / 2))^[n] z₀)
      Filter.atTop (nhds (0, 0)) := by
  have hp := example1_params_valid
  let β := (9 / 4 : ℝ) * (2 + √3)
  let βHi : ℝ := (9 / 4 : ℝ) * (2 + 17321 / 10000)
  have hβ_le : β ≤ βHi := by
    have hhi := sqrt_three_bounds.2
    dsimp only [β, βHi]
    linarith
  have hW₁_le : NorthEastLE (mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2) z₀) z₁Bound := by
    have h1 := mosquitoAlleeMap_le_of_beta_le hp.1 hp.2.1 hβ_le hp.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.2 hz₀ hz₀ (northEastLE_iff.mpr ⟨le_rfl, le_rfl⟩)
    exact ⟨h1.1.trans hstep1.1, h1.2.trans hstep1.2⟩
  have hW₁_quad : mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2) z₀ ∈ nonnegQuadrant :=
    mapsTo_mosquitoAlleeMap_nonnegQuadrant hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.2 hz₀
  have hW₂_le := mosquitoAlleeMap_le_of_beta_le hp.1 hp.2.1 hβ_le hp.2.2.1 hp.2.2.2.2.1
    hp.2.2.2.2.2.2 hW₁_quad hz₁ hW₁_le
  have hbox₂ : (mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] z₀ ∈
      absorbingBox (2 / 5) β 1 (3 / 5) (1 / 2) :=
    (mapsTo_mosquitoAlleeMap_absorbingBox hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2).iterate 2 hz₀_box
  have hquad₂ := absorbingBox_subset_nonnegQuadrant _ _ _ _ _ hbox₂
  have hlo := sqrt_three_bounds.1
  have hhi := sqrt_three_bounds.2
  have hlt1 : ((mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] z₀).1 <
      (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2)).1 := by
    rw [example1_coexistencePtTan_eq]
    have hle1 : ((mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] z₀).1 ≤
        (mosquitoAlleeMap (2 / 5) βHi 1 (3 / 5) (1 / 2) z₁Bound).1 := hW₂_le.1
    linarith [hstep2.1]
  have hlt2 : ((mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] z₀).2 <
      (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2)).2 := by
    rw [example1_coexistencePtTan_eq]
    have hle2 : ((mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] z₀).2 ≤
        (mosquitoAlleeMap (2 / 5) βHi 1 (3 / 5) (1 / 2) z₁Bound).2 := hW₂_le.2
    linarith [hstep2.2]
  have hmem_O1 : (mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] z₀ ∈
      lowerInvariantRegion (2 / 5) β 1 (3 / 5) (1 / 2)
        (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2)) :=
    mem_lowerInvariantRegion_iff.mpr
      ⟨⟨hbox₂, (mem_nonnegQuadrant_iff.mp hquad₂).1, hlt1.le,
          (mem_nonnegQuadrant_iff.mp hquad₂).2, hlt2.le⟩,
        fun heq ↦ hlt1.ne (congrArg Prod.fst heq)⟩
  have hbasin₂ := mem_discreteBasin_iff.mpr
    (tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_tan
      hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2
      example1_threshold_eq.symm hmem_O1)
  exact mem_discreteBasin_iff.mp ((iterate_mem_discreteBasin_iff 2).mp hbasin₂)

/-- In the critical regime ($\beta = \nu$), the orbit from $z_1^{(0)} = (1/10, 1/2)$ converges to
`(0, 0)`. -/
theorem example1_tendsto_z1 :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) ((9 / 4 : ℝ) * (2 + √3)) 1 (3 / 5) (1 / 2))^[n]
        (1 / 10, 1 / 2))
      Filter.atTop (nhds (0, 0)) := by
  refine example1_tendsto_zero_of_step2_upper (z₁Bound := (71 / 50, 6 / 25))
    (by norm_num) (by norm_num) ?_ ?_ example1_initPts_mem_diff.1.1
  · constructor <;> (simp only [mosquitoAlleeMap_fst, mosquitoAlleeMap_snd]; norm_num)
  · constructor <;> (simp only [mosquitoAlleeMap_fst, mosquitoAlleeMap_snd]; norm_num)

/-- In the critical regime ($\beta = \nu$), the orbit from $z_2^{(0)} = (5/2, 1/10)$ converges to
`(0, 0)`. -/
theorem example1_tendsto_z2 :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) ((9 / 4 : ℝ) * (2 + √3)) 1 (3 / 5) (1 / 2))^[n]
        (5 / 2, 1 / 10))
      Filter.atTop (nhds (0, 0)) := by
  refine example1_tendsto_zero_of_step2_upper (z₁Bound := (21 / 20, 41 / 125))
    (by norm_num) (by norm_num) ?_ ?_ example1_initPts_mem_diff.2.1.1
  · constructor <;> (simp only [mosquitoAlleeMap_fst, mosquitoAlleeMap_snd]; norm_num)
  · constructor <;> (simp only [mosquitoAlleeMap_fst, mosquitoAlleeMap_snd]; norm_num)

/-- In the critical regime ($\beta = \nu$), the orbit from $z_3^{(0)} = (1/10, 3/5)$ converges to
$(x_1^*, y_1^*) = (3\sqrt{3}/5, 9 - 5\sqrt{3})$. -/
theorem example1_tendsto_z3 :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) ((9 / 4 : ℝ) * (2 + √3)) 1 (3 / 5) (1 / 2))^[n]
        (1 / 10, 3 / 5))
      Filter.atTop (nhds (3 * √3 / 5, 9 - 5 * √3)) := by
  have hp := example1_params_valid
  let β := (9 / 4 : ℝ) * (2 + √3)
  let βLo : ℝ := (9 / 4 : ℝ) * (2 + 433 / 250)
  have hlo := sqrt_three_bounds.1
  have hhi := sqrt_three_bounds.2
  have hβLo_pos : 0 < βLo := by dsimp only [βLo]; norm_num
  have hβ_le : βLo ≤ β := by dsimp only [β, βLo]; linarith
  have hstep1 : NorthEastLE ((19 / 10 : ℝ), (27 / 100 : ℝ))
      (mosquitoAlleeMap (2 / 5) βLo 1 (3 / 5) (1 / 2) (1 / 10, 3 / 5)) := by
    constructor <;> (simp only [mosquitoAlleeMap_fst, mosquitoAlleeMap_snd]; norm_num)
  have hW₁_ge : NorthEastLE ((19 / 10 : ℝ), (27 / 100 : ℝ))
      (mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2) (1 / 10, 3 / 5)) := by
    have h1 := mosquitoAlleeMap_le_of_beta_le hp.1 hβLo_pos hβ_le hp.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.2 (z₁ := (1 / 10, 3 / 5)) (z₂ := (1 / 10, 3 / 5))
      (by norm_num) (by norm_num) (northEastLE_iff.mpr ⟨le_rfl, le_rfl⟩)
    exact ⟨hstep1.1.trans h1.1, hstep1.2.trans h1.2⟩
  have hW₁_quad : mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2) (1 / 10, 3 / 5) ∈ nonnegQuadrant :=
    mapsTo_mosquitoAlleeMap_nonnegQuadrant hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.2
      (by norm_num)
  have hW₂_ge := mosquitoAlleeMap_le_of_beta_le hp.1 hβLo_pos hβ_le hp.2.2.1 hp.2.2.2.2.1
    hp.2.2.2.2.2.2 (by norm_num) hW₁_quad hW₁_ge
  have hstep2_lo :
      3 * (17321 / 10000 : ℝ) / 5 <
        (mosquitoAlleeMap (2 / 5) βLo 1 (3 / 5) (1 / 2) (19 / 10, 27 / 100)).1 ∧
      9 - 5 * (433 / 250 : ℝ) <
        (mosquitoAlleeMap (2 / 5) βLo 1 (3 / 5) (1 / 2) (19 / 10, 27 / 100)).2 := by
    constructor <;> (simp only [mosquitoAlleeMap_fst, mosquitoAlleeMap_snd]; norm_num)
  have hbox₂ : (mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] (1 / 10, 3 / 5) ∈
      absorbingBox (2 / 5) β 1 (3 / 5) (1 / 2) :=
    (mapsTo_mosquitoAlleeMap_absorbingBox hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2).iterate 2 example1_initPts_mem_diff.2.2.1.1
  have hgt1 : (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2)).1 <
      ((mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] (1 / 10, 3 / 5)).1 := by
    rw [example1_coexistencePtTan_eq]
    have hge1 : (mosquitoAlleeMap (2 / 5) βLo 1 (3 / 5) (1 / 2) (19 / 10, 27 / 100)).1 ≤
        ((mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] (1 / 10, 3 / 5)).1 := hW₂_ge.1
    linarith [hstep2_lo.1]
  have hgt2 : (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2)).2 <
      ((mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] (1 / 10, 3 / 5)).2 := by
    rw [example1_coexistencePtTan_eq]
    have hge2 : (mosquitoAlleeMap (2 / 5) βLo 1 (3 / 5) (1 / 2) (19 / 10, 27 / 100)).2 ≤
        ((mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] (1 / 10, 3 / 5)).2 := hW₂_ge.2
    linarith [hstep2_lo.2]
  have hmem_O2 : (mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2))^[2] (1 / 10, 3 / 5) ∈
      upperInvariantRegion (2 / 5) β 1 (3 / 5) (1 / 2)
        (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2)) :=
    mem_upperInvariantRegion_iff.mpr
      ⟨⟨hbox₂, hgt1.le, (mem_absorbingBox_iff.mp hbox₂).1.2, hgt2.le,
          (mem_absorbingBox_iff.mp hbox₂).2.2⟩,
        fun heq ↦ hgt1.ne' (congrArg Prod.fst heq)⟩
  have hbasin₂ := mem_discreteBasin_iff.mpr
    (tendsto_mosquitoAlleeMap_tan_of_mem_upperInvariantRegion_tan
      hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2
      example1_threshold_eq.symm hmem_O2)
  rw [example1_coexistencePtTan_eq] at hbasin₂
  exact mem_discreteBasin_iff.mp ((iterate_mem_discreteBasin_iff 2).mp hbasin₂)

/-- In the critical regime ($\beta = \nu$), the orbit from $z_4^{(0)} = (3, 1/10)$ enters
$\Omega_2(x_1^*, y_1^*)$ in one step and converges to $(3\sqrt{3}/5, 9 - 5\sqrt{3})$. -/
theorem example1_tendsto_z4 :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) ((9 / 4 : ℝ) * (2 + √3)) 1 (3 / 5) (1 / 2))^[n]
        (3, 1 / 10))
      Filter.atTop (nhds (3 * √3 / 5, 9 - 5 * √3)) := by
  have hp := example1_params_valid
  let β := (9 / 4 : ℝ) * (2 + √3)
  have hlo := sqrt_three_bounds.1
  have hhi := sqrt_three_bounds.2
  have hbox₁ : mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2) (3, 1 / 10) ∈
      absorbingBox (2 / 5) β 1 (3 / 5) (1 / 2) :=
    mapsTo_mosquitoAlleeMap_absorbingBox hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 example1_initPts_mem_diff.2.2.2.1
  have hgt1 : (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2)).1 <
      (mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2) (3, 1 / 10)).1 := by
    rw [example1_coexistencePtTan_eq, mosquitoAlleeMap_fst]
    have hbirth_pos : 0 < β * (1 / 10 : ℝ) ^ 2 / (1 + 1 / 10) := by
      have hβ : 0 < β := hp.2.1
      positivity
    have hrest : (1 - 1 / 2 - (2 / 5 : ℝ) / (1 + 3)) * 3 = 6 / 5 := by norm_num
    linarith
  have hgt2 : (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2)).2 <
      (mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2) (3, 1 / 10)).2 := by
    rw [example1_coexistencePtTan_eq, mosquitoAlleeMap_snd]
    have hval : (2 / 5 : ℝ) * 3 / (1 + 3) + (1 - 3 / 5) * (1 / 10) = 17 / 50 := by norm_num
    linarith
  have hmem_O2 : mosquitoAlleeMap (2 / 5) β 1 (3 / 5) (1 / 2) (3, 1 / 10) ∈
      upperInvariantRegion (2 / 5) β 1 (3 / 5) (1 / 2)
        (coexistencePtTan (2 / 5) 1 (3 / 5) (1 / 2)) :=
    mem_upperInvariantRegion_iff.mpr
      ⟨⟨hbox₁, hgt1.le, (mem_absorbingBox_iff.mp hbox₁).1.2, hgt2.le,
          (mem_absorbingBox_iff.mp hbox₁).2.2⟩,
        fun heq ↦ hgt1.ne' (congrArg Prod.fst heq)⟩
  have hbasin₁ := mem_discreteBasin_iff.mpr
    (tendsto_mosquitoAlleeMap_tan_of_mem_upperInvariantRegion_tan
      hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2
      example1_threshold_eq.symm hmem_O2)
  rw [example1_coexistencePtTan_eq] at hbasin₁
  exact mem_discreteBasin_iff.mp (apply_mem_discreteBasin_iff.mp hbasin₁)

/-- For $\alpha = 2/5$ and $\mu = 3/5$, the absorbing-box ceiling $\alpha / \mu = 2/3$ is strictly
distinct from the critical equilibrium second coordinate $y_1^* = 9 - 5\sqrt{3}$. -/
theorem example1_snd_limit_ne_alpha_div_mu : (2 / 5 : ℝ) / (3 / 5) ≠ 9 - 5 * √3 := by
  have hlo := sqrt_three_bounds.1
  linarith

end Example1

/-! ### 2. Superthreshold Bistable Regime Example (`ν < β`) -/

section Example2

/-- Standing parameter positivity and survival hypotheses hold for the bistable parameter tuple
$\alpha = 2/5$, $\beta = 9$, $\gamma = 1$, $\mu = 3/5$, $d_0 = 1/2$. -/
theorem example2_params_valid :
    (0 : ℝ) < 2 / 5 ∧ (0 : ℝ) < 9 ∧ (0 : ℝ) < 1 ∧
      (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧ (2 / 5 : ℝ) + 1 / 2 ≤ 1 := by
  norm_num

/-- The birth rate $\beta = 9$ lies strictly above the critical Allee threshold
`alleeThreshold (2 / 5) 1 (3 / 5) (1 / 2)`. -/
theorem example2_threshold_lt : alleeThreshold (2 / 5) 1 (3 / 5) (1 / 2) < 9 := by
  rw [example1_threshold_eq]
  have hhi := sqrt_three_bounds.2
  linarith

private lemma example2_sqrt_discriminant :
    √(alleeDiscriminant (2 / 5) 9 1 (3 / 5) (1 / 2)) = 9 / 25 := by
  have hD : alleeDiscriminant (2 / 5) 9 1 (3 / 5) (1 / 2) = (9 / 25 : ℝ) ^ 2 := by
    rw [alleeDiscriminant_def, alleeQuadB_def]
    norm_num
  rw [hD, Real.sqrt_sq (by norm_num)]

/-- At $\alpha = 2/5$, $\beta = 9$, $\gamma = 1$, $\mu = 3/5$, and $d_0 = 1/2$, the lower
coexistence equilibrium `Dynamics.coexistencePtLower` equals `(3 / 5, 1 / 4)`. -/
theorem example2_coexistencePtLower_eq :
    coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2) = (3 / 5, 1 / 4) := by
  have hfst : coexistenceCoordLower (2 / 5) 9 1 (3 / 5) (1 / 2) = 3 / 5 := by
    rw [coexistenceCoordLower_def, example2_sqrt_discriminant]
    norm_num
  have hsnd : adultEquilibriumOfLarvae (2 / 5) (3 / 5) (3 / 5) = 1 / 4 := by
    rw [adultEquilibriumOfLarvae_apply]
    norm_num
  rw [coexistencePtLower_def, hfst, hsnd]

/-- At $\alpha = 2/5$, $\beta = 9$, $\gamma = 1$, $\mu = 3/5$, and $d_0 = 1/2$, the upper
coexistence equilibrium `Dynamics.coexistencePtUpper` equals `(9 / 5, 3 / 7)`. -/
theorem example2_coexistencePtUpper_eq :
    coexistencePtUpper (2 / 5) 9 1 (3 / 5) (1 / 2) = (9 / 5, 3 / 7) := by
  have hfst : coexistenceCoordUpper (2 / 5) 9 1 (3 / 5) (1 / 2) = 9 / 5 := by
    rw [coexistenceCoordUpper_def, example2_sqrt_discriminant]
    norm_num
  have hsnd : adultEquilibriumOfLarvae (2 / 5) (3 / 5) (9 / 5) = 3 / 7 := by
    rw [adultEquilibriumOfLarvae_apply]
    norm_num
  rw [coexistencePtUpper_def, hfst, hsnd]

private lemma example2_not_mem_regions {z : ℝ × ℝ}
    (hx0 : 0 ≤ z.1) (hy0 : 0 ≤ z.2)
    (hx_hi : z.1 ≤ 24 / 5) (hy_hi : z.2 ≤ 2 / 3)
    (hsplit : (z.1 < 3 / 5 ∧ 1 / 4 < z.2) ∨ (3 / 5 < z.1 ∧ z.2 < 1 / 4)) :
    z ∈ absorbingBox (2 / 5) 9 1 (3 / 5) (1 / 2) \
      (lowerInvariantRegion (2 / 5) 9 1 (3 / 5) (1 / 2)
          (coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2)) ∪
        upperInvariantRegion (2 / 5) 9 1 (3 / 5) (1 / 2)
          (coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2))) := by
  have hω₁ : absorbingUpperX (2 / 5) 9 1 (3 / 5) (1 / 2) = 24 / 5 := by
    rw [absorbingUpperX_def]; norm_num
  have hω₂ : absorbingUpperY (2 / 5) (3 / 5) = 2 / 3 := by
    rw [absorbingUpperY_def]; norm_num
  refine ⟨mem_absorbingBox_iff.mpr ⟨⟨hx0, hω₁ ▸ hx_hi⟩, ⟨hy0, hω₂ ▸ hy_hi⟩⟩, ?_⟩
  rw [example2_coexistencePtLower_eq]
  rintro (hlow | hup)
  · have h1 := (mem_lowerInvariantRegion_iff.mp hlow).1.2
    rcases hsplit with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · have h2 := (mem_upperInvariantRegion_iff.mp hup).1.2
    rcases hsplit with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- The five initial states $z_1^{(0)} = (1/10, 3/10)$, $z_2^{(0)} = (1, 1/10)$,
$z_3^{(0)} = (1/2, 1/2)$, $z_4^{(0)} = (1/2, 33/50)$, and $z_5^{(0)} = (2, 1/10)$ lie in
$\Omega \setminus (\Omega_1(x_2^*, y_2^*) \cup \Omega_2(x_2^*, y_2^*))$. -/
theorem example2_initPts_mem_diff :
    let O1 := lowerInvariantRegion (2 / 5) 9 1 (3 / 5) (1 / 2)
      (coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2))
    let O2 := upperInvariantRegion (2 / 5) 9 1 (3 / 5) (1 / 2)
      (coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2))
    let Ω := absorbingBox (2 / 5) 9 1 (3 / 5) (1 / 2)
    ((1 / 10 : ℝ), (3 / 10 : ℝ)) ∈ Ω \ (O1 ∪ O2) ∧
      ((1 : ℝ), (1 / 10 : ℝ)) ∈ Ω \ (O1 ∪ O2) ∧
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Ω \ (O1 ∪ O2) ∧
      ((1 / 2 : ℝ), (33 / 50 : ℝ)) ∈ Ω \ (O1 ∪ O2) ∧
      ((2 : ℝ), (1 / 10 : ℝ)) ∈ Ω \ (O1 ∪ O2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact example2_not_mem_regions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact example2_not_mem_regions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩)
  · exact example2_not_mem_regions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact example2_not_mem_regions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩)
  · exact example2_not_mem_regions (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩)

/-- The sixth initial state $z_6^{(0)} = (4, 3/10)$ already lies in $\Omega_2(x_2^*, y_2^*)$. -/
theorem example2_z6_mem_upperInvariantRegion :
    ((4 : ℝ), (3 / 10 : ℝ)) ∈
      upperInvariantRegion (2 / 5) 9 1 (3 / 5) (1 / 2)
        (coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2)) := by
  rw [mem_upperInvariantRegion_iff, mem_absorbingBox_iff, absorbingUpperX_def, absorbingUpperY_def,
    example2_coexistencePtLower_eq]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro heq
  have hfst := congrArg Prod.fst heq
  norm_num at hfst

private lemma example2_tendsto_zero_of_step {k : ℕ} {z₀ : ℝ × ℝ}
    (hz₀_box : z₀ ∈ absorbingBox (2 / 5) 9 1 (3 / 5) (1 / 2))
    (hlt : ((mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[k] z₀).1 < 3 / 5 ∧
      ((mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[k] z₀).2 ≤ 1 / 4) :
    Filter.Tendsto (fun n ↦ (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[n] z₀)
      Filter.atTop (nhds (0, 0)) := by
  have hp := example2_params_valid
  have hbox_k : (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[k] z₀ ∈
      absorbingBox (2 / 5) 9 1 (3 / 5) (1 / 2) :=
    (mapsTo_mosquitoAlleeMap_absorbingBox hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2).iterate k hz₀_box
  have hquad_k := absorbingBox_subset_nonnegQuadrant _ _ _ _ _ hbox_k
  have hmem : (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[k] z₀ ∈
      lowerInvariantRegion (2 / 5) 9 1 (3 / 5) (1 / 2)
        (coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2)) := by
    rw [mem_lowerInvariantRegion_iff, example2_coexistencePtLower_eq]
    refine ⟨⟨hbox_k, (mem_nonnegQuadrant_iff.mp hquad_k).1, hlt.1.le,
        (mem_nonnegQuadrant_iff.mp hquad_k).2, hlt.2⟩,
      fun heq ↦ hlt.1.ne (congrArg Prod.fst heq)⟩
  have hbasin := mem_discreteBasin_iff.mpr
    (tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_lower
      hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2
      example2_threshold_lt hmem)
  exact mem_discreteBasin_iff.mp ((iterate_mem_discreteBasin_iff k).mp hbasin)

private lemma example2_tendsto_upper_of_step {k : ℕ} {z₀ : ℝ × ℝ}
    (hz₀_box : z₀ ∈ absorbingBox (2 / 5) 9 1 (3 / 5) (1 / 2))
    (hgt : 3 / 5 < ((mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[k] z₀).1 ∧
      1 / 4 ≤ ((mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[k] z₀).2) :
    Filter.Tendsto (fun n ↦ (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[n] z₀)
      Filter.atTop (nhds (9 / 5, 3 / 7)) := by
  have hp := example2_params_valid
  have hbox_k : (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[k] z₀ ∈
      absorbingBox (2 / 5) 9 1 (3 / 5) (1 / 2) :=
    (mapsTo_mosquitoAlleeMap_absorbingBox hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2).iterate k hz₀_box
  have hmem : (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[k] z₀ ∈
      upperInvariantRegion (2 / 5) 9 1 (3 / 5) (1 / 2)
        (coexistencePtLower (2 / 5) 9 1 (3 / 5) (1 / 2)) := by
    rw [mem_upperInvariantRegion_iff, example2_coexistencePtLower_eq]
    refine ⟨⟨hbox_k, hgt.1.le, (mem_absorbingBox_iff.mp hbox_k).1.2,
        hgt.2, (mem_absorbingBox_iff.mp hbox_k).2.2⟩,
      fun heq ↦ hgt.1.ne' (congrArg Prod.fst heq)⟩
  have hbasin := mem_discreteBasin_iff.mpr
    (tendsto_mosquitoAlleeMap_upper_of_mem_upperInvariantRegion_lower
      hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2
      example2_threshold_lt hmem)
  rw [example2_coexistencePtUpper_eq] at hbasin
  exact mem_discreteBasin_iff.mp ((iterate_mem_discreteBasin_iff k).mp hbasin)

/-- In the bistable regime ($\beta > \nu$), the orbit from $z_1^{(0)} = (1/10, 3/10)$ enters
$\Omega_1(x_2^*, y_2^*)$ in two steps and converges to `(0, 0)`. -/
theorem example2_tendsto_z1 :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[n] (1 / 10, 3 / 10))
      Filter.atTop (nhds (0, 0)) := by
  refine example2_tendsto_zero_of_step (k := 2) example2_initPts_mem_diff.1.1 ?_
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    mosquitoAlleeMap_fst, mosquitoAlleeMap_snd]
  norm_num

/-- In the bistable regime ($\beta > \nu$), the orbit from $z_2^{(0)} = (1, 1/10)$ enters
$\Omega_1(x_2^*, y_2^*)$ in one step and converges to `(0, 0)`. -/
theorem example2_tendsto_z2 :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[n] (1, 1 / 10))
      Filter.atTop (nhds (0, 0)) := by
  refine example2_tendsto_zero_of_step (k := 1) example2_initPts_mem_diff.2.1.1 ?_
  simp only [Function.iterate_one, mosquitoAlleeMap_fst, mosquitoAlleeMap_snd]
  norm_num

/-- In the bistable regime ($\beta > \nu$), the orbit from $z_3^{(0)} = (1/2, 1/2)$ enters
$\Omega_2(x_2^*, y_2^*)$ in one step and converges to `(9 / 5, 3 / 7)`. -/
theorem example2_tendsto_z3 :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[n] (1 / 2, 1 / 2))
      Filter.atTop (nhds (9 / 5, 3 / 7)) := by
  refine example2_tendsto_upper_of_step (k := 1) example2_initPts_mem_diff.2.2.1.1 ?_
  simp only [Function.iterate_one, mosquitoAlleeMap_fst, mosquitoAlleeMap_snd]
  norm_num

/-- In the bistable regime ($\beta > \nu$), the orbit from $z_4^{(0)} = (1/2, 33/50)$ enters
$\Omega_2(x_2^*, y_2^*)$ in one step and converges to `(9 / 5, 3 / 7)`. -/
theorem example2_tendsto_z4 :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[n] (1 / 2, 33 / 50))
      Filter.atTop (nhds (9 / 5, 3 / 7)) := by
  refine example2_tendsto_upper_of_step (k := 1) example2_initPts_mem_diff.2.2.2.1.1 ?_
  simp only [Function.iterate_one, mosquitoAlleeMap_fst, mosquitoAlleeMap_snd]
  norm_num

/-- In the bistable regime ($\beta > \nu$), the orbit from $z_5^{(0)} = (2, 1/10)$ enters
$\Omega_2(x_2^*, y_2^*)$ in one step and converges to `(9 / 5, 3 / 7)`. -/
theorem example2_tendsto_z5 :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[n] (2, 1 / 10))
      Filter.atTop (nhds (9 / 5, 3 / 7)) := by
  refine example2_tendsto_upper_of_step (k := 1) example2_initPts_mem_diff.2.2.2.2.1 ?_
  simp only [Function.iterate_one, mosquitoAlleeMap_fst, mosquitoAlleeMap_snd]
  norm_num

/-- In the bistable regime ($\beta > \nu$), the orbit from $z_6^{(0)} = (4, 3/10) \in
\Omega_2(x_2^*, y_2^*)$ converges to `(9 / 5, 3 / 7)`. -/
theorem example2_tendsto_z6 :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) 9 1 (3 / 5) (1 / 2))^[n] (4, 3 / 10))
      Filter.atTop (nhds (9 / 5, 3 / 7)) :=
  example2_tendsto_upper_of_step (k := 0)
    (upperInvariantRegion_subset_absorbingBox _ _ _ _ _ _ example2_z6_mem_upperInvariantRegion)
    ⟨by norm_num, by norm_num⟩

end Example2

/-! ### 3. Subthreshold Regime Witness (`β < ν`) -/

section SubthresholdBenchmark

/-- The birth rate $\beta = 1$ lies strictly below the critical Allee threshold
`alleeThreshold (2 / 5) 1 (3 / 5) (1 / 2)`. -/
theorem subthreshold_benchmark_lt : 1 < alleeThreshold (2 / 5) 1 (3 / 5) (1 / 2) := by
  rw [example1_threshold_eq]
  have hlo := sqrt_three_bounds.1
  linarith

/-- For $\alpha = 2/5$, $\beta = 1$, $\gamma = 1$, $\mu = 3/5$, and $d_0 = 1/2$ ($\beta < \nu$),
every orbit starting in `Dynamics.nonnegQuadrant` converges globally to `(0, 0)`. -/
theorem subthreshold_benchmark_tendsto_zero {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ nonnegQuadrant) :
    Filter.Tendsto
      (fun n ↦ (mosquitoAlleeMap (2 / 5) 1 1 (3 / 5) (1 / 2))^[n] z₀)
      Filter.atTop (nhds (0, 0)) :=
  tendsto_mosquitoAlleeMap_zero_of_mem_nonnegQuadrant
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) subthreshold_benchmark_lt hz₀

end SubthresholdBenchmark

end Papers.arxiv_2407_01969
