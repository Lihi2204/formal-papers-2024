module

/- Source paper attribution (adapted work):
Adapted from Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova,
"A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation: Unfolding the
Separatrix Loop Between a Saddle-Node and a Saddle", arXiv:2412.12298
(https://arxiv.org/abs/2412.12298; SIAM J. Appl. Dyn. Syst., DOI: 10.1137/24m1719438).
Copyright © 2024–2026 Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
This Lean 4 formalization is an AI-generated adapted work, provided without warranties
(see Section 5 of CC BY 4.0), and does not imply endorsement by the original authors. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2412_12298.ReturnMaps

/-!
# Codimension-Three Unfolding at the Saddle-Node Bifurcation (`μ₁ = 0`)

Formalization of the Type I qualitative dynamics and bifurcation curves in the `(μ₂, μ₃)` parameter
plane at `μ₁ = 0` for Nechyporenko, Ashwin, and Tsaneva-Atanasova, *A Novel Route to Oscillations
via non-central SNICeroclinic Bifurcation: Unfolding the Separatrix Loop Between a Saddle-Node and
a Saddle* (arXiv:2412.12298, Section 4.1).

## Main declarations

- **Section 4.1.1 (Origin and coordinate axes)**: `unfoldingZero_origin_heteroclinic`,
  `unfoldingZero_mu2_zero_axis`, `unfoldingZero_mu3_zero_axis`.
- **Section 4.1.2 (Homoclinic loop `p₂ → p₂`)**: `unfoldingZero_homoclinicP2_iff`,
  `unfoldingZero_homoclinicP2_canon_iff`, `unfoldingZero_homoclinicP2_regime`,
  `unfoldingZero_homoclinicP2_trichotomy`.
- **Section 4.1.3 (Non-central and central SNIC `pq₁ → pq₁`)**:
  `unfoldingZero_nonCentralSnic_iff`, `unfoldingZero_nonCentralSnic_canon_iff`,
  `unfoldingZero_nonCentralSnic_neg_of_mem`, `unfoldingZero_snic_trichotomy`.
- **Section 4.1.4 (Quadrant regimes, Figure 6)**: `unfoldingZero_quadrantII_both_converge`,
  `unfoldingZero_quadrantI_band`, `unfoldingZero_quadrantIII_band`.

## Source correspondence

Corresponds to `main-rev.tex` (Section 4.1, lines 432–476):
- Section 4.1.1 (lines 444–448): `unfoldingZero_origin_heteroclinic`,
  `unfoldingZero_mu2_zero_axis`, `unfoldingZero_mu3_zero_axis`.
- Section 4.1.2 (`\label{sec:hom1}`, lines 450–460): `unfoldingZero_homoclinicP2_iff`,
  `unfoldingZero_homoclinicP2_canon_iff`, `unfoldingZero_homoclinicP2_regime`,
  `unfoldingZero_homoclinicP2_trichotomy`.
- Section 4.1.3 (lines 461–472): `unfoldingZero_nonCentralSnic_iff`,
  `unfoldingZero_nonCentralSnic_canon_iff`, `unfoldingZero_nonCentralSnic_neg_of_mem`,
  `unfoldingZero_snic_trichotomy`.
- Section 4.1.4 (lines 473–476, Figure 6 `\label{fig:mu1neut}`):
  `unfoldingZero_quadrantII_both_converge`, `unfoldingZero_quadrantI_band`,
  `unfoldingZero_quadrantIII_band`.

-/

@[expose] public section

namespace Papers.arxiv_2412_12298

open Filter Function Metric Set Topology
open scoped Asymptotics NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Private Type I contraction, invariance, and orbit-transport helpers -/
section Helpers

private lemma exists_typeI_radii {ρ δ ε lamU lamS : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hdom : |lamU| < |lamS|) :
    ∃ (ηs η₁ : ℝ) (L₁₂ M₃₄ : ℝ≥0),
      ηs ∈ Ioo 0 ε ∧ η₁ ∈ Ioo 0 δ ∧ η₁ ≤ δ / 2 ∧
      0 < (L₁₂ : ℝ) ∧ LipschitzOnWith L₁₂ (t12 0 ρ δ) (Icc 0 δ) ∧
      LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-ηs) 0) ∧
      L₁₂ * M₃₄ ≤ 1 / 2 ∧ M₃₄ * L₁₂ ≤ 1 / 2 ∧
      t12 0 ρ δ η₁ ≤ ηs / 2 ∧ -t34 ε lamU lamS (-ηs) ≤ η₁ / 4 := by
  let L₁₂ : ℝ≥0 :=
    ⟨2 * δ * Real.exp (-ρ / δ) / (-ρ),
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two hδ.le) (Real.exp_pos _).le)
        (neg_pos.mpr hρ).le⟩
  have hL₁₂_pos : 0 < (L₁₂ : ℝ) := by
    have hρ_pos : 0 < -ρ := neg_pos.mpr hρ
    change 0 < 2 * δ * Real.exp (-ρ / δ) / (-ρ); positivity
  let M₃₄ : ℝ≥0 := 1 / (8 * (L₁₂ + 1))
  have hM₃₄_pos : 0 < M₃₄ := by dsimp only [M₃₄]; positivity
  obtain ⟨η₀, hη₀_mem, hlip34₀⟩ := exists_eta_lipschitzOnWith_t34 hε hU hS hdom M₃₄ hM₃₄_pos
  let ηs : ℝ := min η₀ (δ * ((L₁₂ : ℝ) + 1))
  have hηs_pos : 0 < ηs := lt_min hη₀_mem.1 (mul_pos hδ (by linarith))
  have hηs_le : ηs ≤ η₀ := min_le_left _ _
  have hηs_mem : ηs ∈ Ioo 0 ε := ⟨hηs_pos, hηs_le.trans_lt hη₀_mem.2⟩
  let η₁ : ℝ := ηs / (2 * ((L₁₂ : ℝ) + 1))
  have hη₁_pos : 0 < η₁ := div_pos hηs_pos (by linarith)
  have hη₁_le : η₁ ≤ δ / 2 := by
    have h1 : ηs ≤ δ * ((L₁₂ : ℝ) + 1) := min_le_right _ _
    dsimp only [η₁]; rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  have hη₁_mem : η₁ ∈ Ioo 0 δ := ⟨hη₁_pos, hη₁_le.trans_lt (half_lt_self hδ)⟩
  have hlip12 : LipschitzOnWith L₁₂ (t12 0 ρ δ) (Icc 0 δ) := lipschitzOnWith_t12_zero hρ hδ
  have hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-ηs) 0) :=
    hlip34₀.mono (Icc_subset_Icc_left (neg_le_neg hηs_le))
  have hprod_real : (L₁₂ : ℝ) * (M₃₄ : ℝ) ≤ 1 / 2 := by
    have hM : (M₃₄ : ℝ) = 1 / (8 * ((L₁₂ : ℝ) + 1)) := by dsimp only [M₃₄]; push_cast; rfl
    rw [hM, show (L₁₂ : ℝ) * (1 / (8 * ((L₁₂ : ℝ) + 1))) =
      ((L₁₂ : ℝ) / ((L₁₂ : ℝ) + 1)) * (1 / 8) by field_simp]
    have hdiv : (L₁₂ : ℝ) / ((L₁₂ : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hLM : L₁₂ * M₃₄ ≤ 1 / 2 := by rw [← NNReal.coe_le_coe]; push_cast; exact hprod_real
  have hML : M₃₄ * L₁₂ ≤ 1 / 2 := by simpa only [mul_comm] using hLM
  have ht12_hi : t12 0 ρ δ η₁ ≤ ηs / 2 := by
    have hdist := hlip12.dist_le_mul η₁ ⟨hη₁_pos.le, hη₁_mem.2.le⟩ 0 (left_mem_Icc.mpr hδ.le)
    rw [t12_zero_at_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg (t12_nonneg hδ.le), abs_of_nonneg hη₁_pos.le] at hdist
    calc t12 0 ρ δ η₁ ≤ (L₁₂ : ℝ) * η₁ := hdist
      _ = ((L₁₂ : ℝ) / ((L₁₂ : ℝ) + 1)) * (ηs / 2) := by dsimp only [η₁]; field_simp
      _ ≤ 1 * (ηs / 2) := mul_le_mul_of_nonneg_right
          (div_le_one_of_le₀ (by linarith) (by positivity)) (half_pos hηs_pos).le
      _ = ηs / 2 := one_mul _
  have ht34_hi : -t34 ε lamU lamS (-ηs) ≤ η₁ / 4 := by
    have hdist := hlip34.dist_le_mul (-ηs) (left_mem_Icc.mpr (neg_nonpos.mpr hηs_pos.le))
      0 (right_mem_Icc.mpr (neg_nonpos.mpr hηs_pos.le))
    rw [t34_zero hU hS, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_neg,
      abs_of_pos hηs_pos] at hdist
    have hM : (M₃₄ : ℝ) = 1 / (8 * ((L₁₂ : ℝ) + 1)) := by dsimp only [M₃₄]; push_cast; rfl
    calc -t34 ε lamU lamS (-ηs) ≤ |t34 ε lamU lamS (-ηs)| := neg_le_abs _
      _ ≤ (M₃₄ : ℝ) * ηs := hdist
      _ = η₁ / 4 := by rw [hM]; dsimp only [η₁]; field_simp; ring
  exact ⟨ηs, η₁, L₁₂, M₃₄, hηs_mem, hη₁_mem, hη₁_le, hL₁₂_pos, hlip12, hlip34, hLM, hML,
    ht12_hi, ht34_hi⟩

private lemma t12_le_half_eta_of_lt {ρ δ ηs μ₃ : ℝ} {L₁₂ : ℝ≥0}
    (hδ : 0 < δ) (hL₁₂ : 0 < (L₁₂ : ℝ)) (hηs : 0 < ηs)
    (hlip12 : LipschitzOnWith L₁₂ (t12 0 ρ δ) (Icc 0 δ))
    (hμ₃ : μ₃ ∈ Ioo 0 (min (δ / 4) ((ηs / 2) / ((L₁₂ : ℝ) + 1)))) :
    μ₃ ∈ Ioo 0 (δ / 2) ∧ t12 0 ρ δ μ₃ ≤ ηs / 2 := by
  have hlt : μ₃ < δ / 2 := hμ₃.2.trans ((min_le_left _ _).trans_lt (by linarith))
  refine ⟨⟨hμ₃.1, hlt⟩, ?_⟩
  have hdist := hlip12.dist_le_mul μ₃ ⟨hμ₃.1.le, (hlt.trans (half_lt_self hδ)).le⟩
    0 (left_mem_Icc.mpr hδ.le)
  rw [t12_zero_at_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
    abs_of_nonneg (t12_nonneg hδ.le), abs_of_nonneg hμ₃.1.le] at hdist
  have hbd : μ₃ ≤ (ηs / 2) / ((L₁₂ : ℝ) + 1) := hμ₃.2.le.trans (min_le_right _ _)
  calc t12 0 ρ δ μ₃ ≤ (L₁₂ : ℝ) * μ₃ := hdist
    _ ≤ (L₁₂ : ℝ) * ((ηs / 2) / ((L₁₂ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hbd hL₁₂.le
    _ = ((L₁₂ : ℝ) / ((L₁₂ : ℝ) + 1)) * (ηs / 2) := by ring
    _ ≤ 1 * (ηs / 2) := mul_le_mul_of_nonneg_right
        (div_le_one_of_le₀ (by linarith) (by positivity)) (half_pos hηs).le
    _ = ηs / 2 := one_mul _

private lemma t41_t34_mapsTo_Icc {δ ε lamU lamS ηs μ₃ : ℝ}
    (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (ht34_neg : -t34 ε lamU lamS (-ηs) ≤ δ / 2)
    (hμ₃ : μ₃ ∈ Icc 0 (δ / 2)) :
    MapsTo (fun x ↦ t41 (-1) μ₃ (t34 ε lamU lamS x)) (Icc (-ηs) 0) (Icc 0 δ) := by
  intro x hx
  have hmono := (t34_strictMonoOn hε hU hS).monotoneOn
  have hlo : t34 ε lamU lamS (-ηs) ≤ t34 ε lamU lamS x :=
    hmono (mem_Iic.mpr (hx.1.trans hx.2)) hx.2 hx.1
  have hhi : t34 ε lamU lamS x ≤ 0 := by
    simpa only [t34_zero hU hS] using hmono hx.2 le_rfl hx.2
  dsimp only; rw [mem_Icc, t41_canon]
  exact ⟨by linarith [hμ₃.1], by linarith [hμ₃.2]⟩

private lemma r3_lipschitz_and_strictMono {ρ δ ε lamU lamS ηs μ₂ μ₃ : ℝ} {L₁₂ M₃₄ : ℝ≥0}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hlip12 : LipschitzOnWith L₁₂ (t12 0 ρ δ) (Icc 0 δ))
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-ηs) 0))
    (hLM : L₁₂ * M₃₄ ≤ 1 / 2)
    (hmaps : MapsTo (fun x ↦ t41 (-1) μ₃ (t34 ε lamU lamS x)) (Icc (-ηs) 0) (Icc 0 δ)) :
    LipschitzOnWith (1 / 2) (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-ηs) 0) ∧
    StrictMonoOn (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-ηs) 0) := by
  refine ⟨?_, ?_⟩
  · have hcomp := lipschitzOnWith_returnMap3_of_t12_lipschitz
      (μ₁ := 0) (μ₂ := μ₂) (μ₃ := μ₃) (ρ := ρ) (δ := δ) (a₁ := -1) (a₂ := -1)
      hlip34 hlip12 hmaps
    have hbound : ‖(-1 : ℝ)‖₊ * L₁₂ * ‖(-1 : ℝ)‖₊ * M₃₄ ≤ 1 / 2 := by
      simpa [nnNorm_neg, nnNorm_one] using hLM
    exact hcomp.weaken hbound
  · exact returnMap3_strictMonoOn hρ hδ hε hU hS (by norm_num) (by norm_num)
      (fun _ hx ↦ hx.2) (fun _ hx ↦ by simpa [lt_irrefl, Real.sqrt_zero] using (hmaps hx).1)

private lemma r3_mapsTo_of_abs_le {μ₂ μ₃ ρ δ ε lamU lamS ηs : ℝ}
    (hU : 0 < lamU) (hS : lamS < 0) (hηs : 0 < ηs)
    (hlip3 : LipschitzOnWith (1 / 2) (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-ηs) 0))
    (hmono3 : StrictMonoOn (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-ηs) 0))
    (hdist_μ : |μ₂ - t12 0 ρ δ μ₃| ≤ ηs / 2) (hlt : μ₂ < t12 0 ρ δ μ₃) :
    MapsTo (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-ηs) 0) (Icc (-ηs) 0) := by
  intro x hx
  have hR₃_0_eq : returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = μ₂ - t12 0 ρ δ μ₃ := by
    rw [returnMap3_zero hU hS, t23_canon]
  have hR₃_0_lt : returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by linarith
  have hhi : returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≤ 0 :=
    (hmono3.monotoneOn hx (right_mem_Icc.mpr (neg_nonpos.mpr hηs.le)) hx.2).trans hR₃_0_lt.le
  have hdist := hlip3.dist_le_mul x hx 0 (right_mem_Icc.mpr (neg_nonpos.mpr hηs.le))
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonpos hx.2] at hdist
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf] at hdist
  have h1 : |returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x -
      returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0| ≤ ηs / 2 := by linarith [hx.1]
  have hR₃_lo : -(ηs / 2) ≤ returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 := by
    rw [hR₃_0_eq]; exact (abs_le.mp hdist_μ).1
  exact ⟨by linarith [(abs_le.mp h1).1], hhi⟩

private lemma r3_fixedPt_and_orbit {μ₂ μ₃ ρ δ ε lamU lamS D ηs : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hηs : ηs ∈ Ioo 0 ε) (hμ₃ : μ₃ ∈ Ioo 0 (δ / 2))
    (ht34_neg : -t34 ε lamU lamS (-ηs) ≤ δ / 2)
    (hmaps : MapsTo (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-ηs) 0) (Icc (-ηs) 0))
    (hlip : LipschitzOnWith (1 / 2)
      (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-ηs) 0))
    (hR₃_0 : returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0) :
    ∃ x₃Star ∈ Ico (-ηs) 0,
      returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star ∧
      (∀ y ∈ Icc (-ηs) 0,
        returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) y = y → y = x₃Star) ∧
      (∀ x ∈ Icc (-ηs) 0,
        Tendsto (fun n ↦ (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x)
          atTop (𝓝 x₃Star)) ∧
      let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
      x₁Star ∈ Ioo 0 δ ∧ t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∈ Ioo (-ε) 0 ∧
      IsFixedPt (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) x₁Star ∧
      (let T := planarLoopPeriod 0 μ₂ ρ δ ε lamU x₁Star
       let γ := planarLoopOrbit 0 μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
       let t₁ := tau12 0 δ x₁Star; let t₂ := t₁ + 1
       let t₃ := t₂ + tau34 ε lamU (t23 (-1) μ₂ (t12 0 ρ δ x₁Star))
       0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
       t₁ ∈ Ioo 0 T ∧ γ t₁ = vec2 δ (t12 0 ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
       t₂ ∈ Ioo 0 T ∧ γ t₂ = toAmbientU2 D (vec2 (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)) (-ε)) ∧
         γ t₂ ∈ toAmbientU2 D '' sigma3 ε ∧
       t₃ ∈ Ioo 0 T ∧
         γ t₃ = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)))) ∧
         γ t₃ ∈ toAmbientU2 D '' sigma4 ε) := by
  obtain ⟨x₃Star, _, hfix₃, huniq₃, htend₃, _, hx₃_Ico⟩ :=
    existsUnique_fixedPt_of_mapsTo_lipschitzOnWith_Icc (neg_lt_zero.mpr hηs.1) hmaps hlip
      (by norm_num)
  have hx₃_mem := hx₃_Ico hR₃_0
  let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
  have hx₃_Ioo : x₃Star ∈ Ioo (-ε) 0 := ⟨by linarith [hηs.2, hx₃_mem.1], hx₃_mem.2⟩
  have ht34_mem := t34_mem_Ioo hε hU hS hx₃_Ioo
  have ht34_lo : t34 ε lamU lamS (-ηs) ≤ t34 ε lamU lamS x₃Star :=
    (t34_strictMonoOn hε hU hS).monotoneOn (mem_Iic.mpr (neg_nonpos.mpr hηs.1.le))
      hx₃_mem.2.le hx₃_mem.1
  have hx₁_mem : x₁Star ∈ Ioo 0 δ := by
    dsimp only [x₁Star]; rw [t41_canon]
    exact ⟨by linarith [hμ₃.1, ht34_mem.2], by linarith [hμ₃.2, ht34_lo, ht34_neg]⟩
  have hfix₁ : IsFixedPt (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) x₁Star :=
    isFixedPt_returnMap1_of_isFixedPt_returnMap3 hfix₃
  have hx₂₃_eq : t23 (-1) μ₂ (t12 0 ρ δ x₁Star) = x₃Star := by
    change returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star; exact hfix₃
  have hx₂₃_mem : t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∈ Ioo (-ε) 0 := hx₂₃_eq ▸ hx₃_Ioo
  have hx₁_dom : x₁Star ∈ Ioo (if (0 : ℝ) < 0 then -δ else Real.sqrt 0) δ := by
    simpa [lt_irrefl, Real.sqrt_zero] using hx₁_mem
  exact ⟨x₃Star, hx₃_mem, hfix₃, huniq₃, htend₃, hx₁_mem, hx₂₃_mem, hfix₁,
    planarLoopOrbit_periodic_of_isFixedPt_returnMap1 hρ hδ hε hU hS hx₁_dom hx₂₃_mem hfix₁⟩

private lemma r1_mapsTo_and_lipschitz {ρ δ ε lamU lamS ηs η₁ μ₂ μ₃ : ℝ} {L₁₂ M₃₄ : ℝ≥0}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hηs : ηs ∈ Ioo 0 ε) (hη₁ : η₁ ∈ Ioo 0 δ)
    (hlip12 : LipschitzOnWith L₁₂ (t12 0 ρ δ) (Icc 0 δ))
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-ηs) 0))
    (hML : M₃₄ * L₁₂ ≤ 1 / 2) (ht12_hi : t12 0 ρ δ η₁ ≤ ηs / 2)
    (hμ₂ : μ₂ ∈ Ico (-(ηs / 2)) 0) :
    MapsTo (fun x ↦ t23 (-1) μ₂ (t12 0 ρ δ x)) (Icc 0 η₁) (Icc (-ηs) 0) ∧
    MapsTo (fun x ↦ t23 (-1) μ₂ (t12 0 ρ δ x)) (Icc 0 η₁) (Ioo (-ε) 0) ∧
    LipschitzOnWith (1 / 2) (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) ∧
    StrictMonoOn (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) := by
  have hmaps_s : MapsTo (fun x ↦ t23 (-1) μ₂ (t12 0 ρ δ x)) (Icc 0 η₁) (Icc (-ηs) 0) := by
    intro x hx
    have hmono := (t12_strictMonoOn_of_zero hρ hδ).monotoneOn
    have ht_lo : 0 ≤ t12 0 ρ δ x := t12_nonneg hδ.le
    have ht_hi : t12 0 ρ δ x ≤ ηs / 2 := (hmono hx.1 hη₁.1.le hx.2).trans ht12_hi
    dsimp only; rw [mem_Icc, t23_canon]
    exact ⟨by linarith [hμ₂.1], by linarith [hμ₂.2]⟩
  have hmaps_oo : MapsTo (fun x ↦ t23 (-1) μ₂ (t12 0 ρ δ x)) (Icc 0 η₁) (Ioo (-ε) 0) := by
    intro x hx
    have hmem := hmaps_s hx
    have hle : t23 (-1) μ₂ (t12 0 ρ δ x) ≤ μ₂ := by
      rw [t23_canon]; linarith [t12_nonneg hδ.le (μ₁ := 0) (ρ := ρ) (x := x)]
    exact ⟨by linarith [hηs.2, hmem.1], hle.trans_lt hμ₂.2⟩
  have hlip : LipschitzOnWith (1 / 2)
      (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) := by
    have hcomp := lipschitzOnWith_returnMap1 (μ₁ := 0) (μ₂ := μ₂) (μ₃ := μ₃) (ρ := ρ) (δ := δ)
      (a₁ := -1) (a₂ := -1) (hlip12.mono (Icc_subset_Icc_right hη₁.2.le)) hlip34 hmaps_s
    have hbound : ‖(-1 : ℝ)‖₊ * M₃₄ * ‖(-1 : ℝ)‖₊ * L₁₂ ≤ 1 / 2 := by
      simpa [nnNorm_neg, nnNorm_one] using hML
    exact hcomp.weaken hbound
  have hmono : StrictMonoOn (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) :=
    returnMap1_strictMonoOn hρ hδ hε hU hS (by norm_num) (by norm_num)
      (fun x hx ↦ by simpa [lt_irrefl, Real.sqrt_zero] using hx.1)
      (fun x hx ↦ (hmaps_s hx).2)
  exact ⟨hmaps_s, hmaps_oo, hlip, hmono⟩

private lemma r1_fixedPt_and_orbit {μ₂ μ₃ ρ δ ε lamU lamS D η₁ : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hη₁ : η₁ ∈ Ioo 0 δ)
    (hmaps_oo : MapsTo (fun x ↦ t23 (-1) μ₂ (t12 0 ρ δ x)) (Icc 0 η₁) (Ioo (-ε) 0))
    (hlip : LipschitzOnWith (1 / 2)
      (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁))
    (hmono : StrictMonoOn (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁))
    (hR₁_pos : 0 < returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0)
    (hR₁_le : returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 ≤ η₁ / 2) :
    MapsTo (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) (Icc 0 η₁) ∧
    ∃ x₁Star ∈ Ioc 0 η₁,
      returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star ∧
      (∀ y ∈ Icc 0 η₁,
        returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) y = y → y = x₁Star) ∧
      (∀ x ∈ Icc 0 η₁,
        Tendsto (fun n ↦ (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x)
          atTop (𝓝 x₁Star)) ∧
      x₁Star ∈ Ioo 0 δ ∧ t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∈ Ioo (-ε) 0 ∧
      IsFixedPt (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) x₁Star ∧
      (let T := planarLoopPeriod 0 μ₂ ρ δ ε lamU x₁Star
       let γ := planarLoopOrbit 0 μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
       let t₁ := tau12 0 δ x₁Star; let t₂ := t₁ + 1
       let t₃ := t₂ + tau34 ε lamU (t23 (-1) μ₂ (t12 0 ρ δ x₁Star))
       0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
       t₁ ∈ Ioo 0 T ∧ γ t₁ = vec2 δ (t12 0 ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
       t₂ ∈ Ioo 0 T ∧ γ t₂ = toAmbientU2 D (vec2 (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)) (-ε)) ∧
         γ t₂ ∈ toAmbientU2 D '' sigma3 ε ∧
       t₃ ∈ Ioo 0 T ∧
         γ t₃ = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)))) ∧
         γ t₃ ∈ toAmbientU2 D '' sigma4 ε) := by
  let R₁ := returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
  have hmaps : MapsTo R₁ (Icc 0 η₁) (Icc 0 η₁) := by
    intro x hx
    have hlo : 0 ≤ R₁ x := hR₁_pos.le.trans (hmono.monotoneOn (left_mem_Icc.mpr hη₁.1.le) hx hx.1)
    have hdist := hlip.dist_le_mul x hx 0 (left_mem_Icc.mpr hη₁.1.le)
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hdist
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hhalf] at hdist
    have hab : R₁ x - R₁ 0 ≤ (1 / 2 : ℝ) * x := (le_abs_self (R₁ x - R₁ 0)).trans hdist
    exact ⟨hlo, by linarith [hx.2]⟩
  obtain ⟨x₁Star, hx₁_Icc, hfix₁, huniq₁, htend₁, hx₁_Ioc, _⟩ :=
    existsUnique_fixedPt_of_mapsTo_lipschitzOnWith_Icc hη₁.1 hmaps hlip (by norm_num)
  have hx₁_mem := hx₁_Ioc hR₁_pos
  have hx₁_Ioo : x₁Star ∈ Ioo 0 δ := ⟨hx₁_mem.1, hx₁_mem.2.trans_lt hη₁.2⟩
  have hx₂₃_mem : t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∈ Ioo (-ε) 0 := hmaps_oo hx₁_Icc
  have hx₁_dom : x₁Star ∈ Ioo (if (0 : ℝ) < 0 then -δ else Real.sqrt 0) δ := by
    simpa [lt_irrefl, Real.sqrt_zero] using hx₁_Ioo
  exact ⟨hmaps, x₁Star, hx₁_mem, hfix₁, huniq₁, htend₁, hx₁_Ioo, hx₂₃_mem, hfix₁,
    planarLoopOrbit_periodic_of_isFixedPt_returnMap1 hρ hδ hε hU hS hx₁_dom hx₂₃_mem hfix₁⟩

end Helpers

/-! ### Section 4.1.1: Non-central SNICeroclinic bifurcation at the origin & coordinate axes -/
section OriginAndAxes

/-- **Section 4.1.1 (At the non-central SNICeroclinic bifurcation)**: at `(μ₁, μ₂, μ₃) = (0, 0, 0)`,
each of the four Poincaré return maps fixes `0` (`R₁(0) = R₂(0) = R₃(0) = R₄(0) = 0`), and
bidirectional connecting trajectories `γ₁` (`pq₁ → p₂`) and `γ₂` (`p₂ → pq₁`) realize the
non-central SNICeroclinic loop (with `γ₂` arriving exponentially along `W^{ss}(pq₁)`). -/
theorem unfoldingZero_origin_heteroclinic {ρ δ ε lamU lamS D : ℝ}
    (hδ : 0 < δ) (hρ : ρ < 0) (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) :
    let q₁ : E₂ := vec2 0 0; let p₂ : E₂ := toAmbientU2 D 0
    returnMap1 0 0 0 ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
    returnMap2 0 0 0 ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
    returnMap3 0 0 0 ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
    returnMap4 0 0 0 ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
    (∃ γ₁ : ℝ → E₂, Continuous γ₁ ∧ Tendsto γ₁ atBot (𝓝 q₁) ∧
      (∀ t < 0, HasDerivAt γ₁ (snNormalFormField 0 ρ (γ₁ t)) t) ∧
      (∀ t ≤ 0, γ₁ t ∈ u1Box δ) ∧ γ₁ 0 = vec2 δ 0 ∧ γ₁ 0 ∈ sigma2 δ ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt γ₁ (vec2 (D - ε - δ) 0) t) ∧
      γ₁ 1 = toAmbientU2 D (vec2 0 (-ε)) ∧ γ₁ 1 ∈ toAmbientU2 D '' sigma3 ε ∧
      (∀ t ≥ 1, γ₁ t ∈ toAmbientU2 D '' u2Box ε ∧
        ‖γ₁ t - p₂‖ = ε * Real.exp (lamS * (t - 1))) ∧
      (∀ t > 1, HasDerivAt γ₁ (vec2 (lamS * (γ₁ t 0 - D)) (lamU * γ₁ t 1)) t) ∧
      Tendsto γ₁ atTop (𝓝 p₂) ∧
      (fun t : ℝ ↦ ‖γ₁ t - p₂‖ * Real.exp (-lamS * t)) =O[atTop] (1 : ℝ → ℝ)) ∧
    (∃ γ₂ : ℝ → E₂, Continuous γ₂ ∧ Tendsto γ₂ atBot (𝓝 p₂) ∧
      (fun t : ℝ ↦ ‖γ₂ t - p₂‖ * Real.exp (-lamU * t)) =O[atBot] (1 : ℝ → ℝ) ∧
      (∀ t < 0, HasDerivAt γ₂ (vec2 (lamS * (γ₂ t 0 - D)) (lamU * γ₂ t 1)) t) ∧
      (∀ t ≤ 0, γ₂ t ∈ toAmbientU2 D '' u2Box ε) ∧
      γ₂ 0 = toAmbientU2 D (vec2 (-ε) 0) ∧ γ₂ 0 ∈ toAmbientU2 D '' sigma4 ε ∧
      γ₂ Real.pi = vec2 0 δ ∧ γ₂ Real.pi ∈ sigma1 δ ∧
      (∀ t ≥ Real.pi, γ₂ t ∈ u1Box δ ∧ ‖γ₂ t - q₁‖ = δ * Real.exp (ρ * (t - Real.pi))) ∧
      (∀ t > Real.pi, HasDerivAt γ₂ (snNormalFormField 0 ρ (γ₂ t)) t) ∧
      Tendsto γ₂ atTop (𝓝 q₁) ∧
      (fun t : ℝ ↦ ‖γ₂ t - q₁‖ * Real.exp (-ρ * t)) =O[atTop] (1 : ℝ → ℝ)) := by
  simpa [Real.sqrt_zero] using
    planarLoopHeteroclinic_of_params (μ₁ := 0) (D := D) le_rfl (by simpa using hδ) hρ hε hU hS

/-- **Section 4.1.1 (The `μ₂ = 0` axis)**: at `μ₂ = 0`, `Γ₁` stays on `W^s(p₂)`
(`t23 (-1) 0 (t12 0 ρ δ 0) = 0`). For `μ₃ < 0`, `R₁(0) = μ₃ < 0` (`t41 (-1) μ₃ 0 < 0`) and
`-δ < μ₃ < 0` gives a central `O(1/t)` approach `p₂ → pq₁` that is not exponentially non-central.
For `0 < μ₃` small, `Γ₂` enters `(0, δ)` on `Σ₁` and converges to the unique attracting
periodic-orbit fixed point of `R₃`. -/
theorem unfoldingZero_mu2_zero_axis {ρ δ ε lamU lamS D : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hdom : |lamU| < |lamS|) :
    t23 (-1) 0 (t12 0 ρ δ 0) = 0 ∧
    (∀ μ₃ < 0,
      returnMap1 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = μ₃ ∧
      returnMap1 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 ∧
      t23 (-1) 0 (t12 0 ρ δ 0) = 0 ∧ t41 (-1) μ₃ 0 < 0) ∧
    (∀ μ₃ ∈ Ioo (-δ) 0,
      vec2 μ₃ δ ∈ sigma1 δ ∧
      ∃ γ : ℝ → E₂,
        (∀ t ≥ 0, HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t) ∧
        γ 0 = vec2 μ₃ δ ∧ Tendsto γ atTop (𝓝 (0 : E₂)) ∧
        ∀ α > 0, ¬ ((fun t : ℝ ↦ ‖γ t‖ * Real.exp (α * t)) =O[atTop] (1 : ℝ → ℝ))) ∧
    (∃ η ∈ Ioo 0 ε, ∃ η₃ ∈ Ioo 0 (δ / 2), ∀ μ₃ ∈ Ioo 0 η₃,
      t41 (-1) μ₃ (t34 ε lamU lamS 0) ∈ Ioo 0 δ ∧
      MapsTo (returnMap3 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η) 0) (Icc (-η) 0) ∧
      LipschitzOnWith (1 / 2) (returnMap3 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η) 0) ∧
      ∃ x₃Star ∈ Ico (-η) 0,
        returnMap3 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star ∧
        (∀ y ∈ Icc (-η) 0,
          returnMap3 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1) y = y → y = x₃Star) ∧
        (∀ x ∈ Icc (-η) 0,
          Tendsto (fun n ↦ (returnMap3 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x)
            atTop (𝓝 x₃Star)) ∧
        let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
        x₁Star ∈ Ioo 0 δ ∧ t23 (-1) 0 (t12 0 ρ δ x₁Star) ∈ Ioo (-ε) 0 ∧
        IsFixedPt (returnMap1 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1)) x₁Star ∧
        (let T := planarLoopPeriod 0 0 ρ δ ε lamU x₁Star
         let γ := planarLoopOrbit 0 0 μ₃ ρ δ ε lamU lamS D x₁Star
         let t₁ := tau12 0 δ x₁Star; let t₂ := t₁ + 1
         let t₃ := t₂ + tau34 ε lamU (t23 (-1) 0 (t12 0 ρ δ x₁Star))
         0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
         t₁ ∈ Ioo 0 T ∧ γ t₁ = vec2 δ (t12 0 ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
         t₂ ∈ Ioo 0 T ∧ γ t₂ = toAmbientU2 D (vec2 (t23 (-1) 0 (t12 0 ρ δ x₁Star)) (-ε)) ∧
           γ t₂ ∈ toAmbientU2 D '' sigma3 ε ∧
         t₃ ∈ Ioo 0 T ∧
           γ t₃ = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS (t23 (-1) 0 (t12 0 ρ δ x₁Star)))) ∧
           γ t₃ ∈ toAmbientU2 D '' sigma4 ε)) := by
  refine ⟨by rw [t12_zero_at_zero, t23_zero], fun μ₃ hμ₃ ↦ ?_, fun μ₃ hμ₃ ↦ ?_, ?_⟩
  · have hr1 : returnMap1 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = μ₃ := by
      rw [returnMap1_zero_at_zero, t34_zero hU hS, t41_zero]
    exact ⟨hr1, by linarith, by rw [t12_zero_at_zero, t23_zero],
      by simpa only [t41_zero] using hμ₃⟩
  · refine ⟨by rw [mem_sigma1_iff]; exact ⟨abs_lt.mpr ⟨hμ₃.1, hμ₃.2.trans hδ⟩, rfl⟩,
      ⟨_, snNormalForm_zero_not_nonCentral_left_orbit hρ hμ₃.2 δ⟩⟩
  · obtain ⟨ηs, _, L₁₂, _, hηs, _, _, hL₁₂, hlip12, hlip34, hLM, _, _, ht34⟩ :=
      exists_typeI_radii hδ hε hρ hU hS hdom
    have ht34_neg : -t34 ε lamU lamS (-ηs) ≤ δ / 2 := by linarith
    let η₃ : ℝ := min (δ / 4) ((ηs / 2) / ((L₁₂ : ℝ) + 1))
    have hη₃_pos : 0 < η₃ := lt_min (by linarith) (div_pos (half_pos hηs.1) (by linarith))
    have hη₃_lt : η₃ < δ / 2 := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨ηs, hηs, η₃, ⟨hη₃_pos, hη₃_lt⟩, fun μ₃ hμ₃ ↦ ?_⟩
    obtain ⟨hμ₃_Ioo, ht12_le⟩ := t12_le_half_eta_of_lt hδ hL₁₂ hηs.1 hlip12 hμ₃
    have hμ₃_lt_δ : μ₃ < δ := hμ₃_Ioo.2.trans (half_lt_self hδ)
    have ht12_pos : 0 < t12 0 ρ δ μ₃ := t12_pos_of_zero hδ hμ₃.1
    have hdist0 : |(0 : ℝ) - t12 0 ρ δ μ₃| ≤ ηs / 2 := by
      rw [zero_sub, abs_neg, abs_of_pos ht12_pos]; exact ht12_le
    obtain ⟨hlip3, hmono3⟩ := r3_lipschitz_and_strictMono hδ hε hρ hU hS hlip12 hlip34 hLM
      (t41_t34_mapsTo_Icc hε hU hS ht34_neg (Ioo_subset_Icc_self hμ₃_Ioo))
    have hmaps3 := r3_mapsTo_of_abs_le hU hS hηs.1 hlip3 hmono3 hdist0 ht12_pos
    have hR₃_lt : returnMap3 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
      rw [returnMap3_zero hU hS, t23_canon]; linarith
    exact ⟨by rw [t34_zero hU hS, t41_zero]; exact ⟨hμ₃.1, hμ₃_lt_δ⟩, hmaps3, hlip3,
      r3_fixedPt_and_orbit hδ hε hρ hU hS hηs hμ₃_Ioo ht34_neg hmaps3 hlip3 hR₃_lt⟩

/-- **Section 4.1.1 (The `μ₃ = 0` axis)**: at `μ₃ = 0`, `Γ₂` stays on `W^{ss}(pq₁)`
(`t41 (-1) 0 (t34 ε lamU lamS 0) = 0`). For `-ε < μ₂ < 0` small, `Γ₁` converges to the unique
attracting periodic-orbit fixed point of `R₁`. For `μ₂ > 0`, `t23 (-1) μ₂ 0 = μ₂ > 0` leaves the
transit domain, and when `μ₂ < ε`, the saddle trajectory exits through `x = ε` without meeting
`Σ₄`. -/
theorem unfoldingZero_mu3_zero_axis {ρ δ ε lamU lamS D : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hdom : |lamU| < |lamS|) :
    t41 (-1) 0 (t34 ε lamU lamS 0) = 0 ∧
    (∃ η₁ ∈ Ioo 0 δ, ∃ η₂ ∈ Ioo 0 ε, ∀ μ₂ ∈ Ico (-η₂) 0,
      MapsTo (returnMap1 0 μ₂ 0 ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) (Icc 0 η₁) ∧
      LipschitzOnWith (1 / 2) (returnMap1 0 μ₂ 0 ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) ∧
      ∃ x₁Star ∈ Ioc 0 η₁,
        returnMap1 0 μ₂ 0 ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star ∧
        (∀ y ∈ Icc 0 η₁,
          returnMap1 0 μ₂ 0 ρ δ ε lamU lamS (-1) (-1) y = y → y = x₁Star) ∧
        (∀ x ∈ Icc 0 η₁,
          Tendsto (fun n ↦ (returnMap1 0 μ₂ 0 ρ δ ε lamU lamS (-1) (-1))^[n] x)
            atTop (𝓝 x₁Star)) ∧
        x₁Star ∈ Ioo 0 δ ∧ t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∈ Ioo (-ε) 0 ∧
        IsFixedPt (returnMap1 0 μ₂ 0 ρ δ ε lamU lamS (-1) (-1)) x₁Star ∧
        (let T := planarLoopPeriod 0 μ₂ ρ δ ε lamU x₁Star
         let γ := planarLoopOrbit 0 μ₂ 0 ρ δ ε lamU lamS D x₁Star
         let t₁ := tau12 0 δ x₁Star; let t₂ := t₁ + 1
         let t₃ := t₂ + tau34 ε lamU (t23 (-1) μ₂ (t12 0 ρ δ x₁Star))
         0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
         t₁ ∈ Ioo 0 T ∧ γ t₁ = vec2 δ (t12 0 ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
         t₂ ∈ Ioo 0 T ∧ γ t₂ = toAmbientU2 D (vec2 (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)) (-ε)) ∧
           γ t₂ ∈ toAmbientU2 D '' sigma3 ε ∧
         t₃ ∈ Ioo 0 T ∧
           γ t₃ = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)))) ∧
           γ t₃ ∈ toAmbientU2 D '' sigma4 ε)) ∧
    (∀ μ₂ > 0, t23 (-1) μ₂ 0 = μ₂ ∧ 0 < t23 (-1) μ₂ 0) ∧
    (∀ μ₂ ∈ Ioo 0 ε,
      let τ := lamU⁻¹ * Real.log (ε / μ₂)
      ∃ γ : ℝ → E₂,
        0 < τ ∧ (∀ t : ℝ, HasDerivAt γ (saddleNormalFormField lamU lamS (γ t)) t) ∧
        γ 0 = vec2 μ₂ (-ε) ∧ γ 0 ∈ sigma3 ε ∧ (∀ t ∈ Icc 0 τ, γ t ∈ u2Box ε) ∧
        γ τ = vec2 ε (-ε * Real.exp (lamS * τ)) ∧ |γ τ 1| < ε ∧
        ∀ t : ℝ, 0 < γ t 0 ∧ γ t ∉ sigma4 ε) := by
  refine ⟨by rw [t34_zero hU hS, t41_zero], ?_, fun μ₂ hμ₂ ↦ by simp [hμ₂],
    fun μ₂ hμ₂ ↦ ⟨_, saddleNormalForm_pos_exits_right hU hS hμ₂.1 hμ₂.2⟩⟩
  obtain ⟨ηs, η₁, L₁₂, M₃₄, hηs, hη₁, _, _, hlip12, hlip34, _, hML, ht12_hi, ht34⟩ :=
    exists_typeI_radii hδ hε hρ hU hS hdom
  refine ⟨η₁, hη₁, ηs / 2, ⟨half_pos hηs.1, (half_lt_self hηs.1).trans hηs.2⟩, fun μ₂ hμ₂ ↦ ?_⟩
  obtain ⟨_, hmaps_oo, hlip1, hmono1⟩ :=
    r1_mapsTo_and_lipschitz hδ hε hρ hU hS hηs hη₁ hlip12 hlip34 hML ht12_hi hμ₂
  have hμ₂_in : μ₂ ∈ Ioo (-ε) 0 := ⟨by linarith [hηs.2, hμ₂.1], hμ₂.2⟩
  have ht34_neg : t34 ε lamU lamS μ₂ < 0 := (t34_mem_Ioo hε hU hS hμ₂_in).2
  have hR₁_pos : 0 < returnMap1 0 μ₂ 0 ρ δ ε lamU lamS (-1) (-1) 0 := by
    rw [returnMap1_zero_at_zero, t41_canon]; linarith
  have hR₁_le : returnMap1 0 μ₂ 0 ρ δ ε lamU lamS (-1) (-1) 0 ≤ η₁ / 2 := by
    rw [returnMap1_zero_at_zero, t41_canon, zero_sub]
    have hlo : t34 ε lamU lamS (-ηs) ≤ t34 ε lamU lamS μ₂ :=
      (t34_strictMonoOn hε hU hS).monotoneOn (mem_Iic.mpr (neg_nonpos.mpr hηs.1.le))
        hμ₂.2.le (by linarith [hμ₂.1, hηs.1])
    linarith [ht34]
  obtain ⟨hmaps1, hfix_data⟩ :=
    r1_fixedPt_and_orbit (D := D) hδ hε hρ hU hS hη₁ hmaps_oo hlip1 hmono1 hR₁_pos hR₁_le
  exact ⟨hmaps1, hlip1, hfix_data⟩

end OriginAndAxes

/-! ### Section 4.1.2: Homoclinic loop `p₂ → p₂` (`\label{sec:hom1}`) -/
section HomoclinicP2

/-- **Section 4.1.2 (Homoclinic bifurcation curve)**: for `μ₃ ∈ Ioo 0 δ` (`Γ₂` crosses `U₁`
without forming a heteroclinic connection to `pq₁`), `t12 0 ρ δ μ₃ ∈ Ioo 0 δ` and `R₃(0) = 0` at
`μ₁ = 0` holds if and only if `μ₂ = -a₁ * t12 0 ρ δ μ₃`. -/
theorem unfoldingZero_homoclinicP2_iff {μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ}
    (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0) (hμ₃ : μ₃ ∈ Ioo 0 δ) :
    t12 0 ρ δ μ₃ ∈ Ioo 0 δ ∧
      (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ 0 = 0 ↔ μ₂ = -a₁ * t12 0 ρ δ μ₃) := by
  have hδ : 0 < δ := hμ₃.1.trans hμ₃.2
  refine ⟨⟨t12_pos_of_zero hδ hμ₃.1, t12_lt_delta hρ hδ hμ₃.2⟩, ?_⟩
  rw [returnMap3_zero hU hS, t23_def]
  constructor <;> intro h <;> linarith

/-- Canonical orientation-reversing (`a₁ = -1`) homoclinic bifurcation condition for
`μ₃ ∈ Ioo 0 δ`: `t12 0 ρ δ μ₃ ∈ Ioo 0 δ` and `R₃(0) = 0 ↔ μ₂ = t12 0 ρ δ μ₃`. -/
theorem unfoldingZero_homoclinicP2_canon_iff {μ₂ μ₃ ρ δ ε lamU lamS a₂ : ℝ}
    (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0) (hμ₃ : μ₃ ∈ Ioo 0 δ) :
    t12 0 ρ δ μ₃ ∈ Ioo 0 δ ∧
      (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) a₂ 0 = 0 ↔ μ₂ = t12 0 ρ δ μ₃) := by
  simpa using unfoldingZero_homoclinicP2_iff (a₁ := -1) (a₂ := a₂) hρ hU hS hμ₃

/-- **Section 4.1.2 (Homoclinic orbit `p₂ → p₂` on `μ₂ = t12 0 ρ δ μ₃`, `0 < μ₃ < δ`)**:
along the curve `μ₂ = t12 0 ρ δ μ₃` with `0 < μ₃ < δ`, `R₃(0) = 0`, `Γ₁` leaves the neighborhood
(`0 < t23 (-1) μ₂ 0`), and `planarLoopHomoclinicP2_of_returnMap3_zero` constructs the continuous
homoclinic trajectory `p₂ → p₂`. -/
theorem unfoldingZero_homoclinicP2_regime {μ₂ μ₃ ρ δ ε lamU lamS D : ℝ}
    (hρ : ρ < 0) (hδ : 0 < δ) (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0)
    (hμ₃ : μ₃ ∈ Ioo 0 δ) (hμ₂ : μ₂ = t12 0 ρ δ μ₃) :
    returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
    0 < t23 (-1) μ₂ 0 ∧
    (let τ₁₂ := tau12 0 δ μ₃; let T := Real.pi + τ₁₂ + 1; let p₂ := toAmbientU2 D 0
     ∃ γ : ℝ → E₂, Continuous γ ∧ Tendsto γ atBot (𝓝 p₂) ∧
       (fun t : ℝ ↦ ‖γ t - p₂‖ * Real.exp (-lamU * t)) =O[atBot] (1 : ℝ → ℝ) ∧
       (∀ t < 0, HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t) ∧
       (∀ t ≤ 0, γ t ∈ toAmbientU2 D '' u2Box ε) ∧
       γ 0 = toAmbientU2 D (vec2 (-ε) 0) ∧ γ 0 ∈ toAmbientU2 D '' sigma4 ε ∧
       γ Real.pi = vec2 μ₃ δ ∧ γ Real.pi ∈ sigma1 δ ∧
       (∀ t ∈ Ioo Real.pi (Real.pi + τ₁₂),
         HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t ∧ γ t ∈ u1Box δ) ∧
       γ (Real.pi + τ₁₂) = vec2 δ (t12 0 ρ δ μ₃) ∧ γ (Real.pi + τ₁₂) ∈ sigma2 δ ∧
       (∀ t ∈ Ioo (Real.pi + τ₁₂) T, HasDerivAt γ (vec2 (D - ε - δ) (-μ₂)) t) ∧
       γ T = toAmbientU2 D (vec2 0 (-ε)) ∧ γ T ∈ toAmbientU2 D '' sigma3 ε ∧
       (∀ t ≥ T, γ t ∈ toAmbientU2 D '' u2Box ε ∧
         ‖γ t - p₂‖ = ε * Real.exp (lamS * (t - T))) ∧
       (∀ t > T, HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t) ∧
       Tendsto γ atTop (𝓝 p₂) ∧
       (fun t : ℝ ↦ ‖γ t - p₂‖ * Real.exp (-lamS * t)) =O[atTop] (1 : ℝ → ℝ)) := by
  have hfix : returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 :=
    ((unfoldingZero_homoclinicP2_canon_iff hρ hU hS hμ₃).2).mpr hμ₂
  have ht23_pos : 0 < t23 (-1) μ₂ 0 := by rw [t23_zero, hμ₂]; exact t12_pos_of_zero hδ hμ₃.1
  have hμ₃_dom : μ₃ ∈ Ioo (if (0 : ℝ) < 0 then -δ else Real.sqrt 0) δ := by
    simpa [lt_irrefl, Real.sqrt_zero] using hμ₃
  exact ⟨hfix, ht23_pos, planarLoopHomoclinicP2_of_returnMap3_zero hρ hδ hε hU hS hμ₃_dom hfix⟩

/-- **Section 4.1.2 (Homoclinic `p₂ → p₂` trichotomy)**: there exists a uniform contraction radius
`η ∈ (0, ε)` such that `t41 (-1) μ₃ ∘ t34 ε lamU lamS` maps `[-η, 0]` into `[0, δ]` and `R₃` is
`(1/2)`-Lipschitz on `[-η, 0]` for all `μ₃ ∈ [0, δ / 2]`. Moreover, for every `μ₃ ∈ (0, δ / 2)`
and `|μ₂ - t12 0 ρ δ μ₃| ≤ η / 2`:
- if `μ₂ < t12 0 ρ δ μ₃`, `R₃` has a unique attracting fixed point `x₃* ∈ [-η, 0)` with
  `R₃^[n] 0 → x₃*`, and `x₁* := t41 (-1) μ₃ (t34 ε lamU lamS x₃*) ∈ (0, δ)` generates a periodic
  planar orbit;
- if `μ₂ = t12 0 ρ δ μ₃`, `R₃(0) = 0` and there is a homoclinic loop `p₂ → p₂`;
- if `t12 0 ρ δ μ₃ < μ₂`, `R₃` has no fixed point in `[-η, 0]` and every orbit in `[-η, 0]`
  escapes strictly to the right of `0` in finite time. -/
theorem unfoldingZero_homoclinicP2_trichotomy {ρ δ ε lamU lamS D : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hdom : |lamU| < |lamS|) :
    ∃ η ∈ Ioo 0 ε,
      (∀ μ₃ ∈ Icc 0 (δ / 2),
        MapsTo (fun x ↦ t41 (-1) μ₃ (t34 ε lamU lamS x)) (Icc (-η) 0) (Icc 0 δ)) ∧
      (∀ μ₂ : ℝ, ∀ μ₃ ∈ Icc 0 (δ / 2),
        LipschitzOnWith (1 / 2) (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η) 0)) ∧
      ∀ μ₃ ∈ Ioo 0 (δ / 2), ∀ μ₂ : ℝ, |μ₂ - t12 0 ρ δ μ₃| ≤ η / 2 →
        ((μ₂ < t12 0 ρ δ μ₃ →
          MapsTo (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η) 0) (Icc (-η) 0) ∧
          ∃ x₃Star ∈ Ico (-η) 0,
            returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star ∧
            (∀ y ∈ Icc (-η) 0,
              returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) y = y → y = x₃Star) ∧
            (∀ x ∈ Icc (-η) 0,
              Tendsto (fun n ↦ (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x)
                atTop (𝓝 x₃Star)) ∧
            let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
            x₁Star ∈ Ioo 0 δ ∧ t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∈ Ioo (-ε) 0 ∧
            IsFixedPt (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) x₁Star ∧
            (let T := planarLoopPeriod 0 μ₂ ρ δ ε lamU x₁Star
             let γ := planarLoopOrbit 0 μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
             let t₁ := tau12 0 δ x₁Star; let t₂ := t₁ + 1
             let t₃ := t₂ + tau34 ε lamU (t23 (-1) μ₂ (t12 0 ρ δ x₁Star))
             0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
             t₁ ∈ Ioo 0 T ∧ γ t₁ = vec2 δ (t12 0 ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
             t₂ ∈ Ioo 0 T ∧ γ t₂ = toAmbientU2 D (vec2 (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)) (-ε)) ∧
               γ t₂ ∈ toAmbientU2 D '' sigma3 ε ∧
             t₃ ∈ Ioo 0 T ∧ γ t₃ = toAmbientU2 D
                 (vec2 (-ε) (t34 ε lamU lamS (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)))) ∧
               γ t₃ ∈ toAmbientU2 D '' sigma4 ε)) ∧
         (μ₂ = t12 0 ρ δ μ₃ →
          returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
          0 < t23 (-1) μ₂ 0 ∧
          (let τ₁₂ := tau12 0 δ μ₃; let T := Real.pi + τ₁₂ + 1; let p₂ := toAmbientU2 D 0
           ∃ γ : ℝ → E₂, Continuous γ ∧ Tendsto γ atBot (𝓝 p₂) ∧
             (fun t : ℝ ↦ ‖γ t - p₂‖ * Real.exp (-lamU * t)) =O[atBot] (1 : ℝ → ℝ) ∧
             (∀ t < 0, HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t) ∧
             (∀ t ≤ 0, γ t ∈ toAmbientU2 D '' u2Box ε) ∧
             γ 0 = toAmbientU2 D (vec2 (-ε) 0) ∧ γ 0 ∈ toAmbientU2 D '' sigma4 ε ∧
             γ Real.pi = vec2 μ₃ δ ∧ γ Real.pi ∈ sigma1 δ ∧
             (∀ t ∈ Ioo Real.pi (Real.pi + τ₁₂),
               HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t ∧ γ t ∈ u1Box δ) ∧
             γ (Real.pi + τ₁₂) = vec2 δ (t12 0 ρ δ μ₃) ∧ γ (Real.pi + τ₁₂) ∈ sigma2 δ ∧
             (∀ t ∈ Ioo (Real.pi + τ₁₂) T, HasDerivAt γ (vec2 (D - ε - δ) (-μ₂)) t) ∧
             γ T = toAmbientU2 D (vec2 0 (-ε)) ∧ γ T ∈ toAmbientU2 D '' sigma3 ε ∧
             (∀ t ≥ T, γ t ∈ toAmbientU2 D '' u2Box ε ∧
               ‖γ t - p₂‖ = ε * Real.exp (lamS * (t - T))) ∧
             (∀ t > T, HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t) ∧
             Tendsto γ atTop (𝓝 p₂) ∧
             (fun t : ℝ ↦ ‖γ t - p₂‖ * Real.exp (-lamS * t)) =O[atTop] (1 : ℝ → ℝ))) ∧
         (t12 0 ρ δ μ₃ < μ₂ →
          0 < returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 ∧
          (∀ x ∈ Icc (-η) 0, returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x) ∧
          (∀ x ∈ Icc (-η) 0,
            ∃ n : ℕ, 0 < (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x))) := by
  obtain ⟨ηs, _, L₁₂, M₃₄, hηs, _, _, _, hlip12, hlip34, hLM, _, _, ht34⟩ :=
    exists_typeI_radii hδ hε hρ hU hS hdom
  have ht34_neg : -t34 ε lamU lamS (-ηs) ≤ δ / 2 := by linarith
  have hmaps_all : ∀ μ₃ ∈ Icc 0 (δ / 2),
      MapsTo (fun x ↦ t41 (-1) μ₃ (t34 ε lamU lamS x)) (Icc (-ηs) 0) (Icc 0 δ) :=
    fun μ₃ hμ₃ ↦ t41_t34_mapsTo_Icc hε hU hS ht34_neg hμ₃
  have hlip_all : ∀ μ₂ : ℝ, ∀ μ₃ ∈ Icc 0 (δ / 2),
      LipschitzOnWith (1 / 2) (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-ηs) 0) :=
    fun μ₂ μ₃ hμ₃ ↦
      (r3_lipschitz_and_strictMono hδ hε hρ hU hS hlip12 hlip34 hLM (hmaps_all μ₃ hμ₃)).1
  refine ⟨ηs, hηs, hmaps_all, hlip_all, fun μ₃ hμ₃ μ₂ hdist_μ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hlt
    obtain ⟨hlip3, hmono3⟩ := r3_lipschitz_and_strictMono hδ hε hρ hU hS hlip12 hlip34 hLM
      (hmaps_all μ₃ (Ioo_subset_Icc_self hμ₃))
    have hmaps3 := r3_mapsTo_of_abs_le hU hS hηs.1 hlip3 hmono3 hdist_μ hlt
    have hR₃_lt : returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
      rw [returnMap3_zero hU hS, t23_canon]; linarith
    exact ⟨hmaps3, r3_fixedPt_and_orbit hδ hε hρ hU hS hηs hμ₃ ht34_neg hmaps3 hlip3 hR₃_lt⟩
  · intro heq
    exact unfoldingZero_homoclinicP2_regime hρ hδ hε hU hS
      ⟨hμ₃.1, hμ₃.2.trans (half_lt_self hδ)⟩ heq
  · intro hgt
    have hR₃_pos : 0 < returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 := by
      rw [returnMap3_zero hU hS, t23_canon]; linarith
    obtain ⟨hnofix, hesc⟩ := no_fixedPt_and_escape_right_of_gt_right (neg_nonpos.mpr hηs.1.le)
      (hlip_all μ₂ μ₃ (Ioo_subset_Icc_self hμ₃)) (by norm_num) hR₃_pos
    exact ⟨hR₃_pos, hnofix, hesc⟩

end HomoclinicP2

/-! ### Section 4.1.3: Non-central & central SNIC `pq₁ → pq₁` -/
section SnicBifurcation

/-- **Section 4.1.3 (Non-central SNIC curve)**: for `μ₂ ∈ Ioo (-ε) 0` (`Γ₁` crosses `U₂` from `Σ₃`
to `Σ₄`), `t34 ε lamU lamS μ₂ ∈ Ioo (-ε) 0` and `R₁(0) = 0` at `μ₁ = 0` holds if and only if
`μ₃ = -a₂ * t34 ε lamU lamS μ₂`. -/
theorem unfoldingZero_nonCentralSnic_iff {μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ}
    (hU : 0 < lamU) (hS : lamS < 0) (hμ₂ : μ₂ ∈ Ioo (-ε) 0) :
    t34 ε lamU lamS μ₂ ∈ Ioo (-ε) 0 ∧
      (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ 0 = 0 ↔ μ₃ = -a₂ * t34 ε lamU lamS μ₂) := by
  have hε : 0 < ε := by linarith [hμ₂.1, hμ₂.2]
  refine ⟨t34_mem_Ioo hε hU hS hμ₂, ?_⟩
  rw [returnMap1_zero_at_zero, t41_def]
  constructor <;> intro h <;> linarith

/-- Canonical orientation-reversing (`a₂ = -1`) non-central SNIC condition for `μ₂ ∈ Ioo (-ε) 0`:
`t34 ε lamU lamS μ₂ ∈ Ioo (-ε) 0` and `R₁(0) = 0 ↔ μ₃ = t34 ε lamU lamS μ₂`. -/
theorem unfoldingZero_nonCentralSnic_canon_iff {μ₂ μ₃ ρ δ ε lamU lamS a₁ : ℝ}
    (hU : 0 < lamU) (hS : lamS < 0) (hμ₂ : μ₂ ∈ Ioo (-ε) 0) :
    t34 ε lamU lamS μ₂ ∈ Ioo (-ε) 0 ∧
      (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS a₁ (-1) 0 = 0 ↔ μ₃ = t34 ε lamU lamS μ₂) := by
  simpa using unfoldingZero_nonCentralSnic_iff (μ₂ := μ₂) (μ₃ := μ₃) (ρ := ρ) (δ := δ)
    (a₁ := a₁) (a₂ := -1) hU hS hμ₂

/-- Along the non-central SNIC curve for `-ε < μ₂ < 0`, the critical value
`t34 ε lamU lamS μ₂` is strictly negative. -/
theorem unfoldingZero_nonCentralSnic_neg_of_mem {μ₂ ε lamU lamS : ℝ}
    (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (hμ₂ : μ₂ ∈ Ioo (-ε) 0) :
    t34 ε lamU lamS μ₂ < 0 :=
  (t34_mem_Ioo hε hU hS hμ₂).2

/-- **Section 4.1.3 (SNIC `pq₁ → pq₁` trichotomy)**: there exist `η₁ ∈ (0, δ)` and `η₃ ∈ (0, ε)`
such that for all `μ₂ ∈ [-η₃, 0)` and `μ₃ : ℝ`, `R₁` is `(1/2)`-Lipschitz on `[0, η₁]` and:
- if `μ₃ = t34 ε lamU lamS μ₂`, `R₁(0) = 0` and a non-central SNIC trajectory `pq₁ → pq₁` exists;
- if `μ₃ < t34 ε lamU lamS μ₂`, `R₁(0) < 0` (central SNIC regime), `R₁` has no fixed point in
  `[0, η₁]`, and every orbit in `[0, η₁]` escapes strictly left of `0` in finite steps;
- if `t34 ε lamU lamS μ₂ < μ₃` and `μ₃ - t34 ε lamU lamS μ₂ ≤ η₁ / 2`, `R₁` maps `[0, η₁]` into
  itself as a `(1/2)`-contraction with a unique attracting fixed point `x₁* ∈ (0, η₁]`,
  `R₁^[n] 0 → x₁*`, and an associated periodic planar orbit. -/
theorem unfoldingZero_snic_trichotomy {ρ δ ε lamU lamS D : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hdom : |lamU| < |lamS|) :
    ∃ η₁ ∈ Ioo 0 δ, ∃ η₃ ∈ Ioo 0 ε, ∀ μ₂ ∈ Ico (-η₃) 0, ∀ μ₃ : ℝ,
      LipschitzOnWith (1 / 2) (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) ∧
      ((μ₃ = t34 ε lamU lamS μ₂ →
        returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
        (let τ₃₄ := tau34 ε lamU μ₂; let T := 1 + τ₃₄ + Real.pi
         ∃ γ : ℝ → E₂, Continuous γ ∧ Tendsto γ atBot (𝓝 (vec2 0 0)) ∧
           (∀ t < 0, HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t) ∧
           (∀ t ≤ 0, γ t ∈ u1Box δ) ∧ γ 0 = vec2 δ 0 ∧ γ 0 ∈ sigma2 δ ∧
           (∀ t ∈ Ioo 0 1, HasDerivAt γ (vec2 (D - ε - δ) (-μ₂)) t) ∧
           γ 1 = toAmbientU2 D (vec2 μ₂ (-ε)) ∧ γ 1 ∈ toAmbientU2 D '' sigma3 ε ∧
           (∀ t ∈ Ioo 1 (1 + τ₃₄),
             HasDerivAt γ (vec2 (lamS * (γ t 0 - D)) (lamU * γ t 1)) t ∧
             γ t ∈ toAmbientU2 D '' u2Box ε) ∧
           γ (1 + τ₃₄) = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS μ₂)) ∧
           γ (1 + τ₃₄) ∈ toAmbientU2 D '' sigma4 ε ∧ γ T = vec2 0 δ ∧ γ T ∈ sigma1 δ ∧
           (∀ t ≥ T, γ t 0 = 0 ∧ γ t ∈ u1Box δ ∧ ‖γ t‖ = δ * Real.exp (ρ * (t - T))) ∧
           (∀ t > T, HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t) ∧
           Tendsto γ atTop (𝓝 (vec2 0 0)) ∧
           (fun t : ℝ ↦ ‖γ t‖ * Real.exp (-ρ * t)) =O[atTop] (1 : ℝ → ℝ))) ∧
       (μ₃ < t34 ε lamU lamS μ₂ →
        returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 ∧
        (∀ x ∈ Icc 0 η₁, returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x) ∧
        (∀ x ∈ Icc 0 η₁,
          ∃ n : ℕ, (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x < 0)) ∧
       (t34 ε lamU lamS μ₂ < μ₃ → μ₃ - t34 ε lamU lamS μ₂ ≤ η₁ / 2 →
        MapsTo (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) (Icc 0 η₁) ∧
        ∃ x₁Star ∈ Ioc 0 η₁,
          returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star ∧
          (∀ y ∈ Icc 0 η₁,
            returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) y = y → y = x₁Star) ∧
          (∀ x ∈ Icc 0 η₁,
            Tendsto (fun n ↦ (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x)
              atTop (𝓝 x₁Star)) ∧
          x₁Star ∈ Ioo 0 δ ∧ t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∈ Ioo (-ε) 0 ∧
          IsFixedPt (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) x₁Star ∧
          (let T := planarLoopPeriod 0 μ₂ ρ δ ε lamU x₁Star
           let γ := planarLoopOrbit 0 μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
           let t₁ := tau12 0 δ x₁Star; let t₂ := t₁ + 1
           let t₃ := t₂ + tau34 ε lamU (t23 (-1) μ₂ (t12 0 ρ δ x₁Star))
           0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
           t₁ ∈ Ioo 0 T ∧ γ t₁ = vec2 δ (t12 0 ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
           t₂ ∈ Ioo 0 T ∧ γ t₂ = toAmbientU2 D (vec2 (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)) (-ε)) ∧
             γ t₂ ∈ toAmbientU2 D '' sigma3 ε ∧
           t₃ ∈ Ioo 0 T ∧ γ t₃ = toAmbientU2 D
               (vec2 (-ε) (t34 ε lamU lamS (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)))) ∧
             γ t₃ ∈ toAmbientU2 D '' sigma4 ε))) := by
  obtain ⟨ηs, η₁, L₁₂, M₃₄, hηs, hη₁, _, _, hlip12, hlip34, _, hML, ht12_hi, _⟩ :=
    exists_typeI_radii hδ hε hρ hU hS hdom
  refine ⟨η₁, hη₁, ηs / 2, ⟨half_pos hηs.1, (half_lt_self hηs.1).trans hηs.2⟩, fun μ₂ hμ₂ μ₃ ↦ ?_⟩
  obtain ⟨_, hmaps_oo, hlip1, hmono1⟩ :=
    r1_mapsTo_and_lipschitz hδ hε hρ hU hS hηs hη₁ hlip12 hlip34 hML ht12_hi hμ₂
  refine ⟨hlip1, ?_, ?_, ?_⟩
  · intro heq
    have hμ₂_in : μ₂ ∈ Ioo (-ε) 0 := ⟨by linarith [hηs.2, hμ₂.1], hμ₂.2⟩
    have hfix : returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 :=
      ((unfoldingZero_nonCentralSnic_canon_iff (μ₃ := μ₃) (ρ := ρ) (δ := δ) (a₁ := -1)
        hU hS hμ₂_in).2).mpr heq
    exact ⟨hfix, planarLoopNonCentralSnic_of_returnMap1_zero hρ hδ hε hU hS hμ₂_in hfix⟩
  · intro hlt
    have hR₁_lt : returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
      rw [returnMap1_zero_at_zero, t41_canon]; linarith
    obtain ⟨hnofix, hesc⟩ := no_fixedPt_and_escape_left_of_lt_left hη₁.1.le hlip1 (by norm_num)
      hR₁_lt
    exact ⟨hR₁_lt, hnofix, hesc⟩
  · intro hgt hle
    have hR₁_pos : 0 < returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 := by
      rw [returnMap1_zero_at_zero, t41_canon]; linarith
    have hR₁_le : returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 ≤ η₁ / 2 := by
      rw [returnMap1_zero_at_zero, t41_canon]; exact hle
    exact r1_fixedPt_and_orbit hδ hε hρ hU hS hη₁ hmaps_oo hlip1 hmono1 hR₁_pos hR₁_le

end SnicBifurcation

/-! ### Section 4.1.4: Quadrant behaviors (Figure 6) -/
section Quadrants

/-- **Section 4.1.4 (Second quadrant `μ₂ < 0, μ₃ > 0` small)**: both `R₁` (on `[0, η₁]`) and `R₃`
(on `[-η_s, 0]`) are `(1/2)`-contractions mapping into themselves, with unique attracting fixed
points `x₁* ∈ (0, η₁]` and `x₃* ∈ [-η_s, 0)` satisfying the semi-conjugacy correspondence
`x₃* = t23 (-1) μ₂ (t12 0 ρ δ x₁*)` and `x₁* = t41 (-1) μ₃ (t34 ε lamU lamS x₃*)`, so both
`R₁^[n] 0 → x₁*` and `R₃^[n] 0 → x₃*` and `x₁*` generates a periodic planar orbit. -/
theorem unfoldingZero_quadrantII_both_converge {ρ δ ε lamU lamS D : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hdom : |lamU| < |lamS|) :
    ∃ η₁ ∈ Ioo 0 δ, ∃ η_s ∈ Ioo 0 ε, ∃ η₂ ∈ Ioo 0 ε, ∃ η₃ ∈ Ioo 0 δ,
      ∀ μ₂ ∈ Ico (-η₂) 0, ∀ μ₃ ∈ Ioc 0 η₃,
        MapsTo (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) (Icc 0 η₁) ∧
        LipschitzOnWith (1 / 2) (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) ∧
        MapsTo (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η_s) 0) (Icc (-η_s) 0) ∧
        LipschitzOnWith (1 / 2)
          (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η_s) 0) ∧
        ∃ x₁Star ∈ Ioc 0 η₁, ∃ x₃Star ∈ Ico (-η_s) 0,
          returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star ∧
          (∀ y ∈ Icc 0 η₁,
            returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) y = y → y = x₁Star) ∧
          (∀ x ∈ Icc 0 η₁,
            Tendsto (fun n ↦ (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x)
              atTop (𝓝 x₁Star)) ∧
          returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star ∧
          (∀ y ∈ Icc (-η_s) 0,
            returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) y = y → y = x₃Star) ∧
          (∀ x ∈ Icc (-η_s) 0,
            Tendsto (fun n ↦ (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x)
              atTop (𝓝 x₃Star)) ∧
          x₃Star = t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∧
          x₁Star = t41 (-1) μ₃ (t34 ε lamU lamS x₃Star) ∧
          x₁Star ∈ Ioo 0 δ ∧ x₃Star ∈ Ioo (-ε) 0 ∧
          IsFixedPt (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) x₁Star ∧
          (let T := planarLoopPeriod 0 μ₂ ρ δ ε lamU x₁Star
           let γ := planarLoopOrbit 0 μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
           let t₁ := tau12 0 δ x₁Star; let t₂ := t₁ + 1
           let t₃ := t₂ + tau34 ε lamU (t23 (-1) μ₂ (t12 0 ρ δ x₁Star))
           0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
           t₁ ∈ Ioo 0 T ∧ γ t₁ = vec2 δ (t12 0 ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
           t₂ ∈ Ioo 0 T ∧ γ t₂ = toAmbientU2 D (vec2 (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)) (-ε)) ∧
             γ t₂ ∈ toAmbientU2 D '' sigma3 ε ∧
           t₃ ∈ Ioo 0 T ∧ γ t₃ = toAmbientU2 D
               (vec2 (-ε) (t34 ε lamU lamS (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)))) ∧
             γ t₃ ∈ toAmbientU2 D '' sigma4 ε) := by
  obtain ⟨ηs, η₁, L₁₂, M₃₄, hηs, hη₁, hη₁_le, _, hlip12, hlip34, hLM, hML, ht12_hi, ht34⟩ :=
    exists_typeI_radii hδ hε hρ hU hS hdom
  refine ⟨η₁, hη₁, ηs, hηs, ηs / 2, ⟨half_pos hηs.1, (half_lt_self hηs.1).trans hηs.2⟩,
    η₁ / 4, ⟨div_pos hη₁.1 (by norm_num), (div_lt_self hη₁.1 (by norm_num)).trans hη₁.2⟩,
    fun μ₂ hμ₂ μ₃ hμ₃ ↦ ?_⟩
  obtain ⟨hmaps1_s, hmaps1_oo, hlip1, hmono1⟩ :=
    r1_mapsTo_and_lipschitz hδ hε hρ hU hS hηs hη₁ hlip12 hlip34 hML ht12_hi hμ₂
  have hμ₂_in : μ₂ ∈ Ioo (-ε) 0 := ⟨by linarith [hηs.2, hμ₂.1], hμ₂.2⟩
  have ht34_μ₂_neg : t34 ε lamU lamS μ₂ < 0 := (t34_mem_Ioo hε hU hS hμ₂_in).2
  have ht34_μ₂_lo : t34 ε lamU lamS (-ηs) ≤ t34 ε lamU lamS μ₂ :=
    (t34_strictMonoOn hε hU hS).monotoneOn (mem_Iic.mpr (neg_nonpos.mpr hηs.1.le))
      hμ₂.2.le (by linarith [hμ₂.1, hηs.1])
  have hR₁_pos : 0 < returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 := by
    rw [returnMap1_zero_at_zero, t41_canon]; linarith [hμ₃.1]
  have hR₁_le : returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 ≤ η₁ / 2 := by
    rw [returnMap1_zero_at_zero, t41_canon]; linarith [hμ₃.2]
  obtain ⟨hmaps1, x₁Star, hx₁_Ioc, hfix₁, huniq₁, htend₁, hx₁_Ioo, hx₂₃_mem, hfix₁_pt, horb⟩ :=
    r1_fixedPt_and_orbit (D := D) hδ hε hρ hU hS hη₁ hmaps1_oo hlip1 hmono1 hR₁_pos hR₁_le
  have hμ₃_cc : μ₃ ∈ Icc 0 (δ / 2) := ⟨hμ₃.1.le, by linarith [hμ₃.2, hη₁_le]⟩
  have hmaps41 : MapsTo (fun x ↦ t41 (-1) μ₃ (t34 ε lamU lamS x)) (Icc (-ηs) 0) (Icc 0 δ) :=
    t41_t34_mapsTo_Icc hε hU hS (by linarith [ht34, hη₁_le]) hμ₃_cc
  have hmaps41_η₁ :
      MapsTo (fun x ↦ t41 (-1) μ₃ (t34 ε lamU lamS x)) (Icc (-ηs) 0) (Icc 0 η₁) := by
    intro x hx
    have hmono34 := (t34_strictMonoOn hε hU hS).monotoneOn
    have hlo : t34 ε lamU lamS (-ηs) ≤ t34 ε lamU lamS x :=
      hmono34 (mem_Iic.mpr (neg_nonpos.mpr hηs.1.le)) hx.2 hx.1
    have hhi : t34 ε lamU lamS x ≤ 0 := by
      simpa [t34_zero hU hS] using hmono34 hx.2 le_rfl hx.2
    dsimp only; rw [mem_Icc, t41_canon]
    exact ⟨by linarith [hμ₃.1], by linarith [hμ₃.2, ht34]⟩
  obtain ⟨hlip3, _⟩ :=
    r3_lipschitz_and_strictMono (μ₂ := μ₂) hδ hε hρ hU hS hlip12 hlip34 hLM hmaps41
  have hmaps3 :
      MapsTo (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-ηs) 0) (Icc (-ηs) 0) := by
    intro x hx
    have hy1 := hmaps41_η₁ hx
    have ht12_lo : 0 ≤ t12 0 ρ δ (t41 (-1) μ₃ (t34 ε lamU lamS x)) := t12_nonneg hδ.le
    have ht12_up : t12 0 ρ δ (t41 (-1) μ₃ (t34 ε lamU lamS x)) ≤ ηs / 2 :=
      ((t12_strictMonoOn_of_zero hρ hδ).monotoneOn hy1.1 hη₁.1.le hy1.2).trans ht12_hi
    rw [mem_Icc, returnMap3_def, t23_canon]
    exact ⟨by linarith [hμ₂.1], by linarith [hμ₂.2]⟩
  have hR₃_lt : returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
    rw [returnMap3_zero hU hS, t23_canon]; linarith [hμ₂.2, t12_pos_of_zero (ρ := ρ) hδ hμ₃.1]
  obtain ⟨x₃Star, _, hfix₃, huniq₃, htend₃, _, hx₃_Ico⟩ :=
    existsUnique_fixedPt_of_mapsTo_lipschitzOnWith_Icc (neg_lt_zero.mpr hηs.1) hmaps3 hlip3
      (by norm_num)
  have hx₃_mem := hx₃_Ico hR₃_lt
  have hx₃_eq : x₃Star = t23 (-1) μ₂ (t12 0 ρ δ x₁Star) :=
    (huniq₃ _ (hmaps1_s ⟨hx₁_Ioc.1.le, hx₁_Ioc.2⟩)
      (isFixedPt_returnMap3_of_isFixedPt_returnMap1 hfix₁_pt).eq).symm
  have hx₁_eq : x₁Star = t41 (-1) μ₃ (t34 ε lamU lamS x₃Star) :=
    (huniq₁ _ (hmaps41_η₁ ⟨hx₃_mem.1, hx₃_mem.2.le⟩)
      (isFixedPt_returnMap1_of_isFixedPt_returnMap3 hfix₃).eq).symm
  refine ⟨hmaps1, hlip1, hmaps3, hlip3, x₁Star, hx₁_Ioc, x₃Star, hx₃_mem, hfix₁, huniq₁,
    htend₁, hfix₃, huniq₃, htend₃, hx₃_eq, hx₁_eq, hx₁_Ioo,
    ⟨by linarith [hηs.2, hx₃_mem.1], hx₃_mem.2⟩, hfix₁_pt, horb⟩

/-- **Section 4.1.4 (First quadrant band `0 < μ₂ < t12 0 ρ δ μ₃` small)**: `Γ₁` exits the local
transit domain (`0 < t23 (-1) μ₂ 0 < ε`, exiting `U₂` through `x = ε`), while `Γ₂` (`R₃^[n] 0`)
converges to the unique attracting periodic-orbit fixed point `x₃* ∈ [-η, 0)` of `R₃`, yielding a
periodic planar orbit via `x₁* = t41 (-1) μ₃ (t34 ε lamU lamS x₃*)`. -/
theorem unfoldingZero_quadrantI_band {ρ δ ε lamU lamS D : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hdom : |lamU| < |lamS|) :
    ∃ η ∈ Ioo 0 ε, ∃ η₃ ∈ Ioo 0 (δ / 2),
      ∀ μ₃ ∈ Ioo 0 η₃, ∀ μ₂ : ℝ, 0 < μ₂ → μ₂ < t12 0 ρ δ μ₃ →
        0 < t23 (-1) μ₂ 0 ∧ t23 (-1) μ₂ 0 < ε ∧
        (let τ := lamU⁻¹ * Real.log (ε / μ₂)
         ∃ γ_exit : ℝ → E₂, 0 < τ ∧
           (∀ t : ℝ, HasDerivAt γ_exit (saddleNormalFormField lamU lamS (γ_exit t)) t) ∧
           γ_exit 0 = vec2 μ₂ (-ε) ∧ γ_exit 0 ∈ sigma3 ε ∧ (∀ t ∈ Icc 0 τ, γ_exit t ∈ u2Box ε) ∧
           γ_exit τ = vec2 ε (-ε * Real.exp (lamS * τ)) ∧ |γ_exit τ 1| < ε ∧
           ∀ t : ℝ, 0 < γ_exit t 0 ∧ γ_exit t ∉ sigma4 ε) ∧
        MapsTo (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η) 0) (Icc (-η) 0) ∧
        LipschitzOnWith (1 / 2) (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η) 0) ∧
        ∃ x₃Star ∈ Ico (-η) 0,
          returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star ∧
          (∀ y ∈ Icc (-η) 0,
            returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) y = y → y = x₃Star) ∧
          (∀ x ∈ Icc (-η) 0,
            Tendsto (fun n ↦ (returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x)
              atTop (𝓝 x₃Star)) ∧
          let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
          x₁Star ∈ Ioo 0 δ ∧ t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∈ Ioo (-ε) 0 ∧
          IsFixedPt (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) x₁Star ∧
          (let T := planarLoopPeriod 0 μ₂ ρ δ ε lamU x₁Star
           let γ := planarLoopOrbit 0 μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
           let t₁ := tau12 0 δ x₁Star; let t₂ := t₁ + 1
           let t₃ := t₂ + tau34 ε lamU (t23 (-1) μ₂ (t12 0 ρ δ x₁Star))
           0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
           t₁ ∈ Ioo 0 T ∧ γ t₁ = vec2 δ (t12 0 ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
           t₂ ∈ Ioo 0 T ∧ γ t₂ = toAmbientU2 D (vec2 (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)) (-ε)) ∧
             γ t₂ ∈ toAmbientU2 D '' sigma3 ε ∧
           t₃ ∈ Ioo 0 T ∧ γ t₃ = toAmbientU2 D
               (vec2 (-ε) (t34 ε lamU lamS (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)))) ∧
             γ t₃ ∈ toAmbientU2 D '' sigma4 ε) := by
  obtain ⟨ηs, _, L₁₂, _, hηs, _, _, hL₁₂, hlip12, hlip34, hLM, _, _, ht34⟩ :=
    exists_typeI_radii hδ hε hρ hU hS hdom
  have ht34_neg : -t34 ε lamU lamS (-ηs) ≤ δ / 2 := by linarith
  let η₃ : ℝ := min (δ / 4) ((ηs / 2) / ((L₁₂ : ℝ) + 1))
  have hη₃_pos : 0 < η₃ := lt_min (by linarith) (div_pos (half_pos hηs.1) (by linarith))
  have hη₃_lt : η₃ < δ / 2 := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨ηs, hηs, η₃, ⟨hη₃_pos, hη₃_lt⟩, fun μ₃ hμ₃ μ₂ hμ₂_pos hμ₂_lt ↦ ?_⟩
  obtain ⟨hμ₃_Ioo, ht12_le⟩ := t12_le_half_eta_of_lt hδ hL₁₂ hηs.1 hlip12 hμ₃
  have hμ₂_lt_ε : μ₂ < ε := by linarith [hηs.2]
  have hdist : |μ₂ - t12 0 ρ δ μ₃| ≤ ηs / 2 := by
    rw [abs_of_neg (sub_neg.mpr hμ₂_lt)]; linarith
  obtain ⟨hlip3, hmono3⟩ := r3_lipschitz_and_strictMono hδ hε hρ hU hS hlip12 hlip34 hLM
    (t41_t34_mapsTo_Icc hε hU hS ht34_neg (Ioo_subset_Icc_self hμ₃_Ioo))
  have hmaps3 := r3_mapsTo_of_abs_le hU hS hηs.1 hlip3 hmono3 hdist hμ₂_lt
  have hR₃_lt : returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
    rw [returnMap3_zero hU hS, t23_canon]; linarith
  exact ⟨by simpa using hμ₂_pos, by rw [t23_zero]; exact hμ₂_lt_ε,
    ⟨_, saddleNormalForm_pos_exits_right hU hS hμ₂_pos hμ₂_lt_ε⟩, hmaps3, hlip3,
    r3_fixedPt_and_orbit hδ hε hρ hU hS hηs hμ₃_Ioo ht34_neg hmaps3 hlip3 hR₃_lt⟩

/-- **Section 4.1.4 (Third quadrant band `t34 ε lamU lamS μ₂ < μ₃ < 0` small)**: `Γ₂` enters `Σ₁`
at `μ₃ ∈ (-δ, 0)` forming a central `O(1/t)` connection `p₂ → pq₁`, while `Γ₁` (`R₁^[n] 0`)
converges to the unique attracting periodic-orbit fixed point `x₁* ∈ (0, η₁]` of `R₁`, yielding a
periodic planar orbit. -/
theorem unfoldingZero_quadrantIII_band {ρ δ ε lamU lamS D : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hdom : |lamU| < |lamS|) :
    ∃ η₁ ∈ Ioo 0 δ, ∃ η₂ ∈ Ioo 0 ε,
      ∀ μ₂ ∈ Ico (-η₂) 0, ∀ μ₃ : ℝ, t34 ε lamU lamS μ₂ < μ₃ → μ₃ < 0 →
        t41 (-1) μ₃ 0 < 0 ∧ t41 (-1) μ₃ 0 = μ₃ ∧ vec2 μ₃ δ ∈ sigma1 δ ∧
        (∃ γ : ℝ → E₂,
          (∀ t ≥ 0, HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t) ∧
          γ 0 = vec2 μ₃ δ ∧ Tendsto γ atTop (𝓝 (0 : E₂)) ∧
          ∀ α > 0, ¬ ((fun t : ℝ ↦ ‖γ t‖ * Real.exp (α * t)) =O[atTop] (1 : ℝ → ℝ))) ∧
        MapsTo (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) (Icc 0 η₁) ∧
        LipschitzOnWith (1 / 2) (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) ∧
        ∃ x₁Star ∈ Ioc 0 η₁,
          returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star ∧
          (∀ y ∈ Icc 0 η₁,
            returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) y = y → y = x₁Star) ∧
          (∀ x ∈ Icc 0 η₁,
            Tendsto (fun n ↦ (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x)
              atTop (𝓝 x₁Star)) ∧
          x₁Star ∈ Ioo 0 δ ∧ t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∈ Ioo (-ε) 0 ∧
          IsFixedPt (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) x₁Star ∧
          (let T := planarLoopPeriod 0 μ₂ ρ δ ε lamU x₁Star
           let γ := planarLoopOrbit 0 μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
           let t₁ := tau12 0 δ x₁Star; let t₂ := t₁ + 1
           let t₃ := t₂ + tau34 ε lamU (t23 (-1) μ₂ (t12 0 ρ δ x₁Star))
           0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
           t₁ ∈ Ioo 0 T ∧ γ t₁ = vec2 δ (t12 0 ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
           t₂ ∈ Ioo 0 T ∧ γ t₂ = toAmbientU2 D (vec2 (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)) (-ε)) ∧
             γ t₂ ∈ toAmbientU2 D '' sigma3 ε ∧
           t₃ ∈ Ioo 0 T ∧ γ t₃ = toAmbientU2 D
               (vec2 (-ε) (t34 ε lamU lamS (t23 (-1) μ₂ (t12 0 ρ δ x₁Star)))) ∧
             γ t₃ ∈ toAmbientU2 D '' sigma4 ε) := by
  obtain ⟨ηs, η₁, L₁₂, M₃₄, hηs, hη₁, _, _, hlip12, hlip34, _, hML, ht12_hi, ht34⟩ :=
    exists_typeI_radii hδ hε hρ hU hS hdom
  refine ⟨η₁, hη₁, ηs / 2, ⟨half_pos hηs.1, (half_lt_self hηs.1).trans hηs.2⟩,
    fun μ₂ hμ₂ μ₃ hμ₃_gt hμ₃_lt ↦ ?_⟩
  obtain ⟨_, hmaps_oo, hlip1, hmono1⟩ :=
    r1_mapsTo_and_lipschitz hδ hε hρ hU hS hηs hη₁ hlip12 hlip34 hML ht12_hi hμ₂
  have ht34_lo : t34 ε lamU lamS (-ηs) ≤ t34 ε lamU lamS μ₂ :=
    (t34_strictMonoOn hε hU hS).monotoneOn (mem_Iic.mpr (neg_nonpos.mpr hηs.1.le))
      hμ₂.2.le (by linarith [hμ₂.1, hηs.1])
  have hμ₃_gt_negδ : -δ < μ₃ := by linarith [ht34_lo, ht34, hη₁.2]
  have hR₁_pos : 0 < returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 := by
    rw [returnMap1_zero_at_zero, t41_canon]; linarith
  have hR₁_le : returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 ≤ η₁ / 2 := by
    rw [returnMap1_zero_at_zero, t41_canon]; linarith [ht34_lo, ht34]
  obtain ⟨hmaps1, hfix_data⟩ :=
    r1_fixedPt_and_orbit (D := D) hδ hε hρ hU hS hη₁ hmaps_oo hlip1 hmono1 hR₁_pos hR₁_le
  refine ⟨by rw [t41_zero]; exact hμ₃_lt, t41_zero _ _,
    by rw [mem_sigma1_iff]; exact ⟨abs_lt.mpr ⟨hμ₃_gt_negδ, hμ₃_lt.trans hδ⟩, rfl⟩,
    ⟨_, snNormalForm_zero_not_nonCentral_left_orbit hρ hμ₃_lt δ⟩, hmaps1, hlip1, hfix_data⟩

end Quadrants

end Papers.arxiv_2412_12298
