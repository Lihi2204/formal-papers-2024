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
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2412_12298.ReturnMaps

/-!
# Type I Unfolding for Nonzero `μ₁` (`μ₁ < 0` and `μ₁ > 0`)

Formalization of Sections 4.2 (`μ₁ < 0`) and 4.3 (`μ₁ > 0`, `√μ₁ < δ`) in the Type I regime
(`0 < δ`, `0 < ε`, `ρ < 0`, `0 < lamU`, `lamS < 0`, `|lamU| < |lamS|`, `a₁ = a₂ = -1`) for
Nechyporenko, Ashwin, and Tsaneva-Atanasova, *A Novel Route to Oscillations via non-central
SNICeroclinic Bifurcation: Unfolding the Separatrix Loop Between a Saddle-Node and a Saddle*
(arXiv:2412.12298).

## Main declarations

- **Section 4.2 (`μ₁ < 0`)**: `unfoldingNeg_no_equilibria_in_U1`, `unfoldingNeg_homoclinicP2_iff`,
  `unfoldingNeg_homoclinicP2_canon`, `unfoldingNeg_homoclinicP2_trichotomy`,
  `unfoldingPos_erratum_beyond_three_states`.
- **Section 4.3.1 (Heteroclinic connections, `μ₁ > 0`)**: `unfoldingPos_heteroclinic_loop_iff`,
  `unfoldingPos_heteroclinic_loop_realization`, `unfoldingPos_mu3_sqrt_axis`,
  `unfoldingPos_mu2_zero_axis`, `unfoldingPos_mu2_zero_axis_of_le`.
- **Section 4.3.2 (Homoclinic loop `p₁ → p₁`, `μ₁ > 0`)**: `unfoldingPos_homoclinicP1_iff`,
  `unfoldingPos_homoclinicP1_trichotomy`.
- **Section 4.3.3 (Homoclinic loop `p₂ → p₂`, `μ₁ > 0`)**: `unfoldingPos_homoclinicP2_iff`,
  `unfoldingPos_homoclinicP2_canon`, `unfoldingPos_homoclinicP2_trichotomy`.
- **Section 4.3.4 (Joint periodic orbit and escape, `μ₁ > 0`)**:
  `unfoldingPos_joint_periodic_and_escape`.

## Source correspondence

Corresponds to `main-rev.tex`:
- Section 4.2 (`\label{sec:homhom2}`, `\label{cond_hc2}`, lines 478–493):
  `unfoldingNeg_no_equilibria_in_U1`, `unfoldingNeg_homoclinicP2_iff`,
  `unfoldingNeg_homoclinicP2_canon`, `unfoldingNeg_homoclinicP2_trichotomy`,
  `unfoldingPos_erratum_beyond_three_states`.
- Section 4.3.1–4.3.4 (lines 505–529): `unfoldingPos_heteroclinic_loop_iff`,
  `unfoldingPos_heteroclinic_loop_realization`, `unfoldingPos_mu3_sqrt_axis`,
  `unfoldingPos_mu2_zero_axis`, `unfoldingPos_mu2_zero_axis_of_le`, `unfoldingPos_homoclinicP1_iff`,
  `unfoldingPos_homoclinicP1_trichotomy`, `unfoldingPos_homoclinicP2_iff`,
  `unfoldingPos_homoclinicP2_canon`, `unfoldingPos_homoclinicP2_trichotomy`,
  `unfoldingPos_joint_periodic_and_escape`.

## Formalization notes

In Section 4.2 (`main-rev.tex`, line 492), the closing summary of
`\label{sec:homhom2}` writes "when `μ₁ > 0` the system can only be in three states" where
`μ₁ < 0` is intended. For `μ₁ = 1 / 16 > 0` (`δ = 1`, `ε = 1`, `ρ = -2`, `lamU = 1`, `lamS = -2`,
`a₁ = a₂ = -1`), the system realizes states beyond the `μ₁ < 0` trichotomy: a `p₁ ↔ p₂`
heteroclinic loop (`μ₂ = 0, μ₃ = 1 / 4`), a `p₁ → p₁` homoclinic fixed point (`μ₂ = -1 / 2,
μ₃ = t34 1 1 (-2) (-1 / 2) + 1 / 4`), and a `p₂ → p₂` homoclinic loop (`μ₃ = 1 / 2,
μ₂ = t12 (1 / 16) (-2) 1 (1 / 2)`), verified in `unfoldingPos_erratum_beyond_three_states`.
-/

@[expose] public section

namespace Papers.arxiv_2412_12298

open Filter Function Metric Set Topology
open scoped Asymptotics NNReal

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Private contraction, monotonicity, and trajectory-extraction helpers -/
section Helpers

private lemma t34_nonpos {ε lamU lamS x : ℝ}
    (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (hx : x ≤ 0) : t34 ε lamU lamS x ≤ 0 := by
  rcases eq_or_lt_of_le hx with rfl | hx_lt
  · exact (t34_zero hU hS).le
  · exact (t34_strictMonoOn hε hU hS hx le_rfl hx_lt).le.trans (t34_zero hU hS).le

private lemma t34_neg_of_neg {ε lamU lamS x : ℝ}
    (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (hx : x < 0) : t34 ε lamU lamS x < 0 := by
  rw [← t34_zero hU hS]; exact t34_strictMonoOn hε hU hS hx.le le_rfl hx

private lemma neg_t34_le_of_lipschitz {ε lamU lamS η : ℝ} {M₃₄ : ℝ≥0}
    (hU : 0 < lamU) (hS : lamS < 0) (hη : 0 ≤ η)
    (hlip : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η) 0)) {x : ℝ} (hx : x ∈ Icc (-η) 0) :
    -t34 ε lamU lamS x ≤ (M₃₄ : ℝ) * (-x) := by
  have hdist := hlip.dist_le_mul x hx 0 (right_mem_Icc.mpr (neg_nonpos.mpr hη))
  rw [t34_zero hU hS, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, abs_of_nonpos hx.2] at hdist
  exact (neg_le_abs _).trans hdist

private lemma choose_eta3_of_t12_lip {ε lamU lamS : ℝ} {L₁₂ : ℝ≥0}
    (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|) :
    ∃ M₃₄ : ℝ≥0, 0 < M₃₄ ∧ M₃₄ ≤ 1 / 2 ∧ L₁₂ * M₃₄ ≤ 1 / 2 ∧
      ∃ η ∈ Ioo 0 ε, LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η) 0) := by
  let M₃₄ : ℝ≥0 := (1 / 2 : ℝ≥0) / (L₁₂ + 1)
  have hM₃₄_pos : 0 < M₃₄ :=
    div_pos (by norm_num) (add_pos_of_nonneg_of_pos L₁₂.coe_nonneg one_pos)
  have hprod : L₁₂ * M₃₄ ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe]; dsimp only [M₃₄]; push_cast
    have hden : 0 < (L₁₂ : ℝ) + 1 := add_pos_of_nonneg_of_pos L₁₂.coe_nonneg one_pos
    rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith [L₁₂.coe_nonneg]
  obtain ⟨η, hη, hlip⟩ := exists_eta_lipschitzOnWith_t34 hε hU hS hdom M₃₄ hM₃₄_pos
  exact ⟨M₃₄, hM₃₄_pos, div_le_self (by norm_num) le_add_self, hprod, η, hη, hlip⟩

private lemma choose_eta_pos_pair {μ₁ ρ δ ε lamU lamS : ℝ}
    (hμ₁ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hε : 0 < ε) (hρ : ρ < 0)
    (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|)
    (hcond : 2 * Real.sqrt μ₁ ≤ -ρ) :
    ∃ L₁₂ M₃₄ : ℝ≥0, LipschitzOnWith L₁₂ (t12 μ₁ ρ δ) (Icc (Real.sqrt μ₁) δ) ∧
      0 < M₃₄ ∧ M₃₄ * L₁₂ ≤ 1 / 4 ∧
      ∃ η₃ ∈ Ioo 0 ε, η₃ ≤ δ - Real.sqrt μ₁ ∧
        LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η₃) 0) ∧
        (let η₁ := η₃ / (2 * ((L₁₂ : ℝ) + 1))
         η₁ ∈ Ioo 0 (δ - Real.sqrt μ₁) ∧ (L₁₂ : ℝ) * η₁ ≤ η₃ / 2 ∧
         (M₃₄ : ℝ) * η₃ = η₁ / 2) := by
  have hlip12 := lipschitzOnWith_t12_pos hμ₁ hδ hρ hcond
  set L₁₂ : ℝ≥0 := ⟨δ * (-ρ) * (δ + Real.sqrt μ₁) / ((δ - Real.sqrt μ₁) * (4 * μ₁)),
    div_nonneg (mul_nonneg (mul_nonneg ((Real.sqrt_pos.mpr hμ₁).trans hδ).le
        (neg_pos.mpr hρ).le) (by linarith [Real.sqrt_pos.mpr hμ₁, hδ]))
      (mul_nonneg (sub_pos.mpr hδ).le (by positivity))⟩
  let M₃₄ : ℝ≥0 := (1 / 4 : ℝ≥0) / (L₁₂ + 1)
  have hM₃₄_pos : 0 < M₃₄ := div_pos (by norm_num) (add_pos_of_nonneg_of_pos L₁₂.coe_nonneg one_pos)
  obtain ⟨η₃_raw, hη₃_raw, hlip34_raw⟩ := exists_eta_lipschitzOnWith_t34 hε hU hS hdom M₃₄ hM₃₄_pos
  let η₃ : ℝ := min η₃_raw (δ - Real.sqrt μ₁)
  have hη₃_pos : 0 < η₃ := lt_min hη₃_raw.1 (sub_pos.mpr hδ)
  have hden_pos : 0 < (L₁₂ : ℝ) + 1 := add_pos_of_nonneg_of_pos L₁₂.coe_nonneg one_pos
  have hprod : M₃₄ * L₁₂ ≤ 1 / 4 := by
    rw [← NNReal.coe_le_coe]; dsimp only [M₃₄]; push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]; nlinarith [L₁₂.coe_nonneg]
  let η₁ : ℝ := η₃ / (2 * ((L₁₂ : ℝ) + 1))
  have hη₁_le_half : η₁ ≤ η₃ / 2 := by
    dsimp only [η₁]; rw [div_le_iff₀ (by positivity)]; nlinarith [hη₃_pos, L₁₂.coe_nonneg]
  have hLη : (L₁₂ : ℝ) * η₁ ≤ η₃ / 2 := by
    dsimp only [η₁]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [hη₃_pos, L₁₂.coe_nonneg]
  have hMη : (M₃₄ : ℝ) * η₃ = η₁ / 2 := by
    dsimp only [M₃₄, η₁]; push_cast; field_simp [hden_pos.ne']; ring
  exact ⟨L₁₂, M₃₄, hlip12, hM₃₄_pos, hprod, η₃,
    ⟨hη₃_pos, (min_le_left _ _).trans_lt hη₃_raw.2⟩, min_le_right _ _,
    hlip34_raw.mono (Icc_subset_Icc_left (neg_le_neg (min_le_left _ _))),
    ⟨div_pos hη₃_pos (by positivity),
      hη₁_le_half.trans_lt ((half_lt_self hη₃_pos).trans_le (min_le_right _ _))⟩, hLη, hMη⟩

private lemma returnMap3_mapsTo_of_lip {μ₁ μ₂ μ₃ ρ δ ε lamU lamS η : ℝ}
    (hρ : ρ < 0) (hδ : 0 < δ) (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0) (hη : 0 < η)
    (hmaps_dom : ∀ x ∈ Icc (-η) 0,
      t41 (-1) μ₃ (t34 ε lamU lamS x) ∈ if μ₁ < 0 then univ else Ici (Real.sqrt μ₁))
    (hlip : LipschitzOnWith (1 / 2) (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))
      (Icc (-η) 0))
    (hμ₂_lt : μ₂ < t12 μ₁ ρ δ μ₃) (hμ₂_close : |μ₂ - t12 μ₁ ρ δ μ₃| ≤ η / 2) :
    (MapsTo (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η) 0) (Icc (-η) 0) ∧
      returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0) := by
  set R₃ := returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
  have hR₃0 : R₃ 0 = μ₂ - t12 μ₁ ρ δ μ₃ := by dsimp only [R₃]; rw [returnMap3_zero hU hS, t23_canon]
  have hR₃0_neg : R₃ 0 < 0 := by linarith
  have hdist := hlip.dist_le_mul (-η) (left_mem_Icc.mpr (neg_nonpos.mpr hη.le))
    0 (right_mem_Icc.mpr (neg_nonpos.mpr hη.le))
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη] at hdist
  change |R₃ (-η) - R₃ 0| ≤ ((1 / 2 : ℝ≥0) : ℝ) * η at hdist
  have hR₃_left : -η ≤ R₃ (-η) := by
    have := (abs_le.mp hdist).1; norm_num at this; linarith [hR₃0, (abs_le.mp hμ₂_close).1]
  have hmono := returnMap3_strictMonoOn (μ₁ := μ₁) (μ₂ := μ₂) (μ₃ := μ₃) (a₁ := -1) (a₂ := -1)
    hρ hδ hε hU hS (by norm_num) (by norm_num) Icc_subset_Iic_self hmaps_dom
  exact ⟨fun x hx ↦ ⟨hR₃_left.trans
    (hmono.monotoneOn (left_mem_Icc.mpr (neg_nonpos.mpr hη.le)) hx hx.1),
    (hmono.monotoneOn hx (right_mem_Icc.mpr (neg_nonpos.mpr hη.le)) hx.2).trans
      hR₃0_neg.le⟩, hR₃0_neg⟩

private lemma returnMap3_trichotomy_of_lip {μ₁ μ₂ μ₃ ρ δ ε lamU lamS η : ℝ}
    (hρ : ρ < 0) (hδ : 0 < δ) (hε : 0 < ε) (hU : 0 < lamU) (hS : lamS < 0)
    (hη_pos : 0 < η) (hη_lt : η < ε)
    (hmaps_dom : ∀ x ∈ Icc (-η) 0,
      t41 (-1) μ₃ (t34 ε lamU lamS x) ∈ if μ₁ < 0 then univ else Ici (Real.sqrt μ₁))
    (hmaps_Ioo : ∀ x ∈ Ico (-η) 0,
      t41 (-1) μ₃ (t34 ε lamU lamS x) ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ)
    (hμ₃_Ioo : μ₃ ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ)
    (hlip : LipschitzOnWith (1 / 2) (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))
      (Icc (-η) 0)) :
    (let R₃ := returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
     let R₁ := returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
     (μ₂ < t12 μ₁ ρ δ μ₃ → |μ₂ - t12 μ₁ ρ δ μ₃| ≤ η / 2 →
       ∃ x₃Star ∈ Ico (-η) 0, R₃ x₃Star = x₃Star ∧
         (∀ y ∈ Icc (-η) 0, R₃ y = y → y = x₃Star) ∧
         (∀ x ∈ Icc (-η) 0, Tendsto (fun n ↦ R₃^[n] x) atTop (𝓝 x₃Star)) ∧
         let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
         x₁Star ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ ∧ IsFixedPt R₁ x₁Star ∧
         ∀ D : ℝ, (let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₁Star
           let γ := planarLoopOrbit μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
           let t₁ := tau12 μ₁ δ x₁Star
           0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
           γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
           γ (t₁ + 1) = toAmbientU2 D (vec2 x₃Star (-ε)) ∧ γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
           γ (t₁ + 1 + tau34 ε lamU x₃Star) = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃Star)) ∧
           γ (t₁ + 1 + tau34 ε lamU x₃Star) ∈ toAmbientU2 D '' sigma4 ε)) ∧
     (μ₂ = t12 μ₁ ρ δ μ₃ → R₃ 0 = 0 ∧
       ∀ D : ℝ, ∃ γ : ℝ → E₂, Continuous γ ∧
         Tendsto γ atBot (𝓝 (toAmbientU2 D 0)) ∧ Tendsto γ atTop (𝓝 (toAmbientU2 D 0)) ∧
         (fun t : ℝ ↦ ‖γ t - toAmbientU2 D 0‖ * Real.exp (-lamU * t)) =O[atBot] (1 : ℝ → ℝ) ∧
         (fun t : ℝ ↦ ‖γ t - toAmbientU2 D 0‖ * Real.exp (-lamS * t)) =O[atTop] (1 : ℝ → ℝ) ∧
         γ 0 = toAmbientU2 D (vec2 (-ε) 0) ∧ γ 0 ∈ toAmbientU2 D '' sigma4 ε ∧
         γ Real.pi = vec2 μ₃ δ ∧ γ Real.pi ∈ sigma1 δ ∧
         (let tπ := Real.pi + tau12 μ₁ δ μ₃
          γ tπ = vec2 δ (t12 μ₁ ρ δ μ₃) ∧ γ tπ ∈ sigma2 δ ∧
          γ (tπ + 1) = toAmbientU2 D (vec2 0 (-ε)) ∧ γ (tπ + 1) ∈ toAmbientU2 D '' sigma3 ε)) ∧
     (t12 μ₁ ρ δ μ₃ < μ₂ →
       (∀ x ∈ Icc (-η) 0, R₃ x ≠ x) ∧ ∀ x ∈ Icc (-η) 0, ∃ n : ℕ, 0 < R₃^[n] x)) := by
  set R₃ := returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
  set R₁ := returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
  refine ⟨fun hlt hclose ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨hmaps, hR₃0⟩ := returnMap3_mapsTo_of_lip hρ hδ hε hU hS hη_pos hmaps_dom hlip
      hlt hclose
    obtain ⟨x₃Star, hx₃_Icc, hx₃_fix, hx₃_uniq, hx₃_tend, _, hx₃_Ico⟩ :=
      existsUnique_fixedPt_of_mapsTo_lipschitzOnWith_Icc (neg_lt_zero.mpr hη_pos) hmaps hlip
        (by norm_num : (1 / 2 : ℝ≥0) < 1)
    specialize hx₃_Ico hR₃0
    let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
    have hx₁_fix := isFixedPt_returnMap1_of_isFixedPt_returnMap3 (hx₃_fix : IsFixedPt R₃ x₃Star)
    have hx₃_eq : t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) = x₃Star := by
      simpa only [returnMap3_apply] using hx₃_fix
    have hx₃_Ioo : t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) ∈ Ioo (-ε) 0 := by
      rw [hx₃_eq]; exact ⟨by linarith [hx₃_Ico.1], hx₃_Ico.2⟩
    refine ⟨x₃Star, hx₃_Ico, hx₃_fix, hx₃_uniq, hx₃_tend, hmaps_Ioo x₃Star hx₃_Ico,
      hx₁_fix, fun D ↦ ?_⟩
    obtain ⟨hT, hcont, hper, h0, hs1, _, h1, hs2, _, h2, hs3, _, h3, hs4⟩ :=
      planarLoopOrbit_periodic_of_isFixedPt_returnMap1 (D := D) hρ hδ hε hU hS
        (hmaps_Ioo x₃Star hx₃_Ico) hx₃_Ioo hx₁_fix
    rw [hx₃_eq] at h2 h3 hs4; exact ⟨hT, hcont, hper, h0, hs1, h1, hs2, h2, hs3, h3, hs4⟩
  · have hR₃0 : R₃ 0 = 0 := by
      dsimp only [R₃]; rw [returnMap3_zero hU hS, t23_canon, heq, sub_self]
    refine ⟨hR₃0, fun D ↦ ?_⟩
    obtain ⟨γ, hc, hb, hOb, _, _, h0, hs4, hpi, hs1, _, htau, hs2, _, hT, hs3, _, _, ht, hOt⟩ :=
      planarLoopHomoclinicP2_of_returnMap3_zero (D := D) hρ hδ hε hU hS hμ₃_Ioo hR₃0
    exact ⟨γ, hc, hb, ht, hOb, hOt, h0, hs4, hpi, hs1, ⟨htau, hs2, hT, hs3⟩⟩
  · have hR₃0 : 0 < R₃ 0 := by
      dsimp only [R₃]; rw [returnMap3_zero hU hS, t23_canon]; linarith
    exact no_fixedPt_and_escape_right_of_gt_right (neg_nonpos.mpr hη_pos.le) hlip
      (by norm_num : (1 / 2 : ℝ≥0) < 1) hR₃0

private lemma returnMap3_pos_lip_setup {μ₁ μ₃ ρ δ ε lamU lamS : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₃ : μ₃ ∈ Ioo (Real.sqrt μ₁) δ) (hε : 0 < ε) (hρ : ρ < 0)
    (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|) :
    ∃ η ∈ Ioo 0 ε,
      (∀ x ∈ Icc (-η) 0, t41 (-1) μ₃ (t34 ε lamU lamS x) ∈ Ici (Real.sqrt μ₁)) ∧
      (∀ x ∈ Ico (-η) 0, t41 (-1) μ₃ (t34 ε lamU lamS x) ∈ Ioo (Real.sqrt μ₁) δ) ∧
      ∀ μ₂ : ℝ, LipschitzOnWith (1 / 2)
        (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η) 0) := by
  have hδ_pos : 0 < δ := (Real.sqrt_pos.mpr hμ₁).trans (hμ₃.1.trans hμ₃.2)
  have hlip12 := lipschitzOnWith_t12_pos_Icc_of_gt hμ₁ hμ₃.1 hμ₃.2 hρ
  set L₁₂ : ℝ≥0 := ⟨δ * (-ρ) / (μ₃ ^ 2 - μ₁),
    div_nonneg (mul_nonneg hδ_pos.le (neg_pos.mpr hρ).le)
      (sub_pos.mpr (by nlinarith [Real.sq_sqrt hμ₁.le, Real.sqrt_pos.mpr hμ₁, hμ₃.1])).le⟩
  obtain ⟨M₃₄, _, hM₃₄_le, hprod, η₁, hη₁, hlip34₁⟩ :=
    choose_eta3_of_t12_lip (L₁₂ := L₁₂) hε hU hS hdom
  let η : ℝ := min η₁ (δ - μ₃)
  have hη_pos : 0 < η := lt_min hη₁.1 (sub_pos.mpr hμ₃.2)
  have hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η) 0) :=
    hlip34₁.mono (Icc_subset_Icc_left (neg_le_neg (min_le_left _ _)))
  have ht34_bound : -t34 ε lamU lamS (-η) < δ - μ₃ := by
    have h1 := neg_t34_le_of_lipschitz hU hS hη_pos.le hlip34
      (left_mem_Icc.mpr (neg_nonpos.mpr hη_pos.le))
    have hM_real : (M₃₄ : ℝ) ≤ 1 / 2 := hM₃₄_le
    linarith [hμ₃.2, show (M₃₄ : ℝ) * (-(-η)) ≤ (1 / 2 : ℝ) * (δ - μ₃) by
      nlinarith [hη_pos, min_le_right η₁ (δ - μ₃)]]
  have hmaps_Ico : ∀ x ∈ Icc (-η) 0, t41 (-1) μ₃ (t34 ε lamU lamS x) ∈ Ico μ₃ δ :=
    fun x hx ↦ by
      have hlo := (t34_strictMonoOn hε hU hS).monotoneOn (neg_nonpos.mpr hη_pos.le) hx.2 hx.1
      rw [t41_canon]; exact ⟨by linarith [t34_nonpos hε hU hS hx.2], by linarith⟩
  refine ⟨η, ⟨hη_pos, (min_le_left _ _).trans_lt hη₁.2⟩,
    fun x hx ↦ hμ₃.1.le.trans (hmaps_Ico x hx).1, fun x hx ↦ ⟨lt_of_lt_of_le hμ₃.1
      (hmaps_Ico x (Ico_subset_Icc_self hx)).1, (hmaps_Ico x (Ico_subset_Icc_self hx)).2⟩,
    fun μ₂ ↦ ?_⟩
  have h1 := lipschitzOnWith_returnMap3_of_t12_lipschitz (μ₂ := μ₂) (a₁ := -1) hlip34 hlip12
    (fun x hx ↦ Ico_subset_Icc_self (hmaps_Ico x hx))
  simp only [nnNorm_neg, nnNorm_one, one_mul, mul_one] at h1; exact h1.weaken hprod

private lemma returnMap1_mapsTo_t23_t12 {μ₁ μ₂ ρ δ ε lamU lamS η₁ η₃ : ℝ} {L₁₂ M₃₄ : ℝ≥0}
    (hμ₁ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hη₁_lt : η₁ < δ - Real.sqrt μ₁)
    (hlip12 : LipschitzOnWith L₁₂ (t12 μ₁ ρ δ) (Icc (Real.sqrt μ₁) δ))
    (hLη : (L₁₂ : ℝ) * η₁ ≤ η₃ / 2)
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η₃) 0))
    (hprod : M₃₄ * L₁₂ ≤ 1 / 2) (hμ₂_ge : -(η₃ / 2) ≤ μ₂) (hμ₂_lt : μ₂ < 0) (μ₃ : ℝ) :
    (MapsTo (t23 (-1) μ₂ ∘ t12 μ₁ ρ δ) (Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁)) (Ico (-η₃) 0) ∧
      LipschitzOnWith (1 / 2) (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))
        (Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁))) := by
  set I₁ := Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁)
  have hI₁_sub : I₁ ⊆ Icc (Real.sqrt μ₁) δ := Icc_subset_Icc_right (by linarith)
  have hmaps : MapsTo (t23 (-1) μ₂ ∘ t12 μ₁ ρ δ) I₁ (Ico (-η₃) 0) := fun x hx ↦ by
    have hnonneg := t12_nonneg ((Real.sqrt_pos.mpr hμ₁).trans hδ).le (μ₁ := μ₁) (ρ := ρ) (x := x)
    have hdist := hlip12.dist_le_mul x (hI₁_sub hx) (Real.sqrt μ₁) (left_mem_Icc.mpr hδ.le)
    rw [t12_pos_at_sqrt hμ₁.le, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg,
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hdist
    have hle := hdist.trans ((mul_le_mul_of_nonneg_left
      (by linarith [hx.2]) L₁₂.coe_nonneg).trans hLη)
    rw [Function.comp_apply, t23_canon]; exact ⟨by linarith, by linarith⟩
  have hlipR₁ : LipschitzOnWith (1 * M₃₄ * 1 * L₁₂)
      (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) I₁ := by
    simpa only [nnNorm_neg, nnNorm_one] using
      lipschitzOnWith_returnMap1_of_t34_lipschitz (μ₃ := μ₃) (a₂ := -1)
        (hlip12.mono hI₁_sub) hlip34 (hmaps.mono_right Ico_subset_Icc_self)
  exact ⟨hmaps, hlipR₁.weaken (by simpa only [one_mul, mul_one] using hprod)⟩

private lemma returnMap1_orbit_of_fixedPt {μ₁ μ₂ μ₃ ρ δ ε lamU lamS η₁ η₃ : ℝ}
    (hμ₁ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hε : 0 < ε) (hρ : ρ < 0)
    (hU : 0 < lamU) (hS : lamS < 0) (hη₁_pos : 0 < η₁) (hη₁_lt : η₁ < δ - Real.sqrt μ₁)
    (hη₃_lt : η₃ < ε)
    (hmaps13 : MapsTo (t23 (-1) μ₂ ∘ t12 μ₁ ρ δ)
      (Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁)) (Ico (-η₃) 0))
    (hlip : LipschitzOnWith (1 / 2) (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))
      (Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁)))
    (hgt : Real.sqrt μ₁ < returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁))
    (hle : returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) ≤
      Real.sqrt μ₁ + η₁ / 2) :
    (let I₁ := Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁)
     let R₁ := returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
     MapsTo R₁ I₁ I₁ ∧
     ∃ x₁Star ∈ Ioc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁),
       x₁Star ∈ Ioc (Real.sqrt μ₁) δ ∧ R₁ x₁Star = x₁Star ∧
       (∀ y ∈ I₁, R₁ y = y → y = x₁Star) ∧
       (∀ x ∈ I₁, Tendsto (fun n ↦ R₁^[n] x) atTop (𝓝 x₁Star)) ∧
       t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) ∈ Ioo (-ε) 0 ∧
       ∀ D : ℝ, (let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₁Star
         let γ := planarLoopOrbit μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
         let t₁ := tau12 μ₁ δ x₁Star
         let x₃ := t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star)
         0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
         γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
         γ (t₁ + 1) = toAmbientU2 D (vec2 x₃ (-ε)) ∧ γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
         γ (t₁ + 1 + tau34 ε lamU x₃) = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃)) ∧
         γ (t₁ + 1 + tau34 ε lamU x₃) ∈ toAmbientU2 D '' sigma4 ε)) := by
  set I₁ := Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁)
  set R₁ := returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
  have hδ_pos : 0 < δ := (Real.sqrt_pos.mpr hμ₁).trans hδ
  have hmono : StrictMonoOn R₁ I₁ :=
    returnMap1_strictMonoOn hρ hδ_pos hε hU hS (by norm_num) (by norm_num)
      (fun x hx ↦ by simp only [not_lt_of_gt hμ₁, ↓reduceIte, mem_Ici]; exact hx.1)
      (fun x hx ↦ (hmaps13 hx).2.le)
  have hdist := hlip.dist_le_mul (Real.sqrt μ₁ + η₁) (right_mem_Icc.mpr (by linarith))
    (Real.sqrt μ₁) (left_mem_Icc.mpr (by linarith))
  rw [Real.dist_eq, Real.dist_eq, show Real.sqrt μ₁ + η₁ - Real.sqrt μ₁ = η₁ by ring,
    abs_of_pos hη₁_pos] at hdist
  change |R₁ (Real.sqrt μ₁ + η₁) - R₁ (Real.sqrt μ₁)| ≤ ((1 / 2 : ℝ≥0) : ℝ) * η₁ at hdist
  have hR₁_right : R₁ (Real.sqrt μ₁ + η₁) ≤ Real.sqrt μ₁ + η₁ := by
    have := (abs_le.mp hdist).2; norm_num at this; linarith
  have hmaps : MapsTo R₁ I₁ I₁ := fun x hx ↦
    ⟨hgt.le.trans (hmono.monotoneOn (left_mem_Icc.mpr (by linarith)) hx hx.1),
      (hmono.monotoneOn hx (right_mem_Icc.mpr (by linarith)) hx.2).trans hR₁_right⟩
  obtain ⟨x₁Star, hx₁_Icc, hx₁_fix, hx₁_uniq, hx₁_tend, hx₁_Ioc, _⟩ :=
    existsUnique_fixedPt_of_mapsTo_lipschitzOnWith_Icc
      (by linarith : Real.sqrt μ₁ < Real.sqrt μ₁ + η₁) hmaps hlip (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hx₁_Ioo : x₁Star ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ := by
    simp only [not_lt_of_gt hμ₁, ↓reduceIte]
    exact ⟨(hx₁_Ioc hgt).1, by linarith [(hx₁_Ioc hgt).2]⟩
  have hx₃_mem : t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) ∈ Ico (-η₃) 0 := hmaps13 hx₁_Icc
  have hx₃_Ioo : t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) ∈ Ioo (-ε) 0 :=
    ⟨by linarith [hx₃_mem.1, hη₃_lt], hx₃_mem.2⟩
  refine ⟨hmaps, x₁Star, hx₁_Ioc hgt, ⟨(hx₁_Ioc hgt).1, by linarith [(hx₁_Ioc hgt).2]⟩,
    hx₁_fix, hx₁_uniq, hx₁_tend, hx₃_Ioo, fun D ↦ ?_⟩
  obtain ⟨hT, hcont, hper, h0, hs1, _, h1, hs2, _, h2, hs3, _, h3, hs4⟩ :=
    planarLoopOrbit_periodic_of_isFixedPt_returnMap1 (D := D) hρ hδ_pos hε hU hS
      hx₁_Ioo hx₃_Ioo hx₁_fix
  exact ⟨hT, hcont, hper, h0, hs1, h1, hs2, h2, hs3, h3, hs4⟩

end Helpers

/-! ### Section 4.2: Qualitative dynamics for `μ₁ < 0` (`\label{sec:homhom2}`) -/
section UnfoldingNeg

/-- When `μ₁ < 0`, `snNormalFormField μ₁ ρ` has no equilibria in the plane (and hence none in
`u1Box δ`). -/
theorem unfoldingNeg_no_equilibria_in_U1 {μ₁ ρ : ℝ} (hμ₁ : μ₁ < 0) :
    {v : E₂ | snNormalFormField μ₁ ρ v = 0} = ∅ :=
  snNormalFormField_zeroSet_of_neg hμ₁

/-- Homoclinic loop bifurcation condition `\label{cond_hc2}` at `p₂`: `R₃(0) = 0` holds if and
only if `μ₂ = -a₁ * t12 μ₁ ρ δ μ₃` (for every `μ₃ : ℝ`, without sign restriction). -/
theorem unfoldingNeg_homoclinicP2_iff {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ}
    (hU : 0 < lamU) (hS : lamS < 0) :
    returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ 0 = 0 ↔ μ₂ = -a₁ * t12 μ₁ ρ δ μ₃ := by
  rw [returnMap3_zero hU hS, t23_apply]; constructor <;> intro h <;> linarith

/-- In the canonical Type I orientation (`a₁ = -1`) with `μ₁ < 0` and `0 < δ`, the homoclinic
value `t12 μ₁ ρ δ μ₃` is strictly positive for every `μ₃ : ℝ` (negative, zero, or positive). -/
theorem unfoldingNeg_homoclinicP2_canon {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₂ : ℝ}
    (hμ₁ : μ₁ < 0) (hδ : 0 < δ) (hU : 0 < lamU) (hS : lamS < 0) :
    0 < t12 μ₁ ρ δ μ₃ ∧
      (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) a₂ 0 = 0 ↔ μ₂ = t12 μ₁ ρ δ μ₃) := by
  refine ⟨t12_pos_of_neg hμ₁ hδ, ?_⟩; rw [unfoldingNeg_homoclinicP2_iff hU hS]; simp

/-- Complete Type I trichotomy for `μ₁ < 0`: there exists `η ∈ (0, ε)` such that for every
`μ₃ ∈ (-δ / 2, δ / 2)` (with `μ₃ - t34 ε lamU lamS (-η) ∈ (-δ, δ)`, making `R₃` a
`1/2`-contraction on `[-η, 0]`) and every `μ₂ : ℝ`:
1. `μ₂ < t12 μ₁ ρ δ μ₃` (`|μ₂ - t12 μ₁ ρ δ μ₃| ≤ η / 2`) yields a unique attracting fixed point
   `x₃* ∈ [-η, 0)` of `R₃`, `R₃^[n] x → x₃*`, and a `T`-periodic planar orbit from `x₁*`;
2. `μ₂ = t12 μ₁ ρ δ μ₃` yields `R₃(0) = 0` and a homoclinic loop `p₂ → p₂`;
3. `t12 μ₁ ρ δ μ₃ < μ₂` yields no fixed point in `[-η, 0]` and finite-step right escape. -/
theorem unfoldingNeg_homoclinicP2_trichotomy {μ₁ ρ δ ε lamU lamS : ℝ}
    (hμ₁ : μ₁ < 0) (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0)
    (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|) :
    ∃ η ∈ Ioo 0 ε,
      ∀ μ₃ ∈ Ioo (-δ / 2) (δ / 2), ∀ μ₂ : ℝ,
        (let R₃ := returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
         let R₁ := returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
         μ₃ - t34 ε lamU lamS (-η) ∈ Ioo (-δ) δ ∧ LipschitzOnWith (1 / 2) R₃ (Icc (-η) 0) ∧
         (μ₂ < t12 μ₁ ρ δ μ₃ → |μ₂ - t12 μ₁ ρ δ μ₃| ≤ η / 2 →
           ∃ x₃Star ∈ Ico (-η) 0, R₃ x₃Star = x₃Star ∧
             (∀ y ∈ Icc (-η) 0, R₃ y = y → y = x₃Star) ∧
             (∀ x ∈ Icc (-η) 0, Tendsto (fun n ↦ R₃^[n] x) atTop (𝓝 x₃Star)) ∧
             let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
             x₁Star ∈ Ioo (-δ) δ ∧ IsFixedPt R₁ x₁Star ∧
             ∀ D : ℝ, (let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₁Star
               let γ := planarLoopOrbit μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
               let t₁ := tau12 μ₁ δ x₁Star
               0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
               γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
               γ (t₁ + 1) = toAmbientU2 D (vec2 x₃Star (-ε)) ∧
               γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
               γ (t₁ + 1 + tau34 ε lamU x₃Star) =
                 toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃Star)) ∧
               γ (t₁ + 1 + tau34 ε lamU x₃Star) ∈ toAmbientU2 D '' sigma4 ε)) ∧
         (μ₂ = t12 μ₁ ρ δ μ₃ → R₃ 0 = 0 ∧
           ∀ D : ℝ, ∃ γ : ℝ → E₂, Continuous γ ∧ Tendsto γ atBot (𝓝 (toAmbientU2 D 0)) ∧
             Tendsto γ atTop (𝓝 (toAmbientU2 D 0)) ∧
             (fun t : ℝ ↦ ‖γ t - toAmbientU2 D 0‖ * Real.exp (-lamU * t)) =O[atBot] (1 : ℝ → ℝ) ∧
             (fun t : ℝ ↦ ‖γ t - toAmbientU2 D 0‖ * Real.exp (-lamS * t)) =O[atTop] (1 : ℝ → ℝ) ∧
             γ 0 = toAmbientU2 D (vec2 (-ε) 0) ∧ γ 0 ∈ toAmbientU2 D '' sigma4 ε ∧
             γ Real.pi = vec2 μ₃ δ ∧ γ Real.pi ∈ sigma1 δ ∧
             (let tπ := Real.pi + tau12 μ₁ δ μ₃
              γ tπ = vec2 δ (t12 μ₁ ρ δ μ₃) ∧ γ tπ ∈ sigma2 δ ∧
              γ (tπ + 1) = toAmbientU2 D (vec2 0 (-ε)) ∧
              γ (tπ + 1) ∈ toAmbientU2 D '' sigma3 ε)) ∧
         (t12 μ₁ ρ δ μ₃ < μ₂ →
           (∀ x ∈ Icc (-η) 0, R₃ x ≠ x) ∧ ∀ x ∈ Icc (-η) 0, ∃ n : ℕ, 0 < R₃^[n] x)) := by
  let L₁₂ : ℝ≥0 := ⟨δ * (-ρ) / (-μ₁),
    div_nonneg (mul_nonneg hδ.le (neg_pos.mpr hρ).le) (neg_pos.mpr hμ₁).le⟩
  have hlip12 : LipschitzOnWith L₁₂ (t12 μ₁ ρ δ) (Icc (-δ) δ) := lipschitzOnWith_t12_neg hμ₁ hρ hδ
  obtain ⟨M₃₄, _, hM₃₄_le, hprod, η₁, hη₁, hlip34₁⟩ :=
    choose_eta3_of_t12_lip (L₁₂ := L₁₂) hε hU hS hdom
  let η : ℝ := min η₁ (δ / 2)
  have hη_pos : 0 < η := lt_min hη₁.1 (half_pos hδ)
  have hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η) 0) :=
    hlip34₁.mono (Icc_subset_Icc_left (neg_le_neg (min_le_left _ _)))
  have ht34_bound : -t34 ε lamU lamS (-η) < δ / 2 := by
    have h1 := neg_t34_le_of_lipschitz hU hS hη_pos.le hlip34
      (left_mem_Icc.mpr (neg_nonpos.mpr hη_pos.le))
    have hM_real : (M₃₄ : ℝ) ≤ 1 / 2 := hM₃₄_le
    linarith [show (M₃₄ : ℝ) * (-(-η)) ≤ (1 / 2 : ℝ) * (δ / 2) by
      nlinarith [hη_pos, min_le_right η₁ (δ / 2)]]
  refine ⟨η, ⟨hη_pos, (min_le_left _ _).trans_lt hη₁.2⟩, fun μ₃ hμ₃ μ₂ ↦ ?_⟩
  have hmaps_Ioo : ∀ x ∈ Icc (-η) 0, t41 (-1) μ₃ (t34 ε lamU lamS x) ∈ Ioo (-δ) δ := fun x hx ↦ by
    have hlo := (t34_strictMonoOn hε hU hS).monotoneOn (neg_nonpos.mpr hη_pos.le) hx.2 hx.1
    rw [t41_canon]; exact ⟨by linarith [hμ₃.1, t34_nonpos hε hU hS hx.2], by linarith [hμ₃.2]⟩
  have hlipR₃ : LipschitzOnWith (1 / 2)
      (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η) 0) := by
    have h1 := lipschitzOnWith_returnMap3_of_t12_lipschitz (μ₂ := μ₂) (a₁ := -1)
      hlip34 hlip12 (fun x hx ↦ Ioo_subset_Icc_self (hmaps_Ioo x hx))
    simp only [nnNorm_neg, nnNorm_one, one_mul, mul_one] at h1; exact h1.weaken hprod
  have htri := returnMap3_trichotomy_of_lip hρ hδ hε hU hS hη_pos ((min_le_left _ _).trans_lt hη₁.2)
    (fun _ _ ↦ by simp only [hμ₁, ↓reduceIte, mem_univ])
    (fun x hx ↦ by simp only [hμ₁, ↓reduceIte]; exact hmaps_Ioo x (Ico_subset_Icc_self hx))
    (by simp only [hμ₁, ↓reduceIte]; exact ⟨by linarith [hμ₃.1], by linarith [hμ₃.2]⟩) hlipR₃
  refine ⟨⟨by linarith [hμ₃.1, t34_nonpos hε hU hS (neg_nonpos.mpr hη_pos.le)],
    by linarith [hμ₃.2]⟩, hlipR₃, fun hlt hclose ↦ ?_, htri.2.1, htri.2.2⟩
  simpa only [hμ₁, ↓reduceIte] using htri.1 hlt hclose

/-- Erratum witness for the Section 4.2 summary sentence (`main-rev.tex`, line 492, which writes
"`μ₁ > 0`" where "`μ₁ < 0`" is intended): for `μ₁ = 1 / 16 > 0`, `δ = 1`, `ε = 1`, `ρ = -2`,
`lamU = 1`, `lamS = -2`, and `a₁ = a₂ = -1`, the system admits two equilibria in `U₁` and realizes
a `p₁ ↔ p₂` heteroclinic loop (`μ₂ = 0, μ₃ = 1 / 4`), a `p₁ → p₁` homoclinic fixed point
(`μ₂ = -1 / 2, μ₃ = t34 1 1 (-2) (-1 / 2) + 1 / 4`), and a `p₂ → p₂` homoclinic loop
(`μ₃ = 1 / 2, μ₂ = t12 (1 / 16) (-2) 1 (1 / 2)`). -/
theorem unfoldingPos_erratum_beyond_three_states :
    (let μ₁ : ℝ := 1 / 16; let δ : ℝ := 1; let ε : ℝ := 1
     let ρ : ℝ := -2; let lamU : ℝ := 1; let lamS : ℝ := -2
     snNormalFormField μ₁ ρ (vec2 (1 / 4) 0) = 0 ∧
     snNormalFormField μ₁ ρ (vec2 (-1 / 4) 0) = 0 ∧
     (returnMap1 μ₁ 0 (1 / 4) ρ δ ε lamU lamS (-1) (-1) (1 / 4) = 1 / 4 ∧
       returnMap3 μ₁ 0 (1 / 4) ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
       ∀ D : ℝ, (∃ γ₁ : ℝ → E₂, Continuous γ₁ ∧ Tendsto γ₁ atBot (𝓝 (vec2 (1 / 4) 0)) ∧
           Tendsto γ₁ atTop (𝓝 (toAmbientU2 D 0))) ∧
         (∃ γ₂ : ℝ → E₂, Continuous γ₂ ∧ Tendsto γ₂ atBot (𝓝 (toAmbientU2 D 0)) ∧
           Tendsto γ₂ atTop (𝓝 (vec2 (1 / 4) 0)))) ∧
     (let μ₂ : ℝ := -1 / 2; let μ₃ : ℝ := t34 ε lamU lamS (-1 / 2) + 1 / 4
      returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (1 / 4) = 1 / 4 ∧
      returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 ≠ 0) ∧
     (let μ₃ : ℝ := 1 / 2; let μ₂ : ℝ := t12 μ₁ ρ δ μ₃
      0 < μ₂ ∧ returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
      returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (1 / 4) ≠ 1 / 4 ∧
      ∀ D : ℝ, ∃ γ : ℝ → E₂, Continuous γ ∧
        Tendsto γ atBot (𝓝 (toAmbientU2 D 0)) ∧ Tendsto γ atTop (𝓝 (toAmbientU2 D 0)) ∧
        γ Real.pi = vec2 (1 / 2) 1 ∧
        γ (Real.pi + tau12 μ₁ 1 (1 / 2) + 1) = toAmbientU2 D (vec2 0 (-1)))) := by
  intro μ₁ δ ε ρ lamU lamS
  have hsqrt : Real.sqrt μ₁ = 1 / 4 := by
    dsimp only [μ₁]; rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨(snNormalFormField_eq_zero_iff (by norm_num) _).mpr
      (Or.inr ⟨by norm_num, Or.inl (by rw [hsqrt])⟩),
    (snNormalFormField_eq_zero_iff (by norm_num) _).mpr
      (Or.inr ⟨by norm_num, Or.inr (by rw [hsqrt]; ring_nf)⟩), ?_, ?_, ?_⟩
  · refine ⟨by rw [← hsqrt, returnMap1_sqrt_at_pos (by norm_num),
        t34_zero (by norm_num) (by norm_num), t41_zero],
      by rw [returnMap3_zero (by norm_num) (by norm_num), ← hsqrt,
        t12_pos_at_sqrt (by norm_num), t23_zero], fun D ↦ ?_⟩
    obtain ⟨_, _, _, _, ⟨γ₁, hc₁, hb₁, _, _, _, _, _, _, _, _, _, ht₁, _⟩,
        ⟨γ₂, hc₂, hb₂, _, _, _, _, _, _, _, _, _, ht₂, _⟩⟩ :=
      @planarLoopHeteroclinic_of_params μ₁ ρ δ ε lamU lamS D (by norm_num)
        (by rw [hsqrt]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [hsqrt] at hb₁ ht₂; exact ⟨⟨γ₁, hc₁, hb₁, ht₁⟩, ⟨γ₂, hc₂, hb₂, ht₂⟩⟩
  · intro μ₂ μ₃
    have ht34_neg := t34_neg_of_neg (ε := ε) (lamU := lamU) (lamS := lamS)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num : (-1 / 2 : ℝ) < 0)
    have ht12_zero : t12 μ₁ ρ δ μ₃ = 0 :=
      t12_of_pos_of_le (by norm_num) (by rw [hsqrt]; dsimp only [μ₃]; linarith)
    refine ⟨?_, by rw [returnMap3_zero (by norm_num) (by norm_num), ht12_zero, t23_zero]; norm_num⟩
    nth_rw 1 [hsqrt.symm]; rw [returnMap1_sqrt_at_pos (by norm_num), t41_canon]
    dsimp only [μ₂, μ₃]; linarith
  · intro μ₃ μ₂
    have hμ₂_pos := t12_pos_of_pos (μ₁ := μ₁) (ρ := ρ) (δ := δ) (x := μ₃)
      (by norm_num) (by norm_num) (by rw [hsqrt]; dsimp only [μ₃]; norm_num)
    have hr3 : returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 := by
      rw [returnMap3_zero (by norm_num) (by norm_num), t23_canon, sub_self]
    have ht34_val : t34 ε lamU lamS μ₂ = -(μ₂ ^ 2) := by
      rw [t34_def]; dsimp only [ε, lamU, lamS]
      rw [show (1 + (-2 : ℝ) / 1) = -1 by norm_num, Real.one_rpow,
        show (-(-2 : ℝ) / 1) = 2 by norm_num, Real.rpow_two, sq_abs]; ring
    refine ⟨hμ₂_pos, hr3, fun h ↦ by
      rw [← hsqrt, returnMap1_sqrt_at_pos (by norm_num), t41_canon, ht34_val] at h
      dsimp only [μ₃] at h; nlinarith [sq_nonneg μ₂], fun D ↦ ?_⟩
    obtain ⟨γ, hc, hb, _, _, _, _, _, hpi, _, _, _, _, _, hT, _, _, _, ht, _⟩ :=
      planarLoopHomoclinicP2_of_returnMap3_zero (D := D) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by
          simp only [show ¬(μ₁ < 0) by norm_num, ↓reduceIte, hsqrt]
          dsimp only [μ₃, δ]; constructor <;> norm_num) hr3
    exact ⟨γ, hc, hb, ht, hpi, hT⟩

end UnfoldingNeg

/-! ### Section 4.3: Qualitative dynamics for `0 < μ₁` with `√μ₁ < δ` -/
section UnfoldingPos

/-! #### Section 4.3.1: Persistence of heteroclinic connections -/

/-- Persistence of the bidirectional heteroclinic loop `p₁ ↔ p₂` for `0 ≤ μ₁`: simultaneous
return-map fixed points and separatrix targets `(t23 (-1) μ₂ 0 = 0, t41 (-1) μ₃ 0 = √μ₁)` hold
if and only if `(μ₂, μ₃) = (0, √μ₁)`. -/
theorem unfoldingPos_heteroclinic_loop_iff {μ₁ μ₂ μ₃ ρ δ ε lamU lamS : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hU : 0 < lamU) (hS : lamS < 0) :
    (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) = Real.sqrt μ₁ ∧
      returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
      t23 (-1) μ₂ 0 = 0 ∧ t41 (-1) μ₃ 0 = Real.sqrt μ₁) ↔
      μ₂ = 0 ∧ μ₃ = Real.sqrt μ₁ := by
  constructor
  · rintro ⟨_, _, h23, h41⟩; rw [t23_zero] at h23; rw [t41_zero] at h41; exact ⟨h23, h41⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, t23_zero _ _, t41_zero _ _⟩
    · rw [returnMap1_sqrt_at_pos hμ₁, t34_zero hU hS, t41_zero]
    · rw [returnMap3_zero hU hS, t12_pos_at_sqrt hμ₁, t23_zero]

/-- Explicit bidirectional heteroclinic loop realization at `(μ₂ = 0, μ₃ = √μ₁)` when `0 < μ₁`
and `√μ₁ < δ` via `planarLoopHeteroclinic_of_params`. -/
theorem unfoldingPos_heteroclinic_loop_realization {μ₁ ρ δ ε lamU lamS D : ℝ}
    (hμ₁ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hρ : ρ < 0) (hε : 0 < ε)
    (hU : 0 < lamU) (hS : lamS < 0) :
    (let q₁ := vec2 (Real.sqrt μ₁) 0; let p₂ := toAmbientU2 D 0
     returnMap1 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) = Real.sqrt μ₁ ∧
     returnMap2 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
     returnMap3 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
     returnMap4 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
     (∃ γ₁ : ℝ → E₂, Continuous γ₁ ∧ Tendsto γ₁ atBot (𝓝 q₁) ∧
       (∀ t < 0, HasDerivAt γ₁ (snNormalFormField μ₁ ρ (γ₁ t)) t) ∧ (∀ t ≤ 0, γ₁ t ∈ u1Box δ) ∧
       γ₁ 0 = vec2 δ 0 ∧ γ₁ 0 ∈ sigma2 δ ∧ (∀ t ∈ Ioo 0 1, HasDerivAt γ₁ (vec2 (D - ε - δ) 0) t) ∧
       γ₁ 1 = toAmbientU2 D (vec2 0 (-ε)) ∧ γ₁ 1 ∈ toAmbientU2 D '' sigma3 ε ∧
       (∀ t ≥ 1, γ₁ t ∈ toAmbientU2 D '' u2Box ε ∧ ‖γ₁ t - p₂‖ = ε * Real.exp (lamS * (t - 1))) ∧
       (∀ t > 1, HasDerivAt γ₁ (vec2 (lamS * (γ₁ t 0 - D)) (lamU * γ₁ t 1)) t) ∧
       Tendsto γ₁ atTop (𝓝 p₂) ∧
       (fun t ↦ ‖γ₁ t - p₂‖ * Real.exp (-lamS * t)) =O[atTop] (1 : ℝ → ℝ)) ∧
     (∃ γ₂ : ℝ → E₂, Continuous γ₂ ∧ Tendsto γ₂ atBot (𝓝 p₂) ∧
       (fun t ↦ ‖γ₂ t - p₂‖ * Real.exp (-lamU * t)) =O[atBot] (1 : ℝ → ℝ) ∧
       (∀ t < 0, HasDerivAt γ₂ (vec2 (lamS * (γ₂ t 0 - D)) (lamU * γ₂ t 1)) t) ∧
       (∀ t ≤ 0, γ₂ t ∈ toAmbientU2 D '' u2Box ε) ∧ γ₂ 0 = toAmbientU2 D (vec2 (-ε) 0) ∧
       γ₂ 0 ∈ toAmbientU2 D '' sigma4 ε ∧ γ₂ Real.pi = vec2 (Real.sqrt μ₁) δ ∧
       γ₂ Real.pi ∈ sigma1 δ ∧
       (∀ t ≥ Real.pi, γ₂ t ∈ u1Box δ ∧ ‖γ₂ t - q₁‖ = δ * Real.exp (ρ * (t - Real.pi))) ∧
       (∀ t > Real.pi, HasDerivAt γ₂ (snNormalFormField μ₁ ρ (γ₂ t)) t) ∧
       Tendsto γ₂ atTop (𝓝 q₁) ∧
       (fun t ↦ ‖γ₂ t - q₁‖ * Real.exp (-ρ * t)) =O[atTop] (1 : ℝ → ℝ))) :=
  planarLoopHeteroclinic_of_params hμ₁.le hδ hρ hε hU hS

/-- Dynamics along the axis `μ₃ = √μ₁` for `0 < μ₁`: `Γ₂` lands at `√μ₁`; for `μ₂ > 0`, `Γ₁`
exits (`0 < t23 (-1) μ₂ 0`); under `2 * √μ₁ ≤ -ρ`, for small `μ₂ < 0`, `R₁` has a unique
attracting fixed point `x₁* ∈ (√μ₁, δ]` generating a continuous `T`-periodic planar orbit. -/
theorem unfoldingPos_mu3_sqrt_axis {μ₁ ρ δ ε lamU lamS : ℝ}
    (hμ₁ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hε : 0 < ε) (hρ : ρ < 0)
    (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|)
    (hcond : 2 * Real.sqrt μ₁ ≤ -ρ) :
    t41 (-1) (Real.sqrt μ₁) 0 = Real.sqrt μ₁ ∧ (∀ μ₂ > 0, 0 < t23 (-1) μ₂ 0) ∧
    (∃ η₁ ∈ Ioo 0 (δ - Real.sqrt μ₁), ∃ η₃ ∈ Ioo 0 ε,
      ∀ μ₂ ∈ Ioo (-η₃) 0,
        let I₁ := Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁)
        let R₁ := returnMap1 μ₁ μ₂ (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1)
        MapsTo R₁ I₁ I₁ ∧ LipschitzOnWith (1 / 2) R₁ I₁ ∧
        ∃ x₁Star ∈ Ioc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁),
          x₁Star ∈ Ioc (Real.sqrt μ₁) δ ∧ R₁ x₁Star = x₁Star ∧
          (∀ y ∈ I₁, R₁ y = y → y = x₁Star) ∧
          (∀ x ∈ I₁, Tendsto (fun n ↦ R₁^[n] x) atTop (𝓝 x₁Star)) ∧
          ∀ D : ℝ, (let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₁Star
            let γ := planarLoopOrbit μ₁ μ₂ (Real.sqrt μ₁) ρ δ ε lamU lamS D x₁Star
            let t₁ := tau12 μ₁ δ x₁Star; let x₃ := t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star)
            0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
            γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
            γ (t₁ + 1) = toAmbientU2 D (vec2 x₃ (-ε)) ∧ γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
            γ (t₁ + 1 + tau34 ε lamU x₃) = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃)) ∧
            γ (t₁ + 1 + tau34 ε lamU x₃) ∈ toAmbientU2 D '' sigma4 ε)) := by
  refine ⟨t41_zero _ _, fun μ₂ hμ₂ ↦ by simpa only [t23_zero] using hμ₂, ?_⟩
  obtain ⟨L₁₂, M₃₄, hlip12, _, hprod, η₃_raw, hη₃_raw, _, hlip34, hη₁_mem, hLη, hMη⟩ :=
    choose_eta_pos_pair hμ₁ hδ hε hρ hU hS hdom hcond
  set η₁ := η₃_raw / (2 * ((L₁₂ : ℝ) + 1)); let η₃ : ℝ := η₃_raw / 2
  refine ⟨η₁, hη₁_mem, η₃, ⟨half_pos hη₃_raw.1, (half_lt_self hη₃_raw.1).trans hη₃_raw.2⟩,
    fun μ₂ hμ₂ ↦ ?_⟩
  dsimp only [η₃] at hμ₂
  have hmaps13_lip := returnMap1_mapsTo_t23_t12 hμ₁ hδ hη₁_mem.2 hlip12 hLη
    hlip34 (hprod.trans (by rw [← NNReal.coe_le_coe]; norm_num))
    (by linarith [hμ₂.1]) hμ₂.2 (Real.sqrt μ₁)
  have hR₁_val : returnMap1 μ₁ μ₂ (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) =
      Real.sqrt μ₁ - t34 ε lamU lamS μ₂ := by rw [returnMap1_sqrt_at_pos hμ₁.le, t41_canon]
  have ht34_neg := t34_neg_of_neg hε hU hS hμ₂.2
  have hneg_t34_le : -t34 ε lamU lamS μ₂ ≤ η₁ / 2 := by
    have hle := neg_t34_le_of_lipschitz hU hS hη₃_raw.1.le hlip34
      ⟨by linarith [hμ₂.1, hη₃_raw.1], hμ₂.2.le⟩
    have hmul := mul_le_mul_of_nonneg_left (by linarith [hμ₂.1, hη₃_raw.1] : -μ₂ ≤ η₃_raw)
      M₃₄.coe_nonneg
    linarith [hle, hmul, hMη]
  obtain ⟨hmaps, x₁Star, hx₁_Ioc, hx₁_Ioc_δ, hx₁_fix, hx₁_uniq, hx₁_tend, _, horb⟩ :=
    returnMap1_orbit_of_fixedPt hμ₁ hδ hε hρ hU hS hη₁_mem.1 hη₁_mem.2 hη₃_raw.2
      hmaps13_lip.1 hmaps13_lip.2 (by rw [hR₁_val]; linarith) (by rw [hR₁_val]; linarith)
  exact ⟨hmaps, hmaps13_lip.2, x₁Star, hx₁_Ioc, hx₁_Ioc_δ, hx₁_fix, hx₁_uniq, hx₁_tend, horb⟩

/-- Dynamics along the axis `μ₂ = 0` for `0 < μ₁`: `Γ₁` lands at `0 ∈ W^s(p₂)`; for `μ₃ < √μ₁`,
`Γ₂` exits left toward `(-√μ₁, 0)`; for fixed `μ₃ ∈ (√μ₁, δ)` with `t12 μ₁ ρ δ μ₃ ≤ η / 2`,
`R₃` has a unique attracting fixed point `x₃* ∈ [-η, 0)` generating a continuous `T`-periodic
planar orbit. -/
theorem unfoldingPos_mu2_zero_axis {μ₁ ρ δ ε lamU lamS : ℝ}
    (hμ₁ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hε : 0 < ε) (hρ : ρ < 0)
    (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|) :
    t23 (-1) 0 0 = 0 ∧ (∀ μ₃ < Real.sqrt μ₁, t41 (-1) μ₃ 0 < Real.sqrt μ₁) ∧ (0 < δ) ∧
    (∀ μ₃ ∈ Ioo (Real.sqrt μ₁) δ, ∃ η ∈ Ioo 0 ε,
      let R₃ := returnMap3 μ₁ 0 μ₃ ρ δ ε lamU lamS (-1) (-1)
      let R₁ := returnMap1 μ₁ 0 μ₃ ρ δ ε lamU lamS (-1) (-1)
      R₃ 0 = -t12 μ₁ ρ δ μ₃ ∧ R₃ 0 < 0 ∧ LipschitzOnWith (1 / 2) R₃ (Icc (-η) 0) ∧
      (t12 μ₁ ρ δ μ₃ ≤ η / 2 →
        ∃ x₃Star ∈ Ico (-η) 0, R₃ x₃Star = x₃Star ∧
          (∀ y ∈ Icc (-η) 0, R₃ y = y → y = x₃Star) ∧
          (∀ x ∈ Icc (-η) 0, Tendsto (fun n ↦ R₃^[n] x) atTop (𝓝 x₃Star)) ∧
          let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
          x₁Star ∈ Ioo (Real.sqrt μ₁) δ ∧ IsFixedPt R₁ x₁Star ∧
          ∀ D : ℝ, (let T := planarLoopPeriod μ₁ 0 ρ δ ε lamU x₁Star
            let γ := planarLoopOrbit μ₁ 0 μ₃ ρ δ ε lamU lamS D x₁Star
            let t₁ := tau12 μ₁ δ x₁Star
            0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
            γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
            γ (t₁ + 1) = toAmbientU2 D (vec2 x₃Star (-ε)) ∧
            γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
            γ (t₁ + 1 + tau34 ε lamU x₃Star) =
              toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃Star)) ∧
            γ (t₁ + 1 + tau34 ε lamU x₃Star) ∈ toAmbientU2 D '' sigma4 ε))) := by
  have hδ_pos : 0 < δ := (Real.sqrt_pos.mpr hμ₁).trans hδ
  refine ⟨t23_zero _ _, fun μ₃ hμ₃ ↦ by simpa only [t41_zero] using hμ₃, hδ_pos, fun μ₃ hμ₃ ↦ ?_⟩
  obtain ⟨η, hη, hdom, hIoo, hlip⟩ := returnMap3_pos_lip_setup hμ₁ hμ₃ hε hρ hU hS hdom
  have htri := returnMap3_trichotomy_of_lip (μ₂ := 0) hρ hδ_pos hε hU hS hη.1 hη.2
    (fun x hx ↦ by simp only [not_lt_of_gt hμ₁, ↓reduceIte, mem_Ici]; exact hdom x hx)
    (fun x hx ↦ by simp only [not_lt_of_gt hμ₁, ↓reduceIte]; exact hIoo x hx)
    (by simp only [not_lt_of_gt hμ₁, ↓reduceIte]; exact hμ₃) (hlip 0)
  have ht12_pos : 0 < t12 μ₁ ρ δ μ₃ := t12_pos_of_pos hμ₁ hδ_pos hμ₃.1
  have hR₃0 : returnMap3 μ₁ 0 μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = -t12 μ₁ ρ δ μ₃ := by
    rw [returnMap3_zero hU hS, t23_canon, zero_sub]
  refine ⟨η, hη, hR₃0, by rw [hR₃0]; exact neg_lt_zero.mpr ht12_pos, hlip 0, fun hle ↦ ?_⟩
  simpa only [not_lt_of_gt hμ₁, ↓reduceIte] using
    htri.1 ht12_pos (by rw [zero_sub, abs_neg, abs_of_pos ht12_pos]; exact hle)

/-- Under `2 * √μ₁ ≤ -ρ`, there exist uniform `η ∈ (0, ε)` and `θ ∈ (0, δ - √μ₁)` such that for
every `μ₃ ∈ (√μ₁, √μ₁ + θ)`, `t12 μ₁ ρ δ μ₃ ≤ η / 2` and `R₃` (at `μ₂ = 0`) has a unique
attracting fixed point `x₃* ∈ [-η, 0)` generating a continuous `T`-periodic planar orbit. -/
theorem unfoldingPos_mu2_zero_axis_of_le {μ₁ ρ δ ε lamU lamS : ℝ}
    (hμ₁ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hε : 0 < ε) (hρ : ρ < 0)
    (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|)
    (hcond : 2 * Real.sqrt μ₁ ≤ -ρ) :
    ∃ η ∈ Ioo 0 ε, ∃ θ ∈ Ioo 0 (δ - Real.sqrt μ₁),
      ∀ μ₃ ∈ Ioo (Real.sqrt μ₁) (Real.sqrt μ₁ + θ),
        let R₃ := returnMap3 μ₁ 0 μ₃ ρ δ ε lamU lamS (-1) (-1)
        let R₁ := returnMap1 μ₁ 0 μ₃ ρ δ ε lamU lamS (-1) (-1)
        t12 μ₁ ρ δ μ₃ ≤ η / 2 ∧ LipschitzOnWith (1 / 2) R₃ (Icc (-η) 0) ∧
        ∃ x₃Star ∈ Ico (-η) 0, R₃ x₃Star = x₃Star ∧
          (∀ y ∈ Icc (-η) 0, R₃ y = y → y = x₃Star) ∧
          (∀ x ∈ Icc (-η) 0, Tendsto (fun n ↦ R₃^[n] x) atTop (𝓝 x₃Star)) ∧
          let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
          x₁Star ∈ Ioo (Real.sqrt μ₁) δ ∧ IsFixedPt R₁ x₁Star ∧
          ∀ D : ℝ, (let T := planarLoopPeriod μ₁ 0 ρ δ ε lamU x₁Star
            let γ := planarLoopOrbit μ₁ 0 μ₃ ρ δ ε lamU lamS D x₁Star
            let t₁ := tau12 μ₁ δ x₁Star
            0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
            γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
            γ (t₁ + 1) = toAmbientU2 D (vec2 x₃Star (-ε)) ∧
            γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
            γ (t₁ + 1 + tau34 ε lamU x₃Star) =
              toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃Star)) ∧
            γ (t₁ + 1 + tau34 ε lamU x₃Star) ∈ toAmbientU2 D '' sigma4 ε) := by
  have hδ_pos : 0 < δ := (Real.sqrt_pos.mpr hμ₁).trans hδ
  obtain ⟨L₁₂, M₃₄, hlip12, _, hprod, η, hη_mem, _, hlip34_raw, hη₁_mem, hLη, hMη⟩ :=
    choose_eta_pos_pair hμ₁ hδ hε hρ hU hS hdom hcond
  set η₁ := η / (2 * ((L₁₂ : ℝ) + 1))
  let θ : ℝ := min ((δ - Real.sqrt μ₁) / 2) η₁
  have hθ_lt : θ < δ - Real.sqrt μ₁ := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hδ))
  refine ⟨η, hη_mem, θ, ⟨lt_min (half_pos (sub_pos.mpr hδ)) hη₁_mem.1, hθ_lt⟩, fun μ₃ hμ₃ ↦ ?_⟩
  have hμ₃_Ioo : μ₃ ∈ Ioo (Real.sqrt μ₁) δ := ⟨hμ₃.1, by linarith [hμ₃.2, hθ_lt]⟩
  have ht12_pos : 0 < t12 μ₁ ρ δ μ₃ := t12_pos_of_pos hμ₁ hδ_pos hμ₃.1
  have ht12_le : t12 μ₁ ρ δ μ₃ ≤ η / 2 := by
    have hdist := hlip12.dist_le_mul μ₃ (Ioo_subset_Icc_self hμ₃_Ioo) (Real.sqrt μ₁)
      (left_mem_Icc.mpr hδ.le)
    rw [t12_pos_at_sqrt hμ₁.le, Real.dist_eq, sub_zero, abs_of_pos ht12_pos,
      Real.dist_eq, abs_of_pos (sub_pos.mpr hμ₃.1)] at hdist
    exact hdist.trans ((mul_le_mul_of_nonneg_left
      (by linarith [hμ₃.2, min_le_right ((δ - Real.sqrt μ₁) / 2) η₁]) L₁₂.coe_nonneg).trans hLη)
  have hmaps_Ioo : ∀ x ∈ Icc (-η) 0, t41 (-1) μ₃ (t34 ε lamU lamS x) ∈ Ioo (Real.sqrt μ₁) δ :=
    fun x hx ↦ by
      have hneg_le := neg_t34_le_of_lipschitz hU hS hη_mem.1.le hlip34_raw hx
      have hmul := mul_le_mul_of_nonneg_left (by linarith [hx.1] : -x ≤ η) M₃₄.coe_nonneg
      rw [t41_canon]; exact ⟨by linarith [hμ₃.1, t34_nonpos hε hU hS hx.2],
        by linarith [hμ₃.2, min_le_left ((δ - Real.sqrt μ₁) / 2) η₁, hη₁_mem.2, hneg_le, hmul, hMη]⟩
  have hlipR₃ : LipschitzOnWith (1 / 2)
      (returnMap3 μ₁ 0 μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η) 0) := by
    have h1 := lipschitzOnWith_returnMap3_of_t12_lipschitz (μ₂ := 0) (a₁ := -1)
      hlip34_raw hlip12 (fun x hx ↦ Ioo_subset_Icc_self (hmaps_Ioo x hx))
    simp only [nnNorm_neg, nnNorm_one, one_mul, mul_one] at h1
    have hle_half : M₃₄ * L₁₂ ≤ 1 / 2 := hprod.trans (by rw [← NNReal.coe_le_coe]; norm_num)
    exact h1.weaken (by simpa only [mul_comm] using hle_half)
  have htri := returnMap3_trichotomy_of_lip (μ₂ := 0) hρ hδ_pos hε hU hS hη_mem.1 hη_mem.2
    (fun x hx ↦ by simp only [not_lt_of_gt hμ₁, ↓reduceIte, mem_Ici]; exact (hmaps_Ioo x hx).1.le)
    (fun x hx ↦ by
      simp only [not_lt_of_gt hμ₁, ↓reduceIte]; exact hmaps_Ioo x (Ico_subset_Icc_self hx))
    (by simp only [not_lt_of_gt hμ₁, ↓reduceIte]; exact hμ₃_Ioo) hlipR₃
  exact ⟨ht12_le, hlipR₃, by
    simpa only [not_lt_of_gt hμ₁, ↓reduceIte] using
      htri.1 ht12_pos (by rw [zero_sub, abs_neg, abs_of_pos ht12_pos]; exact ht12_le)⟩

/-! #### Section 4.3.2: Homoclinic loop `p₁ → p₁` (`0 < μ₁`) -/

/-- Homoclinic loop bifurcation condition at `p₁` for `0 ≤ μ₁` and `μ₂ ∈ Ioo (-ε) 0`:
`t34 ε lamU lamS μ₂ ∈ Ioo (-ε) 0` and `R₁(√μ₁) = √μ₁` holds if and only if
`μ₃ = -a₂ * t34 ε lamU lamS μ₂ + √μ₁`. -/
theorem unfoldingPos_homoclinicP1_iff {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hU : 0 < lamU) (hS : lamS < 0) (hμ₂ : μ₂ ∈ Ioo (-ε) 0) :
    t34 ε lamU lamS μ₂ ∈ Ioo (-ε) 0 ∧
      (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ (Real.sqrt μ₁) = Real.sqrt μ₁ ↔
        μ₃ = -a₂ * t34 ε lamU lamS μ₂ + Real.sqrt μ₁) := by
  have hε : 0 < ε := by linarith [hμ₂.1, hμ₂.2]
  refine ⟨t34_mem_Ioo hε hU hS hμ₂, ?_⟩
  rw [returnMap1_sqrt_at_pos hμ₁, t41_apply]; constructor <;> intro h <;> linarith

/-- Complete Type I trichotomy along the `p₁ → p₁` homoclinic curve for `0 < μ₁`, `√μ₁ < δ`,
and `2 * √μ₁ ≤ -ρ`: there exist `η₁ ∈ (0, δ - √μ₁)` and `η₃ ∈ (0, ε)` such that for all
`μ₂ ∈ [-η₃, 0)` (`μ₂ < 0`) and `μ₃ : ℝ`:
1. `μ₃ = t34 ε lamU lamS μ₂ + √μ₁` gives `R₁(√μ₁) = √μ₁`, `¬ (0 < t23 (-1) μ₂ 0)`, and
   `t41 (-1) μ₃ 0 = μ₃ < √μ₁`;
2. `μ₃ > t34 ε lamU lamS μ₂ + √μ₁` (`μ₃ - (t34 ... + √μ₁) ≤ η₁ / 2`) yields a unique attracting
   fixed point `x₁* ∈ (√μ₁, √μ₁ + η₁]`, `R₁^[n] x → x₁*`, and a continuous `T`-periodic orbit;
3. `μ₃ < t34 ε lamU lamS μ₂ + √μ₁` yields no fixed point in `[√μ₁, √μ₁ + η₁]` and left escape. -/
theorem unfoldingPos_homoclinicP1_trichotomy {μ₁ ρ δ ε lamU lamS : ℝ}
    (hμ₁ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hε : 0 < ε) (hρ : ρ < 0)
    (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|)
    (hcond : 2 * Real.sqrt μ₁ ≤ -ρ) :
    ∃ η₁ ∈ Ioo 0 (δ - Real.sqrt μ₁), ∃ η₃ ∈ Ioo 0 ε,
      ∀ μ₂ ∈ Ico (-η₃) 0, μ₂ < 0 → ∀ μ₃ : ℝ,
        (let I₁ := Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁)
         let R₁ := returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
         LipschitzOnWith (1 / 2) R₁ I₁ ∧
         (μ₃ = t34 ε lamU lamS μ₂ + Real.sqrt μ₁ →
           R₁ (Real.sqrt μ₁) = Real.sqrt μ₁ ∧
           t23 (-1) μ₂ (t12 μ₁ ρ δ (Real.sqrt μ₁)) = μ₂ ∧ μ₂ ∈ Ioo (-ε) 0 ∧
           ¬ (0 < t23 (-1) μ₂ 0) ∧ t41 (-1) μ₃ 0 = μ₃ ∧ μ₃ < Real.sqrt μ₁) ∧
         (t34 ε lamU lamS μ₂ + Real.sqrt μ₁ < μ₃ →
           μ₃ - (t34 ε lamU lamS μ₂ + Real.sqrt μ₁) ≤ η₁ / 2 →
           MapsTo R₁ I₁ I₁ ∧
           ∃ x₁Star ∈ Ioc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁),
             R₁ x₁Star = x₁Star ∧ (∀ y ∈ I₁, R₁ y = y → y = x₁Star) ∧
             (∀ x ∈ I₁, Tendsto (fun n ↦ R₁^[n] x) atTop (𝓝 x₁Star)) ∧
             t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) ∈ Ioo (-ε) 0 ∧
             ∀ D : ℝ, (let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₁Star
               let γ := planarLoopOrbit μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
               let t₁ := tau12 μ₁ δ x₁Star; let x₃ := t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star)
               0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
               γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
               γ (t₁ + 1) = toAmbientU2 D (vec2 x₃ (-ε)) ∧
               γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
               γ (t₁ + 1 + tau34 ε lamU x₃) = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃)) ∧
               γ (t₁ + 1 + tau34 ε lamU x₃) ∈ toAmbientU2 D '' sigma4 ε)) ∧
         (μ₃ < t34 ε lamU lamS μ₂ + Real.sqrt μ₁ →
           (∀ x ∈ I₁, R₁ x ≠ x) ∧ ∀ x ∈ I₁, ∃ n : ℕ, R₁^[n] x < Real.sqrt μ₁)) := by
  obtain ⟨L₁₂, M₃₄, hlip12, _, hprod, η₃_raw, hη₃_raw, _, hlip34, hη₁_mem, hLη, _⟩ :=
    choose_eta_pos_pair hμ₁ hδ hε hρ hU hS hdom hcond
  set η₁ := η₃_raw / (2 * ((L₁₂ : ℝ) + 1)); let η₃ : ℝ := η₃_raw / 2
  have hη₃_mem : η₃ ∈ Ioo 0 ε := ⟨half_pos hη₃_raw.1, (half_lt_self hη₃_raw.1).trans hη₃_raw.2⟩
  refine ⟨η₁, hη₁_mem, η₃, hη₃_mem, fun μ₂ hμ₂_mem hμ₂_neg μ₃ ↦ ?_⟩
  have hmaps13_lip := returnMap1_mapsTo_t23_t12 hμ₁ hδ hη₁_mem.2 hlip12 hLη
    hlip34 (hprod.trans (by rw [← NNReal.coe_le_coe]; norm_num)) hμ₂_mem.1 hμ₂_neg μ₃
  have hR₁_sqrt : returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) =
      μ₃ - t34 ε lamU lamS μ₂ := by rw [returnMap1_sqrt_at_pos hμ₁.le, t41_canon]
  refine ⟨hmaps13_lip.2, fun heq ↦ ?_, fun hgt hclose ↦ ?_, fun hlt ↦ ?_⟩
  · refine ⟨by rw [hR₁_sqrt, heq]; ring, by rw [t12_pos_at_sqrt hμ₁.le, t23_zero],
      ⟨by linarith [hμ₂_mem.1, hη₃_mem.2], hμ₂_neg⟩, by rw [t23_zero]; linarith, t41_zero _ _,
      by rw [heq]; linarith [t34_neg_of_neg hε hU hS hμ₂_neg]⟩
  · obtain ⟨hmaps, x₁Star, hx₁_Ioc, _, hx₁_fix, hx₁_uniq, hx₁_tend, hx₃_Ioo, horb⟩ :=
      returnMap1_orbit_of_fixedPt hμ₁ hδ hε hρ hU hS hη₁_mem.1 hη₁_mem.2 hη₃_raw.2
        hmaps13_lip.1 hmaps13_lip.2 (by rw [hR₁_sqrt]; linarith) (by rw [hR₁_sqrt]; linarith)
    exact ⟨hmaps, x₁Star, hx₁_Ioc, hx₁_fix, hx₁_uniq, hx₁_tend, hx₃_Ioo, horb⟩
  · exact no_fixedPt_and_escape_left_of_lt_left (by linarith [hη₁_mem.1]) hmaps13_lip.2
      (by norm_num : (1 / 2 : ℝ≥0) < 1) (by rw [hR₁_sqrt]; linarith)

/-! #### Section 4.3.3: Homoclinic loop `p₂ → p₂` (`0 < μ₁`) -/

/-- Homoclinic loop bifurcation condition at `p₂` for `0 < μ₁` and `μ₃ ∈ Ioo (√μ₁) δ`:
`t12 μ₁ ρ δ μ₃ ∈ Ioo 0 δ` and `R₃(0) = 0` holds if and only if `μ₂ = -a₁ * t12 μ₁ ρ δ μ₃`. -/
theorem unfoldingPos_homoclinicP2_iff {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hμ₃ : μ₃ ∈ Ioo (Real.sqrt μ₁) δ) :
    t12 μ₁ ρ δ μ₃ ∈ Ioo 0 δ ∧
      (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₁ a₂ 0 = 0 ↔ μ₂ = -a₁ * t12 μ₁ ρ δ μ₃) := by
  have hδ : 0 < δ := (Real.sqrt_pos.mpr hμ₁).trans (hμ₃.1.trans hμ₃.2)
  refine ⟨⟨t12_pos_of_pos hμ₁ hδ hμ₃.1, t12_lt_delta hρ hδ hμ₃.2⟩, ?_⟩
  rw [returnMap3_zero hU hS, t23_apply]; constructor <;> intro h <;> linarith

/-- Canonical orientation (`a₁ = -1`) homoclinic condition at `p₂` for `0 < μ₁` and
`μ₃ ∈ Ioo (√μ₁) δ`: `t12 μ₁ ρ δ μ₃ ∈ Ioo 0 δ` and `R₃(0) = 0 ↔ μ₂ = t12 μ₁ ρ δ μ₃`. -/
theorem unfoldingPos_homoclinicP2_canon {μ₁ μ₂ μ₃ ρ δ ε lamU lamS a₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hμ₃ : μ₃ ∈ Ioo (Real.sqrt μ₁) δ) :
    t12 μ₁ ρ δ μ₃ ∈ Ioo 0 δ ∧
      (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) a₂ 0 = 0 ↔ μ₂ = t12 μ₁ ρ δ μ₃) := by
  simpa using unfoldingPos_homoclinicP2_iff (a₁ := -1) (a₂ := a₂) hμ₁ hρ hU hS hμ₃

/-- Complete Type I trichotomy along the `p₂ → p₂` homoclinic curve for `0 < μ₁` (via
`lipschitzOnWith_t12_pos_Icc_of_gt`, WITHOUT requiring `2 * √μ₁ ≤ -ρ`): for any fixed
`μ₃ ∈ (√μ₁, δ)`, there exists `η ∈ (0, ε)` on which `R₃` is a `1/2`-contraction on `[-η, 0]`:
1. `μ₂ < t12 μ₁ ρ δ μ₃` (`|μ₂ - t12 μ₁ ρ δ μ₃| ≤ η / 2`) yields a unique attracting fixed point
   `x₃* ∈ [-η, 0)` of `R₃`, `R₃^[n] x → x₃*`, and a `T`-periodic planar orbit from `x₁*`;
2. `μ₂ = t12 μ₁ ρ δ μ₃` yields `R₃(0) = 0` and a homoclinic loop `p₂ → p₂`;
3. `t12 μ₁ ρ δ μ₃ < μ₂` yields no fixed point in `[-η, 0]` and finite-step right escape. -/
theorem unfoldingPos_homoclinicP2_trichotomy {μ₁ μ₃ ρ δ ε lamU lamS : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₃ : μ₃ ∈ Ioo (Real.sqrt μ₁) δ) (hε : 0 < ε) (hρ : ρ < 0)
    (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|) :
    ∃ η ∈ Ioo 0 ε,
      ∀ μ₂ : ℝ,
        (let R₃ := returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
         let R₁ := returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
         LipschitzOnWith (1 / 2) R₃ (Icc (-η) 0) ∧
         (μ₂ < t12 μ₁ ρ δ μ₃ → |μ₂ - t12 μ₁ ρ δ μ₃| ≤ η / 2 →
           ∃ x₃Star ∈ Ico (-η) 0, R₃ x₃Star = x₃Star ∧
             (∀ y ∈ Icc (-η) 0, R₃ y = y → y = x₃Star) ∧
             (∀ x ∈ Icc (-η) 0, Tendsto (fun n ↦ R₃^[n] x) atTop (𝓝 x₃Star)) ∧
             let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
             x₁Star ∈ Ioo (Real.sqrt μ₁) δ ∧ IsFixedPt R₁ x₁Star ∧
             ∀ D : ℝ, (let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₁Star
               let γ := planarLoopOrbit μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
               let t₁ := tau12 μ₁ δ x₁Star
               0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
               γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
               γ (t₁ + 1) = toAmbientU2 D (vec2 x₃Star (-ε)) ∧
               γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
               γ (t₁ + 1 + tau34 ε lamU x₃Star) =
                 toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃Star)) ∧
               γ (t₁ + 1 + tau34 ε lamU x₃Star) ∈ toAmbientU2 D '' sigma4 ε)) ∧
         (μ₂ = t12 μ₁ ρ δ μ₃ → R₃ 0 = 0 ∧
           ∀ D : ℝ, ∃ γ : ℝ → E₂, Continuous γ ∧ Tendsto γ atBot (𝓝 (toAmbientU2 D 0)) ∧
             Tendsto γ atTop (𝓝 (toAmbientU2 D 0)) ∧
             (fun t : ℝ ↦ ‖γ t - toAmbientU2 D 0‖ * Real.exp (-lamU * t)) =O[atBot] (1 : ℝ → ℝ) ∧
             (fun t : ℝ ↦ ‖γ t - toAmbientU2 D 0‖ * Real.exp (-lamS * t)) =O[atTop] (1 : ℝ → ℝ) ∧
             γ 0 = toAmbientU2 D (vec2 (-ε) 0) ∧ γ 0 ∈ toAmbientU2 D '' sigma4 ε ∧
             γ Real.pi = vec2 μ₃ δ ∧ γ Real.pi ∈ sigma1 δ ∧
             (let tπ := Real.pi + tau12 μ₁ δ μ₃
              γ tπ = vec2 δ (t12 μ₁ ρ δ μ₃) ∧ γ tπ ∈ sigma2 δ ∧
              γ (tπ + 1) = toAmbientU2 D (vec2 0 (-ε)) ∧
              γ (tπ + 1) ∈ toAmbientU2 D '' sigma3 ε)) ∧
         (t12 μ₁ ρ δ μ₃ < μ₂ →
           (∀ x ∈ Icc (-η) 0, R₃ x ≠ x) ∧ ∀ x ∈ Icc (-η) 0, ∃ n : ℕ, 0 < R₃^[n] x)) := by
  have hδ_pos : 0 < δ := (Real.sqrt_pos.mpr hμ₁).trans (hμ₃.1.trans hμ₃.2)
  obtain ⟨η, hη, hdom, hIoo, hlip⟩ := returnMap3_pos_lip_setup hμ₁ hμ₃ hε hρ hU hS hdom
  refine ⟨η, hη, fun μ₂ ↦ ?_⟩
  have htri := returnMap3_trichotomy_of_lip (μ₂ := μ₂) hρ hδ_pos hε hU hS hη.1 hη.2
    (fun x hx ↦ by simp only [not_lt_of_gt hμ₁, ↓reduceIte, mem_Ici]; exact hdom x hx)
    (fun x hx ↦ by simp only [not_lt_of_gt hμ₁, ↓reduceIte]; exact hIoo x hx)
    (by simp only [not_lt_of_gt hμ₁, ↓reduceIte]; exact hμ₃) (hlip μ₂)
  refine ⟨hlip μ₂, fun hlt hclose ↦ ?_, htri.2.1, htri.2.2⟩
  simpa only [not_lt_of_gt hμ₁, ↓reduceIte] using htri.1 hlt hclose

/-! #### Section 4.3.4: Joint periodic orbit and joint escape (`0 < μ₁`) -/

/-- Joint periodic convergence (`μ₂ < 0, μ₃ > √μ₁`) and joint escape (`μ₂ > 0, μ₃ < √μ₁`) for
`0 < μ₁`, `√μ₁ < δ`, and `2 * √μ₁ ≤ -ρ`: in the contraction neighborhood, `R₁^[n] (√μ₁) → x₁*`
and `R₃^[n] 0 → x₃*` converge to the same continuous `T`-periodic planar orbit; whereas for
`0 < μ₂` and `μ₃ < √μ₁`, both `Γ₁` (`0 < t23 (-1) μ₂ 0`) and `Γ₂` (`t41 (-1) μ₃ 0 < √μ₁`) exit
immediately. -/
theorem unfoldingPos_joint_periodic_and_escape {μ₁ ρ δ ε lamU lamS : ℝ}
    (hμ₁ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hε : 0 < ε) (hρ : ρ < 0)
    (hU : 0 < lamU) (hS : lamS < 0) (hdom : |lamU| < |lamS|)
    (hcond : 2 * Real.sqrt μ₁ ≤ -ρ) :
    (∃ η₁ ∈ Ioo 0 (δ - Real.sqrt μ₁), ∃ η₃ ∈ Ioo 0 ε,
      ∀ μ₂ ∈ Ioo (-η₃ / 2) 0, ∀ μ₃ ∈ Ioo (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁ / 2),
        let R₁ := returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
        let R₃ := returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
        let I₁ := Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁); let I₃ := Icc (-η₃) 0
        MapsTo R₁ I₁ I₁ ∧ MapsTo R₃ I₃ I₃ ∧
        LipschitzOnWith (1 / 2) R₁ I₁ ∧ LipschitzOnWith (1 / 2) R₃ I₃ ∧
        ∃ x₁Star ∈ Ioc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁),
        ∃ x₃Star ∈ Ico (-η₃) 0,
          R₁ x₁Star = x₁Star ∧ R₃ x₃Star = x₃Star ∧
          x₁Star = t41 (-1) μ₃ (t34 ε lamU lamS x₃Star) ∧
          x₃Star = t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) ∧
          (∀ y ∈ I₁, R₁ y = y → y = x₁Star) ∧ (∀ y ∈ I₃, R₃ y = y → y = x₃Star) ∧
          (∀ x ∈ I₁, Tendsto (fun n ↦ R₁^[n] x) atTop (𝓝 x₁Star)) ∧
          (∀ x ∈ I₃, Tendsto (fun n ↦ R₃^[n] x) atTop (𝓝 x₃Star)) ∧
          Tendsto (fun n ↦ R₁^[n] (Real.sqrt μ₁)) atTop (𝓝 x₁Star) ∧
          Tendsto (fun n ↦ R₃^[n] 0) atTop (𝓝 x₃Star) ∧
          ∀ D : ℝ, (let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₁Star
            let γ := planarLoopOrbit μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
            let t₁ := tau12 μ₁ δ x₁Star; let t₃ := t₁ + 1 + tau34 ε lamU x₃Star
            0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
            γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
            γ (t₁ + 1) = toAmbientU2 D (vec2 x₃Star (-ε)) ∧
            γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
            γ t₃ = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃Star)) ∧
            γ t₃ ∈ toAmbientU2 D '' sigma4 ε)) ∧
    (∀ μ₂ μ₃ : ℝ, 0 < μ₂ → μ₃ < Real.sqrt μ₁ →
      0 < t23 (-1) μ₂ 0 ∧ t41 (-1) μ₃ 0 < Real.sqrt μ₁ ∧
      (μ₂ < ε → ∃ γ₁ : ℝ → E₂,
        (∀ t : ℝ, HasDerivAt γ₁ (saddleNormalFormField lamU lamS (γ₁ t)) t) ∧
        γ₁ 0 = vec2 (t23 (-1) μ₂ 0) (-ε) ∧ γ₁ 0 ∈ sigma3 ε ∧
        ∀ t : ℝ, 0 < γ₁ t 0 ∧ γ₁ t ∉ sigma4 ε)) := by
  constructor
  · have hδ_pos : 0 < δ := (Real.sqrt_pos.mpr hμ₁).trans hδ
    obtain ⟨L₁₂, M₃₄, hlip12, _, hprod, η₃, hη₃_mem, _, hlip34, hη₁_mem, hLη, hMη⟩ :=
      choose_eta_pos_pair hμ₁ hδ hε hρ hU hS hdom hcond
    set η₁ := η₃ / (2 * ((L₁₂ : ℝ) + 1))
    refine ⟨η₁, hη₁_mem, η₃, hη₃_mem, fun μ₂ hμ₂ μ₃ hμ₃ ↦ ?_⟩
    let I₁ := Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁); let I₃ := Icc (-η₃) 0
    let R₁ := returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
    let R₃ := returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
    have hle_half : (1 / 4 : ℝ≥0) ≤ 1 / 2 := by rw [← NNReal.coe_le_coe]; norm_num
    have hmaps13_lip := returnMap1_mapsTo_t23_t12 hμ₁ hδ hη₁_mem.2 hlip12 hLη
      hlip34 (hprod.trans hle_half) (by linarith [hμ₂.1]) hμ₂.2 μ₃
    have hmaps31 : MapsTo (t41 (-1) μ₃ ∘ t34 ε lamU lamS) I₃ I₁ := fun y hy ↦ by
      have hneg := neg_t34_le_of_lipschitz hU hS hη₃_mem.1.le hlip34 hy
      have hmul := mul_le_mul_of_nonneg_left (by linarith [hy.1] : -y ≤ η₃) M₃₄.coe_nonneg
      rw [Function.comp_apply, t41_canon]
      exact ⟨by linarith [hμ₃.1, t34_nonpos hε hU hS hy.2], by linarith [hμ₃.2, hneg, hmul, hMη]⟩
    have hmapsR₁ : MapsTo R₁ I₁ I₁ := fun x hx ↦ hmaps31 (Ico_subset_Icc_self (hmaps13_lip.1 hx))
    have hmapsR₃ : MapsTo R₃ I₃ I₃ := fun y hy ↦ Ico_subset_Icc_self (hmaps13_lip.1 (hmaps31 hy))
    have hlipR₃ : LipschitzOnWith (1 / 2) R₃ I₃ := by
      have h1 := lipschitzOnWith_returnMap3_of_t12_lipschitz (μ₂ := μ₂) (a₁ := -1)
        hlip34 (hlip12.mono (Icc_subset_Icc_right (by linarith [hη₁_mem.2]))) hmaps31
      simp only [nnNorm_neg, nnNorm_one, one_mul, mul_one] at h1
      exact h1.weaken (by simpa only [mul_comm] using hprod.trans hle_half)
    obtain ⟨x₁Star, hx₁_Icc, hx₁_fix, hx₁_uniq, hx₁_tend, hx₁_Ioc, _⟩ :=
      existsUnique_fixedPt_of_mapsTo_lipschitzOnWith_Icc (by linarith [hη₁_mem.1])
        hmapsR₁ hmaps13_lip.2 (by norm_num : (1 / 2 : ℝ≥0) < 1)
    have hR₁_sqrt : Real.sqrt μ₁ < R₁ (Real.sqrt μ₁) := by
      have hval : R₁ (Real.sqrt μ₁) = μ₃ - t34 ε lamU lamS μ₂ := by
        dsimp only [R₁]; rw [returnMap1_sqrt_at_pos hμ₁.le, t41_canon]
      linarith [hμ₃.1, t34_nonpos hε hU hS hμ₂.2.le]
    obtain ⟨x₃Star, hx₃_Icc, hx₃_fix, hx₃_uniq, hx₃_tend, _, hx₃_Ico⟩ :=
      existsUnique_fixedPt_of_mapsTo_lipschitzOnWith_Icc (neg_lt_zero.mpr hη₃_mem.1)
        hmapsR₃ hlipR₃ (by norm_num : (1 / 2 : ℝ≥0) < 1)
    have hR₃_zero : R₃ 0 < 0 := by
      rw [show R₃ 0 = μ₂ - t12 μ₁ ρ δ μ₃ by dsimp only [R₃]; rw [returnMap3_zero hU hS, t23_canon]]
      linarith [hμ₂.2, (t12_nonneg hδ_pos.le : 0 ≤ t12 μ₁ ρ δ μ₃)]
    have hx₃_eq : x₃Star = t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) := (hx₃_uniq _
      (Ico_subset_Icc_self (hmaps13_lip.1 hx₁_Icc))
      (isFixedPt_returnMap3_of_isFixedPt_returnMap1 hx₁_fix)).symm
    have hx₁_eq : x₁Star = t41 (-1) μ₃ (t34 ε lamU lamS x₃Star) := (hx₁_uniq _
      (hmaps31 hx₃_Icc) (isFixedPt_returnMap1_of_isFixedPt_returnMap3 hx₃_fix)).symm
    have hx₁_Ioo : x₁Star ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ := by
      simp only [not_lt_of_gt hμ₁, ↓reduceIte]
      exact ⟨(hx₁_Ioc hR₁_sqrt).1, by linarith [(hx₁_Ioc hR₁_sqrt).2, hη₁_mem.2]⟩
    have hx₃_Ioo : t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) ∈ Ioo (-ε) 0 := by
      rw [← hx₃_eq]; exact ⟨by linarith [(hx₃_Ico hR₃_zero).1, hη₃_mem.2], (hx₃_Ico hR₃_zero).2⟩
    refine ⟨hmapsR₁, hmapsR₃, hmaps13_lip.2, hlipR₃, x₁Star, hx₁_Ioc hR₁_sqrt,
      x₃Star, hx₃_Ico hR₃_zero, hx₁_fix, hx₃_fix, hx₁_eq, hx₃_eq, hx₁_uniq, hx₃_uniq,
      hx₁_tend, hx₃_tend, hx₁_tend _ (left_mem_Icc.mpr (by linarith [hη₁_mem.1])),
      hx₃_tend _ (right_mem_Icc.mpr (neg_nonpos.mpr hη₃_mem.1.le)), fun D ↦ ?_⟩
    obtain ⟨hT, hcont, hper, h0, hs1, _, h1, hs2, _, h2, hs3, _, h3, hs4⟩ :=
      planarLoopOrbit_periodic_of_isFixedPt_returnMap1 (D := D) hρ hδ_pos hε hU hS
        hx₁_Ioo hx₃_Ioo hx₁_fix
    rw [← hx₃_eq] at h2 h3 hs4; exact ⟨hT, hcont, hper, h0, hs1, h1, hs2, h2, hs3, h3, hs4⟩
  · intro μ₂ μ₃ hμ₂ hμ₃
    refine ⟨by simpa only [t23_zero] using hμ₂, by simpa only [t41_zero] using hμ₃, fun hμ₂_lt ↦ ?_⟩
    obtain ⟨_, hode, h0, hs3, _, _, _, hexit⟩ := saddleNormalForm_pos_exits_right hU hS hμ₂ hμ₂_lt
    exact ⟨_, hode, by simpa only [t23_zero] using h0, by simpa only [t23_zero] using hs3, hexit⟩

end UnfoldingPos

end Papers.arxiv_2412_12298
