module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huda Mahdi, Jan Sieber, Krasimira
   Tsaneva-Atanasova, "Alpha-Delta Transitions in Cortical Rhythms as grazing bifurcations",
   arXiv:2411.16449, https://arxiv.org/abs/2411.16449. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16449.Equilibria

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-ε Equilibrium Persistence and Small-Threshold Lower Bounds

This module continues the formalization of Section 3.3 of Mahdi, Sieber, and Tsaneva-Atanasova
(`arXiv:2411.16449`):
1. Intermediate Value Theorem persistence (`exists_isSmoothEquilibrium_near_of_signChange`) proving
   that genuine smooth equilibria of `IsSmoothEquilibrium Q ε` converge as `ε → 0⁺` to all five
   singular-limit Table 3 branches (`eqLow` with exponential smallness, `eqSaddle`, `eqHigh`,
   `eqHopfPseudo`, and `eqMidStable`).
2. Explicit `ε`-independent positive lower bounds (`smallthresh_lower_bounds`,
   `smallthresh_y1_lower_bound`, `\eqref{smallthresh:ylowbd}`) excluding small-`y₁` equilibria when
   excitatory activation thresholds scale as `y_{0,1}, y_{0,3} = O(ε)`.

## Main declarations

* `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_of_signChange`,
  `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_eqLow`,
  `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_eqSaddle`,
  `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_eqHigh`,
  `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_eqHopfPseudo`,
  `Papers.arxiv_2411_16449.exists_isSmoothEquilibrium_near_eqMidStable`.
* `Papers.arxiv_2411_16449.smallthresh_lower_bounds`,
  `Papers.arxiv_2411_16449.smallthresh_y1_lower_bound`.

## Source correspondence

* `main.tex`, Section 3.3:
  - Smooth persistence of Table 3 branches for `ε > 0`:
    `exists_isSmoothEquilibrium_near_eqLow`–`exists_isSmoothEquilibrium_near_eqMidStable`.
  - Small-threshold bounds `\eqref{smallthresh:ylowbd}`: `smallthresh_lower_bounds`,
    `smallthresh_y1_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2411_16449

/-! ### 1. Smooth Finite-`ε` Persistence Near Singular Table 3 Branches -/

private lemma continuous_dimlessSigm (c : ℝ) : Continuous (dimlessSigm c) := by
  have hfn : dimlessSigm c = fun y : ℝ ↦ 1 / (1 + Real.exp (-y / c)) :=
    funext fun y ↦ dimlessSigm_def c y
  rw [hfn]
  refine continuous_const.div (continuous_const.add (Real.continuous_exp.comp
    (continuous_neg.div_const c))) (fun y ↦ by positivity)

/-- **Existence of genuine smooth equilibria near singular-limit crossings**: whenever a
limiting coordinate `y₁*` is bracketed at distance `δ > 0` by off-threshold points `y₁* ± δ`
where `(y₁* - δ - (2/G) Rhs₀(y₁* - δ))` and `(y₁* + δ - (2/G) Rhs₀(y₁* + δ))` have strict
opposite signs, for all sufficiently small `ε > 0` there exists a genuine smooth equilibrium
`(y₁, y₂, y₃)` of `IsSmoothEquilibrium Q ε` with `|y₁ - y₁*| ≤ δ`. -/
theorem exists_isSmoothEquilibrium_near_of_signChange {Q : NondimParams} (hQ : Q.IsValid)
    {y1Star δ : ℝ} (hδ : 0 < δ)
    (h1_gt : y1Star + δ ≠ Q.y03 ∧ y1Star + δ ≠ Q.y02 ∧
      limEqY3 Q (y1Star + δ) - limEqY2 Q (y1Star + δ) ≠ Q.y01)
    (h1_lt : y1Star - δ ≠ Q.y03 ∧ y1Star - δ ≠ Q.y02 ∧
      limEqY3 Q (y1Star - δ) - limEqY2 Q (y1Star - δ) ≠ Q.y01)
    (hsign : (y1Star - δ - (2 / Q.G) * rhs0 Q (y1Star - δ)) *
      (y1Star + δ - (2 / Q.G) * rhs0 Q (y1Star + δ)) < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ y1 y2 y3 : ℝ, IsSmoothEquilibrium Q ε y1 y2 y3 ∧ |y1 - y1Star| ≤ δ := by
  let f : ℝ → ℝ → ℝ := fun ε y1 ↦ y1 - (2 / Q.G) * smoothRhs Q ε y1
  have hf_cont : ∀ ε : ℝ, Continuous (f ε) := fun ε ↦ by
    refine continuous_id.sub (continuous_const.mul ((continuous_dimlessSigm _).comp
      (((continuous_const.mul ((continuous_dimlessSigm _).comp
        (continuous_id.sub continuous_const))).sub
        (continuous_const.mul ((continuous_dimlessSigm _).comp
          (continuous_id.sub continuous_const)))).sub continuous_const)))
  have ht_minus : Tendsto (fun ε : ℝ ↦ f ε (y1Star - δ)) (𝓝[>] 0)
      (𝓝 (y1Star - δ - (2 / Q.G) * rhs0 Q (y1Star - δ))) :=
    tendsto_const_nhds.sub
      ((tendsto_smoothRhs_nhdsGT_zero hQ h1_lt.1 h1_lt.2.1 h1_lt.2.2).const_mul (2 / Q.G))
  have ht_plus : Tendsto (fun ε : ℝ ↦ f ε (y1Star + δ)) (𝓝[>] 0)
      (𝓝 (y1Star + δ - (2 / Q.G) * rhs0 Q (y1Star + δ))) :=
    tendsto_const_nhds.sub
      ((tendsto_smoothRhs_nhdsGT_zero hQ h1_gt.1 h1_gt.2.1 h1_gt.2.2).const_mul (2 / Q.G))
  have hab : y1Star - δ ≤ y1Star + δ := by linarith
  have hmk : ∀ ε y1 : ℝ, f ε y1 = 0 →
      ∃ y2 y3 : ℝ, IsSmoothEquilibrium Q ε y1 y2 y3 := by
    intro ε y1 hy1
    refine ⟨(2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02),
      (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (y1 - Q.y03), ?_, rfl, rfl⟩
    have hy1' : y1 - (2 / Q.G) * smoothRhs Q ε y1 = 0 := hy1
    rw [smoothRhs_def] at hy1'
    linarith
  rcases mul_neg_iff.mp hsign with ⟨hM, hP⟩ | ⟨hM, hP⟩
  · have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, f ε (y1Star + δ) < 0 ∧ 0 < f ε (y1Star - δ) :=
      (ht_plus.eventually (Iio_mem_nhds hP)).and (ht_minus.eventually (Ioi_mem_nhds hM))
    refine hpos.mono fun ε ⟨hPε, hMε⟩ ↦ ?_
    have h0 : (0 : ℝ) ∈ Set.Icc (f ε (y1Star + δ)) (f ε (y1Star - δ)) := ⟨hPε.le, hMε.le⟩
    obtain ⟨y1, hy1_mem, hy1_zero⟩ := intermediate_value_Icc' hab (hf_cont ε).continuousOn h0
    obtain ⟨y2, y3, heq⟩ := hmk ε y1 hy1_zero
    exact ⟨y1, y2, y3, heq,
      abs_sub_le_iff.mpr ⟨by linarith [hy1_mem.2], by linarith [hy1_mem.1]⟩⟩
  · have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, f ε (y1Star - δ) < 0 ∧ 0 < f ε (y1Star + δ) :=
      (ht_minus.eventually (Iio_mem_nhds hM)).and (ht_plus.eventually (Ioi_mem_nhds hP))
    refine hpos.mono fun ε ⟨hMε, hPε⟩ ↦ ?_
    have h0 : (0 : ℝ) ∈ Set.Icc (f ε (y1Star - δ)) (f ε (y1Star + δ)) := ⟨hMε.le, hPε.le⟩
    obtain ⟨y1, hy1_mem, hy1_zero⟩ := intermediate_value_Icc hab (hf_cont ε).continuousOn h0
    obtain ⟨y2, y3, heq⟩ := hmk ε y1 hy1_zero
    exact ⟨y1, y2, y3, heq,
      abs_sub_le_iff.mpr ⟨by linarith [hy1_mem.2], by linarith [hy1_mem.1]⟩⟩

/-- **Smooth low-activity equilibrium branch (`y_{eq₁}`)**: for any `Q.IsValid` and `δ > 0`,
all sufficiently small `ε > 0` admit a smooth equilibrium near `(0, 0, 0)` with `|y₁| ≤ δ` and
exponentially small `y₁ ≤ (2 / G) exp(-(a₁ y_{0,1} / (2 ε)))`. -/
theorem exists_isSmoothEquilibrium_near_eqLow {Q : NondimParams} (hQ : Q.IsValid)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ y1 y2 y3 : ℝ,
      IsSmoothEquilibrium Q ε y1 y2 y3 ∧ |y1| ≤ δ ∧
        y1 ≤ (2 / Q.G) * Real.exp (-(Q.a1 * Q.y01 / (2 * ε))) := by
  have hG := hQ.G_pos; have hb := hQ.bStar_pos; have hα2 := hQ.alpha2_pos
  have hα4 := hQ.alpha4_pos; have hy01 := hQ.y01_pos
  have hy03 := hQ.y03_pos; have hlt := hQ.y03_lt_y02
  have ha1 := hQ.a1_pos; have ha2 := hQ.a2_pos; have ha3 := hQ.a3_pos
  set d : ℝ := min δ (Q.y03 / 2)
  have hd_pos : 0 < d := lt_min hδ (half_pos hy03)
  have hd_le_δ : d ≤ δ := min_le_left _ _
  have hd_lt3 : d < Q.y03 := (min_le_right _ _).trans_lt (half_lt_self hy03)
  have h_gt : 0 + d ≠ Q.y03 ∧ 0 + d ≠ Q.y02 ∧
      limEqY3 Q (0 + d) - limEqY2 Q (0 + d) ≠ Q.y01 := by
    rw [zero_add, limEqY3_def, limEqY2_def,
      heaviside_of_nonpos (sub_nonpos.mpr hd_lt3.le),
      heaviside_of_nonpos (sub_nonpos.mpr (hd_lt3.trans hlt).le)]
    exact ⟨hd_lt3.ne, (hd_lt3.trans hlt).ne, by ring_nf; linarith⟩
  have h_lt : 0 - d ≠ Q.y03 ∧ 0 - d ≠ Q.y02 ∧
      limEqY3 Q (0 - d) - limEqY2 Q (0 - d) ≠ Q.y01 := by
    rw [zero_sub, limEqY3_def, limEqY2_def,
      heaviside_of_nonpos (by linarith),
      heaviside_of_nonpos (by linarith)]
    exact ⟨by linarith, by linarith, by ring_nf; linarith⟩
  have hsign : (0 - d - (2 / Q.G) * rhs0 Q (0 - d)) *
      (0 + d - (2 / Q.G) * rhs0 Q (0 + d)) < 0 := by
    rw [zero_sub, zero_add, rhs0_eq_zero_of_lt_y03 hQ (by linarith),
      rhs0_eq_zero_of_lt_y03 hQ hd_lt3]
    nlinarith
  have hex := exists_isSmoothEquilibrium_near_of_signChange hQ hd_pos h_gt h_lt hsign
  have ht3 : Tendsto (fun ε : ℝ ↦ (2 * Q.alpha2 / Q.G) *
      dimlessSigm (ε / Q.a3) (d - Q.y03)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_dimlessSigm_lt hd_lt3 ha3).const_mul (2 * Q.alpha2 / Q.G)
  have hsub_small : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (2 * Q.alpha2 / Q.G) * dimlessSigm (ε / Q.a3) (d - Q.y03) ≤ Q.y01 / 2 :=
    ht3.eventually (Iic_mem_nhds (half_pos hy01))
  have hpos_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine (hex.and (hsub_small.and hpos_eps)).mono
      fun ε ⟨⟨y1, y2, y3, heq, hy1_abs⟩, hy3_b, hε⟩ ↦ ?_
  rw [sub_zero] at hy1_abs
  have hy1_le_d : y1 ≤ d := (abs_le.mp hy1_abs).2
  refine ⟨y1, y2, y3, heq, hy1_abs.trans hd_le_δ, ?_⟩
  rcases heq with ⟨hy1_eq, hy2_eq, hy3_eq⟩
  have hy2_nonneg : 0 ≤ y2 := by
    rw [hy2_eq]
    exact mul_nonneg (by positivity) (dimlessSigm_pos _ _).le
  have hy3_le : y3 ≤ Q.y01 / 2 := by
    rw [hy3_eq]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hy3_b
    rw [dimlessSigm_def, dimlessSigm_def]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hexp : Real.exp (-(d - Q.y03) / (ε / Q.a3)) ≤
        Real.exp (-(y1 - Q.y03) / (ε / Q.a3)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (div_pos hε ha3).le)
    linarith
  have hw_le : y3 - y2 - Q.y01 ≤ -(Q.y01 / 2) := by linarith
  have hexp_ge : Real.exp (Q.a1 * Q.y01 / (2 * ε)) ≤
      Real.exp (-(y3 - y2 - Q.y01) / (ε / Q.a1)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : Q.y01 / 2 ≤ -(y3 - y2 - Q.y01) := by linarith
    have h2 : (Q.y01 / 2) * (Q.a1 / ε) ≤ -(y3 - y2 - Q.y01) * (Q.a1 / ε) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hL : (Q.y01 / 2) * (Q.a1 / ε) = Q.a1 * Q.y01 / (2 * ε) := by
      field_simp [hε.ne']
    have hR : -(y3 - y2 - Q.y01) * (Q.a1 / ε) = -(y3 - y2 - Q.y01) / (ε / Q.a1) := by
      field_simp [hε.ne', ha1.ne']
    linarith
  have hsigm_le : dimlessSigm (ε / Q.a1) (y3 - y2 - Q.y01) ≤
      Real.exp (-(Q.a1 * Q.y01 / (2 * ε))) := by
    rw [dimlessSigm_def]
    calc 1 / (1 + Real.exp (-(y3 - y2 - Q.y01) / (ε / Q.a1)))
        ≤ 1 / Real.exp (-(y3 - y2 - Q.y01) / (ε / Q.a1)) :=
          div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) (by linarith)
      _ ≤ 1 / Real.exp (Q.a1 * Q.y01 / (2 * ε)) :=
          div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) hexp_ge
      _ = Real.exp (-(Q.a1 * Q.y01 / (2 * ε))) := by rw [one_div, Real.exp_neg]
  rw [hy1_eq]
  exact mul_le_mul_of_nonneg_left hsigm_le (by positivity)

/-- **Smooth saddle pseudo-equilibrium branch (`y_{eq₂}`)**: whenever `Q.IsValid` and
`G < min(G₃, G₄)`, all sufficiently small `ε > 0` admit a smooth equilibrium near
`(y_{0,3}, 0, y_{0,1})` with `|y₁ - y_{0,3}| ≤ δ`. -/
theorem exists_isSmoothEquilibrium_near_eqSaddle {Q : NondimParams} (hQ : Q.IsValid)
    (hG : Q.G < min (critG3 Q) (critG4 Q)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ y1 y2 y3 : ℝ,
      IsSmoothEquilibrium Q ε y1 y2 y3 ∧ |y1 - Q.y03| ≤ δ := by
  have hGpos := hQ.G_pos; have hα2 := hQ.alpha2_pos
  have hy01 := hQ.y01_pos; have hy03 := hQ.y03_pos; have hlt := hQ.y03_lt_y02
  have hG3 : Q.G < critG3 Q := lt_of_lt_of_le hG (min_le_left _ _)
  have hG4 : Q.G < critG4 Q := lt_of_lt_of_le hG (min_le_right _ _)
  have hy03_lt_invG : Q.y03 < 2 / Q.G := by
    rw [critG4_def, lt_div_iff₀ hy03, mul_comm Q.G Q.y03, ← lt_div_iff₀ hGpos] at hG4
    exact hG4
  set d : ℝ := min δ (min Q.y03 (min (Q.y02 - Q.y03) (2 / Q.G - Q.y03)) / 2)
  have hm_pos : 0 < min Q.y03 (min (Q.y02 - Q.y03) (2 / Q.G - Q.y03)) :=
    lt_min hy03 (lt_min (sub_pos.mpr hlt) (sub_pos.mpr hy03_lt_invG))
  have hd_pos : 0 < d := lt_min hδ (half_pos hm_pos)
  have hd_lt : d < min Q.y03 (min (Q.y02 - Q.y03) (2 / Q.G - Q.y03)) :=
    (min_le_right _ _).trans_lt (half_lt_self hm_pos)
  have hd1 : d < Q.y03 := lt_of_lt_of_le hd_lt (min_le_left _ _)
  have hd2 : d < Q.y02 - Q.y03 :=
    lt_of_lt_of_le hd_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : d < 2 / Q.G - Q.y03 :=
    lt_of_lt_of_le hd_lt ((min_le_right _ _).trans (min_le_right _ _))
  have h_gt : Q.y03 + d ≠ Q.y03 ∧ Q.y03 + d ≠ Q.y02 ∧
      limEqY3 Q (Q.y03 + d) - limEqY2 Q (Q.y03 + d) ≠ Q.y01 := by
    rw [limEqY3_def, limEqY2_def,
      heaviside_of_pos (by linarith),
      heaviside_of_nonpos (by linarith)]
    rw [critG3_def, lt_div_iff₀ hy01, mul_comm Q.G Q.y01, ← lt_div_iff₀ hGpos] at hG3
    exact ⟨by linarith, by linarith, by simp; linarith⟩
  have h_lt : Q.y03 - d ≠ Q.y03 ∧ Q.y03 - d ≠ Q.y02 ∧
      limEqY3 Q (Q.y03 - d) - limEqY2 Q (Q.y03 - d) ≠ Q.y01 := by
    rw [limEqY3_def, limEqY2_def,
      heaviside_of_nonpos (by linarith),
      heaviside_of_nonpos (by linarith)]
    exact ⟨by linarith, by linarith, by simp; linarith⟩
  have hsign : (Q.y03 - d - (2 / Q.G) * rhs0 Q (Q.y03 - d)) *
      (Q.y03 + d - (2 / Q.G) * rhs0 Q (Q.y03 + d)) < 0 := by
    rw [rhs0_eq_zero_of_lt_y03 hQ (by linarith),
      rhs0_eq_one_of_Ioo_of_lt_critG3 hQ ⟨by linarith, by linarith⟩
        (lt_of_lt_of_le hG (min_le_left _ _))]
    have hA : 0 < Q.y03 - d - (2 / Q.G) * 0 := by linarith
    have hB : Q.y03 + d - (2 / Q.G) * 1 < 0 := by linarith
    exact mul_neg_of_pos_of_neg hA hB
  exact (exists_isSmoothEquilibrium_near_of_signChange hQ hd_pos h_gt h_lt hsign).mono
    fun ε ⟨y1, y2, y3, heq, hy1⟩ ↦ ⟨y1, y2, y3, heq, hy1.trans (min_le_left _ _)⟩

/-- **Smooth high-activity equilibrium branch (`y_{eq₃}`)**: whenever `Q.IsValid` and
`G < min(G₁, G₂)`, all sufficiently small `ε > 0` admit a smooth equilibrium near
`(2 / G, 2 α₄ / b*, 2 α₂ / G)` with `|y₁ - 2 / G| ≤ δ`. -/
theorem exists_isSmoothEquilibrium_near_eqHigh {Q : NondimParams} (hQ : Q.IsValid)
    (hG : Q.G < min (critG1 Q) (critG2 Q)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ y1 y2 y3 : ℝ,
      IsSmoothEquilibrium Q ε y1 y2 y3 ∧ |y1 - 2 / Q.G| ≤ δ := by
  have hGpos := hQ.G_pos; have hb := hQ.bStar_pos
  have hα4 := hQ.alpha4_pos; have hy01 := hQ.y01_pos
  have hy02 := hQ.y02_pos; have hlt := hQ.y03_lt_y02
  have hG1 : Q.G < critG1 Q := lt_of_lt_of_le hG (min_le_left _ _)
  have hG2 : Q.G < critG2 Q := lt_of_lt_of_le hG (min_le_right _ _)
  have hy02_lt : Q.y02 < 2 / Q.G := by
    rw [critG2_def, lt_div_iff₀ hy02, mul_comm Q.G Q.y02, ← lt_div_iff₀ hGpos] at hG2
    exact hG2
  set d : ℝ := min δ ((2 / Q.G - Q.y02) / 2)
  have hd_pos : 0 < d := lt_min hδ (half_pos (sub_pos.mpr hy02_lt))
  have hd_lt : d < 2 / Q.G - Q.y02 :=
    (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hy02_lt))
  have hden : 0 < Q.alpha4 + Q.y01 * Q.bStar / 2 := by positivity
  have hG1' : Q.G < critG1 Q := hG1
  rw [critG1_def, lt_div_iff₀ hden] at hG1
  have hdiff_pos : 0 < 2 * Q.alpha2 / Q.G - 2 * Q.alpha4 / Q.bStar - Q.y01 := by
    have h1 : Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) < 2 * Q.alpha2 := by
      calc Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01)
          = (2 / Q.bStar) * (Q.G * (Q.alpha4 + Q.y01 * Q.bStar / 2)) := by
            field_simp [hb.ne']
        _ < (2 / Q.bStar) * (Q.alpha2 * Q.bStar) :=
            mul_lt_mul_of_pos_left hG1 (by positivity)
        _ = 2 * Q.alpha2 := by field_simp [hb.ne']
    have h2 : 2 * Q.alpha2 / Q.G - 2 * Q.alpha4 / Q.bStar - Q.y01 =
        (2 * Q.alpha2 - Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01)) / Q.G := by
      field_simp [hGpos.ne', hb.ne']
      ring
    rw [h2]
    exact div_pos (sub_pos.mpr h1) hGpos
  have h_gt : 2 / Q.G + d ≠ Q.y03 ∧ 2 / Q.G + d ≠ Q.y02 ∧
      limEqY3 Q (2 / Q.G + d) - limEqY2 Q (2 / Q.G + d) ≠ Q.y01 := by
    rw [limEqY3_def, limEqY2_def,
      heaviside_of_pos (by linarith),
      heaviside_of_pos (by linarith)]
    exact ⟨by linarith, by linarith, by simp; linarith⟩
  have h_lt : 2 / Q.G - d ≠ Q.y03 ∧ 2 / Q.G - d ≠ Q.y02 ∧
      limEqY3 Q (2 / Q.G - d) - limEqY2 Q (2 / Q.G - d) ≠ Q.y01 := by
    rw [limEqY3_def, limEqY2_def,
      heaviside_of_pos (by linarith),
      heaviside_of_pos (by linarith)]
    exact ⟨by linarith, by linarith, by simp; linarith⟩
  have hsign : (2 / Q.G - d - (2 / Q.G) * rhs0 Q (2 / Q.G - d)) *
      (2 / Q.G + d - (2 / Q.G) * rhs0 Q (2 / Q.G + d)) < 0 := by
    rw [rhs0_eq_one_of_gt_y02_of_lt_critG1 hQ (by linarith) hG1',
      rhs0_eq_one_of_gt_y02_of_lt_critG1 hQ (by linarith) hG1']
    nlinarith
  exact (exists_isSmoothEquilibrium_near_of_signChange hQ hd_pos h_gt h_lt hsign).mono
    fun ε ⟨y1, y2, y3, heq, hy1⟩ ↦ ⟨y1, y2, y3, heq, hy1.trans (min_le_left _ _)⟩

/-- **Smooth oscillatory-regime Hopf pseudo-equilibrium branch (`y_{eq₄}^{(I₂)}`)**: whenever
`Q.IsValid` and `G₁ < G < min(G₂, G₃)`, all sufficiently small `ε > 0` admit a smooth equilibrium
near `(y_{0,2}, 2 α₂ / G - y_{0,1}, 2 α₂ / G)` with `|y₁ - y_{0,2}| ≤ δ`. -/
theorem exists_isSmoothEquilibrium_near_eqHopfPseudo {Q : NondimParams} (hQ : Q.IsValid)
    (hG1 : critG1 Q < Q.G) (hG23 : Q.G < min (critG2 Q) (critG3 Q)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ y1 y2 y3 : ℝ,
      IsSmoothEquilibrium Q ε y1 y2 y3 ∧ |y1 - Q.y02| ≤ δ := by
  have hGpos := hQ.G_pos; have hb := hQ.bStar_pos
  have hα4 := hQ.alpha4_pos; have hy01 := hQ.y01_pos
  have hy02 := hQ.y02_pos; have hlt := hQ.y03_lt_y02
  have hG2 : Q.G < critG2 Q := lt_of_lt_of_le hG23 (min_le_left _ _)
  have hG3 : Q.G < critG3 Q := lt_of_lt_of_le hG23 (min_le_right _ _)
  have hy02_lt : Q.y02 < 2 / Q.G := by
    rw [critG2_def, lt_div_iff₀ hy02, mul_comm Q.G Q.y02, ← lt_div_iff₀ hGpos] at hG2
    exact hG2
  set d : ℝ := min δ (min (Q.y02 - Q.y03) (2 / Q.G - Q.y02) / 2)
  have hm_pos : 0 < min (Q.y02 - Q.y03) (2 / Q.G - Q.y02) :=
    lt_min (sub_pos.mpr hlt) (sub_pos.mpr hy02_lt)
  have hd_pos : 0 < d := lt_min hδ (half_pos hm_pos)
  have hd_lt : d < min (Q.y02 - Q.y03) (2 / Q.G - Q.y02) :=
    (min_le_right _ _).trans_lt (half_lt_self hm_pos)
  have hd1 : d < Q.y02 - Q.y03 := lt_of_lt_of_le hd_lt (min_le_left _ _)
  have hd2 : d < 2 / Q.G - Q.y02 := lt_of_lt_of_le hd_lt (min_le_right _ _)
  have hden : 0 < Q.alpha4 + Q.y01 * Q.bStar / 2 := by positivity
  have hG1' : critG1 Q < Q.G := hG1
  rw [critG1_def, div_lt_iff₀ hden] at hG1
  have hdiff_neg : 2 * Q.alpha2 / Q.G - 2 * Q.alpha4 / Q.bStar - Q.y01 < 0 := by
    have h1 : 2 * Q.alpha2 < Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) := by
      calc 2 * Q.alpha2
          = (2 / Q.bStar) * (Q.alpha2 * Q.bStar) := by field_simp [hb.ne']
        _ < (2 / Q.bStar) * (Q.G * (Q.alpha4 + Q.y01 * Q.bStar / 2)) :=
            mul_lt_mul_of_pos_left hG1 (by positivity)
        _ = Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01) := by field_simp [hb.ne']
    have h2 : 2 * Q.alpha2 / Q.G - 2 * Q.alpha4 / Q.bStar - Q.y01 =
        (2 * Q.alpha2 - Q.G * (2 * Q.alpha4 / Q.bStar + Q.y01)) / Q.G := by
      field_simp [hGpos.ne', hb.ne']
      ring
    rw [h2]
    exact div_neg_of_neg_of_pos (sub_neg.mpr h1) hGpos
  have h_gt : Q.y02 + d ≠ Q.y03 ∧ Q.y02 + d ≠ Q.y02 ∧
      limEqY3 Q (Q.y02 + d) - limEqY2 Q (Q.y02 + d) ≠ Q.y01 := by
    rw [limEqY3_def, limEqY2_def,
      heaviside_of_pos (by linarith),
      heaviside_of_pos (by linarith)]
    exact ⟨by linarith, by linarith, by simp; linarith⟩
  have h_lt : Q.y02 - d ≠ Q.y03 ∧ Q.y02 - d ≠ Q.y02 ∧
      limEqY3 Q (Q.y02 - d) - limEqY2 Q (Q.y02 - d) ≠ Q.y01 := by
    rw [limEqY3_def, limEqY2_def,
      heaviside_of_pos (by linarith),
      heaviside_of_nonpos (by linarith)]
    rw [critG3_def, lt_div_iff₀ hy01, mul_comm Q.G Q.y01, ← lt_div_iff₀ hGpos] at hG3
    exact ⟨by linarith, by linarith, by simp; linarith⟩
  have hsign : (Q.y02 - d - (2 / Q.G) * rhs0 Q (Q.y02 - d)) *
      (Q.y02 + d - (2 / Q.G) * rhs0 Q (Q.y02 + d)) < 0 := by
    rw [rhs0_eq_one_of_Ioo_of_lt_critG3 hQ ⟨by linarith, by linarith⟩ hG3,
      rhs0_eq_zero_of_gt_y02_of_gt_critG1 hQ (by linarith) hG1']
    have hA : Q.y02 - d - (2 / Q.G) * 1 < 0 := by linarith
    have hB : 0 < Q.y02 + d - (2 / Q.G) * 0 := by linarith
    exact mul_neg_of_neg_of_pos hA hB
  exact (exists_isSmoothEquilibrium_near_of_signChange hQ hd_pos h_gt h_lt hsign).mono
    fun ε ⟨y1, y2, y3, heq, hy1⟩ ↦ ⟨y1, y2, y3, heq, hy1.trans (min_le_left _ _)⟩

/-- **Smooth intermediate-regime equilibrium branch (`y_{eq₄}^{(I₃)}`)**: whenever `Q.IsValid` and
`G₂ < G < min(G₃, G₄)`, all sufficiently small `ε > 0` admit a smooth equilibrium near
`(2 / G, 0, 2 α₂ / G)` with `|y₁ - 2 / G| ≤ δ`. -/
theorem exists_isSmoothEquilibrium_near_eqMidStable {Q : NondimParams} (hQ : Q.IsValid)
    (hG2 : critG2 Q < Q.G) (hG34 : Q.G < min (critG3 Q) (critG4 Q)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ y1 y2 y3 : ℝ,
      IsSmoothEquilibrium Q ε y1 y2 y3 ∧ |y1 - 2 / Q.G| ≤ δ := by
  have hGpos := hQ.G_pos
  have hy01 := hQ.y01_pos; have hy02 := hQ.y02_pos; have hy03 := hQ.y03_pos
  have hG3 : Q.G < critG3 Q := lt_of_lt_of_le hG34 (min_le_left _ _)
  have hG4 : Q.G < critG4 Q := lt_of_lt_of_le hG34 (min_le_right _ _)
  have hlt_y02 : 2 / Q.G < Q.y02 := by
    rw [critG2_def, div_lt_iff₀ hy02, mul_comm Q.G Q.y02, ← div_lt_iff₀ hGpos] at hG2
    exact hG2
  have hy03_lt : Q.y03 < 2 / Q.G := by
    rw [critG4_def, lt_div_iff₀ hy03, mul_comm Q.G Q.y03, ← lt_div_iff₀ hGpos] at hG4
    exact hG4
  set d : ℝ := min δ (min (2 / Q.G - Q.y03) (Q.y02 - 2 / Q.G) / 2)
  have hm_pos : 0 < min (2 / Q.G - Q.y03) (Q.y02 - 2 / Q.G) :=
    lt_min (sub_pos.mpr hy03_lt) (sub_pos.mpr hlt_y02)
  have hd_pos : 0 < d := lt_min hδ (half_pos hm_pos)
  have hd_lt : d < min (2 / Q.G - Q.y03) (Q.y02 - 2 / Q.G) :=
    (min_le_right _ _).trans_lt (half_lt_self hm_pos)
  have hd1 : d < 2 / Q.G - Q.y03 := lt_of_lt_of_le hd_lt (min_le_left _ _)
  have hd2 : d < Q.y02 - 2 / Q.G := lt_of_lt_of_le hd_lt (min_le_right _ _)
  have hG3' : Q.G < critG3 Q := hG3
  rw [critG3_def, lt_div_iff₀ hy01, mul_comm Q.G Q.y01, ← lt_div_iff₀ hGpos] at hG3
  have h_gt : 2 / Q.G + d ≠ Q.y03 ∧ 2 / Q.G + d ≠ Q.y02 ∧
      limEqY3 Q (2 / Q.G + d) - limEqY2 Q (2 / Q.G + d) ≠ Q.y01 := by
    rw [limEqY3_def, limEqY2_def,
      heaviside_of_pos (by linarith),
      heaviside_of_nonpos (by linarith)]
    exact ⟨by linarith, by linarith, by simp; linarith⟩
  have h_lt : 2 / Q.G - d ≠ Q.y03 ∧ 2 / Q.G - d ≠ Q.y02 ∧
      limEqY3 Q (2 / Q.G - d) - limEqY2 Q (2 / Q.G - d) ≠ Q.y01 := by
    rw [limEqY3_def, limEqY2_def,
      heaviside_of_pos (by linarith),
      heaviside_of_nonpos (by linarith)]
    exact ⟨by linarith, by linarith, by simp; linarith⟩
  have hsign : (2 / Q.G - d - (2 / Q.G) * rhs0 Q (2 / Q.G - d)) *
      (2 / Q.G + d - (2 / Q.G) * rhs0 Q (2 / Q.G + d)) < 0 := by
    rw [rhs0_eq_one_of_Ioo_of_lt_critG3 hQ ⟨by linarith, by linarith⟩ hG3',
      rhs0_eq_one_of_Ioo_of_lt_critG3 hQ ⟨by linarith, by linarith⟩ hG3']
    nlinarith
  exact (exists_isSmoothEquilibrium_near_of_signChange hQ hd_pos h_gt h_lt hsign).mono
    fun ε ⟨y1, y2, y3, heq, hy1⟩ ↦ ⟨y1, y2, y3, heq, hy1.trans (min_le_left _ _)⟩

/-! ### 2. Positive Equilibrium Lower Bounds for `O(ε)` Excitatory Thresholds -/

/-- **Small-threshold lower bounds (`\eqref{smallthresh:ylowbd}`)**: when the excitatory
activation thresholds scale as `y_{0,1} = ε z_{0,1}` and `y_{0,3} = ε z_{0,3}` with `ε > 0`,
any smooth equilibrium `(y₁, y₂, y₃)` satisfying `y₂ ≤ ε` obeys explicit `ε`-independent
positive lower bounds on both `y₁` and `y₃`. -/
theorem smallthresh_lower_bounds {Q : NondimParams} (hQ : Q.IsValid) {ε z01 z03 y1 y2 y3 : ℝ}
    (hε : 0 < ε) (ha1 : Q.a1 = 1) (ha3 : Q.a3 = 1)
    (hy01 : Q.y01 = ε * z01) (hy03 : Q.y03 = ε * z03)
    (heq : IsSmoothEquilibrium Q ε y1 y2 y3) (hy2 : y2 ≤ ε) :
    (2 / Q.G) * (1 / (1 + Real.exp (z01 + y2 / ε))) ≤ y1 ∧
    (2 / Q.G) * (1 / (1 + Real.exp (z01 + 1))) ≤ y1 ∧
    (2 * Q.alpha2 / Q.G) * (1 / (1 + Real.exp z03)) ≤ y3 := by
  have hG := hQ.G_pos; have hα2 := hQ.alpha2_pos
  rcases heq with ⟨hy1, _, hy3⟩
  have hy1_pos : 0 < y1 := by
    rw [hy1]
    exact mul_pos (div_pos zero_lt_two hG) (dimlessSigm_pos _ _)
  have hy3_pos : 0 < y3 := by
    rw [hy3]
    exact mul_pos (div_pos (mul_pos zero_lt_two hα2) hG) (dimlessSigm_pos _ _)
  have hy1_eq : y1 = (2 / Q.G) * (1 / (1 + Real.exp (z01 + y2 / ε - y3 / ε))) := by
    rw [hy1, ha1, div_one, dimlessSigm_def, hy01]
    have hexp : -(y3 - y2 - ε * z01) / ε = z01 + y2 / ε - y3 / ε := by
      field_simp [hε.ne']
      ring
    rw [hexp]
  have hy3_eq : y3 = (2 * Q.alpha2 / Q.G) * (1 / (1 + Real.exp (z03 - y1 / ε))) := by
    rw [hy3, ha3, div_one, dimlessSigm_def, hy03]
    have hexp : -(y1 - ε * z03) / ε = z03 - y1 / ε := by
      field_simp [hε.ne']
      ring
    rw [hexp]
  have hb1 : (2 / Q.G) * (1 / (1 + Real.exp (z01 + y2 / ε))) ≤ y1 := by
    rw [hy1_eq]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos zero_lt_two hG).le
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hexp : Real.exp (z01 + y2 / ε - y3 / ε) ≤ Real.exp (z01 + y2 / ε) :=
      Real.exp_le_exp.mpr (by linarith [div_pos hy3_pos hε])
    linarith
  have hb2 : (2 / Q.G) * (1 / (1 + Real.exp (z01 + 1))) ≤
      (2 / Q.G) * (1 / (1 + Real.exp (z01 + y2 / ε))) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_pos zero_lt_two hG).le
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hy2div : y2 / ε ≤ 1 := (div_le_one hε).mpr hy2
    have hexp : Real.exp (z01 + y2 / ε) ≤ Real.exp (z01 + 1) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hb3 : (2 * Q.alpha2 / Q.G) * (1 / (1 + Real.exp z03)) ≤ y3 := by
    rw [hy3_eq]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos (mul_pos zero_lt_two hα2) hG).le
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hexp : Real.exp (z03 - y1 / ε) ≤ Real.exp z03 :=
      Real.exp_le_exp.mpr (by linarith [div_pos hy1_pos hε])
    linarith
  exact ⟨hb1, hb2.trans hb1, hb3⟩

/-- **Unconditional small-equilibrium exclusion under `O(ε)` excitatory thresholds**: when
`y_{0,1} = ε z_{0,1}`, `y_{0,3} = ε z_{0,3}`, and `ε > 0` satisfies
`(2 α₄ / b*) exp(-(a₂ y_{0,2} / (2 ε))) ≤ ε`, every smooth equilibrium `(y₁, y₂, y₃)` obeys the
`ε`-independent strictly positive lower bound
`min (y_{0,2} / 2) ((2 / G)/(1 + exp(z_{0,1} + 1))) ≤ y₁`. -/
theorem smallthresh_y1_lower_bound {Q : NondimParams} (hQ : Q.IsValid) {ε z01 z03 y1 y2 y3 : ℝ}
    (hε : 0 < ε) (ha1 : Q.a1 = 1) (ha3 : Q.a3 = 1)
    (hy01 : Q.y01 = ε * z01) (hy03 : Q.y03 = ε * z03)
    (hsmall : (2 * Q.alpha4 / Q.bStar) * Real.exp (-(Q.a2 * Q.y02 / (2 * ε))) ≤ ε)
    (heq : IsSmoothEquilibrium Q ε y1 y2 y3) :
    min (Q.y02 / 2) ((2 / Q.G) * (1 / (1 + Real.exp (z01 + 1)))) ≤ y1 := by
  rcases le_total (Q.y02 / 2) y1 with hge | hle
  · exact (min_le_left _ _).trans hge
  · have hb := hQ.bStar_pos; have hα4 := hQ.alpha4_pos; have ha2 := hQ.a2_pos
    have hy2_eq : y2 = (2 * Q.alpha4 / Q.bStar) * dimlessSigm (ε / Q.a2) (y1 - Q.y02) :=
      heq.2.1
    have hsigm_le : dimlessSigm (ε / Q.a2) (y1 - Q.y02) ≤
        Real.exp (-(Q.a2 * Q.y02 / (2 * ε))) := by
      rw [dimlessSigm_def]
      have hexp_ge : Real.exp (Q.a2 * Q.y02 / (2 * ε)) ≤
          Real.exp (-(y1 - Q.y02) / (ε / Q.a2)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : Q.y02 / 2 ≤ -(y1 - Q.y02) := by linarith
        have h2 : (Q.y02 / 2) * (Q.a2 / ε) ≤ -(y1 - Q.y02) * (Q.a2 / ε) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have hL : (Q.y02 / 2) * (Q.a2 / ε) = Q.a2 * Q.y02 / (2 * ε) := by
          field_simp [hε.ne']
        have hR : -(y1 - Q.y02) * (Q.a2 / ε) = -(y1 - Q.y02) / (ε / Q.a2) := by
          field_simp [hε.ne', ha2.ne']
        linarith
      calc 1 / (1 + Real.exp (-(y1 - Q.y02) / (ε / Q.a2)))
          ≤ 1 / Real.exp (-(y1 - Q.y02) / (ε / Q.a2)) :=
            div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) (by linarith)
        _ ≤ 1 / Real.exp (Q.a2 * Q.y02 / (2 * ε)) :=
            div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) hexp_ge
        _ = Real.exp (-(Q.a2 * Q.y02 / (2 * ε))) := by
            rw [one_div, Real.exp_neg]
    have hy2_le : y2 ≤ ε := by
      rw [hy2_eq]
      exact (mul_le_mul_of_nonneg_left hsigm_le (by positivity)).trans hsmall
    exact (min_le_right _ _).trans
      (smallthresh_lower_bounds hQ hε ha1 ha3 hy01 hy03 heq hy2_le).2.1

end Papers.arxiv_2411_16449
