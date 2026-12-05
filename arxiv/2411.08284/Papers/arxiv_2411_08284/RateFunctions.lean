module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Feng Sun, Yun-Bin Zhao, Jin-Chuan
   Zhou, Zheng-Hai Huang, "Dynamic thresholding algorithm with memory for linear inverse
   problems", arXiv:2411.08284, https://arxiv.org/abs/2411.08284, DOI:
   https://doi.org/10.1088/1361-6420/ad9d73. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rate Functions, Critical RIC Roots, and Recurrence Constants for DTAM and PGROTP

Scalar rate functions, critical restricted-isometry roots, contraction factors, noise
amplification constants, sample-complexity thresholds, and recurrence-closing algebraic
inequalities for the Dynamic Thresholding Algorithm with Memory (DTAM) and Partial Gradient
Relaxed Optimal $k$-Thresholding Pursuit (PGROTP) from Zhong-Feng Sun, Yun-Bin Zhao,
Jin-Chuan Zhou, and Zheng-Hai Huang, *Dynamic Thresholding Algorithm with Memory for Linear
Inverse Problems* (`arXiv:2411.08284`).

## Main declarations

* **DTAM root function and critical RIC threshold**:
  `Optimization.dtamG`, `Optimization.dtamG_def`, `Optimization.dtamG_zero`,
  `Optimization.strictMonoOn_inv_one_sub_mul_sqrt_one_add`,
  `Optimization.inv_one_sub_mul_sqrt_one_add_le`, `Optimization.strictMonoOn_dtamG`,
  `Optimization.continuousOn_dtamG`, `Optimization.existsUnique_dtamG_root`,
  `Optimization.dtamDelta`, `Optimization.dtamDelta_spec`, `Optimization.dtamDelta_mem_Ioo`,
  `Optimization.dtamDelta_pos`, `Optimization.dtamDelta_lt_one`, `Optimization.dtamG_dtamDelta`,
  `Optimization.dtamG_lt_zero_iff`, `Optimization.dtamDelta_unique`,
  `Optimization.strictMonoOn_dtamDelta`.
* **DTAM contraction, forgetting-factor, and noise constants**:
  `Optimization.dtamC1`, `Optimization.dtamC1_def`, `Optimization.dtamC2`,
  `Optimization.dtamC2_def`, `Optimization.dtamRhoTilde`, `Optimization.dtamRhoTilde_def`,
  `Optimization.dtamBetaBound`, `Optimization.dtamBetaBound_def`,
  `Optimization.dtamBetaBound_zero_right`, `Optimization.dtamRho`, `Optimization.dtamRho_def`,
  `Optimization.dtamRho_zero_right`, `Optimization.dtamNoiseConst`,
  `Optimization.dtamNoiseConst_def`, `Optimization.dtamRhoTilde_nonneg`,
  `Optimization.dtamRhoTilde_pos`, `Optimization.dtamRhoTilde_le_dtamG_add_one`,
  `Optimization.dtamRhoTilde_lt_one`, `Optimization.dtamBetaBound_pos`,
  `Optimization.dtamBetaBound_dtamRhoTilde_pos`, `Optimization.pos_of_lt_dtamBetaBound`,
  `Optimization.lt_dtamRho`, `Optimization.dtamRho_pos`, `Optimization.dtamRho_lt_one`,
  `Optimization.lt_one_of_lt_dtamBetaBound`, `Optimization.dtamNoiseConst_pos`.
* **Recurrence-closing and orthogonal-split inequalities**:
  `Optimization.sum_beta_pow_mul_rho_pow_le`, `Optimization.dtam_signal_coeff_le`,
  `Optimization.dtam_noise_coeff_le`, `Optimization.add_mul_le_sqrt_add_sq_mul`,
  `Optimization.dtam_orthog_split_le`, `Optimization.pgrotp_orthog_split_le`,
  `Optimization.exists_dtam_interior_params`.
* **Parameter monotonicity and Gaussian coherence sample threshold**:
  `Optimization.strictAntiOn_dtamRhoTilde`, `Optimization.strictMonoOn_dtamRho`,
  `Optimization.strictMonoOn_dtamNoiseConst`,
  `Optimization.strictMonoOn_dtamNoiseConst_div_one_sub_dtamRho`,
  `Optimization.dtamSampleThreshold`, `Optimization.dtamSampleThreshold_def`,
  `Optimization.dtamSampleThreshold_coherence_lt`.
* **PGROTP critical RIC root $\delta^*$ and rate constants**:
  `Optimization.pgrotpG`, `Optimization.pgrotpG_def`, `Optimization.pgrotpG_zero`,
  `Optimization.strictMonoOn_pgrotpG`, `Optimization.continuousOn_pgrotpG`,
  `Optimization.existsUnique_pgrotpG_root`, `Optimization.pgrotpDeltaStar`,
  `Optimization.pgrotpDeltaStar_spec`, `Optimization.pgrotpDeltaStar_mem_Ioo`,
  `Optimization.pgrotpDeltaStar_pos`, `Optimization.pgrotpDeltaStar_lt_one`,
  `Optimization.pgrotpG_pgrotpDeltaStar`, `Optimization.pgrotpG_lt_zero_iff`,
  `Optimization.pgrotpDeltaStar_unique`, `Optimization.pgrotpDeltaStar_bounds`,
  `Optimization.pgrotpRhoHat`, `Optimization.pgrotpRhoHat_def`, `Optimization.pgrotpCHat`,
  `Optimization.pgrotpCHat_def`, `Optimization.pgrotpRhoHat_nonneg`,
  `Optimization.pgrotpRhoHat_le_pgrotpG_add_one`, `Optimization.pgrotpRhoHat_lt_one`,
  `Optimization.pgrotpCHat_pos`.

## Source correspondence

Anchored to `SZZH_IOP_2024aXr.tex`:
* `\label{property-Gt}`: `dtamG`,
  `strictMonoOn_inv_one_sub_mul_sqrt_one_add`, `strictMonoOn_dtamG`, `continuousOn_dtamG`,
  `existsUnique_dtamG_root`, `dtamDelta`, `dtamDelta_mem_Ioo`, `dtamG_dtamDelta`,
  `dtamG_lt_zero_iff`, `dtamDelta_unique`, `strictMonoOn_dtamDelta`.
* `\label{main-thm}`: `dtamC1`, `dtamC2`, `dtamRhoTilde`,
  `dtamBetaBound`, `dtamRho`, `dtamNoiseConst`, `inv_one_sub_mul_sqrt_one_add_le`,
  `dtamRhoTilde_nonneg`, `dtamRhoTilde_pos`, `dtamRhoTilde_le_dtamG_add_one`,
  `dtamRhoTilde_lt_one`, `dtamBetaBound_pos`, `dtamBetaBound_dtamRhoTilde_pos`,
  `pos_of_lt_dtamBetaBound`, `lt_dtamRho`, `dtamRho_pos`, `dtamRho_lt_one`,
  `lt_one_of_lt_dtamBetaBound`, `dtamNoiseConst_pos`, `sum_beta_pow_mul_rho_pow_le`,
  `dtam_signal_coeff_le`, `dtam_noise_coeff_le`, `add_mul_le_sqrt_add_sq_mul`,
  `dtam_orthog_split_le`, `exists_dtam_interior_params`.
* `\label{Rem-Zhao}`: `dtamRho_zero_right`, `strictAntiOn_dtamRhoTilde`.
* `\label{rem-coef-noise}`: `strictMonoOn_dtamRho`, `strictMonoOn_dtamNoiseConst`,
  `strictMonoOn_dtamNoiseConst_div_one_sub_dtamRho`.
* `\label{rem-RIC-ND-matrix}`: `dtamSampleThreshold`, `dtamSampleThreshold_coherence_lt`.
* `\label{Cor-PG}`: `pgrotpG`, `strictMonoOn_pgrotpG`,
  `continuousOn_pgrotpG`, `existsUnique_pgrotpG_root`, `pgrotpDeltaStar`,
  `pgrotpDeltaStar_mem_Ioo`, `pgrotpG_pgrotpDeltaStar`, `pgrotpG_lt_zero_iff`,
  `pgrotpDeltaStar_unique`, `pgrotpDeltaStar_bounds`, `pgrotp_orthog_split_le`, `pgrotpRhoHat`,
  `pgrotpCHat`, `pgrotpRhoHat_nonneg`, `pgrotpRhoHat_le_pgrotpG_add_one`, `pgrotpRhoHat_lt_one`,
  `pgrotpCHat_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08284

namespace Optimization

/-! ### Auxiliary function and DTAM critical RIC root -/

/-- Auxiliary univariate function $G_g(t)$ governing the critical restricted-isometry threshold of
DTAM for a dynamic index-selection ratio $g \in (0, 1]$. -/
noncomputable def dtamG (g t : ℝ) : ℝ :=
  1 / (1 - t) *
    (Real.sqrt 2 * t + t * Real.sqrt ((5 + t) / (1 + t)) + Real.sqrt (1 - g ^ 2) * (1 + t)) - 1

/-- Explicit formula for `dtamG`. -/
theorem dtamG_def (g t : ℝ) :
    dtamG g t = 1 / (1 - t) *
      (Real.sqrt 2 * t + t * Real.sqrt ((5 + t) / (1 + t)) + Real.sqrt (1 - g ^ 2) * (1 + t)) -
      1 := by rfl

@[simp, grind =]
theorem dtamG_zero (g : ℝ) : dtamG g 0 = Real.sqrt (1 - g ^ 2) - 1 := by simp [dtamG]

/-- The auxiliary factor $t \mapsto \frac{1}{(1 - t)\sqrt{1 + t}}$ is strictly increasing on
$[0, 1)$, since $(1 - t)\sqrt{1 + t} = \sqrt{(1 - t)(1 - t^2)}$ is positive and strictly decreasing
on $[0, 1)$. -/
theorem strictMonoOn_inv_one_sub_mul_sqrt_one_add :
    StrictMonoOn (fun t : ℝ ↦ 1 / ((1 - t) * Real.sqrt (1 + t))) (Set.Ico 0 1) := by
  intro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩ hlt
  have hsub₁ : 0 < 1 - t₁ := sub_pos.mpr ht₁1
  have hsub₂ : 0 < 1 - t₂ := sub_pos.mpr ht₂1
  have hsq₁ : (1 - t₁) * Real.sqrt (1 + t₁) = Real.sqrt ((1 - t₁) * (1 - t₁ ^ 2)) := by
    rw [← (by ring : (1 - t₁) ^ 2 * (1 + t₁) = (1 - t₁) * (1 - t₁ ^ 2)),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsub₁.le]
  have hsq₂ : (1 - t₂) * Real.sqrt (1 + t₂) = Real.sqrt ((1 - t₂) * (1 - t₂ ^ 2)) := by
    rw [← (by ring : (1 - t₂) ^ 2 * (1 + t₂) = (1 - t₂) * (1 - t₂ ^ 2)),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsub₂.le]
  have hpoly : (1 - t₂) * (1 - t₂ ^ 2) < (1 - t₁) * (1 - t₁ ^ 2) :=
    mul_lt_mul'' (by linarith) (by nlinarith) hsub₂.le (by nlinarith)
  refine one_div_lt_one_div_of_lt (mul_pos hsub₂ (Real.sqrt_pos.mpr (by linarith))) ?_
  rw [hsq₂, hsq₁]
  exact Real.sqrt_lt_sqrt (mul_nonneg hsub₂.le (by nlinarith)) hpoly

/-- Non-strict monotonicity of $t \mapsto \frac{1}{(1 - t)\sqrt{1 + t}}$ for
$0 \le t_1 \le t_2 < 1$. -/
theorem inv_one_sub_mul_sqrt_one_add_le {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ < 1) :
    1 / ((1 - t₁) * Real.sqrt (1 + t₁)) ≤ 1 / ((1 - t₂) * Real.sqrt (1 + t₂)) :=
  strictMonoOn_inv_one_sub_mul_sqrt_one_add.monotoneOn ⟨ht₁, lt_of_le_of_lt ht₁₂ ht₂⟩
    ⟨ht₁.trans ht₁₂, ht₂⟩ ht₁₂

private lemma div_one_sub_strictMonoOn : StrictMonoOn (fun t : ℝ ↦ t / (1 - t)) (Set.Ico 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [div_lt_div_iff₀ (sub_pos.mpr ht₁.2) (sub_pos.mpr ht₂.2)]; nlinarith

private lemma one_add_div_one_sub_monotoneOn :
    MonotoneOn (fun t : ℝ ↦ (1 + t) / (1 - t)) (Set.Ico 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [div_le_div_iff₀ (sub_pos.mpr ht₁.2) (sub_pos.mpr ht₂.2)]; nlinarith

/-- For any parameter $g \in \mathbb{R}$, `dtamG g` is strictly increasing on $[0, 1)$. -/
theorem strictMonoOn_dtamG (g : ℝ) : StrictMonoOn (dtamG g) (Set.Ico 0 1) := by
  intro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩ hlt
  have hterm1 : Real.sqrt 2 * (t₁ / (1 - t₁)) < Real.sqrt 2 * (t₂ / (1 - t₂)) :=
    mul_lt_mul_of_pos_left (div_one_sub_strictMonoOn ⟨ht₁0, ht₁1⟩ ⟨ht₂0, ht₂1⟩ hlt)
      (Real.sqrt_pos.mpr two_pos)
  have hfac_lt := strictMonoOn_inv_one_sub_mul_sqrt_one_add ⟨ht₁0, ht₁1⟩ ⟨ht₂0, ht₂1⟩ hlt
  have hnum_lt : t₁ * Real.sqrt (5 + t₁) < t₂ * Real.sqrt (5 + t₂) := by
    have hs5 : Real.sqrt (5 + t₁) ≤ Real.sqrt (5 + t₂) := Real.sqrt_le_sqrt (by linarith)
    have hs5_pos : 0 < Real.sqrt (5 + t₂) := Real.sqrt_pos.mpr (by linarith)
    nlinarith [Real.sqrt_nonneg (5 + t₁)]
  have hnn_f₁ : 0 ≤ 1 / ((1 - t₁) * Real.sqrt (1 + t₁)) := by
    have : 0 < 1 - t₁ := sub_pos.mpr ht₁1
    have : 0 < Real.sqrt (1 + t₁) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hterm2 := mul_lt_mul'' hnum_lt hfac_lt (by positivity) hnn_f₁
  have hterm3 := mul_le_mul_of_nonneg_left
    (one_add_div_one_sub_monotoneOn ⟨ht₁0, ht₁1⟩ ⟨ht₂0, ht₂1⟩ hlt.le) (Real.sqrt_nonneg (1 - g ^ 2))
  have hrew : ∀ t : ℝ, 0 ≤ t → t < 1 → dtamG g t =
      Real.sqrt 2 * (t / (1 - t)) + (t * Real.sqrt (5 + t)) * (1 / ((1 - t) * Real.sqrt (1 + t))) +
        Real.sqrt (1 - g ^ 2) * ((1 + t) / (1 - t)) - 1 := by
    intro t ht0 ht1
    rw [dtamG_def, Real.sqrt_div (by linarith : 0 ≤ 5 + t)]
    have hne1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
    have hne2 : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hne1, hne2]
  rw [hrew t₁ ht₁0 ht₁1, hrew t₂ ht₂0 ht₂1]
  linarith

/-- For any parameter $g \in \mathbb{R}$, `dtamG g` is continuous on $[0, 1)$. -/
theorem continuousOn_dtamG (g : ℝ) : ContinuousOn (dtamG g) (Set.Ico 0 1) := by
  have hsub : ∀ t ∈ Set.Ico (0 : ℝ) 1, 1 - t ≠ 0 := fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
  have hadd : ∀ t ∈ Set.Ico (0 : ℝ) 1, 1 + t ≠ 0 := fun t ht ↦ by linarith [ht.1]
  refine ContinuousOn.sub (ContinuousOn.mul ?_ ?_) continuousOn_const
  · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) hsub
  · refine ContinuousOn.add (ContinuousOn.add (continuousOn_const.mul continuousOn_id) ?_)
      (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
    exact continuousOn_id.mul (((continuousOn_const.add continuousOn_id).div
      (continuousOn_const.add continuousOn_id) hadd).sqrt)

/-- For every selection ratio $g \in (0, 1]$, `dtamG g` has a unique root in $(0, 1)$. -/
theorem existsUnique_dtamG_root {g : ℝ} (hg_pos : 0 < g) (hg_le : g ≤ 1) :
    ∃! δ : ℝ, δ ∈ Set.Ioo 0 1 ∧ dtamG g δ = 0 := by
  have h0_lt : dtamG g 0 < 0 := by
    rw [dtamG_zero]
    simpa using Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [sq_pos_of_pos hg_pos] :
      1 - g ^ 2 < 1)
  have hhalf_pos : 0 < dtamG g (1 / 2) := by
    rw [dtamG_def]
    have hs2 : 1 < Real.sqrt 2 := by simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hnn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt ((5 + 1 / 2) / (1 + 1 / 2)) +
        Real.sqrt (1 - g ^ 2) * (1 + 1 / 2) := by positivity
    linarith
  have hcont : ContinuousOn (dtamG g) (Set.Icc 0 (1 / 2)) :=
    (continuousOn_dtamG g).mono (fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩)
  rcases intermediate_value_Icc (by norm_num) hcont ⟨h0_lt.le, hhalf_pos.le⟩ with
    ⟨δ, hδ_Icc, hδ_eq⟩
  have hδ_ne0 : δ ≠ 0 := fun h0 ↦ by rw [h0] at hδ_eq; linarith
  have hδ_Ioo : δ ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne hδ_Icc.1 (Ne.symm hδ_ne0), by linarith [hδ_Icc.2]⟩
  refine ⟨δ, ⟨hδ_Ioo, hδ_eq⟩, fun δ' ⟨hδ'_Ioo, hδ'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_dtamG g).injOn ⟨hδ'_Ioo.1.le, hδ'_Ioo.2⟩ ⟨hδ_Ioo.1.le, hδ_Ioo.2⟩
    (hδ'_eq.trans hδ_eq.symm)

/-- Canonical critical restricted-isometry threshold $\delta(g) \in (0, 1)$ solving
`dtamG g (dtamDelta g) = 0` for $g \in (0, 1]$ (and equal to $0$ outside $(0, 1]$). -/
noncomputable def dtamDelta (g : ℝ) : ℝ :=
  if h : 0 < g ∧ g ≤ 1 then (existsUnique_dtamG_root h.1 h.2).choose else 0

/-- Defining specification of `dtamDelta`: for $0 < g \le 1$, `dtamDelta g` lies in $(0, 1)$ and is
a root of `dtamG g`. -/
theorem dtamDelta_spec {g : ℝ} (hg_pos : 0 < g) (hg_le : g ≤ 1) :
    dtamDelta g ∈ Set.Ioo 0 1 ∧ dtamG g (dtamDelta g) = 0 := by
  have h : 0 < g ∧ g ≤ 1 := ⟨hg_pos, hg_le⟩
  simpa [dtamDelta, h] using (existsUnique_dtamG_root hg_pos hg_le).choose_spec.1

/-- For $0 < g \le 1$, the critical threshold `dtamDelta g` belongs to $(0, 1)$. -/
theorem dtamDelta_mem_Ioo {g : ℝ} (hg_pos : 0 < g) (hg_le : g ≤ 1) :
    dtamDelta g ∈ Set.Ioo 0 1 := (dtamDelta_spec hg_pos hg_le).1

/-- Strict positivity of `dtamDelta g` for $0 < g \le 1$. -/
theorem dtamDelta_pos {g : ℝ} (hg_pos : 0 < g) (hg_le : g ≤ 1) : 0 < dtamDelta g :=
  (dtamDelta_mem_Ioo hg_pos hg_le).1

/-- Upper bound `dtamDelta g < 1` for $0 < g \le 1$. -/
theorem dtamDelta_lt_one {g : ℝ} (hg_pos : 0 < g) (hg_le : g ≤ 1) : dtamDelta g < 1 :=
  (dtamDelta_mem_Ioo hg_pos hg_le).2

@[simp, grind =]
theorem dtamG_dtamDelta {g : ℝ} (hg_pos : 0 < g) (hg_le : g ≤ 1) :
    dtamG g (dtamDelta g) = 0 := (dtamDelta_spec hg_pos hg_le).2

/-- Uniqueness of `dtamDelta g`: any root of `dtamG g` in $(0, 1)$ equals `dtamDelta g`. -/
theorem dtamDelta_unique {g δ : ℝ} (hg_pos : 0 < g) (hg_le : g ≤ 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hroot : dtamG g δ = 0) : δ = dtamDelta g := by
  have h : 0 < g ∧ g ≤ 1 := ⟨hg_pos, hg_le⟩
  simpa [dtamDelta, h] using (existsUnique_dtamG_root hg_pos hg_le).choose_spec.2 δ ⟨hδ, hroot⟩

/-- On $[0, 1)$, `dtamG g t < 0` holds if and only if `t < dtamDelta g`. -/
theorem dtamG_lt_zero_iff {g t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hg_pos : 0 < g)
    (hg_le : g ≤ 1) : dtamG g t < 0 ↔ t < dtamDelta g := by
  have hδ := dtamDelta_mem_Ioo hg_pos hg_le
  rw [← dtamG_dtamDelta hg_pos hg_le]
  exact (strictMonoOn_dtamG g).lt_iff_lt ⟨ht0, ht1⟩ ⟨hδ.1.le, hδ.2⟩

/-- The critical restricted-isometry root `dtamDelta` is strictly increasing with respect to the
selection ratio $g$ on $(0, 1]$. -/
theorem strictMonoOn_dtamDelta : StrictMonoOn dtamDelta (Set.Ioc 0 1) := by
  intro g₁ ⟨hg₁0, hg₁1⟩ g₂ ⟨hg₂0, hg₂1⟩ hlt
  have hδ₁ := dtamDelta_mem_Ioo hg₁0 hg₁1
  have hsqrt_lt : Real.sqrt (1 - g₂ ^ 2) < Real.sqrt (1 - g₁ ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hG_lt : dtamG g₂ (dtamDelta g₁) < dtamG g₁ (dtamDelta g₁) := by
    rw [dtamG_def, dtamG_def]
    have hden_pos : 0 < 1 / (1 - dtamDelta g₁) := one_div_pos.mpr (sub_pos.mpr hδ₁.2)
    have hmul_lt := mul_lt_mul_of_pos_right hsqrt_lt (by linarith [hδ₁.1] : 0 < 1 + dtamDelta g₁)
    nlinarith
  rw [dtamG_dtamDelta hg₁0 hg₁1] at hG_lt
  exact (dtamG_lt_zero_iff hδ₁.1.le hδ₁.2 hg₂0 hg₂1).mp hG_lt

/-! ### DTAM contraction, forgetting-factor, and noise constants -/

/-- Auxiliary signal-error constant $C_1(\delta_{3k}, g) = \sqrt{2}\,\delta_{3k}
+ \sqrt{1 - g^2}\,(1 + \delta_{3k})$ in the DTAM search-direction bound. -/
noncomputable def dtamC1 (δ3k g : ℝ) : ℝ :=
  Real.sqrt 2 * δ3k + Real.sqrt (1 - g ^ 2) * (1 + δ3k)

/-- Explicit formula for `dtamC1`. -/
theorem dtamC1_def (δ3k g : ℝ) :
    dtamC1 δ3k g = Real.sqrt 2 * δ3k + Real.sqrt (1 - g ^ 2) * (1 + δ3k) := by rfl

/-- Auxiliary noise constant $C_2(\delta_{2k}, g) = \sqrt{1 + \delta_{2k}}
\left(\sqrt{2} + \sqrt{1 - g^2}\right)$ in the DTAM search-direction bound. -/
noncomputable def dtamC2 (δ2k g : ℝ) : ℝ :=
  Real.sqrt (1 + δ2k) * (Real.sqrt 2 + Real.sqrt (1 - g ^ 2))

/-- Explicit formula for `dtamC2`. -/
theorem dtamC2_def (δ2k g : ℝ) :
    dtamC2 δ2k g = Real.sqrt (1 + δ2k) * (Real.sqrt 2 + Real.sqrt (1 - g ^ 2)) := by rfl

/-- Memoryless contraction baseline $\tilde{\varrho}(\delta_{2k}, \delta_{3k}, g)$ for DTAM. -/
noncomputable def dtamRhoTilde (δ2k δ3k g : ℝ) : ℝ :=
  1 / (1 - δ2k) * (dtamC1 δ3k g + δ3k * Real.sqrt ((5 + δ2k) / (1 + δ2k)))

/-- Explicit formula for `dtamRhoTilde`. -/
theorem dtamRhoTilde_def (δ2k δ3k g : ℝ) :
    dtamRhoTilde δ2k δ3k g =
      1 / (1 - δ2k) * (dtamC1 δ3k g + δ3k * Real.sqrt ((5 + δ2k) / (1 + δ2k))) := by rfl

/-- Strict upper bound $\beta_{\max}(\delta_{2k}, \tilde{\varrho})$ on the DTAM forgetting factor
$\beta$. -/
noncomputable def dtamBetaBound (δ2k ρTilde : ℝ) : ℝ :=
  2 * ρTilde / (δ2k + Real.sqrt (δ2k ^ 2 + 4 * ρTilde * (1 - δ2k))) - ρTilde

/-- Explicit formula for `dtamBetaBound`. -/
theorem dtamBetaBound_def (δ2k ρTilde : ℝ) :
    dtamBetaBound δ2k ρTilde =
      2 * ρTilde / (δ2k + Real.sqrt (δ2k ^ 2 + 4 * ρTilde * (1 - δ2k))) - ρTilde := by rfl

@[simp, grind =]
theorem dtamBetaBound_zero_right (δ2k : ℝ) : dtamBetaBound δ2k 0 = 0 := by simp [dtamBetaBound]

/-- DTAM contraction factor $\varrho(\delta_{2k}, \tilde{\varrho}, \beta)$ with memory parameter
$\beta$. -/
noncomputable def dtamRho (δ2k ρTilde β : ℝ) : ℝ :=
  ρTilde + β + β / ((1 - δ2k) * (ρTilde + β))

/-- Explicit formula for `dtamRho`. -/
theorem dtamRho_def (δ2k ρTilde β : ℝ) :
    dtamRho δ2k ρTilde β = ρTilde + β + β / ((1 - δ2k) * (ρTilde + β)) := by rfl

@[simp, grind =]
theorem dtamRho_zero_right (δ2k ρTilde : ℝ) : dtamRho δ2k ρTilde 0 = ρTilde := by simp [dtamRho]

/-- DTAM per-step noise amplification constant $C_\beta(\delta_k, \delta_{2k}, g, \beta)$. -/
noncomputable def dtamNoiseConst (δk δ2k g β : ℝ) : ℝ :=
  1 / (1 - δ2k) *
    ((dtamC2 δ2k g + Real.sqrt (5 + δ2k)) / (1 - β) +
      2 / Real.sqrt (1 + δ2k) + Real.sqrt (1 + δk))

/-- Explicit formula for `dtamNoiseConst`. -/
theorem dtamNoiseConst_def (δk δ2k g β : ℝ) :
    dtamNoiseConst δk δ2k g β = 1 / (1 - δ2k) *
      ((dtamC2 δ2k g + Real.sqrt (5 + δ2k)) / (1 - β) +
        2 / Real.sqrt (1 + δ2k) + Real.sqrt (1 + δk)) := by rfl

/-- Nonnegativity of `dtamRhoTilde` whenever $\delta_{2k} < 1$ and $0 \le \delta_{3k}$. -/
theorem dtamRhoTilde_nonneg {δ2k δ3k : ℝ} (g : ℝ) (hδ2k : δ2k < 1) (hδ3k : 0 ≤ δ3k) :
    0 ≤ dtamRhoTilde δ2k δ3k g := by
  rw [dtamRhoTilde_def, dtamC1_def]
  have : 0 < 1 - δ2k := sub_pos.mpr hδ2k
  positivity

/-- Strict positivity of `dtamRhoTilde` whenever $0 \le g$, $\delta_{2k} < 1$,
$0 \le \delta_{3k}$, and either $0 < \delta_{3k}$ or $g < 1$. -/
theorem dtamRhoTilde_pos {δ2k δ3k g : ℝ} (hg0 : 0 ≤ g) (hδ2k : δ2k < 1) (hδ3k : 0 ≤ δ3k)
    (h : 0 < δ3k ∨ g < 1) : 0 < dtamRhoTilde δ2k δ3k g := by
  rw [dtamRhoTilde_def, dtamC1_def]
  have hden : 0 < 1 / (1 - δ2k) := one_div_pos.mpr (sub_pos.mpr hδ2k)
  rcases h with hδ_pos | hg_lt
  · have h1 : 0 < Real.sqrt 2 * δ3k := mul_pos (Real.sqrt_pos.mpr two_pos) hδ_pos
    have h2 : 0 ≤ Real.sqrt (1 - g ^ 2) * (1 + δ3k) +
        δ3k * Real.sqrt ((5 + δ2k) / (1 + δ2k)) := by positivity
    exact mul_pos hden (by linarith)
  · have h1 : 0 < Real.sqrt (1 - g ^ 2) * (1 + δ3k) :=
      mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (by linarith)
    have h2 : 0 ≤ Real.sqrt 2 * δ3k + δ3k * Real.sqrt ((5 + δ2k) / (1 + δ2k)) := by positivity
    exact mul_pos hden (by linarith)

/-- Monotonicity comparison `dtamRhoTilde δ2k δ3k g ≤ dtamG g δ3k + 1` for
$0 \le \delta_{2k} \le \delta_{3k} < 1$. -/
theorem dtamRhoTilde_le_dtamG_add_one {δ2k δ3k : ℝ} (g : ℝ) (hδ2k0 : 0 ≤ δ2k)
    (hδ23 : δ2k ≤ δ3k) (hδ3k1 : δ3k < 1) :
    dtamRhoTilde δ2k δ3k g ≤ dtamG g δ3k + 1 := by
  have hδ3k0 : 0 ≤ δ3k := hδ2k0.trans hδ23
  have hsub2 : 0 < 1 - δ2k := sub_pos.mpr (lt_of_le_of_lt hδ23 hδ3k1)
  have hsub3 : 0 < 1 - δ3k := sub_pos.mpr hδ3k1
  have hc1_nn : 0 ≤ dtamC1 δ3k g := by rw [dtamC1_def]; positivity
  have hpart1 : 1 / (1 - δ2k) * dtamC1 δ3k g ≤ 1 / (1 - δ3k) * dtamC1 δ3k g :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hsub3 (by linarith)) hc1_nn
  have hpart2 :
      (δ3k * Real.sqrt (5 + δ2k)) * (1 / ((1 - δ2k) * Real.sqrt (1 + δ2k))) ≤
        (δ3k * Real.sqrt (5 + δ3k)) * (1 / ((1 - δ3k) * Real.sqrt (1 + δ3k))) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hδ3k0)
      (inv_one_sub_mul_sqrt_one_add_le hδ2k0 hδ23 hδ3k1) ?_ (by positivity)
    have : 0 < Real.sqrt (1 + δ2k) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hrew2 : dtamRhoTilde δ2k δ3k g = 1 / (1 - δ2k) * dtamC1 δ3k g +
      (δ3k * Real.sqrt (5 + δ2k)) * (1 / ((1 - δ2k) * Real.sqrt (1 + δ2k))) := by
    rw [dtamRhoTilde_def, Real.sqrt_div (by linarith : 0 ≤ 5 + δ2k)]
    have hne : Real.sqrt (1 + δ2k) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hsub2.ne', hne]
  have hrew3 : dtamG g δ3k + 1 = 1 / (1 - δ3k) * dtamC1 δ3k g +
      (δ3k * Real.sqrt (5 + δ3k)) * (1 / ((1 - δ3k) * Real.sqrt (1 + δ3k))) := by
    rw [dtamG_def, dtamC1_def, Real.sqrt_div (by linarith : 0 ≤ 5 + δ3k)]
    have hne : Real.sqrt (1 + δ3k) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hsub3.ne', hne]; ring
  rw [hrew2, hrew3]; linarith

/-- Strict contraction `dtamRhoTilde δ2k δ3k g < 1` whenever $0 < g \le 1$ and
$0 \le \delta_{2k} \le \delta_{3k} < \delta(g)$. -/
theorem dtamRhoTilde_lt_one {δ2k δ3k g : ℝ} (hg_pos : 0 < g) (hg_le : g ≤ 1)
    (hδ2k0 : 0 ≤ δ2k) (hδ23 : δ2k ≤ δ3k) (hδ : δ3k < dtamDelta g) :
    dtamRhoTilde δ2k δ3k g < 1 := by
  have hδ3k1 : δ3k < 1 := hδ.trans (dtamDelta_lt_one hg_pos hg_le)
  have hle := dtamRhoTilde_le_dtamG_add_one g hδ2k0 hδ23 hδ3k1
  have hG_lt := (dtamG_lt_zero_iff (hδ2k0.trans hδ23) hδ3k1 hg_pos hg_le).mpr hδ
  linarith

/-- Whenever $0 \le \delta_{2k} < 1$ and $0 < \tilde{\varrho} < 1$, the forgetting-factor threshold
`dtamBetaBound δ2k ρTilde` is strictly positive. -/
theorem dtamBetaBound_pos {δ2k ρTilde : ℝ} (hδ2k0 : 0 ≤ δ2k) (hδ2k1 : δ2k < 1)
    (hρ0 : 0 < ρTilde) (hρ1 : ρTilde < 1) :
    0 < dtamBetaBound δ2k ρTilde := by
  rw [dtamBetaBound_def]
  have hsub : 0 < 1 - δ2k := sub_pos.mpr hδ2k1
  have hrad_pos : 0 < δ2k ^ 2 + 4 * ρTilde * (1 - δ2k) := by positivity
  have hden_pos : 0 < δ2k + Real.sqrt (δ2k ^ 2 + 4 * ρTilde * (1 - δ2k)) :=
    add_pos_of_nonneg_of_pos hδ2k0 (Real.sqrt_pos.mpr hrad_pos)
  have hsqrt_lt : Real.sqrt (δ2k ^ 2 + 4 * ρTilde * (1 - δ2k)) < 2 - δ2k := by
    have h := Real.sqrt_lt_sqrt hrad_pos.le (by nlinarith : δ2k ^ 2 + 4 * ρTilde * (1 - δ2k) <
      (2 - δ2k) ^ 2)
    rwa [Real.sqrt_sq (by linarith)] at h
  have hdiv_gt : ρTilde < 2 * ρTilde / (δ2k + Real.sqrt (δ2k ^ 2 + 4 * ρTilde * (1 - δ2k))) :=
    (lt_div_iff₀ hden_pos).mpr (by nlinarith)
  linarith

/-- Specialization of `dtamBetaBound_pos` to `dtamRhoTilde δ2k δ3k g` under
$0 < g \le 1$, $0 \le \delta_{2k} \le \delta_{3k} < \delta(g)$, and
$0 < \tilde{\varrho}(\delta_{2k}, \delta_{3k}, g)$. -/
theorem dtamBetaBound_dtamRhoTilde_pos {δ2k δ3k g : ℝ} (hg_pos : 0 < g) (hg_le : g ≤ 1)
    (hδ2k0 : 0 ≤ δ2k) (hδ23 : δ2k ≤ δ3k) (hδ : δ3k < dtamDelta g)
    (hρ_pos : 0 < dtamRhoTilde δ2k δ3k g) :
    0 < dtamBetaBound δ2k (dtamRhoTilde δ2k δ3k g) :=
  dtamBetaBound_pos hδ2k0 (lt_of_le_of_lt hδ23 (hδ.trans (dtamDelta_lt_one hg_pos hg_le)))
    hρ_pos (dtamRhoTilde_lt_one hg_pos hg_le hδ2k0 hδ23 hδ)

/-- Any $\tilde{\varrho} \ge 0$ admitting a forgetting factor $0 \le \beta < \beta_{\max}$ must be
strictly positive, since $\beta_{\max}(\delta_{2k}, 0) = 0$. -/
theorem pos_of_lt_dtamBetaBound {δ2k ρTilde β : ℝ} (hρ0 : 0 ≤ ρTilde) (hβ0 : 0 ≤ β)
    (hβ_lt : β < dtamBetaBound δ2k ρTilde) : 0 < ρTilde := by
  rcases eq_or_lt_of_le hρ0 with rfl | hpos
  · simp at hβ_lt; linarith
  · exact hpos

/-- For $\delta_{2k} < 1$, $\tilde{\varrho} \ge 0$, and $0 \le \beta < \beta_{\max}$, the memory
contraction factor `dtamRho` strictly exceeds $\beta$. -/
theorem lt_dtamRho {δ2k ρTilde β : ℝ} (hδ2k1 : δ2k < 1) (hρ0 : 0 ≤ ρTilde) (hβ0 : 0 ≤ β)
    (hβ_lt : β < dtamBetaBound δ2k ρTilde) : β < dtamRho δ2k ρTilde β := by
  have hρ_pos : 0 < ρTilde := pos_of_lt_dtamBetaBound hρ0 hβ0 hβ_lt
  have hsub : 0 < 1 - δ2k := sub_pos.mpr hδ2k1
  have hfrac_nn : 0 ≤ β / ((1 - δ2k) * (ρTilde + β)) := by positivity
  rw [dtamRho_def]; linarith

/-- Strict positivity of `dtamRho` for $\delta_{2k} < 1$, $\tilde{\varrho} \ge 0$, and
$0 \le \beta < \beta_{\max}$. -/
theorem dtamRho_pos {δ2k ρTilde β : ℝ} (hδ2k1 : δ2k < 1) (hρ0 : 0 ≤ ρTilde) (hβ0 : 0 ≤ β)
    (hβ_lt : β < dtamBetaBound δ2k ρTilde) : 0 < dtamRho δ2k ρTilde β :=
  lt_of_le_of_lt hβ0 (lt_dtamRho hδ2k1 hρ0 hβ0 hβ_lt)

/-- Exact contraction bound `dtamRho δ2k ρTilde β < 1` for every forgetting factor
$0 \le \beta < \beta_{\max}(\delta_{2k}, \tilde{\varrho})$ when $0 \le \delta_{2k} < 1$ and
$0 \le \tilde{\varrho}$. -/
theorem dtamRho_lt_one {δ2k ρTilde β : ℝ} (hδ2k0 : 0 ≤ δ2k) (hδ2k1 : δ2k < 1)
    (hρ0 : 0 ≤ ρTilde) (hβ0 : 0 ≤ β) (hβ_lt : β < dtamBetaBound δ2k ρTilde) :
    dtamRho δ2k ρTilde β < 1 := by
  have hρ_pos : 0 < ρTilde := pos_of_lt_dtamBetaBound hρ0 hβ0 hβ_lt
  have hsub : 0 < 1 - δ2k := sub_pos.mpr hδ2k1
  set S := Real.sqrt (δ2k ^ 2 + 4 * ρTilde * (1 - δ2k))
  have hrad_pos : 0 < δ2k ^ 2 + 4 * ρTilde * (1 - δ2k) := by positivity
  have hS_sq : S ^ 2 = δ2k ^ 2 + 4 * ρTilde * (1 - δ2k) := Real.sq_sqrt hrad_pos.le
  have hden_pos : 0 < δ2k + S := add_pos_of_nonneg_of_pos hδ2k0 (Real.sqrt_pos.mpr hrad_pos)
  have hrat : 2 * ρTilde / (δ2k + S) = (S - δ2k) / (2 * (1 - δ2k)) := by
    rw [div_eq_div_iff hden_pos.ne' (by positivity)]; nlinarith [hS_sq]
  have hβ_alt : β < (S - δ2k) / (2 * (1 - δ2k)) - ρTilde := by
    rwa [dtamBetaBound_def, hrat] at hβ_lt
  have hlin_lt : 2 * (1 - δ2k) * β + δ2k + 2 * ρTilde * (1 - δ2k) < S := by
    have hmul := mul_lt_mul_of_pos_left hβ_alt (by positivity : 0 < 2 * (1 - δ2k))
    have hne : 2 * (1 - δ2k) ≠ 0 := by positivity
    have hrhs : 2 * (1 - δ2k) * ((S - δ2k) / (2 * (1 - δ2k)) - ρTilde) =
        S - δ2k - 2 * ρTilde * (1 - δ2k) := by field_simp [hne]
    linarith
  have hlin_pos : 0 < 2 * (1 - δ2k) * β + δ2k + 2 * ρTilde * (1 - δ2k) := by positivity
  have hsq_lt : (2 * (1 - δ2k) * β + δ2k + 2 * ρTilde * (1 - δ2k)) ^ 2 < S ^ 2 := by nlinarith
  rw [hS_sq] at hsq_lt
  have hquad_neg : (1 - δ2k) * (ρTilde + β) ^ 2 + β - (1 - δ2k) * (ρTilde + β) < 0 := by
    have hid : (2 * (1 - δ2k) * β + δ2k + 2 * ρTilde * (1 - δ2k)) ^ 2 -
        (δ2k ^ 2 + 4 * ρTilde * (1 - δ2k)) = 4 * (1 - δ2k) *
        ((1 - δ2k) * (ρTilde + β) ^ 2 + β - (1 - δ2k) * (ρTilde + β)) := by ring
    nlinarith
  have hden2_pos : 0 < (1 - δ2k) * (ρTilde + β) := by positivity
  rw [dtamRho_def]
  have hgoal : ρTilde + β + β / ((1 - δ2k) * (ρTilde + β)) - 1 =
      ((1 - δ2k) * (ρTilde + β) ^ 2 + β - (1 - δ2k) * (ρTilde + β)) /
        ((1 - δ2k) * (ρTilde + β)) := by field_simp [hden2_pos.ne']
  linarith [div_neg_of_neg_of_pos hquad_neg hden2_pos]

/-- Any forgetting factor satisfying $0 \le \beta < \beta_{\max}(\delta_{2k}, \tilde{\varrho})$ with
$0 \le \delta_{2k} < 1$ and $0 \le \tilde{\varrho}$ automatically satisfies $\beta < 1$. -/
theorem lt_one_of_lt_dtamBetaBound {δ2k ρTilde β : ℝ} (hδ2k0 : 0 ≤ δ2k) (hδ2k1 : δ2k < 1)
    (hρ0 : 0 ≤ ρTilde) (hβ0 : 0 ≤ β) (hβ_lt : β < dtamBetaBound δ2k ρTilde) : β < 1 :=
  (lt_dtamRho hδ2k1 hρ0 hβ0 hβ_lt).trans (dtamRho_lt_one hδ2k0 hδ2k1 hρ0 hβ0 hβ_lt)

/-- Strict positivity of `dtamNoiseConst` whenever $0 \le \delta_k$, $0 \le \delta_{2k} < 1$, and
$\beta < 1$. -/
theorem dtamNoiseConst_pos {δk δ2k β : ℝ} (g : ℝ) (hδk0 : 0 ≤ δk) (hδ2k0 : 0 ≤ δ2k)
    (hδ2k1 : δ2k < 1) (hβ1 : β < 1) : 0 < dtamNoiseConst δk δ2k g β := by
  rw [dtamNoiseConst_def, dtamC2_def]
  have : 0 < 1 - δ2k := sub_pos.mpr hδ2k1
  have : 0 < 1 - β := sub_pos.mpr hβ1
  have : 0 < Real.sqrt (5 + δ2k) := Real.sqrt_pos.mpr (by linarith)
  have : 0 < Real.sqrt (1 + δ2k) := Real.sqrt_pos.mpr (by linarith)
  have : 0 < Real.sqrt (1 + δk) := Real.sqrt_pos.mpr (by linarith)
  positivity

/-! ### Recurrence-closing and orthogonal-split inequalities -/

/-- Geometric memory-sum bound: if $0 \le \beta < \varrho < 1$, $0 \le E_0$,
$0 \le E_{\mathrm{noise}}$, and $\mathrm{err}_j \le \varrho^j E_0 + E_{\mathrm{noise}}$ for all
$j \le i$, then $\sum_{j=0}^i \beta^{i - j} \mathrm{err}_j
\le \frac{\varrho^{i + 1}}{\varrho - \beta}\,E_0 + \frac{E_{\mathrm{noise}}}{1 - \beta}$. -/
theorem sum_beta_pow_mul_rho_pow_le {β ρ E₀ E_noise : ℝ} {err : ℕ → ℝ} {i : ℕ}
    (hβ0 : 0 ≤ β) (hβρ : β < ρ) (hρ1 : ρ < 1) (hE₀ : 0 ≤ E₀) (hEn : 0 ≤ E_noise)
    (herr : ∀ j ≤ i, err j ≤ ρ ^ j * E₀ + E_noise) :
    ∑ j ∈ Finset.range (i + 1), β ^ (i - j) * err j ≤
      ρ ^ (i + 1) / (ρ - β) * E₀ + E_noise / (1 - β) := by
  have hρβ : 0 < ρ - β := sub_pos.mpr hβρ
  have h1β : 0 < 1 - β := by linarith
  induction i with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.zero_sub, pow_zero, one_mul,
      pow_one]
    have h0 := herr 0 le_rfl
    simp only [pow_zero, one_mul] at h0
    have hE₀_le : E₀ ≤ ρ / (ρ - β) * E₀ := by
      have hge1 : 1 ≤ ρ / (ρ - β) := (one_le_div hρβ).mpr (by linarith)
      nlinarith
    have hEn_le : E_noise ≤ E_noise / (1 - β) := (le_div_iff₀ h1β).mpr (by nlinarith)
    linarith
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hrew : ∑ x ∈ Finset.range (k + 1), β ^ (k + 1 - x) * err x =
        β * ∑ x ∈ Finset.range (k + 1), β ^ (k - x) * err x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)), pow_succ']; ring
    rw [hrew]
    have hmul_prev := mul_le_mul_of_nonneg_left (ih fun j hj ↦ herr j (Nat.le_succ_of_le hj)) hβ0
    have hlast := herr (k + 1) le_rfl
    have hid_E₀ : β * (ρ ^ (k + 1) / (ρ - β) * E₀) + ρ ^ (k + 1) * E₀ =
        ρ ^ (k + 2) / (ρ - β) * E₀ := by field_simp [hρβ.ne']; ring
    have hid_En : β * (E_noise / (1 - β)) + E_noise = E_noise / (1 - β) := by
      field_simp [h1β.ne']; ring
    linarith

/-- Signal-contraction recurrence inequality
$\frac{1}{\varrho - \beta}\left(\varrho\tilde{\varrho} + \frac{\beta}{1 - \delta_{2k}}\right)
\le \varrho$ whenever $\delta_{2k} < 1$, $0 < \tilde{\varrho}$, and $0 \le \beta$. -/
theorem dtam_signal_coeff_le {δ2k ρTilde β : ℝ} (hδ2k1 : δ2k < 1) (hρ0 : 0 < ρTilde)
    (hβ0 : 0 ≤ β) :
    1 / (dtamRho δ2k ρTilde β - β) * (dtamRho δ2k ρTilde β * ρTilde + β / (1 - δ2k)) ≤
      dtamRho δ2k ρTilde β := by
  set ρ := dtamRho δ2k ρTilde β with hρ_def
  have hsub : 0 < 1 - δ2k := sub_pos.mpr hδ2k1
  have hs_pos : 0 < ρTilde + β := by linarith
  have hρ_sub_β : ρ - β = ρTilde + β / ((1 - δ2k) * (ρTilde + β)) := by
    rw [hρ_def, dtamRho_def]; ring
  have hρβ_pos : 0 < ρ - β := by rw [hρ_sub_β]; positivity
  have hquad : ρ * (ρ - β) - (ρ * ρTilde + β / (1 - δ2k)) =
      (β / ((1 - δ2k) * (ρTilde + β))) ^ 2 := by
    rw [hρ_def, dtamRho_def]; field_simp [hsub.ne', hs_pos.ne']; ring
  have hdiv : (ρ * ρTilde + β / (1 - δ2k)) / (ρ - β) ≤ ρ :=
    (div_le_iff₀ hρβ_pos).mpr (by nlinarith [sq_nonneg (β / ((1 - δ2k) * (ρTilde + β)))])
  simpa [one_div, div_eq_inv_mul, mul_comm] using hdiv

/-- Noise-contraction recurrence inequality
$\frac{\tilde{\varrho} + \frac{\beta}{1 - \delta_{2k}}}{1 - \beta} + 1 - \varrho \le 1$
whenever $\delta_{2k} < 1$, $0 < \tilde{\varrho}$, $0 \le \beta$, and $\varrho < 1$. -/
theorem dtam_noise_coeff_le {δ2k ρTilde β : ℝ} (hδ2k1 : δ2k < 1) (hρ0 : 0 < ρTilde)
    (hβ0 : 0 ≤ β) (hρ_lt : dtamRho δ2k ρTilde β < 1) :
    (ρTilde + β / (1 - δ2k)) / (1 - β) + 1 - dtamRho δ2k ρTilde β ≤ 1 := by
  set ρ := dtamRho δ2k ρTilde β with hρ_def
  have hsub : 0 < 1 - δ2k := sub_pos.mpr hδ2k1
  have hs_pos : 0 < ρTilde + β := by linarith
  have hfrac_nn : 0 ≤ β / ((1 - δ2k) * (ρTilde + β)) := by positivity
  have hs_le_ρ : ρTilde + β ≤ ρ := by rw [hρ_def, dtamRho_def]; linarith
  have hs_lt1 : ρTilde + β < 1 := lt_of_le_of_lt hs_le_ρ hρ_lt
  have h1β_pos : 0 < 1 - β := by linarith
  have hterm_le : β / (1 - δ2k) ≤ β / ((1 - δ2k) * (ρTilde + β)) := by
    rw [div_le_div_iff₀ hsub (mul_pos hsub hs_pos)]
    have hmul := mul_le_mul_of_nonneg_left hs_lt1.le (mul_nonneg hβ0 hsub.le)
    linarith
  have hnum_le : ρTilde + β / (1 - δ2k) ≤ ρ - β := by rw [hρ_def, dtamRho_def]; linarith
  have hdiv_le := div_le_div_of_nonneg_right hnum_le h1β_pos.le
  have hid : (ρ - β) / (1 - β) + 1 - ρ = 1 - β * (1 - ρ) / (1 - β) := by
    field_simp [h1β_pos.ne']; ring
  have hrem_nn : 0 ≤ β * (1 - ρ) / (1 - β) := by
    have : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    positivity
  linarith

/-- Two-term Cauchy–Schwarz inequality for orthogonal vector components satisfying
$\Delta_1^2 + \Delta_2^2 = \Delta^2$ with $\Delta \ge 0$:
$a\Delta_1 + b\Delta_2 \le \sqrt{b^2 + a^2}\,\Delta$. -/
theorem add_mul_le_sqrt_add_sq_mul {Δ₁ Δ₂ Δ : ℝ} (a b : ℝ) (hΔ : 0 ≤ Δ)
    (hsq : Δ₁ ^ 2 + Δ₂ ^ 2 = Δ ^ 2) :
    a * Δ₁ + b * Δ₂ ≤ Real.sqrt (b ^ 2 + a ^ 2) * Δ := by
  have hlagrange : (a * Δ₁ + b * Δ₂) ^ 2 ≤ (b ^ 2 + a ^ 2) * Δ ^ 2 := by
    have hid : (b ^ 2 + a ^ 2) * (Δ₁ ^ 2 + Δ₂ ^ 2) - (a * Δ₁ + b * Δ₂) ^ 2 =
        (a * Δ₂ - b * Δ₁) ^ 2 := by ring
    nlinarith [sq_nonneg (a * Δ₂ - b * Δ₁)]
  have hsqrt := Real.sqrt_le_sqrt hlagrange
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_sq hΔ] at hsqrt
  exact (le_abs_self _).trans hsqrt

/-- Orthogonal-split Cauchy–Schwarz specialization for DTAM when $0 \le \delta_{2k} < 1$,
$\Delta \ge 0$, and $\Delta_1^2 + \Delta_2^2 = \Delta^2$. -/
theorem dtam_orthog_split_le {δ2k Δ₁ Δ₂ Δ : ℝ} (hδ2k0 : 0 ≤ δ2k) (hδ2k1 : δ2k < 1)
    (hΔ : 0 ≤ Δ) (hsq : Δ₁ ^ 2 + Δ₂ ^ 2 = Δ ^ 2) :
    Real.sqrt ((1 + δ2k) / (1 - δ2k)) * Δ₁ +
        (Real.sqrt ((1 + δ2k) / (1 - δ2k)) + 1) * Δ₂ ≤
      Real.sqrt ((5 + δ2k) / (1 - δ2k)) * Δ := by
  set a := Real.sqrt ((1 + δ2k) / (1 - δ2k))
  have hsub : 0 < 1 - δ2k := sub_pos.mpr hδ2k1
  have ha_sq : a ^ 2 = (1 + δ2k) / (1 - δ2k) := Real.sq_sqrt (by positivity)
  have hcs := add_mul_le_sqrt_add_sq_mul a (a + 1) hΔ hsq
  have h3a : 3 * a ^ 2 + 2 = (5 + δ2k) / (1 - δ2k) := by rw [ha_sq]; field_simp [hsub.ne']; ring
  have hsqrt_le : Real.sqrt ((a + 1) ^ 2 + a ^ 2) ≤ Real.sqrt ((5 + δ2k) / (1 - δ2k)) := by
    rw [← h3a]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a - 1)])
  exact hcs.trans (mul_le_mul_of_nonneg_right hsqrt_le hΔ)

/-- Orthogonal-split Cauchy–Schwarz specialization for PGROTP when $0 \le \delta_{2k} < 1$,
$\Delta \ge 0$, and $\Delta_1^2 + \Delta_2^2 = \Delta^2$. -/
theorem pgrotp_orthog_split_le {δ2k Δ₁ Δ₂ Δ : ℝ} (hδ2k0 : 0 ≤ δ2k) (hδ2k1 : δ2k < 1)
    (hΔ : 0 ≤ Δ) (hsq : Δ₁ ^ 2 + Δ₂ ^ 2 = Δ ^ 2) :
    Real.sqrt ((1 + δ2k) / (1 - δ2k)) * Δ₁ + Δ₂ ≤ Real.sqrt (2 / (1 - δ2k)) * Δ := by
  set a := Real.sqrt ((1 + δ2k) / (1 - δ2k))
  have hsub : 0 < 1 - δ2k := sub_pos.mpr hδ2k1
  have ha_sq : a ^ 2 = (1 + δ2k) / (1 - δ2k) := Real.sq_sqrt (by positivity)
  have hcs := add_mul_le_sqrt_add_sq_mul a 1 hΔ hsq
  have h1a : 1 ^ 2 + a ^ 2 = 2 / (1 - δ2k) := by rw [ha_sq]; field_simp [hsub.ne']; ring
  rw [one_mul, h1a] at hcs; exact hcs

/-- Joint intended-domain witness: strictly interior parameters $0 < g < 1$,
$0 < \delta_k < \delta_{2k} < \delta_{3k} < \delta(g)$, and $0 < \beta < \beta_{\max}$
simultaneously satisfying strict contraction $0 < \beta < \varrho < 1$ and $0 < C_\beta$. -/
theorem exists_dtam_interior_params :
    ∃ g δk δ2k δ3k β : ℝ,
      0 < g ∧ g < 1 ∧ 0 < δk ∧ δk < δ2k ∧ δ2k < δ3k ∧ δ3k < dtamDelta g ∧
        0 < β ∧ β < dtamBetaBound δ2k (dtamRhoTilde δ2k δ3k g) ∧
        dtamRho δ2k (dtamRhoTilde δ2k δ3k g) β < 1 ∧
        0 < dtamNoiseConst δk δ2k g β := by
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    have h := Real.sqrt_lt_sqrt (by positivity) (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hs5 : Real.sqrt ((5 + (3 / 50 : ℝ)) / (1 + 3 / 50)) < 5 / 2 := by
    have h := Real.sqrt_lt_sqrt (by positivity)
      (by norm_num : (5 + (3 / 50 : ℝ)) / (1 + 3 / 50) < (5 / 2) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hs_pyth : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [(by norm_num : 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2), Real.sqrt_sq (by positivity)]
  have hG_neg : dtamG (4 / 5) (3 / 50) < 0 := by rw [dtamG_def, hs_pyth]; nlinarith
  have hδ_lt : (3 / 50 : ℝ) < dtamDelta (4 / 5) :=
    (dtamG_lt_zero_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hG_neg
  have hρ_pos : 0 < dtamRhoTilde (1 / 25) (3 / 50) (4 / 5) :=
    dtamRhoTilde_pos (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have hbb_pos : 0 < dtamBetaBound (1 / 25) (dtamRhoTilde (1 / 25) (3 / 50) (4 / 5)) :=
    dtamBetaBound_dtamRhoTilde_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hδ_lt hρ_pos
  set bb := dtamBetaBound (1 / 25) (dtamRhoTilde (1 / 25) (3 / 50) (4 / 5))
  have hβ_lt : bb / 2 < bb := half_lt_self hbb_pos
  have hβ_lt1 := lt_one_of_lt_dtamBetaBound (by norm_num) (by norm_num) hρ_pos.le
    (by positivity) hβ_lt
  exact ⟨4 / 5, 1 / 50, 1 / 25, 3 / 50, bb / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hδ_lt, half_pos hbb_pos, hβ_lt,
    dtamRho_lt_one (by norm_num) (by norm_num) hρ_pos.le (by positivity) hβ_lt,
    dtamNoiseConst_pos (4 / 5) (by norm_num) (by norm_num) (by norm_num) hβ_lt1⟩

/-! ### Parameter monotonicity and Gaussian sample-complexity threshold -/

/-- For fixed $\delta_{2k} < 1$ and $\delta_{3k} \ge 0$, the baseline contraction factor
$g \mapsto \tilde{\varrho}(\delta_{2k}, \delta_{3k}, g)$ is strictly decreasing on $(0, 1]$. -/
theorem strictAntiOn_dtamRhoTilde {δ2k δ3k : ℝ} (hδ2k : δ2k < 1) (hδ3k : 0 ≤ δ3k) :
    StrictAntiOn (dtamRhoTilde δ2k δ3k) (Set.Ioc 0 1) := by
  intro g₁ ⟨hg₁0, _⟩ g₂ ⟨_, hg₂1⟩ hlt
  have hden : 0 < 1 / (1 - δ2k) := one_div_pos.mpr (sub_pos.mpr hδ2k)
  have hsqrt_lt : Real.sqrt (1 - g₂ ^ 2) < Real.sqrt (1 - g₁ ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hmul_lt := mul_lt_mul_of_pos_right hsqrt_lt (by linarith : 0 < 1 + δ3k)
  rw [dtamRhoTilde_def, dtamRhoTilde_def, dtamC1_def, dtamC1_def]; nlinarith

/-- For fixed $\delta_{2k} < 1$ and $\tilde{\varrho} > 0$, the memory contraction factor
$\beta \mapsto \varrho(\delta_{2k}, \tilde{\varrho}, \beta)$ is strictly increasing on
$[0, \beta_{\max})$. -/
theorem strictMonoOn_dtamRho {δ2k ρTilde : ℝ} (hδ2k : δ2k < 1) (hρ : 0 < ρTilde) :
    StrictMonoOn (dtamRho δ2k ρTilde) (Set.Ico 0 (dtamBetaBound δ2k ρTilde)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hsub : 0 < 1 - δ2k := sub_pos.mpr hδ2k
  have hs₁ : 0 < ρTilde + β₁ := by linarith [hβ₁.1]
  have hs₂ : 0 < ρTilde + β₂ := by linarith [hβ₂.1]
  have hfrac_lt : β₁ / ((1 - δ2k) * (ρTilde + β₁)) < β₂ / ((1 - δ2k) * (ρTilde + β₂)) := by
    rw [div_lt_div_iff₀ (mul_pos hsub hs₁) (mul_pos hsub hs₂)]
    have hdiff : β₂ * ((1 - δ2k) * (ρTilde + β₁)) - β₁ * ((1 - δ2k) * (ρTilde + β₂)) =
        (1 - δ2k) * ρTilde * (β₂ - β₁) := by ring
    linarith [mul_pos (mul_pos hsub hρ) (sub_pos.mpr hlt)]
  rw [dtamRho_def, dtamRho_def]; linarith

/-- For fixed $\delta_k$, $g$, $0 \le \delta_{2k} < 1$, and $\tilde{\varrho} \ge 0$, the per-step
noise constant $\beta \mapsto C_\beta(\delta_k, \delta_{2k}, g, \beta)$ is strictly increasing on
$[0, \beta_{\max})$. -/
theorem strictMonoOn_dtamNoiseConst (δk g : ℝ) {δ2k ρTilde : ℝ} (hδ2k0 : 0 ≤ δ2k)
    (hδ2k1 : δ2k < 1) (hρ0 : 0 ≤ ρTilde) :
    StrictMonoOn (dtamNoiseConst δk δ2k g) (Set.Ico 0 (dtamBetaBound δ2k ρTilde)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hβ₂_lt1 : β₂ < 1 := lt_one_of_lt_dtamBetaBound hδ2k0 hδ2k1 hρ0 hβ₂.1 hβ₂.2
  have h1β₁ : 0 < 1 - β₁ := by linarith
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂_lt1
  have hden : 0 < 1 / (1 - δ2k) := one_div_pos.mpr (sub_pos.mpr hδ2k1)
  have hnum_pos : 0 < dtamC2 δ2k g + Real.sqrt (5 + δ2k) := by
    rw [dtamC2_def]
    have : 0 < Real.sqrt (5 + δ2k) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hdiv_lt : (dtamC2 δ2k g + Real.sqrt (5 + δ2k)) / (1 - β₁) <
      (dtamC2 δ2k g + Real.sqrt (5 + δ2k)) / (1 - β₂) :=
    (div_lt_div_iff₀ h1β₁ h1β₂).mpr (by nlinarith)
  rw [dtamNoiseConst_def, dtamNoiseConst_def]; nlinarith

/-- For fixed $0 \le \delta_k$, $0 \le \delta_{2k} < 1$, $g \in \mathbb{R}$, and
$\tilde{\varrho} > 0$, the asymptotic noise amplification coefficient
$\beta \mapsto \frac{C_\beta}{1 - \varrho}$ is strictly increasing on $[0, \beta_{\max})$. -/
theorem strictMonoOn_dtamNoiseConst_div_one_sub_dtamRho {δk δ2k ρTilde : ℝ} (g : ℝ)
    (hδk0 : 0 ≤ δk) (hδ2k0 : 0 ≤ δ2k) (hδ2k1 : δ2k < 1) (hρ0 : 0 < ρTilde) :
    StrictMonoOn (fun β ↦ dtamNoiseConst δk δ2k g β / (1 - dtamRho δ2k ρTilde β))
      (Set.Ico 0 (dtamBetaBound δ2k ρTilde)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hC_lt := strictMonoOn_dtamNoiseConst δk g hδ2k0 hδ2k1 hρ0.le hβ₁ hβ₂ hlt
  have hC₁_pos := dtamNoiseConst_pos g hδk0 hδ2k0 hδ2k1
    (lt_one_of_lt_dtamBetaBound hδ2k0 hδ2k1 hρ0.le hβ₁.1 hβ₁.2)
  have hρ_lt := strictMonoOn_dtamRho hδ2k1 hρ0 hβ₁ hβ₂ hlt
  have h1ρ₂_pos : 0 < 1 - dtamRho δ2k ρTilde β₂ :=
    sub_pos.mpr (dtamRho_lt_one hδ2k0 hδ2k1 hρ0.le hβ₂.1 hβ₂.2)
  rw [div_lt_div_iff₀ (by linarith) h1ρ₂_pos]; nlinarith

/-- Minimum measurement threshold $m_{\min}(k, n, \delta)$ for column-normalized Gaussian sensing
matrices. -/
noncomputable def dtamSampleThreshold (k n : ℕ) (δ : ℝ) : ℝ :=
  max 20 ((Real.sqrt 5 * (3 * (k : ℝ) - 1) / δ + 2) ^ 2) * (3 * Real.log n)

/-- Explicit formula for `dtamSampleThreshold`. -/
theorem dtamSampleThreshold_def (k n : ℕ) (δ : ℝ) :
    dtamSampleThreshold k n δ =
      max 20 ((Real.sqrt 5 * (3 * (k : ℝ) - 1) / δ + 2) ^ 2) * (3 * Real.log n) := by rfl

/-- Coherence-to-RIC sample-size implication: if $n \ge 2$, $k \ge 1$, $\delta > 0$,
$m > m_{\min}(k, n, \delta)$, and $\mu \le \frac{\sqrt{15\log n}}{\sqrt{m} - \sqrt{12\log n}}$,
then $\sqrt{m} - \sqrt{12\log n} > 0$ and $(3k - 1)\mu < \delta$. -/
theorem dtamSampleThreshold_coherence_lt {k n : ℕ} {δ m μ : ℝ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hδ : 0 < δ) (hm : dtamSampleThreshold k n δ < m)
    (hμ : μ ≤ Real.sqrt (15 * Real.log n) / (Real.sqrt m - Real.sqrt (12 * Real.log n))) :
    0 < Real.sqrt m - Real.sqrt (12 * Real.log n) ∧ (3 * (k : ℝ) - 1) * μ < δ := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hK_pos : 0 < 3 * (k : ℝ) - 1 := by linarith
  set T := Real.sqrt 5 * (3 * (k : ℝ) - 1) / δ + 2
  have hT_gt2 : 2 < T := by
    have : 0 < Real.sqrt 5 * (3 * (k : ℝ) - 1) / δ := by positivity
    linarith
  have hT_pos : 0 < T := by linarith
  have hTsq_lt : T ^ 2 * (3 * Real.log n) < m := by
    refine lt_of_le_of_lt ?_ hm
    rw [dtamSampleThreshold_def]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hsqrt_T : T * Real.sqrt (3 * Real.log n) < Real.sqrt m := by
    have h := Real.sqrt_lt_sqrt (by positivity) hTsq_lt
    rwa [Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT_pos.le] at h
  have hsqrt_12 : Real.sqrt (12 * Real.log n) = 2 * Real.sqrt (3 * Real.log n) := by
    rw [(by ring : (12 : ℝ) * Real.log n = 2 ^ 2 * (3 * Real.log n)),
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hsqrt_15 : Real.sqrt (15 * Real.log n) = Real.sqrt 5 * Real.sqrt (3 * Real.log n) := by
    rw [(by ring : (15 : ℝ) * Real.log n = 5 * (3 * Real.log n)), Real.sqrt_mul (by positivity)]
  have hden_pos : 0 < Real.sqrt m - Real.sqrt (12 * Real.log n) := by
    have : 0 < Real.sqrt (3 * Real.log n) := Real.sqrt_pos.mpr (by positivity)
    rw [hsqrt_12]; nlinarith
  refine ⟨hden_pos, ?_⟩
  have hdiff_gt : Real.sqrt 5 * (3 * (k : ℝ) - 1) / δ * Real.sqrt (3 * Real.log n) <
      Real.sqrt m - Real.sqrt (12 * Real.log n) := by
    rw [hsqrt_12]
    have hid : T * Real.sqrt (3 * Real.log n) - 2 * Real.sqrt (3 * Real.log n) =
        Real.sqrt 5 * (3 * (k : ℝ) - 1) / δ * Real.sqrt (3 * Real.log n) := by ring
    linarith
  have hprod_lt : (3 * (k : ℝ) - 1) * Real.sqrt (15 * Real.log n) <
      δ * (Real.sqrt m - Real.sqrt (12 * Real.log n)) := by
    rw [hsqrt_15]
    have hmul := mul_lt_mul_of_pos_left hdiff_gt hδ
    have hid : δ * (Real.sqrt 5 * (3 * (k : ℝ) - 1) / δ * Real.sqrt (3 * Real.log n)) =
        (3 * (k : ℝ) - 1) * (Real.sqrt 5 * Real.sqrt (3 * Real.log n)) := by field_simp [hδ.ne']
    linarith
  have hcoh_lt : (3 * (k : ℝ) - 1) *
      (Real.sqrt (15 * Real.log n) / (Real.sqrt m - Real.sqrt (12 * Real.log n))) < δ := by
    rwa [← mul_div_assoc, div_lt_iff₀ hden_pos]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hμ hK_pos.le) hcoh_lt

/-! ### PGROTP critical RIC root $\delta^*$ and rate constants -/

/-- Auxiliary univariate function $\hat{G}(t)$ governing the critical restricted-isometry threshold
of PGROTP with $\bar{q} = k$. -/
noncomputable def pgrotpG (t : ℝ) : ℝ :=
  Real.sqrt 2 * t / (1 - t) * (1 + 1 / Real.sqrt (1 + t)) - 1

/-- Explicit formula for `pgrotpG`. -/
theorem pgrotpG_def (t : ℝ) :
    pgrotpG t = Real.sqrt 2 * t / (1 - t) * (1 + 1 / Real.sqrt (1 + t)) - 1 := by rfl

@[simp, grind =]
theorem pgrotpG_zero : pgrotpG 0 = -1 := by simp [pgrotpG]

/-- The PGROTP auxiliary function `pgrotpG` is strictly increasing on $[0, 1)$. -/
theorem strictMonoOn_pgrotpG : StrictMonoOn pgrotpG (Set.Ico 0 1) := by
  intro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩ hlt
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hterm1 : Real.sqrt 2 * (t₁ / (1 - t₁)) < Real.sqrt 2 * (t₂ / (1 - t₂)) :=
    mul_lt_mul_of_pos_left (div_one_sub_strictMonoOn ⟨ht₁0, ht₁1⟩ ⟨ht₂0, ht₂1⟩ hlt) hs2_pos
  have hfac_lt := strictMonoOn_inv_one_sub_mul_sqrt_one_add ⟨ht₁0, ht₁1⟩ ⟨ht₂0, ht₂1⟩ hlt
  have hnn_f₁ : 0 ≤ 1 / ((1 - t₁) * Real.sqrt (1 + t₁)) := by
    have : 0 < 1 - t₁ := sub_pos.mpr ht₁1
    have : 0 < Real.sqrt (1 + t₁) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hterm2 := mul_lt_mul'' (mul_lt_mul_of_pos_left hlt hs2_pos) hfac_lt (by positivity) hnn_f₁
  have hrew : ∀ t : ℝ, 0 ≤ t → t < 1 → pgrotpG t =
      Real.sqrt 2 * (t / (1 - t)) +
        (Real.sqrt 2 * t) * (1 / ((1 - t) * Real.sqrt (1 + t))) - 1 := by
    intro t ht0 ht1; rw [pgrotpG_def]
    have hne1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
    have hne2 : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hne1, hne2]
  rw [hrew t₁ ht₁0 ht₁1, hrew t₂ ht₂0 ht₂1]; linarith

/-- The PGROTP auxiliary function `pgrotpG` is continuous on $[0, 1)$. -/
theorem continuousOn_pgrotpG : ContinuousOn pgrotpG (Set.Ico 0 1) := by
  have hsub : ∀ t ∈ Set.Ico (0 : ℝ) 1, 1 - t ≠ 0 := fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
  have hsqrt : ∀ t ∈ Set.Ico (0 : ℝ) 1, Real.sqrt (1 + t) ≠ 0 := fun t ht ↦
    (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'
  refine ContinuousOn.sub (ContinuousOn.mul ?_ ?_) continuousOn_const
  · exact (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.sub continuousOn_id) hsub
  · exact continuousOn_const.add
      (continuousOn_const.div (continuousOn_const.add continuousOn_id).sqrt hsqrt)

private lemma pgrotpG_272_lt_zero : pgrotpG (272 / 1000) < 0 := by
  rw [pgrotpG_def]
  have hs2_lt : Real.sqrt 2 < 14143 / 10000 := by
    have h := Real.sqrt_lt_sqrt (by positivity) (by norm_num : (2 : ℝ) < (14143 / 10000) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hs1_gt : (11278 / 10000 : ℝ) < Real.sqrt (1 + 272 / 1000) := by
    have h := Real.sqrt_lt_sqrt (by positivity)
      (by norm_num : (11278 / 10000 : ℝ) ^ 2 < 1 + 272 / 1000)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hinv_lt : 1 / Real.sqrt (1 + 272 / 1000) < 1 / (11278 / 10000 : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) hs1_gt
  have hprod := mul_lt_mul'' hs2_lt (by linarith :
    1 + 1 / Real.sqrt (1 + 272 / 1000) < 1 + 1 / (11278 / 10000 : ℝ))
    (by positivity) (by positivity)
  have hrew : Real.sqrt 2 * (272 / 1000) / (1 - 272 / 1000) * (1 + 1 / Real.sqrt (1 + 272 / 1000)) =
      (272 / 728 : ℝ) * (Real.sqrt 2 * (1 + 1 / Real.sqrt (1 + 272 / 1000))) := by ring
  linarith

private lemma pgrotpG_273_pos : 0 < pgrotpG (273 / 1000) := by
  rw [pgrotpG_def]
  have hs2_gt : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    have h := Real.sqrt_lt_sqrt (by positivity) (by norm_num : (14142 / 10000 : ℝ) ^ 2 < 2)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hs1_lt : Real.sqrt (1 + 273 / 1000) < 11283 / 10000 := by
    have h := Real.sqrt_lt_sqrt (by positivity)
      (by norm_num : 1 + (273 / 1000 : ℝ) < (11283 / 10000) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hinv_gt : 1 / (11283 / 10000 : ℝ) < 1 / Real.sqrt (1 + 273 / 1000) :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hs1_lt
  have hprod := mul_lt_mul'' hs2_gt (by linarith :
    1 + 1 / (11283 / 10000 : ℝ) < 1 + 1 / Real.sqrt (1 + 273 / 1000))
    (by positivity) (by positivity)
  have hrew : Real.sqrt 2 * (273 / 1000) / (1 - 273 / 1000) * (1 + 1 / Real.sqrt (1 + 273 / 1000)) =
      (273 / 727 : ℝ) * (Real.sqrt 2 * (1 + 1 / Real.sqrt (1 + 273 / 1000))) := by ring
  linarith

/-- The PGROTP auxiliary function `pgrotpG` has a unique root in $(0, 1)$. -/
theorem existsUnique_pgrotpG_root : ∃! δ : ℝ, δ ∈ Set.Ioo 0 1 ∧ pgrotpG δ = 0 := by
  have hcont : ContinuousOn pgrotpG (Set.Icc (272 / 1000) (273 / 1000)) :=
    continuousOn_pgrotpG.mono (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rcases intermediate_value_Icc (by norm_num) hcont ⟨pgrotpG_272_lt_zero.le, pgrotpG_273_pos.le⟩
    with ⟨δ, hδ_Icc, hδ_eq⟩
  have hδ_Ioo : δ ∈ Set.Ioo 0 1 := ⟨by linarith [hδ_Icc.1], by linarith [hδ_Icc.2]⟩
  refine ⟨δ, ⟨hδ_Ioo, hδ_eq⟩, fun δ' ⟨hδ'_Ioo, hδ'_eq⟩ ↦ ?_⟩
  exact strictMonoOn_pgrotpG.injOn ⟨hδ'_Ioo.1.le, hδ'_Ioo.2⟩ ⟨hδ_Ioo.1.le, hδ_Ioo.2⟩
    (hδ'_eq.trans hδ_eq.symm)

/-- Unique critical restricted-isometry threshold $\delta^* \in (0, 1)$ solving
`pgrotpG pgrotpDeltaStar = 0` for PGROTP with $\bar{q} = k$. -/
noncomputable def pgrotpDeltaStar : ℝ := existsUnique_pgrotpG_root.choose

/-- Defining specification of `pgrotpDeltaStar` in $(0, 1)$ with `pgrotpG pgrotpDeltaStar = 0`. -/
theorem pgrotpDeltaStar_spec : pgrotpDeltaStar ∈ Set.Ioo 0 1 ∧ pgrotpG pgrotpDeltaStar = 0 :=
  existsUnique_pgrotpG_root.choose_spec.1

/-- Membership `pgrotpDeltaStar ∈ Set.Ioo 0 1`. -/
theorem pgrotpDeltaStar_mem_Ioo : pgrotpDeltaStar ∈ Set.Ioo 0 1 := pgrotpDeltaStar_spec.1

/-- Strict positivity `0 < pgrotpDeltaStar`. -/
theorem pgrotpDeltaStar_pos : 0 < pgrotpDeltaStar := pgrotpDeltaStar_mem_Ioo.1

/-- Upper bound `pgrotpDeltaStar < 1`. -/
theorem pgrotpDeltaStar_lt_one : pgrotpDeltaStar < 1 := pgrotpDeltaStar_mem_Ioo.2

@[simp, grind =]
theorem pgrotpG_pgrotpDeltaStar : pgrotpG pgrotpDeltaStar = 0 := pgrotpDeltaStar_spec.2

/-- Uniqueness of `pgrotpDeltaStar`: any root of `pgrotpG` in $(0, 1)$ equals `pgrotpDeltaStar`. -/
theorem pgrotpDeltaStar_unique {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hroot : pgrotpG δ = 0) :
    δ = pgrotpDeltaStar := existsUnique_pgrotpG_root.choose_spec.2 δ ⟨hδ, hroot⟩

/-- On $[0, 1)$, `pgrotpG t < 0` holds if and only if `t < pgrotpDeltaStar`. -/
theorem pgrotpG_lt_zero_iff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    pgrotpG t < 0 ↔ t < pgrotpDeltaStar := by
  have hδ := pgrotpDeltaStar_mem_Ioo
  rw [← pgrotpG_pgrotpDeltaStar]; exact strictMonoOn_pgrotpG.lt_iff_lt ⟨ht0, ht1⟩ ⟨hδ.1.le, hδ.2⟩

/-- Tight three-decimal enclosure $0.272 < \delta^* < 0.273$ for `pgrotpDeltaStar`. -/
theorem pgrotpDeltaStar_bounds :
    (272 : ℝ) / 1000 < pgrotpDeltaStar ∧ pgrotpDeltaStar < (273 : ℝ) / 1000 := by
  have hδ := pgrotpDeltaStar_mem_Ioo
  refine ⟨(pgrotpG_lt_zero_iff (by norm_num) (by norm_num)).mp pgrotpG_272_lt_zero, ?_⟩
  have hgt : pgrotpG pgrotpDeltaStar < pgrotpG (273 / 1000) := by
    rw [pgrotpG_pgrotpDeltaStar]; exact pgrotpG_273_pos
  exact (strictMonoOn_pgrotpG.lt_iff_lt ⟨hδ.1.le, hδ.2⟩ ⟨by norm_num, by norm_num⟩).mp hgt

/-- Contraction rate $\hat{\varrho}(\delta_k, \delta_{2k}, \delta_{3k})$ of PGROTP with
$\bar{q} = k$. -/
noncomputable def pgrotpRhoHat (δk δ2k δ3k : ℝ) : ℝ :=
  Real.sqrt 2 * δ3k / (1 - δ2k) * ((1 + Real.sqrt (1 + δk)) / Real.sqrt (1 + δ2k))

/-- Explicit formula for `pgrotpRhoHat`. -/
theorem pgrotpRhoHat_def (δk δ2k δ3k : ℝ) : pgrotpRhoHat δk δ2k δ3k =
    Real.sqrt 2 * δ3k / (1 - δ2k) * ((1 + Real.sqrt (1 + δk)) / Real.sqrt (1 + δ2k)) := by rfl

/-- Per-step noise constant $\hat{C}(\delta_k, \delta_{2k})$ of PGROTP with $\bar{q} = k$. -/
noncomputable def pgrotpCHat (δk δ2k : ℝ) : ℝ :=
  1 / (1 - δ2k) * (Real.sqrt 2 + 2 / Real.sqrt (1 + δ2k) + (Real.sqrt 2 + 1) * Real.sqrt (1 + δk))

/-- Explicit formula for `pgrotpCHat`. -/
theorem pgrotpCHat_def (δk δ2k : ℝ) : pgrotpCHat δk δ2k = 1 / (1 - δ2k) *
    (Real.sqrt 2 + 2 / Real.sqrt (1 + δ2k) + (Real.sqrt 2 + 1) * Real.sqrt (1 + δk)) := by rfl

/-- Nonnegativity of `pgrotpRhoHat` whenever $\delta_{2k} < 1$ and $0 \le \delta_{3k}$. -/
theorem pgrotpRhoHat_nonneg {δ2k δ3k : ℝ} (δk : ℝ) (hδ2k : δ2k < 1) (hδ3k : 0 ≤ δ3k) :
    0 ≤ pgrotpRhoHat δk δ2k δ3k := by
  rw [pgrotpRhoHat_def]; have : 0 < 1 - δ2k := sub_pos.mpr hδ2k; positivity

/-- Monotonicity comparison `pgrotpRhoHat δk δ2k δ3k ≤ pgrotpG δ3k + 1` whenever
$\delta_k \le \delta_{2k}$ and $0 \le \delta_{2k} \le \delta_{3k} < 1$. -/
theorem pgrotpRhoHat_le_pgrotpG_add_one {δk δ2k δ3k : ℝ} (hδ12 : δk ≤ δ2k) (hδ2k0 : 0 ≤ δ2k)
    (hδ23 : δ2k ≤ δ3k) (hδ3k1 : δ3k < 1) : pgrotpRhoHat δk δ2k δ3k ≤ pgrotpG δ3k + 1 := by
  have hδ3k0 : 0 ≤ δ3k := hδ2k0.trans hδ23
  have hsub2 : 0 < 1 - δ2k := sub_pos.mpr (lt_of_le_of_lt hδ23 hδ3k1)
  have hsub3 : 0 < 1 - δ3k := sub_pos.mpr hδ3k1
  have hs2k_pos : 0 < Real.sqrt (1 + δ2k) := Real.sqrt_pos.mpr (by linarith)
  have hs3k_pos : 0 < Real.sqrt (1 + δ3k) := Real.sqrt_pos.mpr (by linarith)
  have hs_le : Real.sqrt (1 + δk) ≤ Real.sqrt (1 + δ2k) := Real.sqrt_le_sqrt (by linarith)
  have hratio_le : (1 + Real.sqrt (1 + δk)) / Real.sqrt (1 + δ2k) ≤
      1 + 1 / Real.sqrt (1 + δ2k) := by
    have hid : (1 + Real.sqrt (1 + δ2k)) / Real.sqrt (1 + δ2k) =
        1 + 1 / Real.sqrt (1 + δ2k) := by field_simp [hs2k_pos.ne']; ring
    rw [← hid]; exact div_le_div_of_nonneg_right (by linarith) hs2k_pos.le
  have hstep1 : pgrotpRhoHat δk δ2k δ3k ≤
      Real.sqrt 2 * δ3k / (1 - δ2k) * (1 + 1 / Real.sqrt (1 + δ2k)) := by
    rw [pgrotpRhoHat_def]; exact mul_le_mul_of_nonneg_left hratio_le (by positivity)
  have hpart1 : Real.sqrt 2 * δ3k / (1 - δ2k) ≤ Real.sqrt 2 * δ3k / (1 - δ3k) :=
    div_le_div_of_nonneg_left (by positivity) hsub3 (by linarith)
  have hpart2 : (Real.sqrt 2 * δ3k) * (1 / ((1 - δ2k) * Real.sqrt (1 + δ2k))) ≤
      (Real.sqrt 2 * δ3k) * (1 / ((1 - δ3k) * Real.sqrt (1 + δ3k))) :=
    mul_le_mul_of_nonneg_left (inv_one_sub_mul_sqrt_one_add_le hδ2k0 hδ23 hδ3k1) (by positivity)
  have hrew2 : Real.sqrt 2 * δ3k / (1 - δ2k) * (1 + 1 / Real.sqrt (1 + δ2k)) =
      Real.sqrt 2 * δ3k / (1 - δ2k) +
        (Real.sqrt 2 * δ3k) * (1 / ((1 - δ2k) * Real.sqrt (1 + δ2k))) := by
    field_simp [hsub2.ne', hs2k_pos.ne']
  have hrew3 : pgrotpG δ3k + 1 = Real.sqrt 2 * δ3k / (1 - δ3k) +
      (Real.sqrt 2 * δ3k) * (1 / ((1 - δ3k) * Real.sqrt (1 + δ3k))) := by
    rw [pgrotpG_def]; field_simp [hsub3.ne', hs3k_pos.ne']; ring
  linarith

/-- Strict contraction `pgrotpRhoHat δk δ2k δ3k < 1` whenever
$\delta_k \le \delta_{2k}$ and $0 \le \delta_{2k} \le \delta_{3k} < \delta^*$. -/
theorem pgrotpRhoHat_lt_one {δk δ2k δ3k : ℝ} (hδ12 : δk ≤ δ2k) (hδ2k0 : 0 ≤ δ2k)
    (hδ23 : δ2k ≤ δ3k) (hδ : δ3k < pgrotpDeltaStar) : pgrotpRhoHat δk δ2k δ3k < 1 := by
  have hδ3k1 : δ3k < 1 := hδ.trans pgrotpDeltaStar_lt_one
  have hle := pgrotpRhoHat_le_pgrotpG_add_one hδ12 hδ2k0 hδ23 hδ3k1
  have hG_lt := (pgrotpG_lt_zero_iff (hδ2k0.trans hδ23) hδ3k1).mpr hδ
  linarith

/-- Strict positivity of `pgrotpCHat` whenever $0 \le \delta_k$ and $0 \le \delta_{2k} < 1$. -/
theorem pgrotpCHat_pos {δk δ2k : ℝ} (hδk0 : 0 ≤ δk) (hδ2k0 : 0 ≤ δ2k) (hδ2k1 : δ2k < 1) :
    0 < pgrotpCHat δk δ2k := by
  rw [pgrotpCHat_def]
  have : 0 < 1 - δ2k := sub_pos.mpr hδ2k1
  have : 0 < Real.sqrt (1 + δ2k) := Real.sqrt_pos.mpr (by linarith)
  have : 0 < Real.sqrt (1 + δk) := Real.sqrt_pos.mpr (by linarith)
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos; positivity

end Optimization

end Papers.arxiv_2411_08284
