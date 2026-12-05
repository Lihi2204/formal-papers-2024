module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Parameter Characteristic Radius Functions and Least Positive Roots

Two-parameter characteristic functions and least positive roots governing the radii of convexity,
starlikeness, and close-to-convexity of order $\beta \in [0, 1)$ for the sections $s_n(z; f)$ of
functions in $\mathcal{G}(\alpha)$ in *"Radii for sections of functions convex in one direction"*
(`arXiv:2406.13328`):

- Two-parameter characteristic functions `funcI`, `funcJ`, `funcK` and their values at `0` and
  continuity on `[0, 1)`.
- Least positive roots `radiusConvex`, `radiusStarlike`, `radiusCloseToConvex` in `(0, 1)`,
  together with existence and strict sign below the least positive root (`radiusConvex_spec`,
  `radiusStarlike_spec`, `radiusCloseToConvex_spec`).

## Main declarations

- `Papers.arxiv_2406_13328.funcI`, `Papers.arxiv_2406_13328.funcJ`,
  `Papers.arxiv_2406_13328.funcK`
- `Papers.arxiv_2406_13328.radiusConvex`, `Papers.arxiv_2406_13328.radiusStarlike`,
  `Papers.arxiv_2406_13328.radiusCloseToConvex`
- `Papers.arxiv_2406_13328.radiusConvex_spec`, `Papers.arxiv_2406_13328.radiusStarlike_spec`,
  `Papers.arxiv_2406_13328.radiusCloseToConvex_spec`

## Source correspondence

In `maing.tex`:
- Section 3.1 (`\label{Th2.0}`, `\eqref{econ}`, `\eqref{2.1}`,
  `\eqref{2.12}`): `funcI`, `funcJ`, `funcK`, `radiusConvex`, `radiusStarlike`,
  `radiusCloseToConvex`, and their `_spec` theorems.
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2406_13328

/-- The characteristic function $I_{\alpha,\beta}(\rho)$ governing the radius of convexity of
order $\beta$ for sections of $\mathcal{G}(\alpha)$. -/
noncomputable def funcI (α β ρ : ℝ) : ℝ :=
  (1 - ρ) ^ α * (ρ * (1 + α - β) - (1 - β)) + α * ρ * ((2 - β) * ρ - (1 - β)) -
    α * (1 - β) * (1 - ρ) * Real.log (1 - ρ)

theorem funcI_def (α β ρ : ℝ) :
    funcI α β ρ =
      (1 - ρ) ^ α * (ρ * (1 + α - β) - (1 - β)) + α * ρ * ((2 - β) * ρ - (1 - β)) -
        α * (1 - β) * (1 - ρ) * Real.log (1 - ρ) := by rfl

/-- The characteristic function $J_{\alpha,\beta}(\rho)$ governing the radius of starlikeness of
order $\beta$ for sections of $\mathcal{G}(\alpha)$. -/
noncomputable def funcJ (α β ρ : ℝ) : ℝ :=
  (1 - (1 - ρ) ^ (1 + α)) * ((1 + α) * (1 - β - ρ) + β * ρ) +
    α * (1 + α) * (1 + α - ρ) *
      (((3 - β) * ρ - (2 - β)) * Real.log (1 - ρ) - (2 - β) * ρ + (2 - β / 2) * ρ ^ 2)

theorem funcJ_def (α β ρ : ℝ) :
    funcJ α β ρ =
      (1 - (1 - ρ) ^ (1 + α)) * ((1 + α) * (1 - β - ρ) + β * ρ) +
        α * (1 + α) * (1 + α - ρ) *
          (((3 - β) * ρ - (2 - β)) * Real.log (1 - ρ) - (2 - β) * ρ + (2 - β / 2) * ρ ^ 2) := by
  rfl

/-- The characteristic function $K_{\alpha,\beta}(\rho)$ governing the radius of
close-to-convexity of order $\beta$ for sections of $\mathcal{G}(\alpha)$. -/
noncomputable def funcK (α β ρ : ℝ) : ℝ :=
  (1 - ρ) ^ α + α * (Real.log (1 - ρ) + ρ) - β

theorem funcK_def (α β ρ : ℝ) :
    funcK α β ρ = (1 - ρ) ^ α + α * (Real.log (1 - ρ) + ρ) - β := by rfl

/-- Least positive root $\rho_{\mathcal{K}} \in (0, 1)$ of $I_{\alpha,\beta}(\rho) = 0$. -/
noncomputable def radiusConvex (α β : ℝ) : ℝ :=
  sInf {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧ funcI α β ρ = 0}

theorem radiusConvex_def (α β : ℝ) :
    radiusConvex α β = sInf {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧ funcI α β ρ = 0} := by rfl

/-- Least positive root $\rho_{\mathcal{S}^*} \in (0, 1)$ of $J_{\alpha,\beta}(\rho) = 0$. -/
noncomputable def radiusStarlike (α β : ℝ) : ℝ :=
  sInf {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧ funcJ α β ρ = 0}

theorem radiusStarlike_def (α β : ℝ) :
    radiusStarlike α β = sInf {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧ funcJ α β ρ = 0} := by rfl

/-- Least positive root $\rho_{\mathcal{C}} \in (0, 1)$ of $K_{\alpha,\beta}(\rho) = 0$. -/
noncomputable def radiusCloseToConvex (α β : ℝ) : ℝ :=
  sInf {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧ funcK α β ρ = 0}

theorem radiusCloseToConvex_def (α β : ℝ) :
    radiusCloseToConvex α β = sInf {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧ funcK α β ρ = 0} := by rfl

theorem funcI_zero (α β : ℝ) : funcI α β 0 = -(1 - β) := by simp [funcI]

theorem funcJ_zero (α β : ℝ) : funcJ α β 0 = 0 := by simp [funcJ]

theorem funcK_zero (α β : ℝ) : funcK α β 0 = 1 - β := by simp [funcK]

theorem continuousOn_funcI (α β : ℝ) : ContinuousOn (funcI α β) (Set.Ico 0 1) := by
  unfold funcI
  intro ρ hρ
  have h1ρ : (1 - ρ : ℝ) ≠ 0 := by linarith [hρ.2]
  have hsub : ContinuousWithinAt (fun t ↦ 1 - t) (Set.Ico 0 1) ρ :=
    (continuous_const.sub continuous_id).continuousWithinAt
  have hrpow : ContinuousWithinAt (fun t ↦ (1 - t) ^ α) (Set.Ico 0 1) ρ :=
    hsub.rpow_const (Or.inl h1ρ)
  have hlog : ContinuousWithinAt (fun t ↦ Real.log (1 - t)) (Set.Ico 0 1) ρ :=
    (Real.continuousAt_log h1ρ).continuousWithinAt.comp hsub (mapsTo_univ _ _)
  refine ((hrpow.mul
    ((continuous_id.mul continuous_const).sub continuous_const).continuousWithinAt).add
    ((continuous_const.mul continuous_id).mul
      ((continuous_const.mul continuous_id).sub continuous_const)).continuousWithinAt).sub ?_
  exact ((continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt).mul hlog

theorem continuousOn_funcJ (α β : ℝ) : ContinuousOn (funcJ α β) (Set.Ico 0 1) := by
  unfold funcJ
  intro ρ hρ
  have h1ρ : (1 - ρ : ℝ) ≠ 0 := by linarith [hρ.2]
  have hsub : ContinuousWithinAt (fun t ↦ 1 - t) (Set.Ico 0 1) ρ :=
    (continuous_const.sub continuous_id).continuousWithinAt
  have hrpow : ContinuousWithinAt (fun t ↦ 1 - (1 - t) ^ (1 + α)) (Set.Ico 0 1) ρ :=
    continuous_const.continuousWithinAt.sub (hsub.rpow_const (Or.inl h1ρ))
  have hlog : ContinuousWithinAt (fun t ↦ Real.log (1 - t)) (Set.Ico 0 1) ρ :=
    (Real.continuousAt_log h1ρ).continuousWithinAt.comp hsub (mapsTo_univ _ _)
  refine (hrpow.mul
    ((continuous_const.mul (continuous_const.sub continuous_id)).add
      (continuous_const.mul continuous_id)).continuousWithinAt).add ?_
  refine ((continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt).mul ?_
  have hlinlog : ContinuousWithinAt
      (fun t ↦ ((3 - β) * t - (2 - β)) * Real.log (1 - t)) (Set.Ico 0 1) ρ :=
    (((continuous_const.mul continuous_id).sub continuous_const).continuousWithinAt).mul hlog
  exact (hlinlog.sub (continuous_const.mul continuous_id).continuousWithinAt).add
    (continuous_const.mul (continuous_id.pow 2)).continuousWithinAt

theorem continuousOn_funcK (α β : ℝ) : ContinuousOn (funcK α β) (Set.Ico 0 1) := by
  unfold funcK
  intro ρ hρ
  have h1ρ : (1 - ρ : ℝ) ≠ 0 := by linarith [hρ.2]
  have hsub : ContinuousWithinAt (fun t ↦ 1 - t) (Set.Ico 0 1) ρ :=
    (continuous_const.sub continuous_id).continuousWithinAt
  have hlog : ContinuousWithinAt (fun t ↦ Real.log (1 - t)) (Set.Ico 0 1) ρ :=
    (Real.continuousAt_log h1ρ).continuousWithinAt.comp hsub (mapsTo_univ _ _)
  exact ((hsub.rpow_const (Or.inl h1ρ)).add
    ((hlog.add continuous_id.continuousWithinAt).const_mul α)).sub
    continuous_const.continuousWithinAt

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact sub_pos.mpr hρ

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  have hneg : Tendsto (fun x : ℝ ↦ -(Real.log x / x)) atTop (𝓝 0) := by simpa using h.neg
  have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  refine (hneg.comp hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp only [Function.comp_apply, Real.log_inv]
  field_simp [hu.ne']

/-- Left-hand limit `lim_{ρ → 1⁻} I_{α,β}(ρ) = α` for `0 < α`. -/
theorem tendsto_funcI_nhdsLT_one {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Tendsto (funcI α β) (𝓝[<] 1) (𝓝 α) := by
  unfold funcI
  have h1 : Tendsto (fun ρ : ℝ ↦ (1 - ρ) ^ α) (𝓝[<] 1) (𝓝 0) :=
    ((Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp
      (tendsto_one_sub_nhdsLT_one.mono_right nhdsWithin_le_nhds)).trans_eq
      (congrArg nhds (Real.zero_rpow hα.ne'))
  have h2 : Tendsto (fun ρ : ℝ ↦ ρ * (1 + α - β) - (1 - β)) (𝓝[<] 1)
      (𝓝 (1 * (1 + α - β) - (1 - β))) :=
    ((tendsto_id.mul tendsto_const_nhds).sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun ρ : ℝ ↦ α * ρ * ((2 - β) * ρ - (1 - β))) (𝓝[<] 1)
      (𝓝 (α * 1 * ((2 - β) * 1 - (1 - β)))) :=
    (((tendsto_const_nhds.mul tendsto_id).mul
      ((tendsto_const_nhds.mul tendsto_id).sub tendsto_const_nhds))).mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun ρ : ℝ ↦ (1 - ρ) * Real.log (1 - ρ)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_mul_log_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one
  have h5 : Tendsto (fun ρ : ℝ ↦ α * (1 - β) * ((1 - ρ) * Real.log (1 - ρ))) (𝓝[<] 1) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h4
  refine (((h1.mul h2).add h3).sub h5).congr' ?_ |>.trans_eq (congrArg nhds (by ring))
  filter_upwards with ρ
  ring

private lemma exists_neg_funcJ_near_one {α β : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ b ∈ Set.Ioo (1 / 2 : ℝ) 1, funcJ α β b < 0 := by
  let M : ℝ := 2 / α ^ 2 + 12
  have hlog := (Real.tendsto_log_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one).eventually
    (Iio_mem_atBot (-M))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlog
  obtain ⟨ε, hε, hε_spec⟩ := hlog
  set b : ℝ := max (7 / 8) (1 - ε / 2)
  have hb78 : 7 / 8 ≤ b := le_max_left _ _
  have hb0 : 1 / 2 < b := lt_of_lt_of_le (by norm_num) hb78
  have hb1 : b < 1 := max_lt (by norm_num) (by linarith)
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hdist : dist b 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb1), neg_sub]
    linarith [le_max_right (7 / 8 : ℝ) (1 - ε / 2)]
  have hlogb : Real.log (1 - b) < -M := hε_spec hdist hb1
  have hrpow_nonneg : 0 ≤ (1 - b) ^ (1 + α) := Real.rpow_nonneg h1b.le _
  have hrpow_le : (1 - b) ^ (1 + α) ≤ 1 := Real.rpow_le_one h1b.le (by linarith) (by linarith)
  have hterm1 : (1 - (1 - b) ^ (1 + α)) * ((1 + α) * (1 - β - b) + β * b) ≤ 1 + α := by
    have hfac1 : 0 ≤ 1 - (1 - b) ^ (1 + α) := by linarith
    have hfac2 : (1 + α) * (1 - β - b) + β * b ≤ 1 + α := by
      have hid : (1 + α) * (1 - β - b) + β * b = (1 + α) * (1 - b) - β * (1 + α - b) := by ring
      rw [hid]
      nlinarith
    nlinarith
  have hlin_ge : 1 / 2 ≤ (3 - β) * b - (2 - β) := by nlinarith
  have hpoly_le : -(2 - β) * b + (2 - β / 2) * b ^ 2 ≤ 4 := by nlinarith [sq_nonneg b]
  have hbrack : ((3 - β) * b - (2 - β)) * Real.log (1 - b) - (2 - β) * b + (2 - β / 2) * b ^ 2 <
      -M / 2 + 4 := by
    nlinarith [Real.log_neg h1b (by linarith)]
  have hpref_ge : α ^ 2 * (1 + α) ≤ α * (1 + α) * (1 + α - b) := by
    have : 0 < α * (1 + α) := by positivity
    nlinarith
  refine ⟨b, ⟨hb0, hb1⟩, ?_⟩
  unfold funcJ
  have hα3 : 0 < α ^ 2 * (1 + α) := by positivity
  have hM_half : -M / 2 + 4 = -(1 / α ^ 2 + 2) := by dsimp [M]; ring
  rw [hM_half] at hbrack
  have hpos_inv : 0 < 1 / α ^ 2 := by positivity
  have hbrack_lt0 :
      ((3 - β) * b - (2 - β)) * Real.log (1 - b) - (2 - β) * b + (2 - β / 2) * b ^ 2 < 0 := by
    linarith
  have h1 : α * (1 + α) * (1 + α - b) *
      (((3 - β) * b - (2 - β)) * Real.log (1 - b) - (2 - β) * b + (2 - β / 2) * b ^ 2) ≤
      (α ^ 2 * (1 + α)) *
      (((3 - β) * b - (2 - β)) * Real.log (1 - b) - (2 - β) * b + (2 - β / 2) * b ^ 2) :=
    mul_le_mul_of_nonpos_right hpref_ge hbrack_lt0.le
  have h2 : (α ^ 2 * (1 + α)) *
      (((3 - β) * b - (2 - β)) * Real.log (1 - b) - (2 - β) * b + (2 - β / 2) * b ^ 2) <
      (α ^ 2 * (1 + α)) * (-(1 / α ^ 2 + 2)) :=
    mul_lt_mul_of_pos_left hbrack hα3
  have h3 : (α ^ 2 * (1 + α)) * (-(1 / α ^ 2 + 2)) = -(1 + α) - 2 * (α ^ 2 * (1 + α)) := by
    field_simp [hα.ne']
    ring
  linarith

private lemma exists_neg_funcK_near_one {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ b ∈ Set.Ioo (1 / 2 : ℝ) 1, funcK α β b < 0 := by
  let M : ℝ := (2 + |β|) / α + 2
  have hlog := (Real.tendsto_log_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one).eventually
    (Iio_mem_atBot (-M))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlog
  obtain ⟨ε, hε, hε_spec⟩ := hlog
  set b : ℝ := max (3 / 4) (1 - ε / 2)
  have hb0 : 1 / 2 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb1 : b < 1 := max_lt (by norm_num) (by linarith)
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hdist : dist b 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb1), neg_sub]
    linarith [le_max_right (3 / 4 : ℝ) (1 - ε / 2)]
  have hlogb : Real.log (1 - b) < -M := hε_spec hdist hb1
  have hrpow_le : (1 - b) ^ α ≤ 1 := Real.rpow_le_one h1b.le (by linarith) hα.le
  have hM_eq : α * ((2 + |β|) / α) = 2 + |β| := mul_div_cancel₀ _ hα.ne'
  refine ⟨b, ⟨hb0, hb1⟩, ?_⟩
  unfold funcK
  dsimp [M] at hlogb
  nlinarith [neg_abs_le β]

private lemma exists_pos_funcJ_near_zero {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Ioo 0 δ, 0 < funcJ α β ρ := by
  have hlead : 0 < (1 + α) ^ 2 * (1 - β) := by positivity
  have hsub : HasDerivAt (fun ρ : ℝ ↦ 1 - ρ) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_sub 1
  have h10 : (1 - (0 : ℝ)) ≠ 0 := by norm_num
  have hd_rpow : HasDerivAt (fun ρ : ℝ ↦ (1 - ρ) ^ (1 + α)) (-(1 + α)) 0 := by
    refine (hsub.rpow_const (Or.inl h10)).congr_deriv ?_
    simp only [sub_zero, Real.one_rpow, mul_one]
    ring
  have hd_log : HasDerivAt (fun ρ : ℝ ↦ Real.log (1 - ρ)) (-1) 0 := by
    refine (hsub.log h10).congr_deriv ?_
    simp only [sub_zero]
    ring
  have hdJ : HasDerivAt (funcJ α β) ((1 + α) ^ 2 * (1 - β)) 0 := by
    unfold funcJ
    have h1 : HasDerivAt (fun ρ : ℝ ↦ 1 - (1 - ρ) ^ (1 + α)) (1 + α) 0 := by
      simpa using hd_rpow.const_sub 1
    have h2 : HasDerivAt (fun ρ : ℝ ↦ (1 + α) * (1 - β - ρ) + β * ρ) (-(1 + α) + β) 0 := by
      refine (((hasDerivAt_id' (0 : ℝ)).const_sub (1 - β)).const_mul (1 + α)).add
        ((hasDerivAt_id' (0 : ℝ)).const_mul β) |>.congr_deriv (by ring)
    have h3 : HasDerivAt (fun ρ : ℝ ↦ α * (1 + α) * (1 + α - ρ)) (-(α * (1 + α))) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_sub (1 + α)).const_mul (α * (1 + α))
    have h4 : HasDerivAt (fun ρ : ℝ ↦
        ((3 - β) * ρ - (2 - β)) * Real.log (1 - ρ) - (2 - β) * ρ + (2 - β / 2) * ρ ^ 2) 0 0 := by
      have ha : HasDerivAt (fun ρ : ℝ ↦ (3 - β) * ρ - (2 - β)) (3 - β) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (3 - β)).sub_const (2 - β)
      have hb : HasDerivAt (fun ρ : ℝ ↦ (2 - β) * ρ) (2 - β) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 - β)
      have hc : HasDerivAt (fun ρ : ℝ ↦ (2 - β / 2) * ρ ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 - β / 2))
      exact (((ha.mul hd_log).sub hb).add hc).congr_deriv (by simp [Real.log_one])
    refine ((h1.mul h2).add (h3.mul h4)).congr_deriv ?_
    simp only [sub_zero, Real.one_rpow, mul_zero, add_zero, Real.log_one, sub_self, zero_mul]
    ring
  have hev := (hasDerivAt_iff_tendsto_slope.mp hdJ).eventually (Ioi_mem_nhds hlead)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hε_spec⟩ := hev
  let δ := min (ε / 2) (1 / 2)
  refine ⟨δ, ⟨lt_min (half_pos hε) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun ρ hρ ↦ ?_⟩
  have hρ_dist : dist ρ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ.1]
    linarith [hρ.2, min_le_left (ε / 2) (1 / 2)]
  have hsl := hε_spec hρ_dist hρ.1.ne'
  rw [slope_def_field, funcJ_zero, sub_zero, sub_zero, lt_div_iff₀ hρ.1, zero_mul] at hsl
  exact hsl

/-- Properties of `radiusConvex α β` for `0 < α` and `β < 1`: it lies in `(0, 1)`, is a root of
`funcI α β`, is the least positive root in `[0, 1)`, and `funcI α β ρ < 0` on
`(0, radiusConvex α β)`. -/
theorem radiusConvex_spec {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    radiusConvex α β ∈ Set.Ioo (0 : ℝ) 1 ∧
      funcI α β (radiusConvex α β) = 0 ∧
      (∀ ρ ∈ Set.Ioo 0 (radiusConvex α β), funcI α β ρ < 0) := by
  let S := {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧ funcI α β ρ = 0}
  have hev_hi := (tendsto_funcI_nhdsLT_one hα β).eventually (Ioi_mem_nhds hα)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_hi
  obtain ⟨ε, hε, hε_spec⟩ := hev_hi
  set b : ℝ := max (1 / 2) (1 - ε / 2)
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb1 : b < 1 := max_lt (by norm_num) (by linarith)
  have hfb : 0 < funcI α β b := by
    have hdist : dist b 1 < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb1), neg_sub]
      linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]
    exact hε_spec hdist hb1
  have h0_neg : funcI α β 0 < 0 := by rw [funcI_zero]; linarith
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc hb0.le
    ((continuousOn_funcI α β).mono (Set.Icc_subset_Ico_right hb1)) ⟨h0_neg.le, hfb.le⟩
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀_mem.1 with rfl | h
    · linarith
    · exact h
  have hS_ne : S.Nonempty := ⟨r₀, ⟨hr₀_pos, hr₀_mem.2.trans_lt hb1⟩, hr₀_eq⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1.le⟩
  have hρ_le_r₀ : radiusConvex α β ≤ r₀ :=
    csInf_le hS_bdd ⟨⟨hr₀_pos, hr₀_mem.2.trans_lt hb1⟩, hr₀_eq⟩
  have hρ_lt_one : radiusConvex α β < 1 := hρ_le_r₀.trans_lt (hr₀_mem.2.trans_lt hb1)
  have hρ_nonneg : 0 ≤ radiusConvex α β := le_csInf hS_ne fun _ h ↦ h.1.1.le
  have hmem_cl : radiusConvex α β ∈ closure S := csInf_mem_closure hS_ne hS_bdd
  have hcont_at : ContinuousWithinAt (funcI α β) (Set.Ico 0 1) (radiusConvex α β) :=
    continuousOn_funcI α β _ ⟨hρ_nonneg, hρ_lt_one⟩
  have hS_sub : S ⊆ Set.Ico 0 1 := fun _ h ↦ ⟨h.1.1.le, h.1.2⟩
  have hlim0 : funcI α β (radiusConvex α β) = 0 := by
    have h1 : Tendsto (funcI α β) (𝓝[S] (radiusConvex α β)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hx ↦ hx.2.symm)
    have h2 : Tendsto (funcI α β) (𝓝[S] (radiusConvex α β))
        (𝓝 (funcI α β (radiusConvex α β))) := hcont_at.mono hS_sub
    have : (𝓝[S] (radiusConvex α β)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    exact tendsto_nhds_unique h2 h1
  have hρ_pos : 0 < radiusConvex α β := by
    rcases eq_or_lt_of_le hρ_nonneg with h0 | hpos
    · rw [← h0, funcI_zero] at hlim0; linarith
    · exact hpos
  refine ⟨⟨hρ_pos, hρ_lt_one⟩, hlim0, fun ρ hρ ↦ ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hρ.1.le
    ((continuousOn_funcI α β).mono (Set.Icc_subset_Ico_right (hρ.2.trans hρ_lt_one)))
    ⟨h0_neg.le, hge⟩
  have hr₁_pos : 0 < r₁ := by
    rcases eq_or_lt_of_le hr₁_mem.1 with rfl | h
    · linarith
    · exact h
  have hr₁_in : r₁ ∈ S := ⟨⟨hr₁_pos, hr₁_mem.2.trans_lt (hρ.2.trans hρ_lt_one)⟩, hr₁_eq⟩
  exact (csInf_le hS_bdd hr₁_in).not_gt (hr₁_mem.2.trans_lt hρ.2)

/-- Properties of `radiusStarlike α β` for `0 < α` and `β ∈ [0, 1)`: it lies in `(0, 1)`, is a
root of `funcJ α β`, is the least positive root in `[0, 1)`, and `0 < funcJ α β ρ` on
`(0, radiusStarlike α β)`. -/
theorem radiusStarlike_spec {α β : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    radiusStarlike α β ∈ Set.Ioo (0 : ℝ) 1 ∧
      funcJ α β (radiusStarlike α β) = 0 ∧
      (∀ ρ ∈ Set.Ioo 0 (radiusStarlike α β), 0 < funcJ α β ρ) := by
  let S := {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧ funcJ α β ρ = 0}
  obtain ⟨δ₀, hδ₀_mem, hδ₀_pos⟩ := exists_pos_funcJ_near_zero hα hβ1
  let δ := min δ₀ (1 / 2)
  have hδ_pos : ∀ ρ ∈ Set.Ioo 0 δ, 0 < funcJ α β ρ :=
    fun ρ hρ ↦ hδ₀_pos ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
  have hδ0 : 0 < δ := lt_min hδ₀_mem.1 (by norm_num)
  let a := δ / 2
  have ha0 : 0 < a := half_pos hδ0
  have ha12 : a < 1 / 2 := (half_lt_self hδ0).trans_le (min_le_right _ _)
  have hfa : 0 < funcJ α β a := hδ_pos a ⟨ha0, half_lt_self hδ0⟩
  obtain ⟨b, hb_mem, hfb⟩ := exists_neg_funcJ_near_one hα hβ0 hβ1
  have hab : a < b := ha12.trans hb_mem.1
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc' hab.le
    ((continuousOn_funcJ α β).mono (fun x hx ↦ ⟨ha0.le.trans hx.1, hx.2.trans_lt hb_mem.2⟩))
    ⟨hfb.le, hfa.le⟩
  have hS_ne : S.Nonempty := ⟨r₀, ⟨ha0.trans_le hr₀_mem.1, hr₀_mem.2.trans_lt hb_mem.2⟩, hr₀_eq⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1.le⟩
  have hρ_le_r₀ : radiusStarlike α β ≤ r₀ :=
    csInf_le hS_bdd ⟨⟨ha0.trans_le hr₀_mem.1, hr₀_mem.2.trans_lt hb_mem.2⟩, hr₀_eq⟩
  have hρ_lt_one : radiusStarlike α β < 1 := hρ_le_r₀.trans_lt (hr₀_mem.2.trans_lt hb_mem.2)
  have hρ_lower : δ ≤ radiusStarlike α β := by
    refine le_csInf hS_ne fun r hr ↦ ?_
    by_contra hlt
    push Not at hlt
    exact (hδ_pos r ⟨hr.1.1, hlt⟩).ne' hr.2
  have hρ_pos : 0 < radiusStarlike α β := hδ0.trans_le hρ_lower
  have hmem_cl : radiusStarlike α β ∈ closure S := csInf_mem_closure hS_ne hS_bdd
  have hcont_at : ContinuousWithinAt (funcJ α β) (Set.Ico 0 1) (radiusStarlike α β) :=
    continuousOn_funcJ α β _ ⟨hρ_pos.le, hρ_lt_one⟩
  have hS_sub : S ⊆ Set.Ico 0 1 := fun _ h ↦ ⟨h.1.1.le, h.1.2⟩
  have hlim0 : funcJ α β (radiusStarlike α β) = 0 := by
    have h1 : Tendsto (funcJ α β) (𝓝[S] (radiusStarlike α β)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hx ↦ hx.2.symm)
    have h2 : Tendsto (funcJ α β) (𝓝[S] (radiusStarlike α β))
        (𝓝 (funcJ α β (radiusStarlike α β))) := hcont_at.mono hS_sub
    have : (𝓝[S] (radiusStarlike α β)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    exact tendsto_nhds_unique h2 h1
  refine ⟨⟨hρ_pos, hρ_lt_one⟩, hlim0, fun ρ hρ ↦ ?_⟩
  by_contra hle
  push Not at hle
  let c := min (ρ / 2) (δ / 2)
  have hc0 : 0 < c := lt_min (half_pos hρ.1) (half_pos hδ0)
  have hcρ : c ≤ ρ := (min_le_left _ _).trans (half_lt_self hρ.1).le
  have hfc : 0 < funcJ α β c := hδ_pos c ⟨hc0, (min_le_right _ _).trans_lt (half_lt_self hδ0)⟩
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc' hcρ
    ((continuousOn_funcJ α β).mono
      (fun x hx ↦ ⟨hc0.le.trans hx.1, hx.2.trans_lt (hρ.2.trans hρ_lt_one)⟩))
    ⟨hle, hfc.le⟩
  have hr₁_in : r₁ ∈ S :=
    ⟨⟨hc0.trans_le hr₁_mem.1, hr₁_mem.2.trans_lt (hρ.2.trans hρ_lt_one)⟩, hr₁_eq⟩
  exact (csInf_le hS_bdd hr₁_in).not_gt (hr₁_mem.2.trans_lt hρ.2)

/-- Properties of `radiusCloseToConvex α β` for `0 < α` and `β < 1`: it lies in `(0, 1)`, is a
root of `funcK α β`, is the least positive root in `[0, 1)`, and `0 < funcK α β ρ` on
`[0, radiusCloseToConvex α β)`. -/
theorem radiusCloseToConvex_spec {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    radiusCloseToConvex α β ∈ Set.Ioo (0 : ℝ) 1 ∧
      funcK α β (radiusCloseToConvex α β) = 0 ∧
      (∀ ρ ∈ Set.Ico 0 (radiusCloseToConvex α β), 0 < funcK α β ρ) := by
  let S := {ρ : ℝ | ρ ∈ Set.Ioo 0 1 ∧ funcK α β ρ = 0}
  have h0_pos : 0 < funcK α β 0 := by rw [funcK_zero]; linarith
  obtain ⟨b, hb_mem, hfb⟩ := exists_neg_funcK_near_one hα β
  have hb0 : 0 < b := lt_trans (by norm_num) hb_mem.1
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc' hb0.le
    ((continuousOn_funcK α β).mono (Set.Icc_subset_Ico_right hb_mem.2)) ⟨hfb.le, h0_pos.le⟩
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀_mem.1 with rfl | h
    · linarith
    · exact h
  have hS_ne : S.Nonempty := ⟨r₀, ⟨hr₀_pos, hr₀_mem.2.trans_lt hb_mem.2⟩, hr₀_eq⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1.le⟩
  have hρ_le_r₀ : radiusCloseToConvex α β ≤ r₀ :=
    csInf_le hS_bdd ⟨⟨hr₀_pos, hr₀_mem.2.trans_lt hb_mem.2⟩, hr₀_eq⟩
  have hρ_lt_one : radiusCloseToConvex α β < 1 := hρ_le_r₀.trans_lt (hr₀_mem.2.trans_lt hb_mem.2)
  have hρ_nonneg : 0 ≤ radiusCloseToConvex α β := le_csInf hS_ne fun _ h ↦ h.1.1.le
  have hmem_cl : radiusCloseToConvex α β ∈ closure S := csInf_mem_closure hS_ne hS_bdd
  have hcont_at : ContinuousWithinAt (funcK α β) (Set.Ico 0 1) (radiusCloseToConvex α β) :=
    continuousOn_funcK α β _ ⟨hρ_nonneg, hρ_lt_one⟩
  have hS_sub : S ⊆ Set.Ico 0 1 := fun _ h ↦ ⟨h.1.1.le, h.1.2⟩
  have hlim0 : funcK α β (radiusCloseToConvex α β) = 0 := by
    have h1 : Tendsto (funcK α β) (𝓝[S] (radiusCloseToConvex α β)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hx ↦ hx.2.symm)
    have h2 : Tendsto (funcK α β) (𝓝[S] (radiusCloseToConvex α β))
        (𝓝 (funcK α β (radiusCloseToConvex α β))) := hcont_at.mono hS_sub
    have : (𝓝[S] (radiusCloseToConvex α β)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    exact tendsto_nhds_unique h2 h1
  have hρ_pos : 0 < radiusCloseToConvex α β := by
    rcases eq_or_lt_of_le hρ_nonneg with h0 | hpos
    · rw [← h0, funcK_zero] at hlim0; linarith
    · exact hpos
  refine ⟨⟨hρ_pos, hρ_lt_one⟩, hlim0, fun ρ hρ ↦ ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc' hρ.1
    ((continuousOn_funcK α β).mono (Set.Icc_subset_Ico_right (hρ.2.trans hρ_lt_one)))
    ⟨hle, h0_pos.le⟩
  have hr₁_pos : 0 < r₁ := by
    rcases eq_or_lt_of_le hr₁_mem.1 with rfl | h
    · linarith
    · exact h
  have hr₁_in : r₁ ∈ S := ⟨⟨hr₁_pos, hr₁_mem.2.trans_lt (hρ.2.trans hρ_lt_one)⟩, hr₁_eq⟩
  exact (csInf_le hS_bdd hr₁_in).not_gt (hr₁_mem.2.trans_lt hρ.2)

end Papers.arxiv_2406_13328
