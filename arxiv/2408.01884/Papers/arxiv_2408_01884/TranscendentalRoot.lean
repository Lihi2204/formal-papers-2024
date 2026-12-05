module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Transcendental Roots and Optimal Integral Hardy Constants on Finite Intervals

This module establishes the transcendental root analysis and unified optimal integral Hardy
constants underlying Section 2 of Fritz Gesztesy and Michael M. H. Pang, *Optimal Power-Weighted
Birman--Hardy--Rellich-type Inequalities on Finite Intervals and Annuli* (`arXiv:2408.01884`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.01884».IsTanHardyRoot`, `Papers.«arxiv-2408.01884».tanHardyRoot`,
  `Papers.«arxiv-2408.01884».existsUnique_isTanHardyRoot_iff`,
  `Papers.«arxiv-2408.01884».not_exists_isTanHardyRoot_of_ge`,
  `Papers.«arxiv-2408.01884».not_exists_isTanHardyRoot_three_exp_two`:
  the trigonometric transcendental equation `[2 / (1 - α)] β + tan(β log(b / a)) = 0` on
  `(0, π / log(b / a)) \ {π / (2 log(b / a))}`, its exact existence-and-uniqueness threshold
  `(α - 1) log(b / a) < 2`, and the explicit counterexample at `(α, a, b) = (3, 1, e²)`.
* `Papers.«arxiv-2408.01884».IsTanhHardyRoot`, `Papers.«arxiv-2408.01884».tanhHardyRoot`,
  `Papers.«arxiv-2408.01884».existsUnique_isTanhHardyRoot`:
  the complementary hyperbolic root equation `[2 / (α - 1)] γ - tanh(γ log(b / a)) = 0` on
  `(0, (α - 1) / 2)` for the supercritical regime `2 < (α - 1) log(b / a)`.
* `Papers.«arxiv-2408.01884».optimalIntegralHardyConst`,
  `Papers.«arxiv-2408.01884».optimalIntegralHardyConst_pos`,
  `Papers.«arxiv-2408.01884».optimalIntegralHardyConst_lt_diffConst`:
  the unified optimal integral Hardy constant across all four parameter regimes (`α = 1`,
  subcritical trigonometric, critical logarithmic, supercritical hyperbolic).

## Source correspondence

* Eq. `\lb{1.1}`, `\lb{2.4}`, `\lb{2.21}`, `\lb{2.26}`: `IsTanHardyRoot`, `tanHardyRoot`.

## Formalization Notes

* In `\lb{1.1}`, `\lb{2.4}`, `\lb{2.21}`, and Lemma `\lb{l2.1}`(ii) of `arXiv:2408.01884`, the
  equation `[2 / (1 - α)] β + tan(β log(b / a)) = 0` is stated to possess a unique root in
  `(0, π / log(b / a)) \ {π / (2 log(b / a))}` for all `α ∈ ℝ \ {1}`. In fact, setting
  `t = β log(b / a)` yields `tan(t) / t = 2 / ((α - 1) log(b / a))`, and since `t ↦ tan(t) / t`
  maps `(0, π / 2)` onto `(1, ∞)` and `(π / 2, π)` onto `(-∞, 0)`, a root exists (and is unique)
  if and only if `(α - 1) log(b / a) < 2`. For `α = 3, a = 1, b = e²`, no root exists
  (`not_exists_isTanHardyRoot_three_exp_two`). When `(α - 1) log(b / a) = 2`, the optimal
  constant is `(1 - α)² / 4` with logarithmic extremal; when `(α - 1) log(b / a) > 2`, the
  trigonometric root transitions to the hyperbolic root `tanhHardyRoot` with constant
  `(1 - α)² / 4 - γ²`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2408_01884

/-! ### Private analytic helpers -/

private lemma cos_ne_zero_of_mem_Ioo_pi {t : ℝ} (ht : t ∈ Ioo 0 Real.pi)
    (ht_ne : t ≠ Real.pi / 2) : Real.cos t ≠ 0 := by
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], hlt⟩).ne'
  · have hcos : Real.cos t < 0 := by
      rw [← neg_pos, ← Real.cos_sub_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [ht.2]⟩
    exact hcos.ne

private lemma existsUnique_of_strictMonoOn_Ioo {f : ℝ → ℝ} {a b c t₁ t₂ : ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hcont : ContinuousOn f (Ioo a b))
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) (h1 : f t₁ < c) (h2 : c < f t₂) :
    ∃! t, t ∈ Ioo a b ∧ f t = c := by
  have hle : t₁ ≤ t₂ := by
    by_contra h; push Not at h; linarith [hmono ht₂ ht₁ h]
  have hsub : Icc t₁ t₂ ⊆ Ioo a b := fun t ht ↦
    ⟨lt_of_lt_of_le ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hle (hcont.mono hsub) ⟨h1.le, h2.le⟩
  exact ⟨t, ⟨hsub ht_mem, ht_eq⟩, fun s ⟨hs, hseq⟩ ↦
    hmono.injOn hs (hsub ht_mem) (hseq.trans ht_eq.symm)⟩

private lemma hasDerivAt_tan_div_id {t : ℝ} (ht : 0 < t) (hcos : Real.cos t ≠ 0) :
    HasDerivAt (fun x ↦ Real.tan x / x)
      ((2 * t - Real.sin (2 * t)) / (2 * t ^ 2 * Real.cos t ^ 2)) t := by
  have h1 : HasDerivAt (fun x ↦ Real.tan x / x)
      ((1 / Real.cos t ^ 2 * t - Real.tan t * 1) / t ^ 2) t :=
    (Real.hasDerivAt_tan hcos).div (hasDerivAt_id t) ht.ne'
  convert h1 using 1
  rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
  field_simp [ht.ne', hcos]

private lemma continuousOn_tan_div_id_Ioo {a b : ℝ} (ha : 0 ≤ a)
    (hcos : ∀ t ∈ Ioo a b, Real.cos t ≠ 0) :
    ContinuousOn (fun t ↦ Real.tan t / t) (Ioo a b) :=
  (Real.continuousOn_tan.mono hcos).div continuousOn_id
    (fun _ ht ↦ (lt_of_le_of_lt ha ht.1).ne')

private lemma strictMonoOn_tan_div_id_Ioo {a b : ℝ} (ha : 0 ≤ a)
    (hcos : ∀ t ∈ Ioo a b, Real.cos t ≠ 0) :
    StrictMonoOn (fun t ↦ Real.tan t / t) (Ioo a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo a b) (continuousOn_tan_div_id_Ioo ha hcos) ?_
  intro t ht
  rw [interior_Ioo] at ht
  have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
  rw [(hasDerivAt_tan_div_id ht0 (hcos t ht)).deriv]
  refine div_pos ?_ (mul_pos (mul_pos two_pos (sq_pos_of_pos ht0)) (sq_pos_of_ne_zero (hcos t ht)))
  linarith [Real.sin_lt (show 0 < 2 * t by linarith)]

private lemma existsUnique_tan_div_id_left {c : ℝ} (hc : 1 < c) :
    ∃! t, t ∈ Ioo 0 (Real.pi / 2) ∧ Real.tan t / t = c := by
  have hcos : ∀ t ∈ Ioo 0 (Real.pi / 2), Real.cos t ≠ 0 := fun t ht ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩).ne'
  have h0 : Tendsto (fun t : ℝ ↦ Real.tan t / t) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_tan_div_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hpi2 : Tendsto (fun t : ℝ ↦ Real.tan t / t) (𝓝[<] (Real.pi / 2)) atTop := by
    simpa only [div_eq_mul_inv] using Filter.Tendsto.atTop_mul_pos (inv_pos.mpr (by positivity))
      Real.tendsto_tan_pi_div_two
      ((continuousAt_inv₀ (by positivity)).tendsto.mono_left nhdsWithin_le_nhds)
  have hpos : (0 : ℝ) < Real.pi / 2 := by positivity
  obtain ⟨t₁, ht₁, h1⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hpos)
    (h0.eventually (gt_mem_nhds hc))).exists
  obtain ⟨t₂, ht₂, h2⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hpos)
    (hpi2.eventually_gt_atTop c)).exists
  exact existsUnique_of_strictMonoOn_Ioo
    (strictMonoOn_tan_div_id_Ioo le_rfl hcos)
    (continuousOn_tan_div_id_Ioo le_rfl hcos) ht₁ ht₂ h1 h2

private lemma existsUnique_tan_div_id_right {c : ℝ} (hc : c < 0) :
    ∃! t, t ∈ Ioo (Real.pi / 2) Real.pi ∧ Real.tan t / t = c := by
  have hpi : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hcos : ∀ t ∈ Ioo (Real.pi / 2) Real.pi, Real.cos t ≠ 0 := fun t ht ↦
    cos_ne_zero_of_mem_Ioo_pi ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩ ht.1.ne'
  have hshift : Tendsto (fun t : ℝ ↦ t - Real.pi) (𝓝[>] (Real.pi / 2)) (𝓝[>] (-(Real.pi / 2))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun t : ℝ ↦ t - Real.pi) (Real.pi / 2) :=
        continuousAt_id.sub continuousAt_const
      convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2; ring
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change -(Real.pi / 2) < t - Real.pi; linarith [mem_Ioi.mp ht]
  have hbot : Tendsto (fun t : ℝ ↦ Real.tan t / t) (𝓝[>] (Real.pi / 2)) atBot := by
    have htan : Tendsto Real.tan (𝓝[>] (Real.pi / 2)) atBot :=
      (Real.tendsto_tan_neg_pi_div_two.comp hshift).congr fun t ↦ by simp [Real.tan_sub_pi]
    simpa only [div_eq_mul_inv] using Filter.Tendsto.atBot_mul_pos (inv_pos.mpr (by positivity))
      htan ((continuousAt_inv₀ (by positivity)).tendsto.mono_left nhdsWithin_le_nhds)
  have htop : Tendsto (fun t : ℝ ↦ Real.tan t / t) (𝓝[<] Real.pi) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ Real.tan t / t) Real.pi :=
      (Real.continuousAt_tan.mpr (by simp)).div continuousAt_id Real.pi_ne_zero
    simpa [Real.tan_pi] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t₁, ht₁, h1⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hpi)
    (hbot.eventually_lt_atBot c)).exists
  obtain ⟨t₂, ht₂, h2⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hpi)
    (htop.eventually (lt_mem_nhds hc))).exists
  exact existsUnique_of_strictMonoOn_Ioo
    (strictMonoOn_tan_div_id_Ioo (by positivity) hcos)
    (continuousOn_tan_div_id_Ioo (by positivity) hcos) ht₁ ht₂ h1 h2

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh
  have hfn : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm
  rw [hfn] at h
  convert h using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh]; linarith

private lemma continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanh x).continuousAt

private lemma strictMono_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_tanh x).deriv]
    exact div_pos one_pos (sq_pos_of_pos (Real.cosh_pos x))

private lemma tanh_lt_self {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  have hmono : StrictMonoOn (fun t ↦ t - Real.tanh t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_id.sub continuous_tanh).continuousOn fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    have hd : HasDerivAt (fun s ↦ s - Real.tanh s) (1 - 1 / Real.cosh t ^ 2) t :=
      (hasDerivAt_id t).sub (hasDerivAt_tanh t)
    rw [hd.deriv, sub_pos, div_lt_one (sq_pos_of_pos (Real.cosh_pos t))]
    nlinarith [Real.one_lt_cosh.mpr ht.ne']
  have h := hmono self_mem_Ici hx.le hx
  simpa [Real.tanh_zero] using h

private lemma existsUnique_tanh_div_id {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃! u, 0 < u ∧ Real.tanh u / u = c := by
  have hcont : ContinuousOn (fun u ↦ Real.tanh u / u) (Ioi 0) :=
    continuous_tanh.continuousOn.div continuousOn_id (fun u hu ↦ (mem_Ioi.mp hu).ne')
  have hanti : StrictAntiOn (fun u ↦ Real.tanh u / u) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun u hu ↦ ?_
    rw [interior_Ioi, mem_Ioi] at hu
    have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hd : HasDerivAt (fun x ↦ Real.tanh x / x)
        ((1 / Real.cosh u ^ 2 * u - Real.tanh u * 1) / u ^ 2) u :=
      (hasDerivAt_tanh u).div (hasDerivAt_id u) hu.ne'
    rw [hd.deriv, Real.tanh_eq_sinh_div_cosh]
    have hrew : (1 / Real.cosh u ^ 2 * u - Real.sinh u / Real.cosh u * 1) / u ^ 2 =
        (2 * u - Real.sinh (2 * u)) / (2 * u ^ 2 * Real.cosh u ^ 2) := by
      rw [Real.sinh_two_mul]; field_simp [hu.ne', hcosh]
    rw [hrew]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    linarith [Real.self_lt_sinh_iff.mpr (show 0 < 2 * u by linarith)]
  have h0 : Tendsto (fun u : ℝ ↦ Real.tanh u / u) (𝓝[>] 0) (𝓝 1) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp (by simpa using hasDerivAt_tanh 0)
    have hne : Tendsto (fun u : ℝ ↦ Real.tanh u / u) (𝓝[≠] 0) (𝓝 1) :=
      hslope.congr fun u ↦ by simp [slope_def_field]
    exact hne.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ c < Real.tanh u / u := by
    filter_upwards [self_mem_nhdsWithin, h0.eventually (lt_mem_nhds hc1)] with u hu1 hu2
    exact ⟨mem_Ioi.mp hu1, hu2⟩
  obtain ⟨u₁, hu₁', hgt₁⟩ := hev.exists
  let u₂ : ℝ := 1 / c
  have hu₂ : 0 < u₂ := div_pos one_pos hc0
  have hlt₂ : Real.tanh u₂ / u₂ < c :=
    calc Real.tanh u₂ / u₂ < 1 / u₂ := div_lt_div_of_pos_right (Real.tanh_lt_one u₂) hu₂
      _ = c := by simp [u₂]
  have hle : u₁ ≤ u₂ := by
    by_contra h; push Not at h; linarith [hanti hu₂ hu₁' h]
  have hsub : Icc u₁ u₂ ⊆ Ioi 0 := fun u hu ↦ lt_of_lt_of_le hu₁' hu.1
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hle (hcont.mono hsub) ⟨hlt₂.le, hgt₁.le⟩
  exact ⟨u, ⟨hsub hu_mem, hu_eq⟩, fun v ⟨hv, hveq⟩ ↦
    hanti.injOn hv (hsub hu_mem) (hveq.trans hu_eq.symm)⟩

private lemma hasDerivAt_cos_mul (C u : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (C * x)) (-C * Real.sin (C * u)) u := by
  have h : HasDerivAt (fun x ↦ Real.cos (C * x)) (-Real.sin (C * u) * (C * 1)) u :=
    (Real.hasDerivAt_cos (C * u)).comp u ((hasDerivAt_id u).const_mul C)
  convert h using 1; ring

private lemma hasDerivAt_sin_mul (C u : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (C * x)) (C * Real.cos (C * u)) u := by
  have h : HasDerivAt (fun x ↦ Real.sin (C * x)) (Real.cos (C * u) * (C * 1)) u :=
    (Real.hasDerivAt_sin (C * u)).comp u ((hasDerivAt_id u).const_mul C)
  convert h using 1; ring

private lemma hasDerivAt_cosh_mul (γ u : ℝ) :
    HasDerivAt (fun x ↦ Real.cosh (γ * x)) (γ * Real.sinh (γ * u)) u := by
  have h : HasDerivAt (fun x ↦ Real.cosh (γ * x)) (Real.sinh (γ * u) * (γ * 1)) u :=
    (Real.hasDerivAt_cosh (γ * u)).comp u ((hasDerivAt_id u).const_mul γ)
  convert h using 1; ring

private lemma hasDerivAt_sinh_mul (γ u : ℝ) :
    HasDerivAt (fun x ↦ Real.sinh (γ * x)) (γ * Real.cosh (γ * u)) u := by
  have h : HasDerivAt (fun x ↦ Real.sinh (γ * x)) (Real.cosh (γ * u) * (γ * 1)) u :=
    (Real.hasDerivAt_sinh (γ * u)).comp u ((hasDerivAt_id u).const_mul γ)
  convert h using 1; ring

private lemma continuousOn_rpow_mul_comp_log {r a b : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hg : Continuous g) :
    ContinuousOn (fun x ↦ x ^ r * g (Real.log x)) (Icc a b) :=
  ContinuousOn.mul
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (lt_of_lt_of_le ha hx.1).ne')
    (hg.comp_continuousOn (Real.continuousOn_log.mono fun _ hx ↦ (lt_of_lt_of_le ha hx.1).ne'))

/-! ### Part 1: Trigonometric transcendental root predicate -/

/-- The trigonometric transcendental root condition for the power-weighted integral Hardy
inequality on `(a, b)`: `β ∈ (0, π / log(b / a)) \ {π / (2 log(b / a))}` and
`(2 / (1 - α)) * β + tan(β * log(b / a)) = 0`. -/
def IsTanHardyRoot (α a b β : ℝ) : Prop :=
  β ∈ Ioo 0 (Real.pi / Real.log (b / a)) ∧
  β ≠ Real.pi / (2 * Real.log (b / a)) ∧
  (2 / (1 - α)) * β + Real.tan (β * Real.log (b / a)) = 0

/-- Definitional unfolding of `IsTanHardyRoot`. -/
theorem isTanHardyRoot_def (α a b β : ℝ) :
    IsTanHardyRoot α a b β =
      (β ∈ Ioo 0 (Real.pi / Real.log (b / a)) ∧
       β ≠ Real.pi / (2 * Real.log (b / a)) ∧
       (2 / (1 - α)) * β + Real.tan (β * Real.log (b / a)) = 0) :=
  rfl

/-- Logical equivalence unfolding `IsTanHardyRoot`. -/
theorem isTanHardyRoot_iff {α a b β : ℝ} :
    IsTanHardyRoot α a b β ↔
      β ∈ Ioo 0 (Real.pi / Real.log (b / a)) ∧
      β ≠ Real.pi / (2 * Real.log (b / a)) ∧
      (2 / (1 - α)) * β + Real.tan (β * Real.log (b / a)) = 0 :=
  Iff.rfl

/-- Scale invariance of `IsTanHardyRoot`: `(a, b)` reduces to `(1, b / a)`. -/
theorem isTanHardyRoot_div_one_iff (α a b β : ℝ) :
    IsTanHardyRoot α a b β ↔ IsTanHardyRoot α 1 (b / a) β := by
  simp [IsTanHardyRoot]

private lemma isTanHardyRoot_iff_tan_div {α a b β : ℝ} (ha : 0 < a) (hab : a < b) (hα : α ≠ 1) :
    IsTanHardyRoot α a b β ↔
      β * Real.log (b / a) ∈ Ioo 0 Real.pi ∧
      β * Real.log (b / a) ≠ Real.pi / 2 ∧
      Real.tan (β * Real.log (b / a)) / (β * Real.log (b / a)) =
        2 / ((α - 1) * Real.log (b / a)) := by
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  rw [isTanHardyRoot_iff, mem_Ioo, mem_Ioo]
  constructor
  · rintro ⟨⟨hβ0, hβpi⟩, hβhalf, heq⟩
    have ht0 : 0 < β * Real.log (b / a) := mul_pos hβ0 hL
    refine ⟨⟨ht0, (lt_div_iff₀ hL).mp hβpi⟩, ?_, ?_⟩
    · intro h; apply hβhalf; rw [eq_div_iff (by positivity : 2 * Real.log (b / a) ≠ 0)]; linarith
    · rw [div_eq_iff ht0.ne', show Real.tan (β * Real.log (b / a)) = -(2 / (1 - α)) * β by linarith]
      field_simp [hL.ne', h1α, hα1]; ring
  · rintro ⟨⟨ht0, htpi⟩, hthalf, hdiv⟩
    refine ⟨⟨pos_of_mul_pos_left ht0 hL.le, (lt_div_iff₀ hL).mpr htpi⟩, ?_, ?_⟩
    · intro h; apply hthalf; rw [h]; field_simp [hL.ne']
    · rw [(div_eq_iff ht0.ne').mp hdiv]; field_simp [hL.ne', h1α, hα1]; ring

/-- For `1 < α`, any solution `β` of `IsTanHardyRoot α a b` lies strictly below
`π / (2 * log(b / a))`. -/
theorem isTanHardyRoot_lt_half {α a b β : ℝ} (ha : 0 < a) (hab : a < b) (hα : 1 < α)
    (hβ : IsTanHardyRoot α a b β) : β < Real.pi / (2 * Real.log (b / a)) := by
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  obtain ⟨⟨ht0, htpi⟩, hthalf, hdiv⟩ := (isTanHardyRoot_iff_tan_div ha hab hα.ne').mp hβ
  have hpos : 0 < Real.tan (β * Real.log (b / a)) / (β * Real.log (b / a)) := by
    rw [hdiv]; exact div_pos two_pos (mul_pos (sub_pos.mpr hα) hL)
  have hlt : β * Real.log (b / a) < Real.pi / 2 := by
    rcases lt_or_gt_of_ne hthalf with h | h
    · exact h
    · exfalso
      have hcos : Real.cos (β * Real.log (b / a)) < 0 := by
        rw [← neg_pos, ← Real.cos_sub_pi]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have htan : Real.tan (β * Real.log (b / a)) < 0 := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi ht0 htpi) hcos
      linarith [div_neg_of_neg_of_pos htan ht0]
  rw [lt_div_iff₀ (by positivity)]; linarith

/-- For `α < 1`, any solution `β` of `IsTanHardyRoot α a b` lies strictly above
`π / (2 * log(b / a))`. -/
theorem isTanHardyRoot_gt_half {α a b β : ℝ} (ha : 0 < a) (hab : a < b) (hα : α < 1)
    (hβ : IsTanHardyRoot α a b β) : Real.pi / (2 * Real.log (b / a)) < β := by
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  obtain ⟨⟨ht0, _⟩, hthalf, hdiv⟩ := (isTanHardyRoot_iff_tan_div ha hab hα.ne).mp hβ
  have hneg : Real.tan (β * Real.log (b / a)) / (β * Real.log (b / a)) < 0 := by
    rw [hdiv]; exact div_neg_of_pos_of_neg two_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hα) hL)
  have hgt : Real.pi / 2 < β * Real.log (b / a) := by
    rcases lt_or_gt_of_ne hthalf with h | h
    · exfalso
      linarith [div_pos (lt_trans ht0 (Real.lt_tan ht0 h)) ht0]
    · exact h
  rw [div_lt_iff₀ (by positivity)]; linarith

private lemma cond_of_isTanHardyRoot {α a b β : ℝ} (ha : 0 < a) (hab : a < b) (hα : α ≠ 1)
    (hβ : IsTanHardyRoot α a b β) : (α - 1) * Real.log (b / a) < 2 := by
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hL]
  · have hβ_half := isTanHardyRoot_lt_half ha hab hgt hβ
    obtain ⟨⟨ht0, _⟩, _, hdiv⟩ := (isTanHardyRoot_iff_tan_div ha hab hα).mp hβ
    have ht_half : β * Real.log (b / a) < Real.pi / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * Real.log (b / a))).mp hβ_half; linarith
    have h1 : 1 < Real.tan (β * Real.log (b / a)) / (β * Real.log (b / a)) :=
      (one_lt_div ht0).mpr (Real.lt_tan ht0 ht_half)
    rwa [hdiv, one_lt_div (mul_pos (sub_pos.mpr hgt) hL)] at h1

/-- Exact existence-and-uniqueness characterization for `IsTanHardyRoot`: when `0 < a < b` and
`α ≠ 1`, a unique root exists if and only if `(α - 1) * log(b / a) < 2`. -/
theorem existsUnique_isTanHardyRoot_iff {α a b : ℝ} (ha : 0 < a) (hab : a < b) (hα : α ≠ 1) :
    (∃! β, IsTanHardyRoot α a b β) ↔ (α - 1) * Real.log (b / a) < 2 := by
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  refine ⟨fun ⟨_, hβ, _⟩ ↦ cond_of_isTanHardyRoot ha hab hα hβ, fun hcond ↦ ?_⟩
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · have hc : 2 / ((α - 1) * Real.log (b / a)) < 0 :=
      div_neg_of_pos_of_neg two_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hL)
    obtain ⟨t, ⟨ht_mem, ht_eq⟩, ht_uniq⟩ := existsUnique_tan_div_id_right hc
    refine ⟨t / Real.log (b / a), ?_, fun β hβ ↦ ?_⟩
    · dsimp only
      rw [isTanHardyRoot_iff_tan_div ha hab hα, div_mul_cancel₀ _ hL.ne']
      exact ⟨⟨by linarith [Real.pi_pos, ht_mem.1], ht_mem.2⟩, ht_mem.1.ne', ht_eq⟩
    · have hβ_half := isTanHardyRoot_gt_half ha hab hlt hβ
      obtain ⟨⟨_, htpi⟩, _, hdiv⟩ := (isTanHardyRoot_iff_tan_div ha hab hα).mp hβ
      have hgt' := (div_lt_iff₀ (by positivity : 0 < 2 * Real.log (b / a))).mp hβ_half
      exact (eq_div_iff hL.ne').mpr (ht_uniq _ ⟨⟨by linarith, htpi⟩, hdiv⟩)
  · have hc : 1 < 2 / ((α - 1) * Real.log (b / a)) :=
      (one_lt_div (mul_pos (sub_pos.mpr hgt) hL)).mpr hcond
    obtain ⟨t, ⟨ht_mem, ht_eq⟩, ht_uniq⟩ := existsUnique_tan_div_id_left hc
    refine ⟨t / Real.log (b / a), ?_, fun β hβ ↦ ?_⟩
    · dsimp only
      rw [isTanHardyRoot_iff_tan_div ha hab hα, div_mul_cancel₀ _ hL.ne']
      exact ⟨⟨ht_mem.1, by linarith [Real.pi_pos, ht_mem.2]⟩, ht_mem.2.ne, ht_eq⟩
    · have hβ_half := isTanHardyRoot_lt_half ha hab hgt hβ
      obtain ⟨⟨ht0, _⟩, _, hdiv⟩ := (isTanHardyRoot_iff_tan_div ha hab hα).mp hβ
      have hlt' := (lt_div_iff₀ (by positivity : 0 < 2 * Real.log (b / a))).mp hβ_half
      exact (eq_div_iff hL.ne').mpr (ht_uniq _ ⟨⟨ht0, by linarith⟩, hdiv⟩)

/-- Exact existence characterization for `IsTanHardyRoot`: when `0 < a < b` and `α ≠ 1`,
a root exists if and only if `(α - 1) * log(b / a) < 2`. -/
theorem exists_isTanHardyRoot_iff {α a b : ℝ} (ha : 0 < a) (hab : a < b) (hα : α ≠ 1) :
    (∃ β, IsTanHardyRoot α a b β) ↔ (α - 1) * Real.log (b / a) < 2 :=
  ⟨fun ⟨_, hβ⟩ ↦ cond_of_isTanHardyRoot ha hab hα hβ,
    fun hcond ↦ ((existsUnique_isTanHardyRoot_iff ha hab hα).mpr hcond).exists⟩

/-- Existence and uniqueness of the trigonometric Hardy root under the sharp subcritical
condition `(α - 1) * log(b / a) < 2`. -/
theorem existsUnique_isTanHardyRoot {α a b : ℝ} (ha : 0 < a) (hab : a < b) (hα : α ≠ 1)
    (hcond : (α - 1) * Real.log (b / a) < 2) : ∃! β, IsTanHardyRoot α a b β :=
  (existsUnique_isTanHardyRoot_iff ha hab hα).mpr hcond

/-- Nonexistence of any trigonometric Hardy root whenever `2 ≤ (α - 1) * log(b / a)`. -/
theorem not_exists_isTanHardyRoot_of_ge {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hcond : 2 ≤ (α - 1) * Real.log (b / a)) : ¬ ∃ β, IsTanHardyRoot α a b β := by
  have hα : α ≠ 1 := fun h ↦ by rw [h] at hcond; norm_num at hcond
  rw [exists_isTanHardyRoot_iff ha hab hα]; linarith

/-- Explicit counterexample showing that the trigonometric root equation has no solution for
`α = 3`, `a = 1`, and `b = exp 2`. -/
theorem not_exists_isTanHardyRoot_three_exp_two :
    ¬ ∃ β, IsTanHardyRoot 3 1 (Real.exp 2) β := by
  refine not_exists_isTanHardyRoot_of_ge zero_lt_one ?_ ?_
  · rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr two_pos
  · simp [Real.log_exp]; norm_num

/-- The unique trigonometric Hardy root `β` on `(0, π / log(b / a)) \ {π / (2 log(b / a))}` when
`0 < a < b`, `α ≠ 1`, and `(α - 1) * log(b / a) < 2`, and `0` otherwise. -/
noncomputable def tanHardyRoot (α a b : ℝ) : ℝ :=
  if h : 0 < a ∧ a < b ∧ α ≠ 1 ∧ (α - 1) * Real.log (b / a) < 2 then
    (existsUnique_isTanHardyRoot h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

/-- `tanHardyRoot α a b` satisfies `IsTanHardyRoot α a b` in the subcritical regime. -/
theorem tanHardyRoot_spec {α a b : ℝ} (ha : 0 < a) (hab : a < b) (hα : α ≠ 1)
    (hcond : (α - 1) * Real.log (b / a) < 2) :
    IsTanHardyRoot α a b (tanHardyRoot α a b) := by
  rw [tanHardyRoot]; split_ifs with hc
  · exact (existsUnique_isTanHardyRoot ha hab hα hcond).choose_spec.1
  · exact absurd ⟨ha, hab, hα, hcond⟩ hc

/-- Any solution `β` of `IsTanHardyRoot α a b` equals `tanHardyRoot α a b`. -/
theorem tanHardyRoot_eq_of_isTanHardyRoot {α a b β : ℝ} (ha : 0 < a) (hab : a < b) (hα : α ≠ 1)
    (hβ : IsTanHardyRoot α a b β) : tanHardyRoot α a b = β := by
  have hcond := cond_of_isTanHardyRoot ha hab hα hβ
  exact (existsUnique_isTanHardyRoot ha hab hα hcond).unique
    (tanHardyRoot_spec ha hab hα hcond) hβ

/-- Positivity of `tanHardyRoot α a b` in the subcritical regime. -/
theorem tanHardyRoot_pos {α a b : ℝ} (ha : 0 < a) (hab : a < b) (hα : α ≠ 1)
    (hcond : (α - 1) * Real.log (b / a) < 2) : 0 < tanHardyRoot α a b :=
  (tanHardyRoot_spec ha hab hα hcond).1.1

/-- Upper bound `tanHardyRoot α a b < π / log(b / a)` in the subcritical regime. -/
theorem tanHardyRoot_lt_pi_div_log {α a b : ℝ} (ha : 0 < a) (hab : a < b) (hα : α ≠ 1)
    (hcond : (α - 1) * Real.log (b / a) < 2) :
    tanHardyRoot α a b < Real.pi / Real.log (b / a) :=
  (tanHardyRoot_spec ha hab hα hcond).1.2

/-- Scale invariance of `tanHardyRoot`: for `0 < a`,
`tanHardyRoot α a b = tanHardyRoot α 1 (b / a)`. -/
theorem tanHardyRoot_div_one {α a b : ℝ} (ha : 0 < a) :
    tanHardyRoot α a b = tanHardyRoot α 1 (b / a) := by
  by_cases h : a < b ∧ α ≠ 1 ∧ (α - 1) * Real.log (b / a) < 2
  · have h1 : 1 < b / a := (one_lt_div ha).mpr h.1
    have hspec : IsTanHardyRoot α 1 (b / a) (tanHardyRoot α a b) :=
      (isTanHardyRoot_div_one_iff α a b _).mp (tanHardyRoot_spec ha h.1 h.2.1 h.2.2)
    exact (tanHardyRoot_eq_of_isTanHardyRoot zero_lt_one h1 h.2.1 hspec).symm
  · rw [tanHardyRoot, tanHardyRoot]; split_ifs with h1 h2 h2
    · exact absurd h1.2 h
    · exact absurd h1.2 h
    · rcases h2 with ⟨-, hlt, hα, hcond⟩
      rw [div_one] at hcond
      exact absurd ⟨(one_lt_div ha).mp hlt, hα, hcond⟩ h
    · rfl

/-! ### Part 2: Hyperbolic transcendental root predicate -/

/-- The hyperbolic root condition for the supercritical regime `2 < (α - 1) * log(b / a)`:
`0 < γ < (α - 1) / 2` and `(2 / (α - 1)) * γ - tanh(γ * log(b / a)) = 0`. -/
def IsTanhHardyRoot (α a b γ : ℝ) : Prop :=
  0 < γ ∧ γ < (α - 1) / 2 ∧ (2 / (α - 1)) * γ - Real.tanh (γ * Real.log (b / a)) = 0

/-- Definitional unfolding of `IsTanhHardyRoot`. -/
theorem isTanhHardyRoot_def (α a b γ : ℝ) :
    IsTanhHardyRoot α a b γ =
      (0 < γ ∧ γ < (α - 1) / 2 ∧ (2 / (α - 1)) * γ - Real.tanh (γ * Real.log (b / a)) = 0) :=
  rfl

/-- Logical equivalence unfolding `IsTanhHardyRoot`. -/
theorem isTanhHardyRoot_iff {α a b γ : ℝ} :
    IsTanhHardyRoot α a b γ ↔
      0 < γ ∧ γ < (α - 1) / 2 ∧ (2 / (α - 1)) * γ - Real.tanh (γ * Real.log (b / a)) = 0 :=
  Iff.rfl

/-- Scale invariance of `IsTanhHardyRoot`: `(a, b)` reduces to `(1, b / a)`. -/
theorem isTanhHardyRoot_div_one_iff (α a b γ : ℝ) :
    IsTanhHardyRoot α a b γ ↔ IsTanhHardyRoot α 1 (b / a) γ := by
  simp [IsTanhHardyRoot]

private lemma cond_of_isTanhHardyRoot {α a b γ : ℝ} (ha : 0 < a) (hab : a < b)
    (hγ : IsTanhHardyRoot α a b γ) : 2 < (α - 1) * Real.log (b / a) := by
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hα1 : 0 < α - 1 := by linarith [hγ.1, hγ.2.1]
  have hlt : (2 / (α - 1)) * γ < γ * Real.log (b / a) := by
    have := tanh_lt_self (mul_pos hγ.1 hL); linarith [hγ.2.2]
  have hdiv : 2 / (α - 1) < Real.log (b / a) :=
    lt_of_mul_lt_mul_right (show (2 / (α - 1)) * γ < Real.log (b / a) * γ by linarith) hγ.1.le
  linarith [(div_lt_iff₀ hα1).mp hdiv]

/-- Existence and uniqueness of the hyperbolic Hardy root when `0 < a < b` and
`2 < (α - 1) * log(b / a)`. -/
theorem existsUnique_isTanhHardyRoot {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hcond : 2 < (α - 1) * Real.log (b / a)) : ∃! γ, IsTanhHardyRoot α a b γ := by
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hα1 : 0 < α - 1 := pos_of_mul_pos_left (lt_trans two_pos hcond) hL.le
  have hc0 : 0 < 2 / ((α - 1) * Real.log (b / a)) := div_pos two_pos (mul_pos hα1 hL)
  have hc1 : 2 / ((α - 1) * Real.log (b / a)) < 1 := (div_lt_one (mul_pos hα1 hL)).mpr hcond
  obtain ⟨u, ⟨hu0, hu_eq⟩, hu_uniq⟩ := existsUnique_tanh_div_id hc0 hc1
  refine ⟨u / Real.log (b / a), ?_, fun γ hγ ↦ ?_⟩
  · have heq : (2 / (α - 1)) * (u / Real.log (b / a)) -
        Real.tanh (u / Real.log (b / a) * Real.log (b / a)) = 0 := by
      rw [div_mul_cancel₀ _ hL.ne', (div_eq_iff hu0.ne').mp hu_eq]
      field_simp [hα1.ne', hL.ne']; ring
    have hlt1 : 2 * (u / Real.log (b / a)) / (α - 1) < 1 := by
      have : (2 / (α - 1)) * (u / Real.log (b / a)) =
          Real.tanh (u / Real.log (b / a) * Real.log (b / a)) := by linarith
      rw [← div_mul_eq_mul_div, this]; exact Real.tanh_lt_one _
    exact ⟨div_pos hu0 hL, by linarith [(div_lt_one hα1).mp hlt1], heq⟩
  · have hmul0 : 0 < γ * Real.log (b / a) := mul_pos hγ.1 hL
    have hdiv : Real.tanh (γ * Real.log (b / a)) / (γ * Real.log (b / a)) =
        2 / ((α - 1) * Real.log (b / a)) := by
      rw [div_eq_iff hmul0.ne', show Real.tanh (γ * Real.log (b / a)) = (2 / (α - 1)) * γ by
        linarith [hγ.2.2]]
      field_simp [hα1.ne', hL.ne']
    exact (eq_div_iff hL.ne').mpr (hu_uniq _ ⟨hmul0, hdiv⟩)

/-- The unique hyperbolic Hardy root `γ ∈ (0, (α - 1) / 2)` when `0 < a < b` and
`2 < (α - 1) * log(b / a)`, and `0` otherwise. -/
noncomputable def tanhHardyRoot (α a b : ℝ) : ℝ :=
  if h : 0 < a ∧ a < b ∧ 2 < (α - 1) * Real.log (b / a) then
    (existsUnique_isTanhHardyRoot h.1 h.2.1 h.2.2).choose
  else 0

/-- `tanhHardyRoot α a b` satisfies `IsTanhHardyRoot α a b` in the supercritical regime. -/
theorem tanhHardyRoot_spec {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hcond : 2 < (α - 1) * Real.log (b / a)) :
    IsTanhHardyRoot α a b (tanhHardyRoot α a b) := by
  rw [tanhHardyRoot]; split_ifs with hc
  · exact (existsUnique_isTanhHardyRoot ha hab hcond).choose_spec.1
  · exact absurd ⟨ha, hab, hcond⟩ hc

/-- Any solution `γ` of `IsTanhHardyRoot α a b` equals `tanhHardyRoot α a b`. -/
theorem tanhHardyRoot_eq_of_isTanhHardyRoot {α a b γ : ℝ} (ha : 0 < a) (hab : a < b)
    (hγ : IsTanhHardyRoot α a b γ) : tanhHardyRoot α a b = γ := by
  have hcond := cond_of_isTanhHardyRoot ha hab hγ
  exact (existsUnique_isTanhHardyRoot ha hab hcond).unique (tanhHardyRoot_spec ha hab hcond) hγ

/-- Positivity of `tanhHardyRoot α a b` in the supercritical regime. -/
theorem tanhHardyRoot_pos {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hcond : 2 < (α - 1) * Real.log (b / a)) : 0 < tanhHardyRoot α a b :=
  (tanhHardyRoot_spec ha hab hcond).1

/-- Upper bound `tanhHardyRoot α a b < (α - 1) / 2` in the supercritical regime. -/
theorem tanhHardyRoot_lt {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hcond : 2 < (α - 1) * Real.log (b / a)) : tanhHardyRoot α a b < (α - 1) / 2 :=
  (tanhHardyRoot_spec ha hab hcond).2.1

/-- Scale invariance of `tanhHardyRoot`: for `0 < a`,
`tanhHardyRoot α a b = tanhHardyRoot α 1 (b / a)`. -/
theorem tanhHardyRoot_div_one {α a b : ℝ} (ha : 0 < a) :
    tanhHardyRoot α a b = tanhHardyRoot α 1 (b / a) := by
  by_cases h : a < b ∧ 2 < (α - 1) * Real.log (b / a)
  · have h1 : 1 < b / a := (one_lt_div ha).mpr h.1
    have hspec : IsTanhHardyRoot α 1 (b / a) (tanhHardyRoot α a b) :=
      (isTanhHardyRoot_div_one_iff α a b _).mp (tanhHardyRoot_spec ha h.1 h.2)
    exact (tanhHardyRoot_eq_of_isTanhHardyRoot zero_lt_one h1 hspec).symm
  · rw [tanhHardyRoot, tanhHardyRoot]; split_ifs with h1 h2 h2
    · exact absurd h1.2 h
    · exact absurd h1.2 h
    · rcases h2 with ⟨-, hlt, hcond⟩
      rw [div_one] at hcond
      exact absurd ⟨(one_lt_div ha).mp hlt, hcond⟩ h
    · rfl

/-! ### Part 3: Unified optimal integral Hardy constant and extremal functions -/

/-- The optimal constant in the power-weighted integral Hardy inequality on `(a, b)` for every
real exponent `α : ℝ`, unifying the `α = 1`, subcritical trigonometric, critical logarithmic,
and supercritical hyperbolic regimes. -/
noncomputable def optimalIntegralHardyConst (α a b : ℝ) : ℝ :=
  if α = 1 then (Real.pi / (2 * Real.log (b / a))) ^ 2
  else if (α - 1) * Real.log (b / a) < 2 then (1 - α) ^ 2 / 4 + tanHardyRoot α a b ^ 2
  else if (α - 1) * Real.log (b / a) = 2 then (1 - α) ^ 2 / 4
  else (1 - α) ^ 2 / 4 - tanhHardyRoot α a b ^ 2

/-- Definitional unfolding of `optimalIntegralHardyConst`. -/
theorem optimalIntegralHardyConst_def (α a b : ℝ) :
    optimalIntegralHardyConst α a b =
      if α = 1 then (Real.pi / (2 * Real.log (b / a))) ^ 2
      else if (α - 1) * Real.log (b / a) < 2 then (1 - α) ^ 2 / 4 + tanHardyRoot α a b ^ 2
      else if (α - 1) * Real.log (b / a) = 2 then (1 - α) ^ 2 / 4
      else (1 - α) ^ 2 / 4 - tanhHardyRoot α a b ^ 2 :=
  rfl

/-- Evaluation of `optimalIntegralHardyConst` at `α = 1`. -/
theorem optimalIntegralHardyConst_eq_one (a b : ℝ) :
    optimalIntegralHardyConst 1 a b = (Real.pi / (2 * Real.log (b / a))) ^ 2 := by
  simp [optimalIntegralHardyConst]

/-- Evaluation of `optimalIntegralHardyConst` in the subcritical trigonometric regime. -/
theorem optimalIntegralHardyConst_eq_tan {α a b : ℝ} (hα : α ≠ 1)
    (hcond : (α - 1) * Real.log (b / a) < 2) :
    optimalIntegralHardyConst α a b = (1 - α) ^ 2 / 4 + tanHardyRoot α a b ^ 2 := by
  simp [optimalIntegralHardyConst, hα, hcond]

/-- Evaluation of `optimalIntegralHardyConst` at the critical threshold
`(α - 1) * log(b / a) = 2`. -/
theorem optimalIntegralHardyConst_eq_crit {α a b : ℝ}
    (hcond : (α - 1) * Real.log (b / a) = 2) :
    optimalIntegralHardyConst α a b = (1 - α) ^ 2 / 4 := by
  have hα : α ≠ 1 := fun h ↦ by rw [h] at hcond; norm_num at hcond
  simp [optimalIntegralHardyConst, hα, hcond]

/-- Evaluation of `optimalIntegralHardyConst` in the supercritical hyperbolic regime. -/
theorem optimalIntegralHardyConst_eq_tanh {α a b : ℝ}
    (hcond : 2 < (α - 1) * Real.log (b / a)) :
    optimalIntegralHardyConst α a b = (1 - α) ^ 2 / 4 - tanhHardyRoot α a b ^ 2 := by
  have hα : α ≠ 1 := fun h ↦ by rw [h] at hcond; norm_num at hcond
  have hlt : ¬ (α - 1) * Real.log (b / a) < 2 := not_lt.mpr hcond.le
  have hne : (α - 1) * Real.log (b / a) ≠ 2 := ne_of_gt hcond
  simp [optimalIntegralHardyConst, hα, hlt, hne]

/-- Strict positivity of `optimalIntegralHardyConst α a b` for all `α : ℝ` and `0 < a < b`. -/
theorem optimalIntegralHardyConst_pos {α a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < optimalIntegralHardyConst α a b := by
  have hL : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  by_cases hα : α = 1
  · subst hα; rw [optimalIntegralHardyConst_eq_one]; positivity
  · rcases lt_trichotomy ((α - 1) * Real.log (b / a)) 2 with hlt | heq | hgt
    · rw [optimalIntegralHardyConst_eq_tan hα hlt]
      have := tanHardyRoot_pos ha hab hα hlt; positivity
    · rw [optimalIntegralHardyConst_eq_crit heq]
      have : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα); positivity
    · rw [optimalIntegralHardyConst_eq_tanh hgt]
      have h0 := tanhHardyRoot_pos ha hab hgt
      have hlt' := tanhHardyRoot_lt ha hab hgt
      have hsq : tanhHardyRoot α a b ^ 2 < ((α - 1) / 2) ^ 2 := by nlinarith
      linarith [show ((α - 1) / 2) ^ 2 = (1 - α) ^ 2 / 4 by ring]

/-- Scale invariance of `optimalIntegralHardyConst`: for `0 < a`,
`optimalIntegralHardyConst α a b = optimalIntegralHardyConst α 1 (b / a)`. -/
theorem optimalIntegralHardyConst_div_one {α a b : ℝ} (ha : 0 < a) :
    optimalIntegralHardyConst α a b = optimalIntegralHardyConst α 1 (b / a) := by
  simp only [optimalIntegralHardyConst, div_one, tanHardyRoot_div_one ha,
    tanhHardyRoot_div_one ha]

/-- For every `α : ℝ` and `0 < a < b`, the optimal integral Hardy constant is strictly smaller
than the optimal differential Hardy constant `(1 - α) ^ 2 / 4 + (π / log(b / a)) ^ 2`. -/
theorem optimalIntegralHardyConst_lt_diffConst {α a b : ℝ} (ha : 0 < a) (hab : a < b) :
    optimalIntegralHardyConst α a b < (1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2 := by
  have hpiL : 0 < Real.pi / Real.log (b / a) :=
    div_pos Real.pi_pos (Real.log_pos ((one_lt_div ha).mpr hab))
  by_cases hα : α = 1
  · subst hα; rw [optimalIntegralHardyConst_eq_one]
    have hrew : (Real.pi / (2 * Real.log (b / a))) ^ 2 = (Real.pi / Real.log (b / a)) ^ 2 / 4 := by
      ring
    rw [hrew]; nlinarith [sq_pos_of_pos hpiL]
  · rcases lt_trichotomy ((α - 1) * Real.log (b / a)) 2 with hlt | heq | hgt
    · rw [optimalIntegralHardyConst_eq_tan hα hlt]
      nlinarith [tanHardyRoot_pos ha hab hα hlt, tanHardyRoot_lt_pi_div_log ha hab hα hlt]
    · rw [optimalIntegralHardyConst_eq_crit heq]; nlinarith [sq_pos_of_pos hpiL]
    · rw [optimalIntegralHardyConst_eq_tanh hgt]
      nlinarith [sq_pos_of_pos (tanhHardyRoot_pos ha hab hgt), sq_pos_of_pos hpiL]


end Papers.arxiv_2408_01884
