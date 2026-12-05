module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghafouri, George Biros, "Inverse
   Problem Regularization for 3D Multi-Species Tumor Growth Models", arXiv:2408.13903 (v1),
   https://arxiv.org/abs/2408.13903v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13903.Model
public import Papers.arxiv_2408_13903.PeriodicCalculus
public import Papers.arxiv_2408_13903.ForwardPDE

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic

/-!
# Homogeneous Intended-Domain Existence Witnesses for the Forward PDEs

Constructs genuine non-degenerate solutions to both `IsForwardSolution1D` and
`IsForwardSolution3D` on `[0, 1] × [0, 2π]^d` from spatially homogeneous initial data via the
Picard-Lindelöf flow on `[0, 1]`, positively-invariant clamping, and right-derivative
invariance.

## Main declarations

* `exists_spatiallyConst_forwardSolution3D`: constructs a global solution `s : ForwardState3D`
  satisfying `IsForwardSolution3D q (fun _ ↦ p₀) (fun _ ↦ w₀) (fun _ ↦ g₀) (fun _ ↦ f₀) s
  pt it nt ot wt gt` together with physical `[0, 1]` and total-tumor bounds for every physical
  `q` and admissible constant tissue composition (`p₀, w₀, g₀ ≥ 0`, `p₀ + w₀ + g₀ ≤ 1`,
  `0 < w₀ + g₀`).
* `exists_spatiallyConst_forwardSolution1D`: constructs a global solution `s : ForwardState1D`
  satisfying `IsForwardSolution1D q (fun _ ↦ p₀) s pt it nt ot wt` together with physical
  `[0, 1]` and total-tumor bounds for every physical `q` and constant initial proliferative tumor
  concentration `p₀ ∈ [0, 1]`.

## Source correspondence

* `methods.tex` (Eq. (1) `eq:forward_problem`, Eq. (16) `eq:forward_problem_1D`,
  Table 1 `tab:notation`): non-vacuity inhabitation of the 1D and 3D forward solution predicates.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_13903

open Filter Metric Set PaperLib.Analysis.PDE
open scoped NNReal Topology

noncomputable section

/-! ### Clamping and Differential Invariance Helpers -/

private abbrev StateVec := EuclideanSpace ℝ (Fin 6)

private def mkStateVec (p i n o w g : ℝ) : StateVec :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![p, i, n, o, w, g]

private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clamp01_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  rw [clamp01, min_eq_right h1, max_eq_right h0]

private lemma clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _

private lemma clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma clamp01_abs_le_one (x : ℝ) : |clamp01 x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [clamp01_nonneg x], clamp01_le_one x⟩

private lemma one_sub_clamp01_abs_le_one (x : ℝ) : |1 - clamp01 x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [clamp01_le_one x], by linarith [clamp01_nonneg x]⟩

private lemma clamp01_lipschitz : LipschitzWith 1 clamp01 := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  change |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y|
  rw [max_comm 0 (min 1 x), max_comm 0 (min 1 y)]
  refine (abs_max_sub_max_le_abs (min 1 x) (min 1 y) 0).trans ?_
  rw [abs_sub_le_iff]
  rcases le_total x 1 with hx1 | hx1 <;> rcases le_total y 1 with hy1 | hy1
  · rw [min_eq_right hx1, min_eq_right hy1]
    constructor <;> linarith [neg_le_abs (x - y), le_abs_self (x - y)]
  · rw [min_eq_right hx1, min_eq_left hy1]
    constructor <;> linarith [neg_le_abs (x - y), le_abs_self (x - y)]
  · rw [min_eq_left hx1, min_eq_right hy1]
    constructor <;> linarith [neg_le_abs (x - y), le_abs_self (x - y)]
  · rw [min_eq_left hx1, min_eq_left hy1, sub_self]
    constructor <;> positivity

private lemma clamp01_sub_abs_le (x y : ℝ) : |clamp01 x - clamp01 y| ≤ |x - y| := by
  simpa [Real.dist_eq] using clamp01_lipschitz.dist_le_mul x y

private lemma clamp01_sum_three_ge_one {p i n : ℝ}
    (hp : 0 ≤ p) (hi : 0 ≤ i) (hn : 0 ≤ n) (hsum : 1 ≤ p + i + n) :
    1 ≤ clamp01 p + clamp01 i + clamp01 n := by
  have hp0 : 0 ≤ clamp01 p := clamp01_nonneg p
  have hi0 : 0 ≤ clamp01 i := clamp01_nonneg i
  have hn0 : 0 ≤ clamp01 n := clamp01_nonneg n
  by_cases hp1 : p ≤ 1
  · by_cases hi1 : i ≤ 1
    · by_cases hn1 : n ≤ 1
      · rwa [clamp01_eq_self hp hp1, clamp01_eq_self hi hi1, clamp01_eq_self hn hn1]
      · have : clamp01 n = 1 := by
          rw [clamp01, min_eq_left (not_le.mp hn1).le, max_eq_right zero_le_one]
        linarith
    · have : clamp01 i = 1 := by
        rw [clamp01, min_eq_left (not_le.mp hi1).le, max_eq_right zero_le_one]
      linarith
  · have : clamp01 p = 1 := by
      rw [clamp01, min_eq_left (not_le.mp hp1).le, max_eq_right zero_le_one]
    linarith

private lemma nonneg_on_Icc_of_deriv_nonneg {u u' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hu_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u (u' τ) (Set.Icc (0 : ℝ) 1) τ)
    (hu0 : 0 ≤ u 0)
    (hstep : ∀ τ ∈ Set.Icc (0 : ℝ) 1, u τ ≤ 0 → 0 ≤ u' τ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := Set.Icc (0 : ℝ) t ∩ u ⁻¹' Set.Ici 0
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, hu0⟩
  have hu_t_cont : ContinuousOn u (Set.Icc (0 : ℝ) t) :=
    hu_cont.mono (Set.Icc_subset_Icc_right ht.2)
  have hS_closed : IsClosed S :=
    hu_t_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hS_compact.exists_isGreatest hS_ne
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) t := ht₀_mem.1
  have hut₀_nonneg : 0 ≤ u t₀ := ht₀_mem.2
  have ht₀_lt_t : t₀ < t := lt_of_le_of_ne ht₀_Icc.2 fun heq ↦ by
    rw [heq] at hut₀_nonneg; linarith
  have hut₀_neg_right : ∀ τ ∈ Set.Ioc t₀ t, u τ < 0 := fun τ hτ ↦ by
    by_contra hge
    push Not at hge
    have hτS : τ ∈ S := ⟨⟨ht₀_Icc.1.trans hτ.1.le, hτ.2⟩, hge⟩
    exact (ht₀_max hτS).not_gt hτ.1
  have hut₀_le : u t₀ ≤ 0 := by
    have ht₀_nhds : ContinuousWithinAt u (Set.Ioc t₀ t) t₀ :=
      (hu_t_cont t₀ ht₀_Icc).mono fun τ hτ ↦ ⟨ht₀_Icc.1.trans hτ.1.le, hτ.2⟩
    have hne : (𝓝[Set.Ioc t₀ t] t₀).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt_t]
      infer_instance
    have hle : ∀ᶠ τ in 𝓝[Set.Ioc t₀ t] t₀, u τ ≤ 0 :=
      eventually_mem_nhdsWithin.mono fun τ hτ ↦ (hut₀_neg_right τ hτ).le
    exact le_of_tendsto ht₀_nhds hle
  have hu_sub_cont : ContinuousOn u (Set.Icc t₀ t) :=
    hu_t_cont.mono (Set.Icc_subset_Icc_left ht₀_Icc.1)
  have hu_sub_deriv : ∀ τ ∈ Set.Ioo t₀ t, HasDerivAt u (u' τ) τ := fun τ hτ ↦ by
    have hτ0 : (0 : ℝ) < τ := ht₀_Icc.1.trans_lt hτ.1
    have hτ1 : τ < 1 := hτ.2.trans_le ht.2
    exact (hu_deriv τ ⟨hτ0.le, hτ1.le⟩).hasDerivAt (Icc_mem_nhds hτ0 hτ1)
  obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope u u' ht₀_lt_t hu_sub_cont hu_sub_deriv
  have hc_Icc : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht₀_Icc.1.trans hc.1.le, hc.2.le.trans ht.2⟩
  have huc_le : u c ≤ 0 := (hut₀_neg_right c ⟨hc.1, hc.2.le⟩).le
  have hu'c_nonneg : 0 ≤ u' c := hstep c hc_Icc huc_le
  have hslope_neg : (u t - u t₀) / (t - t₀) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht₀_lt_t)
  linarith

private lemma smoothHeaviside_lipschitz {ω : ℝ} (hω : 0 < ω) (a b : ℝ) :
    |smoothHeaviside ω a - smoothHeaviside ω b| ≤ ω * |a - b| := by
  have hderiv : ∀ t ∈ Set.univ,
      HasDerivWithinAt (smoothHeaviside ω) (smoothHeavisideDeriv ω t) Set.univ t := fun t _ ↦ by
    rw [smoothHeavisideDeriv_def]
    exact (hasDerivAt_smoothHeaviside ω t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.univ, ‖smoothHeavisideDeriv ω t‖ ≤ ω := fun t _ ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (smoothHeavisideDeriv_pos hω t), smoothHeavisideDeriv_def]
    have h1 := smoothHeaviside_nonneg ω t
    have h2 := smoothHeaviside_le_one ω t
    have h1m : 0 ≤ 1 - smoothHeaviside ω t := sub_nonneg.mpr h2
    calc ω * smoothHeaviside ω t * (1 - smoothHeaviside ω t)
        ≤ ω * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h2 hω.le)
            (by linarith) h1m (by positivity)
      _ = ω := by ring
  have hm := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (mem_univ b)
    (mem_univ a)
  simpa [Real.norm_eq_abs] using hm

/-! ### Coordinate Bounds and Lipschitz Calculus on `EuclideanSpace ℝ (Fin 6)` -/

private lemma coord_lipschitz (j : Fin 6) (x y : StateVec) :
    |x.ofLp j - y.ofLp j| ≤ 1 * ‖x - y‖ := by
  rw [one_mul, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (x - y) j

private lemma norm_le_sqrt_six_mul_max (v : StateVec) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ j : Fin 6, |v.ofLp j| ≤ B) : ‖v‖ ≤ Real.sqrt 6 * B := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt 6 * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    calc ∑ j : Fin 6, ‖v.ofLp j‖ ^ 2
        ≤ ∑ _j : Fin 6, B ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
      _ = 6 * B ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg v) (by positivity) two_ne_zero).mp hsq

private lemma lipschitz_prod_bounded {f₁ f₂ : StateVec → ℝ} {L₁ L₂ B₁ B₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hb₁ : ∀ x, |f₁ x| ≤ B₁) (hb₂ : ∀ x, |f₂ x| ≤ B₂)
    (hf₁ : ∀ x y, |f₁ x - f₁ y| ≤ L₁ * ‖x - y‖) (hf₂ : ∀ x y, |f₂ x - f₂ y| ≤ L₂ * ‖x - y‖) :
    ∀ x y, |f₁ x * f₂ x - f₁ y * f₂ y| ≤ (L₁ * B₂ + B₁ * L₂) * ‖x - y‖ := fun x y ↦ by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg (f₁ 0)).trans (hb₁ 0)
  have h1 : |f₁ x - f₁ y| * |f₂ y| ≤ L₁ * ‖x - y‖ * B₂ :=
    mul_le_mul (hf₁ x y) (hb₂ y) (abs_nonneg _) (mul_nonneg hL₁ (norm_nonneg _))
  have h2 : |f₁ x| * |f₂ x - f₂ y| ≤ B₁ * (L₂ * ‖x - y‖) :=
    mul_le_mul (hb₁ x) (hf₂ x y) (abs_nonneg _) hB₁
  calc |f₁ x * f₂ x - f₁ y * f₂ y|
      = |(f₁ x - f₁ y) * f₂ y + f₁ x * (f₂ x - f₂ y)| := by ring_nf
    _ ≤ |(f₁ x - f₁ y) * f₂ y| + |f₁ x * (f₂ x - f₂ y)| := abs_add_le _ _
    _ = |f₁ x - f₁ y| * |f₂ y| + |f₁ x| * |f₂ x - f₂ y| := by rw [abs_mul, abs_mul]
    _ ≤ L₁ * ‖x - y‖ * B₂ + B₁ * (L₂ * ‖x - y‖) := add_le_add h1 h2
    _ = (L₁ * B₂ + B₁ * L₂) * ‖x - y‖ := by ring

private lemma lipschitz_triple_prod {f₁ f₂ f₃ : StateVec → ℝ} {L₁ L₂ L₃ B₁ B₂ B₃ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hb₁ : ∀ x, |f₁ x| ≤ B₁) (hb₂ : ∀ x, |f₂ x| ≤ B₂) (hb₃ : ∀ x, |f₃ x| ≤ B₃)
    (hf₁ : ∀ x y, |f₁ x - f₁ y| ≤ L₁ * ‖x - y‖)
    (hf₂ : ∀ x y, |f₂ x - f₂ y| ≤ L₂ * ‖x - y‖)
    (hf₃ : ∀ x y, |f₃ x - f₃ y| ≤ L₃ * ‖x - y‖) :
    ∀ x y, |f₁ x * f₂ x * f₃ x - f₁ y * f₂ y * f₃ y| ≤
      ((L₁ * B₂ + B₁ * L₂) * B₃ + B₁ * B₂ * L₃) * ‖x - y‖ := by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg (f₁ 0)).trans (hb₁ 0)
  have hB₂ : 0 ≤ B₂ := (abs_nonneg (f₂ 0)).trans (hb₂ 0)
  have hb₁₂ : ∀ x, |f₁ x * f₂ x| ≤ B₁ * B₂ := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hb₁ x) (hb₂ x) (abs_nonneg _) hB₁
  have hf₁₂ : ∀ x y, |f₁ x * f₂ x - f₁ y * f₂ y| ≤ (L₁ * B₂ + B₁ * L₂) * ‖x - y‖ :=
    lipschitz_prod_bounded hL₁ hb₁ hb₂ hf₁ hf₂
  have hL₁₂ : 0 ≤ L₁ * B₂ + B₁ * L₂ := add_nonneg (mul_nonneg hL₁ hB₂) (mul_nonneg hB₁ hL₂)
  exact lipschitz_prod_bounded hL₁₂ hb₁₂ hb₃ hf₁₂ hf₃

private lemma lipschitz_div_lower {u v : StateVec → ℝ} {Lu Lv Bu m : ℝ}
    (hm : 0 < m) (hLu : 0 ≤ Lu)
    (hv_ge : ∀ x, m ≤ v x) (hbu : ∀ x, |u x| ≤ Bu)
    (hu : ∀ x y, |u x - u y| ≤ Lu * ‖x - y‖)
    (hv : ∀ x y, |v x - v y| ≤ Lv * ‖x - y‖) :
    ∀ x y, |u x / v x - u y / v y| ≤ (Lu / m + Bu * Lv / m ^ 2) * ‖x - y‖ := fun x y ↦ by
  have hvx : 0 < v x := hm.trans_le (hv_ge x)
  have hvy : 0 < v y := hm.trans_le (hv_ge y)
  have hBu : 0 ≤ Bu := (abs_nonneg (u 0)).trans (hbu 0)
  have hdiff : u x / v x - u y / v y =
      (u x - u y) / v x + u y * (v y - v x) / (v x * v y) := by
    field_simp [hvx.ne', hvy.ne']; ring
  rw [hdiff]
  have h1 : |(u x - u y) / v x| ≤ Lu / m * ‖x - y‖ := by
    rw [abs_div, abs_of_pos hvx]
    calc |u x - u y| / v x ≤ (Lu * ‖x - y‖) / m :=
          div_le_div₀ (mul_nonneg hLu (norm_nonneg _)) (hu x y) hm (hv_ge x)
      _ = Lu / m * ‖x - y‖ := by ring
  have h2 : |u y * (v y - v x) / (v x * v y)| ≤ Bu * Lv / m ^ 2 * ‖x - y‖ := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hvx hvy), abs_sub_comm]
    have hm2 : m ^ 2 ≤ v x * v y := by
      rw [sq]; exact mul_le_mul (hv_ge x) (hv_ge y) hm.le hvx.le
    calc |u y| * |v x - v y| / (v x * v y)
        ≤ (Bu * (Lv * ‖x - y‖)) / m ^ 2 := by
          refine div_le_div₀ ?_ (mul_le_mul (hbu y) (hv x y) (abs_nonneg _) hBu)
            (sq_pos_of_pos hm) hm2
          have hLv : 0 ≤ Lv := by
            have := (abs_nonneg (v 0 - v (mkStateVec 1 0 0 0 0 0))).trans
              (hv 0 (mkStateVec 1 0 0 0 0 0))
            have hne : (0 : StateVec) - mkStateVec 1 0 0 0 0 0 ≠ 0 := by
              intro hz
              have h0 := congrArg (fun z : StateVec ↦ z.ofLp 0) (sub_eq_zero.mp hz)
              norm_num [mkStateVec] at h0
            exact nonneg_of_mul_nonneg_left this (norm_pos_iff.mpr hne)
          exact mul_nonneg hBu (mul_nonneg hLv (norm_nonneg _))
      _ = Bu * Lv / m ^ 2 * ‖x - y‖ := by ring
  calc |(u x - u y) / v x + u y * (v y - v x) / (v x * v y)|
      ≤ |(u x - u y) / v x| + |u y * (v y - v x) / (v x * v y)| := abs_add_le _ _
    _ ≤ Lu / m * ‖x - y‖ + Bu * Lv / m ^ 2 * ‖x - y‖ := add_le_add h1 h2
    _ = (Lu / m + Bu * Lv / m ^ 2) * ‖x - y‖ := by ring

/-! ### Clamped Homogeneous Multi-Species ODE Vector Field -/

private def wgFloor (q : ModelParams) (wg0 : ℝ) : ℝ :=
  if wg0 = 0 then 1 else Real.exp (-2 * q.ρ) * wg0 / 2

private lemma wgFloor_pos (q : ModelParams) {wg0 : ℝ} (hwg0 : 0 ≤ wg0) :
    0 < wgFloor q wg0 := by
  rw [wgFloor]
  split_ifs with h
  · exact one_pos
  · have hpos : 0 < wg0 := lt_of_le_of_ne hwg0 (Ne.symm h)
    positivity

private def homogRHS (q : ModelParams) (wg0 : ℝ) (y : StateVec) : StateVec :=
  let p := clamp01 (y.ofLp 0)
  let i := clamp01 (y.ofLp 1)
  let n := clamp01 (y.ofLp 2)
  let o := clamp01 (y.ofLp 3)
  let w := clamp01 (y.ofLp 4)
  let g := if wg0 = 0 then 0 else clamp01 (y.ofLp 5)
  let c := clamp01 (p + i + n)
  let rp := reacOp q w g c o p
  let ri := reacOp q w g c o i
  let rtot := rp + ri
  let den := max (wgFloor q wg0) (w + g)
  let rw := if wg0 = 0 then 0 else w / den
  let rg := if wg0 = 0 then 0 else g / den
  let a := alphaFn q o
  let b := betaFn q o
  let gm := gammaFn q o
  mkStateVec
    (rp - a * p * (1 - i) + b * i * (1 - p) - gm * p * (1 - n))
    (ri + a * p * (1 - i) - b * i * (1 - p) - gm * i * (1 - n))
    (gm * (i + p) * (1 - n))
    (-(q.δc * o * p) + q.δs * (1 - o) * (w + g))
    (-(rw * rtot))
    (-(rg * rtot))

private lemma mkStateVec_ofLp (p i n o w g : ℝ) :
    (mkStateVec p i n o w g).ofLp 0 = p ∧
    (mkStateVec p i n o w g).ofLp 1 = i ∧
    (mkStateVec p i n o w g).ofLp 2 = n ∧
    (mkStateVec p i n o w g).ofLp 3 = o ∧
    (mkStateVec p i n o w g).ofLp 4 = w ∧
    (mkStateVec p i n o w g).ofLp 5 = g := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma homogRHS_bounded_and_lipschitz (q : ModelParams) (hq : q.IsPhysical)
    {wg0 : ℝ} (hwg0 : 0 ≤ wg0) :
    ∃ B L : ℝ≥0, (∀ x, ‖homogRHS q wg0 x‖ ≤ B) ∧
      LipschitzWith L (homogRHS q wg0) := by
  obtain ⟨hqρ, -, hqα, hqβ, hqγ, hqδc, hqδs, -, -, -⟩ := hq.pos_all
  have hm : 0 < wgFloor q wg0 := wgFloor_pos q hwg0
  have hrho_g : 0 ≤ q.ρg := by rw [ModelParams.ρg_def]; positivity
  let pF : StateVec → ℝ := fun y ↦ clamp01 (y.ofLp 0)
  let iF : StateVec → ℝ := fun y ↦ clamp01 (y.ofLp 1)
  let nF : StateVec → ℝ := fun y ↦ clamp01 (y.ofLp 2)
  let oF : StateVec → ℝ := fun y ↦ clamp01 (y.ofLp 3)
  let wF : StateVec → ℝ := fun y ↦ clamp01 (y.ofLp 4)
  let gF : StateVec → ℝ := fun y ↦ if wg0 = 0 then 0 else clamp01 (y.ofLp 5)
  have hcoord_lip : ∀ (j : Fin 6) (sF : StateVec → ℝ),
      (sF = fun y ↦ clamp01 (y.ofLp j)) → ∀ x y : StateVec, |sF x - sF y| ≤ 1 * ‖x - y‖ :=
    fun j sF hsF x y ↦ by
      rw [hsF]
      exact (clamp01_sub_abs_le (x.ofLp j) (y.ofLp j)).trans (coord_lipschitz j x y)
  have hp_lip : ∀ x y, |pF x - pF y| ≤ 1 * ‖x - y‖ := hcoord_lip 0 pF rfl
  have hi_lip : ∀ x y, |iF x - iF y| ≤ 1 * ‖x - y‖ := hcoord_lip 1 iF rfl
  have hn_lip : ∀ x y, |nF x - nF y| ≤ 1 * ‖x - y‖ := hcoord_lip 2 nF rfl
  have ho_lip : ∀ x y, |oF x - oF y| ≤ 1 * ‖x - y‖ := hcoord_lip 3 oF rfl
  have hw_lip : ∀ x y, |wF x - wF y| ≤ 1 * ‖x - y‖ := hcoord_lip 4 wF rfl
  have hg_lip : ∀ x y, |gF x - gF y| ≤ 1 * ‖x - y‖ := fun x y ↦ by
    dsimp [gF]
    split_ifs
    · simp [norm_nonneg]
    · exact hcoord_lip 5 _ rfl x y
  have hp_b : ∀ x, |pF x| ≤ 1 := fun x ↦ clamp01_abs_le_one _
  have hi_b : ∀ x, |iF x| ≤ 1 := fun x ↦ clamp01_abs_le_one _
  have hn_b : ∀ x, |nF x| ≤ 1 := fun x ↦ clamp01_abs_le_one _
  have ho_b : ∀ x, |oF x| ≤ 1 := fun x ↦ clamp01_abs_le_one _
  have hw_b : ∀ x, |wF x| ≤ 1 := fun x ↦ clamp01_abs_le_one _
  have hg_b : ∀ x, |gF x| ≤ 1 := fun x ↦ by
    dsimp [gF]; by_cases h0 : wg0 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; exact clamp01_abs_le_one _
  have hg_nn : ∀ x, 0 ≤ gF x := fun x ↦ by
    dsimp [gF]; by_cases h0 : wg0 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; exact clamp01_nonneg _
  let cF : StateVec → ℝ := fun y ↦ clamp01 (pF y + iF y + nF y)
  have h1c_b : ∀ x, |1 - cF x| ≤ 1 := fun x ↦ one_sub_clamp01_abs_le_one _
  have h1c_lip : ∀ x y, |(1 - cF x) - (1 - cF y)| ≤ 3 * ‖x - y‖ := fun x y ↦ by
    rw [show (1 - cF x) - (1 - cF y) = -(cF x - cF y) by ring, abs_neg]
    calc |cF x - cF y|
        ≤ |(pF x + iF x + nF x) - (pF y + iF y + nF y)| := clamp01_sub_abs_le _ _
      _ = |(pF x - pF y) + (iF x - iF y) + (nF x - nF y)| := by ring_nf
      _ ≤ |pF x - pF y + (iF x - iF y)| + |nF x - nF y| := abs_add_le _ _
      _ ≤ |pF x - pF y| + |iF x - iF y| + |nF x - nF y| := by
          linarith [abs_add_le (pF x - pF y) (iF x - iF y)]
      _ ≤ 1 * ‖x - y‖ + 1 * ‖x - y‖ + 1 * ‖x - y‖ :=
          add_le_add (add_le_add (hp_lip x y) (hi_lip x y)) (hn_lip x y)
      _ = 3 * ‖x - y‖ := by ring
  let ocF : StateVec → ℝ := fun y ↦ reacOxygenFactor q (oF y)
  have hoc_b : ∀ x, |ocF x| ≤ 1 := fun x ↦ abs_le.mpr
    ⟨by linarith [reacOxygenFactor_nonneg hq.2 (oF x)], reacOxygenFactor_le_one hq.2 (oF x)⟩
  let L_oc : ℝ := (q.oinv - q.om)⁻¹
  have hL_oc_nonneg : 0 ≤ L_oc := inv_nonneg.mpr (q.oinv_sub_om_pos hq.2).le
  have hoc_lip : ∀ x y, |ocF x - ocF y| ≤ L_oc * ‖x - y‖ := fun x y ↦ by
    have hrl := (reacOxygenFactor_lipschitz hq.2).dist_le_mul (oF x) (oF y)
    rw [Real.coe_toNNReal _ hL_oc_nonneg, Real.dist_eq, Real.dist_eq] at hrl
    have hmul : L_oc * |oF x - oF y| ≤ L_oc * (1 * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (ho_lip x y) hL_oc_nonneg
    exact hrl.trans (hmul.trans_eq (by ring))
  let rF : StateVec → ℝ := fun y ↦ reacRate q (wF y) (gF y)
  have hr_b : ∀ x, |rF x| ≤ q.ρ + q.ρg := fun x ↦ by
    dsimp [rF]; rw [reacRate_def]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_pos hqρ, abs_of_nonneg hrho_g]
      exact add_le_add (mul_le_of_le_one_right hqρ.le (hw_b x))
        (mul_le_of_le_one_right hrho_g (hg_b x)))
  let L_r : ℝ := q.ρ + q.ρg
  have hL_r_nn : 0 ≤ L_r := by positivity
  have hr_lip : ∀ x y, |rF x - rF y| ≤ L_r * ‖x - y‖ := fun x y ↦ by
    dsimp [rF]; rw [reacRate_def, reacRate_def]
    rw [show q.ρ * wF x + q.ρg * gF x - (q.ρ * wF y + q.ρg * gF y) =
      q.ρ * (wF x - wF y) + q.ρg * (gF x - gF y) by ring]
    calc |q.ρ * (wF x - wF y) + q.ρg * (gF x - gF y)|
        ≤ q.ρ * |wF x - wF y| + q.ρg * |gF x - gF y| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hqρ, abs_of_nonneg hrho_g]
      _ ≤ q.ρ * (1 * ‖x - y‖) + q.ρg * (1 * ‖x - y‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hw_lip x y) hqρ.le)
            (mul_le_mul_of_nonneg_left (hg_lip x y) hrho_g)
      _ = L_r * ‖x - y‖ := by ring
  let ocrF : StateVec → ℝ := fun y ↦ ocF y * rF y
  let B_ocr : ℝ := 1 * (q.ρ + q.ρg)
  let L_ocr : ℝ := L_oc * (q.ρ + q.ρg) + 1 * L_r
  have hL_ocr_nn : 0 ≤ L_ocr := by positivity
  have hocr_b : ∀ x, |ocrF x| ≤ B_ocr := fun x ↦ by
    dsimp [ocrF]; rw [abs_mul]; exact mul_le_mul (hoc_b x) (hr_b x) (abs_nonneg _) zero_le_one
  have hocr_lip : ∀ x y, |ocrF x - ocrF y| ≤ L_ocr * ‖x - y‖ :=
    lipschitz_prod_bounded hL_oc_nonneg hoc_b hr_b hoc_lip hr_lip
  let rpF : StateVec → ℝ := fun y ↦ ocrF y * pF y * (1 - cF y)
  let riF : StateVec → ℝ := fun y ↦ ocrF y * iF y * (1 - cF y)
  let B_reac : ℝ := B_ocr * 1 * 1
  let L_reac : ℝ := (L_ocr * 1 + B_ocr * 1) * 1 + B_ocr * 1 * 3
  have hrp_eq : ∀ y, rpF y = reacOp q (wF y) (gF y) (cF y) (oF y) (pF y) := fun y ↦ by
    dsimp [rpF, ocrF, ocF, rF]; rw [reacOp_def]
  have hri_eq : ∀ y, riF y = reacOp q (wF y) (gF y) (cF y) (oF y) (iF y) := fun y ↦ by
    dsimp [riF, ocrF, ocF, rF]; rw [reacOp_def]
  have hrp_b : ∀ x, |rpF x| ≤ B_reac := fun x ↦ by
    dsimp [rpF, B_reac]
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hocr_b x) (hp_b x) (abs_nonneg _) (by positivity))
      (h1c_b x) (abs_nonneg _) (by positivity)
  have hri_b : ∀ x, |riF x| ≤ B_reac := fun x ↦ by
    dsimp [riF, B_reac]
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hocr_b x) (hi_b x) (abs_nonneg _) (by positivity))
      (h1c_b x) (abs_nonneg _) (by positivity)
  have hrp_lip : ∀ x y, |rpF x - rpF y| ≤ L_reac * ‖x - y‖ :=
    lipschitz_triple_prod hL_ocr_nn zero_le_one hocr_b hp_b h1c_b hocr_lip hp_lip h1c_lip
  have hri_lip : ∀ x y, |riF x - riF y| ≤ L_reac * ‖x - y‖ :=
    lipschitz_triple_prod hL_ocr_nn zero_le_one hocr_b hi_b h1c_b hocr_lip hi_lip h1c_lip
  have homega32 : (0 : ℝ) < omegaStandard := by rw [omegaStandard_def]; norm_num
  let aF : StateVec → ℝ := fun y ↦ alphaFn q (oF y)
  let bF : StateVec → ℝ := fun y ↦ betaFn q (oF y)
  let gfnF : StateVec → ℝ := fun y ↦ gammaFn q (oF y)
  have ha_b : ∀ x, |aF x| ≤ q.α₀ := fun x ↦ abs_le.mpr
    ⟨by linarith [alphaFn_nonneg hqα.le (oF x)], alphaFn_le hqα.le (oF x)⟩
  have hb_b : ∀ x, |bF x| ≤ q.β₀ := fun x ↦ abs_le.mpr
    ⟨by linarith [betaFn_nonneg hqβ.le (oF x)], betaFn_le hqβ.le (oF x)⟩
  have hgfn_b : ∀ x, |gfnF x| ≤ q.γ₀ := fun x ↦ abs_le.mpr
    ⟨by linarith [gammaFn_nonneg hqγ.le (oF x)], gammaFn_le hqγ.le (oF x)⟩
  let La : ℝ := q.α₀ * omegaStandard
  let Lb : ℝ := q.β₀ * omegaStandard
  let Lgm : ℝ := q.γ₀ * omegaStandard
  have ha_lip : ∀ x y, |aF x - aF y| ≤ La * ‖x - y‖ := fun x y ↦ by
    dsimp [aF]; rw [alphaFn_def, alphaFn_def, ← mul_sub, abs_mul, abs_of_pos hqα]
    have hsm := smoothHeaviside_lipschitz homega32 (q.oinv - oF x) (q.oinv - oF y)
    rw [show q.oinv - oF x - (q.oinv - oF y) = -(oF x - oF y) by ring, abs_neg] at hsm
    calc q.α₀ * |smoothHeaviside omegaStandard (q.oinv - oF x) -
            smoothHeaviside omegaStandard (q.oinv - oF y)|
        ≤ q.α₀ * (omegaStandard * |oF x - oF y|) := mul_le_mul_of_nonneg_left hsm hqα.le
      _ ≤ q.α₀ * (omegaStandard * (1 * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ho_lip x y) homega32.le) hqα.le
      _ = La * ‖x - y‖ := by ring
  have hb_lip : ∀ x y, |bF x - bF y| ≤ Lb * ‖x - y‖ := fun x y ↦ by
    dsimp [bF]; rw [betaFn_def, betaFn_def, ← mul_sub, abs_mul, abs_of_pos hqβ]
    have hsm := smoothHeaviside_lipschitz homega32 (oF x - q.oinv) (oF y - q.oinv)
    rw [show oF x - q.oinv - (oF y - q.oinv) = oF x - oF y by ring] at hsm
    calc q.β₀ * |smoothHeaviside omegaStandard (oF x - q.oinv) -
            smoothHeaviside omegaStandard (oF y - q.oinv)|
        ≤ q.β₀ * (omegaStandard * |oF x - oF y|) := mul_le_mul_of_nonneg_left hsm hqβ.le
      _ ≤ q.β₀ * (omegaStandard * (1 * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ho_lip x y) homega32.le) hqβ.le
      _ = Lb * ‖x - y‖ := by ring
  have hgfn_lip : ∀ x y, |gfnF x - gfnF y| ≤ Lgm * ‖x - y‖ := fun x y ↦ by
    dsimp [gfnF]; rw [gammaFn_def, gammaFn_def, ← mul_sub, abs_mul, abs_of_pos hqγ]
    have hsm := smoothHeaviside_lipschitz homega32 (q.ohyp - oF x) (q.ohyp - oF y)
    rw [show q.ohyp - oF x - (q.ohyp - oF y) = -(oF x - oF y) by ring, abs_neg] at hsm
    calc q.γ₀ * |smoothHeaviside omegaStandard (q.ohyp - oF x) -
            smoothHeaviside omegaStandard (q.ohyp - oF y)|
        ≤ q.γ₀ * (omegaStandard * |oF x - oF y|) := mul_le_mul_of_nonneg_left hsm hqγ.le
      _ ≤ q.γ₀ * (omegaStandard * (1 * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ho_lip x y) homega32.le) hqγ.le
      _ = Lgm * ‖x - y‖ := by ring
  have h1p_b : ∀ x, |1 - pF x| ≤ 1 := fun x ↦ one_sub_clamp01_abs_le_one _
  have h1i_b : ∀ x, |1 - iF x| ≤ 1 := fun x ↦ one_sub_clamp01_abs_le_one _
  have h1n_b : ∀ x, |1 - nF x| ≤ 1 := fun x ↦ one_sub_clamp01_abs_le_one _
  have h1o_b : ∀ x, |1 - oF x| ≤ 1 := fun x ↦ one_sub_clamp01_abs_le_one _
  have h1p_lip : ∀ x y, |(1 - pF x) - (1 - pF y)| ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [show (1 - pF x) - (1 - pF y) = -(pF x - pF y) by ring, abs_neg]; exact hp_lip x y
  have h1i_lip : ∀ x y, |(1 - iF x) - (1 - iF y)| ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [show (1 - iF x) - (1 - iF y) = -(iF x - iF y) by ring, abs_neg]; exact hi_lip x y
  have h1n_lip : ∀ x y, |(1 - nF x) - (1 - nF y)| ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [show (1 - nF x) - (1 - nF y) = -(nF x - nF y) by ring, abs_neg]; exact hn_lip x y
  have h1o_lip : ∀ x y, |(1 - oF x) - (1 - oF y)| ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [show (1 - oF x) - (1 - oF y) = -(oF x - oF y) by ring, abs_neg]; exact ho_lip x y
  let L_ap : ℝ := (La * 1 + q.α₀ * 1) * 1 + q.α₀ * 1 * 1
  let L_bp : ℝ := (Lb * 1 + q.β₀ * 1) * 1 + q.β₀ * 1 * 1
  let L_gp : ℝ := (Lgm * 1 + q.γ₀ * 1) * 1 + q.γ₀ * 1 * 1
  have hap_b : ∀ x, |aF x * pF x * (1 - iF x)| ≤ q.α₀ * 1 * 1 := fun x ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (ha_b x) (hp_b x) (abs_nonneg _) hqα.le)
      (h1i_b x) (abs_nonneg _) (by positivity)
  have hbp_b : ∀ x, |bF x * iF x * (1 - pF x)| ≤ q.β₀ * 1 * 1 := fun x ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hb_b x) (hi_b x) (abs_nonneg _) hqβ.le)
      (h1p_b x) (abs_nonneg _) (by positivity)
  have hgp_b : ∀ x, |gfnF x * pF x * (1 - nF x)| ≤ q.γ₀ * 1 * 1 := fun x ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hgfn_b x) (hp_b x) (abs_nonneg _) hqγ.le)
      (h1n_b x) (abs_nonneg _) (by positivity)
  have hgi_b : ∀ x, |gfnF x * iF x * (1 - nF x)| ≤ q.γ₀ * 1 * 1 := fun x ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hgfn_b x) (hi_b x) (abs_nonneg _) hqγ.le)
      (h1n_b x) (abs_nonneg _) (by positivity)
  have hap_lip : ∀ x y, |aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y)| ≤
      L_ap * ‖x - y‖ :=
    lipschitz_triple_prod (by positivity) zero_le_one ha_b hp_b h1i_b ha_lip hp_lip h1i_lip
  have hbp_lip : ∀ x y, |bF x * iF x * (1 - pF x) - bF y * iF y * (1 - pF y)| ≤
      L_bp * ‖x - y‖ :=
    lipschitz_triple_prod (by positivity) zero_le_one hb_b hi_b h1p_b hb_lip hi_lip h1p_lip
  have hgp_lip : ∀ x y, |gfnF x * pF x * (1 - nF x) - gfnF y * pF y * (1 - nF y)| ≤
      L_gp * ‖x - y‖ :=
    lipschitz_triple_prod (by positivity) zero_le_one hgfn_b hp_b h1n_b hgfn_lip hp_lip h1n_lip
  have hgi_lip : ∀ x y, |gfnF x * iF x * (1 - nF x) - gfnF y * iF y * (1 - nF y)| ≤
      L_gp * ‖x - y‖ :=
    lipschitz_triple_prod (by positivity) zero_le_one hgfn_b hi_b h1n_b hgfn_lip hi_lip h1n_lip
  have hip_b : ∀ x, |iF x + pF x| ≤ 2 := fun x ↦
    (abs_add_le _ _).trans (by linarith [hi_b x, hp_b x])
  have hip_lip : ∀ x y, |(iF x + pF x) - (iF y + pF y)| ≤ 2 * ‖x - y‖ := fun x y ↦ by
    rw [show (iF x + pF x) - (iF y + pF y) = (iF x - iF y) + (pF x - pF y) by ring]
    exact (abs_add_le _ _).trans (by linarith [hi_lip x y, hp_lip x y])
  let L_gn : ℝ := (Lgm * 2 + q.γ₀ * 2) * 1 + q.γ₀ * 2 * 1
  have hgn_b : ∀ x, |gfnF x * (iF x + pF x) * (1 - nF x)| ≤ q.γ₀ * 2 * 1 := fun x ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hgfn_b x) (hip_b x) (abs_nonneg _) hqγ.le)
      (h1n_b x) (abs_nonneg _) (by positivity)
  have hgn_lip : ∀ x y,
      |gfnF x * (iF x + pF x) * (1 - nF x) - gfnF y * (iF y + pF y) * (1 - nF y)| ≤
        L_gn * ‖x - y‖ :=
    lipschitz_triple_prod (by positivity) (by norm_num) hgfn_b hip_b h1n_b hgfn_lip hip_lip h1n_lip
  have hwg_b : ∀ x, |wF x + gF x| ≤ 2 := fun x ↦
    (abs_add_le _ _).trans (by linarith [hw_b x, hg_b x])
  have hwg_lip : ∀ x y, |(wF x + gF x) - (wF y + gF y)| ≤ 2 * ‖x - y‖ := fun x y ↦ by
    rw [show (wF x + gF x) - (wF y + gF y) = (wF x - wF y) + (gF x - gF y) by ring]
    exact (abs_add_le _ _).trans (by linarith [hw_lip x y, hg_lip x y])
  let δcF : StateVec → ℝ := fun _ ↦ q.δc
  let δsF : StateVec → ℝ := fun _ ↦ q.δs
  have hδc_b : ∀ x, |δcF x| ≤ q.δc := fun _ ↦ (abs_of_pos hqδc).le
  have hδs_b : ∀ x, |δsF x| ≤ q.δs := fun _ ↦ (abs_of_pos hqδs).le
  have hδc_lip : ∀ x y, |δcF x - δcF y| ≤ 0 * ‖x - y‖ := fun _ _ ↦ by
    dsimp [δcF]; simp
  have hδs_lip : ∀ x y, |δsF x - δsF y| ≤ 0 * ‖x - y‖ := fun _ _ ↦ by
    dsimp [δsF]; simp
  let L_ocp : ℝ := (0 * 1 + q.δc * 1) * 1 + q.δc * 1 * 1
  let L_osw : ℝ := (0 * 1 + q.δs * 1) * 2 + q.δs * 1 * 2
  have hocp_b : ∀ x, |q.δc * oF x * pF x| ≤ q.δc * 1 * 1 := fun x ↦ by
    rw [abs_mul, abs_mul, abs_of_pos hqδc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ho_b x) hqδc.le) (hp_b x)
      (abs_nonneg _) (by positivity)
  have hosw_b : ∀ x, |q.δs * (1 - oF x) * (wF x + gF x)| ≤ q.δs * 1 * 2 := fun x ↦ by
    rw [abs_mul, abs_mul, abs_of_pos hqδs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h1o_b x) hqδs.le) (hwg_b x)
      (abs_nonneg _) (by positivity)
  have hocp_lip : ∀ x y, |q.δc * oF x * pF x - q.δc * oF y * pF y| ≤ L_ocp * ‖x - y‖ :=
    lipschitz_triple_prod le_rfl zero_le_one hδc_b ho_b hp_b hδc_lip ho_lip hp_lip
  have hosw_lip : ∀ x y,
      |q.δs * (1 - oF x) * (wF x + gF x) - q.δs * (1 - oF y) * (wF y + gF y)| ≤
        L_osw * ‖x - y‖ :=
    lipschitz_triple_prod le_rfl zero_le_one hδs_b h1o_b hwg_b hδs_lip h1o_lip hwg_lip
  let denF : StateVec → ℝ := fun y ↦ max (wgFloor q wg0) (wF y + gF y)
  have hden_ge : ∀ x, wgFloor q wg0 ≤ denF x := fun x ↦ le_max_left _ _
  have hden_lip : ∀ x y, |denF x - denF y| ≤ 2 * ‖x - y‖ := fun x y ↦ by
    dsimp [denF]
    rw [max_comm (wgFloor q wg0) _, max_comm (wgFloor q wg0) _]
    exact (abs_max_sub_max_le_abs (wF x + gF x) (wF y + gF y) (wgFloor q wg0)).trans
      (hwg_lip x y)
  let rwF : StateVec → ℝ := fun y ↦ if wg0 = 0 then 0 else wF y / denF y
  let rgF : StateVec → ℝ := fun y ↦ if wg0 = 0 then 0 else gF y / denF y
  have hrw_b : ∀ x, |rwF x| ≤ 1 := fun x ↦ by
    dsimp [rwF]
    split_ifs
    · norm_num
    · have hw0 : 0 ≤ wF x := clamp01_nonneg _
      have hden0 : 0 < denF x := hm.trans_le (hden_ge x)
      have hwle : wF x ≤ denF x := (le_add_of_nonneg_right (hg_nn x)).trans (le_max_right _ _)
      rw [abs_of_nonneg (div_nonneg hw0 hden0.le)]
      exact (div_le_one hden0).mpr hwle
  have hrg_b : ∀ x, |rgF x| ≤ 1 := fun x ↦ by
    dsimp [rgF]
    split_ifs
    · norm_num
    · have hg0 : 0 ≤ gF x := hg_nn x
      have hden0 : 0 < denF x := hm.trans_le (hden_ge x)
      have hgle : gF x ≤ denF x :=
        (le_add_of_nonneg_left (clamp01_nonneg _)).trans (le_max_right _ _)
      rw [abs_of_nonneg (div_nonneg hg0 hden0.le)]
      exact (div_le_one hden0).mpr hgle
  let L_rat : ℝ := 1 / wgFloor q wg0 + 1 * 2 / (wgFloor q wg0) ^ 2
  have hL_rat_nn : 0 ≤ L_rat := by positivity
  have hrw_lip : ∀ x y, |rwF x - rwF y| ≤ L_rat * ‖x - y‖ := fun x y ↦ by
    dsimp [rwF]
    split_ifs
    · simp [mul_nonneg hL_rat_nn (norm_nonneg _)]
    · exact lipschitz_div_lower hm zero_le_one hden_ge hw_b hw_lip hden_lip x y
  have hrg_lip : ∀ x y, |rgF x - rgF y| ≤ L_rat * ‖x - y‖ := fun x y ↦ by
    dsimp [rgF]
    split_ifs
    · simp [mul_nonneg hL_rat_nn (norm_nonneg _)]
    · exact lipschitz_div_lower hm zero_le_one hden_ge hg_b hg_lip hden_lip x y
  let rtotF : StateVec → ℝ := fun y ↦ rpF y + riF y
  let B_rtot : ℝ := B_reac + B_reac
  let L_rtot : ℝ := L_reac + L_reac
  have hrtot_b : ∀ x, |rtotF x| ≤ B_rtot := fun x ↦
    (abs_add_le _ _).trans (add_le_add (hrp_b x) (hri_b x))
  have hrtot_lip : ∀ x y, |rtotF x - rtotF y| ≤ L_rtot * ‖x - y‖ := fun x y ↦ by
    rw [show rtotF x - rtotF y = (rpF x - rpF y) + (riF x - riF y) by ring]
    exact (abs_add_le _ _).trans (by linarith [hrp_lip x y, hri_lip x y])
  let L_rwrt : ℝ := L_rat * B_rtot + 1 * L_rtot
  have hrwrt_b : ∀ x, |rwF x * rtotF x| ≤ 1 * B_rtot := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hrw_b x) (hrtot_b x) (abs_nonneg _) zero_le_one
  have hrgrt_b : ∀ x, |rgF x * rtotF x| ≤ 1 * B_rtot := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hrg_b x) (hrtot_b x) (abs_nonneg _) zero_le_one
  have hrwrt_lip : ∀ x y, |rwF x * rtotF x - rwF y * rtotF y| ≤ L_rwrt * ‖x - y‖ :=
    lipschitz_prod_bounded hL_rat_nn hrw_b hrtot_b hrw_lip hrtot_lip
  have hrgrt_lip : ∀ x y, |rgF x * rtotF x - rgF y * rtotF y| ≤ L_rwrt * ‖x - y‖ :=
    lipschitz_prod_bounded hL_rat_nn hrg_b hrtot_b hrg_lip hrtot_lip
  let M_B : ℝ := max (B_reac + q.α₀ * 1 * 1 + q.β₀ * 1 * 1 + q.γ₀ * 1 * 1)
    (max (q.γ₀ * 2 * 1) (max (q.δc * 1 * 1 + q.δs * 1 * 2) (1 * B_rtot)))
  let M_L : ℝ := max (L_reac + L_ap + L_bp + L_gp)
    (max L_gn (max (L_ocp + L_osw) L_rwrt))
  have hMB : 0 ≤ M_B := by positivity
  have hML : 0 ≤ M_L := by positivity
  let B_nn : ℝ≥0 := ⟨Real.sqrt 6 * M_B, by positivity⟩
  let L_nn : ℝ≥0 := ⟨Real.sqrt 6 * M_L, by positivity⟩
  refine ⟨B_nn, L_nn, ?_, ?_⟩
  · intro x
    refine norm_le_sqrt_six_mul_max (homogRHS q wg0 x) hMB fun j ↦ ?_
    fin_cases j <;> dsimp [homogRHS, mkStateVec]
    · rw [← hrp_eq x]
      calc |rpF x - aF x * pF x * (1 - iF x) + bF x * iF x * (1 - pF x) -
              gfnF x * pF x * (1 - nF x)|
          ≤ |rpF x| + |aF x * pF x * (1 - iF x)| + |bF x * iF x * (1 - pF x)| +
              |gfnF x * pF x * (1 - nF x)| := by
            have h1 := abs_sub (rpF x) (aF x * pF x * (1 - iF x))
            have h2 := abs_add_le (rpF x - aF x * pF x * (1 - iF x)) (bF x * iF x * (1 - pF x))
            have h3 := abs_sub (rpF x - aF x * pF x * (1 - iF x) + bF x * iF x * (1 - pF x))
              (gfnF x * pF x * (1 - nF x))
            linarith
        _ ≤ B_reac + q.α₀ * 1 * 1 + q.β₀ * 1 * 1 + q.γ₀ * 1 * 1 :=
            by linarith [hrp_b x, hap_b x, hbp_b x, hgp_b x]
        _ ≤ M_B := le_max_left _ _
    · rw [← hri_eq x]
      calc |riF x + aF x * pF x * (1 - iF x) - bF x * iF x * (1 - pF x) -
              gfnF x * iF x * (1 - nF x)|
          ≤ |riF x| + |aF x * pF x * (1 - iF x)| + |bF x * iF x * (1 - pF x)| +
              |gfnF x * iF x * (1 - nF x)| := by
            have h1 := abs_add_le (riF x) (aF x * pF x * (1 - iF x))
            have h2 := abs_sub (riF x + aF x * pF x * (1 - iF x)) (bF x * iF x * (1 - pF x))
            have h3 := abs_sub (riF x + aF x * pF x * (1 - iF x) - bF x * iF x * (1 - pF x))
              (gfnF x * iF x * (1 - nF x))
            linarith
        _ ≤ B_reac + q.α₀ * 1 * 1 + q.β₀ * 1 * 1 + q.γ₀ * 1 * 1 :=
            by linarith [hri_b x, hap_b x, hbp_b x, hgi_b x]
        _ ≤ M_B := le_max_left _ _
    · exact (hgn_b x).trans ((le_max_left _ _).trans (le_max_right _ _))
    · calc |-(q.δc * oF x * pF x) + q.δs * (1 - oF x) * (wF x + gF x)|
          ≤ |-(q.δc * oF x * pF x)| + |q.δs * (1 - oF x) * (wF x + gF x)| := abs_add_le _ _
        _ = |q.δc * oF x * pF x| + |q.δs * (1 - oF x) * (wF x + gF x)| := by rw [abs_neg]
        _ ≤ q.δc * 1 * 1 + q.δs * 1 * 2 := add_le_add (hocp_b x) (hosw_b x)
        _ ≤ M_B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [← hrp_eq x, ← hri_eq x, abs_neg]
      exact (hrwrt_b x).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · rw [← hrp_eq x, ← hri_eq x, abs_neg]
      exact (hrgrt_b x).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (norm_le_sqrt_six_mul_max (homogRHS q wg0 x - homogRHS q wg0 y)
      (mul_nonneg hML (norm_nonneg _)) fun j ↦ ?_).trans_eq
        (show Real.sqrt 6 * (M_L * ‖x - y‖) = (L_nn : ℝ) * ‖x - y‖ by
          change Real.sqrt 6 * (M_L * ‖x - y‖) = Real.sqrt 6 * M_L * ‖x - y‖; ring)
    fin_cases j <;> dsimp [homogRHS, mkStateVec]
    · rw [← hrp_eq x, ← hrp_eq y]
      have hre : (rpF x - aF x * pF x * (1 - iF x) + bF x * iF x * (1 - pF x) -
            gfnF x * pF x * (1 - nF x)) -
          (rpF y - aF y * pF y * (1 - iF y) + bF y * iF y * (1 - pF y) -
            gfnF y * pF y * (1 - nF y)) =
          (rpF x - rpF y) - (aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y)) +
            (bF x * iF x * (1 - pF x) - bF y * iF y * (1 - pF y)) -
            (gfnF x * pF x * (1 - nF x) - gfnF y * pF y * (1 - nF y)) := by ring
      rw [hre]
      calc |rpF x - rpF y - (aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y)) +
              (bF x * iF x * (1 - pF x) - bF y * iF y * (1 - pF y)) -
              (gfnF x * pF x * (1 - nF x) - gfnF y * pF y * (1 - nF y))|
          ≤ |rpF x - rpF y| + |aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y)| +
              |bF x * iF x * (1 - pF x) - bF y * iF y * (1 - pF y)| +
              |gfnF x * pF x * (1 - nF x) - gfnF y * pF y * (1 - nF y)| := by
            have h1 := abs_sub (rpF x - rpF y)
              (aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y))
            have h2 := abs_add_le (rpF x - rpF y -
                (aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y)))
              (bF x * iF x * (1 - pF x) - bF y * iF y * (1 - pF y))
            have h3 := abs_sub (rpF x - rpF y -
                (aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y)) +
                (bF x * iF x * (1 - pF x) - bF y * iF y * (1 - pF y)))
              (gfnF x * pF x * (1 - nF x) - gfnF y * pF y * (1 - nF y))
            linarith
        _ ≤ (L_reac + L_ap + L_bp + L_gp) * ‖x - y‖ := by
            linarith [hrp_lip x y, hap_lip x y, hbp_lip x y, hgp_lip x y]
        _ ≤ M_L * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [← hri_eq x, ← hri_eq y]
      have hre : (riF x + aF x * pF x * (1 - iF x) - bF x * iF x * (1 - pF x) -
            gfnF x * iF x * (1 - nF x)) -
          (riF y + aF y * pF y * (1 - iF y) - bF y * iF y * (1 - pF y) -
            gfnF y * iF y * (1 - nF y)) =
          (riF x - riF y) + (aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y)) -
            (bF x * iF x * (1 - pF x) - bF y * iF y * (1 - pF y)) -
            (gfnF x * iF x * (1 - nF x) - gfnF y * iF y * (1 - nF y)) := by ring
      rw [hre]
      calc |riF x - riF y + (aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y)) -
              (bF x * iF x * (1 - pF x) - bF y * iF y * (1 - pF y)) -
              (gfnF x * iF x * (1 - nF x) - gfnF y * iF y * (1 - nF y))|
          ≤ |riF x - riF y| + |aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y)| +
              |bF x * iF x * (1 - pF x) - bF y * iF y * (1 - pF y)| +
              |gfnF x * iF x * (1 - nF x) - gfnF y * iF y * (1 - nF y)| := by
            have h1 := abs_add_le (riF x - riF y)
              (aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y))
            have h2 := abs_sub (riF x - riF y +
                (aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y)))
              (bF x * iF x * (1 - pF x) - bF y * iF y * (1 - pF y))
            have h3 := abs_sub (riF x - riF y +
                (aF x * pF x * (1 - iF x) - aF y * pF y * (1 - iF y)) -
                (bF x * iF x * (1 - pF x) - bF y * iF y * (1 - pF y)))
              (gfnF x * iF x * (1 - nF x) - gfnF y * iF y * (1 - nF y))
            linarith
        _ ≤ (L_reac + L_ap + L_bp + L_gp) * ‖x - y‖ := by
            linarith [hri_lip x y, hap_lip x y, hbp_lip x y, hgi_lip x y]
        _ ≤ M_L * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · exact (hgn_lip x y).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
    · have hre : (-(q.δc * oF x * pF x) + q.δs * (1 - oF x) * (wF x + gF x)) -
          (-(q.δc * oF y * pF y) + q.δs * (1 - oF y) * (wF y + gF y)) =
          -(q.δc * oF x * pF x - q.δc * oF y * pF y) +
            (q.δs * (1 - oF x) * (wF x + gF x) - q.δs * (1 - oF y) * (wF y + gF y)) := by ring
      rw [hre]
      calc |-(q.δc * oF x * pF x - q.δc * oF y * pF y) +
              (q.δs * (1 - oF x) * (wF x + gF x) - q.δs * (1 - oF y) * (wF y + gF y))|
          ≤ |-(q.δc * oF x * pF x - q.δc * oF y * pF y)| +
              |q.δs * (1 - oF x) * (wF x + gF x) - q.δs * (1 - oF y) * (wF y + gF y)| :=
            abs_add_le _ _
        _ = |q.δc * oF x * pF x - q.δc * oF y * pF y| +
              |q.δs * (1 - oF x) * (wF x + gF x) - q.δs * (1 - oF y) * (wF y + gF y)| := by
            rw [abs_neg]
        _ ≤ (L_ocp + L_osw) * ‖x - y‖ := by linarith [hocp_lip x y, hosw_lip x y]
        _ ≤ M_L * ‖x - y‖ := mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
            (norm_nonneg _)
    · rw [← hrp_eq x, ← hrp_eq y, ← hri_eq x, ← hri_eq y, neg_sub_neg]
      have hsub := hrwrt_lip y x
      rw [← dist_eq_norm, dist_comm, dist_eq_norm] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (norm_nonneg _))
    · rw [← hrp_eq x, ← hrp_eq y, ← hri_eq x, ← hri_eq y, neg_sub_neg]
      have hsub := hrgrt_lip y x
      rw [← dist_eq_norm, dist_comm, dist_eq_norm] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (norm_nonneg _))

private lemma exists_homogODE_solution (q : ModelParams) (hq : q.IsPhysical)
    (y₀ : StateVec) {wg0 : ℝ} (hwg0 : 0 ≤ wg0) :
    ∃ y : ℝ → StateVec, y 0 = y₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt y (homogRHS q wg0 (y t)) (Set.Icc (0 : ℝ) 1) t := by
  obtain ⟨B, L, hB, hL⟩ := homogRHS_bounded_and_lipschitz q hq hwg0
  have hpl : IsPicardLindelof (fun _ ↦ homogRHS q wg0) (tmin := 0) (tmax := 1)
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ y₀ B 0 B L :=
    IsPicardLindelof.of_time_independent (fun x _ ↦ hB x) (hL.lipschitzOnWith) (by simp)
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma hasDeriv_coord {y : ℝ → StateVec} {f : StateVec} {t : ℝ}
    (hy : HasDerivWithinAt y f (Set.Icc (0 : ℝ) 1) t) (j : Fin 6) :
    HasDerivWithinAt (fun τ ↦ (y τ).ofLp j) (f.ofLp j) (Set.Icc (0 : ℝ) 1) t :=
  (PiLp.proj 2 (fun _ : Fin 6 ↦ ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t hy

private lemma homogODE_box_invariant (q : ModelParams) (hq : q.IsPhysical)
    {p₀ w₀ g₀ : ℝ} (hp₀ : 0 ≤ p₀) (hw₀ : 0 ≤ w₀) (hg₀ : 0 ≤ g₀) (hsum : p₀ + w₀ + g₀ ≤ 1)
    {y : ℝ → StateVec}
    (hy0 : y 0 = mkStateVec p₀ 0 0 1 w₀ g₀)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y (homogRHS q (w₀ + g₀) (y t)) (Set.Icc (0 : ℝ) 1) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (y t).ofLp 0 ∧ 0 ≤ (y t).ofLp 1 ∧ 0 ≤ (y t).ofLp 2 ∧
      (y t).ofLp 0 + (y t).ofLp 1 + (y t).ofLp 2 ≤ 1 ∧
      0 ≤ (y t).ofLp 3 ∧ (y t).ofLp 3 ≤ 1 ∧
      0 ≤ (y t).ofLp 4 ∧ (y t).ofLp 4 ≤ 1 ∧
      0 ≤ (y t).ofLp 5 ∧ (y t).ofLp 5 ≤ 1 := by
  obtain ⟨hqρ, -, hqα, hqβ, hqγ, hqδc, hqδs, -, -, -⟩ := hq.pos_all
  have hy_cont : ContinuousOn y (Set.Icc (0 : ℝ) 1) := fun t ht ↦ (hy t ht).continuousWithinAt
  have hcoord_cont : ∀ j : Fin 6, ContinuousOn (fun τ ↦ (y τ).ofLp j) (Set.Icc (0 : ℝ) 1) :=
    fun j t ht ↦ (hasDeriv_coord (hy t ht) j).continuousWithinAt
  have hp_init : (y 0).ofLp 0 = p₀ := by rw [hy0]; rfl
  have hi_init : (y 0).ofLp 1 = 0 := by rw [hy0]; rfl
  have hn_init : (y 0).ofLp 2 = 0 := by rw [hy0]; rfl
  have ho_init : (y 0).ofLp 3 = 1 := by rw [hy0]; rfl
  have hw_init : (y 0).ofLp 4 = w₀ := by rw [hy0]; rfl
  have hg_init : (y 0).ofLp 5 = g₀ := by rw [hy0]; rfl
  have hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (y t).ofLp 4 := by
    refine nonneg_on_Icc_of_deriv_nonneg (hcoord_cont 4)
      (fun τ hτ ↦ hasDeriv_coord (hy τ hτ) 4) (by linarith) fun τ _ hτle ↦ ?_
    dsimp [homogRHS]
    rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.1]
    have hcw : clamp01 ((y τ).ofLp 4) = 0 := by
      rw [clamp01, min_eq_right (hτle.trans zero_le_one), max_eq_left hτle]
    simp [hcw]
  have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (y t).ofLp 5 := by
    refine nonneg_on_Icc_of_deriv_nonneg (hcoord_cont 5)
      (fun τ hτ ↦ hasDeriv_coord (hy τ hτ) 5) (by linarith) fun τ _ hτle ↦ ?_
    dsimp [homogRHS]
    rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.2]
    by_cases hwg : w₀ + g₀ = 0
    · simp [hwg]
    · have hcg : clamp01 ((y τ).ofLp 5) = 0 := by
        rw [clamp01, min_eq_right (hτle.trans zero_le_one), max_eq_left hτle]
      simp [hwg, hcg]
  have hrhs_rtot_nonneg : ∀ τ : ℝ, 0 ≤
      reacOp q (clamp01 ((y τ).ofLp 4))
        (if w₀ + g₀ = 0 then 0 else clamp01 ((y τ).ofLp 5))
        (clamp01 (clamp01 ((y τ).ofLp 0) + clamp01 ((y τ).ofLp 1) + clamp01 ((y τ).ofLp 2)))
        (clamp01 ((y τ).ofLp 3)) (clamp01 ((y τ).ofLp 0)) +
      reacOp q (clamp01 ((y τ).ofLp 4))
        (if w₀ + g₀ = 0 then 0 else clamp01 ((y τ).ofLp 5))
        (clamp01 (clamp01 ((y τ).ofLp 0) + clamp01 ((y τ).ofLp 1) + clamp01 ((y τ).ofLp 2)))
        (clamp01 ((y τ).ofLp 3)) (clamp01 ((y τ).ofLp 1)) := fun τ ↦ by
    rw [reacOp_def, reacOp_def, reacRate_def]
    have hoc := reacOxygenFactor_nonneg hq.2 (clamp01 ((y τ).ofLp 3))
    have hrr : 0 ≤ q.ρ * clamp01 ((y τ).ofLp 4) +
        q.ρg * (if w₀ + g₀ = 0 then 0 else clamp01 ((y τ).ofLp 5)) := by
      rw [ModelParams.ρg_def]
      have hg0 : 0 ≤ (if w₀ + g₀ = 0 then 0 else clamp01 ((y τ).ofLp 5)) := by
        split_ifs
        · exact le_rfl
        · exact clamp01_nonneg _
      have := mul_nonneg hqρ.le (clamp01_nonneg ((y τ).ofLp 4))
      have := mul_nonneg (show 0 ≤ 0.2 * q.ρ by positivity) hg0
      linarith
    have hc1 : 0 ≤ 1 - clamp01
        (clamp01 ((y τ).ofLp 0) + clamp01 ((y τ).ofLp 1) + clamp01 ((y τ).ofLp 2)) :=
      sub_nonneg.mpr (clamp01_le_one _)
    have hp0 := clamp01_nonneg ((y τ).ofLp 0)
    have hi0 := clamp01_nonneg ((y τ).ofLp 1)
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hoc hrr) hp0) hc1)
      (mul_nonneg (mul_nonneg (mul_nonneg hoc hrr) hi0) hc1)
  have hw_le_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, (y t).ofLp 4 ≤ 1 := fun t ht ↦ by
    have h1w : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ 1 - (y s).ofLp 4)
        (-((homogRHS q (w₀ + g₀) (y τ)).ofLp 4)) (Set.Icc (0 : ℝ) 1) τ := fun τ hτ ↦
      (hasDeriv_coord (hy τ hτ) 4).const_sub 1
    have hnonneg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - (y τ).ofLp 4 := by
      refine nonneg_on_Icc_of_deriv_nonneg ((continuousOn_const.sub (hcoord_cont 4))) h1w
        (by linarith) fun τ _ _ ↦ ?_
      dsimp [homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.1, neg_neg]
      by_cases hwg : w₀ + g₀ = 0
      · simp [hwg]
      · have hden : 0 < max (wgFloor q (w₀ + g₀)) (clamp01 ((y τ).ofLp 4) +
            if w₀ + g₀ = 0 then 0 else clamp01 ((y τ).ofLp 5)) :=
          lt_of_lt_of_le (wgFloor_pos q (add_nonneg hw₀ hg₀)) (le_max_left _ _)
        simp only [hwg, ↓reduceIte]
        have hden' : 0 < max (wgFloor q (w₀ + g₀))
            (clamp01 ((y τ).ofLp 4) + clamp01 ((y τ).ofLp 5)) := by
          simpa [hwg] using hden
        have hrt' : 0 ≤
            reacOp q (clamp01 ((y τ).ofLp 4)) (clamp01 ((y τ).ofLp 5))
              (clamp01 (clamp01 ((y τ).ofLp 0) + clamp01 ((y τ).ofLp 1) + clamp01 ((y τ).ofLp 2)))
              (clamp01 ((y τ).ofLp 3)) (clamp01 ((y τ).ofLp 0)) +
            reacOp q (clamp01 ((y τ).ofLp 4)) (clamp01 ((y τ).ofLp 5))
              (clamp01 (clamp01 ((y τ).ofLp 0) + clamp01 ((y τ).ofLp 1) + clamp01 ((y τ).ofLp 2)))
              (clamp01 ((y τ).ofLp 3)) (clamp01 ((y τ).ofLp 1)) := by
          simpa [hwg] using hrhs_rtot_nonneg τ
        exact mul_nonneg (div_nonneg (clamp01_nonneg _) hden'.le) hrt'
    linarith [hnonneg t ht]
  have hg_le_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, (y t).ofLp 5 ≤ 1 := fun t ht ↦ by
    have h1g : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ 1 - (y s).ofLp 5)
        (-((homogRHS q (w₀ + g₀) (y τ)).ofLp 5)) (Set.Icc (0 : ℝ) 1) τ := fun τ hτ ↦
      (hasDeriv_coord (hy τ hτ) 5).const_sub 1
    have hnonneg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - (y τ).ofLp 5 := by
      refine nonneg_on_Icc_of_deriv_nonneg ((continuousOn_const.sub (hcoord_cont 5))) h1g
        (by linarith) fun τ _ _ ↦ ?_
      dsimp [homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.2, neg_neg]
      by_cases hwg : w₀ + g₀ = 0
      · simp [hwg]
      · have hden : 0 < max (wgFloor q (w₀ + g₀)) (clamp01 ((y τ).ofLp 4) +
            if w₀ + g₀ = 0 then 0 else clamp01 ((y τ).ofLp 5)) :=
          lt_of_lt_of_le (wgFloor_pos q (add_nonneg hw₀ hg₀)) (le_max_left _ _)
        simp only [hwg, ↓reduceIte]
        have hden' : 0 < max (wgFloor q (w₀ + g₀))
            (clamp01 ((y τ).ofLp 4) + clamp01 ((y τ).ofLp 5)) := by
          simpa [hwg] using hden
        have hrt' : 0 ≤
            reacOp q (clamp01 ((y τ).ofLp 4)) (clamp01 ((y τ).ofLp 5))
              (clamp01 (clamp01 ((y τ).ofLp 0) + clamp01 ((y τ).ofLp 1) + clamp01 ((y τ).ofLp 2)))
              (clamp01 ((y τ).ofLp 3)) (clamp01 ((y τ).ofLp 0)) +
            reacOp q (clamp01 ((y τ).ofLp 4)) (clamp01 ((y τ).ofLp 5))
              (clamp01 (clamp01 ((y τ).ofLp 0) + clamp01 ((y τ).ofLp 1) + clamp01 ((y τ).ofLp 2)))
              (clamp01 ((y τ).ofLp 3)) (clamp01 ((y τ).ofLp 1)) := by
          simpa [hwg] using hrhs_rtot_nonneg τ
        exact mul_nonneg (div_nonneg (clamp01_nonneg _) hden'.le) hrt'
    linarith [hnonneg t ht]
  have ho_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (y t).ofLp 3 := by
    refine nonneg_on_Icc_of_deriv_nonneg (hcoord_cont 3)
      (fun τ hτ ↦ hasDeriv_coord (hy τ hτ) 3) (by linarith) fun τ _ hτle ↦ ?_
    dsimp [homogRHS]
    rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.1]
    have hco : clamp01 ((y τ).ofLp 3) = 0 := by
      rw [clamp01, min_eq_right (hτle.trans zero_le_one), max_eq_left hτle]
    have hwg0 : 0 ≤ clamp01 ((y τ).ofLp 4) +
        (if w₀ + g₀ = 0 then 0 else clamp01 ((y τ).ofLp 5)) := by
      refine add_nonneg (clamp01_nonneg _) ?_
      split_ifs
      · exact le_rfl
      · exact clamp01_nonneg _
    rw [hco, mul_zero, zero_mul, neg_zero, zero_add, sub_zero, mul_one]
    exact mul_nonneg hqδs.le hwg0
  have ho_le_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, (y t).ofLp 3 ≤ 1 := fun t ht ↦ by
    have h1o : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ 1 - (y s).ofLp 3)
        (-((homogRHS q (w₀ + g₀) (y τ)).ofLp 3)) (Set.Icc (0 : ℝ) 1) τ := fun τ hτ ↦
      (hasDeriv_coord (hy τ hτ) 3).const_sub 1
    have hnonneg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - (y τ).ofLp 3 := by
      refine nonneg_on_Icc_of_deriv_nonneg (continuousOn_const.sub (hcoord_cont 3)) h1o
        (by linarith) fun τ _ hτle ↦ ?_
      dsimp [homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.1]
      have h1o_le : 1 ≤ (y τ).ofLp 3 := by linarith
      have hco : clamp01 ((y τ).ofLp 3) = 1 := by
        rw [clamp01, min_eq_left h1o_le, max_eq_right zero_le_one]
      rw [hco, sub_self, mul_zero, zero_mul, add_zero, neg_neg, mul_one]
      exact mul_nonneg hqδc.le (clamp01_nonneg _)
    linarith [hnonneg t ht]
  have hp_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (y t).ofLp 0 := by
    refine nonneg_on_Icc_of_deriv_nonneg (hcoord_cont 0)
      (fun τ hτ ↦ hasDeriv_coord (hy τ hτ) 0) (by linarith) fun τ _ hτle ↦ ?_
    dsimp [homogRHS]
    rw [(mkStateVec_ofLp _ _ _ _ _ _).1]
    have hcp : clamp01 ((y τ).ofLp 0) = 0 := by
      rw [clamp01, min_eq_right (hτle.trans zero_le_one), max_eq_left hτle]
    rw [hcp, reacOp_def]
    simp only [mul_zero, zero_mul, sub_zero, mul_one, zero_add]
    exact mul_nonneg (betaFn_nonneg hqβ.le _) (clamp01_nonneg _)
  have hi_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (y t).ofLp 1 := by
    refine nonneg_on_Icc_of_deriv_nonneg (hcoord_cont 1)
      (fun τ hτ ↦ hasDeriv_coord (hy τ hτ) 1) (by linarith) fun τ _ hτle ↦ ?_
    dsimp [homogRHS]
    rw [(mkStateVec_ofLp _ _ _ _ _ _).2.1]
    have hci : clamp01 ((y τ).ofLp 1) = 0 := by
      rw [clamp01, min_eq_right (hτle.trans zero_le_one), max_eq_left hτle]
    rw [hci, reacOp_def]
    simp only [mul_zero, zero_mul, zero_add, sub_zero, mul_one]
    exact mul_nonneg (alphaFn_nonneg hqα.le _) (clamp01_nonneg _)
  have hn_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (y t).ofLp 2 := by
    refine nonneg_on_Icc_of_deriv_nonneg (hcoord_cont 2)
      (fun τ hτ ↦ hasDeriv_coord (hy τ hτ) 2) (by linarith) fun τ _ hτle ↦ ?_
    dsimp [homogRHS]
    rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.1]
    have hcn : clamp01 ((y τ).ofLp 2) = 0 := by
      rw [clamp01, min_eq_right (hτle.trans zero_le_one), max_eq_left hτle]
    rw [hcn, sub_zero, mul_one]
    exact mul_nonneg (gammaFn_nonneg hqγ.le _)
      (add_nonneg (clamp01_nonneg _) (clamp01_nonneg _))
  have hc_le_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, (y t).ofLp 0 + (y t).ofLp 1 + (y t).ofLp 2 ≤ 1 :=
    fun t ht ↦ by
      have hc_cont : ContinuousOn (fun s ↦ 1 - ((y s).ofLp 0 + (y s).ofLp 1 + (y s).ofLp 2))
          (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.sub (((hcoord_cont 0).add (hcoord_cont 1)).add (hcoord_cont 2))
      have hc_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s ↦ 1 - ((y s).ofLp 0 + (y s).ofLp 1 + (y s).ofLp 2))
            (-((homogRHS q (w₀ + g₀) (y τ)).ofLp 0 + (homogRHS q (w₀ + g₀) (y τ)).ofLp 1 +
              (homogRHS q (w₀ + g₀) (y τ)).ofLp 2))
            (Set.Icc (0 : ℝ) 1) τ := fun τ hτ ↦
        (((hasDeriv_coord (hy τ hτ) 0).fun_add (hasDeriv_coord (hy τ hτ) 1)).fun_add
          (hasDeriv_coord (hy τ hτ) 2)).const_sub 1
      have hc0 : 0 ≤ 1 - ((y 0).ofLp 0 + (y 0).ofLp 1 + (y 0).ofLp 2) := by
        rw [hp_init, hi_init, hn_init]; linarith
      have hnonneg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          0 ≤ 1 - ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2) := by
        refine nonneg_on_Icc_of_deriv_nonneg hc_cont hc_deriv hc0 fun τ hτ hτle ↦ ?_
        have hsum1 : 1 ≤ (y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2 := by linarith
        have hcsum1 : 1 ≤ clamp01 ((y τ).ofLp 0) + clamp01 ((y τ).ofLp 1) +
            clamp01 ((y τ).ofLp 2) :=
          clamp01_sum_three_ge_one (hp_nonneg τ hτ) (hi_nonneg τ hτ) (hn_nonneg τ hτ) hsum1
        have hcc1 : clamp01 (clamp01 ((y τ).ofLp 0) + clamp01 ((y τ).ofLp 1) +
            clamp01 ((y τ).ofLp 2)) = 1 := by
          rw [clamp01, min_eq_left hcsum1, max_eq_right zero_le_one]
        dsimp [homogRHS]
        rw [(mkStateVec_ofLp _ _ _ _ _ _).1, (mkStateVec_ofLp _ _ _ _ _ _).2.1,
          (mkStateVec_ofLp _ _ _ _ _ _).2.2.1, hcc1, reacOp_def, reacOp_def]
        exact le_of_eq (by ring)
      linarith [hnonneg t ht]
  exact fun t ht ↦ ⟨hp_nonneg t ht, hi_nonneg t ht, hn_nonneg t ht, hc_le_one t ht,
    ho_nonneg t ht, ho_le_one t ht, hw_nonneg t ht, hw_le_one t ht, hg_nonneg t ht, hg_le_one t ht⟩

private lemma diffOp_const {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : diffOp k (fun _ ↦ c) x = 0 := by
  have hflux : (fun y ↦ k y • spatialGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) y) = 0 := by
    ext y i
    simp [spatialGrad_apply, partialDeriv_const]
  rw [diffOp_def, hflux]
  simp [spatialDiv_apply]

private lemma homogODE_wg_lower (q : ModelParams) (hq : q.IsPhysical)
    {p₀ w₀ g₀ : ℝ} (_hp₀ : 0 ≤ p₀) (_hw₀ : 0 ≤ w₀) (_hg₀ : 0 ≤ g₀) (_hsum : p₀ + w₀ + g₀ ≤ 1)
    (hwg₀ : 0 < w₀ + g₀) {y : ℝ → StateVec}
    (hy0 : y 0 = mkStateVec p₀ 0 0 1 w₀ g₀)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y (homogRHS q (w₀ + g₀) (y t)) (Set.Icc (0 : ℝ) 1) t)
    (hbox : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (y t).ofLp 0 ∧ 0 ≤ (y t).ofLp 1 ∧ 0 ≤ (y t).ofLp 2 ∧
      (y t).ofLp 0 + (y t).ofLp 1 + (y t).ofLp 2 ≤ 1 ∧
      0 ≤ (y t).ofLp 3 ∧ (y t).ofLp 3 ≤ 1 ∧
      0 ≤ (y t).ofLp 4 ∧ (y t).ofLp 4 ≤ 1 ∧
      0 ≤ (y t).ofLp 5 ∧ (y t).ofLp 5 ≤ 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      wgFloor q (w₀ + g₀) ≤ (y t).ofLp 4 + (y t).ofLp 5 := by
  let z : ℝ → ℝ := fun t ↦ Real.exp (2 * q.ρ * t) * ((y t).ofLp 4 + (y t).ofLp 5)
  have hzd : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt z
        (Real.exp (2 * q.ρ * τ) *
          ((2 * q.ρ * ((y τ).ofLp 4 + (y τ).ofLp 5)) +
            ((homogRHS q (w₀ + g₀) (y τ)).ofLp 4 + (homogRHS q (w₀ + g₀) (y τ)).ofLp 5)))
        (Set.Icc (0 : ℝ) 1) τ := fun τ hτ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * q.ρ * s))
        (Real.exp (2 * q.ρ * τ) * (2 * q.ρ)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (2 * q.ρ)).exp
    have hwg_d : HasDerivWithinAt (fun s ↦ (y s).ofLp 4 + (y s).ofLp 5)
        ((homogRHS q (w₀ + g₀) (y τ)).ofLp 4 + (homogRHS q (w₀ + g₀) (y τ)).ofLp 5)
        (Set.Icc (0 : ℝ) 1) τ :=
      (hasDeriv_coord (hy τ hτ) 4).fun_add (hasDeriv_coord (hy τ hτ) 5)
    exact (hexp.hasDerivWithinAt.fun_mul hwg_d).congr_deriv (by ring)
  have hzd_nonneg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Real.exp (2 * q.ρ * τ) *
        ((2 * q.ρ * ((y τ).ofLp 4 + (y τ).ofLp 5)) +
          ((homogRHS q (w₀ + g₀) (y τ)).ofLp 4 + (homogRHS q (w₀ + g₀) (y τ)).ofLp 5)) := by
    intro τ hτ
    obtain ⟨hpτ0, hiτ0, hnτ0, hcτ1, hoτ0, hoτ1, hwτ0, hwτ1, hgτ0, hgτ1⟩ := hbox τ hτ
    have hpτ1 : (y τ).ofLp 0 ≤ 1 := by linarith
    have hiτ1 : (y τ).ofLp 1 ≤ 1 := by linarith
    have hnτ1 : (y τ).ofLp 2 ≤ 1 := by linarith
    have hcτ0 : 0 ≤ (y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2 := by linarith
    have hcp : clamp01 ((y τ).ofLp 0) = (y τ).ofLp 0 := clamp01_eq_self hpτ0 hpτ1
    have hci : clamp01 ((y τ).ofLp 1) = (y τ).ofLp 1 := clamp01_eq_self hiτ0 hiτ1
    have hcn : clamp01 ((y τ).ofLp 2) = (y τ).ofLp 2 := clamp01_eq_self hnτ0 hnτ1
    have hco : clamp01 ((y τ).ofLp 3) = (y τ).ofLp 3 := clamp01_eq_self hoτ0 hoτ1
    have hcw : clamp01 ((y τ).ofLp 4) = (y τ).ofLp 4 := clamp01_eq_self hwτ0 hwτ1
    have hcg : clamp01 ((y τ).ofLp 5) = (y τ).ofLp 5 := clamp01_eq_self hgτ0 hgτ1
    have hcc' : clamp01 ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2) =
        (y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2 := clamp01_eq_self hcτ0 hcτ1
    have hne0 : w₀ + g₀ ≠ 0 := hwg₀.ne'
    dsimp [homogRHS]
    rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.1, (mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.2]
    simp only [hne0, ↓reduceIte, hcp, hci, hcn, hco, hcw, hcg, hcc']
    set wv := (y τ).ofLp 4
    set gv := (y τ).ofLp 5
    set den := max (wgFloor q (w₀ + g₀)) (wv + gv)
    have hden_pos : 0 < den :=
      lt_of_lt_of_le (wgFloor_pos q hwg₀.le) (le_max_left _ _)
    have hwg_le_den : wv + gv ≤ den := le_max_right _ _
    have hfrac_le : (wv + gv) / den ≤ 1 := (div_le_one hden_pos).mpr hwg_le_den
    set Rtot := reacOp q wv gv ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2)
      ((y τ).ofLp 3) ((y τ).ofLp 0) +
      reacOp q wv gv ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2) ((y τ).ofLp 3) ((y τ).ofLp 1)
    have hR_le : Rtot ≤ 2 * q.ρ * (wv + gv) := by
      dsimp [Rtot]
      rw [reacOp_def, reacOp_def, reacRate_def, ModelParams.ρg_def]
      have hqρ := hq.pos_all.1
      have hoc_le := reacOxygenFactor_le_one hq.2 ((y τ).ofLp 3)
      have hoc_nn := reacOxygenFactor_nonneg hq.2 ((y τ).ofLp 3)
      have hrr_le : q.ρ * wv + 0.2 * q.ρ * gv ≤ q.ρ * (wv + gv) := by nlinarith
      have hrr_nn : 0 ≤ q.ρ * wv + 0.2 * q.ρ * gv := by positivity
      have hpi_le : (y τ).ofLp 0 + (y τ).ofLp 1 ≤ 2 := by linarith
      have h1c_le : 1 - ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2) ≤ 1 := by linarith
      have h1c_nn : 0 ≤ 1 - ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2) := by linarith
      have hprod : reacOxygenFactor q ((y τ).ofLp 3) * (q.ρ * wv + 0.2 * q.ρ * gv) *
          ((y τ).ofLp 0 + (y τ).ofLp 1) * (1 - ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2)) ≤
          1 * (q.ρ * (wv + gv)) * 2 * 1 := by
        have h12 : reacOxygenFactor q ((y τ).ofLp 3) * (q.ρ * wv + 0.2 * q.ρ * gv) ≤
            1 * (q.ρ * (wv + gv)) := mul_le_mul hoc_le hrr_le hrr_nn zero_le_one
        have h123 : reacOxygenFactor q ((y τ).ofLp 3) * (q.ρ * wv + 0.2 * q.ρ * gv) *
            ((y τ).ofLp 0 + (y τ).ofLp 1) ≤ 1 * (q.ρ * (wv + gv)) * 2 :=
          mul_le_mul h12 hpi_le (add_nonneg hpτ0 hiτ0) (by nlinarith [hqρ.le, add_nonneg hwτ0 hgτ0])
        exact mul_le_mul h123 h1c_le h1c_nn (by nlinarith [hqρ.le, add_nonneg hwτ0 hgτ0])
      linarith
    have hR_nn : 0 ≤ Rtot := by
      dsimp [Rtot]
      rw [reacOp_def, reacOp_def, reacRate_def, ModelParams.ρg_def]
      have hqρ := hq.pos_all.1
      have hoc_nn := reacOxygenFactor_nonneg hq.2 ((y τ).ofLp 3)
      have hrr_nn : 0 ≤ q.ρ * wv + 0.2 * q.ρ * gv := by positivity
      have h1c_nn : 0 ≤ 1 - ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2) := by linarith
      exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hoc_nn hrr_nn) hpτ0) h1c_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg hoc_nn hrr_nn) hiτ0) h1c_nn)
    have hcombine : -(wv / den * Rtot) + -(gv / den * Rtot) = -((wv + gv) / den * Rtot) := by
      ring
    change 0 ≤ Real.exp (2 * q.ρ * τ) *
      (2 * q.ρ * (wv + gv) + (-(wv / den * Rtot) + -(gv / den * Rtot)))
    rw [hcombine]
    have hbound : (wv + gv) / den * Rtot ≤ 2 * q.ρ * (wv + gv) := by
      calc (wv + gv) / den * Rtot ≤ 1 * Rtot := mul_le_mul_of_nonneg_right hfrac_le hR_nn
        _ = Rtot := one_mul _
        _ ≤ 2 * q.ρ * (wv + gv) := hR_le
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  intro t ht
  have hz_nondec : z 0 ≤ z t := by
    have hcont : ContinuousOn z (Set.Icc (0 : ℝ) t) := fun s hs ↦
      (hzd s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono (Set.Icc_subset_Icc_right ht.2)
    have hd_sub : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt z
        (Real.exp (2 * q.ρ * s) *
          ((2 * q.ρ * ((y s).ofLp 4 + (y s).ofLp 5)) +
            ((homogRHS q (w₀ + g₀) (y s)).ofLp 4 + (homogRHS q (w₀ + g₀) (y s)).ofLp 5))) s :=
      fun s hs ↦
        (hzd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0; exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope z _ hpos hcont hd_sub
      have hcI : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le.trans ht.2⟩
      have hpos_d := hzd_nonneg c hcI
      have hsub : 0 ≤ (z t - z 0) / (t - 0) := hslope ▸ hpos_d
      have ht0 : 0 < t - 0 := sub_pos.mpr hpos
      nlinarith [mul_div_cancel₀ (z t - z 0) ht0.ne']
  have hz0 : z 0 = w₀ + g₀ := by
    dsimp [z]; rw [hy0]; simp [mkStateVec]
  have hmul : w₀ + g₀ ≤ Real.exp (2 * q.ρ * t) * ((y t).ofLp 4 + (y t).ofLp 5) := by
    linarith [hz_nondec, hz0]
  have hinv := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-(2 * q.ρ * t))).le
  have hexp_mul : Real.exp (-(2 * q.ρ * t)) * Real.exp (2 * q.ρ * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hwg_lower : Real.exp (-2 * q.ρ * t) * (w₀ + g₀) ≤ (y t).ofLp 4 + (y t).ofLp 5 := by
    calc Real.exp (-2 * q.ρ * t) * (w₀ + g₀)
        = Real.exp (-(2 * q.ρ * t)) * (w₀ + g₀) := by ring_nf
      _ ≤ Real.exp (-(2 * q.ρ * t)) * (Real.exp (2 * q.ρ * t) * ((y t).ofLp 4 + (y t).ofLp 5)) :=
          hinv
      _ = (Real.exp (-(2 * q.ρ * t)) * Real.exp (2 * q.ρ * t)) * ((y t).ofLp 4 + (y t).ofLp 5) :=
          by ring
      _ = (y t).ofLp 4 + (y t).ofLp 5 := by rw [hexp_mul, one_mul]
  rw [wgFloor]
  split_ifs with h
  · exact absurd h hwg₀.ne'
  · have hexp_le : Real.exp (-2 * q.ρ) ≤ Real.exp (-2 * q.ρ * t) :=
      Real.exp_le_exp.mpr (by nlinarith [hq.pos_all.1.le, ht.1, ht.2])
    have hle1 : Real.exp (-2 * q.ρ) * (w₀ + g₀) / 2 ≤ Real.exp (-2 * q.ρ) * (w₀ + g₀) := by
      have hnn : 0 ≤ Real.exp (-2 * q.ρ) * (w₀ + g₀) := by positivity
      linarith
    have hle2 : Real.exp (-2 * q.ρ) * (w₀ + g₀) ≤ Real.exp (-2 * q.ρ * t) * (w₀ + g₀) :=
      mul_le_mul_of_nonneg_right hexp_le hwg₀.le
    exact hle1.trans (hle2.trans hwg_lower)

/-- For every physical parameter vector `q` and admissible constant tissue composition
`(p₀, w₀, g₀, f₀)` (`p₀, w₀, g₀ ≥ 0`, `p₀ + w₀ + g₀ ≤ 1`, `0 < w₀ + g₀`), there exists a
spatially homogeneous classical solution `s : ForwardState3D` to `IsForwardSolution3D` on
`[0, 1] × [0, 2π]^3` taking values in `[0, 1]` with `c ≤ 1` and `w + g > 0`. -/
theorem exists_spatiallyConst_forwardSolution3D {q : ModelParams} (hq : q.IsPhysical)
    {p₀ w₀ g₀ f₀ : ℝ} (hp₀ : 0 ≤ p₀) (hw₀ : 0 ≤ w₀) (hg₀ : 0 ≤ g₀) (hsum : p₀ + w₀ + g₀ ≤ 1)
    (hwg₀ : 0 < w₀ + g₀) :
    ∃ (s : ForwardState3D) (pt it nt ot wt gt : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsForwardSolution3D q (fun _ ↦ p₀) (fun _ ↦ w₀) (fun _ ↦ g₀) (fun _ ↦ f₀) s
        pt it nt ot wt gt ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        0 ≤ s.p t x ∧ 0 ≤ s.i t x ∧ 0 ≤ s.n t x ∧ s.c t x ≤ 1 ∧
        0 ≤ s.o t x ∧ s.o t x ≤ 1 ∧ 0 ≤ s.w t x ∧ s.w t x ≤ 1 ∧
        0 ≤ s.g t x ∧ s.g t x ≤ 1) := by
  obtain ⟨y, hy0, hy⟩ := exists_homogODE_solution q hq (mkStateVec p₀ 0 0 1 w₀ g₀) hwg₀.le
  have hbox := homogODE_box_invariant q hq hp₀ hw₀ hg₀ hsum hy0 hy
  have hfloor_le := homogODE_wg_lower q hq hp₀ hw₀ hg₀ hsum hwg₀ hy0 hy hbox
  have hwg_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (y t).ofLp 4 + (y t).ofLp 5 := fun t ht ↦
    lt_of_lt_of_le (wgFloor_pos q hwg₀.le) (hfloor_le t ht)
  let s : ForwardState3D := {
    p := fun t _ ↦ (y t).ofLp 0
    i := fun t _ ↦ (y t).ofLp 1
    n := fun t _ ↦ (y t).ofLp 2
    o := fun t _ ↦ (y t).ofLp 3
    w := fun t _ ↦ (y t).ofLp 4
    g := fun t _ ↦ (y t).ofLp 5
    f := fun _ _ ↦ f₀ }
  let pt : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t _ ↦ (homogRHS q (w₀ + g₀) (y t)).ofLp 0
  let it : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t _ ↦ (homogRHS q (w₀ + g₀) (y t)).ofLp 1
  let nt : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t _ ↦ (homogRHS q (w₀ + g₀) (y t)).ofLp 2
  let ot : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t _ ↦ (homogRHS q (w₀ + g₀) (y t)).ofLp 3
  let wt : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t _ ↦ (homogRHS q (w₀ + g₀) (y t)).ofLp 4
  let gt : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t _ ↦ (homogRHS q (w₀ + g₀) (y t)).ofLp 5
  refine ⟨s, pt, it, nt, ot, wt, gt, ?_, ?_⟩
  · refine {
      hasDeriv_p := fun _ _ t ht ↦ hasDeriv_coord (hy t ht) 0
      hasDeriv_i := fun _ _ t ht ↦ hasDeriv_coord (hy t ht) 1
      hasDeriv_n := fun _ _ t ht ↦ hasDeriv_coord (hy t ht) 2
      hasDeriv_o := fun _ _ t ht ↦ hasDeriv_coord (hy t ht) 3
      hasDeriv_w := fun _ _ t ht ↦ hasDeriv_coord (hy t ht) 4
      hasDeriv_g := fun _ _ t ht ↦ hasDeriv_coord (hy t ht) 5
      contDiff_i := fun _ _ ↦ contDiff_const
      contDiff_w := fun _ _ ↦ contDiff_const
      contDiff_g := fun _ _ ↦ contDiff_const
      periodic_p := fun _ _ ↦ IsPeriodicBox.const _
      periodic_i := fun _ _ ↦ IsPeriodicBox.const _
      periodic_n := fun _ _ ↦ IsPeriodicBox.const _
      periodic_o := fun _ _ ↦ IsPeriodicBox.const _
      periodic_w := fun _ _ ↦ IsPeriodicBox.const _
      periodic_g := fun _ _ ↦ IsPeriodicBox.const _
      wg_ne_zero := fun t ht _ _ ↦ (hwg_pos t ht).ne'
      pde_p := fun t ht x _ ↦ ?_
      pde_i := fun t ht x _ ↦ ?_
      pde_n := fun t ht x _ ↦ ?_
      pde_o := fun t ht x _ ↦ ?_
      pde_w := fun t ht x _ ↦ ?_
      pde_g := fun t ht x _ ↦ ?_
      init_p := fun _ _ ↦ by dsimp [s]; rw [hy0]; rfl
      init_i := fun _ _ ↦ by dsimp [s]; rw [hy0]; rfl
      init_n := fun _ _ ↦ by dsimp [s]; rw [hy0]; rfl
      init_o := fun _ _ ↦ by dsimp [s]; rw [hy0]; rfl
      init_w := fun _ _ ↦ by dsimp [s]; rw [hy0]; rfl
      init_g := fun _ _ ↦ by dsimp [s]; rw [hy0]; rfl
      init_f := fun _ _ _ _ ↦ rfl }
    all_goals
      obtain ⟨hpτ0, hiτ0, hnτ0, hcτ1, hoτ0, hoτ1, hwτ0, hwτ1, hgτ0, hgτ1⟩ := hbox t ht
      have hpτ1 : (y t).ofLp 0 ≤ 1 := by linarith
      have hiτ1 : (y t).ofLp 1 ≤ 1 := by linarith
      have hnτ1 : (y t).ofLp 2 ≤ 1 := by linarith
      have hcτ0 : 0 ≤ (y t).ofLp 0 + (y t).ofLp 1 + (y t).ofLp 2 := by linarith
      have hcp : clamp01 ((y t).ofLp 0) = (y t).ofLp 0 := clamp01_eq_self hpτ0 hpτ1
      have hci : clamp01 ((y t).ofLp 1) = (y t).ofLp 1 := clamp01_eq_self hiτ0 hiτ1
      have hcn : clamp01 ((y t).ofLp 2) = (y t).ofLp 2 := clamp01_eq_self hnτ0 hnτ1
      have hco : clamp01 ((y t).ofLp 3) = (y t).ofLp 3 := clamp01_eq_self hoτ0 hoτ1
      have hcw : clamp01 ((y t).ofLp 4) = (y t).ofLp 4 := clamp01_eq_self hwτ0 hwτ1
      have hcg : clamp01 ((y t).ofLp 5) = (y t).ofLp 5 := clamp01_eq_self hgτ0 hgτ1
      have hcc' : clamp01 ((y t).ofLp 0 + (y t).ofLp 1 + (y t).ofLp 2) =
          (y t).ofLp 0 + (y t).ofLp 1 + (y t).ofLp 2 := clamp01_eq_self hcτ0 hcτ1
      have hne0 : w₀ + g₀ ≠ 0 := hwg₀.ne'
      have hmax_eq : max (wgFloor q (w₀ + g₀)) ((y t).ofLp 4 + (y t).ofLp 5) =
          (y t).ofLp 4 + (y t).ofLp 5 := max_eq_right (hfloor_le t ht)
    · rw [ForwardState3D.c_apply]
      dsimp [pt, s, homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).1]
      simp only [hne0, ↓reduceIte, hcp, hci, hcn, hco, hcw, hcg, hcc']
      ring
    · rw [ForwardState3D.c_apply]
      dsimp [it, s, homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.1, diffOp_const]
      simp only [hne0, ↓reduceIte, hcp, hci, hcn, hco, hcw, hcg, hcc']
      ring
    · dsimp [nt, s, homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.1]
      simp only [hcp, hci, hcn, hco]
      ring
    · dsimp [ot, s, homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.1]
      simp only [hne0, ↓reduceIte, hcp, hco, hcw, hcg]
      ring
    · rw [ForwardState3D.c_apply]
      dsimp [wt, s, homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.1, diffOp_const]
      simp only [hne0, ↓reduceIte, hcp, hci, hcn, hco, hcw, hcg, hcc', hmax_eq]
      ring
    · rw [ForwardState3D.c_apply]
      dsimp [gt, s, homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.2, diffOp_const]
      simp only [hne0, ↓reduceIte, hcp, hci, hcn, hco, hcw, hcg, hcc', hmax_eq]
      ring
  · intro t ht _
    exact hbox t ht

/-- For every physical parameter vector `q` and constant initial proliferative tumor concentration
`p₀ ∈ [0, 1]`, there exists a spatially homogeneous classical solution `s : ForwardState1D` to
`IsForwardSolution1D` on `[0, 1] × [0, 2π]` taking values in `[0, 1]` with `c ≤ 1`. -/
theorem exists_spatiallyConst_forwardSolution1D {q : ModelParams} (hq : q.IsPhysical)
    {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) :
    ∃ (s : ForwardState1D) (pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsForwardSolution1D q (fun _ ↦ p₀) s pt it nt ot wt ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        0 ≤ s.p t x ∧ 0 ≤ s.i t x ∧ 0 ≤ s.n t x ∧ s.c t x ≤ 1 ∧
        0 ≤ s.o t x ∧ s.o t x ≤ 1 ∧ 0 ≤ s.w t x ∧ s.w t x ≤ 1) := by
  have hw0 : 0 ≤ 1 - p₀ := sub_nonneg.mpr hp₀1
  obtain ⟨y, hy0, hy⟩ := exists_homogODE_solution q hq (mkStateVec p₀ 0 0 1 (1 - p₀) 0) hw0
  have hy' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y (homogRHS q ((1 - p₀) + 0) (y t)) (Set.Icc (0 : ℝ) 1) t := by
    simpa only [add_zero] using hy
  have hbox := homogODE_box_invariant q hq hp₀0 hw0 le_rfl (by linarith) hy0 hy'
  have hg_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, (y t).ofLp 5 = 0 := by
    by_cases h1p : 1 - p₀ = 0
    · have hcd : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun u ↦ (y u).ofLp 5) 0 (Set.Icc (0 : ℝ) 1) τ := fun τ hτ ↦ by
        have hd := hasDeriv_coord (hy τ hτ) 5
        dsimp [homogRHS] at hd
        rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.2] at hd
        simpa [h1p] using hd
      intro t ht
      have hconst := constant_of_has_deriv_right_zero
        (fun τ hτ ↦ (hcd τ hτ).continuousWithinAt)
        (fun τ hτ ↦ (hcd τ (mem_Icc_of_Ico hτ)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hτ)) t ht
      rw [hconst, hy0]; rfl
    · have hfloor_pos := wgFloor_pos q hw0
      have hdg_nonpos : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          (homogRHS q (1 - p₀) (y τ)).ofLp 5 ≤ 0 := fun τ hτ ↦ by
        obtain ⟨hpτ0, hiτ0, hnτ0, hcτ1, hoτ0, hoτ1, hwτ0, hwτ1, hgτ0, hgτ1⟩ := hbox τ hτ
        have hpτ1 : (y τ).ofLp 0 ≤ 1 := by linarith
        have hiτ1 : (y τ).ofLp 1 ≤ 1 := by linarith
        have hnτ1 : (y τ).ofLp 2 ≤ 1 := by linarith
        have hcτ0 : 0 ≤ (y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2 := by linarith
        have hcp : clamp01 ((y τ).ofLp 0) = (y τ).ofLp 0 := clamp01_eq_self hpτ0 hpτ1
        have hci : clamp01 ((y τ).ofLp 1) = (y τ).ofLp 1 := clamp01_eq_self hiτ0 hiτ1
        have hcn : clamp01 ((y τ).ofLp 2) = (y τ).ofLp 2 := clamp01_eq_self hnτ0 hnτ1
        have hco : clamp01 ((y τ).ofLp 3) = (y τ).ofLp 3 := clamp01_eq_self hoτ0 hoτ1
        have hcw : clamp01 ((y τ).ofLp 4) = (y τ).ofLp 4 := clamp01_eq_self hwτ0 hwτ1
        have hcg : clamp01 ((y τ).ofLp 5) = (y τ).ofLp 5 := clamp01_eq_self hgτ0 hgτ1
        have hcc' : clamp01 ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2) =
            (y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2 := clamp01_eq_self hcτ0 hcτ1
        dsimp [homogRHS]
        rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.2]
        simp only [h1p, ↓reduceIte, hcp, hci, hcn, hco, hcw, hcg, hcc']
        set den := max (wgFloor q (1 - p₀)) ((y τ).ofLp 4 + (y τ).ofLp 5)
        have hden_pos : 0 < den := lt_of_lt_of_le hfloor_pos (le_max_left _ _)
        have hR_nn : 0 ≤
            reacOp q ((y τ).ofLp 4) ((y τ).ofLp 5)
              ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2) ((y τ).ofLp 3) ((y τ).ofLp 0) +
            reacOp q ((y τ).ofLp 4) ((y τ).ofLp 5)
              ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2) ((y τ).ofLp 3) ((y τ).ofLp 1) := by
          rw [reacOp_def, reacOp_def, reacRate_def, ModelParams.ρg_def]
          have hqρ := hq.pos_all.1
          have hoc_nn := reacOxygenFactor_nonneg hq.2 ((y τ).ofLp 3)
          have hrr_nn : 0 ≤ q.ρ * (y τ).ofLp 4 + 0.2 * q.ρ * (y τ).ofLp 5 := by positivity
          have h1c_nn : 0 ≤ 1 - ((y τ).ofLp 0 + (y τ).ofLp 1 + (y τ).ofLp 2) := by linarith
          exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hoc_nn hrr_nn) hpτ0) h1c_nn)
            (mul_nonneg (mul_nonneg (mul_nonneg hoc_nn hrr_nn) hiτ0) h1c_nn)
        exact neg_nonpos.mpr (mul_nonneg (div_nonneg hgτ0 hden_pos.le) hR_nn)
      have hg_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, (y t).ofLp 5 ≤ 0 := fun t ht ↦ by
        have hcd : ContinuousOn (fun u ↦ (y u).ofLp 5) (Set.Icc (0 : ℝ) t) := fun u hu ↦
          (hasDeriv_coord (hy u ⟨hu.1, hu.2.trans ht.2⟩) 5).continuousWithinAt.mono
            (Set.Icc_subset_Icc_right ht.2)
        rcases eq_or_lt_of_le ht.1 with h0 | hpos
        · subst h0; rw [hy0]; rfl
        · have hd_sub : ∀ u ∈ Set.Ioo (0 : ℝ) t,
              HasDerivAt (fun s ↦ (y s).ofLp 5) ((homogRHS q (1 - p₀) (y u)).ofLp 5) u :=
            fun u hu ↦
              (hasDeriv_coord (hy u ⟨hu.1.le, hu.2.le.trans ht.2⟩) 5).hasDerivAt
                (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (y s).ofLp 5) _ hpos
            hcd hd_sub
          have hcI : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le.trans ht.2⟩
          have hnonpos := hdg_nonpos c hcI
          have hdiv : ((y t).ofLp 5 - (y 0).ofLp 5) / (t - 0) ≤ 0 := hslope ▸ hnonpos
          have hg0 : (y 0).ofLp 5 = 0 := by rw [hy0]; rfl
          have ht0 : 0 < t - 0 := sub_pos.mpr hpos
          nlinarith [mul_div_cancel₀ ((y t).ofLp 5 - (y 0).ofLp 5) ht0.ne']
      exact fun t ht ↦ le_antisymm (hg_nonpos t ht) (hbox t ht).2.2.2.2.2.2.2.2.1
  let s : ForwardState1D := {
    p := fun t _ ↦ (y t).ofLp 0
    i := fun t _ ↦ (y t).ofLp 1
    n := fun t _ ↦ (y t).ofLp 2
    o := fun t _ ↦ (y t).ofLp 3
    w := fun t _ ↦ (y t).ofLp 4 }
  let pt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ (homogRHS q (1 - p₀) (y t)).ofLp 0
  let it : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ (homogRHS q (1 - p₀) (y t)).ofLp 1
  let nt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ (homogRHS q (1 - p₀) (y t)).ofLp 2
  let ot : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ (homogRHS q (1 - p₀) (y t)).ofLp 3
  let wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ ↦ (homogRHS q (1 - p₀) (y t)).ofLp 4
  refine ⟨s, pt, it, nt, ot, wt, ?_, ?_⟩
  · refine {
      hasDeriv_p := fun _ _ t ht ↦ hasDeriv_coord (hy t ht) 0
      hasDeriv_i := fun _ _ t ht ↦ hasDeriv_coord (hy t ht) 1
      hasDeriv_n := fun _ _ t ht ↦ hasDeriv_coord (hy t ht) 2
      hasDeriv_o := fun _ _ t ht ↦ hasDeriv_coord (hy t ht) 3
      hasDeriv_w := fun _ _ t ht ↦ hasDeriv_coord (hy t ht) 4
      contDiff_i := fun _ _ ↦ contDiff_const
      contDiff_w := fun _ _ ↦ contDiff_const
      periodic_p := fun _ _ ↦ IsPeriodicBox.const _
      periodic_i := fun _ _ ↦ IsPeriodicBox.const _
      periodic_n := fun _ _ ↦ IsPeriodicBox.const _
      periodic_o := fun _ _ ↦ IsPeriodicBox.const _
      periodic_w := fun _ _ ↦ IsPeriodicBox.const _
      pde_p := fun t ht x _ ↦ ?_
      pde_i := fun t ht x _ ↦ ?_
      pde_n := fun t ht x _ ↦ ?_
      pde_o := fun t ht x _ ↦ ?_
      pde_w := fun t ht x _ ↦ ?_
      init_p := fun _ _ ↦ by dsimp [s]; rw [hy0]; rfl
      init_i := fun _ _ ↦ by dsimp [s]; rw [hy0]; rfl
      init_n := fun _ _ ↦ by dsimp [s]; rw [hy0]; rfl
      init_o := fun _ _ ↦ by dsimp [s]; rw [hy0]; rfl
      init_w := fun _ _ ↦ by dsimp [s]; rw [hy0]; rfl }
    all_goals
      obtain ⟨hpτ0, hiτ0, hnτ0, hcτ1, hoτ0, hoτ1, hwτ0, hwτ1, -, -⟩ := hbox t ht
      have hpτ1 : (y t).ofLp 0 ≤ 1 := by linarith
      have hiτ1 : (y t).ofLp 1 ≤ 1 := by linarith
      have hnτ1 : (y t).ofLp 2 ≤ 1 := by linarith
      have hcτ0 : 0 ≤ (y t).ofLp 0 + (y t).ofLp 1 + (y t).ofLp 2 := by linarith
      have hcp : clamp01 ((y t).ofLp 0) = (y t).ofLp 0 := clamp01_eq_self hpτ0 hpτ1
      have hci : clamp01 ((y t).ofLp 1) = (y t).ofLp 1 := clamp01_eq_self hiτ0 hiτ1
      have hcn : clamp01 ((y t).ofLp 2) = (y t).ofLp 2 := clamp01_eq_self hnτ0 hnτ1
      have hco : clamp01 ((y t).ofLp 3) = (y t).ofLp 3 := clamp01_eq_self hoτ0 hoτ1
      have hcw : clamp01 ((y t).ofLp 4) = (y t).ofLp 4 := clamp01_eq_self hwτ0 hwτ1
      have hgz : (y t).ofLp 5 = 0 := hg_zero t ht
      have hcg : (if 1 - p₀ = 0 then (0 : ℝ) else clamp01 ((y t).ofLp 5)) = 0 := by
        split_ifs
        · rfl
        · rw [hgz, clamp01_eq_self le_rfl zero_le_one]
      have hcc' : clamp01 ((y t).ofLp 0 + (y t).ofLp 1 + (y t).ofLp 2) =
          (y t).ofLp 0 + (y t).ofLp 1 + (y t).ofLp 2 := clamp01_eq_self hcτ0 hcτ1
    · rw [ForwardState1D.c_apply]
      dsimp [pt, s, homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).1, hcg]
      simp only [hcp, hci, hcn, hco, hcw, hcc']
      ring
    · rw [ForwardState1D.c_apply]
      dsimp [it, s, homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.1, diffOp_const, hcg]
      simp only [hcp, hci, hcn, hco, hcw, hcc']
      ring
    · dsimp [nt, s, homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.1]
      simp only [hcp, hci, hcn, hco]
      ring
    · dsimp [ot, s, homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.1, hcg, add_zero]
      simp only [hcp, hco, hcw]
      ring
    · rw [ForwardState1D.c_apply]
      dsimp [wt, s, homogRHS]
      rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.1, diffOp_const, hcg]
      simp only [hcp, hci, hcn, hco, hcw, hcc', add_zero]
      by_cases h1p : 1 - p₀ = 0
      · have hwz : (y t).ofLp 4 = 0 := by
          have hwt0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
              HasDerivWithinAt (fun u ↦ (y u).ofLp 4) 0 (Set.Icc (0 : ℝ) 1) τ := fun τ hτ ↦ by
            have hd := hasDeriv_coord (hy τ hτ) 4
            dsimp [homogRHS] at hd
            rw [(mkStateVec_ofLp _ _ _ _ _ _).2.2.2.2.1] at hd
            simpa [h1p] using hd
          have hconst := constant_of_has_deriv_right_zero
            (fun τ hτ ↦ (hwt0 τ hτ).continuousWithinAt)
            (fun τ hτ ↦ (hwt0 τ (mem_Icc_of_Ico hτ)).mono_of_mem_nhdsWithin
              (Icc_mem_nhdsGE_of_mem hτ)) t ht
          rw [hconst, hy0]
          change 1 - p₀ = 0
          exact h1p
        simp only [h1p, ↓reduceIte, hwz, reacOp_def, reacRate_zero_gray, mul_zero, zero_mul,
          add_zero, neg_zero]
      · have h1p_pos : 0 < (1 - p₀) + 0 := lt_of_le_of_ne (by linarith) fun h ↦ h1p (by linarith)
        have hfloor_le := homogODE_wg_lower q hq hp₀0 hw0 le_rfl (by linarith) h1p_pos hy0 hy' hbox
        have hfl_t : wgFloor q (1 - p₀) ≤ (y t).ofLp 4 := by
          simpa [add_zero, hgz] using hfloor_le t ht
        have hmax_eq : max (wgFloor q (1 - p₀)) ((y t).ofLp 4) = (y t).ofLp 4 :=
          max_eq_right hfl_t
        have hpos_w : 0 < (y t).ofLp 4 := lt_of_lt_of_le (wgFloor_pos q hw0) hfl_t
        simp only [h1p, ↓reduceIte, hmax_eq]
        rw [div_self hpos_w.ne', one_mul]
        ring
  · intro t ht _
    obtain ⟨hpτ0, hiτ0, hnτ0, hcτ1, hoτ0, hoτ1, hwτ0, hwτ1, -, -⟩ := hbox t ht
    exact ⟨hpτ0, hiτ0, hnτ0, hcτ1, hoτ0, hoτ1, hwτ0, hwτ1⟩

end

end Papers.arxiv_2408_13903

