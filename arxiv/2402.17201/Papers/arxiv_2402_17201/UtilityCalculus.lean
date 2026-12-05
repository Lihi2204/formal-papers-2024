module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "A Decentralized Market Mechanism for Energy Communities under
   Operating Envelopes", arXiv:2402.17201 (v1), https://arxiv.org/abs/2402.17201v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Strong

/-!
# Strong Concavity Calculus and Clamped Inverse Marginal Utility

First-order optimality bounds, quantitative strong antitonicity, and the clamped inverse
marginal utility operator `[L⁻¹(μ)]_l^u` for strongly concave differentiable scalar functions
on a closed interval `[l, u]`.

## Main declarations

- `strongConcaveOn_first_order`, `strongConcaveOn_slope_bounds`: first-order quadratic and
  secant-slope bounds for strongly concave differentiable functions on `[l, u]`.
- `margUtil_antitone_quant`, `margUtil_strictAntiOn`, `margUtil_sub_ge_mul`: quantitative
  antitonicity and strict antitonicity of marginal utility.
- `clampedInv`, `clampedInv_mem_Icc`, `clampedInv_eq_left_of_ge`, `clampedInv_eq_right_of_le`,
  `margUtil_clampedInv_of_mem`, `clampedInv_eq_projIcc_of_inv`, `clampedInv_antitone`,
  `clampedInv_strictAntiOn`, `abs_clampedInv_sub_le`, `continuous_clampedInv`,
  `sub_linear_le_sub_of_clampedInv`, `isMaxOn_clampedInv`, `eq_clampedInv_of_isMaxOn`:
  clamped inverse marginal utility and unique maximizer characterization for `y ↦ U y - μ * y`.

## Source correspondence

- `ECmodel.tex` §II-B: inverse marginal utility notation
  `f_{ik} = L_{ik}^{-1}` and clamping `[·]_{d̲}^{d̄}`.
- `appendixB/IndRat.tex:24-26`, `appendixB_v2/MemberLem_v2.tex`,
  `appendixB_v2/BenchmarkLem_v2.tex`: concave secant-slope inequalities and optimal clamped
  consumption characterizations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_17201

open Set Filter
open scoped Topology

section ConcaveUtilityCalculus

/-! ### Strong concavity calculus and clamped inverse marginal utility -/

/-- First-order quadratic upper bound on `[l, u]` for a differentiable `m`-strongly concave
scalar function `U` with derivative `L`. -/
theorem strongConcaveOn_first_order {U L : ℝ → ℝ} {l u m x y : ℝ}
    (hconc : StrongConcaveOn (Set.Icc l u) m U)
    (hderiv : ∀ d ∈ Set.Icc l u, HasDerivAt U (L d) d)
    (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) :
    U y ≤ U x + L x * (y - x) - m / 2 * (y - x) ^ 2 := by
  have hneg : StrongConvexOn (Set.Icc l u) m (-U) := UniformConcaveOn.neg hconc
  have hfd : HasFDerivWithinAt (-U)
      (-ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (L x)) (Set.Icc l u) x :=
    ((hderiv x hx).hasFDerivAt.neg).hasFDerivWithinAt
  have hle := hneg.add_add_le_of_hasFDerivWithinAt hx hy hfd
  simp only [Pi.neg_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hle
  linarith

/-- Concave secant-slope inequality `L x * (y - x) ≥ U y - U x ≥ L y * (y - x)` on `[l, u]`
for `0 ≤ m`. -/
theorem strongConcaveOn_slope_bounds {U L : ℝ → ℝ} {l u m x y : ℝ}
    (hconc : StrongConcaveOn (Set.Icc l u) m U) (hm : 0 ≤ m)
    (hderiv : ∀ d ∈ Set.Icc l u, HasDerivAt U (L d) d)
    (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) :
    L y * (y - x) ≤ U y - U x ∧ U y - U x ≤ L x * (y - x) := by
  have h1 := strongConcaveOn_first_order hconc hderiv hx hy
  have h2 := strongConcaveOn_first_order hconc hderiv hy hx
  have hsq : 0 ≤ m / 2 * (y - x) ^ 2 := by positivity
  have hsq' : 0 ≤ m / 2 * (x - y) ^ 2 := by positivity
  constructor <;> linarith

/-- Quantitative strong antitonicity of the derivative `L` of an `m`-strongly concave function on
`[l, u]`: `m * (y - x) ^ 2 ≤ (L x - L y) * (y - x)`. -/
theorem margUtil_antitone_quant {U L : ℝ → ℝ} {l u m x y : ℝ}
    (hconc : StrongConcaveOn (Set.Icc l u) m U)
    (hderiv : ∀ d ∈ Set.Icc l u, HasDerivAt U (L d) d)
    (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) :
    m * (y - x) ^ 2 ≤ (L x - L y) * (y - x) := by
  have h1 := strongConcaveOn_first_order hconc hderiv hx hy
  have h2 := strongConcaveOn_first_order hconc hderiv hy hx
  have hsq : (x - y) ^ 2 = (y - x) ^ 2 := by ring
  rw [hsq] at h2
  linarith

/-- For `m > 0`, the marginal utility `L` is strictly antitone on `[l, u]`. -/
theorem margUtil_strictAntiOn {U L : ℝ → ℝ} {l u m : ℝ}
    (hm : 0 < m) (hconc : StrongConcaveOn (Set.Icc l u) m U)
    (hderiv : ∀ d ∈ Set.Icc l u, HasDerivAt U (L d) d) :
    StrictAntiOn L (Set.Icc l u) := by
  intro x hx y hy hxy
  have hq := margUtil_antitone_quant hconc hderiv hx hy
  have hpos : 0 < y - x := sub_pos.mpr hxy
  have hmul : 0 < (L x - L y) * (y - x) := lt_of_lt_of_le (by positivity) hq
  have hdiff : 0 < L x - L y := pos_of_mul_pos_left hmul hpos.le
  linarith

/-- For `m ≥ 0` and `l ≤ x ≤ y ≤ u`, `m * (y - x) ≤ L x - L y`. -/
theorem margUtil_sub_ge_mul {U L : ℝ → ℝ} {l u m x y : ℝ}
    (hconc : StrongConcaveOn (Set.Icc l u) m U)
    (hderiv : ∀ d ∈ Set.Icc l u, HasDerivAt U (L d) d)
    (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) (hxy : x ≤ y) :
    m * (y - x) ≤ L x - L y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hq := margUtil_antitone_quant hconc hderiv hx hy
    have hpos : 0 < y - x := sub_pos.mpr hlt
    nlinarith

/-- Canonical clamped inverse marginal utility `[L⁻¹(μ)]_l^u` defined directly from a marginal
utility function `L` on `[l, u]` as the greatest `d ∈ [l, u]` where `L d ≥ μ` (or `l` if none). -/
noncomputable def clampedInv (L : ℝ → ℝ) (l u μ : ℝ) : ℝ :=
  @ite ℝ (∃ d ∈ Set.Icc l u, μ ≤ L d) (Classical.propDecidable _)
    (sSup {d ∈ Set.Icc l u | μ ≤ L d}) l

/-- Defining equation for `clampedInv`. -/
theorem clampedInv_def (L : ℝ → ℝ) (l u μ : ℝ) :
    clampedInv L l u μ =
      @ite ℝ (∃ d ∈ Set.Icc l u, μ ≤ L d) (Classical.propDecidable _)
        (sSup {d ∈ Set.Icc l u | μ ≤ L d}) l := by
  unfold clampedInv; rfl

/-- Lower or upper case helper: `clampedInv` equals `sSup` when the feasible set is nonempty. -/
theorem clampedInv_eq_sSup {L : ℝ → ℝ} {l u μ : ℝ}
    (h : ∃ d ∈ Set.Icc l u, μ ≤ L d) :
    clampedInv L l u μ = sSup {d ∈ Set.Icc l u | μ ≤ L d} := by
  classical
  rw [clampedInv_def]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Lower clamping helper: `clampedInv` equals `l` when `L d < μ` on all of `[l, u]`. -/
theorem clampedInv_eq_left_of_not_exists {L : ℝ → ℝ} {l u μ : ℝ}
    (h : ¬ ∃ d ∈ Set.Icc l u, μ ≤ L d) :
    clampedInv L l u μ = l := by
  classical
  rw [clampedInv_def]
  exact ite_eq_right_iff.mpr fun hy ↦ absurd hy h

/-- `clampedInv L l u μ` always lies in `[l, u]` whenever `l ≤ u`. -/
theorem clampedInv_mem_Icc {L : ℝ → ℝ} {l u μ : ℝ} (hlu : l ≤ u) :
    clampedInv L l u μ ∈ Set.Icc l u := by
  by_cases h : ∃ d ∈ Set.Icc l u, μ ≤ L d
  · rw [clampedInv_eq_sSup h]
    obtain ⟨d₀, hd₀, hL₀⟩ := h
    have hne : {d ∈ Set.Icc l u | μ ≤ L d}.Nonempty := ⟨d₀, hd₀, hL₀⟩
    have hbdd : BddAbove {d ∈ Set.Icc l u | μ ≤ L d} :=
      ⟨u, fun d hd ↦ hd.1.2⟩
    exact ⟨le_csSup_of_le hbdd ⟨hd₀, hL₀⟩ hd₀.1, csSup_le hne fun d hd ↦ hd.1.2⟩
  · rw [clampedInv_eq_left_of_not_exists h]
    exact ⟨le_rfl, hlu⟩

/-- Lower clamping branch: if `L` is strictly antitone on `[l, u]` and `L l ≤ μ`, then
`clampedInv L l u μ = l`. -/
theorem clampedInv_eq_left_of_ge {L : ℝ → ℝ} {l u μ : ℝ} (hlu : l ≤ u)
    (hanti : StrictAntiOn L (Set.Icc l u)) (hμ : L l ≤ μ) :
    clampedInv L l u μ = l := by
  by_cases h : ∃ d ∈ Set.Icc l u, μ ≤ L d
  · rw [clampedInv_eq_sSup h]
    obtain ⟨d₀, hd₀, hL₀⟩ := h
    have hle : ∀ d ∈ {d ∈ Set.Icc l u | μ ≤ L d}, d ≤ l := by
      intro d hd
      by_contra hlt
      have hgt : l < d := lt_of_not_ge hlt
      have := hanti ⟨le_rfl, hlu⟩ hd.1 hgt
      linarith [hd.2]
    exact le_antisymm (csSup_le ⟨d₀, hd₀, hL₀⟩ hle)
      (le_csSup_of_le ⟨u, fun d hd ↦ hd.1.2⟩ ⟨hd₀, hL₀⟩ hd₀.1)
  · exact clampedInv_eq_left_of_not_exists h

/-- Upper clamping branch: if `μ ≤ L u` and `l ≤ u`, then `clampedInv L l u μ = u`. -/
theorem clampedInv_eq_right_of_le {L : ℝ → ℝ} {l u μ : ℝ} (hlu : l ≤ u) (hμ : μ ≤ L u) :
    clampedInv L l u μ = u := by
  have hu : u ∈ {d ∈ Set.Icc l u | μ ≤ L d} := ⟨⟨hlu, le_rfl⟩, hμ⟩
  rw [clampedInv_eq_sSup ⟨u, ⟨hlu, le_rfl⟩, hμ⟩]
  exact le_antisymm (csSup_le ⟨u, hu⟩ fun d hd ↦ hd.1.2)
    (le_csSup ⟨u, fun d hd ↦ hd.1.2⟩ hu)

/-- Interior inverse equation: if `L` is continuous and strictly antitone on `[l, u]` and
`L u ≤ μ ≤ L l`, then `L (clampedInv L l u μ) = μ`. -/
theorem margUtil_clampedInv_of_mem {L : ℝ → ℝ} {l u μ : ℝ} (hlu : l ≤ u)
    (hcont : ContinuousOn L (Set.Icc l u)) (hanti : StrictAntiOn L (Set.Icc l u))
    (hlo : L u ≤ μ) (hhi : μ ≤ L l) :
    L (clampedInv L l u μ) = μ := by
  have himg : Set.Icc (L u) (L l) ⊆ L '' Set.Icc l u :=
    intermediate_value_Icc' hlu hcont
  obtain ⟨d, hd, hLd⟩ := himg ⟨hlo, hhi⟩
  have hcl : clampedInv L l u μ = d := by
    rw [clampedInv_eq_sSup ⟨d, hd, hLd.ge⟩]
    refine le_antisymm (csSup_le ⟨d, hd, hLd.ge⟩ fun y hy ↦ ?_)
      (le_csSup ⟨u, fun y hy ↦ hy.1.2⟩ ⟨hd, hLd.ge⟩)
    by_contra hlt
    have hgt : d < y := lt_of_not_ge hlt
    have := hanti hd hy.1 hgt
    linarith [hy.2]
  rw [hcl, hLd]

/-- Identification of `clampedInv L l u μ` with `[f μ]_l^u` (`Set.projIcc`) for any antitone
inverse `f` of `L`. -/
theorem clampedInv_eq_projIcc_of_inv {L f : ℝ → ℝ} {l u μ : ℝ} (hlu : l ≤ u)
    (hcont : ContinuousOn L (Set.Icc l u)) (hanti : StrictAntiOn L (Set.Icc l u))
    (hinv : ∀ d ∈ Set.Icc l u, f (L d) = d) (hf_anti : Antitone f) :
    clampedInv L l u μ = (Set.projIcc l u hlu (f μ) : ℝ) := by
  by_cases hhi : L l ≤ μ
  · rw [clampedInv_eq_left_of_ge hlu hanti hhi]
    have hfl : f μ ≤ l := by
      have h1 : f μ ≤ f (L l) := hf_anti hhi
      rwa [hinv l ⟨le_rfl, hlu⟩] at h1
    rw [Set.coe_projIcc, min_eq_right (hfl.trans hlu), max_eq_left hfl]
  · by_cases hlo : μ ≤ L u
    · rw [clampedInv_eq_right_of_le hlu hlo]
      have hfu : u ≤ f μ := by
        have h1 : f (L u) ≤ f μ := hf_anti hlo
        rwa [hinv u ⟨hlu, le_rfl⟩] at h1
      rw [Set.coe_projIcc, min_eq_left hfu, max_eq_right hlu]
    · have hlt1 : L u < μ := lt_of_not_ge hlo
      have hlt2 : μ < L l := lt_of_not_ge hhi
      have hL := margUtil_clampedInv_of_mem hlu hcont hanti hlt1.le hlt2.le
      have hmem := clampedInv_mem_Icc (L := L) hlu (μ := μ)
      have hfd : f μ = clampedInv L l u μ := by
        conv_lhs => rw [← hL]
        exact hinv _ hmem
      rw [hfd, Set.coe_projIcc, min_eq_right hmem.2, max_eq_right hmem.1]

/-- Antitonicity of `μ ↦ clampedInv L l u μ` on `ℝ`. -/
theorem clampedInv_antitone (L : ℝ → ℝ) (l u : ℝ) :
    Antitone (clampedInv L l u) := by
  intro μ₁ μ₂ hμ
  by_cases h₁ : ∃ d ∈ Set.Icc l u, μ₁ ≤ L d
  · by_cases h₂ : ∃ d ∈ Set.Icc l u, μ₂ ≤ L d
    · rw [clampedInv_eq_sSup h₂, clampedInv_eq_sSup h₁]
      exact csSup_le_csSup ⟨u, fun d hd ↦ hd.1.2⟩ h₂ fun d hd ↦ ⟨hd.1, hμ.trans hd.2⟩
    · obtain ⟨d, hd, hLd⟩ := h₁
      rw [clampedInv_eq_left_of_not_exists h₂, clampedInv_eq_sSup ⟨d, hd, hLd⟩]
      exact le_csSup_of_le ⟨u, fun x hx ↦ hx.1.2⟩ ⟨hd, hLd⟩ hd.1
  · by_cases h₂ : ∃ d ∈ Set.Icc l u, μ₂ ≤ L d
    · obtain ⟨d, hd, hLd⟩ := h₂
      exact absurd ⟨d, hd, hμ.trans hLd⟩ h₁
    · rw [clampedInv_eq_left_of_not_exists h₂, clampedInv_eq_left_of_not_exists h₁]

/-- Strict antitonicity of `clampedInv L l u` on `[L u, L l]`. -/
theorem clampedInv_strictAntiOn {L : ℝ → ℝ} {l u : ℝ} (hlu : l ≤ u)
    (hcont : ContinuousOn L (Set.Icc l u)) (hanti : StrictAntiOn L (Set.Icc l u)) :
    StrictAntiOn (clampedInv L l u) (Set.Icc (L u) (L l)) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  have hle : clampedInv L l u μ₂ ≤ clampedInv L l u μ₁ := clampedInv_antitone L l u hlt.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hL1 := margUtil_clampedInv_of_mem hlu hcont hanti hμ₁.1 hμ₁.2
  have hL2 := margUtil_clampedInv_of_mem hlu hcont hanti hμ₂.1 hμ₂.2
  rw [← heq] at hL1
  linarith

/-- Quantitative `(1 / m)`-Lipschitz continuity of `μ ↦ clampedInv L l u μ` for an `m`-strongly
concave utility `U` with `0 < m`. -/
theorem abs_clampedInv_sub_le {U L : ℝ → ℝ} {l u m : ℝ} (hlu : l ≤ u) (hm : 0 < m)
    (hconc : StrongConcaveOn (Set.Icc l u) m U)
    (hderiv : ∀ d ∈ Set.Icc l u, HasDerivAt U (L d) d)
    (hcont : ContinuousOn L (Set.Icc l u)) (μ₁ μ₂ : ℝ) :
    |clampedInv L l u μ₁ - clampedInv L l u μ₂| ≤ (1 / m) * |μ₁ - μ₂| := by
  wlog hle : μ₁ ≤ μ₂ with H
  · rw [abs_sub_comm (clampedInv L l u μ₁), abs_sub_comm μ₁ μ₂]
    exact H hlu hm hconc hderiv hcont μ₂ μ₁ (le_of_not_ge hle)
  have hanti : StrictAntiOn L (Set.Icc l u) := margUtil_strictAntiOn hm hconc hderiv
  set d₁ := clampedInv L l u μ₁
  set d₂ := clampedInv L l u μ₂
  have hd1 : d₁ ∈ Set.Icc l u := clampedInv_mem_Icc hlu
  have hd2 : d₂ ∈ Set.Icc l u := clampedInv_mem_Icc hlu
  have hd21 : d₂ ≤ d₁ := clampedInv_antitone L l u hle
  rw [abs_of_nonneg (sub_nonneg.mpr hd21), abs_sub_comm μ₁ μ₂, abs_of_nonneg (sub_nonneg.mpr hle)]
  by_cases h1hi : L l ≤ μ₁
  · have h2hi : L l ≤ μ₂ := h1hi.trans hle
    have e1 : d₁ = l := clampedInv_eq_left_of_ge hlu hanti h1hi
    have e2 : d₂ = l := clampedInv_eq_left_of_ge hlu hanti h2hi
    rw [e1, e2, sub_self]
    positivity
  · by_cases h2lo : μ₂ ≤ L u
    · have h1lo : μ₁ ≤ L u := hle.trans h2lo
      have e1 : d₁ = u := clampedInv_eq_right_of_le hlu h1lo
      have e2 : d₂ = u := clampedInv_eq_right_of_le hlu h2lo
      rw [e1, e2, sub_self]
      positivity
    · have h2gt : L u < μ₂ := lt_of_not_ge h2lo
      have h1lt : μ₁ < L l := lt_of_not_ge h1hi
      have hL2 : L d₂ ≤ μ₂ := by
        by_cases h2hi : L l ≤ μ₂
        · rw [show d₂ = l from clampedInv_eq_left_of_ge hlu hanti h2hi]; exact h2hi
        · rw [margUtil_clampedInv_of_mem hlu hcont hanti h2gt.le (le_of_not_ge h2hi)]
      have hL1 : μ₁ ≤ L d₁ := by
        by_cases h1lo : μ₁ ≤ L u
        · rw [show d₁ = u from clampedInv_eq_right_of_le hlu h1lo]; exact h1lo
        · rw [margUtil_clampedInv_of_mem hlu hcont hanti (le_of_not_ge h1lo) h1lt.le]
      have hsub : m * (d₁ - d₂) ≤ L d₂ - L d₁ :=
        margUtil_sub_ge_mul hconc hderiv hd2 hd1 hd21
      have hle' : m * (d₁ - d₂) ≤ μ₂ - μ₁ := by linarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hm]
      linarith

/-- Continuity of `μ ↦ clampedInv L l u μ` on `ℝ`. -/
theorem continuous_clampedInv {U L : ℝ → ℝ} {l u m : ℝ} (hlu : l ≤ u) (hm : 0 < m)
    (hconc : StrongConcaveOn (Set.Icc l u) m U)
    (hderiv : ∀ d ∈ Set.Icc l u, HasDerivAt U (L d) d)
    (hcont : ContinuousOn L (Set.Icc l u)) :
    Continuous (clampedInv L l u) := by
  let lipConst : NNReal := ⟨1 / m, by positivity⟩
  have hlip : LipschitzWith lipConst (clampedInv L l u) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro μ₁ μ₂
    rw [Real.dist_eq, Real.dist_eq]
    change |clampedInv L l u μ₁ - clampedInv L l u μ₂| ≤ (1 / m) * |μ₁ - μ₂|
    exact abs_clampedInv_sub_le hlu hm hconc hderiv hcont μ₁ μ₂
  exact hlip.continuous

/-- Strong-concavity quadratic gap at `d* = clampedInv L l u μ` for `y ↦ U y - μ * y` on
`[l, u]`. -/
theorem sub_linear_le_sub_of_clampedInv {U L : ℝ → ℝ} {l u m μ y : ℝ}
    (hlu : l ≤ u) (hm : 0 < m)
    (hconc : StrongConcaveOn (Set.Icc l u) m U)
    (hderiv : ∀ d ∈ Set.Icc l u, HasDerivAt U (L d) d)
    (hcont : ContinuousOn L (Set.Icc l u)) (hy : y ∈ Set.Icc l u) :
    U y - μ * y + m / 2 * (y - clampedInv L l u μ) ^ 2 ≤
      U (clampedInv L l u μ) - μ * clampedInv L l u μ := by
  have hanti : StrictAntiOn L (Set.Icc l u) := margUtil_strictAntiOn hm hconc hderiv
  set dStar := clampedInv L l u μ
  have hdStar : dStar ∈ Set.Icc l u := clampedInv_mem_Icc hlu
  have hfo := strongConcaveOn_first_order hconc hderiv hdStar hy
  have hterm : (L dStar - μ) * (y - dStar) ≤ 0 := by
    by_cases hhi : L l ≤ μ
    · have e : dStar = l := clampedInv_eq_left_of_ge hlu hanti hhi
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhi) (sub_nonneg.mpr hy.1)
    · by_cases hlo : μ ≤ L u
      · have e : dStar = u := clampedInv_eq_right_of_le hlu hlo
        rw [e]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hy.2)
      · have hL : L dStar = μ :=
          margUtil_clampedInv_of_mem hlu hcont hanti (le_of_not_ge hlo) (le_of_not_ge hhi)
        rw [hL, sub_self, zero_mul]
  linarith

/-- Optimality of `clampedInv L l u μ` for maximizing `y ↦ U y - μ * y` on `[l, u]`. -/
theorem isMaxOn_clampedInv {U L : ℝ → ℝ} {l u m μ : ℝ}
    (hlu : l ≤ u) (hm : 0 < m)
    (hconc : StrongConcaveOn (Set.Icc l u) m U)
    (hderiv : ∀ d ∈ Set.Icc l u, HasDerivAt U (L d) d)
    (hcont : ContinuousOn L (Set.Icc l u)) :
    IsMaxOn (fun y ↦ U y - μ * y) (Set.Icc l u) (clampedInv L l u μ) := by
  intro y hy
  have hgap := sub_linear_le_sub_of_clampedInv (μ := μ) hlu hm hconc hderiv hcont hy
  have hsq : 0 ≤ m / 2 * (y - clampedInv L l u μ) ^ 2 := by positivity
  change U y - μ * y ≤ U (clampedInv L l u μ) - μ * clampedInv L l u μ
  linarith

/-- Uniqueness of the maximizer of `y ↦ U y - μ * y` on `[l, u]`. -/
theorem eq_clampedInv_of_isMaxOn {U L : ℝ → ℝ} {l u m μ y : ℝ}
    (hlu : l ≤ u) (hm : 0 < m)
    (hconc : StrongConcaveOn (Set.Icc l u) m U)
    (hderiv : ∀ d ∈ Set.Icc l u, HasDerivAt U (L d) d)
    (hcont : ContinuousOn L (Set.Icc l u))
    (hy : y ∈ Set.Icc l u) (hmax : IsMaxOn (fun d ↦ U d - μ * d) (Set.Icc l u) y) :
    y = clampedInv L l u μ := by
  have hgap := sub_linear_le_sub_of_clampedInv (μ := μ) hlu hm hconc hderiv hcont hy
  have hle : U (clampedInv L l u μ) - μ * clampedInv L l u μ ≤ U y - μ * y :=
    hmax (clampedInv_mem_Icc hlu)
  have hsq : m / 2 * (y - clampedInv L l u μ) ^ 2 ≤ 0 := by linarith
  have hsq0 : (y - clampedInv L l u μ) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hsq (half_pos hm)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))

end ConcaveUtilityCalculus

end Papers.arxiv_2402_17201
