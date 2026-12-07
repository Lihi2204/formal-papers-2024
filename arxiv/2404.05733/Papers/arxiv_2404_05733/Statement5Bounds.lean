module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Banjac, Branko Malesevic, Milos
   Micovic, Bojana Mihailovic, Milica Savatovic, "The best possible constants approach for
   Wilker-Cusa-Huygens inequalities via stratification", arXiv:2404.05733 (v2),
   https://arxiv.org/abs/2404.05733v2, DOI: https://doi.org/10.2298/AADM240308012B. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.StratifiedMinimax
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2404_05733.MtpExtra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2404_05733.Errata

/-!
# Improvement of Mortici's Theorem 5 (`arXiv:2404.05733v2`, Statement 5 / Proposition 5)

This module formalizes the improvement of Mortici's Theorem 5 from Section 3 of Banjac,
Malešević, Mićović, Mihailović, and Savatović (`arXiv:2404.05733v2`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Best-possible constants and boundary limits (`A5`, `B5`, `phi5_b`)**: Definitions, strict
   positivity, ordering `A5 < B5`, decimal enclosures (`0.044444 < A5 < 0.044445` and
   `0.076773 < B5 < 0.076774`), and the right-endpoint limit `phi5_b`.
2. **Stratification and monotonicity ratio (`g5`)**: Lemma 10 (`phi5` is decreasingly
   stratified with respect to `p ∈ (0, ∞)` on `(0, π / 2)`), factorization
   `phi5_eq_sub_mul`, derivative `g5_hasDerivAt` via `MtpExtra.f5`, strict monotonicity
   `g5_strictMonoOn`, endpoint limits `g5 → A5` at `0⁺` and `g5 → B5` at `(π / 2)⁻`, and exact
   image `g5 '' Set.Ioo 0 (π / 2) = Set.Ioo A5 B5`.
3. **Statement 5, certified minimax brackets, Proposition 5, and Mortici's Theorem 5**:
   `statement5_i`, `statement5_ii`, `statement5_iii`, `statement5_iv_v` (combining `Errata`'s
   `nike_theorem_of_zero` and `theorem7'_repaired` with `StratifiedMinimax`), certified decimal
   enclosures `statement5_p0_bounds` and `statement5_d0_bounds`, `proposition5`, and
   `theorem5_mortici`.

## Main declarations

* `Papers.arxiv_2404_05733.A5`, `Papers.arxiv_2404_05733.B5`,
  `Papers.arxiv_2404_05733.phi5_b`, `Papers.arxiv_2404_05733.g5`: optimal constants,
  right-endpoint limit, and auxiliary ratio function.
* `Papers.arxiv_2404_05733.lemma10_phi5_decreasinglyStratified`,
  `Papers.arxiv_2404_05733.g5_hasDerivAt`, `Papers.arxiv_2404_05733.g5_strictMonoOn`,
  `Papers.arxiv_2404_05733.g5_tendsto_nhdsGT_zero`,
  `Papers.arxiv_2404_05733.g5_tendsto_nhdsLT_pi_div_two`,
  `Papers.arxiv_2404_05733.g5_range_eq`: stratification, monotonicity, and endpoint limits.
* `Papers.arxiv_2404_05733.statement5_i`, `Papers.arxiv_2404_05733.statement5_ii`,
  `Papers.arxiv_2404_05733.statement5_iii`, `Papers.arxiv_2404_05733.statement5_iv_v`,
  `Papers.arxiv_2404_05733.statement5_p0_bounds`,
  `Papers.arxiv_2404_05733.statement5_d0_bounds`,
  `Papers.arxiv_2404_05733.proposition5`, `Papers.arxiv_2404_05733.theorem5_mortici`:
  Statement 5, minimax parameter/error brackets, Proposition 5, and Mortici's Theorem 5.

## Source correspondence

* `arXiv.TeX` (`arXiv:2404.05733v2`):
  * Theorem 5 (lines 154–159): `theorem5_mortici`
  * Lemma 10 (lines 2014–2025): `lemma10_phi5_decreasinglyStratified`
  * Statement 5 (lines 2027–2134) & remark (line 2301): `A5`, `B5`, `statement5_i`,
    `statement5_ii`, `statement5_iii`, `statement5_iv_v`, `statement5_p0_bounds`,
    `statement5_d0_bounds`
  * Proposition 5 (lines 2139–2151): `proposition5`

## Formalization Notes

None for this section (`arXiv.TeX` lines 154–159, 2012–2151, 2301). See `Errata.lean` for
Section 2 errata; here `statement5_iv_v` invokes the repaired minimax theorems from `Errata.lean`
and `PaperLib.Analysis.Real.StratifiedMinimax`.
-/

namespace Papers.arxiv_2404_05733

public section

open Filter Real Set
open scoped Topology

/-! ### 1. Constants, boundary limit, and basic properties -/

/-- Optimal lower fourth-order constant `A₅ = 2 / 45` for Mortici's Theorem 5. -/
noncomputable def A5 : ℝ := 2 / 45

/-- Definitional expansion of `A5`. -/
theorem A5_def : A5 = 2 / 45 := by rfl

/-- Evaluation formula for `A5`. -/
@[simp]
theorem A5_apply : A5 = 2 / 45 := by rfl

/-- Optimal upper fourth-order constant `B₅ = (4 * π ^ 2 - 32) / π ^ 4` for Mortici's
Theorem 5. -/
noncomputable def B5 : ℝ := (4 * π ^ 2 - 32) / π ^ 4

/-- Definitional expansion of `B5`. -/
theorem B5_def : B5 = (4 * π ^ 2 - 32) / π ^ 4 := by rfl

/-- Evaluation formula for `B5`. -/
@[simp]
theorem B5_apply : B5 = (4 * π ^ 2 - 32) / π ^ 4 := by rfl

/-- Strict positivity of `A5`. -/
theorem A5_pos : 0 < A5 := by
  rw [A5_def]
  norm_num

/-- Strict positivity of `B5`. -/
theorem B5_pos : 0 < B5 := by
  rw [B5_def]
  have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi2 : (3.1415 : ℝ) ^ 2 < π ^ 2 := pow_lt_pow_left₀ hpi (by positivity) (by decide)
  norm_num at hpi2
  exact div_pos (by linarith) (pow_pos Real.pi_pos 4)

/-- Strict ordering `A5 < B5`. -/
theorem A5_lt_B5 : A5 < B5 := by
  rw [A5_def, B5_def, div_lt_div_iff₀ (by norm_num) (pow_pos Real.pi_pos 4)]
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  have hpi2 : (3.1415 : ℝ) ^ 2 < π ^ 2 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  have hpi4 : π ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  norm_num at hpi2 hpi4
  linarith

/-- Decimal enclosure `0.044444 < A5 < 0.044445` from Statement 5 and Proposition 5. -/
theorem A5_bounds : (0.044444 : ℝ) < A5 ∧ A5 < 0.044445 := by
  rw [A5_def]
  norm_num

/-- Decimal enclosure `0.076773 < B5 < 0.076774` from Statement 5 and Proposition 5. -/
theorem B5_bounds : (0.076773 : ℝ) < B5 ∧ B5 < 0.076774 := by
  rw [B5_def]
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < 3.141593 := Real.pi_lt_d6
  have hpi2_lo : (3.141592 : ℝ) ^ 2 < π ^ 2 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  have hpi2_hi : π ^ 2 < (3.141593 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpi4_lo : (3.141592 : ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  have hpi4_hi : π ^ 4 < (3.141593 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  norm_num at hpi2_lo hpi2_hi hpi4_lo hpi4_hi
  constructor
  · rw [lt_div_iff₀ (pow_pos Real.pi_pos 4)]
    linarith
  · rw [div_lt_iff₀ (pow_pos Real.pi_pos 4)]
    linarith

/-- Right-endpoint limit `phi5_b p = lim_{x → (π / 2)⁻} phi5 p x`. -/
noncomputable def phi5_b (p : ℝ) : ℝ :=
  (π / 2) ^ 2 - 2 - p * (π / 2) ^ 4

/-- Unapplied definitional expansion of `phi5_b`. -/
theorem phi5_b_def :
    phi5_b = fun p : ℝ ↦ (π / 2) ^ 2 - 2 - p * (π / 2) ^ 4 := by rfl

/-- Pointwise evaluation formula for `phi5_b`. -/
@[simp]
theorem phi5_b_apply (p : ℝ) :
    phi5_b p = (π / 2) ^ 2 - 2 - p * (π / 2) ^ 4 := by rfl

/-- Factorization `phi5_b p = (B5 - p) * (π / 2) ^ 4`. -/
theorem phi5_b_eq_sub_mul (p : ℝ) : phi5_b p = (B5 - p) * (π / 2) ^ 4 := by
  rw [phi5_b_apply, B5_def]
  field_simp [Real.pi_pos.ne']
  ring

/-- Vanishing of `phi5_b` at `B5`. -/
theorem phi5_b_B5 : phi5_b B5 = 0 := by
  rw [phi5_b_eq_sub_mul, sub_self, zero_mul]

/-- Positivity of `phi5_b p` for `p < B5`. -/
theorem phi5_b_pos {p : ℝ} (hp : p < B5) : 0 < phi5_b p := by
  rw [phi5_b_eq_sub_mul]
  exact mul_pos (sub_pos.mpr hp) (pow_pos (half_pos Real.pi_pos) 4)

/-- Strict antitonicity of `phi5_b` on `ℝ`. -/
theorem phi5_b_strictAnti : StrictAnti phi5_b := by
  intro p₁ p₂ hp
  rw [phi5_b_apply, phi5_b_apply]
  have hpi4 : 0 < (π / 2) ^ 4 := pow_pos (half_pos Real.pi_pos) 4
  nlinarith

/-! ### 2. Stratification and monotonicity of `g5` (Lemma 10) -/

/-- Auxiliary ratio function
`g₅(x) = ((x / sin x) ^ 2 + x / tan x - 2) / x ^ 4` for Statement 5. -/
noncomputable def g5 (x : ℝ) : ℝ :=
  ((x / Real.sin x) ^ 2 + x / Real.tan x - 2) / x ^ 4

/-- Unapplied definitional expansion of `g5`. -/
theorem g5_def :
    g5 = fun x : ℝ ↦ ((x / Real.sin x) ^ 2 + x / Real.tan x - 2) / x ^ 4 := by rfl

/-- Pointwise evaluation formula for `g5`. -/
@[simp]
theorem g5_apply (x : ℝ) :
    g5 x = ((x / Real.sin x) ^ 2 + x / Real.tan x - 2) / x ^ 4 := by rfl

/-- Lemma 10: `phi5` is decreasingly stratified with respect to `p ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem lemma10_phi5_decreasinglyStratified :
    Real.IsDecreasinglyStratified phi5 (Set.Ioi 0) (Set.Ioo 0 (π / 2)) := by
  rw [Real.isDecreasinglyStratified_iff]
  intro x hx p₁ _ p₂ _
  have hx4 : 0 < x ^ 4 := pow_pos hx.1 4
  simp only [phi5_apply]
  constructor <;> intro h <;> nlinarith

/-- Factorization `phi5 p x = (g5 x - p) * x ^ 4` away from `0`. -/
theorem phi5_eq_sub_mul {p x : ℝ} (hx : x ≠ 0) : phi5 p x = (g5 x - p) * x ^ 4 := by
  simp only [phi5_apply, g5_apply]
  field_simp [hx]

/-- Zero equivalence `phi5 p x = 0 ↔ p = g5 x` away from `0`. -/
theorem phi5_eq_zero_iff_eq_g5 {p x : ℝ} (hx : x ≠ 0) : phi5 p x = 0 ↔ p = g5 x := by
  rw [phi5_eq_sub_mul hx, mul_eq_zero, sub_eq_zero, pow_eq_zero_iff (by omega)]
  exact ⟨fun h ↦ (h.resolve_right hx).symm, fun h ↦ Or.inl h.symm⟩

private lemma g5_eq_cos_div_sin (x : ℝ) :
    g5 x = ((x / Real.sin x) ^ 2 + x * Real.cos x / Real.sin x - 2) / x ^ 4 := by
  rw [g5_apply, Real.tan_eq_sin_div_cos, div_div_eq_mul_div]

/-- Exact derivative `HasDerivAt g5 (f5 x / (x ^ 5 * Real.sin x ^ 3)) x` away from zeroes of `x`
and `Real.sin x`. -/
theorem g5_hasDerivAt {x : ℝ} (hx : x ≠ 0) (hsin : Real.sin x ≠ 0) :
    HasDerivAt g5 (f5 x / (x ^ 5 * Real.sin x ^ 3)) x := by
  have hq : HasDerivAt (fun t : ℝ ↦ t / Real.sin t)
      ((1 * Real.sin x - x * Real.cos x) / Real.sin x ^ 2) x :=
    (hasDerivAt_id x).div (Real.hasDerivAt_sin x) hsin
  have hq2 : HasDerivAt (fun t : ℝ ↦ (t / Real.sin t) ^ 2)
      (2 * (x / Real.sin x) * ((1 * Real.sin x - x * Real.cos x) / Real.sin x ^ 2)) x := by
    simpa using hq.fun_pow 2
  have hr : HasDerivAt (fun t : ℝ ↦ t * Real.cos t / Real.sin t)
      (((1 * Real.cos x + x * (-Real.sin x)) * Real.sin x -
        x * Real.cos x * Real.cos x) / Real.sin x ^ 2) x :=
    ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)).div (Real.hasDerivAt_sin x) hsin
  have hnum := ((hq2.fun_add hr).sub_const 2)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 4) ((4 : ℕ) * x ^ 3) x := hasDerivAt_pow 4 x
  refine ((hnum.fun_div hden (pow_ne_zero 4 hx)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall g5_eq_cos_div_sin)).congr_deriv ?_
  rw [f5_apply]
  have hsc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := Real.cos_sq' x
  field_simp [hx, hsin]
  rw [hsc]
  ring

private lemma g5_strictMonoOn_Ioc : StrictMonoOn g5 (Set.Ioc 0 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (π / 2)) ?_ ?_
  · intro x hx
    have hsin : Real.sin x ≠ 0 := by
      rcases hx.2.eq_or_lt with rfl | hlt
      · simp
      · exact (Real.sin_pos_of_mem_Ioo ⟨hx.1, hlt.trans (half_lt_self Real.pi_pos)⟩).ne'
    exact (g5_hasDerivAt hx.1.ne' hsin).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_mem_Ioo ⟨hx.1, hx.2.trans (half_lt_self Real.pi_pos)⟩
    rw [(g5_hasDerivAt hx.1.ne' hsin.ne').deriv]
    exact div_pos (f5_pos hx) (mul_pos (pow_pos hx.1 5) (pow_pos hsin 3))

/-- Strict monotonicity of `g5` on `(0, π / 2)`. -/
theorem g5_strictMonoOn : StrictMonoOn g5 (Set.Ioo 0 (π / 2)) :=
  g5_strictMonoOn_Ioc.mono Set.Ioo_subset_Ioc_self

/-- Right-hand limit `g5 x → A5` as `x → 0⁺`. -/
theorem g5_tendsto_nhdsGT_zero : Tendsto g5 (𝓝[>] 0) (𝓝 A5) := by
  have h := phi5_div_pow_tendsto_nhdsGT_zero 0
  have heq : (fun x : ℝ ↦ phi5 0 x / x ^ 4) = g5 := by
    ext x
    simp only [phi5_apply, g5_apply, zero_mul, sub_zero]
  rw [heq, show (2 / 45 - 0 : ℝ) = A5 by rw [A5_def]; ring] at h
  exact h

private lemma g5_pi_div_two : g5 (π / 2) = B5 := by
  rw [g5_eq_cos_div_sin, B5_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
  field_simp [Real.pi_pos.ne']
  ring

/-- Left-hand limit `g5 x → B5` as `x → (π / 2)⁻`. -/
theorem g5_tendsto_nhdsLT_pi_div_two : Tendsto g5 (𝓝[<] (π / 2)) (𝓝 B5) := by
  rw [← g5_pi_div_two]
  exact (g5_hasDerivAt (half_pos Real.pi_pos).ne' (by simp)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

/-- Strict lower bound `A5 < g5 x` on `(0, π / 2)`. -/
theorem A5_lt_g5 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : A5 < g5 x := by
  let w : ℝ := x / 2
  have hwx : w < x := half_lt_self hx.1
  have hw_mem : w ∈ Set.Ioo 0 (π / 2) := ⟨half_pos hx.1, hwx.trans hx.2⟩
  have hle : A5 ≤ g5 w := by
    refine le_of_tendsto g5_tendsto_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hw_mem.1] with y hy
    exact (g5_strictMonoOn ⟨hy.1, hy.2.trans hw_mem.2⟩ hw_mem hy.2).le
  exact hle.trans_lt (g5_strictMonoOn hw_mem hx hwx)

/-- Strict upper bound `g5 x < B5` on `(0, π / 2)`. -/
theorem g5_lt_B5 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : g5 x < B5 := by
  rw [← g5_pi_div_two]
  exact g5_strictMonoOn_Ioc ⟨hx.1, hx.2.le⟩ ⟨half_pos Real.pi_pos, le_rfl⟩ hx.2

/-- Exact range `g5 '' Set.Ioo 0 (π / 2) = Set.Ioo A5 B5`. -/
theorem g5_range_eq : g5 '' Set.Ioo 0 (π / 2) = Set.Ioo A5 B5 := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨A5_lt_g5 hx, g5_lt_B5 hx⟩
  · intro hp
    have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot_of_exists_gt ⟨π / 2, hpi2⟩
    have : NeBot (𝓝[<] (π / 2)) := nhdsLT_neBot_of_exists_lt ⟨0, hpi2⟩
    obtain ⟨u, hu_lt, hu_Ioo⟩ := Filter.Eventually.exists
      ((g5_tendsto_nhdsGT_zero.eventually (Iio_mem_nhds hp.1)).and (Ioo_mem_nhdsGT hpi2))
    obtain ⟨v, hv_gt, hv_Ioo⟩ := Filter.Eventually.exists
      ((g5_tendsto_nhdsLT_pi_div_two.eventually (Ioi_mem_nhds hp.2)).and (Ioo_mem_nhdsLT hpi2))
    have huv : u < v := by
      by_contra hvu
      rcases (le_of_not_gt hvu).eq_or_lt with rfl | hlt
      · linarith
      · have := g5_strictMonoOn hv_Ioo hu_Ioo hlt
        linarith
    have hcont : ContinuousOn g5 (Set.Icc u v) := fun y hy ↦ by
      have hy0 : 0 < y := lt_of_lt_of_le hu_Ioo.1 hy.1
      have hsin : Real.sin y ≠ 0 := (Real.sin_pos_of_mem_Ioo
        ⟨hy0, (hy.2.trans_lt hv_Ioo.2).trans (half_lt_self Real.pi_pos)⟩).ne'
      exact (g5_hasDerivAt hy0.ne' hsin).continuousAt.continuousWithinAt
    obtain ⟨x₀, hx₀_uv, hx₀_eq⟩ := intermediate_value_Icc huv.le hcont ⟨hu_lt.le, hv_gt.le⟩
    exact ⟨x₀, ⟨hu_Ioo.1.trans_le hx₀_uv.1, hx₀_uv.2.trans_lt hv_Ioo.2⟩, hx₀_eq⟩

/-! ### 3. Statement 5, Proposition 5, and Mortici's Theorem 5 -/

/-- Statement 5(i): for `p ∈ (0, A₅]`,
`2 + p * x ^ 4 ≤ 2 + A₅ * x ^ 4 < (x / sin x) ^ 2 + x / tan x` holds on `(0, π / 2)`. -/
theorem statement5_i :
    ∀ p ∈ Set.Ioc 0 A5, ∀ x ∈ Set.Ioo 0 (π / 2),
      2 + p * x ^ 4 ≤ 2 + A5 * x ^ 4 ∧
        2 + A5 * x ^ 4 < (x / Real.sin x) ^ 2 + x / Real.tan x := by
  intro p hp x hx
  have hp' : p ≤ A5 := hp.2
  have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx.1.le 4
  refine ⟨by nlinarith, ?_⟩
  have hpos : 0 < phi5 A5 x := by
    rw [phi5_eq_sub_mul hx.1.ne']
    exact mul_pos (sub_pos.mpr (A5_lt_g5 hx)) (pow_pos hx.1 4)
  rw [phi5_apply] at hpos
  linarith

/-- Statement 5(ii): for `p ∈ (A₅, B₅)`, `phi5 p` has a unique zero `x₀ ∈ (0, π / 2)`,
negative on `(0, x₀)` and positive on `(x₀, π / 2)`. -/
theorem statement5_ii :
    ∀ p ∈ Set.Ioo A5 B5, ∃! x₀ ∈ Set.Ioo 0 (π / 2),
      phi5 p x₀ = 0 ∧
      (∀ x ∈ Set.Ioo 0 x₀, (x / Real.sin x) ^ 2 + x / Real.tan x < 2 + p * x ^ 4) ∧
      (∀ x ∈ Set.Ioo x₀ (π / 2), 2 + p * x ^ 4 < (x / Real.sin x) ^ 2 + x / Real.tan x) := by
  intro p hp
  have hx₀_mem : p ∈ g5 '' Set.Ioo 0 (π / 2) := by
    rw [g5_range_eq]
    exact hp
  obtain ⟨x₀, hx₀_Ioo, hx₀_eq⟩ := hx₀_mem
  refine ⟨x₀, ⟨hx₀_Ioo, (phi5_eq_zero_iff_eq_g5 hx₀_Ioo.1.ne').mpr hx₀_eq.symm, ?_, ?_⟩, ?_⟩
  · intro x hx
    have hx_Ioo : x ∈ Set.Ioo 0 (π / 2) := ⟨hx.1, hx.2.trans hx₀_Ioo.2⟩
    have hg : g5 x < p := by
      rw [← hx₀_eq]
      exact g5_strictMonoOn hx_Ioo hx₀_Ioo hx.2
    have hphi : phi5 p x < 0 := by
      rw [phi5_eq_sub_mul hx.1.ne']
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hg) (pow_pos hx.1 4)
    rw [phi5_apply] at hphi
    linarith
  · intro x hx
    have hx_Ioo : x ∈ Set.Ioo 0 (π / 2) := ⟨hx₀_Ioo.1.trans hx.1, hx.2⟩
    have hg : p < g5 x := by
      rw [← hx₀_eq]
      exact g5_strictMonoOn hx₀_Ioo hx_Ioo hx.1
    have hphi : 0 < phi5 p x := by
      rw [phi5_eq_sub_mul hx_Ioo.1.ne']
      exact mul_pos (sub_pos.mpr hg) (pow_pos hx_Ioo.1 4)
    rw [phi5_apply] at hphi
    linarith
  · intro y ⟨hy_Ioo, hy_zero, _⟩
    have hy_eq : g5 y = p := ((phi5_eq_zero_iff_eq_g5 hy_Ioo.1.ne').mp hy_zero).symm
    rcases lt_trichotomy y x₀ with hlt | rfl | hgt
    · have h1 : g5 y < g5 x₀ := g5_strictMonoOn hy_Ioo hx₀_Ioo hlt
      rw [hy_eq, hx₀_eq] at h1
      exact absurd h1 (lt_irrefl p)
    · rfl
    · have h1 : g5 x₀ < g5 y := g5_strictMonoOn hx₀_Ioo hy_Ioo hgt
      rw [hy_eq, hx₀_eq] at h1
      exact absurd h1 (lt_irrefl p)

/-- Statement 5(iii): for `p ∈ [B₅, ∞)`,
`(x / sin x) ^ 2 + x / tan x < 2 + B₅ * x ^ 4 ≤ 2 + p * x ^ 4` holds on `(0, π / 2)`. -/
theorem statement5_iii :
    ∀ p ∈ Set.Ici B5, ∀ x ∈ Set.Ioo 0 (π / 2),
      (x / Real.sin x) ^ 2 + x / Real.tan x < 2 + B5 * x ^ 4 ∧
        2 + B5 * x ^ 4 ≤ 2 + p * x ^ 4 := by
  intro p hp x hx
  have hp' : B5 ≤ p := hp
  have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx.1.le 4
  refine ⟨?_, by nlinarith⟩
  have hlt : phi5 B5 x < 0 := by
    rw [phi5_eq_sub_mul hx.1.ne']
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (g5_lt_B5 hx)) (pow_pos hx.1 4)
  rw [phi5_apply] at hlt
  linarith

private lemma phi5_abs_bddAbove (p : ℝ) :
    BddAbove ((fun x ↦ |phi5 p x|) '' Set.Ioo 0 (π / 2)) := by
  refine ⟨(π / 2) ^ 2 + π / 2 + 2 + |p| * (π / 2) ^ 4, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_mem_Ioo ⟨hx.1, hx.2.trans (half_lt_self Real.pi_pos)⟩
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
  have hjordan : 2 / π * x ≤ Real.sin x := Real.mul_le_sin hx.1.le hx.2.le
  have hq_le : x / Real.sin x ≤ π / 2 := by
    rw [div_le_iff₀ hsin_pos]
    have hmul := mul_le_mul_of_nonneg_left hjordan (half_pos Real.pi_pos).le
    have hid : π / 2 * (2 / π * x) = x := by field_simp [Real.pi_pos.ne']
    linarith
  have hq_nn : 0 ≤ x / Real.sin x := div_nonneg hx.1.le hsin_pos.le
  have hq2_le : (x / Real.sin x) ^ 2 ≤ (π / 2) ^ 2 := by nlinarith
  have htan_eq : x / Real.tan x = (x / Real.sin x) * Real.cos x := by
    rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, mul_div_right_comm]
  have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
  have htan_nn : 0 ≤ x / Real.tan x := by
    rw [htan_eq]
    exact mul_nonneg hq_nn hcos_pos.le
  have htan_le : x / Real.tan x ≤ π / 2 := by
    rw [htan_eq]
    calc (x / Real.sin x) * Real.cos x ≤ (x / Real.sin x) * 1 :=
          mul_le_mul_of_nonneg_left hcos_le hq_nn
      _ = x / Real.sin x := mul_one _
      _ ≤ π / 2 := hq_le
  have hpx4 : |p * x ^ 4| ≤ |p| * (π / 2) ^ 4 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1.le 4)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le 4) (abs_nonneg p)
  dsimp only
  rw [phi5_apply]
  have htri : |(x / Real.sin x) ^ 2 + x / Real.tan x - 2 - p * x ^ 4| ≤
      |(x / Real.sin x) ^ 2| + |x / Real.tan x| + 2 + |p * x ^ 4| := by
    have h1 : |(x / Real.sin x) ^ 2 + x / Real.tan x - 2 - p * x ^ 4| ≤
        |(x / Real.sin x) ^ 2 + x / Real.tan x - 2| + |p * x ^ 4| := by
      have h1' := abs_add_le ((x / Real.sin x) ^ 2 + x / Real.tan x - 2) (-(p * x ^ 4))
      rw [← sub_eq_add_neg, abs_neg] at h1'
      exact h1'
    have h2 : |(x / Real.sin x) ^ 2 + x / Real.tan x - 2| ≤
        |(x / Real.sin x) ^ 2 + x / Real.tan x| + 2 := by
      have h2' := abs_add_le ((x / Real.sin x) ^ 2 + x / Real.tan x) (-2)
      rw [← sub_eq_add_neg, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2'
      exact h2'
    have h3 := abs_add_le ((x / Real.sin x) ^ 2) (x / Real.tan x)
    linarith
  rw [abs_of_nonneg (sq_nonneg (x / Real.sin x)), abs_of_nonneg htan_nn] at htri
  linarith

private lemma phi5_nike_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo A5 B5) :
    ∃ t ∈ Set.Ioo 0 (π / 2),
      (∀ x ∈ Set.Ioo 0 (π / 2), x ≠ t → phi5 p t < phi5 p x) ∧
      IsLocalMin (phi5 p) t ∧
      ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi5 p) u → u = t := by
  have hpA : 2 / 45 < p := by rw [← A5_def]; exact hp.1
  have hpB : p < (4 * π ^ 2 - 32) / π ^ 4 := by rw [← B5_def]; exact hp.2
  obtain ⟨x₀, hx₀_mem, _, _, _, _, t, ht_mem, ht_min, _, hmin, hextr⟩ :=
    nike_theorem_of_zero (half_pos Real.pi_pos) (by decide : 2 ≤ 5)
      (fun k _ ↦ phi5_differentiableOn_iteratedDeriv p k)
      (fun x hx ↦ phi5_iteratedDeriv_five_pos p hx)
      (phi5_iteratedDeriv_neg_nhdsGT hpA) (phi5_iteratedDeriv_pos_nhdsLT hpB)
  exact ⟨t, ⟨ht_mem.1, ht_mem.2.trans hx₀_mem.2⟩, ht_min, hmin, hextr⟩

/-- Statement 5(iv)–(v): existence, uniqueness on `(A₅, B₅)`, equioscillation bounds, and global
`Set.Ioi 0` minimax optimality for `phi5`. -/
theorem statement5_iv_v :
    (∃! p₀ ∈ Set.Ioo A5 B5, ∃ t₀ ∈ Set.Ioo 0 (π / 2), IsLocalMin (phi5 p₀) t₀ ∧
      (∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi5 p₀) u → u = t₀) ∧
      |phi5 p₀ t₀| = phi5_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo A5 B5, ∀ t₀ ∈ Set.Ioo 0 (π / 2), IsLocalMin (phi5 p₀) t₀ →
      (∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi5 p₀) u → u = t₀) →
      |phi5 p₀ t₀| = phi5_b p₀ →
      0 < phi5_b p₀ ∧ phi5 p₀ t₀ < 0 ∧
      (∀ x ∈ Set.Ioo 0 (π / 2), |phi5 p₀ x| ≤ phi5_b p₀) ∧
      sSup ((fun x ↦ |phi5 p₀ x|) '' Set.Ioo 0 (π / 2)) = phi5_b p₀ ∧
      (∀ p ∈ Set.Ioi 0, ∀ M : ℝ, (∀ x ∈ Set.Ioo 0 (π / 2), |phi5 p x| ≤ M) →
        phi5_b p₀ ≤ M) ∧
      |phi5 p₀ t₀| =
        sInf ((fun p ↦ sSup ((fun x ↦ |phi5 p x|) '' Set.Ioo 0 (π / 2))) '' Set.Ioi 0)) := by
  have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
  have hcont_x : ∀ p ∈ Set.Icc A5 B5, ContinuousOn (phi5 p) (Set.Ioo 0 (π / 2)) :=
    fun p _ ↦ phi5_continuousOn p
  have hcont_p : ∀ x ∈ Set.Ioo 0 (π / 2), ContinuousOn (fun p ↦ phi5 p x) (Set.Icc A5 B5) :=
    fun x _ ↦ ((continuous_const.sub (continuous_id.mul continuous_const) :
      Continuous fun p : ℝ ↦
        ((x / Real.sin x) ^ 2 + x / Real.tan x - 2) - p * x ^ 4).congr
      fun p ↦ by simp [phi5_apply]).continuousOn
  have hcont_b : ContinuousOn phi5_b (Set.Icc A5 B5) :=
    ((continuous_const.sub (continuous_id.mul continuous_const) :
      Continuous fun p : ℝ ↦ (π / 2) ^ 2 - 2 - p * (π / 2) ^ 4).congr
      fun p ↦ by simp [phi5_b_apply]).continuousOn
  have hb : ∀ p ∈ Set.Icc A5 B5, Tendsto (phi5 p) (𝓝[<] (π / 2)) (𝓝 (phi5_b p)) := fun p _ ↦ by
    simpa [phi5_b_apply] using phi5_tendsto_nhdsLT_pi_div_two p
  have hd_lt : ∃ x ∈ Set.Ioo 0 (π / 2), phi5 B5 x < -phi5_b B5 := by
    have h1 : (1 : ℝ) ∈ Set.Ioo 0 (π / 2) := ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩
    have hphi : phi5 B5 1 < 0 := by
      have := (statement5_iii B5 le_rfl 1 h1).1
      rw [phi5_apply]
      linarith
    exact ⟨1, h1, by rw [phi5_b_B5, neg_zero]; exact hphi⟩
  have hc_pos : 0 < phi5_b A5 := phi5_b_pos A5_lt_B5
  have hc_lt : ∀ x ∈ Set.Ioo 0 (π / 2), -phi5_b A5 < phi5 A5 x := fun x hx ↦ by
    have hpos : 0 < phi5 A5 x := by
      have := (statement5_i A5 ⟨A5_pos, le_rfl⟩ x hx).2
      rw [phi5_apply]
      linarith
    linarith [hc_pos]
  have hlextr : ∀ p ∈ Set.Ioo A5 B5, ∃ t ∈ Set.Ioo 0 (π / 2),
      IsLocalMin (phi5 p) t ∧ ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi5 p) u → u = t := by
    intro p hp
    obtain ⟨t, ht, _, hmin, hextr⟩ := phi5_nike_of_mem_Ioo hp
    exact ⟨t, ht, hmin, hextr⟩
  obtain ⟨huniq, hprop⟩ :=
    theorem7'_repaired hpi2 A5_pos A5_lt_B5
      lemma10_phi5_decreasinglyStratified hcont_x hcont_p (phi5_tendsto_nhdsGT_zero A5)
      (phi5_tendsto_nhdsGT_zero B5) hb hcont_b hlextr hd_lt hc_pos hc_lt
  obtain ⟨_, hinf⟩ := Real.minimax_sInf_sSup_of_decreasinglyStratified hpi2 A5_pos A5_lt_B5
    lemma10_phi5_decreasinglyStratified hcont_x hcont_p (phi5_tendsto_nhdsGT_zero A5)
    (phi5_tendsto_nhdsGT_zero B5) hb hcont_b hlextr hd_lt hc_pos hc_lt
    (fun p _ ↦ phi5_abs_bddAbove p)
  refine ⟨huniq, fun p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀ ↦ ?_⟩
  obtain ⟨hb_pos, hneg₀, hle₀, hsup₀, hopt⟩ := hprop p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀
  exact ⟨hb_pos, hneg₀, hle₀, hsup₀, hopt, hinf p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀⟩

/-! ### 4. Certified rational brackets for `p₀` and `d₀` -/

private lemma sinMaclaurinPoly_five_eq (t : ℝ) :
    Real.sinMaclaurinPoly 5 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  conv_lhs =>
    rw [show (5 : ℕ) = 4 + 1 from rfl, Real.sinMaclaurinPoly_succ, Real.sinMaclaurinPoly_four]
  norm_num [Nat.factorial]

private lemma sinMaclaurinPoly_six_eq (t : ℝ) :
    Real.sinMaclaurinPoly 6 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 := by
  conv_lhs =>
    rw [show (6 : ℕ) = 5 + 1 from rfl, Real.sinMaclaurinPoly_succ, sinMaclaurinPoly_five_eq]
  norm_num [Nat.factorial]; ring

private lemma sinMaclaurinPoly_seven_eq (t : ℝ) :
    Real.sinMaclaurinPoly 7 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800 := by
  conv_lhs =>
    rw [show (7 : ℕ) = 6 + 1 from rfl, Real.sinMaclaurinPoly_succ, sinMaclaurinPoly_six_eq]
  norm_num [Nat.factorial]

private lemma sinMaclaurinPoly_eight_eq (t : ℝ) :
    Real.sinMaclaurinPoly 8 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800 - t ^ 15 / 1307674368000 := by
  conv_lhs =>
    rw [show (8 : ℕ) = 7 + 1 from rfl, Real.sinMaclaurinPoly_succ, sinMaclaurinPoly_seven_eq]
  norm_num [Nat.factorial]; ring

private lemma cosMaclaurinPoly_five_eq (t : ℝ) :
    Real.cosMaclaurinPoly 5 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  conv_lhs =>
    rw [show (5 : ℕ) = 4 + 1 from rfl, Real.cosMaclaurinPoly_succ, Real.cosMaclaurinPoly_four]
  norm_num [Nat.factorial]

private lemma cosMaclaurinPoly_six_eq (t : ℝ) :
    Real.cosMaclaurinPoly 6 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 := by
  conv_lhs =>
    rw [show (6 : ℕ) = 5 + 1 from rfl, Real.cosMaclaurinPoly_succ, cosMaclaurinPoly_five_eq]
  norm_num [Nat.factorial]; ring

private lemma cosMaclaurinPoly_seven_eq (t : ℝ) :
    Real.cosMaclaurinPoly 7 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 := by
  conv_lhs =>
    rw [show (7 : ℕ) = 6 + 1 from rfl, Real.cosMaclaurinPoly_succ, cosMaclaurinPoly_six_eq]
  norm_num [Nat.factorial]

private lemma cosMaclaurinPoly_eight_eq (t : ℝ) :
    Real.cosMaclaurinPoly 8 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200 := by
  conv_lhs =>
    rw [show (8 : ℕ) = 7 + 1 from rfl, Real.cosMaclaurinPoly_succ, cosMaclaurinPoly_seven_eq]
  norm_num [Nat.factorial]; ring

private lemma phi5_b_bounds_at {p : ℝ} (hp : 0 ≤ p) :
    (3.14159265358 / 2 : ℝ) ^ 2 - 2 - p * (3.14159265359 / 2 : ℝ) ^ 4 ≤ phi5_b p ∧
      phi5_b p ≤ (3.14159265359 / 2 : ℝ) ^ 2 - 2 - p * (3.14159265358 / 2 : ℝ) ^ 4 := by
  have hpi_lo : (3.14159265358 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have hpi_hi : π < (3.14159265359 : ℝ) := by linarith [Real.pi_lt_d20]
  have h2_lo : (3.14159265358 / 2 : ℝ) ^ 2 < (π / 2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  have h2_hi : (π / 2) ^ 2 < (3.14159265359 / 2 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (half_pos Real.pi_pos).le (by decide)
  have h4_lo : (3.14159265358 / 2 : ℝ) ^ 4 < (π / 2) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  have h4_hi : (π / 2) ^ 4 < (3.14159265359 / 2 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (half_pos Real.pi_pos).le (by decide)
  rw [phi5_b_apply]
  constructor
  · have hmul : p * (π / 2) ^ 4 ≤ p * (3.14159265359 / 2 : ℝ) ^ 4 := by nlinarith
    linarith
  · have hmul : p * (3.14159265358 / 2 : ℝ) ^ 4 ≤ p * (π / 2) ^ 4 := by nlinarith
    linarith

private lemma mem_Ioo_of_unique_min {f : ℝ → ℝ} {a b c d t : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b) (ht : t ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b)) (hdiffc : DifferentiableAt ℝ f c)
    (hdiffd : DifferentiableAt ℝ f d) (hmin : ∀ x ∈ Set.Ioo a b, x ≠ t → f t < f x)
    (hextr : ∀ u ∈ Set.Ioo a b, IsLocalExtr f u → u = t)
    (hc_neg : deriv f c < 0) (hd_pos : 0 < deriv f d) :
    t ∈ Set.Ioo c d := by
  have hc_mem : c ∈ Set.Ioo a b := ⟨hac, hcd.trans hdb⟩
  have hd_mem : d ∈ Set.Ioo a b := ⟨hac.trans hcd, hdb⟩
  have hmin_on : IsMinOn f (Set.Ioo a b) t := fun x hx ↦ by
    rcases eq_or_ne x t with rfl | hxt
    · exact le_rfl
    · exact (hmin x hx hxt).le
  have ht_deriv : deriv f t = 0 := (hmin_on.isLocalMin (isOpen_Ioo.mem_nhds ht)).deriv_eq_zero
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | htc
    · linarith
    · have : NeBot (𝓝[>] c) := nhdsGT_neBot_of_exists_gt ⟨b, hcd.trans hdb⟩
      have hslope : Tendsto (slope f c) (𝓝[>] c) (𝓝 (deriv f c)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdiffc.hasDerivAt).mono_left
          (nhdsWithin_mono c fun _ h ↦ h.ne')
      obtain ⟨y, hy_neg, hy_oo⟩ :=
        ((hslope.eventually (Iio_mem_nhds hc_neg)).and (Ioo_mem_nhdsGT (hcd.trans hdb))).exists
      rw [slope_def_field] at hy_neg
      have hfy_lt : f y < f c := by
        have hyc : 0 < y - c := sub_pos.mpr hy_oo.1
        nlinarith [div_mul_cancel₀ (f y - f c) hyc.ne']
      have hsub : Set.Icc t y ⊆ Set.Ioo a b :=
        fun z hz ↦ ⟨ht.1.trans_le hz.1, hz.2.trans_lt hy_oo.2⟩
      obtain ⟨M, hM_Icc, hM_max⟩ :=
        isCompact_Icc.exists_isMaxOn
          (Set.nonempty_Icc.mpr (htc.trans hy_oo.1).le) (hcont.mono hsub)
      have hfc_le : f c ≤ f M := hM_max ⟨htc.le, hy_oo.1.le⟩
      have hMt : M ≠ t := fun h ↦ by subst h; linarith [hmin c hc_mem htc.ne']
      have hMy : M ≠ y := fun h ↦ by subst h; linarith
      have hM_Ioo : M ∈ Set.Ioo t y :=
        ⟨lt_of_le_of_ne hM_Icc.1 hMt.symm, lt_of_le_of_ne hM_Icc.2 hMy⟩
      exact hMt (hextr M (hsub hM_Icc)
        (Or.inr (hM_max.isLocalMax (Icc_mem_nhds hM_Ioo.1 hM_Ioo.2))))
  · by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | hdt
    · linarith
    · have : NeBot (𝓝[<] d) := nhdsLT_neBot_of_exists_lt ⟨a, hac.trans hcd⟩
      have hslope : Tendsto (slope f d) (𝓝[<] d) (𝓝 (deriv f d)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdiffd.hasDerivAt).mono_left
          (nhdsWithin_mono d fun _ h ↦ h.ne)
      obtain ⟨y, hy_pos, hy_oo⟩ :=
        ((hslope.eventually (Ioi_mem_nhds hd_pos)).and (Ioo_mem_nhdsLT (hac.trans hcd))).exists
      rw [slope_def_field] at hy_pos
      have hfy_lt : f y < f d := by
        have hyd : y - d < 0 := sub_neg.mpr hy_oo.2
        have hmul := mul_neg_of_pos_of_neg hy_pos hyd
        rw [div_mul_cancel₀ _ hyd.ne] at hmul
        linarith
      have hsub : Set.Icc y t ⊆ Set.Ioo a b :=
        fun z hz ↦ ⟨hy_oo.1.trans_le hz.1, hz.2.trans_lt ht.2⟩
      obtain ⟨M, hM_Icc, hM_max⟩ :=
        isCompact_Icc.exists_isMaxOn
          (Set.nonempty_Icc.mpr (hy_oo.2.trans hdt).le) (hcont.mono hsub)
      have hfd_le : f d ≤ f M := hM_max ⟨hy_oo.2.le, hdt.le⟩
      have hMt : M ≠ t := fun h ↦ by subst h; linarith [hmin d hd_mem hdt.ne]
      have hMy : M ≠ y := fun h ↦ by subst h; linarith
      have hM_Ioo : M ∈ Set.Ioo y t :=
        ⟨lt_of_le_of_ne hM_Icc.1 hMy.symm, lt_of_le_of_ne hM_Icc.2 hMt⟩
      exact hMt (hextr M (hsub hM_Icc)
        (Or.inr (hM_max.isLocalMax (Icc_mem_nhds hM_Ioo.1 hM_Ioo.2))))

private noncomputable def phi5Deriv (p x : ℝ) : ℝ :=
  -4 * p * x ^ 3 + x / Real.sin x ^ 2 + Real.cos x / Real.sin x -
    2 * x ^ 2 * Real.cos x / Real.sin x ^ 3

private noncomputable def phi5Deriv2 (p x : ℝ) : ℝ :=
  x * (-12 * p * x - 4 * x / Real.sin x ^ 2 + 6 * x / Real.sin x ^ 4 -
    6 * Real.cos x / Real.sin x ^ 3)

private lemma phi5_hasDerivAt (p : ℝ) {x : ℝ} (hsin : Real.sin x ≠ 0) :
    HasDerivAt (phi5 p) (phi5Deriv p x) x := by
  have hq : HasDerivAt (fun t : ℝ ↦ t / Real.sin t)
      ((1 * Real.sin x - x * Real.cos x) / Real.sin x ^ 2) x :=
    (hasDerivAt_id x).div (Real.hasDerivAt_sin x) hsin
  have hq2 : HasDerivAt (fun t : ℝ ↦ (t / Real.sin t) ^ 2)
      (2 * (x / Real.sin x) * ((1 * Real.sin x - x * Real.cos x) / Real.sin x ^ 2)) x := by
    simpa using hq.fun_pow 2
  have hr : HasDerivAt (fun t : ℝ ↦ t * Real.cos t / Real.sin t)
      (((1 * Real.cos x + x * (-Real.sin x)) * Real.sin x -
        x * Real.cos x * Real.cos x) / Real.sin x ^ 2) x :=
    ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)).div (Real.hasDerivAt_sin x) hsin
  have hp4 : HasDerivAt (fun t : ℝ ↦ p * t ^ 4) (p * (4 * x ^ 3)) x := by
    simpa using (hasDerivAt_pow 4 x).const_mul p
  have hsum : HasDerivAt (phi5 p) _ x :=
    (((hq2.fun_add hr).sub_const 2).fun_sub hp4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        rw [phi5_apply, Real.tan_eq_sin_div_cos, div_div_eq_mul_div])
  refine hsum.congr_deriv ?_
  rw [phi5Deriv]
  have hsc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := Real.cos_sq' x
  field_simp [hsin]
  rw [hsc]
  ring

private lemma phi5Deriv_hasDerivAt (p : ℝ) {x : ℝ} (hsin : Real.sin x ≠ 0) :
    HasDerivAt (phi5Deriv p) (phi5Deriv2 p x) x := by
  have hsin_d : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have hcos_d : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2)
      (2 * Real.sin x * Real.cos x) x := by
    simpa using hsin_d.fun_pow 2
  have hsin3 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 3)
      (3 * Real.sin x ^ 2 * Real.cos x) x := by
    simpa using hsin_d.fun_pow 3
  have h1 : HasDerivAt (fun t : ℝ ↦ -4 * p * t ^ 3) (-4 * p * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (-4 * p)
  have h2 := (hasDerivAt_id x).div hsin2 (pow_ne_zero 2 hsin)
  have h3 := hcos_d.div hsin_d hsin
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hnum4 := (hx2.const_mul 2).fun_mul hcos_d
  have h4 := hnum4.fun_div hsin3 (pow_ne_zero 3 hsin)
  have hsum : HasDerivAt (phi5Deriv p) _ x :=
    (((h1.fun_add h2).fun_add h3).fun_sub h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by rw [phi5Deriv]; rfl)
  refine hsum.congr_deriv ?_
  rw [phi5Deriv2]
  simp only [id_eq]
  have hsc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := Real.cos_sq' x
  field_simp [hsin]
  rw [hsc]
  ring

private lemma deriv_phi5_hasDerivAt (p : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    HasDerivAt (deriv (phi5 p)) (phi5Deriv2 p x) x := by
  have hsin : Real.sin x ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨hx.1, hx.2.trans (half_lt_self Real.pi_pos)⟩).ne'
  have hev : deriv (phi5 p) =ᶠ[𝓝 x] phi5Deriv p := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hy_sin : Real.sin y ≠ 0 :=
      (Real.sin_pos_of_mem_Ioo ⟨hy.1, hy.2.trans (half_lt_self Real.pi_pos)⟩).ne'
    exact (phi5_hasDerivAt p hy_sin).deriv
  exact (phi5Deriv_hasDerivAt p hsin).congr_of_eventuallyEq hev

private lemma phi5Deriv_upper_of_bounds {p x s_lo s_hi c_lo c_hi : ℝ}
    (hx : 0 ≤ x) (hs_pos : 0 < s_lo) (hs_lo : s_lo ≤ Real.sin x) (hs_hi : Real.sin x ≤ s_hi)
    (hc_nn : 0 ≤ c_lo) (hc_lo : c_lo ≤ Real.cos x) (hc_hi : Real.cos x ≤ c_hi) :
    phi5Deriv p x ≤ -4 * p * x ^ 3 + x / s_lo ^ 2 + c_hi / s_lo -
      2 * x ^ 2 * c_lo / s_hi ^ 3 := by
  have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le hs_pos hs_lo
  have hcos_nn : 0 ≤ Real.cos x := le_trans hc_nn hc_lo
  have h1 : x / Real.sin x ^ 2 ≤ x / s_lo ^ 2 :=
    div_le_div_of_nonneg_left hx (sq_pos_of_pos hs_pos)
      (pow_le_pow_left₀ hs_pos.le hs_lo 2)
  have h2 : Real.cos x / Real.sin x ≤ c_hi / s_lo :=
    le_trans (div_le_div_of_nonneg_right hc_hi hsin_pos.le)
      (div_le_div_of_nonneg_left (le_trans hcos_nn hc_hi) hs_pos hs_lo)
  have h3 : c_lo / s_hi ^ 3 ≤ Real.cos x / Real.sin x ^ 3 :=
    le_trans (div_le_div_of_nonneg_left hc_nn (pow_pos hsin_pos 3)
        (pow_le_pow_left₀ hsin_pos.le hs_hi 3))
      (div_le_div_of_nonneg_right hc_lo (pow_pos hsin_pos 3).le)
  have h3' : 2 * x ^ 2 * (c_lo / s_hi ^ 3) ≤ 2 * x ^ 2 * (Real.cos x / Real.sin x ^ 3) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [phi5Deriv]
  nlinarith [show 2 * x ^ 2 * c_lo / s_hi ^ 3 = 2 * x ^ 2 * (c_lo / s_hi ^ 3) by ring,
    show 2 * x ^ 2 * Real.cos x / Real.sin x ^ 3 =
      2 * x ^ 2 * (Real.cos x / Real.sin x ^ 3) by ring]

private lemma phi5Deriv_lower_of_bounds {p x s_lo s_hi c_lo c_hi : ℝ}
    (hx : 0 ≤ x) (hs_pos : 0 < s_lo) (hs_lo : s_lo ≤ Real.sin x) (hs_hi : Real.sin x ≤ s_hi)
    (hc_nn : 0 ≤ c_lo) (hc_lo : c_lo ≤ Real.cos x) (hc_hi : Real.cos x ≤ c_hi) :
    -4 * p * x ^ 3 + x / s_hi ^ 2 + c_lo / s_hi - 2 * x ^ 2 * c_hi / s_lo ^ 3 ≤
      phi5Deriv p x := by
  have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le hs_pos hs_lo
  have hcos_nn : 0 ≤ Real.cos x := le_trans hc_nn hc_lo
  have h1 : x / s_hi ^ 2 ≤ x / Real.sin x ^ 2 :=
    div_le_div_of_nonneg_left hx (sq_pos_of_pos hsin_pos)
      (pow_le_pow_left₀ hsin_pos.le hs_hi 2)
  have h2 : c_lo / s_hi ≤ Real.cos x / Real.sin x :=
    le_trans (div_le_div_of_nonneg_left hc_nn hsin_pos hs_hi)
      (div_le_div_of_nonneg_right hc_lo hsin_pos.le)
  have h3 : Real.cos x / Real.sin x ^ 3 ≤ c_hi / s_lo ^ 3 :=
    le_trans (div_le_div_of_nonneg_right hc_hi (pow_pos hsin_pos 3).le)
      (div_le_div_of_nonneg_left (le_trans hcos_nn hc_hi) (pow_pos hs_pos 3)
        (pow_le_pow_left₀ hs_pos.le hs_lo 3))
  have h3' : 2 * x ^ 2 * (Real.cos x / Real.sin x ^ 3) ≤ 2 * x ^ 2 * (c_hi / s_lo ^ 3) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [phi5Deriv]
  nlinarith [show 2 * x ^ 2 * c_hi / s_lo ^ 3 = 2 * x ^ 2 * (c_hi / s_lo ^ 3) by ring,
    show 2 * x ^ 2 * Real.cos x / Real.sin x ^ 3 =
      2 * x ^ 2 * (Real.cos x / Real.sin x ^ 3) by ring]

private lemma phi5Deriv2_abs_le_on (y : ℝ) (hy : y ∈ Set.Icc (1.2469 : ℝ) 1.2471) :
    |phi5Deriv2 0.0724252 y| ≤ 1 := by
  have ha0 : (0 : ℝ) ≤ 1.2469 := by norm_num
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  have hpi2 : (1.2471 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_d4]
  have hpi : (1.2471 : ℝ) ≤ π := by linarith [Real.pi_gt_d4]
  have hsin_mono : Real.sin 1.2469 ≤ Real.sin y ∧ Real.sin y ≤ Real.sin 1.2471 :=
    ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (hy.2.trans hpi2) hy.1,
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hy.1]) hpi2 hy.2⟩
  have hcos_anti : Real.cos 1.2471 ≤ Real.cos y ∧ Real.cos y ≤ Real.cos 1.2469 :=
    ⟨Real.cos_le_cos_of_nonneg_of_le_pi (ha0.trans hy.1) hpi hy.2,
      Real.cos_le_cos_of_nonneg_of_le_pi ha0 (hy.2.trans hpi) hy.1⟩
  have hs_lo : (0.947 : ℝ) ≤ Real.sin y := by
    have h4 : (0.947 : ℝ) ≤ Real.sinMaclaurinPoly 4 1.2469 := by
      rw [Real.sinMaclaurinPoly_four]; norm_num
    exact h4.trans ((Real.sinMaclaurin_le_sin (by decide) ha0 (by norm_num)).trans hsin_mono.1)
  have hs_hi : Real.sin y ≤ 0.949 := by
    have h5 : Real.sinMaclaurinPoly 5 1.2471 ≤ 0.949 := by
      rw [sinMaclaurinPoly_five_eq]; norm_num
    exact hsin_mono.2.trans ((Real.sin_le_sinMaclaurin (by decide) (by norm_num)
      (by norm_num)).trans h5)
  have hc_lo : (0.317 : ℝ) ≤ Real.cos y := by
    have h4 : (0.317 : ℝ) ≤ Real.cosMaclaurinPoly 4 1.2471 := by
      rw [Real.cosMaclaurinPoly_four]; norm_num
    exact h4.trans ((Real.cosMaclaurin_le_cos (by decide) (by norm_num)).trans hcos_anti.1)
  have hc_hi : Real.cos y ≤ 0.319 := by
    have h5 : Real.cosMaclaurinPoly 5 1.2469 ≤ 0.319 := by
      rw [cosMaclaurinPoly_five_eq]; norm_num
    exact hcos_anti.2.trans ((Real.cos_le_cosMaclaurin (by decide) (by norm_num)).trans h5)
  have hsin_pos : 0 < Real.sin y := lt_of_lt_of_le (by norm_num) hs_lo
  have h2_lo : (1.2469 : ℝ) / 0.949 ^ 2 ≤ y / Real.sin y ^ 2 :=
    le_trans (div_le_div_of_nonneg_right hy.1 (by norm_num))
      (div_le_div_of_nonneg_left hy0.le (sq_pos_of_pos hsin_pos)
        (pow_le_pow_left₀ hsin_pos.le hs_hi 2))
  have h2_hi : y / Real.sin y ^ 2 ≤ 1.2471 / 0.947 ^ 2 :=
    le_trans (div_le_div_of_nonneg_left hy0.le (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hs_lo 2))
      (div_le_div_of_nonneg_right hy.2 (by norm_num))
  have h4_lo : (1.2469 : ℝ) / 0.949 ^ 4 ≤ y / Real.sin y ^ 4 :=
    le_trans (div_le_div_of_nonneg_right hy.1 (by norm_num))
      (div_le_div_of_nonneg_left hy0.le (pow_pos hsin_pos 4)
        (pow_le_pow_left₀ hsin_pos.le hs_hi 4))
  have h4_hi : y / Real.sin y ^ 4 ≤ 1.2471 / 0.947 ^ 4 :=
    le_trans (div_le_div_of_nonneg_left hy0.le (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hs_lo 4))
      (div_le_div_of_nonneg_right hy.2 (by norm_num))
  have h3_lo : (0.317 : ℝ) / 0.949 ^ 3 ≤ Real.cos y / Real.sin y ^ 3 :=
    le_trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hsin_pos 3)
        (pow_le_pow_left₀ hsin_pos.le hs_hi 3))
      (div_le_div_of_nonneg_right hc_lo (pow_pos hsin_pos 3).le)
  have h3_hi : Real.cos y / Real.sin y ^ 3 ≤ 0.319 / 0.947 ^ 3 :=
    le_trans (div_le_div_of_nonneg_right hc_hi (pow_pos hsin_pos 3).le)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hs_lo 3))
  have hpy_lo : -12 * (0.0724252 : ℝ) * 1.2471 ≤ -12 * 0.0724252 * y := by nlinarith [hy.2]
  have hpy_hi : -12 * (0.0724252 : ℝ) * y ≤ -12 * 0.0724252 * 1.2469 := by nlinarith [hy.1]
  have h4y_hi : 4 * y / Real.sin y ^ 2 ≤ 4 * (1.2471 / 0.947 ^ 2) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2_hi (by norm_num)
  have h4y_lo : 4 * (1.2469 / 0.949 ^ 2 : ℝ) ≤ 4 * y / Real.sin y ^ 2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2_lo (by norm_num)
  have h6y_lo : 6 * (1.2469 / 0.949 ^ 4 : ℝ) ≤ 6 * y / Real.sin y ^ 4 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h4_lo (by norm_num)
  have h6y_hi : 6 * y / Real.sin y ^ 4 ≤ 6 * (1.2471 / 0.947 ^ 4) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h4_hi (by norm_num)
  have h6c_hi : 6 * Real.cos y / Real.sin y ^ 3 ≤ 6 * (0.319 / 0.947 ^ 3) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3_hi (by norm_num)
  have h6c_lo : 6 * (0.317 / 0.949 ^ 3 : ℝ) ≤ 6 * Real.cos y / Real.sin y ^ 3 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3_lo (by norm_num)
  have hB_pos : 0 < -12 * (0.0724252 : ℝ) * y - 4 * y / Real.sin y ^ 2 +
      6 * y / Real.sin y ^ 4 - 6 * Real.cos y / Real.sin y ^ 3 := by
    linarith [show (0 : ℝ) < -12 * 0.0724252 * 1.2471 - 4 * (1.2471 / 0.947 ^ 2) +
      6 * (1.2469 / 0.949 ^ 4) - 6 * (0.319 / 0.947 ^ 3) by norm_num]
  have hB_hi : -12 * (0.0724252 : ℝ) * y - 4 * y / Real.sin y ^ 2 + 6 * y / Real.sin y ^ 4 -
      6 * Real.cos y / Real.sin y ^ 3 ≤
      -12 * 0.0724252 * 1.2469 - 4 * (1.2469 / 0.949 ^ 2) + 6 * (1.2471 / 0.947 ^ 4) -
        6 * (0.317 / 0.949 ^ 3) := by linarith
  have hyB_pos : 0 ≤ y * (-12 * (0.0724252 : ℝ) * y - 4 * y / Real.sin y ^ 2 +
      6 * y / Real.sin y ^ 4 - 6 * Real.cos y / Real.sin y ^ 3) :=
    mul_nonneg hy0.le hB_pos.le
  have hyB_le : y * (-12 * (0.0724252 : ℝ) * y - 4 * y / Real.sin y ^ 2 +
      6 * y / Real.sin y ^ 4 - 6 * Real.cos y / Real.sin y ^ 3) ≤ 1 := by
    have hnum : (1.2471 : ℝ) * (-12 * 0.0724252 * 1.2469 - 4 * (1.2469 / 0.949 ^ 2) +
        6 * (1.2471 / 0.947 ^ 4) - 6 * (0.317 / 0.949 ^ 3)) ≤ 1 := by norm_num
    exact (mul_le_mul hy.2 hB_hi hB_pos.le (by norm_num)).trans hnum
  rw [phi5Deriv2, abs_le]
  exact ⟨by linarith, hyB_le⟩

private lemma double_mvt_abs_sub_le {f : ℝ → ℝ} {c d t x M : ℝ}
    (ht : t ∈ Set.Icc c d) (hx : x ∈ Set.Icc c d)
    (hdiff_f : ∀ y ∈ Set.Icc c d, DifferentiableAt ℝ f y)
    (hdiff_df : ∀ y ∈ Set.Icc c d, DifferentiableAt ℝ (deriv f) y)
    (ht0 : deriv f t = 0) (hbound : ∀ y ∈ Set.Icc c d, |deriv (deriv f) y| ≤ M) :
    |f x - f t| ≤ M * (d - c) ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbound t ht)
  have hcd : 0 ≤ d - c := sub_nonneg.mpr (ht.1.trans ht.2)
  have hdf_le : ∀ y ∈ Set.Icc c d, |deriv f y| ≤ M * (d - c) := fun y hy ↦ by
    rcases lt_trichotomy y t with hlt | rfl | hgt
    · have hsub : Set.Icc y t ⊆ Set.Icc c d :=
        fun z hz ↦ ⟨hy.1.trans hz.1, hz.2.trans ht.2⟩
      obtain ⟨z, hz, hz_eq⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hlt
        (fun z hz ↦ (hdiff_df z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff_df z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt)
      have hdiv : deriv f y - deriv f t = deriv (deriv f) z * (y - t) := by
        have := hz_eq
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at this
        linarith
      rw [ht0, sub_zero] at hdiv
      have hyt : |y - t| ≤ d - c := by rw [abs_of_neg (sub_neg.mpr hlt)]; linarith [hy.1, ht.2]
      calc |deriv f y| = |deriv (deriv f) z| * |y - t| := by rw [hdiv, abs_mul]
        _ ≤ M * (d - c) := mul_le_mul (hbound z (hsub ⟨hz.1.le, hz.2.le⟩)) hyt (abs_nonneg _) hM0
    · rw [ht0, abs_zero]; exact mul_nonneg hM0 hcd
    · have hsub : Set.Icc t y ⊆ Set.Icc c d :=
        fun z hz ↦ ⟨ht.1.trans hz.1, hz.2.trans hy.2⟩
      obtain ⟨z, hz, hz_eq⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hgt
        (fun z hz ↦ (hdiff_df z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff_df z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt)
      have hdiv : deriv f y - deriv f t = deriv (deriv f) z * (y - t) := by
        have := hz_eq
        rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at this
        linarith
      rw [ht0, sub_zero] at hdiv
      have hyt : |y - t| ≤ d - c := by rw [abs_of_pos (sub_pos.mpr hgt)]; linarith [ht.1, hy.2]
      calc |deriv f y| = |deriv (deriv f) z| * |y - t| := by rw [hdiv, abs_mul]
        _ ≤ M * (d - c) := mul_le_mul (hbound z (hsub ⟨hz.1.le, hz.2.le⟩)) hyt (abs_nonneg _) hM0
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have hsub : Set.Icc x t ⊆ Set.Icc c d := fun z hz ↦ ⟨hx.1.trans hz.1, hz.2.trans ht.2⟩
    obtain ⟨y, hy, hy_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
      (fun z hz ↦ (hdiff_f z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hdiff_f z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt)
    have hdiv : f x - f t = deriv f y * (x - t) := by
      have := hy_eq
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at this
      linarith
    have hxt : |x - t| ≤ d - c := by rw [abs_of_neg (sub_neg.mpr hlt)]; linarith [hx.1, ht.2]
    calc |f x - f t| = |deriv f y| * |x - t| := by rw [hdiv, abs_mul]
      _ ≤ M * (d - c) * (d - c) :=
        mul_le_mul (hdf_le y (hsub ⟨hy.1.le, hy.2.le⟩)) hxt (abs_nonneg _) (mul_nonneg hM0 hcd)
      _ = M * (d - c) ^ 2 := by ring
  · rw [sub_self, abs_zero]; positivity
  · have hsub : Set.Icc t x ⊆ Set.Icc c d := fun z hz ↦ ⟨ht.1.trans hz.1, hz.2.trans hx.2⟩
    obtain ⟨y, hy, hy_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hgt
      (fun z hz ↦ (hdiff_f z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hdiff_f z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt)
    have hdiv : f x - f t = deriv f y * (x - t) := by
      have := hy_eq
      rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at this
      linarith
    have hxt : |x - t| ≤ d - c := by rw [abs_of_pos (sub_pos.mpr hgt)]; linarith [ht.1, hx.2]
    calc |f x - f t| = |deriv f y| * |x - t| := by rw [hdiv, abs_mul]
      _ ≤ M * (d - c) * (d - c) :=
        mul_le_mul (hdf_le y (hsub ⟨hy.1.le, hy.2.le⟩)) hxt (abs_nonneg _) (mul_nonneg hM0 hcd)
      _ = M * (d - c) ^ 2 := by ring

private lemma phi5_p0_mem_sharp {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A5 B5)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi5 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi5 p₀) u → u = t₀)
    (heq : |phi5 p₀ t₀| = phi5_b p₀) :
    p₀ ∈ Set.Ioo (0.0724252 : ℝ) 0.07242528 := by
  have hx_mem : (1.24701 : ℝ) ∈ Set.Ioo 0 (π / 2) := ⟨by norm_num, by linarith [Real.pi_gt_d4]⟩
  obtain ⟨_, hneg₀, hle₀, _, _, _⟩ := statement5_iv_v.2 p₀ hp₀ t₀ ht₀ hmin hextr heq
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hA_lt_lo : A5 < (0.0724252 : ℝ) := by rw [A5_def]; norm_num
    have hlo_lt_B : (0.0724252 : ℝ) < B5 := lt_of_lt_of_le (by norm_num) B5_bounds.1.le
    obtain ⟨t_lo, ht_lo, ht_strict, hmin_lo, hextr_lo⟩ :=
      phi5_nike_of_mem_Ioo ⟨hA_lt_lo, hlo_lt_B⟩
    have ha_gt : (0 : ℝ) < 1.2469 := by norm_num
    have hb_lt : (1.2471 : ℝ) < π / 2 := by linarith [Real.pi_gt_d4]
    have ha_mem : (1.2469 : ℝ) ∈ Set.Ioo 0 (π / 2) := ⟨ha_gt, by linarith⟩
    have hb_mem : (1.2471 : ℝ) ∈ Set.Ioo 0 (π / 2) := ⟨by norm_num, hb_lt⟩
    have hda_neg : deriv (phi5 0.0724252) 1.2469 < 0 := by
      have hsin_a_pos : Real.sin 1.2469 ≠ 0 :=
        (Real.sin_pos_of_mem_Ioo ⟨ha_mem.1, ha_mem.2.trans (half_lt_self Real.pi_pos)⟩).ne'
      rw [(phi5_hasDerivAt 0.0724252 hsin_a_pos).deriv]
      have hsa_lo : (0.9480025 : ℝ) ≤ Real.sin 1.2469 := by
        have h6 : (0.9480025 : ℝ) ≤ Real.sinMaclaurinPoly 6 1.2469 := by
          rw [sinMaclaurinPoly_six_eq]; norm_num
        exact h6.trans (Real.sinMaclaurin_le_sin (by decide) ha_gt.le (by norm_num))
      have hsa_hi : Real.sin 1.2469 ≤ 0.9480026 := by
        have h7 : Real.sinMaclaurinPoly 7 1.2469 ≤ 0.9480026 := by
          rw [sinMaclaurinPoly_seven_eq]; norm_num
        exact (Real.sin_le_sinMaclaurin (by decide) ha_gt.le (by norm_num)).trans h7
      have hca_lo : (0.3182626 : ℝ) ≤ Real.cos 1.2469 := by
        have h6 : (0.3182626 : ℝ) ≤ Real.cosMaclaurinPoly 6 1.2469 := by
          rw [cosMaclaurinPoly_six_eq]; norm_num
        exact h6.trans (Real.cosMaclaurin_le_cos (by decide) (by norm_num))
      have hca_hi : Real.cos 1.2469 ≤ 0.3182627 := by
        have h7 : Real.cosMaclaurinPoly 7 1.2469 ≤ 0.3182627 := by
          rw [cosMaclaurinPoly_seven_eq]; norm_num
        exact (Real.cos_le_cosMaclaurin (by decide) (by norm_num)).trans h7
      have hup := phi5Deriv_upper_of_bounds (p := 0.0724252) ha_gt.le (by norm_num) hsa_lo hsa_hi
        (by norm_num) hca_lo hca_hi
      have hnum : -4 * (0.0724252 : ℝ) * 1.2469 ^ 3 + 1.2469 / 0.9480025 ^ 2 +
          0.3182627 / 0.9480025 - 2 * 1.2469 ^ 2 * 0.3182626 / 0.9480026 ^ 3 < 0 := by norm_num
      exact hup.trans_lt hnum
    have hdb_pos : 0 < deriv (phi5 0.0724252) 1.2471 := by
      have hb_pos : (0 : ℝ) < 1.2471 := by norm_num
      have hsin_b_pos : Real.sin 1.2471 ≠ 0 :=
        (Real.sin_pos_of_mem_Ioo ⟨hb_mem.1, hb_mem.2.trans (half_lt_self Real.pi_pos)⟩).ne'
      rw [(phi5_hasDerivAt 0.0724252 hsin_b_pos).deriv]
      have hsb_lo : (0.9480661 : ℝ) ≤ Real.sin 1.2471 := by
        have h6 : (0.9480661 : ℝ) ≤ Real.sinMaclaurinPoly 6 1.2471 := by
          rw [sinMaclaurinPoly_six_eq]; norm_num
        exact h6.trans (Real.sinMaclaurin_le_sin (by decide) hb_pos.le (by norm_num))
      have hsb_hi : Real.sin 1.2471 ≤ 0.9480662 := by
        have h7 : Real.sinMaclaurinPoly 7 1.2471 ≤ 0.9480662 := by
          rw [sinMaclaurinPoly_seven_eq]; norm_num
        exact (Real.sin_le_sinMaclaurin (by decide) hb_pos.le (by norm_num)).trans h7
      have hcb_lo : (0.318073 : ℝ) ≤ Real.cos 1.2471 := by
        have h6 : (0.318073 : ℝ) ≤ Real.cosMaclaurinPoly 6 1.2471 := by
          rw [cosMaclaurinPoly_six_eq]; norm_num
        exact h6.trans (Real.cosMaclaurin_le_cos (by decide) (by norm_num))
      have hcb_hi : Real.cos 1.2471 ≤ 0.3180731 := by
        have h7 : Real.cosMaclaurinPoly 7 1.2471 ≤ 0.3180731 := by
          rw [cosMaclaurinPoly_seven_eq]; norm_num
        exact (Real.cos_le_cosMaclaurin (by decide) (by norm_num)).trans h7
      have hlo := phi5Deriv_lower_of_bounds (p := 0.0724252) hb_pos.le (by norm_num) hsb_lo hsb_hi
        (by norm_num) hcb_lo hcb_hi
      have hnum : (0 : ℝ) < -4 * 0.0724252 * 1.2471 ^ 3 + 1.2471 / 0.9480662 ^ 2 +
          0.318073 / 0.9480662 - 2 * 1.2471 ^ 2 * 0.3180731 / 0.9480661 ^ 3 := by norm_num
      exact hnum.trans_le hlo
    have ht_ab : t_lo ∈ Set.Ioo (1.2469 : ℝ) 1.2471 := by
      have hsin_a : Real.sin 1.2469 ≠ 0 :=
        (Real.sin_pos_of_mem_Ioo ⟨ha_mem.1, ha_mem.2.trans (half_lt_self Real.pi_pos)⟩).ne'
      have hsin_b : Real.sin 1.2471 ≠ 0 :=
        (Real.sin_pos_of_mem_Ioo ⟨hb_mem.1, hb_mem.2.trans (half_lt_self Real.pi_pos)⟩).ne'
      refine mem_Ioo_of_unique_min ha_gt (by norm_num) hb_lt ht_lo (phi5_continuousOn 0.0724252)
        (phi5_hasDerivAt 0.0724252 hsin_a).differentiableAt
        (phi5_hasDerivAt 0.0724252 hsin_b).differentiableAt
        ht_strict hextr_lo hda_neg hdb_pos
    have hdiff_f : ∀ y ∈ Set.Icc (1.2469 : ℝ) 1.2471, DifferentiableAt ℝ (phi5 0.0724252) y := by
      intro y hy
      have hy_mem : y ∈ Set.Ioo 0 (π / 2) := ⟨ha_gt.trans_le hy.1, hy.2.trans_lt hb_lt⟩
      have hsin_y : Real.sin y ≠ 0 :=
        (Real.sin_pos_of_mem_Ioo ⟨hy_mem.1, hy_mem.2.trans (half_lt_self Real.pi_pos)⟩).ne'
      exact (phi5_hasDerivAt 0.0724252 hsin_y).differentiableAt
    have hdiff_df : ∀ y ∈ Set.Icc (1.2469 : ℝ) 1.2471,
        DifferentiableAt ℝ (deriv (phi5 0.0724252)) y := fun y hy ↦
      (deriv_phi5_hasDerivAt 0.0724252
        ⟨ha_gt.trans_le hy.1, hy.2.trans_lt hb_lt⟩).differentiableAt
    have ht_zero : deriv (phi5 0.0724252) t_lo = 0 := hmin_lo.deriv_eq_zero
    have hbound_d2 : ∀ y ∈ Set.Icc (1.2469 : ℝ) 1.2471,
        |deriv (deriv (phi5 0.0724252)) y| ≤ 1 := fun y hy ↦ by
      rw [(deriv_phi5_hasDerivAt 0.0724252 ⟨ha_gt.trans_le hy.1, hy.2.trans_lt hb_lt⟩).deriv]
      exact phi5Deriv2_abs_le_on y hy
    have hmvt := double_mvt_abs_sub_le ⟨ht_ab.1.le, ht_ab.2.le⟩
      (⟨by norm_num, by norm_num⟩ : (1.24701 : ℝ) ∈ Set.Icc 1.2469 1.2471)
      hdiff_f hdiff_df ht_zero hbound_d2
    have hx_pos : (0 : ℝ) < 1.24701 := by norm_num
    have hsin_x_pos : 0 < Real.sin 1.24701 :=
      Real.sin_pos_of_mem_Ioo ⟨hx_mem.1, hx_mem.2.trans (half_lt_self Real.pi_pos)⟩
    have hs7_hi : Real.sin 1.24701 ≤ 0.948037565 := by
      have h7 : Real.sinMaclaurinPoly 7 1.24701 ≤ 0.948037565 := by
        rw [sinMaclaurinPoly_seven_eq]; norm_num
      exact (Real.sin_le_sinMaclaurin (by decide) hx_pos.le (by norm_num)).trans h7
    have hc8_lo : (0.3181584126 : ℝ) ≤ Real.cos 1.24701 := by
      have h8 : (0.3181584126 : ℝ) ≤ Real.cosMaclaurinPoly 8 1.24701 := by
        rw [cosMaclaurinPoly_eight_eq]; norm_num
      exact h8.trans (Real.cosMaclaurin_le_cos (by decide) (by norm_num))
    have hq_lo : (1.24701 : ℝ) / 0.948037565 ≤ 1.24701 / Real.sin 1.24701 :=
      div_le_div_of_nonneg_left hx_pos.le hsin_x_pos hs7_hi
    have hq2_lo : ((1.24701 : ℝ) / 0.948037565) ^ 2 ≤ (1.24701 / Real.sin 1.24701) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hq_lo 2
    have htan_lo : (1.24701 : ℝ) * 0.3181584126 / 0.948037565 ≤ 1.24701 / Real.tan 1.24701 := by
      rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
      refine le_trans (div_le_div_of_nonneg_left (by norm_num) hsin_x_pos hs7_hi)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc8_lo hx_pos.le) hsin_x_pos.le)
    have hphi_lo : ((1.24701 : ℝ) / 0.948037565) ^ 2 +
        1.24701 * 0.3181584126 / 0.948037565 - 2 - 0.0724252 * 1.24701 ^ 4 ≤
        phi5 0.0724252 1.24701 := by
      rw [phi5_apply]; linarith
    have hb_lo := (phi5_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.0724252)).1
    have hnum : (1 : ℝ) * (1.2471 - 1.2469) ^ 2 <
        ((1.24701 / 0.948037565) ^ 2 + 1.24701 * 0.3181584126 / 0.948037565 - 2 -
          0.0724252 * 1.24701 ^ 4) +
        ((3.14159265358 / 2) ^ 2 - 2 - 0.0724252 * (3.14159265359 / 2) ^ 4) := by norm_num
    have htlo_pos : 0 < phi5 0.0724252 t_lo + phi5_b 0.0724252 := by
      have h1 := (abs_le.mp hmvt).2
      linarith
    have hmono_b : phi5_b 0.0724252 ≤ phi5_b p₀ := phi5_b_strictAnti.antitone hle
    have hmono_phi : phi5 0.0724252 t₀ ≤ phi5 p₀ t₀ := by
      have hmul := mul_le_mul_of_nonneg_right hle (pow_nonneg ht₀.1.le 4)
      simp only [phi5_apply]
      linarith
    have hmin_t : phi5 0.0724252 t_lo ≤ phi5 0.0724252 t₀ := by
      by_cases hteq : t₀ = t_lo
      · rw [hteq]
      · exact (ht_strict t₀ ht₀ hteq).le
    rw [abs_of_neg hneg₀] at heq
    linarith
  · by_contra hle; push Not at hle
    have hphi_le : phi5 p₀ 1.24701 ≤ phi5 0.07242528 1.24701 := by
      have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 1.24701 ^ 4)
      simp only [phi5_apply]
      linarith
    have hb_le : phi5_b p₀ ≤ phi5_b 0.07242528 := phi5_b_strictAnti.antitone hle
    have hb_hi := (phi5_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.07242528)).2
    have hx_pos : (0 : ℝ) < 1.24701 := by norm_num
    have hsin_x_pos : 0 < Real.sin 1.24701 :=
      Real.sin_pos_of_mem_Ioo ⟨hx_mem.1, hx_mem.2.trans (half_lt_self Real.pi_pos)⟩
    have hs8_lo : (0.9480375648 : ℝ) ≤ Real.sin 1.24701 := by
      have h8 : (0.9480375648 : ℝ) ≤ Real.sinMaclaurinPoly 8 1.24701 := by
        rw [sinMaclaurinPoly_eight_eq]; norm_num
      exact h8.trans (Real.sinMaclaurin_le_sin (by decide) hx_pos.le (by norm_num))
    have hc7_hi : Real.cos 1.24701 ≤ 0.318158413 := by
      have h7 : Real.cosMaclaurinPoly 7 1.24701 ≤ 0.318158413 := by
        rw [cosMaclaurinPoly_seven_eq]; norm_num
      exact (Real.cos_le_cosMaclaurin (by decide) (by norm_num)).trans h7
    have hq_hi : (1.24701 : ℝ) / Real.sin 1.24701 ≤ 1.24701 / 0.9480375648 :=
      div_le_div_of_nonneg_left hx_pos.le (by norm_num) hs8_lo
    have hq2_hi : ((1.24701 : ℝ) / Real.sin 1.24701) ^ 2 ≤ (1.24701 / 0.9480375648) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hx_pos.le hsin_x_pos.le) hq_hi 2
    have htan_hi : (1.24701 : ℝ) / Real.tan 1.24701 ≤ 1.24701 * 0.318158413 / 0.9480375648 := by
      rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
      exact le_trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc7_hi hx_pos.le) hsin_x_pos.le)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs8_lo)
    have hphi_hi : phi5 0.07242528 1.24701 ≤ ((1.24701 : ℝ) / 0.9480375648) ^ 2 +
        1.24701 * 0.318158413 / 0.9480375648 - 2 - 0.07242528 * 1.24701 ^ 4 := by
      rw [phi5_apply]; linarith
    have hnum : (((1.24701 : ℝ) / 0.9480375648) ^ 2 + 1.24701 * 0.318158413 / 0.9480375648 - 2 -
          0.07242528 * 1.24701 ^ 4) +
        ((3.14159265359 / 2) ^ 2 - 2 - 0.07242528 * (3.14159265358 / 2) ^ 4) < 0 := by norm_num
    have hneg_le : -phi5 p₀ 1.24701 ≤ phi5_b p₀ := (neg_le_abs _).trans (hle₀ 1.24701 hx_mem)
    linarith

/-- Certified rational bracket `p₀ ∈ (0.072425, 0.072426)` for the minimax parameter `p₀`
of Statement 5. -/
theorem statement5_p0_bounds {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A5 B5)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi5 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi5 p₀) u → u = t₀)
    (heq : |phi5 p₀ t₀| = phi5_b p₀) :
    p₀ ∈ Set.Ioo (0.072425 : ℝ) 0.072426 := by
  have hs := phi5_p0_mem_sharp hp₀ ht₀ hmin hextr heq
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Certified rational bracket `d₀ = phi5_b p₀ ∈ (0.026471, 0.026472)` for the minimax
approximation error of Statement 5. -/
theorem statement5_d0_bounds {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A5 B5)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi5 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi5 p₀) u → u = t₀)
    (heq : |phi5 p₀ t₀| = phi5_b p₀) :
    phi5_b p₀ ∈ Set.Ioo (0.026471 : ℝ) 0.026472 := by
  have hs := phi5_p0_mem_sharp hp₀ ht₀ hmin hextr heq
  have hlo : phi5_b (0.07242528 : ℝ) < phi5_b p₀ := phi5_b_strictAnti hs.2
  have hhi : phi5_b p₀ < phi5_b (0.0724252 : ℝ) := phi5_b_strictAnti hs.1
  have hb_lo := (phi5_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.07242528)).1
  have hb_hi := (phi5_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.0724252)).2
  constructor
  · linarith [show (0.026471 : ℝ) < (3.14159265358 / 2 : ℝ) ^ 2 - 2 -
      0.07242528 * (3.14159265359 / 2 : ℝ) ^ 4 by norm_num]
  · linarith [show (3.14159265359 / 2 : ℝ) ^ 2 - 2 -
      0.0724252 * (3.14159265358 / 2 : ℝ) ^ 4 < (0.026472 : ℝ) by norm_num]

/-- Proposition 5: sharp fourth-order inequality on `(0, π / 2)` with best-possible constants
`A5` and `B5`. -/
theorem proposition5 :
    (∀ x ∈ Set.Ioo 0 (π / 2),
      2 + A5 * x ^ 4 < (x / Real.sin x) ^ 2 + x / Real.tan x ∧
        (x / Real.sin x) ^ 2 + x / Real.tan x < 2 + B5 * x ^ 4) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        2 + p * x ^ 4 ≤ (x / Real.sin x) ^ 2 + x / Real.tan x) → p ≤ A5) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        (x / Real.sin x) ^ 2 + x / Real.tan x ≤ 2 + p * x ^ 4) → B5 ≤ p) := by
  have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
  refine ⟨fun x hx ↦ ⟨(statement5_i A5 ⟨A5_pos, le_rfl⟩ x hx).2,
      (statement5_iii B5 le_rfl x hx).1⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · refine ge_of_tendsto g5_tendsto_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hpi2] with x hx
    have hphi : 0 ≤ phi5 p x := by rw [phi5_apply]; linarith [hp x hx]
    rw [phi5_eq_sub_mul hx.1.ne'] at hphi
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hphi (pow_pos hx.1 4))
  · refine le_of_tendsto g5_tendsto_nhdsLT_pi_div_two ?_
    filter_upwards [Ioo_mem_nhdsLT hpi2] with x hx
    have hphi : phi5 p x ≤ 0 := by rw [phi5_apply]; linarith [hp x hx]
    rw [phi5_eq_sub_mul hx.1.ne'] at hphi
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hphi (pow_pos hx.1 4))

/-- Mortici's Theorem 5: for every `x ∈ (0, π / 2)`,
`2 + 2 / 45 * x ^ 4 < (x / sin x) ^ 2 + x / tan x`. -/
theorem theorem5_mortici :
    ∀ x ∈ Set.Ioo 0 (π / 2),
      2 + 2 / 45 * x ^ 4 < (x / Real.sin x) ^ 2 + x / Real.tan x := by
  intro x hx
  simpa [A5_def] using (proposition5.1 x hx).1

end

end Papers.arxiv_2404_05733
