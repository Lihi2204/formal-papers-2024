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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2404_05733.Errata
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

/-!
# Stratified Improvement of Mortici's Theorem 6 (`arXiv:2404.05733v2`, Statement 6)

This module formalizes the Improvement of Theorem 6 from Banjac, Malešević, Mićović,
Mihailović, and Savatović (`arXiv:2404.05733v2`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Constants and Boundary Function**: `A6`, `B6`, `phi6_b`, strict positivity, ordering
   `A6 < B6`, and decimal enclosures matching Proposition 6.
2. **Stratification and Monotonicity Ratio (Lemma 11)**: `lemma11_phi6_decreasinglyStratified`,
   `g6`, `g6_hasDerivAt`, `g6_strictMonoOn` (via `f6_pos`), endpoint limits `A6` at `0⁺` and `B6`
   at `(π / 2)⁻`, and `g6_range_eq`.
3. **Statement 6, Certified Minimax Brackets, Proposition 6, and Mortici's Theorem 6**:
   `statement6_i`, `statement6_ii`, `statement6_iii`, `statement6_iv_v` (combining
   `nike_theorem_of_zero`, `theorem7'_repaired`, and
   `Real.minimax_sInf_sSup_of_decreasinglyStratified`),
   certified bounds `statement6_p0_bounds`, `statement6_d0_bounds`, `proposition6`, and
   `theorem6_mortici`.

## Source correspondence

* `arXiv.TeX` (`arXiv:2404.05733v2`):
  * Theorem 6 (lines 161–166): `theorem6_mortici`
  * Lemma 11 (lines 2158–2169): `lemma11_phi6_decreasinglyStratified`
  * Statement 6 `(i)`–`(v)` (lines 2171–2281): `statement6_i`, `statement6_ii`, `statement6_iii`,
    `statement6_iv_v`, `statement6_p0_bounds`, `statement6_d0_bounds`
  * Proposition 6 (lines 2286–2298): `proposition6`
-/

namespace Papers.arxiv_2404_05733

public section

open Filter Real Set
open scoped Nat Topology

/-! ### 1. Constants and boundary limit function -/

/-- Optimal lower sixth-order constant `A₆ = 1 / 210` for Statement 6. -/
noncomputable def A6 : ℝ :=
  1 / 210

/-- Definitional expansion of `A6`. -/
theorem A6_def : A6 = 1 / 210 := by
  rfl

/-- Pointwise evaluation lemma for `A6`. -/
@[simp]
theorem A6_apply : A6 = 1 / 210 := by
  rfl

/-- Optimal upper sixth-order constant `B₆ = (480 * π - 2 * π ^ 4 - 1280) / (5 * π ^ 6)` for
Statement 6. -/
noncomputable def B6 : ℝ :=
  (480 * π - 2 * π ^ 4 - 1280) / (5 * π ^ 6)

/-- Definitional expansion of `B6`. -/
theorem B6_def : B6 = (480 * π - 2 * π ^ 4 - 1280) / (5 * π ^ 6) := by
  rfl

/-- Pointwise evaluation lemma for `B6`. -/
@[simp]
theorem B6_apply : B6 = (480 * π - 2 * π ^ 4 - 1280) / (5 * π ^ 6) := by
  rfl

/-- Strict positivity of `A6`. -/
theorem A6_pos : 0 < A6 := by
  rw [A6_def]
  norm_num

/-- Strict positivity of `B6`. -/
theorem B6_pos : 0 < B6 := by
  rw [B6_def]
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  have hpi4 : π ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  norm_num at hpi4
  exact div_pos (by linarith) (mul_pos (by norm_num) (pow_pos Real.pi_pos 6))

/-- Strict ordering `A6 < B6`. -/
theorem A6_lt_B6 : A6 < B6 := by
  rw [A6_def, B6_def,
    div_lt_div_iff₀ (by norm_num) (mul_pos (by norm_num) (pow_pos Real.pi_pos 6))]
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  have hpi4 : π ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpi6 : π ^ 6 < (3.1416 : ℝ) ^ 6 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  norm_num at hpi4 hpi6
  linarith

/-- Decimal enclosure `0.0047619 < A6 < 0.0047620`. -/
theorem A6_bounds : 0.0047619 < A6 ∧ A6 < 0.0047620 := by
  rw [A6_def]
  norm_num

/-- Decimal enclosure `0.0068954 < B6 < 0.0068955`. -/
theorem B6_bounds : 0.0068954 < B6 ∧ B6 < 0.0068955 := by
  rw [B6_def]
  have hpi_lo : (3.14159265358979 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have hpi_hi : π < 3.14159265358980 := by linarith [Real.pi_lt_d20]
  have h4_lo : (3.14159265358979 : ℝ) ^ 4 < π ^ 4 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h4_hi : π ^ 4 < (3.14159265358980 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have h6_lo : (3.14159265358979 : ℝ) ^ 6 < π ^ 6 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h6_hi : π ^ 6 < (3.14159265358980 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  norm_num at h4_lo h4_hi h6_lo h6_hi
  constructor
  · rw [lt_div_iff₀ (mul_pos (by norm_num) (pow_pos Real.pi_pos 6))]
    linarith
  · rw [div_lt_iff₀ (mul_pos (by norm_num) (pow_pos Real.pi_pos 6))]
    linarith

/-- Right-endpoint boundary limit `φ₆_b p = lim_{x → (π / 2)⁻} phi6 p x`. -/
noncomputable def phi6_b (p : ℝ) : ℝ :=
  3 * π / 2 - 4 - 1 / 10 * (π / 2) ^ 4 - p * (π / 2) ^ 6

/-- Definitional expansion of `phi6_b`. -/
theorem phi6_b_def :
    phi6_b = fun p : ℝ ↦ 3 * π / 2 - 4 - 1 / 10 * (π / 2) ^ 4 - p * (π / 2) ^ 6 := by
  rfl

/-- Pointwise evaluation lemma for `phi6_b`. -/
@[simp]
theorem phi6_b_apply (p : ℝ) :
    phi6_b p = 3 * π / 2 - 4 - 1 / 10 * (π / 2) ^ 4 - p * (π / 2) ^ 6 := by
  rfl

/-- Factorization `phi6_b p = (B6 - p) * (π / 2) ^ 6`. -/
theorem phi6_b_eq_sub_mul (p : ℝ) : phi6_b p = (B6 - p) * (π / 2) ^ 6 := by
  rw [phi6_b_apply, B6_def]
  field_simp [Real.pi_ne_zero]
  ring

/-- Vanishing of `phi6_b` at `B6`. -/
theorem phi6_b_B6 : phi6_b B6 = 0 := by
  rw [phi6_b_eq_sub_mul, sub_self, zero_mul]

/-- Positivity of `phi6_b p` for `p < B6`. -/
theorem phi6_b_pos {p : ℝ} (hp : p < B6) : 0 < phi6_b p := by
  rw [phi6_b_eq_sub_mul]
  exact mul_pos (sub_pos.mpr hp) (pow_pos (half_pos Real.pi_pos) 6)

/-- Strict antitonicity of `phi6_b`. -/
theorem phi6_b_strictAnti : StrictAnti phi6_b := by
  intro p₁ p₂ hp
  rw [phi6_b_apply, phi6_b_apply]
  have hpos : 0 < (π / 2) ^ 6 := pow_pos (half_pos Real.pi_pos) 6
  nlinarith

/-! ### 2. Stratification and monotonicity of the ratio `g6` -/

/-- Auxiliary stratification ratio `g₆(x)` associated with `phi6`. -/
noncomputable def g6 (x : ℝ) : ℝ :=
  (3 * x / Real.sin x + Real.cos x - 4 - 1 / 10 * x ^ 4) / x ^ 6

/-- Definitional expansion of `g6`. -/
theorem g6_def :
    g6 = fun x : ℝ ↦ (3 * x / Real.sin x + Real.cos x - 4 - 1 / 10 * x ^ 4) / x ^ 6 := by
  rfl

/-- Pointwise evaluation lemma for `g6`. -/
@[simp]
theorem g6_apply (x : ℝ) :
    g6 x = (3 * x / Real.sin x + Real.cos x - 4 - 1 / 10 * x ^ 4) / x ^ 6 := by
  rfl

/-- Decreasing stratification of `phi6` with respect to `p ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem lemma11_phi6_decreasinglyStratified :
    Real.IsDecreasinglyStratified phi6 (Set.Ioi 0) (Set.Ioo 0 (π / 2)) := by
  rw [Real.isDecreasinglyStratified_iff]
  intro x hx p₁ _ p₂ _
  have hx6 : 0 < x ^ 6 := pow_pos hx.1 6
  simp only [phi6_apply]
  constructor <;> intro h <;> nlinarith

/-- Factorization `phi6 p x = (g6 x - p) * x ^ 6` away from `x = 0`. -/
theorem phi6_eq_sub_mul {p x : ℝ} (hx : x ≠ 0) : phi6 p x = (g6 x - p) * x ^ 6 := by
  rw [phi6_apply, g6_apply]
  field_simp [hx]

/-- Equivalence `phi6 p x = 0 ↔ p = g6 x` away from `x = 0`. -/
theorem phi6_eq_zero_iff_eq_g6 {p x : ℝ} (hx : x ≠ 0) : phi6 p x = 0 ↔ p = g6 x := by
  rw [phi6_eq_sub_mul hx, mul_eq_zero, sub_eq_zero, or_iff_left (pow_ne_zero 6 hx), eq_comm]

/-- Exact derivative formula `g6'(x) = f6 x / (10 * x ^ 7 * sin x ^ 2)` away from `x = 0` and
`sin x = 0`. -/
theorem g6_hasDerivAt {x : ℝ} (hx : x ≠ 0) (hsin : Real.sin x ≠ 0) :
    HasDerivAt g6 (f6 x / (10 * x ^ 7 * Real.sin x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t) (3 * 1) x := (hasDerivAt_id' x).const_mul 3
  have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t / Real.sin t)
      ((3 * 1 * Real.sin x - 3 * x * Real.cos x) / Real.sin x ^ 2) x :=
    h1.div (Real.hasDerivAt_sin x) hsin
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 / 10 * t ^ 4) (1 / 10 * ((4 : ℕ) * x ^ 3)) x :=
    (hasDerivAt_pow 4 x).const_mul (1 / 10)
  have hN : HasDerivAt (fun t : ℝ ↦ 3 * t / Real.sin t + Real.cos t - 4 - 1 / 10 * t ^ 4)
      ((3 * 1 * Real.sin x - 3 * x * Real.cos x) / Real.sin x ^ 2 + (-Real.sin x) - 0 -
        1 / 10 * ((4 : ℕ) * x ^ 3)) x :=
    ((h2.add (Real.hasDerivAt_cos x)).sub (hasDerivAt_const x 4)).sub h3
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 6) ((6 : ℕ) * x ^ 5) x := hasDerivAt_pow 6 x
  have hg : g6 = fun t : ℝ ↦ (3 * t / Real.sin t + Real.cos t - 4 - 1 / 10 * t ^ 4) / t ^ 6 :=
    g6_def
  rw [hg]
  refine (hN.div hden (pow_ne_zero 6 hx)).congr_deriv ?_
  rw [f6_apply]
  push_cast
  field_simp [hx, hsin]
  ring

private lemma sin_pos_of_mem_Ioo_pi_div_two {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    0 < Real.sin x :=
  Real.sin_pos_of_mem_Ioo ⟨hx.1, hx.2.trans (half_lt_self Real.pi_pos)⟩

private lemma cos_pos_of_mem_Ioo_pi_div_two {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩

/-- Continuity of `g6` on `(0, π / 2)`. -/
theorem g6_continuousOn : ContinuousOn g6 (Set.Ioo 0 (π / 2)) := fun _ hx ↦
  (g6_hasDerivAt hx.1.ne' (sin_pos_of_mem_Ioo_pi_div_two hx).ne').continuousAt.continuousWithinAt

/-- Strict monotonicity of `g6` on `(0, π / 2)`. -/
theorem g6_strictMonoOn : StrictMonoOn g6 (Set.Ioo 0 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (π / 2)) g6_continuousOn fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have hsin := sin_pos_of_mem_Ioo_pi_div_two hx
  rw [(g6_hasDerivAt hx.1.ne' hsin.ne').deriv]
  exact div_pos (f6_pos hx)
    (mul_pos (mul_pos (by norm_num) (pow_pos hx.1 7)) (sq_pos_of_pos hsin))

/-- Right-hand limit `g6 x → A6` as `x → 0⁺`. -/
theorem g6_tendsto_nhdsGT_zero : Tendsto g6 (𝓝[>] 0) (𝓝 A6) := by
  have heq : (fun x : ℝ ↦ phi6 0 x / x ^ 6) = g6 := by
    ext x
    rw [phi6_apply, g6_apply]
    ring
  have ht := phi6_div_pow_tendsto_nhdsGT_zero 0
  rw [heq, sub_zero, ← A6_def] at ht
  exact ht

/-- Left-hand limit `g6 x → B6` as `x → (π / 2)⁻`. -/
theorem g6_tendsto_nhdsLT_pi_div_two : Tendsto g6 (𝓝[<] (π / 2)) (𝓝 B6) := by
  have hpi2 : (π / 2 : ℝ) ≠ 0 := (half_pos Real.pi_pos).ne'
  have hsin : Real.sin (π / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; norm_num
  have hcont : ContinuousAt g6 (π / 2) := (g6_hasDerivAt hpi2 hsin).continuousAt
  have hval : g6 (π / 2) = B6 := by
    rw [g6_apply, B6_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
    field_simp [Real.pi_ne_zero]
    ring
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Strict lower bound `A6 < g6 x` on `(0, π / 2)`. -/
theorem A6_lt_g6 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : A6 < g6 x := by
  let w : ℝ := x / 2
  have hwx : w < x := half_lt_self hx.1
  have hw_mem : w ∈ Set.Ioo 0 (π / 2) := ⟨half_pos hx.1, hwx.trans hx.2⟩
  have hle : A6 ≤ g6 w := by
    refine le_of_tendsto g6_tendsto_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hw_mem.1] with y hy
    exact (g6_strictMonoOn ⟨hy.1, hy.2.trans hw_mem.2⟩ hw_mem hy.2).le
  exact hle.trans_lt (g6_strictMonoOn hw_mem hx hwx)

/-- Strict upper bound `g6 x < B6` on `(0, π / 2)`. -/
theorem g6_lt_B6 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : g6 x < B6 := by
  let z : ℝ := (x + π / 2) / 2
  have hxz : x < z := by dsimp [z]; linarith [hx.2]
  have hz_mem : z ∈ Set.Ioo 0 (π / 2) := ⟨hx.1.trans hxz, by dsimp [z]; linarith [hx.2]⟩
  have hle : g6 z ≤ B6 := by
    refine ge_of_tendsto g6_tendsto_nhdsLT_pi_div_two ?_
    filter_upwards [Ioo_mem_nhdsLT hz_mem.2] with y hy
    exact (g6_strictMonoOn hz_mem ⟨hz_mem.1.trans hy.1, hy.2⟩ hy.1).le
  exact (g6_strictMonoOn hx hz_mem hxz).trans_le hle

/-- Exact image `g6 '' Set.Ioo 0 (π / 2) = Set.Ioo A6 B6`. -/
theorem g6_range_eq : g6 '' Set.Ioo 0 (π / 2) = Set.Ioo A6 B6 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨A6_lt_g6 hx, g6_lt_B6 hx⟩
  · intro p hp
    have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
    obtain ⟨u, hu_lt, hu_Ioo⟩ :=
      ((g6_tendsto_nhdsGT_zero.eventually (Iio_mem_nhds hp.1)).and (Ioo_mem_nhdsGT hpi2)).exists
    obtain ⟨v, hv_gt, hv_Ioo⟩ :=
      ((g6_tendsto_nhdsLT_pi_div_two.eventually (Ioi_mem_nhds hp.2)).and
        (Ioo_mem_nhdsLT hu_Ioo.2)).exists
    have hsub : Set.Icc u v ⊆ Set.Ioo 0 (π / 2) :=
      fun y hy ↦ ⟨hu_Ioo.1.trans_le hy.1, hy.2.trans_lt hv_Ioo.2⟩
    obtain ⟨x, hx_Icc, hx_eq⟩ :=
      intermediate_value_Icc hv_Ioo.1.le (g6_continuousOn.mono hsub) ⟨hu_lt.le, hv_gt.le⟩
    exact ⟨x, hsub hx_Icc, hx_eq⟩

/-! ### 3. Statement 6 (`(i)`–`(v)`), Nike bridge, and minimax optimality -/

private lemma phi6_lt_zero_iff {p x : ℝ} :
    phi6 p x < 0 ↔ 3 * (x / Real.sin x) + Real.cos x < 4 + 1 / 10 * x ^ 4 + p * x ^ 6 := by
  rw [phi6_apply]
  have hmul : 3 * x / Real.sin x = 3 * (x / Real.sin x) := mul_div_assoc 3 x (Real.sin x)
  constructor <;> intro h <;> linarith

private lemma zero_lt_phi6_iff {p x : ℝ} :
    0 < phi6 p x ↔ 4 + 1 / 10 * x ^ 4 + p * x ^ 6 < 3 * (x / Real.sin x) + Real.cos x := by
  rw [phi6_apply]
  have hmul : 3 * x / Real.sin x = 3 * (x / Real.sin x) := mul_div_assoc 3 x (Real.sin x)
  constructor <;> intro h <;> linarith

/-- Statement 6(i): for `p ∈ (0, A6]` and `x ∈ (0, π / 2)`, the lower bound holds monotonically
for `p` and strictly at `A6`. -/
theorem statement6_i :
    ∀ p ∈ Set.Ioc 0 A6, ∀ x ∈ Set.Ioo 0 (π / 2),
      4 + 1 / 10 * x ^ 4 + p * x ^ 6 ≤ 4 + 1 / 10 * x ^ 4 + A6 * x ^ 6 ∧
      4 + 1 / 10 * x ^ 4 + A6 * x ^ 6 < 3 * (x / Real.sin x) + Real.cos x := by
  intro p hp x hx
  have hx6 : 0 < x ^ 6 := pow_pos hx.1 6
  refine ⟨by nlinarith [hp.2], zero_lt_phi6_iff.mp ?_⟩
  rw [phi6_eq_sub_mul hx.1.ne']
  exact mul_pos (sub_pos.mpr (A6_lt_g6 hx)) hx6

/-- Statement 6(ii): for `p ∈ (A6, B6)`, `phi6 p` has a unique zero `x₀ ∈ (0, π / 2)`, with
reversed strict inequalities on `(0, x₀)` and `(x₀, π / 2)`. -/
theorem statement6_ii :
    ∀ p ∈ Set.Ioo A6 B6,
      ∃! x₀ ∈ Set.Ioo 0 (π / 2),
        phi6 p x₀ = 0 ∧
          (∀ x ∈ Set.Ioo 0 x₀,
            3 * (x / Real.sin x) + Real.cos x < 4 + 1 / 10 * x ^ 4 + p * x ^ 6) ∧
          (∀ x ∈ Set.Ioo x₀ (π / 2),
            4 + 1 / 10 * x ^ 4 + p * x ^ 6 < 3 * (x / Real.sin x) + Real.cos x) := by
  intro p hp
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := g6_range_eq ▸ hp
  refine ⟨x₀, ⟨hx₀, (phi6_eq_zero_iff_eq_g6 hx₀.1.ne').mpr hx₀_eq.symm, ?_, ?_⟩, ?_⟩
  · intro x hx
    have hx_mem : x ∈ Set.Ioo 0 (π / 2) := ⟨hx.1, hx.2.trans hx₀.2⟩
    have hlt : g6 x < p := hx₀_eq ▸ g6_strictMonoOn hx_mem hx₀ hx.2
    refine phi6_lt_zero_iff.mp ?_
    rw [phi6_eq_sub_mul hx_mem.1.ne']
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (pow_pos hx_mem.1 6)
  · intro x hx
    have hx_mem : x ∈ Set.Ioo 0 (π / 2) := ⟨hx₀.1.trans hx.1, hx.2⟩
    have hlt : p < g6 x := hx₀_eq ▸ g6_strictMonoOn hx₀ hx_mem hx.1
    refine zero_lt_phi6_iff.mp ?_
    rw [phi6_eq_sub_mul hx_mem.1.ne']
    exact mul_pos (sub_pos.mpr hlt) (pow_pos hx_mem.1 6)
  · intro y ⟨hy, hy_zero, _⟩
    have hy_eq : g6 y = p := ((phi6_eq_zero_iff_eq_g6 hy.1.ne').mp hy_zero).symm
    exact g6_strictMonoOn.injOn hy hx₀ (hy_eq.trans hx₀_eq.symm)

/-- Statement 6(iii): for `p ∈ [B6, ∞)` and `x ∈ (0, π / 2)`, the upper bound holds strictly at
`B6` and monotonically for `p`. -/
theorem statement6_iii :
    ∀ p ∈ Set.Ici B6, ∀ x ∈ Set.Ioo 0 (π / 2),
      3 * (x / Real.sin x) + Real.cos x < 4 + 1 / 10 * x ^ 4 + B6 * x ^ 6 ∧
      4 + 1 / 10 * x ^ 4 + B6 * x ^ 6 ≤ 4 + 1 / 10 * x ^ 4 + p * x ^ 6 := by
  intro p hp x hx
  have hx6 : 0 < x ^ 6 := pow_pos hx.1 6
  refine ⟨phi6_lt_zero_iff.mp ?_, by nlinarith [Set.mem_Ici.mp hp]⟩
  rw [phi6_eq_sub_mul hx.1.ne']
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (g6_lt_B6 hx)) hx6

private lemma phi6_nike_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo A6 B6) :
    ∃ t ∈ Set.Ioo 0 (π / 2),
      (∀ x ∈ Set.Ioo 0 (π / 2), x ≠ t → phi6 p t < phi6 p x) ∧
      IsLocalMin (phi6 p) t ∧
      ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi6 p) u → u = t := by
  have hpA : 1 / 210 < p := by rw [← A6_def]; exact hp.1
  have hpB : p < (480 * π - 2 * π ^ 4 - 1280) / (5 * π ^ 6) := by rw [← B6_def]; exact hp.2
  obtain ⟨x₀, hx₀_mem, _, _, _, _, t, ht_mem, ht_min, _, hmin, hextr⟩ :=
    nike_theorem_of_zero (half_pos Real.pi_pos) (by decide : 2 ≤ 7)
      (fun k _ ↦ phi6_differentiableOn_iteratedDeriv p k)
      (fun _ hx ↦ phi6_iteratedDeriv_seven_pos p hx)
      (phi6_iteratedDeriv_neg_nhdsGT hpA) (phi6_iteratedDeriv_pos_nhdsLT hpB)
  exact ⟨t, ⟨ht_mem.1, ht_mem.2.trans hx₀_mem.2⟩, ht_min, hmin, hextr⟩

private lemma phi6_abs_bddAbove (p : ℝ) :
    BddAbove ((fun x ↦ |phi6 p x|) '' Set.Ioo 0 (π / 2)) := by
  refine ⟨3 * π / 2 + 1 + 4 + 1 / 10 * (π / 2) ^ 4 + |p| * (π / 2) ^ 6, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : 0 < x := hx.1
  have hsin_pos : 0 < Real.sin x := sin_pos_of_mem_Ioo_pi_div_two hx
  have hjordan : 2 / π * x ≤ Real.sin x := Real.mul_le_sin hx0.le hx.2.le
  have h2pi_pos : 0 < 2 / π * x := mul_pos (div_pos (by norm_num) Real.pi_pos) hx0
  have hdiv_le : 3 * x / Real.sin x ≤ 3 * π / 2 := by
    calc 3 * x / Real.sin x ≤ 3 * x / (2 / π * x) :=
          div_le_div_of_nonneg_left (by positivity) h2pi_pos hjordan
      _ = 3 * π / 2 := by field_simp [hx0.ne', Real.pi_ne_zero]
  have habs_sin : |3 * x / Real.sin x| ≤ 3 * π / 2 := by
    rwa [abs_of_nonneg (div_nonneg (by positivity) hsin_pos.le)]
  have habs_cos : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  have habs_x4 : |1 / 10 * x ^ 4| ≤ 1 / 10 * (π / 2) ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx.2.le 4) (by norm_num)
  have habs_px6 : |p * x ^ 6| ≤ |p| * (π / 2) ^ 6 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx0.le 6)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx.2.le 6) (abs_nonneg p)
  dsimp only
  rw [phi6_apply]
  have htri :
      |3 * x / Real.sin x + Real.cos x - 4 - 1 / 10 * x ^ 4 - p * x ^ 6| ≤
        |3 * x / Real.sin x| + |Real.cos x| + 4 + |1 / 10 * x ^ 4| + |p * x ^ 6| := by
    have h1 := abs_sub_le (3 * x / Real.sin x + Real.cos x - 4 - 1 / 10 * x ^ 4) 0 (p * x ^ 6)
    have h2 := abs_sub_le (3 * x / Real.sin x + Real.cos x - 4) 0 (1 / 10 * x ^ 4)
    have h3 := abs_sub_le (3 * x / Real.sin x + Real.cos x) 0 4
    have h4 := abs_add_le (3 * x / Real.sin x) (Real.cos x)
    simp only [sub_zero, zero_sub, abs_neg] at h1 h2 h3
    norm_num at h3
    linarith
  linarith

/-- Statement 6(iv)–(v): existence, uniqueness on `(A6, B6)`, equioscillation bounds, and global
`Set.Ioi 0` minimax optimality for `phi6`. -/
theorem statement6_iv_v :
    (∃! p₀ ∈ Set.Ioo A6 B6, ∃ t₀ ∈ Set.Ioo 0 (π / 2), IsLocalMin (phi6 p₀) t₀ ∧
      (∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi6 p₀) u → u = t₀) ∧
      |phi6 p₀ t₀| = phi6_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo A6 B6, ∀ t₀ ∈ Set.Ioo 0 (π / 2), IsLocalMin (phi6 p₀) t₀ →
      (∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi6 p₀) u → u = t₀) →
      |phi6 p₀ t₀| = phi6_b p₀ →
      0 < phi6_b p₀ ∧ phi6 p₀ t₀ < 0 ∧
      (∀ x ∈ Set.Ioo 0 (π / 2), |phi6 p₀ x| ≤ phi6_b p₀) ∧
      sSup ((fun x ↦ |phi6 p₀ x|) '' Set.Ioo 0 (π / 2)) = phi6_b p₀ ∧
      (∀ p ∈ Set.Ioi 0, ∀ M : ℝ, (∀ x ∈ Set.Ioo 0 (π / 2), |phi6 p x| ≤ M) →
        phi6_b p₀ ≤ M) ∧
      |phi6 p₀ t₀| =
        sInf ((fun p ↦ sSup ((fun x ↦ |phi6 p x|) '' Set.Ioo 0 (π / 2))) '' Set.Ioi 0)) := by
  have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
  have hcont_x : ∀ p ∈ Set.Icc A6 B6, ContinuousOn (phi6 p) (Set.Ioo 0 (π / 2)) :=
    fun p _ ↦ phi6_continuousOn p
  have hcont_p : ∀ x ∈ Set.Ioo 0 (π / 2), ContinuousOn (fun p ↦ phi6 p x) (Set.Icc A6 B6) :=
    fun x _ ↦ ((continuous_const.sub (continuous_id.mul continuous_const) :
      Continuous fun p : ℝ ↦
        (3 * x / Real.sin x + Real.cos x - 4 - 1 / 10 * x ^ 4) - p * x ^ 6).congr
      fun p ↦ by simp only [Pi.sub_apply, phi6_apply]).continuousOn
  have hb : ∀ p ∈ Set.Icc A6 B6, Tendsto (phi6 p) (𝓝[<] (π / 2)) (𝓝 (phi6_b p)) := fun p _ ↦ by
    simpa [phi6_b_apply] using phi6_tendsto_nhdsLT_pi_div_two p
  have hcont_b : ContinuousOn phi6_b (Set.Icc A6 B6) :=
    ((continuous_const.sub (continuous_id.mul continuous_const) :
      Continuous fun p : ℝ ↦
        (3 * π / 2 - 4 - 1 / 10 * (π / 2) ^ 4) - p * (π / 2) ^ 6).congr
      fun p ↦ by simp only [Pi.sub_apply, phi6_b_apply]).continuousOn
  have hlextr : ∀ p ∈ Set.Ioo A6 B6, ∃ t ∈ Set.Ioo 0 (π / 2),
      IsLocalMin (phi6 p) t ∧ ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi6 p) u → u = t := by
    intro p hp
    obtain ⟨t, ht, _, hmin, hextr⟩ := phi6_nike_of_mem_Ioo hp
    exact ⟨t, ht, hmin, hextr⟩
  have hd_lt : ∃ x ∈ Set.Ioo 0 (π / 2), phi6 B6 x < -phi6_b B6 := by
    have h1 : (1 : ℝ) ∈ Set.Ioo 0 (π / 2) := ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩
    have hlt : phi6 B6 1 < 0 := by
      rw [phi6_eq_sub_mul one_ne_zero, one_pow, mul_one, sub_neg]
      exact g6_lt_B6 h1
    rw [phi6_b_B6, neg_zero]
    exact ⟨1, h1, hlt⟩
  have hc_pos : 0 < phi6_b A6 := phi6_b_pos A6_lt_B6
  have hc_lt : ∀ x ∈ Set.Ioo 0 (π / 2), -phi6_b A6 < phi6 A6 x := fun x hx ↦ by
    have hpos : 0 < phi6 A6 x := by
      rw [phi6_eq_sub_mul hx.1.ne']
      exact mul_pos (sub_pos.mpr (A6_lt_g6 hx)) (pow_pos hx.1 6)
    linarith
  obtain ⟨huniq, hprop⟩ :=
    theorem7'_repaired hpi2 A6_pos A6_lt_B6 lemma11_phi6_decreasinglyStratified hcont_x hcont_p
      (phi6_tendsto_nhdsGT_zero A6) (phi6_tendsto_nhdsGT_zero B6) hb hcont_b hlextr
      hd_lt hc_pos hc_lt
  obtain ⟨_, hinf⟩ :=
    Real.minimax_sInf_sSup_of_decreasinglyStratified hpi2 A6_pos A6_lt_B6
      lemma11_phi6_decreasinglyStratified hcont_x hcont_p (phi6_tendsto_nhdsGT_zero A6)
      (phi6_tendsto_nhdsGT_zero B6) hb hcont_b hlextr hd_lt hc_pos hc_lt
      fun p _ ↦ phi6_abs_bddAbove p
  refine ⟨huniq, fun p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀ ↦ ?_⟩
  obtain ⟨hb_pos, hneg₀, hle₀, hsup₀, hopt⟩ := hprop p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀
  exact ⟨hb_pos, hneg₀, hle₀, hsup₀, hopt, hinf p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀⟩

/-! ### 4. Certified rational brackets for `p₀` and `d₀` -/

private lemma sinMaclaurinPoly_five_eq (t : ℝ) :
    sinMaclaurinPoly 5 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  conv_lhs => rw [show (5 : ℕ) = 4 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_four]
  norm_num [Nat.factorial]

private lemma sinMaclaurinPoly_six_eq (t : ℝ) :
    sinMaclaurinPoly 6 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 := by
  conv_lhs => rw [show (6 : ℕ) = 5 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_five_eq]
  have hfac : ((2 * 5 + 1).factorial : ℝ) = 39916800 := by
    rw [show 2 * 5 + 1 = 11 by rfl, show Nat.factorial 11 = 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma sinMaclaurinPoly_seven_eq (t : ℝ) :
    sinMaclaurinPoly 7 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800 := by
  conv_lhs => rw [show (7 : ℕ) = 6 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_six_eq]
  have hfac : ((2 * 6 + 1).factorial : ℝ) = 6227020800 := by
    rw [show 2 * 6 + 1 = 13 by rfl,
      show Nat.factorial 13 = 13 * 12 * 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma sinMaclaurinPoly_eight_eq (t : ℝ) :
    sinMaclaurinPoly 8 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800 - t ^ 15 / 1307674368000 := by
  conv_lhs => rw [show (8 : ℕ) = 7 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_seven_eq]
  have hfac : ((2 * 7 + 1).factorial : ℝ) = 1307674368000 := by
    rw [show 2 * 7 + 1 = 15 by rfl,
      show Nat.factorial 15 = 15 * 14 * 13 * 12 * 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma cosMaclaurinPoly_five_eq (t : ℝ) :
    cosMaclaurinPoly 5 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  conv_lhs => rw [show (5 : ℕ) = 4 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_four]
  norm_num [Nat.factorial]

private lemma cosMaclaurinPoly_six_eq (t : ℝ) :
    cosMaclaurinPoly 6 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 := by
  conv_lhs => rw [show (6 : ℕ) = 5 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_five_eq]
  norm_num [Nat.factorial]; ring

private lemma cosMaclaurinPoly_seven_eq (t : ℝ) :
    cosMaclaurinPoly 7 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 := by
  conv_lhs => rw [show (7 : ℕ) = 6 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_six_eq]
  have hfac : ((2 * 6).factorial : ℝ) = 479001600 := by
    rw [show 2 * 6 = 12 by rfl, show Nat.factorial 12 = 12 * 11 * Nat.factorial 10 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma cosMaclaurinPoly_eight_eq (t : ℝ) :
    cosMaclaurinPoly 8 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200 := by
  conv_lhs => rw [show (8 : ℕ) = 7 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_seven_eq]
  have hfac : ((2 * 7).factorial : ℝ) = 87178291200 := by
    rw [show 2 * 7 = 14 by rfl,
      show Nat.factorial 14 = 14 * 13 * 12 * 11 * Nat.factorial 10 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma phi6_b_bounds_at {p : ℝ} (hp : 0 ≤ p) :
    3 * (3.14159265358979 : ℝ) / 2 - 4 - 1 / 10 * ((3.14159265358980 : ℝ) / 2) ^ 4 -
        p * ((3.14159265358980 : ℝ) / 2) ^ 6 ≤ phi6_b p ∧
      phi6_b p ≤ 3 * (3.14159265358980 : ℝ) / 2 - 4 - 1 / 10 * ((3.14159265358979 : ℝ) / 2) ^ 4 -
        p * ((3.14159265358979 : ℝ) / 2) ^ 6 := by
  have hpi_lo : (3.14159265358979 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have hpi_hi : π < 3.14159265358980 := by linarith [Real.pi_lt_d20]
  have h4_lo : ((3.14159265358979 : ℝ) / 2) ^ 4 < (π / 2) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  have h4_hi : (π / 2) ^ 4 < ((3.14159265358980 : ℝ) / 2) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  have h6_lo : ((3.14159265358979 : ℝ) / 2) ^ 6 < (π / 2) ^ 6 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  have h6_hi : (π / 2) ^ 6 < ((3.14159265358980 : ℝ) / 2) ^ 6 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  rw [phi6_b_apply]
  constructor
  · have hmul : p * (π / 2) ^ 6 ≤ p * ((3.14159265358980 : ℝ) / 2) ^ 6 := by nlinarith
    linarith
  · have hmul : p * ((3.14159265358979 : ℝ) / 2) ^ 6 ≤ p * (π / 2) ^ 6 := by nlinarith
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
  have hminOn : IsMinOn f (Set.Ioo a b) t := fun x hx ↦ by
    by_cases hxt : x = t
    · simp [hxt]
    · exact (hmin x hx hxt).le
  have ht_deriv : deriv f t = 0 :=
    (hminOn.isLocalMin (isOpen_Ioo.mem_nhds ht)).deriv_eq_zero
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
      obtain ⟨M, hM_Icc, hM_max⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (htc.trans hy_oo.1).le) (hcont.mono hsub)
      have hfc_le : f c ≤ f M := hM_max ⟨htc.le, hy_oo.1.le⟩
      have hMt : M ≠ t := fun h ↦ by subst h; linarith [hmin c hc_mem htc.ne']
      have hMy : M ≠ y := fun h ↦ by subst h; linarith
      have hM_Ioo : M ∈ Set.Ioo t y :=
        ⟨lt_of_le_of_ne hM_Icc.1 hMt.symm, lt_of_le_of_ne hM_Icc.2 hMy⟩
      exact hMt
        (hextr M (hsub hM_Icc) (Or.inr (hM_max.isLocalMax (Icc_mem_nhds hM_Ioo.1 hM_Ioo.2))))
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
      obtain ⟨M, hM_Icc, hM_max⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (hy_oo.2.trans hdt).le) (hcont.mono hsub)
      have hfd_le : f d ≤ f M := hM_max ⟨hy_oo.2.le, hdt.le⟩
      have hMt : M ≠ t := fun h ↦ by subst h; linarith [hmin d hd_mem hdt.ne]
      have hMy : M ≠ y := fun h ↦ by subst h; linarith
      have hM_Ioo : M ∈ Set.Ioo y t :=
        ⟨lt_of_le_of_ne hM_Icc.1 hMy.symm, lt_of_le_of_ne hM_Icc.2 hMt⟩
      exact hMt
        (hextr M (hsub hM_Icc) (Or.inr (hM_max.isLocalMax (Icc_mem_nhds hM_Ioo.1 hM_Ioo.2))))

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

private noncomputable def phi6Deriv (p x : ℝ) : ℝ :=
  3 / Real.sin x - 3 * x * Real.cos x / Real.sin x ^ 2 - Real.sin x -
    2 / 5 * x ^ 3 - 6 * p * x ^ 5

private noncomputable def phi6Deriv2 (p x : ℝ) : ℝ :=
  -30 * p * x ^ 4 - 6 / 5 * x ^ 2 - 3 * x / Real.sin x + 6 * x / Real.sin x ^ 3 -
    Real.cos x - 6 * Real.cos x / Real.sin x ^ 2

private lemma phi6_hasDerivAt (p : ℝ) {x : ℝ} (hsin : Real.sin x ≠ 0) :
    HasDerivAt (phi6 p) (phi6Deriv p x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t) (3 * 1) x := (hasDerivAt_id' x).const_mul 3
  have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t / Real.sin t)
      ((3 * 1 * Real.sin x - 3 * x * Real.cos x) / Real.sin x ^ 2) x :=
    h1.div (Real.hasDerivAt_sin x) hsin
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 / 10 * t ^ 4) (1 / 10 * ((4 : ℕ) * x ^ 3)) x :=
    (hasDerivAt_pow 4 x).const_mul (1 / 10)
  have h4 : HasDerivAt (fun t : ℝ ↦ p * t ^ 6) (p * ((6 : ℕ) * x ^ 5)) x :=
    (hasDerivAt_pow 6 x).const_mul p
  have hsum := (((h2.add (Real.hasDerivAt_cos x)).sub (hasDerivAt_const x 4)).sub h3).sub h4
  have hsum' : HasDerivAt (phi6 p)
      ((3 * 1 * Real.sin x - 3 * x * Real.cos x) / Real.sin x ^ 2 + (-Real.sin x) - 0 -
        1 / 10 * ((4 : ℕ) * x ^ 3) - p * ((6 : ℕ) * x ^ 5)) x :=
    hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.add_apply, Pi.sub_apply, phi6_apply])
  refine hsum'.congr_deriv ?_
  rw [phi6Deriv]
  push_cast
  field_simp [hsin]
  ring

private lemma phi6Deriv_hasDerivAt (p : ℝ) {x : ℝ} (hsin : Real.sin x ≠ 0) :
    HasDerivAt (phi6Deriv p) (phi6Deriv2 p x) x := by
  have hsin_d := Real.hasDerivAt_sin x
  have hcos_d := Real.hasDerivAt_cos x
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 / Real.sin t)
      ((0 * Real.sin x - 3 * Real.cos x) / Real.sin x ^ 2) x :=
    (hasDerivAt_const x 3).div hsin_d hsin
  have hnum2 : HasDerivAt (fun t : ℝ ↦ 3 * t * Real.cos t)
      ((3 * 1) * Real.cos x + (3 * x) * (-Real.sin x)) x :=
    ((hasDerivAt_id' x).const_mul 3).mul hcos_d
  have hden2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2)
      ((2 : ℕ) * Real.sin x ^ 1 * Real.cos x) x :=
    hsin_d.fun_pow 2
  have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t * Real.cos t / Real.sin t ^ 2)
      ((((3 * 1) * Real.cos x + (3 * x) * (-Real.sin x)) * Real.sin x ^ 2 -
        (3 * x * Real.cos x) * ((2 : ℕ) * Real.sin x ^ 1 * Real.cos x)) /
          (Real.sin x ^ 2) ^ 2) x :=
    hnum2.div hden2 (pow_ne_zero 2 hsin)
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 / 5 * t ^ 3) (2 / 5 * ((3 : ℕ) * x ^ 2)) x :=
    (hasDerivAt_pow 3 x).const_mul (2 / 5)
  have h4 : HasDerivAt (fun t : ℝ ↦ 6 * p * t ^ 5) (6 * p * ((5 : ℕ) * x ^ 4)) x :=
    (hasDerivAt_pow 5 x).const_mul (6 * p)
  have hsum := (((h1.sub h2).sub hsin_d).sub h3).sub h4
  refine hsum.congr_deriv ?_
  rw [phi6Deriv2]
  have hcs : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := Real.cos_sq' x
  push_cast
  field_simp [hsin]
  rw [hcs]
  ring

private lemma deriv_phi6_hasDerivAt (p : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    HasDerivAt (deriv (phi6 p)) (phi6Deriv2 p x) x := by
  have hev : deriv (phi6 p) =ᶠ[𝓝 x] phi6Deriv p := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (phi6_hasDerivAt p (sin_pos_of_mem_Ioo_pi_div_two hy).ne').deriv
  exact (phi6Deriv_hasDerivAt p (sin_pos_of_mem_Ioo_pi_div_two hx).ne').congr_of_eventuallyEq hev

private lemma phi6Deriv2_abs_le_on (y : ℝ) (hy : y ∈ Set.Icc (1.32168 : ℝ) 1.32171) :
    |phi6Deriv2 0.0066982002 y| ≤ 1 := by
  set a : ℝ := 1.32168
  set b : ℝ := 1.32171
  have ha0 : 0 ≤ a := by norm_num [a]
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num [a]) hy.1
  have hpi2 : b ≤ π / 2 := by linarith [Real.pi_gt_d4]
  have hpi : b ≤ π := hpi2.trans (half_le_self Real.pi_pos.le)
  have hsin_mono : Real.sin a ≤ Real.sin y ∧ Real.sin y ≤ Real.sin b :=
    ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (hy.2.trans hpi2) hy.1,
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi2 hy.2⟩
  have hcos_anti : Real.cos b ≤ Real.cos y ∧ Real.cos y ≤ Real.cos a :=
    ⟨Real.cos_le_cos_of_nonneg_of_le_pi (ha0.trans hy.1) hpi hy.2,
      Real.cos_le_cos_of_nonneg_of_le_pi ha0 (hy.2.trans hpi) hy.1⟩
  have hs_lo : sinMaclaurinPoly 4 a ≤ Real.sin y :=
    (Real.sinMaclaurin_le_sin (by decide) ha0 (by norm_num [a])).trans hsin_mono.1
  have hs_hi : Real.sin y ≤ sinMaclaurinPoly 5 b :=
    hsin_mono.2.trans (Real.sin_le_sinMaclaurin (by decide) (by norm_num [b]) (by norm_num [b]))
  have hc_lo : cosMaclaurinPoly 4 b ≤ Real.cos y :=
    (Real.cosMaclaurin_le_cos (by decide) (by norm_num [b])).trans hcos_anti.1
  have hc_hi : Real.cos y ≤ cosMaclaurinPoly 5 a :=
    hcos_anti.2.trans (Real.cos_le_cosMaclaurin (by decide) (by norm_num [a]))
  have hs_lo_pos : 0 < sinMaclaurinPoly 4 a := by rw [sinMaclaurinPoly_four]; norm_num [a]
  have hs_hi_pos : 0 < sinMaclaurinPoly 5 b := by rw [sinMaclaurinPoly_five_eq]; norm_num [b]
  have hc_lo_pos : 0 < cosMaclaurinPoly 4 b := by rw [cosMaclaurinPoly_four]; norm_num [b]
  have hc_hi_pos : 0 < cosMaclaurinPoly 5 a := by rw [cosMaclaurinPoly_five_eq]; norm_num [a]
  have hsin_pos : 0 < Real.sin y := hs_lo_pos.trans_le hs_lo
  have hcos_nn : 0 ≤ Real.cos y := hc_lo_pos.le.trans hc_lo
  have ht1_lo : 3 * a / sinMaclaurinPoly 5 b ≤ 3 * y / Real.sin y :=
    div_le_div₀ (by positivity) (by linarith [hy.1]) hsin_pos hs_hi
  have ht1_hi : 3 * y / Real.sin y ≤ 3 * b / sinMaclaurinPoly 4 a :=
    div_le_div₀ (by norm_num [b]) (by linarith [hy.2]) hs_lo_pos hs_lo
  have hs3_lo : (sinMaclaurinPoly 4 a) ^ 3 ≤ Real.sin y ^ 3 :=
    pow_le_pow_left₀ hs_lo_pos.le hs_lo 3
  have hs3_hi : Real.sin y ^ 3 ≤ (sinMaclaurinPoly 5 b) ^ 3 :=
    pow_le_pow_left₀ hsin_pos.le hs_hi 3
  have ht3_lo : 6 * a / (sinMaclaurinPoly 5 b) ^ 3 ≤ 6 * y / Real.sin y ^ 3 :=
    div_le_div₀ (by positivity) (by linarith [hy.1]) (pow_pos hsin_pos 3) hs3_hi
  have ht3_hi : 6 * y / Real.sin y ^ 3 ≤ 6 * b / (sinMaclaurinPoly 4 a) ^ 3 :=
    div_le_div₀ (by norm_num [b]) (by linarith [hy.2]) (pow_pos hs_lo_pos 3) hs3_lo
  have hs2_lo : (sinMaclaurinPoly 4 a) ^ 2 ≤ Real.sin y ^ 2 :=
    pow_le_pow_left₀ hs_lo_pos.le hs_lo 2
  have hs2_hi : Real.sin y ^ 2 ≤ (sinMaclaurinPoly 5 b) ^ 2 :=
    pow_le_pow_left₀ hsin_pos.le hs_hi 2
  have hc2_lo :
      6 * cosMaclaurinPoly 4 b / (sinMaclaurinPoly 5 b) ^ 2 ≤ 6 * Real.cos y / Real.sin y ^ 2 :=
    div_le_div₀ (by positivity) (by linarith [hc_lo]) (sq_pos_of_pos hsin_pos) hs2_hi
  have hc2_hi :
      6 * Real.cos y / Real.sin y ^ 2 ≤ 6 * cosMaclaurinPoly 5 a / (sinMaclaurinPoly 4 a) ^ 2 :=
    div_le_div₀ (by positivity) (by linarith [hc_hi]) (sq_pos_of_pos hs_lo_pos) hs2_lo
  have hy2_lo : a ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ ha0 hy.1 2
  have hy2_hi : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy0.le hy.2 2
  have hy4_lo : a ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ ha0 hy.1 4
  have hy4_hi : y ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hy0.le hy.2 4
  rw [sinMaclaurinPoly_four] at ht1_hi ht3_hi hc2_hi
  rw [cosMaclaurinPoly_four] at hc_lo hc2_lo
  rw [sinMaclaurinPoly_five_eq] at ht1_lo ht3_lo hc2_lo
  rw [cosMaclaurinPoly_five_eq] at hc2_hi hc_hi
  rw [phi6Deriv2, abs_le]
  constructor <;> dsimp only [a, b] at * <;> linarith

private lemma phi6_p0_mem_sharp {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A6 B6)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi6 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi6 p₀) u → u = t₀)
    (heq : |phi6 p₀ t₀| = phi6_b p₀) :
    p₀ ∈ Set.Ioo (0.0066982002 : ℝ) 0.006698203 := by
  set p_lo : ℝ := 0.0066982002
  set p_hi : ℝ := 0.006698203
  set x_star : ℝ := 1.32169223
  set a_int : ℝ := 1.32168
  set b_int : ℝ := 1.32171
  have hx_mem : x_star ∈ Set.Ioo 0 (π / 2) := ⟨by norm_num [x_star], by linarith [Real.pi_gt_d4]⟩
  obtain ⟨_, hneg₀, hle₀, _, _, _⟩ := statement6_iv_v.2 p₀ hp₀ t₀ ht₀ hmin hextr heq
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hA_lt_lo : A6 < p_lo := by rw [A6_def]; dsimp only [p_lo]; norm_num
    have hlo_lt_B : p_lo < B6 := by
      have hpi_lo : (3.14159265358979 : ℝ) < π := by linarith [Real.pi_gt_d20]
      have hpi_hi : π < 3.14159265358980 := by linarith [Real.pi_lt_d20]
      have h4_hi : π ^ 4 < (3.14159265358980 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
      have h6_hi : π ^ 6 < (3.14159265358980 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
      rw [B6_def, lt_div_iff₀ (mul_pos (by norm_num) (pow_pos Real.pi_pos 6))]
      dsimp only [p_lo]
      linarith [show 0.0066982002 * (5 * (3.14159265358980 : ℝ) ^ 6) <
          480 * 3.14159265358979 - 2 * 3.14159265358980 ^ 4 - 1280 by norm_num]
    obtain ⟨t_lo, ht_lo, ht_strict, hmin_lo, hextr_lo⟩ :=
      phi6_nike_of_mem_Ioo ⟨hA_lt_lo, hlo_lt_B⟩
    have ha_gt : 0 < a_int := by norm_num [a_int]
    have hb_lt : b_int < π / 2 := by dsimp only [b_int]; linarith [Real.pi_gt_d4]
    have ha_mem : a_int ∈ Set.Ioo 0 (π / 2) := ⟨ha_gt, by linarith⟩
    have hb_mem : b_int ∈ Set.Ioo 0 (π / 2) := ⟨by norm_num [b_int], hb_lt⟩
    have hda_neg : deriv (phi6 p_lo) a_int < 0 := by
      have hsin_pos := sin_pos_of_mem_Ioo_pi_div_two ha_mem
      have hcos_pos := cos_pos_of_mem_Ioo_pi_div_two ha_mem
      rw [(phi6_hasDerivAt p_lo hsin_pos.ne').deriv, phi6Deriv]
      have hsin8 : sinMaclaurinPoly 8 a_int ≤ Real.sin a_int :=
        Real.sinMaclaurin_le_sin (by decide) ha_gt.le (by norm_num [a_int])
      have hsin7 : Real.sin a_int ≤ sinMaclaurinPoly 7 a_int :=
        Real.sin_le_sinMaclaurin (by decide) ha_gt.le (by norm_num [a_int])
      have hcos8 : cosMaclaurinPoly 8 a_int ≤ Real.cos a_int :=
        Real.cosMaclaurin_le_cos (by decide) (by norm_num [a_int])
      have hs8_pos : 0 < sinMaclaurinPoly 8 a_int := by
        rw [sinMaclaurinPoly_eight_eq]; norm_num [a_int]
      have hc8_pos : 0 < cosMaclaurinPoly 8 a_int := by
        rw [cosMaclaurinPoly_eight_eq]; norm_num [a_int]
      have hterm1 : 3 / Real.sin a_int ≤ 3 / sinMaclaurinPoly 8 a_int :=
        div_le_div_of_nonneg_left (by norm_num) hs8_pos hsin8
      have hterm2 : 3 * a_int * cosMaclaurinPoly 8 a_int / (sinMaclaurinPoly 7 a_int) ^ 2 ≤
          3 * a_int * Real.cos a_int / Real.sin a_int ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcos8 (by positivity))
          (sq_pos_of_pos hsin_pos) (pow_le_pow_left₀ hsin_pos.le hsin7 2)
      rw [sinMaclaurinPoly_eight_eq] at hterm1 hsin8
      rw [sinMaclaurinPoly_seven_eq, cosMaclaurinPoly_eight_eq] at hterm2
      dsimp only [p_lo, a_int] at hterm1 hterm2 hsin8 ⊢
      linarith [show 3 / (1.32168 - 1.32168 ^ 3 / 6 + 1.32168 ^ 5 / 120 - 1.32168 ^ 7 / 5040 +
          1.32168 ^ 9 / 362880 - 1.32168 ^ 11 / 39916800 + 1.32168 ^ 13 / 6227020800 -
          1.32168 ^ 15 / 1307674368000) -
          3 * 1.32168 * (1 - 1.32168 ^ 2 / 2 + 1.32168 ^ 4 / 24 - 1.32168 ^ 6 / 720 +
          1.32168 ^ 8 / 40320 - 1.32168 ^ 10 / 3628800 + 1.32168 ^ 12 / 479001600 -
          1.32168 ^ 14 / 87178291200) /
          (1.32168 - 1.32168 ^ 3 / 6 + 1.32168 ^ 5 / 120 - 1.32168 ^ 7 / 5040 +
          1.32168 ^ 9 / 362880 - 1.32168 ^ 11 / 39916800 + 1.32168 ^ 13 / 6227020800) ^ 2 -
          (1.32168 - 1.32168 ^ 3 / 6 + 1.32168 ^ 5 / 120 - 1.32168 ^ 7 / 5040 +
          1.32168 ^ 9 / 362880 - 1.32168 ^ 11 / 39916800 + 1.32168 ^ 13 / 6227020800 -
          1.32168 ^ 15 / 1307674368000) -
          2 / 5 * 1.32168 ^ 3 - 6 * 0.0066982002 * 1.32168 ^ 5 < (0 : ℝ) by norm_num]
    have hdb_pos : 0 < deriv (phi6 p_lo) b_int := by
      have hb_pos : (0 : ℝ) < b_int := by norm_num [b_int]
      have hsin_pos := sin_pos_of_mem_Ioo_pi_div_two hb_mem
      have hcos_pos := cos_pos_of_mem_Ioo_pi_div_two hb_mem
      rw [(phi6_hasDerivAt p_lo hsin_pos.ne').deriv, phi6Deriv]
      have hsin8 : sinMaclaurinPoly 8 b_int ≤ Real.sin b_int :=
        Real.sinMaclaurin_le_sin (by decide) hb_pos.le (by norm_num [b_int])
      have hsin7 : Real.sin b_int ≤ sinMaclaurinPoly 7 b_int :=
        Real.sin_le_sinMaclaurin (by decide) hb_pos.le (by norm_num [b_int])
      have hcos7 : Real.cos b_int ≤ cosMaclaurinPoly 7 b_int :=
        Real.cos_le_cosMaclaurin (by decide) (by norm_num [b_int])
      have hs8_pos : 0 < sinMaclaurinPoly 8 b_int := by
        rw [sinMaclaurinPoly_eight_eq]; norm_num [b_int]
      have hs7_pos : 0 < sinMaclaurinPoly 7 b_int := by
        rw [sinMaclaurinPoly_seven_eq]; norm_num [b_int]
      have hc7_pos : 0 < cosMaclaurinPoly 7 b_int := by
        rw [cosMaclaurinPoly_seven_eq]; norm_num [b_int]
      have hterm1 : 3 / sinMaclaurinPoly 7 b_int ≤ 3 / Real.sin b_int :=
        div_le_div_of_nonneg_left (by norm_num) hsin_pos hsin7
      have hterm2 : 3 * b_int * Real.cos b_int / Real.sin b_int ^ 2 ≤
          3 * b_int * cosMaclaurinPoly 7 b_int / (sinMaclaurinPoly 8 b_int) ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcos7 (by positivity))
          (sq_pos_of_pos hs8_pos) (pow_le_pow_left₀ hs8_pos.le hsin8 2)
      rw [sinMaclaurinPoly_seven_eq] at hterm1 hsin7
      rw [sinMaclaurinPoly_eight_eq, cosMaclaurinPoly_seven_eq] at hterm2
      dsimp only [p_lo, b_int] at hterm1 hterm2 hsin7 ⊢
      linarith [show (0 : ℝ) <
          3 / (1.32171 - 1.32171 ^ 3 / 6 + 1.32171 ^ 5 / 120 - 1.32171 ^ 7 / 5040 +
          1.32171 ^ 9 / 362880 - 1.32171 ^ 11 / 39916800 + 1.32171 ^ 13 / 6227020800) -
          3 * 1.32171 * (1 - 1.32171 ^ 2 / 2 + 1.32171 ^ 4 / 24 - 1.32171 ^ 6 / 720 +
          1.32171 ^ 8 / 40320 - 1.32171 ^ 10 / 3628800 + 1.32171 ^ 12 / 479001600) /
          (1.32171 - 1.32171 ^ 3 / 6 + 1.32171 ^ 5 / 120 - 1.32171 ^ 7 / 5040 +
          1.32171 ^ 9 / 362880 - 1.32171 ^ 11 / 39916800 + 1.32171 ^ 13 / 6227020800 -
          1.32171 ^ 15 / 1307674368000) ^ 2 -
          (1.32171 - 1.32171 ^ 3 / 6 + 1.32171 ^ 5 / 120 - 1.32171 ^ 7 / 5040 +
          1.32171 ^ 9 / 362880 - 1.32171 ^ 11 / 39916800 + 1.32171 ^ 13 / 6227020800) -
          2 / 5 * 1.32171 ^ 3 - 6 * 0.0066982002 * 1.32171 ^ 5 by norm_num]
    have ht_ab : t_lo ∈ Set.Ioo a_int b_int := by
      refine mem_Ioo_of_unique_min ha_gt (by norm_num [a_int, b_int]) hb_lt ht_lo
        (phi6_continuousOn p_lo)
        (phi6_hasDerivAt p_lo (sin_pos_of_mem_Ioo_pi_div_two ha_mem).ne').differentiableAt
        (phi6_hasDerivAt p_lo (sin_pos_of_mem_Ioo_pi_div_two hb_mem).ne').differentiableAt
        ht_strict hextr_lo hda_neg hdb_pos
    have hsub_Ioo : Set.Icc a_int b_int ⊆ Set.Ioo 0 (π / 2) :=
      fun y hy ↦ ⟨ha_gt.trans_le hy.1, hy.2.trans_lt hb_lt⟩
    have hdiff_f : ∀ y ∈ Set.Icc a_int b_int, DifferentiableAt ℝ (phi6 p_lo) y := fun y hy ↦
      (phi6_hasDerivAt p_lo (sin_pos_of_mem_Ioo_pi_div_two (hsub_Ioo hy)).ne').differentiableAt
    have hdiff_df : ∀ y ∈ Set.Icc a_int b_int, DifferentiableAt ℝ (deriv (phi6 p_lo)) y :=
      fun y hy ↦ (deriv_phi6_hasDerivAt p_lo (hsub_Ioo hy)).differentiableAt
    have ht_zero : deriv (phi6 p_lo) t_lo = 0 := hmin_lo.deriv_eq_zero
    have hbound_d2 : ∀ y ∈ Set.Icc a_int b_int, |deriv (deriv (phi6 p_lo)) y| ≤ 1 := fun y hy ↦ by
      rw [(deriv_phi6_hasDerivAt p_lo (hsub_Ioo hy)).deriv]
      exact phi6Deriv2_abs_le_on y hy
    have hmvt := double_mvt_abs_sub_le ⟨ht_ab.1.le, ht_ab.2.le⟩
      (⟨by norm_num [a_int, x_star], by norm_num [x_star, b_int]⟩ : x_star ∈ Set.Icc a_int b_int)
      hdiff_f hdiff_df ht_zero hbound_d2
    have hsin7 : Real.sin x_star ≤ sinMaclaurinPoly 7 x_star :=
      Real.sin_le_sinMaclaurin (by decide) (by norm_num [x_star]) (by norm_num [x_star])
    have hcos8 : cosMaclaurinPoly 8 x_star ≤ Real.cos x_star :=
      Real.cosMaclaurin_le_cos (by decide) (by norm_num [x_star])
    have hsin_pos : 0 < Real.sin x_star := sin_pos_of_mem_Ioo_pi_div_two hx_mem
    have hdiv_lo : 3 * x_star / sinMaclaurinPoly 7 x_star ≤ 3 * x_star / Real.sin x_star :=
      div_le_div_of_nonneg_left (by norm_num [x_star]) hsin_pos hsin7
    have hphi_lo :
        3 * x_star / sinMaclaurinPoly 7 x_star + cosMaclaurinPoly 8 x_star - 4 -
          1 / 10 * x_star ^ 4 - p_lo * x_star ^ 6 ≤ phi6 p_lo x_star := by
      rw [phi6_apply]
      exact sub_le_sub_right
        (sub_le_sub_right (sub_le_sub_right (add_le_add hdiv_lo hcos8) _) _) _
    rw [sinMaclaurinPoly_seven_eq, cosMaclaurinPoly_eight_eq] at hphi_lo
    have hb_lo := (phi6_b_bounds_at (by norm_num [p_lo] : 0 ≤ p_lo)).1
    have hdiff_pos : 1 * (b_int - a_int) ^ 2 < phi6 p_lo x_star + phi6_b p_lo := by
      dsimp only [p_lo, x_star, a_int, b_int] at hphi_lo hb_lo ⊢
      linarith [show (1 : ℝ) * (1.32171 - 1.32168) ^ 2 <
          (3 * 1.32169223 / (1.32169223 - 1.32169223 ^ 3 / 6 + 1.32169223 ^ 5 / 120 -
          1.32169223 ^ 7 / 5040 + 1.32169223 ^ 9 / 362880 - 1.32169223 ^ 11 / 39916800 +
          1.32169223 ^ 13 / 6227020800) +
          (1 - 1.32169223 ^ 2 / 2 + 1.32169223 ^ 4 / 24 - 1.32169223 ^ 6 / 720 +
          1.32169223 ^ 8 / 40320 - 1.32169223 ^ 10 / 3628800 + 1.32169223 ^ 12 / 479001600 -
          1.32169223 ^ 14 / 87178291200) - 4 - 1 / 10 * 1.32169223 ^ 4 -
          0.0066982002 * 1.32169223 ^ 6) +
          (3 * 3.14159265358979 / 2 - 4 - 1 / 10 * (3.14159265358980 / 2) ^ 4 -
          0.0066982002 * (3.14159265358980 / 2) ^ 6) by norm_num]
    have htlo_pos : 0 < phi6 p_lo t_lo + phi6_b p_lo := by
      have h1 := (abs_le.mp hmvt).2
      linarith
    have hmono_b : phi6_b p_lo ≤ phi6_b p₀ := phi6_b_strictAnti.antitone hle
    have hmono_phi : phi6 p_lo t₀ ≤ phi6 p₀ t₀ := by
      have hx6 : 0 ≤ t₀ ^ 6 := pow_nonneg ht₀.1.le 6
      have hmul : p₀ * t₀ ^ 6 ≤ p_lo * t₀ ^ 6 := mul_le_mul_of_nonneg_right hle hx6
      rw [phi6_apply, phi6_apply]
      exact sub_le_sub_left hmul _
    have hmin_t : phi6 p_lo t_lo ≤ phi6 p_lo t₀ := by
      by_cases hteq : t₀ = t_lo
      · rw [hteq]
      · exact (ht_strict t₀ ht₀ hteq).le
    rw [abs_of_neg hneg₀] at heq
    linarith
  · by_contra hle; push Not at hle
    have hphi_le : phi6 p₀ x_star ≤ phi6 p_hi x_star := by
      have hx6 : 0 ≤ x_star ^ 6 := by positivity
      have hmul : p_hi * x_star ^ 6 ≤ p₀ * x_star ^ 6 := mul_le_mul_of_nonneg_right hle hx6
      rw [phi6_apply, phi6_apply]
      exact sub_le_sub_left hmul _
    have hb_le : phi6_b p₀ ≤ phi6_b p_hi := phi6_b_strictAnti.antitone hle
    have hb_hi := (phi6_b_bounds_at (by norm_num [p_hi] : 0 ≤ p_hi)).2
    have hsin8 : sinMaclaurinPoly 8 x_star ≤ Real.sin x_star :=
      Real.sinMaclaurin_le_sin (by decide) (by norm_num [x_star]) (by norm_num [x_star])
    have hcos7 : Real.cos x_star ≤ cosMaclaurinPoly 7 x_star :=
      Real.cos_le_cosMaclaurin (by decide) (by norm_num [x_star])
    have hs8_pos : 0 < sinMaclaurinPoly 8 x_star := by
      rw [sinMaclaurinPoly_eight_eq]; norm_num [x_star]
    have hdiv_hi : 3 * x_star / Real.sin x_star ≤ 3 * x_star / sinMaclaurinPoly 8 x_star :=
      div_le_div_of_nonneg_left (by norm_num [x_star]) hs8_pos hsin8
    have hphi_hi : phi6 p_hi x_star ≤
        3 * x_star / sinMaclaurinPoly 8 x_star + cosMaclaurinPoly 7 x_star - 4 -
          1 / 10 * x_star ^ 4 - p_hi * x_star ^ 6 := by
      rw [phi6_apply]
      exact sub_le_sub_right
        (sub_le_sub_right (sub_le_sub_right (add_le_add hdiv_hi hcos7) _) _) _
    rw [sinMaclaurinPoly_eight_eq, cosMaclaurinPoly_seven_eq] at hphi_hi
    have hnum_neg : phi6 p_hi x_star + phi6_b p_hi < 0 := by
      dsimp only [p_hi, x_star] at hphi_hi hb_hi ⊢
      linarith [show (3 * 1.32169223 / (1.32169223 - 1.32169223 ^ 3 / 6 + 1.32169223 ^ 5 / 120 -
          1.32169223 ^ 7 / 5040 + 1.32169223 ^ 9 / 362880 - 1.32169223 ^ 11 / 39916800 +
          1.32169223 ^ 13 / 6227020800 - 1.32169223 ^ 15 / 1307674368000) +
          (1 - 1.32169223 ^ 2 / 2 + 1.32169223 ^ 4 / 24 - 1.32169223 ^ 6 / 720 +
          1.32169223 ^ 8 / 40320 - 1.32169223 ^ 10 / 3628800 + 1.32169223 ^ 12 / 479001600) - 4 -
          1 / 10 * 1.32169223 ^ 4 - 0.006698203 * 1.32169223 ^ 6) +
          (3 * 3.14159265358980 / 2 - 4 - 1 / 10 * (3.14159265358979 / 2) ^ 4 -
          0.006698203 * (3.14159265358979 / 2) ^ 6) < (0 : ℝ) by norm_num]
    have hneg_le : -phi6 p₀ x_star ≤ phi6_b p₀ := (neg_le_abs _).trans (hle₀ x_star hx_mem)
    linarith

/-- Certified rational bracket `p₀ ∈ (0.0066982, 0.0066983)` for the minimax parameter `p₀` of
Statement 6. -/
theorem statement6_p0_bounds {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A6 B6)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi6 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi6 p₀) u → u = t₀)
    (heq : |phi6 p₀ t₀| = phi6_b p₀) :
    p₀ ∈ Set.Ioo (0.0066982 : ℝ) 0.0066983 := by
  have hs := phi6_p0_mem_sharp hp₀ ht₀ hmin hextr heq
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Certified rational bracket `d₀ = phi6_b p₀ ∈ (0.0029637, 0.0029638)` for the minimax
approximation error of Statement 6. -/
theorem statement6_d0_bounds {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A6 B6)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi6 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi6 p₀) u → u = t₀)
    (heq : |phi6 p₀ t₀| = phi6_b p₀) :
    phi6_b p₀ ∈ Set.Ioo (0.0029637 : ℝ) 0.0029638 := by
  have hs := phi6_p0_mem_sharp hp₀ ht₀ hmin hextr heq
  have hlo : phi6_b (0.006698203 : ℝ) < phi6_b p₀ := phi6_b_strictAnti hs.2
  have hhi : phi6_b p₀ < phi6_b (0.0066982002 : ℝ) := phi6_b_strictAnti hs.1
  have hb_lo := (phi6_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.006698203)).1
  have hb_hi := (phi6_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.0066982002)).2
  constructor
  · linarith [show (0.0029637 : ℝ) < 3 * 3.14159265358979 / 2 - 4 -
      1 / 10 * (3.14159265358980 / 2) ^ 4 - 0.006698203 * (3.14159265358980 / 2) ^ 6 by norm_num]
  · linarith [show 3 * (3.14159265358980 : ℝ) / 2 - 4 -
      1 / 10 * (3.14159265358979 / 2) ^ 4 - 0.0066982002 * (3.14159265358979 / 2) ^ 6 <
      0.0029638 by norm_num]

/-! ### 5. Proposition 6 and Mortici's Theorem 6 -/

/-- Proposition 6: sharp sixth-order inequality on `(0, π / 2)` with best-possible constants `A6`
and `B6`. -/
theorem proposition6 :
    (∀ x ∈ Set.Ioo 0 (π / 2),
      4 + 1 / 10 * x ^ 4 + A6 * x ^ 6 < 3 * (x / Real.sin x) + Real.cos x ∧
      3 * (x / Real.sin x) + Real.cos x < 4 + 1 / 10 * x ^ 4 + B6 * x ^ 6) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        4 + 1 / 10 * x ^ 4 + p * x ^ 6 ≤ 3 * (x / Real.sin x) + Real.cos x) → p ≤ A6) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        3 * (x / Real.sin x) + Real.cos x ≤ 4 + 1 / 10 * x ^ 4 + p * x ^ 6) → B6 ≤ p) := by
  have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
  refine ⟨fun x hx ↦ ⟨(statement6_i A6 ⟨A6_pos, le_rfl⟩ x hx).2,
      (statement6_iii B6 le_rfl x hx).1⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · refine ge_of_tendsto g6_tendsto_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hpi2] with x hx
    have hphi : 0 ≤ phi6 p x := by
      rw [phi6_apply]
      have hmul : 3 * x / Real.sin x = 3 * (x / Real.sin x) := mul_div_assoc 3 x (Real.sin x)
      linarith [hp x hx]
    rw [phi6_eq_sub_mul hx.1.ne'] at hphi
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hphi (pow_pos hx.1 6))
  · refine le_of_tendsto g6_tendsto_nhdsLT_pi_div_two ?_
    filter_upwards [Ioo_mem_nhdsLT hpi2] with x hx
    have hphi : phi6 p x ≤ 0 := by
      rw [phi6_apply]
      have hmul : 3 * x / Real.sin x = 3 * (x / Real.sin x) := mul_div_assoc 3 x (Real.sin x)
      linarith [hp x hx]
    rw [phi6_eq_sub_mul hx.1.ne'] at hphi
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hphi (pow_pos hx.1 6))

/-- Mortici's Theorem 6: for every `x ∈ (0, π / 2)`,
`4 + 1 / 10 * x ^ 4 + 1 / 210 * x ^ 6 < 3 * (x / sin x) + cos x`. -/
theorem theorem6_mortici :
    ∀ x ∈ Set.Ioo 0 (π / 2),
      4 + 1 / 10 * x ^ 4 + 1 / 210 * x ^ 6 < 3 * (x / Real.sin x) + Real.cos x := by
  intro x hx
  simpa [A6_def] using (proposition6.1 x hx).1

end

end Papers.arxiv_2404_05733
