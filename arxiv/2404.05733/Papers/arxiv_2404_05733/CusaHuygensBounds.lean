module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Banjac, Branko Malesevic, Milos
   Micovic, Bojana Mihailovic, Milica Savatovic, "The best possible constants approach for
   Wilker-Cusa-Huygens inequalities via stratification", arXiv:2404.05733 (v1),
   https://arxiv.org/abs/2404.05733v1, DOI: https://doi.org/10.2298/AADM240308012B. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.StratifiedMinimax
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2404_05733.MtpAppendices

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cusa–Huygens Inequalities (`arXiv:2404.05733v1`, Lemmas 4–5 & Statement 2(i)–(iii))

This module formalizes Part 2 (`Improvement of Theorem 2`) of Banjac, Malešević, Mićović,
Mihailović, and Savatović (`arXiv:2404.05733v1`) up to Statement 2(i)–(iii), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Constants `A2`, `B2`, decimal enclosures `A2_bounds`, `B2_bounds`, family `phi2`, ratio `g2`,
   boundary limit `phi2_b`, and Lemma 4 (`lemma4_phi2_increasinglyStratified`).
2. Derivative `g2_hasDerivAt`, Lemma 5 (`lemma5_g2_strictAntiOn`), endpoint limits, and image
   `g2_range_eq`.
3. Smoothness, boundedness, endpoint Taylor expansions,
   7th-derivative positivity `phi2_iteratedDeriv_seven_pos`, and `statement2_{i,ii,iii}`.

Minimax optimality (`statement2_iv_v`), `p₀`/`d₀` enclosures, Proposition 2, and Mortici's
Theorem 2 live in `Papers.arxiv_2404_05733.CusaHuygensMinimax`.

## Source correspondence (`arXiv.TeX`, `arXiv:2404.05733v1`)
* Lemma 4 (lines 1121–1146): `phi2`, `g2`, `lemma4_phi2_increasinglyStratified`,
  `phi2_eq_zero_iff_eq_g2`, `phi2_eq_sub_mul`.
* Lemma 5 (lines 1148–1170): `g2_hasDerivAt`, `lemma5_g2_strictAntiOn`.
* Statement 2(i)–(iii) & Taylor expansions (lines 1172–1228, 1268–1463): `A2_bounds`, `B2_bounds`,
  `g2_range_eq`, `phi2_iteratedDeriv_neg_nhdsGT`, `phi2_iteratedDeriv_pos_nhdsLT`,
  `phi2_iteratedDeriv_seven_eq`, `phi2_iteratedDeriv_seven_pos`, `statement2_{i,ii,iii}`.

## Formalization Notes
None for this section (`arXiv.TeX` lines 1120–1463).
-/

namespace Papers.arxiv_2404_05733

public section

open Filter Real Set
open scoped Topology

/-! ### 1. Definitions, decimal bounds, and basic identities -/

/-- Optimal lower sixth-order constant `A₂ = (π ^ 5 - 1920 * π + 5760) / (45 * π ^ 7)`
for the Cusa–Huygens inequality. -/
noncomputable def A2 : ℝ := (π ^ 5 - 1920 * π + 5760) / (45 * π ^ 7)

/-- Definitional expansion of `A2`. -/
theorem A2_def : A2 = (π ^ 5 - 1920 * π + 5760) / (45 * π ^ 7) := by rfl

/-- Pointwise evaluation formula for `A2`. -/
@[simp]
theorem A2_apply : A2 = (π ^ 5 - 1920 * π + 5760) / (45 * π ^ 7) := by rfl

/-- Optimal upper sixth-order constant `B₂ = 1 / 3780` for the Cusa–Huygens inequality. -/
noncomputable def B2 : ℝ := 1 / 3780

/-- Definitional expansion of `B2`. -/
theorem B2_def : B2 = 1 / 3780 := by rfl

/-- Pointwise evaluation formula for `B2`. -/
@[simp]
theorem B2_apply : B2 = 1 / 3780 := by rfl

/-- Positivity of `A2`. -/
theorem A2_pos : 0 < A2 := by
  rw [A2_def]
  have hpi5 : (3.1415 : ℝ) ^ 5 < π ^ 5 := pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by decide)
  norm_num at hpi5
  exact div_pos (by linarith [Real.pi_lt_d4]) (by positivity [Real.pi_pos])

/-- Decimal enclosure `0.00025135 < A2 < 0.00025136`. -/
theorem A2_bounds : 0.00025135 < A2 ∧ A2 < 0.00025136 := by
  rw [A2_def]
  have hpi_lo : (3.1415926535 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have hpi_hi : π < (3.1415926536 : ℝ) := by linarith [Real.pi_lt_d20]
  have hpi5_lo : (3.1415926535 : ℝ) ^ 5 < π ^ 5 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have hpi5_hi : π ^ 5 < (3.1415926536 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpi7_lo : (3.1415926535 : ℝ) ^ 7 < π ^ 7 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have hpi7_hi : π ^ 7 < (3.1415926536 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  norm_num at hpi5_lo hpi5_hi hpi7_lo hpi7_hi
  exact ⟨by rw [lt_div_iff₀ (by positivity [Real.pi_pos])]; linarith,
    by rw [div_lt_iff₀ (by positivity [Real.pi_pos])]; linarith⟩

/-- Positivity of `B2`. -/
theorem B2_pos : 0 < B2 := by rw [B2_def]; norm_num

/-- Decimal enclosure `0.00026455 < B2 < 0.00026456`. -/
theorem B2_bounds : 0.00026455 < B2 ∧ B2 < 0.00026456 := by rw [B2_def]; norm_num

/-- Ordering `A2 < B2`. -/
theorem A2_lt_B2 : A2 < B2 := by linarith [A2_bounds.2, B2_bounds.1]

/-- Stratified family `φ₂ p x = -sin x / x + (cos x + 2) / 3 - x ^ 4 / 180 + p * x ^ 6`
associated with Mortici's Theorem 2. -/
noncomputable def phi2 (p x : ℝ) : ℝ :=
  -Real.sin x / x + (Real.cos x + 2) / 3 - x ^ 4 / 180 + p * x ^ 6

/-- Unapplied definitional identity for `phi2`. -/
theorem phi2_def :
    phi2 = fun p x ↦ -Real.sin x / x + (Real.cos x + 2) / 3 - x ^ 4 / 180 + p * x ^ 6 := by
  rfl

/-- Pointwise evaluation formula for `phi2`. -/
@[simp]
theorem phi2_apply (p x : ℝ) :
    phi2 p x = -Real.sin x / x + (Real.cos x + 2) / 3 - x ^ 4 / 180 + p * x ^ 6 := by
  rfl

/-- Auxiliary ratio function
`g₂ x = (x ^ 5 - 60 * x * cos x + 180 * sin x - 120 * x) / (180 * x ^ 7)`. -/
noncomputable def g2 (x : ℝ) : ℝ :=
  (x ^ 5 - 60 * x * Real.cos x + 180 * Real.sin x - 120 * x) / (180 * x ^ 7)

/-- Unapplied definitional identity for `g2`. -/
theorem g2_def :
    g2 = fun x ↦
      (x ^ 5 - 60 * x * Real.cos x + 180 * Real.sin x - 120 * x) / (180 * x ^ 7) := by
  rfl

/-- Pointwise evaluation formula for `g2`. -/
@[simp]
theorem g2_apply (x : ℝ) :
    g2 x = (x ^ 5 - 60 * x * Real.cos x + 180 * Real.sin x - 120 * x) / (180 * x ^ 7) := by
  rfl

/-- Right-endpoint limit `φ₂_b p = lim_{x → (π / 2)⁻} phi2 p x`. -/
noncomputable def phi2_b (p : ℝ) : ℝ := -2 / π + 2 / 3 - π ^ 4 / 2880 + π ^ 6 / 64 * p

/-- Unapplied definitional identity for `phi2_b`. -/
theorem phi2_b_def : phi2_b = fun p ↦ -2 / π + 2 / 3 - π ^ 4 / 2880 + π ^ 6 / 64 * p := by rfl

/-- Pointwise evaluation formula for `phi2_b`. -/
@[simp]
theorem phi2_b_apply (p : ℝ) : phi2_b p = -2 / π + 2 / 3 - π ^ 4 / 2880 + π ^ 6 / 64 * p := by rfl

/-- Factorization `phi2 p x = (p - g2 x) * x ^ 6` away from `0`. -/
theorem phi2_eq_sub_mul {p x : ℝ} (hx : x ≠ 0) : phi2 p x = (p - g2 x) * x ^ 6 := by
  simp only [phi2_apply, g2_apply]; field_simp [hx]; ring

/-- Zero equivalence `phi2 p x = 0 ↔ p = g2 x` away from `0`. -/
theorem phi2_eq_zero_iff_eq_g2 {p x : ℝ} (hx : x ≠ 0) : phi2 p x = 0 ↔ p = g2 x := by
  rw [phi2_eq_sub_mul hx, mul_eq_zero, sub_eq_zero, pow_eq_zero_iff (by omega)]
  exact ⟨fun h ↦ h.resolve_right hx, fun h ↦ Or.inl h⟩

/-- Factorization `phi2_b p = (p - A2) * (π / 2) ^ 6`. -/
theorem phi2_b_eq_sub_mul (p : ℝ) : phi2_b p = (p - A2) * (π / 2) ^ 6 := by
  rw [phi2_b_apply, A2_def]; field_simp [Real.pi_pos.ne']; ring

/-- Vanishing of `phi2_b` at `A2`. -/
theorem phi2_b_A2 : phi2_b A2 = 0 := by rw [phi2_b_eq_sub_mul, sub_self, zero_mul]

/-- Positivity of `phi2_b p` for `A2 < p`. -/
theorem phi2_b_pos {p : ℝ} (hp : A2 < p) : 0 < phi2_b p := by
  rw [phi2_b_eq_sub_mul]
  exact mul_pos (sub_pos.mpr hp) (by positivity [Real.pi_pos])

/-- Strict monotonicity of the right-endpoint boundary map `phi2_b`. -/
theorem phi2_b_strictMono : StrictMono phi2_b := by
  intro p₁ p₂ hp
  rw [phi2_b_apply, phi2_b_apply]
  have hpi6 : 0 < π ^ 6 / 64 := by positivity [Real.pi_pos]
  nlinarith

/-- Lemma 4: `phi2` is increasingly stratified on `(0, π / 2)` with respect to `p > 0`. -/
theorem lemma4_phi2_increasinglyStratified :
    Real.IsIncreasinglyStratified phi2 (Set.Ioi 0) (Set.Ioo 0 (π / 2)) := by
  rw [Real.isIncreasinglyStratified_iff]
  intro x hx p₁ _ p₂ _
  have hx6 : 0 < x ^ 6 := pow_pos hx.1 6
  simp only [phi2_apply]
  constructor <;> intro h <;> nlinarith

/-! ### 2. Derivative, strict antitonicity, limits, and range of `g2` -/

/-- Exact derivative `HasDerivAt g2 (-fA4 x / (90 * x ^ 8)) x` away from `0`. -/
theorem g2_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt g2 (-fA4 x / (90 * x ^ 8)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
  have h2 : HasDerivAt (fun t : ℝ ↦ 60 * t * Real.cos t)
      ((60 * 1) * Real.cos x + (60 * x) * (-Real.sin x)) x :=
    ((hasDerivAt_id' x).const_mul 60).mul (Real.hasDerivAt_cos x)
  have hnum : HasDerivAt
      (fun t : ℝ ↦ t ^ 5 - 60 * t * Real.cos t + 180 * Real.sin t - 120 * t)
      (5 * x ^ 4 - ((60 * 1) * Real.cos x + (60 * x) * (-Real.sin x)) +
        180 * Real.cos x - 120 * 1) x :=
    ((h1.sub h2).add ((Real.hasDerivAt_sin x).const_mul 180)).sub
      ((hasDerivAt_id' x).const_mul 120)
  have hden : HasDerivAt (fun t : ℝ ↦ 180 * t ^ 7) (180 * ((7 : ℕ) * x ^ 6)) x :=
    (hasDerivAt_pow 7 x).const_mul 180
  refine (hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 7 hx))).congr_deriv ?_
  rw [fA4_apply]; field_simp [hx]; ring

private lemma g2_strictAntiOn_Ioc : StrictAntiOn g2 (Set.Ioc 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (π / 2))
    (fun _ hx ↦ (g2_hasDerivAt hx.1.ne').continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(g2_hasDerivAt hx.1.ne').deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (fA4_pos hx)) (by positivity [hx.1])

/-- Lemma 5: `g2` is strictly decreasing on `(0, π / 2)`. -/
theorem lemma5_g2_strictAntiOn : StrictAntiOn g2 (Set.Ioo 0 (π / 2)) :=
  g2_strictAntiOn_Ioc.mono Set.Ioo_subset_Ioc_self

private lemma g2_pi_div_two : g2 (π / 2) = A2 := by
  rw [g2_apply, A2_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  field_simp [Real.pi_pos.ne']; ring

/-- Left-hand limit `g2 x → A2` as `x → (π / 2)⁻`. -/
theorem g2_tendsto_nhdsLT_pi_div_two : Tendsto g2 (𝓝[<] (π / 2)) (𝓝 A2) := by
  rw [← g2_pi_div_two]
  exact (g2_hasDerivAt (half_pos Real.pi_pos).ne').continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (π / 2)))

private lemma sinMaclaurinPoly_five_eq (t : ℝ) :
    sinMaclaurinPoly 5 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  conv_lhs => rw [show (5 : ℕ) = 4 + 1 from rfl, sinMaclaurinPoly_succ, sinMaclaurinPoly_four]
  have hfac : ((2 * 4 + 1).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma cosMaclaurinPoly_five_eq (t : ℝ) :
    cosMaclaurinPoly 5 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  conv_lhs => rw [show (5 : ℕ) = 4 + 1 from rfl, cosMaclaurinPoly_succ, cosMaclaurinPoly_four]
  have hfac : ((2 * 4).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [hfac]; ring

/-- Right-hand limit `g2 x → B2` as `x → 0⁺`. -/
theorem g2_tendsto_nhdsGT_zero : Tendsto g2 (𝓝[>] 0) (𝓝 B2) := by
  have ht_lo : Tendsto (fun x : ℝ ↦ B2 - x ^ 2 / 120960) (𝓝[>] 0) (𝓝 B2) := by
    have h : Continuous fun x : ℝ ↦ B2 - x ^ 2 / 120960 :=
      continuous_const.sub ((continuous_pow 2).div_const 120960)
    simpa using (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht_hi : Tendsto (fun x : ℝ ↦ B2 + x ^ 2 / 362880) (𝓝[>] 0) (𝓝 B2) := by
    have h : Continuous fun x : ℝ ↦ B2 + x ^ 2 / 362880 :=
      continuous_const.add ((continuous_pow 2).div_const 362880)
    simpa using (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hsq : x ^ 2 ≤ 90 := by nlinarith [hx.1, hx.2]
    have hs4 := Real.sinMaclaurin_le_sin (by decide : Even 4) hx.1.le (by norm_num; linarith)
    have hc5 := Real.cos_le_cosMaclaurin (t := x) (by decide : Odd 5) (by norm_num; linarith)
    have hnum_lo : (1 / 21 : ℝ) * x ^ 7 - x ^ 9 / 672 ≤
        x ^ 5 - 60 * x * Real.cos x + 180 * Real.sin x - 120 * x := by
      have hpoly : (1 / 21 : ℝ) * x ^ 7 - x ^ 9 / 672 =
          x ^ 5 - 60 * x * cosMaclaurinPoly 5 x + 180 * sinMaclaurinPoly 4 x - 120 * x := by
        rw [cosMaclaurinPoly_five_eq, sinMaclaurinPoly_four]; ring
      rw [hpoly]; nlinarith [hx.1]
    rw [g2_apply, B2_def, le_div_iff₀ (by positivity [hx.1])]
    linarith [show (1 / 3780 - x ^ 2 / 120960) * (180 * x ^ 7) =
      (1 / 21 : ℝ) * x ^ 7 - x ^ 9 / 672 by ring]
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hsq : x ^ 2 ≤ 90 := by nlinarith [hx.1, hx.2]
    have hs5 := Real.sin_le_sinMaclaurin (by decide : Odd 5) hx.1.le (by norm_num; linarith)
    have hc4 := Real.cosMaclaurin_le_cos (t := x) (by decide : Even 4) (by norm_num; linarith)
    have hnum_hi : x ^ 5 - 60 * x * Real.cos x + 180 * Real.sin x - 120 * x ≤
        (1 / 21 : ℝ) * x ^ 7 + x ^ 9 / 2016 := by
      have hpoly : (1 / 21 : ℝ) * x ^ 7 + x ^ 9 / 2016 =
          x ^ 5 - 60 * x * cosMaclaurinPoly 4 x + 180 * sinMaclaurinPoly 5 x - 120 * x := by
        rw [cosMaclaurinPoly_four, sinMaclaurinPoly_five_eq]; ring
      rw [hpoly]; nlinarith [hx.1]
    rw [g2_apply, B2_def, div_le_iff₀ (by positivity [hx.1])]
    linarith [show (1 / 3780 + x ^ 2 / 362880) * (180 * x ^ 7) =
      (1 / 21 : ℝ) * x ^ 7 + x ^ 9 / 2016 by ring]

/-- Strict lower bound `A2 < g2 x` on `(0, π / 2)`. -/
theorem A2_lt_g2 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : A2 < g2 x := by
  rw [← g2_pi_div_two]
  exact g2_strictAntiOn_Ioc ⟨hx.1, hx.2.le⟩ ⟨half_pos Real.pi_pos, le_rfl⟩ hx.2

/-- Strict upper bound `g2 x < B2` on `(0, π / 2)`. -/
theorem g2_lt_B2 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : g2 x < B2 := by
  have hy : x / 2 ∈ Set.Ioo 0 (π / 2) := ⟨half_pos hx.1, by linarith [hx.1, hx.2]⟩
  have hle : g2 (x / 2) ≤ B2 := by
    refine ge_of_tendsto g2_tendsto_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
    exact (lemma5_g2_strictAntiOn ⟨hz.1, hz.2.trans hy.2⟩ hy hz.2).le
  exact (lemma5_g2_strictAntiOn hy hx (half_lt_self hx.1)).trans_le hle

/-- Exact image `g2 '' Set.Ioo 0 (π / 2) = Set.Ioo A2 B2`. -/
theorem g2_range_eq : g2 '' Set.Ioo 0 (π / 2) = Set.Ioo A2 B2 := by
  refine Set.Subset.antisymm (fun _ ⟨_, hx, h⟩ ↦ h ▸ ⟨A2_lt_g2 hx, g2_lt_B2 hx⟩) fun p hp ↦ ?_
  have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot_of_exists_gt ⟨π / 2, hpi2⟩
  have : NeBot (𝓝[<] (π / 2)) := nhdsLT_neBot_of_exists_lt ⟨0, hpi2⟩
  obtain ⟨u, hu_gt, hu_Ioo⟩ :=
    ((g2_tendsto_nhdsGT_zero.eventually (Ioi_mem_nhds hp.2)).and (Ioo_mem_nhdsGT hpi2)).exists
  obtain ⟨v, hv_lt, hv_Ioo⟩ :=
    ((g2_tendsto_nhdsLT_pi_div_two.eventually (Iio_mem_nhds hp.1)).and
      (Ioo_mem_nhdsLT hpi2)).exists
  have huv : u ≤ v := by
    by_contra hvu
    exact absurd (lemma5_g2_strictAntiOn hv_Ioo hu_Ioo (lt_of_not_ge hvu)) (by linarith)
  have hcont : ContinuousOn g2 (Set.Icc u v) := fun y hy ↦
    (g2_hasDerivAt (lt_of_lt_of_le hu_Ioo.1 hy.1).ne').continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀_uv, hx₀_eq⟩ := intermediate_value_Icc' huv hcont ⟨hv_lt.le, hu_gt.le⟩
  exact ⟨x₀, ⟨hu_Ioo.1.trans_le hx₀_uv.1, hx₀_uv.2.trans_lt hv_Ioo.2⟩, hx₀_eq⟩

/-! ### 3. Regularity, limits, endpoint Taylor expansions, and 7th derivative of `phi2` -/

private noncomputable def phi2Smooth (p x : ℝ) : ℝ :=
  -Real.sinc x + (Real.cos x + 2) / 3 - x ^ 4 / 180 + p * x ^ 6

private lemma phi2_eqOn_phi2Smooth (p : ℝ) :
    Set.EqOn (phi2 p) (phi2Smooth p) (Set.Ioi 0) := fun _ hx ↦ by
  simp only [phi2_apply, phi2Smooth, Real.sinc_of_ne_zero (Set.mem_Ioi.mp hx).ne', neg_div]

private lemma phi2Smooth_contDiff (p : ℝ) : ContDiff ℝ ⊤ (phi2Smooth p) :=
  ((PaperLib.Real.contDiff_sinc.neg.add ((Real.contDiff_cos.add contDiff_const).div_const 3)).sub
    ((contDiff_id.pow 4).div_const 180)).add (contDiff_const.mul (contDiff_id.pow 6))

/-- Continuity of `phi2 p` on `(0, ∞)`. -/
theorem phi2_continuousOn_Ioi (p : ℝ) : ContinuousOn (phi2 p) (Set.Ioi 0) :=
  (phi2Smooth_contDiff p).continuous.continuousOn.congr (fun _ hx ↦ phi2_eqOn_phi2Smooth p hx)

/-- Every iterated derivative of `phi2 p` is differentiable on `(0, π / 2)`. -/
theorem phi2_differentiableOn_iteratedDeriv (p : ℝ) (k : ℕ) :
    DifferentiableOn ℝ (iteratedDeriv k (phi2 p)) (Set.Ioo 0 (π / 2)) :=
  ((phi2Smooth_contDiff p).differentiable_iteratedDeriv k (by simp)).differentiableOn.congr
    (fun _ hx ↦ Set.EqOn.iteratedDeriv_of_isOpen (phi2_eqOn_phi2Smooth p) isOpen_Ioi k hx.1)

/-- Right-hand limit `phi2 p x → 0` as `x → 0⁺`. -/
theorem phi2_tendsto_nhdsGT_zero (p : ℝ) : Tendsto (phi2 p) (𝓝[>] 0) (𝓝 0) := by
  have h0 : phi2Smooth p 0 = 0 := by simp [phi2Smooth]; norm_num
  have ht : Tendsto (phi2Smooth p) (𝓝[>] 0) (𝓝 0) := by
    simpa [h0] using ((phi2Smooth_contDiff p).continuous.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with x hx
  exact (phi2_eqOn_phi2Smooth p hx.1).symm

/-- Left-hand limit `phi2 p x → phi2_b p` as `x → (π / 2)⁻`. -/
theorem phi2_tendsto_nhdsLT_pi_div_two (p : ℝ) :
    Tendsto (phi2 p) (𝓝[<] (π / 2)) (𝓝 (phi2_b p)) := by
  have hval : phi2 p (π / 2) = phi2_b p := by
    rw [phi2_apply, phi2_b_apply, Real.sin_pi_div_two, Real.cos_pi_div_two]
    field_simp [Real.pi_pos.ne']; ring
  rw [← hval]
  exact ((phi2_continuousOn_Ioi p).continuousAt
    (isOpen_Ioi.mem_nhds (half_pos Real.pi_pos))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (π / 2)))

/-- Uniform boundedness of `|phi2 p x|` on `(0, π / 2)`. -/
theorem phi2_abs_bddAbove (p : ℝ) :
    BddAbove ((fun x ↦ |phi2 p x|) '' Set.Ioo 0 (π / 2)) := by
  refine ⟨2 + (π / 2) ^ 4 / 180 + |p| * (π / 2) ^ 6, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hsin_x : |Real.sin x / x| ≤ 1 := by
    rw [abs_div, abs_of_pos hx.1, div_le_one hx.1]
    simpa [abs_of_pos hx.1] using Real.abs_sin_le_abs (x := x)
  have hcos_x : |(Real.cos x + 2) / 3| ≤ 1 := by
    have := Real.abs_cos_le_one x; rw [abs_le] at this ⊢; constructor <;> linarith
  have hx4 : |x ^ 4 / 180| ≤ (π / 2) ^ 4 / 180 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le 4) (by norm_num)
  have hpx6 : |p * x ^ 6| ≤ |p| * (π / 2) ^ 6 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1.le 6)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le 6) (abs_nonneg p)
  have h1 := abs_add_le (-Real.sin x / x + (Real.cos x + 2) / 3 - x ^ 4 / 180) (p * x ^ 6)
  have h2 := abs_sub (-Real.sin x / x + (Real.cos x + 2) / 3) (x ^ 4 / 180)
  have h3 := abs_add_le (-Real.sin x / x) ((Real.cos x + 2) / 3)
  have hneg : |-Real.sin x / x| = |Real.sin x / x| := by rw [neg_div, abs_neg]
  dsimp only; rw [phi2_apply]; linarith

private lemma iteratedDeriv_add_const_of_pos {k : ℕ} (hk : 0 < k) (f : ℝ → ℝ) (c x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ f t + c) x = iteratedDeriv k f x := by
  simpa only [add_comm] using iteratedDeriv_const_add hk c (f := f) (x := x)

private lemma iteratedDeriv_cos_at_zero (k : ℕ) :
    iteratedDeriv k Real.cos 0 =
      if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [Real.iteratedDeriv_even_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.cos_zero, mul_one]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [show 2 * (2 * j) = 4 * j by omega, Nat.mul_mod_right]; norm_num
    · rw [show 2 * (2 * j + 1) = 4 * j + 2 by omega, Nat.add_mod, Nat.mul_mod_right]
      norm_num [pow_add, pow_mul]
  · rw [Real.iteratedDeriv_odd_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.sin_zero, mul_zero]
    rcases (by omega : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3) with h | h <;> simp [h]

private lemma iteratedDeriv_sin_at_zero (k : ℕ) :
    iteratedDeriv k Real.sin 0 =
      if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [Real.iteratedDeriv_even_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.sin_zero, mul_zero]
    rcases (by omega : (2 * m) % 4 = 0 ∨ (2 * m) % 4 = 2) with h | h <;> simp [h]
  · rw [Real.iteratedDeriv_odd_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.cos_zero, mul_one]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [show 2 * (2 * j) + 1 = 4 * j + 1 by omega, Nat.add_mod, Nat.mul_mod_right]; norm_num
    · rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega, Nat.add_mod, Nat.mul_mod_right]
      norm_num [pow_add, pow_mul]

private lemma phi2Smooth_iteratedDeriv_zero (p : ℝ) {k : ℕ} (hk : k < 7) :
    iteratedDeriv k (phi2Smooth p) 0 = if k = 6 then 720 * (p - B2) else 0 := by
  have h1 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ -Real.sinc x) 0 :=
    PaperLib.Real.contDiff_sinc.neg.contDiffAt
  have h2 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ (Real.cos x + 2) / 3) 0 :=
    ((Real.contDiff_cos.add contDiff_const).div_const 3).contDiffAt
  have h3 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ x ^ 4 / 180) 0 :=
    ((contDiff_id.pow 4).div_const 180).contDiffAt
  have h4 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ p * x ^ 6) 0 :=
    (contDiff_const.mul (contDiff_id.pow 6)).contDiffAt
  have hdiv3 : (fun x : ℝ ↦ (Real.cos x + 2) / 3) =
      fun x : ℝ ↦ (1 / 3 : ℝ) * (Real.cos x + 2) := by ext x; ring
  have hdiv180 : (fun x : ℝ ↦ x ^ 4 / 180) = fun x : ℝ ↦ (1 / 180 : ℝ) * x ^ 4 := by ext x; ring
  change iteratedDeriv k
      (fun x : ℝ ↦ -Real.sinc x + (Real.cos x + 2) / 3 - x ^ 4 / 180 + p * x ^ 6) 0 = _
  rw [iteratedDeriv_fun_add (((h1.add h2).sub h3).of_le le_top) (h4.of_le le_top),
    iteratedDeriv_fun_sub ((h1.add h2).of_le le_top) (h3.of_le le_top),
    iteratedDeriv_fun_add (h1.of_le le_top) (h2.of_le le_top),
    iteratedDeriv_fun_neg, hdiv3, hdiv180, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
  have hsinc_vals :
      iteratedDeriv 0 Real.sinc 0 = 1 ∧ iteratedDeriv 1 Real.sinc 0 = 0 ∧
      iteratedDeriv 2 Real.sinc 0 = -1 / 3 ∧ iteratedDeriv 3 Real.sinc 0 = 0 ∧
      iteratedDeriv 4 Real.sinc 0 = 1 / 5 ∧ iteratedDeriv 5 Real.sinc 0 = 0 ∧
      iteratedDeriv 6 Real.sinc 0 = -1 / 7 :=
    ⟨by simp, by rw [iteratedDeriv_one]; exact PaperLib.Real.deriv_sinc_zero,
      PaperLib.Real.iteratedDeriv_two_sinc_zero, PaperLib.Real.iteratedDeriv_three_sinc_zero,
      PaperLib.Real.iteratedDeriv_four_sinc_zero, PaperLib.Real.iteratedDeriv_five_sinc_zero,
      PaperLib.Real.iteratedDeriv_six_sinc_zero⟩
  cases k with
  | zero => norm_num [hsinc_vals, iteratedDeriv_zero]
  | succ k =>
    rw [iteratedDeriv_add_const_of_pos (Nat.succ_pos k), iteratedDeriv_cos_at_zero]
    have hk' : k < 6 := by omega
    interval_cases k <;> norm_num [hsinc_vals, Nat.factorial, B2_def]
    ring

/-- Left-endpoint Nike hypothesis: when `p < B2`, all derivatives of
`phi2 p` of order `k < 7` are strictly negative in a right neighborhood of `0`. -/
theorem phi2_iteratedDeriv_neg_nhdsGT {p : ℝ} (hp : p < B2) :
    ∀ᶠ x in 𝓝[>] 0, ∀ k < 7, iteratedDeriv k (phi2 p) x < 0 := by
  let ψ := phi2Smooth p
  have hcont : ∀ k : ℕ, Continuous (iteratedDeriv k ψ) :=
    fun k ↦ (phi2Smooth_contDiff p).continuous_iteratedDeriv (m := k) le_top
  have hdown : ∀ d ≤ 6, ∀ᶠ x in 𝓝[>] 0, iteratedDeriv (6 - d) ψ x < 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      have htop : iteratedDeriv 6 ψ 0 < 0 := by
        rw [phi2Smooth_iteratedDeriv_zero p (by omega)]; simp only [↓reduceIte]; linarith
      simpa using ((hcont 6).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).eventually_lt tendsto_const_nhds htop
    | succ d ih =>
      intro hd
      have ih' := ih (Nat.le_of_succ_le hd)
      have hk_eq : 6 - (d + 1) + 1 = 6 - d := by omega
      have h0 : iteratedDeriv (5 - d) ψ 0 = 0 := by
        rw [phi2Smooth_iteratedDeriv_zero p (by omega)]
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at ih' ⊢
      obtain ⟨δ, hδ, hδ_neg⟩ := ih'
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      have hderiv_neg : ∀ y ∈ interior (Set.Icc 0 x),
          deriv (iteratedDeriv (6 - (d + 1)) ψ) y < 0 := fun y hy ↦ by
        rw [interior_Icc] at hy; rw [← iteratedDeriv_succ, hk_eq]
        exact hδ_neg ⟨hy.1, hy.2.trans hx.2⟩
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 x) (hcont _).continuousOn hderiv_neg
      rw [show 6 - (d + 1) = 5 - d by omega] at hanti ⊢
      simpa [h0] using hanti ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
  have hall_ψ : ∀ᶠ x in 𝓝[>] 0, ∀ k < 7, iteratedDeriv k ψ x < 0 := by
    have hfin : ∀ k ∈ Finset.range 7, ∀ᶠ x in 𝓝[>] 0, iteratedDeriv k ψ x < 0 := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      simpa [show 6 - (6 - k) = k by omega] using hdown (6 - k) (by omega)
    rw [← Finset.eventually_all] at hfin
    exact hfin.mono fun x hx k hk ↦ hx k (Finset.mem_range.mpr hk)
  filter_upwards [hall_ψ, Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with x hx_neg hx_Ioo k hk
  rw [Set.EqOn.iteratedDeriv_of_isOpen (phi2_eqOn_phi2Smooth p) isOpen_Ioi k hx_Ioo.1]
  exact hx_neg k hk

private noncomputable def sincShift (h : ℝ) : ℝ :=
  (π / 2 + h)⁻¹ * Real.cos h

private lemma contDiffAt_sincShift_zero : ContDiffAt ℝ ⊤ sincShift 0 := by
  have hne : ∀ h ∈ Metric.ball (0 : ℝ) 1, π / 2 + h ≠ 0 := fun h hh ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hh
    linarith [Real.pi_gt_three]
  have hlin : ContDiff ℝ ⊤ (fun h : ℝ ↦ π / 2 + h) := contDiff_const.add contDiff_id
  have hinv : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ (π / 2 + h)⁻¹) 0 :=
    (hlin.contDiffOn.inv hne).contDiffAt (Metric.ball_mem_nhds 0 zero_lt_one)
  exact hinv.mul Real.contDiff_cos.contDiffAt

private lemma iteratedDeriv_lin_mul (f : ℝ → ℝ) (hf : ContDiffAt ℝ ⊤ f 0) (k : ℕ) :
    iteratedDeriv k (fun h : ℝ ↦ (π / 2 + h) * f h) 0 =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (if i = 0 then π / 2 else if i = 1 then 1 else 0) *
          iteratedDeriv (k - i) f 0 := by
  have hlin : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ π / 2 + h) 0 :=
    (contDiff_const.add contDiff_id).contDiffAt
  refine (iteratedDeriv_fun_mul (hlin.of_le le_top) (hf.of_le le_top) (n := k)).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hid : iteratedDeriv i (fun h : ℝ ↦ π / 2 + h) 0 =
      if i = 0 then π / 2 else if i = 1 then 1 else 0 := by
    cases i with
    | zero => simp
    | succ j =>
      rw [iteratedDeriv_const_add (Nat.succ_pos j) (π / 2) (f := fun a : ℝ ↦ a),
        iteratedDeriv_fun_id_zero]
      rcases j with _ | j <;> simp
  rw [hid]

private lemma iteratedDeriv_lin_mul_succ (f : ℝ → ℝ) (hf : ContDiffAt ℝ ⊤ f 0) (n : ℕ) :
    iteratedDeriv (n + 1) (fun h : ℝ ↦ (π / 2 + h) * f h) 0 =
      (π / 2) * iteratedDeriv (n + 1) f 0 + ((n : ℝ) + 1) * iteratedDeriv n f 0 := by
  rw [iteratedDeriv_lin_mul f hf (n + 1), Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ↓reduceIte, Nat.sub_zero]
  rw [Finset.sum_range_succ', add_comm]
  have hzero : ∀ i ∈ Finset.range n,
      ((n + 1).choose (i + 2) : ℝ) *
        (if i + 2 = 0 then π / 2 else if i + 2 = 1 then 1 else 0) *
        iteratedDeriv (n + 1 - (i + 2)) f 0 = 0 := fun i _ ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      mul_zero, zero_mul]
  rw [Finset.sum_eq_zero hzero, zero_add, Nat.choose_one_right]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    mul_one]

private lemma iteratedDeriv_sincShift_rec (n : ℕ) :
    (π / 2) * iteratedDeriv (n + 1) sincShift 0 +
      ((n : ℝ) + 1) * iteratedDeriv n sincShift 0 =
      iteratedDeriv (n + 1) Real.cos 0 := by
  have heq : (fun h : ℝ ↦ (π / 2 + h) * sincShift h) =ᶠ[𝓝 0] Real.cos := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hh
    have hne : π / 2 + h ≠ 0 := by linarith [Real.pi_gt_three]
    simp [sincShift, mul_inv_cancel_left₀ hne]
  rw [← iteratedDeriv_lin_mul_succ sincShift contDiffAt_sincShift_zero n]
  exact heq.iteratedDeriv_eq (n + 1)

private lemma iteratedDeriv_shift_pow (m k : ℕ) :
    iteratedDeriv k (fun h : ℝ ↦ (π / 2 + h) ^ m) 0 =
      (m.descFactorial k : ℝ) * (π / 2) ^ (m - k) := by
  have h := congrFun (iteratedDeriv_comp_const_add k (fun x : ℝ ↦ x ^ m) (π / 2)) 0
  simpa [iteratedDeriv_pow] using h

private lemma phi2_shift_eq {p h : ℝ} (hh : h ∈ Metric.ball (0 : ℝ) 1) :
    phi2 p (π / 2 + h) =
      -sincShift h + (-Real.sin h + 2) / 3 - (π / 2 + h) ^ 4 / 180 + p * (π / 2 + h) ^ 6 := by
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hh
  have hne : π / 2 + h ≠ 0 := by linarith [Real.pi_gt_three]
  rw [phi2_apply,
    show Real.sin (π / 2 + h) = Real.cos h by rw [add_comm, Real.sin_add_pi_div_two],
    show Real.cos (π / 2 + h) = -Real.sin h by rw [add_comm, Real.cos_add_pi_div_two]]
  simp only [sincShift, div_eq_mul_inv]
  ring

private lemma phi2_iteratedDeriv_at_pi_div_two_val (p : ℝ) (k : ℕ) (hk : k ≤ 6) :
    iteratedDeriv k (phi2 p) (π / 2) =
      match k with
      | 0 => -2 / π + 2 / 3 - π ^ 4 / 2880 + π ^ 6 / 64 * p
      | 1 => 4 / π ^ 2 - 1 / 3 - π ^ 3 / 360 + 3 * π ^ 5 / 16 * p
      | 2 => -16 / π ^ 3 + 2 / π - π ^ 2 / 60 + 15 * π ^ 4 / 8 * p
      | 3 => 96 / π ^ 4 - 12 / π ^ 2 + 1 / 3 - π / 15 + 15 * π ^ 3 * p
      | 4 => -768 / π ^ 5 + 96 / π ^ 3 - 2 / π - 2 / 15 + 90 * π ^ 2 * p
      | 5 => 7680 / π ^ 6 - 960 / π ^ 4 + 20 / π ^ 2 - 1 / 3 + 360 * π * p
      | 6 => -92160 / π ^ 7 + 11520 / π ^ 5 - 240 / π ^ 3 + 2 / π + 720 * p
      | _ + 7 => 0 := by
  have hshift : iteratedDeriv k (phi2 p) (π / 2) =
      iteratedDeriv k (fun h : ℝ ↦ phi2 p (π / 2 + h)) 0 := by
    simpa using (congrFun (iteratedDeriv_comp_const_add k (phi2 p) (π / 2)) 0).symm
  let g : ℝ → ℝ :=
    fun h ↦ -sincShift h + (-Real.sin h + 2) / 3 - (π / 2 + h) ^ 4 / 180 + p * (π / 2 + h) ^ 6
  have heq : (fun h : ℝ ↦ phi2 p (π / 2 + h)) =ᶠ[𝓝 0] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    exact phi2_shift_eq hh
  rw [hshift, heq.iteratedDeriv_eq k]
  have hlin : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ π / 2 + h) 0 :=
    (contDiff_const.add contDiff_id).contDiffAt
  have h1 : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ -sincShift h) 0 := contDiffAt_sincShift_zero.neg
  have h2 : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ (-Real.sin h + 2) / 3) 0 :=
    ((Real.contDiff_sin.neg.add contDiff_const).div_const 3).contDiffAt
  have h3 : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ (π / 2 + h) ^ 4 / 180) 0 := (hlin.pow 4).div_const 180
  have h4 : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ p * (π / 2 + h) ^ 6) 0 :=
    (contDiffAt_const (c := p)).mul (hlin.pow 6)
  have hdiv3 : (fun h : ℝ ↦ (-Real.sin h + 2) / 3) =
      fun h : ℝ ↦ (1 / 3 : ℝ) * (-Real.sin h + 2) := by ext h; ring
  have hdiv180 : (fun h : ℝ ↦ (π / 2 + h) ^ 4 / 180) =
      fun h : ℝ ↦ (1 / 180 : ℝ) * (π / 2 + h) ^ 4 := by ext h; ring
  change iteratedDeriv k
      (fun h : ℝ ↦ -sincShift h + (-Real.sin h + 2) / 3 -
        (π / 2 + h) ^ 4 / 180 + p * (π / 2 + h) ^ 6) 0 = _
  rw [iteratedDeriv_fun_add (((h1.add h2).sub h3).of_le le_top) (h4.of_le le_top),
    iteratedDeriv_fun_sub ((h1.add h2).of_le le_top) (h3.of_le le_top),
    iteratedDeriv_fun_add (h1.of_le le_top) (h2.of_le le_top),
    iteratedDeriv_fun_neg, hdiv3, hdiv180, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_shift_pow 4 k, iteratedDeriv_shift_pow 6 k]
  have hpi0 : π ≠ 0 := Real.pi_pos.ne'
  have hrec : ∀ n : ℕ, iteratedDeriv (n + 1) sincShift 0 =
      (2 / π) * (iteratedDeriv (n + 1) Real.cos 0 -
        ((n : ℝ) + 1) * iteratedDeriv n sincShift 0) := fun n ↦ by
    have hr := iteratedDeriv_sincShift_rec n
    field_simp [hpi0] at hr ⊢; linarith
  have hu0 : iteratedDeriv 0 sincShift 0 = 2 / π := by
    rw [iteratedDeriv_zero]; simp [sincShift, inv_div]
  have hu1 : iteratedDeriv 1 sincShift 0 = -4 / π ^ 2 := by
    rw [hrec 0, iteratedDeriv_cos_at_zero, hu0]; norm_num; field_simp [hpi0]; ring
  have hu2 : iteratedDeriv 2 sincShift 0 = 16 / π ^ 3 - 2 / π := by
    rw [hrec 1, iteratedDeriv_cos_at_zero, hu1]; norm_num; field_simp [hpi0]; ring
  have hu3 : iteratedDeriv 3 sincShift 0 = -96 / π ^ 4 + 12 / π ^ 2 := by
    rw [hrec 2, iteratedDeriv_cos_at_zero, hu2]; norm_num; field_simp [hpi0]; ring
  have hu4 : iteratedDeriv 4 sincShift 0 = 768 / π ^ 5 - 96 / π ^ 3 + 2 / π := by
    rw [hrec 3, iteratedDeriv_cos_at_zero, hu3]; norm_num; field_simp [hpi0]; ring
  have hu5 : iteratedDeriv 5 sincShift 0 = -7680 / π ^ 6 + 960 / π ^ 4 - 20 / π ^ 2 := by
    rw [hrec 4, iteratedDeriv_cos_at_zero, hu4]; norm_num; field_simp [hpi0]; ring
  have hu6 : iteratedDeriv 6 sincShift 0 =
      92160 / π ^ 7 - 11520 / π ^ 5 + 240 / π ^ 3 - 2 / π := by
    rw [hrec 5, iteratedDeriv_cos_at_zero, hu5]; norm_num; field_simp [hpi0]; ring
  cases k with
  | zero => simp [hu0, Nat.descFactorial]; ring
  | succ k =>
    rw [iteratedDeriv_add_const_of_pos (Nat.succ_pos k) (fun t : ℝ ↦ -Real.sin t) 2,
      iteratedDeriv_fun_neg, iteratedDeriv_sin_at_zero]
    rcases k with _ | _ | _ | _ | _ | _ | _
    · simp [hu1, Nat.descFactorial]; ring
    · norm_num [hu2, Nat.descFactorial]; ring
    · norm_num [hu3, Nat.descFactorial]; ring
    · norm_num [hu4, Nat.descFactorial]; ring
    · norm_num [hu5, Nat.descFactorial]; ring
    · norm_num [hu6, Nat.descFactorial]; ring
    · omega

private lemma phi2_iteratedDeriv_pos_at_pi_div_two {p : ℝ} (hp : A2 < p) :
    ∀ k < 7, 0 < iteratedDeriv k (phi2 p) (π / 2) := by
  have hpi0 : 0 < π := Real.pi_pos
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  have hpi2_lo : (3.1415 : ℝ) ^ 2 < π ^ 2 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have hpi2_hi : π ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ hpi_hi hpi0.le (by decide)
  have hpi3_hi : π ^ 3 < (3.1416 : ℝ) ^ 3 := pow_lt_pow_left₀ hpi_hi hpi0.le (by decide)
  have hpi4_lo : (3.1415 : ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have hpi4_hi : π ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi_hi hpi0.le (by decide)
  have hpi5_lo : (3.1415 : ℝ) ^ 5 < π ^ 5 := pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have hpi6_hi : π ^ 6 < (3.1416 : ℝ) ^ 6 := pow_lt_pow_left₀ hpi_hi hpi0.le (by decide)
  norm_num at hpi2_lo hpi2_hi hpi3_hi hpi4_lo hpi4_hi hpi5_lo hpi6_hi
  intro k hk
  rw [phi2_iteratedDeriv_at_pi_div_two_val p k (by omega)]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _
  · have hid : -2 / π + 2 / 3 - π ^ 4 / 2880 + π ^ 6 / 64 * A2 = 0 := by
      rw [A2_def]; field_simp [hpi0.ne']; ring
    have hlt : π ^ 6 / 64 * A2 < π ^ 6 / 64 * p := by gcongr
    linarith
  · have hid : 4 / π ^ 2 - 1 / 3 - π ^ 3 / 360 + 3 * π ^ 5 / 16 * A2 =
        (π ^ 5 - 240 * π ^ 2 - 5760 * π + 20160) / (720 * π ^ 2) := by
      rw [A2_def]; field_simp [hpi0.ne']; ring
    have hlt : 3 * π ^ 5 / 16 * A2 < 3 * π ^ 5 / 16 * p := by gcongr
    linarith [div_pos (by linarith : 0 < π ^ 5 - 240 * π ^ 2 - 5760 * π + 20160)
      (by positivity : (0 : ℝ) < 720 * π ^ 2)]
  · have hid : -16 / π ^ 3 + 2 / π - π ^ 2 / 60 + 15 * π ^ 4 / 8 * A2 =
        (π ^ 5 + 80 * π ^ 2 - 3200 * π + 8960) / (40 * π ^ 3) := by
      rw [A2_def]; field_simp [hpi0.ne']; ring
    have hlt : 15 * π ^ 4 / 8 * A2 < 15 * π ^ 4 / 8 * p := by gcongr
    linarith [div_pos (by linarith : 0 < π ^ 5 + 80 * π ^ 2 - 3200 * π + 8960)
      (by positivity : (0 : ℝ) < 40 * π ^ 3)]
  · have hid : 96 / π ^ 4 - 12 / π ^ 2 + 1 / 3 - π / 15 + 15 * π ^ 3 * A2 =
        (4 * π ^ 5 + 5 * π ^ 4 - 180 * π ^ 2 - 9600 * π + 30240) / (15 * π ^ 4) := by
      rw [A2_def]; field_simp [hpi0.ne']; ring
    have hlt : 15 * π ^ 3 * A2 < 15 * π ^ 3 * p := by gcongr
    linarith [div_pos
      (by linarith : 0 < 4 * π ^ 5 + 5 * π ^ 4 - 180 * π ^ 2 - 9600 * π + 30240)
      (by positivity : (0 : ℝ) < 15 * π ^ 4)]
  · have hid : -768 / π ^ 5 + 96 / π ^ 3 - 2 / π - 2 / 15 + 90 * π ^ 2 * A2 =
        (28 * π ^ 5 - 30 * π ^ 4 + 1440 * π ^ 2 - 57600 * π + 161280) / (15 * π ^ 5) := by
      rw [A2_def]; field_simp [hpi0.ne']; ring
    have hlt : 90 * π ^ 2 * A2 < 90 * π ^ 2 * p := by gcongr
    linarith [div_pos
      (by linarith : 0 < 28 * π ^ 5 - 30 * π ^ 4 + 1440 * π ^ 2 - 57600 * π + 161280)
      (by positivity : (0 : ℝ) < 15 * π ^ 5)]
  · have hid : 7680 / π ^ 6 - 960 / π ^ 4 + 20 / π ^ 2 - 1 / 3 + 360 * π * A2 =
        (-π ^ 6 + 24 * π ^ 5 + 60 * π ^ 4 - 2880 * π ^ 2 - 46080 * π + 161280) /
          (3 * π ^ 6) := by
      rw [A2_def]; field_simp [hpi0.ne']; ring
    have hlt : 360 * π * A2 < 360 * π * p := by gcongr
    linarith [div_pos
      (by linarith :
        0 < -π ^ 6 + 24 * π ^ 5 + 60 * π ^ 4 - 2880 * π ^ 2 - 46080 * π + 161280)
      (by positivity : (0 : ℝ) < 3 * π ^ 6)]
  · have hid : -92160 / π ^ 7 + 11520 / π ^ 5 - 240 / π ^ 3 + 2 / π + 720 * A2 =
        (2 * π ^ 5 + 16 * π ^ 4 - 240 * π ^ 3 + 11520 * π - 30720) / π ^ 6 := by
      rw [A2_def]; field_simp [hpi0.ne']; ring
    linarith [div_pos (by linarith : 0 < 2 * π ^ 5 + 16 * π ^ 4 - 240 * π ^ 3 + 11520 * π - 30720)
      (by positivity : (0 : ℝ) < π ^ 6)]
  · omega

/-- Right-endpoint Nike hypothesis: when `A2 < p`, all derivatives of
`phi2 p` of order `k < 7` are strictly positive in a left neighborhood of `π / 2`. -/
theorem phi2_iteratedDeriv_pos_nhdsLT {p : ℝ} (hp : A2 < p) :
    ∀ᶠ x in 𝓝[<] (π / 2), ∀ k < 7, 0 < iteratedDeriv k (phi2 p) x := by
  have hmem : π / 2 ∈ Set.Ioi (0 : ℝ) := half_pos Real.pi_pos
  have hcont : ∀ k : ℕ, ContinuousAt (iteratedDeriv k (phi2 p)) (π / 2) := fun k ↦
    ((phi2Smooth_contDiff p).continuous_iteratedDeriv (m := k) le_top).continuousAt.congr
      (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hmem) fun x hx ↦
        (Set.EqOn.iteratedDeriv_of_isOpen (phi2_eqOn_phi2Smooth p) isOpen_Ioi k hx).symm)
  have hpos := phi2_iteratedDeriv_pos_at_pi_div_two hp
  have hev : ∀ k ∈ Finset.range 7, ∀ᶠ x in 𝓝[<] (π / 2), 0 < iteratedDeriv k (phi2 p) x :=
    fun k hk ↦ tendsto_const_nhds.eventually_lt
      ((hcont k).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (π / 2))))
      (hpos k (Finset.mem_range.mp hk))
  rw [← Finset.eventually_all] at hev
  exact hev.mono fun x hx k hk ↦ hx k (Finset.mem_range.mpr hk)

private lemma hasDerivAt_trigRat (A B A' B' : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 0)
    (hA : HasDerivAt A (A' x) x) (hB : HasDerivAt B (B' x) x) :
    HasDerivAt (fun t ↦ (A t * Real.sin t + B t * Real.cos t) / t ^ (n + 1))
      (((x * (A' x - B x) - ((n : ℝ) + 1) * A x) * Real.sin x +
        (x * (A x + B' x) - ((n : ℝ) + 1) * B x) * Real.cos x) / x ^ (n + 2)) x := by
  have hnum : HasDerivAt (fun t ↦ A t * Real.sin t + B t * Real.cos t)
      ((A' x * Real.sin x + A x * Real.cos x) + (B' x * Real.cos x + B x * (-Real.sin x))) x :=
    (hA.mul (Real.hasDerivAt_sin x)).add (hB.mul (Real.hasDerivAt_cos x))
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
    simpa using hasDerivAt_pow (n + 1) x
  refine (hnum.div hden (pow_ne_zero (n + 1) hx)).congr_deriv ?_
  push_cast; field_simp [hx]; ring

private noncomputable def sinDivId : ℕ → ℝ → ℝ
  | 0, x => Real.sin x / x
  | 1, x => (-Real.sin x + x * Real.cos x) / x ^ 2
  | 2, x => ((2 - x ^ 2) * Real.sin x + (-2 * x) * Real.cos x) / x ^ 3
  | 3, x => ((3 * x ^ 2 - 6) * Real.sin x + (-x ^ 3 + 6 * x) * Real.cos x) / x ^ 4
  | 4, x => ((x ^ 4 - 12 * x ^ 2 + 24) * Real.sin x +
      (4 * x ^ 3 - 24 * x) * Real.cos x) / x ^ 5
  | 5, x => ((-5 * x ^ 4 + 60 * x ^ 2 - 120) * Real.sin x +
      (x ^ 5 - 20 * x ^ 3 + 120 * x) * Real.cos x) / x ^ 6
  | 6, x => ((-x ^ 6 + 30 * x ^ 4 - 360 * x ^ 2 + 720) * Real.sin x +
      (-6 * x ^ 5 + 120 * x ^ 3 - 720 * x) * Real.cos x) / x ^ 7
  | _ + 7, x => ((7 * x ^ 6 - 210 * x ^ 4 + 2520 * x ^ 2 - 5040) * Real.sin x +
      (-x ^ 7 + 42 * x ^ 5 - 840 * x ^ 3 + 5040 * x) * Real.cos x) / x ^ 8

private lemma hasDerivAt_trigRat_sinDivId (A B A' B' : ℝ → ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0)
    (hA : HasDerivAt A (A' x) x) (hB : HasDerivAt B (B' x) x)
    (hEq : ∀ t, sinDivId k t = (A t * Real.sin t + B t * Real.cos t) / t ^ (k + 1))
    (hD : sinDivId (k + 1) x =
      ((x * (A' x - B x) - ((k : ℝ) + 1) * A x) * Real.sin x +
        (x * (A x + B' x) - ((k : ℝ) + 1) * B x) * Real.cos x) / x ^ (k + 2)) :
    HasDerivAt (sinDivId k) (sinDivId (k + 1) x) x :=
  ((hasDerivAt_trigRat A B A' B' k hx hA hB).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hEq)).congr_deriv hD.symm

private lemma sinDivId_hasDerivAt (k : ℕ) (hk : k < 7) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sinDivId k) (sinDivId (k + 1) x) x := by
  have hx1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id' x
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hx3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have hx4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
  have hx5 : HasDerivAt (fun t : ℝ ↦ t ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
  have hx6 : HasDerivAt (fun t : ℝ ↦ t ^ 6) (6 * x ^ 5) x := by simpa using hasDerivAt_pow 6 x
  interval_cases k
  · exact hasDerivAt_trigRat_sinDivId (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 0 hx
      (hasDerivAt_const x 1) (hasDerivAt_const x 0)
      (fun t ↦ by simp only [sinDivId]; ring) (by simp only [sinDivId]; ring)
  · exact hasDerivAt_trigRat_sinDivId (fun _ ↦ -1) (fun t ↦ t) (fun _ ↦ 0) (fun _ ↦ 1) 1 hx
      (hasDerivAt_const x (-1)) hx1
      (fun t ↦ by simp only [sinDivId]; ring) (by simp only [sinDivId]; ring)
  · refine hasDerivAt_trigRat_sinDivId (fun t ↦ 2 - t ^ 2) (fun t ↦ -2 * t)
      (fun t ↦ -2 * t) (fun _ ↦ -2) 2 hx ?_ ?_
      (fun t ↦ by simp only [sinDivId]) (by simp only [sinDivId]; ring)
    · exact ((hasDerivAt_const x 2).fun_sub hx2).congr_deriv (by ring)
    · exact (hx1.const_mul (-2)).congr_deriv (by ring)
  · refine hasDerivAt_trigRat_sinDivId (fun t ↦ 3 * t ^ 2 - 6) (fun t ↦ -t ^ 3 + 6 * t)
      (fun t ↦ 6 * t) (fun t ↦ -3 * t ^ 2 + 6) 3 hx ?_ ?_
      (fun t ↦ by simp only [sinDivId]) (by simp only [sinDivId]; ring)
    · exact ((hx2.const_mul 3).fun_sub (hasDerivAt_const x 6)).congr_deriv (by ring)
    · exact (hx3.fun_neg.fun_add (hx1.const_mul 6)).congr_deriv (by ring)
  · refine hasDerivAt_trigRat_sinDivId
      (fun t ↦ t ^ 4 - 12 * t ^ 2 + 24) (fun t ↦ 4 * t ^ 3 - 24 * t)
      (fun t ↦ 4 * t ^ 3 - 24 * t) (fun t ↦ 12 * t ^ 2 - 24) 4 hx ?_ ?_
      (fun t ↦ by simp only [sinDivId]) (by simp only [sinDivId]; ring)
    · exact ((hx4.fun_sub (hx2.const_mul 12)).fun_add (hasDerivAt_const x 24)).congr_deriv
        (by ring)
    · exact ((hx3.const_mul 4).fun_sub (hx1.const_mul 24)).congr_deriv (by ring)
  · refine hasDerivAt_trigRat_sinDivId
      (fun t ↦ -5 * t ^ 4 + 60 * t ^ 2 - 120) (fun t ↦ t ^ 5 - 20 * t ^ 3 + 120 * t)
      (fun t ↦ -20 * t ^ 3 + 120 * t) (fun t ↦ 5 * t ^ 4 - 60 * t ^ 2 + 120) 5 hx ?_ ?_
      (fun t ↦ by simp only [sinDivId]) (by simp only [sinDivId]; ring)
    · exact (((hx4.const_mul (-5)).fun_add (hx2.const_mul 60)).fun_sub
        (hasDerivAt_const x 120)).congr_deriv (by ring)
    · exact ((hx5.fun_sub (hx3.const_mul 20)).fun_add (hx1.const_mul 120)).congr_deriv (by ring)
  · refine hasDerivAt_trigRat_sinDivId
      (fun t ↦ -t ^ 6 + 30 * t ^ 4 - 360 * t ^ 2 + 720)
      (fun t ↦ -6 * t ^ 5 + 120 * t ^ 3 - 720 * t)
      (fun t ↦ -6 * t ^ 5 + 120 * t ^ 3 - 720 * t)
      (fun t ↦ -30 * t ^ 4 + 360 * t ^ 2 - 720) 6 hx ?_ ?_
      (fun t ↦ by simp only [sinDivId]) (by simp only [sinDivId]; ring)
    · exact ((((hx6.fun_neg.fun_add (hx4.const_mul 30)).fun_sub (hx2.const_mul 360)).fun_add
        (hasDerivAt_const x 720))).congr_deriv (by ring)
    · exact (((hx5.const_mul (-6)).fun_add (hx3.const_mul 120)).fun_sub
        (hx1.const_mul 720)).congr_deriv (by ring)

private lemma iteratedDeriv_sinDivId (k : ℕ) (hk : k ≤ 7) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    iteratedDeriv k (fun t : ℝ ↦ Real.sin t / t) x = sinDivId k x := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero, sinDivId]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : Set.EqOn (iteratedDeriv k (fun t : ℝ ↦ Real.sin t / t)) (sinDivId k)
        (Set.Ioo 0 (π / 2)) := fun y hy ↦ ih (Nat.le_of_succ_le hk) hy
    rw [heq.deriv isOpen_Ioo hx]
    exact (sinDivId_hasDerivAt k hk hx.1.ne').deriv

/-- Exact 7th derivative of `phi2 p` on `(0, π / 2)`:
`iteratedDeriv 7 (phi2 p) x = fA5 x / (3 * x ^ 8)`. -/
theorem phi2_iteratedDeriv_seven_eq (p : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    iteratedDeriv 7 (phi2 p) x = fA5 x / (3 * x ^ 8) := by
  have hxne : x ≠ 0 := hx.1.ne'
  have h1 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ -(Real.sin t / t)) x :=
    (Real.contDiff_sin.contDiffAt.div contDiffAt_id hxne).neg
  have h2 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ (Real.cos t + 2) / 3) x :=
    ((Real.contDiff_cos.add contDiff_const).div_const 3).contDiffAt
  have h3 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ t ^ 4 / 180) x :=
    ((contDiff_id.pow 4).div_const 180).contDiffAt
  have h4 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ p * t ^ 6) x :=
    (contDiff_const.mul (contDiff_id.pow 6)).contDiffAt
  have hphi : phi2 p =
      fun t : ℝ ↦ -(Real.sin t / t) + (Real.cos t + 2) / 3 - t ^ 4 / 180 + p * t ^ 6 := by
    ext t; simp [neg_div]
  have hdiv3 : (fun t : ℝ ↦ (Real.cos t + 2) / 3) =
      fun t : ℝ ↦ (1 / 3 : ℝ) * (Real.cos t + 2) := by ext t; ring
  have hdiv180 : (fun t : ℝ ↦ t ^ 4 / 180) = fun t : ℝ ↦ (1 / 180 : ℝ) * t ^ 4 := by ext t; ring
  rw [hphi, iteratedDeriv_fun_add (((h1.add h2).sub h3).of_le le_top) (h4.of_le le_top),
    iteratedDeriv_fun_sub ((h1.add h2).of_le le_top) (h3.of_le le_top),
    iteratedDeriv_fun_add (h1.of_le le_top) (h2.of_le le_top),
    iteratedDeriv_fun_neg, hdiv3, hdiv180, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_add_const_of_pos (by decide) Real.cos 2,
    show (7 : ℕ) = 2 * 3 + 1 by rfl, Real.iteratedDeriv_odd_cos,
    iteratedDeriv_pow 4 7, iteratedDeriv_pow 6 7,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by decide : 4 < 7),
    Nat.descFactorial_eq_zero_iff_lt.mpr (by decide : 6 < 7),
    iteratedDeriv_sinDivId 7 le_rfl hx]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, sinDivId, fA5_apply,
    Nat.cast_zero, zero_mul, mul_zero, sub_zero, add_zero]
  rw [show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num]
  field_simp [hxne]; ring

/-- Positivity of the 7th derivative of `phi2 p` on `(0, π / 2)`. -/
theorem phi2_iteratedDeriv_seven_pos (p : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    0 < iteratedDeriv 7 (phi2 p) x := by
  rw [phi2_iteratedDeriv_seven_eq p hx]
  exact div_pos (fA5_pos hx) (mul_pos (by norm_num) (pow_pos hx.1 8))

/-! ### 4. Statement 2(i)–(iii) -/

/-- Statement 2(i): for `p ∈ (0, A₂]`, `-x ^ 4 / 180 + p * x ^ 6 < sin x / x - (cos x + 2) / 3`
holds on `(0, π / 2)`. -/
theorem statement2_i :
    ∀ p ∈ Set.Ioc 0 A2, ∀ x ∈ Set.Ioo 0 (π / 2),
      -x ^ 4 / 180 + p * x ^ 6 ≤ -x ^ 4 / 180 + A2 * x ^ 6 ∧
        -x ^ 4 / 180 + A2 * x ^ 6 < Real.sin x / x - (Real.cos x + 2) / 3 := by
  intro p hp x hx
  have hx6 : 0 ≤ x ^ 6 := pow_nonneg hx.1.le 6
  have hmul : p * x ^ 6 ≤ A2 * x ^ 6 := mul_le_mul_of_nonneg_right hp.2 hx6
  refine ⟨by linarith, ?_⟩
  have hlt : phi2 A2 x < 0 := by
    rw [phi2_eq_sub_mul hx.1.ne']
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (A2_lt_g2 hx)) (pow_pos hx.1 6)
  rw [phi2_apply, neg_div] at hlt
  linarith

/-- Statement 2(ii): for `p ∈ (A₂, B₂)`, `phi2 p` has a unique zero `x₀ ∈ (0, π / 2)`,
negative on `(0, x₀)` and positive on `(x₀, π / 2)`. -/
theorem statement2_ii :
    ∀ p ∈ Set.Ioo A2 B2, ∃! x₀ ∈ Set.Ioo 0 (π / 2),
      phi2 p x₀ = 0 ∧
      (∀ x ∈ Set.Ioo 0 x₀, -x ^ 4 / 180 + p * x ^ 6 < Real.sin x / x - (Real.cos x + 2) / 3) ∧
      (∀ x ∈ Set.Ioo x₀ (π / 2),
        Real.sin x / x - (Real.cos x + 2) / 3 < -x ^ 4 / 180 + p * x ^ 6) := by
  intro p hp
  have hp_img : p ∈ g2 '' Set.Ioo 0 (π / 2) := g2_range_eq ▸ hp
  obtain ⟨x₀, hx₀_Ioo, hx₀_eq⟩ := hp_img
  refine ⟨x₀, ⟨hx₀_Ioo, (phi2_eq_zero_iff_eq_g2 hx₀_Ioo.1.ne').mpr hx₀_eq.symm, ?_, ?_⟩, ?_⟩
  · intro x hx
    have hx_Ioo : x ∈ Set.Ioo 0 (π / 2) := ⟨hx.1, hx.2.trans hx₀_Ioo.2⟩
    have hg : p < g2 x := hx₀_eq ▸ lemma5_g2_strictAntiOn hx_Ioo hx₀_Ioo hx.2
    have hphi : phi2 p x < 0 := by
      rw [phi2_eq_sub_mul hx.1.ne']
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hg) (pow_pos hx.1 6)
    rw [phi2_apply, neg_div] at hphi
    linarith
  · intro x hx
    have hx_Ioo : x ∈ Set.Ioo 0 (π / 2) := ⟨hx₀_Ioo.1.trans hx.1, hx.2⟩
    have hg : g2 x < p := hx₀_eq ▸ lemma5_g2_strictAntiOn hx₀_Ioo hx_Ioo hx.1
    have hphi : 0 < phi2 p x := by
      rw [phi2_eq_sub_mul hx_Ioo.1.ne']
      exact mul_pos (sub_pos.mpr hg) (pow_pos hx_Ioo.1 6)
    rw [phi2_apply, neg_div] at hphi
    linarith
  · intro y ⟨hy_Ioo, hy_zero, _⟩
    have hy_eq : g2 y = p := ((phi2_eq_zero_iff_eq_g2 hy_Ioo.1.ne').mp hy_zero).symm
    exact lemma5_g2_strictAntiOn.injOn hy_Ioo hx₀_Ioo (hy_eq.trans hx₀_eq.symm)

/-- Statement 2(iii): for `p ∈ [B₂, ∞)`, `sin x / x - (cos x + 2) / 3 < -x ^ 4 / 180 + p * x ^ 6`
holds on `(0, π / 2)`. -/
theorem statement2_iii :
    ∀ p ∈ Set.Ici B2, ∀ x ∈ Set.Ioo 0 (π / 2),
      Real.sin x / x - (Real.cos x + 2) / 3 < -x ^ 4 / 180 + B2 * x ^ 6 ∧
        -x ^ 4 / 180 + B2 * x ^ 6 ≤ -x ^ 4 / 180 + p * x ^ 6 := by
  intro p hp x hx
  have hx6 : 0 ≤ x ^ 6 := pow_nonneg hx.1.le 6
  have hmul : B2 * x ^ 6 ≤ p * x ^ 6 := mul_le_mul_of_nonneg_right hp hx6
  refine ⟨?_, by linarith⟩
  have hgt : 0 < phi2 B2 x := by
    rw [phi2_eq_sub_mul hx.1.ne']
    exact mul_pos (sub_pos.mpr (g2_lt_B2 hx)) (pow_pos hx.1 6)
  rw [phi2_apply, neg_div] at hgt
  linarith

end

end Papers.arxiv_2404_05733
