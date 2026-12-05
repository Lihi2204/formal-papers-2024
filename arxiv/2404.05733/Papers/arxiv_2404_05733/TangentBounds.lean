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

public import Papers.arxiv_2404_05733.MtpAppendices
public import PaperLib.Analysis.Real.StratifiedMinimax
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stratified Tangent-Type Wilker–Cusa–Huygens Bounds (`arXiv:2404.05733v1`, Theorems 3–4)

This module formalizes the improvements of Mortici's Theorems 3 and 4 from Section 3 of
Banjac–Malešević–Mićović–Mihailović–Savatović (`arXiv:2404.05733v1`):

1. **Improvement of Theorem 3 (`phi3`, `g3`, `A3`, `B3`)**: Lemma 6 (increasing stratification of
   `phi3`), the equivalence `phi3 p x = 0 ↔ p = g3 x` and factorization `phi3_eq_sub_mul`, the
   derivative `g3_hasDerivAt` via `-fA6`, Lemma 7 (`StrictAntiOn g3 (Set.Ioo 0 (π / 2))` using
   `fA6_pos`), endpoint limits `g3 → A3` at `(π / 2)⁻` and `g3 → B3` at `0⁺`, Statement 3
   (`statement3_i`, `statement3_ii`, `statement3_iii`), the boundary blowup remark
   `phi3_tendsto_atTop` / `phi3_B3_tendsto_atTop`, Proposition 3 (double inequality and
   best-possible constants characterization), and Mortici's Theorem 3 (`theorem3_mortici`).
2. **Improvement of Theorem 4 (`phi4`, `g4`, `A4`, `B4`)**: Lemma 8 (increasing stratification of
   `phi4`), the equivalence `phi4 p x = 0 ↔ p = g4 x` and factorization `phi4_eq_sub_mul`, the
   derivative `g4_hasDerivAt` via `-fA7`, Lemma 9 (`StrictAntiOn g4 (Set.Ioo 0 (π / 2))` using
   `fA7_pos`), endpoint limits `g4 → A4` at `(π / 2)⁻` and `g4 → B4` at `0⁺`, Statement 4
   (`statement4_i`, `statement4_ii`, `statement4_iii`), the boundary blowup remark
   `phi4_tendsto_atTop` / `phi4_B4_tendsto_atTop`, Proposition 4 (double inequality and
   best-possible constants characterization), and Mortici's Theorem 4 (`theorem4_mortici`).

All results depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2404_05733

public section

open Filter Real Set
open scoped Topology

/-! ### Shared trigonometric, Maclaurin, and monotonicity helpers -/

private lemma cos_pos_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩

private lemma sinMaclaurinPoly_five_eq (t : ℝ) :
    Real.sinMaclaurinPoly 5 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  conv_lhs => rw [show (5 : ℕ) = 4 + 1 from rfl, Real.sinMaclaurinPoly_succ,
    Real.sinMaclaurinPoly_four]
  have hfac : ((2 * 4 + 1).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [hfac]
  ring

private lemma cosMaclaurinPoly_five_eq (t : ℝ) :
    Real.cosMaclaurinPoly 5 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  conv_lhs => rw [show (5 : ℕ) = 4 + 1 from rfl, Real.cosMaclaurinPoly_succ,
    Real.cosMaclaurinPoly_four]
  have hfac : ((2 * 4).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [hfac]
  ring

private lemma cosMaclaurinPoly_six_eq (t : ℝ) :
    Real.cosMaclaurinPoly 6 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 := by
  conv_lhs => rw [show (6 : ℕ) = 5 + 1 from rfl, Real.cosMaclaurinPoly_succ,
    cosMaclaurinPoly_five_eq]
  have hfac : ((2 * 5).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
  rw [hfac]
  ring

private lemma lt_of_strictAntiOn_tendsto_nhdsLT {g : ℝ → ℝ} {A x : ℝ}
    (hanti : StrictAntiOn g (Set.Ioo 0 (π / 2))) (hx : x ∈ Set.Ioo 0 (π / 2))
    (htend : Tendsto g (𝓝[<] (π / 2)) (𝓝 A)) : A < g x := by
  let z : ℝ := (x + π / 2) / 2
  have hxz : x < z := by dsimp [z]; linarith [hx.2]
  have hz_mem : z ∈ Set.Ioo 0 (π / 2) := ⟨hx.1.trans hxz, by dsimp [z]; linarith [hx.2]⟩
  have hgz_lt : g z < g x := hanti hx hz_mem hxz
  have hA_le : A ≤ g z := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hz_mem.2] with y hy
    exact (hanti hz_mem ⟨hz_mem.1.trans hy.1, hy.2⟩ hy.1).le
  exact hA_le.trans_lt hgz_lt

private lemma lt_of_strictAntiOn_tendsto_nhdsGT {g : ℝ → ℝ} {B x : ℝ}
    (hanti : StrictAntiOn g (Set.Ioo 0 (π / 2))) (hx : x ∈ Set.Ioo 0 (π / 2))
    (htend : Tendsto g (𝓝[>] 0) (𝓝 B)) : g x < B := by
  let w : ℝ := x / 2
  have hwx : w < x := by dsimp [w]; linarith [hx.1]
  have hw_mem : w ∈ Set.Ioo 0 (π / 2) := ⟨by dsimp [w]; linarith [hx.1], hwx.trans hx.2⟩
  have hgx_lt : g x < g w := hanti hw_mem hx hwx
  have hle_B : g w ≤ B := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hw_mem.1] with y hy
    exact (hanti ⟨hy.1, hy.2.trans hw_mem.2⟩ hw_mem hy.2).le
  exact hgx_lt.trans_le hle_B

/-! ### Part 1: Improvement of Theorem 3 (`A3`, `B3`, `phi3`, `g3`) -/

/-- Lower threshold constant `A₃ = (3 * π ^ 5 - 640) / (5 * π ^ 7)` for Statement 3. -/
noncomputable def A3 : ℝ := (3 * π ^ 5 - 640) / (5 * π ^ 7)

/-- Definitional identity for `A3`. -/
theorem A3_def : A3 = (3 * π ^ 5 - 640) / (5 * π ^ 7) := by rfl

/-- Evaluation formula for `A3`. -/
@[simp]
theorem A3_apply : A3 = (3 * π ^ 5 - 640) / (5 * π ^ 7) := by rfl

/-- Upper threshold constant `B₃ = 3 / 140` for Statement 3. -/
noncomputable def B3 : ℝ := 3 / 140

/-- Definitional identity for `B3`. -/
theorem B3_def : B3 = 3 / 140 := by rfl

/-- Evaluation formula for `B3`. -/
@[simp]
theorem B3_apply : B3 = 3 / 140 := by rfl

/-- Stratified function family `φ₃(p, x)` for Statement 3 on `(0, π / 2)`:
`2 * (sin x / x) + tan x / x - 3 - 3 / 20 * x ^ 4 * (1 / cos x) + p * x ^ 6 * (1 / cos x)`. -/
noncomputable def phi3 (p x : ℝ) : ℝ :=
  2 * (Real.sin x / x) + Real.tan x / x - 3 -
    3 / 20 * x ^ 4 * (1 / Real.cos x) + p * x ^ 6 * (1 / Real.cos x)

/-- Definitional identity for `phi3`. -/
theorem phi3_def :
    phi3 = fun p x : ℝ ↦
      2 * (Real.sin x / x) + Real.tan x / x - 3 -
        3 / 20 * x ^ 4 * (1 / Real.cos x) + p * x ^ 6 * (1 / Real.cos x) := by rfl

/-- Pointwise evaluation formula for `phi3`. -/
@[simp]
theorem phi3_apply (p x : ℝ) :
    phi3 p x =
      2 * (Real.sin x / x) + Real.tan x / x - 3 -
        3 / 20 * x ^ 4 * (1 / Real.cos x) + p * x ^ 6 * (1 / Real.cos x) := by rfl

/-- Stratification boundary ratio `g₃(x)` for Statement 3 on `(0, π / 2)`. -/
noncomputable def g3 (x : ℝ) : ℝ :=
  (3 * x ^ 5 - 40 * Real.sin x * Real.cos x + 60 * x * Real.cos x - 20 * Real.sin x) /
    (20 * x ^ 7)

/-- Definitional identity for `g3`. -/
theorem g3_def :
    g3 = fun x : ℝ ↦
      (3 * x ^ 5 - 40 * Real.sin x * Real.cos x + 60 * x * Real.cos x - 20 * Real.sin x) /
        (20 * x ^ 7) := by rfl

/-- Pointwise evaluation formula for `g3`. -/
@[simp]
theorem g3_apply (x : ℝ) :
    g3 x =
      (3 * x ^ 5 - 40 * Real.sin x * Real.cos x + 60 * x * Real.cos x - 20 * Real.sin x) /
        (20 * x ^ 7) := by rfl

/-- Strict positivity of `A3`. -/
theorem A3_pos : 0 < A3 := by
  rw [A3_def]
  have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi5 : (3.1415 : ℝ) ^ 5 < π ^ 5 := pow_lt_pow_left₀ hpi (by positivity) (by decide)
  norm_num at hpi5
  exact div_pos (by linarith) (by positivity)

/-- Strict positivity of `B3`. -/
theorem B3_pos : 0 < B3 := by
  rw [B3_def]
  norm_num

/-- Ordering `A3 < B3`. -/
theorem A3_lt_B3 : A3 < B3 := by
  rw [A3_def, B3_def]
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi5 : π ^ 5 < (3.1416 : ℝ) ^ 5 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpi7 : (3.1415 : ℝ) ^ 7 < π ^ 7 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  norm_num at hpi5 hpi7
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Decimal enclosure `0.018412 < A3 < 0.018413` from Proposition 3. -/
theorem A3_bounds : 0.018412 < A3 ∧ A3 < 0.018413 := by
  rw [A3_def]
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi5_lo : (3.141592 : ℝ) ^ 5 < π ^ 5 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  have hpi5_hi : π ^ 5 < (3.141593 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpi7_lo : (3.141592 : ℝ) ^ 7 < π ^ 7 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  have hpi7_hi : π ^ 7 < (3.141593 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  norm_num at hpi5_lo hpi5_hi hpi7_lo hpi7_hi
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- Decimal enclosure `0.021428 < B3 < 0.021429` from Proposition 3. -/
theorem B3_bounds : 0.021428 < B3 ∧ B3 < 0.021429 := by
  rw [B3_def]
  norm_num

/-- Lemma 6: `phi3` is increasingly stratified with respect to `p ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem lemma6_phi3_increasinglyStratified :
    Real.IsIncreasinglyStratified phi3 (Set.Ioi 0) (Set.Ioo 0 (π / 2)) := by
  rw [Real.isIncreasinglyStratified_iff]
  intro x hx p₁ _ p₂ _
  have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx
  have hfac : 0 < x ^ 6 * (1 / Real.cos x) := mul_pos (pow_pos hx.1 6) (one_div_pos.mpr hcos)
  constructor
  · intro hp
    have hmul : p₁ * (x ^ 6 * (1 / Real.cos x)) < p₂ * (x ^ 6 * (1 / Real.cos x)) :=
      mul_lt_mul_of_pos_right hp hfac
    simp only [phi3_apply]
    linarith
  · intro hphi
    simp only [phi3_apply] at hphi
    have hmul : p₁ * (x ^ 6 * (1 / Real.cos x)) < p₂ * (x ^ 6 * (1 / Real.cos x)) := by
      linarith
    exact lt_of_mul_lt_mul_right hmul hfac.le

/-- Factorization `phi3 p x = (p - g3 x) * (x ^ 6 / Real.cos x)` away from `x = 0` and
`Real.cos x = 0`. -/
theorem phi3_eq_sub_mul (p : ℝ) {x : ℝ} (hx : x ≠ 0) (hcos : Real.cos x ≠ 0) :
    phi3 p x = (p - g3 x) * (x ^ 6 / Real.cos x) := by
  rw [phi3_apply, g3_apply, Real.tan_eq_sin_div_cos]
  field_simp [hx, hcos]
  ring

/-- Characterization `phi3 p x = 0 ↔ p = g3 x` away from `x = 0` and `Real.cos x = 0`. -/
theorem phi3_eq_zero_iff_eq_g3 {p x : ℝ} (hx : x ≠ 0) (hcos : Real.cos x ≠ 0) :
    phi3 p x = 0 ↔ p = g3 x := by
  rw [phi3_eq_sub_mul p hx hcos, mul_eq_zero]
  have hfac : x ^ 6 / Real.cos x ≠ 0 := div_ne_zero (pow_ne_zero 6 hx) hcos
  simp [hfac, sub_eq_zero]

/-- Derivative formula `g3'(x) = -fA6 x / (10 * x ^ 8)` for `x ≠ 0`. -/
theorem g3_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt g3 (-fA6 x / (10 * x ^ 8)) x := by
  let N : ℝ → ℝ := fun t ↦
    3 * t ^ 5 - 40 * Real.sin t * Real.cos t + 60 * t * Real.cos t - 20 * Real.sin t
  let N' : ℝ :=
    15 * x ^ 4 - 40 * (Real.cos x * Real.cos x - Real.sin x * Real.sin x) +
      60 * (Real.cos x - x * Real.sin x) - 20 * Real.cos x
  have hsin : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hpow5 : HasDerivAt (fun t : ℝ ↦ t ^ 5) (5 * x ^ 4) x := by
    simpa using hasDerivAt_pow 5 x
  have hN : HasDerivAt N N' x := by
    have h1 := hpow5.const_mul 3
    have h2 := (hsin.const_mul 40).mul hcos
    have h3 := ((hasDerivAt_id x).const_mul 60).mul hcos
    have h4 := hsin.const_mul 20
    exact (((h1.sub h2).add h3).sub h4).congr_deriv (by dsimp [N']; ring)
  have hpow7 : HasDerivAt (fun t : ℝ ↦ 20 * t ^ 7) (140 * x ^ 6) x :=
    ((hasDerivAt_pow 7 x).const_mul (20 : ℝ)).congr_deriv (by norm_num; ring)
  have hden : 20 * x ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 hx)
  have hdiv : HasDerivAt (fun t : ℝ ↦ N t / (20 * t ^ 7))
      ((N' * (20 * x ^ 7) - N x * (140 * x ^ 6)) / (20 * x ^ 7) ^ 2) x :=
    hN.div hpow7 hden
  have hg : g3 = fun t : ℝ ↦ N t / (20 * t ^ 7) := by
    ext t
    simp [g3_apply, N]
  rw [hg]
  refine hdiv.congr_deriv ?_
  rw [fA6_apply]
  have hsc : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := Real.sin_sq x
  dsimp [N, N']
  field_simp [hx]
  rw [hsc]
  ring

/-- Continuity of `g3` on `(0, π / 2)`. -/
theorem g3_continuousOn : ContinuousOn g3 (Set.Ioo 0 (π / 2)) := by
  refine ContinuousOn.div ?_ ?_ fun x hx ↦ mul_ne_zero (by norm_num) (pow_ne_zero 7 hx.1.ne')
  · exact (((((continuous_const.mul (continuous_pow 5)).sub
      ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos)).add
      ((continuous_const.mul continuous_id).mul Real.continuous_cos)).sub
      (continuous_const.mul Real.continuous_sin))).continuousOn
  · exact (continuous_const.mul (continuous_pow 7)).continuousOn

/-- Lemma 7: `g3` is strictly decreasing on `(0, π / 2)`. -/
theorem lemma7_g3_strictAntiOn : StrictAntiOn g3 (Set.Ioo 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (π / 2)) g3_continuousOn fun x hx ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hx
  rw [(g3_hasDerivAt hx.1.ne').deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (fA6_pos hx))
    (mul_pos (by norm_num) (pow_pos hx.1 8))

/-- Left-hand limit of `g3` at `π / 2` equals `A3`. -/
theorem g3_tendsto_nhdsLT_pi_div_two : Tendsto g3 (𝓝[<] (π / 2)) (𝓝 A3) := by
  have hcont : ContinuousAt g3 (π / 2) := by
    have hden : 20 * (π / 2) ^ 7 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 7 (half_pos Real.pi_pos).ne')
    refine ContinuousAt.div ?_ ?_ hden
    · exact (((((continuous_const.mul (continuous_pow 5)).sub
        ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos)).add
        ((continuous_const.mul continuous_id).mul Real.continuous_cos)).sub
        (continuous_const.mul Real.continuous_sin))).continuousAt
    · exact (continuous_const.mul (continuous_pow 7)).continuousAt
  have hval : g3 (π / 2) = A3 := by
    rw [g3_apply, A3_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand limit of `g3` at `0` equals `B3`. -/
theorem g3_tendsto_nhdsGT_zero : Tendsto g3 (𝓝[>] 0) (𝓝 B3) := by
  have hlo : Tendsto (fun x : ℝ ↦ B3 - 19 / 13440 * x ^ 2) (𝓝[>] 0) (𝓝 B3) := by
    have h : Tendsto (fun x : ℝ ↦ B3 - 19 / 13440 * x ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (B3 - 19 / 13440 * (0 : ℝ) ^ 2)) :=
      ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  have hhi : Tendsto (fun x : ℝ ↦ B3 + 1 / 13440 * x ^ 2) (𝓝[>] 0) (𝓝 B3) := by
    have h : Tendsto (fun x : ℝ ↦ B3 + 1 / 13440 * x ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (B3 + 1 / 13440 * (0 : ℝ) ^ 2)) :=
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hx0 : 0 ≤ x := hx.1.le
    have h1 : x ^ 2 ≤ 132 := by nlinarith [hx.2]
    have h2 : (2 * x) ^ 2 ≤ 132 := by nlinarith [hx.2]
    have hs2 := mul_le_mul_of_nonneg_left
      (Real.sin_le_sinMaclaurin (t := 2 * x) (by decide : Odd 5) (by positivity)
        (by norm_num; linarith))
      (by norm_num : (0 : ℝ) ≤ 20)
    have hc1 := mul_le_mul_of_nonneg_left
      (Real.cosMaclaurin_le_cos (t := x) (by decide : Even 4) (by norm_num; linarith))
      (by positivity : 0 ≤ 60 * x)
    have hs1 := mul_le_mul_of_nonneg_left
      (Real.sin_le_sinMaclaurin (t := x) (by decide : Odd 5) hx0 (by norm_num; linarith))
      (by norm_num : (0 : ℝ) ≤ 20)
    have hN : 3 * x ^ 5 - 20 * Real.sinMaclaurinPoly 5 (2 * x) +
        60 * x * Real.cosMaclaurinPoly 4 x - 20 * Real.sinMaclaurinPoly 5 x ≤
        3 * x ^ 5 - 40 * Real.sin x * Real.cos x + 60 * x * Real.cos x - 20 * Real.sin x := by
      rw [show 40 * Real.sin x * Real.cos x = 20 * Real.sin (2 * x) by
        rw [Real.sin_two_mul]; ring]
      linarith
    have hpoly :
        3 * x ^ 5 - 20 * Real.sinMaclaurinPoly 5 (2 * x) +
          60 * x * Real.cosMaclaurinPoly 4 x - 20 * Real.sinMaclaurinPoly 5 x =
          3 / 7 * x ^ 7 - 19 / 672 * x ^ 9 := by
      rw [sinMaclaurinPoly_five_eq, sinMaclaurinPoly_five_eq, Real.cosMaclaurinPoly_four]
      ring
    rw [g3_apply, B3_def, le_div_iff₀ (mul_pos (by norm_num) (pow_pos hx.1 7))]
    linarith
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hx0 : 0 ≤ x := hx.1.le
    have h1 : x ^ 2 ≤ 110 := by nlinarith [hx.2]
    have h2 : (2 * x) ^ 2 ≤ 110 := by nlinarith [hx.2]
    have hs2 := mul_le_mul_of_nonneg_left
      (Real.sinMaclaurin_le_sin (t := 2 * x) (by decide : Even 4) (by positivity)
        (by norm_num; linarith))
      (by norm_num : (0 : ℝ) ≤ 20)
    have hc1 := mul_le_mul_of_nonneg_left
      (Real.cos_le_cosMaclaurin (t := x) (by decide : Odd 5) (by norm_num; linarith))
      (by positivity : 0 ≤ 60 * x)
    have hs1 := mul_le_mul_of_nonneg_left
      (Real.sinMaclaurin_le_sin (t := x) (by decide : Even 4) hx0 (by norm_num; linarith))
      (by norm_num : (0 : ℝ) ≤ 20)
    have hN : 3 * x ^ 5 - 40 * Real.sin x * Real.cos x + 60 * x * Real.cos x - 20 * Real.sin x ≤
        3 * x ^ 5 - 20 * Real.sinMaclaurinPoly 4 (2 * x) +
          60 * x * Real.cosMaclaurinPoly 5 x - 20 * Real.sinMaclaurinPoly 4 x := by
      rw [show 40 * Real.sin x * Real.cos x = 20 * Real.sin (2 * x) by
        rw [Real.sin_two_mul]; ring]
      linarith
    have hpoly :
        3 * x ^ 5 - 20 * Real.sinMaclaurinPoly 4 (2 * x) +
          60 * x * Real.cosMaclaurinPoly 5 x - 20 * Real.sinMaclaurinPoly 4 x =
          3 / 7 * x ^ 7 + 1 / 672 * x ^ 9 := by
      rw [Real.sinMaclaurinPoly_four, Real.sinMaclaurinPoly_four, cosMaclaurinPoly_five_eq]
      ring
    rw [g3_apply, B3_def, div_le_iff₀ (mul_pos (by norm_num) (pow_pos hx.1 7))]
    linarith

private lemma A3_lt_g3 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : A3 < g3 x :=
  lt_of_strictAntiOn_tendsto_nhdsLT lemma7_g3_strictAntiOn hx g3_tendsto_nhdsLT_pi_div_two

private lemma g3_lt_B3 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : g3 x < B3 :=
  lt_of_strictAntiOn_tendsto_nhdsGT lemma7_g3_strictAntiOn hx g3_tendsto_nhdsGT_zero

private lemma phi3_lt_zero_iff {p x : ℝ} :
    phi3 p x < 0 ↔
      2 * (Real.sin x / x) + Real.tan x / x <
        3 + 3 / 20 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x := by
  rw [phi3_apply]
  constructor <;> intro h <;>
    linarith [show 3 / 20 * x ^ 4 * (1 / Real.cos x) = 3 / 20 * x ^ 4 / Real.cos x by ring,
      show p * x ^ 6 * (1 / Real.cos x) = p * x ^ 6 / Real.cos x by ring]

private lemma zero_lt_phi3_iff {p x : ℝ} :
    0 < phi3 p x ↔
      3 + 3 / 20 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x <
        2 * (Real.sin x / x) + Real.tan x / x := by
  rw [phi3_apply]
  constructor <;> intro h <;>
    linarith [show 3 / 20 * x ^ 4 * (1 / Real.cos x) = 3 / 20 * x ^ 4 / Real.cos x by ring,
      show p * x ^ 6 * (1 / Real.cos x) = p * x ^ 6 / Real.cos x by ring]

/-- Statement 3(i): for `p ∈ (0, A3]` and `x ∈ (0, π / 2)`, the upper bound holds strictly at
`A3` and monotonically for `p`. -/
theorem statement3_i :
    ∀ p ∈ Set.Ioc 0 A3, ∀ x ∈ Set.Ioo 0 (π / 2),
      2 * (Real.sin x / x) + Real.tan x / x <
        3 + 3 / 20 * x ^ 4 / Real.cos x - A3 * x ^ 6 / Real.cos x ∧
      3 + 3 / 20 * x ^ 4 / Real.cos x - A3 * x ^ 6 / Real.cos x ≤
        3 + 3 / 20 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x := by
  intro p hp x hx
  have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx
  have hfac : 0 < x ^ 6 / Real.cos x := div_pos (pow_pos hx.1 6) hcos
  have hphiA : phi3 A3 x < 0 := by
    rw [phi3_eq_sub_mul A3 hx.1.ne' hcos.ne']
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (A3_lt_g3 hx)) hfac
  refine ⟨phi3_lt_zero_iff.mp hphiA, ?_⟩
  have hmul : p * x ^ 6 / Real.cos x ≤ A3 * x ^ 6 / Real.cos x := by
    have : p * (x ^ 6 / Real.cos x) ≤ A3 * (x ^ 6 / Real.cos x) :=
      mul_le_mul_of_nonneg_right hp.2 hfac.le
    linarith [show p * (x ^ 6 / Real.cos x) = p * x ^ 6 / Real.cos x by ring,
      show A3 * (x ^ 6 / Real.cos x) = A3 * x ^ 6 / Real.cos x by ring]
  linarith

/-- Statement 3(ii): for `p ∈ (A3, B3)`, `phi3 p` has a unique zero `x₀` in `(0, π / 2)`, with
reversed strict inequalities on `(0, x₀)` and `(x₀, π / 2)`. -/
theorem statement3_ii :
    ∀ p ∈ Set.Ioo A3 B3,
      ∃! x₀ ∈ Set.Ioo 0 (π / 2),
        phi3 p x₀ = 0 ∧
          (∀ x ∈ Set.Ioo 0 x₀,
            2 * (Real.sin x / x) + Real.tan x / x <
              3 + 3 / 20 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x) ∧
          (∀ x ∈ Set.Ioo x₀ (π / 2),
            3 + 3 / 20 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x <
              2 * (Real.sin x / x) + Real.tan x / x) := by
  intro p hp
  obtain ⟨a, ha_gt, ha_Ioo⟩ := Filter.Eventually.exists
    ((g3_tendsto_nhdsGT_zero.eventually (Ioi_mem_nhds hp.2)).and
      (Ioo_mem_nhdsGT (half_pos Real.pi_pos)))
  obtain ⟨b, hb_lt, hb_Ioo⟩ := Filter.Eventually.exists
    ((g3_tendsto_nhdsLT_pi_div_two.eventually (Iio_mem_nhds hp.1)).and
      (Ioo_mem_nhdsLT ha_Ioo.2))
  have hab : a ≤ b := hb_Ioo.1.le
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 (π / 2) :=
    fun y hy ↦ ⟨lt_of_lt_of_le ha_Ioo.1 hy.1, lt_of_le_of_lt hy.2 hb_Ioo.2⟩
  obtain ⟨x₀, hx₀_Icc, hx₀_eq⟩ :=
    intermediate_value_Icc' hab (g3_continuousOn.mono hsub) ⟨hb_lt.le, ha_gt.le⟩
  have hx₀ : x₀ ∈ Set.Ioo 0 (π / 2) := hsub hx₀_Icc
  have hcos₀ : 0 < Real.cos x₀ := cos_pos_of_Ioo hx₀
  have hzero : phi3 p x₀ = 0 :=
    (phi3_eq_zero_iff_eq_g3 hx₀.1.ne' hcos₀.ne').mpr hx₀_eq.symm
  refine ⟨x₀, ⟨hx₀, hzero, ?_, ?_⟩, fun y ⟨hy, hy_zero, _⟩ ↦ ?_⟩
  · intro x hx
    have hx_mem : x ∈ Set.Ioo 0 (π / 2) := ⟨hx.1, hx.2.trans hx₀.2⟩
    have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx_mem
    have hlt : p < g3 x := hx₀_eq ▸ lemma7_g3_strictAntiOn hx_mem hx₀ hx.2
    have hphi : phi3 p x < 0 := by
      rw [phi3_eq_sub_mul p hx_mem.1.ne' hcos.ne']
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (div_pos (pow_pos hx_mem.1 6) hcos)
    exact phi3_lt_zero_iff.mp hphi
  · intro x hx
    have hx_mem : x ∈ Set.Ioo 0 (π / 2) := ⟨hx₀.1.trans hx.1, hx.2⟩
    have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx_mem
    have hlt : g3 x < p := hx₀_eq ▸ lemma7_g3_strictAntiOn hx₀ hx_mem hx.1
    have hphi : 0 < phi3 p x := by
      rw [phi3_eq_sub_mul p hx_mem.1.ne' hcos.ne']
      exact mul_pos (sub_pos.mpr hlt) (div_pos (pow_pos hx_mem.1 6) hcos)
    exact zero_lt_phi3_iff.mp hphi
  · have hcosy : 0 < Real.cos y := cos_pos_of_Ioo hy
    have hgy : p = g3 y := (phi3_eq_zero_iff_eq_g3 hy.1.ne' hcosy.ne').mp hy_zero
    exact lemma7_g3_strictAntiOn.injOn hy hx₀ (hgy.symm.trans hx₀_eq.symm)

/-- Statement 3(iii): for `p ∈ [B3, ∞)` and `x ∈ (0, π / 2)`, the lower bound holds
monotonically for `p` and strictly at `B3`. -/
theorem statement3_iii :
    ∀ p ∈ Set.Ici B3, ∀ x ∈ Set.Ioo 0 (π / 2),
      3 + 3 / 20 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x ≤
        3 + 3 / 20 * x ^ 4 / Real.cos x - B3 * x ^ 6 / Real.cos x ∧
      3 + 3 / 20 * x ^ 4 / Real.cos x - B3 * x ^ 6 / Real.cos x <
        2 * (Real.sin x / x) + Real.tan x / x := by
  intro p hp x hx
  have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx
  have hfac : 0 < x ^ 6 / Real.cos x := div_pos (pow_pos hx.1 6) hcos
  have hphiB : 0 < phi3 B3 x := by
    rw [phi3_eq_sub_mul B3 hx.1.ne' hcos.ne']
    exact mul_pos (sub_pos.mpr (g3_lt_B3 hx)) hfac
  refine ⟨?_, zero_lt_phi3_iff.mp hphiB⟩
  have hmul : B3 * x ^ 6 / Real.cos x ≤ p * x ^ 6 / Real.cos x := by
    have : B3 * (x ^ 6 / Real.cos x) ≤ p * (x ^ 6 / Real.cos x) :=
      mul_le_mul_of_nonneg_right hp hfac.le
    linarith [show B3 * (x ^ 6 / Real.cos x) = B3 * x ^ 6 / Real.cos x by ring,
      show p * (x ^ 6 / Real.cos x) = p * x ^ 6 / Real.cos x by ring]
  linarith

/-- Boundary blowup remark (`arXiv.TeX:1739`): for every `p > A3`, `phi3 p x → +∞` as
`x → (π / 2)⁻`, so the finite right-endpoint condition for a minimax approximant fails. -/
theorem phi3_tendsto_atTop {p : ℝ} (hp : A3 < p) :
    Tendsto (phi3 p) (𝓝[<] (π / 2)) atTop := by
  have hpre : Tendsto (fun x : ℝ ↦ (p - g3 x) * x ^ 6) (𝓝[<] (π / 2))
      (𝓝 ((p - A3) * (π / 2) ^ 6)) := by
    refine (tendsto_const_nhds.sub g3_tendsto_nhdsLT_pi_div_two).mul ?_
    exact ((continuous_pow 6).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hcos_tend : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝 (Real.cos (π / 2))) :=
        (Real.continuous_cos.continuousAt (x := π / 2)).tendsto.mono_left nhdsWithin_le_nhds
      simpa [Real.cos_pi_div_two] using hc
    · filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with x hx
      exact cos_pos_of_Ioo hx
  have hinv : Tendsto (fun x : ℝ ↦ (Real.cos x)⁻¹) (𝓝[<] (π / 2)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hcos_tend
  have hprod : Tendsto (fun x : ℝ ↦ (p - g3 x) * x ^ 6 * (Real.cos x)⁻¹)
      (𝓝[<] (π / 2)) atTop :=
    hpre.pos_mul_atTop (mul_pos (sub_pos.mpr hp) (pow_pos (half_pos Real.pi_pos) 6)) hinv
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with x hx
  have hcos : Real.cos x ≠ 0 := (cos_pos_of_Ioo hx).ne'
  rw [phi3_eq_sub_mul p hx.1.ne' hcos]
  ring

/-- Boundary blowup for `p = B3`: `phi3 B3 x → +∞` as `x → (π / 2)⁻`. -/
theorem phi3_B3_tendsto_atTop : Tendsto (phi3 B3) (𝓝[<] (π / 2)) atTop :=
  phi3_tendsto_atTop A3_lt_B3

/-- Proposition 3: double inequality on `(0, π / 2)` with constants `A3` and `B3`, and
best-possible optimality characterization for both constants. -/
theorem proposition3 :
    (∀ x ∈ Set.Ioo 0 (π / 2),
      3 + (3 / 20 * x ^ 4 - B3 * x ^ 6) / Real.cos x <
        2 * (Real.sin x / x) + Real.tan x / x ∧
      2 * (Real.sin x / x) + Real.tan x / x <
        3 + (3 / 20 * x ^ 4 - A3 * x ^ 6) / Real.cos x) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        3 + (3 / 20 * x ^ 4 - p * x ^ 6) / Real.cos x ≤
          2 * (Real.sin x / x) + Real.tan x / x) → B3 ≤ p) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        2 * (Real.sin x / x) + Real.tan x / x ≤
          3 + (3 / 20 * x ^ 4 - p * x ^ 6) / Real.cos x) → p ≤ A3) := by
  refine ⟨fun x hx ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hi := statement3_i A3 ⟨A3_pos, le_rfl⟩ x hx
    have hiii := statement3_iii B3 le_rfl x hx
    simp only [sub_div]
    exact ⟨by linarith [hiii.2], by linarith [hi.1]⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hx_gt, hx_Ioo⟩ := Filter.Eventually.exists
      ((g3_tendsto_nhdsGT_zero.eventually (Ioi_mem_nhds hlt)).and
        (Ioo_mem_nhdsGT (half_pos Real.pi_pos)))
    have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx_Ioo
    have hphi : phi3 p x < 0 := by
      rw [phi3_eq_sub_mul p hx_Ioo.1.ne' hcos.ne']
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hx_gt) (div_pos (pow_pos hx_Ioo.1 6) hcos)
    have hlt_ineq := phi3_lt_zero_iff.mp hphi
    have hle_ineq := hp x hx_Ioo
    rw [sub_div] at hle_ineq
    linarith
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hx_lt, hx_Ioo⟩ := Filter.Eventually.exists
      ((g3_tendsto_nhdsLT_pi_div_two.eventually (Iio_mem_nhds hlt)).and
        (Ioo_mem_nhdsLT (half_pos Real.pi_pos)))
    have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx_Ioo
    have hphi : 0 < phi3 p x := by
      rw [phi3_eq_sub_mul p hx_Ioo.1.ne' hcos.ne']
      exact mul_pos (sub_pos.mpr hx_lt) (div_pos (pow_pos hx_Ioo.1 6) hcos)
    have hlt_ineq := zero_lt_phi3_iff.mp hphi
    have hle_ineq := hp x hx_Ioo
    rw [sub_div] at hle_ineq
    linarith

/-- Mortici's Theorem 3: for every `x ∈ (0, π / 2)`,
`3 + (3 / 20 * x ^ 4 - 3 / 140 * x ^ 6) / cos x < 2 * (sin x / x) + tan x / x <`
`3 + 3 / (20 * cos x) * x ^ 4`. -/
theorem theorem3_mortici :
    ∀ x ∈ Set.Ioo 0 (π / 2),
      3 + (3 / 20 * x ^ 4 - 3 / 140 * x ^ 6) / Real.cos x <
        2 * (Real.sin x / x) + Real.tan x / x ∧
      2 * (Real.sin x / x) + Real.tan x / x <
        3 + 3 / (20 * Real.cos x) * x ^ 4 := by
  intro x hx
  have hprop := proposition3.1 x hx
  have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx
  have htail : 0 < A3 * x ^ 6 / Real.cos x := div_pos (mul_pos A3_pos (pow_pos hx.1 6)) hcos
  refine ⟨by simpa [B3_def] using hprop.1, ?_⟩
  have hru : 3 + (3 / 20 * x ^ 4 - A3 * x ^ 6) / Real.cos x <
      3 + 3 / (20 * Real.cos x) * x ^ 4 := by
    rw [sub_div]
    linarith [show 3 / 20 * x ^ 4 / Real.cos x = 3 / (20 * Real.cos x) * x ^ 4 by ring]
  exact hprop.2.trans hru

/-! ### Part 2: Improvement of Theorem 4 (`A4`, `B4`, `phi4`, `g4`) -/

/-- Lower threshold constant `A₄ = (32 * π ^ 5 - 5760) / (45 * π ^ 7)` for Statement 4. -/
noncomputable def A4 : ℝ := (32 * π ^ 5 - 5760) / (45 * π ^ 7)

/-- Definitional identity for `A4`. -/
theorem A4_def : A4 = (32 * π ^ 5 - 5760) / (45 * π ^ 7) := by rfl

/-- Evaluation formula for `A4`. -/
@[simp]
theorem A4_apply : A4 = (32 * π ^ 5 - 5760) / (45 * π ^ 7) := by rfl

/-- Upper threshold constant `B₄ = 4 / 105` for Statement 4. -/
noncomputable def B4 : ℝ := 4 / 105

/-- Definitional identity for `B4`. -/
theorem B4_def : B4 = 4 / 105 := by rfl

/-- Evaluation formula for `B4`. -/
@[simp]
theorem B4_apply : B4 = 4 / 105 := by rfl

/-- Stratified function family `φ₄(p, x)` for Statement 4 on `(0, π / 2)`:
`(sin x / x) ^ 2 + tan x / x - 2 - 8 / 45 * x ^ 4 * (1 / cos x) + p * x ^ 6 * (1 / cos x)`. -/
noncomputable def phi4 (p x : ℝ) : ℝ :=
  (Real.sin x / x) ^ 2 + Real.tan x / x - 2 -
    8 / 45 * x ^ 4 * (1 / Real.cos x) + p * x ^ 6 * (1 / Real.cos x)

/-- Definitional identity for `phi4`. -/
theorem phi4_def :
    phi4 = fun p x : ℝ ↦
      (Real.sin x / x) ^ 2 + Real.tan x / x - 2 -
        8 / 45 * x ^ 4 * (1 / Real.cos x) + p * x ^ 6 * (1 / Real.cos x) := by rfl

/-- Pointwise evaluation formula for `phi4`. -/
@[simp]
theorem phi4_apply (p x : ℝ) :
    phi4 p x =
      (Real.sin x / x) ^ 2 + Real.tan x / x - 2 -
        8 / 45 * x ^ 4 * (1 / Real.cos x) + p * x ^ 6 * (1 / Real.cos x) := by rfl

/-- Stratification boundary ratio `g₄(x)` for Statement 4 on `(0, π / 2)`. -/
noncomputable def g4 (x : ℝ) : ℝ :=
  (8 * x ^ 6 + 90 * x ^ 2 * Real.cos x - 45 * Real.sin x ^ 2 * Real.cos x -
    45 * x * Real.sin x) / (45 * x ^ 8)

/-- Definitional identity for `g4`. -/
theorem g4_def :
    g4 = fun x : ℝ ↦
      (8 * x ^ 6 + 90 * x ^ 2 * Real.cos x - 45 * Real.sin x ^ 2 * Real.cos x -
        45 * x * Real.sin x) / (45 * x ^ 8) := by rfl

/-- Pointwise evaluation formula for `g4`. -/
@[simp]
theorem g4_apply (x : ℝ) :
    g4 x =
      (8 * x ^ 6 + 90 * x ^ 2 * Real.cos x - 45 * Real.sin x ^ 2 * Real.cos x -
        45 * x * Real.sin x) / (45 * x ^ 8) := by rfl

/-- Strict positivity of `A4`. -/
theorem A4_pos : 0 < A4 := by
  rw [A4_def]
  have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi5 : (3.1415 : ℝ) ^ 5 < π ^ 5 := pow_lt_pow_left₀ hpi (by positivity) (by decide)
  norm_num at hpi5
  exact div_pos (by linarith) (by positivity)

/-- Strict positivity of `B4`. -/
theorem B4_pos : 0 < B4 := by
  rw [B4_def]
  norm_num

/-- Ordering `A4 < B4`. -/
theorem A4_lt_B4 : A4 < B4 := by
  rw [A4_def, B4_def]
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi5 : π ^ 5 < (3.1416 : ℝ) ^ 5 := pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpi7 : (3.1415 : ℝ) ^ 7 < π ^ 7 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  norm_num at hpi5 hpi7
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Decimal enclosure `0.029670 < A4 < 0.029671` from Proposition 4. -/
theorem A4_bounds : 0.029670 < A4 ∧ A4 < 0.029671 := by
  rw [A4_def]
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi5_lo : (3.141592 : ℝ) ^ 5 < π ^ 5 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  have hpi5_hi : π ^ 5 < (3.141593 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hpi7_lo : (3.141592 : ℝ) ^ 7 < π ^ 7 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  have hpi7_hi : π ^ 7 < (3.141593 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  norm_num at hpi5_lo hpi5_hi hpi7_lo hpi7_hi
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- Decimal enclosure `0.038095 < B4 < 0.038096` from Proposition 4. -/
theorem B4_bounds : 0.038095 < B4 ∧ B4 < 0.038096 := by
  rw [B4_def]
  norm_num

/-- Lemma 8: `phi4` is increasingly stratified with respect to `p ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem lemma8_phi4_increasinglyStratified :
    Real.IsIncreasinglyStratified phi4 (Set.Ioi 0) (Set.Ioo 0 (π / 2)) := by
  rw [Real.isIncreasinglyStratified_iff]
  intro x hx p₁ _ p₂ _
  have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx
  have hfac : 0 < x ^ 6 * (1 / Real.cos x) := mul_pos (pow_pos hx.1 6) (one_div_pos.mpr hcos)
  constructor
  · intro hp
    have hmul : p₁ * (x ^ 6 * (1 / Real.cos x)) < p₂ * (x ^ 6 * (1 / Real.cos x)) :=
      mul_lt_mul_of_pos_right hp hfac
    simp only [phi4_apply]
    linarith
  · intro hphi
    simp only [phi4_apply] at hphi
    have hmul : p₁ * (x ^ 6 * (1 / Real.cos x)) < p₂ * (x ^ 6 * (1 / Real.cos x)) := by
      linarith
    exact lt_of_mul_lt_mul_right hmul hfac.le

/-- Factorization `phi4 p x = (p - g4 x) * (x ^ 6 / Real.cos x)` away from `x = 0` and
`Real.cos x = 0`. -/
theorem phi4_eq_sub_mul (p : ℝ) {x : ℝ} (hx : x ≠ 0) (hcos : Real.cos x ≠ 0) :
    phi4 p x = (p - g4 x) * (x ^ 6 / Real.cos x) := by
  rw [phi4_apply, g4_apply, Real.tan_eq_sin_div_cos]
  field_simp [hx, hcos]
  ring

/-- Characterization `phi4 p x = 0 ↔ p = g4 x` away from `x = 0` and `Real.cos x = 0`. -/
theorem phi4_eq_zero_iff_eq_g4 {p x : ℝ} (hx : x ≠ 0) (hcos : Real.cos x ≠ 0) :
    phi4 p x = 0 ↔ p = g4 x := by
  rw [phi4_eq_sub_mul p hx hcos, mul_eq_zero]
  have hfac : x ^ 6 / Real.cos x ≠ 0 := div_ne_zero (pow_ne_zero 6 hx) hcos
  simp [hfac, sub_eq_zero]

/-- Derivative formula `g4'(x) = -fA7 x / (45 * x ^ 9)` for `x ≠ 0`. -/
theorem g4_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt g4 (-fA7 x / (45 * x ^ 9)) x := by
  let N : ℝ → ℝ := fun t ↦
    8 * t ^ 6 + 90 * t ^ 2 * Real.cos t - 45 * Real.sin t ^ 2 * Real.cos t -
      45 * t * Real.sin t
  let N' : ℝ :=
    48 * x ^ 5 + (180 * x * Real.cos x + 90 * x ^ 2 * (-Real.sin x)) -
      (90 * Real.sin x * Real.cos x * Real.cos x + 45 * Real.sin x ^ 2 * (-Real.sin x)) -
      (45 * Real.sin x + 45 * x * Real.cos x)
  have hsin : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hpow6 : HasDerivAt (fun t : ℝ ↦ t ^ 6) (6 * x ^ 5) x := by
    simpa using hasDerivAt_pow 6 x
  have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin x * Real.cos x) x :=
    (hsin.fun_pow 2).congr_deriv (by norm_num)
  have hN : HasDerivAt N N' x := by
    have h1 := hpow6.const_mul 8
    have h2 := (hpow2.const_mul 90).mul hcos
    have h3 := (hsin2.const_mul 45).mul hcos
    have h4 := ((hasDerivAt_id x).const_mul 45).mul hsin
    exact (((h1.add h2).sub h3).sub h4).congr_deriv (by dsimp [N']; ring)
  have hpow8 : HasDerivAt (fun t : ℝ ↦ 45 * t ^ 8) (360 * x ^ 7) x :=
    ((hasDerivAt_pow 8 x).const_mul (45 : ℝ)).congr_deriv (by norm_num; ring)
  have hden : 45 * x ^ 8 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 8 hx)
  have hdiv : HasDerivAt (fun t : ℝ ↦ N t / (45 * t ^ 8))
      ((N' * (45 * x ^ 8) - N x * (360 * x ^ 7)) / (45 * x ^ 8) ^ 2) x :=
    hN.div hpow8 hden
  have hg : g4 = fun t : ℝ ↦ N t / (45 * t ^ 8) := by
    ext t
    simp [g4_apply, N]
  rw [hg]
  refine hdiv.congr_deriv ?_
  rw [fA7_apply]
  have hsc2 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := Real.sin_sq x
  dsimp [N, N']
  field_simp [hx]
  simp only [hsc2]
  ring

/-- Continuity of `g4` on `(0, π / 2)`. -/
theorem g4_continuousOn : ContinuousOn g4 (Set.Ioo 0 (π / 2)) := by
  refine ContinuousOn.div ?_ ?_ fun x hx ↦ mul_ne_zero (by norm_num) (pow_ne_zero 8 hx.1.ne')
  · exact (((((continuous_const.mul (continuous_pow 6)).add
      ((continuous_const.mul (continuous_pow 2)).mul Real.continuous_cos)).sub
      ((continuous_const.mul (Real.continuous_sin.pow 2)).mul Real.continuous_cos)).sub
      ((continuous_const.mul continuous_id).mul Real.continuous_sin))).continuousOn
  · exact (continuous_const.mul (continuous_pow 8)).continuousOn

/-- Lemma 9: `g4` is strictly decreasing on `(0, π / 2)`. -/
theorem lemma9_g4_strictAntiOn : StrictAntiOn g4 (Set.Ioo 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (π / 2)) g4_continuousOn fun x hx ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hx
  rw [(g4_hasDerivAt hx.1.ne').deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (fA7_pos hx))
    (mul_pos (by norm_num) (pow_pos hx.1 9))

/-- Left-hand limit of `g4` at `π / 2` equals `A4`. -/
theorem g4_tendsto_nhdsLT_pi_div_two : Tendsto g4 (𝓝[<] (π / 2)) (𝓝 A4) := by
  have hcont : ContinuousAt g4 (π / 2) := by
    have hden : 45 * (π / 2) ^ 8 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 8 (half_pos Real.pi_pos).ne')
    refine ContinuousAt.div ?_ ?_ hden
    · exact (((((continuous_const.mul (continuous_pow 6)).add
        ((continuous_const.mul (continuous_pow 2)).mul Real.continuous_cos)).sub
        ((continuous_const.mul (Real.continuous_sin.pow 2)).mul Real.continuous_cos)).sub
        ((continuous_const.mul continuous_id).mul Real.continuous_sin))).continuousAt
    · exact (continuous_const.mul (continuous_pow 8)).continuousAt
  have hval : g4 (π / 2) = A4 := by
    rw [g4_apply, A4_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand limit of `g4` at `0` equals `B4`. -/
theorem g4_tendsto_nhdsGT_zero : Tendsto g4 (𝓝[>] 0) (𝓝 B4) := by
  have hlo : Tendsto (fun x : ℝ ↦ B4 - 58369 / 14515200 * x ^ 2 - 1 / 1814400 * x ^ 4)
      (𝓝[>] 0) (𝓝 B4) := by
    have h : Tendsto (fun x : ℝ ↦ B4 - 58369 / 14515200 * x ^ 2 - 1 / 1814400 * x ^ 4)
        (𝓝[>] (0 : ℝ)) (𝓝 (B4 - 58369 / 14515200 * (0 : ℝ) ^ 2 - 1 / 1814400 * (0 : ℝ) ^ 4)) :=
      (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).sub
        (continuous_const.mul (continuous_pow 4))).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  have hhi : Tendsto (fun x : ℝ ↦ B4 + 103 / 2073600 * x ^ 2) (𝓝[>] 0) (𝓝 B4) := by
    have h : Tendsto (fun x : ℝ ↦ B4 + 103 / 2073600 * x ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (B4 + 103 / 2073600 * (0 : ℝ) ^ 2)) :=
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  have htrig : ∀ x : ℝ,
      45 * Real.sin x ^ 2 * Real.cos x = 45 / 4 * Real.cos x - 45 / 4 * Real.cos (3 * x) := by
    intro x
    rw [Real.cos_three_mul, Real.sin_sq]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hx0 : 0 ≤ x := hx.1.le
    have h1 : x ^ 2 ≤ 132 := by nlinarith [hx.2]
    have h3 : (3 * x) ^ 2 ≤ 132 := by nlinarith [hx.2]
    have hc1_lo := mul_le_mul_of_nonneg_left
      (Real.cosMaclaurin_le_cos (t := x) (by decide : Even 6) (by norm_num; linarith))
      (by positivity : 0 ≤ 90 * x ^ 2)
    have hc1_hi := mul_le_mul_of_nonneg_left
      (Real.cos_le_cosMaclaurin (t := x) (by decide : Odd 5) (by norm_num; linarith))
      (by norm_num : (0 : ℝ) ≤ 45 / 4)
    have hc3_lo := mul_le_mul_of_nonneg_left
      (Real.cosMaclaurin_le_cos (t := 3 * x) (by decide : Even 6) (by norm_num; linarith))
      (by norm_num : (0 : ℝ) ≤ 45 / 4)
    have hs1_hi := mul_le_mul_of_nonneg_left
      (Real.sin_le_sinMaclaurin (t := x) (by decide : Odd 5) hx0 (by norm_num; linarith))
      (by positivity : 0 ≤ 45 * x)
    have hN : 8 * x ^ 6 + 90 * x ^ 2 * Real.cosMaclaurinPoly 6 x -
        45 / 4 * Real.cosMaclaurinPoly 5 x + 45 / 4 * Real.cosMaclaurinPoly 6 (3 * x) -
        45 * x * Real.sinMaclaurinPoly 5 x ≤
        8 * x ^ 6 + 90 * x ^ 2 * Real.cos x - 45 * Real.sin x ^ 2 * Real.cos x -
          45 * x * Real.sin x := by
      rw [htrig]
      linarith
    have hpoly :
        8 * x ^ 6 + 90 * x ^ 2 * Real.cosMaclaurinPoly 6 x -
          45 / 4 * Real.cosMaclaurinPoly 5 x + 45 / 4 * Real.cosMaclaurinPoly 6 (3 * x) -
          45 * x * Real.sinMaclaurinPoly 5 x =
          12 / 7 * x ^ 8 - 58369 / 322560 * x ^ 10 - 1 / 40320 * x ^ 12 := by
      rw [cosMaclaurinPoly_six_eq, cosMaclaurinPoly_five_eq, cosMaclaurinPoly_six_eq,
        sinMaclaurinPoly_five_eq]
      ring
    rw [g4_apply, B4_def, le_div_iff₀ (mul_pos (by norm_num) (pow_pos hx.1 8))]
    linarith
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hx0 : 0 ≤ x := hx.1.le
    have h1 : x ^ 2 ≤ 132 := by nlinarith [hx.2]
    have h3 : (3 * x) ^ 2 ≤ 132 := by nlinarith [hx.2]
    have hc1_hi := mul_le_mul_of_nonneg_left
      (Real.cos_le_cosMaclaurin (t := x) (by decide : Odd 5) (by norm_num; linarith))
      (by positivity : 0 ≤ 90 * x ^ 2)
    have hc1_lo := mul_le_mul_of_nonneg_left
      (Real.cosMaclaurin_le_cos (t := x) (by decide : Even 6) (by norm_num; linarith))
      (by norm_num : (0 : ℝ) ≤ 45 / 4)
    have hc3_hi := mul_le_mul_of_nonneg_left
      (Real.cos_le_cosMaclaurin (t := 3 * x) (by decide : Odd 5) (by norm_num; linarith))
      (by norm_num : (0 : ℝ) ≤ 45 / 4)
    have hs1_lo := mul_le_mul_of_nonneg_left
      (Real.sinMaclaurin_le_sin (t := x) (by decide : Even 4) hx0 (by norm_num; linarith))
      (by positivity : 0 ≤ 45 * x)
    have hN : 8 * x ^ 6 + 90 * x ^ 2 * Real.cos x - 45 * Real.sin x ^ 2 * Real.cos x -
          45 * x * Real.sin x ≤
        8 * x ^ 6 + 90 * x ^ 2 * Real.cosMaclaurinPoly 5 x -
          45 / 4 * Real.cosMaclaurinPoly 6 x + 45 / 4 * Real.cosMaclaurinPoly 5 (3 * x) -
          45 * x * Real.sinMaclaurinPoly 4 x := by
      rw [htrig]
      linarith
    have hpoly :
        8 * x ^ 6 + 90 * x ^ 2 * Real.cosMaclaurinPoly 5 x -
          45 / 4 * Real.cosMaclaurinPoly 6 x + 45 / 4 * Real.cosMaclaurinPoly 5 (3 * x) -
          45 * x * Real.sinMaclaurinPoly 4 x =
          12 / 7 * x ^ 8 + 103 / 46080 * x ^ 10 := by
      rw [cosMaclaurinPoly_five_eq, cosMaclaurinPoly_six_eq, cosMaclaurinPoly_five_eq,
        Real.sinMaclaurinPoly_four]
      ring
    rw [g4_apply, B4_def, div_le_iff₀ (mul_pos (by norm_num) (pow_pos hx.1 8))]
    linarith

private lemma A4_lt_g4 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : A4 < g4 x :=
  lt_of_strictAntiOn_tendsto_nhdsLT lemma9_g4_strictAntiOn hx g4_tendsto_nhdsLT_pi_div_two

private lemma g4_lt_B4 {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : g4 x < B4 :=
  lt_of_strictAntiOn_tendsto_nhdsGT lemma9_g4_strictAntiOn hx g4_tendsto_nhdsGT_zero

private lemma phi4_lt_zero_iff {p x : ℝ} :
    phi4 p x < 0 ↔
      (Real.sin x / x) ^ 2 + Real.tan x / x <
        2 + 8 / 45 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x := by
  rw [phi4_apply]
  constructor <;> intro h <;>
    linarith [show 8 / 45 * x ^ 4 * (1 / Real.cos x) = 8 / 45 * x ^ 4 / Real.cos x by ring,
      show p * x ^ 6 * (1 / Real.cos x) = p * x ^ 6 / Real.cos x by ring]

private lemma zero_lt_phi4_iff {p x : ℝ} :
    0 < phi4 p x ↔
      2 + 8 / 45 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x <
        (Real.sin x / x) ^ 2 + Real.tan x / x := by
  rw [phi4_apply]
  constructor <;> intro h <;>
    linarith [show 8 / 45 * x ^ 4 * (1 / Real.cos x) = 8 / 45 * x ^ 4 / Real.cos x by ring,
      show p * x ^ 6 * (1 / Real.cos x) = p * x ^ 6 / Real.cos x by ring]

/-- Statement 4(i): for `p ∈ (0, A4]` and `x ∈ (0, π / 2)`, the upper bound holds strictly at
`A4` and monotonically for `p`. -/
theorem statement4_i :
    ∀ p ∈ Set.Ioc 0 A4, ∀ x ∈ Set.Ioo 0 (π / 2),
      (Real.sin x / x) ^ 2 + Real.tan x / x <
        2 + 8 / 45 * x ^ 4 / Real.cos x - A4 * x ^ 6 / Real.cos x ∧
      2 + 8 / 45 * x ^ 4 / Real.cos x - A4 * x ^ 6 / Real.cos x ≤
        2 + 8 / 45 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x := by
  intro p hp x hx
  have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx
  have hfac : 0 < x ^ 6 / Real.cos x := div_pos (pow_pos hx.1 6) hcos
  have hphiA : phi4 A4 x < 0 := by
    rw [phi4_eq_sub_mul A4 hx.1.ne' hcos.ne']
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (A4_lt_g4 hx)) hfac
  refine ⟨phi4_lt_zero_iff.mp hphiA, ?_⟩
  have hmul : p * x ^ 6 / Real.cos x ≤ A4 * x ^ 6 / Real.cos x := by
    have : p * (x ^ 6 / Real.cos x) ≤ A4 * (x ^ 6 / Real.cos x) :=
      mul_le_mul_of_nonneg_right hp.2 hfac.le
    linarith [show p * (x ^ 6 / Real.cos x) = p * x ^ 6 / Real.cos x by ring,
      show A4 * (x ^ 6 / Real.cos x) = A4 * x ^ 6 / Real.cos x by ring]
  linarith

/-- Statement 4(ii): for `p ∈ (A4, B4)`, `phi4 p` has a unique zero `x₀` in `(0, π / 2)`, with
reversed strict inequalities on `(0, x₀)` and `(x₀, π / 2)`. -/
theorem statement4_ii :
    ∀ p ∈ Set.Ioo A4 B4,
      ∃! x₀ ∈ Set.Ioo 0 (π / 2),
        phi4 p x₀ = 0 ∧
          (∀ x ∈ Set.Ioo 0 x₀,
            (Real.sin x / x) ^ 2 + Real.tan x / x <
              2 + 8 / 45 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x) ∧
          (∀ x ∈ Set.Ioo x₀ (π / 2),
            2 + 8 / 45 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x <
              (Real.sin x / x) ^ 2 + Real.tan x / x) := by
  intro p hp
  obtain ⟨a, ha_gt, ha_Ioo⟩ := Filter.Eventually.exists
    ((g4_tendsto_nhdsGT_zero.eventually (Ioi_mem_nhds hp.2)).and
      (Ioo_mem_nhdsGT (half_pos Real.pi_pos)))
  obtain ⟨b, hb_lt, hb_Ioo⟩ := Filter.Eventually.exists
    ((g4_tendsto_nhdsLT_pi_div_two.eventually (Iio_mem_nhds hp.1)).and
      (Ioo_mem_nhdsLT ha_Ioo.2))
  have hab : a ≤ b := hb_Ioo.1.le
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 (π / 2) :=
    fun y hy ↦ ⟨lt_of_lt_of_le ha_Ioo.1 hy.1, lt_of_le_of_lt hy.2 hb_Ioo.2⟩
  obtain ⟨x₀, hx₀_Icc, hx₀_eq⟩ :=
    intermediate_value_Icc' hab (g4_continuousOn.mono hsub) ⟨hb_lt.le, ha_gt.le⟩
  have hx₀ : x₀ ∈ Set.Ioo 0 (π / 2) := hsub hx₀_Icc
  have hcos₀ : 0 < Real.cos x₀ := cos_pos_of_Ioo hx₀
  have hzero : phi4 p x₀ = 0 :=
    (phi4_eq_zero_iff_eq_g4 hx₀.1.ne' hcos₀.ne').mpr hx₀_eq.symm
  refine ⟨x₀, ⟨hx₀, hzero, ?_, ?_⟩, fun y ⟨hy, hy_zero, _⟩ ↦ ?_⟩
  · intro x hx
    have hx_mem : x ∈ Set.Ioo 0 (π / 2) := ⟨hx.1, hx.2.trans hx₀.2⟩
    have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx_mem
    have hlt : p < g4 x := hx₀_eq ▸ lemma9_g4_strictAntiOn hx_mem hx₀ hx.2
    have hphi : phi4 p x < 0 := by
      rw [phi4_eq_sub_mul p hx_mem.1.ne' hcos.ne']
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (div_pos (pow_pos hx_mem.1 6) hcos)
    exact phi4_lt_zero_iff.mp hphi
  · intro x hx
    have hx_mem : x ∈ Set.Ioo 0 (π / 2) := ⟨hx₀.1.trans hx.1, hx.2⟩
    have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx_mem
    have hlt : g4 x < p := hx₀_eq ▸ lemma9_g4_strictAntiOn hx₀ hx_mem hx.1
    have hphi : 0 < phi4 p x := by
      rw [phi4_eq_sub_mul p hx_mem.1.ne' hcos.ne']
      exact mul_pos (sub_pos.mpr hlt) (div_pos (pow_pos hx_mem.1 6) hcos)
    exact zero_lt_phi4_iff.mp hphi
  · have hcosy : 0 < Real.cos y := cos_pos_of_Ioo hy
    have hgy : p = g4 y := (phi4_eq_zero_iff_eq_g4 hy.1.ne' hcosy.ne').mp hy_zero
    exact lemma9_g4_strictAntiOn.injOn hy hx₀ (hgy.symm.trans hx₀_eq.symm)

/-- Statement 4(iii): for `p ∈ [B4, ∞)` and `x ∈ (0, π / 2)`, the lower bound holds
monotonically for `p` and strictly at `B4`. -/
theorem statement4_iii :
    ∀ p ∈ Set.Ici B4, ∀ x ∈ Set.Ioo 0 (π / 2),
      2 + 8 / 45 * x ^ 4 / Real.cos x - p * x ^ 6 / Real.cos x ≤
        2 + 8 / 45 * x ^ 4 / Real.cos x - B4 * x ^ 6 / Real.cos x ∧
      2 + 8 / 45 * x ^ 4 / Real.cos x - B4 * x ^ 6 / Real.cos x <
        (Real.sin x / x) ^ 2 + Real.tan x / x := by
  intro p hp x hx
  have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx
  have hfac : 0 < x ^ 6 / Real.cos x := div_pos (pow_pos hx.1 6) hcos
  have hphiB : 0 < phi4 B4 x := by
    rw [phi4_eq_sub_mul B4 hx.1.ne' hcos.ne']
    exact mul_pos (sub_pos.mpr (g4_lt_B4 hx)) hfac
  refine ⟨?_, zero_lt_phi4_iff.mp hphiB⟩
  have hmul : B4 * x ^ 6 / Real.cos x ≤ p * x ^ 6 / Real.cos x := by
    have : B4 * (x ^ 6 / Real.cos x) ≤ p * (x ^ 6 / Real.cos x) :=
      mul_le_mul_of_nonneg_right hp hfac.le
    linarith [show B4 * (x ^ 6 / Real.cos x) = B4 * x ^ 6 / Real.cos x by ring,
      show p * (x ^ 6 / Real.cos x) = p * x ^ 6 / Real.cos x by ring]
  linarith

/-- Boundary blowup remark (`arXiv.TeX:1986`): for every `p > A4`, `phi4 p x → +∞` as
`x → (π / 2)⁻`, so the finite right-endpoint condition for a minimax approximant fails. -/
theorem phi4_tendsto_atTop {p : ℝ} (hp : A4 < p) :
    Tendsto (phi4 p) (𝓝[<] (π / 2)) atTop := by
  have hpre : Tendsto (fun x : ℝ ↦ (p - g4 x) * x ^ 6) (𝓝[<] (π / 2))
      (𝓝 ((p - A4) * (π / 2) ^ 6)) := by
    refine (tendsto_const_nhds.sub g4_tendsto_nhdsLT_pi_div_two).mul ?_
    exact ((continuous_pow 6).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hcos_tend : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝 (Real.cos (π / 2))) :=
        (Real.continuous_cos.continuousAt (x := π / 2)).tendsto.mono_left nhdsWithin_le_nhds
      simpa [Real.cos_pi_div_two] using hc
    · filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with x hx
      exact cos_pos_of_Ioo hx
  have hinv : Tendsto (fun x : ℝ ↦ (Real.cos x)⁻¹) (𝓝[<] (π / 2)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hcos_tend
  have hprod : Tendsto (fun x : ℝ ↦ (p - g4 x) * x ^ 6 * (Real.cos x)⁻¹)
      (𝓝[<] (π / 2)) atTop :=
    hpre.pos_mul_atTop (mul_pos (sub_pos.mpr hp) (pow_pos (half_pos Real.pi_pos) 6)) hinv
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with x hx
  have hcos : Real.cos x ≠ 0 := (cos_pos_of_Ioo hx).ne'
  rw [phi4_eq_sub_mul p hx.1.ne' hcos]
  ring

/-- Boundary blowup for `p = B4`: `phi4 B4 x → +∞` as `x → (π / 2)⁻` (noting `0 < B4 - A4`). -/
theorem phi4_B4_tendsto_atTop : Tendsto (phi4 B4) (𝓝[<] (π / 2)) atTop :=
  phi4_tendsto_atTop A4_lt_B4

/-- Proposition 4: double inequality on `(0, π / 2)` with constants `A4` and `B4`, and
best-possible optimality characterization for both constants. -/
theorem proposition4 :
    (∀ x ∈ Set.Ioo 0 (π / 2),
      2 + (8 / 45 * x ^ 4 - B4 * x ^ 6) / Real.cos x <
        (Real.sin x / x) ^ 2 + Real.tan x / x ∧
      (Real.sin x / x) ^ 2 + Real.tan x / x <
        2 + (8 / 45 * x ^ 4 - A4 * x ^ 6) / Real.cos x) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        2 + (8 / 45 * x ^ 4 - p * x ^ 6) / Real.cos x ≤
          (Real.sin x / x) ^ 2 + Real.tan x / x) → B4 ≤ p) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        (Real.sin x / x) ^ 2 + Real.tan x / x ≤
          2 + (8 / 45 * x ^ 4 - p * x ^ 6) / Real.cos x) → p ≤ A4) := by
  refine ⟨fun x hx ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hi := statement4_i A4 ⟨A4_pos, le_rfl⟩ x hx
    have hiii := statement4_iii B4 le_rfl x hx
    simp only [sub_div]
    exact ⟨by linarith [hiii.2], by linarith [hi.1]⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hx_gt, hx_Ioo⟩ := Filter.Eventually.exists
      ((g4_tendsto_nhdsGT_zero.eventually (Ioi_mem_nhds hlt)).and
        (Ioo_mem_nhdsGT (half_pos Real.pi_pos)))
    have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx_Ioo
    have hphi : phi4 p x < 0 := by
      rw [phi4_eq_sub_mul p hx_Ioo.1.ne' hcos.ne']
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hx_gt) (div_pos (pow_pos hx_Ioo.1 6) hcos)
    have hlt_ineq := phi4_lt_zero_iff.mp hphi
    have hle_ineq := hp x hx_Ioo
    rw [sub_div] at hle_ineq
    linarith
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hx_lt, hx_Ioo⟩ := Filter.Eventually.exists
      ((g4_tendsto_nhdsLT_pi_div_two.eventually (Iio_mem_nhds hlt)).and
        (Ioo_mem_nhdsLT (half_pos Real.pi_pos)))
    have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx_Ioo
    have hphi : 0 < phi4 p x := by
      rw [phi4_eq_sub_mul p hx_Ioo.1.ne' hcos.ne']
      exact mul_pos (sub_pos.mpr hx_lt) (div_pos (pow_pos hx_Ioo.1 6) hcos)
    have hlt_ineq := zero_lt_phi4_iff.mp hphi
    have hle_ineq := hp x hx_Ioo
    rw [sub_div] at hle_ineq
    linarith

/-- Mortici's Theorem 4: for every `x ∈ (0, π / 2)`,
`2 + (8 / 45 * x ^ 4 - 4 / 105 * x ^ 6) / cos x < (sin x / x) ^ 2 + tan x / x <`
`2 + 8 / (45 * cos x) * x ^ 4`. -/
theorem theorem4_mortici :
    ∀ x ∈ Set.Ioo 0 (π / 2),
      2 + (8 / 45 * x ^ 4 - 4 / 105 * x ^ 6) / Real.cos x <
        (Real.sin x / x) ^ 2 + Real.tan x / x ∧
      (Real.sin x / x) ^ 2 + Real.tan x / x <
        2 + 8 / (45 * Real.cos x) * x ^ 4 := by
  intro x hx
  have hprop := proposition4.1 x hx
  have hcos : 0 < Real.cos x := cos_pos_of_Ioo hx
  have htail : 0 < A4 * x ^ 6 / Real.cos x := div_pos (mul_pos A4_pos (pow_pos hx.1 6)) hcos
  refine ⟨by simpa [B4_def] using hprop.1, ?_⟩
  have hru : 2 + (8 / 45 * x ^ 4 - A4 * x ^ 6) / Real.cos x <
      2 + 8 / (45 * Real.cos x) * x ^ 4 := by
    rw [sub_div]
    linarith [show 8 / 45 * x ^ 4 / Real.cos x = 8 / (45 * Real.cos x) * x ^ 4 by ring]
  exact hprop.2.trans hru

end

end Papers.arxiv_2404_05733
