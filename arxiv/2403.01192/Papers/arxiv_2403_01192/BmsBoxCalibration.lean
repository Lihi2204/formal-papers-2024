module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v2), https://arxiv.org/abs/2403.01192v2. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01192.AccuracyMetrics
public import Papers.arxiv_2403_01192.BenchmarkSuite
public import Papers.arxiv_2403_01192.CompositeGrouping
public import Papers.arxiv_2403_01192.EndToEndAccuracy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Calibration and Concrete 16-D BMS Setup (`arXiv:2403.01192v2`)

Trigonometric and exponential Taylor bounds, Rastrigin calculus, the concrete 16-dimensional
shifted-permuted BMS instance (`bmsPerm`, `bmsShift`, `bmsRot`, `bmsLb`, `bmsUb`), additive
cancellation identities, and Stage 1 additive calibration for `Q1`.

## Main declarations

- **Trigonometric, exponential, and Rastrigin calculus**: `cos_le_deg4`, `sin_le_deg5`,
  `deg6_le_cos`, `deg7_le_sin`, `cos_le_deg8`, `cos_two_pi_sub_half`, `cos_two_pi_add_half`,
  `rastriginTerm_sq_sandwich`, `rastriginTermDeriv`, `rastriginTermDeriv_slope_bounds`,
  `rastriginTermDeriv_mono`, `rastriginTermDeriv_bounds_of_mem_Icc`, `rastriginTerm_bounds_inner`,
  `rastriginTerm_bounds_outer_neg`, `rastriginTerm_bounds_outer_pos`, `rotRastPair`,
  `rotRastLine_unimodal_sandwich`, `rotRastLine_strictMonoOn`, `rotRastLine_strictAntiOn`,
  `exp_ten_thousandth_lt`, `lt_log_of_exp_sum_lt`, `log_lt_of_lt_exp_sum`.
- **16-D concrete BMS setup**: `bmsPerm`, `bmsShift`, `bmsRot`, `bmsLb`, `bmsUb`, `bmsBox`,
  `bmsS1Star`, `bmsS2Star`, `bmsS3Star`, `bmsSepStar`, `bmsGroupStar`, `bmsAdj`,
  `nvgRun_bmsAdj_exact`, `mem_bmsSliceSet_quarter_iff`.
- **Additive cancellation and `Q1` Stage 1**: `additive_summand_csgBeta1_eq`,
  `additive_summand_prop1Extract_eq`, `additive_summand_msvdBeta2_eq`,
  `gsvdPred_add_indep_eq_of_inBounds`, `rgdInteractsOn_add_indep_eq_of_inBounds`,
  `bmsQ1_stage1_zero`.

## Source correspondence

Supports end-to-end verification of Algorithms 1–5 (`TAI_template.tex`, lines 502–781) on BMS
functions `f₁₂`–`f₁₅` (Section IV.A, Table II `\label{tab BMS}`, lines 887–964).

## Formalization Notes

None in this calibration module (uses `bmsF15Shifted` per `BenchmarkSuite.lean`).
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Trigonometric, Exponential, and Rastrigin Calculus -/

section TrigAndRastrigin

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hf' : ∀ x ≥ 0, 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hMono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hf y).differentiableAt.differentiableWithinAt)
    fun y hy ↦ by rw [interior_Ici] at hy; rw [(hf y).deriv]; exact hf' y (le_of_lt hy)
  exact h0 ▸ hMono (Set.mem_Ici.mpr le_rfl) hx hx

/-- Fourth-order upper bound `Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24` for all `x : ℝ`. -/
theorem cos_le_deg4 (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices hPos : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · exact hPos x hx
    · have h := hPos (-x) (neg_nonneg.mpr hx)
      rw [Real.cos_neg] at h
      convert h using 2 <;> ring
  intro t ht
  let f : ℝ → ℝ := fun u ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u
  let f' : ℝ → ℝ := fun u ↦ Real.sin u - (u - u ^ 3 / 6)
  have hf : ∀ u, HasDerivAt f (f' u) u := fun u ↦ by
    have h1 := ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 4 u).div_const 24)
    convert h1.sub (Real.hasDerivAt_cos u) using 1
    simp only [f', Nat.cast_ofNat]; ring
  have hnn := nonneg_of_hasDerivAt_nonneg hf (by norm_num [f])
    (fun u hu ↦ sub_nonneg.mpr (Real.sin_ge_sub_cube hu)) ht
  dsimp [f] at hnn; linarith

/-- Fifth-order upper bound `Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120` for `0 ≤ x`. -/
theorem sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun u ↦ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u
  let f' : ℝ → ℝ := fun u ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u
  have hf : ∀ u, HasDerivAt f (f' u) u := fun u ↦ by
    have h1 := ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 5 u).div_const 120)
    convert h1.sub (Real.hasDerivAt_sin u) using 1
    · rfl
    · dsimp only [f']; norm_num; ring
  have hnn := nonneg_of_hasDerivAt_nonneg hf (by norm_num [f])
    (fun u _ ↦ sub_nonneg.mpr (cos_le_deg4 u)) hx
  dsimp [f] at hnn; linarith

/-- Sixth-order lower bound `1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x` on `ℝ`. -/
theorem deg6_le_cos (x : ℝ) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices hPos : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t by
    rcases le_total 0 x with hx | hx
    · exact hPos x hx
    · have h := hPos (-x) (neg_nonneg.mpr hx)
      rw [Real.cos_neg] at h
      convert h using 2 <;> ring
  intro t ht
  let f : ℝ → ℝ := fun u ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
  let f' : ℝ → ℝ := fun u ↦ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u
  have hf : ∀ u, HasDerivAt f (f' u) u := fun u ↦ by
    have h1 := (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)
    convert (Real.hasDerivAt_cos u).sub h1 using 1
    simp only [f', Nat.cast_ofNat]; ring
  have hnn := nonneg_of_hasDerivAt_nonneg hf (by norm_num [f])
    (fun u hu ↦ sub_nonneg.mpr (sin_le_deg5 hu)) ht
  dsimp [f] at hnn; linarith

/-- Seventh-order lower bound `x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x` for
`0 ≤ x`. -/
theorem deg7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun u ↦ Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
  let f' : ℝ → ℝ := fun u ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
  have hf : ∀ u, HasDerivAt f (f' u) u := fun u ↦ by
    have h1 := (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 5 u).div_const 120)).sub ((hasDerivAt_pow 7 u).div_const 5040)
    convert (Real.hasDerivAt_sin u).sub h1 using 1
    · rfl
    · dsimp only [f']; norm_num; ring
  have hnn := nonneg_of_hasDerivAt_nonneg hf (by norm_num [f])
    (fun u _ ↦ sub_nonneg.mpr (deg6_le_cos u)) hx
  dsimp [f] at hnn; linarith

/-- Eighth-order upper bound
`Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320` on `ℝ`. -/
theorem cos_le_deg8 (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  suffices hPos : ∀ t : ℝ, 0 ≤ t →
      Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 by
    rcases le_total 0 x with hx | hx
    · exact hPos x hx
    · have h := hPos (-x) (neg_nonneg.mpr hx)
      rw [Real.cos_neg] at h
      convert h using 2 <;> ring
  intro t ht
  let f : ℝ → ℝ := fun u ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u
  let f' : ℝ → ℝ := fun u ↦ Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
  have hf : ∀ u, HasDerivAt f (f' u) u := fun u ↦ by
    have h1 := ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
      ((hasDerivAt_pow 8 u).div_const 40320)
    convert h1.sub (Real.hasDerivAt_cos u) using 1
    simp only [f', Nat.cast_ofNat]; ring
  have hnn := nonneg_of_hasDerivAt_nonneg hf (by norm_num [f])
    (fun u hu ↦ sub_nonneg.mpr (deg7_le_sin hu)) ht
  dsimp [f] at hnn; linarith

/-- Period-half cosine reflection `Real.cos (2 * π * u) = -Real.cos (2 * π * (u - 1 / 2))`. -/
theorem cos_two_pi_sub_half (u : ℝ) :
    Real.cos (2 * Real.pi * u) = -Real.cos (2 * Real.pi * (u - 1 / 2)) := by
  rw [show 2 * Real.pi * u = 2 * Real.pi * (u - 1 / 2) + Real.pi by ring, Real.cos_add_pi]

/-- Period-half cosine reflection `Real.cos (2 * π * u) = -Real.cos (2 * π * (u + 1 / 2))`. -/
theorem cos_two_pi_add_half (u : ℝ) :
    Real.cos (2 * Real.pi * u) = -Real.cos (2 * Real.pi * (u + 1 / 2)) := by
  rw [show 2 * Real.pi * (u + 1 / 2) = 2 * Real.pi * u + Real.pi by ring, Real.cos_add_pi]; ring

/-- Quadratic sandwich `81 * t ^ 2 ≤ rastriginTerm t ≤ (1 + 20 * π ^ 2) * t ^ 2` for `|t| ≤ 1 / 2`.
-/
theorem rastriginTerm_sq_sandwich {t : ℝ} (ht : |t| ≤ 1 / 2) :
    81 * t ^ 2 ≤ rastriginTerm t ∧ rastriginTerm t ≤ (1 + 20 * Real.pi ^ 2) * t ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hAbs : |2 * Real.pi * t| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
  have hCosLo := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * t)
  have hCosHi := Real.cos_le_one_sub_mul_cos_sq hAbs
  have hLo : 81 * t ^ 2 ≤ rastriginTerm t := by
    rw [rastriginTerm_def]
    have hPiSq : 2 / Real.pi ^ 2 * (2 * Real.pi * t) ^ 2 = 8 * t ^ 2 := by
      field_simp [hpi.ne']; ring
    linarith
  have hHi : rastriginTerm t ≤ (1 + 20 * Real.pi ^ 2) * t ^ 2 := by
    rw [rastriginTerm_def]; nlinarith
  exact ⟨hLo, hHi⟩

/-- Derivative of `rastriginTerm`: `2 * u + 20 * π * sin (2 * π * u)`. -/
noncomputable def rastriginTermDeriv (u : ℝ) : ℝ :=
  2 * u + 20 * Real.pi * Real.sin (2 * Real.pi * u)

theorem rastriginTermDeriv_def (u : ℝ) :
    rastriginTermDeriv u = 2 * u + 20 * Real.pi * Real.sin (2 * Real.pi * u) := by rfl

theorem rastriginTermDeriv_neg (u : ℝ) :
    rastriginTermDeriv (-u) = -rastriginTermDeriv u := by
  rw [rastriginTermDeriv_def, rastriginTermDeriv_def,
    show 2 * Real.pi * (-u) = -(2 * Real.pi * u) by ring, Real.sin_neg]; ring

private lemma hasDerivAt_rastriginTerm (u : ℝ) :
    HasDerivAt rastriginTerm (rastriginTermDeriv u) u := by
  have hMul : HasDerivAt (fun t ↦ 2 * Real.pi * t) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have hSin := (Real.hasDerivAt_cos (2 * Real.pi * u)).comp u hMul
  have hAll := ((hasDerivAt_pow 2 u).sub (hSin.const_mul 10)).add_const 10
  convert hAll using 1
  · ext t; simp [rastriginTerm_def]
  · simp [rastriginTermDeriv]; ring

private lemma hasDerivAt_rastriginTermDeriv (u : ℝ) :
    HasDerivAt rastriginTermDeriv (2 + 40 * Real.pi ^ 2 * Real.cos (2 * Real.pi * u)) u := by
  have hMul : HasDerivAt (fun t ↦ 2 * Real.pi * t) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have hCos := (Real.hasDerivAt_sin (2 * Real.pi * u)).comp u hMul
  have hAll := ((hasDerivAt_id u).const_mul 2).add (hCos.const_mul (20 * Real.pi))
  convert hAll using 1
  · ext t; simp [rastriginTermDeriv]
  · ring

/-- Slope bounds `2 * (u₂ - u₁) ≤ rastriginTermDeriv u₂ - rastriginTermDeriv u₁ ≤ 400 * (u₂ - u₁)`
for `u₁ ≤ u₂` in `[-1 / 4, 1 / 4]`. -/
theorem rastriginTermDeriv_slope_bounds {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4))
    (hu₂ : u₂ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) (hle : u₁ ≤ u₂) :
    2 * (u₂ - u₁) ≤ rastriginTermDeriv u₂ - rastriginTermDeriv u₁ ∧
      rastriginTermDeriv u₂ - rastriginTermDeriv u₁ ≤ 400 * (u₂ - u₁) := by
  have hCosBounds : ∀ u ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
      0 ≤ Real.cos (2 * Real.pi * u) ∧ Real.cos (2 * Real.pi * u) ≤ 1 := fun u hu ↦ by
    refine ⟨Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩, Real.cos_le_one _⟩
    · nlinarith [Real.pi_pos, hu.1]
    · nlinarith [Real.pi_pos, hu.2]
  have hPiLt : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hM2 : 40 * Real.pi ^ 2 ≤ 398 := by nlinarith [Real.pi_pos]
  have hId : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ y) 1 u := hasDerivAt_id
  have hLow : MonotoneOn (fun u ↦ rastriginTermDeriv u - 2 * u) (Set.Icc (-1 / 4 : ℝ) (1 / 4)) := by
    have hLowD : ∀ u, HasDerivAt (fun y ↦ rastriginTermDeriv y - 2 * y)
        (2 + 40 * Real.pi ^ 2 * Real.cos (2 * Real.pi * u) - 2) u := fun u ↦ by
      convert (hasDerivAt_rastriginTermDeriv u).sub ((hId u).const_mul 2) using 1; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u _ ↦ (hLowD u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hLowD u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hLowD u).deriv]; have hc := (hCosBounds u (interior_subset hu)).1
    nlinarith [sq_nonneg Real.pi]
  have hHigh : MonotoneOn (fun u ↦ 400 * u - rastriginTermDeriv u)
      (Set.Icc (-1 / 4 : ℝ) (1 / 4)) := by
    have hHighD : ∀ u, HasDerivAt (fun y ↦ 400 * y - rastriginTermDeriv y)
        (400 - (2 + 40 * Real.pi ^ 2 * Real.cos (2 * Real.pi * u))) u := fun u ↦ by
      convert ((hId u).const_mul 400).sub (hasDerivAt_rastriginTermDeriv u) using 1; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u _ ↦ (hHighD u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hHighD u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hHighD u).deriv]; have hc := (hCosBounds u (interior_subset hu)).2
    nlinarith [sq_nonneg Real.pi]
  have h1 := hLow hu₁ hu₂ hle
  have h2 := hHigh hu₁ hu₂ hle
  dsimp only at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `rastriginTermDeriv` on `[-1 / 4, 1 / 4]`. -/
theorem rastriginTermDeriv_mono : MonotoneOn rastriginTermDeriv (Set.Icc (-1 / 4 : ℝ) (1 / 4)) :=
  fun _ hu₁ _ hu₂ hle ↦ by linarith [(rastriginTermDeriv_slope_bounds hu₁ hu₂ hle).1]

private lemma rastriginTermDeriv_point_bounds_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 5) :
    let xLo := 2 * (31415 / 10000 : ℝ) * q
    let xHi := 2 * (31416 / 10000 : ℝ) * q
    2 * q + 20 * (31415 / 10000) * (xLo - xLo ^ 3 / 6) ≤ rastriginTermDeriv q ∧
      rastriginTermDeriv q ≤
        2 * q + 20 * (31416 / 10000) * (xHi - xHi ^ 3 / 6 + xHi ^ 5 / 120) := by
  intro xLo xHi
  have hPiLo : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hPiHi : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hxLo_nn : 0 ≤ xLo := by positivity
  have hxHi_le : xHi ≤ Real.pi / 2 := by dsimp [xHi]; linarith
  have hxPi_lo : xLo ≤ 2 * Real.pi * q := by dsimp [xLo]; nlinarith
  have hxPi_hi : 2 * Real.pi * q ≤ xHi := by dsimp [xHi]; nlinarith
  have hSinLo : xLo - xLo ^ 3 / 6 ≤ Real.sin (2 * Real.pi * q) := by
    have hs1 : xLo - xLo ^ 3 / 6 ≤ Real.sin xLo := Real.sin_ge_sub_cube hxLo_nn
    have hs2 : Real.sin xLo ≤ Real.sin (2 * Real.pi * q) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], hxPi_lo.trans (hxPi_hi.trans hxHi_le)⟩
        ⟨by linarith [Real.pi_pos, hxPi_lo], hxPi_hi.trans hxHi_le⟩ hxPi_lo
    exact hs1.trans hs2
  have hSinHi : Real.sin (2 * Real.pi * q) ≤ xHi - xHi ^ 3 / 6 + xHi ^ 5 / 120 := by
    have hs1 : Real.sin (2 * Real.pi * q) ≤ Real.sin xHi :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, hxPi_lo], hxPi_hi.trans hxHi_le⟩
        ⟨by linarith [Real.pi_pos, hxPi_lo, hxPi_hi], hxHi_le⟩ hxPi_hi
    exact hs1.trans (sin_le_deg5 (by positivity))
  have hS1_nn : 0 ≤ xLo - xLo ^ 3 / 6 := by
    have : xLo ^ 2 ≤ 6 := by dsimp [xLo]; nlinarith
    nlinarith
  have hS2_nn : 0 ≤ Real.sin (2 * Real.pi * q) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [hxPi_hi, hxHi_le, Real.pi_pos])
  rw [rastriginTermDeriv_def]
  constructor
  · have hm : 20 * (31415 / 10000 : ℝ) * (xLo - xLo ^ 3 / 6) ≤
        20 * Real.pi * Real.sin (2 * Real.pi * q) :=
      mul_le_mul (by linarith) hSinLo hS1_nn (by positivity)
    linarith
  · have hm : 20 * Real.pi * Real.sin (2 * Real.pi * q) ≤
        20 * (31416 / 10000 : ℝ) * (xHi - xHi ^ 3 / 6 + xHi ^ 5 / 120) :=
      mul_le_mul (by linarith) hSinHi hS2_nn (by positivity)
    linarith

/-- Explicit rational Taylor interval bounds for `rastriginTermDeriv u` when `u ∈ Set.Icc a b`
with `-1 / 5 ≤ a` and `b ≤ 1 / 5`. -/
theorem rastriginTermDeriv_bounds_of_mem_Icc {u a b : ℝ} (ha : -1 / 5 ≤ a) (hb : b ≤ 1 / 5)
    (hu : u ∈ Set.Icc a b) :
    (0 ≤ a →
      2 * a + 20 * (31415 / 10000) * ((2 * (31415 / 10000) * a) -
        (2 * (31415 / 10000) * a) ^ 3 / 6) ≤ rastriginTermDeriv u) ∧
    (a ≤ 0 →
      2 * a - 20 * (31416 / 10000) * ((2 * (31416 / 10000) * (-a)) -
        (2 * (31416 / 10000) * (-a)) ^ 3 / 6 + (2 * (31416 / 10000) * (-a)) ^ 5 / 120) ≤
        rastriginTermDeriv u) ∧
    (0 ≤ b →
      rastriginTermDeriv u ≤ 2 * b + 20 * (31416 / 10000) * ((2 * (31416 / 10000) * b) -
        (2 * (31416 / 10000) * b) ^ 3 / 6 + (2 * (31416 / 10000) * b) ^ 5 / 120)) ∧
    (b ≤ 0 →
      rastriginTermDeriv u ≤ 2 * b - 20 * (31415 / 10000) * ((2 * (31415 / 10000) * (-b)) -
        (2 * (31415 / 10000) * (-b)) ^ 3 / 6)) := by
  have haIcc : a ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith, by linarith [hu.1, hu.2]⟩
  have hbIcc : b ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hu.1, hu.2], by linarith⟩
  have huIcc : u ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hMonoL : rastriginTermDeriv a ≤ rastriginTermDeriv u :=
    rastriginTermDeriv_mono haIcc huIcc hu.1
  have hMonoR : rastriginTermDeriv u ≤ rastriginTermDeriv b :=
    rastriginTermDeriv_mono huIcc hbIcc hu.2
  refine ⟨fun ha0 ↦ ?_, fun ha0 ↦ ?_, fun hb0 ↦ ?_, fun hb0 ↦ ?_⟩
  · have hT := (rastriginTermDeriv_point_bounds_nonneg ha0 (by linarith [hu.1, hu.2])).1
    linarith
  · have hT := (rastriginTermDeriv_point_bounds_nonneg (q := -a) (by linarith) (by linarith)).2
    rw [rastriginTermDeriv_neg] at hT; linarith
  · have hT := (rastriginTermDeriv_point_bounds_nonneg hb0 hb).2
    linarith
  · have hT := (rastriginTermDeriv_point_bounds_nonneg
      (q := -b) (by linarith) (by linarith [hu.1, hu.2])).1
    rw [rastriginTermDeriv_neg] at hT; linarith

private lemma cos_two_pi_bounds_of_abs_le_quarter {u : ℝ} (hu : |u| ≤ 1 / 4) :
    let xLo := 2 * (31415 / 10000 : ℝ) * |u|
    let xHi := 2 * (31416 / 10000 : ℝ) * |u|
    1 - xHi ^ 2 / 2 + xHi ^ 4 / 24 - xHi ^ 6 / 720 ≤ Real.cos (2 * Real.pi * u) ∧
      Real.cos (2 * Real.pi * u) ≤
        1 - xLo ^ 2 / 2 + xLo ^ 4 / 24 - xLo ^ 6 / 720 + xLo ^ 8 / 40320 := by
  intro xLo xHi
  have hPiLo : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hPiHi : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hu_nn : 0 ≤ |u| := abs_nonneg u
  have hxHi_le : xHi ≤ Real.pi := by dsimp [xHi]; nlinarith
  have hCosAbs : Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * |u|) := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  have hCosLo : 1 - xHi ^ 2 / 2 + xHi ^ 4 / 24 - xHi ^ 6 / 720 ≤ Real.cos (2 * Real.pi * u) := by
    rw [hCosAbs]
    exact (deg6_le_cos xHi).trans (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hxHi_le
      (by dsimp [xHi]; nlinarith))
  have hCosHi : Real.cos (2 * Real.pi * u) ≤
      1 - xLo ^ 2 / 2 + xLo ^ 4 / 24 - xLo ^ 6 / 720 + xLo ^ 8 / 40320 := by
    rw [hCosAbs]
    exact (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [hu, Real.pi_pos]) (by dsimp [xLo]; nlinarith)).trans (cos_le_deg8 xLo)
  exact ⟨hCosLo, hCosHi⟩

/-- Sixth/eighth-order cosine bounds on `rastriginTerm u` for `|u| ≤ 1 / 4`. -/
theorem rastriginTerm_bounds_inner {u : ℝ} (hu : |u| ≤ 1 / 4) :
    let xLo := 2 * (31415 / 10000 : ℝ) * |u|
    let xHi := 2 * (31416 / 10000 : ℝ) * |u|
    u ^ 2 - 10 * (1 - xLo ^ 2 / 2 + xLo ^ 4 / 24 - xLo ^ 6 / 720 + xLo ^ 8 / 40320) + 10 ≤
        rastriginTerm u ∧
      rastriginTerm u ≤ u ^ 2 - 10 * (1 - xHi ^ 2 / 2 + xHi ^ 4 / 24 - xHi ^ 6 / 720) + 10 := by
  intro xLo xHi
  have hC := cos_two_pi_bounds_of_abs_le_quarter hu
  dsimp only [xLo, xHi] at hC ⊢
  rw [rastriginTerm_def]; exact ⟨by linarith [hC.2], by linarith [hC.1]⟩

/-- Reflected Taylor bounds on `rastriginTerm u` for `u ∈ [-3 / 4, -1 / 4]`. -/
theorem rastriginTerm_bounds_outer_neg {u : ℝ} (hu : u ∈ Set.Icc (-3 / 4 : ℝ) (-1 / 4)) :
    let v := u + 1 / 2
    let xLo := 2 * (31415 / 10000 : ℝ) * |v|
    let xHi := 2 * (31416 / 10000 : ℝ) * |v|
    u ^ 2 + 10 * (1 - xHi ^ 2 / 2 + xHi ^ 4 / 24 - xHi ^ 6 / 720) + 10 ≤ rastriginTerm u ∧
      rastriginTerm u ≤
        u ^ 2 + 10 * (1 - xLo ^ 2 / 2 + xLo ^ 4 / 24 - xLo ^ 6 / 720 + xLo ^ 8 / 40320) + 10 := by
  intro v xLo xHi
  have hv : |u + 1 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hC := cos_two_pi_bounds_of_abs_le_quarter hv
  dsimp only [v, xLo, xHi] at hC ⊢
  rw [rastriginTerm_def, cos_two_pi_add_half]
  exact ⟨by linarith [hC.1], by linarith [hC.2]⟩

/-- Reflected Taylor bounds on `rastriginTerm u` for `u ∈ [1 / 4, 3 / 4]`. -/
theorem rastriginTerm_bounds_outer_pos {u : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    let v := u - 1 / 2
    let xLo := 2 * (31415 / 10000 : ℝ) * |v|
    let xHi := 2 * (31416 / 10000 : ℝ) * |v|
    u ^ 2 + 10 * (1 - xHi ^ 2 / 2 + xHi ^ 4 / 24 - xHi ^ 6 / 720) + 10 ≤ rastriginTerm u ∧
      rastriginTerm u ≤
        u ^ 2 + 10 * (1 - xLo ^ 2 / 2 + xLo ^ 4 / 24 - xLo ^ 6 / 720 + xLo ^ 8 / 40320) + 10 := by
  intro v xLo xHi
  have hv : |u - 1 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hC := cos_two_pi_bounds_of_abs_le_quarter hv
  dsimp only [v, xLo, xHi] at hC ⊢
  rw [rastriginTerm_def, cos_two_pi_sub_half]
  exact ⟨by linarith [hC.1], by linarith [hC.2]⟩

/-- Orthogonal 2-D rotated Rastrigin pair evaluation under `givensRot 0 1`. -/
noncomputable def rotRastPair (z₀ z₁ : ℝ) : ℝ :=
  basisRotRastrigin (givensRot (0 : Fin 2) 1) ![z₀, z₁]

theorem rotRastPair_eq (z₀ z₁ : ℝ) :
    rotRastPair z₀ z₁ =
      rastriginTerm ((3 / 5) * z₀ - (4 / 5) * z₁) +
        rastriginTerm ((4 / 5) * z₀ + (3 / 5) * z₁) := by
  have hm0 : (givensRot (0 : Fin 2) 1).mulVec ![z₀, z₁] 0 = (3 / 5) * z₀ - (4 / 5) * z₁ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, givensRot_apply]; ring
  have hm1 : (givensRot (0 : Fin 2) 1).mulVec ![z₀, z₁] 1 = (4 / 5) * z₀ + (3 / 5) * z₁ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, givensRot_apply]
  rw [rotRastPair, basisRotRastrigin_def, basisRastrigin_def, Fin.sum_univ_two, hm0, hm1]

private lemma hasDerivAt_rotRastLine (a₀ b₀ a₁ b₁ t : ℝ) :
    HasDerivAt (fun u ↦ rastriginTerm (a₀ * u + b₀) + rastriginTerm (a₁ * u + b₁))
      (a₀ * rastriginTermDeriv (a₀ * t + b₀) + a₁ * rastriginTermDeriv (a₁ * t + b₁)) t := by
  have hId : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
  have hAff₀ : HasDerivAt (fun u ↦ a₀ * u + b₀) a₀ t := by
    convert (hId.const_mul a₀).add_const b₀ using 1; ring
  have hAff₁ : HasDerivAt (fun u ↦ a₁ * u + b₁) a₁ t := by
    convert (hId.const_mul a₁).add_const b₁ using 1; ring
  have hAdd := ((hasDerivAt_rastriginTerm (a₀ * t + b₀)).comp t hAff₀).add
    ((hasDerivAt_rastriginTerm (a₁ * t + b₁)).comp t hAff₁)
  have hF : (rastriginTerm ∘ fun u ↦ a₀ * u + b₀) +
      (rastriginTerm ∘ fun u ↦ a₁ * u + b₁) =
      fun u ↦ rastriginTerm (a₀ * u + b₀) + rastriginTerm (a₁ * u + b₁) := rfl
  have hF' : rastriginTermDeriv (a₀ * t + b₀) * a₀ +
      rastriginTermDeriv (a₁ * t + b₁) * a₁ =
      a₀ * rastriginTermDeriv (a₀ * t + b₀) + a₁ * rastriginTermDeriv (a₁ * t + b₁) := by ring
  exact hF' ▸ hF ▸ hAdd

/-- General 1-D orthogonal two-term Rastrigin slice: `φ t = r(a₀ t + b₀) + r(a₁ t + b₁)` with
`a₀² + a₁² = 1` mapping `[lo, hi]` into `[-1/4, 1/4]²` achieves strict unimodality, unique
critical point `tstar ∈ (lo, hi)`, and quadratic sandwich `(t - tstar)^2 ≤ φ t - φ tstar ≤ 200 *
(t - tstar)^2`. -/
theorem rotRastLine_unimodal_sandwich {lo hi a₀ b₀ a₁ b₁ : ℝ} (hlh : lo < hi)
    (horth : a₀ ^ 2 + a₁ ^ 2 = 1)
    (hMap₀ : ∀ t ∈ Set.Icc lo hi, a₀ * t + b₀ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4))
    (hMap₁ : ∀ t ∈ Set.Icc lo hi, a₁ * t + b₁ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4))
    (φ' : ℝ → ℝ) (hφ' : ∀ t, φ' t = a₀ * rastriginTermDeriv (a₀ * t + b₀) +
      a₁ * rastriginTermDeriv (a₁ * t + b₁))
    (hSignLo : φ' lo < 0) (hSignHi : 0 < φ' hi) :
    let φ : ℝ → ℝ := fun t ↦ rastriginTerm (a₀ * t + b₀) + rastriginTerm (a₁ * t + b₁)
    ∃ tstar ∈ Set.Ioo lo hi, φ' tstar = 0 ∧
      (∀ t ∈ Set.Icc lo hi, (t - tstar) ^ 2 ≤ φ t - φ tstar ∧
        φ t - φ tstar ≤ 200 * (t - tstar) ^ 2) ∧
      GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -φ t) lo hi tstar := by
  intro φ
  have hDeriv : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦
    (hφ' t).symm ▸ hasDerivAt_rotRastLine a₀ b₀ a₁ b₁ t
  have hSlope : ∀ {s t}, s ∈ Set.Icc lo hi → t ∈ Set.Icc lo hi → s ≤ t →
      2 * (t - s) ≤ φ' t - φ' s ∧ φ' t - φ' s ≤ 400 * (t - s) := by
    intro s t hs ht hst
    have hTerm : ∀ (a b : ℝ) (hM : ∀ u ∈ Set.Icc lo hi, a * u + b ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)),
        2 * a ^ 2 * (t - s) ≤ a * (rastriginTermDeriv (a * t + b) - rastriginTermDeriv (a * s + b))
        ∧ a * (rastriginTermDeriv (a * t + b) - rastriginTermDeriv (a * s + b)) ≤
          400 * a ^ 2 * (t - s) := by
      intro a b hM
      rcases le_total 0 a with ha | ha
      · have hB := rastriginTermDeriv_slope_bounds (hM s hs) (hM t ht) (by nlinarith)
        rw [show a * t + b - (a * s + b) = a * (t - s) by ring] at hB
        exact ⟨by nlinarith [hB.1], by nlinarith [hB.2]⟩
      · have hB := rastriginTermDeriv_slope_bounds (hM t ht) (hM s hs) (by nlinarith)
        rw [show a * s + b - (a * t + b) = (-a) * (t - s) by ring] at hB
        exact ⟨by nlinarith [hB.1], by nlinarith [hB.2]⟩
    have h0 := hTerm a₀ b₀ hMap₀
    have h1 := hTerm a₁ b₁ hMap₁
    rw [hφ' t, hφ' s, show a₀ * rastriginTermDeriv (a₀ * t + b₀) +
        a₁ * rastriginTermDeriv (a₁ * t + b₁) -
        (a₀ * rastriginTermDeriv (a₀ * s + b₀) + a₁ * rastriginTermDeriv (a₁ * s + b₁)) =
        a₀ * (rastriginTermDeriv (a₀ * t + b₀) - rastriginTermDeriv (a₀ * s + b₀)) +
        a₁ * (rastriginTermDeriv (a₁ * t + b₁) - rastriginTermDeriv (a₁ * s + b₁)) by ring]
    constructor
    · calc 2 * (t - s) = 2 * a₀ ^ 2 * (t - s) + 2 * a₁ ^ 2 * (t - s) := by
            rw [← add_mul, ← mul_add, horth, mul_one]
        _ ≤ _ := add_le_add h0.1 h1.1
    · calc _ ≤ 400 * a₀ ^ 2 * (t - s) + 400 * a₁ ^ 2 * (t - s) := add_le_add h0.2 h1.2
        _ = 400 * (t - s) := by rw [← add_mul, ← mul_add, horth, mul_one]
  have hContDeriv : Continuous rastriginTermDeriv :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_rastriginTermDeriv t).continuousAt
  have hContφ' : Continuous φ' := by
    have hEq : φ' = fun t ↦ a₀ * rastriginTermDeriv (a₀ * t + b₀) +
        a₁ * rastriginTermDeriv (a₁ * t + b₁) := funext hφ'
    rw [hEq]
    exact (continuous_const.mul (hContDeriv.comp (by fun_prop))).add
      (continuous_const.mul (hContDeriv.comp (by fun_prop)))
  have hMemZero : (0 : ℝ) ∈ Set.Icc (φ' lo) (φ' hi) := ⟨hSignLo.le, hSignHi.le⟩
  obtain ⟨tstar, htMem, htZero⟩ := intermediate_value_Icc hlh.le hContφ'.continuousOn hMemZero
  have htIoo : tstar ∈ Set.Ioo lo hi := by
    refine ⟨lt_of_le_of_ne htMem.1 fun h ↦ ?_, lt_of_le_of_ne htMem.2 fun h ↦ ?_⟩
    · rw [h, htZero] at hSignLo; exact lt_irrefl 0 hSignLo
    · rw [← h, htZero] at hSignHi; exact lt_irrefl 0 hSignHi
  have hId : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id
  have hSq : ∀ t, HasDerivAt (fun u ↦ (u - tstar) ^ 2) (2 * (t - tstar)) t := fun t ↦ by
    convert ((hId t).sub_const tstar).pow 2 using 1; norm_num
  have h200 : ∀ t, HasDerivAt (fun u ↦ 200 * (u - tstar) ^ 2) (400 * (t - tstar)) t := fun t ↦ by
    convert (hSq t).const_mul 200 using 1; ring
  have hSand : ∀ t ∈ Set.Icc lo hi,
      (t - tstar) ^ 2 ≤ φ t - φ tstar ∧ φ t - φ tstar ≤ 200 * (t - tstar) ^ 2 := by
    have hLowLeft : MonotoneOn (fun t ↦ (t - tstar) ^ 2 - φ t) (Set.Icc lo tstar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc lo tstar)
        (fun t _ ↦ ((hSq t).sub (hDeriv t)).continuousAt.continuousWithinAt)
        (fun t _ ↦ ((hSq t).sub (hDeriv t)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc lo hi :=
        ⟨(interior_subset ht).1, (interior_subset ht).2.trans htMem.2⟩
      have hDf : HasDerivAt (fun u ↦ (u - tstar) ^ 2 - φ u) (2 * (t - tstar) - φ' t) t :=
        (hSq t).sub (hDeriv t)
      rw [hDf.deriv]
      linarith [(hSlope htIcc htMem (interior_subset ht).2).1, htZero]
    have hLowRight : MonotoneOn (fun t ↦ φ t - (t - tstar) ^ 2) (Set.Icc tstar hi) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc tstar hi)
        (fun t _ ↦ ((hDeriv t).sub (hSq t)).continuousAt.continuousWithinAt)
        (fun t _ ↦ ((hDeriv t).sub (hSq t)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc lo hi :=
        ⟨htMem.1.trans (interior_subset ht).1, (interior_subset ht).2⟩
      have hDf : HasDerivAt (fun u ↦ φ u - (u - tstar) ^ 2) (φ' t - 2 * (t - tstar)) t :=
        (hDeriv t).sub (hSq t)
      rw [hDf.deriv]
      linarith [(hSlope htMem htIcc (interior_subset ht).1).1, htZero]
    have hHiLeft : MonotoneOn (fun t ↦ φ t - 200 * (t - tstar) ^ 2) (Set.Icc lo tstar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc lo tstar)
        (fun t _ ↦ ((hDeriv t).sub (h200 t)).continuousAt.continuousWithinAt)
        (fun t _ ↦ ((hDeriv t).sub (h200 t)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc lo hi :=
        ⟨(interior_subset ht).1, (interior_subset ht).2.trans htMem.2⟩
      have hDf : HasDerivAt (fun u ↦ φ u - 200 * (u - tstar) ^ 2)
          (φ' t - 400 * (t - tstar)) t := (hDeriv t).sub (h200 t)
      rw [hDf.deriv]
      linarith [(hSlope htIcc htMem (interior_subset ht).2).2, htZero]
    have hHiRight : MonotoneOn (fun t ↦ 200 * (t - tstar) ^ 2 - φ t) (Set.Icc tstar hi) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc tstar hi)
        (fun t _ ↦ ((h200 t).sub (hDeriv t)).continuousAt.continuousWithinAt)
        (fun t _ ↦ ((h200 t).sub (hDeriv t)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc lo hi :=
        ⟨htMem.1.trans (interior_subset ht).1, (interior_subset ht).2⟩
      have hDf : HasDerivAt (fun u ↦ 200 * (u - tstar) ^ 2 - φ u)
          (400 * (t - tstar) - φ' t) t := (h200 t).sub (hDeriv t)
      rw [hDf.deriv]
      linarith [(hSlope htMem htIcc (interior_subset ht).1).2, htZero]
    intro t ht
    rcases le_total tstar t with hle | hle
    · have h1 := hLowRight ⟨le_rfl, htMem.2⟩ ⟨hle, ht.2⟩ hle
      have h2 := hHiRight ⟨le_rfl, htMem.2⟩ ⟨hle, ht.2⟩ hle
      dsimp only at h1 h2; norm_num at h1 h2
      exact ⟨by linarith, by linarith⟩
    · have h1 := hLowLeft ⟨ht.1, hle⟩ ⟨htMem.1, le_rfl⟩ hle
      have h2 := hHiLeft ⟨ht.1, hle⟩ ⟨htMem.1, le_rfl⟩ hle
      dsimp only at h1 h2; norm_num at h1 h2
      exact ⟨by linarith, by linarith⟩
  have hUni : GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -φ t) lo hi tstar := by
    have hAntiL : StrictAntiOn φ (Set.Icc lo tstar) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc lo tstar)
        (fun t _ ↦ (hDeriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have htIcc : t ∈ Set.Icc lo hi := ⟨ht.1.le, ht.2.le.trans htMem.2⟩
      rw [(hDeriv t).deriv]
      linarith [(hSlope htIcc htMem ht.2.le).1, htZero, ht.2]
    have hMonoR : StrictMonoOn φ (Set.Icc tstar hi) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc tstar hi)
        (fun t _ ↦ (hDeriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have htIcc : t ∈ Set.Icc lo hi := ⟨htMem.1.trans ht.1.le, ht.2.le⟩
      rw [(hDeriv t).deriv]
      linarith [(hSlope htMem htIcc ht.1.le).1, htZero, ht.1]
    exact ⟨htMem, fun x hx y hy hxy ↦ by dsimp only; linarith [hAntiL hx hy hxy],
      fun x hx y hy hxy ↦ by dsimp only; linarith [hMonoR hx hy hxy]⟩
  exact ⟨tstar, htIoo, htZero, hSand, hUni⟩

/-- Strict monotonicity of `t ↦ r(a₀ t + b₀) + r(a₁ t + b₁)` on `[lo, hi]` from positive
derivative on `Set.Icc lo hi`. -/
theorem rotRastLine_strictMonoOn {lo hi a₀ b₀ a₁ b₁ : ℝ}
    (hPos : ∀ t ∈ Set.Icc lo hi,
      0 < a₀ * rastriginTermDeriv (a₀ * t + b₀) + a₁ * rastriginTermDeriv (a₁ * t + b₁)) :
    StrictMonoOn (fun t ↦ rastriginTerm (a₀ * t + b₀) + rastriginTerm (a₁ * t + b₁))
      (Set.Icc lo hi) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc lo hi)
    (fun t _ ↦ (hasDerivAt_rotRastLine a₀ b₀ a₁ b₁ t).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [(hasDerivAt_rotRastLine a₀ b₀ a₁ b₁ t).deriv]
  exact hPos t (interior_subset ht)

/-- Strict anti-monotonicity of `t ↦ r(a₀ t + b₀) + r(a₁ t + b₁)` on `[lo, hi]` from negative
derivative on `Set.Icc lo hi`. -/
theorem rotRastLine_strictAntiOn {lo hi a₀ b₀ a₁ b₁ : ℝ}
    (hNeg : ∀ t ∈ Set.Icc lo hi,
      a₀ * rastriginTermDeriv (a₀ * t + b₀) + a₁ * rastriginTermDeriv (a₁ * t + b₁) < 0) :
    StrictAntiOn (fun t ↦ rastriginTerm (a₀ * t + b₀) + rastriginTerm (a₁ * t + b₁))
      (Set.Icc lo hi) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc lo hi)
    (fun t _ ↦ (hasDerivAt_rotRastLine a₀ b₀ a₁ b₁ t).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [(hasDerivAt_rotRastLine a₀ b₀ a₁ b₁ t).deriv]
  exact hNeg t (interior_subset ht)

/-- Exponential bound `Real.exp (1 / 10000) < 10002 / 10000`. -/
theorem exp_ten_thousandth_lt : Real.exp (1 / 10000 : ℝ) < 10002 / 10000 := by
  have hB := Real.exp_bound (show |(1 / 10000 : ℝ)| ≤ 1 by norm_num) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat, pow_two] at hB
  norm_num at hB; linarith [(abs_le.mp hB).2]

/-- Reusable 6-term `Real.exp_bound` helper for `a < Real.log r`. -/
theorem lt_log_of_exp_sum_lt {a r : ℝ} (ha : |a| ≤ 1)
    (hSum : ∑ m ∈ Finset.range 6, a ^ m / (m.factorial : ℝ) + |a| ^ 6 * (7 / 4320) < r) :
    a < Real.log r := by
  have hB := Real.exp_bound ha (n := 6) (by norm_num)
  norm_num at hB
  have hExp : Real.exp a < r := by linarith [(abs_le.mp hB).2]
  rw [← Real.log_exp a]
  exact Real.log_lt_log (Real.exp_pos a) hExp

/-- Reusable 6-term `Real.exp_bound` helper for `Real.log r < b`. -/
theorem log_lt_of_lt_exp_sum {b r : ℝ} (hr : 0 < r) (hb : |b| ≤ 1)
    (hSum : r < ∑ m ∈ Finset.range 6, b ^ m / (m.factorial : ℝ) - |b| ^ 6 * (7 / 4320)) :
    Real.log r < b := by
  have hB := Real.exp_bound hb (n := 6) (by norm_num)
  norm_num at hB
  have hExp : r < Real.exp b := by linarith [(abs_le.mp hB).1]
  rw [← Real.log_exp b]
  exact Real.log_lt_log hr hExp

end TrigAndRastrigin

/-! ### 2. Concrete 16-D Shifted-Permuted BMS Setup and Stage Equivalence -/

section ConcreteBmsSetup

/-- Concrete non-trivial permutation `(5 * k + 3) mod 16` of `Fin 16`, interleaving `Q0`, `Q1`,
`Q2`, `Q3` across indices `0..15`. -/
def bmsPerm : Equiv.Perm (Fin 16) where
  toFun k := ⟨(5 * k.1 + 3) % 16, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(13 * (i.1 + 13)) % 16, Nat.mod_lt _ (by decide)⟩
  left_inv k := by fin_cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem bmsPerm_apply (k : Fin 16) :
    bmsPerm k = ⟨(5 * k.1 + 3) % 16, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-- Concrete non-constant interior shift vector `o : Fin 16 → ℝ` taking `17/16` on even indices
and `69/64` on odd indices inside `[1, 39/32]`. -/
noncomputable def bmsShift : Fin 16 → ℝ := fun i ↦ if i.1 % 2 = 0 then 17 / 16 else 69 / 64

theorem bmsShift_def :
    bmsShift = fun i : Fin 16 ↦ if i.1 % 2 = 0 then (17 / 16 : ℝ) else 69 / 64 := by
  rfl

@[simp, grind =] theorem bmsShift_apply (i : Fin 16) :
    bmsShift i = if i.1 % 2 = 0 then (17 / 16 : ℝ) else 69 / 64 := by
  rfl

/-- Constant Givens rotation family `fun _ ↦ givensRot 0 1` for 2-D `Q0` blocks. -/
noncomputable def bmsRot : Fin ((16 / 4) / 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ givensRot 0 1

theorem bmsRot_apply (k : Fin ((16 / 4) / 2)) : bmsRot k = givensRot 0 1 := by rfl

theorem bmsRot_mem_orthogonalGroup (k : Fin ((16 / 4) / 2)) :
    bmsRot k ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  givensRot_mem_orthogonalGroup (by decide)

/-- Box lower bound `1` on `Fin 16`. -/
noncomputable def bmsLb : Fin 16 → ℝ := fun _ ↦ 1
theorem bmsLb_def : bmsLb = fun _ : Fin 16 ↦ (1 : ℝ) := by rfl
@[simp, grind =] theorem bmsLb_apply (i : Fin 16) : bmsLb i = 1 := by rfl

/-- Asymmetric interior box upper bound `39 / 32` on `Fin 16`. -/
noncomputable def bmsUb : Fin 16 → ℝ := fun _ ↦ 39 / 32
theorem bmsUb_def : bmsUb = fun _ : Fin 16 ↦ (39 / 32 : ℝ) := by rfl
@[simp, grind =] theorem bmsUb_apply (i : Fin 16) : bmsUb i = 39 / 32 := by rfl

/-- Search domain `boxDomain bmsLb bmsUb = [1, 39/32]¹⁶`. -/
noncomputable def bmsBox : Set (Fin 16 → ℝ) := boxDomain bmsLb bmsUb

theorem bmsBox_eq_boxDomain : bmsBox = boxDomain bmsLb bmsUb := by rfl

@[simp, grind =] theorem mem_bmsBox_iff {x : Fin 16 → ℝ} :
    x ∈ bmsBox ↔ ∀ i : Fin 16, 1 ≤ x i ∧ x i ≤ 39 / 32 := by
  rw [bmsBox_eq_boxDomain, mem_boxDomain_iff]; simp

theorem bmsShift_mem_bmsBox : bmsShift ∈ bmsBox :=
  mem_bmsBox_iff.mpr fun i ↦ by dsimp [bmsShift]; split_ifs <;> norm_num

/-- Exact ground-truth additively separable coordinate finset `s1* = {1, 6, 7, 12}` (`Q1`). -/
def bmsS1Star : Finset (Fin 16) := {1, 6, 7, 12}

/-- Exact ground-truth multiplicatively separable coordinate finset `s2* = {0, 5, 10, 11}` (`Q2`).
-/
def bmsS2Star : Finset (Fin 16) := {0, 5, 10, 11}

/-- Exact ground-truth compositely separable coordinate finset `s3* = {4, 9, 14, 15}` (`Q3`). -/
def bmsS3Star : Finset (Fin 16) := {4, 9, 14, 15}

/-- Exact union `bmsS1Star ∪ bmsS2Star ∪ bmsS3Star` of all 12 ground-truth separable variables. -/
def bmsSepStar : Finset (Fin 16) := bmsS1Star ∪ bmsS2Star ∪ bmsS3Star

theorem bmsS1Star_def : bmsS1Star = {1, 6, 7, 12} := by rfl
theorem bmsS2Star_def : bmsS2Star = {0, 5, 10, 11} := by rfl
theorem bmsS3Star_def : bmsS3Star = {4, 9, 14, 15} := by rfl
theorem bmsSepStar_def : bmsSepStar = bmsS1Star ∪ bmsS2Star ∪ bmsS3Star := by rfl

/-- Exact ground-truth non-separable groups `![{3, 8}, {2, 13}]` matching `bmsSliceFinset
bmsPerm (k.1 * 2) 2`. -/
def bmsGroupStar : Fin 2 → Finset (Fin 16) := ![({3, 8} : Finset (Fin 16)), {2, 13}]

theorem bmsGroupStar_def : bmsGroupStar = ![({3, 8} : Finset (Fin 16)), {2, 13}] := by rfl

theorem bmsGroupStar_eq_bmsSliceFinset (k : Fin 2) :
    bmsGroupStar k = bmsSliceFinset bmsPerm (k.1 * 2) 2 (bmsBlock_le_D (D := 16) (m := 2) k) := by
  fin_cases k <;>
    · ext i
      dsimp only [bmsGroupStar]
      rw [mem_bmsSliceFinset_iff, mem_bmsSliceSet_iff]
      fin_cases i <;> decide

theorem bmsSepStar_nonempty : bmsSepStar.Nonempty := ⟨1, by decide⟩

theorem bmsGroupStar_nonempty (k : Fin 2) : (bmsGroupStar k).Nonempty := by
  fin_cases k <;> decide

theorem bmsGroupStar_pairwise_disjoint :
    Pairwise fun a b : Fin 2 ↦ Disjoint (bmsGroupStar a) (bmsGroupStar b) := by
  intro a b hab; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- Symmetric adjacency relation on `V = {2, 3, 8, 13}` pairing `{3, 8}` and `{2, 13}`. -/
def bmsAdj (a b : Fin 16) : Bool :=
  decide ((a = 3 ∧ b = 8) ∨ (a = 8 ∧ b = 3) ∨ (a = 2 ∧ b = 13) ∨ (a = 13 ∧ b = 2))

theorem bmsAdj_def (a b : Fin 16) :
    bmsAdj a b =
      decide ((a = 3 ∧ b = 8) ∨ (a = 8 ∧ b = 3) ∨ (a = 2 ∧ b = 13) ∨ (a = 13 ∧ b = 2)) := by
  rfl

theorem bmsAdj_symm (a b : Fin 16) : bmsAdj a b = bmsAdj b a := by
  dsimp [bmsAdj]; grind

theorem nvgRun_bmsAdj_exact :
    nvgRun bmsAdj [2, 3, 8, 13] = [({3, 8} : Finset (Fin 16)), {2, 13}] := by
  rw [nvgRun_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  have h1 : rgdFindGroups (nvgSetInteracts bmsAdj 3) [({2} : Finset (Fin 16))] = [] := by
    rw [rgdFindGroups_singleton, rgdGroupUnion_cons, rgdGroupUnion_nil, Finset.union_empty]
    have hF : nvgSetInteracts bmsAdj 3 ({2} : Finset (Fin 16)) = false := by
      rw [nvgSetInteracts_def]; decide
    rw [hF]; rfl
  have h1s : nvgStep [({2} : Finset (Fin 16))] [] 3 = [({2} : Finset (Fin 16)), {3}] := by
    rw [nvgStep_eq_merge, rgdGroupUnion_nil]; decide
  have h2 : rgdFindGroups (nvgSetInteracts bmsAdj 8) [({2} : Finset (Fin 16)), {3}] = [{3}] := by
    rw [rgdFindGroups_cons₂, rgdGroupUnion_cons, rgdGroupUnion_cons, rgdGroupUnion_nil,
      Finset.union_empty]
    have hT : nvgSetInteracts bmsAdj 8 ({2} ∪ {3} : Finset (Fin 16)) = true := by
      rw [nvgSetInteracts_def]; decide
    rw [hT]; simp only [↓reduceIte]
    change rgdFindGroups (nvgSetInteracts bmsAdj 8) [{2}] ++
        rgdFindGroups (nvgSetInteracts bmsAdj 8) [{3}] = [{3}]
    rw [rgdFindGroups_singleton, rgdFindGroups_singleton, rgdGroupUnion_cons, rgdGroupUnion_nil,
      Finset.union_empty, rgdGroupUnion_cons, rgdGroupUnion_nil, Finset.union_empty]
    have hF2 : nvgSetInteracts bmsAdj 8 ({2} : Finset (Fin 16)) = false := by
      rw [nvgSetInteracts_def]; decide
    have hT3 : nvgSetInteracts bmsAdj 8 ({3} : Finset (Fin 16)) = true := by
      rw [nvgSetInteracts_def]; decide
    rw [hF2, hT3]; rfl
  have h2s : nvgStep [({2} : Finset (Fin 16)), {3}] [{3}] 8 = [{2}, {3, 8}] := by
    rw [nvgStep_eq_merge, rgdGroupUnion_cons, rgdGroupUnion_nil, Finset.union_empty]; decide
  have h3 :
      rgdFindGroups (nvgSetInteracts bmsAdj 13) [({2} : Finset (Fin 16)), {3, 8}] = [{2}] := by
    rw [rgdFindGroups_cons₂, rgdGroupUnion_cons, rgdGroupUnion_cons, rgdGroupUnion_nil,
      Finset.union_empty]
    have hT : nvgSetInteracts bmsAdj 13 ({2} ∪ {3, 8} : Finset (Fin 16)) = true := by
      rw [nvgSetInteracts_def]; decide
    rw [hT]; simp only [↓reduceIte]
    change rgdFindGroups (nvgSetInteracts bmsAdj 13) [{2}] ++
        rgdFindGroups (nvgSetInteracts bmsAdj 13) [{3, 8}] = [{2}]
    rw [rgdFindGroups_singleton, rgdFindGroups_singleton, rgdGroupUnion_cons, rgdGroupUnion_nil,
      Finset.union_empty, rgdGroupUnion_cons, rgdGroupUnion_nil, Finset.union_empty]
    have hT2 : nvgSetInteracts bmsAdj 13 ({2} : Finset (Fin 16)) = true := by
      rw [nvgSetInteracts_def]; decide
    have hF38 : nvgSetInteracts bmsAdj 13 ({3, 8} : Finset (Fin 16)) = false := by
      rw [nvgSetInteracts_def]; decide
    rw [hT2, hF38]; rfl
  have h3s : nvgStep [({2} : Finset (Fin 16)), {3, 8}] [{2}] 13 = [{3, 8}, {2, 13}] := by
    rw [nvgStep_eq_merge, rgdGroupUnion_cons, rgdGroupUnion_nil, Finset.union_empty]; decide
  rw [h1, h1s, h2, h2s, h3, h3s]

/-! #### Additive-Summand Cancellation Identities -/

theorem additive_summand_csgBeta1_eq {D : ℕ} {f g R : (Fin D → ℝ) → ℝ}
    {lb ub : Fin D → ℝ} {i : Fin D} (hf : ∀ x, f x = g x + R x)
    (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R) :
    csgBeta1 f lb ub i = csgBeta1 g lb ub i := by
  have h1 : R (csgProbeUL lb ub i) = R lb :=
    dependsOnlyOn_iff.mp hR fun j hj ↦ by simp [show j ≠ i from hj]
  have h2 : R (csgProbeLU lb ub i) = R ub :=
    dependsOnlyOn_iff.mp hR fun j hj ↦ by simp [show j ≠ i from hj]
  rw [csgBeta1_def, csgBeta1_def, csgDelta1_def, csgDelta1_def, csgDelta2_def, csgDelta2_def,
    hf (csgProbeUL lb ub i), hf lb, hf ub, hf (csgProbeLU lb ub i), h1, h2]
  ring_nf

theorem additive_summand_prop1Extract_eq {D : ℕ} {f g R : (Fin D → ℝ) → ℝ} {i : Fin D}
    (hf : ∀ x, f x = g x + R x) (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R) (x : Fin D → ℝ) :
    prop1Extract f i x = prop1Extract g i x := by
  have h1 : R (coordReplace x i (x i / 2)) = R x :=
    dependsOnlyOn_iff.mp hR fun j hj ↦ coordReplace_ne x _ hj
  rw [prop1Extract_def, prop1Extract_def, hf x, hf (coordReplace x i (x i / 2)), h1]; ring

theorem additive_summand_msvdBeta2_eq {D : ℕ} {f g R : (Fin D → ℝ) → ℝ}
    {lb ub : Fin D → ℝ} {i : Fin D} (hf : ∀ x, f x = g x + R x)
    (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R) :
    msvdBeta2 f lb ub i = msvdBeta2 g lb ub i := by
  have hEq := fun x ↦ additive_summand_prop1Extract_eq hf hR x
  rw [msvdBeta2_def, msvdBeta2_def, msvdDelta1_def, msvdDelta1_def, msvdDelta2_def, msvdDelta2_def,
    hEq lb, hEq (csgProbeUL lb ub i), hEq (csgProbeLU lb ub i), hEq ub]

/-- Single-step additive invariance of `gsvdPred` when both initial probes stay in bounds and yield
nonzero differences on `g`. -/
theorem gsvdPred_add_indep_eq_of_inBounds {D : ℕ} {f g R : (Fin D → ℝ) → ℝ}
    {lb ub : Fin D → ℝ} {cArc : Fin D → Fin D → ℝ} {δ : ℝ} {S : Finset (Fin D)} {i : Fin D}
    (hf : ∀ x, f x = g x + R x) (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R)
    (hLeft : lb i ≤ cArc i i - δ) (hRight : cArc i i + δ ≤ ub i)
    (hdl : let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
      g (coordReplace base i (base i - δ)) - g base ≠ 0)
    (hdr : let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
      g (coordReplace base i (base i + δ)) - g base ≠ 0) :
    let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
    gsvdPred f lb ub cArc δ S i =
      decide (g (coordReplace base i (base i - δ)) - g base > 0 ∧
        g (coordReplace base i (base i + δ)) - g base > 0) := by
  intro base
  have hEqDiff : ∀ t, f (coordReplace base i t) - f base = g (coordReplace base i t) - g base :=
    fun t ↦ by
      have hRt : R (coordReplace base i t) = R base :=
        dependsOnlyOn_iff.mp hR fun j hj ↦ coordReplace_ne base _ hj
      rw [hf, hf, hRt]; ring
  rw [gsvdPred_eq_decide_of_inBounds hLeft hRight
    (by dsimp only; rw [hEqDiff]; exact hdl) (by dsimp only; rw [hEqDiff]; exact hdr)]
  change decide (f (coordReplace base i (base i - δ)) - f base > 0 ∧
      f (coordReplace base i (base i + δ)) - f base > 0) =
    decide (g (coordReplace base i (base i - δ)) - g base > 0 ∧
      g (coordReplace base i (base i + δ)) - g base > 0)
  rw [hEqDiff, hEqDiff]

/-- Single-step additive invariance of `rgdInteractsOn` when both initial probes stay in bounds and
yield nonzero differences on `g`. -/
theorem rgdInteractsOn_add_indep_eq_of_inBounds {D : ℕ} {f g R : (Fin D → ℝ) → ℝ}
    {lb ub : Fin D → ℝ} {cArc : Fin D → Fin D → ℝ} {δ : ℝ} {i : Fin D} {U : Finset (Fin D)}
    (hf : ∀ x, f x = g x + R x) (hR : DependsOnlyOn ({i}ᶜ : Set (Fin D)) R)
    (hiU : i ∉ U) (hLeft : lb i ≤ cArc i i - δ) (hRight : cArc i i + δ ≤ ub i)
    (hdl : let base := coordSplice (U : Set (Fin D)) (cArc i) ub
      g (coordReplace base i (base i - δ)) - g base ≠ 0)
    (hdr : let base := coordSplice (U : Set (Fin D)) (cArc i) ub
      g (coordReplace base i (base i + δ)) - g base ≠ 0) :
    let base := coordSplice (U : Set (Fin D)) (cArc i) ub
    rgdInteractsOn f lb ub cArc δ i U =
      decide (g (coordReplace base i (base i - δ)) - g base < 0 ∨
        g (coordReplace base i (base i + δ)) - g base < 0) := by
  intro base
  have hEqDiff : ∀ t, f (coordReplace base i t) - f base = g (coordReplace base i t) - g base :=
    fun t ↦ by
      have hRt : R (coordReplace base i t) = R base :=
        dependsOnlyOn_iff.mp hR fun j hj ↦ coordReplace_ne base _ hj
      rw [hf, hf, hRt]; ring
  rw [rgdInteractsOn_eq_decide_of_inBounds hiU hLeft hRight
    (by dsimp only; rw [hEqDiff]; exact hdl) (by dsimp only; rw [hEqDiff]; exact hdr)]
  change decide (f (coordReplace base i (base i - δ)) - f base < 0 ∨
      f (coordReplace base i (base i + δ)) - f base < 0) =
    decide (g (coordReplace base i (base i - δ)) - g base < 0 ∨
      g (coordReplace base i (base i + δ)) - g base < 0)
  rw [hEqDiff, hEqDiff]

/-- In `Fin 16` under `bmsPerm`, each of `bmsS1Star`, `bmsS2Star`, `bmsS3Star`, `{3, 8}`, `{13, 2}`
agrees with the slice sets `Q1`, `Q2`, `Q3`, block `0`, block `1`. -/
theorem mem_bmsSliceSet_quarter_iff (i : Fin 16) :
    (i ∈ bmsSliceSet bmsPerm 4 4 (by decide) ↔ i ∈ bmsS1Star) ∧
      (i ∈ bmsSliceSet bmsPerm 8 4 (by decide) ↔ i ∈ bmsS2Star) ∧
      (i ∈ bmsSliceSet bmsPerm 12 4 (by decide) ↔ i ∈ bmsS3Star) ∧
      (i ∈ bmsSliceSet bmsPerm 0 2 (by decide) ↔ i = 3 ∨ i = 8) ∧
      (i ∈ bmsSliceSet bmsPerm 2 2 (by decide) ↔ i = 13 ∨ i = 2) := by
  simp only [mem_bmsSliceSet_iff, bmsS1Star, bmsS2Star, bmsS3Star]
  fin_cases i <;> decide

/-- Stage 1 exact vanishing `csgBeta1 = 0` on `Q1` (`i ∈ bmsS1Star`) for any additive coordinate
sum `q1 x = ∑ j : Fin 4, term (vecSlice (shiftedPermVec bmsPerm bmsShift x) 4 4 _ j)`. -/
theorem bmsQ1_stage1_zero {term : ℝ → ℝ} {i : Fin 16} (hi : i ∈ bmsS1Star) :
    csgBeta1 (fun x ↦ ∑ j : Fin 4,
      term (vecSlice (shiftedPermVec bmsPerm bmsShift x) 4 4 (by decide) j))
      bmsLb bmsUb i = 0 := by
  have hiS : i ∈ bmsSliceSet bmsPerm 4 4 (by decide) := (mem_bmsSliceSet_quarter_iff i).1.mpr hi
  have hiB := (mem_bmsSliceSet_iff bmsPerm 4 4 (by decide) i).mp hiS
  let k : Fin 4 := ⟨(bmsPerm.symm i).1 - 4, by omega⟩
  have hkIdx : bmsSliceIdx bmsPerm 4 4 (by decide) k = i := by
    apply bmsPerm.symm.injective
    simp only [bmsSliceIdx_apply, Equiv.symm_apply_apply]
    exact Fin.ext (by dsimp [k]; omega)
  have hkInj : ∀ j : Fin 4, j ≠ k → bmsSliceIdx bmsPerm 4 4 (by decide) j ≠ i := fun j hj heq ↦
    hj (bmsSliceIdx_injective bmsPerm 4 4 (by decide) (heq.trans hkIdx.symm))
  refine csgBeta1_eq_zero_of_additivelySeparable (g := fun t ↦ term (t - bmsShift i))
    (R := fun x ↦ ∑ j ∈ Finset.univ.erase k,
      term (vecSlice (shiftedPermVec bmsPerm bmsShift x) 4 4 (by decide) j))
    (fun x ↦ ?_) (dependsOnlyOn_iff.mpr fun x y hxy ↦ Finset.sum_congr rfl fun j hj ↦ ?_)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1; simp only [vecSlice_apply, shiftedPermVec_apply]
    rw [← bmsSliceIdx_apply bmsPerm 4 4 (by decide) k, hkIdx]
  · simp only [vecSlice_apply, shiftedPermVec_apply]
    rw [← bmsSliceIdx_apply bmsPerm 4 4 (by decide) j,
      hxy _ (hkInj j (Finset.ne_of_mem_erase hj))]

end ConcreteBmsSetup

end Papers.arxiv_2403_01192
