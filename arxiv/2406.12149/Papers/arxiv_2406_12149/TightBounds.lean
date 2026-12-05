module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Wang, "Tight Streaming Lower Bounds
   for Deterministic Approximate Counting", arXiv:2406.12149, https://arxiv.org/abs/2406.12149,
   DOI: https://doi.org/10.1145/3821634. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12149.Defs

import Papers.arxiv_2406_12149.Algorithms
import Papers.arxiv_2406_12149.KCounterLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Approximate Counting Bounds in the Small-Width and Small-Error Regimes

Matching upper and lower bounds for deterministic read-once branching programs
(`PaperLib.Computability.ROBP`) solving `{0, 1}`-approximate counting in the small-width regime
and `k`-counter approximate counting in the small-error regime (`arXiv:2406.12149`, Sections 1
and 6):

1. **Tight small-width `{0, 1}`-approximate counting error**:
   `n / 2 - (√2 / 2) √(n w) ≤ minApproxCountError n w ≤ n / 2 - √(n w) / 20` for `1 ≤ n` and
   `3 ≤ w ≤ n / 10`.
2. **Tight small-error `k`-counter ROBP width**:
   `choose (n + k - 1 - ⌈6 √(n Δ)⌉) (k - 1) ≤ minApproxCountKWidth k n Δ ≤`
   `choose (n + k - 1 - ⌊√(n Δ) / 3⌋) (k - 1)` for `k ≥ 2`, `n ≥ 10 * k`, and
   `10 ≤ Δ ≤ n / (10 * k ^ 2)`, with `⌈6 √(n Δ)⌉ ≤ n`.
-/

public section

namespace Papers.arxiv_2406_12149

open PaperLib.Computability

/-! ### 1. Small-Width Tight Bounds -/

section SmallWidthTight

/-- Small-width upper bound on the minimal `{0, 1}`-approximate counting error: for `1 ≤ n`,
`3 ≤ w`, and `w ≤ n / 10`, `minApproxCountError n w ≤ n / 2 - √(n * w) / 20`. -/
theorem tight_smallWidth_error_le {n w : ℕ} (hn : 1 ≤ n) (hw : 3 ≤ w)
    (hwn : (w : ℝ) ≤ (n : ℝ) / 10) :
    minApproxCountError n w ≤ (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * w) / 20 := by
  obtain ⟨P, hPw, hP⟩ := exists_approxCount_smallWidth hn hw hwn
  exact minApproxCountError_le hPw hP

/-- Small-width lower bound on the minimal `{0, 1}`-approximate counting error: for `1 ≤ n` and
`1 ≤ w`, `n / 2 - (√2 / 2) * √(n * w) ≤ minApproxCountError n w`. -/
theorem tight_smallWidth_error_ge {n w : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) :
    (n : ℝ) / 2 - (Real.sqrt 2 / 2) * Real.sqrt ((n : ℝ) * w) ≤ minApproxCountError n w := by
  refine le_minApproxCountError_of_forall hw fun Δ P hΔ0 hPw hP ↦ ?_
  by_cases hΔ_half : Δ ≤ (n : ℝ) / 2
  · obtain ⟨hPK, _⟩ := hP.toKTwo
    have hΔn : Δ ≤ (n : ℝ) / (2 * (((2 : ℕ) : ℝ) - 1)) := by
      norm_num
      exact hΔ_half
    have hlb := kCounter_smallWidth_error_lb (k := 2) (n := n) (w := w) (Δ := Δ)
      le_rfl hn hw hΔ0 hΔn ((ROBP.mapOutput_width P _).le.trans hPw) hPK
    norm_num at hlb
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hlb
    linarith
  · have hnonneg : 0 ≤ (Real.sqrt 2 / 2) * Real.sqrt ((n : ℝ) * w) := by positivity
    linarith

/-- Tight small-width sandwich for the minimal `{0, 1}`-approximate counting error: for `1 ≤ n`,
`3 ≤ w`, and `w ≤ n / 10`,
`n / 2 - (√2 / 2) * √(n * w) ≤ minApproxCountError n w ≤ n / 2 - √(n * w) / 20`. -/
theorem tight_smallWidth_error {n w : ℕ} (hn : 1 ≤ n) (hw : 3 ≤ w)
    (hwn : (w : ℝ) ≤ (n : ℝ) / 10) :
    (n : ℝ) / 2 - (Real.sqrt 2 / 2) * Real.sqrt ((n : ℝ) * w) ≤ minApproxCountError n w ∧
      minApproxCountError n w ≤ (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * w) / 20 :=
  ⟨tight_smallWidth_error_ge hn (by omega), tight_smallWidth_error_le hn hw hwn⟩

/-- Asymptotic tight small-width bound: there exist constants
`c₁, c₂ > 0` such that for all `n ≥ 1` and `3 ≤ w ≤ n / 10`,
`n / 2 - c₁ * √(n * w) ≤ minApproxCountError n w ≤ n / 2 - c₂ * √(n * w)`. -/
theorem intro_thm_tight_small_w :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n w : ℕ, 1 ≤ n → 3 ≤ w → (w : ℝ) ≤ (n : ℝ) / 10 →
      (n : ℝ) / 2 - c₁ * Real.sqrt ((n : ℝ) * w) ≤ minApproxCountError n w ∧
        minApproxCountError n w ≤ (n : ℝ) / 2 - c₂ * Real.sqrt ((n : ℝ) * w) := by
  refine ⟨Real.sqrt 2 / 2, 1 / 20, by positivity, by norm_num, fun n w hn hw hwn ↦ ?_⟩
  have h := tight_smallWidth_error hn hw hwn
  refine ⟨h.1, ?_⟩
  linarith [h.2]

end SmallWidthTight

/-! ### 2. Small-Error Tight Bounds -/

section SmallErrorTight

/-- Small-error upper bound on the minimal `k`-counter ROBP width: for `2 ≤ k`, `10 * k ≤ n`,
`10 ≤ Δ`, and `Δ ≤ n / (10 * k ^ 2)`,
`minApproxCountKWidth k n Δ ≤ (n + k - 1 - ⌊(1 / 3 : ℝ) * √(n * Δ)⌋₊).choose (k - 1)` and
`⌊(1 / 3 : ℝ) * √(n * Δ)⌋₊ ≤ n`. -/
theorem tight_smallErr_width_le {k n : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    (hΔ_ge : 10 ≤ Δ) (hΔ_le : Δ ≤ (n : ℝ) / (10 * (k : ℝ) ^ 2)) :
    minApproxCountKWidth k n Δ ≤
        (n + k - 1 - Nat.floor ((1 / 3 : ℝ) * Real.sqrt ((n : ℝ) * Δ))).choose (k - 1) ∧
      Nat.floor ((1 / 3 : ℝ) * Real.sqrt ((n : ℝ) * Δ)) ≤ n := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hΔ_div10 : Δ ≤ (n : ℝ) / 10 := by
    refine hΔ_le.trans (div_le_div_of_nonneg_left hn_nonneg (by positivity) ?_)
    nlinarith
  obtain ⟨P, hP, hPw, hfl_le⟩ := exists_approxCountK_smallErr hk hn hΔ_ge hΔ_div10
  have hmin : minApproxCountKWidth k n Δ ≤ P.width := minApproxCountKWidth_le hP
  have hdiv_eq : (1 / 3 : ℝ) * Real.sqrt ((n : ℝ) * Δ) = Real.sqrt ((n : ℝ) * Δ) / 3 := by ring
  rw [hdiv_eq]
  exact ⟨hmin.trans hPw, hfl_le⟩

/-- Small-error lower bound on the minimal `k`-counter ROBP width: for `2 ≤ k`, `10 * k ≤ n`,
`10 ≤ Δ`, and `Δ ≤ n / (10 * k ^ 2)`,
`(n + k - 1 - ⌈6 * √(n * Δ)⌉₊).choose (k - 1) ≤ minApproxCountKWidth k n Δ` and
`⌈6 * √(n * Δ)⌉₊ ≤ n`. -/
theorem tight_smallErr_width_ge {k n : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    (hΔ_ge : 10 ≤ Δ) (hΔ_le : Δ ≤ (n : ℝ) / (10 * (k : ℝ) ^ 2)) :
    (n + k - 1 - Nat.ceil (6 * Real.sqrt ((n : ℝ) * Δ))).choose (k - 1) ≤
        minApproxCountKWidth k n Δ ∧
      Nat.ceil (6 * Real.sqrt ((n : ℝ) * Δ)) ≤ n := by
  have hΔ0 : 0 ≤ Δ := by linarith
  have hΔ1 : 1 ≤ Δ := by linarith
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h10k2_pos : (0 : ℝ) < 10 * (k : ℝ) ^ 2 := by positivity
  have h10k2Δ : 10 * (k : ℝ) ^ 2 * Δ ≤ (n : ℝ) := by
    have hmul := (le_div_iff₀ h10k2_pos).mp hΔ_le
    linarith
  have hceil_le_n : Nat.ceil (6 * Real.sqrt ((n : ℝ) * Δ)) ≤ n := by
    have hk2_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h40Δ : 40 * Δ ≤ (n : ℝ) := by nlinarith
    have hsq : (6 * Real.sqrt ((n : ℝ) * Δ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hle_real : 6 * Real.sqrt ((n : ℝ) * Δ) ≤ (n : ℝ) := by
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hn_nonneg] at hs
    exact Nat.ceil_le.mpr hle_real
  refine ⟨?_, hceil_le_n⟩
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hΔn : Δ ≤ (n : ℝ) / (10 * ((k : ℝ) - 1)) := by
    refine hΔ_le.trans (div_le_div_of_nonneg_left hn_nonneg (by positivity) ?_)
    nlinarith
  have h2k1Δ : 2 * ((k : ℝ) - 1) * Δ ≤ Real.sqrt ((n : ℝ) * Δ) := by
    have hsq : (2 * ((k : ℝ) - 1) * Δ) ^ 2 ≤ (n : ℝ) * Δ := by
      calc (2 * ((k : ℝ) - 1) * Δ) ^ 2
          = 4 * ((k : ℝ) - 1) ^ 2 * Δ ^ 2 := by ring
        _ ≤ 10 * (k : ℝ) ^ 2 * Δ * Δ := by nlinarith
        _ ≤ (n : ℝ) * Δ := mul_le_mul_of_nonneg_right h10k2Δ hΔ0
    exact Real.le_sqrt_of_sq_le hsq
  refine le_minApproxCountKWidth_of_forall hΔ0 fun P hP ↦ ?_
  obtain ⟨hm_lb, hm_ch⟩ := kCounter_smallErr_width_lb hk hn hΔ1 hΔn hP
  let m := kCounterThreshold k n P.width
  let C := Nat.ceil (6 * Real.sqrt ((n : ℝ) * Δ))
  have hC_ge : 6 * Real.sqrt ((n : ℝ) * Δ) ≤ (C : ℝ) := Nat.le_ceil _
  have hm_ge_real : (n : ℝ) - (C : ℝ) ≤ (m : ℝ) := by linarith
  have hnC_le_m : n - C ≤ m := by
    have hcast : ((n - C : ℕ) : ℝ) ≤ (m : ℝ) := by
      rwa [Nat.cast_sub hceil_le_n]
    exact_mod_cast hcast
  have htop_le : n + k - 1 - C ≤ m + k - 1 := by omega
  exact (Nat.choose_le_choose (k - 1) htop_le).trans hm_ch

/-- Tight small-error sandwich for the minimal `k`-counter ROBP width: for `2 ≤ k`, `10 * k ≤ n`,
`10 ≤ Δ`, and `Δ ≤ n / (10 * k ^ 2)`,
`(n + k - 1 - ⌈6 * √(n * Δ)⌉₊).choose (k - 1) ≤ minApproxCountKWidth k n Δ ≤`
`(n + k - 1 - ⌊(1 / 3 : ℝ) * √(n * Δ)⌋₊).choose (k - 1)` and `⌈6 * √(n * Δ)⌉₊ ≤ n`. -/
theorem tight_smallErr_width {k n : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    (hΔ_ge : 10 ≤ Δ) (hΔ_le : Δ ≤ (n : ℝ) / (10 * (k : ℝ) ^ 2)) :
    (n + k - 1 - Nat.ceil (6 * Real.sqrt ((n : ℝ) * Δ))).choose (k - 1) ≤
        minApproxCountKWidth k n Δ ∧
      minApproxCountKWidth k n Δ ≤
        (n + k - 1 - Nat.floor ((1 / 3 : ℝ) * Real.sqrt ((n : ℝ) * Δ))).choose (k - 1) ∧
      Nat.ceil (6 * Real.sqrt ((n : ℝ) * Δ)) ≤ n :=
  have hge := tight_smallErr_width_ge hk hn hΔ_ge hΔ_le
  have hle := tight_smallErr_width_le hk hn hΔ_ge hΔ_le
  ⟨hge.1, hle.1, hge.2⟩

/-- Asymptotic tight small-error bound: there exist
constants `0 < c₂ ≤ c₁` such that for all `k ≥ 2`, `n ≥ 10 * k`, and `10 ≤ Δ ≤ n / (10 * k ^ 2)`,
`(n + k - 1 - ⌈c₁ * √(n * Δ)⌉₊).choose (k - 1) ≤ minApproxCountKWidth k n Δ ≤`
`(n + k - 1 - ⌊c₂ * √(n * Δ)⌋₊).choose (k - 1)` and `⌈c₁ * √(n * Δ)⌉₊ ≤ n`. -/
theorem intro_thm_tight_small_err :
    ∃ c₁ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ c₁ ∧ ∀ (k n : ℕ) (Δ : ℝ),
      2 ≤ k → 10 * k ≤ n → 10 ≤ Δ → Δ ≤ (n : ℝ) / (10 * (k : ℝ) ^ 2) →
      (n + k - 1 - Nat.ceil (c₁ * Real.sqrt ((n : ℝ) * Δ))).choose (k - 1) ≤
          minApproxCountKWidth k n Δ ∧
        minApproxCountKWidth k n Δ ≤
          (n + k - 1 - Nat.floor (c₂ * Real.sqrt ((n : ℝ) * Δ))).choose (k - 1) ∧
        Nat.ceil (c₁ * Real.sqrt ((n : ℝ) * Δ)) ≤ n :=
  ⟨6, 1 / 3, by norm_num, by norm_num, fun _ _ _ hk hn hΔ_ge hΔ_le ↦
    tight_smallErr_width hk hn hΔ_ge hΔ_le⟩

end SmallErrorTight

end Papers.arxiv_2406_12149
