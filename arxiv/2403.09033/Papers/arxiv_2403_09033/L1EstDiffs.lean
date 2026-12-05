module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.L1EstAux
import CslibFrontier.Probability.IID
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Differences for the Smooth-Ramp Sample-Split `ℓ₁` Estimator

This module establishes the uniform coordinate sensitivity `2000 * k^(1/25) / M` of `l1SplitTotal`
across all four `M`-sample blocks `(x₁, y₁, x₂, y₂)` for Section 3.4 of Trinh and Yu
(`arXiv:2403.09033`).
-/

open scoped BigOperators
open Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

private lemma l1EffSum_pos {M : ℕ} {b : ℝ} (hb : 0 < b) (r₁ s₁ : ℕ) :
    0 < l1EffSum M b r₁ s₁ :=
  by rw [l1EffSum_eq]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

private lemma l1Width_pos {M : ℕ} {b logk : ℝ} (hM : 1 ≤ M) (hb : 0 < b) (hlog : 0 < logk)
    (r₁ s₁ : ℕ) : 0 < l1Width M b logk r₁ s₁ := by
  rw [l1Width_eq]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hS := l1EffSum_pos (M := M) hb r₁ s₁
  positivity

private lemma l1Width_le_six_mul_l1EffSum {M : ℕ} {b logk : ℝ}
    (hM : 1 ≤ M) (hb : 0 < b) (hlog : 0 < logk)
    (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * logk) (r₁ s₁ : ℕ) :
    l1Width M b logk r₁ s₁ ≤ 6 * l1EffSum M b r₁ s₁ := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set S := l1EffSum M b r₁ s₁
  have hSpos : 0 < S := l1EffSum_pos hb r₁ s₁
  have hMS : (2 : ℝ) ^ (17 : ℕ) * logk ≤ (M : ℝ) * S := by
    have hge : b / 16 ≤ S := by dsimp only [S]; rw [l1EffSum_eq]; exact le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left hge hMpos.le
    calc (2 : ℝ) ^ (17 : ℕ) * logk = ((2 : ℝ) ^ (21 : ℕ) * logk) / 16 := by norm_num; ring
      _ = (M : ℝ) * (b / 16) := by rw [← hMb]; ring
      _ ≤ (M : ℝ) * S := hmul
  rw [l1Width_eq]
  change 2048 * Real.sqrt (S * logk / (M : ℝ)) ≤ 6 * S
  have hsq : (2048 * Real.sqrt (S * logk / (M : ℝ))) ^ 2 ≤ (6 * S) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : (2048 : ℝ) ^ 2 * (S * logk / (M : ℝ)) ≤ 32 * S ^ 2 := by
      rw [show (2048 : ℝ) ^ 2 * (S * logk / (M : ℝ)) =
        (32 * S) * (((2 : ℝ) ^ (17 : ℕ) * logk) / (M : ℝ)) by norm_num; ring]
      have hdiv : ((2 : ℝ) ^ (17 : ℕ) * logk) / (M : ℝ) ≤ S := (div_le_iff₀ hMpos).mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 32 * S)]
    nlinarith [sq_nonneg S]
  nlinarith [Real.sqrt_nonneg (S * logk / (M : ℝ))]

private lemma l1Width_le_b_of_effSum_le {M : ℕ} {b logk : ℝ}
    (hM : 1 ≤ M) (hb : 0 < b) (hlog : 0 < logk)
    (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * logk) {r₁ s₁ : ℕ}
    (hS : l1EffSum M b r₁ s₁ ≤ b / 4) :
    l1Width M b logk r₁ s₁ ≤ b := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hSpos : 0 < l1EffSum M b r₁ s₁ := l1EffSum_pos hb r₁ s₁
  rw [l1Width_eq]
  have hsq : (2048 * Real.sqrt (l1EffSum M b r₁ s₁ * logk / (M : ℝ))) ^ 2 ≤ b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hdiv : logk / (M : ℝ) = b / (2 : ℝ) ^ (21 : ℕ) := by
      field_simp [hMpos.ne']; linarith
    rw [mul_div_assoc, hdiv]
    have hmul : l1EffSum M b r₁ s₁ * (b / (2 : ℝ) ^ (21 : ℕ)) ≤
      (b / 4) * (b / (2 : ℝ) ^ (21 : ℕ)) :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    calc (2048 : ℝ) ^ 2 * (l1EffSum M b r₁ s₁ * (b / (2 : ℝ) ^ (21 : ℕ)))
        ≤ (2048 : ℝ) ^ 2 * ((b / 4) * (b / (2 : ℝ) ^ (21 : ℕ))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (1 / 2 : ℝ) * b ^ 2 := by norm_num; ring
      _ ≤ b ^ 2 := by nlinarith [sq_nonneg b]
  nlinarith [Real.sqrt_nonneg (l1EffSum M b r₁ s₁ * logk / (M : ℝ))]

private lemma abs_l1Width_sub_le {M : ℕ} {b logk : ℝ}
    (hM : 1 ≤ M) (hb : 0 < b) (hlog : 0 < logk)
    (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * logk)
    {r₁ s₁ r₁' s₁' : ℕ} (hstep : |((r₁' : ℝ) + (s₁' : ℝ)) - ((r₁ : ℝ) + (s₁ : ℝ))| ≤ 1) :
    |l1EffSum M b r₁' s₁' - l1EffSum M b r₁ s₁| ≤ 1 / (M : ℝ) ∧
    |l1Width M b logk r₁' s₁' - l1Width M b logk r₁ s₁| ≤ 6 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set S₁ := l1EffSum M b r₁ s₁
  set S₂ := l1EffSum M b r₁' s₁'
  have hdS : |S₂ - S₁| ≤ 1 / (M : ℝ) := by
    have hmax : ∀ c x y : ℝ, |max c x - max c y| ≤ |x - y| := fun c x y => by
      rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
      · rw [max_eq_right hx, max_eq_right hy]
      · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    dsimp only [S₂, S₁]; rw [l1EffSum_eq, l1EffSum_eq]; refine (hmax (b / 16) _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hMpos]
    exact div_le_div_of_nonneg_right hstep hMpos.le
  refine ⟨hdS, ?_⟩
  set Smin := min S₁ S₂
  have hSmin_pos : 0 < Smin := lt_min (l1EffSum_pos hb r₁ s₁) (l1EffSum_pos hb r₁' s₁')
  have hSmin_ge : b / 16 ≤ Smin :=
    le_min (by dsimp only [S₁]; rw [l1EffSum_eq]; exact le_max_left _ _)
      (by dsimp only [S₂]; rw [l1EffSum_eq]; exact le_max_left _ _)
  have hsqrt_diff : ∀ {x y : ℝ}, 0 < x → 0 < y →
      |Real.sqrt x - Real.sqrt y| ≤ |x - y| / Real.sqrt (min x y) := fun {x y} hx hy => by
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    have hmul : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
      have : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
      have : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy.le
      nlinarith
    have habs : |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) = |x - y| := by
      rw [← abs_of_pos (by linarith : 0 < Real.sqrt x + Real.sqrt y), ← abs_mul, hmul]
    have hsum_ge : Real.sqrt (min x y) ≤ Real.sqrt x + Real.sqrt y :=
      (Real.sqrt_le_sqrt (min_le_left x y)).trans (by linarith)
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (lt_min hx hy))]
    calc |Real.sqrt x - Real.sqrt y| * Real.sqrt (min x y)
        ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
          mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      _ = |x - y| := habs
  have hS1pos : 0 < S₁ := l1EffSum_pos hb r₁ s₁
  have hS2pos : 0 < S₂ := l1EffSum_pos hb r₁' s₁'
  rw [l1Width_eq, l1Width_eq]
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2048)]
  have hmin_eq : min (S₂ * logk / (M : ℝ)) (S₁ * logk / (M : ℝ)) = Smin * logk / (M : ℝ) := by
    dsimp only [Smin]
    rw [min_comm]
    rcases le_total S₁ S₂ with hle | hle
    · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle hlog.le) hMpos.le)]
    · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle hlog.le) hMpos.le)]
  have hsd := hsqrt_diff (x := S₂ * logk / (M : ℝ)) (y := S₁ * logk / (M : ℝ))
    (by positivity) (by positivity)
  rw [hmin_eq, ← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hlog, abs_of_pos hMpos] at hsd
  have hratio : 2048 * (logk / (M : ℝ)) / Real.sqrt (Smin * logk / (M : ℝ)) ≤ 6 := by
    have hsq : (2048 * (logk / (M : ℝ)) / Real.sqrt (Smin * logk / (M : ℝ))) ^ 2 ≤ 6 ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hrew : (2048 : ℝ) ^ 2 * (logk / (M : ℝ)) ^ 2 / (Smin * logk / (M : ℝ)) =
          (2048 : ℝ) ^ 2 * logk / ((M : ℝ) * Smin) := by
        field_simp [hMpos.ne', hlog.ne', hSmin_pos.ne']
      rw [hrew, div_le_iff₀ (by positivity)]
      have hMS : (2 : ℝ) ^ (17 : ℕ) * logk ≤ (M : ℝ) * Smin := by
        calc (2 : ℝ) ^ (17 : ℕ) * logk = (M : ℝ) * (b / 16) := by
              rw [show (M : ℝ) * (b / 16) = ((M : ℝ) * b) / 16 by ring, hMb]; norm_num; ring
          _ ≤ (M : ℝ) * Smin := mul_le_mul_of_nonneg_left hSmin_ge hMpos.le
      nlinarith [show (2048 : ℝ) ^ 2 ≤ 36 * (2 : ℝ) ^ (17 : ℕ) by norm_num]
    nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2048) (div_nonneg hlog.le hMpos.le))
      (Real.sqrt_nonneg (Smin * logk / (M : ℝ)))]
  calc 2048 * |Real.sqrt (S₂ * logk / (M : ℝ)) - Real.sqrt (S₁ * logk / (M : ℝ))|
      ≤ 2048 * (|S₂ - S₁| * logk / (M : ℝ) / Real.sqrt (Smin * logk / (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hsd (by norm_num)
    _ = (2048 * (logk / (M : ℝ)) / Real.sqrt (Smin * logk / (M : ℝ))) * |S₂ - S₁| := by ring
    _ ≤ 6 * (1 / (M : ℝ)) := mul_le_mul hratio hdS (abs_nonneg _) (by norm_num)
    _ = 6 / (M : ℝ) := by ring

private lemma l1_step_ratios {M : ℕ} {b logk : ℝ}
    (hM : 100 ≤ M) (hb : 0 < b) (hlog : 1600 ≤ logk)
    (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * logk)
    {r₁ s₁ r₁' s₁' : ℕ} (hstep : |((r₁' : ℝ) + (s₁' : ℝ)) - ((r₁ : ℝ) + (s₁ : ℝ))| ≤ 1) :
    max (l1EffSum M b r₁ s₁) (l1EffSum M b r₁' s₁') ≤
      (1001 / 1000 : ℝ) * min (l1EffSum M b r₁ s₁) (l1EffSum M b r₁' s₁') ∧
    max (l1Width M b logk r₁ s₁) (l1Width M b logk r₁' s₁') ≤
      (1001 / 1000 : ℝ) * min (l1Width M b logk r₁ s₁) (l1Width M b logk r₁' s₁') ∧
    (1000 : ℝ) ≤ (M : ℝ) * min (l1Width M b logk r₁ s₁) (l1Width M b logk r₁' s₁') := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < logk := by linarith
  obtain ⟨hdS, hdW⟩ := abs_l1Width_sub_le (by omega) hb hlog_pos hMb hstep
  set S₁ := l1EffSum M b r₁ s₁
  set S₂ := l1EffSum M b r₁' s₁'
  set W₁ := l1Width M b logk r₁ s₁
  set W₂ := l1Width M b logk r₁' s₁'
  have hMSmin : (2 : ℝ) ^ (17 : ℕ) * logk ≤ (M : ℝ) * min S₁ S₂ := by
    have hge : b / 16 ≤ min S₁ S₂ := by
      dsimp only [S₁, S₂]; rw [l1EffSum_eq,
        l1EffSum_eq]; exact le_min (le_max_left _ _) (le_max_left _ _)
    calc (2 : ℝ) ^ (17 : ℕ) * logk = (M : ℝ) * (b / 16) := by
          rw [show (M : ℝ) * (b / 16) = ((M : ℝ) * b) / 16 by ring, hMb]; norm_num; ring
      _ ≤ (M : ℝ) * min S₁ S₂ := mul_le_mul_of_nonneg_left hge hMpos.le
  have hSmin_ge : 1000 / (M : ℝ) ≤ min S₁ S₂ := by
    rw [div_le_iff₀ hMpos]; nlinarith
  have hSmax : max S₁ S₂ ≤ (1001 / 1000 : ℝ) * min S₁ S₂ := by
    have hdiff : max S₁ S₂ - min S₁ S₂ = |S₂ - S₁| := by
      rcases le_total S₁ S₂ with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
    have : 1 / (M : ℝ) ≤ (1 / 1000 : ℝ) * min S₁ S₂ := by
      rw [div_le_iff₀ hMpos]; linarith [(div_le_iff₀ hMpos).mp hSmin_ge]
    linarith
  have hMWmin : (100000 : ℝ) ≤ (M : ℝ) * min W₁ W₂ := by
    have hW_ge : ∀ u v : ℕ, (100000 : ℝ) ≤ (M : ℝ) * l1Width M b logk u v := fun u v => by
      have hSpos : 0 < l1EffSum M b u v := l1EffSum_pos hb u v
      rw [l1Width_eq]
      have hMS : (2 : ℝ) ^ (17 : ℕ) * logk ≤ (M : ℝ) * l1EffSum M b u v := by
        have hge : b / 16 ≤ l1EffSum M b u v := by rw [l1EffSum_eq]; exact le_max_left _ _
        calc (2 : ℝ) ^ (17 : ℕ) * logk = (M : ℝ) * (b / 16) := by
              rw [show (M : ℝ) * (b / 16) = ((M : ℝ) * b) / 16 by ring, hMb]; norm_num; ring
          _ ≤ (M : ℝ) * l1EffSum M b u v := mul_le_mul_of_nonneg_left hge hMpos.le
      have hprod : (2 : ℝ) ^ (17 : ℕ) * logk ^ 2 ≤
        (M : ℝ) ^ 2 * (l1EffSum M b u v * logk / (M : ℝ)) := by
        have : (M : ℝ) ^ 2 * (l1EffSum M b u v * logk / (M : ℝ)) =
          ((M : ℝ) * l1EffSum M b u v) * logk := by
          field_simp [hMpos.ne']
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_right hMS hlog_pos.le]
      have hsq : (100000 : ℝ) ^ 2 ≤
        ((M : ℝ) * (2048 * Real.sqrt (l1EffSum M b u v * logk / (M : ℝ)))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have h1 : (100000 : ℝ) ^ 2 ≤ (2048 : ℝ) ^ 2 * ((2 : ℝ) ^ (17 : ℕ) * logk ^ 2) := by
          have : (1600 : ℝ) ^ 2 ≤ logk ^ 2 := by nlinarith
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (2048 : ℝ) ^ 2)]
      nlinarith [mul_nonneg hMpos.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2048)
        (Real.sqrt_nonneg (l1EffSum M b u v * logk / (M : ℝ))))]
    have hmin_ge := le_min (hW_ge r₁ s₁) (hW_ge r₁' s₁')
    rwa [← mul_min_of_nonneg _ _ hMpos.le] at hmin_ge
  have hWmax : max W₁ W₂ ≤ (1001 / 1000 : ℝ) * min W₁ W₂ := by
    have hdiff : max W₁ W₂ - min W₁ W₂ = |W₂ - W₁| := by
      rcases le_total W₁ W₂ with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
    have : 6 / (M : ℝ) ≤ (1 / 1000 : ℝ) * min W₁ W₂ := by
      rw [div_le_iff₀ hMpos]; linarith
    linarith
  exact ⟨hSmax, hWmax, by linarith⟩

private lemma abs_l1SplitSym_step_first {k M L r₁ s₁ r₁' s₁' r₂ s₂ A B : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (hL1 : 1 ≤ L) (h4L : 4 * L ≤ M)
    (hlog : 1600 ≤ Real.log (k : ℝ)) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hb : 0 < b) (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * Real.log (k : ℝ))
    (hstep_sum : |((r₁' : ℝ) + (s₁' : ℝ)) - ((r₁ : ℝ) + (s₁ : ℝ))| ≤ 1)
    (hstep_diff : abs (|(r₁' : ℝ) - (s₁' : ℝ)| - |(r₁ : ℝ) - (s₁ : ℝ)|) ≤ 1)
    (hAB_eq : |(A : ℝ) - (B : ℝ)| = |(r₂ : ℝ) - (s₂ : ℝ)|) :
    |l1SplitSym M L b (Real.log (k : ℝ)) r₁' s₁' r₂ s₂ A B -
      l1SplitSym M L b (Real.log (k : ℝ)) r₁ s₁ r₂ s₂ A B| ≤
      1000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hk_pow_le : (k : ℝ) ^ (3 / 100 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
  have hk1_le : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
  set logk := Real.log (k : ℝ)
  set emp := |(A : ℝ) - (B : ℝ)| / (M : ℝ)
  set wL := l1WeightLight M b r₁ s₁
  set wL' := l1WeightLight M b r₁' s₁'
  set wC := l1WeightClose M b logk r₁ s₁
  set wC' := l1WeightClose M b logk r₁' s₁'
  set gL := l1GateLight M b r₂ s₂
  set gC := l1GateClose M b logk r₁ s₁ A B
  set gC' := l1GateClose M b logk r₁' s₁' A B
  set pL := l1PolyLight M L b r₂ s₂
  set S := l1EffSum M b r₁ s₁
  set S' := l1EffSum M b r₁' s₁'
  set W := l1Width M b logk r₁ s₁
  set W' := l1Width M b logk r₁' s₁'
  set pC := l1PolyClose M L W A B
  set pC' := l1PolyClose M L W' A B
  have hdecomp : l1SplitSym M L b logk r₁' s₁' r₂ s₂ A B - l1SplitSym M L b logk r₁ s₁ r₂ s₂ A B =
      (wL' - wL) * (gL * (pL - emp)) + (wC' * gC' * (pC' - emp) - wC * gC * (pC - emp)) := by
    rw [l1SplitSym_eq, l1SplitSym_eq]; ring
  rw [hdecomp]
  have hwL_lip : |wL' - wL| ≤ 16 / ((M : ℝ) * b) := by
    dsimp only [wL', wL]; rw [l1WeightLight_eq,
      l1WeightLight_eq]; refine (abs_l1Ramp_sub_le _ _).trans ?_
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos (by positivity : 0 < b / 8),
      abs_of_pos hMpos]
    calc 2 * (|((r₁' : ℝ) + (s₁' : ℝ)) - ((r₁ : ℝ) + (s₁ : ℝ))| / (M : ℝ) / (b / 8))
        ≤ 2 * (1 / (M : ℝ) / (b / 8)) := by gcongr
      _ = 16 / ((M : ℝ) * b) := by field_simp [hMpos.ne', hb.ne']; ring
  -- Part A: light branch sensitivity `≤ 128 * k^(1/25) / M`.
  have hlight : |(wL' - wL) * (gL * (pL - emp))| ≤ 128 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
    by_cases hgL : gL = 0
    · rw [hgL, zero_mul, mul_zero, abs_zero]; positivity
    · have hr_lt : (r₂ : ℝ) / (M : ℝ) / (4 * b) < 1 := by
        by_contra hge; push Not at hge
        exact hgL (by simp [gL, l1GateLight_eq, l1Ramp_eq_zero hge])
      have hs_lt : (s₂ : ℝ) / (M : ℝ) / (4 * b) < 1 := by
        by_contra hge; push Not at hge
        exact hgL (by simp [gL, l1GateLight_eq, l1Ramp_eq_zero hge])
      have hr4 : (r₂ : ℝ) ≤ 4 * (M : ℝ) * b := by
        have := (div_lt_one (by positivity : 0 < 4 * b)).mp hr_lt
        have := (div_lt_iff₀ hMpos).mp this; linarith
      have hs4 : (s₂ : ℝ) ≤ 4 * (M : ℝ) * b := by
        have := (div_lt_one (by positivity : 0 < 4 * b)).mp hs_lt
        have := (div_lt_iff₀ hMpos).mp this; linarith
      have hpL_le : |pL| ≤ 4 * b * (k : ℝ) ^ (3 / 100 : ℝ) :=
        abs_l1PolyLight_le hk hM h4L hL hb (by linarith) (by linarith)
      have hemp_le : emp ≤ 4 * b := by
        dsimp only [emp]; rw [hAB_eq, div_le_iff₀ hMpos, abs_le]
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) r₂], by linarith [Nat.cast_nonneg (α := ℝ) s₂]⟩
      have hdiff_le : |pL - emp| ≤ 8 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by
        have hemp_nn : 0 ≤ emp := by positivity
        calc |pL - emp| ≤ |pL| + |emp| := abs_sub pL emp
          _ ≤ 4 * b * (k : ℝ) ^ (3 / 100 : ℝ) + 4 * b := by rw [abs_of_nonneg hemp_nn]; linarith
          _ ≤ 4 * b * (k : ℝ) ^ (1 / 25 : ℝ) + 4 * b * (k : ℝ) ^ (1 / 25 : ℝ) :=
              add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hk1_le)
          _ = 8 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by ring
      have hgL_le : |gL| ≤ 1 := by
        dsimp only [gL]; rw [l1GateLight_eq]
        have h1 := l1Ramp_bounds ((r₂ : ℝ) / (M : ℝ) / (4 * b))
        have h2 := l1Ramp_bounds ((s₂ : ℝ) / (M : ℝ) / (4 * b))
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        nlinarith
      rw [abs_mul, abs_mul]
      calc |wL' - wL| * (|gL| * |pL - emp|)
          ≤ (16 / ((M : ℝ) * b)) * (1 * (8 * b * (k : ℝ) ^ (1 / 25 : ℝ))) := by gcongr
        _ = 128 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by field_simp [hMpos.ne', hb.ne']; ring
  -- Part B: heavy-close branch sensitivity `≤ 800 * k^(1/25) / M`.
  have hclose : |wC' * gC' * (pC' - emp) - wC * gC * (pC - emp)| ≤
      800 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
    by_cases hboth0 : gC' = 0 ∧ gC = 0
    · rw [hboth0.1, hboth0.2]; simp only [mul_zero, zero_mul, sub_self, abs_zero]; positivity
    · obtain ⟨hdS, hdW⟩ := abs_l1Width_sub_le (by omega) hb hlog_pos hMb hstep_sum
      obtain ⟨hSmax, hWmax, hMWmin⟩ := l1_step_ratios hM hb hlog hMb hstep_sum
      have hSpos : 0 < S := l1EffSum_pos hb r₁ s₁
      have hS'pos : 0 < S' := l1EffSum_pos hb r₁' s₁'
      have hWpos : 0 < W := l1Width_pos (by omega) hb hlog_pos r₁ s₁
      have hW'pos : 0 < W' := l1Width_pos (by omega) hb hlog_pos r₁' s₁'
      set Smin := min S S'
      set Wmin := min W W'
      have hSmin_pos : 0 < Smin := lt_min hSpos hS'pos
      have hWmin_pos : 0 < Wmin := lt_min hWpos hW'pos
      have hAB_diff : |(A : ℝ) - (B : ℝ)| ≤ 5 * (M : ℝ) * Wmin := by
        have hone : |(A : ℝ) - (B : ℝ)| ≤ 4 * (M : ℝ) * max W W' := by
          rcases not_and_or.mp hboth0 with hne' | hne
          · have hlt : (|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * W') < 1 := by
              by_contra hge; push Not at hge; dsimp only [W'] at hge
              exact hne' (by dsimp only [gC']; rw [l1GateClose_eq, l1Ramp_eq_zero hge, zero_mul])
            have h1 := (div_lt_one (by positivity : 0 < 4 * W')).mp hlt
            have h2 := (div_lt_iff₀ hMpos).mp h1
            have h3 : W' ≤ max W W' := le_max_right _ _
            have h4 : 4 * (M : ℝ) * W' ≤ 4 * (M : ℝ) * max W W' := by gcongr
            linarith
          · have hlt : (|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * W) < 1 := by
              by_contra hge; push Not at hge; dsimp only [W] at hge
              exact hne (by dsimp only [gC]; rw [l1GateClose_eq, l1Ramp_eq_zero hge, zero_mul])
            have h1 := (div_lt_one (by positivity : 0 < 4 * W)).mp hlt
            have h2 := (div_lt_iff₀ hMpos).mp h1
            have h3 : W ≤ max W W' := le_max_left _ _
            have h4 : 4 * (M : ℝ) * W ≤ 4 * (M : ℝ) * max W W' := by gcongr
            linarith
        calc |(A : ℝ) - (B : ℝ)| ≤ 4 * (M : ℝ) * max W W' := hone
          _ ≤ 4 * (M : ℝ) * ((1001 / 1000 : ℝ) * Wmin) := by gcongr
          _ = (4004 / 1000 : ℝ) * ((M : ℝ) * Wmin) := by ring
          _ ≤ 5 * ((M : ℝ) * Wmin) := by gcongr; norm_num
          _ = 5 * (M : ℝ) * Wmin := by ring
      have hAB_sum : ((A : ℝ) + (B : ℝ)) ≤ 129 * (M : ℝ) * Smin := by
        have hone : ((A : ℝ) + (B : ℝ)) ≤ 128 * (M : ℝ) * max S S' := by
          rcases not_and_or.mp hboth0 with hne' | hne
          · have hlt : (((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * S') < 1 := by
              by_contra hge; push Not at hge; dsimp only [S'] at hge
              exact hne' (by dsimp only [gC']; rw [l1GateClose_eq, l1Ramp_eq_zero hge, mul_zero])
            have h1 := (div_lt_one (by positivity : 0 < 128 * S')).mp hlt
            have h2 := (div_lt_iff₀ hMpos).mp h1
            have h3 : S' ≤ max S S' := le_max_right _ _
            have h4 : 128 * (M : ℝ) * S' ≤ 128 * (M : ℝ) * max S S' := by gcongr
            linarith
          · have hlt : (((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * S) < 1 := by
              by_contra hge; push Not at hge; dsimp only [S] at hge
              exact hne (by dsimp only [gC]; rw [l1GateClose_eq, l1Ramp_eq_zero hge, mul_zero])
            have h1 := (div_lt_one (by positivity : 0 < 128 * S)).mp hlt
            have h2 := (div_lt_iff₀ hMpos).mp h1
            have h3 : S ≤ max S S' := le_max_left _ _
            have h4 : 128 * (M : ℝ) * S ≤ 128 * (M : ℝ) * max S S' := by gcongr
            linarith
        calc (A : ℝ) + (B : ℝ) ≤ 128 * (M : ℝ) * max S S' := hone
          _ ≤ 128 * (M : ℝ) * ((1001 / 1000 : ℝ) * Smin) := by gcongr
          _ = (128128 / 1000 : ℝ) * ((M : ℝ) * Smin) := by ring
          _ ≤ 129 * ((M : ℝ) * Smin) := by gcongr; norm_num
          _ = 129 * (M : ℝ) * Smin := by ring
      have hWmin_sq : (2048 : ℝ) ^ 2 * (Smin * logk / (M : ℝ)) ≤ Wmin ^ 2 := by
        have hWsq : ∀ u v : ℕ, (2048 : ℝ) ^ 2 * (Smin * logk / (M : ℝ)) ≤
            (l1Width M b logk u v) ^ 2 ↔ Smin ≤ l1EffSum M b u v := fun u v => by
          have hSuv := l1EffSum_pos (M := M) hb u v
          rw [l1Width_eq, mul_pow, Real.sq_sqrt (by positivity)]
          constructor <;> intro h
          · have hmul := (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (2048 : ℝ) ^ 2)).mp h
            have hdiv := (div_le_div_iff_of_pos_right hMpos).mp hmul
            exact (mul_le_mul_iff_left₀ hlog_pos).mp hdiv
          · gcongr
        rcases le_total W W' with hle | hle
        · rw [show Wmin = W from min_eq_left hle]; exact (hWsq r₁ s₁).mpr (min_le_left _ _)
        · rw [show Wmin = W' from min_eq_right hle]; exact (hWsq r₁' s₁').mpr (min_le_right _ _)
      have hsum_cond : ((A : ℝ) + (B : ℝ)) * (2 * (L : ℝ)) ≤ 25 * (M : ℝ) ^ 2 * Wmin ^ 2 := by
        have h1 : ((A : ℝ) + (B : ℝ)) * (2 * (L : ℝ)) ≤ (129 * (M : ℝ) * Smin) * (logk / 400) := by
          gcongr; linarith
        have h2 : (M : ℝ) * Smin * logk ≤ (M : ℝ) ^ 2 * Wmin ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hWmin_sq (sq_nonneg (M : ℝ))
          have hrew : (M : ℝ) ^ 2 * ((2048 : ℝ) ^ 2 * (Smin * logk / (M : ℝ))) =
              (2048 : ℝ) ^ 2 * ((M : ℝ) * Smin * logk) := by field_simp [hMpos.ne']
          rw [hrew] at hmul
          have hnn : 0 ≤ (M : ℝ) * Smin * logk := by positivity
          calc (M : ℝ) * Smin * logk ≤ (2048 : ℝ) ^ 2 * ((M : ℝ) * Smin * logk) := by
                have hle : (1 : ℝ) ≤ (2048 : ℝ) ^ 2 := by norm_num
                have := mul_le_mul_of_nonneg_right hle hnn; linarith
            _ ≤ (M : ℝ) ^ 2 * Wmin ^ 2 := hmul
        have hnn : 0 ≤ (M : ℝ) * Smin * logk := by positivity
        calc ((A : ℝ) + (B : ℝ)) * (2 * (L : ℝ))
            ≤ (129 / 400 : ℝ) * ((M : ℝ) * Smin * logk) := by linarith
          _ ≤ 25 * ((M : ℝ) * Smin * logk) := by linarith
          _ ≤ 25 * ((M : ℝ) ^ 2 * Wmin ^ 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = 25 * (M : ℝ) ^ 2 * Wmin ^ 2 := by ring
      have hpC'_le : |pC'| ≤ 2 * W' * (k : ℝ) ^ (3 / 100 : ℝ) :=
        abs_l1PolyClose_le hk hM h4L hL hW'pos
          (hAB_diff.trans (mul_le_mul_of_nonneg_left (min_le_right W W') (by positivity)))
          (hsum_cond.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hWmin_pos.le (min_le_right W W') 2) (by positivity)))
      have hemp_le : emp ≤ 5 * Wmin := by
        dsimp only [emp]; rw [div_le_iff₀ hMpos]; linarith
      have hpC'_sub : |pC' - emp| ≤ 8 * Wmin * (k : ℝ) ^ (1 / 25 : ℝ) := by
        have hW'le : W' ≤ (1001 / 1000 : ℝ) * Wmin := (le_max_right W W').trans hWmax
        have hemp_nn : 0 ≤ emp := by positivity
        calc |pC' - emp| ≤ |pC'| + |emp| := abs_sub pC' emp
          _ ≤ 2 * W' * (k : ℝ) ^ (3 / 100 : ℝ) + 5 * Wmin := by
              rw [abs_of_nonneg hemp_nn]; linarith
          _ ≤ 2 * ((1001 / 1000 : ℝ) * Wmin) * (k : ℝ) ^ (1 / 25 : ℝ) +
                5 * Wmin * (k : ℝ) ^ (1 / 25 : ℝ) :=
              add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hk1_le)
          _ = (7002 / 1000 : ℝ) * (Wmin * (k : ℝ) ^ (1 / 25 : ℝ)) := by ring
          _ ≤ 8 * (Wmin * (k : ℝ) ^ (1 / 25 : ℝ)) := by gcongr; norm_num
          _ = 8 * Wmin * (k : ℝ) ^ (1 / 25 : ℝ) := by ring
      have hWmin_le_S : Wmin ≤ 6 * Smin := by
        have h1 := l1Width_le_six_mul_l1EffSum (by omega) hb hlog_pos hMb r₁ s₁
        have h2 := l1Width_le_six_mul_l1EffSum (by omega) hb hlog_pos hMb r₁' s₁'
        rcases le_total S S' with hle | hle
        · rw [show Smin = S from min_eq_left hle]; exact (min_le_left W W').trans h1
        · rw [show Smin = S' from min_eq_right hle]; exact (min_le_right W W').trans h2
      have htel : wC' * gC' * (pC' - emp) - wC * gC * (pC - emp) =
          (wC' - wC) * gC' * (pC' - emp) + wC * (gC' - gC) * (pC' - emp) +
            wC * gC * (pC' - pC) := by ring
      rw [htel]
      have hwC_bd : 0 ≤ wC ∧ wC ≤ 1 := by
        dsimp only [wC]; rw [l1WeightClose_eq, l1WeightLight_eq]
        have h1 := l1Ramp_bounds ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8))
        have h2 := l1Ramp_bounds ((|(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) / (W / 4))
        have h1' : 1 - l1Ramp ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8)) ≤ 1 := by
          linarith only [h1.1]
        exact ⟨mul_nonneg (by linarith only [h1.2]) h2.1,
          (mul_le_mul h1' h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
      have hgC_bd : 0 ≤ gC ∧ gC ≤ 1 := by
        dsimp only [gC]; rw [l1GateClose_eq]
        have h1 := l1Ramp_bounds ((|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * W))
        have h2 := l1Ramp_bounds ((((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * S))
        exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
      have hgC'_bd : 0 ≤ gC' ∧ gC' ≤ 1 := by
        dsimp only [gC']; rw [l1GateClose_eq]
        have h1 := l1Ramp_bounds ((|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * W'))
        have h2 := l1Ramp_bounds ((((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * S'))
        exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
      -- Piece 1: `|(wC' - wC) * gC' * (pC' - emp)| ≤ 296 * k^(1/25) / M`.
      have hp1 : |(wC' - wC) * gC' * (pC' - emp)| ≤ 296 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
        set rC := l1Ramp ((|(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) / (W / 4))
        set rC' := l1Ramp ((|(r₁' : ℝ) - (s₁' : ℝ)| / (M : ℝ)) / (W' / 4))
        have hrC'_bd := l1Ramp_bounds ((|(r₁' : ℝ) - (s₁' : ℝ)| / (M : ℝ)) / (W' / 4))
        have hwL_bd := l1Ramp_bounds ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8))
        have hsplit : (wC' - wC) * gC' * (pC' - emp) =
            (wL - wL') * rC' * gC' * (pC' - emp) + (1 - wL) * (rC' - rC) * gC' * (pC' - emp) := by
          dsimp only [wC', wC, rC', rC]; rw [l1WeightClose_eq, l1WeightClose_eq]; dsimp only [wL',
            wL, W', W]; ring
        rw [hsplit]
        have ha : |(wL - wL') * rC' * gC' * (pC' - emp)| ≤
            128 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
          by_cases hweq : wL = wL'
          · rw [hweq, sub_self, zero_mul, zero_mul, zero_mul, abs_zero]; positivity
          · have hmin_u : min (((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) (((r₁' : ℝ) +
            (s₁' : ℝ)) / (M : ℝ)) ≤
                b / 8 := by
              by_contra hgt; push Not at hgt
              have h1 : 1 ≤ (((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8) :=
                (one_le_div (by positivity)).mpr ((lt_min_iff.mp hgt).1.le)
              have h2 : 1 ≤ (((r₁' : ℝ) + (s₁' : ℝ)) / (M : ℝ)) / (b / 8) :=
                (one_le_div (by positivity)).mpr ((lt_min_iff.mp hgt).2.le)
              exact hweq (by simp [wL, wL', l1WeightLight_eq, l1Ramp_eq_zero h1, l1Ramp_eq_zero h2])
            have hSmin_le : Smin ≤ b / 4 := by
              rcases le_total (((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) (((r₁' : ℝ) +
                (s₁' : ℝ)) / (M : ℝ)) with
                hle | hle
              · rw [min_eq_left hle] at hmin_u
                have hS_le : S ≤ b / 4 := by
                  dsimp only [S]; rw [l1EffSum_eq]; exact max_le (by linarith) (by linarith)
                exact (min_le_left S S').trans hS_le
              · rw [min_eq_right hle] at hmin_u
                have hS'_le : S' ≤ b / 4 := by
                  dsimp only [S']; rw [l1EffSum_eq]; exact max_le (by linarith) (by linarith)
                exact (min_le_right S S').trans hS'_le
            have hWmin_le_b : Wmin ≤ b := by
              rcases le_total S S' with hle | hle
              · rw [show Smin = S from min_eq_left hle] at hSmin_le
                exact (min_le_left W W').trans
                  (l1Width_le_b_of_effSum_le (by omega) hb hlog_pos hMb hSmin_le)
              · rw [show Smin = S' from min_eq_right hle] at hSmin_le
                exact (min_le_right W W').trans
                  (l1Width_le_b_of_effSum_le (by omega) hb hlog_pos hMb hSmin_le)
            rw [abs_mul, abs_mul, abs_mul, abs_sub_comm wL wL', abs_of_nonneg hrC'_bd.1,
              abs_of_nonneg hgC'_bd.1]
            calc |wL' - wL| * rC' * gC' * |pC' - emp|
                ≤ (16 / ((M : ℝ) * b)) * 1 * 1 * (8 * b * (k : ℝ) ^ (1 / 25 : ℝ)) := by
                  have h1 := mul_le_mul hwL_lip hrC'_bd.2 hrC'_bd.1 (by positivity)
                  have h2 := mul_le_mul h1 hgC'_bd.2 hgC'_bd.1 (by positivity)
                  exact mul_le_mul h2 (hpC'_sub.trans (by gcongr)) (abs_nonneg _) (by positivity)
              _ = 128 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by field_simp [hMpos.ne', hb.ne']; ring
        have hb_term : |(1 - wL) * (rC' - rC) * gC' * (pC' - emp)| ≤
            168 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
          have hrC_lip : |rC' - rC| ≤ 20 / ((M : ℝ) * Wmin) := by
            have h1 := abs_l1Ramp_div_sub_le (t₁ := W' / 4) (t₂ := W / 4)
              (x₁ := |(r₁' : ℝ) - (s₁' : ℝ)| / (M : ℝ)) (x₂ := |(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ))
              (by positivity) (by positivity) (by positivity) (by positivity)
            have hmin4 : min (W' / 4) (W / 4) = Wmin / 4 := by
              rw [min_comm, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 4)]
            have hdx : abs (|(r₁' : ℝ) - (s₁' : ℝ)| / (M : ℝ) - |(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) ≤
                1 / (M : ℝ) := by
              rw [← sub_div, abs_div, abs_of_pos hMpos]
              exact div_le_div_of_nonneg_right hstep_diff hMpos.le
            have hdt : |W' / 4 - W / 4| ≤ 3 / (2 * (M : ℝ)) := by
              rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              calc |W' - W| / 4 ≤ (6 / (M : ℝ)) / 4 := div_le_div_of_nonneg_right hdW (by norm_num)
                _ = 3 / (2 * (M : ℝ)) := by ring
            rw [hmin4] at h1
            calc |rC' - rC| ≤ 2 * (1 / (M : ℝ) + 3 / (2 * (M : ℝ))) / (Wmin / 4) :=
                  h1.trans (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (add_le_add hdx hdt) (by norm_num)) (by positivity))
              _ = 20 / ((M : ℝ) * Wmin) := by field_simp [hMpos.ne', hWmin_pos.ne']; ring
          have hwL_bd' : 0 ≤ wL ∧ wL ≤ 1 := by dsimp only [wL]; rw [l1WeightLight_eq]; exact hwL_bd
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith only [hwL_bd'.2] : 0 ≤ 1 - wL),
            abs_of_nonneg hgC'_bd.1]
          calc (1 - wL) * |rC' - rC| * gC' * |pC' - emp|
              ≤ 1 * (20 / ((M : ℝ) * Wmin)) * 1 * (8 * Wmin * (k : ℝ) ^ (1 / 25 : ℝ)) := by
                have h1 := mul_le_mul (by linarith only [hwL_bd'.1] : 1 - wL ≤ 1) hrC_lip
                  (abs_nonneg _) zero_le_one
                have h2 := mul_le_mul h1 hgC'_bd.2 hgC'_bd.1 (by positivity)
                exact mul_le_mul h2 hpC'_sub (abs_nonneg _) (by positivity)
            _ = 160 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
                field_simp [hMpos.ne', hWmin_pos.ne']; ring
            _ ≤ 168 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
                gcongr; norm_num
        calc |(wL - wL') * rC' * gC' * (pC' - emp) + (1 - wL) * (rC' - rC) * gC' * (pC' - emp)|
            ≤ 128 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) + 168 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) :=
              (abs_add_le _ _).trans (add_le_add ha hb_term)
          _ = 296 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by ring
      -- Piece 2: `|wC * (gC' - gC) * (pC' - emp)| ≤ 192 * k^(1/25) / M`.
      have hp2 : |wC * (gC' - gC) * (pC' - emp)| ≤ 192 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
        set a₁ := l1Ramp ((|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * W))
        set a₁' := l1Ramp ((|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * W'))
        set a₂ := l1Ramp ((((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * S))
        set a₂' := l1Ramp ((((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * S'))
        have ha1_bd := l1Ramp_bounds ((|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * W))
        have ha2'_bd := l1Ramp_bounds ((((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * S'))
        have hda1 : |a₁' - a₁| ≤ 12 / ((M : ℝ) * Wmin) := by
          have h1 := abs_l1Ramp_div_sub_le (t₁ := 4 * W') (t₂ := 4 * W)
            (x₁ := |(A : ℝ) - (B : ℝ)| / (M : ℝ)) (x₂ := |(A : ℝ) - (B : ℝ)| / (M : ℝ))
            (by positivity) (by positivity) (by positivity) (by positivity)
          rw [sub_self, abs_zero, zero_add, ← mul_sub, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 4), min_comm, ← mul_min_of_nonneg _ _ (by norm_num)]
            at h1
          calc |a₁' - a₁| ≤ 2 * (4 * (6 / (M : ℝ))) / (4 * Wmin) :=
                h1.trans (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdW (by norm_num))
                    (by norm_num)) (by positivity))
            _ = 12 / ((M : ℝ) * Wmin) := by field_simp [hMpos.ne', hWmin_pos.ne']; ring
        have hda2 : |a₂' - a₂| ≤ 12 / ((M : ℝ) * Wmin) := by
          have h1 := abs_l1Ramp_div_sub_le (t₁ := 128 * S') (t₂ := 128 * S)
            (x₁ := ((A : ℝ) + (B : ℝ)) / (M : ℝ)) (x₂ := ((A : ℝ) + (B : ℝ)) / (M : ℝ))
            (by positivity) (by positivity) (by positivity) (by positivity)
          rw [sub_self, abs_zero, zero_add, ← mul_sub, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 128), min_comm,
            ← mul_min_of_nonneg _ _ (by norm_num)] at h1
          calc |a₂' - a₂| ≤ 2 * (128 * (1 / (M : ℝ))) / (128 * Smin) :=
                h1.trans (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdS (by norm_num))
                    (by norm_num)) (by positivity))
            _ = 2 / ((M : ℝ) * Smin) := by field_simp [hMpos.ne', hSmin_pos.ne']
            _ = 12 / ((M : ℝ) * (6 * Smin)) := by ring
            _ ≤ 12 / ((M : ℝ) * Wmin) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (mul_le_mul_of_nonneg_left hWmin_le_S hMpos.le)
        have hdgC : |gC' - gC| ≤ 24 / ((M : ℝ) * Wmin) := by
          have hsp : gC' - gC = (a₁' - a₁) * a₂' + a₁ * (a₂' - a₂) := by
            dsimp only [gC', gC, a₁', a₁, a₂', a₂]; rw [l1GateClose_eq,
              l1GateClose_eq]; dsimp only [W', W, S', S]; ring
          rw [hsp]
          calc |(a₁' - a₁) * a₂' + a₁ * (a₂' - a₂)|
              ≤ |(a₁' - a₁) * a₂'| + |a₁ * (a₂' - a₂)| := abs_add_le _ _
            _ = |a₁' - a₁| * a₂' + a₁ * |a₂' - a₂| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha2'_bd.1, abs_of_nonneg ha1_bd.1]
            _ ≤ (12 / ((M : ℝ) * Wmin)) * 1 + 1 * (12 / ((M : ℝ) * Wmin)) :=
                add_le_add (mul_le_mul hda1 ha2'_bd.2 ha2'_bd.1 (by positivity))
                  (mul_le_mul ha1_bd.2 hda2 (abs_nonneg _) zero_le_one)
            _ = 24 / ((M : ℝ) * Wmin) := by ring
        rw [abs_mul, abs_mul, abs_of_nonneg hwC_bd.1]
        calc wC * |gC' - gC| * |pC' - emp|
            ≤ 1 * (24 / ((M : ℝ) * Wmin)) * (8 * Wmin * (k : ℝ) ^ (1 / 25 : ℝ)) := by
              have h1 := mul_le_mul hwC_bd.2 hdgC (abs_nonneg _) zero_le_one
              exact mul_le_mul h1 hpC'_sub (abs_nonneg _) (by positivity)
          _ = 192 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
              field_simp [hMpos.ne', hWmin_pos.ne']; ring
      -- Piece 3: `|wC * gC * (pC' - pC)| ≤ 24 * k^(1/25) / M`.
      have hp3 : |wC * gC * (pC' - pC)| ≤ 24 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
        have hdpC : |pC' - pC| ≤ 24 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
          have h1 := abs_l1PolyClose_step_W (A := A) (B := B) hk hM hL1 h4L hL hW'pos hWpos hdW
          rw [min_comm W' W] at h1
          exact h1 hAB_diff hsum_cond
        rw [abs_mul, abs_mul, abs_of_nonneg hwC_bd.1, abs_of_nonneg hgC_bd.1]
        calc wC * gC * |pC' - pC| ≤ 1 * 1 * (24 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by
              have h1 := mul_le_mul hwC_bd.2 hgC_bd.2 hgC_bd.1 zero_le_one
              exact mul_le_mul h1 hdpC (abs_nonneg _) (by positivity)
          _ = 24 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by ring
      have hnn : 0 ≤ (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by positivity
      calc |(wC' - wC) * gC' * (pC' - emp) + wC * (gC' - gC) * (pC' - emp) +
              wC * gC * (pC' - pC)|
          ≤ 296 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) + 192 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) +
              24 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) :=
            (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hp1 hp2)) hp3)
        _ = 512 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by ring
        _ ≤ 800 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by linarith only [hnn]
        _ = 800 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by ring
  have hnn : 0 ≤ (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by positivity
  calc |(wL' - wL) * (gL * (pL - emp)) + (wC' * gC' * (pC' - emp) - wC * gC * (pC - emp))|
      ≤ 128 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) + 800 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) :=
        (abs_add_le _ _).trans (add_le_add hlight hclose)
    _ = 928 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by ring
    _ ≤ 1000 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by linarith only [hnn]
    _ = 1000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by ring

private lemma abs_l1SplitSym_step_second {k M L r₁ s₁ r₂ s₂ r₂' s₂' A B A' B' : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (h4L : 4 * L ≤ M)
    (hlog : 1600 ≤ Real.log (k : ℝ)) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hb : 0 < b) (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * Real.log (k : ℝ))
    (_hAB : |(A : ℝ) - (B : ℝ)| = |(r₂ : ℝ) - (s₂ : ℝ)|)
    (hAB' : |(A' : ℝ) - (B' : ℝ)| = |(r₂' : ℝ) - (s₂' : ℝ)|)
    (hrs_step : (r₂' = r₂ ∧ s₂' = s₂) ∨ (r₂' = r₂ + 1 ∧ s₂' = s₂) ∨ (r₂ = r₂' + 1 ∧ s₂' = s₂) ∨
      (r₂' = r₂ ∧ s₂' = s₂ + 1) ∨ (r₂' = r₂ ∧ s₂ = s₂' + 1))
    (hAB_step : (A' = A ∧ B' = B) ∨ (A' = A + 1 ∧ B' = B) ∨ (A = A' + 1 ∧ B' = B) ∨
      (A' = A ∧ B' = B + 1) ∨ (A' = A ∧ B = B' + 1)) :
    |l1SplitSym M L b (Real.log (k : ℝ)) r₁ s₁ r₂' s₂' A' B' -
      l1SplitSym M L b (Real.log (k : ℝ)) r₁ s₁ r₂ s₂ A B| ≤
      100 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hk_pow_le : (k : ℝ) ^ (3 / 100 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
  have hk1_le : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
  set logk := Real.log (k : ℝ)
  set emp := |(A : ℝ) - (B : ℝ)| / (M : ℝ)
  set emp' := |(A' : ℝ) - (B' : ℝ)| / (M : ℝ)
  set wL := l1WeightLight M b r₁ s₁
  set wC := l1WeightClose M b logk r₁ s₁
  set gL := l1GateLight M b r₂ s₂
  set gL' := l1GateLight M b r₂' s₂'
  set gC := l1GateClose M b logk r₁ s₁ A B
  set gC' := l1GateClose M b logk r₁ s₁ A' B'
  set pL := l1PolyLight M L b r₂ s₂
  set pL' := l1PolyLight M L b r₂' s₂'
  set S := l1EffSum M b r₁ s₁
  set W := l1Width M b logk r₁ s₁
  set pC := l1PolyClose M L W A B
  set pC' := l1PolyClose M L W A' B'
  have hdecomp : l1SplitSym M L b logk r₁ s₁ r₂' s₂' A' B' -
      l1SplitSym M L b logk r₁ s₁ r₂ s₂ A B =
      (emp' - emp) + wL * (gL' * (pL' - emp') - gL * (pL - emp)) +
        wC * (gC' * (pC' - emp') - gC * (pC - emp)) := by
    rw [l1SplitSym_eq, l1SplitSym_eq]; ring
  rw [hdecomp]
  have hdAB_diff : abs (|(A' : ℝ) - (B' : ℝ)| - |(A : ℝ) - (B : ℝ)|) ≤ 1 := by
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rcases hAB_step with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
      rw [hA, hB] <;> push_cast <;> norm_num
  have hdAB_sum : |((A' : ℝ) + (B' : ℝ)) - ((A : ℝ) + (B : ℝ))| ≤ 1 := by
    rcases hAB_step with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
      rw [hA, hB] <;> push_cast <;> norm_num
  have hdemp : |emp' - emp| ≤ 1 / (M : ℝ) := by
    dsimp only [emp', emp]
    rw [← sub_div, abs_div, abs_of_pos hMpos]
    exact div_le_div_of_nonneg_right hdAB_diff hMpos.le
  have hwL_bd : 0 ≤ wL ∧ wL ≤ 1 := by
    dsimp only [wL]; rw [l1WeightLight_eq]; exact l1Ramp_bounds _
  have hwC_bd : 0 ≤ wC ∧ wC ≤ 1 := by
    dsimp only [wC]; rw [l1WeightClose_eq, l1WeightLight_eq]
    have h1 := l1Ramp_bounds ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8))
    have h2 := l1Ramp_bounds ((|(r₁ : ℝ) - (s₁ : ℝ)| / (M : ℝ)) / (W / 4))
    have h1' : 1 - l1Ramp ((((r₁ : ℝ) + (s₁ : ℝ)) / (M : ℝ)) / (b / 8)) ≤ 1 := by
      linarith only [h1.1]
    exact ⟨mul_nonneg (by linarith only [h1.2]) h2.1,
      (mul_le_mul h1' h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
  -- Light piece `≤ 20 * k^(1/25) / M`.
  have hlight : |gL' * (pL' - emp') - gL * (pL - emp)| ≤ 20 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
    by_cases h0 : gL' = 0 ∧ gL = 0
    · rw [h0.1, h0.2]; simp only [zero_mul, sub_self, abs_zero, one_div]; positivity
    · have hMb100 : 100 ≤ (M : ℝ) * b := by
        linarith [show (100 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) * 1600 by norm_num]
      have hbounds : (r₂ : ℝ) ≤ 4 * (M : ℝ) * b + 1 ∧ (s₂ : ℝ) ≤ 4 * (M : ℝ) * b + 1 ∧
          (r₂' : ℝ) ≤ 4 * (M : ℝ) * b + 1 ∧ (s₂' : ℝ) ≤ 4 * (M : ℝ) * b + 1 := by
        have hone : ((r₂' : ℝ) ≤ 4 * (M : ℝ) * b ∧ (s₂' : ℝ) ≤ 4 * (M : ℝ) * b) ∨
            ((r₂ : ℝ) ≤ 4 * (M : ℝ) * b ∧ (s₂ : ℝ) ≤ 4 * (M : ℝ) * b) := by
          rcases not_and_or.mp h0 with hne' | hne
          · left
            have hr : (r₂' : ℝ) / (M : ℝ) / (4 * b) < 1 := by
              by_contra hge; push Not at hge
              exact hne' (by dsimp only [gL']; rw [l1GateLight_eq, l1Ramp_eq_zero hge, zero_mul])
            have hs : (s₂' : ℝ) / (M : ℝ) / (4 * b) < 1 := by
              by_contra hge; push Not at hge
              exact hne' (by dsimp only [gL']; rw [l1GateLight_eq, l1Ramp_eq_zero hge, mul_zero])
            exact ⟨by linarith [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hr)],
              by linarith [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hs)]⟩
          · right
            have hr : (r₂ : ℝ) / (M : ℝ) / (4 * b) < 1 := by
              by_contra hge; push Not at hge
              exact hne (by dsimp only [gL]; rw [l1GateLight_eq, l1Ramp_eq_zero hge, zero_mul])
            have hs : (s₂ : ℝ) / (M : ℝ) / (4 * b) < 1 := by
              by_contra hge; push Not at hge
              exact hne (by dsimp only [gL]; rw [l1GateLight_eq, l1Ramp_eq_zero hge, mul_zero])
            exact ⟨by linarith [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hr)],
              by linarith [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hs)]⟩
        rcases hrs_step with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hone with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;>
          rw [h1] at * <;> rw [h2] at * <;> push_cast at * <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      obtain ⟨hr4, hs4, hr'4, hs'4⟩ := hbounds
      have hpL'_le : |pL'| ≤ 4 * b * (k : ℝ) ^ (3 / 100 : ℝ) :=
        abs_l1PolyLight_le hk hM h4L hL hb (by linarith) (by linarith)
      have hemp'_le : emp' ≤ 5 * b := by
        dsimp only [emp']; rw [hAB', div_le_iff₀ hMpos, abs_le]
        have hrnn : (0 : ℝ) ≤ r₂' := Nat.cast_nonneg _
        have hsnn : (0 : ℝ) ≤ s₂' := Nat.cast_nonneg _
        exact ⟨by linarith, by linarith⟩
      have hpL'_sub : |pL' - emp'| ≤ 9 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by
        have hnn : 0 ≤ emp' := by positivity
        calc |pL' - emp'| ≤ |pL'| + |emp'| := abs_sub _ _
          _ ≤ 4 * b * (k : ℝ) ^ (3 / 100 : ℝ) + 5 * b := by rw [abs_of_nonneg hnn]; linarith
          _ ≤ 4 * b * (k : ℝ) ^ (1 / 25 : ℝ) + 5 * b * (k : ℝ) ^ (1 / 25 : ℝ) :=
              add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hk1_le)
          _ = 9 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by ring
      have hdgL : |gL' - gL| ≤ 1 / (2 * (M : ℝ) * b) := by
        have hstep1 : ∀ u v : ℕ, |l1GateLight M b (u + 1) v - l1GateLight M b u v| ≤
            1 / (2 * (M : ℝ) * b) := fun u v => by
          have hsp : l1GateLight M b (u + 1) v - l1GateLight M b u v =
              (l1Ramp (((u + 1 : ℕ) : ℝ) / (M : ℝ) / (4 * b)) -
                l1Ramp ((u : ℝ) / (M : ℝ) / (4 * b))) *
              l1Ramp ((v : ℝ) / (M : ℝ) / (4 * b)) := by
            rw [l1GateLight_eq, l1GateLight_eq]; ring
          have hv_bd := l1Ramp_bounds ((v : ℝ) / (M : ℝ) / (4 * b))
          rw [hsp, abs_mul, abs_of_nonneg hv_bd.1]
          have h1 := abs_l1Ramp_sub_le (((u + 1 : ℕ) : ℝ) / (M : ℝ) / (4 * b))
            ((u : ℝ) / (M : ℝ) / (4 * b))
          have hsub : ((u + 1 : ℕ) : ℝ) / (M : ℝ) / (4 * b) - (u : ℝ) / (M : ℝ) / (4 * b) =
              1 / (4 * (M : ℝ) * b) := by push_cast; field_simp [hMpos.ne', hb.ne']; ring
          rw [hsub] at h1
          rw [abs_of_pos (by positivity : 0 < 1 / (4 * (M : ℝ) * b))] at h1
          calc _ ≤ (2 * (1 / (4 * (M : ℝ) * b))) * 1 :=
                mul_le_mul h1 hv_bd.2 hv_bd.1 (by positivity)
            _ = 1 / (2 * (M : ℝ) * b) := by ring
        have hsymm : ∀ u v : ℕ, l1GateLight M b u v = l1GateLight M b v u := fun u v => by
          rw [l1GateLight_eq, l1GateLight_eq, mul_comm]
        dsimp only [gL', gL]
        rcases hrs_step with ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩
        · rw [hr, hs, sub_self, abs_zero]; positivity
        · rw [hr, hs]; exact hstep1 r₂ s₂
        · rw [hr, hs, abs_sub_comm]; exact hstep1 r₂' s₂
        · rw [hr, hs, hsymm r₂ (s₂ + 1), hsymm r₂ s₂]; exact hstep1 s₂ r₂
        · rw [hr, hs, hsymm r₂ s₂', hsymm r₂ (s₂' + 1), abs_sub_comm]; exact hstep1 s₂' r₂
      have hdpL : |pL' - pL| ≤ 8 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
        dsimp only [pL', pL]
        rcases hrs_step with ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩
        · rw [hr, hs, sub_self, abs_zero]; positivity
        · rw [hr, hs]; exact abs_l1PolyLight_step_left hk hM h4L hL hb hr4 hs4 hMb100
        · rw [hr, hs, abs_sub_comm]
          exact abs_l1PolyLight_step_left hk hM h4L hL hb hr'4 hs4 hMb100
        · rw [hr, hs]; exact abs_l1PolyLight_step_right hk hM h4L hL hb hr4 hs4 hMb100
        · rw [hr, hs, abs_sub_comm]
          exact abs_l1PolyLight_step_right hk hM h4L hL hb hr4 hs'4 hMb100
      have hgL_bd : 0 ≤ gL ∧ gL ≤ 1 := by
        dsimp only [gL]; rw [l1GateLight_eq]
        have h1 := l1Ramp_bounds ((r₂ : ℝ) / (M : ℝ) / (4 * b))
        have h2 := l1Ramp_bounds ((s₂ : ℝ) / (M : ℝ) / (4 * b))
        exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
      have hsp : gL' * (pL' - emp') - gL * (pL - emp) =
          (gL' - gL) * (pL' - emp') + gL * (pL' - pL) - gL * (emp' - emp) := by ring
      rw [hsp]
      have h1 : |(gL' - gL) * (pL' - emp')| ≤ 5 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
        rw [abs_mul]
        calc |gL' - gL| * |pL' - emp'|
            ≤ (1 / (2 * (M : ℝ) * b)) * (9 * b * (k : ℝ) ^ (1 / 25 : ℝ)) := by gcongr
          _ = (9 / 2 : ℝ) * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
            field_simp [hMpos.ne', hb.ne']
          _ ≤ 5 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by gcongr; norm_num
      have h2 : |gL * (pL' - pL)| ≤ 8 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
        rw [abs_mul, abs_of_nonneg hgL_bd.1]
        exact (mul_le_mul_of_nonneg_right hgL_bd.2 (abs_nonneg _)).trans (by simpa using hdpL)
      have h3 : |gL * (emp' - emp)| ≤ 1 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
        rw [abs_mul, abs_of_nonneg hgL_bd.1]
        calc gL * |emp' - emp| ≤ 1 * (1 / (M : ℝ)) :=
          mul_le_mul hgL_bd.2 hdemp (abs_nonneg _) (by norm_num)
          _ ≤ 1 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by rw [one_mul, one_mul]; gcongr
      have hnn : 0 ≤ (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by positivity
      calc |(gL' - gL) * (pL' - emp') + gL * (pL' - pL) - gL * (emp' - emp)|
          ≤ 5 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) + 8 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) +
              1 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) :=
            (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
        _ = 14 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by ring
        _ ≤ 20 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by linarith only [hnn]
        _ = 20 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by ring
  -- Heavy-close piece `≤ 20 * k^(1/25) / M`.
  have hclose : |gC' * (pC' - emp') - gC * (pC - emp)| ≤ 20 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
    by_cases h0 : gC' = 0 ∧ gC = 0
    · rw [h0.1, h0.2]; simp only [zero_mul, sub_self, abs_zero, one_div]; positivity
    · have hSpos : 0 < S := l1EffSum_pos hb r₁ s₁
      have hWpos : 0 < W := l1Width_pos (by omega) hb hlog_pos r₁ s₁
      have hWleS : W ≤ 6 * S := l1Width_le_six_mul_l1EffSum (by omega) hb hlog_pos hMb r₁ s₁
      have hMW_ge : 1000 ≤ (M : ℝ) * W := by
        have h := (l1_step_ratios hM hb hlog hMb (r₁ := r₁) (s₁ := s₁) (r₁' := r₁) (s₁' := s₁)
          (by simp)).2.2
        rwa [min_self] at h
      have hM1_ge : (9 / 10 : ℝ) * (M : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ M)]; push_cast
        have : (100 : ℝ) ≤ M := by exact_mod_cast hM
        linarith
      have hAB_bds :
          |(A : ℝ) - (B : ℝ)| ≤ 5 * ((M - 1 : ℕ) : ℝ) * W ∧
          |(A' : ℝ) - (B' : ℝ)| ≤ 5 * ((M - 1 : ℕ) : ℝ) * W ∧
          ((A : ℝ) + (B : ℝ)) ≤ 129 * (M : ℝ) * S ∧
          ((A' : ℝ) + (B' : ℝ)) ≤ 129 * (M : ℝ) * S := by
        have hone : (|(A' : ℝ) - (B' : ℝ)| ≤ 4 * (M : ℝ) * W ∧
          (A' : ℝ) + (B' : ℝ) ≤ 128 * (M : ℝ) * S) ∨
            (|(A : ℝ) - (B : ℝ)| ≤ 4 * (M : ℝ) * W ∧ (A : ℝ) + (B : ℝ) ≤ 128 * (M : ℝ) * S) := by
          rcases not_and_or.mp h0 with hne' | hne
          · left
            have hd : (|(A' : ℝ) - (B' : ℝ)| / (M : ℝ)) / (4 * W) < 1 := by
              by_contra hge; push Not at hge; dsimp only [W] at hge
              exact hne' (by dsimp only [gC']; rw [l1GateClose_eq, l1Ramp_eq_zero hge, zero_mul])
            have hs : (((A' : ℝ) + (B' : ℝ)) / (M : ℝ)) / (128 * S) < 1 := by
              by_contra hge; push Not at hge; dsimp only [S] at hge
              exact hne' (by dsimp only [gC']; rw [l1GateClose_eq, l1Ramp_eq_zero hge, mul_zero])
            exact ⟨by linarith only [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hd)],
              by linarith only [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hs)]⟩
          · right
            have hd : (|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * W) < 1 := by
              by_contra hge; push Not at hge; dsimp only [W] at hge
              exact hne (by dsimp only [gC]; rw [l1GateClose_eq, l1Ramp_eq_zero hge, zero_mul])
            have hs : (((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * S) < 1 := by
              by_contra hge; push Not at hge; dsimp only [S] at hge
              exact hne (by dsimp only [gC]; rw [l1GateClose_eq, l1Ramp_eq_zero hge, mul_zero])
            exact ⟨by linarith only [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hd)],
              by linarith only [(div_lt_iff₀ hMpos).mp ((div_lt_one (by positivity)).mp hs)]⟩
        have hMS1 : 1 ≤ (M : ℝ) * S := by
          have hmul : (M : ℝ) * W ≤ 6 * ((M : ℝ) * S) := by
            have := mul_le_mul_of_nonneg_left hWleS hMpos.le
            rw [← mul_assoc, mul_comm (M : ℝ) 6, mul_assoc] at this
            exact this
          linarith only [hMW_ge, hmul]
        have hMW1 : (9 / 10 : ℝ) * ((M : ℝ) * W) ≤ ((M - 1 : ℕ) : ℝ) * W := by
          have := mul_le_mul_of_nonneg_right hM1_ge hWpos.le
          rwa [mul_assoc] at this
        have hd_le := abs_le.mp hdAB_diff
        have hs_le := abs_le.mp hdAB_sum
        rcases hone with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
          linarith only [h1, h2, hd_le.1, hd_le.2, hs_le.1, hs_le.2, hMW_ge, hMS1, hMW1]
      obtain ⟨hdiffA, hdiffA', hsumA, hsumA'⟩ := hAB_bds
      have hM1_le_M : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      have hWsq : (2048 : ℝ) ^ 2 * (S * logk / (M : ℝ)) = W ^ 2 := by
        dsimp only [W]; rw [l1Width_eq, mul_pow, Real.sq_sqrt (by positivity)]
      have hsum_cond : ∀ X Y : ℕ, ((X : ℝ) + (Y : ℝ)) ≤ 129 * (M : ℝ) * S →
          ((X : ℝ) + (Y : ℝ)) * (2 * (L : ℝ)) ≤ 25 * ((M - 1 : ℕ) : ℝ) ^ 2 * W ^ 2 :=
            fun X Y hXY => by
        have h1 : ((X : ℝ) + (Y : ℝ)) * (2 * (L : ℝ)) ≤ (129 * (M : ℝ) * S) * (logk / 400) := by
          gcongr; linarith
        have h2 : (M : ℝ) ^ 2 * W ^ 2 = (2048 : ℝ) ^ 2 * ((M : ℝ) * S * logk) := by
          rw [← hWsq]; field_simp [hMpos.ne']
        have hM1sq : (81 / 100 : ℝ) * (M : ℝ) ^ 2 ≤ ((M - 1 : ℕ) : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity : 0 ≤ (9 / 10 : ℝ) * (M : ℝ)) hM1_ge 2
          linarith [show ((9 / 10 : ℝ) * (M : ℝ)) ^ 2 = (81 / 100 : ℝ) * (M : ℝ) ^ 2 by ring]
        have h3 : (81 / 100 : ℝ) * ((M : ℝ) ^ 2 * W ^ 2) ≤ ((M - 1 : ℕ) : ℝ) ^ 2 * W ^ 2 := by
          have := mul_le_mul_of_nonneg_right hM1sq (sq_nonneg W); linarith
        have hnn : 0 ≤ (M : ℝ) * S * logk := by positivity
        calc ((X : ℝ) + (Y : ℝ)) * (2 * (L : ℝ))
            ≤ (129 / 400 : ℝ) * ((M : ℝ) * S * logk) := by linarith
          _ ≤ 25 * ((81 / 100 : ℝ) * ((2048 : ℝ) ^ 2 * ((M : ℝ) * S * logk))) := by
              have hle : (129 / 400 : ℝ) ≤ 25 * ((81 / 100 : ℝ) * (2048 : ℝ) ^ 2) := by norm_num
              have := mul_le_mul_of_nonneg_right hle hnn; linarith
          _ = 25 * ((81 / 100 : ℝ) * ((M : ℝ) ^ 2 * W ^ 2)) := by rw [h2]
          _ ≤ 25 * (((M - 1 : ℕ) : ℝ) ^ 2 * W ^ 2) := mul_le_mul_of_nonneg_left h3 (by norm_num)
          _ = 25 * ((M - 1 : ℕ) : ℝ) ^ 2 * W ^ 2 := by ring
      have hpC'_le : |pC'| ≤ 2 * W * (k : ℝ) ^ (3 / 100 : ℝ) :=
        abs_l1PolyClose_le hk hM h4L hL hWpos
          (hdiffA'.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM1_le_M (by norm_num)) hWpos.le))
          ((hsum_cond A' B' hsumA').trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hM1_le_M 2)
              (by norm_num))
            (sq_nonneg W)))
      have hemp'_le : emp' ≤ 5 * W := by
        dsimp only [emp']; rw [div_le_iff₀ hMpos]
        have := mul_le_mul_of_nonneg_right hM1_le_M hWpos.le; linarith
      have hpC'_sub : |pC' - emp'| ≤ 7 * W * (k : ℝ) ^ (1 / 25 : ℝ) := by
        have hnn : 0 ≤ emp' := by positivity
        calc |pC' - emp'| ≤ |pC'| + |emp'| := abs_sub _ _
          _ ≤ 2 * W * (k : ℝ) ^ (3 / 100 : ℝ) + 5 * W := by rw [abs_of_nonneg hnn]; linarith
          _ ≤ 2 * W * (k : ℝ) ^ (1 / 25 : ℝ) + 5 * W * (k : ℝ) ^ (1 / 25 : ℝ) :=
              add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hk1_le)
          _ = 7 * W * (k : ℝ) ^ (1 / 25 : ℝ) := by ring
      have hdgC : |gC' - gC| ≤ 1 / ((M : ℝ) * W) := by
        set a₁ := l1Ramp ((|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * W))
        set a₁' := l1Ramp ((|(A' : ℝ) - (B' : ℝ)| / (M : ℝ)) / (4 * W))
        set a₂ := l1Ramp ((((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * S))
        set a₂' := l1Ramp ((((A' : ℝ) + (B' : ℝ)) / (M : ℝ)) / (128 * S))
        have ha1_bd := l1Ramp_bounds ((|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * W))
        have ha2'_bd := l1Ramp_bounds ((((A' : ℝ) + (B' : ℝ)) / (M : ℝ)) / (128 * S))
        have hda1 : |a₁' - a₁| ≤ 1 / (2 * (M : ℝ) * W) := by
          refine (abs_l1Ramp_sub_le _ _).trans ?_
          rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos (by positivity : 0 < 4 * W),
            abs_of_pos hMpos]
          calc 2 * (abs (|(A' : ℝ) - (B' : ℝ)| - |(A : ℝ) - (B : ℝ)|) / (M : ℝ) / (4 * W))
              ≤ 2 * (1 / (M : ℝ) / (4 * W)) := by gcongr
            _ = 1 / (2 * (M : ℝ) * W) := by field_simp [hMpos.ne', hWpos.ne']; ring
        have hda2 : |a₂' - a₂| ≤ 1 / (2 * (M : ℝ) * W) := by
          refine (abs_l1Ramp_sub_le _ _).trans ?_
          rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos (by positivity : 0 < 128 * S),
            abs_of_pos hMpos]
          calc 2 * (|((A' : ℝ) + (B' : ℝ)) - ((A : ℝ) + (B : ℝ))| / (M : ℝ) / (128 * S))
              ≤ 2 * (1 / (M : ℝ) / (128 * S)) := by gcongr
            _ = 1 / (64 * (M : ℝ) * S) := by field_simp [hMpos.ne', hSpos.ne']; ring
            _ ≤ 1 / (2 * (M : ℝ) * W) := by
                have hmul : (M : ℝ) * W ≤ 6 * ((M : ℝ) * S) := by
                  have := mul_le_mul_of_nonneg_left hWleS hMpos.le
                  rw [← mul_assoc, mul_comm (M : ℝ) 6, mul_assoc] at this
                  exact this
                have hMSpos : 0 < (M : ℝ) * S := mul_pos hMpos hSpos
                exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (by linarith only [hmul, hMSpos])
        have hsp : gC' - gC = (a₁' - a₁) * a₂' + a₁ * (a₂' - a₂) := by
          dsimp only [gC', gC, a₁', a₁, a₂', a₂]; rw [l1GateClose_eq,
            l1GateClose_eq]; dsimp only [W, S]; ring
        rw [hsp]
        calc |(a₁' - a₁) * a₂' + a₁ * (a₂' - a₂)|
            ≤ |(a₁' - a₁) * a₂'| + |a₁ * (a₂' - a₂)| := abs_add_le _ _
          _ = |a₁' - a₁| * a₂' + a₁ * |a₂' - a₂| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha2'_bd.1, abs_of_nonneg ha1_bd.1]
          _ ≤ (1 / (2 * (M : ℝ) * W)) * 1 + 1 * (1 / (2 * (M : ℝ) * W)) :=
              add_le_add (mul_le_mul hda1 ha2'_bd.2 ha2'_bd.1 (by positivity))
                (mul_le_mul ha1_bd.2 hda2 (abs_nonneg _) zero_le_one)
          _ = 1 / ((M : ℝ) * W) := by field_simp [hMpos.ne', hWpos.ne']; ring
      have hdpC : |pC' - pC| ≤ 4 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
        dsimp only [pC', pC]
        rcases hAB_step with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
        · rw [hA, hB, sub_self, abs_zero]; positivity
        · rw [hA, hB]
          exact (abs_l1PolyClose_step_AB hk hM h4L hL hWpos hdiffA (hsum_cond A B hsumA)).1
        · rw [hA, hB, abs_sub_comm]
          rw [hB] at hdiffA' hsumA'
          exact (abs_l1PolyClose_step_AB hk hM h4L hL hWpos hdiffA'
            (hsum_cond A' B hsumA')).1
        · rw [hA, hB]
          exact (abs_l1PolyClose_step_AB hk hM h4L hL hWpos hdiffA (hsum_cond A B hsumA)).2
        · rw [hA, hB, abs_sub_comm]
          rw [hA] at hdiffA' hsumA'
          exact (abs_l1PolyClose_step_AB hk hM h4L hL hWpos hdiffA'
            (hsum_cond A B' hsumA')).2
      have hgC_bd : 0 ≤ gC ∧ gC ≤ 1 := by
        dsimp only [gC]; rw [l1GateClose_eq]
        have h1 := l1Ramp_bounds ((|(A : ℝ) - (B : ℝ)| / (M : ℝ)) / (4 * W))
        have h2 := l1Ramp_bounds ((((A : ℝ) + (B : ℝ)) / (M : ℝ)) / (128 * S))
        exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
      have hsp : gC' * (pC' - emp') - gC * (pC - emp) =
          (gC' - gC) * (pC' - emp') + gC * (pC' - pC) - gC * (emp' - emp) := by ring
      rw [hsp]
      have h1 : |(gC' - gC) * (pC' - emp')| ≤ 7 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
        rw [abs_mul]
        calc |gC' - gC| * |pC' - emp'|
            ≤ (1 / ((M : ℝ) * W)) * (7 * W * (k : ℝ) ^ (1 / 25 : ℝ)) := by gcongr
          _ = 7 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by field_simp [hMpos.ne', hWpos.ne']
      have h2 : |gC * (pC' - pC)| ≤ 4 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
        rw [abs_mul, abs_of_nonneg hgC_bd.1]
        exact (mul_le_mul_of_nonneg_right hgC_bd.2 (abs_nonneg _)).trans (by simpa using hdpC)
      have h3 : |gC * (emp' - emp)| ≤ 1 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
        rw [abs_mul, abs_of_nonneg hgC_bd.1]
        calc gC * |emp' - emp| ≤ 1 * (1 / (M : ℝ)) :=
          mul_le_mul hgC_bd.2 hdemp (abs_nonneg _) (by norm_num)
          _ ≤ 1 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by rw [one_mul, one_mul]; gcongr
      have hnn : 0 ≤ (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by positivity
      calc |(gC' - gC) * (pC' - emp') + gC * (pC' - pC) - gC * (emp' - emp)|
          ≤ 7 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) + 4 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) +
              1 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) :=
            (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
        _ = 12 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by ring
        _ ≤ 20 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by linarith only [hnn]
        _ = 20 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by ring
  have h1 : |emp' - emp| ≤ 1 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
    calc |emp' - emp| ≤ 1 / (M : ℝ) := hdemp
      _ ≤ 1 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by rw [one_mul]; gcongr
  have h2 : |wL * (gL' * (pL' - emp') - gL * (pL - emp))| ≤
    20 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
    rw [abs_mul, abs_of_nonneg hwL_bd.1]
    exact (mul_le_mul_of_nonneg_right hwL_bd.2 (abs_nonneg _)).trans (by simpa using hlight)
  have h3 : |wC * (gC' * (pC' - emp') - gC * (pC - emp))| ≤
    20 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
    rw [abs_mul, abs_of_nonneg hwC_bd.1]
    exact (mul_le_mul_of_nonneg_right hwC_bd.2 (abs_nonneg _)).trans (by simpa using hclose)
  have hnn : 0 ≤ (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by positivity
  calc |emp' - emp + wL * (gL' * (pL' - emp') - gL * (pL - emp)) +
          wC * (gC' * (pC' - emp') - gC * (pC - emp))|
      ≤ 1 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) + 20 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) +
          20 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    _ = 41 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by ring
    _ ≤ 100 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by linarith only [hnn]
    _ = 100 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by ring

private lemma occurrenceCount_update_step_l1 {α : Type*} [DecidableEq α] {M : ℕ}
    (x : Fin M → α) (i : Fin M) (c a : α) :
    occurrenceCount (Function.update x i c) a = occurrenceCount x a ∨
    occurrenceCount (Function.update x i c) a = occurrenceCount x a + 1 ∨
    occurrenceCount x a = occurrenceCount (Function.update x i c) a + 1 := by
  have hreal : (occurrenceCount (Function.update x i c) a : ℝ) - (occurrenceCount x a : ℝ) =
      (if c = a then (1 : ℝ) else 0) - (if x i = a then 1 else 0) := by
    rw [occurrenceCount_eq_sum, occurrenceCount_eq_sum, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i]
    · simp [Function.update_self]
    · intro j _ hji; simp [Function.update_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  set u1 := occurrenceCount (Function.update x i c) a
  set u0 := occurrenceCount x a
  by_cases hc : c = a <;> by_cases hx : x i = a <;> simp only [hc, hx, ↓reduceIte] at hreal
  · left; exact Nat.cast_injective (R := ℝ) (by linarith)
  · right; left; exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)
  · right; right; exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)
  · left; exact Nat.cast_injective (R := ℝ) (by linarith)

/-- Uniform bounded-differences theorem for `l1SplitTotal`: changing any single sample in any of
the four `M`-sample blocks `(x₁, y₁, x₂, y₂)` changes `l1SplitTotal` by at most
`2000 * k^(1/25) / M`. -/
theorem l1SplitTotal_bounded_diffs {k M L : ℕ} {b : ℝ}
    (hk : 2 ≤ k) (hM : 100 ≤ M) (hL1 : 1 ≤ L) (h4L : 4 * L ≤ M)
    (hlog : 1600 ≤ Real.log (k : ℝ)) (hL : (L : ℝ) ≤ Real.log (k : ℝ) / 800)
    (hb : 0 < b) (hMb : (M : ℝ) * b = (2 : ℝ) ^ (21 : ℕ) * Real.log (k : ℝ)) :
    (∀ x₁ y₁ x₂ y₂ (i : Fin M) (c : Fin k),
      |l1SplitTotal L b (Real.log (k : ℝ)) (Function.update x₁ i c) y₁ x₂ y₂ -
        l1SplitTotal L b (Real.log (k : ℝ)) x₁ y₁ x₂ y₂| ≤
          2000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ∧
    (∀ x₁ y₁ x₂ y₂ (i : Fin M) (c : Fin k),
      |l1SplitTotal L b (Real.log (k : ℝ)) x₁ (Function.update y₁ i c) x₂ y₂ -
        l1SplitTotal L b (Real.log (k : ℝ)) x₁ y₁ x₂ y₂| ≤
          2000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ∧
    (∀ x₁ y₁ x₂ y₂ (i : Fin M) (c : Fin k),
      |l1SplitTotal L b (Real.log (k : ℝ)) x₁ y₁ (Function.update x₂ i c) y₂ -
        l1SplitTotal L b (Real.log (k : ℝ)) x₁ y₁ x₂ y₂| ≤
          2000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ∧
    (∀ x₁ y₁ x₂ y₂ (i : Fin M) (c : Fin k),
      |l1SplitTotal L b (Real.log (k : ℝ)) x₁ y₁ x₂ (Function.update y₂ i c) -
        l1SplitTotal L b (Real.log (k : ℝ)) x₁ y₁ x₂ y₂| ≤
          2000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by
  have hsum_two : ∀ (g : Fin k → ℝ) (a₁ a₂ : Fin k) (C : ℝ), 0 ≤ C →
      (∀ a, a ≠ a₁ → a ≠ a₂ → g a = 0) → (∀ a, |g a| ≤ C) → |∑ a : Fin k, g a| ≤ 2 * C := by
    intro g a₁ a₂ C hC hzero hbd
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : ∑ a : Fin k, |g a| = ∑ a ∈ ({a₁, a₂} : Finset (Fin k)), |g a| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hzero a hnot.1 hnot.2, abs_zero]
    rw [hsub]
    calc ∑ a ∈ ({a₁, a₂} : Finset (Fin k)), |g a|
        ≤ ∑ _a ∈ ({a₁, a₂} : Finset (Fin k)), C := Finset.sum_le_sum fun a _ => hbd a
      _ = (({a₁, a₂} : Finset (Fin k)).card : ℝ) * C := by simp
      _ ≤ 2 * C := by
          gcongr
          have : ({a₁, a₂} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
          exact_mod_cast this
  have hocc_eq : ∀ (u : Fin M → Fin k) (i : Fin M) (c a : Fin k), a ≠ u i → a ≠ c →
      occurrenceCount (Function.update u i c) a = occurrenceCount u a := fun u i c a h1 h2 => by
    apply Nat.cast_injective (R := ℝ)
    rw [occurrenceCount_eq_sum, occurrenceCount_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [Function.update_self, h1.symm, h2.symm]
    · simp [Function.update_of_ne hji]
  have hpair_eq_l := paired_counts_update_eq_left (α := Fin k) (N := M)
  have hpair_eq_r := paired_counts_update_eq_right (α := Fin k) (N := M)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x₁ y₁ x₂ y₂ i c
    rw [l1SplitTotal_eq, l1SplitTotal_eq, ← Finset.sum_sub_distrib]
    refine (hsum_two _ (x₁ i) c (1000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) (by positivity)
      (fun a h1 h2 => by rw [hocc_eq x₁ i c a h1 h2, sub_self]) fun a => ?_).trans_eq (by ring)
    have hstep := occurrenceCount_update_step_l1 x₁ i c a
    have hsum1 : |((occurrenceCount (Function.update x₁ i c) a : ℝ) + (occurrenceCount y₁ a : ℝ)) -
        ((occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ))| ≤ 1 := by
      rcases hstep with h | h | h <;> rw [h] <;> push_cast <;> norm_num
    have hdiff1 : abs (|(occurrenceCount (Function.update x₁ i c) a : ℝ) -
      (occurrenceCount y₁ a : ℝ)| -
        |(occurrenceCount x₁ a : ℝ) - (occurrenceCount y₁ a : ℝ)|) ≤ 1 := by
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rcases hstep with h | h | h <;> rw [h] <;> push_cast <;> norm_num
    exact abs_l1SplitSym_step_first hk hM hL1 h4L hlog hL hb hMb hsum1 hdiff1
      (congrArg abs (pairedPosCount_sub_pairedNegCount x₂ y₂ a))
  · intro x₁ y₁ x₂ y₂ i c
    rw [l1SplitTotal_eq, l1SplitTotal_eq, ← Finset.sum_sub_distrib]
    refine (hsum_two _ (y₁ i) c (1000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) (by positivity)
      (fun a h1 h2 => by rw [hocc_eq y₁ i c a h1 h2, sub_self]) fun a => ?_).trans_eq (by ring)
    have hstep := occurrenceCount_update_step_l1 y₁ i c a
    have hsum1 : |((occurrenceCount x₁ a : ℝ) + (occurrenceCount (Function.update y₁ i c) a : ℝ)) -
        ((occurrenceCount x₁ a : ℝ) + (occurrenceCount y₁ a : ℝ))| ≤ 1 := by
      rcases hstep with h | h | h <;> rw [h] <;> push_cast <;> norm_num
    have hdiff1 : abs (|(occurrenceCount x₁ a : ℝ) -
      (occurrenceCount (Function.update y₁ i c) a : ℝ)| -
        |(occurrenceCount x₁ a : ℝ) - (occurrenceCount y₁ a : ℝ)|) ≤ 1 := by
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rcases hstep with h | h | h <;> rw [h] <;> push_cast <;> norm_num
    exact abs_l1SplitSym_step_first hk hM hL1 h4L hlog hL hb hMb hsum1 hdiff1
      (congrArg abs (pairedPosCount_sub_pairedNegCount x₂ y₂ a))
  · intro x₁ y₁ x₂ y₂ i c
    rw [l1SplitTotal_eq, l1SplitTotal_eq, ← Finset.sum_sub_distrib]
    refine (hsum_two _ (x₂ i) c (100 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) (by positivity)
      (fun a h1 h2 => by
        obtain ⟨hp, hn⟩ := hpair_eq_l x₂ y₂ i c a h1 h2
        rw [hocc_eq x₂ i c a h1 h2, hp, hn, sub_self]) fun a => ?_).trans (by
      have : 0 ≤ (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by positivity
      calc 2 * (100 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ))
          = 200 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by ring
        _ ≤ 2000 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by linarith
        _ = 2000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by ring)
    have hrs : (occurrenceCount (Function.update x₂ i c) a = occurrenceCount x₂ a ∧
        occurrenceCount y₂ a = occurrenceCount y₂ a) ∨
        (occurrenceCount (Function.update x₂ i c) a = occurrenceCount x₂ a + 1 ∧
        occurrenceCount y₂ a = occurrenceCount y₂ a) ∨
        (occurrenceCount x₂ a = occurrenceCount (Function.update x₂ i c) a + 1 ∧
        occurrenceCount y₂ a = occurrenceCount y₂ a) ∨
        (occurrenceCount (Function.update x₂ i c) a = occurrenceCount x₂ a ∧
        occurrenceCount y₂ a = occurrenceCount y₂ a + 1) ∨
        (occurrenceCount (Function.update x₂ i c) a = occurrenceCount x₂ a ∧
        occurrenceCount y₂ a = occurrenceCount y₂ a + 1) := by
      rcases occurrenceCount_update_step_l1 x₂ i c a with h | h | h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
    exact abs_l1SplitSym_step_second hk hM h4L hlog hL hb hMb
      (congrArg abs (pairedPosCount_sub_pairedNegCount x₂ y₂ a))
      (congrArg abs (pairedPosCount_sub_pairedNegCount (Function.update x₂ i c) y₂ a))
      hrs (paired_counts_update_left x₂ y₂ i c a)
  · intro x₁ y₁ x₂ y₂ i c
    rw [l1SplitTotal_eq, l1SplitTotal_eq, ← Finset.sum_sub_distrib]
    refine (hsum_two _ (y₂ i) c (100 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) (by positivity)
      (fun a h1 h2 => by
        obtain ⟨hp, hn⟩ := hpair_eq_r x₂ y₂ i c a h1 h2
        rw [hocc_eq y₂ i c a h1 h2, hp, hn, sub_self]) fun a => ?_).trans (by
      have : 0 ≤ (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by positivity
      calc 2 * (100 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ))
          = 200 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by ring
        _ ≤ 2000 * ((k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by linarith
        _ = 2000 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by ring)
    have hrs : (occurrenceCount x₂ a = occurrenceCount x₂ a ∧
        occurrenceCount (Function.update y₂ i c) a = occurrenceCount y₂ a) ∨
        (occurrenceCount x₂ a = occurrenceCount x₂ a + 1 ∧
        occurrenceCount (Function.update y₂ i c) a = occurrenceCount y₂ a) ∨
        (occurrenceCount x₂ a = occurrenceCount x₂ a + 1 ∧
        occurrenceCount (Function.update y₂ i c) a = occurrenceCount y₂ a) ∨
        (occurrenceCount x₂ a = occurrenceCount x₂ a ∧
        occurrenceCount (Function.update y₂ i c) a = occurrenceCount y₂ a + 1) ∨
        (occurrenceCount x₂ a = occurrenceCount x₂ a ∧
        occurrenceCount y₂ a = occurrenceCount (Function.update y₂ i c) a + 1) := by
      rcases occurrenceCount_update_step_l1 y₂ i c a with h | h | h
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))
    exact abs_l1SplitSym_step_second hk hM h4L hlog hL hb hMb
      (congrArg abs (pairedPosCount_sub_pairedNegCount x₂ y₂ a))
      (congrArg abs (pairedPosCount_sub_pairedNegCount x₂ (Function.update y₂ i c) a))
      hrs (paired_counts_update_right x₂ y₂ i c a)

end

end Papers.arxiv_2403_09033
