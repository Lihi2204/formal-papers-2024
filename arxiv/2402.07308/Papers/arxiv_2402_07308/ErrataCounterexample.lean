module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Hanche-Olsen, Helge Holden, "The
   Aubin-Lions-Dubinskii theorems on compactness in Bochner spaces", arXiv:2402.07308,
   https://arxiv.org/abs/2402.07308. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harald Hanche-Olsen and Helge Holden,
"The Aubin-Lions-Dubinskii theorems on compactness in Bochner spaces", arXiv:2402.07308 (v2),
https://arxiv.org/abs/2402.07308 (published in Pure and Applied Functional Analysis, Vol. 9,
No. 5, pp. 1133-1144, 2024). Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import PaperLib.Analysis.BochnerCompactness.ConeCompactness

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample for the Zero-Exponent Misprint in Section 1 (`p₁ = 1/2`)

Line 239 of `main.tex` (`arXiv:2402.07308v2`) states the
Dubinskiĭ–Barrett–Süli compactness theorem for exponents `p, p₁ ∈ [0, ∞]` with `(p, p₁) ≠ (∞, 1)`,
rather than the sharp range `p, p₁ ∈ [1, ∞]` with `(p, p₁) ≠ (∞, 1)` from Barrett and Süli
(2012, Theorem 2.1).

This module constructs an explicit sequence `(wₙ)_{n ≥ 1}` of continuous piecewise-linear functions
on `(0, 1)` taking values in the compactly gauged cone `M = ℝ ⊆ A₀ = ℝ ⊆ A₁ = ℝ` (with
`T = 1`, `p = 1`, `p₁ = 1/2`) such that:
1. `wₙ` is uniformly bounded in `L¹(0, 1; ℝ)` (`‖wₙ‖_{L¹(0, 1)} ≤ 1`);
2. each `wₙ` is the Bochner primitive of a piecewise-constant derivative `gₙ` on `(0, 1)` whose
   `1/2`-quasi-integral `∫₀¹ |gₙ(t)|^{1/2} dt` is uniformly bounded (`≤ 1`) and tends to `0`;
3. yet `‖wₘ - wₙ‖_{L¹(0, 1)} ≥ 1 / 2` for all distinct `m, n ≥ 1`, so `{wₙ | n ≥ 1}` is not
   totally bounded in `L¹(0, 1; ℝ)`.

## Main declarations

* `Papers.arxiv_2402_07308.smoothedRademacher`: continuous piecewise-linear regularization `wₙ` of
  the `n`-th Rademacher function on `[0, 1]`.
* `Papers.arxiv_2402_07308.smoothedRademacherDeriv`: piecewise-constant derivative `gₙ` of `wₙ`.
* `Papers.arxiv_2402_07308.dubinskii_barrett_suli_zero_exponent_counterexample`: full
  counterexample showing that the `[0, ∞]` exponent range at line 239 of
  `main.tex` fails at `p = 1`, `p₁ = 1/2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.07308v2`), Section 1,
line 239
(`\begin{theorem*}[{\cite[Thm.~1, p.\ 229]{dubinskii-1965}, \cite[Thm.\ 2.1]{barrett-suli-2012}}]`).

## Formalization Notes

Documents and disproves the `[0, ∞]` exponent range at line 239 of
`main.tex` (`arXiv:2402.07308v2`); see
`README.md#formalization-notes` and `Introduction.lean` (`dubinskii_barrett_suli_compactness`)
for the sharp repaired theorem on `[1, ∞]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07308

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section RademacherCounterexample

/-- Half-width `ηₙ = 2^{-(3n + 2)}` of each smoothing ramp in scaled coordinates `x = 2ⁿ t`. -/
private def rampHalfWidth (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (3 * n + 2)

private lemma rampHalfWidth_pos (n : ℕ) : 0 < rampHalfWidth n := by
  dsimp only [rampHalfWidth]; positivity

private lemma rampHalfWidth_le_quarter (n : ℕ) : rampHalfWidth n ≤ 1 / 4 := by
  dsimp only [rampHalfWidth]
  have hpow : (2⁻¹ : ℝ) ^ (3 * n + 2) ≤ (2⁻¹ : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith [show ((2⁻¹ : ℝ) ^ 2) = 1 / 4 by norm_num]

/-- Nearest nonnegative integer to `x : ℝ`. -/
private def roundNat (x : ℝ) : ℕ := (round x).toNat

private lemma measurable_roundNat : Measurable roundNat := by
  have hround : Measurable (round : ℝ → ℤ) := by
    have heq : (round : ℝ → ℤ) = fun x ↦ ⌊x + 1 / 2⌋ := funext round_eq
    rw [heq]
    exact Int.measurable_floor.comp (measurable_id.add measurable_const)
  exact (Measurable.of_discrete (f := Int.toNat)).comp hround

private lemma measurable_floorNat : Measurable (Nat.floor : ℝ → ℕ) :=
  Nat.measurable_floor

private lemma roundNat_eq_of_abs_sub_le_quarter {x : ℝ} {m : ℕ} (h : |x - (m : ℝ)| ≤ 1 / 4) :
    roundNat x = m := by
  rw [abs_le] at h
  have hround : round x = (m : ℤ) :=
    round_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  dsimp only [roundNat]
  rw [hround]
  exact Int.toNat_natCast m

/-- Rescaled piecewise-linear Rademacher profile `φₙ : ℝ → ℝ`, equal to `(-1)^k` away from
interior integers `m ∈ {1, ..., 2ⁿ - 1}` and linear with slope `(-1)^m / ηₙ` on
`[m - ηₙ, m + ηₙ]`. -/
private def rescaledRademacher (n : ℕ) (x : ℝ) : ℝ :=
  let m : ℕ := roundNat x
  if 1 ≤ m ∧ m < 2 ^ n ∧ |x - (m : ℝ)| ≤ rampHalfWidth n then
    (-1 : ℝ) ^ m * ((x - (m : ℝ)) / rampHalfWidth n)
  else
    (-1 : ℝ) ^ min (Nat.floor x) (2 ^ n - 1)

/-- Rescaled derivative `φₙ' : ℝ → ℝ`, equal to `(-1)^m / ηₙ` on `(m - ηₙ, m + ηₙ)` for
`1 ≤ m < 2ⁿ` and `0` elsewhere. -/
private def rescaledRademacherDeriv (n : ℕ) (x : ℝ) : ℝ :=
  let m : ℕ := roundNat x
  if 1 ≤ m ∧ m < 2 ^ n ∧ |x - (m : ℝ)| < rampHalfWidth n then
    (-1 : ℝ) ^ m / rampHalfWidth n
  else
    0

/-- Unsmoothed `n`-th Rademacher function `rₙ(t) = (-1)^{⌊2ⁿ t⌋}` on `[0, 1)`. -/
private def unsmoothedRademacher (n : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ Nat.floor (t * (2 : ℝ) ^ n)

/-- Continuous piecewise-linear regularization `wₙ(t) = φₙ(2ⁿ t)` of the `n`-th Rademacher
function on `(0, 1)`. -/
def smoothedRademacher (n : ℕ) (t : ℝ) : ℝ :=
  rescaledRademacher n (t * (2 : ℝ) ^ n)

/-- Piecewise-constant derivative `gₙ(t) = 2ⁿ φₙ'(2ⁿ t)` of `smoothedRademacher n` on `(0, 1)`. -/
def smoothedRademacherDeriv (n : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ n * rescaledRademacherDeriv n (t * (2 : ℝ) ^ n)

private lemma abs_rescaledRademacher_le_one (n : ℕ) (x : ℝ) :
    |rescaledRademacher n x| ≤ 1 := by
  dsimp only [rescaledRademacher]
  split_ifs with h
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_div, abs_of_pos (rampHalfWidth_pos n)]
    exact (div_le_one (rampHalfWidth_pos n)).mpr h.2.2
  · rw [abs_pow, abs_neg, abs_one, one_pow]

/-- Pointwise bound `|wₙ(t)| ≤ 1` for all `n : ℕ` and `t : ℝ`. -/
theorem abs_smoothedRademacher_le_one (n : ℕ) (t : ℝ) :
    |smoothedRademacher n t| ≤ 1 :=
  abs_rescaledRademacher_le_one n (t * (2 : ℝ) ^ n)

private lemma hasDerivAt_rescaledRademacher_on_ramp {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ n)
    {x : ℝ} (hx : |x - (m : ℝ)| < rampHalfWidth n) :
    HasDerivAt (rescaledRademacher n) (rescaledRademacherDeriv n x) x := by
  have hη : rampHalfWidth n ≤ 1 / 4 := rampHalfWidth_le_quarter n
  have hround : roundNat x = m := roundNat_eq_of_abs_sub_le_quarter (hx.le.trans hη)
  have hderiv_val : rescaledRademacherDeriv n x = (-1 : ℝ) ^ m / rampHalfWidth n := by
    dsimp only [rescaledRademacherDeriv]
    split_ifs with hcond
    · rw [hround]
    · exfalso; apply hcond; rw [hround]; exact ⟨hm1, hm2, hx⟩
  rw [hderiv_val]
  have hev : rescaledRademacher n =ᶠ[𝓝 x]
      fun y ↦ (-1 : ℝ) ^ m * ((y - (m : ℝ)) / rampHalfWidth n) := by
    have hopen : IsOpen {y : ℝ | |y - (m : ℝ)| < rampHalfWidth n} :=
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hry : roundNat y = m := roundNat_eq_of_abs_sub_le_quarter (hy.le.trans hη)
    dsimp only [rescaledRademacher]
    split_ifs with hcond
    · rw [hry]
    · exfalso; apply hcond; rw [hry]; exact ⟨hm1, hm2, hy.le⟩
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  exact (((hasDerivAt_id x).sub_const (m : ℝ)).div_const (rampHalfWidth n) |>.const_mul
    ((-1 : ℝ) ^ m)).congr_deriv (by ring)

private lemma hasDerivAt_rescaledRademacher_off_ramp {n : ℕ} {x : ℝ} (hx0 : 0 < x)
    (hxN : x < (2 : ℝ) ^ n)
    (hoff : ∀ m : ℕ, 1 ≤ m → m < 2 ^ n → rampHalfWidth n < |x - (m : ℝ)|) :
    HasDerivAt (rescaledRademacher n) (rescaledRademacherDeriv n x) x := by
  have hη_pos : 0 < rampHalfWidth n := rampHalfWidth_pos n
  have hnot_int : ∀ m : ℕ, x ≠ (m : ℝ) := by
    intro m hxm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp at hxm; linarith
    · by_cases hmN : m < 2 ^ n
      · have h1 := hoff m (Nat.one_le_iff_ne_zero.mpr hm0) hmN
        rw [hxm, sub_self, abs_zero] at h1
        linarith
      · push Not at hmN
        have h2 : ((2 : ℝ) ^ n) ≤ (m : ℝ) := by exact_mod_cast hmN
        linarith
  let k : ℕ := Nat.floor x
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx0.le
  have hk_lt : (k : ℝ) < x := lt_of_le_of_ne hk_le (Ne.symm (hnot_int k))
  have hx_lt_k1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk_lt_N : k < 2 ^ n := by
    have h1 : (k : ℝ) < (2 : ℝ) ^ n := hk_lt.trans hxN
    exact_mod_cast h1
  let lo : ℝ := if k = 0 then 0 else (k : ℝ) + rampHalfWidth n
  let hi : ℝ := if k + 1 = 2 ^ n then (2 : ℝ) ^ n else (k : ℝ) + 1 - rampHalfWidth n
  have hlo_lt_x : lo < x := by
    dsimp only [lo]
    split_ifs with hk0
    · exact hx0
    · have h1 := hoff k (Nat.one_le_iff_ne_zero.mpr hk0) hk_lt_N
      rw [abs_of_pos (sub_pos.mpr hk_lt)] at h1
      linarith
  have hx_lt_hi : x < hi := by
    dsimp only [hi]
    split_ifs with hk1N
    · exact hxN
    · have h1 := hoff (k + 1) (by omega) (by omega)
      have hsub : x - ((k + 1 : ℕ) : ℝ) < 0 := by push_cast; linarith
      rw [abs_of_neg hsub] at h1
      push_cast at h1
      linarith
  have hy_prop : ∀ y ∈ Ioo lo hi,
      (k : ℝ) ≤ y ∧ y < (k : ℝ) + 1 ∧
      ∀ m : ℕ, 1 ≤ m → m < 2 ^ n → rampHalfWidth n < |y - (m : ℝ)| := by
    intro y hy
    have hky : (k : ℝ) ≤ y := by
      dsimp only [lo] at hy
      split_ifs at hy with hk0
      · simp [hk0]; linarith [hy.1]
      · linarith [hy.1]
    have hyk1 : y < (k : ℝ) + 1 := by
      dsimp only [hi] at hy
      split_ifs at hy with hk1N
      · have hcast : ((k + 1 : ℕ) : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hk1N
        push_cast at hcast
        linarith [hy.2]
      · linarith [hy.2]
    refine ⟨hky, hyk1, fun m hm1 hmN ↦ ?_⟩
    by_cases hmk : m ≤ k
    · have hk0 : k ≠ 0 := by omega
      have hlo : lo = (k : ℝ) + rampHalfWidth n := by dsimp only [lo]; simp [hk0]
      have hmk' : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
      have hpos : rampHalfWidth n < y - (m : ℝ) := by linarith [hy.1]
      exact hpos.trans_le (le_abs_self _)
    · have hk1m : k + 1 ≤ m := by omega
      have hk1N : k + 1 ≠ 2 ^ n := by omega
      have hhi : hi = (k : ℝ) + 1 - rampHalfWidth n := by dsimp only [hi]; simp [hk1N]
      have hm' : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk1m
      push_cast at hm'
      have hpos : rampHalfWidth n < (m : ℝ) - y := by linarith [hy.2]
      rw [abs_sub_comm]
      exact hpos.trans_le (le_abs_self _)
  have hx_mem : x ∈ Ioo lo hi := ⟨hlo_lt_x, hx_lt_hi⟩
  have hderiv_val : rescaledRademacherDeriv n x = 0 := by
    dsimp only [rescaledRademacherDeriv]
    split_ifs with hcond
    · exfalso; linarith [(hy_prop x hx_mem).2.2 (roundNat x) hcond.1 hcond.2.1]
    · rfl
  rw [hderiv_val]
  have hev : rescaledRademacher n =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) ^ k := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
    obtain ⟨hky, hyk1, hym⟩ := hy_prop y hy
    have hy_nn : 0 ≤ y := (Nat.cast_nonneg k).trans hky
    dsimp only [rescaledRademacher]
    split_ifs with hcond
    · exfalso; linarith [hym (roundNat y) hcond.1 hcond.2.1]
    · have hfl : Nat.floor y = k := (Nat.floor_eq_iff hy_nn).mpr ⟨hky, hyk1⟩
      rw [hfl, Nat.min_eq_left (by omega)]
  exact (hasDerivAt_const x ((-1 : ℝ) ^ k)).congr_of_eventuallyEq hev

/-- Partition points `0 = a₀ ≤ a₁ ≤ ... ≤ a_{2^{n+1}-1} = 2ⁿ` separating flat and ramp intervals
of `rescaledRademacher n` on `[0, 2ⁿ]`. -/
private def gridPt (n j : ℕ) : ℝ :=
  let k := j / 2
  if j % 2 = 0 then
    if k = 0 then 0 else (k : ℝ) + rampHalfWidth n
  else
    if k + 1 = 2 ^ n then (2 : ℝ) ^ n else (k : ℝ) + 1 - rampHalfWidth n

private lemma gridPt_zero (n : ℕ) : gridPt n 0 = 0 := by simp [gridPt]

private lemma gridPt_top {n : ℕ} (_hn : 1 ≤ n) : gridPt n (2 ^ (n + 1) - 1) = (2 : ℝ) ^ n := by
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  dsimp only [gridPt]
  have hmod : (2 ^ (n + 1) - 1) % 2 ≠ 0 := by omega
  have hdiv : (2 ^ (n + 1) - 1) / 2 + 1 = 2 ^ n := by omega
  simp only [hmod, hdiv, ↓reduceIte]

private lemma gridPt_nonneg (n j : ℕ) : 0 ≤ gridPt n j := by
  have hη_pos : 0 < rampHalfWidth n := rampHalfWidth_pos n
  have hη_le : rampHalfWidth n ≤ 1 / 4 := rampHalfWidth_le_quarter n
  have hk_nn : (0 : ℝ) ≤ (j / 2 : ℕ) := Nat.cast_nonneg _
  have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  dsimp only [gridPt]
  split_ifs <;> linarith

private lemma gridPt_le_two_pow {n j : ℕ} (hj : j < 2 ^ (n + 1)) : gridPt n j ≤ (2 : ℝ) ^ n := by
  have hη_pos : 0 < rampHalfWidth n := rampHalfWidth_pos n
  have hη_le : rampHalfWidth n ≤ 1 / 4 := rampHalfWidth_le_quarter n
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  dsimp only [gridPt]
  split_ifs with hev hk0 hk1N
  · positivity
  · have hcast : ((j / 2 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (show j / 2 + 1 ≤ 2 ^ n by omega)
    push_cast at hcast; linarith
  · exact le_rfl
  · have hcast : ((j / 2 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (show j / 2 + 1 ≤ 2 ^ n by omega)
    push_cast at hcast; linarith

private lemma gridPt_mono {n j : ℕ} (hj : j + 1 < 2 ^ (n + 1)) :
    gridPt n j ≤ gridPt n (j + 1) := by
  have hη_pos : 0 < rampHalfWidth n := rampHalfWidth_pos n
  have hη_le : rampHalfWidth n ≤ 1 / 4 := rampHalfWidth_le_quarter n
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  dsimp only [gridPt]
  by_cases hev : j % 2 = 0
  · have hmod1 : ¬ (j + 1) % 2 = 0 := by omega
    have hdiv1 : (j + 1) / 2 = j / 2 := by omega
    simp only [hev, hmod1, hdiv1, ↓reduceIte]
    set k := j / 2
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      split_ifs with hk1N
      · positivity
      · simp; linarith
    · simp only [hk0, ↓reduceIte]
      split_ifs with hk1N
      · have hcast : ((k + 1 : ℕ) : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hk1N
        push_cast at hcast; linarith
      · linarith
  · have hmod1 : (j + 1) % 2 = 0 := by omega
    have hdiv1 : (j + 1) / 2 = j / 2 + 1 := by omega
    have hk1N : ¬ j / 2 + 1 = 2 ^ n := by omega
    have hk10 : ¬ j / 2 + 1 = 0 := by omega
    simp only [hev, hmod1, hdiv1, hk1N, hk10, ↓reduceIte]
    push_cast
    linarith

private lemma integral_rescaledRademacherDeriv_partial {n j : ℕ} (hj : j + 1 < 2 ^ (n + 1))
    {y : ℝ} (hlo : gridPt n j ≤ y) (hhi : y ≤ gridPt n (j + 1)) :
    ∫ x in gridPt n j..y, rescaledRademacherDeriv n x =
      rescaledRademacher n y - rescaledRademacher n (gridPt n j) := by
  have hη_pos : 0 < rampHalfWidth n := rampHalfWidth_pos n
  have hη_le : rampHalfWidth n ≤ 1 / 4 := rampHalfWidth_le_quarter n
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  by_cases hev : j % 2 = 0
  · set k := j / 2
    have hkN : k < 2 ^ n := by omega
    have hlo_eq : gridPt n j = if k = 0 then 0 else (k : ℝ) + rampHalfWidth n := by
      simp [gridPt, hev, k]
    have hhi_eq : gridPt n (j + 1) =
        if k + 1 = 2 ^ n then (2 : ℝ) ^ n else (k : ℝ) + 1 - rampHalfWidth n := by
      have hmod1 : ¬ (j + 1) % 2 = 0 := by omega
      have hdiv1 : (j + 1) / 2 = k := by omega
      simp [gridPt, hmod1, hdiv1]
    have hval_on : ∀ x ∈ Icc (gridPt n j) (gridPt n (j + 1)),
        rescaledRademacher n x = (-1 : ℝ) ^ k := by
      intro x hx
      rw [hlo_eq, hhi_eq] at hx
      have hkx : (k : ℝ) ≤ x := by
        rcases eq_or_ne k 0 with hk0 | hk0
        · simp only [hk0, ↓reduceIte, Nat.cast_zero] at hx ⊢; exact hx.1
        · simp only [hk0, ↓reduceIte] at hx; linarith [hx.1]
      have hx_nn : 0 ≤ x := (Nat.cast_nonneg k).trans hkx
      have hxk1 : x < (k : ℝ) + 1 ∨ (k + 1 = 2 ^ n ∧ x = (2 : ℝ) ^ n) := by
        rcases eq_or_ne (k + 1) (2 ^ n) with hk1N | hk1N
        · simp only [hk1N, ↓reduceIte] at hx
          rcases lt_or_eq_of_le hx.2 with hlt | heq
          · left; have hc : ((k + 1 : ℕ) : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hk1N
            push_cast at hc; linarith
          · right; exact ⟨hk1N, heq⟩
        · simp only [hk1N, ↓reduceIte] at hx; left; linarith [hx.2]
      dsimp only [rescaledRademacher]
      split_ifs with hcond
      · rcases hcond with ⟨hm1, hmN, hmle⟩
        have hround_eq : roundNat x = k ∨ roundNat x = k + 1 := by
          have habs_q : |x - (roundNat x : ℝ)| ≤ 1 / 4 := hmle.trans hη_le
          rw [abs_le] at habs_q
          have hxk1_le : x ≤ (k : ℝ) + 1 := by
            rcases hxk1 with hlt | ⟨hk1N, heq⟩
            · exact hlt.le
            · have hcast : ((k + 1 : ℕ) : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hk1N
              push_cast at hcast
              linarith
          have hlt_hi : roundNat x < k + 2 := by
            have hcast : (roundNat x : ℝ) < ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
            exact Nat.cast_lt.mp hcast
          have hlt_lo : k < roundNat x + 1 := by
            have hcast : (k : ℝ) < ((roundNat x + 1 : ℕ) : ℝ) := by push_cast; linarith
            exact Nat.cast_lt.mp hcast
          omega
        rcases hround_eq with hrk | hrk1
        · have hk0 : k ≠ 0 := by omega
          simp only [hk0, ↓reduceIte] at hx
          rw [hrk] at hmle ⊢
          have hx_eq : x = (k : ℝ) + rampHalfWidth n := by
            rw [abs_le] at hmle; linarith [hx.1, hmle.2]
          rw [hx_eq, add_sub_cancel_left, div_self hη_pos.ne', mul_one]
        · have hk1N : k + 1 ≠ 2 ^ n := by omega
          simp only [hk1N, ↓reduceIte] at hx
          rw [hrk1] at hmle ⊢
          have hx_eq : x = (k : ℝ) + 1 - rampHalfWidth n := by
            push_cast at hmle; rw [abs_le] at hmle; linarith [hx.2, hmle.1]
          have hnum : (x - ((k + 1 : ℕ) : ℝ)) / rampHalfWidth n = -1 := by
            push_cast; rw [hx_eq, div_eq_iff hη_pos.ne']; ring
          rw [hnum, pow_succ]; ring
      · rcases hxk1 with hlt | ⟨hk1N, heq⟩
        · have hfl : Nat.floor x = k := (Nat.floor_eq_iff hx_nn).mpr ⟨hkx, hlt⟩
          rw [hfl, Nat.min_eq_left (by omega)]
        · have hfl : Nat.floor x = 2 ^ n := by
            rw [heq]; exact_mod_cast Nat.floor_natCast (2 ^ n)
          rw [hfl, min_eq_right (by omega), show 2 ^ n - 1 = k by omega]
    have hderiv_on : ∀ x ∈ Ioo (gridPt n j) y,
        HasDerivAt (rescaledRademacher n) (rescaledRademacherDeriv n x) x := by
      intro x hx
      have hx' : x ∈ Ioo (gridPt n j) (gridPt n (j + 1)) := ⟨hx.1, hx.2.trans_le hhi⟩
      refine hasDerivAt_rescaledRademacher_off_ramp
        ((gridPt_nonneg n j).trans_lt hx'.1) (hx'.2.trans_le (gridPt_le_two_pow hj)) ?_
      intro m hm1 hmN
      rw [hlo_eq, hhi_eq] at hx'
      by_cases hmk : m ≤ k
      · have hk0 : k ≠ 0 := by omega
        simp only [hk0, ↓reduceIte] at hx'
        have hm' : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
        have hpos : rampHalfWidth n < x - (m : ℝ) := by linarith [hx'.1]
        exact hpos.trans_le (le_abs_self _)
      · have hk1N : k + 1 ≠ 2 ^ n := by omega
        simp only [hk1N, ↓reduceIte] at hx'
        have hm' : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hm'
        have hpos : rampHalfWidth n < (m : ℝ) - x := by linarith [hx'.2]
        rw [abs_sub_comm]
        exact hpos.trans_le (le_abs_self _)
    have hint : IntervalIntegrable (rescaledRademacherDeriv n) volume (gridPt n j) y := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [uIoc_of_le hlo]
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton y))] with x hx hne
      have hioo : x ∈ Ioo (gridPt n j) y := ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
      have hd := hderiv_on x hioo
      have hd0 : HasDerivAt (rescaledRademacher n) 0 x :=
        (hasDerivAt_const x ((-1 : ℝ) ^ k)).congr_of_eventuallyEq <| by
          filter_upwards [isOpen_Ioo.mem_nhds hioo] with z hz using
            hval_on z ⟨hz.1.le, hz.2.le.trans hhi⟩
      exact hd0.unique hd
    have hcont : ContinuousOn (rescaledRademacher n) (Icc (gridPt n j) y) :=
      continuousOn_const.congr fun x hx ↦ hval_on x ⟨hx.1, hx.2.trans hhi⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlo hcont hderiv_on hint
  · set m := j / 2 + 1
    have hm1 : 1 ≤ m := by omega
    have hmN : m < 2 ^ n := by omega
    have hlo_eq : gridPt n j = (m : ℝ) - rampHalfWidth n := by
      have hm_cast : (m : ℝ) = (j / 2 : ℕ) + 1 := by push_cast [m]; ring
      dsimp only [gridPt]
      have hk1N : ¬ j / 2 + 1 = 2 ^ n := by omega
      simp only [hev, hk1N, ↓reduceIte, hm_cast]
    have hhi_eq : gridPt n (j + 1) = (m : ℝ) + rampHalfWidth n := by
      have hmod1 : (j + 1) % 2 = 0 := by omega
      have hdiv1 : (j + 1) / 2 = m := by omega
      have hm0 : ¬ m = 0 := by omega
      dsimp only [gridPt]
      simp only [hmod1, hdiv1, hm0, ↓reduceIte]
    have hval_on : ∀ x ∈ Icc (gridPt n j) (gridPt n (j + 1)),
        rescaledRademacher n x = (-1 : ℝ) ^ m * ((x - (m : ℝ)) / rampHalfWidth n) := by
      intro x hx
      rw [hlo_eq, hhi_eq] at hx
      have habs : |x - (m : ℝ)| ≤ rampHalfWidth n :=
        abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hround : roundNat x = m := roundNat_eq_of_abs_sub_le_quarter (habs.trans hη_le)
      dsimp only [rescaledRademacher]
      split_ifs with hcond
      · rw [hround]
      · exfalso; apply hcond; rw [hround]; exact ⟨hm1, hmN, habs⟩
    have hderiv_on : ∀ x ∈ Ioo (gridPt n j) y,
        HasDerivAt (rescaledRademacher n) (rescaledRademacherDeriv n x) x := by
      intro x hx
      have hx' : x ∈ Ioo (gridPt n j) (gridPt n (j + 1)) := ⟨hx.1, hx.2.trans_le hhi⟩
      rw [hlo_eq, hhi_eq] at hx'
      have habs : |x - (m : ℝ)| < rampHalfWidth n :=
        abs_lt.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      exact hasDerivAt_rescaledRademacher_on_ramp hm1 hmN habs
    have hint : IntervalIntegrable (rescaledRademacherDeriv n) volume (gridPt n j) y := by
      refine (intervalIntegrable_const (c := (-1 : ℝ) ^ m / rampHalfWidth n)).congr_ae ?_
      rw [uIoc_of_le hlo]
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton y))] with x hx hne
      have hioo : x ∈ Ioo (gridPt n j) (gridPt n (j + 1)) :=
        ⟨hx.1, (lt_of_le_of_ne hx.2 hne).trans_le hhi⟩
      rw [hlo_eq, hhi_eq] at hioo
      have habs : |x - (m : ℝ)| < rampHalfWidth n :=
        abs_lt.mpr ⟨by linarith [hioo.1], by linarith [hioo.2]⟩
      have hround : roundNat x = m := roundNat_eq_of_abs_sub_le_quarter (habs.le.trans hη_le)
      dsimp only [rescaledRademacherDeriv]
      split_ifs with hcond
      · rw [hround]
      · exfalso; apply hcond; rw [hround]; exact ⟨hm1, hmN, habs⟩
    have hcont : ContinuousOn (rescaledRademacher n) (Icc (gridPt n j) y) := by
      have haff : Continuous (fun x : ℝ ↦ (-1 : ℝ) ^ m * ((x - (m : ℝ)) / rampHalfWidth n)) :=
        continuous_const.mul ((continuous_id.sub continuous_const).div_const _)
      exact haff.continuousOn.congr fun x hx ↦ hval_on x ⟨hx.1, hx.2.trans hhi⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlo hcont hderiv_on hint

private lemma measurable_rescaledRademacherDeriv (n : ℕ) :
    Measurable (rescaledRademacherDeriv n) := by
  unfold rescaledRademacherDeriv
  have hcast : Measurable (fun x : ℝ ↦ (roundNat x : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_roundNat
  refine Measurable.ite ?_ ?_ measurable_const
  · rw [Set.ofPred_and, Set.ofPred_and]
    refine MeasurableSet.inter (measurableSet_le measurable_const measurable_roundNat) ?_
    refine MeasurableSet.inter (measurableSet_lt measurable_roundNat measurable_const) ?_
    exact measurableSet_lt ((measurable_id.sub hcast).norm) measurable_const
  · exact (measurable_const.pow measurable_roundNat).div measurable_const

private lemma measurable_smoothedRademacher (k : ℕ) : Measurable (smoothedRademacher k) := by
  have hr : Measurable (fun t : ℝ ↦ roundNat (t * (2 : ℝ) ^ k)) :=
    measurable_roundNat.comp (measurable_id.mul measurable_const)
  have hcast : Measurable (fun t : ℝ ↦ (roundNat (t * (2 : ℝ) ^ k) : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hr
  have hfl : Measurable (fun t : ℝ ↦ Nat.floor (t * (2 : ℝ) ^ k)) :=
    measurable_floorNat.comp (measurable_id.mul measurable_const)
  unfold smoothedRademacher rescaledRademacher
  refine Measurable.ite ?_ ?_ (measurable_const.pow (hfl.min measurable_const))
  · rw [Set.ofPred_and, Set.ofPred_and]
    refine MeasurableSet.inter (measurableSet_le measurable_const hr) ?_
    refine MeasurableSet.inter (measurableSet_lt hr measurable_const) ?_
    exact measurableSet_le
      (((measurable_id.mul measurable_const).sub hcast).norm) measurable_const
  · exact (measurable_const.pow hr).mul
      (((measurable_id.mul measurable_const).sub hcast).div measurable_const)

/-- `L¹(0, 1; ℝ)` membership of `smoothedRademacher k` for every `k : ℕ`. -/
theorem memLp_smoothedRademacher (k : ℕ) :
    MemLp (smoothedRademacher k) 1 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_one_iff_integrable.mpr <| Measure.integrableOn_of_bounded (measure_Ioo_lt_top.ne)
    (measurable_smoothedRademacher k).aestronglyMeasurable (M := 1)
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]; exact abs_smoothedRademacher_le_one k t)

private lemma abs_rescaledRademacherDeriv_le (n : ℕ) (x : ℝ) :
    |rescaledRademacherDeriv n x| ≤ (2 : ℝ) ^ (3 * n + 2) := by
  dsimp only [rescaledRademacherDeriv]
  split_ifs with h
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (rampHalfWidth_pos n)]
    dsimp only [rampHalfWidth]
    rw [inv_pow, one_div, inv_inv]
  · simp

private lemma integrable_rescaledRademacherDeriv (n : ℕ) :
    IntegrableOn (rescaledRademacherDeriv n) (Ioo 0 ((2 : ℝ) ^ n)) := by
  refine Measure.integrableOn_of_bounded (measure_Ioo_lt_top.ne)
    (measurable_rescaledRademacherDeriv n).aestronglyMeasurable
    (M := (2 : ℝ) ^ (3 * n + 2)) ?_
  filter_upwards with x
  exact abs_rescaledRademacherDeriv_le n x

private lemma integral_rescaledRademacherDeriv_eq_sub {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy0 : 0 ≤ y) (hyN : y ≤ (2 : ℝ) ^ n) :
    ∫ x in (0 : ℝ)..y, rescaledRademacherDeriv n x =
      rescaledRademacher n y - rescaledRademacher n 0 := by
  have hN_pos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  let S : Finset ℕ := (Finset.range (2 ^ (n + 1))).filter (fun j ↦ gridPt n j ≤ y)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simpa [gridPt_zero] using hy0⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  set j : ℕ := S.max' hSne
  have hjS : j ∈ S := Finset.max'_mem S hSne
  have hj_lt : j < 2 ^ (n + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hjS).1
  have hj_le_y : gridPt n j ≤ y := (Finset.mem_filter.mp hjS).2
  have hint_full : IntervalIntegrable (rescaledRademacherDeriv n) volume 0 ((2 : ℝ) ^ n) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
    exact integrable_rescaledRademacherDeriv n
  have hsum_j : ∫ x in (0 : ℝ)..gridPt n j, rescaledRademacherDeriv n x =
      rescaledRademacher n (gridPt n j) - rescaledRademacher n 0 := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := rescaledRademacherDeriv n) (μ := volume) (a := gridPt n) (n := j)
      fun k hk ↦ hint_full.mono_set (by
        have hk1 : k + 1 < 2 ^ (n + 1) := Nat.lt_of_le_of_lt hk hj_lt
        rw [uIcc_of_le (gridPt_mono hk1), uIcc_of_le (by positivity)]
        exact Icc_subset_Icc (gridPt_nonneg n k) (gridPt_le_two_pow hk1))
    rw [gridPt_zero] at hsum
    rw [← hsum]
    have hterm : ∀ k ∈ Finset.range j,
        ∫ x in gridPt n k..gridPt n (k + 1), rescaledRademacherDeriv n x =
          rescaledRademacher n (gridPt n (k + 1)) - rescaledRademacher n (gridPt n k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk1 : k + 1 < 2 ^ (n + 1) := Nat.lt_of_le_of_lt hk hj_lt
      exact integral_rescaledRademacherDeriv_partial hk1 (gridPt_mono hk1) le_rfl
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_sub (fun k ↦ rescaledRademacher n (gridPt n k)), gridPt_zero]
  by_cases hj_top : j + 1 < 2 ^ (n + 1)
  · have hy_le_j1 : y ≤ gridPt n (j + 1) := by
      by_contra! hgt
      have hj1S : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_top, hgt.le⟩
      have := Finset.le_max' S (j + 1) hj1S
      omega
    have hpart := integral_rescaledRademacherDeriv_partial hj_top hj_le_y hy_le_j1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_full.mono_set (by
        rw [uIcc_of_le (gridPt_nonneg n j), uIcc_of_le (by positivity)]
        exact Icc_subset_Icc le_rfl (gridPt_le_two_pow hj_lt)))
      (hint_full.mono_set (by
        rw [uIcc_of_le hj_le_y, uIcc_of_le (by positivity)]
        exact Icc_subset_Icc (gridPt_nonneg n j) hyN))
    linarith
  · have hj_eq : j = 2 ^ (n + 1) - 1 := by omega
    rw [hj_eq, gridPt_top hn] at hsum_j hj_le_y
    have hy_eq : y = (2 : ℝ) ^ n := le_antisymm hyN hj_le_y
    subst hy_eq
    exact hsum_j

/-- Fundamental theorem of calculus for `smoothedRademacher n` on `[0, 1]` (`n ≥ 1`):
`wₙ(t) - wₙ(0) = ∫₀ᵗ gₙ(s) ds` for every `t ∈ [0, 1]`. -/
theorem integral_smoothedRademacherDeriv_eq_sub {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ s in (0 : ℝ)..t, smoothedRademacherDeriv n s =
      smoothedRademacher n t - smoothedRademacher n 0 := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_right
    (fun x ↦ rescaledRademacherDeriv n x) (a := 0) (b := t) h2n_pos.ne'
  simp only [zero_mul, smul_eq_mul] at hcomp
  have hscaled : ∫ s in (0 : ℝ)..t, smoothedRademacherDeriv n s =
      (2 : ℝ) ^ n * ∫ s in (0 : ℝ)..t, rescaledRademacherDeriv n (s * (2 : ℝ) ^ n) := by
    dsimp only [smoothedRademacherDeriv]
    exact intervalIntegral.integral_const_mul _ _
  have hint_eq : ∫ s in (0 : ℝ)..t, smoothedRademacherDeriv n s =
      ∫ x in (0 : ℝ)..t * (2 : ℝ) ^ n, rescaledRademacherDeriv n x := by
    rw [hscaled, hcomp, ← mul_assoc, mul_inv_cancel₀ h2n_pos.ne', one_mul]
  rw [hint_eq]
  dsimp only [smoothedRademacher]
  rw [zero_mul]
  exact integral_rescaledRademacherDeriv_eq_sub hn (by positivity) (by nlinarith)

/-- Uniform `1/2`-quasi-integral bound `∫₀¹ |gₙ(t)|^{1/2} dt ≤ 2⁻ⁿ ≤ 1` for `n ≥ 1`. -/
theorem integral_rpow_half_smoothedRademacherDeriv_le {n : ℕ} (_hn : 1 ≤ n) :
    ∫ t in Ioo (0 : ℝ) 1, |smoothedRademacherDeriv n t| ^ (1 / 2 : ℝ) ≤ (2⁻¹ : ℝ) ^ n := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hscale : ∫ t in Ioo (0 : ℝ) 1, |smoothedRademacherDeriv n t| ^ (1 / 2 : ℝ) =
      (2⁻¹ : ℝ) ^ n * ∫ x in Ioo (0 : ℝ) ((2 : ℝ) ^ n),
        ((2 : ℝ) ^ n * |rescaledRademacherDeriv n x|) ^ (1 / 2 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le h2n_pos.le]
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun x ↦ ((2 : ℝ) ^ n * |rescaledRademacherDeriv n x|) ^ (1 / 2 : ℝ))
      (a := 0) (b := 1) h2n_pos.ne'
    simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
    rw [← inv_pow] at hcomp
    convert hcomp using 2
    ext t
    dsimp only [smoothedRademacherDeriv]
    rw [abs_mul, abs_of_pos h2n_pos]
  let rampSet : Set ℝ :=
    ⋃ m ∈ Finset.Ico (1 : ℕ) (2 ^ n),
      Ioo ((m : ℝ) - rampHalfWidth n) ((m : ℝ) + rampHalfWidth n)
  have hmeas_ramp : MeasurableSet rampSet :=
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo
  have hvol_ramp : volume rampSet ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ (3 * n + 2)) := by
    calc volume rampSet
        ≤ ∑ m ∈ Finset.Ico (1 : ℕ) (2 ^ n),
            volume (Ioo ((m : ℝ) - rampHalfWidth n) ((m : ℝ) + rampHalfWidth n)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _m ∈ Finset.Ico (1 : ℕ) (2 ^ n), ENNReal.ofReal (2 * rampHalfWidth n) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [Real.volume_Ioo]
          refine ENNReal.ofReal_le_ofReal (by linarith)
      _ = ((Finset.Ico (1 : ℕ) (2 ^ n)).card : ℝ≥0∞) * ENNReal.ofReal (2 * rampHalfWidth n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * rampHalfWidth n) := by
          gcongr
          simp only [Nat.card_Ico]
          exact Nat.sub_le _ _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ (3 * n + 2)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [rampHalfWidth]
          rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
          ring
  let M : ℝ := ((2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n + 2)) ^ (1 / 2 : ℝ)
  have hM_nn : 0 ≤ M := by positivity
  have hbound_inner : ∫ x in Ioo (0 : ℝ) ((2 : ℝ) ^ n),
      ((2 : ℝ) ^ n * |rescaledRademacherDeriv n x|) ^ (1 / 2 : ℝ) ≤
      M * ((2 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ (3 * n + 2)) := by
    have hint_all : IntegrableOn
        (fun x ↦ ((2 : ℝ) ^ n * |rescaledRademacherDeriv n x|) ^ (1 / 2 : ℝ))
        (Ioo (0 : ℝ) ((2 : ℝ) ^ n)) := by
      refine Measure.integrableOn_of_bounded (measure_Ioo_lt_top.ne) ?_ (M := M) ?_
      · exact ((measurable_const.mul (measurable_rescaledRademacherDeriv n).norm).pow
          measurable_const).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left (abs_rescaledRademacherDeriv_le n x) h2n_pos.le)
          (by norm_num)
    have hunion : Ioo (0 : ℝ) ((2 : ℝ) ^ n) =
        (Ioo (0 : ℝ) ((2 : ℝ) ^ n) ∩ rampSet) ∪ (Ioo (0 : ℝ) ((2 : ℝ) ^ n) \ rampSet) :=
      (Set.inter_union_sdiff _ _).symm
    have hsplit : ∫ x in Ioo (0 : ℝ) ((2 : ℝ) ^ n),
          ((2 : ℝ) ^ n * |rescaledRademacherDeriv n x|) ^ (1 / 2 : ℝ) =
        (∫ x in Ioo (0 : ℝ) ((2 : ℝ) ^ n) ∩ rampSet,
          ((2 : ℝ) ^ n * |rescaledRademacherDeriv n x|) ^ (1 / 2 : ℝ)) +
        ∫ x in Ioo (0 : ℝ) ((2 : ℝ) ^ n) \ rampSet,
          ((2 : ℝ) ^ n * |rescaledRademacherDeriv n x|) ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [hunion]
      exact setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (measurableSet_Ioo.diff hmeas_ramp)
        (hint_all.mono_set inter_subset_left) (hint_all.mono_set Set.sdiff_subset)
    have hzero_off : ∫ x in Ioo (0 : ℝ) ((2 : ℝ) ^ n) \ rampSet,
        ((2 : ℝ) ^ n * |rescaledRademacherDeriv n x|) ^ (1 / 2 : ℝ) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hnot_ramp : x ∉ rampSet := hx.2
      have hderiv0 : rescaledRademacherDeriv n x = 0 := by
        dsimp only [rescaledRademacherDeriv]
        split_ifs with hcond
        · exfalso
          apply hnot_ramp
          simp only [rampSet, mem_iUnion, Finset.mem_Ico, mem_Ioo, exists_prop]
          have habs := abs_lt.mp hcond.2.2
          exact ⟨roundNat x, ⟨hcond.1, hcond.2.1⟩, by linarith, by linarith⟩
        · rfl
      simp [hderiv0, Real.zero_rpow]
    rw [hsplit, hzero_off, add_zero]
    have hvol_inter : volume.real (Ioo (0 : ℝ) ((2 : ℝ) ^ n) ∩ rampSet) ≤
        (2 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ (3 * n + 2) := by
      have hle : volume (Ioo (0 : ℝ) ((2 : ℝ) ^ n) ∩ rampSet) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ (3 * n + 2)) :=
        (measure_mono inter_subset_right).trans hvol_ramp
      dsimp only [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    calc ∫ x in Ioo (0 : ℝ) ((2 : ℝ) ^ n) ∩ rampSet,
            ((2 : ℝ) ^ n * |rescaledRademacherDeriv n x|) ^ (1 / 2 : ℝ)
        ≤ ∫ _ in Ioo (0 : ℝ) ((2 : ℝ) ^ n) ∩ rampSet, M := by
          refine setIntegral_mono_on (hint_all.mono_set inter_subset_left)
            (integrableOn_const
              (hs := ((measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top).ne))
            (measurableSet_Ioo.inter hmeas_ramp) fun x _ ↦ ?_
          exact Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left (abs_rescaledRademacherDeriv_le n x) h2n_pos.le)
            (by norm_num)
      _ = volume.real (Ioo (0 : ℝ) ((2 : ℝ) ^ n) ∩ rampSet) * M := by
          simp [MeasureTheory.integral_const]
      _ ≤ ((2 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ (3 * n + 2)) * M :=
          mul_le_mul_of_nonneg_right hvol_inter hM_nn
      _ = M * ((2 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ (3 * n + 2)) := mul_comm _ _
  rw [hscale]
  calc (2⁻¹ : ℝ) ^ n * ∫ x in Ioo (0 : ℝ) ((2 : ℝ) ^ n),
          ((2 : ℝ) ^ n * |rescaledRademacherDeriv n x|) ^ (1 / 2 : ℝ)
      ≤ (2⁻¹ : ℝ) ^ n * (M * ((2 : ℝ) ^ (n + 1) * (2⁻¹ : ℝ) ^ (3 * n + 2))) :=
        mul_le_mul_of_nonneg_left hbound_inner (by positivity)
    _ = (2⁻¹ : ℝ) ^ n := by
        have hM_eq : M = (2 : ℝ) ^ (2 * n + 1) := by
          dsimp only [M]
          have hpow1 : (2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n + 2) = ((2 : ℝ) ^ (2 * n + 1)) ^ 2 := by
            rw [← pow_add, ← pow_mul]
            congr 1; omega
          rw [hpow1, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hM_eq, inv_pow, inv_pow, pow_succ]
        have h1 : (2 : ℝ) ^ (3 * n + 2) = (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ n * 2 := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        rw [h1]
        have hne1 : (2 : ℝ) ^ n ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
        field_simp [hne1, hne2]
        rw [← pow_add, ← pow_add]
        congr 1; omega

private lemma integrableOn_abs_sub_rademacher {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ t, |f t| ≤ 1) (hgb : ∀ t, |g t| ≤ 1) :
    IntegrableOn (fun t ↦ |f t - g t|) (Ioo (0 : ℝ) 1) := by
  refine Measure.integrableOn_of_bounded (measure_Ioo_lt_top.ne)
    (hf.sub hg).norm.aestronglyMeasurable (M := 2) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  linarith [abs_sub (f t) (g t), hfb t, hgb t]

private lemma measurable_unsmoothedRademacher (k : ℕ) : Measurable (unsmoothedRademacher k) :=
  measurable_const.pow (measurable_floorNat.comp (measurable_id.mul measurable_const))

private lemma abs_unsmoothedRademacher_le_one (k : ℕ) (t : ℝ) : |unsmoothedRademacher k t| ≤ 1 := by
  dsimp only [unsmoothedRademacher]; rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma integral_abs_smoothed_sub_unsmoothed_le {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in Ioo (0 : ℝ) 1, |smoothedRademacher k t - unsmoothedRademacher k t| ≤ 1 / 8 := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let badSet : Set ℝ :=
    ⋃ m ∈ Finset.Ico (1 : ℕ) (2 ^ k),
      Icc (((m : ℝ) - rampHalfWidth k) * (2⁻¹ : ℝ) ^ k)
          (((m : ℝ) + rampHalfWidth k) * (2⁻¹ : ℝ) ^ k)
  have hmeas_bad : MeasurableSet badSet :=
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc
  have hvol_bad : volume badSet ≤ ENNReal.ofReal (1 / 16) := by
    calc volume badSet
        ≤ ∑ m ∈ Finset.Ico (1 : ℕ) (2 ^ k),
            volume (Icc (((m : ℝ) - rampHalfWidth k) * (2⁻¹ : ℝ) ^ k)
                        (((m : ℝ) + rampHalfWidth k) * (2⁻¹ : ℝ) ^ k)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _m ∈ Finset.Ico (1 : ℕ) (2 ^ k),
            ENNReal.ofReal (2 * rampHalfWidth k * (2⁻¹ : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [Real.volume_Icc]
          refine ENNReal.ofReal_le_ofReal (by ring_nf; linarith [rampHalfWidth_pos k])
      _ = ((Finset.Ico (1 : ℕ) (2 ^ k)).card : ℝ≥0∞) *
            ENNReal.ofReal (2 * rampHalfWidth k * (2⁻¹ : ℝ) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * rampHalfWidth k * (2⁻¹ : ℝ) ^ k) := by
          gcongr
          simp only [Nat.card_Ico]
          exact Nat.sub_le _ _
      _ ≤ ENNReal.ofReal (1 / 16) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [rampHalfWidth]
          rw [Nat.cast_pow, Nat.cast_ofNat]
          have hcancel : (2 : ℝ) ^ k * (2 * (2⁻¹ : ℝ) ^ (3 * k + 2) * (2⁻¹ : ℝ) ^ k) =
              (2⁻¹ : ℝ) ^ (3 * k + 1) := by
            rw [inv_pow, inv_pow]
            have h1 : (2 : ℝ) ^ (3 * k + 2) = (2 : ℝ) ^ (3 * k + 1) * 2 := by
              rw [pow_succ]
            rw [h1]
            have hne1 : (2 : ℝ) ^ k ≠ 0 := by positivity
            have hne2 : (2 : ℝ) ^ (3 * k + 1) ≠ 0 := by positivity
            field_simp [hne1, hne2]
            rw [← mul_pow]; norm_num
          rw [hcancel]
          have hpow : (2⁻¹ : ℝ) ^ (3 * k + 1) ≤ (2⁻¹ : ℝ) ^ 4 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          linarith [show ((2⁻¹ : ℝ) ^ 4) = 1 / 16 by norm_num]
  have hint_diff : IntegrableOn (fun t ↦ |smoothedRademacher k t - unsmoothedRademacher k t|)
      (Ioo (0 : ℝ) 1) :=
    integrableOn_abs_sub_rademacher (measurable_smoothedRademacher k)
      (measurable_unsmoothedRademacher k) (abs_smoothedRademacher_le_one k)
      (abs_unsmoothedRademacher_le_one k)
  have hunion : Ioo (0 : ℝ) 1 =
      (Ioo (0 : ℝ) 1 ∩ badSet) ∪ (Ioo (0 : ℝ) 1 \ badSet) :=
    (Set.inter_union_sdiff _ _).symm
  have hsplit : ∫ t in Ioo (0 : ℝ) 1, |smoothedRademacher k t - unsmoothedRademacher k t| =
      (∫ t in Ioo (0 : ℝ) 1 ∩ badSet, |smoothedRademacher k t - unsmoothedRademacher k t|) +
      ∫ t in Ioo (0 : ℝ) 1 \ badSet, |smoothedRademacher k t - unsmoothedRademacher k t| := by
    conv_lhs => rw [hunion]
    exact setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (measurableSet_Ioo.diff hmeas_bad)
      (hint_diff.mono_set inter_subset_left) (hint_diff.mono_set Set.sdiff_subset)
  have hzero_off : ∫ t in Ioo (0 : ℝ) 1 \ badSet,
      |smoothedRademacher k t - unsmoothedRademacher k t| = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have htI : t ∈ Ioo (0 : ℝ) 1 := ht.1
    have hnot : t ∉ badSet := ht.2
    have hfl_lt : Nat.floor (t * (2 : ℝ) ^ k) ≤ 2 ^ k - 1 := by
      have h1 : t * (2 : ℝ) ^ k < (2 : ℝ) ^ k := by nlinarith [htI.2]
      have h2 : Nat.floor (t * (2 : ℝ) ^ k) < 2 ^ k :=
        (Nat.floor_lt (mul_nonneg htI.1.le (by positivity))).mpr (by exact_mod_cast h1)
      omega
    have heq : smoothedRademacher k t = unsmoothedRademacher k t := by
      dsimp only [smoothedRademacher, rescaledRademacher, unsmoothedRademacher]
      split_ifs with hcond
      · exfalso
        rcases hcond with ⟨hm1, hmN, habs⟩
        apply hnot
        simp only [badSet, mem_iUnion, Finset.mem_Ico, mem_Icc, exists_prop]
        refine ⟨roundNat (t * (2 : ℝ) ^ k), ⟨hm1, hmN⟩, ?_, ?_⟩
        · rw [abs_le] at habs
          calc ((roundNat (t * (2 : ℝ) ^ k) : ℝ) - rampHalfWidth k) * (2⁻¹ : ℝ) ^ k
              ≤ (t * (2 : ℝ) ^ k) * (2⁻¹ : ℝ) ^ k := by gcongr; linarith [habs.1]
            _ = t := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
        · rw [abs_le] at habs
          calc t = (t * (2 : ℝ) ^ k) * (2⁻¹ : ℝ) ^ k := by
                rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
            _ ≤ ((roundNat (t * (2 : ℝ) ^ k) : ℝ) + rampHalfWidth k) * (2⁻¹ : ℝ) ^ k := by
                gcongr; linarith [habs.2]
      · rw [Nat.min_eq_left hfl_lt]
    simp [heq]
  rw [hsplit, hzero_off, add_zero]
  have hvol_inter : volume.real (Ioo (0 : ℝ) 1 ∩ badSet) ≤ 1 / 16 := by
    have hle : volume (Ioo (0 : ℝ) 1 ∩ badSet) ≤ ENNReal.ofReal (1 / 16) :=
      (measure_mono inter_subset_right).trans hvol_bad
    dsimp only [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle
  calc ∫ t in Ioo (0 : ℝ) 1 ∩ badSet, |smoothedRademacher k t - unsmoothedRademacher k t|
      ≤ ∫ _ in Ioo (0 : ℝ) 1 ∩ badSet, (2 : ℝ) := by
        refine setIntegral_mono_on (hint_diff.mono_set inter_subset_left)
          (integrableOn_const
            (hs := ((measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top).ne))
          (measurableSet_Ioo.inter hmeas_bad) fun t _ ↦ ?_
        linarith [abs_sub (smoothedRademacher k t) (unsmoothedRademacher k t),
          abs_smoothedRademacher_le_one k t, abs_unsmoothedRademacher_le_one k t]
    _ = volume.real (Ioo (0 : ℝ) 1 ∩ badSet) * 2 := by simp [MeasureTheory.integral_const]
    _ ≤ (1 / 16) * 2 := by linarith
    _ = 1 / 8 := by norm_num

private lemma integral_unsmoothedRademacher_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    ∫ s in Ioo (0 : ℝ) 1, unsmoothedRademacher d s = 0 := by
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcomp := intervalIntegral.integral_comp_mul_right
    (fun x : ℝ ↦ (-1 : ℝ) ^ Nat.floor x) (a := 0) (b := 1) h2d_pos.ne'
  simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
  have hterm : ∀ k ∈ Finset.range (2 ^ d),
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (-1 : ℝ) ^ Nat.floor x = (-1 : ℝ) ^ k := by
    intro k _
    have hcongr : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (-1 : ℝ) ^ Nat.floor x =
        ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), (-1 : ℝ) ^ k := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le (by push_cast; linarith)]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (((k + 1 : ℕ) : ℝ)))] with x hne hx
      have hlt : x < (k : ℝ) + 1 := by
        have := lt_of_le_of_ne hx.2 hne
        push_cast at this; exact this
      have hfl : Nat.floor x = k :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hx.1.le)).mpr ⟨hx.1.le, hlt⟩
      simp [hfl]
    rw [hcongr, intervalIntegral.integral_const]
    push_cast
    simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x : ℝ ↦ (-1 : ℝ) ^ Nat.floor x) (μ := volume) (a := fun k : ℕ ↦ (k : ℝ))
    (n := 2 ^ d) fun k _ ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by push_cast; linarith)]
      refine Measure.integrableOn_of_bounded (measure_Ioo_lt_top.ne)
        (measurable_const.pow measurable_floorNat).aestronglyMeasurable (M := 1) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow]
  simp only [Nat.cast_zero, Nat.cast_pow, Nat.cast_ofNat] at hsum
  rw [Finset.sum_congr rfl hterm] at hsum
  have hpow_d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ d' => simp [pow_succ']
  have hpair : ∑ k ∈ Finset.range (2 * 2 ^ (d - 1)), (-1 : ℝ) ^ k = 0 := by
    induction 2 ^ (d - 1) with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp [pow_add]
  rw [hpow_d, hpair] at hsum
  dsimp only [unsmoothedRademacher]
  rw [hcomp, ← hsum, mul_zero]

private lemma integral_unsmoothedRademacher_prod_eq_zero {m n : ℕ} (hmn : m < n) :
    ∫ t in Ioo (0 : ℝ) 1, unsmoothedRademacher m t * unsmoothedRademacher n t = 0 := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  set d := n - m
  have hd : 1 ≤ d := by omega
  have hmn_eq : m + d = n := by omega
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t ↦ unsmoothedRademacher m t * unsmoothedRademacher n t) (μ := volume)
    (a := fun j : ℕ ↦ (j : ℝ) * (2⁻¹ : ℝ) ^ m) (n := 2 ^ m) fun j _ ↦ by
      refine IntervalIntegrable.mono_set (a := 0) (b := 1) ?_ ?_
      · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        refine Measure.integrableOn_of_bounded (measure_Ioo_lt_top.ne)
          ((measurable_unsmoothedRademacher m).mul
            (measurable_unsmoothedRademacher n)).aestronglyMeasurable (M := 1) ?_
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [abs_unsmoothedRademacher_le_one m t, abs_unsmoothedRademacher_le_one n t,
          abs_nonneg (unsmoothedRademacher m t), abs_nonneg (unsmoothedRademacher n t)]
      · rw [uIcc_of_le (by gcongr; exact Nat.le_succ j), uIcc_of_le zero_le_one]
        refine Icc_subset_Icc (by positivity) ?_
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
          have : j + 1 ≤ 2 ^ m := by omega
          exact_mod_cast this
        calc ((j + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ m ≤ (2 : ℝ) ^ m * (2⁻¹ : ℝ) ^ m := by gcongr
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  simp only [Nat.cast_zero, zero_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  have hone : (2 : ℝ) ^ m * (2⁻¹ : ℝ) ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  rw [hone] at hsum
  rw [← hsum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcomp := intervalIntegral.integral_comp_mul_add
    (fun s : ℝ ↦ unsmoothedRademacher m s * unsmoothedRademacher n s)
    (a := 0) (b := 1) (c := (2⁻¹ : ℝ) ^ m) (d := (j : ℝ) * (2⁻¹ : ℝ) ^ m) (by positivity)
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hcomp
  have hadd : (2⁻¹ : ℝ) ^ m + (j : ℝ) * (2⁻¹ : ℝ) ^ m = ((j + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ m := by
    push_cast; ring
  rw [hadd] at hcomp
  have hcongr : ∫ s in (0 : ℝ)..1,
      unsmoothedRademacher m ((2⁻¹ : ℝ) ^ m * s + (j : ℝ) * (2⁻¹ : ℝ) ^ m) *
      unsmoothedRademacher n ((2⁻¹ : ℝ) ^ m * s + (j : ℝ) * (2⁻¹ : ℝ) ^ m) =
      ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j * 2 ^ d)) *
        ∫ s in Ioo (0 : ℝ) 1, unsmoothedRademacher d s := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hs1 hs
    have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs1
    have hmul_m : ((2⁻¹ : ℝ) ^ m * s + (j : ℝ) * (2⁻¹ : ℝ) ^ m) * (2 : ℝ) ^ m = s + (j : ℝ) := by
      have hcancel : (2⁻¹ : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      calc ((2⁻¹ : ℝ) ^ m * s + (j : ℝ) * (2⁻¹ : ℝ) ^ m) * (2 : ℝ) ^ m
          = s * ((2⁻¹ : ℝ) ^ m * (2 : ℝ) ^ m) + (j : ℝ) * ((2⁻¹ : ℝ) ^ m * (2 : ℝ) ^ m) := by ring
        _ = s + (j : ℝ) := by rw [hcancel, mul_one, mul_one]
    have hfl_m : Nat.floor (((2⁻¹ : ℝ) ^ m * s + (j : ℝ) * (2⁻¹ : ℝ) ^ m) * (2 : ℝ) ^ m) = j := by
      rw [hmul_m, add_comm]
      exact (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) j, hs.1])).mpr
        ⟨by linarith [hs.1], by linarith⟩
    have hmul_n : ((2⁻¹ : ℝ) ^ m * s + (j : ℝ) * (2⁻¹ : ℝ) ^ m) * (2 : ℝ) ^ n =
        s * (2 : ℝ) ^ d + ((j * 2 ^ d : ℕ) : ℝ) := by
      rw [← hmn_eq, pow_add, ← mul_assoc, hmul_m]
      push_cast; ring
    have hfl_n : Nat.floor (((2⁻¹ : ℝ) ^ m * s + (j : ℝ) * (2⁻¹ : ℝ) ^ m) * (2 : ℝ) ^ n) =
        Nat.floor (s * (2 : ℝ) ^ d) + j * 2 ^ d := by
      rw [hmul_n]
      exact Nat.floor_add_natCast (mul_nonneg hs.1.le (by positivity)) _
    dsimp only [unsmoothedRademacher]
    rw [hfl_m, hfl_n, pow_add]
    ring
  rw [integral_unsmoothedRademacher_eq_zero hd, mul_zero] at hcongr
  rw [hcongr] at hcomp
  have hne : ((2⁻¹ : ℝ) ^ m)⁻¹ ≠ 0 := by positivity
  exact (mul_eq_zero.mp hcomp.symm).resolve_left hne

/-- `L¹(0, 1)` distance lower bound `‖wₘ - wₙ‖_{L¹(0, 1)} ≥ 1 / 2` for all `1 ≤ m < n`. -/
theorem norm_smoothedRademacher_sub_ge {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (1 / 2 : ℝ) ≤
      ‖(memLp_smoothedRademacher m).toLp (smoothedRademacher m) -
        (memLp_smoothedRademacher n).toLp (smoothedRademacher n)‖ := by
  set wm := (memLp_smoothedRademacher m).toLp (smoothedRademacher m)
  set wn := (memLp_smoothedRademacher n).toLp (smoothedRademacher n)
  have hint_wm_wn : IntegrableOn (fun t ↦ |smoothedRademacher m t - smoothedRademacher n t|)
      (Ioo (0 : ℝ) 1) :=
    integrableOn_abs_sub_rademacher (measurable_smoothedRademacher m)
      (measurable_smoothedRademacher n) (abs_smoothedRademacher_le_one m)
      (abs_smoothedRademacher_le_one n)
  have hnorm_eq : ‖wm - wn‖ =
      ∫ t in Ioo (0 : ℝ) 1, |smoothedRademacher m t - smoothedRademacher n t| := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    have hcongr_lint : ∫⁻ t in Ioo (0 : ℝ) 1, ‖(wm - wn) t‖ₑ =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal |smoothedRademacher m t - smoothedRademacher n t| := by
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub wm wn, (memLp_smoothedRademacher m).coeFn_toLp,
        (memLp_smoothedRademacher n).coeFn_toLp] with t hsub hm_t hn_t
      rw [hsub, Pi.sub_apply, hm_t, hn_t, ← eNorm_norm,
        Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs]
    rw [hcongr_lint, ← ofReal_integral_eq_lintegral_ofReal hint_wm_wn
      (ae_of_all _ fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  rw [hnorm_eq]
  have hint_m_err := integrableOn_abs_sub_rademacher (measurable_smoothedRademacher m)
    (measurable_unsmoothedRademacher m) (abs_smoothedRademacher_le_one m)
    (abs_unsmoothedRademacher_le_one m)
  have hint_n_err := integrableOn_abs_sub_rademacher (measurable_smoothedRademacher n)
    (measurable_unsmoothedRademacher n) (abs_smoothedRademacher_le_one n)
    (abs_unsmoothedRademacher_le_one n)
  have hint_unsm := integrableOn_abs_sub_rademacher (measurable_unsmoothedRademacher m)
    (measurable_unsmoothedRademacher n) (abs_unsmoothedRademacher_le_one m)
    (abs_unsmoothedRademacher_le_one n)
  have h_unsm :
      ∫ t in Ioo (0 : ℝ) 1, |unsmoothedRademacher m t - unsmoothedRademacher n t| = 1 := by
    have heq : (fun t ↦ |unsmoothedRademacher m t - unsmoothedRademacher n t|) =
        fun t ↦ 1 - unsmoothedRademacher m t * unsmoothedRademacher n t := by
      ext t
      dsimp only [unsmoothedRademacher]
      rcases Nat.even_or_odd' (Nat.floor (t * (2 : ℝ) ^ m)) with ⟨r, hr | hr⟩ <;>
        rcases Nat.even_or_odd' (Nat.floor (t * (2 : ℝ) ^ n)) with ⟨s, hs | hs⟩ <;>
        simp [hr, hs, pow_add, pow_mul]
      norm_num
    have hint_prod : IntegrableOn (fun t ↦ unsmoothedRademacher m t * unsmoothedRademacher n t)
        (Ioo (0 : ℝ) 1) :=
      Measure.integrableOn_of_bounded (measure_Ioo_lt_top.ne)
        ((measurable_unsmoothedRademacher m).mul
          (measurable_unsmoothedRademacher n)).aestronglyMeasurable (M := 1)
        (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [abs_unsmoothedRademacher_le_one m t, abs_unsmoothedRademacher_le_one n t,
            abs_nonneg (unsmoothedRademacher m t), abs_nonneg (unsmoothedRademacher n t)])
    rw [heq, integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hint_prod,
      integral_unsmoothedRademacher_prod_eq_zero hmn, sub_zero]
    simp [MeasureTheory.integral_const]
  have hmono : ∫ t in Ioo (0 : ℝ) 1, |unsmoothedRademacher m t - unsmoothedRademacher n t| ≤
      ∫ t in Ioo (0 : ℝ) 1,
        (|smoothedRademacher m t - smoothedRademacher n t| +
         |smoothedRademacher m t - unsmoothedRademacher m t| +
         |smoothedRademacher n t - unsmoothedRademacher n t|) := by
    refine setIntegral_mono_on hint_unsm ((hint_wm_wn.add hint_m_err).add hint_n_err)
      measurableSet_Ioo fun t _ ↦ ?_
    have h1 :=
      abs_sub_le (unsmoothedRademacher m t) (smoothedRademacher m t) (unsmoothedRademacher n t)
    have h2 :=
      abs_sub_le (smoothedRademacher m t) (smoothedRademacher n t) (unsmoothedRademacher n t)
    rw [abs_sub_comm (unsmoothedRademacher m t) (smoothedRademacher m t)] at h1
    linarith
  have hint12 := integral_add hint_wm_wn hint_m_err
  have hint123 := integral_add (hint_wm_wn.add hint_m_err) hint_n_err
  dsimp only [Pi.add_apply] at hint12 hint123
  rw [h_unsm] at hmono
  linarith [integral_abs_smoothed_sub_unsmoothed_le hm,
    integral_abs_smoothed_sub_unsmoothed_le (hm.trans hmn.le)]

/-- **Counterexample to the zero-exponent misprint at line 239 of `main.tex`
(`arXiv:2402.07308v2`)**:
On the compactly gauged cone `M = ℝ ⊆ A₀ = ℝ ⊆ A₁ = ℝ` with `T = 1`, `p = 1`, and `p₁ = 1/2`, the
sequence `wₙ = smoothedRademacher (n + 1)` in `L¹(0, 1; ℝ)` satisfies:
1. `wₙ ∈ L¹(0, 1; M)` with `lpGaugeNorm M wₙ 1 ≤ 1` and `‖wₙ‖_{L¹(0, 1; ℝ)} ≤ 1` for all `n`;
2. `wₙ =ᵐ smoothedRademacher (n + 1)` on `(0, 1)` and `wₙ(t) = y₀ + ∫₀ᵗ gₙ(s) ds` a.e. on `(0, 1)`
   (as well as `smoothedRademacher (n + 1) t - smoothedRademacher (n + 1) 0 = ∫₀ᵗ gₙ(s) ds` for
   all `t ∈ [0, 1]`), with `gₙ = smoothedRademacherDeriv (n + 1)` Bochner measurable and
   `∫₀¹ |gₙ(t)|^{1/2} dt ≤ (2⁻¹)^{n+1} ≤ 1`;
3. yet `{wₙ | n : ℕ}` is not totally bounded in `L¹(0, 1; ℝ)`. -/
theorem dubinskii_barrett_suli_zero_exponent_counterexample :
    ∃ (M : GaugedCone ℝ) (w : ℕ → Lp ℝ 1 (volume.restrict (Ioo (0 : ℝ) 1))),
      M.IsCompactlyGauged ∧
      (∀ n, MemLpCone M (w n : ℝ → ℝ) 1 (volume.restrict (Ioo (0 : ℝ) 1))) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), w n t ∈ M) ∧
      (∀ n, lpGaugeNorm M (w n : ℝ → ℝ) 1 (volume.restrict (Ioo (0 : ℝ) 1)) ≤ 1) ∧
      (∀ n, ‖w n‖ ≤ 1) ∧
      (∀ n, (w n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] smoothedRademacher (n + 1)) ∧
      (∀ n, AEStronglyMeasurable (smoothedRademacherDeriv (n + 1))
        (volume.restrict (Ioo (0 : ℝ) 1))) ∧
      (∀ n, IntegrableOn (smoothedRademacherDeriv (n + 1)) (Ioo (0 : ℝ) 1)) ∧
      (∀ n, IntegrableOn (fun t ↦ |smoothedRademacherDeriv (n + 1) t| ^ (1 / 2 : ℝ))
        (Ioo (0 : ℝ) 1)) ∧
      (∀ n, ∃ y₀ : ℝ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        w n t = y₀ + ∫ s in Ioo (0 : ℝ) t, smoothedRademacherDeriv (n + 1) s) ∧
      (∀ n, ∀ t ∈ Icc (0 : ℝ) 1,
        smoothedRademacher (n + 1) t - smoothedRademacher (n + 1) 0 =
          ∫ s in (0 : ℝ)..t, smoothedRademacherDeriv (n + 1) s) ∧
      (∀ n, ∫ t in Ioo (0 : ℝ) 1,
        |smoothedRademacherDeriv (n + 1) t| ^ (1 / 2 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 1)) ∧
      ¬ TotallyBounded (Set.range w) := by
  let M : GaugedCone ℝ :=
    GaugedCone.ofLinearMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) Function.injective_id
  have hM : M.IsCompactlyGauged := by
    dsimp only [M]
    rw [GaugedCone.isCompactlyGauged_ofLinearMap_iff]
    exact isCompactOperator_id
  let w : ℕ → Lp ℝ 1 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun n ↦ (memLp_smoothedRademacher (n + 1)).toLp (smoothedRademacher (n + 1))
  have hw_memCone : ∀ n, MemLpCone M (w n : ℝ → ℝ) 1 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun n ↦ MemLpCone.of_ae_mem_ofLinearMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) Function.injective_id
      (Lp.aestronglyMeasurable (w n)) (Lp.memLp (w n)) (ae_of_all _ fun _ ↦ rfl)
  have hw_norm : ∀ n, ‖w n‖ ≤ 1 := fun n ↦ by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    have hle_lint : ∫⁻ t in Ioo (0 : ℝ) 1, ‖w n t‖ₑ ≤
        ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by
      refine lintegral_mono_ae ?_
      filter_upwards [(memLp_smoothedRademacher (n + 1)).coeFn_toLp] with t ht
      rw [ht, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs]
      simpa using ENNReal.ofReal_le_ofReal (abs_smoothedRademacher_le_one (n + 1) t)
    calc (∫⁻ t in Ioo (0 : ℝ) 1, ‖w n t‖ₑ).toReal
        ≤ (∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞)).toReal :=
          ENNReal.toReal_mono (by simp) hle_lint
      _ = 1 := by simp [Real.volume_Ioo]
  have hmeas_g : ∀ n, Measurable (smoothedRademacherDeriv (n + 1)) := fun n ↦
    measurable_const.mul ((measurable_rescaledRademacherDeriv (n + 1)).comp
      (measurable_id.mul measurable_const))
  refine ⟨M, w, hM, hw_memCone, fun n ↦ (hw_memCone n).ae_mem, ?_, hw_norm, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro n
    have hgauge : (fun t ↦ M.gauge (w n t)) = fun t ↦ ‖w n t‖ := by
      ext t
      exact GaugedCone.gauge_ofLinearMap_apply (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        Function.injective_id (w n t)
    calc lpGaugeNorm M (w n : ℝ → ℝ) 1 (volume.restrict (Ioo (0 : ℝ) 1))
        = (eLpNorm (fun t ↦ M.gauge (w n t)) 1 (volume.restrict (Ioo (0 : ℝ) 1))).toReal :=
          lpGaugeNorm_def _ _ _ _
      _ = (eLpNorm (fun t ↦ ‖w n t‖) 1 (volume.restrict (Ioo (0 : ℝ) 1))).toReal := by
          rw [hgauge]
      _ = ‖w n‖ := by
          rw [Lp.norm_def, eLpNorm_norm]
          exact Lp.aestronglyMeasurable _
      _ ≤ 1 := hw_norm n
  · exact fun n ↦ (memLp_smoothedRademacher (n + 1)).coeFn_toLp
  · exact fun n ↦ (hmeas_g n).aestronglyMeasurable
  · intro n
    refine Measure.integrableOn_of_bounded (measure_Ioo_lt_top.ne)
      (hmeas_g n).aestronglyMeasurable
      (M := (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (3 * (n + 1) + 2)) ?_
    filter_upwards with t
    dsimp only [smoothedRademacherDeriv]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_rescaledRademacherDeriv_le (n + 1) _) (by positivity)
  · intro n
    refine Measure.integrableOn_of_bounded (measure_Ioo_lt_top.ne)
      ((continuous_abs.measurable.comp (hmeas_g n)).pow measurable_const).aestronglyMeasurable
      (M := ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (3 * (n + 1) + 2)) ^ (1 / 2 : ℝ)) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (by positivity)]
    dsimp only [smoothedRademacherDeriv]
    rw [abs_mul, abs_of_pos (by positivity)]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (abs_rescaledRademacherDeriv_le (n + 1) _) (by positivity))
      (by norm_num)
  · intro n
    refine ⟨smoothedRademacher (n + 1) 0, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (memLp_smoothedRademacher (n + 1)).coeFn_toLp] with t ht hwt
    have hftc := integral_smoothedRademacherDeriv_eq_sub (by omega : 1 ≤ n + 1)
      ht.1.le ht.2.le
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo] at hftc
    linarith
  · exact fun n t ht ↦ (integral_smoothedRademacherDeriv_eq_sub (by omega) ht.1 ht.2).symm
  · exact fun n ↦ integral_rpow_half_smoothedRademacherDeriv_le (by omega)
  · intro htb
    rw [Metric.totallyBounded_iff] at htb
    obtain ⟨s, hs_fin, hs_cov⟩ := htb (1 / 4) (by norm_num)
    have hmap : ∀ n : ℕ, ∃ c ∈ s, w n ∈ Metric.ball c (1 / 4) := by
      intro n
      have hmem := hs_cov (Set.mem_range_self n)
      simpa only [Set.mem_iUnion, exists_prop] using hmem
    choose c hcs hwc using hmap
    have hfin_s : Finite s := hs_fin.to_subtype
    obtain ⟨m, n, hne, heq_c⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (⟨c n, hcs n⟩ : s))
    have hc_eq : c m = c n := congrArg Subtype.val heq_c
    have hdist_lt : dist (w m) (w n) < 1 / 2 := by
      calc dist (w m) (w n) ≤ dist (w m) (c m) + dist (c m) (w n) := dist_triangle _ _ _
        _ = dist (w m) (c m) + dist (w n) (c n) := by rw [hc_eq, dist_comm (c n) (w n)]
        _ < 1 / 4 + 1 / 4 := add_lt_add (hwc m) (hwc n)
        _ = 1 / 2 := by norm_num
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hge := norm_smoothedRademacher_sub_ge (by omega : 1 ≤ m + 1) (by omega : m + 1 < n + 1)
      rw [← dist_eq_norm] at hge
      linarith
    · exact hne rfl
    · have hge := norm_smoothedRademacher_sub_ge (by omega : 1 ≤ n + 1) (by omega : n + 1 < m + 1)
      rw [← dist_eq_norm, dist_comm] at hge
      linarith

end RademacherCounterexample

end Papers.arxiv_2402_07308
