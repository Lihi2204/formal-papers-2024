module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Exact objectives of
   random linear programs and mean widths of random polyhedrons", arXiv:2403.03637 (v1),
   https://arxiv.org/abs/2403.03637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03637.RandomDual
public import Papers.arxiv_2403_03637.Setup

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Scalar Variational Calculus and Asymptotic Profiles for Random Linear Programs

This module formalizes in Lean under standard Lean axioms the one-dimensional saddle-point
calculus, truncated and untruncated variational reductions, and canonical empirical, unit, and
distributional constraint profiles underlying Lemma 2 and Theorem 2 of Stojnic
(`arXiv:2403.03637v1`):

* Scalar saddle function `rlpScalarSaddle F x l = -x * √(1 + l ^ 2) + l * F x`, its derivative
  (`eq:ta18a7`), concavity in `l`, stationary multiplier `rlpOptDualScale x f = f / √(x^2 - f^2)`
  (`eq:ta18a8`–`eq:ta18a9`), and exact stationary evaluation `-√(x^2 - (F x)^2) < 0`
  (correcting the dropped minus sign in `eq:ta18a10`).
* Closed-form truncated inner supremum `rlpTruncInnerSup`, truncated scalar minimax value
  `rlpTruncScalarVal`, Lipschitz stability in the profile `F`, extended-real minimax identity
  (`eq:ta18a5` = `eq:ta18a10`), and exact finite-truncation stabilization
  `rlpTruncScalarVal_eq_rlpOptObjectiveOfProfile`.
* Finite-`n` empirical profile `rlpEmpiricalProfile` (`eq:ta18a6`), all-ones profile
  `rlpUnitProfile` and optimal objective `rlpOptObjective` (`eq:thm2a11a1`), and random-RHS law
  profile `rlpLawProfile` and optimal objective `rlpOptObjectiveLaw` (`eq:thm2a11a1`), together
  with Slater interior points and asymptotic radial growth for `α > 2`.

## Source correspondence

* Section 3 (`eq:ta18a5`–`eq:ta18a10`), Lemma 2 (`eq:lemma2ta16a0`), and Theorem 2
  (`eq:thm2a11a0`, `eq:thm2a11a1`) of `randlppltwdth.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2403_03637

/-! ### 1. Scalar saddle function and stationary multiplier -/

section ScalarSaddle

/-- One-dimensional random-dual saddle objective `-x * √(1 + l ^ 2) + l * F x` (`eq:ta18a5`). -/
def rlpScalarSaddle (F : ℝ → ℝ) (x l : ℝ) : ℝ :=
  -x * Real.sqrt (1 + l ^ 2) + l * F x

/-- Definitional unfolding of `rlpScalarSaddle`. -/
theorem rlpScalarSaddle_def (F : ℝ → ℝ) (x l : ℝ) :
    rlpScalarSaddle F x l = -x * Real.sqrt (1 + l ^ 2) + l * F x := by
  rfl

@[simp]
theorem rlpScalarSaddle_zero_right (F : ℝ → ℝ) (x : ℝ) :
    rlpScalarSaddle F x 0 = -x := by
  simp [rlpScalarSaddle]

@[simp]
theorem rlpScalarSaddle_zero_left {F : ℝ → ℝ} (hF0 : F 0 = 0) (l : ℝ) :
    rlpScalarSaddle F 0 l = 0 := by
  simp [rlpScalarSaddle, hF0]

private lemma hasDerivAt_sqrt_one_add_sq (l : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) (l / Real.sqrt (1 + l ^ 2)) l := by
  have hpos : (1 + l ^ 2 : ℝ) ≠ 0 := by positivity
  exact (((hasDerivAt_pow 2 l).const_add 1).sqrt hpos).congr_deriv (by ring)

/-- Derivative of `l ↦ rlpScalarSaddle F x l` (`eq:ta18a7`). -/
theorem hasDerivAt_rlpScalarSaddle_right (F : ℝ → ℝ) (x l : ℝ) :
    HasDerivAt (rlpScalarSaddle F x) (-(x * l) / Real.sqrt (1 + l ^ 2) + F x) l := by
  unfold rlpScalarSaddle
  exact (((hasDerivAt_sqrt_one_add_sq l).const_mul (-x)).add
    ((hasDerivAt_id l).mul_const (F x))).congr_deriv (by ring)

/-- Perturbation bound for `rlpScalarSaddle` across profiles and primal points on `[0, R_y]`. -/
theorem abs_rlpScalarSaddle_sub_le (F₁ F₂ : ℝ → ℝ) {R_y x y l : ℝ}
    (hl : l ∈ Icc 0 R_y) :
    |rlpScalarSaddle F₁ x l - rlpScalarSaddle F₂ y l| ≤
      Real.sqrt (1 + R_y ^ 2) * |x - y| + R_y * |F₁ x - F₂ y| := by
  have hl_sq : 1 + l ^ 2 ≤ 1 + R_y ^ 2 := by nlinarith [hl.1, hl.2]
  have hsqrt_le : Real.sqrt (1 + l ^ 2) ≤ Real.sqrt (1 + R_y ^ 2) := Real.sqrt_le_sqrt hl_sq
  have hsplit : rlpScalarSaddle F₁ x l - rlpScalarSaddle F₂ y l =
      -(x - y) * Real.sqrt (1 + l ^ 2) + l * (F₁ x - F₂ y) := by
    simp only [rlpScalarSaddle]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _)
  · rw [abs_mul, abs_of_nonneg hl.1]
    exact mul_le_mul_of_nonneg_right hl.2 (abs_nonneg _)

/-- Concavity of `l ↦ rlpScalarSaddle F x l` on `ℝ` for `0 ≤ x`. -/
theorem concaveOn_rlpScalarSaddle_right (F : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ConcaveOn ℝ univ (rlpScalarSaddle F x) := by
  refine ⟨convex_univ, fun l₁ _ l₂ _ a b ha hb hab ↦ ?_⟩
  simp only [rlpScalarSaddle, smul_eq_mul]
  have hcs : Real.sqrt (1 + (a * l₁ + b * l₂) ^ 2) ≤
      a * Real.sqrt (1 + l₁ ^ 2) + b * Real.sqrt (1 + l₂ ^ 2) := by
    set A := Real.sqrt (1 + l₁ ^ 2)
    set B := Real.sqrt (1 + l₂ ^ 2)
    have hAsq : A ^ 2 = 1 + l₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hBsq : B ^ 2 = 1 + l₂ ^ 2 := Real.sq_sqrt (by positivity)
    have h12 : 1 + l₁ * l₂ ≤ A * B := by
      rcases le_or_gt (1 + l₁ * l₂) 0 with hle | _
      · exact hle.trans (by positivity)
      · rw [show A * B = Real.sqrt ((1 + l₁ ^ 2) * (1 + l₂ ^ 2)) from
          (Real.sqrt_mul (by positivity) (1 + l₂ ^ 2)).symm]
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (l₁ - l₂)])
    have hab_mul : 2 * a * b * (1 + l₁ * l₂) ≤ 2 * a * b * (A * B) :=
      mul_le_mul_of_nonneg_left h12 (by positivity)
    have h1 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    have hexpL : 1 + (a * l₁ + b * l₂) ^ 2 =
        a ^ 2 * (1 + l₁ ^ 2) + b ^ 2 * (1 + l₂ ^ 2) + 2 * a * b * (1 + l₁ * l₂) := by
      linear_combination -h1
    have hexpR : (a * A + b * B) ^ 2 =
        a ^ 2 * (1 + l₁ ^ 2) + b ^ 2 * (1 + l₂ ^ 2) + 2 * a * b * (A * B) := by
      linear_combination a ^ 2 * hAsq + b ^ 2 * hBsq
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_left hcs hx]

/-- Stationary dual scale `\hat{\lambda}_f = f / √(x ^ 2 - f ^ 2)` (`eq:ta18a9`). -/
def rlpOptDualScale (x f : ℝ) : ℝ :=
  f / Real.sqrt (x ^ 2 - f ^ 2)

/-- Definitional unfolding of `rlpOptDualScale`. -/
theorem rlpOptDualScale_def (x f : ℝ) :
    rlpOptDualScale x f = f / Real.sqrt (x ^ 2 - f ^ 2) := by
  rfl

theorem rlpOptDualScale_nonneg (x : ℝ) {f : ℝ} (hf : 0 ≤ f) :
    0 ≤ rlpOptDualScale x f :=
  div_nonneg hf (Real.sqrt_nonneg _)

/-- Algebraic stationary condition `x ^ 2 * l ^ 2 = (1 + l ^ 2) * f ^ 2` (`eq:ta18a8`). -/
theorem stationary_iff_sq_eq {x l f : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (hf : 0 ≤ f) :
    -(x * l) / Real.sqrt (1 + l ^ 2) + f = 0 ↔ x ^ 2 * l ^ 2 = (1 + l ^ 2) * f ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt (1 + l ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + l ^ 2) ^ 2 = 1 + l ^ 2 := Real.sq_sqrt (by positivity)
  rw [neg_div]
  constructor
  · intro h
    have hxl : x * l = f * Real.sqrt (1 + l ^ 2) := by
      have h1 : f = (x * l) / Real.sqrt (1 + l ^ 2) := by linarith
      exact ((eq_div_iff hsqrt_pos.ne').mp h1).symm
    calc x ^ 2 * l ^ 2 = (x * l) ^ 2 := by ring
      _ = f ^ 2 * Real.sqrt (1 + l ^ 2) ^ 2 := by rw [hxl, mul_pow]
      _ = (1 + l ^ 2) * f ^ 2 := by rw [hsq]; ring
  · intro h
    have hxl_nn : 0 ≤ x * l := mul_nonneg hx hl
    have hfs_nn : 0 ≤ f * Real.sqrt (1 + l ^ 2) := mul_nonneg hf hsqrt_pos.le
    have hxl_eq : x * l = f * Real.sqrt (1 + l ^ 2) := by
      have hsq_eq : (x * l) ^ 2 = (f * Real.sqrt (1 + l ^ 2)) ^ 2 := by
        calc (x * l) ^ 2 = x ^ 2 * l ^ 2 := by ring
          _ = (1 + l ^ 2) * f ^ 2 := h
          _ = f ^ 2 * Real.sqrt (1 + l ^ 2) ^ 2 := by rw [hsq]; ring
          _ = (f * Real.sqrt (1 + l ^ 2)) ^ 2 := by ring
      nlinarith [sq_nonneg (x * l - f * Real.sqrt (1 + l ^ 2))]
    have hdiv : (x * l) / Real.sqrt (1 + l ^ 2) = f :=
      (div_eq_iff hsqrt_pos.ne').mpr hxl_eq
    linarith

/-- `rlpOptDualScale x (F x)` zeroes the `l`-derivative of `rlpScalarSaddle F x` (`eq:ta18a9`). -/
theorem deriv_rlpScalarSaddle_at_rlpOptDualScale {F : ℝ → ℝ} {x : ℝ}
    (h0 : 0 ≤ F x) (hFx : F x < x) :
    -(x * rlpOptDualScale x (F x)) / Real.sqrt (1 + rlpOptDualScale x (F x) ^ 2) + F x = 0 := by
  have hx : 0 < x := h0.trans_lt hFx
  have hd : 0 < x ^ 2 - F x ^ 2 := by nlinarith
  rw [stationary_iff_sq_eq hx.le (rlpOptDualScale_nonneg x h0) h0]
  rw [rlpOptDualScale_def, div_pow, Real.sq_sqrt hd.le]
  field_simp [hd.ne']
  ring

/-- Global upper bound `rlpScalarSaddle F x l ≤ -√(x ^ 2 - (F x) ^ 2)` whenever `|F x| ≤ x`. -/
theorem rlpScalarSaddle_le_neg_sqrt {F : ℝ → ℝ} {x : ℝ}
    (hFx : |F x| ≤ x) (l : ℝ) :
    rlpScalarSaddle F x l ≤ -Real.sqrt (x ^ 2 - F x ^ 2) := by
  have hx : 0 ≤ x := (abs_nonneg _).trans hFx
  have hd_nn : 0 ≤ x ^ 2 - F x ^ 2 := by
    have hsq : F x ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hx] using hFx)
    linarith
  set d := Real.sqrt (x ^ 2 - F x ^ 2)
  have hd_sq : d ^ 2 = x ^ 2 - F x ^ 2 := Real.sq_sqrt hd_nn
  have hlag : d + l * F x ≤ x * Real.sqrt (1 + l ^ 2) := by
    rcases le_or_gt (d + l * F x) 0 with hle | hgt
    · exact hle.trans (by positivity)
    · have hsq_le : (d + l * F x) ^ 2 ≤ (x * Real.sqrt (1 + l ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (F x - l * d)]
      exact (sq_le_sq₀ hgt.le (by positivity)).mp hsq_le
  simp only [rlpScalarSaddle]
  linarith

/-- Exact stationary evaluation `rlpScalarSaddle F x (rlpOptDualScale x (F x)) = -√(x^2 - (F x)^2)`
(`eq:ta18a10`, with the minus sign preserved). -/
theorem rlpScalarSaddle_at_rlpOptDualScale {F : ℝ → ℝ} {x : ℝ}
    (h0 : 0 ≤ F x) (hFx : F x < x) :
    rlpScalarSaddle F x (rlpOptDualScale x (F x)) = -Real.sqrt (x ^ 2 - F x ^ 2) := by
  have hx : 0 < x := h0.trans_lt hFx
  have hd : 0 < x ^ 2 - F x ^ 2 := by nlinarith
  set s := Real.sqrt (x ^ 2 - F x ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd
  have hs_sq : s ^ 2 = x ^ 2 - F x ^ 2 := Real.sq_sqrt hd.le
  have h1l : 1 + (F x / s) ^ 2 = (x / s) ^ 2 := by
    rw [div_pow, div_pow, hs_sq]
    field_simp [hd.ne']
    ring
  rw [rlpScalarSaddle_def, rlpOptDualScale_def]
  change -x * Real.sqrt (1 + (F x / s) ^ 2) + (F x / s) * F x = -s
  rw [h1l, Real.sqrt_sq (div_pos hx hs_pos).le]
  calc -x * (x / s) + F x / s * F x
      = -(x ^ 2 - F x ^ 2) / s := by field_simp [hs_pos.ne']; ring
    _ = -(s ^ 2) / s := by rw [hs_sq]
    _ = -s := by field_simp [hs_pos.ne']

/-- Strict negativity at the stationary multiplier when `0 ≤ F x < x` (Erratum A sign witness). -/
theorem rlpScalarSaddle_at_rlpOptDualScale_lt_zero {F : ℝ → ℝ} {x : ℝ}
    (h0 : 0 ≤ F x) (hFx : F x < x) :
    rlpScalarSaddle F x (rlpOptDualScale x (F x)) < 0 := by
  rw [rlpScalarSaddle_at_rlpOptDualScale h0 hFx]
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (by nlinarith))

end ScalarSaddle

/-! ### 2. Truncated inner supremum and variational stabilization -/

section TruncatedAndUntruncated

/-- Closed-form supremum of `rlpScalarSaddle F x` over `l ∈ [0, R_y]` for `0 ≤ x` and `0 ≤ F x`. -/
def rlpTruncInnerSup (F : ℝ → ℝ) (R_y x : ℝ) : ℝ :=
  if F x ≤ x * R_y / Real.sqrt (1 + R_y ^ 2) then
    -Real.sqrt (x ^ 2 - F x ^ 2)
  else
    rlpScalarSaddle F x R_y

/-- Definitional unfolding of `rlpTruncInnerSup`. -/
theorem rlpTruncInnerSup_def (F : ℝ → ℝ) (R_y x : ℝ) :
    rlpTruncInnerSup F R_y x =
      if F x ≤ x * R_y / Real.sqrt (1 + R_y ^ 2) then
        -Real.sqrt (x ^ 2 - F x ^ 2)
      else
        rlpScalarSaddle F x R_y := by
  rfl

private lemma bddAbove_rlpScalarSaddle_image (F : ℝ → ℝ) (x : ℝ) {R_y : ℝ} :
    BddAbove (rlpScalarSaddle F x '' Icc 0 R_y) :=
  (isCompact_Icc.image (by unfold rlpScalarSaddle; fun_prop)).bddAbove

/-- Exact evaluation of `sSup (rlpScalarSaddle F x '' Icc 0 R_y)` as `rlpTruncInnerSup`. -/
theorem csSup_rlpScalarSaddle_Icc_eq {F : ℝ → ℝ} {R_y x : ℝ}
    (hRy : 0 ≤ R_y) (hx : 0 ≤ x) (hFx : 0 ≤ F x) :
    sSup (rlpScalarSaddle F x '' Icc 0 R_y) = rlpTruncInnerSup F R_y x := by
  have hne : (Icc (0 : ℝ) R_y).Nonempty := nonempty_Icc.mpr hRy
  rw [rlpTruncInnerSup_def]
  split_ifs with hcond
  · have hsqrt_pos : 0 < Real.sqrt (1 + R_y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hfrac_le : R_y / Real.sqrt (1 + R_y ^ 2) ≤ 1 := by
      rw [div_le_one hsqrt_pos]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hcond' : F x ≤ x * (R_y / Real.sqrt (1 + R_y ^ 2)) := by
      rwa [← mul_div_assoc]
    have hFx_le_x : F x ≤ x := hcond'.trans (mul_le_of_le_one_right hx hfrac_le)
    refine le_antisymm
      (csSup_le (hne.image _) fun _ ⟨l, _, hl'⟩ ↦
        hl' ▸ rlpScalarSaddle_le_neg_sqrt (by rwa [abs_of_nonneg hFx]) l) ?_
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hF0 : F 0 = 0 := le_antisymm (by simpa using hFx_le_x) hFx
      have h0mem : (0 : ℝ) ∈ rlpScalarSaddle F 0 '' Icc 0 R_y :=
        ⟨0, ⟨le_rfl, hRy⟩, by simp⟩
      have hle0 := le_csSup (bddAbove_rlpScalarSaddle_image F 0) h0mem
      simpa [hF0] using hle0
    · rcases eq_or_lt_of_le hRy with rfl | hRy_pos
      · have hF0 : F x = 0 := le_antisymm (by simpa using hcond) hFx
        have hmem : -x ∈ rlpScalarSaddle F x '' Icc 0 0 :=
          ⟨0, ⟨le_rfl, le_rfl⟩, by simp⟩
        rw [hF0, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hx_pos.le]
        exact le_csSup (bddAbove_rlpScalarSaddle_image F x) hmem
      · have hfrac_lt : R_y / Real.sqrt (1 + R_y ^ 2) < 1 := by
          rw [div_lt_one hsqrt_pos]
          exact Real.lt_sqrt_of_sq_lt (by linarith)
        have hFx_lt_x : F x < x :=
          hcond'.trans_lt (mul_lt_of_lt_one_right hx_pos hfrac_lt)
        let l₀ := rlpOptDualScale x (F x)
        have hl₀_nn : 0 ≤ l₀ := rlpOptDualScale_nonneg x hFx
        have hl₀_le : l₀ ≤ R_y := by
          have hd_pos : 0 < x ^ 2 - F x ^ 2 := by nlinarith
          have hs_pos : 0 < Real.sqrt (x ^ 2 - F x ^ 2) := Real.sqrt_pos.mpr hd_pos
          rw [show l₀ = F x / Real.sqrt (x ^ 2 - F x ^ 2) from rfl, div_le_iff₀ hs_pos]
          have hmul : F x * Real.sqrt (1 + R_y ^ 2) ≤ x * R_y :=
            (le_div_iff₀ hsqrt_pos).mp hcond
          have hsq1 : (F x * Real.sqrt (1 + R_y ^ 2)) ^ 2 ≤ (x * R_y) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul 2
          rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow] at hsq1
          have hsq2 : F x ^ 2 ≤ (R_y * Real.sqrt (x ^ 2 - F x ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith
          exact (sq_le_sq₀ hFx (by positivity)).mp hsq2
        have hmem : -Real.sqrt (x ^ 2 - F x ^ 2) ∈ rlpScalarSaddle F x '' Icc 0 R_y :=
          ⟨l₀, ⟨hl₀_nn, hl₀_le⟩, rlpScalarSaddle_at_rlpOptDualScale hFx hFx_lt_x⟩
        exact le_csSup (bddAbove_rlpScalarSaddle_image F x) hmem
  · push Not at hcond
    refine le_antisymm ?_
      (le_csSup (bddAbove_rlpScalarSaddle_image F x) ⟨R_y, ⟨hRy, le_rfl⟩, rfl⟩)
    refine csSup_le (hne.image _) fun _ ⟨l, hl, hl'⟩ ↦ ?_
    rw [← hl', rlpScalarSaddle_def, rlpScalarSaddle_def]
    set A := Real.sqrt (1 + R_y ^ 2)
    set B := Real.sqrt (1 + l ^ 2)
    have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
    have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
    have hAB : A ^ 2 - B ^ 2 = (R_y - l) * (R_y + l) := by
      have hAsq : A ^ 2 = 1 + R_y ^ 2 := Real.sq_sqrt (by positivity)
      have hBsq : B ^ 2 = 1 + l ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hcross : l * A ≤ R_y * B := by
      have hsq : (l * A) ^ 2 ≤ (R_y * B) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [hl.1, hl.2]
      exact (sq_le_sq₀ (mul_nonneg hl.1 hA.le) (mul_nonneg hRy hB.le)).mp hsq
    have hdiff : A - B ≤ (R_y - l) * (R_y / A) := by
      have hsum_pos : 0 < A + B := add_pos hA hB
      have h1 : (A - B) * (A + B) * A ≤ (R_y - l) * R_y * (A + B) := by
        calc (A - B) * (A + B) * A
            = (R_y - l) * ((R_y + l) * A) := by nlinarith [hAB]
          _ ≤ (R_y - l) * (R_y * (A + B)) :=
              mul_le_mul_of_nonneg_left (by linarith [hcross]) (sub_nonneg.mpr hl.2)
          _ = (R_y - l) * R_y * (A + B) := by ring
      have h2 : (A - B) * A ≤ (R_y - l) * R_y :=
        le_of_mul_le_mul_right (by simpa [mul_assoc, mul_comm A (A + B)] using h1) hsum_pos
      simpa [mul_div_assoc] using (le_div_iff₀ hA).mpr h2
    have hx_diff : x * (A - B) ≤ (R_y - l) * F x := by
      calc x * (A - B)
          ≤ x * ((R_y - l) * (R_y / A)) := mul_le_mul_of_nonneg_left hdiff hx
        _ = (R_y - l) * (x * R_y / A) := by ring
        _ ≤ (R_y - l) * F x := mul_le_mul_of_nonneg_left hcond.le (sub_nonneg.mpr hl.2)
    linarith

/-- Perturbation bound for `sSup (rlpScalarSaddle F x '' Icc 0 R_y)`. -/
theorem abs_csSup_rlpScalarSaddle_sub_le (F₁ F₂ : ℝ → ℝ) {R_y : ℝ} (hRy : 0 ≤ R_y) (x y : ℝ) :
    |sSup (rlpScalarSaddle F₁ x '' Icc 0 R_y) - sSup (rlpScalarSaddle F₂ y '' Icc 0 R_y)| ≤
      Real.sqrt (1 + R_y ^ 2) * |x - y| + R_y * |F₁ x - F₂ y| := by
  have hne : (Icc (0 : ℝ) R_y).Nonempty := nonempty_Icc.mpr hRy
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add]
    refine csSup_le (hne.image _) fun _ ⟨l, hl, hl'⟩ ↦ ?_
    rw [← hl']
    have hle := (abs_sub_le_iff.mp (abs_rlpScalarSaddle_sub_le F₁ F₂ (x := x) (y := y) hl)).1
    have hmem : rlpScalarSaddle F₂ y l ≤ sSup (rlpScalarSaddle F₂ y '' Icc 0 R_y) :=
      le_csSup (bddAbove_rlpScalarSaddle_image F₂ y) ⟨l, hl, rfl⟩
    linarith
  · rw [sub_le_iff_le_add]
    refine csSup_le (hne.image _) fun _ ⟨l, hl, hl'⟩ ↦ ?_
    rw [← hl']
    have hle := (abs_sub_le_iff.mp (abs_rlpScalarSaddle_sub_le F₁ F₂ (x := x) (y := y) hl)).2
    have hmem : rlpScalarSaddle F₁ x l ≤ sSup (rlpScalarSaddle F₁ x '' Icc 0 R_y) :=
      le_csSup (bddAbove_rlpScalarSaddle_image F₁ x) ⟨l, hl, rfl⟩
    linarith

/-- Continuity of `x ↦ sSup (rlpScalarSaddle F x '' Icc 0 R_y)` on any set where `F` is
continuous. -/
theorem continuousOn_csSup_rlpScalarSaddle {F : ℝ → ℝ} {S : Set ℝ}
    (hF : ContinuousOn F S) {R_y : ℝ} (hRy : 0 ≤ R_y) :
    ContinuousOn (fun x ↦ sSup (rlpScalarSaddle F x '' Icc 0 R_y)) S := by
  rw [Metric.continuousOn_iff] at hF ⊢
  intro x hx ε hε
  have hC1 : 0 < Real.sqrt (1 + R_y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨δF, hδF_pos, hδF⟩ := hF x hx (ε / (2 * (R_y + 1))) (by positivity)
  refine ⟨min (ε / (2 * Real.sqrt (1 + R_y ^ 2))) δF, lt_min (by positivity) hδF_pos,
    fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [abs_sub_comm]
  have h1 : |x - y| < ε / (2 * Real.sqrt (1 + R_y ^ 2)) := by
    rw [abs_sub_comm]; exact hdist.trans_le (min_le_left _ _)
  have h2 : |F x - F y| < ε / (2 * (R_y + 1)) := by
    have hd : dist y x < δF := (Real.dist_eq y x).symm ▸ hdist.trans_le (min_le_right _ _)
    simpa [Real.dist_eq, abs_sub_comm] using hδF y hy hd
  have hle := abs_csSup_rlpScalarSaddle_sub_le F F hRy x y
  have hterm1 : Real.sqrt (1 + R_y ^ 2) * |x - y| < ε / 2 := by
    have := mul_lt_mul_of_pos_left h1 hC1
    field_simp [hC1.ne'] at this ⊢
    exact this
  have hterm2 : R_y * |F x - F y| ≤ ε / 2 := by
    calc R_y * |F x - F y|
        ≤ (R_y + 1) * |F x - F y| := by nlinarith [abs_nonneg (F x - F y)]
      _ ≤ (R_y + 1) * (ε / (2 * (R_y + 1))) :=
          mul_le_mul_of_nonneg_left h2.le (by positivity)
      _ = ε / 2 := by field_simp [show (R_y + 1 : ℝ) ≠ 0 by positivity]
  linarith

/-- Truncated scalar minimax value `inf_{x ∈ [0, R_x]} sup_{l ∈ [0, R_y]} rlpScalarSaddle F x l`. -/
def rlpTruncScalarVal (F : ℝ → ℝ) (R_x R_y : ℝ) : ℝ :=
  sInf ((fun x ↦ sSup (rlpScalarSaddle F x '' Icc 0 R_y)) '' Icc 0 R_x)

/-- Definitional unfolding of `rlpTruncScalarVal`. -/
theorem rlpTruncScalarVal_def (F : ℝ → ℝ) (R_x R_y : ℝ) :
    rlpTruncScalarVal F R_x R_y =
      sInf ((fun x ↦ sSup (rlpScalarSaddle F x '' Icc 0 R_y)) '' Icc 0 R_x) := by
  rfl

private lemma bddBelow_csSup_rlpScalarSaddle_Icc (F : ℝ → ℝ) {R_x R_y : ℝ} (hRy : 0 ≤ R_y) :
    BddBelow ((fun x ↦ sSup (rlpScalarSaddle F x '' Icc 0 R_y)) '' Icc 0 R_x) := by
  refine ⟨-R_x, fun _ ⟨x, hx, hx'⟩ ↦ ?_⟩
  rw [← hx']
  have h0 : -x ≤ sSup (rlpScalarSaddle F x '' Icc 0 R_y) := by
    simpa using le_csSup (bddAbove_rlpScalarSaddle_image F x) ⟨0, ⟨le_rfl, hRy⟩, rfl⟩
  linarith [hx.2]

/-- Uniform profile perturbation bound for `rlpTruncScalarVal`. -/
theorem abs_rlpTruncScalarVal_sub_le (F₁ F₂ : ℝ → ℝ) {R_x R_y δ : ℝ}
    (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y)
    (hF : ∀ x ∈ Icc 0 R_x, |F₁ x - F₂ x| ≤ δ) :
    |rlpTruncScalarVal F₁ R_x R_y - rlpTruncScalarVal F₂ R_x R_y| ≤ R_y * δ := by
  have hne : (Icc (0 : ℝ) R_x).Nonempty := nonempty_Icc.mpr hRx
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add]
    have haux : ∀ x ∈ Icc 0 R_x, rlpTruncScalarVal F₁ R_x R_y - R_y * δ ≤
        sSup (rlpScalarSaddle F₂ x '' Icc 0 R_y) := by
      intro x hx
      have h1 : rlpTruncScalarVal F₁ R_x R_y ≤ sSup (rlpScalarSaddle F₁ x '' Icc 0 R_y) := by
        rw [rlpTruncScalarVal_def]
        exact csInf_le (bddBelow_csSup_rlpScalarSaddle_Icc F₁ hRy) ⟨x, hx, rfl⟩
      have h2 := (abs_sub_le_iff.mp (abs_csSup_rlpScalarSaddle_sub_le F₁ F₂ hRy x x)).1
      simp only [sub_self, abs_zero, mul_zero, zero_add] at h2
      have h3 : R_y * |F₁ x - F₂ x| ≤ R_y * δ := mul_le_mul_of_nonneg_left (hF x hx) hRy
      linarith
    have hle : rlpTruncScalarVal F₁ R_x R_y - R_y * δ ≤ rlpTruncScalarVal F₂ R_x R_y := by
      rw [rlpTruncScalarVal_def]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact haux x hx
    linarith
  · rw [sub_le_iff_le_add]
    have haux : ∀ x ∈ Icc 0 R_x, rlpTruncScalarVal F₂ R_x R_y - R_y * δ ≤
        sSup (rlpScalarSaddle F₁ x '' Icc 0 R_y) := by
      intro x hx
      have h1 : rlpTruncScalarVal F₂ R_x R_y ≤ sSup (rlpScalarSaddle F₂ x '' Icc 0 R_y) := by
        rw [rlpTruncScalarVal_def]
        exact csInf_le (bddBelow_csSup_rlpScalarSaddle_Icc F₂ hRy) ⟨x, hx, rfl⟩
      have h2 := (abs_sub_le_iff.mp (abs_csSup_rlpScalarSaddle_sub_le F₁ F₂ hRy x x)).2
      simp only [sub_self, abs_zero, mul_zero, zero_add] at h2
      have h3 : R_y * |F₁ x - F₂ x| ≤ R_y * δ := mul_le_mul_of_nonneg_left (hF x hx) hRy
      linarith
    have hle : rlpTruncScalarVal F₂ R_x R_y - R_y * δ ≤ rlpTruncScalarVal F₁ R_x R_y := by
      rw [rlpTruncScalarVal_def]
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact haux x hx
    linarith

/-- Untruncated scalar optimal objective `sInf {-√(x^2 - (F x)^2) | 0 < x ∧ F x ≤ x}`
(`eq:lemma2ta16a0`, `eq:thm2a11a0`, with exact negative sign). -/
def rlpOptObjectiveOfProfile (F : ℝ → ℝ) : ℝ :=
  sInf ((fun x ↦ -Real.sqrt (x ^ 2 - F x ^ 2)) '' {x : ℝ | 0 < x ∧ F x ≤ x})

/-- Definitional unfolding of `rlpOptObjectiveOfProfile`. -/
theorem rlpOptObjectiveOfProfile_def (F : ℝ → ℝ) :
    rlpOptObjectiveOfProfile F =
      sInf ((fun x ↦ -Real.sqrt (x ^ 2 - F x ^ 2)) '' {x : ℝ | 0 < x ∧ F x ≤ x}) := by
  rfl

/-- Boundedness below of `{x > 0 | F x ≤ x} ↦ -√(x^2 - (F x)^2)` when `x < F x` for `x > R_x`. -/
theorem bddBelow_rlpOptObjectiveOfProfile_of_out {F : ℝ → ℝ} {R_x : ℝ}
    (hout : ∀ x, R_x < x → x < F x) :
    BddBelow ((fun x ↦ -Real.sqrt (x ^ 2 - F x ^ 2)) '' {x : ℝ | 0 < x ∧ F x ≤ x}) := by
  refine ⟨-R_x, fun _ ⟨x, hx, hx'⟩ ↦ ?_⟩
  rw [← hx']
  have hx_le : x ≤ R_x := le_of_not_gt fun hgt ↦ (hout x hgt).not_ge hx.2
  have hsqrt_le : Real.sqrt (x ^ 2 - F x ^ 2) ≤ x :=
    Real.sqrt_le_iff.mpr ⟨hx.1.le, by nlinarith [sq_nonneg (F x)]⟩
  linarith

/-- Strict negativity `rlpOptObjectiveOfProfile F ≤ -√(x₀^2 - (F x₀)^2) < 0` from a Slater point. -/
theorem rlpOptObjectiveOfProfile_le_of_slater {F : ℝ → ℝ} {x₀ : ℝ}
    (hx₀ : 0 < x₀) (h0 : 0 ≤ F x₀) (hFx₀ : F x₀ < x₀)
    (hbdd : BddBelow ((fun x ↦ -Real.sqrt (x ^ 2 - F x ^ 2)) '' {x : ℝ | 0 < x ∧ F x ≤ x})) :
    rlpOptObjectiveOfProfile F ≤ -Real.sqrt (x₀ ^ 2 - F x₀ ^ 2) ∧
      rlpOptObjectiveOfProfile F < 0 := by
  have hle : rlpOptObjectiveOfProfile F ≤ -Real.sqrt (x₀ ^ 2 - F x₀ ^ 2) := by
    rw [rlpOptObjectiveOfProfile_def]
    exact csInf_le hbdd ⟨x₀, ⟨hx₀, hFx₀.le⟩, rfl⟩
  have hneg : -Real.sqrt (x₀ ^ 2 - F x₀ ^ 2) < 0 :=
    neg_lt_zero.mpr (Real.sqrt_pos.mpr (by nlinarith))
  exact ⟨hle, hle.trans_lt hneg⟩

/-- Extended-real minimax equivalence (`eq:ta18a5` = `eq:ta18a10`) over `x > 0` and `l > 0`. -/
theorem ereal_inf_sup_rlpScalarSaddle_eq {F : ℝ → ℝ}
    (hF_nn : ∀ x, 0 < x → 0 ≤ F x)
    (hne : {x : ℝ | 0 < x ∧ F x ≤ x}.Nonempty)
    (hbdd : BddBelow ((fun x ↦ -Real.sqrt (x ^ 2 - F x ^ 2)) '' {x : ℝ | 0 < x ∧ F x ≤ x})) :
    (⨅ x : Ioi (0 : ℝ), ⨆ l : Ioi (0 : ℝ), (rlpScalarSaddle F x.1 l.1 : EReal)) =
      (rlpOptObjectiveOfProfile F : EReal) := by
  have hinner : ∀ x : Ioi (0 : ℝ),
      (⨆ l : Ioi (0 : ℝ), (rlpScalarSaddle F x.1 l.1 : EReal)) =
        if F x.1 ≤ x.1 then ((-Real.sqrt (x.1 ^ 2 - F x.1 ^ 2) : ℝ) : EReal) else ⊤ := by
    intro ⟨x, hx_mem⟩
    have hx : 0 < x := hx_mem
    have hFx0 : 0 ≤ F x := hF_nn x hx
    split_ifs with hle
    · set v := -Real.sqrt (x ^ 2 - F x ^ 2)
      refine le_antisymm
        (iSup_le fun ⟨l, _⟩ ↦ EReal.coe_le_coe_iff.mpr
          (rlpScalarSaddle_le_neg_sqrt (by rwa [abs_of_nonneg hFx0]) l)) ?_
      have happrox : ∀ ε > 0, ∃ l > 0, v - ε ≤ rlpScalarSaddle F x l := by
        intro ε hε
        rcases eq_or_lt_of_le hFx0 with hF0 | hF_pos
        · refine ⟨ε / x, div_pos hε hx, ?_⟩
          have hv : v = -x := by simp [v, ← hF0, Real.sqrt_sq hx.le]
          have h1l : Real.sqrt (1 + (ε / x) ^ 2) ≤ 1 + ε / x :=
            Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [div_pos hε hx]⟩
          rw [hv, rlpScalarSaddle_def, ← hF0, mul_zero, add_zero]
          have hmul := mul_le_mul_of_nonneg_left h1l hx.le
          have hexp : x * (1 + ε / x) = x + ε := by field_simp [hx.ne']
          linarith
        · rcases eq_or_lt_of_le hle with hFx_eq | hFx_lt
          · refine ⟨x / ε, div_pos hx hε, ?_⟩
            have hv : v = 0 := by simp [v, hFx_eq]
            set l := x / ε
            have hl_pos : 0 < l := div_pos hx hε
            have hdiff : Real.sqrt (1 + l ^ 2) - l ≤ ε / x := by
              have hprod : (Real.sqrt (1 + l ^ 2) - l) * (Real.sqrt (1 + l ^ 2) + l) = 1 := by
                nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + l ^ 2)]
              have hl_le : l ≤ Real.sqrt (1 + l ^ 2) + l := by
                linarith [Real.sqrt_nonneg (1 + l ^ 2)]
              have hle1 : (Real.sqrt (1 + l ^ 2) - l) * l ≤ 1 := by
                have hnn : 0 ≤ Real.sqrt (1 + l ^ 2) - l :=
                  sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith))
                exact (mul_le_mul_of_nonneg_left hl_le hnn).trans_eq hprod
              exact ((le_div_iff₀ hl_pos).mpr hle1).trans_eq (by simp [l])
            rw [hv, zero_sub, rlpScalarSaddle_def, hFx_eq]
            have hmul := mul_le_mul_of_nonneg_left hdiff hx.le
            have hexp : x * (ε / x) = ε := mul_div_cancel₀ ε hx.ne'
            linarith
          · refine ⟨rlpOptDualScale x (F x), ?_, ?_⟩
            · exact div_pos hF_pos (Real.sqrt_pos.mpr (by nlinarith))
            · rw [rlpScalarSaddle_at_rlpOptDualScale hFx0 hFx_lt]
              linarith
      rcases eq_bot_or_bot_lt (⨆ l : Ioi (0 : ℝ), (rlpScalarSaddle F x l.1 : EReal)) with hb | hblt
      · exfalso
        exact (EReal.bot_lt_coe _).not_ge
          (hb ▸ le_iSup (fun l : Ioi (0 : ℝ) ↦ (rlpScalarSaddle F x l.1 : EReal))
            ⟨1, zero_lt_one⟩)
      · rcases eq_top_or_lt_top (⨆ l : Ioi (0 : ℝ), (rlpScalarSaddle F x l.1 : EReal)) with ht | htl
        · exact ht ▸ le_top
        · lift (⨆ l : Ioi (0 : ℝ), (rlpScalarSaddle F x l.1 : EReal)) to ℝ
            using ⟨htl.ne, hblt.ne'⟩ with M hM
          change (v : EReal) ≤ (M : EReal)
          rw [EReal.coe_le_coe_iff]
          refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          obtain ⟨l, hl_pos, hl_val⟩ := happrox (ε / 2) (half_pos hε)
          have hleM : (rlpScalarSaddle F x l : EReal) ≤ (M : EReal) :=
            hM ▸ le_iSup (fun l' : Ioi (0 : ℝ) ↦ (rlpScalarSaddle F x l'.1 : EReal)) ⟨l, hl_pos⟩
          have hreal : rlpScalarSaddle F x l ≤ M := EReal.coe_le_coe_iff.mp hleM
          linarith
    · push Not at hle
      rcases eq_top_or_lt_top (⨆ l : Ioi (0 : ℝ), (rlpScalarSaddle F x l.1 : EReal)) with ht | htl
      · exact ht
      · exfalso
        have hne_bot : (⨆ l : Ioi (0 : ℝ), (rlpScalarSaddle F x l.1 : EReal)) ≠ ⊥ :=
          fun hb ↦ (EReal.bot_lt_coe _).not_ge
            (hb ▸ le_iSup (fun l : Ioi (0 : ℝ) ↦ (rlpScalarSaddle F x l.1 : EReal))
              ⟨1, zero_lt_one⟩)
        lift (⨆ l : Ioi (0 : ℝ), (rlpScalarSaddle F x l.1 : EReal)) to ℝ
          using ⟨htl.ne, hne_bot⟩ with M hM
        let l := max 1 ((|M| + x + 1) / (F x - x))
        have hl_pos : 0 < l := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have h1l : Real.sqrt (1 + l ^ 2) ≤ 1 + l :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hl_pos]⟩
        have hl_ge : (|M| + x + 1) / (F x - x) ≤ l := le_max_right _ _
        have hmul : |M| + x + 1 ≤ l * (F x - x) :=
          (div_le_iff₀ (sub_pos.mpr hle)).mp hl_ge
        have hval : M < rlpScalarSaddle F x l := by
          rw [rlpScalarSaddle_def]
          have hxm := mul_le_mul_of_nonneg_left h1l hx.le
          linarith [le_abs_self M]
        have hleM : (rlpScalarSaddle F x l : EReal) ≤ (M : EReal) :=
          hM ▸ le_iSup (fun l' : Ioi (0 : ℝ) ↦ (rlpScalarSaddle F x l'.1 : EReal)) ⟨l, hl_pos⟩
        exact hval.not_ge (EReal.coe_le_coe_iff.mp hleM)
  let term : Ioi (0 : ℝ) → EReal := fun y ↦
    if F y.1 ≤ y.1 then ((-Real.sqrt (y.1 ^ 2 - F y.1 ^ 2) : ℝ) : EReal) else ⊤
  simp_rw [hinner, rlpOptObjectiveOfProfile_def]
  change (⨅ x : Ioi (0 : ℝ), term x) = _
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨B, hB⟩ := hbdd
    have hnot_bot : (⨅ x : Ioi (0 : ℝ), term x) ≠ ⊥ := by
      refine ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe B) (le_iInf fun ⟨x, hx⟩ ↦ ?_))
      dsimp only [term]
      split_ifs with hFx
      · exact EReal.coe_le_coe_iff.mpr (hB ⟨x, ⟨hx, hFx⟩, rfl⟩)
      · exact le_top
    have hlt_top : (⨅ x : Ioi (0 : ℝ), term x) < ⊤ := by
      refine lt_of_le_of_lt (iInf_le term ⟨x₀, hx₀.1⟩) ?_
      simp only [term, hx₀.2, ↓reduceIte]
      exact EReal.coe_lt_top _
    lift (⨅ x : Ioi (0 : ℝ), term x) to ℝ using ⟨hlt_top.ne, hnot_bot⟩ with v hv
    rw [EReal.coe_le_coe_iff]
    refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle := iInf_le term ⟨x, hx.1⟩
    simp only [term, hx.2, ↓reduceIte, ← hv] at hle
    exact EReal.coe_le_coe_iff.mp hle
  · refine le_iInf fun ⟨x, hx⟩ ↦ ?_
    dsimp only [term]
    split_ifs with hFx
    · exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, ⟨hx, hFx⟩, rfl⟩)
    · exact le_top

/-- Exact stabilization of `rlpTruncScalarVal F R_x R_y` to `rlpOptObjectiveOfProfile F` for
finite truncation radii `R_x` and `R_y ≥ 2 * R_x / (-rlpOptObjectiveOfProfile F)`. -/
theorem rlpTruncScalarVal_eq_rlpOptObjectiveOfProfile {F : ℝ → ℝ} {x₀ R_x R_y : ℝ}
    (hF_nn : ∀ x, 0 ≤ x → 0 ≤ F x)
    (hx₀ : 0 < x₀) (hx₀R : x₀ ≤ R_x) (hFx₀ : F x₀ < x₀)
    (hout : ∀ x, R_x < x → x < F x)
    (hRy : 2 * R_x / (-rlpOptObjectiveOfProfile F) ≤ R_y) :
    rlpTruncScalarVal F R_x R_y = rlpOptObjectiveOfProfile F := by
  have hRx_pos : 0 < R_x := hx₀.trans_le hx₀R
  have hbdd := bddBelow_rlpOptObjectiveOfProfile_of_out hout
  have hv_neg : rlpOptObjectiveOfProfile F < 0 :=
    (rlpOptObjectiveOfProfile_le_of_slater hx₀ (hF_nn x₀ hx₀.le) hFx₀ hbdd).2
  set v := rlpOptObjectiveOfProfile F
  set δ := -v / 2
  have hδ_pos : 0 < δ := by simp only [δ]; linarith
  have hRy_δ : R_x / δ ≤ R_y := by
    have heq : R_x / δ = 2 * R_x / (-v) := by simp only [δ]; field_simp [hv_neg.ne]
    exact heq ▸ hRy
  have hRy_pos : 0 < R_y := (div_pos hRx_pos hδ_pos).trans_le hRy_δ
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let ε' := min ε δ
    have hε'_pos : 0 < ε' := lt_min hε hδ_pos
    have hne_S : ((fun x ↦ -Real.sqrt (x ^ 2 - F x ^ 2)) '' {x | 0 < x ∧ F x ≤ x}).Nonempty :=
      ⟨_, x₀, ⟨hx₀, hFx₀.le⟩, rfl⟩
    obtain ⟨_, ⟨x, hxS, rfl⟩, hx_lt⟩ := exists_lt_of_csInf_lt hne_S (lt_add_of_pos_right v hε'_pos)
    dsimp only at hx_lt
    have hx_le_Rx : x ≤ R_x := le_of_not_gt fun hgt ↦ (hout x hgt).not_ge hxS.2
    have hFx0 : 0 ≤ F x := hF_nn x hxS.1.le
    have hsqrt_gt : δ < Real.sqrt (x ^ 2 - F x ^ 2) := by
      have hmin : ε' ≤ δ := min_le_right ε δ
      have hvδ : v + δ = -δ := by simp only [δ]; ring
      linarith
    have hd_pos : 0 < x ^ 2 - F x ^ 2 := by
      by_contra hnp
      have : Real.sqrt (x ^ 2 - F x ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hnp)
      linarith
    have hFx_lt_x : F x < x := by
      have hpos : 0 < x + F x := add_pos_of_pos_of_nonneg hxS.1 hFx0
      nlinarith
    let l₀ := rlpOptDualScale x (F x)
    have hl₀_mem : l₀ ∈ Icc 0 R_y := by
      refine ⟨rlpOptDualScale_nonneg x hFx0, ?_⟩
      calc l₀ = F x / Real.sqrt (x ^ 2 - F x ^ 2) := rfl
        _ ≤ x / δ := div_le_div₀ hxS.1.le hFx_lt_x.le hδ_pos hsqrt_gt.le
        _ ≤ R_x / δ := div_le_div_of_nonneg_right hx_le_Rx hδ_pos.le
        _ ≤ R_y := hRy_δ
    have hsSup_eq : sSup (rlpScalarSaddle F x '' Icc 0 R_y) = -Real.sqrt (x ^ 2 - F x ^ 2) := by
      refine le_antisymm
        (csSup_le ⟨_, l₀, hl₀_mem, rfl⟩ fun _ ⟨l, _, hl'⟩ ↦
          hl' ▸ rlpScalarSaddle_le_neg_sqrt (by rw [abs_of_nonneg hFx0]; exact hFx_lt_x.le) l)
        (le_csSup (bddAbove_rlpScalarSaddle_image F x)
          ⟨l₀, hl₀_mem, rlpScalarSaddle_at_rlpOptDualScale hFx0 hFx_lt_x⟩)
    have hinf_le : rlpTruncScalarVal F R_x R_y ≤ sSup (rlpScalarSaddle F x '' Icc 0 R_y) := by
      rw [rlpTruncScalarVal_def]
      exact csInf_le (bddBelow_csSup_rlpScalarSaddle_Icc F hRy_pos.le)
        ⟨x, ⟨hxS.1.le, hx_le_Rx⟩, rfl⟩
    linarith [min_le_left ε δ]
  · rw [rlpTruncScalarVal_def]
    refine le_csInf ((nonempty_Icc.mpr hRx_pos.le).image _) ?_
    rintro _ ⟨x, hxI, rfl⟩
    rcases le_or_gt x δ with hx_le_δ | hδ_lt_x
    · have h0 : -x ≤ sSup (rlpScalarSaddle F x '' Icc 0 R_y) := by
        simpa using le_csSup (bddAbove_rlpScalarSaddle_image F x) ⟨0, ⟨le_rfl, hRy_pos.le⟩, rfl⟩
      simp only [δ] at hx_le_δ
      linarith
    · rcases le_or_gt (Real.sqrt (x ^ 2 - δ ^ 2)) (F x) with hF_large | hF_small
      · let lx := Real.sqrt (x ^ 2 - δ ^ 2) / δ
        have hd_pos : 0 < x ^ 2 - δ ^ 2 := by nlinarith
        have hlx_mem : lx ∈ Icc 0 R_y := by
          refine ⟨by positivity, ?_⟩
          have hle_x : Real.sqrt (x ^ 2 - δ ^ 2) ≤ x :=
            Real.sqrt_le_iff.mpr ⟨hxI.1, by nlinarith⟩
          exact (div_le_div_of_nonneg_right (hle_x.trans hxI.2) hδ_pos.le).trans hRy_δ
        have h1lx : Real.sqrt (1 + lx ^ 2) = x / δ := by
          have hsq : 1 + lx ^ 2 = (x / δ) ^ 2 := by
            simp only [lx, div_pow, Real.sq_sqrt hd_pos.le]
            field_simp [hδ_pos.ne']; ring
          rw [hsq, Real.sqrt_sq (div_pos (hδ_pos.trans hδ_lt_x) hδ_pos).le]
        have hval : -δ ≤ rlpScalarSaddle F x lx := by
          rw [rlpScalarSaddle_def, h1lx]
          have hmul : lx * Real.sqrt (x ^ 2 - δ ^ 2) ≤ lx * F x :=
            mul_le_mul_of_nonneg_left hF_large (by positivity)
          have hsimp : -x * (x / δ) + lx * Real.sqrt (x ^ 2 - δ ^ 2) = -δ := by
            simp only [lx]
            rw [div_mul_eq_mul_div, Real.mul_self_sqrt hd_pos.le]
            field_simp [hδ_pos.ne']; ring
          linarith
        have hmem := le_csSup (bddAbove_rlpScalarSaddle_image F x) ⟨lx, hlx_mem, rfl⟩
        simp only [δ] at hval
        linarith
      · have hFx0 : 0 ≤ F x := hF_nn x hxI.1
        have hle_x : Real.sqrt (x ^ 2 - δ ^ 2) ≤ x :=
          Real.sqrt_le_iff.mpr ⟨hxI.1, by nlinarith⟩
        have hFx_lt_x : F x < x := hF_small.trans_le hle_x
        have hδ_lt_sqrt : δ < Real.sqrt (x ^ 2 - F x ^ 2) := by
          have hsq1 : F x ^ 2 < x ^ 2 - δ ^ 2 := by
            have := pow_lt_pow_left₀ hF_small hFx0 two_ne_zero
            rwa [Real.sq_sqrt (by nlinarith)] at this
          exact Real.lt_sqrt_of_sq_lt (by linarith)
        let l₀ := rlpOptDualScale x (F x)
        have hl₀_mem : l₀ ∈ Icc 0 R_y := by
          refine ⟨rlpOptDualScale_nonneg x hFx0, ?_⟩
          calc l₀ = F x / Real.sqrt (x ^ 2 - F x ^ 2) := rfl
            _ ≤ x / δ := div_le_div₀ hxI.1 hFx_lt_x.le hδ_pos hδ_lt_sqrt.le
            _ ≤ R_x / δ := div_le_div_of_nonneg_right hxI.2 hδ_pos.le
            _ ≤ R_y := hRy_δ
        have hmem := le_csSup (bddAbove_rlpScalarSaddle_image F x)
          ⟨l₀, hl₀_mem, rlpScalarSaddle_at_rlpOptDualScale hFx0 hFx_lt_x⟩
        have hinf : v ≤ -Real.sqrt (x ^ 2 - F x ^ 2) :=
          csInf_le hbdd ⟨x, ⟨hδ_pos.trans hδ_lt_x, hFx_lt_x.le⟩, rfl⟩
        linarith

end TruncatedAndUntruncated

/-! ### 3. Empirical, unit, and distributional profiles -/

section Profiles

/-- Finite-`n` empirical constraint profile `√(n⁻¹ ∑ᵢ E[max(x Z - aᵢ, 0)^2])` (`eq:ta18a6`). -/
def rlpEmpiricalProfile (n : ℕ) {m : ℕ} (a : Fin m → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m,
    ∫ z : ℝ, max (x * z - a i) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1))

/-- Definitional unfolding of `rlpEmpiricalProfile`. -/
theorem rlpEmpiricalProfile_def (n : ℕ) {m : ℕ} (a : Fin m → ℝ) (x : ℝ) :
    rlpEmpiricalProfile n a x =
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ z : ℝ, max (x * z - a i) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) := by
  rfl

theorem rlpEmpiricalProfile_nonneg (n : ℕ) {m : ℕ} (a : Fin m → ℝ) (x : ℝ) :
    0 ≤ rlpEmpiricalProfile n a x :=
  Real.sqrt_nonneg _

/-- Positive-`x` closed form `rlpEmpiricalProfile n a x = x * √(n⁻¹ ∑ᵢ g(aᵢ / x))` (`eq:ta18a6`). -/
theorem rlpEmpiricalProfile_eq_of_pos (n : ℕ) {m : ℕ} (a : Fin m → ℝ) {x : ℝ} (hx : 0 < x) :
    rlpEmpiricalProfile n a x =
      x * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, gaussianPosPartSqMean (a i / x)) := by
  have hcoord (i : Fin m) :
      ∫ z : ℝ, max (x * z - a i) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) =
        x ^ 2 * gaussianPosPartSqMean (a i / x) := by
    have hfun : (fun z : ℝ ↦ max (x * z - a i) 0 ^ 2) =
        fun z : ℝ ↦ x ^ 2 * max (z - a i / x) 0 ^ 2 := by
      ext z
      rw [← mul_pow, mul_max_of_nonneg _ _ hx.le, mul_zero, mul_sub, mul_div_cancel₀ _ hx.ne']
    rw [hfun, integral_const_mul, integral_max_sub_sq_gaussianReal]
  rw [rlpEmpiricalProfile_def]
  simp_rw [hcoord, ← Finset.mul_sum]
  rw [show (n : ℝ)⁻¹ * (x ^ 2 * ∑ i : Fin m, gaussianPosPartSqMean (a i / x)) =
      x ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin m, gaussianPosPartSqMean (a i / x)) by ring,
    Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]

private lemma memLp_id_stdGaussianReal :
    MemLp (fun z : ℝ ↦ z) 2 (ProbabilityTheory.gaussianReal 0 1) :=
  ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top

private lemma integrable_max_mul_sub_sq_gaussianReal (x c : ℝ) :
    Integrable (fun z : ℝ ↦ max (x * z - c) 0 ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    memLp_id_stdGaussianReal.integrable_sq
  have hdom : Integrable (fun z : ℝ ↦ 2 * (x ^ 2 * z ^ 2 + c ^ 2))
      (ProbabilityTheory.gaussianReal 0 1) := by
    simpa [Pi.add_apply] using ((hz2.const_mul (x ^ 2)).add (integrable_const (c ^ 2))).const_mul 2
  refine hdom.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total (x * z - c) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
  · rw [max_eq_left h]; nlinarith [sq_nonneg (x * z + c)]

private lemma abs_sqrt_coord_posPart_sub_le (a x y : ℝ) :
    |Real.sqrt (∫ z : ℝ, max (x * z - a) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) -
      Real.sqrt (∫ z : ℝ, max (y * z - a) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1))| ≤
      |x - y| := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  let u : ℝ → ℝ := fun z ↦ max (x * z - a) 0
  let v : ℝ → ℝ := fun z ↦ max (y * z - a) 0
  have hu_int : Integrable (fun z ↦ u z ^ 2) γ := integrable_max_mul_sub_sq_gaussianReal x a
  have hv_int : Integrable (fun z ↦ v z ^ 2) γ := integrable_max_mul_sub_sq_gaussianReal y a
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) γ := memLp_id_stdGaussianReal.integrable_sq
  have hstep : ∀ {f g : ℝ → ℝ}, (∀ z, 0 ≤ f z) → (∀ z, 0 ≤ g z) →
      (∀ z, f z ≤ g z + |x - y| * |z|) →
      AEStronglyMeasurable f γ → AEStronglyMeasurable g γ →
      Integrable (fun z ↦ f z ^ 2) γ → Integrable (fun z ↦ g z ^ 2) γ →
      Real.sqrt (∫ z, f z ^ 2 ∂γ) ≤ Real.sqrt (∫ z, g z ^ 2 ∂γ) + |x - y| := by
    intro f g hf0 hg0 hfg _ hgm hf_int hg_int
    set B := Real.sqrt (∫ z, g z ^ 2 ∂γ)
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have hBsq : B ^ 2 = ∫ z, g z ^ 2 ∂γ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    rcases eq_or_lt_of_le (abs_nonneg (x - y)) with hxy0 | hxy_pos
    · have hle_pt : ∀ z, f z ^ 2 ≤ g z ^ 2 := fun z ↦ by
        have h1 : f z ≤ g z := by simpa [← hxy0] using hfg z
        exact pow_le_pow_left₀ (hf0 z) h1 2
      have hint_le := integral_mono hf_int hg_int hle_pt
      simpa [← hxy0] using Real.sqrt_le_sqrt hint_le
    · rcases eq_or_lt_of_le (integral_nonneg (μ := γ) fun z ↦ sq_nonneg (g z)) with hg_z | hg_pos
      · have hg_ae : (fun z ↦ g z ^ 2) =ᵐ[γ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_int).mp hg_z.symm
        have hf_le_ae : (fun z ↦ f z ^ 2) ≤ᵐ[γ] fun z ↦ |x - y| ^ 2 * z ^ 2 := by
          filter_upwards [hg_ae] with z hz
          have hgz : g z = 0 := sq_eq_zero_iff.mp hz
          have h1 : f z ≤ |x - y| * |z| := by simpa [hgz] using hfg z
          exact (pow_le_pow_left₀ (hf0 z) h1 2).trans_eq (by rw [mul_pow, sq_abs, sq_abs])
        have hz2_eq1 : ∫ z : ℝ, z ^ 2 ∂γ = 1 := by
          simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
        have hint_le := integral_mono_ae hf_int (hz2.const_mul _) hf_le_ae
        rw [integral_const_mul, hz2_eq1, mul_one] at hint_le
        have hB_z : B = 0 := by simp [B, ← hg_z]
        rw [hB_z, zero_add, ← Real.sqrt_sq (abs_nonneg (x - y))]
        exact Real.sqrt_le_sqrt hint_le
      · have hB_pos : 0 < B := Real.sqrt_pos.mpr hg_pos
        have hz2_eq1 : ∫ z : ℝ, z ^ 2 ∂γ = 1 := by
          simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
        have hdom_gz : Integrable (fun z ↦ (g z ^ 2 + z ^ 2) / 2) γ :=
          ((hg_int.add hz2).div_const 2).congr (.of_forall fun _ ↦ rfl)
        have hgz_int : Integrable (fun z ↦ g z * |z|) γ := by
          refine hdom_gz.mono' (hgm.mul (by fun_prop)) (.of_forall fun z ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (hg0 z) (abs_nonneg z))]
          nlinarith [sq_nonneg (g z - |z|), sq_abs z]
        have hcs : ∫ z, g z * |z| ∂γ ≤ B := by
          have hpt : ∀ z, 2 * B * (g z * |z|) ≤ g z ^ 2 + B ^ 2 * z ^ 2 := fun z ↦ by
            nlinarith [sq_nonneg (g z - B * |z|), sq_abs z]
          have hrhs_int : Integrable (fun z ↦ g z ^ 2 + B ^ 2 * z ^ 2) γ :=
            (hg_int.add (hz2.const_mul (B ^ 2))).congr (.of_forall fun _ ↦ rfl)
          have hint := integral_mono (hgz_int.const_mul (2 * B)) hrhs_int hpt
          rw [integral_const_mul,
            integral_add hg_int (hz2.const_mul (B ^ 2)), integral_const_mul,
            hz2_eq1, mul_one, ← hBsq] at hint
          exact le_of_mul_le_mul_left (hint.trans_eq (by ring)) (by positivity : 0 < 2 * B)
        have hpt2 : ∀ z, f z ^ 2 ≤ (g z ^ 2 + 2 * |x - y| * (g z * |z|)) + |x - y| ^ 2 * z ^ 2 := by
          intro z
          have h1 := pow_le_pow_left₀ (hf0 z) (hfg z) 2
          nlinarith [sq_abs z]
        have h1_int : Integrable (fun z ↦ g z ^ 2 + 2 * |x - y| * (g z * |z|)) γ :=
          (hg_int.add (hgz_int.const_mul (2 * |x - y|))).congr (.of_forall fun _ ↦ rfl)
        have h2_int : Integrable
            (fun z ↦ (g z ^ 2 + 2 * |x - y| * (g z * |z|)) + |x - y| ^ 2 * z ^ 2) γ :=
          (h1_int.add (hz2.const_mul (|x - y| ^ 2))).congr (.of_forall fun _ ↦ rfl)
        have hint2 := integral_mono hf_int h2_int hpt2
        rw [integral_add h1_int (hz2.const_mul (|x - y| ^ 2)),
          integral_add hg_int (hgz_int.const_mul (2 * |x - y|)),
          integral_const_mul, integral_const_mul,
          hz2_eq1, mul_one, ← hBsq] at hint2
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith
  have huv : ∀ z, u z ≤ v z + |x - y| * |z| := fun z ↦ by
    refine max_le ?_ (by positivity)
    have h1 : (x - y) * z ≤ |x - y| * |z| := by
      rw [← abs_mul]; exact le_abs_self _
    linarith [le_max_left (y * z - a) 0]
  have hvu : ∀ z, v z ≤ u z + |x - y| * |z| := fun z ↦ by
    refine max_le ?_ (by positivity)
    have h1 : (y - x) * z ≤ |x - y| * |z| := by
      calc (y - x) * z ≤ |(y - x) * z| := le_abs_self _
        _ = |x - y| * |z| := by rw [abs_mul, abs_sub_comm]
    linarith [le_max_left (x * z - a) 0]
  have hL := hstep (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) huv
    (by fun_prop) (by fun_prop) hu_int hv_int
  have hR := hstep (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) hvu
    (by fun_prop) (by fun_prop) hv_int hu_int
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Global `√(m / n)`-Lipschitz continuity of `rlpEmpiricalProfile n a` on `ℝ`. -/
theorem abs_rlpEmpiricalProfile_sub_le (n : ℕ) {m : ℕ} (a : Fin m → ℝ) (x y : ℝ) :
    |rlpEmpiricalProfile n a x - rlpEmpiricalProfile n a y| ≤
      Real.sqrt ((m : ℝ) / n) * |x - y| := by
  let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦
    Real.sqrt (∫ z : ℝ, max (x * z - a i) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1))
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦
    Real.sqrt (∫ z : ℝ, max (y * z - a i) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1))
  have hw : rlpEmpiricalProfile n a x = (Real.sqrt (n : ℝ))⁻¹ * ‖w‖ := by
    rw [rlpEmpiricalProfile_def, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
      Real.sqrt_inv]
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg w), EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, Real.norm_eq_abs, sq_abs]
    exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hu : rlpEmpiricalProfile n a y = (Real.sqrt (n : ℝ))⁻¹ * ‖u‖ := by
    rw [rlpEmpiricalProfile_def, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg n)),
      Real.sqrt_inv]
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg u), EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [u, Real.norm_eq_abs, sq_abs]
    exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hdiff : ‖w - u‖ ≤ Real.sqrt (m : ℝ) * |x - y| := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i : Fin m, ‖(w - u) i‖ ^ 2
        ≤ ∑ _i : Fin m, |x - y| ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [PiLp.sub_apply, Real.norm_eq_abs, w, u]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sqrt_coord_posPart_sub_le (a i) x y) 2
      _ = (m : ℝ) * |x - y| ^ 2 := by simp
  rw [hw, hu, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc (Real.sqrt (n : ℝ))⁻¹ * |‖w‖ - ‖u‖|
      ≤ (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (m : ℝ) * |x - y|) :=
        mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le w u).trans hdiff)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = Real.sqrt ((m : ℝ) / n) * |x - y| := by
        rw [div_eq_mul_inv, Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_inv]; ring

/-- Uniform large-`x` quadratic deviation bound for `(rlpEmpiricalProfile n a x / x)^2` around
`m / (2 * n)` controlled solely by the empirical second moment `n⁻¹ ∑ᵢ aᵢ²`. -/
theorem abs_div_sq_rlpEmpiricalProfile_sub_half_le {n m : ℕ} (hn : 0 < n)
    (a : Fin m → ℝ) {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    |(rlpEmpiricalProfile n a x / x) ^ 2 - (m : ℝ) / (2 * n)| ≤
      ((m : ℝ) / n) * η + (1 + 1 / (2 * η)) * ((n : ℝ)⁻¹ * ∑ i : Fin m, a i ^ 2) / x ^ 2 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [rlpEmpiricalProfile_eq_of_pos n a hx, mul_div_cancel_left₀ _ hx.ne',
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun i _ ↦ (gaussianPosPartSqMean_pos _).le))]
  have hhalf_eq : (m : ℝ) / (2 * n) = (n : ℝ)⁻¹ * ∑ _i : Fin m, (1 / 2 : ℝ) := by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  rw [hhalf_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hsum : |∑ i : Fin m, (gaussianPosPartSqMean (a i / x) - 1 / 2)| ≤
      ∑ i : Fin m, (η + (1 + 1 / (2 * η)) * (a i / x) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    set t := a i / x
    have h1 := abs_gaussianPosPartSqMean_sub_half_le t
    have hyoung : Real.sqrt 2 * |t| ≤ η + t ^ 2 / (2 * η) := by
      have hsq : 0 ≤ (Real.sqrt 2 * η - |t|) ^ 2 := sq_nonneg _
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hmul : (Real.sqrt 2 * |t|) * (2 * η) ≤ 2 * η ^ 2 + t ^ 2 := by
        nlinarith [sq_abs t]
      have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * η)).mpr hmul
      have hsplit : (2 * η ^ 2 + t ^ 2) / (2 * η) = η + t ^ 2 / (2 * η) := by
        field_simp [hη.ne']
      linarith
    calc |gaussianPosPartSqMean t - 1 / 2|
        ≤ |t| * (Real.sqrt 2 + |t|) := h1
      _ = Real.sqrt 2 * |t| + t ^ 2 := by rw [← sq_abs t]; ring
      _ ≤ (η + t ^ 2 / (2 * η)) + t ^ 2 := by linarith [hyoung]
      _ = η + (1 + 1 / (2 * η)) * t ^ 2 := by ring
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  simp only [div_pow, ← mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
  field_simp [hn_pos.ne', hx.ne', hη.ne']

/-- All-ones asymptotic constraint profile (`eq:thm2a11a1`, `\a = \1`). -/
def rlpUnitProfile (α x : ℝ) : ℝ :=
  Real.sqrt (α * ∫ z : ℝ, max (x * z - 1) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1))

/-- Definitional unfolding of `rlpUnitProfile`. -/
theorem rlpUnitProfile_def (α x : ℝ) :
    rlpUnitProfile α x =
      Real.sqrt (α * ∫ z : ℝ, max (x * z - 1) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) := by
  rfl

theorem rlpUnitProfile_nonneg (α x : ℝ) : 0 ≤ rlpUnitProfile α x :=
  Real.sqrt_nonneg _

@[simp]
theorem rlpUnitProfile_zero (α : ℝ) :
    rlpUnitProfile α 0 = 0 := by
  simp [rlpUnitProfile_def]

/-- Positive-`x` closed form `rlpUnitProfile α x = x * √(α * g(1 / x))` (`eq:thm2a11a1`). -/
theorem rlpUnitProfile_eq_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    rlpUnitProfile α x = x * Real.sqrt (α * gaussianPosPartSqMean (1 / x)) := by
  have hfun : (fun z : ℝ ↦ max (x * z - 1) 0 ^ 2) =
      fun z : ℝ ↦ x ^ 2 * max (z - 1 / x) 0 ^ 2 := by
    ext z
    rw [← mul_pow, mul_max_of_nonneg _ _ hx.le, mul_zero, mul_sub, mul_div_cancel₀ _ hx.ne']
  rw [rlpUnitProfile_def, hfun, integral_const_mul, integral_max_sub_sq_gaussianReal,
    show α * (x ^ 2 * gaussianPosPartSqMean (1 / x)) =
      x ^ 2 * (α * gaussianPosPartSqMean (1 / x)) by ring,
    Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]

/-- `rlpEmpiricalProfile` for the all-ones RHS equals `rlpUnitProfile (m / n)`. -/
theorem rlpEmpiricalProfile_const_one (n m : ℕ) (x : ℝ) :
    rlpEmpiricalProfile n (fun _ : Fin m ↦ (1 : ℝ)) x = rlpUnitProfile ((m : ℝ) / n) x := by
  rw [rlpEmpiricalProfile_def, rlpUnitProfile_def, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, div_eq_mul_inv]
  ring_nf

/-- `√α`-Lipschitz continuity of `rlpUnitProfile α` on `ℝ`. -/
theorem abs_rlpUnitProfile_sub_le {α : ℝ} (hα : 0 ≤ α) (x y : ℝ) :
    |rlpUnitProfile α x - rlpUnitProfile α y| ≤ Real.sqrt α * |x - y| := by
  rw [rlpUnitProfile_def, rlpUnitProfile_def, Real.sqrt_mul hα, Real.sqrt_mul hα,
    ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg α)]
  exact mul_le_mul_of_nonneg_left (abs_sqrt_coord_posPart_sub_le 1 x y) (Real.sqrt_nonneg α)

/-- Optimal objective `ξ_opt(α)` for the all-ones Gaussian polyhedron (`eq:thm2a11a1`). -/
def rlpOptObjective (α : ℝ) : ℝ :=
  rlpOptObjectiveOfProfile (rlpUnitProfile α)

/-- Definitional unfolding of `rlpOptObjective`. -/
theorem rlpOptObjective_def (α : ℝ) :
    rlpOptObjective α = rlpOptObjectiveOfProfile (rlpUnitProfile α) := by
  rfl

/-- Existence of a Slater point `0 < x₀` with `rlpUnitProfile α x₀ < x₀` for any `0 < α`. -/
theorem exists_slater_rlpUnitProfile {α : ℝ} (hα : 0 < α) :
    ∃ x₀ > 0, rlpUnitProfile α x₀ < x₀ := by
  have hev := (tendsto_gaussianPosPartSqMean_atTop.eventually (gt_mem_nhds (inv_pos.mpr hα))).and
    (eventually_gt_atTop (0 : ℝ))
  obtain ⟨t, ht_lt, ht_pos⟩ := hev.exists
  refine ⟨1 / t, one_div_pos.mpr ht_pos, ?_⟩
  rw [rlpUnitProfile_eq_of_pos α (one_div_pos.mpr ht_pos), one_div_one_div]
  have hlt1 : Real.sqrt (α * gaussianPosPartSqMean t) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    calc α * gaussianPosPartSqMean t < α * α⁻¹ := mul_lt_mul_of_pos_left ht_lt hα
      _ = 1 := mul_inv_cancel₀ hα.ne'
  exact mul_lt_of_lt_one_right (one_div_pos.mpr ht_pos) hlt1

/-- Radial confinement and Slater witness for `rlpUnitProfile α` when `2 < α`. -/
theorem exists_out_rlpUnitProfile {α : ℝ} (hα : 2 < α) :
    ∃ R_x > 0, (∃ x₀ > 0, x₀ ≤ R_x ∧ rlpUnitProfile α x₀ < x₀) ∧
      ∀ x, R_x < x → x < rlpUnitProfile α x := by
  have hα_pos : 0 < α := by linarith
  obtain ⟨x₀, hx₀_pos, hFx₀⟩ := exists_slater_rlpUnitProfile hα_pos
  have hlim : α⁻¹ < gaussianPosPartSqMean 0 := by
    rw [gaussianPosPartSqMean_zero]
    calc α⁻¹ < 2⁻¹ := (inv_lt_inv₀ hα_pos zero_lt_two).mpr hα
      _ = 1 / 2 := by norm_num
  have hcont := continuous_gaussianPosPartSqMean.continuousAt.eventually (lt_mem_nhds hlim)
  rw [Metric.eventually_nhds_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont
  let R_x := max x₀ (2 / δ)
  have hRx_pos : 0 < R_x := lt_of_lt_of_le hx₀_pos (le_max_left _ _)
  refine ⟨R_x, hRx_pos, ⟨x₀, hx₀_pos, le_max_left _ _, hFx₀⟩, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hRx_pos.trans hx
  have hinv_lt : dist (1 / x) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hx_pos)]
    have hgt : 2 / δ < x := (le_max_right x₀ (2 / δ)).trans_lt hx
    have h1 : 1 / x < δ / 2 := (one_div_lt hx_pos (half_pos hδ_pos)).mpr
      (by linarith [show 1 / (δ / 2) = 2 / δ by ring])
    linarith
  have hg_gt : α⁻¹ < gaussianPosPartSqMean (1 / x) := hδ hinv_lt
  have hsqrt_gt : 1 < Real.sqrt (α * gaussianPosPartSqMean (1 / x)) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [one_pow]
    exact (inv_lt_iff_one_lt_mul₀' hα_pos).mp hg_gt
  rw [rlpUnitProfile_eq_of_pos α hx_pos]
  exact lt_mul_of_one_lt_right hx_pos hsqrt_gt

/-- Strict negativity `rlpOptObjective α < 0` for `2 < α`. -/
theorem rlpOptObjective_lt_zero {α : ℝ} (hα : 2 < α) :
    rlpOptObjective α < 0 := by
  obtain ⟨R_x, _, ⟨x₀, hx₀_pos, _, hFx₀⟩, hout⟩ := exists_out_rlpUnitProfile hα
  exact (rlpOptObjectiveOfProfile_le_of_slater hx₀_pos
    (rlpUnitProfile_nonneg α x₀) hFx₀ (bddBelow_rlpOptObjectiveOfProfile_of_out hout)).2

/-- Closed-form `erfc` representation of `rlpOptObjective α` over all `x > 0` (`eq:thm2a11a1`,
with exact negative sign). -/
theorem rlpOptObjective_eq_iInf_erfc {α : ℝ} (hα : 2 < α) :
    rlpOptObjective α =
      ⨅ x : Ioi (0 : ℝ), -Real.sqrt (x.1 ^ 2 - x.1 ^ 2 * α *
        ((1 / 2) * ((1 / x.1) ^ 2 + 1) * TauCeti.Real.erfc ((1 / x.1) / Real.sqrt 2) -
          (1 / x.1) * Real.exp (-(1 / x.1) ^ 2 / 2) / Real.sqrt (2 * Real.pi))) := by
  have hα_pos : 0 < α := by linarith
  obtain ⟨R_x, hRx_pos, ⟨x₀, hx₀_pos, _, hFx₀⟩, hout⟩ := exists_out_rlpUnitProfile hα
  have hbdd := bddBelow_rlpOptObjectiveOfProfile_of_out hout
  have hv_neg : rlpOptObjective α < 0 := rlpOptObjective_lt_zero hα
  have hfun_eq : ∀ x : Ioi (0 : ℝ),
      -Real.sqrt (x.1 ^ 2 - x.1 ^ 2 * α *
        ((1 / 2) * ((1 / x.1) ^ 2 + 1) * TauCeti.Real.erfc ((1 / x.1) / Real.sqrt 2) -
          (1 / x.1) * Real.exp (-(1 / x.1) ^ 2 / 2) / Real.sqrt (2 * Real.pi))) =
      -Real.sqrt (x.1 ^ 2 - rlpUnitProfile α x.1 ^ 2) := by
    intro ⟨x, hx⟩
    rw [← gaussianPosPartSqMean_eq_erfc (1 / x), rlpUnitProfile_eq_of_pos α hx,
      mul_pow, Real.sq_sqrt (mul_nonneg hα_pos.le (gaussianPosPartSqMean_pos _).le)]
    ring_nf
  simp_rw [hfun_eq]
  have hbdd_all : BddBelow (Set.range fun x : Ioi (0 : ℝ) ↦
      -Real.sqrt (x.1 ^ 2 - rlpUnitProfile α x.1 ^ 2)) := by
    refine ⟨-R_x, ?_⟩
    rintro _ ⟨⟨x, hx_mem⟩, rfl⟩
    have hx : 0 < x := hx_mem
    dsimp only
    rcases le_or_gt (rlpUnitProfile α x) x with hle | hgt
    · have hle_Rx : x ≤ R_x := le_of_not_gt fun hRx ↦ (hout x hRx).not_ge hle
      have hs : Real.sqrt (x ^ 2 - rlpUnitProfile α x ^ 2) ≤ x :=
        Real.sqrt_le_iff.mpr ⟨hx.le, by nlinarith [sq_nonneg (rlpUnitProfile α x)]⟩
      linarith
    · have hnp : x ^ 2 - rlpUnitProfile α x ^ 2 ≤ 0 := by
        have := pow_lt_pow_left₀ hgt hx.le two_ne_zero
        linarith
      rw [Real.sqrt_eq_zero_of_nonpos hnp, neg_zero]
      linarith
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun ⟨x, hx_mem⟩ ↦ ?_
    have hx : 0 < x := hx_mem
    rcases le_or_gt (rlpUnitProfile α x) x with hle | hgt
    · rw [rlpOptObjective_def, rlpOptObjectiveOfProfile_def]
      exact csInf_le hbdd ⟨x, ⟨hx, hle⟩, rfl⟩
    · have hnp : x ^ 2 - rlpUnitProfile α x ^ 2 ≤ 0 := by
        have := pow_lt_pow_left₀ hgt hx.le two_ne_zero
        linarith
      rw [Real.sqrt_eq_zero_of_nonpos hnp, neg_zero]
      exact hv_neg.le
  · rw [rlpOptObjective_def, rlpOptObjectiveOfProfile_def]
    refine le_csInf ⟨_, x₀, ⟨hx₀_pos, hFx₀.le⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ciInf_le hbdd_all ⟨x, hx.1⟩

/-- Distributional constraint profile `√(α E_{a ~ ν}[E_{Z}[max(x Z - a, 0)^2]])` for i.i.d.
random constraint right-hand sides (`eq:thm2a11a1`, L1299–1303). -/
def rlpLawProfile (α : ℝ) (ν : Measure ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (α * ∫ a : ℝ,
    (∫ z : ℝ, max (x * z - a) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) ∂ν)

/-- Definitional unfolding of `rlpLawProfile`. -/
theorem rlpLawProfile_def (α : ℝ) (ν : Measure ℝ) (x : ℝ) :
    rlpLawProfile α ν x =
      Real.sqrt (α * ∫ a : ℝ,
        (∫ z : ℝ, max (x * z - a) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) ∂ν) := by
  rfl

theorem rlpLawProfile_nonneg (α : ℝ) (ν : Measure ℝ) (x : ℝ) :
    0 ≤ rlpLawProfile α ν x :=
  Real.sqrt_nonneg _

/-- Positive-`x` closed form `rlpLawProfile α ν x = x * √(α * ∫ a, g(a / x) ∂ν)`. -/
theorem rlpLawProfile_eq_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) (ν : Measure ℝ) :
    rlpLawProfile α ν x =
      x * Real.sqrt (α * ∫ a : ℝ, gaussianPosPartSqMean (a / x) ∂ν) := by
  have hinner : ∀ a : ℝ,
      ∫ z : ℝ, max (x * z - a) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) =
        x ^ 2 * gaussianPosPartSqMean (a / x) := by
    intro a
    have hfun : (fun z : ℝ ↦ max (x * z - a) 0 ^ 2) =
        fun z : ℝ ↦ x ^ 2 * max (z - a / x) 0 ^ 2 := by
      ext z
      rw [← mul_pow, mul_max_of_nonneg _ _ hx.le, mul_zero, mul_sub, mul_div_cancel₀ _ hx.ne']
    rw [hfun, integral_const_mul, integral_max_sub_sq_gaussianReal]
  rw [rlpLawProfile_def]
  simp_rw [hinner]
  rw [integral_const_mul,
    show α * (x ^ 2 * ∫ a : ℝ, gaussianPosPartSqMean (a / x) ∂ν) =
      x ^ 2 * (α * ∫ a : ℝ, gaussianPosPartSqMean (a / x) ∂ν) by ring,
    Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]

/-- Optimal objective for random i.i.d. constraint right-hand sides `aᵢ ~ ν` (`eq:thm2a11a1`). -/
def rlpOptObjectiveLaw (α : ℝ) (ν : Measure ℝ) : ℝ :=
  rlpOptObjectiveOfProfile (rlpLawProfile α ν)

/-- Definitional unfolding of `rlpOptObjectiveLaw`. -/
theorem rlpOptObjectiveLaw_def (α : ℝ) (ν : Measure ℝ) :
    rlpOptObjectiveLaw α ν = rlpOptObjectiveOfProfile (rlpLawProfile α ν) := by
  rfl

/-- Integrability of `a ↦ ∫ z, max (x * z - a) 0 ^ 2 ∂γ` under finite second moment. -/
theorem integrable_coord_posPart_sq_of_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν2 : Integrable (fun a : ℝ ↦ a ^ 2) ν) (x : ℝ) :
    Integrable (fun a : ℝ ↦
      ∫ z : ℝ, max (x * z - a) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) ν := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  have hz1 : Integrable (fun z : ℝ ↦ |z|) γ :=
    (memLp_id_stdGaussianReal.integrable one_le_two).norm
  have hcont : Continuous (fun a : ℝ ↦ ∫ z : ℝ, max (x * z - a) 0 ^ 2 ∂γ) := by
    rw [Metric.continuous_iff]
    intro a ε hε
    set M := 2 * |x| * (∫ z : ℝ, |z| ∂γ) + 2 * |a| + 2
    have hM_pos : 0 < M := by
      have : 0 ≤ ∫ z : ℝ, |z| ∂γ := integral_nonneg fun _ ↦ abs_nonneg _
      positivity
    refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun b hb ↦ ?_⟩
    rw [Real.dist_eq] at hb ⊢
    have hba1 : |b - a| < 1 := hb.trans_le (min_le_left _ _)
    have hbaM : |b - a| < ε / M := hb.trans_le (min_le_right _ _)
    have hb_le : |b| ≤ |a| + 1 := by linarith [abs_sub_abs_le_abs_sub b a]
    rw [← integral_sub (integrable_max_mul_sub_sq_gaussianReal x b)
      (integrable_max_mul_sub_sq_gaussianReal x a)]
    have hsum1_int : Integrable (fun z : ℝ ↦ 2 * |x| * |z| + |a|) γ := by
      simpa [Pi.add_apply] using (hz1.const_mul (2 * |x|)).add (integrable_const |a|)
    have hsum2_int : Integrable (fun z : ℝ ↦ (2 * |x| * |z| + |a|) + |b|) γ := by
      simpa [Pi.add_apply] using hsum1_int.add (integrable_const |b|)
    have hdom_int : Integrable (fun z : ℝ ↦ |b - a| * ((2 * |x| * |z| + |a|) + |b|)) γ :=
      hsum2_int.const_mul |b - a|
    have hpt : ∀ z : ℝ, ‖max (x * z - b) 0 ^ 2 - max (x * z - a) 0 ^ 2‖ ≤
        |b - a| * ((2 * |x| * |z| + |a|) + |b|) := fun z ↦ by
      set ub := max (x * z - b) 0
      set ua := max (x * z - a) 0
      have hub : ub ≤ |x| * |z| + |b| :=
        max_le (by have := le_abs_self (x * z); rw [abs_mul] at this
                   linarith [neg_abs_le b]) (by positivity)
      have hua : ua ≤ |x| * |z| + |a| :=
        max_le (by have := le_abs_self (x * z); rw [abs_mul] at this
                   linarith [neg_abs_le a]) (by positivity)
      have hdiff : |ub - ua| ≤ |b - a| := abs_le.mpr
        ⟨by have := neg_abs_le (a - b); rw [abs_sub_comm] at this
            exact neg_le_sub_iff_le_add.mpr
              (max_le (by linarith [le_max_left (x * z - b) 0]) (by positivity)),
         sub_le_iff_le_add.mpr (max_le
            (by have := le_abs_self (a - b); rw [abs_sub_comm] at this
                linarith [le_max_left (x * z - a) 0]) (by positivity))⟩
      have hsum_nn : 0 ≤ ub + ua := add_nonneg (le_max_right _ _) (le_max_right _ _)
      have habs_sum : |ub + ua| = ub + ua := abs_of_nonneg hsum_nn
      rw [Real.norm_eq_abs, show ub ^ 2 - ua ^ 2 = (ub - ua) * (ub + ua) by ring, abs_mul,
        habs_sum]
      exact mul_le_mul hdiff (by linarith) hsum_nn (abs_nonneg _)
    have hnorm_int : Integrable (fun z : ℝ ↦
        ‖max (x * z - b) 0 ^ 2 - max (x * z - a) 0 ^ 2‖) γ := by
      have hsub := (integrable_max_mul_sub_sq_gaussianReal x b).sub
        (integrable_max_mul_sub_sq_gaussianReal x a)
      simpa [Pi.sub_apply] using hsub.norm
    have hint_le := (norm_integral_le_integral_norm _).trans
      (integral_mono hnorm_int hdom_int hpt)
    rw [Real.norm_eq_abs, integral_const_mul, integral_add hsum1_int (integrable_const |b|),
      integral_add (hz1.const_mul (2 * |x|)) (integrable_const |a|),
      integral_const_mul, integral_const, integral_const, probReal_univ, one_smul,
      one_smul] at hint_le
    have hsum_le : (2 * |x| * (∫ z : ℝ, |z| ∂γ) + |a|) + |b| ≤ M := by simp only [M]; linarith
    calc |∫ z : ℝ, (max (x * z - b) 0 ^ 2 - max (x * z - a) 0 ^ 2) ∂γ|
        ≤ |b - a| * M := hint_le.trans (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _))
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hbaM hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  have hdom : Integrable (fun a : ℝ ↦ 2 * (x ^ 2 + a ^ 2)) ν := by
    simpa [Pi.add_apply] using ((integrable_const (x ^ 2)).add hν2).const_mul 2
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun a ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) γ := memLp_id_stdGaussianReal.integrable_sq
  have hinner_dom : Integrable (fun z : ℝ ↦ 2 * (x ^ 2 * z ^ 2 + a ^ 2)) γ := by
    simpa [Pi.add_apply] using ((hz2.const_mul (x ^ 2)).add (integrable_const (a ^ 2))).const_mul 2
  have hle := integral_mono (integrable_max_mul_sub_sq_gaussianReal x a) hinner_dom fun z ↦ by
    rcases le_total (x * z - a) 0 with h | h
    · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
    · rw [max_eq_left h]; nlinarith [sq_nonneg (x * z + a)]
  refine hle.trans_eq ?_
  have hadd_int : Integrable (fun z : ℝ ↦ x ^ 2 * z ^ 2 + a ^ 2) γ := by
    simpa [Pi.add_apply] using (hz2.const_mul (x ^ 2)).add (integrable_const (a ^ 2))
  rw [integral_const_mul, integral_add (hz2.const_mul (x ^ 2)) (integrable_const (a ^ 2)),
    integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal 0 1, integral_const]
  simp

/-- Large-`x` radial growth `x < rlpLawProfile α ν x` for `2 < α` and finite second moment. -/
theorem exists_out_rlpLawProfile {α : ℝ} (hα : 2 < α) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun a : ℝ ↦ a ^ 2) ν) :
    ∃ R₀ > 0, ∀ x, R₀ < x → x < rlpLawProfile α ν x := by
  have hα_pos : 0 < α := by linarith
  set η := (α - 2) / (4 * α)
  have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
  set C := 1 + 1 / (2 * η)
  have hC_pos : 0 < C := by positivity
  set M₂ := max 1 (∫ a : ℝ, a ^ 2 ∂ν)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R₀ := Real.sqrt (4 * α * C * M₂ / (α - 2))
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (div_pos (by positivity) (by linarith))
  refine ⟨R₀, hR₀_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hR₀_pos.trans hx
  have hgp_int : Integrable (fun a : ℝ ↦ gaussianPosPartSqMean (a / x)) ν := by
    have hdom : Integrable (fun a : ℝ ↦ 2 * (1 + a ^ 2 / x ^ 2)) ν := by
      simpa [Pi.add_apply] using ((integrable_const 1).add (hν2.div_const (x ^ 2))).const_mul 2
    have hcont : Continuous (fun a : ℝ ↦ gaussianPosPartSqMean (a / x)) :=
      continuous_gaussianPosPartSqMean.comp (continuous_id.div_const x)
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun a ↦ ?_)
    rw [Real.norm_of_nonneg (gaussianPosPartSqMean_pos _).le, ← div_pow]
    exact gaussianPosPartSqMean_le_two_mul_one_add_sq (a / x)
  have hpt : ∀ a : ℝ, 1 / 2 - η - C * (a ^ 2 / x ^ 2) ≤ gaussianPosPartSqMean (a / x) := by
    intro a
    set t := a / x
    have h1 := (abs_le.mp (abs_gaussianPosPartSqMean_sub_half_le t)).1
    have hyoung : Real.sqrt 2 * |t| ≤ η + t ^ 2 / (2 * η) := by
      have hsq : 0 ≤ (Real.sqrt 2 * η - |t|) ^ 2 := sq_nonneg _
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hmul : (Real.sqrt 2 * |t|) * (2 * η) ≤ 2 * η ^ 2 + t ^ 2 := by
        nlinarith [sq_abs t]
      have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * η)).mpr hmul
      have hsplit : (2 * η ^ 2 + t ^ 2) / (2 * η) = η + t ^ 2 / (2 * η) := by
        field_simp [hη_pos.ne']
      linarith
    have hprod : |t| * (Real.sqrt 2 + |t|) ≤ η + C * (a ^ 2 / x ^ 2) := by
      calc |t| * (Real.sqrt 2 + |t|)
          = Real.sqrt 2 * |t| + t ^ 2 := by rw [← sq_abs t]; ring
        _ ≤ (η + t ^ 2 / (2 * η)) + t ^ 2 := by linarith [hyoung]
        _ = η + C * (a ^ 2 / x ^ 2) := by simp only [C, t, div_pow]; ring
    linarith
  have hlow_int : Integrable (fun a : ℝ ↦ (1 / 2 - η) - C * (a ^ 2 / x ^ 2)) ν :=
    ((integrable_const (1 / 2 - η)).sub ((hν2.div_const (x ^ 2)).const_mul C)).congr
      (.of_forall fun _ ↦ rfl)
  have hint_ge := integral_mono hlow_int hgp_int hpt
  rw [integral_sub (integrable_const _) ((hν2.div_const _).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_div] at hint_ge
  have hx_sq_gt : 4 * α * C * M₂ / (α - 2) < x ^ 2 := by
    have := pow_lt_pow_left₀ hx hR₀_pos.le two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg (by positivity) (by linarith))] at this
  have htail_lt : C * ((∫ a : ℝ, a ^ 2 ∂ν) / x ^ 2) < (α - 2) / (4 * α) := by
    have hle_M : ∫ a : ℝ, a ^ 2 ∂ν ≤ M₂ := le_max_right _ _
    have h1 : C * ((∫ a : ℝ, a ^ 2 ∂ν) / x ^ 2) ≤ C * M₂ / x ^ 2 :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle_M (sq_nonneg x))
        hC_pos.le).trans_eq (mul_div_assoc C M₂ (x ^ 2)).symm
    refine h1.trans_lt ?_
    rw [div_lt_iff₀ (sq_pos_of_pos hx_pos)]
    have hmul := (div_lt_iff₀ (by linarith : 0 < α - 2)).mp hx_sq_gt
    have : ((α - 2) / (4 * α)) * x ^ 2 = ((α - 2) * x ^ 2) / (4 * α) := by ring
    rw [this, lt_div_iff₀ (by positivity : 0 < 4 * α)]
    linarith
  have hint_gt_inv : α⁻¹ < ∫ a : ℝ, gaussianPosPartSqMean (a / x) ∂ν := by
    have hαη : 1 / 2 - η - (α - 2) / (4 * α) = 1 / α := by
      simp only [η]; field_simp [hα_pos.ne']; ring
    rw [← one_div]
    linarith
  rw [rlpLawProfile_eq_of_pos α hx_pos]
  refine lt_mul_of_one_lt_right hx_pos (Real.lt_sqrt_of_sq_lt ?_)
  rw [one_pow]
  exact (inv_lt_iff_one_lt_mul₀' hα_pos).mp hint_gt_inv

/-- Existence of a Slater point `0 < x₀` with `rlpLawProfile α ν x₀ < x₀` whenever `a > 0`
`ν`-almost everywhere. -/
theorem exists_slater_rlpLawProfile_of_ae_pos {α : ℝ} (hα : 0 < α)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hpos : ∀ᵐ a ∂ν, 0 < a) :
    ∃ x₀ > 0, rlpLawProfile α ν x₀ < x₀ := by
  have htend : Filter.Tendsto (fun k : ℕ ↦
      ∫ a : ℝ, gaussianPosPartSqMean (a * ((k : ℝ) + 1)) ∂ν) Filter.atTop (nhds 0) := by
    have h0 : ∫ _a : ℝ, (0 : ℝ) ∂ν = 0 := by simp
    rw [← h0]
    exact tendsto_integral_filter_of_dominated_convergence
      (F := fun (k : ℕ) (a : ℝ) ↦ gaussianPosPartSqMean (a * ((k : ℝ) + 1)))
      (fun _ ↦ (1 / 2 : ℝ))
      (.of_forall fun k ↦ (continuous_gaussianPosPartSqMean.comp
        (continuous_id.mul continuous_const)).aestronglyMeasurable)
      (.of_forall fun k ↦ by
        filter_upwards [hpos] with a ha
        rw [Real.norm_of_nonneg (gaussianPosPartSqMean_pos _).le, ← gaussianPosPartSqMean_zero]
        exact (strictAnti_gaussianPosPartSqMean (mul_pos ha (by positivity))).le)
      (integrable_const _)
      (by
        filter_upwards [hpos] with a ha
        exact tendsto_gaussianPosPartSqMean_atTop.comp
          (Filter.Tendsto.const_mul_atTop ha
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (inv_pos.mpr hα))).exists
  let x₀ := ((k : ℝ) + 1)⁻¹
  have hx₀_pos : 0 < x₀ := inv_pos.mpr (by positivity)
  refine ⟨x₀, hx₀_pos, ?_⟩
  rw [rlpLawProfile_eq_of_pos α hx₀_pos]
  have heq : (fun a : ℝ ↦ gaussianPosPartSqMean (a / x₀)) =
      fun a ↦ gaussianPosPartSqMean (a * ((k : ℝ) + 1)) := by
    ext a; simp [x₀, div_eq_mul_inv]
  rw [heq]
  refine mul_lt_of_lt_one_right hx₀_pos ?_
  rw [Real.sqrt_lt' zero_lt_one, one_pow]
  calc α * ∫ a : ℝ, gaussianPosPartSqMean (a * ((k : ℝ) + 1)) ∂ν
      < α * α⁻¹ := mul_lt_mul_of_pos_left hk hα
    _ = 1 := mul_inv_cancel₀ hα.ne'

end Profiles

end Papers.arxiv_2403_03637
