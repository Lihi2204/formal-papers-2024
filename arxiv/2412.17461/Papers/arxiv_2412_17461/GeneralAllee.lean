module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Hesoun, Petr Stehlík, "Heterogeneous
   carrying capacities and global extinction in metapopulations", arXiv:2412.17461,
   https://arxiv.org/abs/2412.17461. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17461.Model

/-!
# Unique Extinction Equilibrium for General Allee Viability Thresholds

Formalization of Section 4 (`a ∈ (0, 1)`) of Jakub Hesoun and Petr Stehlík, *Heterogeneous
carrying capacities and global extinction in metapopulations* (`arXiv:2412.17461v1`), including the
disproof of the printed upper bound in `\label{t:a}`, the repaired sharp upper bound and uniqueness
theorem, specialization to `a = 1 / 2`, and asymmetric witnesses at `a = 1 / 3` and `a = 2 / 3`.

## Main declarations

* **Parameter bounds and disproof**: `Papers.arxiv_2412_17461.alleeLowerBound`,
  `Papers.arxiv_2412_17461.alleeUpperBoundPaper`, `Papers.arxiv_2412_17461.alleeUpperBound`,
  `Papers.arxiv_2412_17461.rpow_three_halves_eq_mul_sqrt`,
  `Papers.arxiv_2412_17461.allee_P_sq_sub_Q_cube`,
  `Papers.arxiv_2412_17461.alleeUpperBoundPaper_lt_zero`,
  `Papers.arxiv_2412_17461.alleeLowerBound_pos`,
  `Papers.arxiv_2412_17461.not_exists_params_ineq_paper`.
* **Reaction bounds and stationary analysis**: `Papers.arxiv_2412_17461.alleeReaction_max_sub_eq`,
  `Papers.arxiv_2412_17461.alleeReaction_le_of_nonneg`,
  `Papers.arxiv_2412_17461.alleeReaction_secant_sub_eq`,
  `Papers.arxiv_2412_17461.alleeReaction_lt_secant`,
  `Papers.arxiv_2412_17461.min_neg_alleeReaction_le`,
  `Papers.arxiv_2412_17461.neg_alleeReaction_lt_of_one_le`,
  `Papers.arxiv_2412_17461.balancedAlleeField_nontrivial_mem_regions`,
  `Papers.arxiv_2412_17461.balancedAlleeField_no_stationary_omega1`,
  `Papers.arxiv_2412_17461.balancedAlleeField_no_stationary_omega2`.
* **Repaired theorem, `a = 1 / 2` specialization, and witnesses**:
  `Papers.arxiv_2412_17461.generalAllee_unique_stationary_repaired`,
  `Papers.arxiv_2412_17461.alleeLowerBound_one_half`,
  `Papers.arxiv_2412_17461.alleeUpperBound_one_half`,
  `Papers.arxiv_2412_17461.exists_generalAllee_witness_one_third`,
  `Papers.arxiv_2412_17461.exists_generalAllee_witness_two_thirds`.

## Source correspondence

- `paper.tex` (`arXiv:2412.17461v1`):
  - Section 4 (Eq. (13)): `Papers.arxiv_2412_17461.generalAlleeField`,
    `Papers.arxiv_2412_17461.balancedAlleeField`, `Papers.arxiv_2412_17461.alleeLowerBound`,
    `Papers.arxiv_2412_17461.alleeUpperBoundPaper`, `Papers.arxiv_2412_17461.alleeUpperBound`.
  - Theorem 9, Eq. (14): `Papers.arxiv_2412_17461.not_exists_params_ineq_paper`,
    `Papers.arxiv_2412_17461.generalAllee_unique_stationary_repaired`.
  - Eq. (2): `Papers.arxiv_2412_17461.alleeLowerBound_one_half`,
    `Papers.arxiv_2412_17461.alleeUpperBound_one_half`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2412_17461

/-! ### 1. Parameter Bounds and Printed-Bound Disproof -/

section ParameterBounds

/-- Lower ratio bound `L(a, k₁, k₂)` on `λ₁ / λ₂` for unique extinction equilibrium in the
general Allee model. -/
noncomputable def alleeLowerBound (a k₁ k₂ : ℝ) : ℝ :=
  2 * k₁ ^ 2 * ((a + 1) * (a - 1 / 2) * (a - 2) + (1 + a * (a - 1)) ^ ((3 : ℝ) / 2)) /
      (27 * (k₁ - k₂)) * max (1 / (a ^ 2 * (k₁ - a * k₂))) (1 / (a * k₁ - k₂))

theorem alleeLowerBound_def : alleeLowerBound = fun a k₁ k₂ : ℝ ↦
    2 * k₁ ^ 2 * ((a + 1) * (a - 1 / 2) * (a - 2) + (1 + a * (a - 1)) ^ ((3 : ℝ) / 2)) /
        (27 * (k₁ - k₂)) * max (1 / (a ^ 2 * (k₁ - a * k₂))) (1 / (a * k₁ - k₂)) := rfl

@[simp, grind =] theorem alleeLowerBound_apply (a k₁ k₂ : ℝ) : alleeLowerBound a k₁ k₂ =
    2 * k₁ ^ 2 * ((a + 1) * (a - 1 / 2) * (a - 2) + (1 + a * (a - 1)) ^ ((3 : ℝ) / 2)) /
        (27 * (k₁ - k₂)) * max (1 / (a ^ 2 * (k₁ - a * k₂))) (1 / (a * k₁ - k₂)) := rfl

/-- Printed upper ratio bound `U(a, k₁, k₂)` on `λ₁ / λ₂` from `arXiv:2412.17461v1`. -/
noncomputable def alleeUpperBoundPaper (a k₁ k₂ : ℝ) : ℝ :=
  2 * (a * k₁ - k₂) * (k₁ - k₂) *
      ((a + 1) * (a - 1 / 2) * (a - 2) - (1 - a * (1 - a)) ^ ((3 : ℝ) / 2)) / ((1 - a) * k₂ ^ 2)

theorem alleeUpperBoundPaper_def : alleeUpperBoundPaper = fun a k₁ k₂ : ℝ ↦
    2 * (a * k₁ - k₂) * (k₁ - k₂) *
        ((a + 1) * (a - 1 / 2) * (a - 2) - (1 - a * (1 - a)) ^ ((3 : ℝ) / 2)) /
      ((1 - a) * k₂ ^ 2) := rfl

@[simp, grind =] theorem alleeUpperBoundPaper_apply (a k₁ k₂ : ℝ) :
    alleeUpperBoundPaper a k₁ k₂ = 2 * (a * k₁ - k₂) * (k₁ - k₂) *
        ((a + 1) * (a - 1 / 2) * (a - 2) - (1 - a * (1 - a)) ^ ((3 : ℝ) / 2)) /
      ((1 - a) * k₂ ^ 2) := rfl

/-- Repaired upper ratio bound on `λ₁ / λ₂` for unique extinction equilibrium in the general Allee
model, correcting the sign reversal and `(1 - a)` exponent in `ODE.alleeUpperBoundPaper`. -/
noncomputable def alleeUpperBound (a k₁ k₂ : ℝ) : ℝ :=
  2 * (a * k₁ - k₂) * (k₁ - k₂) *
      ((1 - a * (1 - a)) ^ ((3 : ℝ) / 2) - (a + 1) * (a - 1 / 2) * (a - 2)) /
    ((1 - a) ^ 2 * k₂ ^ 2)

theorem alleeUpperBound_def : alleeUpperBound = fun a k₁ k₂ : ℝ ↦
    2 * (a * k₁ - k₂) * (k₁ - k₂) *
        ((1 - a * (1 - a)) ^ ((3 : ℝ) / 2) - (a + 1) * (a - 1 / 2) * (a - 2)) /
      ((1 - a) ^ 2 * k₂ ^ 2) := rfl

@[simp, grind =] theorem alleeUpperBound_apply (a k₁ k₂ : ℝ) : alleeUpperBound a k₁ k₂ =
    2 * (a * k₁ - k₂) * (k₁ - k₂) *
        ((1 - a * (1 - a)) ^ ((3 : ℝ) / 2) - (a + 1) * (a - 1 / 2) * (a - 2)) /
      ((1 - a) ^ 2 * k₂ ^ 2) := rfl

/-- For `0 ≤ x`, `x ^ (3 / 2) = x * Real.sqrt x`. -/
theorem rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · norm_num
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]

/-- Exact polynomial identity `((a + 1)(a - 1 / 2)(a - 2))^2 - (1 + a(a - 1))^3 =
-(27 / 4) * a^2 * (1 - a)^2`. -/
theorem allee_P_sq_sub_Q_cube (a : ℝ) :
    ((a + 1) * (a - 1 / 2) * (a - 2)) ^ 2 - (1 + a * (a - 1)) ^ 3 =
      -(27 / 4) * a ^ 2 * (1 - a) ^ 2 := by ring

private lemma alleeQ_pos (a : ℝ) : 0 < a ^ 2 - a + 1 := by nlinarith [sq_nonneg (a - 1 / 2)]

private lemma rpow_one_add_mul_sub (a : ℝ) :
    (1 + a * (a - 1)) ^ ((3 : ℝ) / 2) = (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1) := by
  rw [show 1 + a * (a - 1) = a ^ 2 - a + 1 by ring, rpow_three_halves_eq_mul_sqrt (alleeQ_pos a).le]

private lemma rpow_one_sub_mul_sub (a : ℝ) :
    (1 - a * (1 - a)) ^ ((3 : ℝ) / 2) = (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1) := by
  rw [show 1 - a * (1 - a) = a ^ 2 - a + 1 by ring, rpow_three_halves_eq_mul_sqrt (alleeQ_pos a).le]

private lemma abs_alleeP_lt_alleeQ_mul_sqrt {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    |(a + 1) * (a - 1 / 2) * (a - 2)| < (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1) := by
  set Q : ℝ := a ^ 2 - a + 1; set P : ℝ := (a + 1) * (a - 1 / 2) * (a - 2)
  have hQ : 0 < Q := alleeQ_pos a
  have hR_pos : 0 < Q * Real.sqrt Q := mul_pos hQ (Real.sqrt_pos.mpr hQ)
  have hR_sq : (Q * Real.sqrt Q) ^ 2 = Q ^ 3 := by rw [mul_pow, Real.sq_sqrt hQ.le]; ring
  have hdiff : P ^ 2 - Q ^ 3 = -(27 / 4) * a ^ 2 * (1 - a) ^ 2 := by
    dsimp [P, Q]; rw [← allee_P_sq_sub_Q_cube a]; ring
  have hP_sq : P ^ 2 < (Q * Real.sqrt Q) ^ 2 := by
    rw [hR_sq]; nlinarith [mul_pos (sq_pos_of_pos ha₀) (sq_pos_of_pos (sub_pos.mpr ha₁))]
  have h_abs : |P| < |Q * Real.sqrt Q| := sq_lt_sq.mp hP_sq
  rwa [abs_of_pos hR_pos] at h_abs

private lemma alleeP_add_alleeQ_mul_sqrt_pos {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    0 < (a + 1) * (a - 1 / 2) * (a - 2) + (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1) := by
  linarith [abs_alleeP_lt_alleeQ_mul_sqrt ha₀ ha₁, neg_le_abs ((a + 1) * (a - 1 / 2) * (a - 2))]

private lemma capacity_bounds_of_cap {a k₁ k₂ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hk₂ : 0 < k₂)
    (hcap : k₂ < a * k₁) : 0 < k₁ ∧ k₂ < k₁ ∧ 0 < a * k₁ - k₂ :=
  have hk₁ : 0 < k₁ := pos_of_mul_pos_right (hk₂.trans hcap) ha₀.le
  ⟨hk₁, hcap.trans (by nlinarith), sub_pos.mpr hcap⟩

/-- For `a ∈ (0, 1)` and `0 < k₂ < a * k₁`, the printed upper bound `ODE.alleeUpperBoundPaper`
is strictly negative. -/
theorem alleeUpperBoundPaper_lt_zero {a k₁ k₂ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hk₂ : 0 < k₂)
    (hcap : k₂ < a * k₁) : alleeUpperBoundPaper a k₁ k₂ < 0 := by
  obtain ⟨_, hk₂k₁, hdiff⟩ := capacity_bounds_of_cap ha₀ ha₁ hk₂ hcap
  have habs := abs_alleeP_lt_alleeQ_mul_sqrt ha₀ ha₁
  have hfac_neg :
      (a + 1) * (a - 1 / 2) * (a - 2) - (1 - a * (1 - a)) ^ ((3 : ℝ) / 2) < 0 := by
    rw [rpow_one_sub_mul_sub]; linarith [le_abs_self ((a + 1) * (a - 1 / 2) * (a - 2))]
  have hnum_neg :=
    mul_neg_of_pos_of_neg (mul_pos (mul_pos zero_lt_two hdiff) (sub_pos.mpr hk₂k₁)) hfac_neg
  rw [alleeUpperBoundPaper_apply]
  exact div_neg_of_neg_of_pos hnum_neg (mul_pos (sub_pos.mpr ha₁) (sq_pos_of_pos hk₂))

/-- For `a ∈ (0, 1)` and `0 < k₂ < a * k₁`, the lower bound `ODE.alleeLowerBound` is strictly
positive. -/
theorem alleeLowerBound_pos {a k₁ k₂ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hk₂ : 0 < k₂)
    (hcap : k₂ < a * k₁) : 0 < alleeLowerBound a k₁ k₂ := by
  obtain ⟨hk₁, hk₂k₁, hdiff⟩ := capacity_bounds_of_cap ha₀ ha₁ hk₂ hcap
  have hsum_pos :
      0 < (a + 1) * (a - 1 / 2) * (a - 2) + (1 + a * (a - 1)) ^ ((3 : ℝ) / 2) := by
    rw [rpow_one_add_mul_sub]; exact alleeP_add_alleeQ_mul_sqrt_pos ha₀ ha₁
  have hpref_pos := div_pos (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hk₁)) hsum_pos)
    (mul_pos (by norm_num : (0 : ℝ) < 27) (sub_pos.mpr hk₂k₁))
  rw [alleeLowerBound_apply]
  exact mul_pos hpref_pos (lt_max_of_lt_right (one_div_pos.mpr hdiff))

/-- No positive reaction strengths `lam₁, lam₂ > 0` can satisfy the printed ratio inequality
`ODE.alleeLowerBound a k₁ k₂ < lam₁ / lam₂ < ODE.alleeUpperBoundPaper a k₁ k₂` when `a ∈ (0, 1)`
and `0 < k₂ < a * k₁`. -/
theorem not_exists_params_ineq_paper {a k₁ k₂ lam₁ lam₂ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hk₂ : 0 < k₂) (hcap : k₂ < a * k₁) :
    ¬ (alleeLowerBound a k₁ k₂ < lam₁ / lam₂ ∧ lam₁ / lam₂ < alleeUpperBoundPaper a k₁ k₂) := by
  rintro ⟨_, hhi⟩
  linarith [alleeUpperBoundPaper_lt_zero ha₀ ha₁ hk₂ hcap, div_pos hlam₁ hlam₂]

end ParameterBounds

/-! ### 2. Analytic Bounds on the General Allee Reaction -/

section ReactionBounds

/-- Exact factored expansion of `M(a) - ODE.alleeReaction a s` around the local maximum
`s₊ = (1 + a + √(a² - a + 1)) / 3`. -/
theorem alleeReaction_max_sub_eq (a s : ℝ) :
    2 * ((a + 1) * (a - 1 / 2) * (a - 2) + (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1)) / 27 -
        alleeReaction a s =
      (s - (1 + a + Real.sqrt (a ^ 2 - a + 1)) / 3) ^ 2 *
        (s - (1 + a + Real.sqrt (a ^ 2 - a + 1)) / 3 + Real.sqrt (a ^ 2 - a + 1)) := by
  set q : ℝ := Real.sqrt (a ^ 2 - a + 1)
  have hq2 : q ^ 2 = a ^ 2 - a + 1 := Real.sq_sqrt (alleeQ_pos a).le
  have hq3 : q ^ 3 = (a ^ 2 - a + 1) * q := by rw [pow_succ, hq2]
  calc 2 * ((a + 1) * (a - 1 / 2) * (a - 2) + (a ^ 2 - a + 1) * q) / 27 - alleeReaction a s
      = (s - (1 + a) / 3) ^ 3 - (s - (1 + a) / 3) * q ^ 2 / 3 + 2 * q ^ 3 / 27 := by
        rw [alleeReaction_apply, hq2, hq3]; ring
    _ = (s - (1 + a + q) / 3) ^ 2 * (s - (1 + a + q) / 3 + q) := by ring

/-- Uniform upper bound on `ODE.alleeReaction a s` for all `0 ≤ s`. -/
theorem alleeReaction_le_of_nonneg {a s : ℝ} (hs : 0 ≤ s) :
    alleeReaction a s ≤
      2 * ((a + 1) * (a - 1 / 2) * (a - 2) + (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1)) /
        27 := by
  set q : ℝ := Real.sqrt (a ^ 2 - a + 1)
  have hq_nonneg : 0 ≤ q := Real.sqrt_nonneg _
  have h1a_le : 1 + a ≤ 2 * q := by
    rcases le_or_gt (1 + a) 0 with hle | _
    · exact hle.trans (by linarith)
    · have hsq : (1 + a) ^ 2 ≤ (2 * q) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (alleeQ_pos a).le]; nlinarith [sq_nonneg (1 - a)]
      exact (abs_le_of_sq_le_sq' hsq (by linarith)).2
  linarith [mul_nonneg (sq_nonneg (s - (1 + a + q) / 3))
    (by linarith : 0 ≤ s - (1 + a + q) / 3 + q), alleeReaction_max_sub_eq a s]

/-- Exact algebraic secant difference `(a² - a + 1) / 3 * (s - a) - ODE.alleeReaction a s`. -/
theorem alleeReaction_secant_sub_eq (a s : ℝ) :
    (a ^ 2 - a + 1) / 3 * (s - a) - alleeReaction a s =
      (s - a) * ((s - 1 / 2) ^ 2 + (2 * a - 1) ^ 2 / 12) := by
  rw [alleeReaction_apply]; ring

/-- Strict secant bound `ODE.alleeReaction a s < ((a² - a + 1) / 3) * (s - a)` for `a < s`. -/
theorem alleeReaction_lt_secant {a s : ℝ} (hs : a < s) :
    alleeReaction a s < (a ^ 2 - a + 1) / 3 * (s - a) := by
  have hquad_pos : 0 < (s - 1 / 2) ^ 2 + (2 * a - 1) ^ 2 / 12 := by
    by_contra hle; push Not at hle
    have h1' : s - 1 / 2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (2 * a - 1)]) (sq_nonneg _))
    have h2' : 2 * a - 1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (s - 1 / 2)]) (sq_nonneg _))
    linarith
  linarith [mul_pos (sub_pos.mpr hs) hquad_pos, alleeReaction_secant_sub_eq a s]

private lemma sub_mul_alleeReaction_gt_of_lt {a α s : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 3 / (a ^ 2 - a + 1)) (hs : a < s) : a < s - α * alleeReaction a s := by
  have hsec := mul_lt_mul_of_pos_left (alleeReaction_lt_secant hs) hα₀
  have hcoef : α * ((a ^ 2 - a + 1) / 3) < 1 := by
    have hmul : α * (a ^ 2 - a + 1) < 3 := (lt_div_iff₀ (alleeQ_pos a)).mp hα₁; linarith
  nlinarith [sub_pos.mpr hs]

/-- Unimodality minimum bound on `-ODE.alleeReaction a`: for `a ∈ (0, 1)` and
`0 ≤ u ≤ x ≤ v ≤ a`, `min (-ODE.alleeReaction a u) (-ODE.alleeReaction a v) ≤
-ODE.alleeReaction a x`. -/
theorem min_neg_alleeReaction_le {a u v x : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hu : 0 ≤ u)
    (hux : u ≤ x) (hxv : x ≤ v) (hv : v ≤ a) :
    min (-alleeReaction a u) (-alleeReaction a v) ≤ -alleeReaction a x := by
  set Q : ℝ := a ^ 2 - a + 1; set q : ℝ := Real.sqrt Q
  set s_m : ℝ := (1 + a - q) / 3; set s_p : ℝ := (1 + a + q) / 3
  set g : ℝ → ℝ := fun t ↦ -alleeReaction a t
  have hQ : 0 < Q := alleeQ_pos a
  have hq2 : q ^ 2 = Q := Real.sq_sqrt hQ.le
  have habs_2a : |2 * a - 1| < q := by
    have h := sq_lt_sq.mp (by rw [hq2]; dsimp [Q]; nlinarith : (2 * a - 1) ^ 2 < q ^ 2)
    rwa [abs_of_pos (Real.sqrt_pos.mpr hQ)] at h
  have hsm_lt_a : s_m < a := by have := (abs_lt.mp habs_2a).1; dsimp [s_m]; linarith
  have ha_lt_sp : a < s_p := by have := (abs_lt.mp habs_2a).2; dsimp [s_p]; linarith
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (3 * t ^ 2 - 2 * (a + 1) * t + a) t := fun t ↦
    (hasDerivAt_alleeReaction a t).neg.congr_deriv (by ring)
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg_deriv t).differentiableAt
  have hderiv_fact : ∀ t : ℝ, deriv g t = 3 * (t - s_m) * (t - s_p) := fun t ↦ by
    rw [(hg_deriv t).deriv,
      show 3 * (t - s_m) * (t - s_p) = 3 * t ^ 2 - 2 * (a + 1) * t + ((a + 1) ^ 2 - q ^ 2) / 3
        by dsimp [s_m, s_p]; ring, hq2]; dsimp [Q]; ring
  have hmono : MonotoneOn g (Icc 0 s_m) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 s_m) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun t ht ↦ by
        rw [interior_Icc] at ht; rw [hderiv_fact t]; nlinarith [ht.2, hsm_lt_a, ha_lt_sp]
  have hanti : AntitoneOn g (Icc s_m a) :=
    antitoneOn_of_deriv_nonpos (convex_Icc s_m a) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun t ht ↦ by
        rw [interior_Icc] at ht; rw [hderiv_fact t]; nlinarith [ht.1, ht.2, ha_lt_sp]
  change min (g u) (g v) ≤ g x
  rcases le_or_gt x s_m with hxs | hsx
  · exact (min_le_left _ _).trans (hmono ⟨hu, hux.trans hxs⟩ ⟨hu.trans hux, hxs⟩ hux)
  · exact (min_le_right _ _).trans (hanti ⟨hsx.le, hxv.trans hv⟩ ⟨hsx.le.trans hxv, hv⟩ hxv)

/-- Strict monotonicity of `-ODE.alleeReaction a` on `[1, ∞)` for `a < 1`. -/
theorem neg_alleeReaction_lt_of_one_le {a t y : ℝ} (ha₁ : a < 1) (ht : 1 ≤ t) (hty : t < y) :
    -alleeReaction a t < -alleeReaction a y := by
  have h_eq : ∀ s : ℝ, -alleeReaction a s = s * (s - 1) * (s - a) := fun s ↦ by
    rw [alleeReaction_apply]; ring
  rw [h_eq t, h_eq y]
  have ht_pos : 0 < t := by linarith
  rcases ht.eq_or_lt with rfl | ht_gt
  · rw [show (1 : ℝ) * (1 - 1) * (1 - a) = 0 by ring]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · have h1 := mul_lt_mul'' hty (by linarith : t - 1 < y - 1) ht_pos.le (by linarith)
    exact mul_lt_mul'' h1 (by linarith : t - a < y - a) (mul_nonneg ht_pos.le (by linarith))
      (by linarith)

end ReactionBounds

/-! ### 3. Stationary-Point Classification and Region Exclusion -/

section StationaryAnalysis

private lemma balanced_stationary_equations {a α β γ : ℝ} {p : ℝ × ℝ} (hγ : γ ≠ 0)
    (hp : balancedAlleeField a α β γ p = 0) :
    γ * p.2 - p.1 = -α * alleeReaction a p.1 ∧
      γ * p.2 - p.1 = β * γ * alleeReaction a p.2 := by
  have hp₁ := congrArg Prod.fst hp; have hp₂ := congrArg Prod.snd hp
  simp only [balancedAlleeField_apply, Prod.fst_zero, Prod.snd_zero] at hp₁ hp₂
  have hmul : γ * ((1 / γ) * p.1 - p.2 + β * alleeReaction a p.2) = 0 := by rw [hp₂, mul_zero]
  have hsimp : γ * ((1 / γ) * p.1) = p.1 := by field_simp [hγ]
  exact ⟨by linarith, by linarith [show γ * ((1 / γ) * p.1 - p.2 + β * alleeReaction a p.2) =
    γ * ((1 / γ) * p.1) - γ * p.2 + β * γ * alleeReaction a p.2 by ring]⟩

private lemma mem_Ioo_a_one_of_pos {a z : ℝ} (ha₁ : a < 1) (hz₀ : 0 < z)
    (hfz : 0 < alleeReaction a z) : a < z ∧ z < 1 :=
  ⟨by by_contra h; push Not at h
      linarith [alleeReaction_nonpos_of_Icc_zero_left ha₁.le hz₀.le h],
   by by_contra h; push Not at h; linarith [alleeReaction_nonpos_of_one_le ha₁.le h]⟩

/-- For `a ∈ (0, 1)`, `0 < α, β < 3 / (a² - a + 1)`, and `γ ∈ (0, a)`, every nontrivial
stationary point `(x, y)` of `ODE.balancedAlleeField a α β γ` lies either in
`Ω₁ = {(x, y) | x ∈ (a * γ, γ) ∧ y ∈ (x / γ, 1)}` or in
`Ω₂ = {(x, y) | x ∈ (a, 1) ∧ y ∈ (a / γ, x / γ)}`. -/
theorem balancedAlleeField_nontrivial_mem_regions {a α β γ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hα₁ : α < 3 / (a ^ 2 - a + 1)) (hβ₀ : 0 < β)
    (hβ₁ : β < 3 / (a ^ 2 - a + 1)) (hγ₀ : 0 < γ) (hγa : γ < a) {p : ℝ × ℝ}
    (hp : balancedAlleeField a α β γ p = 0) (hp0 : p ≠ 0) :
    (p.1 ∈ Ioo (a * γ) γ ∧ p.2 ∈ Ioo (p.1 / γ) 1) ∨
      (p.1 ∈ Ioo a 1 ∧ p.2 ∈ Ioo (a / γ) (p.1 / γ)) := by
  obtain ⟨heq₁, heq₂⟩ := balanced_stationary_equations hγ₀.ne' hp
  have hfx_ne : alleeReaction a p.1 ≠ 0 := by
    intro hfx; rw [hfx, mul_zero] at heq₁; rw [heq₁] at heq₂
    have hxy : p.1 = γ * p.2 := by linarith
    have hfy : alleeReaction a p.2 = 0 :=
      (mul_eq_zero.mp heq₂.symm).resolve_left (mul_pos hβ₀ hγ₀).ne'
    rw [alleeReaction_apply] at hfy
    rcases mul_eq_zero.mp hfy with h01 | hya
    · rcases mul_eq_zero.mp h01 with hy0 | h1y
      · rw [hy0, mul_zero] at hxy; exact hp0 (Prod.ext hxy hy0)
      · rw [show p.2 = 1 by linarith, mul_one] at hxy
        linarith [alleeReaction_neg_of_Ioo_zero_left ha₁.le hγ₀ hγa,
          show alleeReaction a p.1 = alleeReaction a γ by rw [hxy]]
    · rw [show p.2 = a by linarith, mul_comm] at hxy
      linarith [alleeReaction_neg_of_Ioo_zero_left ha₁.le (mul_pos ha₀ hγ₀)
        (by nlinarith : a * γ < a), show alleeReaction a p.1 = alleeReaction a (a * γ) by rw [hxy]]
  rcases lt_or_gt_of_ne hfx_ne with hfx_neg | hfx_pos
  · left
    have hdiff_pos : 0 < γ * p.2 - p.1 := by nlinarith
    have hfy_pos : 0 < alleeReaction a p.2 :=
      (pos_iff_pos_of_mul_pos (by linarith : 0 < β * γ * alleeReaction a p.2)).mp (mul_pos hβ₀ hγ₀)
    have hx_pos : 0 < p.1 := by
      by_contra h; push Not at h; linarith [alleeReaction_nonneg_of_nonpos ha₀.le h]
    have hy_pos : 0 < p.2 := (pos_iff_pos_of_mul_pos (by linarith : 0 < γ * p.2)).mp hγ₀
    obtain ⟨ha_lt_y, hy_lt_one⟩ := mem_Ioo_a_one_of_pos ha₁ hy_pos hfy_pos
    have hsec := sub_mul_alleeReaction_gt_of_lt hβ₀ hβ₁ ha_lt_y
    have hx_eq : p.1 = γ * (p.2 - β * alleeReaction a p.2) := by linarith
    exact ⟨⟨by rw [hx_eq]; nlinarith, by nlinarith⟩,
      ⟨(div_lt_iff₀ hγ₀).mpr (by linarith), hy_lt_one⟩⟩
  · right
    have hdiff_neg : γ * p.2 - p.1 < 0 := by nlinarith
    have hfy_neg : alleeReaction a p.2 < 0 :=
      neg_of_mul_neg_right (by linarith : β * γ * alleeReaction a p.2 < 0) (mul_pos hβ₀ hγ₀).le
    have hx_pos : 0 < p.1 := by
      by_contra h; push Not at h
      have hy_neg : p.2 < 0 := by by_contra hy; push Not at hy; linarith [mul_nonneg hγ₀.le hy]
      linarith [alleeReaction_pos_of_lt_zero ha₀.le hy_neg]
    obtain ⟨ha_lt_x, hx_lt_one⟩ := mem_Ioo_a_one_of_pos ha₁ hx_pos hfx_pos
    have hsec := sub_mul_alleeReaction_gt_of_lt hα₀ hα₁ ha_lt_x
    exact ⟨⟨ha_lt_x, hx_lt_one⟩,
      ⟨(div_lt_iff₀ hγ₀).mpr (by linarith), (lt_div_iff₀ hγ₀).mpr (by linarith)⟩⟩

private lemma one_div_mul_split (x y : ℝ) : 1 / (x * y) = (1 / x) * (1 / y) := by
  rw [one_div, one_div, one_div, mul_inv, mul_comm]

private lemma alleeLowerBound_eq_balanced {a k₁ k₂ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hk₂ : 0 < k₂) (hcap : k₂ < a * k₁) :
    alleeLowerBound a k₁ k₂ =
      (k₂ / k₁) * (2 * ((a + 1) * (a - 1 / 2) * (a - 2) +
          (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1)) / 27) *
        max (1 / (-alleeReaction a (a * (k₂ / k₁)))) (1 / (-alleeReaction a (k₂ / k₁))) := by
  obtain ⟨hk₁, hk₂k₁, _⟩ := capacity_bounds_of_cap ha₀ ha₁ hk₂ hcap
  set γ : ℝ := k₂ / k₁
  set M : ℝ :=
    2 * ((a + 1) * (a - 1 / 2) * (a - 2) + (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1)) / 27
  have hγ₀ : 0 < γ := div_pos hk₂ hk₁; have hγ₁ : γ < 1 := (div_lt_one hk₁).mpr hk₂k₁
  have hlhs : alleeLowerBound a k₁ k₂ =
      (M / (1 - γ)) * max (1 / (a ^ 2 * (1 - a * γ))) (1 / (a - γ)) := by
    rw [alleeLowerBound_apply, rpow_one_add_mul_sub,
      show 1 / (a ^ 2 * (k₁ - a * k₂)) = (1 / k₁) * (1 / (a ^ 2 * (1 - a * γ))) by
        rw [show a ^ 2 * (k₁ - a * k₂) = k₁ * (a ^ 2 * (1 - a * γ)) by
          dsimp [γ]; field_simp [hk₁.ne'], one_div_mul_split],
      show 1 / (a * k₁ - k₂) = (1 / k₁) * (1 / (a - γ)) by
        rw [show a * k₁ - k₂ = k₁ * (a - γ) by dsimp [γ]; field_simp [hk₁.ne'],
          one_div_mul_split], ← mul_max_of_nonneg _ _ (one_div_pos.mpr hk₁).le, ← mul_assoc]
    congr 1; dsimp [M, γ]; field_simp [hk₁.ne', (sub_pos.mpr hk₂k₁).ne', (sub_pos.mpr hγ₁).ne']
  have hrhs : γ * M * max (1 / (-alleeReaction a (a * γ))) (1 / (-alleeReaction a γ)) =
      (M / (1 - γ)) * max (1 / (a ^ 2 * (1 - a * γ))) (1 / (a - γ)) := by
    rw [show 1 / (-alleeReaction a (a * γ)) = (1 / (γ * (1 - γ))) * (1 / (a ^ 2 * (1 - a * γ))) by
        rw [alleeReaction_apply,
          show -(a * γ * (1 - a * γ) * (a * γ - a)) = (γ * (1 - γ)) * (a ^ 2 * (1 - a * γ)) by
            ring, one_div_mul_split],
      show 1 / (-alleeReaction a γ) = (1 / (γ * (1 - γ))) * (1 / (a - γ)) by
        rw [alleeReaction_apply, show -(γ * (1 - γ) * (γ - a)) = (γ * (1 - γ)) * (a - γ) by ring,
          one_div_mul_split],
      ← mul_max_of_nonneg _ _ (one_div_pos.mpr (mul_pos hγ₀ (sub_pos.mpr hγ₁))).le, ← mul_assoc]
    congr 1; field_simp [hγ₀.ne', (sub_pos.mpr hγ₁).ne']
  exact hlhs.trans hrhs.symm

private lemma alleeUpperBound_eq_balanced {a k₁ k₂ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hk₂ : 0 < k₂) (hcap : k₂ < a * k₁) :
    alleeUpperBound a k₁ k₂ =
      (k₂ / k₁) * (-alleeReaction a (a / (k₂ / k₁))) /
        (2 * ((a + 1) * (a - 1 / 2) * (a - 2) +
          (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1)) / 27) := by
  obtain ⟨hk₁, _, _⟩ := capacity_bounds_of_cap ha₀ ha₁ hk₂ hcap
  set Q : ℝ := a ^ 2 - a + 1; set q : ℝ := Real.sqrt Q
  set P : ℝ := (a + 1) * (a - 1 / 2) * (a - 2)
  have hsum_pos : 0 < P + Q * q := alleeP_add_alleeQ_mul_sqrt_pos ha₀ ha₁
  have hM_ne : 2 * (P + Q * q) / 27 ≠ 0 := by positivity
  have hden_ne : (1 - a) ^ 2 * k₂ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sub_pos.mpr ha₁).ne') (pow_ne_zero 2 hk₂.ne')
  have hconj : (Q * q - P) * (P + Q * q) = (27 / 4 : ℝ) * a ^ 2 * (1 - a) ^ 2 := by
    have hq_cube : (Q * q) ^ 2 = Q ^ 3 := by rw [mul_pow, Real.sq_sqrt (alleeQ_pos a).le]; ring
    have hdiff : P ^ 2 - Q ^ 3 = -(27 / 4) * a ^ 2 * (1 - a) ^ 2 := by
      dsimp [P, Q]; rw [← allee_P_sq_sub_Q_cube a]; ring
    linarith [show (Q * q - P) * (P + Q * q) = (Q * q) ^ 2 - P ^ 2 by ring]
  rw [alleeUpperBound_apply, rpow_one_sub_mul_sub, alleeReaction_apply]
  change 2 * (a * k₁ - k₂) * (k₁ - k₂) * (Q * q - P) / ((1 - a) ^ 2 * k₂ ^ 2) = _
  rw [div_eq_div_iff hden_ne hM_ne,
    show 2 * (a * k₁ - k₂) * (k₁ - k₂) * (Q * q - P) * (2 * (P + Q * q) / 27) =
      (4 / 27 : ℝ) * (a * k₁ - k₂) * (k₁ - k₂) * ((Q * q - P) * (P + Q * q)) by ring, hconj]
  field_simp [hk₁.ne', hk₂.ne']; ring

/-- Exclusion of stationary points of `ODE.balancedAlleeField` in `Ω₁`: if `a ∈ (0, 1)`,
`0 < α`, `0 < β`, `0 < γ < a`, and `α / β` exceeds the lower bound, no stationary point lies in
`{(x, y) | x ∈ (a * γ, γ) ∧ y ∈ (x / γ, 1)}`. -/
theorem balancedAlleeField_no_stationary_omega1 {a α β γ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hγa : γ < a)
    (hlo :
      γ * (2 * ((a + 1) * (a - 1 / 2) * (a - 2) +
          (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1)) / 27) *
        max (1 / (-alleeReaction a (a * γ))) (1 / (-alleeReaction a γ)) < α / β)
    {p : ℝ × ℝ} (hp : balancedAlleeField a α β γ p = 0) :
    ¬ (p.1 ∈ Ioo (a * γ) γ ∧ p.2 ∈ Ioo (p.1 / γ) 1) := by
  rintro ⟨⟨hx_gt, hx_lt⟩, ⟨hy_gt, _⟩⟩
  set M : ℝ :=
    2 * ((a + 1) * (a - 1 / 2) * (a - 2) + (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1)) / 27
  have hM_pos : 0 < M :=
    div_pos (mul_pos zero_lt_two (alleeP_add_alleeQ_mul_sqrt_pos ha₀ ha₁)) (by norm_num)
  obtain ⟨heq₁, heq₂⟩ := balanced_stationary_equations hγ₀.ne' hp
  have hy_pos : 0 ≤ p.2 := by linarith [div_pos ((mul_pos ha₀ hγ₀).trans hx_gt) hγ₀]
  have hbal_le : (α / β) * (-alleeReaction a p.1) ≤ γ * M := by
    have h1 : α * (-alleeReaction a p.1) = β * γ * alleeReaction a p.2 := by linarith
    have h2 : β * γ * alleeReaction a p.2 ≤ β * γ * M :=
      mul_le_mul_of_nonneg_left (alleeReaction_le_of_nonneg hy_pos) (mul_pos hβ₀ hγ₀).le
    rw [show (α / β) * (-alleeReaction a p.1) = (α * (-alleeReaction a p.1)) / β by ring,
      div_le_iff₀ hβ₀]; linarith
  have hmin := min_neg_alleeReaction_le ha₀ ha₁ (mul_nonneg ha₀.le hγ₀.le) hx_gt.le hx_lt.le hγa.le
  have hneg₁_pos : 0 < -alleeReaction a (a * γ) := by
    have hlt : a * γ < a := by nlinarith
    linarith [alleeReaction_neg_of_Ioo_zero_left ha₁.le (mul_pos ha₀ hγ₀) hlt]
  have hneg₂_pos : 0 < -alleeReaction a γ := by
    linarith [alleeReaction_neg_of_Ioo_zero_left ha₁.le hγ₀ hγa]
  set m : ℝ := min (-alleeReaction a (a * γ)) (-alleeReaction a γ)
  have hmax_le : 1 / m ≤ max (1 / (-alleeReaction a (a * γ))) (1 / (-alleeReaction a γ)) := by
    rcases le_total (-alleeReaction a (a * γ)) (-alleeReaction a γ) with h12 | h21
    · rw [show m = -alleeReaction a (a * γ) from min_eq_left h12]; exact le_max_left _ _
    · rw [show m = -alleeReaction a γ from min_eq_right h21]; exact le_max_right _ _
  have hbound : γ * M / m < α / β := by
    simpa only [mul_one_div] using
      (mul_le_mul_of_nonneg_left hmax_le (mul_pos hγ₀ hM_pos).le).trans_lt hlo
  have hstrict : γ * M < (α / β) * m := (div_lt_iff₀ (lt_min hneg₁_pos hneg₂_pos)).mp hbound
  have hle : (α / β) * m ≤ (α / β) * (-alleeReaction a p.1) :=
    mul_le_mul_of_nonneg_left hmin (div_pos hα₀ hβ₀).le
  linarith

/-- Exclusion of stationary points of `ODE.balancedAlleeField` in `Ω₂`: if `a ∈ (0, 1)`,
`0 < α`, `0 < β`, `0 < γ < a`, and `α / β` lies below the repaired upper bound, no stationary
point lies in `{(x, y) | x ∈ (a, 1) ∧ y ∈ (a / γ, x / γ)}`. -/
theorem balancedAlleeField_no_stationary_omega2 {a α β γ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hγa : γ < a)
    (hhi : α / β < γ * (-alleeReaction a (a / γ)) /
      (2 * ((a + 1) * (a - 1 / 2) * (a - 2) + (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1)) / 27))
    {p : ℝ × ℝ} (hp : balancedAlleeField a α β γ p = 0) :
    ¬ (p.1 ∈ Ioo a 1 ∧ p.2 ∈ Ioo (a / γ) (p.1 / γ)) := by
  rintro ⟨⟨hx_gt, _⟩, ⟨hy_gt, _⟩⟩
  set M : ℝ :=
    2 * ((a + 1) * (a - 1 / 2) * (a - 2) + (a ^ 2 - a + 1) * Real.sqrt (a ^ 2 - a + 1)) / 27
  have hM_pos : 0 < M :=
    div_pos (mul_pos zero_lt_two (alleeP_add_alleeQ_mul_sqrt_pos ha₀ ha₁)) (by norm_num)
  obtain ⟨heq₁, heq₂⟩ := balanced_stationary_equations hγ₀.ne' hp
  have hbal_le : γ * (-alleeReaction a p.2) ≤ (α / β) * M := by
    have h1 : β * (γ * (-alleeReaction a p.2)) = α * alleeReaction a p.1 := by linarith
    have h2 : α * alleeReaction a p.1 ≤ α * M :=
      mul_le_mul_of_nonneg_left (alleeReaction_le_of_nonneg (ha₀.trans hx_gt).le) hα₀.le
    rw [show (α / β) * M = (α * M) / β by ring, le_div_iff₀ hβ₀]; linarith
  have hmon := neg_alleeReaction_lt_of_one_le ha₁ ((one_lt_div hγ₀).mpr hγa).le hy_gt
  have hstrict : γ * (-alleeReaction a (a / γ)) < (α / β) * M :=
    (mul_lt_mul_of_pos_left hmon hγ₀).trans_le hbal_le
  linarith [(lt_div_iff₀ hM_pos).mp hhi]

end StationaryAnalysis

/-! ### 4. Repaired Uniqueness Theorem, `a = 1 / 2` Specialization, and Witnesses -/

section MainTheoremAndSpecializations

/-- **Repaired uniqueness of the extinction equilibrium** for the general Allee model
`ODE.generalAlleeField`: if `0 < a < 1`, `0 < D`, `0 < lam₁, lam₂`, `0 < k₂ < a * k₁`,
`max lam₁ lam₂ < 3 * D / (a² - a + 1)`, and `ODE.alleeLowerBound a k₁ k₂ < lam₁ / lam₂ <
ODE.alleeUpperBound a k₁ k₂`, then `(0, 0)` is the unique stationary point of
`ODE.generalAlleeField a D lam₁ lam₂ k₁ k₂`. -/
theorem generalAllee_unique_stationary_repaired
    {a D lam₁ lam₂ k₁ k₂ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hD : 0 < D)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hk₂ : 0 < k₂) (hcap : k₂ < a * k₁)
    (hdiff : max lam₁ lam₂ < 3 * D / (a ^ 2 - a + 1))
    (hlo : alleeLowerBound a k₁ k₂ < lam₁ / lam₂)
    (hhi : lam₁ / lam₂ < alleeUpperBound a k₁ k₂) :
    ∀ p : ℝ × ℝ, generalAlleeField a D lam₁ lam₂ k₁ k₂ p = 0 ↔ p = 0 := by
  intro p
  refine ⟨fun hp ↦ ?_, by rintro rfl; exact generalAlleeField_zero a D lam₁ lam₂ k₁ k₂⟩
  obtain ⟨hk₁, _, _⟩ := capacity_bounds_of_cap ha₀ ha₁ hk₂ hcap
  have hp_bal : balancedAlleeField a (lam₁ / D) (lam₂ / D) (k₂ / k₁) (p.1 / k₁, p.2 / k₂) = 0 :=
    (generalAlleeField_eq_zero_iff_balancedAlleeField hD.ne' hk₁.ne' hk₂.ne').mp hp
  have hα₀ : 0 < lam₁ / D := div_pos hlam₁ hD; have hβ₀ : 0 < lam₂ / D := div_pos hlam₂ hD
  have hdiv_lt : ∀ {lam : ℝ}, lam ≤ max lam₁ lam₂ → lam / D < 3 / (a ^ 2 - a + 1) := fun h ↦ by
    rw [div_lt_iff₀ hD]
    linarith [h.trans_lt hdiff, show 3 / (a ^ 2 - a + 1) * D = 3 * D / (a ^ 2 - a + 1) by ring]
  have hγ₀ : 0 < k₂ / k₁ := div_pos hk₂ hk₁; have hγa : k₂ / k₁ < a := (div_lt_iff₀ hk₁).mpr hcap
  have hratio : (lam₁ / D) / (lam₂ / D) = lam₁ / lam₂ := by field_simp [hD.ne']
  have hlo' := by rwa [← hratio, alleeLowerBound_eq_balanced ha₀ ha₁ hk₂ hcap] at hlo
  have hhi' := by rwa [← hratio, alleeUpperBound_eq_balanced ha₀ ha₁ hk₂ hcap] at hhi
  by_contra hp_ne
  have hq_ne : (p.1 / k₁, p.2 / k₂) ≠ 0 := fun hq0 ↦ hp_ne <| Prod.ext
    ((div_eq_zero_iff.mp (congrArg Prod.fst hq0)).resolve_right hk₁.ne')
    ((div_eq_zero_iff.mp (congrArg Prod.snd hq0)).resolve_right hk₂.ne')
  rcases balancedAlleeField_nontrivial_mem_regions ha₀ ha₁ hα₀ (hdiv_lt (le_max_left _ _))
      hβ₀ (hdiv_lt (le_max_right _ _)) hγ₀ hγa hp_bal hq_ne with hΩ₁ | hΩ₂
  · exact balancedAlleeField_no_stationary_omega1 ha₀ ha₁ hα₀ hβ₀ hγ₀ hγa hlo' hp_bal hΩ₁
  · exact balancedAlleeField_no_stationary_omega2 ha₀ ha₁ hα₀ hβ₀ hγ₀ hγa hhi' hp_bal hΩ₂

private lemma sqrt_three_fourths : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
  rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Specialization of `ODE.alleeLowerBound` at `a = 1 / 2` (assuming `k₂ ≤ k₁`) to the symmetric
lower ratio bound of `ODE.global_extinction_main`. -/
theorem alleeLowerBound_one_half {k₁ k₂ : ℝ} (hk : k₂ ≤ k₁) :
    alleeLowerBound (1 / 2) k₁ k₂ =
      max (2 * Real.sqrt 3 * k₁ ^ 2 / (9 * (k₁ - k₂) * (2 * k₁ - k₂)))
        (Real.sqrt 3 * k₁ ^ 2 / (18 * (k₁ - 2 * k₂) * (k₁ - k₂))) := by
  have hrpow : (1 + (1 / 2 : ℝ) * (1 / 2 - 1)) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 / 8 := by
    rw [rpow_one_add_mul_sub, show (1 / 2 : ℝ) ^ 2 - 1 / 2 + 1 = 3 / 4 by norm_num,
      sqrt_three_fourths]; ring
  have hpref : 2 * k₁ ^ 2 * ((1 / 2 + 1) * (1 / 2 - 1 / 2) * (1 / 2 - 2) +
        (1 + (1 / 2 : ℝ) * (1 / 2 - 1)) ^ ((3 : ℝ) / 2)) / (27 * (k₁ - k₂)) =
      Real.sqrt 3 * k₁ ^ 2 / (36 * (k₁ - k₂)) := by
    rw [hrpow]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [alleeLowerBound_apply, hpref, mul_max_of_nonneg _ _ (div_nonneg
    (mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg k₁)) (by linarith))]
  congr 1 <;> [rw [show k₁ - (1 / 2 : ℝ) * k₂ = (1 / 2) * (2 * k₁ - k₂) by ring];
    rw [show (1 / 2 : ℝ) * k₁ - k₂ = (1 / 2) * (k₁ - 2 * k₂) by ring]] <;>
    simp only [div_eq_mul_inv, mul_inv] <;> ring

/-- Unconditional specialization of `ODE.alleeUpperBound` at `a = 1 / 2` to the symmetric upper
ratio bound of `ODE.global_extinction_main`. -/
theorem alleeUpperBound_one_half (k₁ k₂ : ℝ) :
    alleeUpperBound (1 / 2) k₁ k₂ =
      9 * (k₁ - 2 * k₂) * (k₁ - k₂) / (2 * Real.sqrt 3 * k₂ ^ 2) := by
  have hrpow : (1 - (1 / 2 : ℝ) * (1 - 1 / 2)) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 / 8 := by
    rw [rpow_one_sub_mul_sub, show (1 / 2 : ℝ) ^ 2 - 1 / 2 + 1 = 3 / 4 by norm_num,
      sqrt_three_fourths]; ring
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [alleeUpperBound_apply, hrpow,
    show (1 / 2 + 1 : ℝ) * (1 / 2 - 1 / 2) * (1 / 2 - 2) = 0 by norm_num, sub_zero]
  simp only [div_eq_mul_inv, mul_inv]; field_simp [hsqrt3_ne]; rw [Real.sq_sqrt (by norm_num)]; ring

private lemma rpow_seven_ninths : (7 / 9 : ℝ) ^ ((3 : ℝ) / 2) = 7 * Real.sqrt 7 / 27 := by
  rw [rpow_three_halves_eq_mul_sqrt (by norm_num), Real.sqrt_div (by norm_num),
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring

private lemma witness_bundle {a D lam₁ lam₂ k₁ k₂ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hD : 0 < D)
    (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂) (hk₂ : 0 < k₂) (hcap : k₂ < a * k₁)
    (hd : max lam₁ lam₂ < 3 * D / (a ^ 2 - a + 1)) (hlo : alleeLowerBound a k₁ k₂ < lam₁ / lam₂)
    (hhi : lam₁ / lam₂ < alleeUpperBound a k₁ k₂) :
    0 < a ∧ a < 1 ∧ 0 < D ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ 0 < k₂ ∧ k₂ < a * k₁ ∧
      max lam₁ lam₂ < 3 * D / (a ^ 2 - a + 1) ∧ alleeLowerBound a k₁ k₂ < lam₁ / lam₂ ∧
      lam₁ / lam₂ < alleeUpperBound a k₁ k₂ ∧
      (∀ p : ℝ × ℝ, generalAlleeField a D lam₁ lam₂ k₁ k₂ p = 0 ↔ p = 0) :=
  ⟨ha₀, ha₁, hD, hl₁, hl₂, hk₂, hcap, hd, hlo, hhi,
    generalAllee_unique_stationary_repaired ha₀ ha₁ hD hl₁ hl₂ hk₂ hcap hd hlo hhi⟩

/-- Active intended-domain witness for `ODE.generalAllee_unique_stationary_repaired` with
left-skewed threshold `a = 1 / 3` (`k₁ = 1`, `k₂ = 1 / 6`, `D = 1`, `lam₁ = 1`, `lam₂ = 1`). -/
theorem exists_generalAllee_witness_one_third :
    ∃ a D lam₁ lam₂ k₁ k₂ : ℝ,
      a = 1 / 3 ∧ 0 < a ∧ a < 1 ∧ 0 < D ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ 0 < k₂ ∧ k₂ < a * k₁ ∧
      max lam₁ lam₂ < 3 * D / (a ^ 2 - a + 1) ∧ alleeLowerBound a k₁ k₂ < lam₁ / lam₂ ∧
      lam₁ / lam₂ < alleeUpperBound a k₁ k₂ ∧
      (∀ p : ℝ × ℝ, generalAlleeField a D lam₁ lam₂ k₁ k₂ p = 0 ↔ p = 0) := by
  have hlo' : alleeLowerBound (1 / 3) 1 (1 / 6) < 1 / 1 := by
    rw [alleeLowerBound_apply, show (1 + (1 / 3 : ℝ) * (1 / 3 - 1)) = 7 / 9 by norm_num,
      rpow_seven_ninths, show max (1 / ((1 / 3 : ℝ) ^ 2 * (1 - 1 / 3 * (1 / 6))))
        (1 / (1 / 3 * 1 - 1 / 6)) = 162 / 17 by norm_num]
    have hsqrt : Real.sqrt 7 < 25 / 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    ring_nf; linarith
  have hhi' : 1 / 1 < alleeUpperBound (1 / 3) 1 (1 / 6) := by
    rw [alleeUpperBound_apply, show (1 - (1 / 3 : ℝ) * (1 - 1 / 3)) = 7 / 9 by norm_num,
      rpow_seven_ninths]
    have hsqrt := Real.lt_sqrt_of_sq_lt (by norm_num : (8 / 5 : ℝ) ^ 2 < 7)
    ring_nf; linarith
  exact ⟨1 / 3, 1, 1, 1, 1, 1 / 6, rfl, witness_bundle (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo' hhi'⟩

/-- Active intended-domain witness for `ODE.generalAllee_unique_stationary_repaired` with
right-skewed threshold `a = 2 / 3` (`k₁ = 1`, `k₂ = 1 / 3`, `D = 1`, `lam₁ = 1`, `lam₂ = 1`). -/
theorem exists_generalAllee_witness_two_thirds :
    ∃ a D lam₁ lam₂ k₁ k₂ : ℝ,
      a = 2 / 3 ∧ 0 < a ∧ a < 1 ∧ 0 < D ∧ 0 < lam₁ ∧ 0 < lam₂ ∧ 0 < k₂ ∧ k₂ < a * k₁ ∧
      max lam₁ lam₂ < 3 * D / (a ^ 2 - a + 1) ∧ alleeLowerBound a k₁ k₂ < lam₁ / lam₂ ∧
      lam₁ / lam₂ < alleeUpperBound a k₁ k₂ ∧
      (∀ p : ℝ × ℝ, generalAlleeField a D lam₁ lam₂ k₁ k₂ p = 0 ↔ p = 0) := by
  have hlo' : alleeLowerBound (2 / 3) 1 (1 / 3) < 1 / 1 := by
    rw [alleeLowerBound_apply, show (1 + (2 / 3 : ℝ) * (2 / 3 - 1)) = 7 / 9 by norm_num,
      rpow_seven_ninths, show max (1 / ((2 / 3 : ℝ) ^ 2 * (1 - 2 / 3 * (1 / 3))))
        (1 / (2 / 3 * 1 - 1 / 3)) = 3 by norm_num]
    have hsqrt : Real.sqrt 7 < 13 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    ring_nf; linarith
  have hhi' : 1 / 1 < alleeUpperBound (2 / 3) 1 (1 / 3) := by
    rw [alleeUpperBound_apply, show (1 - (2 / 3 : ℝ) * (1 - 2 / 3)) = 7 / 9 by norm_num,
      rpow_seven_ninths]
    have hsqrt := Real.sqrt_nonneg 7
    ring_nf; linarith
  exact ⟨2 / 3, 1, 1, 1, 1, 1 / 3, rfl, witness_bundle (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlo' hhi'⟩

end MainTheoremAndSpecializations

end Papers.arxiv_2412_17461
