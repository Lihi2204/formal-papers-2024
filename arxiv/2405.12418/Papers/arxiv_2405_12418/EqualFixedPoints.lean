module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder and Anish Sarkar,
   "Learning models on rooted regular trees with majority update policy: convergence and phase
   transition", arXiv:2405.12418 (v1), https://arxiv.org/abs/2405.12418v1. Original paper copyright
   (c) 2024 Moumanti Podder and Anish Sarkar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2405_12418.EqualConvexity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equal-Probability Monotonicity and Fixed-Point Dichotomy

Boundary derivative formulas and strict monotonicity of $g_m$ on $[0, 1]$ for $p \in (0, 1]$,
the fixed-point set $\{0, 1/2, 1\}$ at $p = 1$, the symmetric fixed-point dichotomy $\{1/2\}$ vs.
$\{\alpha, 1/2, 1 - \alpha\}$ for $m \ge 3$, and the midpoint-slope criterion characterizing
uniqueness vs. multiplicity of fixed points, verified under standard Lean axioms
(`arXiv:2405.12418v1`).

## Main declarations

- Boundary derivatives and strict monotonicity on $[0, 1]$:
  `deriv_majorityPoly_equal_one`, `deriv_majorityPoly_equal_one_factored`,
  `deriv_majorityPoly_equal_zero`, `strictMonoOn_deriv_majorityPoly_equal`,
  `strictAntiOn_deriv_majorityPoly_equal`, `deriv_majorityPoly_equal_pos_of_lt_one`,
  `deriv_majorityPoly_equal_pos_Ioo`, `strictMonoOn_majorityPoly_equal`.
- Fixed-point dichotomy and midpoint-slope criterion:
  `majorityPoly_equal_lt_self_of_fixedPt`, `self_lt_majorityPoly_equal_of_fixedPt`,
  `fixedPts_majorityPoly_equal_one`, `one_lt_deriv_majorityPoly_equal_half_of_fixedPt`,
  `one_lt_deriv_majorityPoly_equal_one_half`, `fixedPt_majorityPoly_equal_mem_Ioo`,
  `fixedPts_majorityPoly_equal_dichotomy`,
  `unique_fixedPt_majorityPoly_equal_iff_deriv_half_le_one`,
  `unique_fixedPt_majorityPoly_equal_iff_deriv_half_le_one_of_three_le`,
  `one_lt_deriv_half_iff_three_fixedPts_majorityPoly_equal`.

## Source correspondence

- `Fourth_draft.tex` (`arXiv:2405.12418v1`, Section 4):
  - Lines 710–718: `deriv_majorityPoly_equal_one`, `deriv_majorityPoly_equal_one_factored`,
    `deriv_majorityPoly_equal_zero`, `strictMonoOn_deriv_majorityPoly_equal`,
    `strictAntiOn_deriv_majorityPoly_equal`, `deriv_majorityPoly_equal_pos_of_lt_one`,
    `deriv_majorityPoly_equal_pos_Ioo`, `strictMonoOn_majorityPoly_equal`.
  - Lines 331–336 and 510–516: `fixedPts_majorityPoly_equal_one`,
    `one_lt_deriv_majorityPoly_equal_one_half`, `fixedPts_majorityPoly_equal_dichotomy`.
  - `\label{lem:fixed_point_count_g'(1/2)}` (lines 518–525):
    `majorityPoly_equal_lt_self_of_fixedPt`, `self_lt_majorityPoly_equal_of_fixedPt`,
    `fixedPt_majorityPoly_equal_mem_Ioo`, `one_lt_deriv_majorityPoly_equal_half_of_fixedPt`,
    `unique_fixedPt_majorityPoly_equal_iff_deriv_half_le_one`,
    `unique_fixedPt_majorityPoly_equal_iff_deriv_half_le_one_of_three_le`,
    `one_lt_deriv_half_iff_three_fixedPts_majorityPoly_equal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12418

open Filter ProbabilityTheory Set
open scoped BigOperators Topology unitInterval

/-! ### 1. Boundary Derivatives and Strict Monotonicity on $[0, 1]$ -/

private lemma majorityKernel_equal_one_eq {m : ℕ} (hm : 2 ≤ m) (p : unitInterval) :
    majorityKernel m p p 1 =
      (1 / 2 : ℝ) * (((m - 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (m - 2) +
        (1 + (p : ℝ)) * (1 - (p : ℝ)) ^ (m - 1)) := by
  rw [majorityKernel_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, one_mul,
    mul_one]
  have ha0 : (∑ b ∈ Finset.range (m - 1 + 1),
      majorityTieWeight 0 b * (1 - (p : ℝ)) *
        (((m - 1).choose b : ℝ) * (p : ℝ) ^ b * (1 - (p : ℝ)) ^ (m - 1 - b))) =
      (1 / 2 : ℝ) * (1 - (p : ℝ)) * (1 - (p : ℝ)) ^ (m - 1) := by
    rw [Finset.sum_eq_single 0]
    · simp [majorityTieWeight_self]
    · intro b _ hb0
      rw [majorityTieWeight_of_gt (Nat.pos_of_ne_zero hb0)]
      ring
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have ha1 : (∑ b ∈ Finset.range (m - 1 + 1),
      majorityTieWeight 1 b * (p : ℝ) *
        (((m - 1).choose b : ℝ) * (p : ℝ) ^ b * (1 - (p : ℝ)) ^ (m - 1 - b))) =
      (p : ℝ) * (1 - (p : ℝ)) ^ (m - 1) +
        (1 / 2 : ℝ) * ((m - 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (m - 2) := by
    have hlen : m - 1 + 1 = (m - 2) + 2 := by omega
    rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : (∑ k ∈ Finset.range (m - 2),
        majorityTieWeight 1 (k + 1 + 1) * (p : ℝ) *
          (((m - 1).choose (k + 1 + 1) : ℝ) * (p : ℝ) ^ (k + 1 + 1) *
            (1 - (p : ℝ)) ^ (m - 1 - (k + 1 + 1)))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [majorityTieWeight_of_gt (by omega : 1 < k + 1 + 1)]
        ring
    have hsub1 : m - 1 - 1 = m - 2 := by omega
    rw [htail, zero_add, majorityTieWeight_self, majorityTieWeight_of_lt (by decide : 0 < 1)]
    simp only [zero_add, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, pow_one,
      pow_zero, Nat.sub_zero, hsub1, one_mul, mul_one]
    ring
  rw [ha0, ha1]
  ring

/-- Explicit boundary derivative of `majorityPoly m p p` at $x = 1$ for $m \ge 2$. -/
theorem deriv_majorityPoly_equal_one {m : ℕ} (hm : 2 ≤ m) (p : unitInterval) :
    deriv (majorityPoly m p p) 1 =
      ((m : ℝ) / 2) * (((m - 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (m - 2) +
        (1 + (p : ℝ)) * (1 - (p : ℝ)) ^ (m - 1) - (1 - (p : ℝ)) ^ m) := by
  rw [deriv_majorityPoly, Finset.sum_eq_single (m - 1)]
  · have hm1 : m - 1 + 1 = m := by omega
    rw [hm1, Nat.choose_self, Nat.sub_self]
    simp only [Nat.cast_one, one_pow, sub_self, pow_zero, mul_one]
    rw [majorityKernel_self, majorityKernel_symm p (by omega : 1 ≤ m),
      majorityKernel_equal_one_eq hm p]
    ring
  · intro ℓ hℓ hne
    rw [Finset.mem_range] at hℓ
    have hsub : m - 1 - ℓ ≠ 0 := by omega
    simp [zero_pow hsub]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Factored boundary derivative of `majorityPoly m p p` at $x = 1$ for $m \ge 2$:
$g'_m(1) = \frac{m}{2} p (1 - p)^{m - 2} (2 - p + (m - 2)p)$. -/
theorem deriv_majorityPoly_equal_one_factored {m : ℕ} (hm : 2 ≤ m) (p : unitInterval) :
    deriv (majorityPoly m p p) 1 =
      ((m : ℝ) / 2) * (p : ℝ) * (1 - (p : ℝ)) ^ (m - 2) *
        (2 - (p : ℝ) + ((m - 2 : ℕ) : ℝ) * (p : ℝ)) := by
  rw [deriv_majorityPoly_equal_one hm p]
  have hm1_nat : m - 1 = (m - 2) + 1 := by omega
  have hm_nat : m = (m - 2) + 2 := by omega
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) + 1 := by
    rw [hm1_nat]
    push_cast
    rfl
  have hp1 : (1 - (p : ℝ)) ^ (m - 1) = (1 - (p : ℝ)) ^ (m - 2) * (1 - (p : ℝ)) := by
    rw [hm1_nat, pow_succ]
  have hp2 : (1 - (p : ℝ)) ^ m = (1 - (p : ℝ)) ^ (m - 2) * (1 - (p : ℝ)) ^ 2 := by
    nth_rw 1 [hm_nat]
    rw [pow_add]
  rw [hm1_cast, hp1, hp2]
  ring

/-- Symmetry of the boundary first derivatives of `majorityPoly m p p`:
$g'_m(0) = g'_m(1)$. -/
theorem deriv_majorityPoly_equal_zero (m : ℕ) (p : unitInterval) :
    deriv (majorityPoly m p p) 0 = deriv (majorityPoly m p p) 1 := by
  simpa using deriv_majorityPoly_one_sub m p 1

/-- For $m \ge 3$ and $p \in (0, 1]$, `deriv (majorityPoly m p p)` is strictly increasing on
$[0, 1/2]$. -/
theorem strictMonoOn_deriv_majorityPoly_equal {m : ℕ} {p : unitInterval} (hm : 3 ≤ m)
    (hp : 0 < p) :
    StrictMonoOn (deriv (majorityPoly m p p)) (Set.Icc 0 (1 / 2)) :=
  (strictConvexOn_majorityPoly_equal hm hp).strictMonoOn_deriv fun x _ ↦
    differentiable_majorityPoly m p p x

/-- For $m \ge 3$ and $p \in (0, 1]$, `deriv (majorityPoly m p p)` is strictly decreasing on
$[1/2, 1]$. -/
theorem strictAntiOn_deriv_majorityPoly_equal {m : ℕ} {p : unitInterval} (hm : 3 ≤ m)
    (hp : 0 < p) :
    StrictAntiOn (deriv (majorityPoly m p p)) (Set.Icc (1 / 2) 1) :=
  (strictConcaveOn_majorityPoly_equal hm hp).strictAntiOn_deriv fun x _ ↦
    differentiable_majorityPoly m p p x

private lemma deriv_majorityPoly_two_diag (p : unitInterval) (x : ℝ) :
    deriv (majorityPoly 2 p p) x = 2 * (p : ℝ) - (p : ℝ) ^ 2 := by
  have hfun : majorityPoly 2 p p =
      fun y ↦ (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 2 + (2 * (p : ℝ) - (p : ℝ) ^ 2) * y :=
    funext (majorityPoly_two_diag p)
  rw [hfun]
  have hd : HasDerivAt
      (fun y : ℝ ↦ (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 2 + (2 * (p : ℝ) - (p : ℝ) ^ 2) * y)
      (0 + (2 * (p : ℝ) - (p : ℝ) ^ 2) * 1) x :=
    (hasDerivAt_const x _).add ((hasDerivAt_id' x).const_mul _)
  rw [hd.deriv]
  ring

/-- For $m \ge 2$ and $p \in (0, 1)$, `deriv (majorityPoly m p p)` is strictly positive throughout
the closed interval $[0, 1]$. -/
theorem deriv_majorityPoly_equal_pos_of_lt_one {m : ℕ} {p : unitInterval} (hm : 2 ≤ m)
    (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < deriv (majorityPoly m p p) x := by
  have hp0' : 0 < (p : ℝ) := hp0
  have hp1' : (p : ℝ) < 1 := hp1
  have h1_pos : 0 < deriv (majorityPoly m p p) 1 := by
    rw [deriv_majorityPoly_equal_one_factored hm p]
    have hm_pos : 0 < (m : ℝ) / 2 := by positivity
    have hsub_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1'
    have hfac_pos : 0 < 2 - (p : ℝ) + ((m - 2 : ℕ) : ℝ) * (p : ℝ) := by
      have hmul_nonneg : 0 ≤ ((m - 2 : ℕ) : ℝ) * (p : ℝ) := by positivity
      linarith
    positivity
  rcases eq_or_lt_of_le hm with rfl | hm3
  · rw [deriv_majorityPoly_two_diag]
    nlinarith
  · rcases le_total x (1 / 2) with hx_half | hx_half
    · have h0_le : deriv (majorityPoly m p p) 0 ≤ deriv (majorityPoly m p p) x :=
        (strictMonoOn_deriv_majorityPoly_equal hm3 hp0).monotoneOn
          ⟨le_rfl, by norm_num⟩ ⟨hx.1, hx_half⟩ hx.1
      rw [deriv_majorityPoly_equal_zero m p] at h0_le
      exact h1_pos.trans_le h0_le
    · have h1_le : deriv (majorityPoly m p p) 1 ≤ deriv (majorityPoly m p p) x :=
        (strictAntiOn_deriv_majorityPoly_equal hm3 hp0).antitoneOn
          ⟨hx_half, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
      exact h1_pos.trans_le h1_le

/-- For $m \ge 2$ and $p \in (0, 1]$, `deriv (majorityPoly m p p)` is strictly positive on the
open interval $(0, 1)$. -/
theorem deriv_majorityPoly_equal_pos_Ioo {m : ℕ} {p : unitInterval} (hm : 2 ≤ m) (hp : 0 < p)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < deriv (majorityPoly m p p) x := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · rw [deriv_majorityPoly_two_diag]
    have hp0 : 0 < (p : ℝ) := hp
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    nlinarith
  · rcases le_or_gt x (1 / 2) with hx_half | hx_half
    · have h0_nonneg : 0 ≤ deriv (majorityPoly m p p) 0 :=
        deriv_majorityPoly_nonneg m p p ⟨le_rfl, zero_le_one⟩
      have h0_lt : deriv (majorityPoly m p p) 0 < deriv (majorityPoly m p p) x :=
        strictMonoOn_deriv_majorityPoly_equal hm3 hp ⟨le_rfl, by norm_num⟩
          ⟨hx.1.le, hx_half⟩ hx.1
      exact h0_nonneg.trans_lt h0_lt
    · have h1x_mem : 1 - x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith⟩
      have h0_nonneg : 0 ≤ deriv (majorityPoly m p p) 0 :=
        deriv_majorityPoly_nonneg m p p ⟨le_rfl, zero_le_one⟩
      have h0_lt : deriv (majorityPoly m p p) 0 < deriv (majorityPoly m p p) (1 - x) :=
        strictMonoOn_deriv_majorityPoly_equal hm3 hp ⟨le_rfl, by norm_num⟩
          ⟨h1x_mem.1.le, h1x_mem.2.le⟩ h1x_mem.1
      rw [deriv_majorityPoly_one_sub] at h0_lt
      exact h0_nonneg.trans_lt h0_lt

/-- For $m \ge 2$ and $p \in (0, 1]$, `majorityPoly m p p` is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_majorityPoly_equal {m : ℕ} {p : unitInterval} (hm : 2 ≤ m) (hp : 0 < p) :
    StrictMonoOn (majorityPoly m p p) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_majorityPoly m p p).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_majorityPoly_equal_pos_Ioo hm hp hx

/-! ### 2. Fixed-Point Dichotomy and Midpoint-Slope Criterion -/

private lemma pos_of_fixedPt_Ico_half {m : ℕ} {p : unitInterval} {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hfix : majorityPoly m p p α = α) :
    0 < p := by
  rcases eq_or_lt_of_le (show (0 : unitInterval) ≤ p from p.2.1) with rfl | hp
  · rw [majorityPoly_zero_zero] at hfix
    linarith [hα.2]
  · exact hp

/-- If $m \ge 3$ and $\alpha \in [0, 1/2)$ is a fixed point of `majorityPoly m p p`, then
$g_m(x) < x$ for all $x \in (\alpha, 1/2)$. -/
theorem majorityPoly_equal_lt_self_of_fixedPt {m : ℕ} {p : unitInterval} (hm : 3 ≤ m) {α : ℝ}
    (hα : α ∈ Set.Ico 0 (1 / 2)) (hfix : majorityPoly m p p α = α) {x : ℝ}
    (hx : x ∈ Set.Ioo α (1 / 2)) :
    majorityPoly m p p x < x := by
  have hp : 0 < p := pos_of_fixedPt_Ico_half hα hfix
  have hconv := strictConvexOn_majorityPoly_equal hm hp
  have hden : 0 < 1 - 2 * α := by linarith [hx.1, hx.2]
  let a : ℝ := (1 - 2 * x) / (1 - 2 * α)
  let b : ℝ := (2 * x - 2 * α) / (1 - 2 * α)
  have ha : 0 < a := div_pos (by linarith [hx.2]) hden
  have hb : 0 < b := div_pos (by linarith [hx.1]) hden
  have hab : a + b = 1 := by
    dsimp only [a, b]
    field_simp [hden.ne']
    ring
  have hcomb : a * α + b * (1 / 2) = x := by
    dsimp only [a, b]
    field_simp [hden.ne']
    ring
  have hineq := hconv.2 ⟨hα.1, hα.2.le⟩ ⟨by norm_num, le_rfl⟩ hα.2.ne ha hb hab
  simp only [smul_eq_mul] at hineq
  rw [hcomb, hfix, majorityPoly_half, hcomb] at hineq
  exact hineq

/-- If $m \ge 3$ and $\alpha \in [0, 1/2)$ is a fixed point of `majorityPoly m p p`, then
$x < g_m(x)$ for all $x \in (1/2, 1 - \alpha)$. -/
theorem self_lt_majorityPoly_equal_of_fixedPt {m : ℕ} {p : unitInterval} (hm : 3 ≤ m) {α : ℝ}
    (hα : α ∈ Set.Ico 0 (1 / 2)) (hfix : majorityPoly m p p α = α) {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / 2) (1 - α)) :
    x < majorityPoly m p p x := by
  have h1x : 1 - x ∈ Set.Ioo α (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hlt := majorityPoly_equal_lt_self_of_fixedPt hm hα hfix h1x
  rw [majorityPoly_one_sub] at hlt
  linarith

private lemma fixedPt_Ico_half_unique {m : ℕ} {p : unitInterval} (hm : 3 ≤ m) {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Ico 0 (1 / 2)) (hfix₁ : majorityPoly m p p α₁ = α₁)
    (hα₂ : α₂ ∈ Set.Ico 0 (1 / 2)) (hfix₂ : majorityPoly m p p α₂ = α₂) :
    α₁ = α₂ := by
  rcases lt_trichotomy α₁ α₂ with hlt | hEq | hgt
  · have h := majorityPoly_equal_lt_self_of_fixedPt hm hα₁ hfix₁ ⟨hlt, hα₂.2⟩
    linarith
  · exact hEq
  · have h := majorityPoly_equal_lt_self_of_fixedPt hm hα₂ hfix₂ ⟨hgt, hα₁.2⟩
    linarith

private lemma fixedPts_majorityPoly_equal_eq_triple {m : ℕ} {p : unitInterval} (hm : 3 ≤ m)
    {α : ℝ} (hα : α ∈ Set.Ico 0 (1 / 2)) (hfix : majorityPoly m p p α = α) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} = {α, 1 / 2, 1 - α} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hxfix⟩
    rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
    · exact .inl (fixedPt_Ico_half_unique hm ⟨hx0, hlt⟩ hxfix hα hfix)
    · exact .inr (.inl rfl)
    · have h1x : 1 - x ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      have h1x_fix : majorityPoly m p p (1 - x) = 1 - x :=
        (majorityPoly_fixedPt_one_sub_iff m p x).mpr hxfix
      have hEq := fixedPt_Ico_half_unique hm h1x h1x_fix hα hfix
      exact .inr (.inr (by linarith))
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨hα.1, by linarith [hα.2]⟩, hfix⟩
    · exact ⟨by norm_num, majorityPoly_half m p⟩
    · exact ⟨⟨by linarith [hα.2], by linarith [hα.1]⟩,
        (majorityPoly_fixedPt_one_sub_iff m p α).mpr hfix⟩

/-- At $p = 1$ and $m \ge 3$, the fixed points of `majorityPoly m 1 1` in $[0, 1]$ are precisely
$0$, $1/2$, and $1$. -/
theorem fixedPts_majorityPoly_equal_one {m : ℕ} (hm : 3 ≤ m) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m 1 1 x = x} = {0, 1 / 2, 1} := by
  have h0_fix : majorityPoly m 1 1 0 = 0 := by
    rw [majorityPoly_eval_zero]
    simp [zero_pow (by omega : m ≠ 0)]
  have htriple := fixedPts_majorityPoly_equal_eq_triple hm ⟨le_rfl, by norm_num⟩ h0_fix
  simpa using htriple

/-- If $m \ge 3$ and $\alpha \in [0, 1/2)$ is a fixed point of `majorityPoly m p p`, then the
midpoint derivative satisfies $1 < g'_m(1/2)$. -/
theorem one_lt_deriv_majorityPoly_equal_half_of_fixedPt {m : ℕ} {p : unitInterval} (hm : 3 ≤ m)
    {α : ℝ} (hα : α ∈ Set.Ico 0 (1 / 2)) (hfix : majorityPoly m p p α = α) :
    1 < deriv (majorityPoly m p p) (1 / 2) := by
  have hp : 0 < p := pos_of_fixedPt_Ico_half hα hfix
  have hconv := strictConvexOn_majorityPoly_equal hm hp
  have hsl : slope (majorityPoly m p p) α (1 / 2) < deriv (majorityPoly m p p) (1 / 2) :=
    hconv.slope_lt_deriv ⟨hα.1, hα.2.le⟩ ⟨by norm_num, le_rfl⟩ hα.2
      (differentiable_majorityPoly m p p (1 / 2))
  have hden : 1 / 2 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  have hsl_eq : slope (majorityPoly m p p) α (1 / 2) = 1 := by
    rw [slope_def_field, majorityPoly_half, hfix, div_self hden]
  rwa [hsl_eq] at hsl

/-- At $p = 1$ and $m \ge 3$, the midpoint derivative satisfies $1 < g'_m(1/2)$. -/
theorem one_lt_deriv_majorityPoly_equal_one_half {m : ℕ} (hm : 3 ≤ m) :
    1 < deriv (majorityPoly m 1 1) (1 / 2) := by
  have h0_fix : majorityPoly m 1 1 0 = 0 := by
    rw [majorityPoly_eval_zero]
    simp [zero_pow (by omega : m ≠ 0)]
  exact one_lt_deriv_majorityPoly_equal_half_of_fixedPt hm ⟨le_rfl, by norm_num⟩ h0_fix

/-- For $p < 1$, every fixed point of `majorityPoly m p p` in $[0, 1]$ lies in the open interval
$(0, 1)$. -/
theorem fixedPt_majorityPoly_equal_mem_Ioo {m : ℕ} {p : unitInterval} (hp : p < 1) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hfix : majorityPoly m p p x = x) :
    x ∈ Set.Ioo 0 1 := by
  have hp_lt : (p : ℝ) < 1 := hp
  have hsub_pos : 0 < (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ m := by
    have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
    positivity
  refine ⟨lt_of_le_of_ne hx.1 fun h0 ↦ ?_, lt_of_le_of_ne hx.2 fun h1 ↦ ?_⟩
  · subst h0
    rw [majorityPoly_eval_zero] at hfix
    linarith
  · subst h1
    rw [majorityPoly_eval_one] at hfix
    linarith

/-- Symmetric fixed-point dichotomy for $m \ge 3$: on $[0, 1]$, `majorityPoly m p p` either has
the unique fixed point $1/2$, or admits a unique $\alpha \in [0, 1/2)$ such that its fixed-point
set in $[0, 1]$ is $\{\alpha, 1/2, 1 - \alpha\}$. -/
theorem fixedPts_majorityPoly_equal_dichotomy {m : ℕ} (hm : 3 ≤ m) (p : unitInterval) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} = {1 / 2} ∨
      ∃! α : ℝ, α ∈ Set.Ico 0 (1 / 2) ∧
        {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} = {α, 1 / 2, 1 - α} := by
  by_cases hex : ∃ α ∈ Set.Ico (0 : ℝ) (1 / 2), majorityPoly m p p α = α
  · right
    rcases hex with ⟨α, hα, hfix⟩
    refine ⟨α, ⟨hα, fixedPts_majorityPoly_equal_eq_triple hm hα hfix⟩, ?_⟩
    rintro β ⟨hβ, hset⟩
    have hβ_mem : β ∈ {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} := by
      rw [hset]
      simp
    exact fixedPt_Ico_half_unique hm hβ hβ_mem.2 hα hfix
  · left
    push Not at hex
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hxfix⟩
      rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
      · exact absurd hxfix (hex x ⟨hx0, hlt⟩)
      · rfl
      · have h1x_fix : majorityPoly m p p (1 - x) = 1 - x :=
          (majorityPoly_fixedPt_one_sub_iff m p x).mpr hxfix
        exact absurd h1x_fix (hex (1 - x) ⟨by linarith, by linarith⟩)
    · rintro rfl
      exact ⟨by norm_num, majorityPoly_half m p⟩

private lemma exists_fixedPt_Ico_half_of_one_lt_deriv {m : ℕ} {p : unitInterval} (hm : 1 ≤ m)
    (hslope : 1 < deriv (majorityPoly m p p) (1 / 2)) :
    ∃ α ∈ Set.Ico (0 : ℝ) (1 / 2), majorityPoly m p p α = α := by
  rcases lt_or_eq_of_le (show p ≤ 1 from p.2.2) with hp1 | rfl
  · have hderiv := (differentiable_majorityPoly m p p (1 / 2)).hasDerivAt
    have hev1 := hderiv.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hslope)
    have hev2 : Set.Ioo (-1 / 2 : ℝ) 0 ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) :=
      Ioo_mem_nhdsLT (by norm_num)
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    have hx₀_lt : majorityPoly m p p (1 / 2 + t) < 1 / 2 + t := by
      have ht_neg : t < 0 := ht2.2
      simp only [smul_eq_mul, majorityPoly_half] at ht1
      have hmul := mul_lt_mul_of_neg_left ht1 ht_neg
      rw [mul_inv_cancel_left₀ ht_neg.ne, mul_one] at hmul
      linarith
    have hg0 : 0 < majorityPoly m p p 0 := by
      rw [majorityPoly_eval_zero]
      have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      positivity
    have hx₀_pos : 0 ≤ 1 / 2 + t := by linarith [ht2.1]
    have hcont : ContinuousOn (fun y ↦ majorityPoly m p p y - y) (Set.Icc 0 (1 / 2 + t)) :=
      (continuous_majorityPoly m p p).continuousOn.sub continuousOn_id
    have hmem0 : (0 : ℝ) ∈ Set.Icc (majorityPoly m p p (1 / 2 + t) - (1 / 2 + t))
        (majorityPoly m p p 0 - 0) := ⟨by linarith, by linarith⟩
    obtain ⟨α, hα, hα_eq⟩ := intermediate_value_Icc' hx₀_pos hcont hmem0
    exact ⟨α, ⟨hα.1, by linarith [hα.2, ht2.2]⟩, sub_eq_zero.mp hα_eq⟩
  · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [majorityPoly_eval_zero]
    simp [zero_pow (by omega : m ≠ 0)]

/-- Midpoint-slope criterion for $m \ge 3$ across all $p \in [0, 1]$: `majorityPoly m p p` has
unique fixed point $1/2$ in $[0, 1]$ if and only if $g'_m(1/2) \le 1$. -/
theorem unique_fixedPt_majorityPoly_equal_iff_deriv_half_le_one_of_three_le {m : ℕ} (hm : 3 ≤ m)
    (p : unitInterval) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} = {1 / 2} ↔
      deriv (majorityPoly m p p) (1 / 2) ≤ 1 := by
  constructor
  · intro huniq
    by_contra hnot
    push Not at hnot
    obtain ⟨α, hα, hfix⟩ := exists_fixedPt_Ico_half_of_one_lt_deriv (by omega) hnot
    have hmem : α ∈ {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} :=
      ⟨⟨hα.1, by linarith [hα.2]⟩, hfix⟩
    rw [huniq, Set.mem_singleton_iff] at hmem
    linarith [hα.2]
  · intro hle
    rcases fixedPts_majorityPoly_equal_dichotomy hm p with huniq | ⟨α, ⟨⟨hα, hset⟩, _⟩⟩
    · exact huniq
    · have hmem : α ∈ {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} := by
        rw [hset]
        simp
      have hgt := one_lt_deriv_majorityPoly_equal_half_of_fixedPt hm hα hmem.2
      linarith

/-- Midpoint-slope criterion for $m \ge 2$ and $p \in (0, 1)$: `majorityPoly m p p` has a unique
fixed point in $[0, 1]$ (namely $1/2$) if and only if $g'_m(1/2) \le 1$. -/
theorem unique_fixedPt_majorityPoly_equal_iff_deriv_half_le_one {m : ℕ} {p : unitInterval}
    (hm : 2 ≤ m) (hp0 : 0 < p) (hp1 : p < 1) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} = {1 / 2} ↔
      deriv (majorityPoly m p p) (1 / 2) ≤ 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · have hfix := fixedPts_majorityPoly_two_diag_of_lt_one hp1
    have hle : deriv (majorityPoly 2 p p) (1 / 2) ≤ 1 := by
      rw [deriv_majorityPoly_two_diag]
      have hp0' : 0 < (p : ℝ) := hp0
      have hp1' : (p : ℝ) < 1 := hp1
      nlinarith [sq_nonneg (1 - (p : ℝ))]
    exact ⟨fun _ ↦ hle, fun _ ↦ hfix⟩
  · exact unique_fixedPt_majorityPoly_equal_iff_deriv_half_le_one_of_three_le hm3 p

/-- Complementary three-fixed-point criterion for $m \ge 3$ across all $p \in [0, 1]$:
$1 < g'_m(1/2)$ if and only if the fixed-point set of `majorityPoly m p p` in $[0, 1]$ has the
form $\{\alpha, 1/2, 1 - \alpha\}$ for some $\alpha \in [0, 1/2)$. -/
theorem one_lt_deriv_half_iff_three_fixedPts_majorityPoly_equal {m : ℕ} (hm : 3 ≤ m)
    (p : unitInterval) :
    1 < deriv (majorityPoly m p p) (1 / 2) ↔
      ∃ α ∈ Set.Ico (0 : ℝ) (1 / 2),
        {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} = {α, 1 / 2, 1 - α} := by
  constructor
  · intro hgt
    obtain ⟨α, hα, hfix⟩ := exists_fixedPt_Ico_half_of_one_lt_deriv (by omega) hgt
    exact ⟨α, hα, fixedPts_majorityPoly_equal_eq_triple hm hα hfix⟩
  · rintro ⟨α, hα, hset⟩
    have hmem : α ∈ {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} := by
      rw [hset]
      simp
    exact one_lt_deriv_majorityPoly_equal_half_of_fixedPt hm hα hmem.2

end Papers.arxiv_2405_12418

end
