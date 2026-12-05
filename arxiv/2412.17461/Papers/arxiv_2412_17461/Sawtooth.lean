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
# Necessary and Sufficient Extinction Criteria for the Sawtooth Caricature Model

Formalization of the sharp necessary and sufficient conditions for `(0, 0)` to be the unique
stationary solution of the dimensionless two-patch ODE with the continuous piecewise-linear
sawtooth caricature reaction `ODE.sawtoothCaricature` (`arXiv:2412.17461v1`, Section 4).

## Main declarations

* `Papers.arxiv_2412_17461.sawtooth_unique_stationary_iff`: for `0 < α`, `0 < β`, and
  `0 < γ < 1 / 2`, the origin `0 : ℝ × ℝ` is the unique stationary point of
  `Papers.arxiv_2412_17461.sawtoothTwoPatchField α β γ` if and only if
  `α * (β + 1) + β * (4 * γ - 3) < 0` and the piecewise condition on `(α, β, γ)` at the
  threshold `α = 3 * γ - 1` holds.
* `Papers.arxiv_2412_17461.sawtooth_witness_ge_branch`: active uniqueness witness in the
  `3 * γ - 1 ≤ α` branch.
* `Papers.arxiv_2412_17461.sawtooth_witness_lt_branch`: active uniqueness witness in the
  `α < 3 * γ - 1` branch.
* `Papers.arxiv_2412_17461.sawtooth_witness_nonunique`: explicit nontrivial stationary point
  witness when the uniqueness criterion fails.

## Source correspondence

- `paper.tex` (`arXiv:2412.17461v1`):
  - Eq. (15), Theorem 10: `Papers.arxiv_2412_17461.sawtooth_unique_stationary_iff`,
    `Papers.arxiv_2412_17461.sawtooth_witness_ge_branch`,
    `Papers.arxiv_2412_17461.sawtooth_witness_lt_branch`,
    `Papers.arxiv_2412_17461.sawtooth_witness_nonunique`.
-/

@[expose] public section

namespace Papers.arxiv_2412_17461

section SawtoothUniqueness

private lemma sawtooth_stationary_eqns {α β γ : ℝ} (hγ : γ ≠ 0) {x y : ℝ}
    (hp : sawtoothTwoPatchField α β γ (x, y) = 0) :
    (γ * y - x + α * sawtoothCaricature x = 0) ∧
      (x = γ * (y - β * sawtoothCaricature y)) ∧
      (α * sawtoothCaricature x + β * γ * sawtoothCaricature y = 0) := by
  have hp₁ : γ * y - x + α * sawtoothCaricature x = 0 := by
    simpa [sawtoothTwoPatchField_apply] using congrArg Prod.fst hp
  have hp₂ : (1 / γ) * x - y + β * sawtoothCaricature y = 0 := by
    simpa [sawtoothTwoPatchField_apply] using congrArg Prod.snd hp
  have hp₂' : x = γ * (y - β * sawtoothCaricature y) := by
    have hmul : γ * ((1 / γ) * x - y + β * sawtoothCaricature y) = 0 := by rw [hp₂, mul_zero]
    have hdiv : γ * ((1 / γ) * x) = x := by field_simp [hγ]
    linarith
  exact ⟨hp₁, hp₂', by linarith⟩

private lemma sawtooth_stationary_of_eqns {α β γ : ℝ} (hγ : γ ≠ 0) {x y : ℝ}
    (h₁ : γ * y - x + α * sawtoothCaricature x = 0)
    (h₂ : x - γ * y + β * γ * sawtoothCaricature y = 0) :
    sawtoothTwoPatchField α β γ (x, y) = 0 := by
  ext
  · simpa [sawtoothTwoPatchField_apply] using h₁
  · simp only [sawtoothTwoPatchField_apply, Prod.snd_zero]
    have hmul : γ * ((1 / γ) * x - y + β * sawtoothCaricature y) = 0 := by
      have hdiv : γ * ((1 / γ) * x) = x := by field_simp [hγ]
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hγ

private lemma sawtooth_stationary_mem_regions {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    {p : ℝ × ℝ} (hp : sawtoothTwoPatchField α β γ p = 0) (hp₀ : p ≠ 0) :
    (0 < p.1 ∧ p.1 < γ ∧ 1 / 2 < p.2 ∧ p.2 < 1) ∨
      (1 / 2 < p.1 ∧ p.1 < 1 ∧ 1 < p.2) ∨
      (1 / 2 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 / 2) := by
  rcases p with ⟨x, y⟩
  obtain ⟨h₁, h₂, hsum⟩ := sawtooth_stationary_eqns hγ₀.ne' hp
  have hx_nonneg : 0 ≤ x := by
    by_contra hx; push Not at hx
    have hfx : 0 < sawtoothCaricature x := sawtoothCaricature_pos_of_lt_zero hx
    rcases lt_or_ge y 0 with hy | hy
    · have hfy : 0 < sawtoothCaricature y := sawtoothCaricature_pos_of_lt_zero hy
      nlinarith [mul_pos hβ hγ₀]
    · nlinarith [mul_pos hα hfx, mul_nonneg hγ₀.le hy]
  have hy_nonneg : 0 ≤ y := by
    by_contra hy; push Not at hy
    have hfy : 0 < sawtoothCaricature y := sawtoothCaricature_pos_of_lt_zero hy
    have hbx : 0 < β * γ * sawtoothCaricature y := mul_pos (mul_pos hβ hγ₀) hfy
    nlinarith
  have hx_pos : 0 < x := by
    refine hx_nonneg.lt_of_ne' fun hx0 ↦ hp₀ ?_
    have hgy : γ * y = 0 := by
      rw [hx0, sawtoothCaricature_zero, mul_zero, add_zero, sub_zero] at h₁; exact h₁
    have hy0 : y = 0 := (mul_eq_zero.mp hgy).resolve_left hγ₀.ne'
    ext <;> assumption
  have hy_pos : 0 < y := by
    refine hy_nonneg.lt_of_ne' fun hy0 ↦ hp₀ ?_
    have hx0 : x = 0 := by
      rw [hy0, sawtoothCaricature_zero, mul_zero, sub_zero, mul_zero] at h₂; exact h₂
    ext <;> assumption
  have hfx_ne : sawtoothCaricature x ≠ 0 := by
    intro hfx0
    have hby : β * γ * sawtoothCaricature y = 0 := by
      rw [hfx0, mul_zero, zero_add] at hsum; exact hsum
    have hfy0 : sawtoothCaricature y = 0 :=
      (mul_eq_zero.mp hby).resolve_left (mul_pos hβ hγ₀).ne'
    have hxy : x = γ * y := by rw [hfy0, mul_zero, sub_zero] at h₂; exact h₂
    have hy_le_one : y ≤ 1 := by
      by_contra hy1; push Not at hy1
      linarith [sawtoothCaricature_neg_of_one_lt hy1]
    have hx_lt_half : x < 1 / 2 := by nlinarith
    exact (sawtoothCaricature_neg_of_Ioo_zero_one_half hx_pos hx_lt_half).ne hfx0
  have hfy_ne : sawtoothCaricature y ≠ 0 := fun hfy0 ↦ by
    have hax : α * sawtoothCaricature x = 0 := by rw [hfy0, mul_zero, add_zero] at hsum; exact hsum
    exact hfx_ne ((mul_eq_zero.mp hax).resolve_left hα.ne')
  have hx_le_one : x ≤ 1 := by
    by_contra hx1; push Not at hx1
    have hfx_neg : sawtoothCaricature x < 0 := sawtoothCaricature_neg_of_one_lt hx1
    have hfy_pos : 0 < sawtoothCaricature y := by nlinarith [mul_pos hβ hγ₀]
    have hy_lt_one : y < 1 := by
      by_contra hy1; push Not at hy1
      linarith [sawtoothCaricature_nonpos_of_one_le hy1]
    have hgy_lt : γ * y < 1 / 2 := by nlinarith
    nlinarith [mul_pos hα (neg_pos.mpr hfx_neg)]
  have hx_lt_one : x < 1 := hx_le_one.lt_of_ne fun hx1 ↦ by
    rw [hx1, sawtoothCaricature_one] at hfx_ne; exact hfx_ne rfl
  have hx_ne_half : x ≠ 1 / 2 := fun hx_h ↦ by
    rw [hx_h, sawtoothCaricature_one_half] at hfx_ne; exact hfx_ne rfl
  have hy_ne_one : y ≠ 1 := fun hy1 ↦ by
    rw [hy1, sawtoothCaricature_one] at hfy_ne; exact hfy_ne rfl
  rcases hx_ne_half.lt_or_gt with hx_lt_half | hx_gt_half
  · left
    have hfx_neg : sawtoothCaricature x < 0 :=
      sawtoothCaricature_neg_of_Ioo_zero_one_half hx_pos hx_lt_half
    have hfy_pos : 0 < sawtoothCaricature y := by nlinarith [mul_pos hβ hγ₀]
    have hy_gt_half : 1 / 2 < y := by
      by_contra hy_le; push Not at hy_le
      linarith [sawtoothCaricature_nonpos_of_Icc_zero_one_half hy_pos.le hy_le]
    have hy_lt_one : y < 1 := by
      by_contra hy_ge; push Not at hy_ge
      linarith [sawtoothCaricature_nonpos_of_one_le hy_ge]
    have hx_lt_gamma : x < γ := by nlinarith [mul_pos hα (neg_pos.mpr hfx_neg)]
    exact ⟨hx_pos, hx_lt_gamma, hy_gt_half, hy_lt_one⟩
  · right
    have hfx_pos : 0 < sawtoothCaricature x :=
      sawtoothCaricature_pos_of_Ioo_one_half_one hx_gt_half hx_lt_one
    have hfy_neg : sawtoothCaricature y < 0 := by nlinarith [mul_pos hβ hγ₀]
    rcases lt_or_gt_of_ne hy_ne_one with hy_lt_one | hy_gt_one
    · right
      have hy_lt_half : y < 1 / 2 := by
        by_contra hy_ge; push Not at hy_ge
        linarith [sawtoothCaricature_nonneg_of_Icc_one_half_one hy_ge hy_lt_one.le]
      exact ⟨hx_gt_half, hx_lt_one, hy_pos, hy_lt_half⟩
    · exact Or.inl ⟨hx_gt_half, hx_lt_one, hy_gt_one⟩

private lemma beta_lt_three_of_cond {α β γ : ℝ}
    (hα : 0 < α) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (hcond : if 3 * γ - 1 ≤ α then α * β - 3 * α + β < 0
      else 0 < α * (2 - 3 * γ) + β * γ * (α - 1)) : β < 3 := by
  by_cases hge : 3 * γ - 1 ≤ α
  · rw [ite_eq_left hge] at hcond
    by_contra h3; push Not at h3; nlinarith
  · rw [ite_eq_right hge] at hcond
    push Not at hge
    have hα_lt1 : α < 1 := by linarith
    by_contra h3; push Not at h3
    have hid : α * (2 - 3 * γ) + β * γ * (α - 1) =
        (2 * α - 3 * γ) - (β - 3) * γ * (1 - α) := by ring
    have hterm₂ : 0 ≤ (β - 3) * γ * (1 - α) :=
      mul_nonneg (mul_nonneg (by linarith) hγ₀.le) (by linarith)
    linarith

private lemma sawtooth_cond2_pos_of_cond {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (hcond : if 3 * γ - 1 ≤ α then α * β - 3 * α + β < 0
      else 0 < α * (2 - 3 * γ) + β * γ * (α - 1)) :
    0 < α * (2 - 3 * γ) + β * γ * (α - 1) := by
  by_cases hge : 3 * γ - 1 ≤ α
  · rw [ite_eq_left hge] at hcond
    rcases lt_or_ge α 1 with hα1 | hα1
    · have hid : (α + 1) * (α * (2 - 3 * γ) + β * γ * (α - 1)) =
          γ * (1 - α) * (-(α * β - 3 * α + β)) + 2 * α * (α - (3 * γ - 1)) := by ring
      have hpos : 0 < (α + 1) * (α * (2 - 3 * γ) + β * γ * (α - 1)) := by
        rw [hid]
        have ht₁ : 0 < γ * (1 - α) * (-(α * β - 3 * α + β)) :=
          mul_pos (mul_pos hγ₀ (by linarith)) (by linarith)
        have ht₂ : 0 ≤ 2 * α * (α - (3 * γ - 1)) := mul_nonneg (by linarith) (by linarith)
        linarith
      nlinarith
    · have h23g : 0 < 2 - 3 * γ := by linarith
      have ht₁ : 0 < α * (2 - 3 * γ) := mul_pos hα h23g
      have ht₂ : 0 ≤ β * γ * (α - 1) := mul_nonneg (mul_pos hβ hγ₀).le (by linarith)
      linarith
  · rw [ite_eq_right hge] at hcond
    exact hcond

private lemma lt_branch_bounds {α β γ : ℝ}
    (hα : 0 < α) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (hlt : α < 3 * γ - 1) (hcond : 0 < α * (2 - 3 * γ) + β * γ * (α - 1)) :
    α < 1 ∧ β * γ < α ∧ β * γ < 3 * γ - 1 ∧ β < 1 := by
  have hα1 : α < 1 := by linarith
  have hbg_lt_α : β * γ < α := by
    have h1 : β * γ * (1 - α) < α * (2 - 3 * γ) := by linarith
    have h2 : α * (2 - 3 * γ) < α * (1 - α) := mul_lt_mul_of_pos_left (by linarith) hα
    nlinarith
  have hbg_lt_3g : β * γ < 3 * γ - 1 := hbg_lt_α.trans hlt
  have hβ1 : β < 1 := by nlinarith
  exact ⟨hα1, hbg_lt_α, hbg_lt_3g, hβ1⟩

private lemma sawtooth_not_mem_R3 {β γ x y : ℝ}
    (hβ : 0 < β) (hβ3 : β < 3) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (hx_gt : 1 / 2 < x) (hy_pos : 0 < y) (hy_lt : y < 1 / 2)
    (h₂ : x = γ * (y - β * sawtoothCaricature y)) : False := by
  rcases le_or_gt y (1 / 4) with hy_le | hy_gt
  · rw [sawtoothCaricature_of_le_one_fourth hy_le] at h₂
    have hby : (1 + β) * y ≤ 1 := by nlinarith
    have hx_lt : x < 1 / 2 := by
      rw [h₂]
      calc
        γ * (y - β * -y) = γ * ((1 + β) * y) := by ring
        _ ≤ γ * 1 := mul_le_mul_of_nonneg_left hby hγ₀.le
        _ < 1 / 2 := by linarith
    linarith
  · rw [sawtoothCaricature_of_Icc_one_fourth_three_fourths hy_gt.le (by linarith)] at h₂
    have hmid : y - β * (y - 1 / 2) < 1 := by
      have hid : 1 - (y - β * (y - 1 / 2)) = (3 - β) * (1 / 2 - y) + (2 * y - 1 / 2) := by ring
      nlinarith
    have hmid_pos : 0 < y - β * (y - 1 / 2) := by nlinarith
    have hx_lt : x < 1 / 2 := by
      rw [h₂]
      calc
        γ * (y - β * (y - 1 / 2)) < (1 / 2) * (y - β * (y - 1 / 2)) :=
          mul_lt_mul_of_pos_right hγ₁ hmid_pos
        _ < (1 / 2) * 1 := mul_lt_mul_of_pos_left hmid (by norm_num)
        _ = 1 / 2 := by norm_num
    linarith

private lemma sawtooth_not_mem_R2 {α β γ x y : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ₁ : γ < 1 / 2)
    (h₀ : α * (β + 1) + β * (4 * γ - 3) < 0)
    (hx_gt : 1 / 2 < x) (hy_gt : 1 < y)
    (h₁ : γ * y - x + α * sawtoothCaricature x = 0)
    (h₂ : x = γ * (y - β * sawtoothCaricature y)) : False := by
  rw [sawtoothCaricature_of_three_fourths_le (by linarith : 3 / 4 ≤ y)] at h₂
  have hxy_rel : (1 + β) * (x - α * sawtoothCaricature x) - (x + β * γ) = 0 := by
    have hgy : γ * y = x - α * sawtoothCaricature x := by linarith
    have hgy₂ : (1 + β) * (γ * y) = x + β * γ := by
      calc
        (1 + β) * (γ * y) = γ * (y - β * (1 - y)) + β * γ := by ring
        _ = x + β * γ := by rw [← h₂]
    rw [hgy] at hgy₂
    linarith
  rcases le_or_gt x (3 / 4) with hx_le | hx_gt34
  · rw [sawtoothCaricature_of_Icc_one_fourth_three_fourths (by linarith) hx_le] at hxy_rel
    have hid : (1 + β) * (x - α * (x - 1 / 2)) - (x + β * γ) =
        (3 / 4 - x) * (4 * β * (1 / 2 - γ)) +
          (x - 1 / 2) * (-(α * (β + 1) + β * (4 * γ - 3))) := by ring
    have hpos₁ : 0 ≤ (3 / 4 - x) * (4 * β * (1 / 2 - γ)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have hpos₂ : 0 < (x - 1 / 2) * (-(α * (β + 1) + β * (4 * γ - 3))) :=
      mul_pos (by linarith) (by linarith)
    linarith
  · rw [sawtoothCaricature_of_three_fourths_le hx_gt34.le] at hxy_rel
    have hid : (1 + β) * (x - α * (1 - x)) - (x + β * γ) =
        (β + α * (1 + β)) * (x - 3 / 4) + (-(α * (β + 1) + β * (4 * γ - 3))) / 4 := by ring
    have hpos₁ : 0 < (β + α * (1 + β)) * (x - 3 / 4) :=
      mul_pos (by nlinarith) (by linarith)
    linarith

private lemma sawtooth_not_mem_R1_le {α β γ x y : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (hcond : if 3 * γ - 1 ≤ α then α * β - 3 * α + β < 0
      else 0 < α * (2 - 3 * γ) + β * γ * (α - 1))
    (hcond₂ : 0 < α * (2 - 3 * γ) + β * γ * (α - 1))
    (hy_gt : 1 / 2 < y) (hy_le : y ≤ 3 / 4) (hx_lt : x < γ)
    (h₂ : x = γ * (y - β * sawtoothCaricature y))
    (hF : β * γ * sawtoothCaricature y + α * sawtoothCaricature x = 0) : False := by
  rw [sawtoothCaricature_of_Icc_one_fourth_three_fourths (by linarith) hy_le] at h₂ hF
  rcases le_or_gt x (1 / 4) with hx_le | hx_gt14
  · rw [sawtoothCaricature_of_le_one_fourth hx_le] at hF
    by_cases hge : 3 * γ - 1 ≤ α
    · rw [ite_eq_left hge] at hcond
      have hid : β * γ * (y - 1 / 2) + α * -x =
          -(4 * (3 / 4 - y) * (α * γ / 2)) + (y - 1 / 2) * γ * (α * β - 3 * α + β) := by
        rw [h₂]; ring
      have ht₁ : 0 ≤ 4 * (3 / 4 - y) * (α * γ / 2) :=
        mul_nonneg (by linarith) (div_nonneg (mul_nonneg hα.le hγ₀.le) (by norm_num))
      have ht₂ : (y - 1 / 2) * γ * (α * β - 3 * α + β) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (by linarith) hγ₀) hcond
      linarith
    · rw [ite_eq_right hge] at hcond
      push Not at hge
      obtain ⟨hα1, _, _, hβ1⟩ := lt_branch_bounds hα hγ₀ hγ₁ hge hcond
      have hcorner_neg : β * (1 - 2 * γ) - α * (1 - β) < 0 := by
        have hid : (1 - α) * γ * (β * (1 - 2 * γ) - α * (1 - β)) =
            (1 - 2 * γ + α) * (β * γ * (1 - α) - α * (2 - 3 * γ)) +
              2 * α * (1 - γ) * (α - (3 * γ - 1)) := by ring
        have ht₁ : (1 - 2 * γ + α) * (β * γ * (1 - α) - α * (2 - 3 * γ)) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (by linarith)
        have ht₂ : 2 * α * (1 - γ) * (α - (3 * γ - 1)) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
        have hprod_neg : (1 - α) * γ * (β * (1 - 2 * γ) - α * (1 - β)) < 0 := by linarith
        nlinarith [mul_pos (sub_pos.mpr hα1) hγ₀]
      have hx_gt_halfγ : γ / 2 < x := by
        rw [h₂]; have : 0 < (1 - β) * (y - 1 / 2) := mul_pos (by linarith) (by linarith); nlinarith
      have hidF : (1 - β) * (β * γ * (y - 1 / 2) + α * -x) =
          (β - α * (1 - β)) * x - β * γ / 2 := by
        have hxy : γ * y * (1 - β) = x - β * γ / 2 := by rw [h₂]; ring
        calc
          (1 - β) * (β * γ * (y - 1 / 2) + α * -x)
              = β * (γ * y * (1 - β)) - (1 - β) * β * γ / 2 - α * (1 - β) * x := by ring
          _ = β * (x - β * γ / 2) - (1 - β) * β * γ / 2 - α * (1 - β) * x := by rw [hxy]
          _ = (β - α * (1 - β)) * x - β * γ / 2 := by ring
      have hidX : (1 / 4 - γ / 2) * ((β - α * (1 - β)) * x - β * γ / 2) =
          (1 / 4 - x) * (-α * (1 - β) * γ / 2) +
            (x - γ / 2) * ((β * (1 - 2 * γ) - α * (1 - β)) / 4) := by ring
      have ht₁ : (1 / 4 - x) * (-α * (1 - β) * γ / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hγ₀.le) (by norm_num))
      have ht₂ : (x - γ / 2) * ((β * (1 - 2 * γ) - α * (1 - β)) / 4) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have hneg_lhs : (1 / 4 - γ / 2) * ((1 - β) * (β * γ * (y - 1 / 2) + α * -x)) < 0 := by
        rw [hidF, hidX]; linarith
      nlinarith
  · rw [sawtoothCaricature_of_Icc_one_fourth_three_fourths hx_gt14.le (by linarith)] at hF
    have hβ1 : β < 1 := by
      have hxy : x = γ * (1 / 2 + (1 - β) * (y - 1 / 2)) := by rw [h₂]; ring
      have h1 : 1 / 4 < γ * (1 / 2 + (1 - β) * (y - 1 / 2)) := by linarith
      have h2 : γ * (1 / 2 + (1 - β) * (y - 1 / 2)) ≤ 1 / 4 + γ * (1 - β) * (y - 1 / 2) := by
        nlinarith
      have h3 : 0 < γ * (1 - β) * (y - 1 / 2) := by linarith
      nlinarith [mul_pos hγ₀ (sub_pos.mpr hy_gt)]
    have hid : β * γ * (y - 1 / 2) + α * (x - 1 / 2) =
        γ * (β + α * (1 - β)) * (y - 3 / 4) - (α * (2 - 3 * γ) + β * γ * (α - 1)) / 4 := by
      rw [h₂]; ring
    have ht₁ : γ * (β + α * (1 - β)) * (y - 3 / 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hγ₀.le (add_nonneg hβ.le (mul_nonneg hα.le (by linarith)))) (by linarith)
    linarith

private lemma sawtooth_not_mem_R1_gt {α β γ x y : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (hcond : if 3 * γ - 1 ≤ α then α * β - 3 * α + β < 0
      else 0 < α * (2 - 3 * γ) + β * γ * (α - 1))
    (hcond₂ : 0 < α * (2 - 3 * γ) + β * γ * (α - 1))
    (hy_gt : 3 / 4 < y) (hy_lt : y < 1) (hx_lt : x < γ)
    (h₂ : x = γ * (y - β * sawtoothCaricature y))
    (hF : β * γ * sawtoothCaricature y + α * sawtoothCaricature x = 0) : False := by
  rw [sawtoothCaricature_of_three_fourths_le hy_gt.le] at h₂ hF
  rcases le_or_gt x (1 / 4) with hx_le | hx_gt14
  · rw [sawtoothCaricature_of_le_one_fourth hx_le] at hF
    by_cases hge : 3 * γ - 1 ≤ α
    · rw [ite_eq_left hge] at hcond
      have hid : β * γ * (1 - y) + α * -x =
          -γ * (β + α * (1 + β)) * (y - 3 / 4) + γ * (α * β - 3 * α + β) / 4 := by
        rw [h₂]; ring
      have ht₁ : 0 < γ * (β + α * (1 + β)) * (y - 3 / 4) :=
        mul_pos (mul_pos hγ₀ (by nlinarith)) (by linarith)
      have ht₂ : γ * (α * β - 3 * α + β) / 4 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hγ₀ hcond) (by norm_num)
      linarith
    · rw [ite_eq_right hge] at hcond
      push Not at hge
      obtain ⟨_, _, hbg_lt, _⟩ := lt_branch_bounds hα hγ₀ hγ₁ hge hcond
      have h4 : 4 * (γ * (y - β * (1 - y))) - 1 =
          4 * γ * (1 + β) * (y - 3 / 4) + (3 * γ - 1 - β * γ) := by ring
      have h5 : 0 < 4 * γ * (1 + β) * (y - 3 / 4) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
  · rw [sawtoothCaricature_of_Icc_one_fourth_three_fourths hx_gt14.le (by linarith)] at hF
    have hid : β * γ * (1 - y) + α * (x - 1 / 2) =
        -(1 - y) * (α * (2 - 3 * γ) + β * γ * (α - 1)) -
          4 * (y - 3 / 4) * (α * (1 / 2 - γ)) := by
      rw [h₂]; ring
    have ht₁ : 0 < (1 - y) * (α * (2 - 3 * γ) + β * γ * (α - 1)) :=
      mul_pos (by linarith) hcond₂
    have ht₂ : 0 ≤ 4 * (y - 3 / 4) * (α * (1 / 2 - γ)) :=
      mul_nonneg (by linarith) (mul_nonneg hα.le (by linarith))
    linarith

private lemma cond2_identity_of_lt_branch {α β γ : ℝ} :
    (4 * γ - 1 - α) * (α * (2 - 3 * γ) + β * γ * (α - 1)) =
      γ * (1 - α) * (α + β + α * β - 4 * β * γ) +
        2 * α * (1 - 2 * γ) * (3 * γ - 1 - α) := by ring

private lemma pair_ne_zero_of_fst_pos {x y : ℝ} (hx : 0 < x) : (x, y) ≠ 0 := fun h ↦ by
  have hx0 : x = 0 := by simpa using congrArg Prod.fst h
  linarith

private lemma sawtooth_exists_nontrivial_case1 {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (h₀ : 0 ≤ α * (β + 1) + β * (4 * γ - 3)) :
    ∃ p : ℝ × ℝ, p ≠ 0 ∧ sawtoothTwoPatchField α β γ p = 0 := by
  let D₁ : ℝ := α + β + α * β
  have hD₁ : 0 < D₁ := by dsimp [D₁]; positivity
  let x : ℝ := (α * (β + 1) + β * γ) / D₁
  let y : ℝ := ((1 + α) * x - α) / γ
  have hx_ge : 3 / 4 ≤ x := by dsimp [x]; rw [le_div_iff₀ hD₁]; dsimp [D₁]; linarith
  have hx_lt : x < 1 := by dsimp [x]; rw [div_lt_one hD₁]; dsimp [D₁]; nlinarith
  have hxD : D₁ * x = α * (β + 1) + β * γ := by dsimp [x]; exact mul_div_cancel₀ _ hD₁.ne'
  have hy_gt : 1 < y := by
    dsimp [y]; rw [one_lt_div hγ₀]
    have hnum : D₁ * ((1 + α) * x - α - γ) = α * (1 - γ) := by
      calc
        D₁ * ((1 + α) * x - α - γ) = (1 + α) * (D₁ * x) - (α + γ) * D₁ := by ring
        _ = (1 + α) * (α * (β + 1) + β * γ) - (α + γ) * (α + β + α * β) := by rw [hxD]
        _ = α * (1 - γ) := by ring
    have hpos : 0 < α * (1 - γ) := mul_pos hα (by linarith)
    nlinarith
  have hgy : γ * y = (1 + α) * x - α := by dsimp [y]; exact mul_div_cancel₀ _ hγ₀.ne'
  refine ⟨(x, y), pair_ne_zero_of_fst_pos (by linarith), sawtooth_stationary_of_eqns hγ₀.ne' ?_ ?_⟩
  · rw [sawtoothCaricature_of_three_fourths_le hx_ge]; linarith
  · rw [sawtoothCaricature_of_three_fourths_le (by linarith : 3 / 4 ≤ y)]
    calc
      x - γ * y + β * γ * (1 - y) = x - (1 + β) * (γ * y) + β * γ := by ring
      _ = x - (1 + β) * ((1 + α) * x - α) + β * γ := by rw [hgy]
      _ = -D₁ * x + (α * (β + 1) + β * γ) := by dsimp [D₁]; ring
      _ = 0 := by linarith

private lemma sawtooth_exists_nontrivial_case2a {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (h₁ : ¬ (if 3 * γ - 1 ≤ α then α * β - 3 * α + β < 0
      else 0 < α * (2 - 3 * γ) + β * γ * (α - 1)))
    (hsplit : 4 * β * γ ≤ α + β + α * β) :
    ∃ p : ℝ × ℝ, p ≠ 0 ∧ sawtoothTwoPatchField α β γ p = 0 := by
  have hge : 3 * γ - 1 ≤ α := by
    by_contra hlt
    rw [ite_eq_right hlt] at h₁
    push Not at h₁ hlt
    have h4g : 0 < 4 * γ - 1 - α := by linarith
    have hα1 : α < 1 := by linarith
    have ht₁ : 0 ≤ γ * (1 - α) * (α + β + α * β - 4 * β * γ) :=
      mul_nonneg (mul_nonneg hγ₀.le (by linarith)) (by linarith)
    have ht₂ : 0 < 2 * α * (1 - 2 * γ) * (3 * γ - 1 - α) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hprod_pos : 0 < (4 * γ - 1 - α) * (α * (2 - 3 * γ) + β * γ * (α - 1)) := by
      rw [cond2_identity_of_lt_branch]; linarith
    nlinarith
  rw [ite_eq_left hge] at h₁
  push Not at h₁
  let D₁ : ℝ := α + β + α * β
  have hD₁ : 0 < D₁ := by dsimp [D₁]; positivity
  let x : ℝ := β * γ / D₁
  let y : ℝ := (1 + α) * β / D₁
  have hx_pos : 0 < x := div_pos (mul_pos hβ hγ₀) hD₁
  have hx_le : x ≤ 1 / 4 := by dsimp [x]; rw [div_le_iff₀ hD₁]; dsimp [D₁]; linarith
  have hy_ge : 3 / 4 ≤ y := by dsimp [y]; rw [le_div_iff₀ hD₁]; dsimp [D₁]; linarith
  have hxD : D₁ * x = β * γ := by dsimp [x]; exact mul_div_cancel₀ _ hD₁.ne'
  have hyD : D₁ * y = (1 + α) * β := by dsimp [y]; exact mul_div_cancel₀ _ hD₁.ne'
  refine ⟨(x, y), pair_ne_zero_of_fst_pos hx_pos, sawtooth_stationary_of_eqns hγ₀.ne' ?_ ?_⟩
  · rw [sawtoothCaricature_of_le_one_fourth hx_le]
    have hscaled : D₁ * (γ * y - x + α * -x) = 0 := by
      calc
        D₁ * (γ * y - x + α * -x) = γ * (D₁ * y) - (1 + α) * (D₁ * x) := by ring
        _ = γ * ((1 + α) * β) - (1 + α) * (β * γ) := by rw [hyD, hxD]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hscaled).resolve_left hD₁.ne'
  · rw [sawtoothCaricature_of_three_fourths_le hy_ge]
    have hscaled : D₁ * (x - γ * y + β * γ * (1 - y)) = 0 := by
      calc
        D₁ * (x - γ * y + β * γ * (1 - y)) =
            (D₁ * x) - γ * (1 + β) * (D₁ * y) + β * γ * D₁ := by ring
        _ = β * γ - γ * (1 + β) * ((1 + α) * β) + β * γ * (α + β + α * β) := by
            rw [hxD, hyD]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hscaled).resolve_left hD₁.ne'

private lemma sawtooth_exists_nontrivial_case2b {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (h₀ : α * (β + 1) + β * (4 * γ - 3) < 0)
    (h₁ : ¬ (if 3 * γ - 1 ≤ α then α * β - 3 * α + β < 0
      else 0 < α * (2 - 3 * γ) + β * γ * (α - 1)))
    (hsplit : α + β + α * β < 4 * β * γ) :
    ∃ p : ℝ × ℝ, p ≠ 0 ∧ sawtoothTwoPatchField α β γ p = 0 := by
  let D₂ : ℝ := β - α - α * β
  have hD₂ : 0 < D₂ := by dsimp [D₂]; nlinarith
  have hα1 : α < 1 := by nlinarith
  let x : ℝ := (β * γ - α * (1 + β) / 2) / D₂
  let y : ℝ := ((1 - α) * x + α / 2) / γ
  have hx_gt : 1 / 4 < x := by dsimp [x]; rw [lt_div_iff₀ hD₂]; dsimp [D₂]; linarith
  have hx_lt : x < 3 / 4 := by dsimp [x]; rw [div_lt_iff₀ hD₂]; dsimp [D₂]; linarith
  have hcond2_le : α * (2 - 3 * γ) + β * γ * (α - 1) ≤ 0 := by
    by_cases hge : 3 * γ - 1 ≤ α
    · have h4g : 0 < 4 * γ - 1 - α := by
        have : α < β * (4 * γ - 1 - α) := by linarith
        nlinarith
      have ht₁ : γ * (1 - α) * (α + β + α * β - 4 * β * γ) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hγ₀ (by linarith)) (by linarith)
      have ht₂ : 2 * α * (1 - 2 * γ) * (3 * γ - 1 - α) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hprod_neg : (4 * γ - 1 - α) * (α * (2 - 3 * γ) + β * γ * (α - 1)) < 0 := by
        rw [cond2_identity_of_lt_branch]; linarith
      nlinarith
    · rw [ite_eq_right hge] at h₁
      linarith
  have hxD : D₂ * x = β * γ - α * (1 + β) / 2 := by dsimp [x]; exact mul_div_cancel₀ _ hD₂.ne'
  have hy_ge : 3 / 4 ≤ y := by
    dsimp [y]; rw [le_div_iff₀ hγ₀]
    have hid : 4 * D₂ * ((1 - α) * x + α / 2 - 3 / 4 * γ) =
        -(α * (2 - 3 * γ) + β * γ * (α - 1)) := by
      calc
        4 * D₂ * ((1 - α) * x + α / 2 - 3 / 4 * γ)
            = 4 * (1 - α) * (D₂ * x) + (2 * α - 3 * γ) * D₂ := by ring
        _ = 4 * (1 - α) * (β * γ - α * (1 + β) / 2) + (2 * α - 3 * γ) * (β - α - α * β) := by
            rw [hxD]
        _ = -(α * (2 - 3 * γ) + β * γ * (α - 1)) := by ring
    have hnonneg : 0 ≤ 4 * D₂ * ((1 - α) * x + α / 2 - 3 / 4 * γ) := by rw [hid]; linarith
    nlinarith
  have hgy : γ * y = (1 - α) * x + α / 2 := by dsimp [y]; exact mul_div_cancel₀ _ hγ₀.ne'
  refine ⟨(x, y), pair_ne_zero_of_fst_pos (by linarith), sawtooth_stationary_of_eqns hγ₀.ne' ?_ ?_⟩
  · rw [sawtoothCaricature_of_Icc_one_fourth_three_fourths hx_gt.le hx_lt.le]; linarith
  · rw [sawtoothCaricature_of_three_fourths_le hy_ge]
    calc
      x - γ * y + β * γ * (1 - y) = x - (1 + β) * (γ * y) + β * γ := by ring
      _ = x - (1 + β) * ((1 - α) * x + α / 2) + β * γ := by rw [hgy]
      _ = -D₂ * x + (β * γ - α * (1 + β) / 2) := by dsimp [D₂]; ring
      _ = 0 := by linarith

/-- Sharp necessary and sufficient extinction criterion for the sawtooth caricature system
`ODE.sawtoothTwoPatchField α β γ` when `0 < α`, `0 < β`, and `0 < γ < 1 / 2`: `(0, 0)` is the
unique stationary point of `ODE.sawtoothTwoPatchField α β γ` if and only if
`α * (β + 1) + β * (4 * γ - 3) < 0` and the piecewise threshold condition at `α = 3 * γ - 1`
holds. -/
theorem sawtooth_unique_stationary_iff
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    (∀ p : ℝ × ℝ, sawtoothTwoPatchField α β γ p = 0 ↔ p = 0) ↔
      α * (β + 1) + β * (4 * γ - 3) < 0 ∧
        if 3 * γ - 1 ≤ α then α * β - 3 * α + β < 0
        else 0 < α * (2 - 3 * γ) + β * γ * (α - 1) := by
  constructor
  · intro huniq
    by_contra hnot
    obtain ⟨p, hp₀, hp_stat⟩ : ∃ p : ℝ × ℝ, p ≠ 0 ∧ sawtoothTwoPatchField α β γ p = 0 := by
      by_cases h₀ : α * (β + 1) + β * (4 * γ - 3) < 0
      · have h₁ : ¬ (if 3 * γ - 1 ≤ α then α * β - 3 * α + β < 0
          else 0 < α * (2 - 3 * γ) + β * γ * (α - 1)) := fun h ↦ hnot ⟨h₀, h⟩
        rcases le_or_gt (4 * β * γ) (α + β + α * β) with hsplit | hsplit
        · exact sawtooth_exists_nontrivial_case2a hα hβ hγ₀ hγ₁ h₁ hsplit
        · exact sawtooth_exists_nontrivial_case2b hα hβ hγ₀ hγ₁ h₀ h₁ hsplit
      · push Not at h₀
        exact sawtooth_exists_nontrivial_case1 hα hβ hγ₀ hγ₁ h₀
    exact hp₀ ((huniq p).mp hp_stat)
  · rintro ⟨h₀, h₁⟩ p
    constructor
    · intro hp
      by_contra hp₀
      have hβ3 : β < 3 := beta_lt_three_of_cond hα hγ₀ hγ₁ h₁
      have hcond₂ := sawtooth_cond2_pos_of_cond hα hβ hγ₀ hγ₁ h₁
      obtain ⟨h_eq₁, h_eq₂, h_sum⟩ := sawtooth_stationary_eqns hγ₀.ne' hp
      have hF : β * γ * sawtoothCaricature p.2 + α * sawtoothCaricature p.1 = 0 := by linarith
      rcases sawtooth_stationary_mem_regions hα hβ hγ₀ hγ₁ hp hp₀ with
        ⟨_, hx_lt, hy_gt, hy_lt⟩ | ⟨hx_gt, _, hy_gt⟩ | ⟨hx_gt, _, hy_pos, hy_lt⟩
      · rcases le_or_gt p.2 (3 / 4) with hy_le | hy_gt34
        · exact sawtooth_not_mem_R1_le hα hβ hγ₀ hγ₁ h₁ hcond₂ hy_gt hy_le hx_lt h_eq₂ hF
        · exact sawtooth_not_mem_R1_gt hα hβ hγ₀ hγ₁ h₁ hcond₂ hy_gt34 hy_lt hx_lt h_eq₂ hF
      · exact sawtooth_not_mem_R2 hα hβ hγ₁ h₀ hx_gt hy_gt h_eq₁ h_eq₂
      · exact sawtooth_not_mem_R3 hβ hβ3 hγ₀ hγ₁ hx_gt hy_pos hy_lt h_eq₂
    · rintro rfl
      exact sawtoothTwoPatchField_zero α β γ

/-- Active uniqueness witness in the `3 * γ - 1 ≤ α` branch (`γ = 1 / 4`, `α = 1 / 2`,
`β = 1 / 2`): `(0, 0)` is the unique stationary point of `ODE.sawtoothTwoPatchField`. -/
theorem sawtooth_witness_ge_branch :
    ∀ p : ℝ × ℝ, sawtoothTwoPatchField (1 / 2) (1 / 2) (1 / 4) p = 0 ↔ p = 0 := by
  refine (sawtooth_unique_stationary_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr ⟨by norm_num, by split_ifs <;> norm_num⟩

/-- Active uniqueness witness in the `α < 3 * γ - 1` branch (`γ = 2 / 5`, `α = 1 / 10`,
`β = 1 / 10`): `(0, 0)` is the unique stationary point of `ODE.sawtoothTwoPatchField`. -/
theorem sawtooth_witness_lt_branch :
    ∀ p : ℝ × ℝ, sawtoothTwoPatchField (1 / 10) (1 / 10) (2 / 5) p = 0 ↔ p = 0 := by
  refine (sawtooth_unique_stationary_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr ⟨by norm_num, by split_ifs <;> norm_num⟩

/-- Non-uniqueness witness at `γ = 1 / 4`, `α = 1`, `β = 1 / 2`: there exists a nontrivial
stationary point `p ≠ 0` of `ODE.sawtoothTwoPatchField 1 (1 / 2) (1 / 4)`. -/
theorem sawtooth_witness_nonunique :
    ∃ p : ℝ × ℝ, p ≠ 0 ∧ sawtoothTwoPatchField 1 (1 / 2) (1 / 4) p = 0 := by
  refine ⟨(13 / 16, 5 / 2), by norm_num, ?_⟩
  refine sawtooth_stationary_of_eqns (by norm_num) ?_ ?_
  · rw [sawtoothCaricature_of_three_fourths_le (by norm_num)]; norm_num
  · rw [sawtoothCaricature_of_three_fourths_le (by norm_num)]; norm_num

end SawtoothUniqueness

end Papers.arxiv_2412_17461
