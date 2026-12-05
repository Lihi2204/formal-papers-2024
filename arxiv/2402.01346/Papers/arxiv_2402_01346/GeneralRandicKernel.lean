module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "The extremal generalised
   Randić index for a given degree range", arXiv:2402.01346 (v2),
   https://arxiv.org/abs/2402.01346v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalised Randić Degree Kernel and Regime Optimization (`arxiv-2402.01346`)

Real-analytic optimization and threshold theory for the generalised Randić degree kernel
`Papers.arxiv_2402_01346.randicKernel α x y = (x * y) ^ (1 + α) / (x + y)` and its reciprocal
`Papers.arxiv_2402_01346.randicInvKernel α x y = (x + y) / (x * y) ^ (1 + α)` on the ordered degree
simplex `0 < δ ≤ x ≤ y ≤ Δ` with `δ < Δ`.

## Main declarations

* **Kernel definitions and basic bridge lemmas**:
  `Papers.arxiv_2402_01346.randicKernel`, `Papers.arxiv_2402_01346.randicInvKernel`,
  `Papers.arxiv_2402_01346.randicKernel_def`, `Papers.arxiv_2402_01346.randicInvKernel_def`,
  `Papers.arxiv_2402_01346.randicKernel_comm`, `Papers.arxiv_2402_01346.randicInvKernel_comm`,
  `Papers.arxiv_2402_01346.randicKernel_pos`, `Papers.arxiv_2402_01346.randicInvKernel_pos`,
  `Papers.arxiv_2402_01346.randicKernel_eq_inv_randicInvKernel`,
  `Papers.arxiv_2402_01346.randicKernel_le_iff_randicInvKernel_le`,
  `Papers.arxiv_2402_01346.randicKernel_lt_iff_randicInvKernel_lt`,
  `Papers.arxiv_2402_01346.randicKernel_eq_iff_randicInvKernel_eq`,
  `Papers.arxiv_2402_01346.randicKernel_self`, `Papers.arxiv_2402_01346.randicInvKernel_self`.
* **Regime thresholds and pairwise comparisons**:
  `Papers.arxiv_2402_01346.randicLowerThreshold`, `Papers.arxiv_2402_01346.randicUpperThreshold`,
  `Papers.arxiv_2402_01346.randicLowerThreshold_def`,
  `Papers.arxiv_2402_01346.randicUpperThreshold_def`,
  `Papers.arxiv_2402_01346.randicLowerThreshold_add_randicUpperThreshold`,
  `Papers.arxiv_2402_01346.randicLowerThreshold_lt_neg_half`,
  `Papers.arxiv_2402_01346.neg_half_lt_randicUpperThreshold`,
  `Papers.arxiv_2402_01346.randicUpperThreshold_lt_zero`,
  `Papers.arxiv_2402_01346.neg_one_lt_randicLowerThreshold`,
  `randicLowerThreshold_lt_randicUpperThreshold`, and exact pairwise comparison
  equivalences comparing `randicInvKernel α δ Δ`, `randicInvKernel α Δ Δ`, and
  `randicInvKernel α δ δ`.
* **Global optimization and equality characterizations**:
  `Papers.arxiv_2402_01346.randicKernel_self_Delta_le_of_le_lower`,
  `Papers.arxiv_2402_01346.randicKernel_eq_self_Delta_iff_of_lt_lower`,
  `Papers.arxiv_2402_01346.randicKernel_eq_self_Delta_iff_of_eq_lower`,
  `Papers.arxiv_2402_01346.randicKernel_delta_Delta_le_of_between`,
  `Papers.arxiv_2402_01346.randicKernel_eq_delta_Delta_iff_of_between`,
  `Papers.arxiv_2402_01346.randicKernel_self_delta_le_of_upper_le`,
  `Papers.arxiv_2402_01346.randicKernel_eq_self_delta_iff_of_upper_lt`,
  `Papers.arxiv_2402_01346.randicKernel_eq_self_delta_iff_of_eq_upper`,
  `Papers.arxiv_2402_01346.randicKernel_le_self_delta_of_lt_neg_half`,
  `Papers.arxiv_2402_01346.randicKernel_eq_self_delta_iff_of_lt_neg_half`,
  `Papers.arxiv_2402_01346.randicKernel_le_self_Delta_of_neg_half_lt`,
  `Papers.arxiv_2402_01346.randicKernel_eq_self_Delta_iff_of_neg_half_lt`.

## Source correspondence

Formalizes the real-analytic kernel optimization in `randic-short-v2.tex` (`arXiv:2402.01346v2`,
Section 2, Theorem 3 and its proof), using the repaired thresholds `randicLowerThreshold` and
`randicUpperThreshold` and first-derivative unimodality (see `README.md`, `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2402_01346

/-! ### Kernel definitions and basic identities -/

/-- The generalised Randić degree kernel `(x * y) ^ (1 + α) / (x + y)`. -/
noncomputable def randicKernel (α x y : ℝ) : ℝ :=
  (x * y) ^ (1 + α) / (x + y)

/-- The reciprocal generalised Randić kernel `(x + y) / (x * y) ^ (1 + α)`. -/
noncomputable def randicInvKernel (α x y : ℝ) : ℝ :=
  (x + y) / (x * y) ^ (1 + α)

/-- Unfolding lemma for `randicKernel`. -/
theorem randicKernel_def (α x y : ℝ) :
    randicKernel α x y = (x * y) ^ (1 + α) / (x + y) :=
  rfl

/-- Unfolding lemma for `randicInvKernel`. -/
theorem randicInvKernel_def (α x y : ℝ) :
    randicInvKernel α x y = (x + y) / (x * y) ^ (1 + α) :=
  rfl

/-- Symmetry of `randicKernel` in its degree arguments. -/
theorem randicKernel_comm (α x y : ℝ) :
    randicKernel α x y = randicKernel α y x := by
  simp only [randicKernel_def, mul_comm, add_comm]

/-- Symmetry of `randicInvKernel` in its degree arguments. -/
theorem randicInvKernel_comm (α x y : ℝ) :
    randicInvKernel α x y = randicInvKernel α y x := by
  simp only [randicInvKernel_def, mul_comm, add_comm]

/-- Positivity of `randicKernel` on positive degree arguments. -/
theorem randicKernel_pos (α : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < randicKernel α x y := by
  rw [randicKernel_def]
  exact div_pos (Real.rpow_pos_of_pos (mul_pos hx hy) _) (add_pos hx hy)

/-- Positivity of `randicInvKernel` on positive degree arguments. -/
theorem randicInvKernel_pos (α : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < randicInvKernel α x y := by
  rw [randicInvKernel_def]
  exact div_pos (add_pos hx hy) (Real.rpow_pos_of_pos (mul_pos hx hy) _)

/-- `randicKernel` is the reciprocal of `randicInvKernel`. -/
theorem randicKernel_eq_inv_randicInvKernel (α x y : ℝ) :
    randicKernel α x y = (randicInvKernel α x y)⁻¹ := by
  rw [randicKernel_def, randicInvKernel_def, inv_div]

/-- Order-reversing `≤` bridge between `randicKernel` and `randicInvKernel` for positive degrees. -/
theorem randicKernel_le_iff_randicInvKernel_le (α : ℝ) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) :
    randicKernel α x₁ y₁ ≤ randicKernel α x₂ y₂ ↔
      randicInvKernel α x₂ y₂ ≤ randicInvKernel α x₁ y₁ := by
  rw [randicKernel_eq_inv_randicInvKernel, randicKernel_eq_inv_randicInvKernel]
  exact inv_le_inv₀ (randicInvKernel_pos α hx₁ hy₁) (randicInvKernel_pos α hx₂ hy₂)

/-- Order-reversing `<` bridge between `randicKernel` and `randicInvKernel` for positive degrees. -/
theorem randicKernel_lt_iff_randicInvKernel_lt (α : ℝ) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) :
    randicKernel α x₁ y₁ < randicKernel α x₂ y₂ ↔
      randicInvKernel α x₂ y₂ < randicInvKernel α x₁ y₁ := by
  rw [randicKernel_eq_inv_randicInvKernel, randicKernel_eq_inv_randicInvKernel]
  exact inv_lt_inv₀ (randicInvKernel_pos α hx₁ hy₁) (randicInvKernel_pos α hx₂ hy₂)

/-- Equality bridge between `randicKernel` and `randicInvKernel`. -/
theorem randicKernel_eq_iff_randicInvKernel_eq (α x₁ y₁ x₂ y₂ : ℝ) :
    randicKernel α x₁ y₁ = randicKernel α x₂ y₂ ↔
      randicInvKernel α x₁ y₁ = randicInvKernel α x₂ y₂ := by
  rw [randicKernel_eq_inv_randicInvKernel, randicKernel_eq_inv_randicInvKernel, inv_inj]

/-- Diagonal evaluation of `randicInvKernel` at `(x, x)` for `0 < x`. -/
theorem randicInvKernel_self (α : ℝ) {x : ℝ} (hx : 0 < x) :
    randicInvKernel α x x = 2 / x ^ (1 + 2 * α) := by
  rw [randicInvKernel_def, Real.mul_rpow hx.le hx.le, ← Real.rpow_add hx]
  have h1 : x ^ ((1 + α) + (1 + α)) = x * x ^ (1 + 2 * α) := by
    calc
      x ^ ((1 + α) + (1 + α)) = x ^ (1 + (1 + 2 * α)) := by ring_nf
      _ = x ^ (1 : ℝ) * x ^ (1 + 2 * α) := Real.rpow_add hx 1 (1 + 2 * α)
      _ = x * x ^ (1 + 2 * α) := by rw [Real.rpow_one]
  have h2 : x + x = 2 * x := by ring
  rw [h1, h2, mul_comm 2 x, mul_div_mul_left _ _ hx.ne']

/-- Diagonal evaluation of `randicKernel` at `(x, x)` for `0 < x`. -/
theorem randicKernel_self (α : ℝ) {x : ℝ} (hx : 0 < x) :
    randicKernel α x x = x ^ (1 + 2 * α) / 2 := by
  rw [randicKernel_eq_inv_randicInvKernel, randicInvKernel_self α hx, inv_div]

/-! ### Regime thresholds and pairwise endpoint comparisons -/

/-- Lower regime threshold `log_{Δ/δ}(2 / (1 + Δ / δ))` separating the `Δ`-regular and
`(δ, Δ)`-biregular minimizing regimes. -/
noncomputable def randicLowerThreshold (δ Δ : ℝ) : ℝ :=
  Real.logb (Δ / δ) (2 / (1 + Δ / δ))

/-- Upper regime threshold `log_{Δ/δ}((1 + Δ / δ) / (2 * (Δ / δ)))` separating the
`(δ, Δ)`-biregular and `δ`-regular minimizing regimes. -/
noncomputable def randicUpperThreshold (δ Δ : ℝ) : ℝ :=
  Real.logb (Δ / δ) ((1 + Δ / δ) / (2 * (Δ / δ)))

/-- Unfolding lemma for `randicLowerThreshold`. -/
theorem randicLowerThreshold_def (δ Δ : ℝ) :
    randicLowerThreshold δ Δ = Real.logb (Δ / δ) (2 / (1 + Δ / δ)) :=
  rfl

/-- Unfolding lemma for `randicUpperThreshold`. -/
theorem randicUpperThreshold_def (δ Δ : ℝ) :
    randicUpperThreshold δ Δ = Real.logb (Δ / δ) ((1 + Δ / δ) / (2 * (Δ / δ))) :=
  rfl

/-- Sum of the lower and upper regime thresholds is `-1` for `0 < δ < Δ`. -/
theorem randicLowerThreshold_add_randicUpperThreshold {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicLowerThreshold δ Δ + randicUpperThreshold δ Δ = -1 := by
  have hc1 : 1 < Δ / δ := (one_lt_div hδ).mpr hδΔ
  have hc_add : 1 + Δ / δ ≠ 0 := by linarith
  rw [randicLowerThreshold_def, randicUpperThreshold_def,
    ← Real.logb_mul (by positivity) (by positivity)]
  have hprod : (2 / (1 + Δ / δ)) * ((1 + Δ / δ) / (2 * (Δ / δ))) = (Δ / δ)⁻¹ := by
    rw [div_mul_div_cancel₀ hc_add]
    ring
  rw [hprod, Real.logb_inv, Real.logb_self_eq_one hc1]

/-- The lower regime threshold is strictly less than `-1 / 2`. -/
theorem randicLowerThreshold_lt_neg_half {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicLowerThreshold δ Δ < -1 / 2 := by
  have hc1 : 1 < Δ / δ := (one_lt_div hδ).mpr hδΔ
  have hc0 : 0 < Δ / δ := zero_lt_one.trans hc1
  rw [randicLowerThreshold_def, Real.logb_lt_iff_lt_rpow hc1 (by positivity)]
  set s : ℝ := (Δ / δ) ^ (1 / 2 : ℝ)
  have hs1 : 1 < s := Real.one_lt_rpow hc1 (by norm_num)
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsq : s * s = Δ / δ := by
    dsimp [s]
    rw [← Real.rpow_add hc0]
    norm_num
  have hrpow : (Δ / δ) ^ (-1 / 2 : ℝ) = s⁻¹ := by
    have hneg : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [hneg, Real.rpow_neg hc0.le]
  rw [hrpow, ← hsq, inv_eq_one_div, div_lt_div_iff₀ (by positivity) hs0]
  have hpos : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs1.ne')
  linarith

/-- The upper regime threshold is strictly greater than `-1 / 2`. -/
theorem neg_half_lt_randicUpperThreshold {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ < Δ) :
    -1 / 2 < randicUpperThreshold δ Δ := by
  linarith [randicLowerThreshold_lt_neg_half hδ hδΔ,
    randicLowerThreshold_add_randicUpperThreshold hδ hδΔ]

/-- The upper regime threshold is strictly negative for `0 < δ < Δ`. -/
theorem randicUpperThreshold_lt_zero {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicUpperThreshold δ Δ < 0 := by
  have hc1 : 1 < Δ / δ := (one_lt_div hδ).mpr hδΔ
  rw [randicUpperThreshold_def, Real.logb_neg_iff hc1 (by positivity), div_lt_one (by positivity)]
  linarith

/-- The lower regime threshold is strictly greater than `-1`. -/
theorem neg_one_lt_randicLowerThreshold {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ < Δ) :
    -1 < randicLowerThreshold δ Δ := by
  linarith [randicUpperThreshold_lt_zero hδ hδΔ,
    randicLowerThreshold_add_randicUpperThreshold hδ hδΔ]

/-- The lower regime threshold is strictly less than the upper regime threshold. -/
theorem randicLowerThreshold_lt_randicUpperThreshold {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicLowerThreshold δ Δ < randicUpperThreshold δ Δ :=
  (randicLowerThreshold_lt_neg_half hδ hδΔ).trans (neg_half_lt_randicUpperThreshold hδ hδΔ)

private lemma randicInvKernel_delta_Delta_div_self_Delta (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ Δ / randicInvKernel α Δ Δ =
      ((1 + Δ / δ) / 2) * (Δ / δ) ^ α := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hc0 : 0 < Δ / δ := div_pos hΔ hδ
  rw [randicInvKernel_def, randicInvKernel_self α hΔ, Real.mul_rpow hδ.le hΔ.le]
  have hpow2 : Δ ^ (1 + 2 * α) = Δ ^ α * Δ ^ (1 + α) := by
    rw [← Real.rpow_add hΔ]
    congr 1
    ring
  have hdiv : (Δ / δ) ^ (1 + α) = Δ ^ (1 + α) / δ ^ (1 + α) :=
    Real.div_rpow hΔ.le hδ.le _
  have hc1 : (Δ / δ) ^ (1 + α) = (Δ / δ) * (Δ / δ) ^ α := by
    rw [Real.rpow_add hc0, Real.rpow_one]
  have hmul : Δ * Δ ^ α = Δ ^ (1 + α) := by
    calc
      Δ * Δ ^ α = Δ ^ (1 : ℝ) * Δ ^ α := by rw [Real.rpow_one]
      _ = Δ ^ (1 + α) := (Real.rpow_add hΔ 1 α).symm
  have hr1 : δ ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  have hr2 : Δ ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
  have hr3 : Δ ^ α ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
  rw [hpow2]
  calc
    (δ + Δ) / (δ ^ (1 + α) * Δ ^ (1 + α)) / (2 / (Δ ^ α * Δ ^ (1 + α)))
        = ((δ + Δ) / (2 * Δ)) * ((Δ ^ (1 + α) / δ ^ (1 + α)) * ((Δ * Δ ^ α) / Δ ^ (1 + α))) := by
          field_simp
    _ = ((δ + Δ) / (2 * Δ)) * ((Δ / δ) ^ (1 + α) * 1) := by
          rw [← hdiv, hmul, div_self hr2]
    _ = ((1 + Δ / δ) / (2 * (Δ / δ))) * ((Δ / δ) * (Δ / δ) ^ α) := by
          rw [mul_one, hc1]
          congr 1
          field_simp [hδ.ne']
    _ = ((1 + Δ / δ) / 2) * (Δ / δ) ^ α := by
          field_simp [hc0.ne']

private lemma randicInvKernel_self_delta_div_delta_Delta (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ δ / randicInvKernel α δ Δ =
      ((2 * (Δ / δ)) / (1 + Δ / δ)) * (Δ / δ) ^ α := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hc0 : 0 < Δ / δ := div_pos hΔ hδ
  rw [randicInvKernel_self α hδ, randicInvKernel_def, Real.mul_rpow hδ.le hΔ.le]
  have hpow2 : δ ^ (1 + 2 * α) = δ ^ α * δ ^ (1 + α) := by
    rw [← Real.rpow_add hδ]
    congr 1
    ring
  have hdiv : (Δ / δ) ^ (1 + α) = Δ ^ (1 + α) / δ ^ (1 + α) :=
    Real.div_rpow hΔ.le hδ.le _
  have hc1 : (Δ / δ) ^ (1 + α) = (Δ / δ) * (Δ / δ) ^ α := by
    rw [Real.rpow_add hc0, Real.rpow_one]
  have hmul : δ * δ ^ α = δ ^ (1 + α) := by
    calc
      δ * δ ^ α = δ ^ (1 : ℝ) * δ ^ α := by rw [Real.rpow_one]
      _ = δ ^ (1 + α) := (Real.rpow_add hδ 1 α).symm
  have hr1 : δ ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  have hr2 : δ ^ α ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  have hsum : δ + Δ ≠ 0 := by positivity
  rw [hpow2]
  calc
    (2 / (δ ^ α * δ ^ (1 + α))) / ((δ + Δ) / (δ ^ (1 + α) * Δ ^ (1 + α)))
        = (2 * δ / (δ + Δ)) * ((Δ ^ (1 + α) / δ ^ (1 + α)) * (δ ^ (1 + α) / (δ * δ ^ α))) := by
          field_simp
    _ = (2 * δ / (δ + Δ)) * ((Δ / δ) ^ (1 + α) * 1) := by
          rw [← hdiv, hmul, div_self hr1]
    _ = (2 / (1 + Δ / δ)) * ((Δ / δ) * (Δ / δ) ^ α) := by
          rw [mul_one, hc1]
          congr 1
          field_simp [hδ.ne']
    _ = ((2 * (Δ / δ)) / (1 + Δ / δ)) * (Δ / δ) ^ α := by ring

/-- Pairwise comparison `randicInvKernel α Δ Δ < randicInvKernel α δ Δ` iff
`randicLowerThreshold δ Δ < α`. -/
theorem randicInvKernel_self_Delta_lt_delta_Delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α Δ Δ < randicInvKernel α δ Δ ↔ randicLowerThreshold δ Δ < α := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hc1 : 1 < Δ / δ := (one_lt_div hδ).mpr hδΔ
  have hgpos : 0 < randicInvKernel α Δ Δ := randicInvKernel_pos α hΔ hΔ
  rw [← one_lt_div hgpos, randicInvKernel_delta_Delta_div_self_Delta α hδ hδΔ,
    randicLowerThreshold_def, Real.logb_lt_iff_lt_rpow hc1 (by positivity)]
  rw [← div_lt_iff₀' (by positivity), one_div, inv_div]

/-- Pairwise comparison `randicInvKernel α Δ Δ ≤ randicInvKernel α δ Δ` iff
`randicLowerThreshold δ Δ ≤ α`. -/
theorem randicInvKernel_self_Delta_le_delta_Delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α Δ Δ ≤ randicInvKernel α δ Δ ↔ randicLowerThreshold δ Δ ≤ α := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hc1 : 1 < Δ / δ := (one_lt_div hδ).mpr hδΔ
  have hgpos : 0 < randicInvKernel α Δ Δ := randicInvKernel_pos α hΔ hΔ
  rw [← one_le_div hgpos, randicInvKernel_delta_Delta_div_self_Delta α hδ hδΔ,
    randicLowerThreshold_def, Real.logb_le_iff_le_rpow hc1 (by positivity)]
  rw [← div_le_iff₀' (by positivity), one_div, inv_div]

/-- Pairwise comparison `randicInvKernel α δ Δ ≤ randicInvKernel α Δ Δ` iff
`α ≤ randicLowerThreshold δ Δ`. -/
theorem randicInvKernel_delta_Delta_le_self_Delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ Δ ≤ randicInvKernel α Δ Δ ↔ α ≤ randicLowerThreshold δ Δ := by
  rw [← not_lt, ← not_lt, randicInvKernel_self_Delta_lt_delta_Delta_iff α hδ hδΔ]

/-- Pairwise comparison `randicInvKernel α δ Δ < randicInvKernel α Δ Δ` iff
`α < randicLowerThreshold δ Δ`. -/
theorem randicInvKernel_delta_Delta_lt_self_Delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ Δ < randicInvKernel α Δ Δ ↔ α < randicLowerThreshold δ Δ := by
  rw [← not_le, ← not_le, randicInvKernel_self_Delta_le_delta_Delta_iff α hδ hδΔ]

/-- Equality comparison `randicInvKernel α δ Δ = randicInvKernel α Δ Δ` iff
`α = randicLowerThreshold δ Δ`. -/
theorem randicInvKernel_delta_Delta_eq_self_Delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ Δ = randicInvKernel α Δ Δ ↔ α = randicLowerThreshold δ Δ := by
  rw [le_antisymm_iff, le_antisymm_iff,
    randicInvKernel_delta_Delta_le_self_Delta_iff α hδ hδΔ,
    randicInvKernel_self_Delta_le_delta_Delta_iff α hδ hδΔ, and_comm]

/-- Pairwise comparison `randicInvKernel α δ Δ < randicInvKernel α δ δ` iff
`randicUpperThreshold δ Δ < α`. -/
theorem randicInvKernel_delta_Delta_lt_self_delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ Δ < randicInvKernel α δ δ ↔ randicUpperThreshold δ Δ < α := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hc1 : 1 < Δ / δ := (one_lt_div hδ).mpr hδΔ
  have hgpos : 0 < randicInvKernel α δ Δ := randicInvKernel_pos α hδ hΔ
  rw [← one_lt_div hgpos, randicInvKernel_self_delta_div_delta_Delta α hδ hδΔ,
    randicUpperThreshold_def, Real.logb_lt_iff_lt_rpow hc1 (by positivity)]
  rw [← div_lt_iff₀' (by positivity), one_div, inv_div]

/-- Pairwise comparison `randicInvKernel α δ Δ ≤ randicInvKernel α δ δ` iff
`randicUpperThreshold δ Δ ≤ α`. -/
theorem randicInvKernel_delta_Delta_le_self_delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ Δ ≤ randicInvKernel α δ δ ↔ randicUpperThreshold δ Δ ≤ α := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hc1 : 1 < Δ / δ := (one_lt_div hδ).mpr hδΔ
  have hgpos : 0 < randicInvKernel α δ Δ := randicInvKernel_pos α hδ hΔ
  rw [← one_le_div hgpos, randicInvKernel_self_delta_div_delta_Delta α hδ hδΔ,
    randicUpperThreshold_def, Real.logb_le_iff_le_rpow hc1 (by positivity)]
  rw [← div_le_iff₀' (by positivity), one_div, inv_div]

/-- Pairwise comparison `randicInvKernel α δ δ ≤ randicInvKernel α δ Δ` iff
`α ≤ randicUpperThreshold δ Δ`. -/
theorem randicInvKernel_self_delta_le_delta_Delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ δ ≤ randicInvKernel α δ Δ ↔ α ≤ randicUpperThreshold δ Δ := by
  rw [← not_lt, ← not_lt, randicInvKernel_delta_Delta_lt_self_delta_iff α hδ hδΔ]

/-- Pairwise comparison `randicInvKernel α δ δ < randicInvKernel α δ Δ` iff
`α < randicUpperThreshold δ Δ`. -/
theorem randicInvKernel_self_delta_lt_delta_Delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ δ < randicInvKernel α δ Δ ↔ α < randicUpperThreshold δ Δ := by
  rw [← not_le, ← not_le, randicInvKernel_delta_Delta_le_self_delta_iff α hδ hδΔ]

/-- Equality comparison `randicInvKernel α δ Δ = randicInvKernel α δ δ` iff
`α = randicUpperThreshold δ Δ`. -/
theorem randicInvKernel_delta_Delta_eq_self_delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ Δ = randicInvKernel α δ δ ↔ α = randicUpperThreshold δ Δ := by
  rw [le_antisymm_iff, le_antisymm_iff,
    randicInvKernel_delta_Delta_le_self_delta_iff α hδ hδΔ,
    randicInvKernel_self_delta_le_delta_Delta_iff α hδ hδΔ, and_comm]

/-- Pairwise diagonal comparison `randicInvKernel α δ δ < randicInvKernel α Δ Δ` iff
`α < -1 / 2`. -/
theorem randicInvKernel_self_delta_lt_self_Delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ δ < randicInvKernel α Δ Δ ↔ α < -1 / 2 := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hc1 : 1 < Δ / δ := (one_lt_div hδ).mpr hδΔ
  rw [randicInvKernel_self α hδ, randicInvKernel_self α hΔ,
    div_lt_div_iff₀ (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hΔ _),
    mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),
    ← div_lt_one (Real.rpow_pos_of_pos hδ _), ← Real.div_rpow hΔ.le hδ.le,
    Real.rpow_lt_one_iff_of_pos (zero_lt_one.trans hc1)]
  constructor
  · rintro (⟨_, h⟩ | ⟨hc, _⟩)
    · linarith
    · exact absurd hc hc1.not_gt
  · intro hα
    exact Or.inl ⟨hc1, by linarith⟩

/-- Pairwise diagonal comparison `randicInvKernel α Δ Δ < randicInvKernel α δ δ` iff
`-1 / 2 < α`. -/
theorem randicInvKernel_self_Delta_lt_self_delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α Δ Δ < randicInvKernel α δ δ ↔ -1 / 2 < α := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hc1 : 1 < Δ / δ := (one_lt_div hδ).mpr hδΔ
  rw [randicInvKernel_self α hΔ, randicInvKernel_self α hδ,
    div_lt_div_iff₀ (Real.rpow_pos_of_pos hΔ _) (Real.rpow_pos_of_pos hδ _),
    mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),
    ← one_lt_div (Real.rpow_pos_of_pos hδ _), ← Real.div_rpow hΔ.le hδ.le,
    Real.one_lt_rpow_iff_of_pos (zero_lt_one.trans hc1)]
  constructor
  · rintro (⟨_, h⟩ | ⟨hc, _⟩)
    · linarith
    · exact absurd hc hc1.not_gt
  · intro hα
    exact Or.inl ⟨hc1, by linarith⟩

/-- Pairwise diagonal comparison `randicInvKernel α δ δ ≤ randicInvKernel α Δ Δ` iff
`α ≤ -1 / 2`. -/
theorem randicInvKernel_self_delta_le_self_Delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ δ ≤ randicInvKernel α Δ Δ ↔ α ≤ -1 / 2 := by
  rw [← not_lt, ← not_lt, randicInvKernel_self_Delta_lt_self_delta_iff α hδ hδΔ]

/-- Pairwise diagonal comparison `randicInvKernel α Δ Δ ≤ randicInvKernel α δ δ` iff
`-1 / 2 ≤ α`. -/
theorem randicInvKernel_self_Delta_le_self_delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α Δ Δ ≤ randicInvKernel α δ δ ↔ -1 / 2 ≤ α := by
  rw [← not_lt, ← not_lt, randicInvKernel_self_delta_lt_self_Delta_iff α hδ hδΔ]

/-- Equality comparison `randicInvKernel α δ δ = randicInvKernel α Δ Δ` iff `α = -1 / 2`. -/
theorem randicInvKernel_self_delta_eq_self_Delta_iff (α : ℝ) {δ Δ : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) :
    randicInvKernel α δ δ = randicInvKernel α Δ Δ ↔ α = -1 / 2 := by
  rw [le_antisymm_iff, le_antisymm_iff,
    randicInvKernel_self_delta_le_self_Delta_iff α hδ hδΔ,
    randicInvKernel_self_Delta_le_self_delta_iff α hδ hδΔ]

/-! ### Derivative, monotonicity, and unimodality helpers -/

private lemma randicInvKernel_eq_mul_add (α : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    randicInvKernel α x y =
      y ^ (-(1 + α)) * (x ^ (-α) + y * x ^ (-(1 + α))) := by
  have hx1 : x ^ (-α) = x * x ^ (-(1 + α)) := by
    calc
      x ^ (-α) = x ^ (1 + -(1 + α)) := by ring_nf
      _ = x ^ (1 : ℝ) * x ^ (-(1 + α)) := Real.rpow_add hx 1 (-(1 + α))
      _ = x * x ^ (-(1 + α)) := by rw [Real.rpow_one]
  rw [hx1, randicInvKernel_def, Real.mul_rpow hx.le hy.le, Real.rpow_neg hy.le,
    Real.rpow_neg hx.le]
  have hxne : x ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hyne : y ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  field_simp

private lemma hasDerivAt_randicInvKernel_left (α : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t ↦ randicInvKernel α t y)
      ((-α * x - (1 + α) * y) / (x ^ (2 + α) * y ^ (1 + α))) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * x ^ (-α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ y * t ^ (-(1 + α)))
      (y * (-(1 + α) * x ^ (-(1 + α) - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul y
  have hd : HasDerivAt (fun t : ℝ ↦ y ^ (-(1 + α)) * (t ^ (-α) + y * t ^ (-(1 + α))))
      (y ^ (-(1 + α)) * (-α * x ^ (-α - 1) + y * (-(1 + α) * x ^ (-(1 + α) - 1)))) x :=
    (hd1.add hd2).const_mul _
  have hev : (fun t ↦ y ^ (-(1 + α)) * (t ^ (-α) + y * t ^ (-(1 + α)))) =ᶠ[nhds x]
      (fun t ↦ randicInvKernel α t y) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact (randicInvKernel_eq_mul_add α ht hy).symm
  have hd' := hd.congr_of_eventuallyEq hev.symm
  convert hd' using 1
  have hx_eq1 : x ^ (-α - 1) = x * x ^ (-(2 + α)) := by
    calc
      x ^ (-α - 1) = x ^ (1 + -(2 + α)) := by ring_nf
      _ = x ^ (1 : ℝ) * x ^ (-(2 + α)) := Real.rpow_add hx 1 (-(2 + α))
      _ = x * x ^ (-(2 + α)) := by rw [Real.rpow_one]
  have hx_eq2 : x ^ (-(1 + α) - 1) = x ^ (-(2 + α)) := by
    congr 1
    ring
  rw [hx_eq1, hx_eq2, Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  have hxne : x ^ (2 + α) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hyne : y ^ (1 + α) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  field_simp
  ring

private lemma continuousOn_randicInvKernel_left (α : ℝ) {y : ℝ} (hy : 0 < y)
    {D : Set ℝ} (hD : D ⊆ Set.Ioi 0) :
    ContinuousOn (fun t ↦ randicInvKernel α t y) D :=
  fun _ ht ↦ (hasDerivAt_randicInvKernel_left α (hD ht) hy).continuousAt.continuousWithinAt

private lemma strictMonoOn_randicInvKernel_left_of_le_neg_one {α y : ℝ}
    (hα : α ≤ -1) (hy : 0 < y) :
    StrictMonoOn (fun t ↦ randicInvKernel α t y) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuousOn_randicInvKernel_left α hy Set.Subset.rfl) fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  change 0 < t at ht
  rw [(hasDerivAt_randicInvKernel_left α ht hy).deriv]
  refine div_pos ?_ (mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hy _))
  have h1 : 0 < (-α) * t + (-(1 + α)) * y :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) ht) (mul_nonneg (by linarith) hy.le)
  linarith

private lemma strictAntiOn_randicInvKernel_left_of_nonneg {α y : ℝ}
    (hα : 0 ≤ α) (hy : 0 < y) :
    StrictAntiOn (fun t ↦ randicInvKernel α t y) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (continuousOn_randicInvKernel_left α hy Set.Subset.rfl) fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  change 0 < t at ht
  rw [(hasDerivAt_randicInvKernel_left α ht hy).deriv]
  refine div_neg_of_neg_of_pos ?_ (mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hy _))
  have h1 : 0 < α * t + (1 + α) * y :=
    add_pos_of_nonneg_of_pos (mul_nonneg hα ht.le) (mul_pos (by linarith) hy)
  linarith

private lemma strictMonoOn_randicInvKernel_right_of_lt_neg_half {α x : ℝ}
    (hα : α < -1 / 2) (hx : 0 < x) :
    StrictMonoOn (fun t ↦ randicInvKernel α x t) (Set.Ici x) := by
  have hcomm : (fun t ↦ randicInvKernel α x t) = (fun t ↦ randicInvKernel α t x) := by
    ext t
    exact randicInvKernel_comm α x t
  rw [hcomm]
  refine strictMonoOn_of_deriv_pos (convex_Ici x)
    (continuousOn_randicInvKernel_left α hx (fun _ ht ↦ hx.trans_le ht)) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht0 : 0 < t := hx.trans ht
  rw [(hasDerivAt_randicInvKernel_left α ht0 hx).deriv]
  refine div_pos ?_ (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos hx _))
  have h1 : 0 < -α * (t - x) + (-1 - 2 * α) * x := by
    have ha : 0 < -α := by linarith
    have hb : 0 < -1 - 2 * α := by linarith
    have htx : 0 < t - x := sub_pos.mpr ht
    positivity
  linarith

private lemma strictAntiOn_randicInvKernel_left_of_neg_half_lt {α y : ℝ}
    (hα : -1 / 2 < α) (hy : 0 < y) :
    StrictAntiOn (fun t ↦ randicInvKernel α t y) (Set.Ioc 0 y) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 y)
    (continuousOn_randicInvKernel_left α hy (fun _ ht ↦ ht.1)) fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  rw [(hasDerivAt_randicInvKernel_left α ht.1 hy).deriv]
  refine div_neg_of_neg_of_pos ?_
    (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos hy _))
  by_cases hα0 : α ≤ 0
  · have hmul : -α * t ≤ -α * y := mul_le_mul_of_nonneg_left ht.2.le (by linarith)
    have hypos : 0 < (1 + 2 * α) * y := mul_pos (by linarith) hy
    linarith
  · have hαpos : 0 < α := lt_of_not_ge hα0
    have h1 : 0 < α * t + (1 + α) * y :=
      add_pos (mul_pos hαpos ht.1) (mul_pos (by linarith) hy)
    linarith

private lemma strictMonoOn_randicInvKernel_self_of_lt_neg_half {α : ℝ} (hα : α < -1 / 2) :
    StrictMonoOn (fun t ↦ randicInvKernel α t t) (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  change 0 < a at ha
  change 0 < b at hb
  rw [randicInvKernel_self α ha, randicInvKernel_self α hb]
  have hexp : 1 + 2 * α < 0 := by linarith
  have hr : b ^ (1 + 2 * α) < a ^ (1 + 2 * α) := Real.rpow_lt_rpow_of_neg ha hab hexp
  exact div_lt_div_of_pos_left (by norm_num) (Real.rpow_pos_of_pos hb _) hr

private lemma strictAntiOn_randicInvKernel_self_of_neg_half_lt {α : ℝ} (hα : -1 / 2 < α) :
    StrictAntiOn (fun t ↦ randicInvKernel α t t) (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  change 0 < a at ha
  change 0 < b at hb
  rw [randicInvKernel_self α ha, randicInvKernel_self α hb]
  have hexp : 0 < 1 + 2 * α := by linarith
  have hr : a ^ (1 + 2 * α) < b ^ (1 + 2 * α) := Real.rpow_lt_rpow ha.le hab hexp
  exact div_lt_div_of_pos_left (by norm_num) (Real.rpow_pos_of_pos ha _) hr

private lemma randicInvKernel_left_strictAntiOn_Ioc {α y : ℝ}
    (hα0 : α < 0) (hy : 0 < y) :
    StrictAntiOn (fun t ↦ randicInvKernel α t y) (Set.Ioc 0 ((1 + α) / (-α) * y)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 _)
    (continuousOn_randicInvKernel_left α hy (fun _ ht ↦ ht.1)) fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  rw [(hasDerivAt_randicInvKernel_left α ht.1 hy).deriv]
  refine div_neg_of_neg_of_pos ?_
    (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos hy _))
  have ha : 0 < -α := by linarith
  have hmul : -α * t < -α * ((1 + α) / (-α) * y) := mul_lt_mul_of_pos_left ht.2 ha
  have hcalc : -α * ((1 + α) / (-α) * y) = (1 + α) * y := by
    rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']
  linarith

private lemma randicInvKernel_left_strictMonoOn_Ici {α y : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) (hy : 0 < y) :
    StrictMonoOn (fun t ↦ randicInvKernel α t y) (Set.Ici ((1 + α) / (-α) * y)) := by
  have ha : 0 < -α := by linarith
  have hb : 0 < 1 + α := by linarith
  have hc0 : 0 < (1 + α) / (-α) * y := by positivity
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuousOn_randicInvKernel_left α hy (fun _ ht ↦ hc0.trans_le ht)) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht0 : 0 < t := hc0.trans ht
  rw [(hasDerivAt_randicInvKernel_left α ht0 hy).deriv]
  refine div_pos ?_ (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos hy _))
  have hmul : -α * ((1 + α) / (-α) * y) < -α * t := mul_lt_mul_of_pos_left ht ha
  have hcalc : -α * ((1 + α) / (-α) * y) = (1 + α) * y := by
    rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']
  linarith

private lemma unimodal_lt_max_endpoints {f : ℝ → ℝ} {c a b x : ℝ} (ha : 0 < a)
    (hanti : StrictAntiOn f (Set.Ioc 0 c)) (hmono : StrictMonoOn f (Set.Ici c))
    (hax : a < x) (hxb : x < b) :
    f x < max (f a) (f b) := by
  by_cases hxc : x ≤ c
  · exact (hanti ⟨ha, hax.le.trans hxc⟩ ⟨ha.trans hax, hxc⟩ hax).trans_le (le_max_left _ _)
  · have hcx : c ≤ x := le_of_not_ge hxc
    exact (hmono hcx (hcx.trans hxb.le) hxb).trans_le (le_max_right _ _)

private lemma unimodal_le_max_endpoints {f : ℝ → ℝ} {c a b x : ℝ} (ha : 0 < a)
    (hanti : StrictAntiOn f (Set.Ioc 0 c)) (hmono : StrictMonoOn f (Set.Ici c))
    (hax : a ≤ x) (hxb : x ≤ b) :
    f x ≤ max (f a) (f b) := by
  rcases hax.eq_or_lt with rfl | hax'
  · exact le_max_left _ _
  rcases hxb.eq_or_lt with rfl | hxb'
  · exact le_max_right _ _
  exact (unimodal_lt_max_endpoints ha hanti hmono hax' hxb').le

private lemma randicInvKernel_lt_max_left {α a b x y : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) (ha : 0 < a) (hy : 0 < y)
    (hax : a < x) (hxb : x < b) :
    randicInvKernel α x y < max (randicInvKernel α a y) (randicInvKernel α b y) :=
  unimodal_lt_max_endpoints ha (randicInvKernel_left_strictAntiOn_Ioc hα0 hy)
    (randicInvKernel_left_strictMonoOn_Ici hα1 hα0 hy) hax hxb

private lemma randicInvKernel_le_max_left {α a b x y : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) (ha : 0 < a) (hy : 0 < y)
    (hax : a ≤ x) (hxb : x ≤ b) :
    randicInvKernel α x y ≤ max (randicInvKernel α a y) (randicInvKernel α b y) :=
  unimodal_le_max_endpoints ha (randicInvKernel_left_strictAntiOn_Ioc hα0 hy)
    (randicInvKernel_left_strictMonoOn_Ici hα1 hα0 hy) hax hxb

private lemma randicInvKernel_lt_max_right {α x a b y : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) (hx : 0 < x) (ha : 0 < a)
    (hay : a < y) (hyb : y < b) :
    randicInvKernel α x y < max (randicInvKernel α x a) (randicInvKernel α x b) := by
  rw [randicInvKernel_comm α x y, randicInvKernel_comm α x a, randicInvKernel_comm α x b]
  exact randicInvKernel_lt_max_left hα1 hα0 ha hx hay hyb

private lemma randicInvKernel_le_max_right {α x a b y : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) (hx : 0 < x) (ha : 0 < a)
    (hay : a ≤ y) (hyb : y ≤ b) :
    randicInvKernel α x y ≤ max (randicInvKernel α x a) (randicInvKernel α x b) := by
  rw [randicInvKernel_comm α x y, randicInvKernel_comm α x a, randicInvKernel_comm α x b]
  exact randicInvKernel_le_max_left hα1 hα0 ha hx hay hyb

private lemma randicInvKernel_le_max_three {α δ Δ x y : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) (hδ : 0 < δ) (hδΔ : δ < Δ)
    (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicInvKernel α x y ≤
      max (randicInvKernel α δ δ) (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ)) := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hy0 : 0 < y := hδ.trans_le (hx.trans hxy)
  have h1 := randicInvKernel_le_max_left hα1 hα0 hδ hy0 hx (hxy.trans hy)
  have h2 := randicInvKernel_le_max_right hα1 hα0 hδ hδ (hx.trans hxy) hy
  have h3 := randicInvKernel_le_max_right hα1 hα0 hΔ hδ (hx.trans hxy) hy
  rw [randicInvKernel_comm α Δ δ] at h3
  exact h1.trans (max_le (h2.trans (max_le (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)))) (h3.trans (le_max_right _ _)))

private lemma randicInvKernel_eq_max_three_imp {α δ Δ x y : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) (hδ : 0 < δ) (hδΔ : δ < Δ)
    (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ)
    (heq : randicInvKernel α x y =
      max (randicInvKernel α δ δ) (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ))) :
    (x = δ ∧ y = δ) ∨ (x = δ ∧ y = Δ) ∨ (x = Δ ∧ y = Δ) := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hy0 : 0 < y := hδ.trans_le (hx.trans hxy)
  have hxΔ : x ≤ Δ := hxy.trans hy
  have hyδ : δ ≤ y := hx.trans hxy
  have h2 := randicInvKernel_le_max_right hα1 hα0 hδ hδ hyδ hy
  have h3 := randicInvKernel_le_max_right hα1 hα0 hΔ hδ hyδ hy
  rw [randicInvKernel_comm α Δ δ] at h3
  have hx_end : x = δ ∨ x = Δ := by
    by_contra hnot
    rw [not_or] at hnot
    have hlt := randicInvKernel_lt_max_left hα1 hα0 hδ hy0 (hx.lt_of_ne' hnot.1)
      (hxΔ.lt_of_ne hnot.2)
    have hmax : max (randicInvKernel α δ y) (randicInvKernel α Δ y) ≤
        max (randicInvKernel α δ δ) (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ)) :=
      max_le (h2.trans (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))))
        (h3.trans (le_max_right _ _))
    linarith
  have hy_end : y = δ ∨ y = Δ := by
    by_contra hnot
    rw [not_or] at hnot
    have hlt1 := (randicInvKernel_lt_max_right hα1 hα0 hδ hδ (hyδ.lt_of_ne' hnot.1)
      (hy.lt_of_ne hnot.2)).trans_le (max_le (le_max_left _ _)
        ((le_max_left _ (randicInvKernel α Δ Δ)).trans (le_max_right _ _)))
    have hlt2 := randicInvKernel_lt_max_right hα1 hα0 hΔ hδ (hyδ.lt_of_ne' hnot.1)
      (hy.lt_of_ne hnot.2)
    rw [randicInvKernel_comm α Δ δ] at hlt2
    have hlt2' := hlt2.trans_le (le_max_right (randicInvKernel α δ δ) _)
    have h1 := randicInvKernel_le_max_left hα1 hα0 hδ hy0 hx hxΔ
    have hlt : randicInvKernel α x y <
        max (randicInvKernel α δ δ) (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ)) :=
      h1.trans_lt (max_lt hlt1 hlt2')
    linarith
  rcases hx_end with rfl | rfl <;> rcases hy_end with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact absurd hxy hδΔ.not_ge
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma randicInvKernel_le_self_Delta_of_le_neg_one {α x y Δ : ℝ}
    (hα : α ≤ -1) (hx0 : 0 < x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicInvKernel α x y ≤ randicInvKernel α Δ Δ ∧
      (randicInvKernel α x y = randicInvKernel α Δ Δ → x = Δ ∧ y = Δ) := by
  have hy0 : 0 < y := hx0.trans_le hxy
  have hΔ : 0 < Δ := hy0.trans_le hy
  have hm1 := strictMonoOn_randicInvKernel_left_of_le_neg_one hα hy0
  have hm2 := strictMonoOn_randicInvKernel_self_of_lt_neg_half (α := α) (by linarith)
  have hle1 : randicInvKernel α x y ≤ randicInvKernel α y y := hm1.monotoneOn hx0 hy0 hxy
  have hle2 : randicInvKernel α y y ≤ randicInvKernel α Δ Δ := hm2.monotoneOn hy0 hΔ hy
  refine ⟨hle1.trans hle2, fun heq ↦ ?_⟩
  have hxeq : x = y := by
    by_contra hne
    have hlt := hm1 hx0 hy0 (hxy.lt_of_ne hne)
    linarith
  have hyeq : y = Δ := by
    by_contra hne
    have hlt := hm2 hy0 hΔ (hy.lt_of_ne hne)
    linarith
  exact ⟨hxeq.trans hyeq, hyeq⟩

private lemma randicInvKernel_le_self_delta_of_nonneg {α δ x y : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ) (hx : δ ≤ x) (hxy : x ≤ y) :
    randicInvKernel α x y ≤ randicInvKernel α δ δ ∧
      (randicInvKernel α x y = randicInvKernel α δ δ → x = δ ∧ y = δ) := by
  have hx0 : 0 < x := hδ.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hm2 := strictAntiOn_randicInvKernel_self_of_neg_half_lt (α := α) (by linarith)
  have hm_x := strictAntiOn_randicInvKernel_left_of_nonneg hα hx0
  have hle1 : randicInvKernel α x y ≤ randicInvKernel α x x := by
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    · rw [randicInvKernel_comm α x y]
      exact (hm_x hx0 hy0 hlt).le
  have hle2 : randicInvKernel α x x ≤ randicInvKernel α δ δ := hm2.antitoneOn hδ hx0 hx
  refine ⟨hle1.trans hle2, fun heq ↦ ?_⟩
  have hxeq : x = δ := by
    by_contra hne
    have hlt := hm2 hδ hx0 (hx.lt_of_ne' hne)
    linarith
  have hyeq : x = y := by
    by_contra hne
    have hlt := hm_x hx0 hy0 (hxy.lt_of_ne hne)
    rw [randicInvKernel_comm α x y] at heq
    linarith
  exact ⟨hxeq, hyeq.symm.trans hxeq⟩

/-! ### Global optimization over `δ ≤ x ≤ y ≤ Δ` -/

/-- For `α ≤ randicLowerThreshold δ Δ`, the kernel is minimised at `(Δ, Δ)` on
`δ ≤ x ≤ y ≤ Δ`. -/
theorem randicKernel_self_Delta_le_of_le_lower {α δ Δ x y : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) (hα : α ≤ randicLowerThreshold δ Δ)
    (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicKernel α Δ Δ ≤ randicKernel α x y := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hx0 : 0 < x := hδ.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  rw [randicKernel_le_iff_randicInvKernel_le α hΔ hΔ hx0 hy0]
  by_cases hα1 : α ≤ -1
  · exact (randicInvKernel_le_self_Delta_of_le_neg_one hα1 hx0 hxy hy).1
  · push Not at hα1
    have hα_half : α < -1 / 2 := hα.trans_lt (randicLowerThreshold_lt_neg_half hδ hδΔ)
    have hα0 : α < 0 := by linarith
    have h1 : randicInvKernel α δ δ < randicInvKernel α Δ Δ :=
      (randicInvKernel_self_delta_lt_self_Delta_iff α hδ hδΔ).mpr hα_half
    have h2 : randicInvKernel α δ Δ ≤ randicInvKernel α Δ Δ :=
      (randicInvKernel_delta_Delta_le_self_Delta_iff α hδ hδΔ).mpr hα
    have hmax : max (randicInvKernel α δ δ)
        (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ)) = randicInvKernel α Δ Δ :=
      max_eq_right_of_lt (lt_of_lt_of_le h1 (le_max_right _ _)) |>.trans (max_eq_right h2)
    exact (randicInvKernel_le_max_three hα1 hα0 hδ hδΔ hx hxy hy).trans_eq hmax

/-- When `α < randicLowerThreshold δ Δ`, equality in `randicKernel α Δ Δ ≤ randicKernel α x y`
holds iff `(x, y) = (Δ, Δ)`. -/
theorem randicKernel_eq_self_Delta_iff_of_lt_lower {α δ Δ x y : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) (hα : α < randicLowerThreshold δ Δ)
    (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicKernel α x y = randicKernel α Δ Δ ↔ x = Δ ∧ y = Δ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [randicKernel_eq_iff_randicInvKernel_eq] at heq
  have hx0 : 0 < x := hδ.trans_le hx
  by_cases hα1 : α ≤ -1
  · exact (randicInvKernel_le_self_Delta_of_le_neg_one hα1 hx0 hxy hy).2 heq
  · push Not at hα1
    have hα_half : α < -1 / 2 := hα.trans (randicLowerThreshold_lt_neg_half hδ hδΔ)
    have hα0 : α < 0 := by linarith
    have h1 : randicInvKernel α δ δ < randicInvKernel α Δ Δ :=
      (randicInvKernel_self_delta_lt_self_Delta_iff α hδ hδΔ).mpr hα_half
    have h2 : randicInvKernel α δ Δ < randicInvKernel α Δ Δ :=
      (randicInvKernel_delta_Delta_lt_self_Delta_iff α hδ hδΔ).mpr hα
    have hmax : max (randicInvKernel α δ δ)
        (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ)) = randicInvKernel α Δ Δ := by
      rw [max_eq_right h2.le, max_eq_right h1.le]
    rcases randicInvKernel_eq_max_three_imp hα1 hα0 hδ hδΔ hx hxy hy (heq.trans hmax.symm) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd heq h1.ne
    · exact absurd heq h2.ne
    · exact ⟨rfl, rfl⟩

/-- When `α = randicLowerThreshold δ Δ`, equality in `randicKernel α Δ Δ ≤ randicKernel α x y`
holds iff `(x, y) = (δ, Δ)` or `(x, y) = (Δ, Δ)`. -/
theorem randicKernel_eq_self_Delta_iff_of_eq_lower {α δ Δ x y : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) (hα : α = randicLowerThreshold δ Δ)
    (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicKernel α x y = randicKernel α Δ Δ ↔ (x = δ ∧ y = Δ) ∨ (x = Δ ∧ y = Δ) := by
  have h2 : randicInvKernel α δ Δ = randicInvKernel α Δ Δ :=
    (randicInvKernel_delta_Delta_eq_self_Delta_iff α hδ hδΔ).mpr hα
  constructor
  · intro heq
    rw [randicKernel_eq_iff_randicInvKernel_eq] at heq
    have hα1 : -1 < α := hα ▸ neg_one_lt_randicLowerThreshold hδ hδΔ
    have hα_half : α < -1 / 2 := hα ▸ randicLowerThreshold_lt_neg_half hδ hδΔ
    have hα0 : α < 0 := by linarith
    have h1 : randicInvKernel α δ δ < randicInvKernel α Δ Δ :=
      (randicInvKernel_self_delta_lt_self_Delta_iff α hδ hδΔ).mpr hα_half
    have hmax : max (randicInvKernel α δ δ)
        (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ)) = randicInvKernel α Δ Δ := by
      rw [h2, max_self, max_eq_right h1.le]
    rcases randicInvKernel_eq_max_three_imp hα1 hα0 hδ hδΔ hx hxy hy (heq.trans hmax.symm) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd heq h1.ne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (randicKernel_eq_iff_randicInvKernel_eq _ _ _ _ _).mpr h2
    · rfl

/-- For `randicLowerThreshold δ Δ ≤ α ≤ randicUpperThreshold δ Δ`, the kernel is minimised at
`(δ, Δ)` on `δ ≤ x ≤ y ≤ Δ`. -/
theorem randicKernel_delta_Delta_le_of_between {α δ Δ x y : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ)
    (hα1 : randicLowerThreshold δ Δ ≤ α) (hα2 : α ≤ randicUpperThreshold δ Δ)
    (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicKernel α δ Δ ≤ randicKernel α x y := by
  have hΔ : 0 < Δ := hδ.trans hδΔ
  have hx0 : 0 < x := hδ.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  rw [randicKernel_le_iff_randicInvKernel_le α hδ hΔ hx0 hy0]
  have hα_neg1 : -1 < α := (neg_one_lt_randicLowerThreshold hδ hδΔ).trans_le hα1
  have hα0 : α < 0 := hα2.trans_lt (randicUpperThreshold_lt_zero hδ hδΔ)
  have h1 : randicInvKernel α Δ Δ ≤ randicInvKernel α δ Δ :=
    (randicInvKernel_self_Delta_le_delta_Delta_iff α hδ hδΔ).mpr hα1
  have h2 : randicInvKernel α δ δ ≤ randicInvKernel α δ Δ :=
    (randicInvKernel_self_delta_le_delta_Delta_iff α hδ hδΔ).mpr hα2
  have hmax : max (randicInvKernel α δ δ)
      (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ)) = randicInvKernel α δ Δ := by
    rw [max_eq_left h1, max_eq_right h2]
  exact (randicInvKernel_le_max_three hα_neg1 hα0 hδ hδΔ hx hxy hy).trans_eq hmax

/-- When `randicLowerThreshold δ Δ < α < randicUpperThreshold δ Δ`, equality in
`randicKernel α δ Δ ≤ randicKernel α x y` holds iff `(x, y) = (δ, Δ)`. -/
theorem randicKernel_eq_delta_Delta_iff_of_between {α δ Δ x y : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ)
    (hα1 : randicLowerThreshold δ Δ < α) (hα2 : α < randicUpperThreshold δ Δ)
    (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicKernel α x y = randicKernel α δ Δ ↔ x = δ ∧ y = Δ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [randicKernel_eq_iff_randicInvKernel_eq] at heq
  have hα_neg1 : -1 < α := (neg_one_lt_randicLowerThreshold hδ hδΔ).trans hα1
  have hα0 : α < 0 := hα2.trans (randicUpperThreshold_lt_zero hδ hδΔ)
  have h1 : randicInvKernel α Δ Δ < randicInvKernel α δ Δ :=
    (randicInvKernel_self_Delta_lt_delta_Delta_iff α hδ hδΔ).mpr hα1
  have h2 : randicInvKernel α δ δ < randicInvKernel α δ Δ :=
    (randicInvKernel_self_delta_lt_delta_Delta_iff α hδ hδΔ).mpr hα2
  have hmax : max (randicInvKernel α δ δ)
      (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ)) = randicInvKernel α δ Δ := by
    rw [max_eq_left h1.le, max_eq_right h2.le]
  rcases randicInvKernel_eq_max_three_imp hα_neg1 hα0 hδ hδΔ hx hxy hy (heq.trans hmax.symm) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd heq h2.ne
  · exact ⟨rfl, rfl⟩
  · exact absurd heq h1.ne

/-- For `randicUpperThreshold δ Δ ≤ α`, the kernel is minimised at `(δ, δ)` on
`δ ≤ x ≤ y ≤ Δ`. -/
theorem randicKernel_self_delta_le_of_upper_le {α δ Δ x y : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) (hα : randicUpperThreshold δ Δ ≤ α)
    (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicKernel α δ δ ≤ randicKernel α x y := by
  have hx0 : 0 < x := hδ.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  rw [randicKernel_le_iff_randicInvKernel_le α hδ hδ hx0 hy0]
  by_cases hα0 : 0 ≤ α
  · exact (randicInvKernel_le_self_delta_of_nonneg hα0 hδ hx hxy).1
  · push Not at hα0
    have hα_half : -1 / 2 < α := (neg_half_lt_randicUpperThreshold hδ hδΔ).trans_le hα
    have hα1 : -1 < α := by linarith
    have h1 : randicInvKernel α Δ Δ < randicInvKernel α δ δ :=
      (randicInvKernel_self_Delta_lt_self_delta_iff α hδ hδΔ).mpr hα_half
    have h2 : randicInvKernel α δ Δ ≤ randicInvKernel α δ δ :=
      (randicInvKernel_delta_Delta_le_self_delta_iff α hδ hδΔ).mpr hα
    have hmax : max (randicInvKernel α δ δ)
        (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ)) = randicInvKernel α δ δ :=
      max_eq_left (max_le h2 h1.le)
    exact (randicInvKernel_le_max_three hα1 hα0 hδ hδΔ hx hxy hy).trans_eq hmax

/-- When `randicUpperThreshold δ Δ < α`, equality in `randicKernel α δ δ ≤ randicKernel α x y`
holds iff `(x, y) = (δ, δ)`. -/
theorem randicKernel_eq_self_delta_iff_of_upper_lt {α δ Δ x y : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) (hα : randicUpperThreshold δ Δ < α)
    (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicKernel α x y = randicKernel α δ δ ↔ x = δ ∧ y = δ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [randicKernel_eq_iff_randicInvKernel_eq] at heq
  by_cases hα0 : 0 ≤ α
  · exact (randicInvKernel_le_self_delta_of_nonneg hα0 hδ hx hxy).2 heq
  · push Not at hα0
    have hα_half : -1 / 2 < α := (neg_half_lt_randicUpperThreshold hδ hδΔ).trans hα
    have hα1 : -1 < α := by linarith
    have h1 : randicInvKernel α Δ Δ < randicInvKernel α δ δ :=
      (randicInvKernel_self_Delta_lt_self_delta_iff α hδ hδΔ).mpr hα_half
    have h2 : randicInvKernel α δ Δ < randicInvKernel α δ δ :=
      (randicInvKernel_delta_Delta_lt_self_delta_iff α hδ hδΔ).mpr hα
    have hmax : max (randicInvKernel α δ δ)
        (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ)) = randicInvKernel α δ δ :=
      max_eq_left (max_le h2.le h1.le)
    rcases randicInvKernel_eq_max_three_imp hα1 hα0 hδ hδΔ hx hxy hy (heq.trans hmax.symm) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd heq h2.ne
    · exact absurd heq h1.ne

/-- When `α = randicUpperThreshold δ Δ`, equality in `randicKernel α δ δ ≤ randicKernel α x y`
holds iff `(x, y) = (δ, δ)` or `(x, y) = (δ, Δ)`. -/
theorem randicKernel_eq_self_delta_iff_of_eq_upper {α δ Δ x y : ℝ}
    (hδ : 0 < δ) (hδΔ : δ < Δ) (hα : α = randicUpperThreshold δ Δ)
    (hx : δ ≤ x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicKernel α x y = randicKernel α δ δ ↔ (x = δ ∧ y = δ) ∨ (x = δ ∧ y = Δ) := by
  have h2 : randicInvKernel α δ Δ = randicInvKernel α δ δ :=
    (randicInvKernel_delta_Delta_eq_self_delta_iff α hδ hδΔ).mpr hα
  constructor
  · intro heq
    rw [randicKernel_eq_iff_randicInvKernel_eq] at heq
    have hα_half : -1 / 2 < α := hα ▸ neg_half_lt_randicUpperThreshold hδ hδΔ
    have hα0 : α < 0 := hα ▸ randicUpperThreshold_lt_zero hδ hδΔ
    have hα1 : -1 < α := by linarith
    have h1 : randicInvKernel α Δ Δ < randicInvKernel α δ δ :=
      (randicInvKernel_self_Delta_lt_self_delta_iff α hδ hδΔ).mpr hα_half
    have hmax : max (randicInvKernel α δ δ)
        (max (randicInvKernel α δ Δ) (randicInvKernel α Δ Δ)) = randicInvKernel α δ δ :=
      max_eq_left (max_le h2.le h1.le)
    rcases randicInvKernel_eq_max_three_imp hα1 hα0 hδ hδΔ hx hxy hy (heq.trans hmax.symm) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd heq h1.ne
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (randicKernel_eq_iff_randicInvKernel_eq _ _ _ _ _).mpr h2

/-- For `α < -1 / 2`, the kernel is maximised at `(δ, δ)` on `0 < δ ≤ x ≤ y`. -/
theorem randicKernel_le_self_delta_of_lt_neg_half {α δ x y : ℝ}
    (hα : α < -1 / 2) (hδ : 0 < δ) (hx : δ ≤ x) (hxy : x ≤ y) :
    randicKernel α x y ≤ randicKernel α δ δ := by
  have hx0 : 0 < x := hδ.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  rw [randicKernel_le_iff_randicInvKernel_le α hx0 hy0 hδ hδ]
  have h1 := (strictMonoOn_randicInvKernel_self_of_lt_neg_half hα).monotoneOn hδ hx0 hx
  have h2 := (strictMonoOn_randicInvKernel_right_of_lt_neg_half hα hx0).monotoneOn
    le_rfl hxy hxy
  exact h1.trans h2

/-- When `α < -1 / 2`, equality in `randicKernel α x y ≤ randicKernel α δ δ` holds iff
`(x, y) = (δ, δ)`. -/
theorem randicKernel_eq_self_delta_iff_of_lt_neg_half {α δ x y : ℝ}
    (hα : α < -1 / 2) (hδ : 0 < δ) (hx : δ ≤ x) (hxy : x ≤ y) :
    randicKernel α x y = randicKernel α δ δ ↔ x = δ ∧ y = δ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [randicKernel_eq_iff_randicInvKernel_eq] at heq
  have hx0 : 0 < x := hδ.trans_le hx
  have hm1 := strictMonoOn_randicInvKernel_self_of_lt_neg_half hα
  have hm2 := strictMonoOn_randicInvKernel_right_of_lt_neg_half hα hx0
  have h1 := hm1.monotoneOn hδ hx0 hx
  have h2 := hm2.monotoneOn le_rfl hxy hxy
  have hxeq : x = δ := by
    by_contra hne
    have hlt := hm1 hδ hx0 (hx.lt_of_ne' hne)
    linarith
  have hyeq : x = y := by
    by_contra hne
    have hlt := hm2 le_rfl hxy (hxy.lt_of_ne hne)
    linarith
  exact ⟨hxeq, hyeq.symm.trans hxeq⟩

/-- For `-1 / 2 < α`, the kernel is maximised at `(Δ, Δ)` on `0 < x ≤ y ≤ Δ`. -/
theorem randicKernel_le_self_Delta_of_neg_half_lt {α Δ x y : ℝ}
    (hα : -1 / 2 < α) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicKernel α x y ≤ randicKernel α Δ Δ := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hΔ : 0 < Δ := hy0.trans_le hy
  rw [randicKernel_le_iff_randicInvKernel_le α hx hy0 hΔ hΔ]
  have h1 := (strictAntiOn_randicInvKernel_self_of_neg_half_lt hα).antitoneOn hy0 hΔ hy
  have h2 := (strictAntiOn_randicInvKernel_left_of_neg_half_lt hα hy0).antitoneOn
    ⟨hx, hxy⟩ ⟨hy0, le_rfl⟩ hxy
  exact h1.trans h2

/-- When `-1 / 2 < α`, equality in `randicKernel α x y ≤ randicKernel α Δ Δ` holds iff
`(x, y) = (Δ, Δ)`. -/
theorem randicKernel_eq_self_Delta_iff_of_neg_half_lt {α Δ x y : ℝ}
    (hα : -1 / 2 < α) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Δ) :
    randicKernel α x y = randicKernel α Δ Δ ↔ x = Δ ∧ y = Δ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [randicKernel_eq_iff_randicInvKernel_eq] at heq
  have hy0 : 0 < y := hx.trans_le hxy
  have hΔ : 0 < Δ := hy0.trans_le hy
  have hm1 := strictAntiOn_randicInvKernel_self_of_neg_half_lt hα
  have hm2 := strictAntiOn_randicInvKernel_left_of_neg_half_lt hα hy0
  have h1 := hm1.antitoneOn hy0 hΔ hy
  have h2 := hm2.antitoneOn ⟨hx, hxy⟩ ⟨hy0, le_rfl⟩ hxy
  have hyeq : y = Δ := by
    by_contra hne
    have hlt := hm1 hy0 hΔ (hy.lt_of_ne hne)
    linarith
  have hxeq : x = y := by
    by_contra hne
    have hlt := hm2 ⟨hx, hxy⟩ ⟨hy0, le_rfl⟩ (hxy.lt_of_ne hne)
    linarith
  exact ⟨hxeq.trans hyeq, hyeq⟩

end Papers.arxiv_2402_01346
