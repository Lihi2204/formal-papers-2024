module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, "A Lower Bound for the
   Number of Pinned Angles Determined by a Cartesian Product Set", arXiv:2406.06206,
   https://arxiv.org/abs/2406.06206, DOI: https://doi.org/10.1007/s00493-025-00135-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Analytic Properties and Shift-Difference Concavity of `arctan ∘ exp`

Analytic, convexity, and parametric shift-difference concavity properties of the function
`x ↦ Real.arctan (Real.exp x)`, formalized under standard Lean axioms for Section 2 of
Oliver Roche-Newton, *"A Lower Bound for the Number of Pinned Angles Determined by a Cartesian
Product Set"*, `arXiv:2406.06206v1` (`main.tex`, lines 245–266).

We establish the reflection identity `arctan(e^x) + arctan(e^{-x}) = π / 2`, global strict
monotonicity, explicit first and second derivatives, strict convexity on `(-∞, 0]`, and strict
concavity on `[0, ∞)`. We also formalize the obstruction to global convexity on `ℝ` and to
full-line `t ∈ ℝ` graph representation of the shift-difference curve for every triple
`h₁ < h₂ < h₃`, and prove strict concavity of the parametric shift-difference curve on the
maximal half-line `(-∞, -(h₁ + h₂) / 2]` as well as its specialization to `(-∞, -h₃]`.

## Main declarations

- **Reflection, monotonicity, and derivatives**: `arctan_exp_add_arctan_exp_neg`,
  `strictMono_arctan_exp`, `hasDerivAt_arctan_exp`, `deriv_arctan_exp`,
  `hasDerivAt_deriv_arctan_exp`, `deriv2_arctan_exp`.
- **Half-line convexity and concavity**: `strictConvexOn_Iic_arctan_exp`,
  `strictConcaveOn_Ici_arctan_exp`, `not_strictConvexOn_univ_arctan_exp`.
- **Shift-difference curve geometry**: `not_exists_graph_arctan_exp_shift_diff_univ`,
  `exists_strictConcaveOn_arctan_exp_shift_diff_Iic`,
  `exists_strictConcaveOn_arctan_exp_shift_diff_Iic_neg`.

## Source correspondence

Corresponds to `arXiv:2406.06206v1` (`main.tex`):
- Section 2 (`lines 245–266`, convexity discussion and unlabelled shift-difference concavity
  lemma for `f(x) = arctan(e^x)`): `strictConvexOn_Iic_arctan_exp`,
  `strictConcaveOn_Ici_arctan_exp`, `not_strictConvexOn_univ_arctan_exp`,
  `not_exists_graph_arctan_exp_shift_diff_univ`,
  `exists_strictConcaveOn_arctan_exp_shift_diff_Iic`,
  `exists_strictConcaveOn_arctan_exp_shift_diff_Iic_neg`.

## Formalization Notes

- **Section 2 (`arXiv:2406.06206v1`, `main.tex`, lines 245–266)**: Line 245 applies the convex
  expander to `f(x) = arctan(e^x)` globally on `ℝ`, and the unlabelled lemma on lines 247–266
  states that for any `h₁ < h₂ < h₃` the parametric shift-difference curve
  `{(f(t + h₂) - f(t + h₁), f(t + h₃) - f(t + h₂)) : t ∈ ℝ}` is the graph of a strictly concave
  function over all `t ∈ ℝ` (omitting the sign-changing factor `1 - e^{2t + h₁ + h₂}` of `dx/dt`
  in the second-derivative calculation on line 258). Because
  `f''(x) = e^x (1 - e^{2x}) / (1 + e^{2x})^2`, `f` has an inflection point at `x = 0`: it is
  strictly convex on `(-∞, 0]`, strictly concave on `[0, ∞)`, and not strictly convex on `ℝ`
  (`not_strictConvexOn_univ_arctan_exp`). Moreover, for every `h₁ < h₂ < h₃`, the parameters
  `t₁ = -h₂` and `t₂ = -h₁` yield equal first coordinates `f(0) - f(h₁ - h₂) = f(h₂ - h₁) - f(0)`
  with distinct second coordinates, failing the vertical line test on `ℝ`
  (`not_exists_graph_arctan_exp_shift_diff_univ`). Restricting `t` to the maximal half-line
  `(-∞, -(h₁ + h₂) / 2]` where `dx/dt ≥ 0` recovers a genuine strictly concave graph
  (`exists_strictConcaveOn_arctan_exp_shift_diff_Iic`).
-/

public section

namespace Papers.arxiv_2406_06206

open Real Set

/-! ### 1. Analytic Properties of `x ↦ Real.arctan (Real.exp x)` -/

section Analytic

/-- Reflection identity for `x ↦ Real.arctan (Real.exp x)`: evaluating at `x` and `-x` sums to
`Real.pi / 2`. -/
theorem arctan_exp_add_arctan_exp_neg (x : ℝ) :
    Real.arctan (Real.exp x) + Real.arctan (Real.exp (-x)) = Real.pi / 2 := by
  rw [Real.exp_neg, Real.arctan_inv_of_pos (Real.exp_pos x)]
  ring

/-- The composition `x ↦ Real.arctan (Real.exp x)` is strictly increasing on `ℝ`. -/
theorem strictMono_arctan_exp : StrictMono (fun x : ℝ ↦ Real.arctan (Real.exp x)) :=
  Real.arctan_strictMono.comp Real.exp_strictMono

/-- First derivative of `x ↦ Real.arctan (Real.exp x)`: its derivative at `x` equals
`Real.exp x / (1 + Real.exp (2 * x))`. -/
theorem hasDerivAt_arctan_exp (x : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan (Real.exp t))
      (Real.exp x / (1 + Real.exp (2 * x))) x := by
  refine (Real.hasDerivAt_exp x).arctan.congr_deriv ?_
  rw [two_mul, Real.exp_add, sq]
  ring

/-- Pointwise `deriv` formula for `x ↦ Real.arctan (Real.exp x)`. -/
theorem deriv_arctan_exp (x : ℝ) :
    deriv (fun t ↦ Real.arctan (Real.exp t)) x = Real.exp x / (1 + Real.exp (2 * x)) :=
  (hasDerivAt_arctan_exp x).deriv

/-- Derivative of the first derivative of `x ↦ Real.arctan (Real.exp x)`: at `x`, it equals
`Real.exp x * (1 - Real.exp (2 * x)) / (1 + Real.exp (2 * x)) ^ 2`. -/
theorem hasDerivAt_deriv_arctan_exp (x : ℝ) :
    HasDerivAt (deriv (fun t ↦ Real.arctan (Real.exp t)))
      (Real.exp x * (1 - Real.exp (2 * x)) / (1 + Real.exp (2 * x)) ^ 2) x := by
  have hfun : deriv (fun t ↦ Real.arctan (Real.exp t)) =
      fun t ↦ Real.exp t / (1 + Real.exp (2 * t)) := funext deriv_arctan_exp
  rw [hfun]
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (2 * t)) (2 * Real.exp (2 * x)) x :=
    ((((hasDerivAt_id' x).const_mul (2 : ℝ)).exp).const_add 1).congr_deriv (by ring)
  exact ((Real.hasDerivAt_exp x).fun_div hden (by positivity)).congr_deriv (by ring)

/-- Second iterated derivative formula for `x ↦ Real.arctan (Real.exp x)`. -/
theorem deriv2_arctan_exp (x : ℝ) :
    (deriv^[2] (fun t ↦ Real.arctan (Real.exp t))) x =
      Real.exp x * (1 - Real.exp (2 * x)) / (1 + Real.exp (2 * x)) ^ 2 := by
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply]
  exact (hasDerivAt_deriv_arctan_exp x).deriv

/-- The function `x ↦ Real.arctan (Real.exp x)` is strictly convex on `(-∞, 0]`. -/
theorem strictConvexOn_Iic_arctan_exp :
    StrictConvexOn ℝ (Set.Iic 0) (fun x ↦ Real.arctan (Real.exp x)) := by
  refine strictConvexOn_of_deriv2_pos (convex_Iic 0)
      (Real.continuous_arctan.comp Real.continuous_exp).continuousOn fun x hx ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [deriv2_arctan_exp]
  have hexp : Real.exp (2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsub : 0 < 1 - Real.exp (2 * x) := sub_pos.mpr hexp
  positivity

/-- The function `x ↦ Real.arctan (Real.exp x)` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_Ici_arctan_exp :
    StrictConcaveOn ℝ (Set.Ici 0) (fun x ↦ Real.arctan (Real.exp x)) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0)
      (Real.continuous_arctan.comp Real.continuous_exp).continuousOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [deriv2_arctan_exp]
  have hexp : 1 < Real.exp (2 * x) := Real.one_lt_exp_iff.mpr (by linarith)
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.exp_pos x) (by linarith)) (by positivity)

end Analytic

/-! ### 2. Obstructions to Global Convexity and Full-Line Shift-Difference Graphs -/

section GlobalObstructions

/-- The function `x ↦ Real.arctan (Real.exp x)` is not strictly convex on `ℝ`: on `[0, 2]` with
midpoint `1`, strict concavity on `[0, ∞)` reverses the strict convexity inequality. -/
theorem not_strictConvexOn_univ_arctan_exp :
    ¬ StrictConvexOn ℝ Set.univ (fun x ↦ Real.arctan (Real.exp x)) := by
  intro hconv
  have h1 := @hconv.2 0 trivial 2 trivial (by norm_num)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 := @strictConcaveOn_Ici_arctan_exp.2
    0 (Set.mem_Ici.mpr (by norm_num))
    2 (Set.mem_Ici.mpr (by norm_num)) (by norm_num)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- For every triple `h₁ < h₂ < h₃`, the full-line parametric shift-difference curve for
`f(x) = Real.arctan (Real.exp x)` fails the vertical line test: at `t₁ = -h₂` and `t₂ = -h₁`, the
first shift-difference `f(t + h₂) - f(t + h₁)` takes equal values while `f(t + h₃) - f(t + h₂)`
takes strictly distinct values, so no function `φ : ℝ → ℝ` satisfies
`f(t + h₃) - f(t + h₂) = φ(f(t + h₂) - f(t + h₁))` for all `t : ℝ`. -/
theorem not_exists_graph_arctan_exp_shift_diff_univ {h₁ h₂ h₃ : ℝ}
    (hh₁₂ : h₁ < h₂) (hh₂₃ : h₂ < h₃) :
    ¬ ∃ φ : ℝ → ℝ, ∀ t : ℝ,
      Real.arctan (Real.exp (t + h₃)) - Real.arctan (Real.exp (t + h₂)) =
        φ (Real.arctan (Real.exp (t + h₂)) - Real.arctan (Real.exp (t + h₁))) := by
  let f : ℝ → ℝ := fun x ↦ Real.arctan (Real.exp x)
  rintro ⟨φ, hφ⟩
  have hsym0 : f 0 + f (-0) = Real.pi / 2 := arctan_exp_add_arctan_exp_neg 0
  rw [neg_zero] at hsym0
  have hsym12 : f (h₂ - h₁) + f (-(h₂ - h₁)) = Real.pi / 2 :=
    arctan_exp_add_arctan_exp_neg (h₂ - h₁)
  have hx_eq : f (-h₂ + h₂) - f (-h₂ + h₁) = f (-h₁ + h₂) - f (-h₁ + h₁) := by
    rw [show -h₂ + h₂ = 0 by ring, show -h₂ + h₁ = -(h₂ - h₁) by ring,
      show -h₁ + h₂ = h₂ - h₁ by ring, show -h₁ + h₁ = 0 by ring]
    linarith
  have hy_eq : f (-h₂ + h₃) - f (-h₂ + h₂) = f (-h₁ + h₃) - f (-h₁ + h₂) := by
    calc f (-h₂ + h₃) - f (-h₂ + h₂)
        = φ (f (-h₂ + h₂) - f (-h₂ + h₁)) := hφ (-h₂)
      _ = φ (f (-h₁ + h₂) - f (-h₁ + h₁)) := congrArg φ hx_eq
      _ = f (-h₁ + h₃) - f (-h₁ + h₂) := (hφ (-h₁)).symm
  let w : ℝ := h₃ - h₁
  have hw : 0 < w := by dsimp only [w]; linarith
  let α : ℝ := (h₂ - h₁) / w
  let β : ℝ := (h₃ - h₂) / w
  have hα : 0 < α := div_pos (sub_pos.mpr hh₁₂) hw
  have hβ : 0 < β := div_pos (sub_pos.mpr hh₂₃) hw
  have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [hw.ne']; dsimp only [w]; ring
  have hc₁ := @strictConcaveOn_Ici_arctan_exp.2 0 (Set.mem_Ici.mpr le_rfl)
    w (Set.mem_Ici.mpr hw.le) hw.ne α β hα hβ hαβ
  have hc₂ := @strictConcaveOn_Ici_arctan_exp.2 0 (Set.mem_Ici.mpr le_rfl)
    w (Set.mem_Ici.mpr hw.le) hw.ne β α hβ hα (by linarith)
  simp only [smul_eq_mul, mul_zero, zero_add] at hc₁ hc₂
  change α * f 0 + β * f w < f (β * w) at hc₁
  change β * f 0 + α * f w < f (α * w) at hc₂
  rw [show β * w = -h₂ + h₃ by dsimp only [β]; field_simp [hw.ne']; ring] at hc₁
  rw [show α * w = -h₁ + h₂ by dsimp only [α]; field_simp [hw.ne']; ring] at hc₂
  rw [show -h₂ + h₂ = (0 : ℝ) by ring, show -h₁ + h₃ = w by dsimp only [w]; ring] at hy_eq
  have hsum : (α + β) * f 0 + (β + α) * f w = f 0 + f w := by
    rw [hαβ, add_comm β α, hαβ, one_mul, one_mul]
  linarith

end GlobalObstructions

/-! ### 3. Half-Line Shift-Difference Strict Concavity on `(-∞, -(h₁ + h₂) / 2]` -/

section HalfLineConcavity

private lemma hasDerivAt_arctan_exp_shift_sub (h₁ h₂ t : ℝ) :
    HasDerivAt
      (fun s ↦ Real.arctan (Real.exp (s + h₂)) - Real.arctan (Real.exp (s + h₁)))
      (Real.exp t * (Real.exp h₂ - Real.exp h₁) *
          (1 - Real.exp h₁ * Real.exp h₂ * Real.exp (2 * t)) /
        ((1 + Real.exp h₁ ^ 2 * Real.exp (2 * t)) *
          (1 + Real.exp h₂ ^ 2 * Real.exp (2 * t)))) t := by
  have hd₁ : HasDerivAt (fun s ↦ Real.arctan (Real.exp (s + h₁)))
      (Real.exp (t + h₁) / (1 + Real.exp (2 * (t + h₁)))) t :=
    ((((hasDerivAt_id' t).add_const h₁).exp).arctan).congr_deriv
      (by rw [two_mul (t + h₁), Real.exp_add (t + h₁) (t + h₁), sq]; ring)
  have hd₂ : HasDerivAt (fun s ↦ Real.arctan (Real.exp (s + h₂)))
      (Real.exp (t + h₂) / (1 + Real.exp (2 * (t + h₂)))) t :=
    ((((hasDerivAt_id' t).add_const h₂).exp).arctan).congr_deriv
      (by rw [two_mul (t + h₂), Real.exp_add (t + h₂) (t + h₂), sq]; ring)
  refine (hd₂.fun_sub hd₁).congr_deriv ?_
  have hexp1 : Real.exp (t + h₁) = Real.exp t * Real.exp h₁ := Real.exp_add t h₁
  have hexp2 : Real.exp (t + h₂) = Real.exp t * Real.exp h₂ := Real.exp_add t h₂
  have hexp2_1 : Real.exp (2 * (t + h₁)) = Real.exp h₁ ^ 2 * Real.exp (2 * t) := by
    rw [show 2 * (t + h₁) = (h₁ + h₁) + 2 * t by ring, Real.exp_add, Real.exp_add, sq]
  have hexp2_2 : Real.exp (2 * (t + h₂)) = Real.exp h₂ ^ 2 * Real.exp (2 * t) := by
    rw [show 2 * (t + h₂) = (h₂ + h₂) + 2 * t by ring, Real.exp_add, Real.exp_add, sq]
  rw [hexp1, hexp2, hexp2_1, hexp2_2]
  have hpos1 : 0 < 1 + Real.exp h₁ ^ 2 * Real.exp (2 * t) := by positivity
  have hpos2 : 0 < 1 + Real.exp h₂ ^ 2 * Real.exp (2 * t) := by positivity
  field_simp [hpos1.ne', hpos2.ne']
  ring

private lemma strictAntiOn_shift_ratio_aux {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) :
    StrictAntiOn
      (fun w : ℝ ↦ (1 - b * c * w) * (1 + a ^ 2 * w) / ((1 - a * b * w) * (1 + c ^ 2 * w)))
      (Set.Ioo 0 (1 / (a * b))) := by
  let num : ℝ → ℝ := fun w ↦ (1 - b * c * w) * (1 + a ^ 2 * w)
  let den : ℝ → ℝ := fun w ↦ (1 - a * b * w) * (1 + c ^ 2 * w)
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hab_lt : ∀ {w : ℝ}, w ∈ Set.Ioo 0 (1 / (a * b)) → a * b * w < 1 := fun hw ↦ by
    have hw1 := (Set.mem_Ioo.mp hw).2
    rwa [lt_div_iff₀ (mul_pos ha hb), mul_comm] at hw1
  have hden_pos : ∀ {w : ℝ}, w ∈ Set.Ioo 0 (1 / (a * b)) → 0 < den w := fun {w} hw ↦ by
    have hw0 := (Set.mem_Ioo.mp hw).1
    have h1 : 0 < 1 - a * b * w := sub_pos.mpr (hab_lt hw)
    have h2 : 0 < 1 + c ^ 2 * w := by positivity
    exact mul_pos h1 h2
  intro w₁ hw₁ w₂ hw₂ hw₁₂
  dsimp only
  change num w₂ / den w₂ < num w₁ / den w₁
  rw [div_lt_div_iff₀ (hden_pos hw₂) (hden_pos hw₁)]
  rcases Set.mem_Ioo.mp hw₁ with ⟨hw₁_pos, _⟩
  rcases Set.mem_Ioo.mp hw₂ with ⟨hw₂_pos, _⟩
  let B : ℝ := (a + b + c) - a * b * c * (w₁ + w₂) +
    a * b * c * (a * b + b * c + c * a) * w₁ * w₂
  have hB_prod : (a + b + c) * B =
      ((a + b + c) - a * b * c * w₁) * ((a + b + c) - a * b * c * w₂) +
        a * b * c * (a + b) * (b + c) * (c + a) * w₁ * w₂ := by
    dsimp only [B]; ring
  have habc₁ : a * b * c * w₁ < c := by
    calc a * b * c * w₁ = (a * b * w₁) * c := by ring
      _ < 1 * c := mul_lt_mul_of_pos_right (hab_lt hw₁) hc
      _ = c := one_mul c
  have habc₂ : a * b * c * w₂ < c := by
    calc a * b * c * w₂ = (a * b * w₂) * c := by ring
      _ < 1 * c := mul_lt_mul_of_pos_right (hab_lt hw₂) hc
      _ = c := one_mul c
  have hfac1 : 0 < (a + b + c) - a * b * c * w₁ := by linarith
  have hfac2 : 0 < (a + b + c) - a * b * c * w₂ := by linarith
  have hsum_pos : 0 < a + b + c := by positivity
  have hB_pos : 0 < B :=
    pos_of_mul_pos_right (by rw [hB_prod]; positivity) hsum_pos.le
  have hdiff : num w₁ * den w₂ - num w₂ * den w₁ = (w₂ - w₁) * (c - a) * B := by
    dsimp only [num, den, B]; ring
  have hdiff_pos : 0 < num w₁ * den w₂ - num w₂ * den w₁ := by
    rw [hdiff]
    exact mul_pos (mul_pos (sub_pos.mpr hw₁₂) (by linarith)) hB_pos
  linarith

private lemma exists_cauchymvt_slope_eq {x_fn y_fn x_fn' y_fn' : ℝ → ℝ}
    (hx_deriv : ∀ t, HasDerivAt x_fn (x_fn' t) t)
    (hy_deriv : ∀ t, HasDerivAt y_fn (y_fn' t) t)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) (hx_lt : x_fn t₁ < x_fn t₂)
    (hx'_pos : ∀ ξ ∈ Set.Ioo t₁ t₂, 0 < x_fn' ξ) :
    ∃ ξ ∈ Set.Ioo t₁ t₂,
      (y_fn t₂ - y_fn t₁) / (x_fn t₂ - x_fn t₁) = y_fn' ξ / x_fn' ξ := by
  have hx_cont : ContinuousOn x_fn (Set.Icc t₁ t₂) :=
    fun t _ ↦ (hx_deriv t).continuousAt.continuousWithinAt
  have hy_cont : ContinuousOn y_fn (Set.Icc t₁ t₂) :=
    fun t _ ↦ (hy_deriv t).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope y_fn y_fn' ht hy_cont
    (fun z _ ↦ hy_deriv z) x_fn x_fn' hx_cont (fun z _ ↦ hx_deriv z)
  refine ⟨ξ, hξ, ?_⟩
  have hdx : x_fn t₂ - x_fn t₁ ≠ 0 := (sub_pos.mpr hx_lt).ne'
  have hx' : x_fn' ξ ≠ 0 := (hx'_pos ξ hξ).ne'
  rw [div_eq_div_iff hdx hx']
  linarith

/-- **Half-line shift-difference strict concavity**: for every triple `h₁ < h₂ < h₃`, setting
`f(x) = Real.arctan (Real.exp x)` and `J = (-∞, -(h₁ + h₂) / 2]`, the parametric shift-difference
curve `{(f(t + h₂) - f(t + h₁), f(t + h₃) - f(t + h₂)) : t ∈ J}` is the graph of a function `φ`
that is strictly concave on the image `(fun t ↦ f(t + h₂) - f(t + h₁)) '' J`. -/
theorem exists_strictConcaveOn_arctan_exp_shift_diff_Iic {h₁ h₂ h₃ : ℝ}
    (hh₁₂ : h₁ < h₂) (hh₂₃ : h₂ < h₃) :
    let f : ℝ → ℝ := fun x ↦ Real.arctan (Real.exp x)
    let J : Set ℝ := Set.Iic (-(h₁ + h₂) / 2)
    ∃ φ : ℝ → ℝ,
      StrictConcaveOn ℝ ((fun t ↦ f (t + h₂) - f (t + h₁)) '' J) φ ∧
        ∀ t ∈ J, f (t + h₃) - f (t + h₂) = φ (f (t + h₂) - f (t + h₁)) := by
  intro f J
  let a : ℝ := Real.exp h₁
  let b : ℝ := Real.exp h₂
  let c : ℝ := Real.exp h₃
  have ha : 0 < a := Real.exp_pos h₁
  have hb : 0 < b := Real.exp_pos h₂
  have hab : a < b := Real.exp_lt_exp.mpr hh₁₂
  have hbc : b < c := Real.exp_lt_exp.mpr hh₂₃
  let x_fn : ℝ → ℝ := fun t ↦ f (t + h₂) - f (t + h₁)
  let y_fn : ℝ → ℝ := fun t ↦ f (t + h₃) - f (t + h₂)
  let x_fn' : ℝ → ℝ := fun t ↦
    Real.exp t * (b - a) * (1 - a * b * Real.exp (2 * t)) /
      ((1 + a ^ 2 * Real.exp (2 * t)) * (1 + b ^ 2 * Real.exp (2 * t)))
  let y_fn' : ℝ → ℝ := fun t ↦
    Real.exp t * (c - b) * (1 - b * c * Real.exp (2 * t)) /
      ((1 + b ^ 2 * Real.exp (2 * t)) * (1 + c ^ 2 * Real.exp (2 * t)))
  have hx_deriv : ∀ t, HasDerivAt x_fn (x_fn' t) t := hasDerivAt_arctan_exp_shift_sub h₁ h₂
  have hy_deriv : ∀ t, HasDerivAt y_fn (y_fn' t) t := hasDerivAt_arctan_exp_shift_sub h₂ h₃
  have hx_cont : Continuous x_fn :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hab_exp : ∀ t ∈ Set.Iio (-(h₁ + h₂) / 2), a * b * Real.exp (2 * t) < 1 := by
    intro t ht
    rw [Set.mem_Iio] at ht
    have hprod : a * b * Real.exp (2 * t) = Real.exp (h₁ + h₂ + 2 * t) := by
      dsimp only [a, b]; rw [Real.exp_add, Real.exp_add]
    rw [hprod]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hx'_pos : ∀ t ∈ Set.Iio (-(h₁ + h₂) / 2), 0 < x_fn' t := by
    intro t ht
    dsimp only [x_fn']
    have hba : 0 < b - a := sub_pos.mpr hab
    have h1 : 0 < 1 - a * b * Real.exp (2 * t) := sub_pos.mpr (hab_exp t ht)
    positivity
  have hx_mono : StrictMonoOn x_fn J := by
    refine strictMonoOn_of_deriv_pos (convex_Iic _) hx_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Iic] at ht
    rw [(hx_deriv t).deriv]
    exact hx'_pos t ht
  let R : ℝ → ℝ := fun w ↦
    (1 - b * c * w) * (1 + a ^ 2 * w) / ((1 - a * b * w) * (1 + c ^ 2 * w))
  have hR_anti : StrictAntiOn R (Set.Ioo 0 (1 / (a * b))) :=
    strictAntiOn_shift_ratio_aux ha hab hbc
  have hratio_eq : ∀ t ∈ Set.Iio (-(h₁ + h₂) / 2),
      y_fn' t / x_fn' t = ((c - b) / (b - a)) * R (Real.exp (2 * t)) := by
    intro t ht
    dsimp only [x_fn', y_fn', R]
    have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have h1_ne : 1 - a * b * Real.exp (2 * t) ≠ 0 := (sub_pos.mpr (hab_exp t ht)).ne'
    have ha2_ne : 1 + a ^ 2 * Real.exp (2 * t) ≠ 0 := by positivity
    have hb2_ne : 1 + b ^ 2 * Real.exp (2 * t) ≠ 0 := by positivity
    have hc2_ne : 1 + c ^ 2 * Real.exp (2 * t) ≠ 0 := by positivity
    field_simp [hexp_ne, hba_ne, h1_ne, ha2_ne, hb2_ne, hc2_ne]
  have hratio_anti :
      StrictAntiOn (fun t ↦ y_fn' t / x_fn' t) (Set.Iio (-(h₁ + h₂) / 2)) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    dsimp only
    rw [hratio_eq t₁ ht₁, hratio_eq t₂ ht₂]
    have hw₁ : Real.exp (2 * t₁) ∈ Set.Ioo 0 (1 / (a * b)) :=
      ⟨Real.exp_pos _, (lt_div_iff₀ (mul_pos ha hb)).mpr (by linarith [hab_exp t₁ ht₁])⟩
    have hw₂ : Real.exp (2 * t₂) ∈ Set.Ioo 0 (1 / (a * b)) :=
      ⟨Real.exp_pos _, (lt_div_iff₀ (mul_pos ha hb)).mpr (by linarith [hab_exp t₂ ht₂])⟩
    have hw_lt : Real.exp (2 * t₁) < Real.exp (2 * t₂) := Real.exp_lt_exp.mpr (by linarith)
    exact mul_lt_mul_of_pos_left (hR_anti hw₁ hw₂ hw_lt)
      (div_pos (sub_pos.mpr hbc) (sub_pos.mpr hab))
  have hconv_img : Convex ℝ (x_fn '' J) :=
    (isPreconnected_Iic.image x_fn hx_cont.continuousOn).convex
  let inv : ℝ → ℝ := Function.invFunOn x_fn J
  let φ : ℝ → ℝ := fun u ↦ y_fn (inv u)
  have hgraph : ∀ t ∈ J, y_fn t = φ (x_fn t) := fun t ht ↦ by
    dsimp only [φ, inv]
    rw [hx_mono.injOn.leftInvOn_invFunOn ht]
  have hφ_conc : StrictConcaveOn ℝ (x_fn '' J) φ := by
    refine strictConcaveOn_of_slope_strict_anti_adjacent hconv_img ?_
    intro u₁ u₂ u₃ hu₁ hu₃ hu₁₂ hu₂₃
    have hu₂ : u₂ ∈ x_fn '' J := hconv_img.ordConnected.out hu₁ hu₃ ⟨hu₁₂.le, hu₂₃.le⟩
    obtain ⟨ht₁, hx₁⟩ := Function.invFunOn_pos hu₁
    obtain ⟨ht₂, hx₂⟩ := Function.invFunOn_pos hu₂
    obtain ⟨ht₃, hx₃⟩ := Function.invFunOn_pos hu₃
    have ht₁₂ : inv u₁ < inv u₂ :=
      (hx_mono.lt_iff_lt ht₁ ht₂).mp (by rwa [hx₁, hx₂])
    have ht₂₃ : inv u₂ < inv u₃ :=
      (hx_mono.lt_iff_lt ht₂ ht₃).mp (by rwa [hx₂, hx₃])
    obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_cauchymvt_slope_eq hx_deriv hy_deriv ht₁₂
      (hx_mono ht₁ ht₂ ht₁₂) (fun ξ hξ ↦
        hx'_pos ξ (Set.mem_Iio.mpr (hξ.2.trans_le (Set.mem_Iic.mp ht₂))))
    obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_cauchymvt_slope_eq hx_deriv hy_deriv ht₂₃
      (hx_mono ht₂ ht₃ ht₂₃) (fun ξ hξ ↦
        hx'_pos ξ (Set.mem_Iio.mpr (hξ.2.trans_le (Set.mem_Iic.mp ht₃))))
    have hξ₁_Iio : ξ₁ ∈ Set.Iio (-(h₁ + h₂) / 2) :=
      Set.mem_Iio.mpr (hξ₁.2.trans_le (Set.mem_Iic.mp ht₂))
    have hξ₂_Iio : ξ₂ ∈ Set.Iio (-(h₁ + h₂) / 2) :=
      Set.mem_Iio.mpr (hξ₂.2.trans_le (Set.mem_Iic.mp ht₃))
    have hξ_lt : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
    rw [hx₁, hx₂] at hsl₁
    rw [hx₂, hx₃] at hsl₂
    dsimp only [φ, inv]
    rw [hsl₂, hsl₁]
    exact hratio_anti hξ₁_Iio hξ₂_Iio hξ_lt
  exact ⟨φ, hφ_conc, hgraph⟩

/-- Specialization of `exists_strictConcaveOn_arctan_exp_shift_diff_Iic` to the negative-input
half-line `D₀ = (-∞, -h₃]`, on which all three shifted arguments `t + h₁, t + h₂, t + h₃` lie in
`(-∞, 0]` where `x ↦ Real.arctan (Real.exp x)` is strictly convex. -/
theorem exists_strictConcaveOn_arctan_exp_shift_diff_Iic_neg {h₁ h₂ h₃ : ℝ}
    (hh₁₂ : h₁ < h₂) (hh₂₃ : h₂ < h₃) :
    let f : ℝ → ℝ := fun x ↦ Real.arctan (Real.exp x)
    let D₀ : Set ℝ := Set.Iic (-h₃)
    ∃ φ : ℝ → ℝ,
      StrictConcaveOn ℝ ((fun t ↦ f (t + h₂) - f (t + h₁)) '' D₀) φ ∧
        ∀ t ∈ D₀, (t + h₁ ∈ Set.Iic 0 ∧ t + h₂ ∈ Set.Iic 0 ∧ t + h₃ ∈ Set.Iic 0) ∧
          f (t + h₃) - f (t + h₂) = φ (f (t + h₂) - f (t + h₁)) := by
  intro f D₀
  obtain ⟨φ, hφ_conc, hφ_gr⟩ := exists_strictConcaveOn_arctan_exp_shift_diff_Iic hh₁₂ hh₂₃
  have hsub : D₀ ⊆ Set.Iic (-(h₁ + h₂) / 2) := fun t ht ↦ by
    rw [Set.mem_Iic] at ht ⊢; linarith
  have hcont : Continuous (fun t ↦ f (t + h₂) - f (t + h₁)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_arctan_exp_shift_sub h₁ h₂ t).continuousAt
  have hconv_img : Convex ℝ ((fun t ↦ f (t + h₂) - f (t + h₁)) '' D₀) :=
    (isPreconnected_Iic.image _ hcont.continuousOn).convex
  refine ⟨φ, hφ_conc.subset (Set.image_mono hsub) hconv_img, fun t ht ↦ ?_⟩
  have ht3 : t ≤ -h₃ := Set.mem_Iic.mp ht
  exact ⟨⟨Set.mem_Iic.mpr (by linarith), Set.mem_Iic.mpr (by linarith),
    Set.mem_Iic.mpr (by linarith)⟩, hφ_gr t (hsub ht)⟩

end HalfLineConcavity

end Papers.arxiv_2406_06206
