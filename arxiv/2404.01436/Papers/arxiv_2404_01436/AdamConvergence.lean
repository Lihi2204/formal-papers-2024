module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qi Zhang, Yi Zhou, Shaofeng Zou,
"Convergence Guarantees for RMSProp and Adam in Generalized-smooth Non-convex Optimization
with Affine Noise Variance", arXiv:2404.01436 (v3), https://arxiv.org/abs/2404.01436v3.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2404_01436.AdamFirstOrder
import Mathlib.Tactic

/-!
# Adam Constants, Schedule Bounds, and Second-Order / Additional Descent Bounds

This module formalizes the Adam convergence constants, schedule bounds, and conditional
second-order and additional generalized-smoothness bounds from Appendices G
and H of Qi Zhang, Yi Zhou, and Shaofeng Zou, *"Convergence Guarantees
for RMSProp and Adam in Generalized-smooth Non-convex Optimization with Affine Noise Variance"*,
arXiv:2404.01436 (v3):

* the constants `\Delta'`, `C_3`, `C_4`, `C_5` (both the paper's formula `adamC5Paper` and the
  sharply repaired formula `adamC5Repaired`), `C_6`, `\Lambda_4`, `\Lambda_5`, and `\Lambda_6`
  (Appendices G–H);
* positivity, comparison (`adamC5Paper_le_adamC5Repaired`), and pure algebraic parameter-schedule
  bounds used in Stage I and Stage III (`adam_inner_le_one`, `adam_lhs_coeff_ge`,
  `adam_e_coeff_le_eps`, `adam_e_coeff_mul_le_half`, `adam_const_terms_le_eps_sq`,
  `adam_beta2_le_half_bounds`);
* the conditional second-order bound (`adam_second_order_le`, Equation `\label{eq:7eq2}`) and
  additional generalized-smoothness term bound (`adam_additional_term_le`, Equation
  `\label{eq:7eq3}`).

## Main declarations

* `Papers.arxiv_2404_01436.adamDeltaPrime`, `adamC3`, `adamC4`, `adamC5Paper`, `adamC5Repaired`,
  `adamC6`, `adamLambda4`, `adamLambda5`, `adamLambda6`: Formal Adam constants from Appendices G–H.
* `Papers.arxiv_2404_01436.adamC5Paper_le_adamC5Repaired`: Comparison showing `adamC5Paper ≤
  adamC5Repaired` whenever `1 ≤ 84 D₁ C₁ C₄ (1 - β₁) d`.
* `Papers.arxiv_2404_01436.adam_lhs_coeff_ge`, `adam_e_coeff_le_eps`,
  `adam_e_coeff_mul_le_half`, `adam_const_terms_le_eps_sq`, `adam_beta2_le_half_bounds`:
  Parameter-schedule bounds for Stage I and Stage III of the Adam analysis.
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_second_order_le`: Equation
  `\label{eq:7eq2}`.
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_additional_term_le`: Equation
  `\label{eq:7eq3}`.

## Source correspondence

* Constants `\Delta', C_3, C_4, C_5, C_6, \Lambda_4, \Lambda_5, \Lambda_6` (Appendix H) ↔
  `adamDeltaPrime`, `adamC3`, `adamC4`, `adamC5Paper`,
  `adamC5Repaired`, `adamC6`, `adamLambda4`, `adamLambda5`, `adamLambda6`
* Equation `\label{eq:7eq2}` ↔ `IsCoordAffineNoiseVariance.adam_second_order_le`
* Equation `\label{eq:7eq3}` ↔ `IsCoordAffineNoiseVariance.adam_additional_term_le`

## Formalization Notes

In Appendix H (`\label{proof:theorem2}`, `arXiv:2404.01436v3`), the second branch of `C_5` writes
`(1 - β₁ / β₂^{1/4}) / (168 D₁ C₁ C₄ (1 - β₁) d)` without a square root on the denominator.
Because `C_5` enters quadratically into the `e²` coefficient in Appendix H, the intermediate bound
`≤ 1/2` requires `C_5 ≤ (1 - β₁ / β₂^{1/4}) / √(336 D₁ C₁ C₄ (1 - β₁) d)` (`adamC5Repaired`).
The paper's verbatim `adamC5Paper` satisfies this inequality whenever
`1 ≤ 84 D₁ C₁ C₄ (1 - β₁) d` (`adamC5Paper_le_adamC5Repaired`). See
`README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2404_01436

/-! ### 1. Adam convergence constants (Appendices G and H) -/

/-- Shifted initial suboptimality constant `\Delta'` for the Adam convergence analysis. -/
noncomputable def adamDeltaPrime {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (η D₀ D₁ β₁ β₂ ζ α₀ : ℝ) : ℝ :=
  f x₁ - infVal f +
    η * α₀ * (d : ℝ) * D₀ * (1 - β₁) / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂ * Real.sqrt ζ) +
    η * α₀ * D₁ * (1 - β₁) * ‖gradient f x₁‖ ^ 2 /
      (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂ * Real.sqrt ζ)

theorem adamDeltaPrime_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (η D₀ D₁ β₁ β₂ ζ α₀ : ℝ) :
    adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ =
      f x₁ - infVal f +
        η * α₀ * (d : ℝ) * D₀ * (1 - β₁) / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂ * Real.sqrt ζ) +
        η * α₀ * D₁ * (1 - β₁) * ‖gradient f x₁‖ ^ 2 /
          (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂ * Real.sqrt ζ) := rfl

/-- Dimension- and `L₀`-dependent momentum constant `C₃` governing the first-order and
second-order `L₀` descent contributions in the Adam analysis. -/
noncomputable def adamC3 (d : ℕ) (L₀ β₁ β₂ : ℝ) : ℝ :=
  2 * (1 - adamC1 β₁ β₂) ^ 2 * Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
    (2 - adamC1 β₁ β₂) * Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
    Real.sqrt (d : ℝ) * L₀ * (((1 - adamC1 β₁ β₂) ^ 2 + 1) / adamC1 β₁ β₂ ^ 2)

theorem adamC3_def (d : ℕ) (L₀ β₁ β₂ : ℝ) :
    adamC3 d L₀ β₁ β₂ =
      2 * (1 - adamC1 β₁ β₂) ^ 2 * Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
        (2 - adamC1 β₁ β₂) * Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
        Real.sqrt (d : ℝ) * L₀ * (((1 - adamC1 β₁ β₂) ^ 2 + 1) / adamC1 β₁ β₂ ^ 2) := rfl

/-- Dimension- and `L₁`-dependent momentum constant `C₄` governing the generalized-smoothness
`L₁` descent contributions in the Adam analysis. -/
noncomputable def adamC4 (d : ℕ) (L₁ β₁ β₂ α₄ : ℝ) : ℝ :=
  α₄ * (1 - β₁) ^ 2 * (d : ℝ) * L₁ * ((1 - adamC1 β₁ β₂) + (1 - adamC1 β₁ β₂) ^ 2) /
      (2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
    Real.sqrt (d : ℝ) * L₁ * ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
      (α₄ * (1 - β₁) ^ 2 / (2 * adamC2 β₁ β₂ ^ 2))

theorem adamC4_def (d : ℕ) (L₁ β₁ β₂ α₄ : ℝ) :
    adamC4 d L₁ β₁ β₂ α₄ =
      α₄ * (1 - β₁) ^ 2 * (d : ℝ) * L₁ * ((1 - adamC1 β₁ β₂) + (1 - adamC1 β₁ β₂) ^ 2) /
          (2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
        Real.sqrt (d : ℝ) * L₁ * ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
          (α₄ * (1 - β₁) ^ 2 / (2 * adamC2 β₁ β₂ ^ 2)) := rfl

/-- Step-size scaling constant `C₅` using the linear denominator
`168 D₁ C₁ C₄ (1 - β₁) d` in its second branch. -/
noncomputable def adamC5Paper (d : ℕ) (L₀ L₁ D₁ β₁ β₂ α₄ : ℝ) : ℝ :=
  min
    (adamC1 β₁ β₂ / (112 * adamC3 d L₀ β₁ β₂ * (1 - β₁) * (d : ℝ) * D₁))
    ((1 - β₁ / Real.sqrt (Real.sqrt β₂)) /
      (168 * D₁ * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ)))

theorem adamC5Paper_def (d : ℕ) (L₀ L₁ D₁ β₁ β₂ α₄ : ℝ) :
    adamC5Paper d L₀ L₁ D₁ β₁ β₂ α₄ =
      min
        (adamC1 β₁ β₂ / (112 * adamC3 d L₀ β₁ β₂ * (1 - β₁) * (d : ℝ) * D₁))
        ((1 - β₁ / Real.sqrt (Real.sqrt β₂)) /
          (168 * D₁ * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ))) := rfl

/-- Repaired step-size scaling constant `C₅`, placing the square root
`√(336 D₁ C₁ C₄ (1 - β₁) d)` in the denominator of the second branch so the quadratic `e²`
coefficient in the Stage III reduction is bounded by `1/2` for all positive parameters. -/
noncomputable def adamC5Repaired (d : ℕ) (L₀ L₁ D₁ β₁ β₂ α₄ : ℝ) : ℝ :=
  min
    (adamC1 β₁ β₂ / (112 * adamC3 d L₀ β₁ β₂ * (1 - β₁) * (d : ℝ) * D₁))
    ((1 - β₁ / Real.sqrt (Real.sqrt β₂)) /
      Real.sqrt (336 * D₁ * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ)))

theorem adamC5Repaired_def (d : ℕ) (L₀ L₁ D₁ β₁ β₂ α₄ : ℝ) :
    adamC5Repaired d L₀ L₁ D₁ β₁ β₂ α₄ =
      min
        (adamC1 β₁ β₂ / (112 * adamC3 d L₀ β₁ β₂ * (1 - β₁) * (d : ℝ) * D₁))
        ((1 - β₁ / Real.sqrt (Real.sqrt β₂)) /
          Real.sqrt (336 * D₁ * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ))) := rfl

/-- Seven-branch minimum constant `C₆` controlling the second-moment schedule `1 - β₂ ≤ C₆ ε²`
in the Adam convergence analysis. -/
noncomputable def adamC6 (d : ℕ) (L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (adamC2 β₁ β₂ * Real.sqrt ζ / (21 * α₀ * (d : ℝ) * D₀))
    (min (adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ /
        (21 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * (1 - β₁) ^ 2 * (d : ℝ) ^ 2 * C₅ ^ 2))
      (min (adamC2 β₁ β₂ / (21 * α₃ * (d : ℝ) * β₁))
        (min (adamC1 β₁ β₂ / (84 * adamC3 d L₀ β₁ β₂ * C₅ * (d : ℝ) * (1 - β₁)))
          (min ((1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2 /
              (84 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * C₅ ^ 2 * (1 - β₁) * (d : ℝ) *
                Real.sqrt (D₀ + ‖v₀‖)))
            (min (adamC1 β₁ β₂ ^ 2 /
                (784 * adamC3 d L₀ β₁ β₂ ^ 2 * C₅ ^ 2 * (1 - β₁) ^ 2 * (d : ℝ) * D₁))
              ((1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 4 /
                (7056 * adamC1 β₁ β₂ ^ 2 * adamC4 d L₁ β₁ β₂ α₄ ^ 2 * C₅ ^ 4 * (d : ℝ) *
                  D₁)))))))

theorem adamC6_def (d : ℕ) (L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ =
      min (adamC2 β₁ β₂ * Real.sqrt ζ / (21 * α₀ * (d : ℝ) * D₀))
        (min (adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ /
            (21 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * (1 - β₁) ^ 2 * (d : ℝ) ^ 2 * C₅ ^ 2))
          (min (adamC2 β₁ β₂ / (21 * α₃ * (d : ℝ) * β₁))
            (min (adamC1 β₁ β₂ / (84 * adamC3 d L₀ β₁ β₂ * C₅ * (d : ℝ) * (1 - β₁)))
              (min ((1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2 /
                  (84 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * C₅ ^ 2 * (1 - β₁) * (d : ℝ) *
                    Real.sqrt (D₀ + ‖v₀‖)))
                (min (adamC1 β₁ β₂ ^ 2 /
                    (784 * adamC3 d L₀ β₁ β₂ ^ 2 * C₅ ^ 2 * (1 - β₁) ^ 2 * (d : ℝ) * D₁))
                  ((1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 4 /
                    (7056 * adamC1 β₁ β₂ ^ 2 * adamC4 d L₁ β₁ β₂ α₄ ^ 2 * C₅ ^ 4 * (d : ℝ) *
                      D₁))))))) := rfl

/-- Step-size constant `Λ₄` controlling the `√(1 - β₂)`-scaled step-size constraint
`η ≤ Λ₄ √(1 - β₂)` in the Adam convergence analysis. -/
noncomputable def adamLambda4 (d : ℕ) (L₁ D₁ β₁ β₂ α₀ : ℝ) : ℝ :=
  min
    (adamC2 β₁ β₂ ^ 2 / (21 * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁)))
    (adamC1 β₁ β₂ * adamC2 β₁ β₂ /
      (Real.sqrt (d : ℝ) * L₁ * (1 - adamC1 β₁ β₂) * (1 - β₁)))

theorem adamLambda4_def (d : ℕ) (L₁ D₁ β₁ β₂ α₀ : ℝ) :
    adamLambda4 d L₁ D₁ β₁ β₂ α₀ =
      min
        (adamC2 β₁ β₂ ^ 2 / (21 * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁)))
        (adamC1 β₁ β₂ * adamC2 β₁ β₂ /
          (Real.sqrt (d : ℝ) * L₁ * (1 - adamC1 β₁ β₂) * (1 - β₁))) := rfl

/-- Iteration-complexity constant `Λ₅` controlling the logarithmic moment-sum term in the
Adam Stage I horizon bound `T ≥ Λ₅ / ε²`. -/
noncomputable def adamLambda5 (d : ℕ) (L₀ D₀ β₁ β₂ C₅ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (126 * adamC3 d L₀ β₁ β₂ * C₅ * (1 - β₁) / adamC1 β₁ β₂) *
    (2 * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) - ∑ i : Fin d, Real.log (v₀ i))

theorem adamLambda5_def (d : ℕ) (L₀ D₀ β₁ β₂ C₅ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    adamLambda5 d L₀ D₀ β₁ β₂ C₅ v₀ =
      (126 * adamC3 d L₀ β₁ β₂ * C₅ * (1 - β₁) / adamC1 β₁ β₂) *
        (2 * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) - ∑ i : Fin d, Real.log (v₀ i)) := rfl

/-- Iteration-complexity constant `Λ₆` controlling the square-root moment-sum term in the
Adam Stage I horizon bound `T ≥ Λ₆ / ε²`. -/
noncomputable def adamLambda6 (d : ℕ) (L₁ D₀ β₁ β₂ α₄ C₅ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  252 * C₅ ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ) /
    (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2 * Real.sqrt (D₀ + ‖v₀‖)

theorem adamLambda6_def (d : ℕ) (L₁ D₀ β₁ β₂ α₄ C₅ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    adamLambda6 d L₁ D₀ β₁ β₂ α₄ C₅ v₀ =
      252 * C₅ ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ) /
        (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2 * Real.sqrt (D₀ + ‖v₀‖) := rfl

/-! ### 2. Positivity and comparison properties of the Adam constants -/

/-- Positivity of `1 - β₁ / β₂^{1/4}` when `0 < β₁`, `β₁ < √β₂`, and `β₂ < 1`. -/
theorem one_sub_beta1_div_fourth_root_pos {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1) :
    0 < 1 - β₁ / Real.sqrt (Real.sqrt β₂) := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  have hsβ₂ : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ₂
  have hsβ₂_lt : Real.sqrt β₂ < 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt hβ₂.le hβ₂1
  have h4_lt : Real.sqrt (Real.sqrt β₂) < 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt hsβ₂.le hsβ₂_lt
  have hsq_lt : Real.sqrt β₂ < Real.sqrt (Real.sqrt β₂) := by
    nlinarith [Real.sq_sqrt hsβ₂.le, Real.sqrt_pos.mpr hsβ₂]
  rw [sub_pos, div_lt_one (Real.sqrt_pos.mpr hsβ₂)]
  exact lt_trans hβ hsq_lt

/-- Fourth-power condition `β₁⁴ < β₂` implied by `0 < β₁`, `β₁ < √β₂`, and `β₂ < 1`. -/
theorem pow_four_lt_of_lt_sqrt {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1) : β₁ ^ 4 < β₂ := by
  have hsq : β₁ ^ 2 < β₂ := sq_lt_of_lt_sqrt hβ₁.le hβ
  have : β₁ ^ 4 = β₁ ^ 2 * β₁ ^ 2 := by ring
  nlinarith [sq_nonneg β₁, lt_trans hsq hβ₂1]

theorem adamC3_pos {d : ℕ} {L₀ β₁ β₂ : ℝ}
    (hd : 0 < d) (hL₀ : 0 < L₀) (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) :
    0 < adamC3 d L₀ β₁ β₂ := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ
  have h2C₁ : 0 < 2 - adamC1 β₁ β₂ := by linarith [adamC1_lt_one hβ₁ hβ₂]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [adamC3_def]; positivity

theorem adamC4_pos {d : ℕ} {L₁ β₁ β₂ α₄ : ℝ}
    (hd : 0 < d) (hL₁ : 0 < L₁) (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂)
    (hβ₂1 : β₂ < 1) (hα₄ : 0 < α₄) : 0 < adamC4 d L₁ β₁ β₂ α₄ := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ
  have h1C₁ : 0 < 1 - adamC1 β₁ β₂ := sub_pos.mpr (adamC1_lt_one hβ₁ hβ₂)
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [lt_trans (sq_lt_of_lt_sqrt hβ₁.le hβ) hβ₂1]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [adamC4_def]; positivity

private lemma adam_constants_pos_aux {d : ℕ} {L₀ L₁ β₁ β₂ α₄ : ℝ}
    (hd : 0 < d) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1) (hα₄ : 0 < α₄) :
    0 < β₂ ∧ 0 < adamC1 β₁ β₂ ∧ 0 < adamC2 β₁ β₂ ∧ 0 < adamC3 d L₀ β₁ β₂ ∧
      0 < adamC4 d L₁ β₁ β₂ α₄ ∧ 0 < 1 - β₁ ∧ 0 < 1 - β₁ / Real.sqrt (Real.sqrt β₂) ∧
      (0 : ℝ) < (d : ℝ) := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  exact ⟨hβ₂, adamC1_pos hβ₂ hβ, adamC2_pos hβ₁.le hβ₂ hβ, adamC3_pos hd hL₀ hβ₁ hβ,
    adamC4_pos hd hL₁ hβ₁ hβ hβ₂1 hα₄,
    by nlinarith [lt_trans (sq_lt_of_lt_sqrt hβ₁.le hβ) hβ₂1],
    one_sub_beta1_div_fourth_root_pos hβ₁ hβ hβ₂1, Nat.cast_pos.mpr hd⟩

theorem adamC5Repaired_pos {d : ℕ} {L₀ L₁ D₁ β₁ β₂ α₄ : ℝ}
    (hd : 0 < d) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₁ : 0 < D₁)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1) (hα₄ : 0 < α₄) :
    0 < adamC5Repaired d L₀ L₁ D₁ β₁ β₂ α₄ := by
  obtain ⟨_, hC₁, _, hC₃, hC₄, h1β₁, h4, hd_pos⟩ :=
    adam_constants_pos_aux hd hL₀ hL₁ hβ₁ hβ hβ₂1 hα₄
  rw [adamC5Repaired_def]; exact lt_min (by positivity) (by positivity)

theorem adamC5Paper_pos {d : ℕ} {L₀ L₁ D₁ β₁ β₂ α₄ : ℝ}
    (hd : 0 < d) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₁ : 0 < D₁)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1) (hα₄ : 0 < α₄) :
    0 < adamC5Paper d L₀ L₁ D₁ β₁ β₂ α₄ := by
  obtain ⟨_, hC₁, _, hC₃, hC₄, h1β₁, h4, hd_pos⟩ :=
    adam_constants_pos_aux hd hL₀ hL₁ hβ₁ hβ hβ₂1 hα₄
  rw [adamC5Paper_def]; exact lt_min (by positivity) (by positivity)

/-- Whenever `1 ≤ 84 * D₁ * C₁ * C₄ * (1 - β₁) * d`, the linear-branch constant `adamC5Paper`
satisfies `adamC5Paper ≤ adamC5Repaired`. -/
theorem adamC5Paper_le_adamC5Repaired {d : ℕ} {L₀ L₁ D₁ β₁ β₂ α₄ : ℝ}
    (hd : 0 < d) (hL₁ : 0 < L₁) (hD₁ : 0 < D₁)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1) (hα₄ : 0 < α₄)
    (hreg : 1 ≤ 84 * D₁ * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ)) :
    adamC5Paper d L₀ L₁ D₁ β₁ β₂ α₄ ≤ adamC5Repaired d L₀ L₁ D₁ β₁ β₂ α₄ := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ
  have hC₄ : 0 < adamC4 d L₁ β₁ β₂ α₄ := adamC4_pos hd hL₁ hβ₁ hβ hβ₂1 hα₄
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [lt_trans (sq_lt_of_lt_sqrt hβ₁.le hβ) hβ₂1]
  have h4 := one_sub_beta1_div_fourth_root_pos hβ₁ hβ hβ₂1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set X := D₁ * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ)
  have hX : 0 < X := by positivity
  have hsqrt_le : Real.sqrt (336 * X) ≤ 168 * X := by
    calc Real.sqrt (336 * X) ≤ Real.sqrt ((168 * X) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 168 * X := Real.sqrt_sq (by positivity)
  rw [adamC5Paper_def, adamC5Repaired_def]
  refine min_le_min le_rfl ?_
  rw [show 168 * D₁ * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ) = 168 * X by
      dsimp only [X]; ring,
    show 336 * D₁ * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ) = 336 * X by
      dsimp only [X]; ring]
  exact div_le_div_of_nonneg_left h4.le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le

theorem adamC6_pos {d : ℕ} {L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1) (hζ : 0 < ζ)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄) (hC₅ : 0 < C₅) :
    0 < adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ := by
  obtain ⟨_, hC₁, hC₂, hC₃, hC₄, h1β₁, h4, hd_pos⟩ :=
    adam_constants_pos_aux hd hL₀ hL₁ hβ₁ hβ hβ₂1 hα₄
  have hv_pos : 0 < D₀ + ‖v₀‖ := add_pos_of_pos_of_nonneg hD₀ (norm_nonneg v₀)
  rw [adamC6_def]
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))

/-! ### 3. Pure algebraic bounds for Appendices G and H -/

/-- Inner `L₁` coupling factor bound `L₁ ((1 - C₁) / C₁) η √d ((1 - β₁) / (√(1 - β₂) C₂)) ≤ 1`
from the second branch of `adamLambda4`. -/
theorem adam_inner_le_one {d : ℕ} {L₁ D₁ η β₁ β₂ α₀ : ℝ}
    (hd : 0 < d) (hL₁ : 0 < L₁) (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1)
    (hη_le : η ≤ adamLambda4 d L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂)) :
    L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
      ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) ≤ 1 := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ
  have h1C₁ : 0 < 1 - adamC1 β₁ β₂ := sub_pos.mpr (adamC1_lt_one hβ₁ hβ₂)
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [lt_trans (sq_lt_of_lt_sqrt hβ₁.le hβ) hβ₂1]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [adamLambda4_def] at hη_le
  have hη2 : η ≤ adamC1 β₁ β₂ * adamC2 β₁ β₂ /
      (Real.sqrt (d : ℝ) * L₁ * (1 - adamC1 β₁ β₂) * (1 - β₁)) * Real.sqrt (1 - β₂) :=
    le_trans hη_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
  set c1 := adamC1 β₁ β₂; set c2 := adamC2 β₁ β₂
  have hmul := mul_le_mul_of_nonneg_right hη2
    (show 0 ≤ Real.sqrt (d : ℝ) * L₁ * (1 - c1) * (1 - β₁) by positivity)
  have hrhs : c1 * c2 / (Real.sqrt (d : ℝ) * L₁ * (1 - c1) * (1 - β₁)) * Real.sqrt (1 - β₂) *
      (Real.sqrt (d : ℝ) * L₁ * (1 - c1) * (1 - β₁)) = c1 * c2 * Real.sqrt (1 - β₂) := by
    field_simp [(Real.sqrt_pos.mpr hd_pos).ne', hL₁.ne', h1C₁.ne', h1β₁.ne']
  have hrew : L₁ * ((1 - c1) / c1) * η * Real.sqrt (d : ℝ) *
      ((1 - β₁) / (Real.sqrt (1 - β₂) * c2)) =
      η * (Real.sqrt (d : ℝ) * L₁ * (1 - c1) * (1 - β₁)) / (c1 * c2 * Real.sqrt (1 - β₂)) := by
    field_simp [hC₁.ne', hC₂.ne', (Real.sqrt_pos.mpr h1β₂).ne']
  rw [hrew, div_le_one (by positivity)]
  linarith only [hmul, hrhs]

/-- Lower bound `η (1 - β₁) / (7 C₁)` on the combined left-hand-side gradient coefficient under
the Adam parameter constraints on `α₀, α₁, α₃, α₄, η, β₂`. -/
theorem adam_lhs_coeff_ge
    {d : ℕ} {L₁ D₁ η β₁ β₂ ζ α₀ α₁ α₃ α₄ : ℝ}
    (hd : 0 < d) (hL₁ : 0 < L₁) (hD₁ : 0 < D₁) (hη : 0 < η) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 21 / (2 * adamC2 β₁ β₂) ≤ α₀)
    (hα₁ : 21 * α₀ / (2 * adamC2 β₁ β₂) ≤ α₁)
    (hα₃ : 7 * β₁ * Real.sqrt ζ / (2 * adamC2 β₁ β₂) ≤ α₃)
    (hα₄ : 14 * L₁ * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁)) ≤ α₄)
    (hη_le : η ≤ adamLambda4 d L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂))
    (hβ₂_le : 1 - β₂ ≤ 2 * adamC2 β₁ β₂ / (7 * α₀ * D₁)) :
    η * (1 - β₁) / (7 * adamC1 β₁ β₂) ≤
      η * (1 - β₁) / adamC1 β₁ β₂ -
        η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂) *
          (1 / (2 * α₀) + α₀ / (2 * α₁) +
            η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
              (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) -
        η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * adamC1 β₁ β₂ * adamC2 β₁ β₂) -
        η * L₁ * (1 - adamC1 β₁ β₂) ^ 2 / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
        η * L₁ * (1 - adamC1 β₁ β₂) / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
        (η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) * (α₀ * D₁ * (1 - β₂) / 2) -
        (Real.sqrt (d : ℝ) * L₁ / 2) *
          (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
            ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
          (η / (α₄ * adamC1 β₁ β₂ ^ 2) +
            η * (2 - adamC1 β₁ β₂) ^ 2 / (α₄ * adamC1 β₁ β₂ ^ 2)) := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ
  have hC₁_lt : adamC1 β₁ β₂ < 1 := adamC1_lt_one hβ₁ hβ₂
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [lt_trans (sq_lt_of_lt_sqrt hβ₁.le hβ) hβ₂1]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hinner_le1 := adam_inner_le_one hd hL₁ hβ₁ hβ hβ₂1 hη_le
  rw [adamLambda4_def] at hη_le
  set c1 := adamC1 β₁ β₂; set c2 := adamC2 β₁ β₂
  have h1C₁ : 0 < 1 - c1 := sub_pos.mpr hC₁_lt
  have h2C₁ : 1 < 2 - c1 := by linarith only [hC₁_lt]
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le (by positivity) hα₀
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le (by positivity) hα₁
  have hα₃_pos : 0 < α₃ := lt_of_lt_of_le (by positivity) hα₃
  have hα₄_pos : 0 < α₄ := lt_of_lt_of_le (by positivity) hα₄
  have hη1 : η ≤ c2 ^ 2 / (21 * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁)) *
      Real.sqrt (1 - β₂) :=
    le_trans hη_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
  set M := η * (1 - β₁) / c1
  have hM : 0 < M := by positivity
  have hb1 : 1 / (2 * α₀ * c2) ≤ 1 / 21 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(div_le_iff₀ (show 0 < 2 * c2 by positivity)).mp hα₀]
  have hb2 : α₀ / (2 * α₁ * c2) ≤ 1 / 21 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(div_le_iff₀ (show 0 < 2 * c2 by positivity)).mp hα₁]
  have hb3 : η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
      (Real.sqrt (1 - β₂) * c2 ^ 2) ≤ 1 / 21 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hm := mul_le_mul_of_nonneg_right hη1
      (show 0 ≤ 21 * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) by positivity)
    have hr : c2 ^ 2 / (21 * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁)) * Real.sqrt (1 - β₂) *
        (21 * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁)) = Real.sqrt (1 - β₂) * c2 ^ 2 := by
      field_simp [hα₀_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne', hD₁.ne', hL₁.ne', h1β₁.ne']
    linarith only [hm, hr]
  have ht123 : η * (1 - β₁) / (c1 * c2) * (1 / (2 * α₀) + α₀ / (2 * α₁) +
      η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) / (Real.sqrt (1 - β₂) * c2)) ≤ M / 7 := by
    rw [show η * (1 - β₁) / (c1 * c2) * (1 / (2 * α₀) + α₀ / (2 * α₁) +
        η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) / (Real.sqrt (1 - β₂) * c2)) =
        M * (1 / (2 * α₀ * c2) + α₀ / (2 * α₁ * c2) +
          η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) / (Real.sqrt (1 - β₂) * c2 ^ 2)) by
      dsimp only [M]
      field_simp [hC₁.ne', hC₂.ne', hα₀_pos.ne', hα₁_pos.ne', (Real.sqrt_pos.mpr h1β₂).ne']]
    have hb123 : 1 / (2 * α₀ * c2) + α₀ / (2 * α₁ * c2) +
        η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) / (Real.sqrt (1 - β₂) * c2 ^ 2) ≤
          1 / 7 := by
      linarith only [hb1, hb2, hb3]
    linarith only [mul_le_mul_of_nonneg_left hb123 hM.le]
  have ht4 : η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * c1 * c2) ≤ M / 7 := by
    have h4 : β₁ * Real.sqrt ζ / (2 * α₃ * c2) ≤ 1 / 7 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [(div_le_iff₀ (show 0 < 2 * c2 by positivity)).mp hα₃]
    rw [show η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * c1 * c2) =
        M * (β₁ * Real.sqrt ζ / (2 * α₃ * c2)) by
      dsimp only [M]; field_simp [hC₁.ne', hC₂.ne', hα₃_pos.ne']]
    linarith only [mul_le_mul_of_nonneg_left h4 hM.le]
  have ht5 : (η * (1 - β₁) / (c1 * c2)) * (α₀ * D₁ * (1 - β₂) / 2) ≤ M / 7 := by
    have h5 : α₀ * D₁ * (1 - β₂) / (2 * c2) ≤ 1 / 7 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [(le_div_iff₀ (show 0 < 7 * α₀ * D₁ by positivity)).mp hβ₂_le]
    rw [show (η * (1 - β₁) / (c1 * c2)) * (α₀ * D₁ * (1 - β₂) / 2) =
        M * (α₀ * D₁ * (1 - β₂) / (2 * c2)) by
      dsimp only [M]; field_simp [hC₁.ne', hC₂.ne']]
    linarith only [mul_le_mul_of_nonneg_left h5 hM.le]
  set P := η * Real.sqrt (d : ℝ) * L₁ / (α₄ * c1 ^ 2)
  have hP : P ≤ M / (14 * (2 - c1) ^ 2) := by
    have h4 := (div_le_iff₀ (show 0 < c1 * (1 - β₁) by positivity)).mp hα₄
    dsimp only [P, M]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show η * (1 - β₁) / c1 * (α₄ * c1 ^ 2) = η * (α₄ * (c1 * (1 - β₁))) by
      field_simp [hC₁.ne']]
    linarith only [mul_le_mul_of_nonneg_left h4 hη.le]
  have h6a : η * L₁ * (1 - c1) ^ 2 / (2 * α₄ * c1 ^ 2) ≤ (1 / 2) * (1 - c1) ^ 2 * P := by
    have hm := mul_le_mul_of_nonneg_left hsd_ge1
      (show 0 ≤ η * L₁ * (1 - c1) ^ 2 / (2 * α₄ * c1 ^ 2) by positivity)
    have hr : η * L₁ * (1 - c1) ^ 2 / (2 * α₄ * c1 ^ 2) * Real.sqrt (d : ℝ) =
        (1 / 2) * (1 - c1) ^ 2 * P := by dsimp only [P]; field_simp [hα₄_pos.ne', hC₁.ne']
    linarith only [hm, hr]
  have h6b : η * L₁ * (1 - c1) / (2 * α₄ * c1 ^ 2) ≤ (1 / 2) * (1 - c1) * P := by
    have hm := mul_le_mul_of_nonneg_left hsd_ge1
      (show 0 ≤ η * L₁ * (1 - c1) / (2 * α₄ * c1 ^ 2) by positivity)
    have hr : η * L₁ * (1 - c1) / (2 * α₄ * c1 ^ 2) * Real.sqrt (d : ℝ) =
        (1 / 2) * (1 - c1) * P := by dsimp only [P]; field_simp [hα₄_pos.ne', hC₁.ne']
    linarith only [hm, hr]
  have h6c : (Real.sqrt (d : ℝ) * L₁ / 2) *
      (1 + L₁ * ((1 - c1) / c1) * η * Real.sqrt (d : ℝ) *
        ((1 - β₁) / (Real.sqrt (1 - β₂) * c2))) *
      (η / (α₄ * c1 ^ 2) + η * (2 - c1) ^ 2 / (α₄ * c1 ^ 2)) ≤ (1 + (2 - c1) ^ 2) * P := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 + L₁ * ((1 - c1) / c1) * η * Real.sqrt (d : ℝ) *
      ((1 - β₁) / (Real.sqrt (1 - β₂) * c2)) ≤ 2 by linarith only [hinner_le1])
      (show 0 ≤ Real.sqrt (d : ℝ) * L₁ / 2 by positivity)
    have h1' : (Real.sqrt (d : ℝ) * L₁ / 2) *
        (1 + L₁ * ((1 - c1) / c1) * η * Real.sqrt (d : ℝ) *
          ((1 - β₁) / (Real.sqrt (1 - β₂) * c2))) ≤ Real.sqrt (d : ℝ) * L₁ := by
      linarith only [h1]
    have h2 := mul_le_mul_of_nonneg_right h1'
      (show 0 ≤ η / (α₄ * c1 ^ 2) + η * (2 - c1) ^ 2 / (α₄ * c1 ^ 2) by positivity)
    have hr : Real.sqrt (d : ℝ) * L₁ * (η / (α₄ * c1 ^ 2) + η * (2 - c1) ^ 2 / (α₄ * c1 ^ 2)) =
        (1 + (2 - c1) ^ 2) * P := by dsimp only [P]; ring
    linarith only [h2, hr]
  have hpoly : (1 / 2) * (1 - c1) ^ 2 + (1 / 2) * (1 - c1) + (1 + (2 - c1) ^ 2) ≤
      6 * (2 - c1) ^ 2 := by nlinarith only [h1C₁, h2C₁]
  have hP_tot : ((1 / 2) * (1 - c1) ^ 2 + (1 / 2) * (1 - c1) + (1 + (2 - c1) ^ 2)) * P ≤
      3 * M / 7 := by
    have h1 := mul_le_mul hpoly hP (by dsimp only [P]; positivity) (by positivity)
    have hr : 6 * (2 - c1) ^ 2 * (M / (14 * (2 - c1) ^ 2)) = 3 * M / 7 := by
      have h2sq : (2 - c1) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith only [h2C₁])).ne'
      field_simp [h2sq]; ring
    linarith only [h1, hr]
  have hM7 : η * (1 - β₁) / (7 * c1) = M / 7 := by dsimp only [M]; field_simp [hC₁.ne']
  have hsumP : (1 / 2) * (1 - c1) ^ 2 * P + (1 / 2) * (1 - c1) * P + (1 + (2 - c1) ^ 2) * P =
      ((1 / 2) * (1 - c1) ^ 2 + (1 / 2) * (1 - c1) + (1 + (2 - c1) ^ 2)) * P := by ring
  linarith only [ht123, ht4, ht5, h6a, h6b, h6c, hP_tot, hM7, hsumP]

/-- Upper bound `ε` on the linear-in-`e` coefficient `A₁ + A₂` from `η ≤ C₅ (1 - β₂)` and
`1 - β₂ ≤ C₆ ε²`. -/
theorem adam_e_coeff_le_eps
    {d : ℕ} {L₀ L₁ D₀ D₁ η β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ ε : ℝ} {v₀ : EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₁ : 0 < D₁) (hη : 0 < η)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1)
    (hα₄ : 0 < α₄) (hC₅ : 0 < C₅) (hε : 0 < ε)
    (hη_C₅ : η ≤ C₅ * (1 - β₂))
    (hβ₂_C₆ : 1 - β₂ ≤ adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ * ε ^ 2) :
    14 * η * adamC3 d L₀ β₁ β₂ * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
        (adamC1 β₁ β₂ * Real.sqrt (1 - β₂)) +
      42 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) *
          Real.sqrt ((d : ℝ) * D₁) /
        ((1 - β₂) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2) ≤ ε := by
  obtain ⟨_, hC₁, _, hC₃, hC₄, h1β₁, h4, hd_pos⟩ :=
    adam_constants_pos_aux hd hL₀ hL₁ hβ₁ hβ hβ₂1 hα₄
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hC₆_6 : adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ ≤
      adamC1 β₁ β₂ ^ 2 / (784 * adamC3 d L₀ β₁ β₂ ^ 2 * C₅ ^ 2 * (1 - β₁) ^ 2 * (d : ℝ) * D₁) := by
    rw [adamC6_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hC₆_7 : adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ ≤
      (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 4 /
        (7056 * adamC1 β₁ β₂ ^ 2 * adamC4 d L₁ β₁ β₂ α₄ ^ 2 * C₅ ^ 4 * (d : ℝ) * D₁) := by
    rw [adamC6_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
  set c1 := adamC1 β₁ β₂; set c3 := adamC3 d L₀ β₁ β₂
  set c4 := adamC4 d L₁ β₁ β₂ α₄; set r4 := 1 - β₁ / Real.sqrt (Real.sqrt β₂)
  have hA1 : 14 * η * c3 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / (c1 * Real.sqrt (1 - β₂)) ≤
      ε / 2 := by
    have hη_div : η / Real.sqrt (1 - β₂) ≤ C₅ * Real.sqrt (1 - β₂) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr h1β₂)]
      calc η ≤ C₅ * (1 - β₂) := hη_C₅
        _ = C₅ * Real.sqrt (1 - β₂) * Real.sqrt (1 - β₂) := by
            rw [mul_assoc, Real.mul_self_sqrt h1β₂.le]
    have hsq1 : (14 * C₅ * c3 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / c1 *
        Real.sqrt (1 - β₂)) ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1β₂.le, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left
        (le_trans hβ₂_C₆ (mul_le_mul_of_nonneg_right hC₆_6 (sq_nonneg ε))) (by positivity))
        (le_of_eq ?_)
      field_simp [hC₁.ne', hC₃.ne', hC₅.ne', h1β₁.ne', hd_pos.ne', hD₁.ne']; ring
    have hstep := mul_le_mul_of_nonneg_left hη_div
      (show 0 ≤ 14 * c3 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / c1 by positivity)
    exact le_trans (by linarith only [hstep,
      show 14 * c3 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / c1 * (η / Real.sqrt (1 - β₂)) =
        14 * η * c3 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / (c1 * Real.sqrt (1 - β₂)) by ring,
      show 14 * c3 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / c1 * (C₅ * Real.sqrt (1 - β₂)) =
        14 * C₅ * c3 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / c1 * Real.sqrt (1 - β₂) by ring])
      (le_of_sq_le_sq hsq1 (by positivity))
  have hA2 : 42 * η ^ 2 * c1 * c4 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
      ((1 - β₂) * Real.sqrt (1 - β₂) * r4 ^ 2) ≤ ε / 2 := by
    have hη_div2 : η ^ 2 / ((1 - β₂) * Real.sqrt (1 - β₂)) ≤ C₅ ^ 2 * Real.sqrt (1 - β₂) := by
      rw [div_le_iff₀ (mul_pos h1β₂ (Real.sqrt_pos.mpr h1β₂))]
      calc η ^ 2 ≤ (C₅ * (1 - β₂)) ^ 2 := pow_le_pow_left₀ hη.le hη_C₅ 2
        _ = C₅ ^ 2 * (1 - β₂) * (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₂)) := by
            rw [Real.mul_self_sqrt h1β₂.le]; ring
        _ = C₅ ^ 2 * Real.sqrt (1 - β₂) * ((1 - β₂) * Real.sqrt (1 - β₂)) := by ring
    have hsq2 : (42 * C₅ ^ 2 * c1 * c4 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / r4 ^ 2 *
        Real.sqrt (1 - β₂)) ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1β₂.le]
      have hfac : (42 * C₅ ^ 2 * c1 * c4 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / r4 ^ 2) ^ 2 ≤
          1764 * c1 ^ 2 * c4 ^ 2 * C₅ ^ 4 * (d : ℝ) * D₁ / r4 ^ 4 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
          show (42 * C₅ ^ 2 * c1 * c4 * (1 - β₁)) ^ 2 * ((d : ℝ) * D₁) / (r4 ^ 2) ^ 2 =
            (1 - β₁) ^ 2 * (1764 * c1 ^ 2 * c4 ^ 2 * C₅ ^ 4 * (d : ℝ) * D₁ / r4 ^ 4) by ring]
        exact mul_le_of_le_one_left (by positivity) (by nlinarith only [hβ₁, h1β₁])
      refine le_trans (mul_le_mul hfac
        (le_trans hβ₂_C₆ (mul_le_mul_of_nonneg_right hC₆_7 (sq_nonneg ε))) h1β₂.le (by positivity))
        (le_of_eq ?_)
      field_simp [h4.ne', hC₁.ne', hC₄.ne', hC₅.ne', hd_pos.ne', hD₁.ne']; ring
    have hstep := mul_le_mul_of_nonneg_left hη_div2
      (show 0 ≤ 42 * c1 * c4 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / r4 ^ 2 by positivity)
    have hrew1 : 42 * c1 * c4 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / r4 ^ 2 *
        (η ^ 2 / ((1 - β₂) * Real.sqrt (1 - β₂))) =
        42 * η ^ 2 * c1 * c4 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
          ((1 - β₂) * Real.sqrt (1 - β₂) * r4 ^ 2) := by
      field_simp [h4.ne', h1β₂.ne', (Real.sqrt_pos.mpr h1β₂).ne']
    have hrew2 : 42 * c1 * c4 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / r4 ^ 2 *
        (C₅ ^ 2 * Real.sqrt (1 - β₂)) =
        42 * C₅ ^ 2 * c1 * c4 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / r4 ^ 2 *
          Real.sqrt (1 - β₂) := by ring
    exact le_trans (by linarith only [hstep, hrew1, hrew2])
      (le_of_sq_le_sq hsq2 (by positivity))
  linarith only [hA1, hA2]

/-- Upper bound `1 / 2` on the quadratic `e²` coefficient `(A₁ + A₂) * (2 √(d D₁) / √(1 - β₂))`
from `η ≤ C₅ (1 - β₂)` and `C₅ ≤ adamC5Repaired`. -/
theorem adam_e_coeff_mul_le_half
    {d : ℕ} {L₀ L₁ D₁ η β₁ β₂ α₄ C₅ : ℝ}
    (hd : 0 < d) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₁ : 0 < D₁) (hη : 0 < η)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1) (hα₄ : 0 < α₄)
    (hC₅_le : C₅ ≤ adamC5Repaired d L₀ L₁ D₁ β₁ β₂ α₄) (hη_C₅ : η ≤ C₅ * (1 - β₂)) :
    (14 * η * adamC3 d L₀ β₁ β₂ * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
        (adamC1 β₁ β₂ * Real.sqrt (1 - β₂)) +
      42 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) *
          Real.sqrt ((d : ℝ) * D₁) /
        ((1 - β₂) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2)) *
      (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) ≤ 1 / 2 := by
  obtain ⟨_, hC₁, _, hC₃, hC₄, h1β₁, h4, hd_pos⟩ :=
    adam_constants_pos_aux hd hL₀ hL₁ hβ₁ hβ hβ₂1 hα₄
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  rw [adamC5Repaired_def] at hC₅_le
  set c1 := adamC1 β₁ β₂; set c3 := adamC3 d L₀ β₁ β₂
  set c4 := adamC4 d L₁ β₁ β₂ α₄; set r4 := 1 - β₁ / Real.sqrt (Real.sqrt β₂)
  have hη_rat : η / (1 - β₂) ≤ C₅ := (div_le_iff₀ h1β₂).mpr hη_C₅
  have hB1 : (14 * η * c3 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / (c1 * Real.sqrt (1 - β₂))) *
      (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) ≤ 1 / 4 := by
    rw [show (14 * η * c3 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) / (c1 * Real.sqrt (1 - β₂))) *
        (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) =
        (η / (1 - β₂)) * (28 * c3 * (1 - β₁) * (d : ℝ) * D₁ / c1) by
      field_simp [hC₁.ne', (Real.sqrt_pos.mpr h1β₂).ne', h1β₂.ne']
      rw [Real.sq_sqrt (show 0 ≤ (d : ℝ) * D₁ by positivity), Real.sq_sqrt h1β₂.le]; ring]
    refine le_trans (mul_le_mul_of_nonneg_right
      (le_trans hη_rat (le_trans hC₅_le (min_le_left _ _))) (by positivity)) (le_of_eq ?_)
    field_simp [hC₁.ne', hC₃.ne', h1β₁.ne', hd_pos.ne', hD₁.ne']; ring
  have hB2 : (42 * η ^ 2 * c1 * c4 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
          ((1 - β₂) * Real.sqrt (1 - β₂) * r4 ^ 2)) *
      (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) ≤ 1 / 4 := by
    rw [show (42 * η ^ 2 * c1 * c4 * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
          ((1 - β₂) * Real.sqrt (1 - β₂) * r4 ^ 2)) *
        (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) =
        (η / (1 - β₂)) ^ 2 * (84 * D₁ * c1 * c4 * (1 - β₁) * (d : ℝ) / r4 ^ 2) by
      field_simp [h1β₂.ne', (Real.sqrt_pos.mpr h1β₂).ne', h4.ne']
      rw [Real.sq_sqrt (show 0 ≤ (d : ℝ) * D₁ by positivity), Real.sq_sqrt h1β₂.le]; ring]
    have hsq_rat : (η / (1 - β₂)) ^ 2 ≤ r4 ^ 2 / (336 * D₁ * c1 * c4 * (1 - β₁) * (d : ℝ)) := by
      calc (η / (1 - β₂)) ^ 2
          ≤ (r4 / Real.sqrt (336 * D₁ * c1 * c4 * (1 - β₁) * (d : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hη.le h1β₂.le)
              (le_trans hη_rat (le_trans hC₅_le (min_le_right _ _))) 2
        _ = r4 ^ 2 / (336 * D₁ * c1 * c4 * (1 - β₁) * (d : ℝ)) := by
            rw [div_pow, Real.sq_sqrt (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right hsq_rat (by positivity)) (le_of_eq ?_)
    field_simp [h4.ne', hD₁.ne', hC₁.ne', hC₄.ne', h1β₁.ne', hd_pos.ne']; ring
  linarith only [hB1, hB2]

/-- Nonnegativity of `2 d √(D₀ + ‖v₀‖) - ∑_i log(v_{0,i})` when `0 ≤ D₀` and `∀ i, 0 < v₀ i`. -/
theorem two_d_sqrt_sub_sum_log_nonneg {d : ℕ} {D₀ : ℝ} {v₀ : EuclideanSpace ℝ (Fin d)}
    (hD₀ : 0 ≤ D₀) (hv₀ : ∀ j, 0 < v₀ j) :
    0 ≤ 2 * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) - ∑ i : Fin d, Real.log (v₀ i) := by
  have hsum : ∑ i : Fin d, Real.log (v₀ i) ≤ 2 * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) := by
    calc ∑ i : Fin d, Real.log (v₀ i)
        ≤ ∑ _i : Fin d, 2 * Real.sqrt (D₀ + ‖v₀‖) := Finset.sum_le_sum fun i _ => by
            have h1 := log_le_two_mul_sqrt (hv₀ i)
            have h2 := Real.sqrt_le_sqrt (show v₀ i ≤ D₀ + ‖v₀‖ by linarith [apply_le_norm v₀ i])
            linarith only [h1, h2]
      _ = 2 * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith only [hsum]

private lemma mul_le_eps_sq_div_six {A B C C₆ ε : ℝ} (hA : 0 ≤ A) (hBC : B ≤ C₆ * ε ^ 2)
    (hC₆ : C₆ ≤ C) (heq : A * C = 1 / 6) : A * B ≤ ε ^ 2 / 6 := by
  have h1 := mul_le_mul_of_nonneg_left
    (le_trans hBC (mul_le_mul_of_nonneg_right hC₆ (sq_nonneg ε))) hA
  rw [show A * (C * ε ^ 2) = (A * C) * ε ^ 2 by ring, heq] at h1
  linarith only [h1]

/-- Upper bound `ε²` on the eight constant terms in the rearranged Adam Stage I average bound
under the schedule conditions on `η`, `1 - β₂`, and `T`. -/
theorem adam_const_terms_le_eps_sq
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₁ v₀ : EuclideanSpace ℝ (Fin d)}
    {L₀ L₁ D₀ D₁ η β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ ε : ℝ} {T : ℕ}
    (hd : 0 < d) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hη : 0 < η) (hv₀ : ∀ j, 0 < v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    (hC₅ : 0 < C₅) (hε : 0 < ε) (hT_pos : 0 < T)
    (hη_C₅ : η ≤ C₅ * (1 - β₂))
    (hβ₂_C₆ : 1 - β₂ ≤ adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ * ε ^ 2)
    (hT1 : 126 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ /
      (η * (1 - β₁) * ε ^ 2) ≤ (T : ℝ))
    (hT2 : adamLambda5 d L₀ D₀ β₁ β₂ C₅ v₀ / ε ^ 2 ≤ (T : ℝ))
    (hT3 : adamLambda6 d L₁ D₀ β₁ β₂ α₄ C₅ v₀ / ε ^ 2 ≤ (T : ℝ)) :
    (1 / (T : ℝ)) *
        (7 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ / (η * (1 - β₁)) +
          7 * η * adamC3 d L₀ β₁ β₂ * (1 - β₁) / (adamC1 β₁ β₂ * (1 - β₂)) *
            (2 * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) - ∑ i : Fin d, Real.log (v₀ i)) +
          14 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ) /
            ((1 - β₂) ^ 2 * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2) *
            Real.sqrt (D₀ + ‖v₀‖)) +
      7 * α₀ * (d : ℝ) * D₀ * (1 - β₂) / (2 * adamC2 β₁ β₂ * Real.sqrt ζ) +
      7 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * (d : ℝ) ^ 2 * (1 - β₁) ^ 2 /
        (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ) +
      7 * α₃ * β₁ * (1 - β₂) * (d : ℝ) / (2 * adamC2 β₁ β₂) +
      14 * η * (d : ℝ) * adamC3 d L₀ β₁ β₂ * (1 - β₁) / adamC1 β₁ β₂ +
      14 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ) *
          Real.sqrt (D₀ + ‖v₀‖) /
        ((1 - β₂) * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2) ≤ ε ^ 2 := by
  obtain ⟨_, hC₁, hC₂, hC₃, hC₄, h1β₁, h4, hd_pos⟩ :=
    adam_constants_pos_aux hd hL₀ hL₁ hβ₁ hβ hβ₂1 hα₄
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hv_pos : 0 < D₀ + ‖v₀‖ := add_pos_of_pos_of_nonneg hD₀ (norm_nonneg v₀)
  have hlog_nn := two_d_sqrt_sub_sum_log_nonneg hD₀.le hv₀
  set c1 := adamC1 β₁ β₂; set c2 := adamC2 β₁ β₂; set c3 := adamC3 d L₀ β₁ β₂
  set c4 := adamC4 d L₁ β₁ β₂ α₄; set r4 := 1 - β₁ / Real.sqrt (Real.sqrt β₂)
  set Δ := adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀
  set Slog := 2 * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) - ∑ i : Fin d, Real.log (v₀ i)
  set C₆ := adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀
  have hC₆_1 : C₆ ≤ c2 * Real.sqrt ζ / (21 * α₀ * (d : ℝ) * D₀) := by
    dsimp only [C₆]; rw [adamC6_def]; exact min_le_left _ _
  have hC₆_2 : C₆ ≤ c2 ^ 3 * Real.sqrt ζ /
      (21 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * (1 - β₁) ^ 2 * (d : ℝ) ^ 2 * C₅ ^ 2) := by
    dsimp only [C₆]; rw [adamC6_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hC₆_3 : C₆ ≤ c2 / (21 * α₃ * (d : ℝ) * β₁) := by
    dsimp only [C₆]; rw [adamC6_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hC₆_4 : C₆ ≤ c1 / (84 * c3 * C₅ * (d : ℝ) * (1 - β₁)) := by
    dsimp only [C₆]; rw [adamC6_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hC₆_5 : C₆ ≤
      r4 ^ 2 / (84 * c1 * c4 * C₅ ^ 2 * (1 - β₁) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖)) := by
    dsimp only [C₆]; rw [adamC6_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  rw [adamLambda5_def] at hT2; rw [adamLambda6_def] at hT3
  have hη_rat : η / (1 - β₂) ≤ C₅ := (div_le_iff₀ h1β₂).mpr hη_C₅
  have hη_sq_rat : η ^ 2 / (1 - β₂) ≤ C₅ ^ 2 * (1 - β₂) := by
    rw [div_le_iff₀ h1β₂]
    linarith only [pow_le_pow_left₀ hη.le hη_C₅ 2,
      show (C₅ * (1 - β₂)) ^ 2 = C₅ ^ 2 * (1 - β₂) * (1 - β₂) by ring]
  have hη_sq_rat2 : η ^ 2 / (1 - β₂) ^ 2 ≤ C₅ ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ (div_nonneg hη.le h1β₂.le) hη_rat 2
  have ht1 : (1 / (T : ℝ)) * (7 * c1 * Δ / (η * (1 - β₁))) ≤ ε ^ 2 / 18 := by
    have hm := (div_le_iff₀ (show 0 < η * (1 - β₁) * ε ^ 2 by positivity)).mp hT1
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hT_r (by norm_num),
      show 7 * c1 * Δ / (η * (1 - β₁)) * 18 = 126 * c1 * Δ / (η * (1 - β₁)) by ring,
      div_le_iff₀ (mul_pos hη h1β₁)]
    linarith only [hm]
  have ht2 : (1 / (T : ℝ)) * (7 * η * c3 * (1 - β₁) / (c1 * (1 - β₂)) * Slog) ≤ ε ^ 2 / 18 := by
    have hnum := mul_le_mul_of_nonneg_right hη_rat
      (show 0 ≤ 7 * c3 * (1 - β₁) / c1 * Slog by positivity)
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hT_r (by norm_num)]
    linarith only [hnum, (div_le_iff₀ (sq_pos_of_pos hε)).mp hT2,
      show (η / (1 - β₂)) * (7 * c3 * (1 - β₁) / c1 * Slog) =
        7 * η * c3 * (1 - β₁) / (c1 * (1 - β₂)) * Slog by field_simp [hC₁.ne', h1β₂.ne'],
      show C₅ * (7 * c3 * (1 - β₁) / c1 * Slog) * 18 = (126 * c3 * C₅ * (1 - β₁) / c1) * Slog by
        ring]
  have ht3 : (1 / (T : ℝ)) * (14 * η ^ 2 * c1 * c4 * (1 - β₁) * (d : ℝ) /
      ((1 - β₂) ^ 2 * r4 ^ 2) * Real.sqrt (D₀ + ‖v₀‖)) ≤ ε ^ 2 / 18 := by
    have hnum := mul_le_mul_of_nonneg_right hη_sq_rat2
      (show 0 ≤ 14 * c1 * c4 * (1 - β₁) * (d : ℝ) / r4 ^ 2 * Real.sqrt (D₀ + ‖v₀‖) by positivity)
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hT_r (by norm_num)]
    linarith only [hnum, (div_le_iff₀ (sq_pos_of_pos hε)).mp hT3,
      show (η ^ 2 / (1 - β₂) ^ 2) *
          (14 * c1 * c4 * (1 - β₁) * (d : ℝ) / r4 ^ 2 * Real.sqrt (D₀ + ‖v₀‖)) =
        14 * η ^ 2 * c1 * c4 * (1 - β₁) * (d : ℝ) / ((1 - β₂) ^ 2 * r4 ^ 2) *
          Real.sqrt (D₀ + ‖v₀‖) by field_simp [h1β₂.ne', h4.ne'],
      show C₅ ^ 2 * (14 * c1 * c4 * (1 - β₁) * (d : ℝ) / r4 ^ 2 * Real.sqrt (D₀ + ‖v₀‖)) * 18 =
        252 * C₅ ^ 2 * c1 * c4 * (1 - β₁) * (d : ℝ) / r4 ^ 2 * Real.sqrt (D₀ + ‖v₀‖) by ring]
  have ht4 : 7 * α₀ * (d : ℝ) * D₀ * (1 - β₂) / (2 * c2 * Real.sqrt ζ) ≤ ε ^ 2 / 6 := by
    rw [show 7 * α₀ * (d : ℝ) * D₀ * (1 - β₂) / (2 * c2 * Real.sqrt ζ) =
      (7 * α₀ * (d : ℝ) * D₀ / (2 * c2 * Real.sqrt ζ)) * (1 - β₂) by ring]
    exact mul_le_eps_sq_div_six (by positivity) hβ₂_C₆ hC₆_1
      (by field_simp [hC₂.ne', (Real.sqrt_pos.mpr hζ).ne', hα₀.ne', hd_pos.ne', hD₀.ne']; ring)
  have ht5 : 7 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * (d : ℝ) ^ 2 * (1 - β₁) ^ 2 /
      (2 * (1 - β₂) * c2 ^ 3 * Real.sqrt ζ) ≤ ε ^ 2 / 6 := by
    have h1 := mul_le_mul_of_nonneg_right hη_sq_rat
      (show 0 ≤ 7 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * (d : ℝ) ^ 2 * (1 - β₁) ^ 2 /
        (2 * c2 ^ 3 * Real.sqrt ζ) by positivity)
    have h2 := mul_le_eps_sq_div_six (A := 7 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * (d : ℝ) ^ 2 *
      (1 - β₁) ^ 2 * C₅ ^ 2 / (2 * c2 ^ 3 * Real.sqrt ζ)) (by positivity) hβ₂_C₆ hC₆_2
      (by field_simp [hC₂.ne', (Real.sqrt_pos.mpr hζ).ne', hα₀.ne', hα₁.ne', hD₁.ne', hL₀.ne',
        h1β₁.ne', hd_pos.ne', hC₅.ne']; ring)
    linarith only [h1, h2,
      show (η ^ 2 / (1 - β₂)) * (7 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * (d : ℝ) ^ 2 * (1 - β₁) ^ 2 /
          (2 * c2 ^ 3 * Real.sqrt ζ)) =
        7 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * (d : ℝ) ^ 2 * (1 - β₁) ^ 2 /
          (2 * (1 - β₂) * c2 ^ 3 * Real.sqrt ζ) by
        field_simp [h1β₂.ne', hC₂.ne', (Real.sqrt_pos.mpr hζ).ne'],
      show C₅ ^ 2 * (1 - β₂) * (7 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * (d : ℝ) ^ 2 * (1 - β₁) ^ 2 /
          (2 * c2 ^ 3 * Real.sqrt ζ)) =
        (7 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * (d : ℝ) ^ 2 * (1 - β₁) ^ 2 * C₅ ^ 2 /
          (2 * c2 ^ 3 * Real.sqrt ζ)) * (1 - β₂) by ring]
  have ht6 : 7 * α₃ * β₁ * (1 - β₂) * (d : ℝ) / (2 * c2) ≤ ε ^ 2 / 6 := by
    rw [show 7 * α₃ * β₁ * (1 - β₂) * (d : ℝ) / (2 * c2) =
      (7 * α₃ * β₁ * (d : ℝ) / (2 * c2)) * (1 - β₂) by ring]
    exact mul_le_eps_sq_div_six (by positivity) hβ₂_C₆ hC₆_3
      (by field_simp [hC₂.ne', hα₃.ne', hd_pos.ne', hβ₁.ne']; ring)
  have ht7 : 14 * η * (d : ℝ) * c3 * (1 - β₁) / c1 ≤ ε ^ 2 / 6 := by
    have h1 := mul_le_mul_of_nonneg_right hη_C₅
      (show 0 ≤ 14 * (d : ℝ) * c3 * (1 - β₁) / c1 by positivity)
    have h2 := mul_le_eps_sq_div_six (A := 14 * c3 * C₅ * (d : ℝ) * (1 - β₁) / c1)
      (by positivity) hβ₂_C₆ hC₆_4
      (by field_simp [hC₁.ne', hC₃.ne', hC₅.ne', hd_pos.ne', h1β₁.ne']; ring)
    linarith only [h1, h2,
      show η * (14 * (d : ℝ) * c3 * (1 - β₁) / c1) = 14 * η * (d : ℝ) * c3 * (1 - β₁) / c1 by ring,
      show C₅ * (1 - β₂) * (14 * (d : ℝ) * c3 * (1 - β₁) / c1) =
        (14 * c3 * C₅ * (d : ℝ) * (1 - β₁) / c1) * (1 - β₂) by ring]
  have ht8 : 14 * η ^ 2 * c1 * c4 * (1 - β₁) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) /
      ((1 - β₂) * r4 ^ 2) ≤ ε ^ 2 / 6 := by
    have h1 := mul_le_mul_of_nonneg_right hη_sq_rat
      (show 0 ≤ 14 * c1 * c4 * (1 - β₁) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) / r4 ^ 2 by positivity)
    have h2 := mul_le_eps_sq_div_six
      (A := 14 * c1 * c4 * C₅ ^ 2 * (1 - β₁) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) / r4 ^ 2)
      (by positivity) hβ₂_C₆ hC₆_5
      (by field_simp [h4.ne', hC₁.ne', hC₄.ne', hC₅.ne', h1β₁.ne', hd_pos.ne',
        (Real.sqrt_pos.mpr hv_pos).ne']; ring)
    linarith only [h1, h2,
      show (η ^ 2 / (1 - β₂)) *
          (14 * c1 * c4 * (1 - β₁) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) / r4 ^ 2) =
        14 * η ^ 2 * c1 * c4 * (1 - β₁) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) /
          ((1 - β₂) * r4 ^ 2) by field_simp [h1β₂.ne', h4.ne'],
      show C₅ ^ 2 * (1 - β₂) *
          (14 * c1 * c4 * (1 - β₁) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) / r4 ^ 2) =
        (14 * c1 * c4 * C₅ ^ 2 * (1 - β₁) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) / r4 ^ 2) *
          (1 - β₂) by ring]
  have h1T : (1 / (T : ℝ)) * (7 * c1 * Δ / (η * (1 - β₁)) +
      7 * η * c3 * (1 - β₁) / (c1 * (1 - β₂)) * Slog +
      14 * η ^ 2 * c1 * c4 * (1 - β₁) * (d : ℝ) / ((1 - β₂) ^ 2 * r4 ^ 2) *
        Real.sqrt (D₀ + ‖v₀‖)) ≤ ε ^ 2 / 6 := by
    rw [mul_add, mul_add]; linarith only [ht1, ht2, ht3]
  linarith only [h1T, ht4, ht5, ht6, ht7, ht8]

/-- When `β₂ ≤ 1 / 2`, the bounds `1 - β₂ ≤ 2 C₂ / (7 α₀ D₁)`, `1 - β₂ ≤ C₆ ε²`, and
`α₀ ≥ 21 / (2 C₂)` force `D₁ < 1 / 2` and `2 d D₀ / √ζ ≤ ε²`. -/
theorem adam_beta2_le_half_bounds
    {d : ℕ} {L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ ε : ℝ} {v₀ : EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂_le_half : β₂ ≤ 1 / 2)
    (hα₀ : 21 / (2 * adamC2 β₁ β₂) ≤ α₀)
    (hβ₂_le : 1 - β₂ ≤ 2 * adamC2 β₁ β₂ / (7 * α₀ * D₁))
    (hβ₂_C₆ : 1 - β₂ ≤ adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ * ε ^ 2) :
    D₁ < 1 / 2 ∧ 2 * (d : ℝ) * D₀ / Real.sqrt ζ ≤ ε ^ 2 := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ
  have hC₂_lt : adamC2 β₁ β₂ < 1 := adamC2_lt_one hβ₁ hβ₂
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le (by positivity) hα₀
  have hα₀_gt : 21 / 2 < α₀ := by
    have h1 := (div_le_iff₀ (show 0 < 2 * adamC2 β₁ β₂ by positivity)).mp hα₀
    nlinarith only [h1, hC₂, hC₂_lt]
  have hD₁_lt : D₁ < 1 / 2 := by
    have h1 := (le_div_iff₀ (show 0 < 7 * α₀ * D₁ by positivity)).mp
      (le_trans (show (1 / 2 : ℝ) ≤ 1 - β₂ by linarith only [hβ₂_le_half]) hβ₂_le)
    nlinarith only [h1, hα₀_gt, hC₂, hC₂_lt, hD₁]
  have hC₆_1 : adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ ≤
      adamC2 β₁ β₂ * Real.sqrt ζ / (21 * α₀ * (d : ℝ) * D₀) := by
    rw [adamC6_def]; exact min_le_left _ _
  have hC₆_b : adamC2 β₁ β₂ * Real.sqrt ζ / (21 * α₀ * (d : ℝ) * D₀) ≤
      Real.sqrt ζ / (4 * (d : ℝ) * D₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : adamC2 β₁ β₂ * (4 * (d : ℝ) * D₀) ≤ 21 * α₀ * (d : ℝ) * D₀ := by
      nlinarith only [hC₂_lt, hα₀_gt, mul_pos hd_pos hD₀]
    linarith only [mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg ζ)]
  have hhalf_le : (1 / 2 : ℝ) ≤ Real.sqrt ζ / (4 * (d : ℝ) * D₀) * ε ^ 2 :=
    le_trans (show (1 / 2 : ℝ) ≤ 1 - β₂ by linarith only [hβ₂_le_half])
      (le_trans hβ₂_C₆ (mul_le_mul_of_nonneg_right (le_trans hC₆_1 hC₆_b) (sq_nonneg ε)))
  have hε_sq : 2 * (d : ℝ) * D₀ / Real.sqrt ζ ≤ ε ^ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hζ)]
    have hm := mul_le_mul_of_nonneg_left hhalf_le (show 0 ≤ 4 * (d : ℝ) * D₀ by positivity)
    linarith only [hm, show 4 * (d : ℝ) * D₀ * (Real.sqrt ζ / (4 * (d : ℝ) * D₀) * ε ^ 2) =
      ε ^ 2 * Real.sqrt ζ by field_simp [hd_pos.ne', hD₀.ne']]
  exact ⟨hD₁_lt, hε_sq⟩

/-- Pointwise Young inequality helper used in the conditional additional descent bound. -/
private lemma young_div_sqrt_le {gx m v vPrev β₂ ζ η R α₄ : ℝ}
    (hvPrev : 0 ≤ vPrev) (hv_ge : β₂ * vPrev ≤ v) (hβ₂ : 0 ≤ β₂) (hζ : 0 < ζ)
    (hη : 0 ≤ η) (hα₄ : 0 < α₄) :
    R * |gx| * (η * |m| / Real.sqrt (v + ζ)) ≤
      (η / (2 * α₄)) * (gx ^ 2 / Real.sqrt (β₂ * vPrev + ζ)) +
        (α₄ * η * R ^ 2 / 2) * (m ^ 2 / Real.sqrt (v + ζ)) := by
  have hv_pos : 0 < v + ζ := by linarith only [hv_ge, mul_nonneg hβ₂ hvPrev, hζ]
  have hs_v : 0 < Real.sqrt (v + ζ) := Real.sqrt_pos.mpr hv_pos
  have hs_p : 0 < Real.sqrt (β₂ * vPrev + ζ) := Real.sqrt_pos.mpr (by positivity)
  have hab : R * |gx| * |m| ≤ (1 / (2 * α₄)) * gx ^ 2 + (α₄ * R ^ 2 / 2) * m ^ 2 := by
    have hsq : 0 ≤ (|gx| / Real.sqrt α₄ - Real.sqrt α₄ * R * |m|) ^ 2 := sq_nonneg _
    have hexp : (|gx| / Real.sqrt α₄ - Real.sqrt α₄ * R * |m|) ^ 2 =
        gx ^ 2 / α₄ - 2 * (R * |gx| * |m|) + α₄ * R ^ 2 * m ^ 2 := by
      rw [sub_sq, div_pow, mul_pow, mul_pow, Real.sq_sqrt hα₄.le, sq_abs, sq_abs]
      have hmid : 2 * (|gx| / Real.sqrt α₄) * (Real.sqrt α₄ * R * |m|) = 2 * (R * |gx| * |m|) := by
        field_simp [(Real.sqrt_pos.mpr hα₄).ne']
      linarith only [hmid]
    rw [show (1 / (2 * α₄)) * gx ^ 2 = (gx ^ 2 / α₄) / 2 by field_simp [hα₄.ne']]
    linarith only [hsq, hexp]
  have hm := mul_le_mul_of_nonneg_left hab (div_nonneg hη hs_v.le)
  have hden : gx ^ 2 / Real.sqrt (v + ζ) ≤ gx ^ 2 / Real.sqrt (β₂ * vPrev + ζ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hs_p (Real.sqrt_le_sqrt (by linarith only [hv_ge]))
  have hg := mul_le_mul_of_nonneg_left hden (show 0 ≤ η / (2 * α₄) by positivity)
  have hrl : η / Real.sqrt (v + ζ) * (R * |gx| * |m|) =
      R * |gx| * (η * |m| / Real.sqrt (v + ζ)) := by ring
  have hrr : η / Real.sqrt (v + ζ) * ((1 / (2 * α₄)) * gx ^ 2 + (α₄ * R ^ 2 / 2) * m ^ 2) =
      (η / (2 * α₄)) * (gx ^ 2 / Real.sqrt (v + ζ)) +
        (α₄ * η * R ^ 2 / 2) * (m ^ 2 / Real.sqrt (v + ζ)) := by ring
  linarith only [hm, hg, hrl, hrr]

namespace IsCoordAffineNoiseVariance

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {κ : ℕ → Ω → Measure Ω}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {D₀ D₁ η β₁ β₂ ζ : ℝ}
  {x₁ v₀ : EuclideanSpace ℝ (Fin d)}
  {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-! ### 4. Second-order and additional descent terms -/

private lemma integrable_norm_du_mul_abs_du
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    (k : ℕ) (ω : Ω) (i : Fin d) :
    Integrable (fun ω' =>
      ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) -
          adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)‖ *
        |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i -
          adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1) i|) (κ (k + 1) ω) := by
  have := h.isProb (Nat.succ_pos k) ω
  have hproj : Continuous (fun y : EuclideanSpace ℝ (Fin d) => y i) :=
    (continuous_apply i).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
  exact h.integrable_comp_adamAuxIter
    (F := fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y - adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)‖ *
        |y i - adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1) i|)
    ((continuous_id.sub continuous_const).norm.mul (hproj.sub continuous_const).abs)
    hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 (k + 2)

/-- Shared conditional bound on `∑_i 𝔼[‖u_{t+1} - u_t‖ |u_{t+1,i} - u_{t,i}| | ℱ_t]`
used in both the second-order `L₀` and additional `L₁` descent estimates for Adam. -/
private lemma sum_cond_norm_du_mul_abs_du_le
    (hd : 0 < d) (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ∑ i : Fin d,
        ∫ ω', ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
              adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t‖ *
            |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
              adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t i| ∂(κ t ω) ≤
      ∑ i : Fin d,
        (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2 *
            ∫ ω', (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) +
          2 * Real.sqrt (d : ℝ) * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 *
            (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  have := h.isProb (Nat.succ_pos k) ω
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ (lt_sqrt_of_sq_lt hβ₁.le hβ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  set u_cur := adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)
  have hint_lhs : ∀ i : Fin d, Integrable
      (fun ω' => ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur‖ *
        |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i|) (κ (k + 1) ω) :=
    fun i => h.integrable_norm_du_mul_abs_du hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 k ω i
  have hint_cur : ∀ i : Fin d, Integrable
      (fun ω' => η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) (κ (k + 1) ω) := fun i => by
    simpa only [mul_div_assoc] using
      (h.integrable_firstMoment_sq_div_secondMoment
        hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 (k + 1) i).const_mul (η ^ 2)
  have hae : ∀ᵐ ω' ∂(κ (k + 1) ω),
      (∑ i : Fin d, ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur‖ *
          |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i|) ≤
        ∑ i : Fin d, (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2 *
            (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) +
          2 * Real.sqrt (d : ℝ) * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 *
            (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) := by
    filter_upwards [h.ae_past_trajectories_eq (show 1 ≤ k + 1 by omega) ω] with ω' hω'
    have hu_eq : adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1) = u_cur := hω'.2.2.2.2
    have hm_eq : adamFirstMoment β₁ (fun s => g s ω') k =
        adamFirstMoment β₁ (fun s => g s ω) k := by
      simpa only [Nat.add_sub_cancel] using hω'.1
    have hv_eq : adamSecondMoment β₂ v₀ (fun s => g s ω') k =
        adamSecondMoment β₂ v₀ (fun s => g s ω) k := by
      simpa only [Nat.add_sub_cancel] using hω'.2.1
    set du := adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur
    have hstep1 : ∑ i : Fin d, ‖du‖ * |du i| ≤ Real.sqrt (d : ℝ) * ∑ i : Fin d, (du i) ^ 2 := by
      have hpt : ∀ i : Fin d, ‖du‖ * |du i| ≤
          (1 / Real.sqrt (d : ℝ)) / 2 * ‖du‖ ^ 2 + Real.sqrt (d : ℝ) / 2 * (du i) ^ 2 := by
        intro i
        have hdiv := div_nonneg (sq_nonneg (‖du‖ - Real.sqrt (d : ℝ) * |du i|)) hsd_pos.le
        have hrew : (‖du‖ - Real.sqrt (d : ℝ) * |du i|) ^ 2 / Real.sqrt (d : ℝ) =
            (1 / Real.sqrt (d : ℝ)) * ‖du‖ ^ 2 - 2 * (‖du‖ * |du i|) +
              Real.sqrt (d : ℝ) * (du i) ^ 2 := by
          rw [sub_sq, mul_pow, sq_abs]; field_simp [hsd_pos.ne']
        linarith only [hdiv, hrew]
      calc ∑ i : Fin d, ‖du‖ * |du i|
          ≤ ∑ i : Fin d, ((1 / Real.sqrt (d : ℝ)) / 2 * ‖du‖ ^ 2 +
              Real.sqrt (d : ℝ) / 2 * (du i) ^ 2) := Finset.sum_le_sum fun i _ => hpt i
        _ = (d : ℝ) * ((1 / Real.sqrt (d : ℝ)) / 2 * ‖du‖ ^ 2) +
              Real.sqrt (d : ℝ) / 2 * ∑ i : Fin d, (du i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
        _ = Real.sqrt (d : ℝ) * ∑ i : Fin d, (du i) ^ 2 := by
            rw [norm_sq_eq_sum_sq]
            have hsd : (d : ℝ) * ((1 / Real.sqrt (d : ℝ)) / 2) = Real.sqrt (d : ℝ) / 2 := by
              field_simp [hsd_pos.ne']; rw [Real.sq_sqrt hd_pos.le]
            rw [← mul_assoc, hsd]; ring
    have hcoord : ∀ i : Fin d, Real.sqrt (d : ℝ) * (du i) ^ 2 ≤
        2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2 *
            (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) +
          2 * Real.sqrt (d : ℝ) * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 *
            (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) := by
      intro i
      set dx1 := adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i -
        adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1) i
      set dx0 := adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1) i -
        adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') k i
      have hdui : du i = dx1 / adamC1 β₁ β₂ - (1 - adamC1 β₁ β₂) * (dx0 / adamC1 β₁ β₂) := by
        change adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i = _
        rw [← hu_eq, adamAuxIter_succ_sub_eq_diff, Nat.add_sub_cancel, ← adamC1_def,
          ← one_sub_adamC1]
      have hsq : (du i) ^ 2 ≤ 2 / adamC1 β₁ β₂ ^ 2 * dx1 ^ 2 +
          2 * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 * dx0 ^ 2 := by
        rw [hdui]
        have h2 := sq_nonneg (dx1 / adamC1 β₁ β₂ + (1 - adamC1 β₁ β₂) * (dx0 / adamC1 β₁ β₂))
        have h3 : (dx1 / adamC1 β₁ β₂ - (1 - adamC1 β₁ β₂) * (dx0 / adamC1 β₁ β₂)) ^ 2 +
            (dx1 / adamC1 β₁ β₂ + (1 - adamC1 β₁ β₂) * (dx0 / adamC1 β₁ β₂)) ^ 2 =
            2 / adamC1 β₁ β₂ ^ 2 * dx1 ^ 2 +
              2 * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 * dx0 ^ 2 := by ring
        linarith only [h2, h3]
      have hdx1 : dx1 ^ 2 = η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) := by
        dsimp only [dx1]
        rw [adamIter_sub_apply, neg_sq, mul_pow, div_pow, Real.sq_sqrt (add_nonneg
          (adamSecondMoment_nonneg (fun s => g s ω') hv₀ hβ₂.le hβ₂1.le (k + 1) i) hζ.le)]; ring
      have hdx0 : dx0 ^ 2 = η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ) := by
        dsimp only [dx0]
        rw [adamIter_sub_apply, hm_eq, hv_eq, neg_sq, mul_pow, div_pow, Real.sq_sqrt (add_nonneg
          (adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂.le hβ₂1.le k i) hζ.le)]; ring
      rw [hdx1, hdx0] at hsq
      have hm := mul_le_mul_of_nonneg_left hsq hsd_pos.le
      refine le_trans hm (le_of_eq ?_)
      ring
    calc ∑ i : Fin d, ‖du‖ * |du i|
        ≤ Real.sqrt (d : ℝ) * ∑ i : Fin d, (du i) ^ 2 := hstep1
      _ = ∑ i : Fin d, Real.sqrt (d : ℝ) * (du i) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => hcoord i
  have hint_rhs : ∀ i : Fin d, Integrable (fun ω' =>
      2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2 *
          (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) +
        2 * Real.sqrt (d : ℝ) * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 *
          (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) (κ (k + 1) ω) := fun i =>
    ((hint_cur i).const_mul _).add (integrable_const _)
  have hmono := integral_mono_ae (integrable_finset_sum_fn Finset.univ fun i _ => hint_lhs i)
    (integrable_finset_sum_fn Finset.univ fun i _ => hint_rhs i) hae
  rw [integral_finset_sum_fn Finset.univ (fun i _ => hint_lhs i),
    integral_finset_sum_fn Finset.univ (fun i _ => hint_rhs i)] at hmono
  refine le_trans hmono (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [integral_add ((hint_cur i).const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]

/-- Conditional second-order descent term bound for the auxiliary Adam iterate `u_t`. -/
theorem adam_second_order_le
    (hd : 0 < d) (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) *
        ∫ ω', ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
              adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t‖ *
            |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
              adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t i| ∂(κ t ω) ≤
      ∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) *
        (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2 *
            ∫ ω', (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) +
          2 * Real.sqrt (d : ℝ) * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 *
            (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) := by
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (h.sum_cond_norm_du_mul_abs_du_le hd hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 ht ω) (by positivity)

/-- Per-coordinate conditional bound for
`|∂_i f(x_t)| * 𝔼[‖u_{t+1} - u_t‖ |u_{t+1,i} - u_{t,i}| | ℱ_t]` in the Adam `L₁` descent term. -/
private lemma cond_abs_grad_mul_du_le
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {α₄ : ℝ} (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (hα₄ : 0 < α₄)
    (k : ℕ) (ω : Ω) (i : Fin d) :
    |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i| *
        ∫ ω', ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) -
              adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)‖ *
            |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i -
              adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1) i| ∂(κ (k + 1) ω) ≤
      (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2) *
          ((η / (2 * α₄)) *
              ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i) ^ 2 /
                Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) +
            (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)) *
              ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
                Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
                ∂(κ (k + 1) ω)) +
        (2 * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
          ((η / (2 * α₄)) *
              ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i) ^ 2 /
                Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) +
            (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)) *
              ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
                Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) := by
  have := h.isProb (Nat.succ_pos k) ω
  have hβ_sqrt : β₁ < Real.sqrt β₂ := lt_sqrt_of_sq_lt hβ₁.le hβ
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ_sqrt
  have hC₁_lt : adamC1 β₁ β₂ < 1 := adamC1_lt_one hβ₁ hβ₂
  have h1C₁ : 0 < 1 - adamC1 β₁ β₂ := sub_pos.mpr hC₁_lt
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ_sqrt
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [lt_trans hβ hβ₂1]
  set c1 := adamC1 β₁ β₂; set c2 := adamC2 β₁ β₂
  set u_cur := adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)
  set gx := gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i
  set R := η * ((1 - β₁) / (Real.sqrt (1 - β₂) * c2))
  have hR_nn : 0 ≤ R := by positivity
  have hm_eq_R : α₄ * η * R ^ 2 / 2 = α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * c2 ^ 2) := by
    dsimp only [R]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt h1β₂.le]
    field_simp [h1β₂.ne', hC₂.ne']
  set g_term := (η / (2 * α₄)) * (gx ^ 2 /
    Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))
  set m_coeff := α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * c2 ^ 2)
  set prev_val := (2 * Real.sqrt (d : ℝ) * (2 - c1) ^ 2 / c1 ^ 2) *
    (g_term + m_coeff * ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
      Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)))
  have hint_lhs :=
    (h.integrable_norm_du_mul_abs_du hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 k ω i).const_mul |gx|
  have hint_m := h.integrable_firstMoment_sq_div_sqrt (k + 1)
    (fun hs hst => h.integrable_sq_cond_of_le hs hst ω) hv₀ hζ hβ₁.le hβ₂ hβ hβ₂1 i
  have hae : ∀ᵐ ω' ∂(κ (k + 1) ω),
      |gx| * (‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur‖ *
          |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i|) ≤
        (2 * Real.sqrt (d : ℝ) / c1 ^ 2) * (g_term + m_coeff *
            ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) +
          prev_val := by
    filter_upwards [h.ae_past_trajectories_eq (show 1 ≤ k + 1 by omega) ω] with ω' hω'
    have hu_eq : adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1) = u_cur := hω'.2.2.2.2
    have hm_eq : adamFirstMoment β₁ (fun s => g s ω') k =
        adamFirstMoment β₁ (fun s => g s ω) k := by
      simpa only [Nat.add_sub_cancel] using hω'.1
    have hv_eq : adamSecondMoment β₂ v₀ (fun s => g s ω') k =
        adamSecondMoment β₂ v₀ (fun s => g s ω) k := by
      simpa only [Nat.add_sub_cancel] using hω'.2.1
    set du := adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur
    set dx1 := adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) -
      adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1)
    set dx0 := adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1) -
      adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') k
    have hdu_vec : du = (1 / c1) • dx1 - ((1 - c1) / c1) • dx0 := by
      ext j
      simp only [du, dx1, dx0, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← hu_eq, adamAuxIter_succ_sub_eq_diff, Nat.add_sub_cancel, ← adamC1_def,
        ← one_sub_adamC1]
      dsimp only [c1]; ring
    have hnorm_du : ‖du‖ ≤ ((2 - c1) / c1) * (Real.sqrt (d : ℝ) * R) := by
      have h1 := norm_adamIter_sub_le x₁ (fun s => g s ω') hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 (k + 1)
      have h0 := norm_adamIter_sub_le x₁ (fun s => g s ω') hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 k
      rw [← adamC2_def] at h1 h0
      have h1' : ‖dx1‖ ≤ Real.sqrt (d : ℝ) * R := by
        dsimp only [dx1, R, c2]; linarith only [h1,
          show Real.sqrt (d : ℝ) * η * ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) =
            Real.sqrt (d : ℝ) * (η * ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) by ring]
      have h0' : ‖dx0‖ ≤ Real.sqrt (d : ℝ) * R := by
        dsimp only [dx0, R, c2]; linarith only [h0,
          show Real.sqrt (d : ℝ) * η * ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) =
            Real.sqrt (d : ℝ) * (η * ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) by ring]
      calc ‖du‖ ≤ ‖(1 / c1) • dx1‖ + ‖((1 - c1) / c1) • dx0‖ := by
            rw [hdu_vec]; exact norm_sub_le _ _
        _ = (1 / c1) * ‖dx1‖ + ((1 - c1) / c1) * ‖dx0‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos hC₁), abs_of_pos (div_pos h1C₁ hC₁)]
        _ ≤ (1 / c1) * (Real.sqrt (d : ℝ) * R) + ((1 - c1) / c1) * (Real.sqrt (d : ℝ) * R) :=
            add_le_add (mul_le_mul_of_nonneg_left h1' (by positivity))
              (mul_le_mul_of_nonneg_left h0' (by positivity))
        _ = ((2 - c1) / c1) * (Real.sqrt (d : ℝ) * R) := by ring
    have habs_du : |du i| ≤
        (1 / c1) * (η * |adamFirstMoment β₁ (fun s => g s ω') (k + 1) i| /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) +
          ((1 - c1) / c1) * (η * |adamFirstMoment β₁ (fun s => g s ω) k i| /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) := by
      have hdui : du i = (1 / c1) * dx1 i - ((1 - c1) / c1) * dx0 i := by
        rw [hdu_vec]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hdx1i : |dx1 i| = η * |adamFirstMoment β₁ (fun s => g s ω') (k + 1) i| /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) := by
        change |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i -
          adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1) i| = _
        rw [adamIter_sub_apply, abs_neg, abs_mul, abs_div, abs_of_nonneg hη,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc]
      have hdx0i : |dx0 i| = η * |adamFirstMoment β₁ (fun s => g s ω) k i| /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ) := by
        change |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1) i -
          adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') k i| = _
        rw [adamIter_sub_apply, hm_eq, hv_eq, abs_neg, abs_mul, abs_div, abs_of_nonneg hη,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc]
      calc |du i| ≤ |(1 / c1) * dx1 i| + |((1 - c1) / c1) * dx0 i| := by
            rw [hdui]; exact abs_sub _ _
        _ = (1 / c1) * |dx1 i| + ((1 - c1) / c1) * |dx0 i| := by
            rw [abs_mul, abs_mul, abs_of_pos (div_pos one_pos hC₁),
              abs_of_pos (div_pos h1C₁ hC₁)]
        _ = _ := by rw [hdx1i, hdx0i]
    have hv_prev_nn := adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂.le hβ₂1.le k i
    have hv_ge1 : β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i ≤
        adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i := by
      rw [adamSecondMoment_succ_apply, hv_eq]
      linarith only [mul_nonneg h1β₂.le (sq_nonneg (g (k + 1) ω' i))]
    have hy1 := young_div_sqrt_le (gx := gx) (m := adamFirstMoment β₁ (fun s => g s ω') (k + 1) i)
      (v := adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i)
      (vPrev := adamSecondMoment β₂ v₀ (fun s => g s ω) k i)
      (R := R) hv_prev_nn hv_ge1 hβ₂.le hζ hη hα₄
    have hy0 := young_div_sqrt_le (gx := gx) (m := adamFirstMoment β₁ (fun s => g s ω) k i)
      (v := adamSecondMoment β₂ v₀ (fun s => g s ω) k i)
      (vPrev := adamSecondMoment β₂ v₀ (fun s => g s ω) k i)
      (R := R) hv_prev_nn (mul_le_of_le_one_left hv_prev_nn hβ₂1.le) hβ₂.le hζ hη hα₄
    rw [hm_eq_R] at hy1 hy0
    have h2C₁ : 0 < 2 - c1 := by linarith only [hC₁_lt]
    have hc1 : (2 - c1) * Real.sqrt (d : ℝ) / c1 ^ 2 ≤ 2 * Real.sqrt (d : ℝ) / c1 ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith only [Real.sqrt_nonneg (d : ℝ), hC₁]) (sq_nonneg _)
    have hc2 : (2 - c1) * (1 - c1) * Real.sqrt (d : ℝ) / c1 ^ 2 ≤
        2 * Real.sqrt (d : ℝ) * (2 - c1) ^ 2 / c1 ^ 2 :=
      div_le_div_of_nonneg_right (by
        have hp : (2 - c1) * (1 - c1) ≤ 2 * (2 - c1) ^ 2 := by nlinarith only [hC₁, hC₁_lt]
        linarith only [mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (d : ℝ))]) (sq_nonneg _)
    have hprod := mul_le_mul_of_nonneg_left
      (mul_le_mul hnorm_du habs_du (abs_nonneg _) (by positivity)) (abs_nonneg gx)
    have ht1 := mul_le_mul hc1 hy1 (by positivity) (by positivity)
    have ht2 := mul_le_mul hc2 hy0 (by positivity) (by positivity)
    change |gx| * (‖du‖ * |du i|) ≤ _
    dsimp only [g_term, m_coeff, prev_val] at ht1 ht2 ⊢
    linarith only [hprod, ht1, ht2,
      show |gx| * (((2 - c1) / c1) * (Real.sqrt (d : ℝ) * R) *
          ((1 / c1) * (η * |adamFirstMoment β₁ (fun s => g s ω') (k + 1) i| /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) +
            ((1 - c1) / c1) * (η * |adamFirstMoment β₁ (fun s => g s ω) k i| /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)))) =
        ((2 - c1) * Real.sqrt (d : ℝ) / c1 ^ 2) * (R * |gx| *
            (η * |adamFirstMoment β₁ (fun s => g s ω') (k + 1) i| /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) +
          ((2 - c1) * (1 - c1) * Real.sqrt (d : ℝ) / c1 ^ 2) * (R * |gx| *
            (η * |adamFirstMoment β₁ (fun s => g s ω) k i| /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) by ring]
  have hint_rhs1 : Integrable (fun ω' => (2 * Real.sqrt (d : ℝ) / c1 ^ 2) *
      (g_term + m_coeff * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
        Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)))) (κ (k + 1) ω) :=
    ((integrable_const g_term).add (hint_m.const_mul m_coeff)).const_mul _
  have hint_rhs : Integrable (fun ω' => (2 * Real.sqrt (d : ℝ) / c1 ^ 2) *
      (g_term + m_coeff * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
        Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) + prev_val)
      (κ (k + 1) ω) :=
    hint_rhs1.add (integrable_const prev_val)
  have hmono := integral_mono_ae hint_lhs hint_rhs hae
  rw [integral_const_mul |gx|, integral_add hint_rhs1 (integrable_const prev_val),
    integral_const_mul (2 * Real.sqrt (d : ℝ) / c1 ^ 2),
    integral_add (integrable_const g_term) (hint_m.const_mul m_coeff),
    integral_const_mul m_coeff, integral_const, integral_const, probReal_univ, one_smul,
    one_smul] at hmono
  exact hmono

/-- Conditional additional generalized-smoothness descent bound for the auxiliary Adam iterate
`u_t`. -/
theorem adam_additional_term_le
    (hd : 0 < d) (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {L₀ L₁ α₄ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (hα₄ : 0 < α₄)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ∑ i : Fin d, (L₁ * |gradient f (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| / 2) *
        ∫ ω', ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
              adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t‖ *
            |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
              adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t i| ∂(κ t ω) ≤
      (∑ i : Fin d, (L₁ / 2) *
          (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
            ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
          ((2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2) *
              ((η / (2 * α₄)) *
                  ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
                    Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) +
                (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)) *
                  ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
                    Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
            (2 * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
              ((η / (2 * α₄)) *
                  ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
                    Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) +
                (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)) *
                  ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
                    Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))))) +
        ∑ i : Fin d, (L₁ * L₀ / 2) * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
            ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) *
          (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2 *
              ∫ ω', (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
                (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) +
            2 * Real.sqrt (d : ℝ) * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 *
              (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
                (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  have hβ_sqrt : β₁ < Real.sqrt β₂ := lt_sqrt_of_sq_lt hβ₁.le hβ
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ_sqrt
  have h1C₁ : 0 < 1 - adamC1 β₁ β₂ := sub_pos.mpr (adamC1_lt_one hβ₁ hβ₂)
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ_sqrt
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [lt_trans hβ hβ₂1]
  set u_cur := adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)
  set x_cur := adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)
  set R := η * ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))
  have hnorm_ux : ‖u_cur - x_cur‖ ≤ ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) *
      (Real.sqrt (d : ℝ) * R) := by
    have h1 := norm_adamAuxIter_sub_adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) hβ₁.le
      (by rwa [← adamC1_def]) (k + 1)
    rw [Nat.add_sub_cancel, ← adamC1_def, ← one_sub_adamC1] at h1
    have h2 := norm_adamIter_sub_le x₁ (fun s => g s ω) hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 k
    rw [← adamC2_def] at h2
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by
      dsimp only [R]; linarith only [h2,
        show Real.sqrt (d : ℝ) * η * ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) =
          Real.sqrt (d : ℝ) * (η * ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) by ring])
      (div_nonneg h1C₁.le hC₁.le)
  set A_fac := 1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
    ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))
  set B_fac := (L₁ * L₀ / 2) * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
    ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))
  have hgrad_split : ∀ i : Fin d,
      L₁ * |gradient f u_cur i| / 2 ≤ (L₁ / 2) * A_fac * |gradient f x_cur i| + B_fac := by
    intro i
    have hdiff := hf.abs_gradient_sub_le_unscaled hL₀ x_cur u_cur i
    rw [abs_sub_comm, norm_sub_rev] at hdiff
    have habs : |gradient f u_cur i| ≤ |gradient f x_cur i| +
        (L₀ + L₁ * |gradient f x_cur i|) * ‖u_cur - x_cur‖ := by
      linarith only [hdiff, abs_sub_abs_le_abs_sub (gradient f u_cur i) (gradient f x_cur i)]
    have hm1 := mul_le_mul_of_nonneg_left hnorm_ux (show 0 ≤ L₀ + L₁ * |gradient f x_cur i| by
      positivity)
    have h1 : |gradient f u_cur i| ≤ A_fac * |gradient f x_cur i| +
        L₀ * (((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * (Real.sqrt (d : ℝ) * R)) := by
      dsimp only [A_fac, R]
      linarith only [habs, hm1,
        show (L₀ + L₁ * |gradient f x_cur i|) *
            (((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) *
              (Real.sqrt (d : ℝ) * (η * ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))))) =
          L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
            ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) * |gradient f x_cur i| +
          L₀ * (((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) *
            (Real.sqrt (d : ℝ) * (η * ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))))) by ring]
    have hm2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ L₁ / 2 by positivity)
    linarith only [hm2, show (L₁ / 2) * (L₀ * (((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) *
      (Real.sqrt (d : ℝ) * R))) = B_fac by dsimp only [B_fac, R]; ring]
  have hsplit : ∑ i : Fin d, (L₁ * |gradient f u_cur i| / 2) *
        ∫ ω', ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur‖ *
          |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i| ∂(κ (k + 1) ω) ≤
      (∑ i : Fin d, (L₁ / 2) * A_fac * (|gradient f x_cur i| *
        ∫ ω', ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur‖ *
          |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i| ∂(κ (k + 1) ω))) +
      B_fac * ∑ i : Fin d,
        ∫ ω', ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur‖ *
          |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i| ∂(κ (k + 1) ω) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hint_nn : 0 ≤ ∫ ω', ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur‖ *
        |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i| ∂(κ (k + 1) ω) :=
      integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)
    have hm := mul_le_mul_of_nonneg_right (hgrad_split i) hint_nn
    linarith only [hm]
  have hB : B_fac * ∑ i : Fin d,
        ∫ ω', ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur‖ *
          |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i| ∂(κ (k + 1) ω) ≤
      ∑ i : Fin d, B_fac * (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2 *
          ∫ ω', (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) ∂(κ (k + 1) ω) +
        2 * Real.sqrt (d : ℝ) * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 *
          (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) := by
    rw [← Finset.mul_sum]
    have hsc := h.sum_cond_norm_du_mul_abs_du_le hd hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1
      (show 1 ≤ k + 1 by omega) ω
    simp only [Nat.add_sub_cancel] at hsc
    exact mul_le_mul_of_nonneg_left hsc (by dsimp only [B_fac]; positivity)
  have hA := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left
      (h.cond_abs_grad_mul_du_le hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 hα₄ k ω i)
      (show 0 ≤ (L₁ / 2) * A_fac by dsimp only [A_fac]; positivity)
  linarith only [hsplit, hB, hA]

end IsCoordAffineNoiseVariance

end Papers.arxiv_2404_01436
