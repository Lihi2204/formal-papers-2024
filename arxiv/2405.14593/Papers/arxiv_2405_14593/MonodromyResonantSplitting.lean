module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.MonodromyTrace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric Resonance Determinant Estimates and Trace-Splitting Counterexamples

Lipschitz continuity of the interaction-picture Dyson integral `hatN1` and its determinant around
`k = 1, 2` resonances (`hatN1_det_near_resonance`) together with compiling counterexamples showing
quadratic trace splitting and hyperbolic instability `(-1)^k \mathrm{tr}(\Psi(\mathcal{T})) > 2 +`
`c_k \delta^2` (`erratum_lem_trace_fondamental_matrix_resonance`) for `arXiv:2405.14593v1`
(compiled `Averaged.tex`, Section 5.2.3).

## Main declarations

* `hatN1_det_near_resonance`: uniform Lipschitz bound on
  `|\det \widehat{N}_1(s_0, \delta, \widehat{\mathcal{T}}) - \det \widehat{N}_1^{(k)}|` near
  `\widehat{\Gamma}_0^{(k)}` (`k = 1, 2`).
* `erratum_lem_trace_fondamental_matrix_resonance`: compiling counterexamples refuting Lemma
  `\ref{lem:trace_fondamental_matrix}` at `k = 1, 2` parametric resonances (`\mathbf{L} = 0`),
  establishing `(-1)^k \mathrm{tr}(\Psi(\mathcal{T})) > 2 + c_k \delta^2` (`c_1 = 20`, `c_2 = 0.08`)
  for all sufficiently small `\delta > 0`.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Section 5.2.3
  (`lem:trace_fondamental_matrix`).

## Formalization notes

- Lemma `\ref{lem:trace_fondamental_matrix}` omits the second-order resonant contribution
  `-(1/2) \mathrm{tr}(\widehat{\Psi}_0) \delta^2 \det(\widehat{N}_1)`, which produces `O(\delta^2)`
  hyperbolic trace splitting (`c_1 \ge 20`, `c_2 \ge 0.08`) at `k = 1, 2` parametric resonances
  where `\mathbf{L} = 0` (`erratum_lem_trace_fondamental_matrix_resonance`).
-/

public section

namespace Papers.arxiv_2405_14593

open Real Filter Set intervalIntegral
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

private lemma abs_mul_sub_mul_le {a b c e ca cb cc ce : ℝ}
    (ha : |a - b| ≤ ca) (hc : |c| ≤ cc) (hb : |b| ≤ cb) (hce : |c - e| ≤ ce) :
    |a * c - b * e| ≤ ca * cc + cb * ce := by
  rw [show a * c - b * e = (a - b) * c + b * (c - e) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul]; exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha))
    (by rw [abs_mul]; exact mul_le_mul hb hce (abs_nonneg _) ((abs_nonneg _).trans hb)))

private lemma norm_hatX0_sub_le {σ₁ σ₂ d : ℝ} (hσ₁ : σ₁ ∈ Set.Icc (0 : ℝ) 0.495)
    (hσ₂ : σ₂ ∈ Set.Icc (0 : ℝ) 0.495) (hd : d ∈ Set.Icc 0 deltaMax) :
    ‖hatX0 σ₁ d - hatX0 σ₂ 0‖ ≤ 15 * |σ₁ - σ₂| + 15 * d := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have ha_lip : |aCirc σ₁ - aCirc σ₂| ≤ 36 * |σ₁ - σ₂| := by
    rw [aCirc_def, aCirc_def, show (1 - 16 * σ₁ - 20 * σ₁ ^ 2) - (1 - 16 * σ₂ - 20 * σ₂ ^ 2) =
      (-16 - 20 * (σ₁ + σ₂)) * (σ₁ - σ₂) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by rw [abs_le]; constructor <;> nlinarith [hσ₁.1, hσ₁.2, hσ₂.1, hσ₂.2]) (abs_nonneg _)
  have ha_bd := aCirc_abs_le hσ₁; have hb_bd := bCirc_abs_le hσ₁
  have hU0 := U2_00_def; have hU1 := U2_10_def
  have hpm (sgn : ℝ) (hsgn : |sgn| = 1) :
      |aDelta sgn σ₁ d - aCirc σ₂| ≤ 60 * |σ₁ - σ₂| + 60 * d := by
    rw [aDelta_def, show aCirc σ₁ * (1 + U2_00 / 2 * d) + sgn * (5 * U2_10 / 3) * d * bCirc σ₁ -
        aCirc σ₂ = (aCirc σ₁ - aCirc σ₂) + aCirc σ₁ * (U2_00 / 2 * d) +
        sgn * (5 * U2_10 / 3) * d * bCirc σ₁ by ring]
    have h1 : |aCirc σ₁ * (U2_00 / 2 * d)| ≤ 6 * d := by
      rw [abs_mul, abs_of_nonneg (by rw [hU0]; positivity [hd.1] : 0 ≤ U2_00 / 2 * d), hU0]
      nlinarith [abs_le.mp ha_bd, hd.1]
    have h2 : |sgn * (5 * U2_10 / 3) * d * bCirc σ₁| ≤ 8 * d := by
      rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul,
        abs_of_pos (by rw [hU1]; positivity : 0 < 5 * U2_10 / 3), abs_of_nonneg hd.1, hU1]
      nlinarith [abs_le.mp hb_bd, hd.1]
    have htri : |(aCirc σ₁ - aCirc σ₂) + aCirc σ₁ * (U2_00 / 2 * d) +
          sgn * (5 * U2_10 / 3) * d * bCirc σ₁| ≤
        |aCirc σ₁ - aCirc σ₂| + |aCirc σ₁ * (U2_00 / 2 * d)| +
          |sgn * (5 * U2_10 / 3) * d * bCirc σ₁| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [abs_nonneg (σ₁ - σ₂), hd.1]
  refine norm_matrix_le_of_row_sum (by positivity [hd.1]) ?_ ?_ <;>
    simp only [Matrix.sub_apply, hatX0_apply, ↓reduceIte, one_ne_zero, mul_zero, sub_self,
      abs_zero, zero_add, add_zero]
  · have hm := hpm (-1) (by norm_num); rw [aDelta_neg_one] at hm
    rw [show (1 / 4 : ℝ) * -aDeltaMinus σ₁ d - (1 / 4 : ℝ) * -aDeltaMinus σ₂ 0 =
        -(1 / 4 : ℝ) * (aDeltaMinus σ₁ d - aCirc σ₂) by simp [aDeltaMinus_def]; ring,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
  · have hp := hpm 1 (by norm_num); rw [aDelta_one] at hp
    rw [show (1 / 4 : ℝ) * aDeltaPlus σ₁ d - (1 / 4 : ℝ) * aDeltaPlus σ₂ 0 =
        (1 / 4 : ℝ) * (aDeltaPlus σ₁ d - aCirc σ₂) by simp [aDeltaPlus_def]; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith

private lemma sqrt_rad_lip_40 {s₁ s₂ : ℝ} (h₁ : s₁ ∈ Set.Icc (0.12 : ℝ) 0.40)
    (h₂ : s₂ ∈ Set.Icc (0.12 : ℝ) 0.40) :
    0.7 < Real.sqrt ((1 - 2 * s₁) * (3 + 2 * s₁)) ∧
      0.7 < Real.sqrt ((1 - 2 * s₂) * (3 + 2 * s₂)) ∧
      Real.sqrt ((1 - 2 * s₂) * (3 + 2 * s₂)) ≤ 2 ∧
      |Real.sqrt ((1 - 2 * s₁) * (3 + 2 * s₁)) - Real.sqrt ((1 - 2 * s₂) * (3 + 2 * s₂))| ≤
        6 * |s₁ - s₂| := by
  have hr1 : 0.49 < (1 - 2 * s₁) * (3 + 2 * s₁) := by
    rw [show (1 - 2 * s₁) * (3 + 2 * s₁) = 3 - 4 * s₁ - 4 * s₁ ^ 2 by ring]; nlinarith [h₁.1, h₁.2]
  have hr2 : 0.49 < (1 - 2 * s₂) * (3 + 2 * s₂) := by
    rw [show (1 - 2 * s₂) * (3 + 2 * s₂) = 3 - 4 * s₂ - 4 * s₂ ^ 2 by ring]; nlinarith [h₂.1, h₂.2]
  have hsq1 : 0.7 < Real.sqrt ((1 - 2 * s₁) * (3 + 2 * s₁)) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hsq2 : 0.7 < Real.sqrt ((1 - 2 * s₂) * (3 + 2 * s₂)) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hsq2_le : Real.sqrt ((1 - 2 * s₂) * (3 + 2 * s₂)) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [h₂.1, h₂.2])
  set r1 := Real.sqrt ((1 - 2 * s₁) * (3 + 2 * s₁))
  set r2 := Real.sqrt ((1 - 2 * s₂) * (3 + 2 * s₂))
  have hsq_eq : r1 ^ 2 - r2 ^ 2 = -4 * (1 + s₁ + s₂) * (s₁ - s₂) := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  have hmul : |r1 - r2| * (r1 + r2) = 4 * (1 + s₁ + s₂) * |s₁ - s₂| := by
    rw [← abs_of_pos (by linarith : 0 < r1 + r2), ← abs_mul,
      show (r1 - r2) * (r1 + r2) = r1 ^ 2 - r2 ^ 2 by ring, hsq_eq, abs_mul, abs_mul,
      abs_of_pos (by linarith [h₁.1, h₂.1] : 0 < 1 + s₁ + s₂)]; norm_num
  have h1ss : 4 * (1 + s₁ + s₂) ≤ 8 := by linarith [h₁.2, h₂.2]
  have hlip : |r1 - r2| ≤ 6 * |s₁ - s₂| := by
    nlinarith [mul_le_mul_of_nonneg_right h1ss (abs_nonneg (s₁ - s₂)),
      mul_le_mul_of_nonneg_left (by linarith : 1.4 ≤ r1 + r2) (abs_nonneg (r1 - r2))]
  exact ⟨hsq1, hsq2, hsq2_le, hlip⟩

private lemma hatA0_sub_zero_le {s₁ s₂ d : ℝ} (h₁ : s₁ ∈ Set.Icc (0 : ℝ) 0.49)
    (hd : d ∈ Set.Icc 0 deltaMax) : |hatA0 s₁ d - hatA0 s₂ 0| ≤ 3 * |s₁ - s₂| + d := by
  have ha2 : hatA0 s₂ 0 = -(1 + 2 * s₂) := by rw [hatA0_def, zero_mul, zero_div, add_zero, mul_one]
  rw [hatA0_def, ha2, U2_00_def, show -(1 + 2 * s₁) * (1 + d * 0.762646 / 2) - -(1 + 2 * s₂) =
    -2 * (s₁ - s₂) - (1 + 2 * s₁) * (0.762646 / 2) * d by ring]
  have t1 : |-2 * (s₁ - s₂)| ≤ 2 * |s₁ - s₂| := by rw [abs_mul]; norm_num
  have t2 : |(1 + 2 * s₁) * (0.762646 / 2) * d| ≤ d := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith [h₁.1] : 0 < 1 + 2 * s₁),
      abs_of_pos (by norm_num : (0 : ℝ) < 0.762646 / 2), abs_of_nonneg hd.1]
    nlinarith [h₁.2, hd.1]
  linarith [abs_sub (-2 * (s₁ - s₂)) ((1 + 2 * s₁) * (0.762646 / 2) * d), abs_nonneg (s₁ - s₂)]

private lemma hatC_sub_le {s₁ s₂ d : ℝ} (h₁ : s₁ ∈ Set.Icc (0.12 : ℝ) 0.40)
    (h₂ : s₂ ∈ Set.Icc (0.12 : ℝ) 0.40) (hd : d ∈ Set.Icc 0 deltaMax) :
    |hatC1 s₁ d - hatC1 s₂ 0| ≤ 4 * |s₁ - s₂| + d ∧
      |hatC2 s₁ d - hatC2 s₂ 0| ≤ |s₁ - s₂| + d := by
  obtain ⟨_, _, hsq2_le, hr_lip⟩ := sqrt_rad_lip_40 h₁ h₂
  set r1 := Real.sqrt ((1 - 2 * s₁) * (3 + 2 * s₁))
  set r2 := Real.sqrt ((1 - 2 * s₂) * (3 + 2 * s₂))
  have ha1 : hatA0 s₁ d ≤ -1 := by linarith [hatA0_neg (s := s₁) (by linarith [h₁.1]) hd.1, h₁.1]
  have ha2 : hatA0 s₂ 0 = -(1 + 2 * s₂) := by rw [hatA0_def, zero_mul, zero_div, add_zero, mul_one]
  have ha2_le : hatA0 s₂ 0 ≤ -1 := by linarith [h₂.1]
  have ha_diff := hatA0_sub_zero_le (s₁ := s₁) (s₂ := s₂)
    ⟨by linarith [h₁.1], by linarith [h₁.2]⟩ hd
  have h12_lip : |r1 * (2 * s₁ + 1) - r2 * (2 * s₂ + 1)| ≤ 15 * |s₁ - s₂| := by
    rw [show r1 * (2 * s₁ + 1) - r2 * (2 * s₂ + 1) =
      (r1 - r2) * (2 * s₁ + 1) + 2 * r2 * (s₁ - s₂) by ring]
    have t1 : |(r1 - r2) * (2 * s₁ + 1)| ≤ 11 * |s₁ - s₂| := by
      rw [abs_mul, abs_of_pos (by linarith [h₁.1] : 0 < 2 * s₁ + 1)]
      have h2s : 2 * s₁ + 1 ≤ 1.8 := by linarith [h₁.2]
      exact (mul_le_mul hr_lip h2s (by linarith [h₁.1]) (by norm_num)).trans
        (by nlinarith [abs_nonneg (s₁ - s₂)])
    have t2 : |2 * r2 * (s₁ - s₂)| ≤ 4 * |s₁ - s₂| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith [abs_nonneg (s₁ - s₂)]
    exact (abs_add_le _ _).trans (by linarith)
  have h12_bd : |r2 * (2 * s₂ + 1)| ≤ 4 := by
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith [h₂.1]))]; nlinarith [h₂.2]
  have hrad_lip : |(1 - 2 * s₁) * (3 + 2 * s₁) - (1 - 2 * s₂) * (3 + 2 * s₂)| ≤ 8 * |s₁ - s₂| := by
    rw [show (1 - 2 * s₁) * (3 + 2 * s₁) - (1 - 2 * s₂) * (3 + 2 * s₂) =
      (-4 - 4 * (s₁ + s₂)) * (s₁ - s₂) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by rw [abs_le]; constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]) (abs_nonneg _)
  have hrad_bd : |(1 - 2 * s₂) * (3 + 2 * s₂)| ≤ 3 := by
    rw [abs_le]; constructor <;> nlinarith [h₂.1, h₂.2]
  have ha_prod_ge : 1 ≤ hatA0 s₁ d * hatA0 s₂ 0 := by nlinarith
  have ha2_abs : |hatA0 s₂ 0| ≤ 2 := by rw [ha2, abs_le]; constructor <;> nlinarith [h₂.1, h₂.2]
  constructor
  · have hrew : hatC1 s₁ d - hatC1 s₂ 0 =
        U2_10 * ((r1 * (2 * s₁ + 1) - r2 * (2 * s₂ + 1)) * hatA0 s₂ 0 -
          r2 * (2 * s₂ + 1) * (hatA0 s₁ d - hatA0 s₂ 0)) / (6 * (hatA0 s₁ d * hatA0 s₂ 0)) := by
      rw [hatC1_def, hatC1_def]
      field_simp [(by linarith : hatA0 s₁ d ≠ 0), (by linarith : hatA0 s₂ 0 ≠ 0)]; ring
    rw [hrew, abs_div, abs_mul, abs_of_pos U2_10_pos,
      abs_of_pos (by positivity : 0 < 6 * (hatA0 s₁ d * hatA0 s₂ 0)), div_le_iff₀ (by positivity)]
    have ht1 : |(r1 * (2 * s₁ + 1) - r2 * (2 * s₂ + 1)) * hatA0 s₂ 0| ≤ 30 * |s₁ - s₂| := by
      rw [abs_mul]; exact (mul_le_mul h12_lip ha2_abs (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    have ht2 : |r2 * (2 * s₂ + 1) * (hatA0 s₁ d - hatA0 s₂ 0)| ≤ 12 * |s₁ - s₂| + 4 * d := by
      rw [abs_mul]; exact (mul_le_mul h12_bd ha_diff (abs_nonneg _) (by norm_num)).trans
        (by linarith)
    have hnum : |((r1 * (2 * s₁ + 1) - r2 * (2 * s₂ + 1)) * hatA0 s₂ 0 -
        r2 * (2 * s₂ + 1) * (hatA0 s₁ d - hatA0 s₂ 0))| ≤ 42 * |s₁ - s₂| + 4 * d := by
      linarith [abs_sub ((r1 * (2 * s₁ + 1) - r2 * (2 * s₂ + 1)) * hatA0 s₂ 0)
        (r2 * (2 * s₂ + 1) * (hatA0 s₁ d - hatA0 s₂ 0))]
    rw [U2_10_def] at *
    have h1 : (0.547442 : ℝ) * |((r1 * (2 * s₁ + 1) - r2 * (2 * s₂ + 1)) * hatA0 s₂ 0 -
        r2 * (2 * s₂ + 1) * (hatA0 s₁ d - hatA0 s₂ 0))| ≤ 24 * |s₁ - s₂| + 6 * d := by
      nlinarith [abs_nonneg (s₁ - s₂), hd.1]
    nlinarith [abs_nonneg (s₁ - s₂), hd.1]
  · have hrew : hatC2 s₁ d - hatC2 s₂ 0 =
        U2_20 * (((1 - 2 * s₁) * (3 + 2 * s₁) - (1 - 2 * s₂) * (3 + 2 * s₂)) * hatA0 s₂ 0 -
          (1 - 2 * s₂) * (3 + 2 * s₂) * (hatA0 s₁ d - hatA0 s₂ 0)) /
          (24 * (hatA0 s₁ d * hatA0 s₂ 0)) := by
      rw [hatC2_def, hatC2_def]
      field_simp [(by linarith : hatA0 s₁ d ≠ 0), (by linarith : hatA0 s₂ 0 ≠ 0)]; ring
    rw [hrew, abs_div, abs_mul, abs_of_pos U2_20_pos,
      abs_of_pos (by positivity : 0 < 24 * (hatA0 s₁ d * hatA0 s₂ 0)), div_le_iff₀ (by positivity)]
    have ht1 : |((1 - 2 * s₁) * (3 + 2 * s₁) - (1 - 2 * s₂) * (3 + 2 * s₂)) * hatA0 s₂ 0| ≤
        16 * |s₁ - s₂| := by
      rw [abs_mul]; exact (mul_le_mul hrad_lip ha2_abs (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    have ht2 : |(1 - 2 * s₂) * (3 + 2 * s₂) * (hatA0 s₁ d - hatA0 s₂ 0)| ≤
        9 * |s₁ - s₂| + 3 * d := by
      rw [abs_mul]; exact (mul_le_mul hrad_bd ha_diff (abs_nonneg _) (by norm_num)).trans
        (by linarith)
    have hnum : |((1 - 2 * s₁) * (3 + 2 * s₁) - (1 - 2 * s₂) * (3 + 2 * s₂)) * hatA0 s₂ 0 -
        (1 - 2 * s₂) * (3 + 2 * s₂) * (hatA0 s₁ d - hatA0 s₂ 0)| ≤ 25 * |s₁ - s₂| + 3 * d := by
      linarith [abs_sub
        (((1 - 2 * s₁) * (3 + 2 * s₁) - (1 - 2 * s₂) * (3 + 2 * s₂)) * hatA0 s₂ 0)
        ((1 - 2 * s₂) * (3 + 2 * s₂) * (hatA0 s₁ d - hatA0 s₂ 0))]
    rw [U2_20_def] at *
    have h1 : (0.237353 : ℝ) * |((1 - 2 * s₁) * (3 + 2 * s₁) - (1 - 2 * s₂) * (3 + 2 * s₂)) *
        hatA0 s₂ 0 - (1 - 2 * s₂) * (3 + 2 * s₂) * (hatA0 s₁ d - hatA0 s₂ 0)| ≤
        24 * |s₁ - s₂| + 24 * d := by nlinarith [abs_nonneg (s₁ - s₂), hd.1]
    nlinarith [abs_nonneg (s₁ - s₂), hd.1]

private lemma norm_hatBFull_sub_le {s₁ s₂ d u : ℝ} (h₁ : s₁ ∈ Set.Icc (0.12 : ℝ) 0.40)
    (h₂ : s₂ ∈ Set.Icc (0.12 : ℝ) 0.40) (hd : d ∈ Set.Icc 0 deltaMax)
    (hu : u ∈ Set.Icc (0 : ℝ) 16) :
    ‖hatBFull s₁ d u - hatBFull s₂ 0 u‖ ≤ 4000 * |s₁ - s₂| + 1500 * d := by
  have hs1_49 : s₁ ∈ Set.Icc (0 : ℝ) 0.49 := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  have hs2_49 : s₂ ∈ Set.Icc (0 : ℝ) 0.49 := ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
  have ⟨hC0_nn, _, _, _, hσ1⟩ := hatC_bounds hs1_49 hd
  have ⟨_, _, hC1_2, hC2_2, _⟩ := hatC_bounds hs2_49 ⟨le_rfl, deltaMax_pos.le⟩
  have hσ2_eq : sigma0OfInit s₂ 0 = s₂ := by rw [sigma0OfInit_def, zero_mul, add_zero]
  have hσ1_diff : |sigma0OfInit s₁ d - s₂| ≤ |s₁ - s₂| + d := by
    rw [sigma0OfInit_def, show s₁ + d * hatC0 s₁ d - s₂ = (s₁ - s₂) + d * hatC0 s₁ d by ring]
    have hdc0 : |d * hatC0 s₁ d| ≤ d := by
      rw [abs_mul, abs_of_nonneg hd.1, abs_of_nonneg hC0_nn]; nlinarith [hd.1]
    exact (abs_add_le _ _).trans (by linarith)
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hσ1_45 : sigma0OfInit s₁ d ∈ Set.Icc (0.12 : ℝ) 0.45 := by
    rw [sigma0OfInit_def]; exact ⟨by nlinarith [h₁.1, hd.1], by nlinarith [h₁.2, hd.1]⟩
  have ha_diff : |hatA0 s₁ d * u - hatA0 s₂ 0 * u| ≤ 48 * |s₁ - s₂| + 16 * d := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_mul (hatA0_sub_zero_le (s₁ := s₁) (s₂ := s₂) hs1_49 hd) hu.2 hu.1
      (by positivity [hd.1])).trans (by linarith [abs_nonneg (s₁ - s₂), hd.1])
  have hBmat : ‖hatBMat s₁ (hatA0 s₁ d * u) - hatBMat s₂ (hatA0 s₂ 0 * u)‖ ≤
      1600 * |s₁ - s₂| + 250 * d := by
    linarith [norm_hatBMat_sub_le hs1_49 hs2_49 (hatA0 s₁ d * u) (hatA0 s₂ 0 * u),
      ha_diff, abs_nonneg (s₁ - s₂), hd.1]
  have ⟨hc1_lip, hc2_lip⟩ := hatC_sub_le h₁ h₂ hd
  have hcos1 := (Real.abs_cos_sub_cos_le (hatA0 s₁ d * u) (hatA0 s₂ 0 * u)).trans ha_diff
  have hcos2 : |Real.cos (2 * hatA0 s₁ d * u) - Real.cos (2 * hatA0 s₂ 0 * u)| ≤
      96 * |s₁ - s₂| + 32 * d := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [show 2 * hatA0 s₁ d * u - 2 * hatA0 s₂ 0 * u =
        2 * (hatA0 s₁ d * u - hatA0 s₂ 0 * u) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  set f1 := hatC1 s₁ d * Real.cos (hatA0 s₁ d * u) + hatC2 s₁ d * Real.cos (2 * hatA0 s₁ d * u)
  set f2 := hatC1 s₂ 0 * Real.cos (hatA0 s₂ 0 * u) + hatC2 s₂ 0 * Real.cos (2 * hatA0 s₂ 0 * u)
  have hf2_bd : |f2| ≤ 1 := by
    have t1 : |hatC1 s₂ 0 * Real.cos (hatA0 s₂ 0 * u)| ≤ 0.7 := by
      rw [abs_mul]; exact (mul_le_mul hC1_2 (Real.abs_cos_le_one _) (abs_nonneg _)
        (by norm_num)).trans (by norm_num)
    have t2 : |hatC2 s₂ 0 * Real.cos (2 * hatA0 s₂ 0 * u)| ≤ 0.04 := by
      rw [abs_mul]; exact (mul_le_mul hC2_2 (Real.abs_cos_le_one _) (abs_nonneg _)
        (by norm_num)).trans (by norm_num)
    linarith [abs_add_le (hatC1 s₂ 0 * Real.cos (hatA0 s₂ 0 * u))
      (hatC2 s₂ 0 * Real.cos (2 * hatA0 s₂ 0 * u))]
  have hf_diff : |f1 - f2| ≤ 45 * |s₁ - s₂| + 16 * d := by
    have h1 : |hatC1 s₁ d * Real.cos (hatA0 s₁ d * u) -
        hatC1 s₂ 0 * Real.cos (hatA0 s₂ 0 * u)| ≤ 38 * |s₁ - s₂| + 13 * d :=
      (abs_mul_sub_mul_le hc1_lip (Real.abs_cos_le_one _) hC1_2 hcos1).trans
        (by linarith [abs_nonneg (s₁ - s₂), hd.1])
    have h2 : |hatC2 s₁ d * Real.cos (2 * hatA0 s₁ d * u) -
        hatC2 s₂ 0 * Real.cos (2 * hatA0 s₂ 0 * u)| ≤ 7 * |s₁ - s₂| + 3 * d :=
      (abs_mul_sub_mul_le hc2_lip (Real.abs_cos_le_one _) hC2_2 hcos2).trans
        (by linarith [abs_nonneg (s₁ - s₂), hd.1])
    rw [show f1 - f2 = (hatC1 s₁ d * Real.cos (hatA0 s₁ d * u) -
        hatC1 s₂ 0 * Real.cos (hatA0 s₂ 0 * u)) +
        (hatC2 s₁ d * Real.cos (2 * hatA0 s₁ d * u) -
        hatC2 s₂ 0 * Real.cos (2 * hatA0 s₂ 0 * u)) by dsimp [f1, f2]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hXD_diff : ‖hatX0Deriv (sigma0OfInit s₁ d) d - hatX0Deriv (sigma0OfInit s₂ 0) 0‖ ≤
      30 * |s₁ - s₂| + 50 * d := by
    have hU0 := U2_00_def; have hU1 := U2_10_def; set σa := sigma0OfInit s₁ d
    have hda : |(1 + U2_00 / 2 * d) * (-16 - 40 * σa) - (-16 - 40 * s₂)| ≤
        50 * |σa - s₂| + 20 * d := by
      rw [show (1 + U2_00 / 2 * d) * (-16 - 40 * σa) - (-16 - 40 * s₂) =
        -40 * (σa - s₂) + U2_00 / 2 * d * (-16 - 40 * σa) by ring]
      have t1 : |-40 * (σa - s₂)| ≤ 40 * |σa - s₂| := by rw [abs_mul]; norm_num
      have t2 : |U2_00 / 2 * d * (-16 - 40 * σa)| ≤ 20 * d := by
        rw [abs_mul, abs_of_nonneg (by rw [hU0]; positivity [hd.1])]
        have h16 : |-16 - 40 * σa| ≤ 40 := by
          rw [abs_le]; constructor <;> nlinarith [hσ1_45.1, hσ1_45.2]
        rw [hU0]; nlinarith [hd.1]
      linarith [abs_add_le (-40 * (σa - s₂)) (U2_00 / 2 * d * (-16 - 40 * σa)),
        abs_nonneg (σa - s₂)]
    have hsq : 0.4 < Real.sqrt (3 - 4 * σa - 4 * σa ^ 2) := Real.lt_sqrt_of_sq_lt (by
      rw [show 3 - 4 * σa - 4 * σa ^ 2 = (1 - 2 * σa) * (3 + 2 * σa) by ring]
      nlinarith [hσ1_45.1, hσ1_45.2])
    have hdb : |5 * U2_10 / 3 * d * (-8 * σa * (2 * σa + 3) /
        Real.sqrt (3 - 4 * σa - 4 * σa ^ 2))| ≤ 40 * d := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos U2_10_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hd.1,
        abs_of_pos (by linarith : 0 < Real.sqrt (3 - 4 * σa - 4 * σa ^ 2))]
      have hn : |-8 * σa * (2 * σa + 3)| ≤ 16 := by
        rw [abs_le]; constructor <;> nlinarith [hσ1_45.1, hσ1_45.2]
      have hq : |-8 * σa * (2 * σa + 3)| / Real.sqrt (3 - 4 * σa - 4 * σa ^ 2) ≤ 40 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      rw [hU1]; nlinarith [hd.1]
    have hXDa : ‖hatX0Deriv σa d - hatX0Deriv s₂ 0‖ ≤ 30 * |σa - s₂| + 20 * d := by
      refine norm_matrix_le_of_row_sum (by positivity [hd.1]) ?_ ?_ <;>
        simp only [Matrix.sub_apply, hatX0Deriv_apply, ↓reduceIte, one_ne_zero, mul_zero, sub_self,
          abs_zero, zero_add, add_zero, sub_zero, zero_mul]
      · rw [show (1 / 4 : ℝ) * -((1 + U2_00 / 2 * d) * (-16 - 40 * σa) - 5 * U2_10 / 3 * d *
            (-8 * σa * (2 * σa + 3) / Real.sqrt (3 - 4 * σa - 4 * σa ^ 2))) -
            (1 / 4 : ℝ) * -(1 * (-16 - 40 * s₂)) = -(1 / 4 : ℝ) * (((1 + U2_00 / 2 * d) *
            (-16 - 40 * σa) - (-16 - 40 * s₂)) - 5 * U2_10 / 3 * d * (-8 * σa * (2 * σa + 3) /
            Real.sqrt (3 - 4 * σa - 4 * σa ^ 2))) by ring, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        linarith [abs_sub ((1 + U2_00 / 2 * d) * (-16 - 40 * σa) - (-16 - 40 * s₂))
          (5 * U2_10 / 3 * d * (-8 * σa * (2 * σa + 3) / Real.sqrt (3 - 4 * σa - 4 * σa ^ 2))),
          abs_nonneg (σa - s₂), hd.1]
      · rw [show (1 / 4 : ℝ) * ((1 + U2_00 / 2 * d) * (-16 - 40 * σa) + 5 * U2_10 / 3 * d *
            (-8 * σa * (2 * σa + 3) / Real.sqrt (3 - 4 * σa - 4 * σa ^ 2))) -
            (1 / 4 : ℝ) * (1 * (-16 - 40 * s₂)) = (1 / 4 : ℝ) * (((1 + U2_00 / 2 * d) *
            (-16 - 40 * σa) - (-16 - 40 * s₂)) + 5 * U2_10 / 3 * d * (-8 * σa * (2 * σa + 3) /
            Real.sqrt (3 - 4 * σa - 4 * σa ^ 2))) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        linarith [abs_add_le ((1 + U2_00 / 2 * d) * (-16 - 40 * σa) - (-16 - 40 * s₂))
          (5 * U2_10 / 3 * d * (-8 * σa * (2 * σa + 3) / Real.sqrt (3 - 4 * σa - 4 * σa ^ 2))),
          abs_nonneg (σa - s₂), hd.1]
    rw [hσ2_eq]; linarith [hσ1_diff]
  have hosc : ‖f1 • hatX0Deriv (sigma0OfInit s₁ d) d - f2 • hatX0Deriv (sigma0OfInit s₂ 0) 0‖ ≤
      750 * |s₁ - s₂| + 300 * d := by
    rw [show f1 • hatX0Deriv (sigma0OfInit s₁ d) d - f2 • hatX0Deriv (sigma0OfInit s₂ 0) 0 =
      (f1 - f2) • hatX0Deriv (sigma0OfInit s₁ d) d +
        f2 • (hatX0Deriv (sigma0OfInit s₁ d) d - hatX0Deriv (sigma0OfInit s₂ 0) 0) by
      rw [sub_smul, smul_sub]; abel]
    have p1 : ‖(f1 - f2) • hatX0Deriv (sigma0OfInit s₁ d) d‖ ≤ 675 * |s₁ - s₂| + 240 * d := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hf_diff (norm_hatX0Deriv_le hσ1 hd) (norm_nonneg _)
        (by positivity [hd.1])).trans (by linarith)
    have p2 : ‖f2 • (hatX0Deriv (sigma0OfInit s₁ d) d - hatX0Deriv (sigma0OfInit s₂ 0) 0)‖ ≤
        30 * |s₁ - s₂| + 50 * d := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hf2_bd hXD_diff (norm_nonneg _) (by norm_num)).trans (by linarith)
    exact (norm_add_le _ _).trans (by linarith [abs_nonneg (s₁ - s₂), hd.1])
  rw [hatBFull_def, hatBFull_def,
    show hatBMat s₁ (hatA0 s₁ d * u) + f1 • hatX0Deriv (sigma0OfInit s₁ d) d -
      (hatBMat s₂ (hatA0 s₂ 0 * u) + f2 • hatX0Deriv (sigma0OfInit s₂ 0) 0) =
      (hatBMat s₁ (hatA0 s₁ d * u) - hatBMat s₂ (hatA0 s₂ 0 * u)) +
      (f1 • hatX0Deriv (sigma0OfInit s₁ d) d - f2 • hatX0Deriv (sigma0OfInit s₂ 0) 0) by
      dsimp [f1, f2]; abel]
  exact (norm_add_le _ _).trans (by linarith [abs_nonneg (s₁ - s₂), hd.1])

private lemma norm_hatN1_sub_limit_le {s0 sk d T Tk : ℝ}
    (hs0 : s0 ∈ Set.Icc (0.12 : ℝ) 0.40) (hsk : sk ∈ Set.Icc (0.12 : ℝ) 0.40)
    (hd : d ∈ Set.Icc 0 deltaMax) (hT : T ∈ Set.Icc (0 : ℝ) 16) (hTk : Tk ∈ Set.Icc (0 : ℝ) 16) :
    ‖hatN1 s0 d T - hatN1 sk 0 Tk‖ ≤ (500000 * Real.exp 64 ^ 5) * (|s0 - sk| + d + |T - Tk|) := by
  have hs0_49 : s0 ∈ Set.Icc (0 : ℝ) 0.49 := ⟨by linarith [hs0.1], by linarith [hs0.2]⟩
  have hsk_49 : sk ∈ Set.Icc (0 : ℝ) 0.49 := ⟨by linarith [hsk.1], by linarith [hsk.2]⟩
  have ⟨hC0_nn, _, _, _, hσ0⟩ := hatC_bounds hs0_49 hd
  have hsk_495 : sk ∈ Set.Icc (0 : ℝ) 0.495 := ⟨by linarith [hsk.1], by linarith [hsk.2]⟩
  have hσk_eq : sigma0OfInit sk 0 = sk := by rw [sigma0OfInit_def, zero_mul, add_zero]
  have hσ_diff : |sigma0OfInit s0 d - sk| ≤ |s0 - sk| + d := by
    rw [sigma0OfInit_def, show s0 + d * hatC0 s0 d - sk = (s0 - sk) + d * hatC0 s0 d by ring]
    have hdc0 : |d * hatC0 s0 d| ≤ d := by
      rw [abs_mul, abs_of_nonneg hd.1, abs_of_nonneg hC0_nn]; nlinarith [hd.1]
    exact (abs_add_le _ _).trans (by linarith)
  have hX_diff : ‖hatX0 (sigma0OfInit s0 d) d - hatX0 sk 0‖ ≤ 15 * |s0 - sk| + 30 * d := by
    linarith [norm_hatX0_sub_le hσ0 hsk_495 hd]
  have hX1 : ‖hatX0 (sigma0OfInit s0 d) d‖ ≤ 4 := norm_hatX0_le hσ0 hd
  have hX2 : ‖hatX0 sk 0‖ ≤ 4 := norm_hatX0_le hsk_495 ⟨le_rfl, deltaMax_pos.le⟩
  have hPsi_diff (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 16) :
      ‖hatPsi0 (sigma0OfInit s0 d) d u - hatPsi0 sk 0 u‖ ≤
        16 * Real.exp 64 ^ 2 * (15 * |s0 - sk| + 30 * d) := by
    rw [hatPsi0_def, hatPsi0_def]
    exact (norm_dysonConst_sub_le hX1 hX2 hu).trans
      (mul_le_mul_of_nonneg_left hX_diff (by positivity))
  have hPsi_inv_diff (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 16) :
      ‖(hatPsi0 (sigma0OfInit s0 d) d u)⁻¹ - (hatPsi0 sk 0 u)⁻¹‖ ≤
        16 * Real.exp 64 ^ 4 * (15 * |s0 - sk| + 30 * d) := by
    set Pa := hatPsi0 (sigma0OfInit s0 d) d u; set Pb := hatPsi0 sk 0 u
    have hu1 : IsUnit Pa.det := by rw [hatPsi0_det]; exact isUnit_one
    have hu2 : IsUnit Pb.det := by rw [hatPsi0_det]; exact isUnit_one
    have halg : Pa⁻¹ - Pb⁻¹ = Pa⁻¹ * (Pb - Pa) * Pb⁻¹ := by
      calc Pa⁻¹ - Pb⁻¹ = Pa⁻¹ * (Pb * Pb⁻¹) - (Pa⁻¹ * Pa) * Pb⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hu2, Matrix.nonsing_inv_mul _ hu1, mul_one, one_mul]
        _ = Pa⁻¹ * (Pb - Pa) * Pb⁻¹ := by noncomm_ring
    rw [halg]
    have hPai : ‖Pa⁻¹‖ ≤ Real.exp 64 := by
      dsimp [Pa]; rw [hatPsi0_inv]
      exact norm_hatPsi0_le hσ0 hd (by rw [abs_neg, abs_of_nonneg hu.1]; exact hu.2)
    have hPbi : ‖Pb⁻¹‖ ≤ Real.exp 64 := by
      dsimp [Pb]; rw [hatPsi0_inv]
      exact norm_hatPsi0_le hsk_495 ⟨le_rfl, deltaMax_pos.le⟩
        (by rw [abs_neg, abs_of_nonneg hu.1]; exact hu.2)
    have hd_sym : ‖Pb - Pa‖ ≤ 16 * Real.exp 64 ^ 2 * (15 * |s0 - sk| + 30 * d) := by
      rw [norm_sub_rev]; exact hPsi_diff u hu
    have hnn_rhs : 0 ≤ 15 * |s0 - sk| + 30 * d := by positivity [hd.1]
    exact ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hPai hd_sym (norm_nonneg _) (Real.exp_pos 64).le)) hPbi (norm_nonneg _)
      (by positivity))).trans_eq (by ring)
  let F1 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦
    (hatPsi0 (sigma0OfInit s0 d) d u)⁻¹ * hatBFull s0 d u * hatPsi0 (sigma0OfInit s0 d) d u
  let F2 : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦
    (hatPsi0 sk 0 u)⁻¹ * hatBFull sk 0 u * hatPsi0 sk 0 u
  have hF1_c : Continuous F1 :=
    ((continuous_hatPsi0_inv _ _).mul (continuous_hatBFull s0 d)).mul (continuous_hatPsi0 _ _)
  have hF2_c : Continuous F2 :=
    ((continuous_hatPsi0_inv _ _).mul (continuous_hatBFull sk 0)).mul (continuous_hatPsi0 _ _)
  have hsplit : hatN1 s0 d T - hatN1 sk 0 Tk =
      (∫ u in (0 : ℝ)..Tk, (F1 u - F2 u)) + ∫ u in Tk..T, F1 u := by
    rw [hatN1_def, hatN1_def, hσk_eq]
    rw [show (∫ u in (0 : ℝ)..T, F1 u) - (∫ u in (0 : ℝ)..Tk, F2 u) =
        (∫ u in (0 : ℝ)..Tk, F1 u) - (∫ u in (0 : ℝ)..Tk, F2 u) + ∫ u in Tk..T, F1 u by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF1_c.intervalIntegrable (μ := MeasureTheory.volume) 0 Tk)
        (hF1_c.intervalIntegrable (μ := MeasureTheory.volume) Tk T)]; abel,
      intervalIntegral.integral_sub
        (hF1_c.intervalIntegrable (μ := MeasureTheory.volume) 0 Tk)
        (hF2_c.intervalIntegrable (μ := MeasureTheory.volume) 0 Tk)]
  rw [hsplit]
  have hE0 : 0 ≤ Real.exp 64 := (Real.exp_pos 64).le
  have hE1 : 1 ≤ Real.exp 64 := Real.one_le_exp (by norm_num)
  have hE25 : Real.exp 64 ^ 2 ≤ Real.exp 64 ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hE35 : Real.exp 64 ^ 3 ≤ Real.exp 64 ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hF1_bd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 16) : ‖F1 u‖ ≤ 24 * Real.exp 64 ^ 2 := by
    dsimp [F1]
    have hP : ‖hatPsi0 (sigma0OfInit s0 d) d u‖ ≤ Real.exp 64 :=
      norm_hatPsi0_le hσ0 hd (by rw [abs_of_nonneg hu.1]; exact hu.2)
    have hPi : ‖(hatPsi0 (sigma0OfInit s0 d) d u)⁻¹‖ ≤ Real.exp 64 := by
      rw [hatPsi0_inv]
      exact norm_hatPsi0_le hσ0 hd (by rw [abs_neg, abs_of_nonneg hu.1]; exact hu.2)
    exact ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hPi (norm_hatBFull_le hs0_49 hd u) (norm_nonneg _) hE0))
      hP (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hI1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Tk)
    (C := 30000 * Real.exp 64 ^ 5 * (|s0 - sk| + d)) fun u hu ↦ by
      rw [Set.uIoc_of_le hTk.1] at hu
      have hu16 : u ∈ Set.Icc (0 : ℝ) 16 := ⟨hu.1.le, hu.2.trans hTk.2⟩
      set Pa := hatPsi0 (sigma0OfInit s0 d) d u; set Pb := hatPsi0 sk 0 u
      set Ba := hatBFull s0 d u; set Bb := hatBFull sk 0 u
      change ‖F1 u - F2 u‖ ≤ _
      rw [show F1 u - F2 u =
          (Pa⁻¹ - Pb⁻¹) * Ba * Pa + Pb⁻¹ * (Ba - Bb) * Pa + Pb⁻¹ * Bb * (Pa - Pb) by
        dsimp [F1, F2, Pa, Pb, Ba, Bb]; noncomm_ring]
      have hPa : ‖Pa‖ ≤ Real.exp 64 := norm_hatPsi0_le hσ0 hd
        (by rw [abs_of_nonneg hu16.1]; exact hu16.2)
      have hPbi : ‖Pb⁻¹‖ ≤ Real.exp 64 := by
        dsimp [Pb]; rw [hatPsi0_inv]
        exact norm_hatPsi0_le hsk_495 ⟨le_rfl, deltaMax_pos.le⟩
          (by rw [abs_neg, abs_of_nonneg hu16.1]; exact hu16.2)
      have hBa : ‖Ba‖ ≤ 24 := norm_hatBFull_le hs0_49 hd u
      have hBb : ‖Bb‖ ≤ 24 := norm_hatBFull_le hsk_49 ⟨le_rfl, deltaMax_pos.le⟩ u
      have hnn : 0 ≤ |s0 - sk| + d := by positivity [hd.1]
      have hnn1 : 0 ≤ 15 * |s0 - sk| + 30 * d := by positivity [hd.1]
      have t1 : ‖(Pa⁻¹ - Pb⁻¹) * Ba * Pa‖ ≤ 11520 * Real.exp 64 ^ 5 * (|s0 - sk| + d) := by
        have b2 : ‖(Pa⁻¹ - Pb⁻¹) * Ba * Pa‖ ≤
            Real.exp 64 ^ 5 * (16 * (15 * |s0 - sk| + 30 * d) * 24) :=
          ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul (hPsi_inv_diff u hu16) hBa (norm_nonneg _) (by positivity)))
            hPa (norm_nonneg _) (by positivity))).trans (by ring_nf; rfl)
        exact b2.trans (by
          rw [show 11520 * Real.exp 64 ^ 5 * (|s0 - sk| + d) =
            Real.exp 64 ^ 5 * (11520 * (|s0 - sk| + d)) by ring]
          exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (s0 - sk), hd.1])
            (pow_nonneg hE0 5))
      have t2 : ‖Pb⁻¹ * (Ba - Bb) * Pa‖ ≤ 4000 * Real.exp 64 ^ 5 * (|s0 - sk| + d) := by
        have b2 : ‖Pb⁻¹ * (Ba - Bb) * Pa‖ ≤ Real.exp 64 ^ 2 * (4000 * |s0 - sk| + 1500 * d) :=
          ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul hPbi (norm_hatBFull_sub_le hs0 hsk hd hu16) (norm_nonneg _) hE0))
            hPa (norm_nonneg _) (by positivity [hd.1]))).trans (by ring_nf; rfl)
        exact b2.trans (by
          rw [show 4000 * Real.exp 64 ^ 5 * (|s0 - sk| + d) =
            Real.exp 64 ^ 5 * (4000 * (|s0 - sk| + d)) by ring]
          exact mul_le_mul hE25 (by linarith [hd.1]) (by positivity [hd.1]) (pow_nonneg hE0 5))
      have t3 : ‖Pb⁻¹ * Bb * (Pa - Pb)‖ ≤ 11520 * Real.exp 64 ^ 5 * (|s0 - sk| + d) := by
        have b2 : ‖Pb⁻¹ * Bb * (Pa - Pb)‖ ≤
            Real.exp 64 ^ 3 * (24 * 16 * (15 * |s0 - sk| + 30 * d)) :=
          ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul hPbi hBb (norm_nonneg _) hE0)) (hPsi_diff u hu16) (norm_nonneg _)
            (by positivity))).trans (by ring_nf; rfl)
        exact b2.trans (by
          rw [show 11520 * Real.exp 64 ^ 5 * (|s0 - sk| + d) =
            Real.exp 64 ^ 5 * (11520 * (|s0 - sk| + d)) by ring]
          exact mul_le_mul hE35 (by nlinarith [abs_nonneg (s0 - sk), hd.1])
            (by positivity [hd.1]) (pow_nonneg hE0 5))
      have htri :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)
      linarith [htri, mul_nonneg (pow_nonneg hE0 5) hnn]
  rw [sub_zero, abs_of_nonneg hTk.1] at hI1
  have hI1_bd :
      ‖∫ u in (0 : ℝ)..Tk, (F1 u - F2 u)‖ ≤ 500000 * Real.exp 64 ^ 5 * (|s0 - sk| + d) := by
    have h1 := hI1.trans (mul_le_mul_of_nonneg_left hTk.2 (by positivity [hd.1]))
    have h2 : 30000 * Real.exp 64 ^ 5 * (|s0 - sk| + d) * 16 ≤
        500000 * Real.exp 64 ^ 5 * (|s0 - sk| + d) := by
      rw [show 30000 * Real.exp 64 ^ 5 * (|s0 - sk| + d) * 16 =
          (30000 * 16) * (Real.exp 64 ^ 5 * (|s0 - sk| + d)) by ring,
        show 500000 * Real.exp 64 ^ 5 * (|s0 - sk| + d) =
          500000 * (Real.exp 64 ^ 5 * (|s0 - sk| + d)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity [hd.1])
    exact h1.trans h2
  have hI2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Tk) (b := T)
    (C := 24 * Real.exp 64 ^ 2) fun u hu ↦ by
      have hu16 : u ∈ Set.Icc (0 : ℝ) 16 := by
        rcases le_total Tk T with hle | hle
        · rw [Set.uIoc_of_le hle] at hu; exact ⟨hTk.1.trans hu.1.le, hu.2.trans hT.2⟩
        · rw [Set.uIoc_of_ge hle] at hu; exact ⟨hT.1.trans hu.1.le, hu.2.trans hTk.2⟩
      exact hF1_bd u hu16
  have hI2_bd : ‖∫ u in Tk..T, F1 u‖ ≤ 500000 * Real.exp 64 ^ 5 * |T - Tk| := by
    refine hI2.trans ?_; nlinarith [abs_nonneg (T - Tk)]
  exact (norm_add_le _ _).trans (by linarith [hI1_bd, hI2_bd])

theorem hatN1_det_near_resonance (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ∃ d0 > 0, ∃ r0 > 0, ∃ M > 0, d0 ≤ deltaMax ∧
      ∀ d ∈ Set.Ioc 0 d0, ∀ s0 : ℝ,
        |s0 - (if k = 1 then hatGamma0_1 else hatGamma0_2)| ≤ r0 →
        let L := LOfDelta d
        L ∈ Set.Ioc 0 LMax ∧ L * s0 ∈ Set.Icc 0 (0.49 * L) ∧
          calHCP L 0 (L * s0) 0 0 ∈ Set.Icc (EMin L) (EMax L) ∧
          |(hatN1 s0 d (hatPeriodOfEnergy d (hatHCPCirc s0 0 d))).det - (hatN1Limit k).det| ≤
            M * (|s0 - (if k = 1 then hatGamma0_1 else hatGamma0_2)| + d) := by
  obtain ⟨MT, hMT_pos, hMT⟩ := hatPeriodOfEnergy_first_order
  set sk : ℝ := if k = 1 then hatGamma0_1 else hatGamma0_2
  have hsk_mem : sk ∈ Set.Icc (0.15 : ℝ) 0.35 := by
    rcases hk with rfl | rfl <;> simp only [sk, ↓reduceIte, Nat.reduceEqDiff]
    · exact ⟨by linarith [hatGamma0_1_bounds.1], by linarith [hatGamma0_1_bounds.2]⟩
    · exact ⟨by linarith [hatGamma0_2_bounds.1], by linarith [hatGamma0_2_bounds.2]⟩
  have hsk_40 : sk ∈ Set.Icc (0.12 : ℝ) 0.40 :=
    ⟨by linarith [hsk_mem.1], by linarith [hsk_mem.2]⟩
  have hsk_49 : sk ∈ Set.Icc (0 : ℝ) 0.49 :=
    ⟨by linarith [hsk_mem.1], by linarith [hsk_mem.2]⟩
  let Tk : ℝ := 2 * Real.pi / (1 + 2 * sk)
  have hTk_mem : Tk ∈ Set.Icc (0 : ℝ) 16 := by
    have h12 : 1 ≤ 1 + 2 * sk := by linarith [hsk_mem.1]
    have hpi := Real.pi_lt_four
    exact ⟨by positivity, (div_le_self (by positivity) h12).trans (by linarith)⟩
  have hTk_eq : hatN1 sk 0 Tk = hatN1Limit k := by
    rcases hk with rfl | rfl
    · simp only [Tk, sk, ↓reduceIte]; exact hatN1_limit_one
    · simp only [Tk, sk, Nat.reduceEqDiff, ↓reduceIte]; exact hatN1_limit_two
  let E64 := Real.exp 64
  let CN : ℝ := 500000 * E64 ^ 5 * (MT + 10 + 1)
  let CN0 : ℝ := 16 * E64 ^ 2 * 24
  let M : ℝ := 4 * CN0 * CN + 2 * CN ^ 2 * 0.2
  have hE64_pos : 0 < E64 := Real.exp_pos 64
  refine ⟨deltaMax, deltaMax_pos, 0.03, by norm_num, M, by positivity, le_rfl, fun d hd s0 hs0 ↦ ?_⟩
  intro L
  have hd_cc : d ∈ Set.Icc 0 deltaMax := ⟨hd.1.le, hd.2⟩
  have hL_mem : L ∈ Set.Ioc 0 LMax := LOfDelta_mem hd.1 hd.2
  have hs0_40 : s0 ∈ Set.Icc (0.12 : ℝ) 0.40 := by
    rw [abs_le] at hs0; exact ⟨by linarith [hsk_mem.1], by linarith [hsk_mem.2]⟩
  have hs0_49 : s0 ∈ Set.Icc (0 : ℝ) 0.49 := ⟨by linarith [hs0_40.1], by linarith [hs0_40.2]⟩
  have hEhat := hatHCPCirc_admissible_of_le_40 hd_cc ⟨hs0_49.1, hs0_40.2⟩
  have hE_mem : calHCP L 0 (L * s0) 0 0 ∈ Set.Icc (EMin L) (EMax L) := by
    have hdL := delta_LOfDelta hd.1.le
    have hE_eq := calHCPCirc_eq_hatHCPCirc (L := L) (s := s0) (h := 0) hL_mem.1
    change calHCP L 0 (L * s0) 0 0 = _ at hE_eq
    rw [hE_eq, EMin_eq hL_mem.1, EMax_eq hL_mem.1, hdL]
    have hk_nn : 0 ≤ rho0 / (16 * L ^ 6) := by positivity [rho0_pos]
    exact ⟨mul_le_mul_of_nonneg_left hEhat.1 hk_nn, mul_le_mul_of_nonneg_left hEhat.2 hk_nn⟩
  refine ⟨hL_mem, ⟨mul_nonneg hL_mem.1.le hs0_49.1, by nlinarith [hs0_49.2, hL_mem.1]⟩, hE_mem, ?_⟩
  set hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
  have hT_pos := hatPeriodOfEnergy_pos hd_cc hEhat
  have hT_16 : hatT ≤ 16 :=
    (hatPeriodOfEnergy_bounds hd_cc hEhat).2.trans (by linarith [Real.pi_lt_four])
  have hT_diff : |hatT - Tk| ≤ 10 * |s0 - sk| + MT * d := by
    have h1 := hMT d s0 hd_cc ⟨hs0_49.1, by linarith [hs0_49.2]⟩ hEhat
    have h2 : |2 * Real.pi / (1 + 2 * s0) - Tk| ≤ 10 * |s0 - sk| := by
      dsimp [Tk]
      have h1s : 1.24 ≤ 1 + 2 * s0 := by linarith [hs0_40.1]
      have h1k : 1.3 ≤ 1 + 2 * sk := by linarith [hsk_mem.1]
      have hden : 1.612 ≤ (1 + 2 * s0) * (1 + 2 * sk) := by nlinarith
      rw [show 2 * Real.pi / (1 + 2 * s0) - 2 * Real.pi / (1 + 2 * sk) =
        (-4 * Real.pi * (s0 - sk)) / ((1 + 2 * s0) * (1 + 2 * sk)) by
          field_simp [(by linarith : 1 + 2 * s0 ≠ 0), (by linarith : 1 + 2 * sk ≠ 0)]; ring,
        abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos Real.pi_pos, abs_of_pos (by linarith : 0 < (1 + 2 * s0) * (1 + 2 * sk)),
        div_le_iff₀ (by linarith)]
      have hpi := Real.pi_lt_four
      calc 4 * Real.pi * |s0 - sk| ≤ 16 * |s0 - sk| := by nlinarith [abs_nonneg (s0 - sk)]
        _ ≤ 10 * |s0 - sk| * ((1 + 2 * s0) * (1 + 2 * sk)) := by nlinarith [abs_nonneg (s0 - sk)]
    rw [show hatT - Tk = (hatT - 2 * Real.pi / (1 + 2 * s0)) +
      (2 * Real.pi / (1 + 2 * s0) - Tk) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hN_lip : ‖hatN1 s0 d hatT - hatN1Limit k‖ ≤ CN * (|s0 - sk| + d) := by
    rw [← hTk_eq]
    have h1 := norm_hatN1_sub_limit_le hs0_40 hsk_40 hd_cc ⟨hT_pos.le, hT_16⟩ hTk_mem
    have h2 : |s0 - sk| + d + |hatT - Tk| ≤ (MT + 10 + 1) * (|s0 - sk| + d) := by
      have hds : 0 ≤ |s0 - sk| := abs_nonneg _
      have hdd : 0 ≤ d := hd.1.le
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 500000 * Real.exp 64 ^ 5)
    exact h1.trans (hmul.trans (le_of_eq (by
      change (500000 * Real.exp 64 ^ 5) * ((MT + 10 + 1) * (|s0 - sk| + d)) =
        (500000 * E64 ^ 5 * (MT + 10 + 1)) * (|s0 - sk| + d)
      dsimp [E64]; ring)))
  have hNk_bd : ‖hatN1Limit k‖ ≤ CN0 := by
    rw [← hTk_eq]
    exact hatN1_norm_le hsk_49 ⟨le_rfl, deltaMax_pos.le⟩ hTk_mem.1 hTk_mem.2
  have hsum_bd : |s0 - sk| + d ≤ 0.2 := by
    have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
    linarith
  set B := hatN1 s0 d hatT - hatN1Limit k
  have hdet := det_add_sub_det (hatN1Limit k) B
  rw [show hatN1Limit k + B = hatN1 s0 d hatT by dsimp [B]; abel] at hdet
  have ht1 : 4 * ‖hatN1Limit k‖ * ‖B‖ ≤ 4 * CN0 * CN * (|s0 - sk| + d) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNk_bd (by norm_num))
      (norm_nonneg B)).trans (mul_le_mul_of_nonneg_left hN_lip (by positivity)) |>.trans_eq
      (by ring)
  have ht2 : 2 * ‖B‖ ^ 2 ≤ 2 * CN ^ 2 * 0.2 * (|s0 - sk| + d) := by
    have hsq1 : ‖B‖ ^ 2 ≤ CN ^ 2 * (|s0 - sk| + d) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hN_lip 2).trans_eq (by ring)
    have hsq2 : (|s0 - sk| + d) ^ 2 ≤ 0.2 * (|s0 - sk| + d) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hsum_bd (by positivity [hd.1])
    calc 2 * ‖B‖ ^ 2 ≤ 2 * (CN ^ 2 * (|s0 - sk| + d) ^ 2) := by linarith
      _ ≤ 2 * (CN ^ 2 * (0.2 * (|s0 - sk| + d))) := by gcongr
      _ = 2 * CN ^ 2 * 0.2 * (|s0 - sk| + d) := by ring
  exact hdet.trans (by dsimp [M]; linarith)

private lemma hatGammaLevel_lip_s0 {d s₁ s₂ θ : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (h₁ : s₁ ∈ Set.Icc (0.12 : ℝ) 0.40) (h₂ : s₂ ∈ Set.Icc (0.12 : ℝ) 0.40) :
    |hatGammaLevel d (hatHCPCirc s₁ 0 d) θ - hatGammaLevel d (hatHCPCirc s₂ 0 d) θ| ≤
      7 * |s₁ - s₂| := by
  have hE1 := hatHCPCirc_admissible_of_le_40 hd ⟨by linarith [h₁.1], h₁.2⟩
  have hE2 := hatHCPCirc_admissible_of_le_40 hd ⟨by linarith [h₂.1], h₂.2⟩
  set g1 := hatGammaLevel d (hatHCPCirc s₁ 0 d) θ
  set g2 := hatGammaLevel d (hatHCPCirc s₂ 0 d) θ
  have hg1 := hatGammaLevel_spec hd hE1 θ; have hg2 := hatGammaLevel_spec hd hE2 θ
  have hE_lip : |hatHCPCirc s₁ 0 d - hatHCPCirc s₂ 0 d| ≤ 35 * |s₁ - s₂| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ hatHCPCirc s 0 d) (f' := fun s ↦ -12 * periodicF s 0 d) (C := 35)
      (fun s hs ↦
        (hasDerivAt_hatHCPCirc (by linarith [hs.1]) (by linarith [hs.2])).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs49 : s ∈ Set.Icc (0 : ℝ) 0.49 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hF := (lem_firstcondition_op (s := s) (h := 0) hs49 hd).2.2.2.2
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12),
          abs_of_pos (by linarith [hF.1])]
        linarith [hF.2.1])
      (convex_Icc (0.12 : ℝ) 0.40) h₂ h₁
    simpa only [Real.norm_eq_abs] using hmvt
  have hG_lb : 6 * |g1 - g2| ≤ |hatHCPCirc g1 θ d - hatHCPCirc g2 θ d| := by
    have hmono {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 0.49) (hb : b ∈ Set.Icc (0 : ℝ) 0.49)
        (hab : a ≤ b) : 6 * (b - a) ≤ hatHCPCirc a θ d - hatHCPCirc b θ d := by
      let f : ℝ → ℝ := fun s ↦ -hatHCPCirc s θ d - 6 * s
      have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) 0.49) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 0.49)
          (fun s hs ↦ (((hasDerivAt_hatHCPCirc (by linarith [hs.1])
            (by linarith [hs.2])).neg.sub ((hasDerivAt_id' s).const_mul 6)).continuousAt
            ).continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact ((hasDerivAt_hatHCPCirc (by linarith [hs.1]) (by linarith [hs.2])).neg.sub
              ((hasDerivAt_id' s).const_mul 6)).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            have hF := (lem_firstcondition_op (h := θ) ⟨hs.1.le, hs.2.le⟩ hd).2.2.2.2.1
            linarith)
      have := hf_mono ha hb hab; dsimp [f] at this; linarith
    rcases le_total g1 g2 with hle | hle
    · rw [abs_sub_comm g1 g2, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (hmono hg1.1 hg2.1 hle).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
      exact (hmono hg2.1 hg1.1 hle).trans (le_abs_self _)
  have hg_eq :
      |hatHCPCirc g1 θ d - hatHCPCirc g2 θ d| = |hatHCPCirc s₁ 0 d - hatHCPCirc s₂ 0 d| := by
    dsimp [g1, g2]; rw [hg1.2, hg2.2]
  rw [hg_eq] at hG_lb; linarith [hG_lb, hE_lip, abs_nonneg (s₁ - s₂)]

private lemma periodicF_lip_49 {d g₁ g₂ θ : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 0.49) (h₂ : g₂ ∈ Set.Icc (0 : ℝ) 0.49) :
    |periodicF g₁ θ d - periodicF g₂ θ d| ≤ 100 * |g₁ - g₂| := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hU0 := U2_00_def; have hU1 := U2_10_def; have hU2 := U2_20_def
  have hA : |periodicA g₁ d - periodicA g₂ d| ≤ 3 * |g₁ - g₂| := by
    rw [periodicA_def, periodicA_def, show (1 + 2 * g₁) * (1 + d * U2_00 / 2) -
        (1 + 2 * g₂) * (1 + d * U2_00 / 2) = 2 * (1 + d * U2_00 / 2) * (g₁ - g₂) by ring, abs_mul,
      abs_of_pos (by rw [hU0]; nlinarith [hd.1])]
    rw [hU0]; nlinarith [abs_nonneg (g₁ - g₂), hd.1]
  have hC : |periodicC g₁ d - periodicC g₂ d| ≤ |g₁ - g₂| := by
    rw [periodicC_def, periodicC_def, show -(1 / 6 : ℝ) * d * U2_20 * (1 + 2 * g₁) -
        -(1 / 6 : ℝ) * d * U2_20 * (1 + 2 * g₂) = -((1 / 3 : ℝ) * d * U2_20) * (g₁ - g₂) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by rw [hU2]; positivity [hd.1])]
    rw [hU2]; nlinarith [abs_nonneg (g₁ - g₂), hd.1]
  have hB : |periodicB g₁ d - periodicB g₂ d| ≤ 96 * |g₁ - g₂| := by
    set r1 := Real.sqrt ((1 - 2 * g₁) * (3 + 2 * g₁))
    set r2 := Real.sqrt ((1 - 2 * g₂) * (3 + 2 * g₂))
    have hrd1 : 0.06 ≤ (1 - 2 * g₁) * (3 + 2 * g₁) := by nlinarith [h₁.1, h₁.2]
    have hrd2 : 0.06 ≤ (1 - 2 * g₂) * (3 + 2 * g₂) := by nlinarith [h₂.1, h₂.2]
    have hr1_lo : 0.24 < r1 := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
    have hr2_lo : 0.24 < r2 := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
    have hr2_hi : r2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [h₂.1, h₂.2])
    have hr_lip : |r1 - r2| ≤ 17 * |g₁ - g₂| := by
      have hsq : r1 ^ 2 - r2 ^ 2 = -4 * (1 + g₁ + g₂) * (g₁ - g₂) := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      have hmul : |r1 - r2| * (r1 + r2) = 4 * (1 + g₁ + g₂) * |g₁ - g₂| := by
        rw [← abs_of_pos (show 0 < r1 + r2 by linarith), ← abs_mul,
          show (r1 - r2) * (r1 + r2) = r1 ^ 2 - r2 ^ 2 by ring, hsq, abs_mul, abs_mul,
          abs_of_pos (by linarith [h₁.1, h₂.1] : 0 < 1 + g₁ + g₂)]; norm_num
      nlinarith [abs_nonneg (r1 - r2), abs_nonneg (g₁ - g₂), h₁.2, h₂.2]
    set p1 := 1 - 4 * g₁ - 4 * g₁ ^ 2; set p2 := 1 - 4 * g₂ - 4 * g₂ ^ 2
    have hp2 : |p2| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [h₂.1, h₂.2]
    have hp_diff : |p1 - p2| ≤ 8 * |g₁ - g₂| := by
      rw [show p1 - p2 = (-4 - 4 * (g₁ + g₂)) * (g₁ - g₂) by dsimp [p1, p2]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by rw [abs_le]; constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]) (abs_nonneg _)
    have hnum : |p1 * r2 - p2 * r1| ≤ 50 * |g₁ - g₂| := by
      rw [show p1 * r2 - p2 * r1 = (p1 - p2) * r2 + p2 * (r2 - r1) by ring]
      have t1 : |(p1 - p2) * r2| ≤ 16 * |g₁ - g₂| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < r2)]; nlinarith [abs_nonneg (g₁ - g₂)]
      have t2 : |p2 * (r2 - r1)| ≤ 34 * |g₁ - g₂| := by
        rw [abs_mul, abs_sub_comm r2 r1]; nlinarith [abs_nonneg p2, abs_nonneg (g₁ - g₂)]
      linarith [abs_add_le ((p1 - p2) * r2) (p2 * (r2 - r1))]
    rw [periodicB_def, periodicB_def, show (2 / 3 : ℝ) * d * U2_10 * p1 / r1 -
        (2 / 3 : ℝ) * d * U2_10 * p2 / r2 =
        ((2 / 3 : ℝ) * d * U2_10 * (p1 * r2 - p2 * r1)) / (r1 * r2) by
        field_simp [show r1 ≠ 0 by linarith, show r2 ≠ 0 by linarith],
      abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
      abs_of_nonneg hd.1, abs_of_pos U2_10_pos, abs_of_pos (by positivity : 0 < r1 * r2),
      div_le_iff₀ (by positivity)]
    have hr12 : (0.0576 : ℝ) ≤ r1 * r2 := by nlinarith only [hr1_lo, hr2_lo]
    rw [hU1]; nlinarith [abs_nonneg (g₁ - g₂), hd.1]
  rw [periodicF_def, periodicF_def, show (periodicA g₁ d + periodicB g₁ d * Real.cos θ +
      periodicC g₁ d * Real.cos (2 * θ)) - (periodicA g₂ d + periodicB g₂ d * Real.cos θ +
      periodicC g₂ d * Real.cos (2 * θ)) = (periodicA g₁ d - periodicA g₂ d) +
      (periodicB g₁ d - periodicB g₂ d) * Real.cos θ +
      (periodicC g₁ d - periodicC g₂ d) * Real.cos (2 * θ) by ring]
  have tB : |(periodicB g₁ d - periodicB g₂ d) * Real.cos θ| ≤ 96 * |g₁ - g₂| := by
    rw [abs_mul]; exact (mul_le_mul hB (Real.abs_cos_le_one _) (abs_nonneg _)
      (by positivity)).trans (by ring_nf; rfl)
  have tC : |(periodicC g₁ d - periodicC g₂ d) * Real.cos (2 * θ)| ≤ |g₁ - g₂| := by
    rw [abs_mul]; exact (mul_le_mul hC (Real.abs_cos_le_one _) (abs_nonneg _)
      (by positivity)).trans (by ring_nf; rfl)
  linarith [abs_add_le ((periodicA g₁ d - periodicA g₂ d) +
      (periodicB g₁ d - periodicB g₂ d) * Real.cos θ)
    ((periodicC g₁ d - periodicC g₂ d) * Real.cos (2 * θ)),
    abs_add_le (periodicA g₁ d - periodicA g₂ d) ((periodicB g₁ d - periodicB g₂ d) * Real.cos θ)]

private lemma hatPeriodOfEnergy_cont_40 {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    ContinuousOn (fun s ↦ hatPeriodOfEnergy d (hatHCPCirc s 0 d)) (Set.Icc (0.12 : ℝ) 0.40) := by
  have hlip : ∀ s₁ ∈ Set.Icc (0.12 : ℝ) 0.40, ∀ s₂ ∈ Set.Icc (0.12 : ℝ) 0.40,
      |hatPeriodOfEnergy d (hatHCPCirc s₁ 0 d) - hatPeriodOfEnergy d (hatHCPCirc s₂ 0 d)| ≤
        23000 * |s₁ - s₂| := by
    intro s₁ h₁ s₂ h₂
    have hE1 := hatHCPCirc_admissible_of_le_40 hd ⟨by linarith [h₁.1], h₁.2⟩
    have hE2 := hatHCPCirc_admissible_of_le_40 hd ⟨by linarith [h₂.1], h₂.2⟩
    have hper (s : ℝ) (hE : hatHCPCirc s 0 d ∈ Set.Icc (hatEMin d) (hatEMax d)) :
        hatPeriodOfEnergy d (hatHCPCirc s 0 d) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (periodicF (hatGammaLevel d (hatHCPCirc s 0 d) θ) θ d)⁻¹ := by
      rw [hatPeriodOfEnergy_def, hatTimeOfH_def, ← intervalIntegral.integral_neg]
      simp_rw [inv_neg, neg_neg]
    rw [hper s₁ hE1, hper s₂ hE2]
    have hcont (s : ℝ) (hE : hatHCPCirc s 0 d ∈ Set.Icc (hatEMin d) (hatEMax d)) :
        Continuous fun θ ↦ (periodicF (hatGammaLevel d (hatHCPCirc s 0 d) θ) θ d)⁻¹ := by
      have hg := (contDiff_hatGammaLevel hd hE).continuous
      have hne : ∀ θ, periodicF (hatGammaLevel d (hatHCPCirc s 0 d) θ) θ d ≠ 0 := fun θ ↦ by
        have hF := (lem_firstcondition_op (h := θ) (hatGammaLevel_spec hd hE θ).1 hd).2.2.2.2.1
        linarith
      have hsq_ne : ∀ θ, Real.sqrt ((1 - 2 * hatGammaLevel d (hatHCPCirc s 0 d) θ) *
          (3 + 2 * hatGammaLevel d (hatHCPCirc s 0 d) θ)) ≠ 0 := fun θ ↦ by
        have hs := (hatGammaLevel_spec hd hE θ).1
        exact (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])).ne'
      have hcF : Continuous fun θ ↦ periodicF (hatGammaLevel d (hatHCPCirc s 0 d) θ) θ d := by
        simp_rw [periodicF_def, periodicA_def, periodicB_def, periodicC_def]
        exact ((Continuous.mul (by fun_prop) continuous_const).add
          ((Continuous.div (by fun_prop) (by fun_prop) hsq_ne).mul Real.continuous_cos)).add
          (by fun_prop)
      exact hcF.inv₀ hne
    rw [← intervalIntegral.integral_sub
      ((hcont s₁ hE1).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      ((hcont s₂ hE2).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ ↦ (periodicF (hatGammaLevel d (hatHCPCirc s₁ 0 d) θ) θ d)⁻¹ -
        (periodicF (hatGammaLevel d (hatHCPCirc s₂ 0 d) θ) θ d)⁻¹)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (C := 2800 * |s₁ - s₂|) fun θ _ ↦ by
        have hg1 := (hatGammaLevel_spec hd hE1 θ).1; have hg2 := (hatGammaLevel_spec hd hE2 θ).1
        have hF1 := (lem_firstcondition_op (h := θ) hg1 hd).2.2.2.2.1
        have hF2 := (lem_firstcondition_op (h := θ) hg2 hd).2.2.2.2.1
        set F1 := periodicF (hatGammaLevel d (hatHCPCirc s₁ 0 d) θ) θ d
        set F2 := periodicF (hatGammaLevel d (hatHCPCirc s₂ 0 d) θ) θ d
        change ‖F1⁻¹ - F2⁻¹‖ ≤ 2800 * |s₁ - s₂|
        rw [Real.norm_eq_abs, show F1⁻¹ - F2⁻¹ = (F2 - F1) / (F1 * F2) by
            field_simp [(by linarith : F1 ≠ 0), (by linarith : F2 ≠ 0)],
          abs_div, abs_of_pos (by positivity : 0 < F1 * F2), div_le_iff₀ (by positivity)]
        have hlip_F := (abs_sub_comm F2 F1) ▸ (periodicF_lip_49 hd hg1 hg2).trans
          (mul_le_mul_of_nonneg_left (hatGammaLevel_lip_s0 hd h₁ h₂) (by norm_num))
        have h14 : (1 / 4 : ℝ) ≤ F1 * F2 := by nlinarith
        nlinarith [abs_nonneg (s₁ - s₂)]
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at hint
    have hpi := Real.pi_lt_four
    nlinarith [abs_nonneg (s₁ - s₂)]
  rw [Metric.continuousOn_iff]; intro s hs ε hε
  refine ⟨ε / 23001, by positivity, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |hatPeriodOfEnergy d (hatHCPCirc t 0 d) - hatPeriodOfEnergy d (hatHCPCirc s 0 d)|
      ≤ 23000 * |t - s| := hlip t ht s hs
    _ < 23000 * (ε / 23001) := mul_lt_mul_of_pos_left hdist (by norm_num)
    _ < ε := by linarith

private lemma continuousOn_phi_aux {d s_lo s_hi : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hlo : 0.12 ≤ s_lo) (hhi : s_hi ≤ 0.40) :
    ContinuousOn
      (fun s ↦ hatPeriodOfEnergy d (hatHCPCirc s 0 d) * ‖hatLambdaAV (sigma0OfInit s d) d‖)
      (Set.Icc s_lo s_hi) := by
  have hsub : Set.Icc s_lo s_hi ⊆ Set.Icc (0.12 : ℝ) 0.40 :=
    fun s hs ↦ ⟨hlo.trans hs.1, hs.2.trans hhi⟩
  have hcT := (hatPeriodOfEnergy_cont_40 hd).mono hsub
  have ha_ne : ∀ s ∈ Set.Icc s_lo s_hi, 24 * hatA0 s d ≠ 0 := fun s hs ↦
    mul_ne_zero (by norm_num) (hatA0_ne_zero (by linarith [hs.1, hlo]) hd.1)
  have hc0 : ContinuousOn (fun s ↦ hatC0 s d) (Set.Icc s_lo s_hi) := by
    simp_rw [hatC0_def, hatA0_def]
    exact (Continuous.continuousOn (by fun_prop)).div
      (Continuous.continuousOn (by fun_prop)) fun s hs ↦ by
        simpa [hatA0_def] using ha_ne s hs
  have hsig_cont : ContinuousOn (fun s ↦ sigma0OfInit s d) (Set.Icc s_lo s_hi) := by
    simp_rw [sigma0OfInit_def]; exact continuousOn_id.add (continuousOn_const.mul hc0)
  have hlam : Continuous fun σ : ℝ ↦ ‖hatLambdaAV σ d‖ := by
    simp_rw [norm_hatLambdaAV_eq, hatMcal_def, aDeltaPlus_def, aDeltaMinus_def, aCirc_def,
      bCirc_def]
    fun_prop
  exact hcT.mul (hlam.comp_continuousOn hsig_cont)

private lemma hatMcal_sigma0_neg_40 {s d : ℝ} (hs : s ∈ Set.Icc (0.15 : ℝ) 0.40)
    (hd : d ∈ Set.Icc 0 deltaMax) : hatMcal (sigma0OfInit s d) d < 0 := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hs49 : s ∈ Set.Icc (0 : ℝ) 0.49 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ⟨_, _, _, _, hσ⟩ := hatC_bounds hs49 hd
  set σ := sigma0OfInit s d
  have hσ_15 : σ ∈ Set.Icc (0.15 : ℝ) 0.45 := by
    dsimp [σ]; rw [sigma0OfInit_def]; exact ⟨by nlinarith [hs.1, hd.1], by nlinarith [hs.2, hd.1]⟩
  have ha_neg : aCirc σ ≤ -1.8 := by rw [aCirc_def]; nlinarith [hσ_15.1, hσ_15.2]
  have hb_bd : |bCirc σ| ≤ 8 := bCirc_abs_le hσ
  have hpm (sgn : ℝ) (hsgn : |sgn| = 1) : aDelta sgn σ d < 0 := by
    have h1 : |sgn * (5 * U2_10 / 3) * d * bCirc σ| ≤ 8 * d := by
      rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul,
        abs_of_pos (by rw [U2_10_def]; norm_num : 0 < 5 * U2_10 / 3), abs_of_nonneg hd.1,
        U2_10_def]
      nlinarith [abs_le.mp hb_bd, hd.1]
    rw [aDelta_def, U2_00_def]; obtain ⟨hl, _⟩ := abs_le.mp h1; nlinarith [hd.1]
  have hp := hpm 1 (by norm_num); rw [aDelta_one] at hp
  have hm := hpm (-1) (by norm_num); rw [aDelta_neg_one] at hm
  rw [hatMcal_def]; nlinarith

private lemma resPhi_approx_40 (MT : ℝ) (hMT_pos : 0 < MT)
    (hMT : ∀ d s0 : ℝ, d ∈ Set.Icc 0 deltaMax → s0 ∈ Set.Icc (0 : ℝ) (1 / 2) →
      hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) →
      |hatPeriodOfEnergy d (hatHCPCirc s0 0 d) - 2 * Real.pi / (1 + 2 * s0)| ≤ MT * d)
    {s d : ℝ} (hs : s ∈ Set.Icc (0.15 : ℝ) 0.40) (hd : d ∈ Set.Icc 0 deltaMax) :
    |hatPeriodOfEnergy d (hatHCPCirc s 0 d) * ‖hatLambdaAV (sigma0OfInit s d) d‖ -
        (Real.pi / 2) * (-aCirc s) / (1 + 2 * s)| ≤ (4 * MT + 200) * d := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hs49 : s ∈ Set.Icc (0 : ℝ) 0.49 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hE := hatHCPCirc_admissible_of_le_40 hd ⟨hs49.1, hs.2⟩
  have ⟨hC0_nn, hC0_le, _, _, hσ⟩ := hatC_bounds hs49 hd
  set σ := sigma0OfInit s d
  have hσ_15 : σ ∈ Set.Icc (0.15 : ℝ) 0.45 := by
    dsimp [σ]; rw [sigma0OfInit_def]; exact ⟨by nlinarith [hs.1, hd.1], by nlinarith [hs.2, hd.1]⟩
  have ha_neg : aCirc σ ≤ -1.8 := by rw [aCirc_def]; nlinarith [hσ_15.1, hσ_15.2]
  have hb_bd : |bCirc σ| ≤ 8 := bCirc_abs_le hσ
  have ha_bd := aCirc_abs_le hσ
  have hpm_neg (sgn : ℝ) (hsgn : |sgn| = 1) :
      aDelta sgn σ d < 0 ∧ |aDelta sgn σ d - (-aCirc s) * (-1)| ≤ 30 * d := by
    rw [aDelta_def]
    have h1 : |sgn * (5 * U2_10 / 3) * d * bCirc σ| ≤ 8 * d := by
      rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul,
        abs_of_pos (by rw [U2_10_def]; norm_num : 0 < 5 * U2_10 / 3), abs_of_nonneg hd.1,
        U2_10_def]
      nlinarith only [hb_bd, hd.1]
    have hneg : aDelta sgn σ d < 0 := by
      rw [aDelta_def, U2_00_def]; obtain ⟨_, hr⟩ := abs_le.mp h1
      nlinarith only [ha_neg, hd.1, hd_lt, hr]
    have ha_diff : |aCirc σ - aCirc s| ≤ 36 * (0.25 * d) := by
      rw [aCirc_def, aCirc_def, show (1 - 16 * σ - 20 * σ ^ 2) - (1 - 16 * s - 20 * s ^ 2) =
          (-16 - 20 * (σ + s)) * (σ - s) by ring, abs_mul]
      have hsig_diff : |σ - s| ≤ 0.25 * d := by
        dsimp [σ]; rw [sigma0OfInit_def, show s + d * hatC0 s d - s = d * hatC0 s d by ring,
          abs_mul, abs_of_nonneg hd.1, abs_of_nonneg hC0_nn]
        nlinarith only [hd.1, hC0_le]
      have hcoef : |-16 - 20 * (σ + s)| ≤ 36 := by
        rw [abs_le]; constructor <;> linarith only [hσ_15.1, hσ_15.2, hs.1, hs.2]
      exact mul_le_mul hcoef hsig_diff (abs_nonneg _) (by norm_num)
    have h2 : |aCirc σ * (U2_00 / 2 * d)| ≤ 6 * d := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ U2_00 / 2 * d by rw [U2_00_def]; positivity [hd.1]),
        U2_00_def]
      nlinarith only [ha_bd, hd.1]
    rw [show aCirc σ * (1 + U2_00 / 2 * d) + sgn * (5 * U2_10 / 3) * d * bCirc σ -
        -aCirc s * -1 =
      (aCirc σ - aCirc s) + aCirc σ * (U2_00 / 2 * d) + sgn * (5 * U2_10 / 3) * d * bCirc σ by
      ring]
    exact ⟨hneg, (abs_add_le _ _).trans
      ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith only [ha_diff, h2, h1, hd.1]))⟩
  have hp := hpm_neg 1 (by norm_num); rw [aDelta_one] at hp
  have hm := hpm_neg (-1) (by norm_num); rw [aDelta_neg_one] at hm
  have hm_neg : hatMcal σ d < 0 := hatMcal_sigma0_neg_40 hs hd
  have hlam_eq : ‖hatLambdaAV σ d‖ = Real.sqrt (aDeltaPlus σ d * aDeltaMinus σ d) / 4 := by
    rw [norm_hatLambdaAV_eq, abs_of_neg hm_neg, hatMcal_def,
      show -(-(1 / 16 : ℝ) * aDeltaPlus σ d * aDeltaMinus σ d) =
        (1 / 16 : ℝ) * (aDeltaPlus σ d * aDeltaMinus σ d) by ring,
      Real.sqrt_mul (by norm_num), show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; ring
  have hlam_approx : |‖hatLambdaAV σ d‖ - (-aCirc s) / 4| ≤ 8 * d := by
    have hp_pos : 0 < -aDeltaPlus σ d := by linarith only [hp.1]
    have hm_pos : 0 < -aDeltaMinus σ d := by linarith only [hm.1]
    have hmin_ge : min (-aDeltaPlus σ d) (-aDeltaMinus σ d) ≤
        Real.sqrt (aDeltaPlus σ d * aDeltaMinus σ d) := by
      rw [show aDeltaPlus σ d * aDeltaMinus σ d = (-aDeltaPlus σ d) * (-aDeltaMinus σ d) by ring]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
        (le_min hp_pos.le hm_pos.le) hp_pos.le
    have hmax_le : Real.sqrt (aDeltaPlus σ d * aDeltaMinus σ d) ≤
        max (-aDeltaPlus σ d) (-aDeltaMinus σ d) := by
      rw [show aDeltaPlus σ d * aDeltaMinus σ d = (-aDeltaPlus σ d) * (-aDeltaMinus σ d) by ring]
      refine (Real.sqrt_le_left (le_max_iff.mpr (Or.inl hp_pos.le))).mpr ?_
      rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hm_pos.le
        (le_max_iff.mpr (Or.inl hp_pos.le))
    have hpm_bd (x : ℝ) (hx : |x - (-aCirc s) * (-1)| ≤ 30 * d) :
        |-x - (-aCirc s)| ≤ 30 * d := by
      rw [show -x - (-aCirc s) = -(x - (-aCirc s) * (-1)) by ring, abs_neg]; exact hx
    obtain ⟨hpl, hpu⟩ := abs_le.mp (hpm_bd _ hp.2)
    obtain ⟨hml, hmu⟩ := abs_le.mp (hpm_bd _ hm.2)
    have hlo : -aCirc s - 30 * d ≤ Real.sqrt (aDeltaPlus σ d * aDeltaMinus σ d) :=
      (le_min (by linarith only [hpl]) (by linarith only [hml])).trans hmin_ge
    have hhi : Real.sqrt (aDeltaPlus σ d * aDeltaMinus σ d) ≤ -aCirc s + 30 * d :=
      hmax_le.trans (max_le (by linarith only [hpu]) (by linarith only [hmu]))
    rw [hlam_eq, abs_le]; constructor <;> linarith only [hlo, hhi, hd.1]
  have hT_approx := hMT d s hd ⟨hs49.1, by linarith only [hs.2]⟩ hE
  have hT_le : hatPeriodOfEnergy d (hatHCPCirc s 0 d) ≤ 16 :=
    (hatPeriodOfEnergy_bounds hd hE).2.trans (by linarith only [Real.pi_lt_four])
  have hprod_id : hatPeriodOfEnergy d (hatHCPCirc s 0 d) * ‖hatLambdaAV σ d‖ -
        (Real.pi / 2) * (-aCirc s) / (1 + 2 * s) =
      hatPeriodOfEnergy d (hatHCPCirc s 0 d) * (‖hatLambdaAV σ d‖ - (-aCirc s) / 4) +
      (hatPeriodOfEnergy d (hatHCPCirc s 0 d) - 2 * Real.pi / (1 + 2 * s)) *
        ((-aCirc s) / 4) := by dsimp [σ]; ring
  rw [hprod_id]
  have h1 : |hatPeriodOfEnergy d (hatHCPCirc s 0 d) * (‖hatLambdaAV σ d‖ - (-aCirc s) / 4)| ≤
      128 * d := by
    rw [abs_mul, abs_of_pos (hatPeriodOfEnergy_pos hd hE)]
    exact (mul_le_mul hT_le hlam_approx (abs_nonneg _) (by norm_num)).trans (by linarith only)
  have h2 : |(hatPeriodOfEnergy d (hatHCPCirc s 0 d) - 2 * Real.pi / (1 + 2 * s)) *
      ((-aCirc s) / 4)| ≤ 3 * MT * d := by
    have ha_s_bd : |(-aCirc s) / 4| ≤ 3 := by
      rw [aCirc_def, abs_le]; constructor <;> nlinarith only [hs.1, hs.2]
    rw [abs_mul]
    exact (mul_le_mul hT_approx ha_s_bd (abs_nonneg _) (by positivity [hMT_pos, hd.1])).trans_eq
      (by ring)
  exact (abs_add_le _ _).trans (by nlinarith only [h1, h2, hd.1, hMT_pos])

private lemma exists_s0_exact_resonance (k : ℕ) (hk : k = 1 ∨ k = 2) (r0 : ℝ)
    (hr0_pos : 0 < r0) (hr0_le : r0 ≤ 0.01) (MT : ℝ) (hMT_pos : 0 < MT)
    (hMT : ∀ d s0 : ℝ, d ∈ Set.Icc 0 deltaMax → s0 ∈ Set.Icc (0 : ℝ) (1 / 2) →
      hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) →
      |hatPeriodOfEnergy d (hatHCPCirc s0 0 d) - 2 * Real.pi / (1 + 2 * s0)| ≤ MT * d)
    {d : ℝ} (hd_pos : 0 < d) (hd_le : d ≤ deltaMax)
    (hd_phi : d * (4 * MT + 200) < r0) :
    let sk := if k = 1 then hatGamma0_1 else hatGamma0_2
    ∃ s0 : ℝ, s0 ∈ Set.Icc (0.15 : ℝ) 0.40 ∧ |s0 - sk| ≤ r0 ∧
      |s0 - sk| ≤ ((4 * MT + 200) / 6) * d ∧
      hatPeriodOfEnergy d (hatHCPCirc s0 0 d) * ‖hatLambdaAV (sigma0OfInit s0 d) d‖ =
        (k : ℝ) * Real.pi := by
  intro sk
  have hd_cc : d ∈ Set.Icc 0 deltaMax := ⟨hd_pos.le, hd_le⟩
  have hsk_mem : sk ∈ Set.Icc (0.18 : ℝ) 0.35 := by
    rcases hk with rfl | rfl <;> simp only [sk, ↓reduceIte, Nat.reduceEqDiff]
    · exact ⟨by linarith [hatGamma0_1_bounds.1], by linarith [hatGamma0_1_bounds.2]⟩
    · exact ⟨by linarith [hatGamma0_2_bounds.1], by linarith [hatGamma0_2_bounds.2]⟩
  have ha_sk : aCirc sk = -2 * (k : ℝ) * (1 + 2 * sk) := by
    rcases hk with rfl | rfl <;> simp only [sk, ↓reduceIte, Nat.reduceEqDiff]
    · rw [aCirc_def]; norm_num; linear_combination -hatGamma0_1_eq
    · rw [aCirc_def]; norm_num; linear_combination -hatGamma0_2_eq
  let s_lo := sk - r0; let s_hi := sk + r0
  have hs_lo_mem : s_lo ∈ Set.Icc (0.15 : ℝ) 0.40 :=
    ⟨by linarith [hsk_mem.1], by linarith [hsk_mem.2]⟩
  have hs_hi_mem : s_hi ∈ Set.Icc (0.15 : ℝ) 0.40 :=
    ⟨by linarith [hsk_mem.1], by linarith [hsk_mem.2]⟩
  let C_phi : ℝ := 4 * MT + 200
  let phi : ℝ → ℝ :=
    fun s ↦ hatPeriodOfEnergy d (hatHCPCirc s 0 d) * ‖hatLambdaAV (sigma0OfInit s d) d‖
  have hdiff_res (s : ℝ) (hs : 1 + 2 * s ≠ 0) :
      (-aCirc s) / (1 + 2 * s) - 2 * (k : ℝ) =
        (20 * (s + sk) + 16 - 4 * (k : ℝ)) * (s - sk) / (1 + 2 * s) := by
    have h1 : (-aCirc s) - 2 * (k : ℝ) * (1 + 2 * s) = (-aCirc s) - (-aCirc sk) -
        4 * (k : ℝ) * (s - sk) := by rw [ha_sk]; ring
    have h2 : (-aCirc s) - (-aCirc sk) = (20 * (s + sk) + 16) * (s - sk) := by
      rw [aCirc_def, aCirc_def]; ring
    field_simp [hs]; linarith only [h1, h2]
  have hslope_lb : ∀ s ∈ Set.Icc s_lo s_hi, (12 : ℝ) ≤ 20 * (s + sk) + 16 - 4 * (k : ℝ) := by
    intro s hs; have hk_le : (k : ℝ) ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
    linarith only [hs.1, hsk_mem.1, hk_le, hs_lo_mem.1]
  have hneed : C_phi * d < 3 * Real.pi * r0 := by
    have hpi : (3 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d6]
    dsimp [C_phi]; nlinarith only [hd_phi, hpi, hr0_pos]
  have hphi_lo : phi s_lo ≤ (k : ℝ) * Real.pi := by
    have h12_pos : 0 < 1 + 2 * s_lo := by linarith only [hs_lo_mem.1]
    have h12_le : 1 + 2 * s_lo ≤ 1.8 := by linarith only [hs_lo_mem.2]
    have h1 := hdiff_res s_lo h12_pos.ne'
    have hsl := hslope_lb s_lo ⟨le_rfl, by linarith only [hr0_pos]⟩
    have hn : (20 * (s_lo + sk) + 16 - 4 * (k : ℝ)) * (s_lo - sk) ≤ -12 * r0 := by
      rw [show s_lo - sk = -r0 by dsimp [s_lo]; ring]; nlinarith only [hsl, hr0_pos]
    have hdiv : (20 * (s_lo + sk) + 16 - 4 * (k : ℝ)) * (s_lo - sk) / (1 + 2 * s_lo) ≤
        -(6 * r0) := by
      calc (20 * (s_lo + sk) + 16 - 4 * (k : ℝ)) * (s_lo - sk) / (1 + 2 * s_lo)
          ≤ (-12 * r0) / (1 + 2 * s_lo) := div_le_div_of_nonneg_right hn h12_pos.le
        _ ≤ (-12 * r0) / 1.8 := by
            rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (by positivity [hr0_pos]) h12_pos h12_le
        _ ≤ -(6 * r0) := by
            rw [show (-12 * r0) / 1.8 = -(20 / 3 : ℝ) * r0 by ring]; linarith only [hr0_pos]
    have hq : (-aCirc s_lo) / (1 + 2 * s_lo) ≤ 2 * (k : ℝ) - 6 * r0 := by
      linarith only [h1, hdiv, hr0_pos]
    have hpi_q : (Real.pi / 2) * (-aCirc s_lo) / (1 + 2 * s_lo) ≤
        (k : ℝ) * Real.pi - 3 * Real.pi * r0 := by
      have h0 := mul_le_mul_of_nonneg_left hq (by positivity [Real.pi_pos] : 0 ≤ Real.pi / 2)
      rw [← mul_div_assoc] at h0; linarith only [h0]
    have hap := (abs_le.mp (resPhi_approx_40 MT hMT_pos hMT hs_lo_mem hd_cc)).2
    linarith only [hap, hpi_q, hneed]
  have hphi_hi : (k : ℝ) * Real.pi ≤ phi s_hi := by
    have h12_pos : 0 < 1 + 2 * s_hi := by linarith only [hs_hi_mem.1]
    have h12_le : 1 + 2 * s_hi ≤ 1.8 := by linarith only [hs_hi_mem.2]
    have h1 := hdiff_res s_hi h12_pos.ne'
    have hsl := hslope_lb s_hi ⟨by linarith only [hr0_pos], le_rfl⟩
    have hn : 12 * r0 ≤ (20 * (s_hi + sk) + 16 - 4 * (k : ℝ)) * (s_hi - sk) := by
      rw [show s_hi - sk = r0 by dsimp [s_hi]; ring]; nlinarith only [hsl, hr0_pos]
    have hdiv : 6 * r0 ≤
        (20 * (s_hi + sk) + 16 - 4 * (k : ℝ)) * (s_hi - sk) / (1 + 2 * s_hi) := by
      calc 6 * r0 ≤ (12 * r0) / 1.8 := by
            rw [show (12 * r0) / 1.8 = (20 / 3 : ℝ) * r0 by ring]; linarith only [hr0_pos]
        _ ≤ (12 * r0) / (1 + 2 * s_hi) :=
            div_le_div_of_nonneg_left (by positivity [hr0_pos]) h12_pos h12_le
        _ ≤ (20 * (s_hi + sk) + 16 - 4 * (k : ℝ)) * (s_hi - sk) / (1 + 2 * s_hi) :=
            div_le_div_of_nonneg_right hn h12_pos.le
    have hq : 2 * (k : ℝ) + 6 * r0 ≤ (-aCirc s_hi) / (1 + 2 * s_hi) := by
      linarith only [h1, hdiv, hr0_pos]
    have hpi_q : (k : ℝ) * Real.pi + 3 * Real.pi * r0 ≤
        (Real.pi / 2) * (-aCirc s_hi) / (1 + 2 * s_hi) := by
      have h0 := mul_le_mul_of_nonneg_left hq (by positivity [Real.pi_pos] : 0 ≤ Real.pi / 2)
      rw [← mul_div_assoc] at h0; linarith only [h0]
    have hap := (abs_le.mp (resPhi_approx_40 MT hMT_pos hMT hs_hi_mem hd_cc)).1
    linarith only [hap, hpi_q, hneed]
  have hphi_cont : ContinuousOn phi (Set.Icc s_lo s_hi) :=
    continuousOn_phi_aux hd_cc (by linarith only [hs_lo_mem.1]) (by linarith only [hs_hi_mem.2])
  obtain ⟨s0, hs0_lo_hi, hphi_s0⟩ :=
    intermediate_value_Icc (by linarith only [hr0_pos] : s_lo ≤ s_hi) hphi_cont ⟨hphi_lo, hphi_hi⟩
  have hs0_15 : s0 ∈ Set.Icc (0.15 : ℝ) 0.40 :=
    ⟨by linarith only [hs0_lo_hi.1, hs_lo_mem.1], by linarith only [hs0_lo_hi.2, hs_hi_mem.2]⟩
  have hs0_r0 : |s0 - sk| ≤ r0 := by
    rw [abs_le]; constructor <;> linarith only [hs0_lo_hi.1, hs0_lo_hi.2]
  have hs0_s_bd : |s0 - sk| ≤ (C_phi / 6) * d := by
    have hap := resPhi_approx_40 MT hMT_pos hMT hs0_15 hd_cc
    have hq_approx : |(-aCirc s0) / (1 + 2 * s0) - 2 * (k : ℝ)| ≤ (2 / Real.pi) * (C_phi * d) := by
      have heq : (-aCirc s0) / (1 + 2 * s0) - 2 * (k : ℝ) =
          -(2 / Real.pi) * (phi s0 - (Real.pi / 2) * (-aCirc s0) / (1 + 2 * s0)) := by
        rw [hphi_s0]; field_simp [Real.pi_ne_zero]; ring
      rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hap (by positivity)
    have h2pi : (2 / Real.pi) * (C_phi * d) ≤ C_phi * d := by
      have h1 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith only [Real.pi_gt_d6])
      exact mul_le_of_le_one_left (by dsimp [C_phi]; positivity [hMT_pos, hd_pos]) h1
    have h12_pos : 0 < 1 + 2 * s0 := by linarith only [hs0_15.1]
    have h12_le : 1 + 2 * s0 ≤ 1.8 := by linarith only [hs0_15.2]
    have hsl := hslope_lb s0 hs0_lo_hi
    have hq_lb : 6 * |s0 - sk| ≤ |(-aCirc s0) / (1 + 2 * s0) - 2 * (k : ℝ)| := by
      rw [hdiff_res s0 h12_pos.ne', abs_div, abs_mul, abs_of_pos h12_pos,
        abs_of_pos (by linarith only [hsl] : 0 < 20 * (s0 + sk) + 16 - 4 * (k : ℝ)),
        le_div_iff₀ h12_pos]
      have h1 : 6 * (1 + 2 * s0) ≤ 10.8 := by linarith only [h12_le]
      nlinarith only [h1, hsl, abs_nonneg (s0 - sk)]
    linarith only [hq_lb, hq_approx, h2pi]
  exact ⟨s0, hs0_15, hs0_r0, hs0_s_bd, hphi_s0⟩

/-- Compiling counterexample refuting Lemma `\ref{lem:trace_fondamental_matrix}` at `k = 1, 2`
parametric resonances (`\mathbf{L} = 0`): for arbitrarily small `\delta > 0`
(`L = LOfDelta \delta`), there exists `\Gamma_0 \in [0, 0.49 L]` satisfying exact resonance
`\widehat{\mathcal{T}} \|\hat{\lambda}_{\AV}(\sigma_0; \delta)\| = k \pi` (`offDiagScale = 0`,
`\mathrm{tr}(\widehat{\Psi}_0) = 2 (-1)^k`) such that
`|\mathrm{tr}(\Psi) - \mathrm{tr}(\widehat{\Psi}_0)| \ge c_k \delta^2` (`c_1 = 20`,
`c_2 = 0.08`) and `(-1)^k \mathrm{tr}(\Psi) > 2 + c_k \delta^2`. -/
theorem erratum_lem_trace_fondamental_matrix_resonance (k : ℕ) (hk : k = 1 ∨ k = 2) :
    let c : ℝ := if k = 1 then 20 else 0.08
    ∃ d0 > 0, d0 ≤ deltaMax ∧ ∀ d ∈ Set.Ioc 0 d0,
      let L := LOfDelta d
      ∃ Γ0 ∈ Set.Icc 0 (0.49 * L),
        L ∈ Set.Ioc 0 LMax ∧
        calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) ∧
        let s0 := Γ0 / L; let σ0 := sigma0OfInit s0 d
        let hatT := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
        hatT * ‖hatLambdaAV σ0 d‖ = (k : ℝ) * Real.pi ∧
        offDiagScale σ0 d hatT = 0 ∧
        (hatPsi0 σ0 d hatT).trace = 2 * (-1 : ℝ) ^ k ∧
        c * d ^ 2 ≤ |(monodromyNormal L Γ0).trace - (hatPsi0 σ0 d hatT).trace| ∧
        2 + c * d ^ 2 < (-1 : ℝ) ^ k * (monodromyNormal L Γ0).trace := by
  intro c
  obtain ⟨MT, hMT_pos, hMT⟩ := hatPeriodOfEnergy_first_order
  obtain ⟨MM, hMM_pos, hMaster⟩ := monodromyNormal_trace_master
  obtain ⟨dN, hdN_pos, rN, hrN_pos, MN, hMN_pos, hdN_le, hNdet⟩ := hatN1_det_near_resonance k hk
  set sk : ℝ := if k = 1 then hatGamma0_1 else hatGamma0_2
  let r0 : ℝ := min 0.01 (min rN 0.03)
  have hr0_pos : 0 < r0 := by positivity [hrN_pos]
  have hr0_le1 : r0 ≤ 0.01 := min_le_left _ _
  have hr0_leN : r0 ≤ rN := (min_le_right _ _).trans (min_le_left _ _)
  let C_phi : ℝ := 4 * MT + 200; let C_s : ℝ := C_phi / 6
  let d0 : ℝ := min dN (min (r0 / (C_phi + 1))
    (min (0.001 / (MN * (C_s + 1) + 1)) (0.001 / (MM + 1))))
  have hd0_pos : 0 < d0 := by
    dsimp [d0, C_s, C_phi]; positivity [hdN_pos, hMT_pos, hMN_pos, hMM_pos]
  have hd0_leN : d0 ≤ dN := min_le_left _ _
  have hd0_phi : d0 * C_phi < r0 := by
    have h1 : d0 ≤ r0 / (C_phi + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by dsimp [C_phi]; positivity [hMT_pos])] at h1
    nlinarith only [h1, show (0 : ℝ) < C_phi by dsimp [C_phi]; positivity [hMT_pos], hr0_pos]
  have hd0_det : d0 * (MN * (C_s + 1)) ≤ 0.001 := by
    have h1 : d0 ≤ 0.001 / (MN * (C_s + 1) + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by dsimp [C_s, C_phi]; positivity [hMN_pos, hMT_pos])] at h1
    nlinarith only [h1, hd0_pos]
  have hd0_mm : d0 * MM ≤ 0.001 := by
    have h1 : d0 ≤ 0.001 / (MM + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity [hMM_pos])] at h1
    nlinarith only [h1, hd0_pos]
  refine ⟨d0, hd0_pos, hd0_leN.trans hdN_le, fun d hd ↦ ?_⟩; intro L
  have hd_le_max : d ≤ deltaMax := (hd.2.trans hd0_leN).trans hdN_le
  have hd_phi : d * C_phi < r0 :=
    (mul_le_mul_of_nonneg_right hd.2 (by dsimp [C_phi]; positivity [hMT_pos])).trans_lt hd0_phi
  obtain ⟨s0, hs0_15, hs0_r0, hs0_s_bd, hphi_s0⟩ :=
    exists_s0_exact_resonance k hk r0 hr0_pos hr0_le1 MT hMT_pos hMT hd.1 hd_le_max hd_phi
  have hs0_rN : |s0 - sk| ≤ rN := hs0_r0.trans hr0_leN
  have hd_N : d ∈ Set.Ioc 0 dN := ⟨hd.1, hd.2.trans hd0_leN⟩
  obtain ⟨hL_mem, hΓ0_mem, hE_mem, hdet_lip⟩ := hNdet d hd_N s0 (by simpa [sk] using hs0_rN)
  refine ⟨L * s0, hΓ0_mem, hL_mem, hE_mem, ?_⟩
  intro s0' σ0 hatT
  have hs0_eq : s0' = s0 := by dsimp [s0']; rw [mul_div_cancel_left₀ _ hL_mem.1.ne']
  have hσ0_eq : σ0 = sigma0OfInit s0 d := by dsimp [σ0]; rw [hs0_eq]
  have hhatT_eq : hatT = hatPeriodOfEnergy d (hatHCPCirc s0 0 d) := by dsimp [hatT]; rw [hs0_eq]
  have hm_neg : hatMcal σ0 d < 0 :=
    hσ0_eq ▸ hatMcal_sigma0_neg_40 hs0_15 ⟨hd.1.le, hd_le_max⟩
  set w := Real.sqrt (-hatMcal σ0 d)
  have hw_eq : ‖hatLambdaAV σ0 d‖ = w := by rw [norm_hatLambdaAV_eq, abs_of_neg hm_neg]
  have hwt : w * hatT = (k : ℝ) * Real.pi := by
    rw [← hw_eq, mul_comm, hhatT_eq, hσ0_eq]; exact hphi_s0
  have hPsi_eq : hatPsi0 σ0 d hatT = (-1 : ℝ) ^ k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hatPsi0_eq_of_neg hm_neg hatT, show Real.sqrt (-hatMcal σ0 d) * hatT = (k : ℝ) * Real.pi
        from hwt, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_div, zero_smul, add_zero]
  have hPsi_tr : (hatPsi0 σ0 d hatT).trace = 2 * (-1 : ℝ) ^ k := by
    rw [hatPsi0_trace_of_neg hm_neg hatT, show Real.sqrt (-hatMcal σ0 d) * hatT = (k : ℝ) * Real.pi
        from hwt, Real.cos_nat_mul_pi]
  have hoff_zero : offDiagScale σ0 d hatT = 0 := by
    rw [offDiagScale_def, hPsi_tr, hPsi_eq,
      show 2 * (-1 : ℝ) ^ k / 2 = (-1 : ℝ) ^ k by ring, sub_self, norm_zero]
  have hdL : delta L = d := delta_LOfDelta hd.1.le
  have hm_master := hMaster L hL_mem (L * s0) hΓ0_mem hE_mem; dsimp only at hm_master
  rw [mul_div_cancel_left₀ _ hL_mem.1.ne', hdL, ← hσ0_eq, ← hhatT_eq, hoff_zero, zero_mul,
    zero_add] at hm_master
  have hdet_lb : c + 0.008 ≤ -(hatN1 s0 d hatT).det := by
    have hdiff_bd : MN * (|s0 - sk| + d) ≤ 0.001 := by
      have hsum : |s0 - sk| + d ≤ (C_s + 1) * d := by
        dsimp [sk, C_s, C_phi] at hs0_s_bd ⊢; linarith only [hs0_s_bd]
      have hcs_pos : 0 < MN * (C_s + 1) := by dsimp [C_s, C_phi]; positivity [hMN_pos, hMT_pos]
      have h1 : MN * (|s0 - sk| + d) ≤ d * (MN * (C_s + 1)) := by nlinarith only [hMN_pos, hsum]
      have h2 : d * (MN * (C_s + 1)) ≤ d0 * (MN * (C_s + 1)) := by nlinarith only [hd.2, hcs_pos]
      linarith only [h1, h2, hd0_det]
    have hdet_abs := hdet_lip.trans hdiff_bd
    rw [hhatT_eq]
    rcases hk with rfl | rfl
    · simp only [c, ↓reduceIte] at hdet_abs ⊢
      have h1 := hatN1ResCoeff1_sq_bounds.1
      rw [hatN1Limit_det_one] at hdet_abs; linarith only [h1, (abs_le.mp hdet_abs).2]
    · simp only [c, Nat.reduceEqDiff, ↓reduceIte] at hdet_abs ⊢
      have h2 := hatN1ResCoeff2_sq_bounds.1
      rw [hatN1Limit_det_two] at hdet_abs; linarith only [h2, (abs_le.mp hdet_abs).2]
  have hmm_d : MM * d ^ 3 ≤ 0.001 * d ^ 2 := by
    have h1 : MM * d ≤ 0.001 := by nlinarith only [hd.2, hd0_mm, hMM_pos]
    nlinarith only [h1, sq_nonneg d]
  have hsign : |(-1 : ℝ) ^ k| = 1 := by rcases hk with rfl | rfl <;> norm_num
  have hsign_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rcases hk with rfl | rfl <;> norm_num
  have hm_signed : |(-1 : ℝ) ^ k * (monodromyNormal L (L * s0)).trace -
      (2 - (hatN1 s0 d hatT).det * d ^ 2)| ≤ 0.001 * d ^ 2 := by
    rw [show (-1 : ℝ) ^ k * (monodromyNormal L (L * s0)).trace -
        (2 - (hatN1 s0 d hatT).det * d ^ 2) =
        (-1 : ℝ) ^ k * ((monodromyNormal L (L * s0)).trace - (hatPsi0 σ0 d hatT).trace -
          (-(1 / 2 : ℝ) * (hatPsi0 σ0 d hatT).trace * d ^ 2 * (hatN1 s0 d hatT).det)) by
        rw [hPsi_tr]; linear_combination -(-2 + (hatN1 s0 d hatT).det * d ^ 2) * hsign_sq,
      abs_mul, hsign, one_mul]
    exact hm_master.trans hmm_d
  have htr_gt : 2 + c * d ^ 2 < (-1 : ℝ) ^ k * (monodromyNormal L (L * s0)).trace := by
    have hl := (abs_le.mp hm_signed).1
    have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd.1
    nlinarith only [hl, hdet_lb, hd2_pos]
  have habs_ge : c * d ^ 2 ≤ |(monodromyNormal L (L * s0)).trace - (hatPsi0 σ0 d hatT).trace| := by
    have heq : |(monodromyNormal L (L * s0)).trace - (hatPsi0 σ0 d hatT).trace| =
        |(-1 : ℝ) ^ k * (monodromyNormal L (L * s0)).trace - 2| := by
      calc |(monodromyNormal L (L * s0)).trace - (hatPsi0 σ0 d hatT).trace|
          = |(-1 : ℝ) ^ k| * |(monodromyNormal L (L * s0)).trace - (hatPsi0 σ0 d hatT).trace| := by
            rw [hsign, one_mul]
        _ = |(-1 : ℝ) ^ k * (monodromyNormal L (L * s0)).trace - 2| := by
            rw [← abs_mul, hPsi_tr]; congr 1; linear_combination -2 * hsign_sq
    rw [heq]
    exact (by linarith only [htr_gt, sq_nonneg d] :
      c * d ^ 2 ≤ (-1 : ℝ) ^ k * (monodromyNormal L (L * s0)).trace - 2).trans (le_abs_self _)
  exact ⟨by rw [hhatT_eq, hσ0_eq]; exact hphi_s0, hoff_zero, hPsi_tr, habs_ge, htr_gt⟩

end Papers.arxiv_2405_14593

end
