module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, Gourab Ghatak, Shobha
   Sundar Ram, "Fine Grained Analysis and Optimization of Large Scale Automotive Radar
   Networks", arXiv:2412.00441 (v1), https://arxiv.org/abs/2412.00441. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00441.BinomialLineGeometry

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Binomial Line Process Sector Length Definitions and Cases 1, 3, and 4

Defines the 2D iterated integral `blpSectorLengthIntegral`, intersection coordinates $y_A$, $y_B$,
$y_{C,+}$, $y_{C,-}$, and the 6-regime closed form `blpSectorLengthClosedForm` from Theorem 2
(`\label{th:theo2}`, `\label{eq:len_blcp}`) and Appendix A of `arXiv:2412.00441v1`, together
with shared integration helpers and exact proofs for Cases 1, 4, and 3. Cases 2, 5, 6, the
unified closed-form theorem, and literal `eq:len_blcp` discrepancy witnesses are in
`BinomialSectorCases`.

## Main declarations

- `blpSectorLengthIntegral`, `blpIntersectYA`, `blpIntersectYB`, `blpIntersectYCPlus`,
  `blpIntersectYCMinus`, `blpSectorLengthClosedForm`, `yC_quad_identity`: sector integral,
  intersection abscissae, 6-regime closed-form expression, and quadratic ray-circle identity.
- `blpSectorLengthIntegral_eq_case1`, `blpSectorLengthIntegral_eq_case4`,
  `blpSectorLengthIntegral_eq_case3`: exact closed-form evaluations in Regimes 1, 4, and 3.

## Source correspondence

- `main.tex` (`arXiv:2412.00441v1`):
  - Section 3.2, Theorem 2 (`\label{th:theo2}`, `\label{eq:len_blcp}`, Eq. (5)) and
    Appendix A (`\label{pr:thm_2}`): `blpSectorLengthIntegral`, `blpIntersectYA`,
    `blpIntersectYB`, `blpIntersectYCPlus`, `blpIntersectYCMinus`, `blpSectorLengthClosedForm`,
    `blpSectorLengthIntegral_eq_case1`, `blpSectorLengthIntegral_eq_case4`,
    `blpSectorLengthIntegral_eq_case3`.
  - See `BinomialSectorCases` for the literal `eq:len_blcp` discrepancies in Cases 2, 5, and 6 and
    the unnumbered `main.tex:535` $\pm$ root selection between `blpIntersectYCPlus` (Case 3) and
    `blpIntersectYCMinus` (Case 5).
-/

public section

namespace Papers.arxiv_2412_00441

open MeasureTheory Set

section RadarSectorDefsAndCases134

/-- Iterated 2D integral of `blpPlanarDensity` over the forward radar sector centered at
$(0, r_0)$ with half-beamwidth $\Omega$ and range $R$, doubled by $x \mapsto -x$ symmetry. -/
noncomputable def blpSectorLengthIntegral (n_B : ℕ) (R_g r₀ R Ω : ℝ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..(R * Real.sin Ω),
    ∫ y in (Real.cot Ω * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
      blpPlanarDensity n_B R_g x y

/-- Unfolding formula for `blpSectorLengthIntegral`. -/
lemma blpSectorLengthIntegral_def (n_B : ℕ) (R_g r₀ R Ω : ℝ) :
    blpSectorLengthIntegral n_B R_g r₀ R Ω =
      2 * ∫ x in (0 : ℝ)..(R * Real.sin Ω),
        ∫ y in (Real.cot Ω * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
          blpPlanarDensity n_B R_g x y := (rfl)

/-- Intersection abscissa $y_A$ between the sector outer circular arc and the generating disk
boundary $x^2 + y^2 = R_g^2$ (positive for $r_0 > 0$, negative for $r_0 < 0$). -/
noncomputable def blpIntersectYA (R_g r₀ R : ℝ) : ℝ :=
  √(4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2) / (2 * r₀)

/-- Unfolding formula for `blpIntersectYA`. -/
lemma blpIntersectYA_def (R_g r₀ R : ℝ) :
    blpIntersectYA R_g r₀ R =
      √(4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2) / (2 * r₀) := (rfl)

/-- Half-width $y_B = R\sin\Omega$ of the forward radar sector. -/
noncomputable def blpIntersectYB (R Ω : ℝ) : ℝ :=
  R * Real.sin Ω

/-- Unfolding formula for `blpIntersectYB`. -/
lemma blpIntersectYB_def (R Ω : ℝ) : blpIntersectYB R Ω = R * Real.sin Ω := (rfl)

/-- Larger root $y_{C,+}$ of $(1 + m^2)x^2 + 2mr_0 x + (r_0^2 - R_g^2) = 0$ where the sector ray
$y = mx + r_0$ meets $x^2 + y^2 = R_g^2$. -/
noncomputable def blpIntersectYCPlus (R_g r₀ m : ℝ) : ℝ :=
  (-m * r₀ + √(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2)) / (1 + m ^ 2)

/-- Unfolding formula for `blpIntersectYCPlus`. -/
lemma blpIntersectYCPlus_def (R_g r₀ m : ℝ) :
    blpIntersectYCPlus R_g r₀ m =
      (-m * r₀ + √(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2)) / (1 + m ^ 2) := (rfl)

/-- Smaller root $y_{C,-}$ of $(1 + m^2)x^2 + 2mr_0 x + (r_0^2 - R_g^2) = 0$ where the sector ray
$y = mx + r_0$ meets $x^2 + y^2 = R_g^2$. -/
noncomputable def blpIntersectYCMinus (R_g r₀ m : ℝ) : ℝ :=
  (-m * r₀ - √(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2)) / (1 + m ^ 2)

/-- Unfolding formula for `blpIntersectYCMinus`. -/
lemma blpIntersectYCMinus_def (R_g r₀ m : ℝ) :
    blpIntersectYCMinus R_g r₀ m =
      (-m * r₀ - √(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2)) / (1 + m ^ 2) := (rfl)

/-- Six-regime closed-form expression for the expected BLP line length $l_{\mathrm{B}}(R)$
inside the forward radar sector $\mathcal{N}_{(0, r_0)}^+(R)$, incorporating the repaired
formulas for Cases 2, 5, and 6. -/
noncomputable def blpSectorLengthClosedForm (n_B : ℕ) (R_g r₀ R Ω : ℝ) : ℝ :=
  let m := Real.cot Ω
  let y_A := blpIntersectYA R_g r₀ R
  let y_B := blpIntersectYB R Ω
  let y_C_plus := blpIntersectYCPlus R_g r₀ m
  let y_C_minus := blpIntersectYCMinus R_g r₀ m
  let thresh := √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω
  let threshNeg := -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω
  if -R_g ≤ r₀ ∧ r₀ ≤ R_g - R then
    (n_B : ℝ) / (2 * R_g) * Ω * R ^ 2
  else if R_g - R < r₀ ∧ r₀ ≤ thresh then
    (n_B : ℝ) / (2 * R_g) *
        (R ^ 2 * Real.arcsin (y_B / R) + y_B * √(R ^ 2 - y_B ^ 2) - m * y_B ^ 2 -
          R ^ 2 * Real.arcsin (y_A / R) - y_A * √(R ^ 2 - y_A ^ 2) +
          R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) - 2 * r₀ * y_A) +
      (2 * (n_B : ℝ) / (Real.pi * R_g)) *
        ∫ x in (0 : ℝ)..y_A, ∫ y in √(R_g ^ 2 - x ^ 2)..(√(R ^ 2 - x ^ 2) + r₀),
          Real.arcsin (R_g / √(x ^ 2 + y ^ 2))
  else if thresh < r₀ ∧ r₀ ≤ R_g then
    (n_B : ℝ) / (2 * R_g) *
        (R_g ^ 2 * Real.arcsin (y_C_plus / R_g) + y_C_plus * √(R_g ^ 2 - y_C_plus ^ 2) -
          m * y_C_plus ^ 2 - 2 * r₀ * y_C_plus) +
      (2 * (n_B : ℝ) / (Real.pi * R_g)) *
        ((∫ x in (0 : ℝ)..y_C_plus, ∫ y in √(R_g ^ 2 - x ^ 2)..(√(R ^ 2 - x ^ 2) + r₀),
            Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) +
          (∫ x in y_C_plus..y_B, ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
            Real.arcsin (R_g / √(x ^ 2 + y ^ 2))))
  else if R_g < r₀ ∨ r₀ < -(R_g + R) then
    (2 * (n_B : ℝ) / (Real.pi * R_g)) *
      ∫ x in (0 : ℝ)..y_B, ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
        Real.arcsin (R_g / √(x ^ 2 + y ^ 2))
  else if threshNeg ≤ r₀ ∧ r₀ < -R_g then
    (n_B : ℝ) / (2 * R_g) *
        (R ^ 2 * Real.arcsin (y_B / R) + y_B * √(R ^ 2 - y_B ^ 2) +
          R_g ^ 2 * Real.arcsin (y_C_minus / R_g) + y_C_minus * √(R_g ^ 2 - y_C_minus ^ 2) +
          2 * r₀ * y_C_minus - m * (y_B ^ 2 - y_C_minus ^ 2)) +
      (2 * (n_B : ℝ) / (Real.pi * R_g)) *
        ∫ x in (0 : ℝ)..y_C_minus, ∫ y in (m * x + r₀)..(-√(R_g ^ 2 - x ^ 2)),
          Real.arcsin (R_g / √(x ^ 2 + y ^ 2))
  else
    -((n_B : ℝ) / (2 * R_g)) *
        (R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
          R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) + 2 * r₀ * y_A) +
      (2 * (n_B : ℝ) / (Real.pi * R_g)) *
        ((∫ x in (0 : ℝ)..(-y_A), ∫ y in (m * x + r₀)..(-√(R_g ^ 2 - x ^ 2)),
            Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) +
          (∫ x in (-y_A)..y_B, ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
            Real.arcsin (R_g / √(x ^ 2 + y ^ 2))))

/-- Unfolding formula for `blpSectorLengthClosedForm`. -/
lemma blpSectorLengthClosedForm_def (n_B : ℕ) (R_g r₀ R Ω : ℝ) :
    blpSectorLengthClosedForm n_B R_g r₀ R Ω =
      let m := Real.cot Ω
      let y_A := blpIntersectYA R_g r₀ R
      let y_B := blpIntersectYB R Ω
      let y_C_plus := blpIntersectYCPlus R_g r₀ m
      let y_C_minus := blpIntersectYCMinus R_g r₀ m
      let thresh := √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω
      let threshNeg := -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω
      if -R_g ≤ r₀ ∧ r₀ ≤ R_g - R then
        (n_B : ℝ) / (2 * R_g) * Ω * R ^ 2
      else if R_g - R < r₀ ∧ r₀ ≤ thresh then
        (n_B : ℝ) / (2 * R_g) *
            (R ^ 2 * Real.arcsin (y_B / R) + y_B * √(R ^ 2 - y_B ^ 2) - m * y_B ^ 2 -
              R ^ 2 * Real.arcsin (y_A / R) - y_A * √(R ^ 2 - y_A ^ 2) +
              R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) - 2 * r₀ * y_A) +
          (2 * (n_B : ℝ) / (Real.pi * R_g)) *
            ∫ x in (0 : ℝ)..y_A, ∫ y in √(R_g ^ 2 - x ^ 2)..(√(R ^ 2 - x ^ 2) + r₀),
              Real.arcsin (R_g / √(x ^ 2 + y ^ 2))
      else if thresh < r₀ ∧ r₀ ≤ R_g then
        (n_B : ℝ) / (2 * R_g) *
            (R_g ^ 2 * Real.arcsin (y_C_plus / R_g) + y_C_plus * √(R_g ^ 2 - y_C_plus ^ 2) -
              m * y_C_plus ^ 2 - 2 * r₀ * y_C_plus) +
          (2 * (n_B : ℝ) / (Real.pi * R_g)) *
            ((∫ x in (0 : ℝ)..y_C_plus, ∫ y in √(R_g ^ 2 - x ^ 2)..(√(R ^ 2 - x ^ 2) + r₀),
                Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) +
              (∫ x in y_C_plus..y_B, ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
                Real.arcsin (R_g / √(x ^ 2 + y ^ 2))))
      else if R_g < r₀ ∨ r₀ < -(R_g + R) then
        (2 * (n_B : ℝ) / (Real.pi * R_g)) *
          ∫ x in (0 : ℝ)..y_B, ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
            Real.arcsin (R_g / √(x ^ 2 + y ^ 2))
      else if threshNeg ≤ r₀ ∧ r₀ < -R_g then
        (n_B : ℝ) / (2 * R_g) *
            (R ^ 2 * Real.arcsin (y_B / R) + y_B * √(R ^ 2 - y_B ^ 2) +
              R_g ^ 2 * Real.arcsin (y_C_minus / R_g) + y_C_minus * √(R_g ^ 2 - y_C_minus ^ 2) +
              2 * r₀ * y_C_minus - m * (y_B ^ 2 - y_C_minus ^ 2)) +
          (2 * (n_B : ℝ) / (Real.pi * R_g)) *
            ∫ x in (0 : ℝ)..y_C_minus, ∫ y in (m * x + r₀)..(-√(R_g ^ 2 - x ^ 2)),
              Real.arcsin (R_g / √(x ^ 2 + y ^ 2))
      else
        -((n_B : ℝ) / (2 * R_g)) *
            (R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
              R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) + 2 * r₀ * y_A) +
          (2 * (n_B : ℝ) / (Real.pi * R_g)) *
            ((∫ x in (0 : ℝ)..(-y_A), ∫ y in (m * x + r₀)..(-√(R_g ^ 2 - x ^ 2)),
                Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) +
              (∫ x in (-y_A)..y_B, ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
                Real.arcsin (R_g / √(x ^ 2 + y ^ 2)))) := (rfl)

/-- Continuity of parameter-dependent interval integrals of a jointly continuous integrand. -/
lemma continuous_parametric_intervalIntegral {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x : ℝ ↦ ∫ y in a x..b x, f (x, y)) := by
  have hlin : ∀ x : ℝ, (∫ y in a x..b x, f (x, y)) =
      (b x - a x) * ∫ t in Set.Icc (0 : ℝ) 1, f (x, a x + t * (b x - a x)) := fun x ↦ by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, ← smul_eq_mul]
    have hsub : (fun t : ℝ ↦ f (x, a x + t * (b x - a x))) =
        fun t : ℝ ↦ f (x, (b x - a x) * t + a x) := by
      ext t; ring_nf
    rw [hsub, intervalIntegral.smul_integral_comp_mul_add (fun y ↦ f (x, y)) (b x - a x) (a x),
      mul_zero, zero_add, mul_one, sub_add_cancel]
  simp_rw [hlin]
  exact (hb.sub ha).mul (continuous_parametric_integral_of_continuous
    (f := fun x t : ℝ ↦ f (x, a x + t * (b x - a x))) (by fun_prop) isCompact_Icc)

/-- Continuity in $x$ of the inner vertical integral of `blpPlanarDensity` across the sector. -/
lemma continuous_blpSectorOuter {n_B : ℕ} {R_g r₀ R m : ℝ} (hRg : 0 < R_g) :
    Continuous (fun x : ℝ ↦
      ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), blpPlanarDensity n_B R_g x y) :=
  continuous_parametric_intervalIntegral (continuous_blpPlanarDensity hRg)
    (by fun_prop) (by fun_prop)

/-- Split `blpSectorLengthIntegral` at any horizontal abscissa $u \in \mathbb{R}$. -/
lemma blpSectorLengthIntegral_split_at (n_B : ℕ) {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g)
    (u m y_B : ℝ) (hm : m = Real.cot Ω) (hyB : y_B = blpIntersectYB R Ω) :
    blpSectorLengthIntegral n_B R_g r₀ R Ω =
      2 * ((∫ x in (0 : ℝ)..u,
          ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
            blpPlanarDensity n_B R_g x y) +
        (∫ x in u..y_B,
          ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
            blpPlanarDensity n_B R_g x y)) := by
  subst hm; subst hyB
  have hcont_outer :=
    continuous_blpSectorOuter (n_B := n_B) (r₀ := r₀) (R := R) (m := Real.cot Ω) hRg
  rw [blpSectorLengthIntegral_def, ← blpIntersectYB_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_outer.intervalIntegrable 0 u)
      (hcont_outer.intervalIntegrable u (blpIntersectYB R Ω))]

/-- Lower ray lies below upper circular arc over $0 \le x \le R\sin\Omega$. -/
lemma sector_bot_le_top {R Ω x : ℝ} (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hx0 : 0 ≤ x) (hxB : x ≤ R * Real.sin Ω) :
    Real.cot Ω * x ≤ √(R ^ 2 - x ^ 2) := by
  have hsin : 0 < Real.sin Ω := Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
  have hcot : Real.cot Ω * x ≤ R * Real.cos Ω := by
    rw [Real.cot_eq_cos_div_sin, div_mul_eq_mul_div, div_le_iff₀ hsin]; nlinarith
  have hRcos : R * Real.cos Ω ≤ √(R ^ 2 - x ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : x ^ 2 ≤ (R * Real.sin Ω) ^ 2 := sq_le_sq' (by linarith) hxB
    have htrig := Real.sin_sq_add_cos_sq Ω; nlinarith
  exact hcot.trans hRcos

/-- Inner-disk reduction of the 2D `blpPlanarDensity` iterated integral. -/
lemma blpPlanarDensity_inner_integral_eq {n_B : ℕ} {R_g u v : ℝ} (hRg : 0 < R_g)
    (huv : u ≤ v) {c d : ℝ → ℝ} (hcd : ∀ x ∈ Set.Icc u v, c x ≤ d x)
    (hle : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc (c x) (d x), x ^ 2 + y ^ 2 ≤ R_g ^ 2) :
    ∫ x in u..v, (∫ y in c x..d x, blpPlanarDensity n_B R_g x y) =
      ((n_B : ℝ) / (2 * R_g)) * ∫ x in u..v, (d x - c x) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le huv] at hx
  have hin : ∫ y in c x..d x, blpPlanarDensity n_B R_g x y =
      ∫ _ in c x..d x, ((n_B : ℝ) / (2 * R_g)) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (hcd x hx)] at hy
    exact blpPlanarDensity_eq_inner hRg.le (hle x hx y hy)
  rw [hin, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Outer-disk reduction of the 2D `blpPlanarDensity` iterated integral. -/
lemma blpPlanarDensity_outer_integral_eq {n_B : ℕ} {R_g u v : ℝ} (hRg : 0 < R_g)
    (huv : u ≤ v) {c d : ℝ → ℝ} (hcd : ∀ x ∈ Set.Icc u v, c x ≤ d x)
    (hge : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc (c x) (d x), R_g ^ 2 ≤ x ^ 2 + y ^ 2) :
    ∫ x in u..v, (∫ y in c x..d x, blpPlanarDensity n_B R_g x y) =
      ((n_B : ℝ) / (Real.pi * R_g)) *
        ∫ x in u..v, ∫ y in c x..d x, Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le huv] at hx
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le (hcd x hx)] at hy
  exact blpPlanarDensity_eq_outer hRg (hge x hx y hy)

/-- Splitting the inner `y`-integral of `blpPlanarDensity` at a continuous curve `mid`. -/
lemma blpPlanarDensity_split_mid {n_B : ℕ} {R_g u v : ℝ} (hRg : 0 < R_g)
    {c d : ℝ → ℝ} (mid : ℝ → ℝ) (hc : Continuous c) (hmid : Continuous mid) (hd : Continuous d) :
    ∫ x in u..v, (∫ y in c x..d x, blpPlanarDensity n_B R_g x y) =
      (∫ x in u..v, ∫ y in c x..mid x, blpPlanarDensity n_B R_g x y) +
      (∫ x in u..v, ∫ y in mid x..d x, blpPlanarDensity n_B R_g x y) := by
  have hcont_d := continuous_blpPlanarDensity (n_B := n_B) hRg
  have hsplit : ∀ x : ℝ, (∫ y in c x..d x, blpPlanarDensity n_B R_g x y) =
      (∫ y in c x..mid x, blpPlanarDensity n_B R_g x y) +
      (∫ y in mid x..d x, blpPlanarDensity n_B R_g x y) := fun x ↦
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont_d.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hcont_d.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
  simp_rw [hsplit]
  exact intervalIntegral.integral_add
    ((continuous_parametric_intervalIntegral hcont_d hc hmid).intervalIntegrable u v)
    ((continuous_parametric_intervalIntegral hcont_d hmid hd).intervalIntegrable u v)

/-- Closed-form interval integral of linear combinations of $\sqrt{R_g^2 - x^2}$,
$\sqrt{R^2 - x^2}$, $x$, and a constant over $[u, v]$. -/
lemma integral_linear_comb_sqrt {A B C D R_g R u v : ℝ}
    (hRg : 0 ≤ R_g) (hR : 0 ≤ R) (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hvRg : v ≤ R_g) (hvR : v ≤ R) :
    ∫ x in u..v, (A * √(R_g ^ 2 - x ^ 2) + B * √(R ^ 2 - x ^ 2) + C * x + D) =
      A * ((1 / 2) * (v * √(R_g ^ 2 - v ^ 2) + R_g ^ 2 * Real.arcsin (v / R_g)) -
        (1 / 2) * (u * √(R_g ^ 2 - u ^ 2) + R_g ^ 2 * Real.arcsin (u / R_g))) +
      B * ((1 / 2) * (v * √(R ^ 2 - v ^ 2) + R ^ 2 * Real.arcsin (v / R)) -
        (1 / 2) * (u * √(R ^ 2 - u ^ 2) + R ^ 2 * Real.arcsin (u / R))) +
      C * ((v ^ 2 - u ^ 2) / 2) + D * (v - u) := by
  have hiA : IntervalIntegrable (fun x : ℝ ↦ A * √(R_g ^ 2 - x ^ 2)) volume u v :=
    (by fun_prop : Continuous fun x : ℝ ↦ A * √(R_g ^ 2 - x ^ 2)).intervalIntegrable u v
  have hiB : IntervalIntegrable (fun x : ℝ ↦ B * √(R ^ 2 - x ^ 2)) volume u v :=
    (by fun_prop : Continuous fun x : ℝ ↦ B * √(R ^ 2 - x ^ 2)).intervalIntegrable u v
  have hiC : IntervalIntegrable (fun x : ℝ ↦ C * x) volume u v :=
    (by fun_prop : Continuous fun x : ℝ ↦ C * x).intervalIntegrable u v
  have hiD : IntervalIntegrable (fun _ : ℝ ↦ D) volume u v :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add ((hiA.add hiB).add hiC) hiD,
    intervalIntegral.integral_add (hiA.add hiB) hiC, intervalIntegral.integral_add hiA hiB,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id,
    integral_sqrt_sq_sub hRg ⟨by linarith, by linarith⟩ ⟨by linarith, hvRg⟩,
    integral_sqrt_sq_sub hR ⟨by linarith, by linarith⟩ ⟨by linarith, hvR⟩, smul_eq_mul]
  ring

/-- Trigonometric simplification evaluating the full sector arc antiderivative to $\Omega R^2$. -/
lemma sector_full_arc_integral {R Ω : ℝ} (hR : 0 < R) (hΩ0 : 0 < Ω)
    (hΩpi : Ω < Real.pi / 2) :
    R ^ 2 * Real.arcsin (blpIntersectYB R Ω / R) +
      blpIntersectYB R Ω * √(R ^ 2 - blpIntersectYB R Ω ^ 2) -
      Real.cot Ω * blpIntersectYB R Ω ^ 2 = Ω * R ^ 2 := by
  rw [blpIntersectYB]
  have hcos_nn : 0 ≤ Real.cos Ω :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩).le
  have hdiv : R * Real.sin Ω / R = Real.sin Ω := by field_simp
  have harcsin : Real.arcsin (Real.sin Ω) = Ω :=
    Real.arcsin_sin (by linarith [Real.pi_pos]) hΩpi.le
  have hsub : R ^ 2 - (R * Real.sin Ω) ^ 2 = (R * Real.cos Ω) ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq Ω; nlinarith
  have hsqrt : √(R ^ 2 - (R * Real.sin Ω) ^ 2) = R * Real.cos Ω := by
    rw [hsub, Real.sqrt_sq (mul_nonneg hR.le hcos_nn)]
  rw [hdiv, harcsin, hsqrt, Real.cot_eq_cos_div_sin]
  have hsin_ne : Real.sin Ω ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])).ne'
  field_simp; ring

/-- Nonnegativity of `blpIntersectYB R Ω` for $R > 0$ and $0 < \Omega < \pi/2$. -/
lemma yB_nonneg {R Ω : ℝ} (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2) :
    0 ≤ blpIntersectYB R Ω :=
  mul_nonneg hR.le (Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])).le

/-- Upper bound `blpIntersectYB R Ω ≤ R` for $R > 0$. -/
lemma yB_le_R {R Ω : ℝ} (hR : 0 < R) : blpIntersectYB R Ω ≤ R := by
  rw [blpIntersectYB]; nlinarith [Real.sin_le_one Ω]

/-- Quadratic identity comparing $(\sqrt{R^2 - x^2} + r_0)^2$ against $R_g^2 - x^2$. -/
lemma arc_add_r0_sq_sub_Rg_sq {R_g r₀ R x : ℝ} (hxR : x ^ 2 ≤ R ^ 2) :
    (√(R ^ 2 - x ^ 2) + r₀) ^ 2 - (R_g ^ 2 - x ^ 2) =
      2 * r₀ * √(R ^ 2 - x ^ 2) - (R_g ^ 2 - R ^ 2 - r₀ ^ 2) := by
  have hs := Real.sq_sqrt (by linarith : 0 ≤ R ^ 2 - x ^ 2)
  ring_nf; rw [hs]; ring

/-- Bounds and radical identity for `blpIntersectYA R_g r₀ R` when $r_0 \ge 0$. -/
lemma yA_abs_le_yB {R_g r₀ R Ω : ℝ} (hR0 : 0 < R) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hr0_nonneg : 0 ≤ r₀) (hr0_sq_gt : (R_g - R) ^ 2 < r₀ ^ 2)
    (hr0_sq_le : r₀ ^ 2 ≤ (R_g + R) ^ 2)
    (hB_le : blpIntersectYB R Ω ^ 2 + (R * Real.cos Ω + r₀) ^ 2 ≤ R_g ^ 2)
    (hr0_ne : r₀ ≠ 0) :
    |blpIntersectYA R_g r₀ R| ≤ blpIntersectYB R Ω ∧
      4 * r₀ ^ 2 * (R ^ 2 - blpIntersectYA R_g r₀ R ^ 2) = (R_g ^ 2 - R ^ 2 - r₀ ^ 2) ^ 2 := by
  have hcos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
  have hdisc : 0 ≤ 4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2 := by
    have hfac : 4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2 =
        ((R_g + R) ^ 2 - r₀ ^ 2) * (r₀ ^ 2 - (R_g - R) ^ 2) := by ring
    nlinarith
  have ha_sq : blpIntersectYA R_g r₀ R ^ 2 =
      (4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2) / (4 * r₀ ^ 2) := by
    rw [blpIntersectYA, div_pow, Real.sq_sqrt hdisc]; ring
  have hR_eq : 4 * r₀ ^ 2 * (R ^ 2 - blpIntersectYA R_g r₀ R ^ 2) =
      (R_g ^ 2 - R ^ 2 - r₀ ^ 2) ^ 2 := by
    rw [ha_sq]; have hne := pow_ne_zero 2 hr0_ne; field_simp; ring
  have haB : |blpIntersectYA R_g r₀ R| ≤ blpIntersectYB R Ω := by
    rw [← sq_le_sq₀ (abs_nonneg _) (yB_nonneg hR0 hΩ0 hΩpi), sq_abs, ha_sq,
      div_le_iff₀ (by positivity)]
    rw [blpIntersectYB] at hB_le ⊢
    have htrig := Real.sin_sq_add_cos_sq Ω
    have hid : (R * Real.sin Ω) ^ 2 * (4 * r₀ ^ 2) -
        (4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2) =
        ((R * Real.cos Ω + r₀) ^ 2 - (R_g ^ 2 - (R * Real.sin Ω) ^ 2)) *
          ((R * Real.cos Ω - r₀) ^ 2 - (R_g ^ 2 - (R * Real.sin Ω) ^ 2)) := by
      have hsq : R ^ 2 = (R * Real.sin Ω) ^ 2 + (R * Real.cos Ω) ^ 2 := by
        linear_combination -(R ^ 2 * htrig)
      rw [hsq]
      ring
    have hf1 : (R * Real.cos Ω + r₀) ^ 2 - (R_g ^ 2 - (R * Real.sin Ω) ^ 2) ≤ 0 := by linarith
    have hf2 : (R * Real.cos Ω - r₀) ^ 2 - (R_g ^ 2 - (R * Real.sin Ω) ^ 2) ≤ 0 := by
      nlinarith [mul_nonneg (mul_nonneg hR0.le hcos.le) hr0_nonneg]
    have hprod : 0 ≤ ((R * Real.cos Ω + r₀) ^ 2 - (R_g ^ 2 - (R * Real.sin Ω) ^ 2)) *
        ((R * Real.cos Ω - r₀) ^ 2 - (R_g ^ 2 - (R * Real.sin Ω) ^ 2)) :=
      mul_nonneg_of_nonpos_of_nonpos hf1 hf2
    linarith
  exact ⟨haB, hR_eq⟩

/-- Quadratic completing-the-square identity for the ray-circle intersection equation. -/
lemma yC_quad_identity (R_g r₀ m x : ℝ) :
    (1 + m ^ 2) * (x ^ 2 + (m * x + r₀) ^ 2 - R_g ^ 2) =
      ((1 + m ^ 2) * x + m * r₀) ^ 2 - (R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2) := by ring

/-- **Theorem 2, Case 1**: when $-R_g \le r_0 \le R_g - R$ and $R \le 2 R_g \cos\Omega$
(with $0 < \Omega < \pi/2$ and $0 < R \le R_g$), the entire radar sector lies inside
$\overline{B}(0, R_g)$ and $l_{\mathrm{B}}(R) = \frac{n_{\mathrm{B}}}{2 R_g} \Omega R^2$. -/
theorem blpSectorLengthIntegral_eq_case1 {n_B : ℕ} {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g)
    (hR0 : 0 < R) (hRRg : R ≤ R_g) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hr0_lo : -R_g ≤ r₀) (hr0_hi : r₀ ≤ R_g - R) (hcos : R ≤ 2 * R_g * Real.cos Ω) :
    blpSectorLengthIntegral n_B R_g r₀ R Ω = (n_B : ℝ) / (2 * R_g) * Ω * R ^ 2 := by
  have hyB0 : 0 ≤ blpIntersectYB R Ω := yB_nonneg hR0 hΩ0 hΩpi
  have hyBR : blpIntersectYB R Ω ≤ R := yB_le_R hR0
  have hin : blpSectorLengthIntegral n_B R_g r₀ R Ω =
      2 * (((n_B : ℝ) / (2 * R_g)) *
        ∫ x in (0 : ℝ)..blpIntersectYB R Ω,
          (√(R ^ 2 - x ^ 2) + r₀ - (Real.cot Ω * x + r₀))) := by
    rw [blpSectorLengthIntegral_def]
    congr 1
    refine blpPlanarDensity_inner_integral_eq hRg hyB0
      (fun x hx ↦ by linarith [sector_bot_le_top hΩ0 hΩpi hx.1 hx.2])
      (fun x hx y hy ↦ ?_)
    have hxR2 : x ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hx.1]) (hx.2.trans hyBR)
    rcases le_total 0 y with hy0 | hy0
    · have hsq1 : y ^ 2 ≤ (√(R ^ 2 - x ^ 2) + (R_g - R)) ^ 2 :=
        sq_le_sq' (by linarith [Real.sqrt_nonneg (R ^ 2 - x ^ 2)]) (by linarith [hy.2])
      have hsq_rt := Real.sq_sqrt (by linarith : 0 ≤ R ^ 2 - x ^ 2)
      have hrt_le : √(R ^ 2 - x ^ 2) ≤ R :=
        Real.sqrt_le_iff.mpr ⟨hR0.le, by linarith [sq_nonneg x]⟩
      nlinarith
    · have hsq1 : y ^ 2 ≤ (Real.cot Ω * x + r₀) ^ 2 := by nlinarith [hy.1, hy0]
      let m := Real.cot Ω
      have hsin_ne : Real.sin Ω ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])).ne'
      have h1m : 1 + m ^ 2 = 1 / Real.sin Ω ^ 2 := by
        dsimp [m]; rw [Real.cot_eq_cos_div_sin]; field_simp; nlinarith [Real.sin_sq_add_cos_sq Ω]
      have hm0 : 0 ≤ m := by
        dsimp [m]; rw [Real.cot_eq_cos_div_sin]
        exact div_nonneg (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩).le
          (Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])).le
      have hr0_neg : r₀ ≤ 0 := by nlinarith [hx.1, hm0, hy.1, hy0]
      have hx2 : x ≤ R * Real.sin Ω := by simpa [blpIntersectYB_def] using hx.2
      have hquad_le : (1 + m ^ 2) * x ^ 2 + 2 * m * r₀ * x + r₀ ^ 2 ≤
          max (r₀ ^ 2) ((1 + m ^ 2) * (R * Real.sin Ω) ^ 2 +
            2 * m * r₀ * (R * Real.sin Ω) + r₀ ^ 2) := by
        by_cases hsign : (1 + m ^ 2) * x + 2 * m * r₀ ≤ 0
        · exact le_max_of_le_left (by nlinarith [hx.1])
        · push Not at hsign
          refine le_max_of_le_right ?_
          have hdiff : ((1 + m ^ 2) * (R * Real.sin Ω) ^ 2 + 2 * m * r₀ * (R * Real.sin Ω) +
              r₀ ^ 2) - ((1 + m ^ 2) * x ^ 2 + 2 * m * r₀ * x + r₀ ^ 2) =
              (R * Real.sin Ω - x) *
                (((1 + m ^ 2) * x + 2 * m * r₀) + (1 + m ^ 2) * (R * Real.sin Ω)) := by ring
          have hpos : 0 ≤ (R * Real.sin Ω - x) *
              (((1 + m ^ 2) * x + 2 * m * r₀) + (1 + m ^ 2) * (R * Real.sin Ω)) :=
            mul_nonneg (sub_nonneg.mpr hx2) (by nlinarith [hx.1, hx2])
          linarith
      have hsimp : (1 + m ^ 2) * (R * Real.sin Ω) ^ 2 + 2 * m * r₀ * (R * Real.sin Ω) + r₀ ^ 2 =
          R ^ 2 + 2 * R * r₀ * Real.cos Ω + r₀ ^ 2 := by
        rw [h1m]; dsimp [m]; rw [Real.cot_eq_cos_div_sin]; field_simp
      have hconv_r0 : R ^ 2 + 2 * R * r₀ * Real.cos Ω + r₀ ^ 2 ≤ R_g ^ 2 := by
        by_cases hs : r₀ + 2 * R * Real.cos Ω ≤ 0
        · nlinarith [sq_le_sq' hr0_lo (by linarith : r₀ ≤ R_g)]
        · push Not at hs; nlinarith
      have hconv : (1 + m ^ 2) * x ^ 2 + 2 * m * r₀ * x + r₀ ^ 2 ≤ R_g ^ 2 := by
        refine hquad_le.trans (max_le (sq_le_sq' hr0_lo (by linarith)) ?_)
        rw [hsimp]; exact hconv_r0
      nlinarith
  rw [hin]
  have hint_eq : ∫ x in (0 : ℝ)..blpIntersectYB R Ω,
      (√(R ^ 2 - x ^ 2) + r₀ - (Real.cot Ω * x + r₀)) =
      ∫ x in (0 : ℝ)..blpIntersectYB R Ω,
        (0 * √(R_g ^ 2 - x ^ 2) + 1 * √(R ^ 2 - x ^ 2) + (-Real.cot Ω) * x + 0) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hint_eq, integral_linear_comb_sqrt hRg.le hR0.le le_rfl hyB0 (hyBR.trans hRRg) hyBR]
  simp only [zero_div, Real.arcsin_zero, mul_zero, zero_mul, add_zero, sub_zero, one_mul,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  have hfac : 2 * ((n_B : ℝ) / (2 * R_g) *
      ((1 / 2) * (blpIntersectYB R Ω * √(R ^ 2 - blpIntersectYB R Ω ^ 2) +
          R ^ 2 * Real.arcsin (blpIntersectYB R Ω / R)) +
        (-Real.cot Ω) * (blpIntersectYB R Ω ^ 2 / 2))) =
      (n_B : ℝ) / (2 * R_g) * (R ^ 2 * Real.arcsin (blpIntersectYB R Ω / R) +
        blpIntersectYB R Ω * √(R ^ 2 - blpIntersectYB R Ω ^ 2) -
        Real.cot Ω * blpIntersectYB R Ω ^ 2) := by ring
  rw [hfac, sector_full_arc_integral hR0 hΩ0 hΩpi]; ring

/-- **Theorem 2, Case 4**: when $r_0 > R_g$ or $r_0 < -(R_g + R)$ (with $R_g > 0$, $R > 0$,
$0 < \Omega < \pi/2$), the entire radar sector lies outside $\overline{B}(0, R_g)$. -/
theorem blpSectorLengthIntegral_eq_case4 {n_B : ℕ} {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g)
    (hR0 : 0 < R) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hr0 : R_g < r₀ ∨ r₀ < -(R_g + R)) :
    blpSectorLengthIntegral n_B R_g r₀ R Ω =
      (2 * (n_B : ℝ) / (Real.pi * R_g)) *
        ∫ x in (0 : ℝ)..blpIntersectYB R Ω,
          ∫ y in (Real.cot Ω * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
            Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
  rw [blpSectorLengthIntegral_def, blpIntersectYB]
  have hyB0 : 0 ≤ R * Real.sin Ω := yB_nonneg hR0 hΩ0 hΩpi
  rw [blpPlanarDensity_outer_integral_eq hRg hyB0
    (fun x hx ↦ by linarith [sector_bot_le_top hΩ0 hΩpi hx.1 hx.2])
    (fun x hx y hy ↦ ?_)]
  · ring
  · rcases hr0 with hgt | hlt
    · have hm0 : 0 ≤ Real.cot Ω := by
        rw [Real.cot_eq_cos_div_sin]
        exact div_nonneg (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩).le
          (Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])).le
      have hy_gt : R_g < y := by nlinarith [hx.1, hy.1]
      nlinarith [sq_nonneg x]
    · have hrt_le : √(R ^ 2 - x ^ 2) ≤ R :=
        Real.sqrt_le_iff.mpr ⟨hR0.le, by linarith [sq_nonneg x]⟩
      have hy_lt : y < -R_g := by linarith [hy.2]
      nlinarith [sq_nonneg x]

private lemma yCPlus_properties {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g) (hR0 : 0 < R) (hRRg : R ≤ R_g)
    (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hr0_lo : √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω < r₀) (hr0_hi : r₀ ≤ R_g) :
    let m := Real.cot Ω
    let y_C := blpIntersectYCPlus R_g r₀ m
    0 < r₀ ∧ 0 ≤ y_C ∧ y_C ≤ blpIntersectYB R Ω ∧
      (∀ x ∈ Set.Icc 0 y_C, x ^ 2 + (m * x + r₀) ^ 2 ≤ R_g ^ 2 ∧ 0 ≤ m * x + r₀) ∧
      (∀ x ∈ Set.Icc y_C (blpIntersectYB R Ω),
        R_g ^ 2 ≤ x ^ 2 + (m * x + r₀) ^ 2 ∧ 0 ≤ m * x + r₀) := by
  intro m y_C
  have hsin : 0 < Real.sin Ω := Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
  have hm0 : 0 < m := by dsimp [m]; rw [Real.cot_eq_cos_div_sin]; exact div_pos hcos hsin
  have h1m : 0 < 1 + m ^ 2 := by positivity
  have hRcos_le : R * Real.cos Ω ≤ √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have htrig := Real.sin_sq_add_cos_sq Ω
    have hRRg2 : R ^ 2 ≤ R_g ^ 2 := sq_le_sq' (by linarith) hRRg
    have hsum : (R * Real.sin Ω) ^ 2 + (R * Real.cos Ω) ^ 2 = R ^ 2 := by
      linear_combination R ^ 2 * htrig
    linarith
  have hr0_pos : 0 < r₀ := by linarith
  have hr0_sq_le : r₀ ^ 2 ≤ R_g ^ 2 := sq_le_sq' (by linarith) hr0_hi
  have hdisc : 0 ≤ R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2 := by nlinarith
  have hyC0 : 0 ≤ y_C := by
    dsimp [y_C, blpIntersectYCPlus]
    rw [le_div_iff₀ h1m, zero_mul, neg_mul, le_neg_add_iff_le]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hB_gt : R_g ^ 2 < blpIntersectYB R Ω ^ 2 + (m * blpIntersectYB R Ω + r₀) ^ 2 := by
    rw [blpIntersectYB]
    have hmB : m * (R * Real.sin Ω) = R * Real.cos Ω := by
      dsimp [m]; rw [Real.cot_eq_cos_div_sin]; field_simp
    rw [hmB]
    have hRc : 0 < R * Real.cos Ω := mul_pos hR0 hcos
    have hsq : R_g ^ 2 - (R * Real.sin Ω) ^ 2 < (R * Real.cos Ω + r₀) ^ 2 :=
      (Real.sqrt_lt' (by linarith)).mp (by linarith)
    linarith
  have hyB0 := yB_nonneg hR0 hΩ0 hΩpi
  have hyCB : y_C ≤ blpIntersectYB R Ω := by
    dsimp [y_C, blpIntersectYCPlus]
    rw [div_le_iff₀ h1m, neg_mul, neg_add_eq_sub, sub_le_iff_le_add']
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hq := yC_quad_identity R_g r₀ m (blpIntersectYB R Ω); nlinarith
  refine ⟨hr0_pos, hyC0, hyCB, fun x hx ↦ ⟨?_, by nlinarith [hx.1]⟩,
    fun x hx ↦ ⟨?_, by nlinarith [hyC0.trans hx.1]⟩⟩
  · have hq := yC_quad_identity R_g r₀ m x
    have h1 : (1 + m ^ 2) * x + m * r₀ ≤ √(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2) := by
      have hx2 : x ≤ y_C := hx.2
      dsimp [y_C, blpIntersectYCPlus] at hx2; rw [le_div_iff₀ h1m] at hx2; linarith
    have h2 : -√(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2) ≤ (1 + m ^ 2) * x + m * r₀ := by
      nlinarith [hx.1, Real.sqrt_nonneg (R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2)]
    have hsq : ((1 + m ^ 2) * x + m * r₀) ^ 2 ≤ R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2 := by
      rw [← Real.sq_sqrt hdisc]; exact sq_le_sq' h2 h1
    nlinarith
  · have hq := yC_quad_identity R_g r₀ m x
    have h1 : √(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2) ≤ (1 + m ^ 2) * x + m * r₀ := by
      have hx1 : y_C ≤ x := hx.1
      dsimp [y_C, blpIntersectYCPlus] at hx1; rw [div_le_iff₀ h1m] at hx1; linarith
    have hsq : R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2 ≤ ((1 + m ^ 2) * x + m * r₀) ^ 2 := by
      rw [← Real.sq_sqrt hdisc]
      exact sq_le_sq' (by linarith [Real.sqrt_nonneg (R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2)]) h1
    nlinarith

private lemma sqrt_Rg_lt_arc_case3 {R_g r₀ R Ω x : ℝ} (hR0 : 0 < R) (hRRg : R ≤ R_g)
    (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hr0_lo : √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω < r₀)
    (hx0 : 0 ≤ x) (hxB : x ≤ blpIntersectYB R Ω) :
    √(R_g ^ 2 - x ^ 2) ≤ √(R ^ 2 - x ^ 2) + r₀ := by
  have hcos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
  have hxB' : x ≤ R * Real.sin Ω := by simpa [blpIntersectYB_def] using hxB
  have hxR2 : x ^ 2 ≤ (R * Real.sin Ω) ^ 2 := sq_le_sq' (by linarith) hxB'
  have htrig := Real.sin_sq_add_cos_sq Ω
  have hsum : (R * Real.sin Ω) ^ 2 + (R * Real.cos Ω) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * htrig
  have hsin_lt : (R * Real.sin Ω) ^ 2 < R ^ 2 := by nlinarith [mul_pos hR0 hcos]
  have hRRg2 : R ^ 2 ≤ R_g ^ 2 := sq_le_sq' (by linarith) hRRg
  have hRg_pos : 0 < √(R_g ^ 2 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hR_pos : 0 < √(R ^ 2 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hden1 : √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) ≤ √(R_g ^ 2 - x ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hden2 : R * Real.cos Ω ≤ √(R ^ 2 - x ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_; linarith
  have hrat1 : (√(R_g ^ 2 - x ^ 2) - √(R ^ 2 - x ^ 2)) *
      (√(R_g ^ 2 - x ^ 2) + √(R ^ 2 - x ^ 2)) = R_g ^ 2 - R ^ 2 := by
    have hs1 := Real.sq_sqrt (by linarith : 0 ≤ R_g ^ 2 - x ^ 2)
    have hs2 := Real.sq_sqrt (by linarith : 0 ≤ R ^ 2 - x ^ 2); nlinarith
  have hrat2 : (√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω) *
      (√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) + R * Real.cos Ω) = R_g ^ 2 - R ^ 2 := by
    have hs1 := Real.sq_sqrt (by linarith : 0 ≤ R_g ^ 2 - (R * Real.sin Ω) ^ 2)
    nlinarith
  have hsum_pos : 0 < √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) + R * Real.cos Ω := by
    have hRc : 0 < R * Real.cos Ω := mul_pos hR0 hcos
    linarith [Real.sqrt_nonneg (R_g ^ 2 - (R * Real.sin Ω) ^ 2)]
  have hdiv1 : √(R_g ^ 2 - x ^ 2) - √(R ^ 2 - x ^ 2) =
      (R_g ^ 2 - R ^ 2) / (√(R_g ^ 2 - x ^ 2) + √(R ^ 2 - x ^ 2)) :=
    (eq_div_iff (add_pos hRg_pos hR_pos).ne').mpr hrat1
  have hdiv2 : √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω =
      (R_g ^ 2 - R ^ 2) / (√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) + R * Real.cos Ω) :=
    (eq_div_iff hsum_pos.ne').mpr hrat2
  have hle_div : (R_g ^ 2 - R ^ 2) / (√(R_g ^ 2 - x ^ 2) + √(R ^ 2 - x ^ 2)) ≤
      (R_g ^ 2 - R ^ 2) / (√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) + R * Real.cos Ω) :=
    div_le_div_of_nonneg_left (by linarith) hsum_pos (by linarith [hden1, hden2])
  have hle_diff : √(R_g ^ 2 - x ^ 2) - √(R ^ 2 - x ^ 2) ≤
      √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω := by linarith [hdiv1, hdiv2, hle_div]
  linarith

/-- **Theorem 2, Case 3**: when $\sqrt{R_g^2 - (R\sin\Omega)^2} - R\cos\Omega < r_0 \le R_g$
(with $0 < R \le R_g$ and $0 < \Omega < \pi/2$), $l_{\mathrm{B}}(R)$
evaluates using $y_C = \mathrm{blpIntersectYCPlus}(R_g, r_0, \cot\Omega)$. -/
theorem blpSectorLengthIntegral_eq_case3 {n_B : ℕ} {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g)
    (hR0 : 0 < R) (hRRg : R ≤ R_g) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hr0_lo : √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω < r₀) (hr0_hi : r₀ ≤ R_g) :
    blpSectorLengthIntegral n_B R_g r₀ R Ω =
      (n_B : ℝ) / (2 * R_g) *
          (R_g ^ 2 * Real.arcsin (blpIntersectYCPlus R_g r₀ (Real.cot Ω) / R_g) +
            blpIntersectYCPlus R_g r₀ (Real.cot Ω) *
              √(R_g ^ 2 - blpIntersectYCPlus R_g r₀ (Real.cot Ω) ^ 2) -
            Real.cot Ω * blpIntersectYCPlus R_g r₀ (Real.cot Ω) ^ 2 -
            2 * r₀ * blpIntersectYCPlus R_g r₀ (Real.cot Ω)) +
        (2 * (n_B : ℝ) / (Real.pi * R_g)) *
          ((∫ x in (0 : ℝ)..blpIntersectYCPlus R_g r₀ (Real.cot Ω),
              ∫ y in √(R_g ^ 2 - x ^ 2)..(√(R ^ 2 - x ^ 2) + r₀),
                Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) +
            (∫ x in blpIntersectYCPlus R_g r₀ (Real.cot Ω)..blpIntersectYB R Ω,
              ∫ y in (Real.cot Ω * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
                Real.arcsin (R_g / √(x ^ 2 + y ^ 2)))) := by
  set m := Real.cot Ω
  set y_C := blpIntersectYCPlus R_g r₀ m
  set y_B := blpIntersectYB R Ω
  obtain ⟨hr0_pos, hyC0, hyCB, hin_C, hout_C⟩ :=
    yCPlus_properties hRg hR0 hRRg hΩ0 hΩpi hr0_lo hr0_hi
  have hyBR : y_B ≤ R := yB_le_R hR0
  rw [blpSectorLengthIntegral_split_at n_B hRg y_C m y_B rfl rfl]
  have hpiece1 : ∫ x in (0 : ℝ)..y_C,
      ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), blpPlanarDensity n_B R_g x y =
      ((n_B : ℝ) / (2 * R_g)) * (∫ x in (0 : ℝ)..y_C, (√(R_g ^ 2 - x ^ 2) - (m * x + r₀))) +
      ((n_B : ℝ) / (Real.pi * R_g)) *
        ∫ x in (0 : ℝ)..y_C, ∫ y in √(R_g ^ 2 - x ^ 2)..(√(R ^ 2 - x ^ 2) + r₀),
          Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
    rw [blpPlanarDensity_split_mid hRg (fun x : ℝ ↦ √(R_g ^ 2 - x ^ 2))
        (by fun_prop) (by fun_prop) (by fun_prop),
      blpPlanarDensity_inner_integral_eq hRg hyC0
        (fun x hx ↦ Real.le_sqrt_of_sq_le (by linarith [(hin_C x hx).1]))
        (fun x hx y hy ↦ by
          have hs := Real.sq_sqrt
            (by nlinarith [hx.1, hx.2, hyCB, hyBR, hRRg] : 0 ≤ R_g ^ 2 - x ^ 2)
          have hsq := sq_le_sq'
            (by linarith [Real.sqrt_nonneg (R_g ^ 2 - x ^ 2), (hin_C x hx).2, hy.1]) hy.2
          linarith),
      blpPlanarDensity_outer_integral_eq hRg hyC0
        (fun x hx ↦ sqrt_Rg_lt_arc_case3 hR0 hRRg hΩ0 hΩpi hr0_lo hx.1 (hx.2.trans hyCB))
        (fun x hx y hy ↦ by
          have hs := Real.sq_sqrt
            (by nlinarith [hx.1, hx.2, hyCB, hyBR, hRRg] : 0 ≤ R_g ^ 2 - x ^ 2)
          have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (R_g ^ 2 - x ^ 2), hy.1]) hy.1
          linarith)]
  have hpiece2 : ∫ x in y_C..y_B,
      ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), blpPlanarDensity n_B R_g x y =
      ((n_B : ℝ) / (Real.pi * R_g)) *
        ∫ x in y_C..y_B, ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
          Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) :=
    blpPlanarDensity_outer_integral_eq hRg hyCB
      (fun x hx ↦ by linarith [sector_bot_le_top hΩ0 hΩpi (hyC0.trans hx.1) hx.2])
      (fun x hx y hy ↦ by
        have hsq := sq_le_sq' (by linarith [(hout_C x hx).2, hy.1]) hy.1
        linarith [(hout_C x hx).1])
  have hint_lin : ∫ x in (0 : ℝ)..y_C, (√(R_g ^ 2 - x ^ 2) - (m * x + r₀)) =
      ∫ x in (0 : ℝ)..y_C, (1 * √(R_g ^ 2 - x ^ 2) + 0 * √(R ^ 2 - x ^ 2) + (-m) * x + (-r₀)) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hpiece1, hpiece2, hint_lin,
    integral_linear_comb_sqrt hRg.le hR0.le le_rfl hyC0 (hyCB.trans (hyBR.trans hRRg))
      (hyCB.trans hyBR)]
  simp only [zero_div, Real.arcsin_zero, mul_zero, zero_mul, add_zero, sub_zero, one_mul]; ring

end RadarSectorDefsAndCases134

end Papers.arxiv_2412_00441

end
