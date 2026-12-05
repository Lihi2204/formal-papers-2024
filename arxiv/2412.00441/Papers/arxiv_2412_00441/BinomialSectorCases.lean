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

public import Papers.arxiv_2412_00441.BinomialSectorDefs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Binomial Line Process Sector Length Cases 2, 5, 6 and Errata Witnesses

Completes the proof of Theorem 2 (`\label{th:theo2}`, `\label{eq:len_blcp}`) and Appendix A
(`\label{pr:thm_2}`) from `arXiv:2412.00441v1` for the repaired Cases 2, 5, and 6, proves the
unified 6-regime theorem `blpSectorLengthIntegral_eq_closedForm`, and formalizes explicit
witnesses demonstrating the discrepancies in the literal printed Eq. (5) (`eq:len_blcp`)
formulas for Cases 2, 5, and 6.

## Main declarations

- `blpSectorLengthIntegral_eq_case2_repaired`, `blpSectorLengthIntegral_eq_case5_repaired`,
  `blpSectorLengthIntegral_eq_case6_repaired`: exact evaluations in Regimes 2, 5, and 6.
- `blpSectorLengthIntegral_eq_closedForm`: unified 6-regime theorem for all $r_0 \in \mathbb{R}$
  under $0 < R \le R_g$, $0 < \Omega < \pi/2$, and $R\sin\Omega \le R_g\cos\Omega$.
- `paperBlpSectorCase2`, `blpCase2_literal_discrepancy`, `blpCase2_literal_discrepancy_witness`:
  proof that literal Case 2 strictly exceeds the true integral across the regime and at
  $(n_{\mathrm{B}}, R_g, R, \Omega, r_0) = (1, 5, 4, \pi/4, 6/5)$.
- `blpCase5_literal_yCPlus_outside_sector`, `blpCase5_literal_reversed_inner_bounds`: witnesses
  that unnumbered `main.tex:535`'s $+$ root exceeds $y_B$ and that literal Case 5's inner bounds
  are crossed at $(R_g, R, \Omega, r_0) = (2, 1, \pi/4, -5/2)$.
- `blpCase6_wide_beam_reentry_witness`, `paperBlpSectorCase6`, `blpCase6_literal_discrepancy`:
  witness of ray re-entry for wide beams ($R_g\cos\Omega < R\sin\Omega$) and strict negative sign
  and reversed-integral discrepancy of literal Case 6 at $(1, 2, 1, \pi/6, -29/10)$.

## Source correspondence

- `main.tex` (`arXiv:2412.00441v1`):
  - Section 3.2, Theorem 2 (`\label{th:theo2}`, `\label{eq:len_blcp}`, `main.tex:418-436`) and
    Appendix A (`\label{pr:thm_2}`): `blpSectorLengthIntegral_eq_case2_repaired`,
    `blpSectorLengthIntegral_eq_case5_repaired`, `blpSectorLengthIntegral_eq_case6_repaired`,
    `blpSectorLengthIntegral_eq_closedForm`, and the literal Eq. (5) discrepancy witnesses.
  - Statement notes for `arXiv:2412.00441v1` (`main.tex:420-433`, Theorem 2 / `eq:len_blcp` and
    Appendix A):
1. *Case 2 (`main.tex:422-423`)*: prints `+ R^2 arcsin(y_A/R) + y_A √(R^2 - y_A^2)` instead of
   `-`, `- m y_A^2` instead of `- m y_B^2`, and outer integral limits
   `√(R^2 - x^2)..(√(R_g^2 - x^2) + r₀)` instead of `√(R_g^2 - x^2)..(√(R^2 - x^2) + r₀)`.
   Formalized via `paperBlpSectorCase2` and `blpCase2_literal_discrepancy`.
2. *Case 5 (`main.tex:428-429` and unnumbered `main.tex:535`)*: `main.tex:535`'s `\pm` leaves the
   root sign ambiguous (`blpIntersectYCPlus` can exceed `y_B`; see
   `blpCase5_literal_yCPlus_outside_sector`), and `main.tex:428-429` prints
   `- (2 n_B / (π R_g)) ∫_0^{y_C} ∫_{√(R_g^2 - x^2)}^{m x + r₀}` rather than
   `+ (2 n_B / (π R_g)) ∫_0^{y_C} ∫_{m x + r₀}^{-√(R_g^2 - x^2)}`.
3. *Case 6 (`main.tex:430-432`)*: prints `+ (n_B / (2 R_g)) [...]` (which is strictly negative
   since $y_A < 0$) and subtracts `∫_{-y_A}^{y_B} ∫_{-√(R^2 - x^2) + r₀}^{m x + r₀}` instead of
   adding `∫_{-y_A}^{y_B} ∫_{m x + r₀}^{√(R^2 - x^2) + r₀}`, and omits the narrow-beam condition
   $R\sin\Omega \le R_g\cos\Omega$ (`blpCase6_wide_beam_reentry_witness`).
-/

public section

namespace Papers.arxiv_2412_00441

open MeasureTheory Set

section RadarSectorCases256

private lemma case2_algebra (c_in c_out u v m r₀ R_g R I1 : ℝ) :
    2 * ((c_in * ((1 / 2) * (u * √(R_g ^ 2 - u ^ 2) + R_g ^ 2 * Real.arcsin (u / R_g)) +
        (-m) * (u ^ 2 / 2) + (-r₀) * u) + c_out * I1) +
      c_in * ((1 / 2) * (v * √(R ^ 2 - v ^ 2) + R ^ 2 * Real.arcsin (v / R)) -
        (1 / 2) * (u * √(R ^ 2 - u ^ 2) + R ^ 2 * Real.arcsin (u / R)) +
        (-m) * ((v ^ 2 - u ^ 2) / 2))) =
    c_in * (R ^ 2 * Real.arcsin (v / R) + v * √(R ^ 2 - v ^ 2) - m * v ^ 2 -
      R ^ 2 * Real.arcsin (u / R) - u * √(R ^ 2 - u ^ 2) +
      R_g ^ 2 * Real.arcsin (u / R_g) + u * √(R_g ^ 2 - u ^ 2) - 2 * r₀ * u) +
    2 * c_out * I1 := by ring

private lemma case6_algebra (c_in c_out u r₀ R_g R I1 I2 : ℝ) :
    2 * ((c_in * ((1 / 2) * ((-u) * √(R_g ^ 2 - (-u) ^ 2) +
          R_g ^ 2 * Real.arcsin ((-u) / R_g)) +
        (1 / 2) * ((-u) * √(R ^ 2 - (-u) ^ 2) + R ^ 2 * Real.arcsin ((-u) / R)) +
        r₀ * (-u)) + c_out * I1) + c_out * I2) =
    -c_in * (R ^ 2 * Real.arcsin (u / R) + u * √(R ^ 2 - u ^ 2) +
      R_g ^ 2 * Real.arcsin (u / R_g) + u * √(R_g ^ 2 - u ^ 2) + 2 * r₀ * u) +
    2 * c_out * (I1 + I2) := by
  rw [neg_sq, neg_div, neg_div, Real.arcsin_neg, Real.arcsin_neg]; ring

/-- **Theorem 2, Case 2 (repaired)**: when $R_g - R < r_0 \le \sqrt{R_g^2 - (R\sin\Omega)^2} -
R\cos\Omega$ (with $0 < R \le R_g$ and $0 < \Omega < \pi/2$), $l_{\mathrm{B}}(R)$ has minus signs
on the $y_A$ terms of $\int_{y_A}^{y_B} \sqrt{R^2 - x^2}\,dx$, $-m y_B^2$ in place of $-m y_A^2$,
and integration limits $\sqrt{R_g^2 - x^2} \le y \le \sqrt{R^2 - x^2} + r_0$ on the outer
double integral. -/
theorem blpSectorLengthIntegral_eq_case2_repaired {n_B : ℕ} {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g)
    (hR0 : 0 < R) (hRRg : R ≤ R_g) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hr0_lo : R_g - R < r₀)
    (hr0_hi : r₀ ≤ √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω) :
    blpSectorLengthIntegral n_B R_g r₀ R Ω =
      (n_B : ℝ) / (2 * R_g) *
          (R ^ 2 * Real.arcsin (blpIntersectYB R Ω / R) +
            blpIntersectYB R Ω * √(R ^ 2 - blpIntersectYB R Ω ^ 2) -
            Real.cot Ω * blpIntersectYB R Ω ^ 2 -
            R ^ 2 * Real.arcsin (blpIntersectYA R_g r₀ R / R) -
            blpIntersectYA R_g r₀ R * √(R ^ 2 - blpIntersectYA R_g r₀ R ^ 2) +
            R_g ^ 2 * Real.arcsin (blpIntersectYA R_g r₀ R / R_g) +
            blpIntersectYA R_g r₀ R * √(R_g ^ 2 - blpIntersectYA R_g r₀ R ^ 2) -
            2 * r₀ * blpIntersectYA R_g r₀ R) +
        (2 * (n_B : ℝ) / (Real.pi * R_g)) *
          ∫ x in (0 : ℝ)..blpIntersectYA R_g r₀ R,
            ∫ y in √(R_g ^ 2 - x ^ 2)..(√(R ^ 2 - x ^ 2) + r₀),
              Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
  set m := Real.cot Ω
  set y_A := blpIntersectYA R_g r₀ R
  set y_B := blpIntersectYB R Ω
  have hcos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
  have hsin : 0 < Real.sin Ω := Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])
  have hm0 : 0 ≤ m := by dsimp [m]; rw [Real.cot_eq_cos_div_sin]; exact div_nonneg hcos.le hsin.le
  have hr0_pos : 0 < r₀ := by linarith
  have hRc_nn : 0 ≤ R * Real.cos Ω := (mul_pos hR0 hcos).le
  have htrig : Real.sin Ω ^ 2 + Real.cos Ω ^ 2 = 1 := Real.sin_sq_add_cos_sq Ω
  have hsum : (R * Real.sin Ω) ^ 2 + (R * Real.cos Ω) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * htrig
  have hRRg2 : R ^ 2 ≤ R_g ^ 2 := sq_le_sq' (by linarith) hRRg
  have hyA_nn : 0 ≤ y_A := by
    dsimp [y_A]; rw [blpIntersectYA_def]; exact div_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hsub_nn : 0 ≤ R_g ^ 2 - (R * Real.sin Ω) ^ 2 := by
    nlinarith [sq_nonneg (R * Real.cos Ω)]
  have hB_le : y_B ^ 2 + (R * Real.cos Ω + r₀) ^ 2 ≤ R_g ^ 2 := by
    dsimp [y_B]; rw [blpIntersectYB_def]
    have hsq : (r₀ + R * Real.cos Ω) ^ 2 ≤ R_g ^ 2 - (R * Real.sin Ω) ^ 2 := by
      rw [← Real.sq_sqrt hsub_nn]
      exact sq_le_sq'
        (by linarith [Real.sqrt_nonneg (R_g ^ 2 - (R * Real.sin Ω) ^ 2)]) (by linarith)
    linarith
  have hr0_sq_lt : r₀ ^ 2 + R ^ 2 < R_g ^ 2 := by
    have hyB_eq : y_B ^ 2 = (R * Real.sin Ω) ^ 2 := by dsimp [y_B]; rw [blpIntersectYB_def]
    have h2prod : 0 < 2 * (R * Real.cos Ω) * r₀ :=
      mul_pos (mul_pos (by norm_num) (mul_pos hR0 hcos)) hr0_pos
    nlinarith
  obtain ⟨hyAB, hR_eq⟩ := yA_abs_le_yB hR0 hΩ0 hΩpi hr0_pos.le (sq_lt_sq' (by linarith) hr0_lo)
    (sq_le_sq' (by linarith) (by nlinarith)) hB_le hr0_pos.ne'
  rw [abs_of_nonneg hyA_nn] at hyAB
  change y_A ≤ y_B at hyAB
  have hyBR : y_B ≤ R := yB_le_R hR0
  have h2r0_rt : 2 * r₀ * √(R ^ 2 - y_A ^ 2) = R_g ^ 2 - R ^ 2 - r₀ ^ 2 := by
    have hsq : (2 * r₀ * √(R ^ 2 - y_A ^ 2)) ^ 2 = (R_g ^ 2 - R ^ 2 - r₀ ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith [hyAB, hyBR])]; linarith
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (fun h ↦ ?_)
    have hnn : 0 ≤ 2 * r₀ * √(R ^ 2 - y_A ^ 2) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith
  have hbot_le_Rg : ∀ x ∈ Set.Icc 0 y_B, m * x + r₀ ≤ √(R_g ^ 2 - x ^ 2) := fun x hx ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : x ^ 2 ≤ y_B ^ 2 := sq_le_sq' (by linarith [hx.1]) hx.2
    have hm_le : (1 + m ^ 2) * x ^ 2 ≤ (1 + m ^ 2) * y_B ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hlin_le : 2 * m * r₀ * x ≤ 2 * m * r₀ * y_B :=
      mul_le_mul_of_nonneg_left hx.2 (by positivity)
    have h2 : (1 + m ^ 2) * y_B ^ 2 + 2 * m * r₀ * y_B + r₀ ^ 2 =
        y_B ^ 2 + (R * Real.cos Ω + r₀) ^ 2 := by
      dsimp [m, y_B]; rw [blpIntersectYB_def, Real.cot_eq_cos_div_sin]
      field_simp [hsin.ne']; ring
    linarith
  rw [blpSectorLengthIntegral_split_at n_B hRg y_A m y_B rfl rfl]
  have hpiece1 : ∫ x in (0 : ℝ)..y_A,
      ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), blpPlanarDensity n_B R_g x y =
      ((n_B : ℝ) / (2 * R_g)) * (∫ x in (0 : ℝ)..y_A, (√(R_g ^ 2 - x ^ 2) - (m * x + r₀))) +
      ((n_B : ℝ) / (Real.pi * R_g)) *
        ∫ x in (0 : ℝ)..y_A, ∫ y in √(R_g ^ 2 - x ^ 2)..(√(R ^ 2 - x ^ 2) + r₀),
          Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
    rw [blpPlanarDensity_split_mid hRg (fun x : ℝ ↦ √(R_g ^ 2 - x ^ 2))
        (by fun_prop) (by fun_prop) (by fun_prop),
      blpPlanarDensity_inner_integral_eq hRg hyA_nn
        (fun x hx ↦ hbot_le_Rg x ⟨hx.1, hx.2.trans hyAB⟩)
        (fun x hx y hy ↦ by
          have hs := Real.sq_sqrt
            (by nlinarith [hx.1, hx.2, hyAB, hyBR, hRRg] : 0 ≤ R_g ^ 2 - x ^ 2)
          have hy0 : 0 ≤ y := by have : 0 ≤ m * x := mul_nonneg hm0 hx.1; linarith [hy.1]
          have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (R_g ^ 2 - x ^ 2), hy0]) hy.2
          linarith),
      blpPlanarDensity_outer_integral_eq hRg hyA_nn
        (fun x hx ↦ by
          have hxR2 : x ^ 2 ≤ R ^ 2 :=
            sq_le_sq' (by linarith [hx.1]) (hx.2.trans (hyAB.trans hyBR))
          have hx2 : x ^ 2 ≤ y_A ^ 2 := sq_le_sq' (by linarith only [hx.1, hyA_nn]) hx.2
          have hrt_ge : √(R ^ 2 - y_A ^ 2) ≤ √(R ^ 2 - x ^ 2) :=
            Real.sqrt_le_sqrt (by linarith only [hx2])
          have hdiff := arc_add_r0_sq_sub_Rg_sq (R_g := R_g) (r₀ := r₀) hxR2
          have hmul : 2 * r₀ * √(R ^ 2 - y_A ^ 2) ≤ 2 * r₀ * √(R ^ 2 - x ^ 2) :=
            mul_le_mul_of_nonneg_left hrt_ge (by linarith only [hr0_pos])
          exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hdiff, h2r0_rt, hmul]⟩)
        (fun x hx y hy ↦ by
          have hs := Real.sq_sqrt
            (by nlinarith only [hx.1, hx.2, hyAB, hyBR, hRRg] : 0 ≤ R_g ^ 2 - x ^ 2)
          have h0 : 0 ≤ √(R_g ^ 2 - x ^ 2) := Real.sqrt_nonneg _
          have h1 : √(R_g ^ 2 - x ^ 2) ≤ y := hy.1
          have hsq := sq_le_sq' (by linarith only [h0, h1]) h1
          linarith only [hs, hsq])]
  have hpiece2 : ∫ x in y_A..y_B,
      ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), blpPlanarDensity n_B R_g x y =
      ((n_B : ℝ) / (2 * R_g)) *
        ∫ x in y_A..y_B, (√(R ^ 2 - x ^ 2) + r₀ - (m * x + r₀)) := by
    refine blpPlanarDensity_inner_integral_eq hRg hyAB
      (fun x hx ↦ by
        have hx2 : x ≤ R * Real.sin Ω := by simpa [y_B, blpIntersectYB_def] using hx.2
        linarith [sector_bot_le_top hΩ0 hΩpi (hyA_nn.trans hx.1) hx2])
      (fun x hx y hy ↦ ?_)
    have hxR2 : x ^ 2 ≤ R ^ 2 :=
      sq_le_sq' (by linarith only [hyA_nn, hx.1, hR0]) (hx.2.trans hyBR)
    have hxyA : y_A ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith only [hyA_nn, hx.1]) hx.1
    have hrt_le : √(R ^ 2 - x ^ 2) ≤ √(R ^ 2 - y_A ^ 2) :=
      Real.sqrt_le_sqrt (by linarith only [hxyA])
    have hdiff := arc_add_r0_sq_sub_Rg_sq (R_g := R_g) (r₀ := r₀) hxR2
    have hmul : 2 * r₀ * √(R ^ 2 - x ^ 2) ≤ 2 * r₀ * √(R ^ 2 - y_A ^ 2) :=
      mul_le_mul_of_nonneg_left hrt_le (by linarith only [hr0_pos])
    have hy0 : 0 ≤ y := by
      have : 0 ≤ m * x := mul_nonneg hm0 (hyA_nn.trans hx.1)
      linarith only [hy.1, hr0_pos, this]
    have hsq1 : y ^ 2 ≤ (√(R ^ 2 - x ^ 2) + r₀) ^ 2 :=
      sq_le_sq' (by linarith only [Real.sqrt_nonneg (R ^ 2 - x ^ 2), hr0_pos, hy0]) hy.2
    linarith only [hdiff, h2r0_rt, hmul, hsq1]
  have hl1 : ∫ x in (0 : ℝ)..y_A, (√(R_g ^ 2 - x ^ 2) - (m * x + r₀)) =
      ∫ x in (0 : ℝ)..y_A, (1 * √(R_g ^ 2 - x ^ 2) + 0 * √(R ^ 2 - x ^ 2) + (-m) * x + (-r₀)) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have hl2 : ∫ x in y_A..y_B, (√(R ^ 2 - x ^ 2) + r₀ - (m * x + r₀)) =
      ∫ x in y_A..y_B, (0 * √(R_g ^ 2 - x ^ 2) + 1 * √(R ^ 2 - x ^ 2) + (-m) * x + 0) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hpiece1, hpiece2, hl1, hl2,
    integral_linear_comb_sqrt hRg.le hR0.le le_rfl hyA_nn (hyAB.trans (hyBR.trans hRRg))
      (hyAB.trans hyBR),
    integral_linear_comb_sqrt hRg.le hR0.le hyA_nn hyAB (hyBR.trans hRRg) hyBR]
  simp only [zero_div, Real.arcsin_zero, mul_zero, zero_mul, add_zero, sub_zero, one_mul,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rw [case2_algebra ((n_B : ℝ) / (2 * R_g)) ((n_B : ℝ) / (Real.pi * R_g)) y_A y_B m r₀ R_g R]
  ring

private lemma yCMinus_properties {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g) (hR0 : 0 < R) (hRRg : R ≤ R_g)
    (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hr0_lo : -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω ≤ r₀) (hr0_hi : r₀ < -R_g) :
    let m := Real.cot Ω
    let y_C := blpIntersectYCMinus R_g r₀ m
    0 ≤ y_C ∧ y_C ≤ blpIntersectYB R Ω ∧
      (∀ x ∈ Set.Icc 0 y_C,
        R_g ^ 2 ≤ x ^ 2 + (m * x + r₀) ^ 2 ∧ m * x + r₀ ≤ -√(R_g ^ 2 - x ^ 2)) ∧
      (∀ x ∈ Set.Icc y_C (blpIntersectYB R Ω),
        x ^ 2 + (m * x + r₀) ^ 2 ≤ R_g ^ 2 ∧ -√(R_g ^ 2 - x ^ 2) ≤ m * x + r₀) := by
  intro m y_C
  have hsin : 0 < Real.sin Ω := Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
  have hm0 : 0 < m := by dsimp [m]; rw [Real.cot_eq_cos_div_sin]; exact div_pos hcos hsin
  have h1m : 0 < 1 + m ^ 2 := by positivity
  have htrig : Real.sin Ω ^ 2 + Real.cos Ω ^ 2 = 1 := Real.sin_sq_add_cos_sq Ω
  have hsum : (R * Real.sin Ω) ^ 2 + (R * Real.cos Ω) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * htrig
  have hRRg2 : R ^ 2 ≤ R_g ^ 2 := sq_le_sq' (by linarith) hRRg
  have hsub_nn : 0 ≤ R_g ^ 2 - (R * Real.sin Ω) ^ 2 := by
    nlinarith [sq_nonneg (R * Real.cos Ω)]
  have hRcos : R * Real.cos Ω ≤ √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (R * Real.sin Ω)]
  have hB_le : blpIntersectYB R Ω ^ 2 + (m * blpIntersectYB R Ω + r₀) ^ 2 ≤ R_g ^ 2 := by
    rw [blpIntersectYB_def]
    have hmB : m * (R * Real.sin Ω) = R * Real.cos Ω := by
      dsimp [m]; rw [Real.cot_eq_cos_div_sin]; field_simp
    rw [hmB]
    have hsq : (r₀ + R * Real.cos Ω) ^ 2 ≤ R_g ^ 2 - (R * Real.sin Ω) ^ 2 := by
      rw [← Real.sq_sqrt hsub_nn]; exact sq_le_sq' (by linarith) (by linarith)
    linarith
  have hdisc : 0 ≤ R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2 := by
    have hq := yC_quad_identity R_g r₀ m (blpIntersectYB R Ω)
    nlinarith [sq_nonneg ((1 + m ^ 2) * blpIntersectYB R Ω + m * r₀)]
  have hyC0 : 0 ≤ y_C := by
    dsimp [y_C]; rw [blpIntersectYCMinus_def, le_div_iff₀ h1m, zero_mul, sub_nonneg]
    have hr0_neg : r₀ < 0 := by linarith only [hRg, hr0_hi]
    have hneg_mr0 : 0 ≤ -m * r₀ := by nlinarith only [hm0, hr0_neg]
    have hRg_lt_r0 : R_g ^ 2 < r₀ ^ 2 := by
      have h := sq_lt_sq' (by linarith only [hRg, hr0_hi]) (by linarith only [hr0_hi] : R_g < -r₀)
      rwa [neg_sq] at h
    have hsq_le : R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2 ≤ (-m * r₀) ^ 2 := by nlinarith only [hRg_lt_r0]
    exact Real.sqrt_le_iff.mpr ⟨hneg_mr0, hsq_le⟩
  have hyCB : y_C ≤ blpIntersectYB R Ω := by
    dsimp [y_C]; rw [blpIntersectYCMinus_def, div_le_iff₀ h1m, sub_le_iff_le_add']
    have hq := yC_quad_identity R_g r₀ m (blpIntersectYB R Ω)
    have hsq : ((1 + m ^ 2) * blpIntersectYB R Ω + m * r₀) ^ 2 ≤
        R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2 := by nlinarith only [hq, hB_le, h1m]
    rw [← Real.sq_sqrt hdisc] at hsq
    have hle := (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).1
    linarith
  have hline_neg : ∀ x ∈ Set.Icc 0 (blpIntersectYB R Ω), m * x + r₀ ≤ 0 := fun x hx ↦ by
    have h1 : m * x + r₀ ≤ m * blpIntersectYB R Ω + r₀ := by nlinarith only [hm0, hx.2]
    have hmB : m * blpIntersectYB R Ω = R * Real.cos Ω := by
      dsimp [m]; rw [blpIntersectYB_def, Real.cot_eq_cos_div_sin]; field_simp
    have hle_Rg : √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) ≤ R_g :=
      Real.sqrt_le_iff.mpr ⟨hRg.le, by linarith [sq_nonneg (R * Real.sin Ω)]⟩
    linarith
  refine ⟨hyC0, hyCB, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hq := yC_quad_identity R_g r₀ m x
    have h1 : (1 + m ^ 2) * x + m * r₀ ≤ -√(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2) := by
      have hx2 : x ≤ y_C := hx.2
      dsimp [y_C] at hx2; rw [blpIntersectYCMinus_def, le_div_iff₀ h1m] at hx2; linarith
    have hsq : R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2 ≤ ((1 + m ^ 2) * x + m * r₀) ^ 2 := by
      rw [← Real.sq_sqrt hdisc]
      have hsq' := sq_le_sq' (by linarith [Real.sqrt_nonneg (R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2)])
        (by linarith : √(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2) ≤ -((1 + m ^ 2) * x + m * r₀))
      rwa [neg_sq] at hsq'
    have hquad : R_g ^ 2 ≤ x ^ 2 + (m * x + r₀) ^ 2 := by nlinarith only [hq, hsq, h1m]
    refine ⟨hquad, le_neg.mpr ?_⟩
    exact Real.sqrt_le_iff.mpr ⟨by linarith [hline_neg x ⟨hx.1, hx.2.trans hyCB⟩], by linarith⟩
  · have hq := yC_quad_identity R_g r₀ m x
    have h1 : -√(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2) ≤ (1 + m ^ 2) * x + m * r₀ := by
      have hx1 : y_C ≤ x := hx.1
      dsimp [y_C] at hx1; rw [blpIntersectYCMinus_def, div_le_iff₀ h1m] at hx1; linarith
    have h2 : (1 + m ^ 2) * x + m * r₀ ≤ √(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2) := by
      have hsq_B : ((1 + m ^ 2) * blpIntersectYB R Ω + m * r₀) ^ 2 ≤
          √(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hdisc]
        have hqB := yC_quad_identity R_g r₀ m (blpIntersectYB R Ω); nlinarith only [hqB, hB_le, h1m]
      have hB_rt : (1 + m ^ 2) * blpIntersectYB R Ω + m * r₀ ≤
          √(R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2) :=
        (abs_le_of_sq_le_sq' hsq_B (Real.sqrt_nonneg _)).2
      have hle_B : (1 + m ^ 2) * x + m * r₀ ≤ (1 + m ^ 2) * blpIntersectYB R Ω + m * r₀ := by
        nlinarith only [h1m, hx.2]
      linarith
    have hsq : ((1 + m ^ 2) * x + m * r₀) ^ 2 ≤ R_g ^ 2 * (1 + m ^ 2) - r₀ ^ 2 := by
      rw [← Real.sq_sqrt hdisc]; exact sq_le_sq' h1 h2
    have hquad : x ^ 2 + (m * x + r₀) ^ 2 ≤ R_g ^ 2 := by nlinarith only [hq, hsq, h1m]
    exact ⟨hquad, neg_le.mp (Real.le_sqrt_of_sq_le (by linarith))⟩

private lemma neg_sqrt_Rg_le_arc_neg {R_g r₀ R Ω x : ℝ} (hR0 : 0 < R) (hRRg : R ≤ R_g)
    (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hr0_lo : -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω ≤ r₀) (hr0_hi : r₀ < -R_g)
    (hx0 : 0 ≤ x) (hxB : x ≤ blpIntersectYB R Ω) :
    -√(R_g ^ 2 - x ^ 2) ≤ √(R ^ 2 - x ^ 2) + r₀ ∧
      √(R ^ 2 - x ^ 2) + r₀ ≤ √(R_g ^ 2 - x ^ 2) := by
  have hcos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
  have hxB' : x ≤ R * Real.sin Ω := by simpa [blpIntersectYB_def] using hxB
  have hxR2 : x ^ 2 ≤ (R * Real.sin Ω) ^ 2 := sq_le_sq' (by linarith [mul_pos hR0 hcos]) hxB'
  have hsin_le : (R * Real.sin Ω) ^ 2 ≤ R ^ 2 := by nlinarith [Real.sin_sq_le_one Ω]
  have h1 : R * Real.cos Ω ≤ √(R ^ 2 - x ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_; have htrig := Real.sin_sq_add_cos_sq Ω; nlinarith
  have h2 : √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) ≤ √(R_g ^ 2 - x ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have h3 : √(R ^ 2 - x ^ 2) ≤ √(R_g ^ 2 - x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 2, Case 5 (repaired)**: when $-\sqrt{R_g^2 - (R\sin\Omega)^2} - R\cos\Omega \le r_0 <
-R_g$ (with $0 < R \le R_g$ and $0 < \Omega < \pi/2$), $l_{\mathrm{B}}(R)$ uses $y_C =
\mathrm{blpIntersectYCMinus}(R_g, r_0, \cot\Omega)$ and adds $+\frac{2n_{\mathrm{B}}}{\pi R_g}
\int_0^{y_C}\int_{mx+r_0}^{-\sqrt{R_g^2 - x^2}} \arcsin\!\left(\frac{R_g}{\sqrt{x^2 + y^2}}\right)
\,dy\,dx$. -/
theorem blpSectorLengthIntegral_eq_case5_repaired {n_B : ℕ} {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g)
    (hR0 : 0 < R) (hRRg : R ≤ R_g) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hr0_lo : -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω ≤ r₀) (hr0_hi : r₀ < -R_g) :
    blpSectorLengthIntegral n_B R_g r₀ R Ω =
      (n_B : ℝ) / (2 * R_g) *
          (R ^ 2 * Real.arcsin (blpIntersectYB R Ω / R) +
            blpIntersectYB R Ω * √(R ^ 2 - blpIntersectYB R Ω ^ 2) +
            R_g ^ 2 * Real.arcsin (blpIntersectYCMinus R_g r₀ (Real.cot Ω) / R_g) +
            blpIntersectYCMinus R_g r₀ (Real.cot Ω) *
              √(R_g ^ 2 - blpIntersectYCMinus R_g r₀ (Real.cot Ω) ^ 2) +
            2 * r₀ * blpIntersectYCMinus R_g r₀ (Real.cot Ω) -
            Real.cot Ω * (blpIntersectYB R Ω ^ 2 -
              blpIntersectYCMinus R_g r₀ (Real.cot Ω) ^ 2)) +
        (2 * (n_B : ℝ) / (Real.pi * R_g)) *
          ∫ x in (0 : ℝ)..blpIntersectYCMinus R_g r₀ (Real.cot Ω),
            ∫ y in (Real.cot Ω * x + r₀)..(-√(R_g ^ 2 - x ^ 2)),
              Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
  set m := Real.cot Ω
  set y_C := blpIntersectYCMinus R_g r₀ m
  set y_B := blpIntersectYB R Ω
  obtain ⟨hyC0, hyCB, hout_C, hin_C⟩ :=
    yCMinus_properties hRg hR0 hRRg hΩ0 hΩpi hr0_lo hr0_hi
  have hyBR : y_B ≤ R := yB_le_R hR0
  rw [blpSectorLengthIntegral_split_at n_B hRg y_C m y_B rfl rfl]
  have hpiece1 : ∫ x in (0 : ℝ)..y_C,
      ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), blpPlanarDensity n_B R_g x y =
      ((n_B : ℝ) / (2 * R_g)) *
        (∫ x in (0 : ℝ)..y_C, (√(R ^ 2 - x ^ 2) + r₀ - (-√(R_g ^ 2 - x ^ 2)))) +
      ((n_B : ℝ) / (Real.pi * R_g)) *
        ∫ x in (0 : ℝ)..y_C, ∫ y in (m * x + r₀)..(-√(R_g ^ 2 - x ^ 2)),
          Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
    rw [blpPlanarDensity_split_mid hRg (fun x : ℝ ↦ -√(R_g ^ 2 - x ^ 2))
        (by fun_prop) (by fun_prop) (by fun_prop),
      blpPlanarDensity_outer_integral_eq hRg hyC0 (fun x hx ↦ (hout_C x hx).2)
        (fun x hx y hy ↦ by
          have hs := Real.sq_sqrt
            (by nlinarith [hx.1, hx.2, hyCB, hyBR, hRRg] : 0 ≤ R_g ^ 2 - x ^ 2)
          have hsq := sq_le_sq' (by linarith only [Real.sqrt_nonneg (R_g ^ 2 - x ^ 2), hy.2])
            (by linarith only [hy.2] : √(R_g ^ 2 - x ^ 2) ≤ -y)
          rw [neg_sq] at hsq
          linarith only [hs, hsq]),
      blpPlanarDensity_inner_integral_eq hRg hyC0
        (fun x hx ↦
          (neg_sqrt_Rg_le_arc_neg hR0 hRRg hΩ0 hΩpi hr0_lo hr0_hi hx.1 (hx.2.trans hyCB)).1)
        (fun x hx y hy ↦ by
          have hb :=
            neg_sqrt_Rg_le_arc_neg hR0 hRRg hΩ0 hΩpi hr0_lo hr0_hi hx.1 (hx.2.trans hyCB)
          have hs := Real.sq_sqrt
            (by nlinarith [hx.1, hx.2, hyCB, hyBR, hRRg] : 0 ≤ R_g ^ 2 - x ^ 2)
          have hsq := sq_le_sq' hy.1 (hy.2.trans hb.2)
          linarith)]
    ring
  have hpiece2 : ∫ x in y_C..y_B,
      ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), blpPlanarDensity n_B R_g x y =
      ((n_B : ℝ) / (2 * R_g)) *
        ∫ x in y_C..y_B, (√(R ^ 2 - x ^ 2) + r₀ - (m * x + r₀)) := by
    refine blpPlanarDensity_inner_integral_eq hRg hyCB
      (fun x hx ↦ by
        have hx2 : x ≤ R * Real.sin Ω := by simpa [y_B, blpIntersectYB_def] using hx.2
        linarith [sector_bot_le_top hΩ0 hΩpi (hyC0.trans hx.1) hx2])
      (fun x hx y hy ↦ ?_)
    have hb :=
      neg_sqrt_Rg_le_arc_neg hR0 hRRg hΩ0 hΩpi hr0_lo hr0_hi (hyC0.trans hx.1) hx.2
    have hs := Real.sq_sqrt
      (by nlinarith [hyC0, hx.1, hx.2, hyBR, hRRg] : 0 ≤ R_g ^ 2 - x ^ 2)
    have hsq := sq_le_sq' ((hin_C x hx).2.trans hy.1) (hy.2.trans hb.2)
    linarith
  have hl1 : ∫ x in (0 : ℝ)..y_C, (√(R ^ 2 - x ^ 2) + r₀ - (-√(R_g ^ 2 - x ^ 2))) =
      ∫ x in (0 : ℝ)..y_C, (1 * √(R_g ^ 2 - x ^ 2) + 1 * √(R ^ 2 - x ^ 2) + 0 * x + r₀) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have hl2 : ∫ x in y_C..y_B, (√(R ^ 2 - x ^ 2) + r₀ - (m * x + r₀)) =
      ∫ x in y_C..y_B, (0 * √(R_g ^ 2 - x ^ 2) + 1 * √(R ^ 2 - x ^ 2) + (-m) * x + 0) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hpiece1, hpiece2, hl1, hl2,
    integral_linear_comb_sqrt hRg.le hR0.le le_rfl hyC0 (hyCB.trans (hyBR.trans hRRg))
      (hyCB.trans hyBR),
    integral_linear_comb_sqrt hRg.le hR0.le hyC0 hyCB (hyBR.trans hRRg) hyBR]
  simp only [zero_div, Real.arcsin_zero, mul_zero, zero_mul, add_zero, sub_zero, one_mul]; ring

private lemma case6_bounds {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g) (hR0 : 0 < R) (hRRg : R ≤ R_g)
    (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2) (hbeam : R * Real.sin Ω ≤ R_g * Real.cos Ω)
    (hr0_lo : -(R_g + R) ≤ r₀)
    (hr0_hi : r₀ < -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω) :
    let a := -blpIntersectYA R_g r₀ R
    r₀ < -R_g ∧ 0 ≤ a ∧ a ≤ blpIntersectYB R Ω ∧
      2 * r₀ * √(R ^ 2 - a ^ 2) = R_g ^ 2 - R ^ 2 - r₀ ^ 2 ∧
      (∀ x ∈ Set.Icc 0 (blpIntersectYB R Ω), Real.cot Ω * x + r₀ ≤ -√(R_g ^ 2 - x ^ 2)) := by
  intro a
  have hsin : 0 < Real.sin Ω := Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
  have htrig : Real.sin Ω ^ 2 + Real.cos Ω ^ 2 = 1 := Real.sin_sq_add_cos_sq Ω
  have hsum : (R * Real.sin Ω) ^ 2 + (R * Real.cos Ω) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * htrig
  have hRRg2 : R ^ 2 ≤ R_g ^ 2 := sq_le_sq' (by linarith) hRRg
  have hsub_nn : 0 ≤ R_g ^ 2 - (R * Real.sin Ω) ^ 2 := by
    nlinarith only [hRRg2, hsum, sq_nonneg (R * Real.cos Ω)]
  have hR_le_2Rgcos : R ≤ 2 * R_g * Real.cos Ω := by
    by_cases hsin_half : 1 / 2 ≤ Real.sin Ω
    · have h1 : R ≤ R * (2 * Real.sin Ω) := le_mul_of_one_le_right hR0.le (by linarith)
      linarith only [h1, hbeam]
    · push Not at hsin_half
      have hsin_sq : Real.sin Ω ^ 2 < (1 / 2) ^ 2 := by nlinarith only [hsin, hsin_half]
      have hcos_gt : 1 / 2 < Real.cos Ω := by nlinarith only [hsin_sq, hcos, htrig]
      nlinarith only [hRRg, hcos_gt, hR0]
  have hr0_lt_negRg : r₀ < -R_g := by
    have h1 : R_g - R * Real.cos Ω ≤ √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) := by
      by_cases hle : R_g - R * Real.cos Ω ≤ 0
      · exact hle.trans (Real.sqrt_nonneg _)
      · push Not at hle
        refine Real.le_sqrt_of_sq_le ?_
        have hmul : R * R ≤ R * (2 * R_g * Real.cos Ω) :=
          mul_le_mul_of_nonneg_left hR_le_2Rgcos hR0.le
        nlinarith only [hmul, hsum]
    linarith only [h1, hr0_hi]
  have hr0_neg : r₀ < 0 := by linarith only [hRg, hr0_lt_negRg]
  have ha_nn : 0 ≤ a := by
    dsimp [a]; rw [blpIntersectYA_def, ← neg_div, div_nonneg_iff]
    exact Or.inr
      ⟨by linarith [Real.sqrt_nonneg (4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2)],
       by linarith only [hr0_neg]⟩
  have hB_gt : R_g ^ 2 - (R * Real.sin Ω) ^ 2 < (R * Real.cos Ω + r₀) ^ 2 := by
    have hsq : (√(R_g ^ 2 - (R * Real.sin Ω) ^ 2)) ^ 2 < (-(r₀ + R * Real.cos Ω)) ^ 2 :=
      sq_lt_sq' (by linarith only [hr0_hi, Real.sqrt_nonneg (R_g ^ 2 - (R * Real.sin Ω) ^ 2)])
        (by linarith only [hr0_hi])
    rw [Real.sq_sqrt hsub_nn] at hsq
    linarith only [hsq]
  have hdisc : 0 ≤ 4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2 := by
    have hfac : 4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2 =
        ((R_g + R) ^ 2 - r₀ ^ 2) * (r₀ ^ 2 - (R_g - R) ^ 2) := by ring
    have hsq1 : r₀ ^ 2 ≤ (R_g + R) ^ 2 := sq_le_sq' hr0_lo (by linarith only [hr0_neg, hRg, hR0])
    have hsq2 : (R_g - R) ^ 2 < (-r₀) ^ 2 :=
      sq_lt_sq' (by linarith only [hRRg, hR0, hr0_lt_negRg])
        (by linarith only [hRRg, hR0, hr0_lt_negRg])
    rw [neg_sq] at hsq2
    nlinarith only [hfac, hsq1, hsq2]
  have ha_sq : a ^ 2 = (4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2) / (4 * r₀ ^ 2) := by
    dsimp [a]; rw [blpIntersectYA_def, neg_sq, div_pow, Real.sq_sqrt hdisc]; ring
  have haB : a ≤ blpIntersectYB R Ω := by
    have h4pos : 0 < 4 * r₀ ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hr0_neg.ne)
    rw [← sq_le_sq₀ ha_nn (yB_nonneg hR0 hΩ0 hΩpi), ha_sq, div_le_iff₀ h4pos]
    have hf1 : 0 < (R * Real.cos Ω + r₀) ^ 2 - (R_g ^ 2 - (R * Real.sin Ω) ^ 2) := by
      linarith only [hB_gt]
    have hf2 : 0 < (R * Real.cos Ω - r₀) ^ 2 - (R_g ^ 2 - (R * Real.sin Ω) ^ 2) := by
      have hsq : R_g ^ 2 < (R * Real.cos Ω - r₀) ^ 2 :=
        sq_lt_sq' (by nlinarith only [hRg, hr0_lt_negRg, mul_pos hR0 hcos])
          (by nlinarith only [hRg, hr0_lt_negRg, mul_pos hR0 hcos])
      nlinarith only [hsq, sq_nonneg (R * Real.sin Ω)]
    have hid : blpIntersectYB R Ω ^ 2 * (4 * r₀ ^ 2) -
        (4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2) =
        ((R * Real.cos Ω + r₀) ^ 2 - (R_g ^ 2 - (R * Real.sin Ω) ^ 2)) *
          ((R * Real.cos Ω - r₀) ^ 2 - (R_g ^ 2 - (R * Real.sin Ω) ^ 2)) := by
      rw [blpIntersectYB_def]
      have hs : Real.sin Ω ^ 2 = 1 - Real.cos Ω ^ 2 := by linarith only [htrig]
      rw [mul_pow, hs]
      ring
    nlinarith only [hid, hf1, hf2]
  have haR : a ≤ R := haB.trans (yB_le_R hR0)
  have h2r0_rt : 2 * r₀ * √(R ^ 2 - a ^ 2) = R_g ^ 2 - R ^ 2 - r₀ ^ 2 := by
    have h4 : 4 * r₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0_neg.ne)
    have hR_eq : 4 * r₀ ^ 2 * (R ^ 2 - a ^ 2) = (R_g ^ 2 - R ^ 2 - r₀ ^ 2) ^ 2 := by
      rw [ha_sq, mul_sub, mul_div_cancel₀ _ h4]; ring
    have hsq : (2 * r₀ * √(R ^ 2 - a ^ 2)) ^ 2 = (R_g ^ 2 - R ^ 2 - r₀ ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith only [ha_nn, haR])]; linarith only [hR_eq]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (fun h ↦ ?_)
    have h1 : 2 * r₀ * √(R ^ 2 - a ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hr0_neg]) (Real.sqrt_nonneg _)
    have h2 : R_g ^ 2 - R ^ 2 - r₀ ^ 2 < 0 := by nlinarith only [hRg, hR0, hr0_lt_negRg]
    linarith only [h, h1, h2]
  refine ⟨hr0_lt_negRg, ha_nn, haB, h2r0_rt, fun x hx ↦ ?_⟩
  have hR_lt_rcos : R < -r₀ * Real.cos Ω := by
    have hsq1 : (R * Real.sin Ω ^ 2) ^ 2 ≤
        (Real.cos Ω * √(R_g ^ 2 - (R * Real.sin Ω) ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hsub_nn]
      have hbeam2 : (R * Real.sin Ω) ^ 2 ≤ (R_g * Real.cos Ω) ^ 2 :=
        sq_le_sq' (by linarith only [mul_pos hR0 hsin, mul_pos hRg hcos]) hbeam
      have htrig2 :
          Real.cos Ω ^ 2 * (R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R ^ 2 * (Real.sin Ω ^ 2) ^ 2 =
          (R_g * Real.cos Ω) ^ 2 - (R * Real.sin Ω) ^ 2 * (Real.sin Ω ^ 2 + Real.cos Ω ^ 2) := by
        ring
      rw [htrig, mul_one] at htrig2
      linarith only [hbeam2, htrig2]
    have hle1 : R * Real.sin Ω ^ 2 ≤ Real.cos Ω * √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) :=
      (abs_le_of_sq_le_sq' hsq1 (mul_nonneg hcos.le (Real.sqrt_nonneg _))).2
    have hlt2 : Real.cos Ω * (√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) + R * Real.cos Ω) <
        Real.cos Ω * (-r₀) := mul_lt_mul_of_pos_left (by linarith only [hr0_hi]) hcos
    have hR_trig : R * Real.sin Ω ^ 2 + R * Real.cos Ω ^ 2 = R := by
      linear_combination R * htrig
    linarith only [hle1, hlt2, hR_trig]
  have hray_neg : Real.cot Ω * x + r₀ ≤ 0 := by
    have hm0 : 0 ≤ Real.cot Ω := by rw [Real.cot_eq_cos_div_sin]; exact div_nonneg hcos.le hsin.le
    have hx2 : x ≤ R * Real.sin Ω := by simpa [blpIntersectYB_def] using hx.2
    have h1 : Real.cot Ω * x + r₀ ≤ Real.cot Ω * (R * Real.sin Ω) + r₀ :=
      add_le_add_left (mul_le_mul_of_nonneg_left hx2 hm0) r₀
    have h2 : Real.cot Ω * (R * Real.sin Ω) = R * Real.cos Ω := by
      rw [Real.cot_eq_cos_div_sin]; field_simp [hsin.ne']
    linarith only [h1, h2, hr0_hi, Real.sqrt_nonneg (R_g ^ 2 - (R * Real.sin Ω) ^ 2)]
  have hquad_gt : R_g ^ 2 < x ^ 2 + (Real.cot Ω * x + r₀) ^ 2 := by
    set m := Real.cot Ω
    set y_B := blpIntersectYB R Ω
    have h1m : 1 + m ^ 2 = 1 / Real.sin Ω ^ 2 := by
      dsimp [m]; rw [Real.cot_eq_cos_div_sin]; field_simp [hsin.ne']; rw [Real.sin_sq_add_cos_sq]
    have hderiv_neg : (1 + m ^ 2) * (y_B + x) + 2 * m * r₀ ≤ 0 := by
      have hx2 : x ≤ R * Real.sin Ω := by simpa [y_B, blpIntersectYB_def] using hx.2
      have hyBx : y_B + x ≤ 2 * R * Real.sin Ω := by
        dsimp [y_B]; rw [blpIntersectYB_def]; linarith only [hx2]
      have hpos1m : 0 ≤ 1 + m ^ 2 := by positivity
      have hstep1 : (1 + m ^ 2) * (y_B + x) + 2 * m * r₀ ≤
          (1 + m ^ 2) * (2 * R * Real.sin Ω) + 2 * m * r₀ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hyBx hpos1m) _
      have hstep2 : (1 + m ^ 2) * (2 * R * Real.sin Ω) + 2 * m * r₀ =
          (2 / Real.sin Ω) * (R + r₀ * Real.cos Ω) := by
        rw [h1m]; dsimp [m]; rw [Real.cot_eq_cos_div_sin]; field_simp [hsin.ne']
      have hstep3 : (2 / Real.sin Ω) * (R + r₀ * Real.cos Ω) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hR_lt_rcos])
      linarith only [hstep1, hstep2, hstep3]
    have hsub_yB : 0 ≤ y_B - x := sub_nonneg.mpr hx.2
    have hpoly : (1 + m ^ 2) * y_B ^ 2 + 2 * m * r₀ * y_B + r₀ ^ 2 ≤
        (1 + m ^ 2) * x ^ 2 + 2 * m * r₀ * x + r₀ ^ 2 := by
      have hid : ((1 + m ^ 2) * x ^ 2 + 2 * m * r₀ * x + r₀ ^ 2) -
          ((1 + m ^ 2) * y_B ^ 2 + 2 * m * r₀ * y_B + r₀ ^ 2) =
          -(y_B - x) * ((1 + m ^ 2) * (y_B + x) + 2 * m * r₀) := by ring
      have hnn : 0 ≤ -(y_B - x) * ((1 + m ^ 2) * (y_B + x) + 2 * m * r₀) :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hsub_yB) hderiv_neg
      linarith only [hid, hnn]
    have hB_eq : (1 + m ^ 2) * y_B ^ 2 + 2 * m * r₀ * y_B + r₀ ^ 2 =
        (R * Real.sin Ω) ^ 2 + (R * Real.cos Ω + r₀) ^ 2 := by
      dsimp [m, y_B]; rw [blpIntersectYB_def, Real.cot_eq_cos_div_sin]
      field_simp [hsin.ne']; ring
    linarith only [hpoly, hB_eq, hB_gt]
  have hsq : R_g ^ 2 - x ^ 2 ≤ (-(Real.cot Ω * x + r₀)) ^ 2 := by
    rw [neg_sq]; linarith only [hquad_gt]
  have hrt_le : √(R_g ^ 2 - x ^ 2) ≤ -(Real.cot Ω * x + r₀) :=
    Real.sqrt_le_iff.mpr ⟨by linarith only [hray_neg], by linarith only [hsq]⟩
  linarith only [hrt_le]

/-- **Theorem 2, Case 6 (repaired)**: when $-(R_g + R) \le r_0 < -\sqrt{R_g^2 - (R\sin\Omega)^2}
- R\cos\Omega$ and $R\sin\Omega \le R_g\cos\Omega$ (with $0 < R \le R_g$ and $0 < \Omega <
\pi/2$), $y_A < 0$, the constant-density integral over $x \in [0, -y_A]$ carries an overall minus
sign, and the outer double integral over $x \in [-y_A, y_B]$ has limits $mx + r_0 \le y \le
+\sqrt{R^2 - x^2} + r_0$ added with $+$. -/
theorem blpSectorLengthIntegral_eq_case6_repaired {n_B : ℕ} {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g)
    (hR0 : 0 < R) (hRRg : R ≤ R_g) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hbeam : R * Real.sin Ω ≤ R_g * Real.cos Ω)
    (hr0_lo : -(R_g + R) ≤ r₀)
    (hr0_hi : r₀ < -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω) :
    blpSectorLengthIntegral n_B R_g r₀ R Ω =
      -((n_B : ℝ) / (2 * R_g)) *
          (R ^ 2 * Real.arcsin (blpIntersectYA R_g r₀ R / R) +
            blpIntersectYA R_g r₀ R * √(R ^ 2 - blpIntersectYA R_g r₀ R ^ 2) +
            R_g ^ 2 * Real.arcsin (blpIntersectYA R_g r₀ R / R_g) +
            blpIntersectYA R_g r₀ R * √(R_g ^ 2 - blpIntersectYA R_g r₀ R ^ 2) +
            2 * r₀ * blpIntersectYA R_g r₀ R) +
        (2 * (n_B : ℝ) / (Real.pi * R_g)) *
          ((∫ x in (0 : ℝ)..(-blpIntersectYA R_g r₀ R),
              ∫ y in (Real.cot Ω * x + r₀)..(-√(R_g ^ 2 - x ^ 2)),
                Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) +
            (∫ x in (-blpIntersectYA R_g r₀ R)..blpIntersectYB R Ω,
              ∫ y in (Real.cot Ω * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
                Real.arcsin (R_g / √(x ^ 2 + y ^ 2)))) := by
  set m := Real.cot Ω
  set y_A := blpIntersectYA R_g r₀ R
  set a := -y_A
  set y_B := blpIntersectYB R Ω
  obtain ⟨hr0_lt_negRg, ha_nn, haB, h2r0_rt, hray_le⟩ :=
    case6_bounds hRg hR0 hRRg hΩ0 hΩpi hbeam hr0_lo hr0_hi
  change 0 ≤ a at ha_nn
  change a ≤ y_B at haB
  change 2 * r₀ * √(R ^ 2 - a ^ 2) = R_g ^ 2 - R ^ 2 - r₀ ^ 2 at h2r0_rt
  have hr0_neg : r₀ < 0 := by linarith
  have hyBR : y_B ≤ R := yB_le_R hR0
  rw [blpSectorLengthIntegral_split_at n_B hRg a m y_B rfl rfl]
  have hpiece1 : ∫ x in (0 : ℝ)..a,
      ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), blpPlanarDensity n_B R_g x y =
      ((n_B : ℝ) / (2 * R_g)) *
        (∫ x in (0 : ℝ)..a, (√(R ^ 2 - x ^ 2) + r₀ - (-√(R_g ^ 2 - x ^ 2)))) +
      ((n_B : ℝ) / (Real.pi * R_g)) *
        ∫ x in (0 : ℝ)..a, ∫ y in (m * x + r₀)..(-√(R_g ^ 2 - x ^ 2)),
          Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
    have hneg_le_arc : ∀ x ∈ Set.Icc 0 a, -√(R_g ^ 2 - x ^ 2) ≤ √(R ^ 2 - x ^ 2) + r₀ :=
      fun x hx ↦ by
        have hxR2 : x ^ 2 ≤ R ^ 2 :=
          sq_le_sq' (by linarith [hx.1]) (hx.2.trans (haB.trans hyBR))
        have hrt_ge : √(R ^ 2 - a ^ 2) ≤ √(R ^ 2 - x ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
        have hdiff := arc_add_r0_sq_sub_Rg_sq (R_g := R_g) (r₀ := r₀) hxR2
        have hmul : 2 * r₀ * √(R ^ 2 - x ^ 2) ≤ 2 * r₀ * √(R ^ 2 - a ^ 2) :=
          mul_le_mul_of_nonpos_left hrt_ge (by linarith)
        have hsq : (-(√(R ^ 2 - x ^ 2) + r₀)) ^ 2 ≤ R_g ^ 2 - x ^ 2 := by
          rw [neg_sq]; linarith
        have hle := Real.le_sqrt_of_sq_le hsq
        rw [neg_add] at hle
        linarith
    rw [blpPlanarDensity_split_mid hRg (fun x : ℝ ↦ -√(R_g ^ 2 - x ^ 2))
        (by fun_prop) (by fun_prop) (by fun_prop),
      blpPlanarDensity_outer_integral_eq hRg ha_nn
        (fun x hx ↦ hray_le x ⟨hx.1, hx.2.trans haB⟩)
        (fun x hx y hy ↦ by
          have hs := Real.sq_sqrt
            (by nlinarith [hx.1, hx.2, haB, hyBR, hRRg] : 0 ≤ R_g ^ 2 - x ^ 2)
          have h1 : √(R_g ^ 2 - x ^ 2) ≤ -y := by linarith [hy.2]
          have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (R_g ^ 2 - x ^ 2)]) h1
          rw [neg_sq] at hsq
          linarith),
      blpPlanarDensity_inner_integral_eq hRg ha_nn hneg_le_arc
        (fun x hx y hy ↦ by
          have hs := Real.sq_sqrt
            (by nlinarith [hx.1, hx.2, haB, hyBR, hRRg] : 0 ≤ R_g ^ 2 - x ^ 2)
          have hrtR : √(R ^ 2 - x ^ 2) ≤ R :=
            Real.sqrt_le_iff.mpr ⟨hR0.le, by linarith [sq_nonneg x]⟩
          have hrt_le : √(R ^ 2 - x ^ 2) + r₀ ≤ √(R_g ^ 2 - x ^ 2) := by
            linarith [Real.sqrt_nonneg (R_g ^ 2 - x ^ 2)]
          have habs : |y| ≤ √(R_g ^ 2 - x ^ 2) := abs_le.mpr ⟨hy.1, hy.2.trans hrt_le⟩
          have hsq := sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
          linarith)]
    ring
  have hpiece2 : ∫ x in a..y_B,
      ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), blpPlanarDensity n_B R_g x y =
      ((n_B : ℝ) / (Real.pi * R_g)) *
        ∫ x in a..y_B, ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀),
          Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
    refine blpPlanarDensity_outer_integral_eq hRg haB
      (fun x hx ↦ by
        have hx2 : x ≤ R * Real.sin Ω := by simpa [y_B, blpIntersectYB_def] using hx.2
        linarith [sector_bot_le_top hΩ0 hΩpi (ha_nn.trans hx.1) hx2])
      (fun x hx y hy ↦ ?_)
    have hxR2 : x ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [ha_nn, hx.1]) (hx.2.trans hyBR)
    have hrt_le : √(R ^ 2 - x ^ 2) ≤ √(R ^ 2 - a ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [ha_nn, hx.1])
    have hdiff := arc_add_r0_sq_sub_Rg_sq (R_g := R_g) (r₀ := r₀) hxR2
    have hmul : 2 * r₀ * √(R ^ 2 - a ^ 2) ≤ 2 * r₀ * √(R ^ 2 - x ^ 2) :=
      mul_le_mul_of_nonpos_left hrt_le (by linarith)
    have hrtR : √(R ^ 2 - x ^ 2) ≤ R :=
      Real.sqrt_le_iff.mpr ⟨hR0.le, by linarith [sq_nonneg x]⟩
    have hneg : -(√(R ^ 2 - x ^ 2) + r₀) ≤ -y := by linarith [hy.2]
    have hsq : (√(R ^ 2 - x ^ 2) + r₀) ^ 2 ≤ y ^ 2 := by
      have hsq' := sq_le_sq' (by linarith) hneg
      rwa [neg_sq, neg_sq] at hsq'
    linarith
  have hl1 : ∫ x in (0 : ℝ)..a, (√(R ^ 2 - x ^ 2) + r₀ - (-√(R_g ^ 2 - x ^ 2))) =
      ∫ x in (0 : ℝ)..a, (1 * √(R_g ^ 2 - x ^ 2) + 1 * √(R ^ 2 - x ^ 2) + 0 * x + r₀) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hpiece1, hpiece2, hl1,
    integral_linear_comb_sqrt hRg.le hR0.le le_rfl ha_nn (haB.trans (hyBR.trans hRRg))
      (haB.trans hyBR)]
  simp only [zero_div, Real.arcsin_zero, mul_zero, zero_mul, add_zero, sub_zero, one_mul,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  dsimp only [a]
  rw [case6_algebra ((n_B : ℝ) / (2 * R_g)) ((n_B : ℝ) / (Real.pi * R_g)) y_A r₀ R_g R]
  ring

/-- Unified 6-regime theorem for `blpSectorLengthIntegral`: for all $r_0 \in \mathbb{R}$ (with
$0 < R \le R_g$, $0 < \Omega < \pi/2$, and $R\sin\Omega \le R_g\cos\Omega$),
`blpSectorLengthIntegral n_B R_g r₀ R Ω = blpSectorLengthClosedForm n_B R_g r₀ R Ω`. -/
theorem blpSectorLengthIntegral_eq_closedForm {n_B : ℕ} {R_g r₀ R Ω : ℝ} (hRg : 0 < R_g)
    (hR0 : 0 < R) (hRRg : R ≤ R_g) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hbeam : R * Real.sin Ω ≤ R_g * Real.cos Ω) :
    blpSectorLengthIntegral n_B R_g r₀ R Ω = blpSectorLengthClosedForm n_B R_g r₀ R Ω := by
  have hcos : R ≤ 2 * R_g * Real.cos Ω := by
    by_cases hsin : 1 / 2 ≤ Real.sin Ω
    · have h1 : R ≤ R * (2 * Real.sin Ω) := le_mul_of_one_le_right hR0.le (by linarith)
      linarith
    · push Not at hsin
      have hsin_pos : 0 < Real.sin Ω := Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])
      have hcos_pos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
      have htrig := Real.sin_sq_add_cos_sq Ω
      have hsin_sq : Real.sin Ω ^ 2 < (1 / 2) ^ 2 := by nlinarith only [hsin_pos, hsin]
      have hcos_gt : 1 / 2 < Real.cos Ω := by nlinarith only [hsin_sq, hcos_pos, htrig]
      nlinarith only [hRRg, hcos_gt, hR0]
  rw [blpSectorLengthClosedForm_def]; dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · exact blpSectorLengthIntegral_eq_case1 hRg hR0 hRRg hΩ0 hΩpi h1.1 h1.2 hcos
  · exact blpSectorLengthIntegral_eq_case2_repaired hRg hR0 hRRg hΩ0 hΩpi h2.1 h2.2
  · exact blpSectorLengthIntegral_eq_case3 hRg hR0 hRRg hΩ0 hΩpi h3.1 h3.2
  · exact blpSectorLengthIntegral_eq_case4 hRg hR0 hΩ0 hΩpi h4
  · exact blpSectorLengthIntegral_eq_case5_repaired hRg hR0 hRRg hΩ0 hΩpi h5.1 h5.2
  · rw [not_or, not_lt, not_lt] at h4
    have hr0_lo : -(R_g + R) ≤ r₀ := by linarith [h4.2]
    have hr0_le_Rg : r₀ ≤ R_g := by linarith [h4.1]
    have hr0_lt_negRg : r₀ < -R_g := by
      by_contra! hge
      by_cases hle1 : r₀ ≤ R_g - R
      · exact h1 ⟨hge, hle1⟩
      · push Not at hle1
        by_cases hle2 : r₀ ≤ √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω
        · exact h2 ⟨hle1, hle2⟩
        · push Not at hle2; exact h3 ⟨hle2, hr0_le_Rg⟩
    have hr0_hi : r₀ < -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω := by
      by_contra! hge; exact h5 ⟨hge, hr0_lt_negRg⟩
    exact blpSectorLengthIntegral_eq_case6_repaired hRg hR0 hRRg hΩ0 hΩpi hbeam hr0_lo hr0_hi

end RadarSectorCases256

section LiteralErrataWitnesses

private lemma intervalIntegrable_arcsin_radial (R_g x u v : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) volume u v := by
  have hmeas : Measurable (fun y : ℝ ↦ Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) :=
    Real.continuous_arcsin.measurable.comp (measurable_const.div (by fun_prop))
  have hint : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (fun y : ℝ ↦ Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) volume a b := by
    intro a b hab
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (integrableOn_const (C := Real.pi / 2)
      (hs := measure_Icc_lt_top.ne)).mono' hmeas.aestronglyMeasurable ?_
    refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  rcases le_total u v with huv | hvu
  · exact hint u v huv
  · exact (hint v u hvu).symm

private lemma intervalIntegrable_arcsin_radial_iterated (R_g a b : ℝ) (hab : a ≤ b)
    {c d : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d)
    (hcd : ∀ x ∈ Set.Icc a b, c x ≤ d x) :
    IntervalIntegrable
      (fun x : ℝ ↦ ∫ y in c x..d x, Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) volume a b := by
  obtain ⟨M₁, hM₁⟩ := ((isCompact_Icc (a := a) (b := b)).image hc).bddBelow
  obtain ⟨M₂, hM₂⟩ := ((isCompact_Icc (a := a) (b := b)).image hd).bddAbove
  let F : ℝ × ℝ → ℝ := fun p ↦
    if p.1 ∈ Set.Icc a b ∧ c p.1 < p.2 ∧ p.2 ≤ d p.1 then
      Real.arcsin (R_g / √(p.1 ^ 2 + p.2 ^ 2)) else 0
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ c p.1 < p.2 ∧ p.2 ≤ d p.1} :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_lt (hc.measurable.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hd.measurable.comp measurable_fst)))
  have hF_meas : Measurable F :=
    Measurable.ite hS
      (Real.continuous_arcsin.measurable.comp (measurable_const.div (by fun_prop)))
      measurable_const
  let box : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc M₁ M₂
  have hbox_int : Integrable (box.indicator fun _ : ℝ × ℝ ↦ Real.pi / 2)
      (volume.prod volume) :=
    (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
  have hF_int : Integrable F (volume.prod volume) := by
    refine hbox_int.mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p.1 ∈ Set.Icc a b ∧ c p.1 < p.2 ∧ p.2 ≤ d p.1
    · have hp_box : p ∈ box :=
        ⟨hp.1, (hM₁ (Set.mem_image_of_mem c hp.1)).trans hp.2.1.le,
          hp.2.2.trans (hM₂ (Set.mem_image_of_mem d hp.1))⟩
      rw [Set.indicator_of_mem hp_box]
      simp only [F, hp, and_self, ↓reduceIte, Real.norm_eq_abs]
      exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    · have h0 : 0 ≤ box.indicator (fun _ : ℝ × ℝ ↦ Real.pi / 2) p :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity) p
      simp only [F, hp, ↓reduceIte, norm_zero]
      exact h0
  have hint_left : IntegrableOn (fun x : ℝ ↦ ∫ y : ℝ, F (x, y)) (Set.Icc a b) :=
    hF_int.integral_prod_left.integrableOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine hint_left.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
  rw [intervalIntegral.integral_of_le (hcd x hx),
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [F, Set.indicator_apply, Set.mem_Ioc, hx, true_and]

private lemma arcsin_radial_iterated_mono {R_g a b : ℝ} (hRg : 0 ≤ R_g) (hab : a ≤ b)
    {c₁ d₁ c₂ d₂ : ℝ → ℝ} (hc₁ : Continuous c₁) (hd₁ : Continuous d₁)
    (hc₂ : Continuous c₂) (hd₂ : Continuous d₂)
    (hsub : ∀ x ∈ Set.Icc a b, c₂ x ≤ c₁ x ∧ c₁ x ≤ d₁ x ∧ d₁ x ≤ d₂ x) :
    ∫ x in a..b, ∫ y in c₁ x..d₁ x, Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) ≤
      ∫ x in a..b, ∫ y in c₂ x..d₂ x, Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
  refine intervalIntegral.integral_mono_on hab
    (intervalIntegrable_arcsin_radial_iterated R_g a b hab hc₁ hd₁
      (fun x hx ↦ (hsub x hx).2.1))
    (intervalIntegrable_arcsin_radial_iterated R_g a b hab hc₂ hd₂
      (fun x hx ↦ (hsub x hx).1.trans ((hsub x hx).2.1.trans (hsub x hx).2.2)))
    (fun x hx ↦ ?_)
  obtain ⟨h21, h11, h12⟩ := hsub x hx
  have hi1 := intervalIntegrable_arcsin_radial R_g x (c₂ x) (c₁ x)
  have hi2 := intervalIntegrable_arcsin_radial R_g x (c₁ x) (d₁ x)
  have hi3 := intervalIntegrable_arcsin_radial R_g x (d₁ x) (d₂ x)
  have hsplit : ∫ y in c₂ x..d₂ x, Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) =
      (∫ y in c₂ x..c₁ x, Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) +
        ((∫ y in c₁ x..d₁ x, Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) +
          (∫ y in d₁ x..d₂ x, Real.arcsin (R_g / √(x ^ 2 + y ^ 2)))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi2 hi3,
      intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3)]
  have hL : 0 ≤ ∫ y in c₂ x..c₁ x, Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) :=
    intervalIntegral.integral_nonneg h21 fun _ _ ↦ Real.arcsin_nonneg.mpr (by positivity)
  have hR : 0 ≤ ∫ y in d₁ x..d₂ x, Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) :=
    intervalIntegral.integral_nonneg h12 fun _ _ ↦ Real.arcsin_nonneg.mpr (by positivity)
  linarith

/-- Literal Case 2 closed-form expression as printed in `arXiv:2412.00441v1`, Eq. (5)
(`\label{eq:len_blcp}`, `main.tex:422-423`). -/
noncomputable def paperBlpSectorCase2 (n_B : ℕ) (R_g r₀ R Ω : ℝ) : ℝ :=
  let m := Real.cot Ω
  let y_A := blpIntersectYA R_g r₀ R
  let y_B := blpIntersectYB R Ω
  (n_B : ℝ) / (2 * R_g) *
      (R ^ 2 * Real.arcsin (y_B / R) + y_B * √(R ^ 2 - y_B ^ 2) +
        R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
        R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) -
        2 * r₀ * y_A - m * y_A ^ 2) +
    (2 * (n_B : ℝ) / (Real.pi * R_g)) *
      ∫ x in (0 : ℝ)..y_A, ∫ y in √(R ^ 2 - x ^ 2)..(√(R_g ^ 2 - x ^ 2) + r₀),
        Real.arcsin (R_g / √(x ^ 2 + y ^ 2))

/-- Unfolding formula for `paperBlpSectorCase2`. -/
lemma paperBlpSectorCase2_def (n_B : ℕ) (R_g r₀ R Ω : ℝ) :
    paperBlpSectorCase2 n_B R_g r₀ R Ω =
      let m := Real.cot Ω
      let y_A := blpIntersectYA R_g r₀ R
      let y_B := blpIntersectYB R Ω
      (n_B : ℝ) / (2 * R_g) *
          (R ^ 2 * Real.arcsin (y_B / R) + y_B * √(R ^ 2 - y_B ^ 2) +
            R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
            R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) -
            2 * r₀ * y_A - m * y_A ^ 2) +
        (2 * (n_B : ℝ) / (Real.pi * R_g)) *
          ∫ x in (0 : ℝ)..y_A, ∫ y in √(R ^ 2 - x ^ 2)..(√(R_g ^ 2 - x ^ 2) + r₀),
            Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := (rfl)

/-- Uniform Case 2 literal discrepancy: for every $n_{\mathrm{B}} > 0$ and valid Case 2 parameters
($0 < R \le R_g$, $0 < \Omega < \pi/2$, $R_g - R < r_0 \le \sqrt{R_g^2 - (R\sin\Omega)^2} -
R\cos\Omega$), the true integral `blpSectorLengthIntegral` is strictly smaller than the literal
printed expression `paperBlpSectorCase2` (`main.tex:422-423`). -/
theorem blpCase2_literal_discrepancy {n_B : ℕ} (hnB : 0 < n_B) {R_g r₀ R Ω : ℝ}
    (hRg : 0 < R_g) (hR0 : 0 < R) (hRRg : R ≤ R_g) (hΩ0 : 0 < Ω) (hΩpi : Ω < Real.pi / 2)
    (hr0_lo : R_g - R < r₀)
    (hr0_hi : r₀ ≤ √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω) :
    blpSectorLengthIntegral n_B R_g r₀ R Ω < paperBlpSectorCase2 n_B R_g r₀ R Ω := by
  set y_A := blpIntersectYA R_g r₀ R
  set y_B := blpIntersectYB R Ω
  have hcos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩpi⟩
  have hsin : 0 < Real.sin Ω := Real.sin_pos_of_pos_of_lt_pi hΩ0 (by linarith [Real.pi_pos])
  have hm0 : 0 ≤ Real.cot Ω := by rw [Real.cot_eq_cos_div_sin]; exact div_nonneg hcos.le hsin.le
  have hr0_pos : 0 < r₀ := by linarith only [hRg, hRRg, hr0_lo]
  have htrig : Real.sin Ω ^ 2 + Real.cos Ω ^ 2 = 1 := Real.sin_sq_add_cos_sq Ω
  have hsum : (R * Real.sin Ω) ^ 2 + (R * Real.cos Ω) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * htrig
  have hRRg2 : R ^ 2 ≤ R_g ^ 2 := sq_le_sq' (by linarith only [hR0, hRg, hRRg]) hRRg
  have hsub_nn : 0 ≤ R_g ^ 2 - (R * Real.sin Ω) ^ 2 := by
    nlinarith only [hRRg2, hsum, sq_nonneg (R * Real.cos Ω)]
  have hr0_lt : r₀ < R_g + R := by
    have h1 : √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) ≤ R_g :=
      Real.sqrt_le_iff.mpr ⟨hRg.le, by linarith only [sq_nonneg (R * Real.sin Ω)]⟩
    linarith only [h1, hr0_hi, mul_pos hR0 hcos, hR0]
  have hdisc_pos : 0 < 4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2 := by
    have hfac : 4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2 =
        ((R_g + R) ^ 2 - r₀ ^ 2) * (r₀ ^ 2 - (R_g - R) ^ 2) := by ring
    have h1 : r₀ ^ 2 < (R_g + R) ^ 2 :=
      sq_lt_sq' (by linarith only [hr0_pos, hRg, hR0]) hr0_lt
    have h2 : (R_g - R) ^ 2 < r₀ ^ 2 :=
      sq_lt_sq' (by linarith only [hRRg, hr0_lo]) hr0_lo
    nlinarith only [hfac, h1, h2]
  have hyA_pos : 0 < y_A := by
    dsimp [y_A]; rw [blpIntersectYA_def]
    exact div_pos (Real.sqrt_pos.mpr hdisc_pos) (by linarith only [hr0_pos])
  have hB_le : y_B ^ 2 + (R * Real.cos Ω + r₀) ^ 2 ≤ R_g ^ 2 := by
    dsimp [y_B]; rw [blpIntersectYB_def]
    have hRc_nn : 0 ≤ R * Real.cos Ω := (mul_pos hR0 hcos).le
    have hsq : (r₀ + R * Real.cos Ω) ^ 2 ≤ R_g ^ 2 - (R * Real.sin Ω) ^ 2 := by
      rw [← Real.sq_sqrt hsub_nn]
      exact sq_le_sq'
        (by linarith only [hr0_pos, hRc_nn, Real.sqrt_nonneg (R_g ^ 2 - (R * Real.sin Ω) ^ 2)])
        (by linarith only [hr0_hi])
    linarith only [hsq]
  obtain ⟨hyAB, hR_eq⟩ := yA_abs_le_yB hR0 hΩ0 hΩpi hr0_pos.le
    (sq_lt_sq' (by linarith only [hRRg, hr0_lo]) hr0_lo)
    (sq_le_sq' (by linarith only [hr0_pos, hRg, hR0]) hr0_lt.le) hB_le hr0_pos.ne'
  rw [abs_of_pos hyA_pos] at hyAB
  change y_A ≤ y_B at hyAB
  have hsin_lt : Real.sin Ω < 1 := by
    by_contra! hge
    have hsq1 : 1 ≤ Real.sin Ω ^ 2 := by nlinarith only [hge]
    have hcos_sq : Real.cos Ω ^ 2 ≤ 0 := by linarith only [htrig, hsq1]
    nlinarith only [hcos_sq, sq_pos_of_pos hcos]
  have hyB_lt : y_B < R := by
    dsimp [y_B]; rw [blpIntersectYB_def]; nlinarith only [hR0, hsin_lt]
  have hyA_lt : y_A < R := hyAB.trans_lt hyB_lt
  have h2r0_rt : 2 * r₀ * √(R ^ 2 - y_A ^ 2) = R_g ^ 2 - R ^ 2 - r₀ ^ 2 := by
    have hsq : (2 * r₀ * √(R ^ 2 - y_A ^ 2)) ^ 2 = (R_g ^ 2 - R ^ 2 - r₀ ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith only [hyA_pos, hyA_lt])]; linarith only [hR_eq]
    have hr0_sq_lt : r₀ ^ 2 + R ^ 2 < R_g ^ 2 := by
      have hyB_eq : y_B ^ 2 = (R * Real.sin Ω) ^ 2 := by dsimp [y_B]; rw [blpIntersectYB_def]
      have h2prod : 0 < 2 * (R * Real.cos Ω) * r₀ :=
        mul_pos (mul_pos (by norm_num) (mul_pos hR0 hcos)) hr0_pos
      nlinarith only [hyB_eq, hB_le, hsum, h2prod]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (fun h ↦ ?_)
    have hnn : 0 ≤ 2 * r₀ * √(R ^ 2 - y_A ^ 2) :=
      mul_nonneg (by linarith only [hr0_pos]) (Real.sqrt_nonneg _)
    linarith only [h, hnn, hr0_sq_lt]
  have hI_le :
      ∫ x in (0 : ℝ)..y_A, ∫ y in √(R_g ^ 2 - x ^ 2)..(√(R ^ 2 - x ^ 2) + r₀),
        Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) ≤
      ∫ x in (0 : ℝ)..y_A, ∫ y in √(R ^ 2 - x ^ 2)..(√(R_g ^ 2 - x ^ 2) + r₀),
        Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
    refine arcsin_radial_iterated_mono hRg.le hyA_pos.le (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun x hx ↦ ?_)
    have h1 : √(R ^ 2 - x ^ 2) ≤ √(R_g ^ 2 - x ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith only [hRRg2])
    have h2 : √(R_g ^ 2 - x ^ 2) ≤ √(R ^ 2 - x ^ 2) + r₀ := by
      have hxR2 : x ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith only [hx.1, hR0]) (hx.2.trans hyA_lt.le)
      have hxyA : x ^ 2 ≤ y_A ^ 2 := sq_le_sq' (by linarith only [hx.1, hyA_pos]) hx.2
      have hrt_ge : √(R ^ 2 - y_A ^ 2) ≤ √(R ^ 2 - x ^ 2) :=
        Real.sqrt_le_sqrt (by linarith only [hxyA])
      have hdiff := arc_add_r0_sq_sub_Rg_sq (R_g := R_g) (r₀ := r₀) hxR2
      have hmul : 2 * r₀ * √(R ^ 2 - y_A ^ 2) ≤ 2 * r₀ * √(R ^ 2 - x ^ 2) :=
        mul_le_mul_of_nonneg_left hrt_ge (by linarith only [hr0_pos])
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hdiff, h2r0_rt, hmul]⟩
    exact ⟨h1, h2, by linarith only [h1]⟩
  have harc_nn : 0 ≤ R ^ 2 * Real.arcsin (y_A / R) :=
    mul_nonneg (sq_nonneg R) (Real.arcsin_nonneg.mpr (div_nonneg hyA_pos.le hR0.le))
  have hyA_rt_pos : 0 < y_A * √(R ^ 2 - y_A ^ 2) :=
    mul_pos hyA_pos (Real.sqrt_pos.mpr (by nlinarith only [hyA_pos, hyA_lt]))
  have hm_diff : Real.cot Ω * y_A ^ 2 ≤ Real.cot Ω * y_B ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith only [hyA_pos, hyAB]) hyAB) hm0
  have hcin : 0 < (n_B : ℝ) / (2 * R_g) := by positivity
  have hcout : 0 ≤ 2 * (n_B : ℝ) / (Real.pi * R_g) := by positivity
  rw [blpSectorLengthIntegral_eq_case2_repaired hRg hR0 hRRg hΩ0 hΩpi hr0_lo hr0_hi,
    paperBlpSectorCase2_def]
  dsimp only
  have hmain_lt : (n_B : ℝ) / (2 * R_g) *
      (R ^ 2 * Real.arcsin (y_B / R) + y_B * √(R ^ 2 - y_B ^ 2) - Real.cot Ω * y_B ^ 2 -
        R ^ 2 * Real.arcsin (y_A / R) - y_A * √(R ^ 2 - y_A ^ 2) +
        R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) - 2 * r₀ * y_A) <
      (n_B : ℝ) / (2 * R_g) *
      (R ^ 2 * Real.arcsin (y_B / R) + y_B * √(R ^ 2 - y_B ^ 2) +
        R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
        R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) -
        2 * r₀ * y_A - Real.cot Ω * y_A ^ 2) :=
    mul_lt_mul_of_pos_left (by linarith only [harc_nn, hyA_rt_pos, hm_diff]) hcin
  have hI_mul := mul_le_mul_of_nonneg_left hI_le hcout
  exact add_lt_add_of_lt_of_le hmain_lt hI_mul

/-- Concrete Case 2 counterexample witness at $(n_{\mathrm{B}}, R_g, R, \Omega, r_0) =
(1, 5, 4, \pi/4, 6/5)$. -/
theorem blpCase2_literal_discrepancy_witness :
    let n_B : ℕ := 1
    let R_g : ℝ := 5
    let R : ℝ := 4
    let Ω : ℝ := Real.pi / 4
    let r₀ : ℝ := 6 / 5
    0 < n_B ∧ 0 < R ∧ R ≤ R_g ∧ 0 < Ω ∧ Ω < Real.pi / 2 ∧
      R_g - R < r₀ ∧ r₀ ≤ √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω ∧
      blpSectorLengthIntegral n_B R_g r₀ R Ω < paperBlpSectorCase2 n_B R_g r₀ R Ω := by
  intro n_B R_g R Ω r₀
  have hnB : 0 < n_B := by dsimp [n_B]; omega
  have hRg : (0 : ℝ) < R_g := by dsimp [R_g]; norm_num
  have hR0 : (0 : ℝ) < R := by dsimp [R]; norm_num
  have hRRg : R ≤ R_g := by dsimp [R, R_g]; norm_num
  have hΩ0 : 0 < Ω := by dsimp [Ω]; positivity
  have hΩpi : Ω < Real.pi / 2 := by dsimp [Ω]; linarith [Real.pi_pos]
  have hr0_lo : R_g - R < r₀ := by dsimp [R_g, R, r₀]; norm_num
  have hsin4 : Real.sin Ω = √2 / 2 := Real.sin_pi_div_four
  have hcos4 : Real.cos Ω = √2 / 2 := Real.cos_pi_div_four
  have hrt2_2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0_hi : r₀ ≤ √(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω := by
    dsimp [R_g, R, r₀]; rw [hsin4, hcos4]
    have h1 : (5 : ℝ) ^ 2 - (4 * (√2 / 2)) ^ 2 = 17 := by
      rw [mul_pow, div_pow, hrt2_2]; norm_num
    rw [h1]
    have hlt2 : 4 * (√2 / 2) = 2 * √2 := by ring
    rw [hlt2]
    have h17 : (41 / 10 : ℝ) < √17 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : 2 * √(2 : ℝ) < 57 / 20 := by
      nlinarith [sq_nonneg (√(2 : ℝ)), hrt2_2]
    linarith
  exact ⟨hnB, hR0, hRRg, hΩ0, hΩpi, hr0_lo, hr0_hi,
    blpCase2_literal_discrepancy hnB hRg hR0 hRRg hΩ0 hΩpi hr0_lo hr0_hi⟩

/-- Witness showing that for $(R_g, R, \Omega, r_0) = (2, 1, \pi/4, -5/2)$ in Case 5,
the $+$ root `blpIntersectYCPlus` (`main.tex:535`) strictly exceeds $y_B = R\sin\Omega$. -/
theorem blpCase5_literal_yCPlus_outside_sector :
    let R_g : ℝ := 2
    let R : ℝ := 1
    let Ω : ℝ := Real.pi / 4
    let r₀ : ℝ := -5 / 2
    0 < R ∧ R ≤ R_g ∧ 0 < Ω ∧ Ω < Real.pi / 2 ∧
      -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω ≤ r₀ ∧ r₀ < -R_g ∧
      blpIntersectYB R Ω < blpIntersectYCPlus R_g r₀ (Real.cot Ω) := by
  intro R_g R Ω r₀
  have hR0 : (0 : ℝ) < R := by dsimp [R]; norm_num
  have hRRg : R ≤ R_g := by dsimp [R, R_g]; norm_num
  have hΩ0 : 0 < Ω := by dsimp [Ω]; positivity
  have hΩpi : Ω < Real.pi / 2 := by dsimp [Ω]; linarith [Real.pi_pos]
  have hsin4 : Real.sin Ω = √2 / 2 := Real.sin_pi_div_four
  have hcos4 : Real.cos Ω = √2 / 2 := Real.cos_pi_div_four
  have hcot4 : Real.cot Ω = 1 := by
    rw [Real.cot_eq_cos_div_sin, hsin4, hcos4, div_self (by positivity)]
  have hrt2_2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0_lo : -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω ≤ r₀ := by
    dsimp [R_g, R, r₀]; rw [hsin4, hcos4]
    have h1 : (2 : ℝ) ^ 2 - (1 * (√2 / 2)) ^ 2 = 7 / 2 := by
      rw [one_mul, div_pow, hrt2_2]; norm_num
    rw [h1]
    have hsq : (5 / 2 : ℝ) ^ 2 < (√(7 / 2 : ℝ) + 1 * (√2 / 2)) ^ 2 := by
      have h7 : √(7 / 2 : ℝ) ^ 2 = 7 / 2 := Real.sq_sqrt (by norm_num)
      have h14 : √(7 / 2 : ℝ) * (√2 / 2) = √7 / 2 := by
        have hm : √(7 / 2 : ℝ) * √2 = √7 := by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num
        linarith
      have h7gt : (9 / 4 : ℝ) < √7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith [hrt2_2]
    have hpos : 0 ≤ √(7 / 2 : ℝ) + 1 * (√2 / 2) := by positivity
    linarith [lt_of_pow_lt_pow_left₀ 2 hpos hsq]
  have hr0_hi : r₀ < -R_g := by dsimp [r₀, R_g]; norm_num
  have hyB_lt : blpIntersectYB R Ω < blpIntersectYCPlus R_g r₀ (Real.cot Ω) := by
    rw [blpIntersectYB_def, blpIntersectYCPlus_def, hcot4]
    dsimp [R_g, R, r₀]; rw [hsin4]
    have hrt_nn : 0 ≤ √(2 ^ 2 * (1 + 1 ^ 2) - (-5 / 2 : ℝ) ^ 2) := Real.sqrt_nonneg _
    have h2lt : √2 / 2 < 1 := by nlinarith [hrt2_2]
    nlinarith
  exact ⟨hR0, hRRg, hΩ0, hΩpi, hr0_lo, hr0_hi, hyB_lt⟩

/-- Witness showing that at $(R_g, R, \Omega, r_0) = (2, 1, \pi/4, -5/2)$ in Case 5,
the literal Eq. (5) (`main.tex:428-429`) inner integral limits $\sqrt{R_g^2 - x^2}$ and
$m x + r_0$ are strictly crossed ($m x + r_0 < -\sqrt{R_g^2 - x^2} \le \sqrt{R_g^2 - x^2}$) over
$[0, y_{C,-}]$, with $0 < y_{C,-}$. -/
theorem blpCase5_literal_reversed_inner_bounds :
    let R_g : ℝ := 2
    let Ω : ℝ := Real.pi / 4
    let r₀ : ℝ := -5 / 2
    let m : ℝ := Real.cot Ω
    let y_C : ℝ := blpIntersectYCMinus R_g r₀ m
    0 < y_C ∧ ∀ x ∈ Set.Icc 0 y_C,
      m * x + r₀ ≤ -√(R_g ^ 2 - x ^ 2) ∧ m * x + r₀ < √(R_g ^ 2 - x ^ 2) := by
  intro R_g Ω r₀ m y_C
  let R : ℝ := 1
  have h5 := blpCase5_literal_yCPlus_outside_sector
  dsimp only at h5
  obtain ⟨hR0, hRRg, hΩ0, hΩpi, hr0_lo, hr0_hi, _⟩ := h5
  obtain ⟨hyC0, hyCB, hout_C, _⟩ :=
    yCMinus_properties (by norm_num) hR0 hRRg hΩ0 hΩpi hr0_lo hr0_hi
  have hyC_pos : 0 < y_C := by
    have hcot4 : m = 1 := by
      dsimp [m]; rw [Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four,
        div_self (by positivity)]
    dsimp [y_C]; rw [blpIntersectYCMinus_def, hcot4]
    dsimp [R_g, r₀]
    have hsq : (2 ^ 2 * (1 + 1 ^ 2) - (-5 / 2 : ℝ) ^ 2) < (5 / 2 : ℝ) ^ 2 := by norm_num
    have hrt : √(2 ^ 2 * (1 + 1 ^ 2) - (-5 / 2 : ℝ) ^ 2) < 5 / 2 :=
      Real.sqrt_lt' (by norm_num) |>.mpr hsq
    linarith
  have hout_le : ∀ x ∈ Set.Icc 0 y_C, m * x + r₀ ≤ -√(R_g ^ 2 - x ^ 2) := fun x hx ↦
    (hout_C x hx).2
  refine ⟨hyC_pos, fun x hx ↦ ⟨hout_le x hx, ?_⟩⟩
  have hx_le : x ≤ blpIntersectYB R Ω := hx.2.trans hyCB
  have hxR : x ≤ R := hx_le.trans (yB_le_R hR0)
  have hxRg2 : x ^ 2 < R_g ^ 2 := by
    have h1 : x ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hx.1]) hxR
    dsimp [R, R_g] at h1 ⊢; linarith
  have hrt_pos : 0 < √(R_g ^ 2 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  linarith [hout_le x hx]

/-- Witness showing that for wide-beam parameters $(R_g, R, \Omega, r_0) = (10, 9, \pi/3, -11)$
violating the narrow-beam condition ($R_g\cos\Omega < R\sin\Omega$), the sector ray
$y = \cot\Omega \cdot x + r_0$ re-enters the generating disk interior $x^2 + y^2 < R_g^2$ at
$x = 5 \in [0, -y_A]$. -/
theorem blpCase6_wide_beam_reentry_witness :
    let R_g : ℝ := 10
    let R : ℝ := 9
    let Ω : ℝ := Real.pi / 3
    let r₀ : ℝ := -11
    let x : ℝ := 5
    0 < R ∧ R ≤ R_g ∧ 0 < Ω ∧ Ω < Real.pi / 2 ∧
      -(R_g + R) ≤ r₀ ∧ r₀ < -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω ∧
      R_g * Real.cos Ω < R * Real.sin Ω ∧
      0 ≤ x ∧ x ≤ -blpIntersectYA R_g r₀ R ∧
      x ^ 2 + (Real.cot Ω * x + r₀) ^ 2 < R_g ^ 2 := by
  intro R_g R Ω r₀ x
  have hR0 : (0 : ℝ) < R := by dsimp [R]; norm_num
  have hRRg : R ≤ R_g := by dsimp [R, R_g]; norm_num
  have hΩ0 : 0 < Ω := by dsimp [Ω]; positivity
  have hΩpi : Ω < Real.pi / 2 := by dsimp [Ω]; linarith [Real.pi_pos]
  have hr0_lo : -(R_g + R) ≤ r₀ := by dsimp [R_g, R, r₀]; norm_num
  have hsin3 : Real.sin Ω = √3 / 2 := Real.sin_pi_div_three
  have hcos3 : Real.cos Ω = 1 / 2 := Real.cos_pi_div_three
  have hrt3_2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0_hi : r₀ < -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω := by
    dsimp [R_g, R, r₀]; rw [hsin3, hcos3]
    have h1 : (10 : ℝ) ^ 2 - (9 * (√3 / 2)) ^ 2 = 157 / 4 := by
      rw [mul_pow, div_pow, hrt3_2]; norm_num
    rw [h1]
    have hrt : √(157 / 4 : ℝ) < 13 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hbeam_fail : R_g * Real.cos Ω < R * Real.sin Ω := by
    dsimp [R_g, R]; rw [hcos3, hsin3]
    have hlt : (10 : ℝ) < 9 * √3 := by
      have hsq : (10 : ℝ) ^ 2 < (9 * √3) ^ 2 := by rw [mul_pow, hrt3_2]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    linarith
  have hxA : x ≤ -blpIntersectYA R_g r₀ R := by
    rw [blpIntersectYA_def]; dsimp [x, R_g, R, r₀]
    have hdisc_eq : 4 * (10 : ℝ) ^ 2 * (-11 : ℝ) ^ 2 -
        ((10 : ℝ) ^ 2 + (-11 : ℝ) ^ 2 - (9 : ℝ) ^ 2) ^ 2 = 28800 := by norm_num
    rw [hdisc_eq]
    have h1 : (110 : ℝ) ^ 2 ≤ 28800 := by norm_num
    have h2 : (110 : ℝ) ≤ √28800 := Real.le_sqrt_of_sq_le h1
    have hsimp : -(√28800 / (2 * (-11 : ℝ))) = √28800 / 22 := by ring
    rw [hsimp, le_div_iff₀ (by norm_num)]
    linarith
  have hreenter : x ^ 2 + (Real.cot Ω * x + r₀) ^ 2 < R_g ^ 2 := by
    have hcot3 : Real.cot Ω = 1 / √3 := by
      rw [Real.cot_eq_cos_div_sin, hcos3, hsin3]; ring
    rw [hcot3]; dsimp [x, R_g, r₀]
    have hinv_sq : (1 / √(3 : ℝ)) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hrt3_2]
    have hinv : (1 / √(3 : ℝ) * 5 + -11) ^ 2 = 25 / 3 - 110 / √3 + 121 := by
      calc (1 / √(3 : ℝ) * 5 + -11) ^ 2
          = 25 * (1 / √3) ^ 2 - 110 * (1 / √3) + 121 := by ring
        _ = 25 / 3 - 110 / √3 + 121 := by rw [hinv_sq]; ring
    have hgt : (63 : ℝ) < 110 / √3 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (63 * √(3 : ℝ)) ^ 2 < (110 : ℝ) ^ 2 := by rw [mul_pow, hrt3_2]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    linarith
  exact ⟨hR0, hRRg, hΩ0, hΩpi, hr0_lo, hr0_hi, hbeam_fail, by dsimp [x]; norm_num, hxA, hreenter⟩

/-- Literal Case 6 closed-form expression as printed in `arXiv:2412.00441v1`, Eq. (5)
(`\label{eq:len_blcp}`, `main.tex:430-432`). -/
noncomputable def paperBlpSectorCase6 (n_B : ℕ) (R_g r₀ R Ω : ℝ) : ℝ :=
  let m := Real.cot Ω
  let y_A := blpIntersectYA R_g r₀ R
  let y_B := blpIntersectYB R Ω
  (n_B : ℝ) / (2 * R_g) *
      (R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
        R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) + 2 * r₀ * y_A) -
    (2 * (n_B : ℝ) / (Real.pi * R_g)) *
      ((∫ x in (0 : ℝ)..(-y_A), ∫ y in (-√(R_g ^ 2 - x ^ 2))..(m * x + r₀),
          Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) +
        (∫ x in (-y_A)..y_B, ∫ y in (-√(R ^ 2 - x ^ 2) + r₀)..(m * x + r₀),
          Real.arcsin (R_g / √(x ^ 2 + y ^ 2))))

/-- Unfolding formula for `paperBlpSectorCase6`. -/
lemma paperBlpSectorCase6_def (n_B : ℕ) (R_g r₀ R Ω : ℝ) :
    paperBlpSectorCase6 n_B R_g r₀ R Ω =
      let m := Real.cot Ω
      let y_A := blpIntersectYA R_g r₀ R
      let y_B := blpIntersectYB R Ω
      (n_B : ℝ) / (2 * R_g) *
          (R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
            R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) + 2 * r₀ * y_A) -
        (2 * (n_B : ℝ) / (Real.pi * R_g)) *
          ((∫ x in (0 : ℝ)..(-y_A), ∫ y in (-√(R_g ^ 2 - x ^ 2))..(m * x + r₀),
              Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) +
            (∫ x in (-y_A)..y_B, ∫ y in (-√(R ^ 2 - x ^ 2) + r₀)..(m * x + r₀),
              Real.arcsin (R_g / √(x ^ 2 + y ^ 2)))) := (rfl)

/-- Witness of the literal Case 6 discrepancies (`main.tex:430-432`) at
$(n_{\mathrm{B}}, R_g, R, \Omega, r_0) = (1, 2, 1, \pi/6, -29/10)$: all Case 6 and narrow-beam
hypotheses hold, the literal constant-density bracket with $+$ sign is strictly negative, the
literal second outer integral uses reversed vertical sign $-\sqrt{R^2 - x^2} + r_0 \le m x + r_0$
with overall minus sign, and `paperBlpSectorCase6 < blpSectorLengthIntegral`. -/
theorem blpCase6_literal_discrepancy :
    let n_B : ℕ := 1
    let R_g : ℝ := 2
    let R : ℝ := 1
    let Ω : ℝ := Real.pi / 6
    let r₀ : ℝ := -29 / 10
    let y_A := blpIntersectYA R_g r₀ R
    let m := Real.cot Ω
    0 < R ∧ R ≤ R_g ∧ 0 < Ω ∧ Ω < Real.pi / 2 ∧ R * Real.sin Ω ≤ R_g * Real.cos Ω ∧
      -(R_g + R) ≤ r₀ ∧ r₀ < -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω ∧
      (n_B : ℝ) / (2 * R_g) *
        (R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
          R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) + 2 * r₀ * y_A) < 0 ∧
      (∫ x in (-y_A)..(blpIntersectYB R Ω),
        ∫ y in (-√(R ^ 2 - x ^ 2) + r₀)..(m * x + r₀),
          Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) ≥ 0 ∧
      paperBlpSectorCase6 n_B R_g r₀ R Ω < blpSectorLengthIntegral n_B R_g r₀ R Ω := by
  intro n_B R_g R Ω r₀ y_A m
  have hRg : (0 : ℝ) < R_g := by dsimp [R_g]; norm_num
  have hR0 : (0 : ℝ) < R := by dsimp [R]; norm_num
  have hRRg : R ≤ R_g := by dsimp [R, R_g]; norm_num
  have hΩ0 : 0 < Ω := by dsimp [Ω]; positivity
  have hΩpi : Ω < Real.pi / 2 := by dsimp [Ω]; linarith [Real.pi_pos]
  have hsin6 : Real.sin Ω = 1 / 2 := Real.sin_pi_div_six
  have hcos6 : Real.cos Ω = √3 / 2 := Real.cos_pi_div_six
  have hrt3_2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hbeam : R * Real.sin Ω ≤ R_g * Real.cos Ω := by
    dsimp [R, R_g]; rw [hsin6, hcos6]
    have h1 : (1 : ℝ) ≤ 2 * √3 := by nlinarith [Real.sqrt_nonneg (3 : ℝ), hrt3_2]
    linarith
  have hr0_lo : -(R_g + R) ≤ r₀ := by dsimp [R_g, R, r₀]; norm_num
  have hr0_hi : r₀ < -√(R_g ^ 2 - (R * Real.sin Ω) ^ 2) - R * Real.cos Ω := by
    dsimp [R_g, R, r₀]; rw [hsin6, hcos6]
    have h1 : (2 : ℝ) ^ 2 - (1 * (1 / 2)) ^ 2 = 15 / 4 := by norm_num
    rw [h1]
    have hsq : (√(15 / 4 : ℝ) + 1 * (√3 / 2)) ^ 2 < (29 / 10 : ℝ) ^ 2 := by
      have h15 : √(15 / 4 : ℝ) ^ 2 = 15 / 4 := Real.sq_sqrt (by norm_num)
      have hm : √(15 / 4 : ℝ) * (√3 / 2) = 3 * √5 / 4 := by
        have h : √(15 / 4 : ℝ) * √3 = 3 * √5 / 2 := by
          rw [← Real.sqrt_mul (by norm_num), show (15 / 4 : ℝ) * 3 = (3 / 2) ^ 2 * 5 by norm_num,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
          ring
        linarith
      have h5 : √(5 : ℝ) < 9 / 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      nlinarith [hrt3_2]
    linarith [lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq]
  obtain ⟨_, ha_nn, haB, h2r0_rt, _⟩ :=
    case6_bounds hRg hR0 hRRg hΩ0 hΩpi hbeam hr0_lo hr0_hi
  set a := -y_A
  change 0 ≤ a at ha_nn
  change a ≤ blpIntersectYB R Ω at haB
  have ha_pos : 0 < a := by
    have hnum : 0 < √(4 * R_g ^ 2 * r₀ ^ 2 - (R_g ^ 2 + r₀ ^ 2 - R ^ 2) ^ 2) :=
      Real.sqrt_pos.mpr (by dsimp [R_g, R, r₀]; norm_num)
    have hden : 2 * r₀ < 0 := by dsimp [r₀]; norm_num
    dsimp [a, y_A]; rw [blpIntersectYA_def, neg_pos]
    exact div_neg_of_pos_of_neg hnum hden
  have hhyBR : blpIntersectYB R Ω ≤ R := yB_le_R hR0
  have hint_pos : 0 < ∫ x in (0 : ℝ)..a, (√(R ^ 2 - x ^ 2) + r₀ - (-√(R_g ^ 2 - x ^ 2))) := by
    let f : ℝ → ℝ := fun x ↦ √(R ^ 2 - x ^ 2) + r₀ - (-√(R_g ^ 2 - x ^ 2))
    have hf_cont : Continuous f := by dsimp [f]; fun_prop
    have hf0 : f 0 = 1 / 10 := by
      dsimp [f, R, R_g, r₀]
      rw [show (1 : ℝ) ^ 2 - 0 ^ 2 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        show (2 : ℝ) ^ 2 - 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hf_nn : ∀ x ∈ Set.Icc 0 a, 0 ≤ f x := fun x hx ↦ by
      have hxR2 : x ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hx.1]) (hx.2.trans (haB.trans hhyBR))
      have hrt_ge : √(R ^ 2 - a ^ 2) ≤ √(R ^ 2 - x ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
      have hdiff := arc_add_r0_sq_sub_Rg_sq (R_g := R_g) (r₀ := r₀) hxR2
      have hmul : 2 * r₀ * √(R ^ 2 - x ^ 2) ≤ 2 * r₀ * √(R ^ 2 - a ^ 2) :=
        mul_le_mul_of_nonpos_left hrt_ge (by dsimp [r₀]; norm_num)
      have hsq : (-(√(R ^ 2 - x ^ 2) + r₀)) ^ 2 ≤ R_g ^ 2 - x ^ 2 := by
        rw [neg_sq]; linarith [h2r0_rt]
      have hle := Real.le_sqrt_of_sq_le hsq
      rw [neg_add] at hle
      dsimp [f]; linarith
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (1 / 20) (by norm_num)
    let c := min (δ / 2) a
    have hc0 : 0 < c := lt_min (half_pos hδ0) ha_pos
    have hca : c ≤ a := min_le_right _ _
    have hc_lt : c < δ := (min_le_left (δ / 2) a).trans_lt (half_lt_self hδ0)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 c)
      (hf_cont.intervalIntegrable (μ := volume) c a)
    have h1 : (1 / 20 : ℝ) * c ≤ ∫ x in (0 : ℝ)..c, f x := by
      have hbd : ∫ x in (0 : ℝ)..c, (1 / 20 : ℝ) ≤ ∫ x in (0 : ℝ)..c, f x := by
        refine intervalIntegral.integral_mono_on hc0.le intervalIntegrable_const
          (hf_cont.intervalIntegrable (μ := volume) 0 c) fun x hx ↦ ?_
        have hx_dist : dist x 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
          exact hx.2.trans_lt hc_lt
        have hfx := abs_lt.mp (by simpa [Real.dist_eq, hf0] using hδ hx_dist)
        linarith only [hfx]
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hbd
    have h2 : 0 ≤ ∫ x in c..a, f x :=
      intervalIntegral.integral_nonneg hca fun x hx ↦ hf_nn x ⟨hc0.le.trans hx.1, hx.2⟩
    have hc_pos_term : (0 : ℝ) < 1 / 20 * c := mul_pos (by norm_num) hc0
    change 0 < ∫ x in (0 : ℝ)..a, f x
    linarith only [hsplit, h1, h2, hc_pos_term]
  have hc_eq : -((n_B : ℝ) / (2 * R_g)) *
      (R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
        R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) + 2 * r₀ * y_A) =
      2 * ((n_B : ℝ) / (2 * R_g)) *
        ∫ x in (0 : ℝ)..a, (√(R ^ 2 - x ^ 2) + r₀ - (-√(R_g ^ 2 - x ^ 2))) := by
    have hl1 : ∫ x in (0 : ℝ)..a, (√(R ^ 2 - x ^ 2) + r₀ - (-√(R_g ^ 2 - x ^ 2))) =
        ∫ x in (0 : ℝ)..a, (1 * √(R_g ^ 2 - x ^ 2) + 1 * √(R ^ 2 - x ^ 2) + 0 * x + r₀) :=
      intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hl1, integral_linear_comb_sqrt hRg.le hR0.le le_rfl ha_nn (haB.trans (hhyBR.trans hRRg))
      (haB.trans hhyBR)]
    simp only [zero_div, Real.arcsin_zero, mul_zero, zero_mul, add_zero, sub_zero, one_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have ha_eq : a = -y_A := rfl
    have hcas := case6_algebra ((n_B : ℝ) / (2 * R_g)) 0 y_A r₀ R_g R 0 0
    rw [← ha_eq] at hcas
    linarith [hcas]
  have hneg_term : (n_B : ℝ) / (2 * R_g) *
      (R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
        R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) + 2 * r₀ * y_A) < 0 := by
    have hpos_lhs : 0 < 2 * ((n_B : ℝ) / (2 * R_g)) *
        ∫ x in (0 : ℝ)..a, (√(R ^ 2 - x ^ 2) + r₀ - (-√(R_g ^ 2 - x ^ 2))) := by
      refine mul_pos (by dsimp [n_B, R_g]; positivity) hint_pos
    linarith
  have hm0 : 0 ≤ m := by
    dsimp [m]; rw [Real.cot_eq_cos_div_sin]; exact div_nonneg (by rw [hcos6]; positivity)
      (by rw [hsin6]; norm_num)
  have hI2_lit_nn : 0 ≤ ∫ x in (-y_A)..(blpIntersectYB R Ω),
      ∫ y in (-√(R ^ 2 - x ^ 2) + r₀)..(m * x + r₀), Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
    refine intervalIntegral.integral_nonneg haB fun x hx ↦ ?_
    refine intervalIntegral.integral_nonneg ?_ fun _ _ ↦ Real.arcsin_nonneg.mpr (by positivity)
    have hx0 : 0 ≤ x := ha_nn.trans hx.1
    linarith [Real.sqrt_nonneg (R ^ 2 - x ^ 2), mul_nonneg hm0 hx0]
  have hI1_lit_eq : (∫ x in (0 : ℝ)..(-y_A), ∫ y in (-√(R_g ^ 2 - x ^ 2))..(m * x + r₀),
      Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) =
      -(∫ x in (0 : ℝ)..(-y_A), ∫ y in (m * x + r₀)..(-√(R_g ^ 2 - x ^ 2)),
        Real.arcsin (R_g / √(x ^ 2 + y ^ 2))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_symm _ _
  have hI2_rep_nn : 0 ≤ ∫ x in (-y_A)..(blpIntersectYB R Ω),
      ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) := by
    refine intervalIntegral.integral_nonneg haB fun x hx ↦ ?_
    have hx2 : x ≤ R * Real.sin Ω := by simpa [blpIntersectYB_def] using hx.2
    refine intervalIntegral.integral_nonneg
      (by linarith [sector_bot_le_top hΩ0 hΩpi (ha_nn.trans hx.1) hx2])
      fun _ _ ↦ Real.arcsin_nonneg.mpr (by positivity)
  have hcomp : paperBlpSectorCase6 n_B R_g r₀ R Ω < blpSectorLengthIntegral n_B R_g r₀ R Ω := by
    rw [paperBlpSectorCase6_def, blpSectorLengthIntegral_eq_case6_repaired hRg hR0 hRRg hΩ0 hΩpi
      hbeam hr0_lo hr0_hi]
    dsimp only
    rw [hI1_lit_eq]
    have hcout : 0 ≤ 2 * (n_B : ℝ) / (Real.pi * R_g) := by positivity
    set I1 := ∫ x in (0 : ℝ)..(-y_A), ∫ y in (m * x + r₀)..(-√(R_g ^ 2 - x ^ 2)),
      Real.arcsin (R_g / √(x ^ 2 + y ^ 2))
    set I2_lit := ∫ x in (-y_A)..(blpIntersectYB R Ω),
      ∫ y in (-√(R ^ 2 - x ^ 2) + r₀)..(m * x + r₀), Real.arcsin (R_g / √(x ^ 2 + y ^ 2))
    set I2_rep := ∫ x in (-y_A)..(blpIntersectYB R Ω),
      ∫ y in (m * x + r₀)..(√(R ^ 2 - x ^ 2) + r₀), Real.arcsin (R_g / √(x ^ 2 + y ^ 2))
    have hI2_lit_mul : 0 ≤ (2 * (n_B : ℝ) / (Real.pi * R_g)) * I2_lit :=
      mul_nonneg hcout hI2_lit_nn
    have hI2_rep_mul : 0 ≤ (2 * (n_B : ℝ) / (Real.pi * R_g)) * I2_rep :=
      mul_nonneg hcout hI2_rep_nn
    have hterm_lt : (n_B : ℝ) / (2 * R_g) *
        (R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
          R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) + 2 * r₀ * y_A) <
        -((n_B : ℝ) / (2 * R_g)) *
          (R ^ 2 * Real.arcsin (y_A / R) + y_A * √(R ^ 2 - y_A ^ 2) +
            R_g ^ 2 * Real.arcsin (y_A / R_g) + y_A * √(R_g ^ 2 - y_A ^ 2) + 2 * r₀ * y_A) := by
      rw [neg_mul]; linarith only [hneg_term]
    have hI_le : -((2 * (n_B : ℝ) / (Real.pi * R_g)) * (-I1 + I2_lit)) ≤
        (2 * (n_B : ℝ) / (Real.pi * R_g)) * (I1 + I2_rep) := by
      rw [mul_add, mul_add, mul_neg]
      linarith only [hI2_lit_mul, hI2_rep_mul]
    rw [sub_eq_add_neg]
    exact add_lt_add_of_lt_of_le hterm_lt hI_le
  exact ⟨hR0, hRRg, hΩ0, hΩpi, hbeam, hr0_lo, hr0_hi, hneg_term, hI2_lit_nn, hcomp⟩

end LiteralErrataWitnesses

end Papers.arxiv_2412_00441

end
