module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v1),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10698.SteadyStateProperties

/-!
# Steady-State Limits, Heuristic Resetting Time, Appendix B Edge Cases, and Dimensionful Bridge

This module completes Section III (`Sec:ProbabilityDensities`, lines `224`–`270` and `374`–`376`)
and Appendix B (`App:Sec:DensitySolutions`, lines `786`–`815`) of `arXiv:2405.10698v1`:
1. Asymptotic limits $\lim_{\kappa \to \infty} p_D = 1$ and $\lim_{\ell \to 0^+} p_D = 1$, plus
   the heuristic mean resetting time $(3\delta^2 - 3\delta + 1)\ell^2/(2\kappa)$ and its extrema
   at $\delta = 1/2$ and $\delta \in \{0, 1\}$.
2. Appendix B edge cases (i)–(iii) ODE verification and formal disproof of the printed
   Case (ii)/(iii) region-2 particular solution (`main.tex:802, 810`).
3. Dimensionful probability densities, Fickian/drift currents, and total current conservation
   (`main.tex:224-270`, Eqs. `(5)`–`(8)`).

## Source correspondence

* Section III (`Sec:ProbabilityDensities`), Eqs. `eq:FPequation`–`eq:FP_dimensionless`, text
  lines `224`–`270` and `374`–`376` of `main.tex`.
* Appendix B (`App:Sec:DensitySolutions`), Cases (i)–(iii), lines `786`–`815` of `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Asymptotic limits of `normDiffProb` and heuristic resetting time -/

private lemma resetParticular1_one_abs_le {ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (h2ℓ : 2 * ℓ ≤ κ) (hx : x ∈ Set.Icc 0 ℓ) :
    |resetParticular1 1 ℓ κ δ x| ≤ 2 * Real.exp ℓ / κ := by
  have hκ : 0 < κ := lt_of_lt_of_le (by positivity) h2ℓ
  have h1m : κ / 2 ≤ lambda1Minus ℓ κ δ := by
    rw [lambda1Minus_def]; linarith [mul_le_of_le_one_left hℓ.le hδ1.le]
  have h1p : κ / 2 ≤ lambda1Plus ℓ κ δ := by rw [lambda1Plus_def]; linarith [mul_pos hδ0 hℓ]
  have h1m_ne : lambda1Minus ℓ κ δ ≠ 0 := by linarith
  have hexp_ge : ℓ ≤ Real.exp ℓ - 1 := by linarith [Real.add_one_le_exp ℓ]
  have hexp_pos : 0 < Real.exp ℓ - 1 := lt_of_lt_of_le hℓ hexp_ge
  have hfrac1 : 0 ≤ δ * ℓ / (Real.exp ℓ - 1) := div_nonneg (mul_pos hδ0 hℓ).le hexp_pos.le
  have hfrac1_le : δ * ℓ / (Real.exp ℓ - 1) ≤ 1 := by
    rw [div_le_one hexp_pos]; exact (mul_le_of_le_one_left hℓ.le hδ1.le).trans hexp_ge
  have he1 : Real.exp (ℓ - x) ≤ Real.exp ℓ := Real.exp_le_exp.mpr (by linarith [hx.1])
  have he2 : Real.exp x ≤ Real.exp ℓ := Real.exp_le_exp.mpr hx.2
  have hterm1 : Real.exp (ℓ - x) / lambda1Minus ℓ κ δ ≤ 2 * Real.exp ℓ / κ := by
    calc Real.exp (ℓ - x) / lambda1Minus ℓ κ δ
        ≤ Real.exp (ℓ - x) / (κ / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h1m
      _ ≤ Real.exp ℓ / (κ / 2) := div_le_div_of_nonneg_right he1 (by positivity)
      _ = 2 * Real.exp ℓ / κ := by ring
  have hterm2 : Real.exp x / lambda1Plus ℓ κ δ ≤ 2 * Real.exp ℓ / κ := by
    calc Real.exp x / lambda1Plus ℓ κ δ
        ≤ Real.exp x / (κ / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h1p
      _ ≤ Real.exp ℓ / (κ / 2) := div_le_div_of_nonneg_right he2 (by positivity)
      _ = 2 * Real.exp ℓ / κ := by ring
  rw [resetParticular1_eq_gen h1m_ne, resetParticular1Gen_def, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hfrac1]
  have habs : |Real.exp (ℓ - x) / lambda1Minus ℓ κ δ - Real.exp x / lambda1Plus ℓ κ δ| ≤
      4 * Real.exp ℓ / κ := by
    calc |Real.exp (ℓ - x) / lambda1Minus ℓ κ δ - Real.exp x / lambda1Plus ℓ κ δ|
        ≤ |Real.exp (ℓ - x) / lambda1Minus ℓ κ δ| + |Real.exp x / lambda1Plus ℓ κ δ| :=
          abs_sub _ _
      _ = Real.exp (ℓ - x) / lambda1Minus ℓ κ δ + Real.exp x / lambda1Plus ℓ κ δ := by
          rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith)),
            abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))]
      _ ≤ 2 * Real.exp ℓ / κ + 2 * Real.exp ℓ / κ := add_le_add hterm1 hterm2
      _ = 4 * Real.exp ℓ / κ := by ring
  calc (1 / 2 : ℝ) * (δ * ℓ / (Real.exp ℓ - 1)) *
        |Real.exp (ℓ - x) / lambda1Minus ℓ κ δ - Real.exp x / lambda1Plus ℓ κ δ|
      ≤ (1 / 2) * 1 * (4 * Real.exp ℓ / κ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfrac1_le (by positivity)) habs
          (abs_nonneg _) (by positivity)
    _ = 2 * Real.exp ℓ / κ := by ring

private lemma resetParticular2_one_abs_le {ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (h2ℓ : 2 * ℓ ≤ κ) (hx : x ∈ Set.Icc 0 ℓ) :
    |resetParticular2 1 ℓ κ δ x| ≤ 2 * Real.exp ℓ / κ := by
  have hκ : 0 < κ := lt_of_lt_of_le (by positivity) h2ℓ
  have h2m : κ / 2 ≤ lambda2Minus ℓ κ δ := by
    rw [lambda2Minus_def]; linarith [mul_le_of_le_one_left hℓ.le (sub_le_self 1 hδ0.le)]
  have h2p : κ / 2 ≤ lambda2Plus ℓ κ δ := by
    rw [lambda2Plus_def]; linarith [mul_pos (sub_pos.mpr hδ1) hℓ]
  have h2m_ne : lambda2Minus ℓ κ δ ≠ 0 := by linarith
  have hexp_ge : ℓ ≤ Real.exp ℓ - 1 := by linarith [Real.add_one_le_exp ℓ]
  have hexp_pos : 0 < Real.exp ℓ - 1 := lt_of_lt_of_le hℓ hexp_ge
  have hfrac2 : 0 ≤ (1 - δ) * ℓ / (Real.exp ℓ - 1) :=
    div_nonneg (mul_pos (sub_pos.mpr hδ1) hℓ).le hexp_pos.le
  have hfrac2_le : (1 - δ) * ℓ / (Real.exp ℓ - 1) ≤ 1 := by
    rw [div_le_one hexp_pos]
    exact (mul_le_of_le_one_left hℓ.le (sub_le_self 1 hδ0.le)).trans hexp_ge
  have he1 : Real.exp x ≤ Real.exp ℓ := Real.exp_le_exp.mpr hx.2
  have he2 : Real.exp (ℓ - x) ≤ Real.exp ℓ := Real.exp_le_exp.mpr (by linarith [hx.1])
  have hterm1 : Real.exp x / lambda2Minus ℓ κ δ ≤ 2 * Real.exp ℓ / κ := by
    calc Real.exp x / lambda2Minus ℓ κ δ
        ≤ Real.exp x / (κ / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h2m
      _ ≤ Real.exp ℓ / (κ / 2) := div_le_div_of_nonneg_right he1 (by positivity)
      _ = 2 * Real.exp ℓ / κ := by ring
  have hterm2 : Real.exp (ℓ - x) / lambda2Plus ℓ κ δ ≤ 2 * Real.exp ℓ / κ := by
    calc Real.exp (ℓ - x) / lambda2Plus ℓ κ δ
        ≤ Real.exp (ℓ - x) / (κ / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h2p
      _ ≤ Real.exp ℓ / (κ / 2) := div_le_div_of_nonneg_right he2 (by positivity)
      _ = 2 * Real.exp ℓ / κ := by ring
  rw [resetParticular2_eq_gen h2m_ne, resetParticular2Gen_def, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hfrac2]
  have habs : |Real.exp x / lambda2Minus ℓ κ δ - Real.exp (ℓ - x) / lambda2Plus ℓ κ δ| ≤
      4 * Real.exp ℓ / κ := by
    calc |Real.exp x / lambda2Minus ℓ κ δ - Real.exp (ℓ - x) / lambda2Plus ℓ κ δ|
        ≤ |Real.exp x / lambda2Minus ℓ κ δ| + |Real.exp (ℓ - x) / lambda2Plus ℓ κ δ| :=
          abs_sub _ _
      _ = Real.exp x / lambda2Minus ℓ κ δ + Real.exp (ℓ - x) / lambda2Plus ℓ κ δ := by
          rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith)),
            abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))]
      _ ≤ 2 * Real.exp ℓ / κ + 2 * Real.exp ℓ / κ := add_le_add hterm1 hterm2
      _ = 4 * Real.exp ℓ / κ := by ring
  calc (1 / 2 : ℝ) * ((1 - δ) * ℓ / (Real.exp ℓ - 1)) *
        |Real.exp x / lambda2Minus ℓ κ δ - Real.exp (ℓ - x) / lambda2Plus ℓ κ δ|
      ≤ (1 / 2) * 1 * (4 * Real.exp ℓ / κ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfrac2_le (by positivity)) habs
          (abs_nonneg _) (by positivity)
    _ = 2 * Real.exp ℓ / κ := by ring

private lemma resetProb_one_le {ℓ κ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (h2ℓ : 2 * ℓ ≤ κ) :
    resetProb 1 ℓ κ δ ≤
      (ℓ * Real.exp ℓ / κ) * (4 + 20 / κ + 16 / (1 - Real.exp (-κ))) := by
  have hκ : 0 < κ := lt_of_lt_of_le (by positivity) h2ℓ
  have h1δ : 1 - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
  have hm0 : 0 ≤ δ * ℓ := (mul_pos hδ0 hℓ).le
  have hmL : δ * ℓ ≤ ℓ := mul_le_of_le_one_left hℓ.le hδ1.le
  have hek_lt : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ)
  have h1mek : 0 < 1 - Real.exp (-κ) := sub_pos.mpr hek_lt
  have h1mek_le : 1 - Real.exp (-κ) ≤ 1 := by linarith [Real.exp_pos (-κ)]
  have hB : 0 ≤ 2 * Real.exp ℓ / κ := by positivity
  have hI1 : |resetParticular1Integral 1 ℓ κ δ| ≤ 2 * ℓ * Real.exp ℓ / κ := by
    rw [← integral_resetParticular1]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ * ℓ)
      (f := resetParticular1 1 ℓ κ δ) (C := 2 * Real.exp ℓ / κ) fun x hx ↦ by
        rw [Set.uIoc_of_le hm0] at hx
        exact resetParticular1_one_abs_le hℓ hδ0 hδ1 h2ℓ ⟨hx.1.le, hx.2.trans hmL⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hm0] at hnorm
    calc |∫ x in (0 : ℝ)..(δ * ℓ), resetParticular1 1 ℓ κ δ x|
        ≤ (2 * Real.exp ℓ / κ) * (δ * ℓ) := hnorm
      _ ≤ (2 * Real.exp ℓ / κ) * ℓ := mul_le_mul_of_nonneg_left hmL hB
      _ = 2 * ℓ * Real.exp ℓ / κ := by ring
  have hI2 : |resetParticular2Integral 1 ℓ κ δ| ≤ 2 * ℓ * Real.exp ℓ / κ := by
    rw [← integral_resetParticular2]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ * ℓ) (b := ℓ)
      (f := resetParticular2 1 ℓ κ δ) (C := 2 * Real.exp ℓ / κ) fun x hx ↦ by
        rw [Set.uIoc_of_le hmL] at hx
        exact resetParticular2_one_abs_le hℓ hδ0 hδ1 h2ℓ ⟨hm0.trans hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmL)] at hnorm
    calc |∫ x in (δ * ℓ)..ℓ, resetParticular2 1 ℓ κ δ x|
        ≤ (2 * Real.exp ℓ / κ) * (ℓ - δ * ℓ) := hnorm
      _ ≤ (2 * Real.exp ℓ / κ) * ℓ :=
        mul_le_mul_of_nonneg_left (by linarith [hm0]) hB
      _ = 2 * ℓ * Real.exp ℓ / κ := by ring
  let num : ℝ := Real.exp (-κ) * (resetParticular1 1 ℓ κ δ 0 - resetParticular2 1 ℓ κ δ ℓ) -
    (resetParticular1 1 ℓ κ δ (δ * ℓ) - resetParticular2 1 ℓ κ δ (δ * ℓ))
  have hp10 := resetParticular1_one_abs_le hℓ hδ0 hδ1 h2ℓ ⟨le_rfl, hℓ.le⟩ (κ := κ) (δ := δ)
  have hp2L := resetParticular2_one_abs_le hℓ hδ0 hδ1 h2ℓ ⟨hℓ.le, le_rfl⟩ (κ := κ) (δ := δ)
  have hp1a := resetParticular1_one_abs_le hℓ hδ0 hδ1 h2ℓ ⟨hm0, hmL⟩ (κ := κ) (δ := δ)
  have hp2a := resetParticular2_one_abs_le hℓ hδ0 hδ1 h2ℓ ⟨hm0, hmL⟩ (κ := κ) (δ := δ)
  have hnum : |num| ≤ 8 * Real.exp ℓ / κ := by
    dsimp only [num]
    calc |Real.exp (-κ) * (resetParticular1 1 ℓ κ δ 0 - resetParticular2 1 ℓ κ δ ℓ) -
          (resetParticular1 1 ℓ κ δ (δ * ℓ) - resetParticular2 1 ℓ κ δ (δ * ℓ))|
        ≤ |Real.exp (-κ) * (resetParticular1 1 ℓ κ δ 0 - resetParticular2 1 ℓ κ δ ℓ)| +
          |resetParticular1 1 ℓ κ δ (δ * ℓ) - resetParticular2 1 ℓ κ δ (δ * ℓ)| := abs_sub _ _
      _ ≤ 1 * (|resetParticular1 1 ℓ κ δ 0| + |resetParticular2 1 ℓ κ δ ℓ|) +
          (|resetParticular1 1 ℓ κ δ (δ * ℓ)| + |resetParticular2 1 ℓ κ δ (δ * ℓ)|) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos (-κ))]
          exact add_le_add (mul_le_mul hek_lt.le (abs_sub _ _) (abs_nonneg _) zero_le_one)
            (abs_sub _ _)
      _ ≤ 1 * (2 * Real.exp ℓ / κ + 2 * Real.exp ℓ / κ) +
          (2 * Real.exp ℓ / κ + 2 * Real.exp ℓ / κ) := by linarith
      _ = 8 * Real.exp ℓ / κ := by ring
  have hΔB_eq : resetDeltaB 1 ℓ κ δ = num / (1 - Real.exp (-κ)) := by rw [resetDeltaB_def]
  have hΔB : |resetDeltaB 1 ℓ κ δ| ≤ (8 * Real.exp ℓ / κ) / (1 - Real.exp (-κ)) := by
    rw [hΔB_eq, abs_div, abs_of_pos h1mek]
    exact div_le_div_of_nonneg_right hnum h1mek.le
  have hB1 : |resetConstB1 1 ℓ κ δ * (δ * ℓ)| ≤
      (8 * ℓ * Real.exp ℓ / κ) / (1 - Real.exp (-κ)) := by
    rw [resetConstB1_def, abs_mul, abs_mul, abs_of_pos hδ0, abs_of_nonneg hm0]
    calc δ * |resetDeltaB 1 ℓ κ δ| * (δ * ℓ) ≤ 1 * ((8 * Real.exp ℓ / κ) / (1 - Real.exp (-κ))) *
          ℓ := mul_le_mul (mul_le_mul hδ1.le hΔB (abs_nonneg _) zero_le_one) hmL hm0 (by positivity)
      _ = (8 * ℓ * Real.exp ℓ / κ) / (1 - Real.exp (-κ)) := by ring
  have hB2 : |resetConstB2 1 ℓ κ δ * ((1 - δ) * ℓ)| ≤
      (8 * ℓ * Real.exp ℓ / κ) / (1 - Real.exp (-κ)) := by
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
    have h1δ_le : 1 - δ ≤ 1 := sub_le_self 1 hδ0.le
    rw [resetConstB2_def, abs_mul, abs_mul, abs_neg, abs_of_pos h1δ_pos,
      abs_of_nonneg (mul_pos h1δ_pos hℓ).le]
    calc (1 - δ) * |resetDeltaB 1 ℓ κ δ| * ((1 - δ) * ℓ)
        ≤ 1 * ((8 * Real.exp ℓ / κ) / (1 - Real.exp (-κ))) * ℓ :=
          mul_le_mul (mul_le_mul h1δ_le hΔB (abs_nonneg _) zero_le_one)
            (mul_le_of_le_one_left hℓ.le h1δ_le) (mul_pos h1δ_pos hℓ).le (by positivity)
      _ = (8 * ℓ * Real.exp ℓ / κ) / (1 - Real.exp (-κ)) := by ring
  have hA1_comb : (1 - Real.exp (-κ)) * resetConstA1 1 ℓ κ δ =
      -(1 - Real.exp (-κ)) * resetParticular1 1 ℓ κ δ 0 - δ * num := by
    rw [resetConstA1_def, resetConstB1_def, hΔB_eq]; field_simp [h1mek.ne']
  have hA1 : |resetConstA1 1 ℓ κ δ * (δ * ℓ / κ) * (1 - Real.exp (-κ))| ≤
      10 * ℓ * Real.exp ℓ / κ ^ 2 := by
    have hmul : resetConstA1 1 ℓ κ δ * (δ * ℓ / κ) * (1 - Real.exp (-κ)) =
        ((1 - Real.exp (-κ)) * resetConstA1 1 ℓ κ δ) * (δ * ℓ / κ) := by ring
    have hcomb_abs : |(1 - Real.exp (-κ)) * resetConstA1 1 ℓ κ δ| ≤ 10 * Real.exp ℓ / κ := by
      rw [hA1_comb]
      calc |-(1 - Real.exp (-κ)) * resetParticular1 1 ℓ κ δ 0 - δ * num|
          ≤ |-(1 - Real.exp (-κ)) * resetParticular1 1 ℓ κ δ 0| + |δ * num| := abs_sub _ _
        _ = (1 - Real.exp (-κ)) * |resetParticular1 1 ℓ κ δ 0| + δ * |num| := by
            rw [abs_mul, abs_neg, abs_of_pos h1mek, abs_mul, abs_of_pos hδ0]
        _ ≤ 1 * (2 * Real.exp ℓ / κ) + 1 * (8 * Real.exp ℓ / κ) :=
            add_le_add (mul_le_mul h1mek_le hp10 (abs_nonneg _) zero_le_one)
              (mul_le_mul hδ1.le hnum (abs_nonneg _) zero_le_one)
        _ = 10 * Real.exp ℓ / κ := by ring
    rw [hmul, abs_mul, abs_of_nonneg (div_nonneg hm0 hκ.le)]
    calc |(1 - Real.exp (-κ)) * resetConstA1 1 ℓ κ δ| * (δ * ℓ / κ)
        ≤ (10 * Real.exp ℓ / κ) * (ℓ / κ) :=
          mul_le_mul hcomb_abs (div_le_div_of_nonneg_right hmL hκ.le)
            (div_nonneg hm0 hκ.le) (by positivity)
      _ = 10 * ℓ * Real.exp ℓ / κ ^ 2 := by ring
  have hA2_exp : Real.exp (-κ / (1 - δ)) *
      (Real.exp (κ / (1 - δ)) - Real.exp (δ * κ / (1 - δ))) = 1 - Real.exp (-κ) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    have h0 : -κ / (1 - δ) + κ / (1 - δ) = 0 := by ring
    have hk : -κ / (1 - δ) + δ * κ / (1 - δ) = -κ := by field_simp [h1δ]; ring
    rw [h0, hk, Real.exp_zero]
  have hA2_comb : (1 - Real.exp (-κ)) * (-resetParticular2 1 ℓ κ δ ℓ - resetConstB2 1 ℓ κ δ) =
      -(1 - Real.exp (-κ)) * resetParticular2 1 ℓ κ δ ℓ + (1 - δ) * num := by
    rw [resetConstB2_def, hΔB_eq]; field_simp [h1mek.ne']; ring
  have hA2 : |resetConstA2 1 ℓ κ δ * ((1 - δ) * ℓ / κ) *
      (Real.exp (κ / (1 - δ)) - Real.exp (δ * κ / (1 - δ)))| ≤
      10 * ℓ * Real.exp ℓ / κ ^ 2 := by
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
    have h1δ_le : 1 - δ ≤ 1 := sub_le_self 1 hδ0.le
    have hmul : resetConstA2 1 ℓ κ δ * ((1 - δ) * ℓ / κ) *
        (Real.exp (κ / (1 - δ)) - Real.exp (δ * κ / (1 - δ))) =
        ((1 - Real.exp (-κ)) * (-resetParticular2 1 ℓ κ δ ℓ - resetConstB2 1 ℓ κ δ)) *
          ((1 - δ) * ℓ / κ) := by
      rw [resetConstA2_def, ← hA2_exp]; ring
    have hcomb_abs :
        |(1 - Real.exp (-κ)) * (-resetParticular2 1 ℓ κ δ ℓ - resetConstB2 1 ℓ κ δ)| ≤
          10 * Real.exp ℓ / κ := by
      rw [hA2_comb]
      calc |-(1 - Real.exp (-κ)) * resetParticular2 1 ℓ κ δ ℓ + (1 - δ) * num|
          ≤ |-(1 - Real.exp (-κ)) * resetParticular2 1 ℓ κ δ ℓ| + |(1 - δ) * num| :=
            abs_add_le _ _
        _ = (1 - Real.exp (-κ)) * |resetParticular2 1 ℓ κ δ ℓ| + (1 - δ) * |num| := by
            rw [abs_mul, abs_neg, abs_of_pos h1mek, abs_mul, abs_of_pos h1δ_pos]
        _ ≤ 1 * (2 * Real.exp ℓ / κ) + 1 * (8 * Real.exp ℓ / κ) :=
            add_le_add (mul_le_mul h1mek_le hp2L (abs_nonneg _) zero_le_one)
              (mul_le_mul h1δ_le hnum (abs_nonneg _) zero_le_one)
        _ = 10 * Real.exp ℓ / κ := by ring
    rw [hmul, abs_mul, abs_of_nonneg (div_nonneg (mul_pos h1δ_pos hℓ).le hκ.le)]
    calc |(1 - Real.exp (-κ)) * (-resetParticular2 1 ℓ κ δ ℓ - resetConstB2 1 ℓ κ δ)| *
          ((1 - δ) * ℓ / κ)
        ≤ (10 * Real.exp ℓ / κ) * (ℓ / κ) :=
          mul_le_mul hcomb_abs (div_le_div_of_nonneg_right
            (mul_le_of_le_one_left hℓ.le h1δ_le) hκ.le) (div_nonneg (mul_pos h1δ_pos hℓ).le
              hκ.le) (by positivity)
      _ = 10 * ℓ * Real.exp ℓ / κ ^ 2 := by ring
  rw [resetProb_def, resetProb1_eq hℓ.ne' hκ.ne' hδ0.ne', resetProb2_eq hℓ.ne' hκ.ne' h1δ]
  have hp1 : |resetProb1 1 ℓ κ δ| ≤ 2 * ℓ * Real.exp ℓ / κ + 10 * ℓ * Real.exp ℓ / κ ^ 2 +
      (8 * ℓ * Real.exp ℓ / κ) / (1 - Real.exp (-κ)) := by
    rw [resetProb1_eq hℓ.ne' hκ.ne' hδ0.ne']
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hI1 hA1)) hB1)
  have hp2 : |resetProb2 1 ℓ κ δ| ≤ 2 * ℓ * Real.exp ℓ / κ + 10 * ℓ * Real.exp ℓ / κ ^ 2 +
      (8 * ℓ * Real.exp ℓ / κ) / (1 - Real.exp (-κ)) := by
    rw [resetProb2_eq hℓ.ne' hκ.ne' h1δ]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hI2 hA2)) hB2)
  rw [← resetProb1_eq hℓ.ne' hκ.ne' hδ0.ne', ← resetProb2_eq hℓ.ne' hκ.ne' h1δ]
  have hsum : resetProb1 1 ℓ κ δ + resetProb2 1 ℓ κ δ ≤
      |resetProb1 1 ℓ κ δ| + |resetProb2 1 ℓ κ δ| := add_le_add (le_abs_self _) (le_abs_self _)
  refine hsum.trans (le_of_le_of_eq (add_le_add hp1 hp2) ?_)
  ring

/-- Strong-potential limit $\lim_{\kappa \to \infty} p_D(\ell, \kappa, \delta) = 1$
(`main.tex:374`). -/
theorem tendsto_normDiffProb_kappa_atTop {ℓ δ : ℝ}
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun κ ↦ normDiffProb ℓ κ δ) atTop (𝓝 1) := by
  have hU_tend : Tendsto (fun κ : ℝ ↦
      (ℓ * Real.exp ℓ / κ) * (4 + 20 / κ + 16 / (1 - Real.exp (-κ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun κ : ℝ ↦ ℓ * Real.exp ℓ / κ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hexp : Tendsto (fun κ : ℝ ↦ Real.exp (-κ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun κ : ℝ ↦ 4 + 20 / κ + 16 / (1 - Real.exp (-κ))) atTop
        (𝓝 (4 + 0 + 16 / (1 - 0))) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).add
        (tendsto_const_nhds.div (tendsto_const_nhds.sub hexp) (by norm_num)))
    simpa using h1.mul h2
  have hr_ev_pos : ∀ᶠ κ in atTop, (0 : ℝ) ≤ resetProb 1 ℓ κ δ :=
    eventually_atTop.mpr ⟨1, fun κ hκ ↦
      (resetProb_pos zero_lt_one hℓ (by linarith) hδ0 hδ1).le⟩
  have hr_ev_le : ∀ᶠ κ in atTop, resetProb 1 ℓ κ δ ≤
      (ℓ * Real.exp ℓ / κ) * (4 + 20 / κ + 16 / (1 - Real.exp (-κ))) :=
    eventually_atTop.mpr ⟨2 * ℓ, fun κ hκ ↦ resetProb_one_le hℓ hδ0 hδ1 hκ⟩
  have hr_tend : Tendsto (fun κ ↦ resetProb 1 ℓ κ δ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_tend hr_ev_pos hr_ev_le
  have hden : Tendsto (fun κ ↦ (1 : ℝ) + resetProb 1 ℓ κ δ) atTop (𝓝 (1 + 0 : ℝ)) :=
    tendsto_const_nhds.add hr_tend
  simpa [normDiffProb_def, one_div] using hden.inv₀ (by norm_num)

/-- Short-interval limit $\lim_{\ell \to 0^+} p_D(\ell, \kappa, \delta) = 1$ (`main.tex:374`). -/
theorem tendsto_normDiffProb_length_zero {κ δ : ℝ}
    (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun ℓ ↦ normDiffProb ℓ κ δ) (𝓝[>] 0) (𝓝 1) := by
  have hV_cont : Continuous (fun ℓ : ℝ ↦
      (ℓ * Real.exp ℓ / κ) * (4 + 20 / κ + 16 / (1 - Real.exp (-κ)))) := by continuity
  have hV_tend : Tendsto (fun ℓ : ℝ ↦
      (ℓ * Real.exp ℓ / κ) * (4 + 20 / κ + 16 / (1 - Real.exp (-κ)))) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ℓ : ℝ ↦
        (ℓ * Real.exp ℓ / κ) * (4 + 20 / κ + 16 / (1 - Real.exp (-κ)))) (𝓝[>] 0)
        (𝓝 ((0 * Real.exp 0 / κ) * (4 + 20 / κ + 16 / (1 - Real.exp (-κ))))) :=
      (hV_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0
  have hpos : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ℓ := self_mem_nhdsWithin
  have hlt : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ℓ < κ / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  have hr_ev_pos : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), (0 : ℝ) ≤ resetProb 1 ℓ κ δ := by
    filter_upwards [hpos] with ℓ hℓ
    exact (resetProb_pos zero_lt_one hℓ hκ hδ0 hδ1).le
  have hr_ev_le : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), resetProb 1 ℓ κ δ ≤
      (ℓ * Real.exp ℓ / κ) * (4 + 20 / κ + 16 / (1 - Real.exp (-κ))) := by
    filter_upwards [hpos, hlt] with ℓ hℓ hℓκ
    exact resetProb_one_le hℓ hδ0 hδ1 (by linarith)
  have hr_tend : Tendsto (fun ℓ ↦ resetProb 1 ℓ κ δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV_tend hr_ev_pos hr_ev_le
  have hden : Tendsto (fun ℓ ↦ (1 : ℝ) + resetProb 1 ℓ κ δ) (𝓝[>] 0) (𝓝 (1 + 0 : ℝ)) :=
    tendsto_const_nhds.add hr_tend
  simpa [normDiffProb_def, one_div] using hden.inv₀ (by norm_num)

/-- Heuristic strong-potential, small-$\ell$ average resetting time per cycle
$(3\delta^2 - 3\delta + 1)\ell^2 / (2\kappa)$ (`main.tex:376`). -/
noncomputable def heuristicMeanResetTime (ℓ κ δ : ℝ) : ℝ :=
  (3 * δ ^ 2 - 3 * δ + 1) * ℓ ^ 2 / (2 * κ)

theorem heuristicMeanResetTime_def (ℓ κ δ : ℝ) :
    heuristicMeanResetTime ℓ κ δ = (3 * δ ^ 2 - 3 * δ + 1) * ℓ ^ 2 / (2 * κ) := by rfl

theorem heuristicMeanResetTime_derivation (ℓ κ δ : ℝ) :
    δ * (δ ^ 2 * ℓ ^ 2 / (2 * κ)) + (1 - δ) * ((1 - δ) ^ 2 * ℓ ^ 2 / (2 * κ)) =
      heuristicMeanResetTime ℓ κ δ := by
  rw [heuristicMeanResetTime_def]; ring

theorem heuristicMeanResetTime_min_half {ℓ κ : ℝ} (hℓ : ℓ ≠ 0) (hκ : 0 < κ) (δ : ℝ) :
    heuristicMeanResetTime ℓ κ (1 / 2) ≤ heuristicMeanResetTime ℓ κ δ ∧
      (heuristicMeanResetTime ℓ κ δ = heuristicMeanResetTime ℓ κ (1 / 2) ↔ δ = 1 / 2) := by
  have hc : 0 < ℓ ^ 2 / (2 * κ) := div_pos (sq_pos_of_ne_zero hℓ) (by positivity)
  have hid : ∀ t : ℝ, heuristicMeanResetTime ℓ κ t - heuristicMeanResetTime ℓ κ (1 / 2) =
      (3 * (t - 1 / 2) ^ 2) * (ℓ ^ 2 / (2 * κ)) := fun t ↦ by
    rw [heuristicMeanResetTime_def, heuristicMeanResetTime_def]; ring
  constructor
  · have hdiff := hid δ
    have hnn : 0 ≤ (3 * (δ - 1 / 2) ^ 2) * (ℓ ^ 2 / (2 * κ)) := by positivity
    linarith
  · constructor
    · intro heq
      have h0 : (3 * (δ - 1 / 2) ^ 2) * (ℓ ^ 2 / (2 * κ)) = 0 := by linarith [hid δ]
      rcases mul_eq_zero.mp h0 with hsq | hc0
      · have hsq0 : (δ - 1 / 2) ^ 2 = 0 := by linarith
        linarith [sq_eq_zero_iff.mp hsq0]
      · exact False.elim (hc.ne' hc0)
    · intro rfl; rfl

theorem heuristicMeanResetTime_max_Icc {ℓ κ δ : ℝ} (hℓ : ℓ ≠ 0) (hκ : 0 < κ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    heuristicMeanResetTime ℓ κ δ ≤ heuristicMeanResetTime ℓ κ 0 ∧
      heuristicMeanResetTime ℓ κ 0 = heuristicMeanResetTime ℓ κ 1 ∧
      (heuristicMeanResetTime ℓ κ δ = heuristicMeanResetTime ℓ κ 0 ↔ δ = 0 ∨ δ = 1) := by
  have hc : 0 < ℓ ^ 2 / (2 * κ) := div_pos (sq_pos_of_ne_zero hℓ) (by positivity)
  have hid : heuristicMeanResetTime ℓ κ 0 - heuristicMeanResetTime ℓ κ δ =
      (3 * δ * (1 - δ)) * (ℓ ^ 2 / (2 * κ)) := by
    rw [heuristicMeanResetTime_def, heuristicMeanResetTime_def]; ring
  refine ⟨?_, ?_, ?_⟩
  · have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
    have hnn : 0 ≤ (3 * δ * (1 - δ)) * (ℓ ^ 2 / (2 * κ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.1) h1δ) hc.le
    linarith
  · rw [heuristicMeanResetTime_def, heuristicMeanResetTime_def]; ring
  · constructor
    · intro heq
      have h0 : (3 * δ * (1 - δ)) * (ℓ ^ 2 / (2 * κ)) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hmul | hc0
      · rcases mul_eq_zero.mp hmul with h3 | h1δ
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · exact False.elim (hc.ne' hc0)
    · rintro (rfl | rfl)
      · rfl
      · rw [heuristicMeanResetTime_def, heuristicMeanResetTime_def]; ring

/-! ### Appendix B edge cases (i)–(iii) and Region-2 Erratum (`main.tex:786–815`) -/

/-- Derivative of `resetParticular1Edge`. -/
noncomputable def resetParticular1EdgeDeriv (p_D ℓ x : ℝ) : ℝ :=
  (p_D / 2) * ((-2 * Real.exp (ℓ - x) * x - Real.exp x) / (2 * (Real.exp ℓ - 1)))

theorem resetParticular1EdgeDeriv_def (p_D ℓ x : ℝ) :
    resetParticular1EdgeDeriv p_D ℓ x =
      (p_D / 2) * ((-2 * Real.exp (ℓ - x) * x - Real.exp x) / (2 * (Real.exp ℓ - 1))) := by rfl

/-- Derivative of the corrected `resetParticular2Edge`. -/
noncomputable def resetParticular2EdgeDeriv (p_D ℓ x : ℝ) : ℝ :=
  (p_D / 2) * ((-2 * Real.exp x * x + Real.exp (ℓ - x)) / (2 * (Real.exp ℓ - 1)))

theorem resetParticular2EdgeDeriv_def (p_D ℓ x : ℝ) :
    resetParticular2EdgeDeriv p_D ℓ x =
      (p_D / 2) * ((-2 * Real.exp x * x + Real.exp (ℓ - x)) / (2 * (Real.exp ℓ - 1))) := by rfl

private lemma hasDerivAt_exp_sub_l (ℓ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (ℓ - t)) (-Real.exp (ℓ - x)) x :=
  (((hasDerivAt_id x).const_sub ℓ).exp).congr_deriv (by simp)

theorem hasDerivAt_resetParticular1Edge (p_D ℓ x : ℝ) :
    HasDerivAt (resetParticular1Edge p_D ℓ) (resetParticular1EdgeDeriv p_D ℓ x) x := by
  have h1x : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have hnum := (((hasDerivAt_exp_sub_l ℓ x).const_mul 2).mul h1x).fun_sub (Real.hasDerivAt_exp x)
  have hall := (hnum.div_const (2 * (Real.exp ℓ - 1))).const_mul (p_D / 2)
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    rw [resetParticular1Edge_def]; dsimp)).congr_deriv ?_
  rw [resetParticular1EdgeDeriv_def]; ring

theorem hasDerivAt_resetParticular1Edge_ode {p_D ℓ x : ℝ} (hℓ : ℓ ≠ 0) :
    HasDerivAt (resetParticular1EdgeDeriv p_D ℓ)
      (-resetParticular1EdgeDeriv p_D ℓ x - diffDensity p_D ℓ x) x := by
  have he : Real.exp ℓ - 1 ≠ 0 := sub_ne_zero.mpr (mt (Real.exp_eq_one_iff ℓ).mp hℓ)
  have hnum := (((hasDerivAt_exp_sub_l ℓ x).const_mul (-2)).mul (hasDerivAt_id x)).fun_sub
    (Real.hasDerivAt_exp x)
  have hall := (hnum.div_const (2 * (Real.exp ℓ - 1))).const_mul (p_D / 2)
  refine hall.congr_deriv ?_
  rw [resetParticular1EdgeDeriv_def, diffDensity_eq_exp p_D ℓ x hℓ]
  simp only [id_eq]
  field_simp [he]; ring

theorem hasDerivAt_resetParticular2Edge (p_D ℓ x : ℝ) :
    HasDerivAt (resetParticular2Edge p_D ℓ) (resetParticular2EdgeDeriv p_D ℓ x) x := by
  have h1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have hnum := (((Real.hasDerivAt_exp x).const_mul 2).mul h1x).fun_sub (hasDerivAt_exp_sub_l ℓ x)
  have hall := (hnum.div_const (2 * (Real.exp ℓ - 1))).const_mul (p_D / 2)
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    rw [resetParticular2Edge_def]; dsimp)).congr_deriv ?_
  rw [resetParticular2EdgeDeriv_def]; ring

theorem hasDerivAt_resetParticular2Edge_ode {p_D ℓ x : ℝ} (hℓ : ℓ ≠ 0) :
    HasDerivAt (resetParticular2EdgeDeriv p_D ℓ)
      (resetParticular2EdgeDeriv p_D ℓ x - diffDensity p_D ℓ x) x := by
  have he : Real.exp ℓ - 1 ≠ 0 := sub_ne_zero.mpr (mt (Real.exp_eq_one_iff ℓ).mp hℓ)
  have hnum := (((Real.hasDerivAt_exp x).const_mul (-2)).mul (hasDerivAt_id x)).fun_add
    (hasDerivAt_exp_sub_l ℓ x)
  have hall := (hnum.div_const (2 * (Real.exp ℓ - 1))).const_mul (p_D / 2)
  refine hall.congr_deriv ?_
  rw [resetParticular2EdgeDeriv_def, diffDensity_eq_exp p_D ℓ x hℓ]
  simp only [id_eq]
  field_simp [he]; ring

/-- Appendix B Case (i) ($\lambda_-^{[1]} = 0 \neq \lambda_-^{[2]}$): explicit formulas and
ODE satisfaction for `resetDensity1` and `resetDensity2`. -/
theorem resetDensity_case_i_ode {p_D ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h1 : lambda1Minus ℓ κ δ = 0) (h2 : lambda2Minus ℓ κ δ ≠ 0) :
    (resetDensity1 p_D ℓ κ δ x = resetParticular1Edge p_D ℓ x +
        resetConstA1 p_D ℓ κ δ * Real.exp (-x) + resetConstB1 p_D ℓ κ δ) ∧
      (resetDensity2 p_D ℓ κ δ x = resetParticular2Gen p_D ℓ κ δ x +
        resetConstA2 p_D ℓ κ δ * Real.exp (-dimlessGrad2 κ ℓ δ * x) +
        resetConstB2 p_D ℓ κ δ) ∧
      HasDerivAt (resetDensity1 p_D ℓ κ δ) (resetDensity1Deriv p_D ℓ κ δ x) x ∧
      HasDerivAt (resetDensity1Deriv p_D ℓ κ δ)
        (-resetDensity1Deriv p_D ℓ κ δ x - diffDensity p_D ℓ x) x ∧
      HasDerivAt (resetDensity2 p_D ℓ κ δ) (resetDensity2Deriv p_D ℓ κ δ x) x ∧
      HasDerivAt (resetDensity2Deriv p_D ℓ κ δ)
        (-dimlessGrad2 κ ℓ δ * resetDensity2Deriv p_D ℓ κ δ x - diffDensity p_D ℓ x) x := by
  have hκeq : κ = δ * ℓ := by rw [lambda1Minus_def] at h1; linarith
  have hg1 : dimlessGrad1 κ ℓ δ = 1 := by
    rw [dimlessGrad1_def, hκeq]; field_simp [hδ0.ne', hℓ.ne']
  refine ⟨?_, ?_, hasDerivAt_resetDensity1 hℓ hκ hδ0, ?_, hasDerivAt_resetDensity2 hℓ hκ hδ1,
    hasDerivAt_resetDensity2Deriv hℓ hκ hδ1⟩
  · rw [resetDensity1_def, resetParticular1_eq_edge h1, hg1, neg_one_mul]
  · rw [resetDensity2_def, resetParticular2_eq_gen h2]
  · simpa [hg1] using hasDerivAt_resetDensity1Deriv (p_D := p_D) (x := x) hℓ hκ hδ0

/-- Appendix B Case (ii) ($\lambda_-^{[2]} = 0 \neq \lambda_-^{[1]}$): explicit formulas and
ODE satisfaction for `resetDensity1` and the corrected `resetDensity2`. -/
theorem resetDensity_case_ii_ode {p_D ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h1 : lambda1Minus ℓ κ δ ≠ 0) (h2 : lambda2Minus ℓ κ δ = 0) :
    (resetDensity1 p_D ℓ κ δ x = resetParticular1Gen p_D ℓ κ δ x +
        resetConstA1 p_D ℓ κ δ * Real.exp (-dimlessGrad1 κ ℓ δ * x) +
        resetConstB1 p_D ℓ κ δ) ∧
      (resetDensity2 p_D ℓ κ δ x = resetParticular2Edge p_D ℓ x +
        resetConstA2 p_D ℓ κ δ * Real.exp x + resetConstB2 p_D ℓ κ δ) ∧
      HasDerivAt (resetDensity1 p_D ℓ κ δ) (resetDensity1Deriv p_D ℓ κ δ x) x ∧
      HasDerivAt (resetDensity1Deriv p_D ℓ κ δ)
        (-dimlessGrad1 κ ℓ δ * resetDensity1Deriv p_D ℓ κ δ x - diffDensity p_D ℓ x) x ∧
      HasDerivAt (resetDensity2 p_D ℓ κ δ) (resetDensity2Deriv p_D ℓ κ δ x) x ∧
      HasDerivAt (resetDensity2Deriv p_D ℓ κ δ)
        (resetDensity2Deriv p_D ℓ κ δ x - diffDensity p_D ℓ x) x := by
  have hκeq : κ = (1 - δ) * ℓ := by rw [lambda2Minus_def] at h2; linarith
  have hg2 : dimlessGrad2 κ ℓ δ = -1 := by
    rw [dimlessGrad2_def, hκeq]; field_simp [(sub_pos.mpr hδ1).ne', hℓ.ne']
  refine ⟨?_, ?_, hasDerivAt_resetDensity1 hℓ hκ hδ0, hasDerivAt_resetDensity1Deriv hℓ hκ hδ0,
    hasDerivAt_resetDensity2 hℓ hκ hδ1, ?_⟩
  · rw [resetDensity1_def, resetParticular1_eq_gen h1]
  · rw [resetDensity2_def, resetParticular2_eq_edge h2, hg2, neg_neg, one_mul]
  · simpa [hg2] using hasDerivAt_resetDensity2Deriv (p_D := p_D) (x := x) hℓ hκ hδ1

/-- Appendix B Case (iii) ($\lambda_-^{[1]} = \lambda_-^{[2]} = 0$): explicit formulas and
ODE satisfaction for both regions. -/
theorem resetDensity_case_iii_ode {p_D ℓ κ δ x : ℝ}
    (hℓ : 0 < ℓ) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h1 : lambda1Minus ℓ κ δ = 0) (h2 : lambda2Minus ℓ κ δ = 0) :
    (resetDensity1 p_D ℓ κ δ x = resetParticular1Edge p_D ℓ x +
        resetConstA1 p_D ℓ κ δ * Real.exp (-x) + resetConstB1 p_D ℓ κ δ) ∧
      (resetDensity2 p_D ℓ κ δ x = resetParticular2Edge p_D ℓ x +
        resetConstA2 p_D ℓ κ δ * Real.exp x + resetConstB2 p_D ℓ κ δ) ∧
      HasDerivAt (resetDensity1Deriv p_D ℓ κ δ)
        (-resetDensity1Deriv p_D ℓ κ δ x - diffDensity p_D ℓ x) x ∧
      HasDerivAt (resetDensity2Deriv p_D ℓ κ δ)
        (resetDensity2Deriv p_D ℓ κ δ x - diffDensity p_D ℓ x) x := by
  have hκ1 : κ = δ * ℓ := by rw [lambda1Minus_def] at h1; linarith
  have hκ2 : κ = (1 - δ) * ℓ := by rw [lambda2Minus_def] at h2; linarith
  have hg1 : dimlessGrad1 κ ℓ δ = 1 := by
    rw [dimlessGrad1_def, hκ1]; field_simp [hδ0.ne', hℓ.ne']
  have hg2 : dimlessGrad2 κ ℓ δ = -1 := by
    rw [dimlessGrad2_def, hκ2]; field_simp [(sub_pos.mpr hδ1).ne', hℓ.ne']
  refine ⟨by rw [resetDensity1_def, resetParticular1_eq_edge h1, hg1, neg_one_mul],
    by rw [resetDensity2_def, resetParticular2_eq_edge h2, hg2, neg_neg, one_mul],
    by simpa [hg1] using hasDerivAt_resetDensity1Deriv (p_D := p_D) (x := x) hℓ hκ hδ0,
    by simpa [hg2] using hasDerivAt_resetDensity2Deriv (p_D := p_D) (x := x) hℓ hκ hδ1⟩

/-- Literal Case (ii)/(iii) region-2 particular solution printed in Appendix B
(`main.tex:802, 810`), which carries the opposite sign to `resetParticular2Edge`. -/
noncomputable def printedResetParticular2Edge (p_D ℓ x : ℝ) : ℝ :=
  (p_D / 2) * ((-2 * Real.exp x * (1 - x) + Real.exp (ℓ - x)) / (2 * (Real.exp ℓ - 1)))

theorem printedResetParticular2Edge_def (p_D ℓ x : ℝ) :
    printedResetParticular2Edge p_D ℓ x =
      (p_D / 2) * ((-2 * Real.exp x * (1 - x) + Real.exp (ℓ - x)) / (2 * (Real.exp ℓ - 1))) :=
  by rfl

theorem printedResetParticular2Edge_eq_neg (p_D ℓ x : ℝ) :
    printedResetParticular2Edge p_D ℓ x = -resetParticular2Edge p_D ℓ x := by
  rw [printedResetParticular2Edge_def, resetParticular2Edge_def]; ring

/-- Refutation of the printed Case (ii)/(iii) region-2 expression (`main.tex:802, 810`):
for `0 < p_D`, `0 < ℓ`, `δ < 1`, and `λ₂⁻ = 0`, adding any homogeneous solution
`A₂ e^x + B₂` yields `(P₂)'' + V'^[2] (P₂)' = +P_D ≠ -P_D`. -/
theorem printedResetParticular2Edge_ode_false {p_D ℓ κ δ : ℝ}
    (hp : 0 < p_D) (hℓ : 0 < ℓ) (hδ1 : δ < 1) (h2 : lambda2Minus ℓ κ δ = 0)
    (A₂ B₂ x : ℝ) :
    ¬ ∃ u' u'' : ℝ → ℝ,
      (∀ t, HasDerivAt
        (fun y ↦ printedResetParticular2Edge p_D ℓ y + A₂ * Real.exp y + B₂) (u' t) t) ∧
      (∀ t, HasDerivAt u' (u'' t) t) ∧
      u'' x + dimlessGrad2 κ ℓ δ * u' x = -diffDensity p_D ℓ x := by
  have hκeq : κ = (1 - δ) * ℓ := by rw [lambda2Minus_def] at h2; linarith
  have hg2 : dimlessGrad2 κ ℓ δ = -1 := by
    rw [dimlessGrad2_def, hκeq]; field_simp [(sub_pos.mpr hδ1).ne', hℓ.ne']
  let P : ℝ → ℝ := fun y ↦ printedResetParticular2Edge p_D ℓ y + A₂ * Real.exp y + B₂
  let P' : ℝ → ℝ := fun y ↦ -resetParticular2EdgeDeriv p_D ℓ y + A₂ * Real.exp y
  have hP' : ∀ t, HasDerivAt P (P' t) t := fun t ↦ by
    have hp_eq : printedResetParticular2Edge p_D ℓ = fun y ↦ -resetParticular2Edge p_D ℓ y :=
      funext (printedResetParticular2Edge_eq_neg p_D ℓ)
    have h1 := ((hasDerivAt_resetParticular2Edge p_D ℓ t).neg.fun_add
      ((Real.hasDerivAt_exp t).const_mul A₂)).add_const B₂
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [P, hp_eq])
  have hP'' : ∀ t, HasDerivAt P' (P' t + diffDensity p_D ℓ t) t := fun t ↦ by
    have h1 := (hasDerivAt_resetParticular2Edge_ode (p_D := p_D) hℓ.ne').neg.fun_add
      ((Real.hasDerivAt_exp t).const_mul A₂)
    exact (h1.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [P'])).congr_deriv (by dsimp [P']; ring)
  rintro ⟨u', u'', hu', hu'', hode⟩
  have hu'_eq : u' = P' := funext fun t ↦ (hu' t).unique (hP' t)
  have hu''_eq : u'' x = P' x + diffDensity p_D ℓ x := by
    have h := (hu'' x).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (congrFun hu'_eq t).symm)
    exact h.unique (hP'' x)
  rw [hu''_eq, hu'_eq, hg2] at hode
  linarith [diffDensity_pos hp hℓ x]

/-- Concrete standard-axioms witness showing the standing hypotheses of
`printedResetParticular2Edge_ode_false` are jointly satisfiable (`p_D = 1, ℓ = 2, κ = 1, δ = 1/2`)
while the printed formula fails the region-2 ODE on `(δℓ, ℓ)`. -/
theorem printedResetParticular2Edge_ode_false_witness :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      lambda2Minus 2 1 (1 / 2) = 0 ∧ (3 / 2 : ℝ) ∈ Set.Ioo ((1 / 2 : ℝ) * 2) 2 ∧
      ∀ A₂ B₂ : ℝ, ¬ ∃ u' u'' : ℝ → ℝ,
        (∀ t, HasDerivAt
          (fun y ↦ printedResetParticular2Edge 1 2 y + A₂ * Real.exp y + B₂) (u' t) t) ∧
        (∀ t, HasDerivAt u' (u'' t) t) ∧
        u'' (3 / 2) + dimlessGrad2 1 2 (1 / 2) * u' (3 / 2) = -diffDensity 1 2 (3 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, fun A₂ B₂ ↦
    printedResetParticular2Edge_ode_false (by norm_num) (by norm_num) (by norm_num)
      (by rw [lambda2Minus_def]; norm_num) A₂ B₂ (3 / 2)⟩
  · rw [lambda2Minus_def]; norm_num
  · constructor <;> norm_num

/-! ### Dimensionful bridge (`main.tex:224–270`, Eqs. `(5)`–`(8)`) -/

/-- Region-1 dimensionful resetting-phase probability density
$P_R^{[1]}(x_0) = \sigma^{-1} \tilde{P}_R^{[1]}(x_0 / \sigma)$. -/
noncomputable def dimfulResetDensity1 (p_D L a h D₀ r x₀ : ℝ) : ℝ :=
  resetDensity1 p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
    (x₀ / diffLengthScale D₀ r) / diffLengthScale D₀ r

theorem dimfulResetDensity1_def (p_D L a h D₀ r x₀ : ℝ) :
    dimfulResetDensity1 p_D L a h D₀ r x₀ =
      resetDensity1 p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
        (x₀ / diffLengthScale D₀ r) / diffLengthScale D₀ r := by rfl

/-- Region-2 dimensionful resetting-phase probability density
$P_R^{[2]}(x_0) = \sigma^{-1} \tilde{P}_R^{[2]}(x_0 / \sigma)$. -/
noncomputable def dimfulResetDensity2 (p_D L a h D₀ r x₀ : ℝ) : ℝ :=
  resetDensity2 p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
    (x₀ / diffLengthScale D₀ r) / diffLengthScale D₀ r

theorem dimfulResetDensity2_def (p_D L a h D₀ r x₀ : ℝ) :
    dimfulResetDensity2 p_D L a h D₀ r x₀ =
      resetDensity2 p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
        (x₀ / diffLengthScale D₀ r) / diffLengthScale D₀ r := by rfl

/-- Piecewise dimensionful resetting-phase probability density
$P_R(x_0) = \sigma^{-1} \tilde{P}_R(x_0 / \sigma)$. -/
noncomputable def dimfulResetDensity (p_D L a h D₀ r x₀ : ℝ) : ℝ :=
  resetDensity p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
    (x₀ / diffLengthScale D₀ r) / diffLengthScale D₀ r

theorem dimfulResetDensity_def (p_D L a h D₀ r x₀ : ℝ) :
    dimfulResetDensity p_D L a h D₀ r x₀ =
      resetDensity p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
        (x₀ / diffLengthScale D₀ r) / diffLengthScale D₀ r := by rfl

theorem dimfulResetDensity_apply {p_D L a h D₀ r x₀ : ℝ}
    (hL : 0 < L) (hD : 0 < D₀) (hr : 0 < r) :
    dimfulResetDensity p_D L a h D₀ r x₀ =
      if x₀ < a then dimfulResetDensity1 p_D L a h D₀ r x₀
      else dimfulResetDensity2 p_D L a h D₀ r x₀ := by
  have hσ := diffLengthScale_pos hD hr
  have h_apex : asymmetryParam a L * rescaledLength L D₀ r = a / diffLengthScale D₀ r := by
    rw [asymmetryParam_def, rescaledLength_def]; field_simp [hL.ne', hσ.ne']
  have hcmp : x₀ / diffLengthScale D₀ r < asymmetryParam a L * rescaledLength L D₀ r ↔ x₀ < a := by
    rw [h_apex]; exact div_lt_div_iff_of_pos_right hσ
  rw [dimfulResetDensity_def, resetDensity_apply, dimfulResetDensity1_def,
    dimfulResetDensity2_def]
  split_ifs with h1 h2 h2'
  · rfl
  · exact False.elim (h2 (hcmp.mp h1))
  · exact False.elim (h1 (hcmp.mpr h2'))
  · rfl

/-- Dimensionful diffusion-phase current $J_D(x_0) = \tau^{-1}\tilde{J}_D(x_0/\sigma)$. -/
noncomputable def dimfulDiffCurrent (p_D L D₀ r x₀ : ℝ) : ℝ :=
  r * diffCurrent p_D (rescaledLength L D₀ r) (x₀ / diffLengthScale D₀ r)

theorem dimfulDiffCurrent_def (p_D L D₀ r x₀ : ℝ) :
    dimfulDiffCurrent p_D L D₀ r x₀ =
      r * diffCurrent p_D (rescaledLength L D₀ r) (x₀ / diffLengthScale D₀ r) := by rfl

/-- Region-1 dimensionful resetting-phase current. -/
noncomputable def dimfulResetCurrent1 (p_D L a h D₀ r x₀ : ℝ) : ℝ :=
  r * resetCurrent1 p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
    (x₀ / diffLengthScale D₀ r)

theorem dimfulResetCurrent1_def (p_D L a h D₀ r x₀ : ℝ) :
    dimfulResetCurrent1 p_D L a h D₀ r x₀ =
      r * resetCurrent1 p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
        (x₀ / diffLengthScale D₀ r) := by rfl

/-- Region-2 dimensionful resetting-phase current. -/
noncomputable def dimfulResetCurrent2 (p_D L a h D₀ r x₀ : ℝ) : ℝ :=
  r * resetCurrent2 p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
    (x₀ / diffLengthScale D₀ r)

theorem dimfulResetCurrent2_def (p_D L a h D₀ r x₀ : ℝ) :
    dimfulResetCurrent2 p_D L a h D₀ r x₀ =
      r * resetCurrent2 p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
        (x₀ / diffLengthScale D₀ r) := by rfl

/-- Piecewise dimensionful resetting-phase current
$J_R(x_0) = \tau^{-1}\tilde{J}_R(x_0/\sigma)$. -/
noncomputable def dimfulResetCurrent (p_D L a h D₀ r x₀ : ℝ) : ℝ :=
  r * resetCurrent p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
    (x₀ / diffLengthScale D₀ r)

theorem dimfulResetCurrent_def (p_D L a h D₀ r x₀ : ℝ) :
    dimfulResetCurrent p_D L a h D₀ r x₀ =
      r * resetCurrent p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
        (x₀ / diffLengthScale D₀ r) := by rfl

/-- Dimensionful net current $J(x_0) = J_D(x_0) + J_R(x_0)$. -/
noncomputable def dimfulCurrent (p_D L a h D₀ r x₀ : ℝ) : ℝ :=
  dimfulDiffCurrent p_D L D₀ r x₀ + dimfulResetCurrent p_D L a h D₀ r x₀

theorem dimfulCurrent_def (p_D L a h D₀ r x₀ : ℝ) :
    dimfulCurrent p_D L a h D₀ r x₀ =
      dimfulDiffCurrent p_D L D₀ r x₀ + dimfulResetCurrent p_D L a h D₀ r x₀ := by rfl

theorem dimfulDiffDensity_scaling {p_D L D₀ r x₀ : ℝ} (hD : 0 < D₀) (hr : 0 < r) :
    diffLengthScale D₀ r * dimfulDiffDensity p_D L D₀ r x₀ =
      diffDensity p_D (rescaledLength L D₀ r) (x₀ / diffLengthScale D₀ r) := by
  rw [dimfulDiffDensity_def, mul_div_cancel₀ _ (diffLengthScale_pos hD hr).ne']

theorem dimfulResetDensity_scaling {p_D L a h D₀ r x₀ : ℝ} (hD : 0 < D₀) (hr : 0 < r) :
    diffLengthScale D₀ r * dimfulResetDensity p_D L a h D₀ r x₀ =
      resetDensity p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
        (x₀ / diffLengthScale D₀ r) := by
  rw [dimfulResetDensity_def, mul_div_cancel₀ _ (diffLengthScale_pos hD hr).ne']

theorem dimfulDiffCurrent_scaling {p_D L D₀ r x₀ : ℝ} (hr : 0 < r) :
    meanResetWaitTime r * dimfulDiffCurrent p_D L D₀ r x₀ =
      diffCurrent p_D (rescaledLength L D₀ r) (x₀ / diffLengthScale D₀ r) := by
  rw [dimfulDiffCurrent_def, meanResetWaitTime_def, one_div, inv_mul_cancel_left₀ hr.ne']

theorem dimfulResetCurrent_scaling {p_D L a h D₀ r x₀ : ℝ} (hr : 0 < r) :
    meanResetWaitTime r * dimfulResetCurrent p_D L a h D₀ r x₀ =
      resetCurrent p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
        (x₀ / diffLengthScale D₀ r) := by
  rw [dimfulResetCurrent_def, meanResetWaitTime_def, one_div, inv_mul_cancel_left₀ hr.ne']

/-- Fick's law `subeq:Current_DiffusionPhase`: $J_D(x_0) = -D_0 \partial_{x_0} P_D(x_0)$. -/
theorem dimfulDiffCurrent_eq_fick {p_D L D₀ r x₀ : ℝ} (hD : 0 < D₀) (hr : 0 < r) :
    HasDerivAt (dimfulDiffDensity p_D L D₀ r) (-dimfulDiffCurrent p_D L D₀ r x₀ / D₀) x₀ := by
  have hσ := diffLengthScale_pos hD hr
  have hσ2 : diffLengthScale D₀ r ^ 2 = D₀ / r := diffLengthScale_sq hD.le hr
  have hd_arg : HasDerivAt (fun t : ℝ ↦ t / diffLengthScale D₀ r) (1 / diffLengthScale D₀ r) x₀ :=
    (hasDerivAt_id x₀).div_const _
  have hd := ((hasDerivAt_diffDensity p_D (rescaledLength L D₀ r)
    (x₀ / diffLengthScale D₀ r)).comp x₀ hd_arg).div_const (diffLengthScale D₀ r)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    dimfulDiffDensity_def p_D L D₀ r y)).congr_deriv ?_
  rw [dimfulDiffCurrent_def]
  set jc := diffCurrent p_D (rescaledLength L D₀ r) (x₀ / diffLengthScale D₀ r)
  calc -jc * (1 / diffLengthScale D₀ r) / diffLengthScale D₀ r
      = -jc / diffLengthScale D₀ r ^ 2 := by ring
    _ = -jc / (D₀ / r) := by rw [hσ2]
    _ = -(r * jc) / D₀ := by field_simp [hD.ne', hr.ne']

/-- Region-1 current-density identity `subeq:Current_ResettingPhase`:
$J_R^{[1]}(x_0) = -D_0 \partial_{x_0} P_R^{[1]}(x_0) - (h/a) P_R^{[1]}(x_0)$. -/
theorem dimfulResetCurrent1_eq_fick {p_D L a h D₀ r x₀ : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hh : 0 < h) (hD : 0 < D₀) (hr : 0 < r) :
    HasDerivAt (dimfulResetDensity1 p_D L a h D₀ r)
      (-(dimfulResetCurrent1 p_D L a h D₀ r x₀ +
        (h / a) * dimfulResetDensity1 p_D L a h D₀ r x₀) / D₀) x₀ := by
  have hσ := diffLengthScale_pos hD hr
  have hσ2 : diffLengthScale D₀ r ^ 2 = D₀ / r := diffLengthScale_sq hD.le hr
  have hδ0 : 0 < asymmetryParam a L := by rw [asymmetryParam_def]; exact div_pos ha hL
  have hd_arg : HasDerivAt (fun t : ℝ ↦ t / diffLengthScale D₀ r) (1 / diffLengthScale D₀ r) x₀ :=
    (hasDerivAt_id x₀).div_const _
  have hd := ((hasDerivAt_resetDensity1 (p_D := p_D) (rescaledLength_pos hL hD hr)
    (couplingStrength_pos hh hD) hδ0).comp x₀ hd_arg).div_const (diffLengthScale D₀ r)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    dimfulResetDensity1_def p_D L a h D₀ r y)).congr_deriv ?_
  rw [dimfulResetCurrent1_def, dimfulResetDensity1_def, resetCurrent1_def, dimlessGrad1_def,
    couplingStrength_def, asymmetryParam_def, rescaledLength_def]
  set d1 := resetDensity1Deriv p_D (L / diffLengthScale D₀ r) (h / D₀) (a / L)
    (x₀ / diffLengthScale D₀ r)
  set p1 := resetDensity1 p_D (L / diffLengthScale D₀ r) (h / D₀) (a / L)
    (x₀ / diffLengthScale D₀ r)
  have h1 : d1 * (1 / diffLengthScale D₀ r) / diffLengthScale D₀ r = r * d1 / D₀ := by
    calc d1 * (1 / diffLengthScale D₀ r) / diffLengthScale D₀ r
        = d1 / diffLengthScale D₀ r ^ 2 := by ring
      _ = d1 / (D₀ / r) := by rw [hσ2]
      _ = r * d1 / D₀ := by field_simp [hD.ne', hr.ne']
  have h2 : r * ((h / D₀) / ((a / L) * (L / diffLengthScale D₀ r)) * p1) =
      (h / a) * (p1 / diffLengthScale D₀ r) := by
    have hDr : r * diffLengthScale D₀ r ^ 2 = D₀ := by rw [hσ2]; field_simp [hr.ne']
    calc r * ((h / D₀) / ((a / L) * (L / diffLengthScale D₀ r)) * p1)
        = (h * p1 / (a * diffLengthScale D₀ r)) * (r * diffLengthScale D₀ r ^ 2 / D₀) := by
            field_simp [hL.ne', ha.ne', hD.ne', hσ.ne']
      _ = (h / a) * (p1 / diffLengthScale D₀ r) := by
            rw [hDr, div_self hD.ne', mul_one]; ring
  have hrhs : -(r * (-d1 - (h / D₀) / ((a / L) * (L / diffLengthScale D₀ r)) * p1) +
      (h / a) * (p1 / diffLengthScale D₀ r)) / D₀ = r * d1 / D₀ := by
    rw [show r * (-d1 - (h / D₀) / ((a / L) * (L / diffLengthScale D₀ r)) * p1) =
        -r * d1 - r * ((h / D₀) / ((a / L) * (L / diffLengthScale D₀ r)) * p1) by ring, h2]
    ring
  rw [h1, hrhs]

/-- Region-2 current-density identity `subeq:Current_ResettingPhase`:
$J_R^{[2]}(x_0) = -D_0 \partial_{x_0} P_R^{[2]}(x_0) + \frac{h}{L - a} P_R^{[2]}(x_0)$. -/
theorem dimfulResetCurrent2_eq_fick {p_D L a h D₀ r x₀ : ℝ}
    (hL : 0 < L) (haL : a < L) (hh : 0 < h) (hD : 0 < D₀) (hr : 0 < r) :
    HasDerivAt (dimfulResetDensity2 p_D L a h D₀ r)
      (-(dimfulResetCurrent2 p_D L a h D₀ r x₀ -
        (h / (L - a)) * dimfulResetDensity2 p_D L a h D₀ r x₀) / D₀) x₀ := by
  have hσ := diffLengthScale_pos hD hr
  have hσ2 : diffLengthScale D₀ r ^ 2 = D₀ / r := diffLengthScale_sq hD.le hr
  have hδ1 : asymmetryParam a L < 1 := by rw [asymmetryParam_def, div_lt_one hL]; exact haL
  have hLa : L - a ≠ 0 := (sub_pos.mpr haL).ne'
  have hd_arg : HasDerivAt (fun t : ℝ ↦ t / diffLengthScale D₀ r) (1 / diffLengthScale D₀ r) x₀ :=
    (hasDerivAt_id x₀).div_const _
  have hd := ((hasDerivAt_resetDensity2 (p_D := p_D) (rescaledLength_pos hL hD hr)
    (couplingStrength_pos hh hD) hδ1).comp x₀ hd_arg).div_const (diffLengthScale D₀ r)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    dimfulResetDensity2_def p_D L a h D₀ r y)).congr_deriv ?_
  rw [dimfulResetCurrent2_def, dimfulResetDensity2_def, resetCurrent2_def, dimlessGrad2_def,
    couplingStrength_def, asymmetryParam_def, rescaledLength_def]
  set d2 := resetDensity2Deriv p_D (L / diffLengthScale D₀ r) (h / D₀) (a / L)
    (x₀ / diffLengthScale D₀ r)
  set p2 := resetDensity2 p_D (L / diffLengthScale D₀ r) (h / D₀) (a / L)
    (x₀ / diffLengthScale D₀ r)
  have h1 : d2 * (1 / diffLengthScale D₀ r) / diffLengthScale D₀ r = r * d2 / D₀ := by
    calc d2 * (1 / diffLengthScale D₀ r) / diffLengthScale D₀ r
        = d2 / diffLengthScale D₀ r ^ 2 := by ring
      _ = d2 / (D₀ / r) := by rw [hσ2]
      _ = r * d2 / D₀ := by field_simp [hD.ne', hr.ne']
  have h2 : r * ((-(h / D₀) / ((1 - a / L) * (L / diffLengthScale D₀ r))) * p2) =
      -((h / (L - a)) * (p2 / diffLengthScale D₀ r)) := by
    have hDr : r * diffLengthScale D₀ r ^ 2 = D₀ := by rw [hσ2]; field_simp [hr.ne']
    calc r * ((-(h / D₀) / ((1 - a / L) * (L / diffLengthScale D₀ r))) * p2)
        = -(h * p2 / ((L - a) * diffLengthScale D₀ r)) * (r * diffLengthScale D₀ r ^ 2 / D₀) := by
            field_simp [hL.ne', hLa, hD.ne', hσ.ne']
      _ = -((h / (L - a)) * (p2 / diffLengthScale D₀ r)) := by
            rw [hDr, div_self hD.ne', mul_one]; field_simp [hLa, hσ.ne']
  have hrhs : -(r * (-d2 - (-(h / D₀) / ((1 - a / L) * (L / diffLengthScale D₀ r))) * p2) -
      (h / (L - a)) * (p2 / diffLengthScale D₀ r)) / D₀ = r * d2 / D₀ := by
    rw [show r * (-d2 - (-(h / D₀) / ((1 - a / L) * (L / diffLengthScale D₀ r))) * p2) =
        -r * d2 - r * ((-(h / D₀) / ((1 - a / L) * (L / diffLengthScale D₀ r))) * p2) by ring, h2]
    ring
  rw [h1, hrhs]

theorem dimfulCurrent_add (p_D L a h D₀ r x₀ : ℝ) :
    dimfulDiffCurrent p_D L D₀ r x₀ + dimfulResetCurrent p_D L a h D₀ r x₀ =
      dimfulCurrent p_D L a h D₀ r x₀ := by rw [dimfulCurrent_def]

/-- Spatial constancy of the total dimensionful current `eq:continuityeq`:
$J(x_0) = r \tilde{J} = -r (\kappa / \ell) \Delta B$. -/
theorem dimfulCurrent_const {p_D L a h D₀ r x₀ : ℝ}
    (hL : 0 < L) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) :
    dimfulCurrent p_D L a h D₀ r x₀ =
      -r * (couplingStrength h D₀ / rescaledLength L D₀ r) *
        resetDeltaB p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L) := by
  have hδ := asymmetryParam_mem_Ioo ha0 haL
  have hcons := diffCurrent_add_resetCurrent (p_D := p_D)
    (rescaledLength_pos hL hD hr).ne' hδ.1.ne' (sub_pos.mpr hδ.2).ne'
    (κ := couplingStrength h D₀) (x := x₀ / diffLengthScale D₀ r)
  rw [dimfulCurrent_def, dimfulDiffCurrent_def, dimfulResetCurrent_def, ← mul_add, hcons]
  ring

theorem integral_dimfulDiffDensity {p_D L D₀ r : ℝ} (hL : 0 < L) (hD : 0 < D₀) (hr : 0 < r) :
    ∫ x₀ in (0 : ℝ)..L, dimfulDiffDensity p_D L D₀ r x₀ = p_D := by
  have hσ := diffLengthScale_pos hD hr
  rw [show dimfulDiffDensity p_D L D₀ r =
      fun x₀ ↦ diffDensity p_D (rescaledLength L D₀ r) (x₀ / diffLengthScale D₀ r) /
        diffLengthScale D₀ r from funext (dimfulDiffDensity_def p_D L D₀ r),
    intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div (fun x ↦ diffDensity p_D (rescaledLength L D₀ r) x) hσ.ne',
    zero_div, ← rescaledLength_def L D₀ r, smul_eq_mul,
    integral_diffDensity p_D (rescaledLength L D₀ r) (rescaledLength_pos hL hD hr).ne']
  field_simp [hσ.ne']

theorem integral_dimfulResetDensity {p_D L a h D₀ r : ℝ}
    (hL : 0 < L) (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) :
    ∫ x₀ in (0 : ℝ)..L, dimfulResetDensity p_D L a h D₀ r x₀ =
      resetProb p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L) := by
  have hσ := diffLengthScale_pos hD hr
  have hδ := asymmetryParam_mem_Ioo ha0 haL
  rw [show dimfulResetDensity p_D L a h D₀ r = fun x₀ ↦
      resetDensity p_D (rescaledLength L D₀ r) (couplingStrength h D₀) (asymmetryParam a L)
        (x₀ / diffLengthScale D₀ r) / diffLengthScale D₀ r from
      funext (dimfulResetDensity_def p_D L a h D₀ r),
    intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div (fun x ↦ resetDensity p_D (rescaledLength L D₀ r)
      (couplingStrength h D₀) (asymmetryParam a L) x) hσ.ne',
    zero_div, ← rescaledLength_def L D₀ r, smul_eq_mul,
    ← resetProb_eq_integral_resetDensity (rescaledLength_pos hL hD hr)
      (couplingStrength_pos hh hD) hδ.1 hδ.2]
  field_simp [hσ.ne']

end

end Papers.arxiv_2405_10698
