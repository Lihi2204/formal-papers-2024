module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TEWODROS AMDEBERHAN, KEN ONO, AJIT SINGH,
   "DERIVATIVES OF THETA FUNCTIONS AS TRACES OF PARTITION EISENSTEIN SERIES", arXiv:2407.08437,
   https://arxiv.org/abs/2407.08437, DOI: https://doi.org/10.1017/nmj.2024.30. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Papers.arxiv_2407_08437.Defs
import PaperLib.NumberTheory.ModularForms.EtaPartition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Explicit Eisenstein Identities, Ramanujan Differential Equations, and Quasimodular Structure

This module formalizes the classical Eisenstein series identities, Ramanujan's differential
equations `\eqref{diffeq}`, the level-one modular form reductions ($E_8, E_{10}, E_{12}, E_{14}$),
the Case-1 disproof of the printed typo $E_{14} = E_2^4 E_6$, and the weighted-degree
quasimodular polynomial structure for `eisensteinSeriesQ` and `partitionEisensteinTrace`.

## Main declarations

- `Papers.arxiv_2407_08437.bernoulli_four`, `Papers.arxiv_2407_08437.bernoulli_six`,
  `Papers.arxiv_2407_08437.bernoulli_eight`, `Papers.arxiv_2407_08437.bernoulli_ten`,
  `Papers.arxiv_2407_08437.bernoulli_twelve`, `Papers.arxiv_2407_08437.bernoulli_fourteen`:
  explicit even Bernoulli numbers $B_4, B_6, B_8, B_{10}, B_{12}, B_{14}$.
- `Papers.arxiv_2407_08437.eisensteinSeriesQ_one` through `eisensteinSeriesQ_seven`:
  explicit $q$-series formulas for $E_2, E_4, E_6, E_8, E_{10}, E_{12}, E_{14}$.
- `Papers.arxiv_2407_08437.qExpansion_E2_eq_eisensteinSeriesQ`,
  `Papers.arxiv_2407_08437.qExpansion_E_eq_eisensteinSeriesQ`,
  `Papers.arxiv_2407_08437.qExpansion_E₄_eq_eisensteinSeriesQ`,
  `Papers.arxiv_2407_08437.qExpansion_E₆_eq_eisensteinSeriesQ`: bridge from Mathlib's
  `qExpansion 1` on `ℍ` to formal `eisensteinSeriesQ ℂ`.
- `Papers.arxiv_2407_08437.qDeriv_eisensteinSeriesQ_one`,
  `Papers.arxiv_2407_08437.qDeriv_eisensteinSeriesQ_two`,
  `Papers.arxiv_2407_08437.qDeriv_eisensteinSeriesQ_three`: Ramanujan's differential
  equations `\eqref{diffeq}` over any commutative $\mathbb{Q}$-algebra.
- `Papers.arxiv_2407_08437.eisensteinSeriesQ_four_eq`,
  `Papers.arxiv_2407_08437.eisensteinSeriesQ_five_eq`,
  `Papers.arxiv_2407_08437.eisensteinSeriesQ_six_eq`,
  `Papers.arxiv_2407_08437.eisensteinSeriesQ_seven_eq`: level-1 modular form reductions.
- `Papers.arxiv_2407_08437.eisensteinSeriesQ_seven_ne_E2_pow_four_mul_E6`,
  `Papers.arxiv_2407_08437.eisensteinSeriesQ_seven_ne_E2_pow_four_mul_E6_rat`,
  `Papers.arxiv_2407_08437.qExpansion_E14_ne_E2_pow_four_mul_E₆`: Case-1 disproof of the
  printed $E_{14} = E_2^4 E_6$ typo in `Examples (3)`.
- `Papers.arxiv_2407_08437.eisensteinSeriesQ_eq_weighted_sum_E4_E6`,
  `Papers.arxiv_2407_08437.partitionEisensteinTrace_eq_weighted_poly`,
  `Papers.arxiv_2407_08437.adjoin_eisensteinSeriesQ_eq_algebra`,
  `Papers.arxiv_2407_08437.adjoin_eisensteinSeriesQ_eq`,
  `Papers.arxiv_2407_08437.adjoin_eisensteinSeriesQ_rat_eq`: weighted-degree polynomial
  structure of Eisenstein series and partition Eisenstein traces.

## Source correspondence

- `main.tex` (`arXiv:2407.08437`), Section 1 (lines 220–246 and
  line 347).

## Formalization Notes

- `main.tex:347` prints $E_{14} = E_2^4 E_6$ in `Examples (3)`; the true level-1 modular form
  identity is $E_{14} = E_4^2 E_6$ (`eisensteinSeriesQ_seven_eq`), and $E_{14} \neq E_2^4 E_6$
  is proved in `eisensteinSeriesQ_seven_ne_E2_pow_four_mul_E6`.
-/

public section

namespace Papers.arxiv_2407_08437

open PowerSeries PaperLib PaperLib.PowerSeries UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups

section BernoulliValues

/-- Explicit value $B_4 = -1/30$. -/
theorem bernoulli_four : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h2 : Nat.choose 5 2 = 10 := by decide
  have h3 : Nat.choose 5 3 = 10 := by decide
  simp [Finset.sum_range_succ] at h
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, h2, h3] at h
  linarith

/-- Explicit value $B_6 = 1/42$. -/
theorem bernoulli_six : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h2 : Nat.choose 7 2 = 21 := by decide
  have h3 : Nat.choose 7 3 = 35 := by decide
  have h4 : Nat.choose 7 4 = 35 := by decide
  have h5 : Nat.choose 7 5 = 21 := by decide
  simp [Finset.sum_range_succ] at h
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four,
    hb3, hb5, h2, h3, h4, h5] at h
  linarith

/-- Explicit value $B_8 = -1/30$. -/
theorem bernoulli_eight : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h2 : Nat.choose 9 2 = 36 := by decide
  have h3 : Nat.choose 9 3 = 84 := by decide
  have h4 : Nat.choose 9 4 = 126 := by decide
  have h5 : Nat.choose 9 5 = 126 := by decide
  have h6 : Nat.choose 9 6 = 84 := by decide
  have h7 : Nat.choose 9 7 = 36 := by decide
  simp [Finset.sum_range_succ] at h
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four,
    bernoulli_six, hb3, hb5, hb7, h2, h3, h4, h5, h6, h7] at h
  linarith

/-- Explicit value $B_{10} = 5/66$. -/
theorem bernoulli_ten : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h2 : Nat.choose 11 2 = 55 := by decide
  have h3 : Nat.choose 11 3 = 165 := by decide
  have h4 : Nat.choose 11 4 = 330 := by decide
  have h5 : Nat.choose 11 5 = 462 := by decide
  have h6 : Nat.choose 11 6 = 462 := by decide
  have h7 : Nat.choose 11 7 = 330 := by decide
  have h8 : Nat.choose 11 8 = 165 := by decide
  have h9 : Nat.choose 11 9 = 55 := by decide
  simp [Finset.sum_range_succ] at h
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four,
    bernoulli_six, bernoulli_eight, hb3, hb5, hb7, hb9, h2, h3, h4, h5, h6, h7, h8, h9] at h
  linarith

/-- Explicit value $B_{12} = -691/2730$. -/
theorem bernoulli_twelve : bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb11 : bernoulli 11 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h2 : Nat.choose 13 2 = 78 := by decide
  have h3 : Nat.choose 13 3 = 286 := by decide
  have h4 : Nat.choose 13 4 = 715 := by decide
  have h5 : Nat.choose 13 5 = 1287 := by decide
  have h6 : Nat.choose 13 6 = 1716 := by decide
  have h7 : Nat.choose 13 7 = 1716 := by decide
  have h8 : Nat.choose 13 8 = 1287 := by decide
  have h9 : Nat.choose 13 9 = 715 := by decide
  have h10 : Nat.choose 13 10 = 286 := by decide
  have h11 : Nat.choose 13 11 = 78 := by decide
  simp [Finset.sum_range_succ] at h
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four,
    bernoulli_six, bernoulli_eight, bernoulli_ten, hb3, hb5, hb7, hb9, hb11,
    h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h
  linarith

/-- Explicit value $B_{14} = 7/6$. -/
theorem bernoulli_fourteen : bernoulli 14 = 7 / 6 := by
  have h := sum_bernoulli 15
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb11 : bernoulli 11 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb13 : bernoulli 13 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h2 : Nat.choose 15 2 = 105 := by decide
  have h3 : Nat.choose 15 3 = 455 := by decide
  have h4 : Nat.choose 15 4 = 1365 := by decide
  have h5 : Nat.choose 15 5 = 3003 := by decide
  have h6 : Nat.choose 15 6 = 5005 := by decide
  have h7 : Nat.choose 15 7 = 6435 := by decide
  have h8 : Nat.choose 15 8 = 6435 := by decide
  have h9 : Nat.choose 15 9 = 5005 := by decide
  have h10 : Nat.choose 15 10 = 3003 := by decide
  have h11 : Nat.choose 15 11 = 1365 := by decide
  have h12 : Nat.choose 15 12 = 455 := by decide
  have h13 : Nat.choose 15 13 = 105 := by decide
  simp [Finset.sum_range_succ] at h
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four,
    bernoulli_six, bernoulli_eight, bernoulli_ten, bernoulli_twelve,
    hb3, hb5, hb7, hb9, hb11, hb13, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] at h
  linarith

end BernoulliValues

section ExplicitEisensteinSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Explicit $q$-series formula $E_2(q) = 1 - 24 \sum_{n \ge 1} \sigma_1(n) q^n$. -/
theorem eisensteinSeriesQ_one :
    eisensteinSeriesQ R 1 = 1 - C (24 : R) * TauCeti.divisorSumSeries 1 := by
  rw [eisensteinSeriesQ_of_pos R (by decide)]
  have hq : (4 * ((1 : ℕ) : ℚ) / bernoulli (2 * 1)) = (24 : ℚ) := by
    norm_num [bernoulli_two]
  rw [hq, map_ofNat]

/-- Explicit $q$-series formula $E_4(q) = 1 + 240 \sum_{n \ge 1} \sigma_3(n) q^n$. -/
theorem eisensteinSeriesQ_two :
    eisensteinSeriesQ R 2 = 1 + C (240 : R) * TauCeti.divisorSumSeries 3 := by
  rw [eisensteinSeriesQ_of_pos R (by decide)]
  have hq : (4 * ((2 : ℕ) : ℚ) / bernoulli (2 * 2)) = (-240 : ℚ) := by
    norm_num [bernoulli_four]
  rw [hq, map_neg, map_ofNat, map_neg, neg_mul, sub_neg_eq_add]

/-- Explicit $q$-series formula $E_6(q) = 1 - 504 \sum_{n \ge 1} \sigma_5(n) q^n$. -/
theorem eisensteinSeriesQ_three :
    eisensteinSeriesQ R 3 = 1 - C (504 : R) * TauCeti.divisorSumSeries 5 := by
  rw [eisensteinSeriesQ_of_pos R (by decide)]
  have hq : (4 * ((3 : ℕ) : ℚ) / bernoulli (2 * 3)) = (504 : ℚ) := by
    norm_num [bernoulli_six]
  rw [hq, map_ofNat]

/-- Explicit $q$-series formula $E_8(q) = 1 + 480 \sum_{n \ge 1} \sigma_7(n) q^n$. -/
theorem eisensteinSeriesQ_four :
    eisensteinSeriesQ R 4 = 1 + C (480 : R) * TauCeti.divisorSumSeries 7 := by
  rw [eisensteinSeriesQ_of_pos R (by decide)]
  have hq : (4 * ((4 : ℕ) : ℚ) / bernoulli (2 * 4)) = (-480 : ℚ) := by
    norm_num [bernoulli_eight]
  rw [hq, map_neg, map_ofNat, map_neg, neg_mul, sub_neg_eq_add]

/-- Explicit $q$-series formula $E_{10}(q) = 1 - 264 \sum_{n \ge 1} \sigma_9(n) q^n$. -/
theorem eisensteinSeriesQ_five :
    eisensteinSeriesQ R 5 = 1 - C (264 : R) * TauCeti.divisorSumSeries 9 := by
  rw [eisensteinSeriesQ_of_pos R (by decide)]
  have hq : (4 * ((5 : ℕ) : ℚ) / bernoulli (2 * 5)) = (264 : ℚ) := by
    norm_num [bernoulli_ten]
  rw [hq, map_ofNat]

/-- Explicit $q$-series formula
$E_{12}(q) = 1 + \frac{65520}{691} \sum_{n \ge 1} \sigma_{11}(n) q^n$. -/
theorem eisensteinSeriesQ_six :
    eisensteinSeriesQ R 6 =
      1 + C (algebraMap ℚ R (65520 / 691 : ℚ)) * TauCeti.divisorSumSeries 11 := by
  rw [eisensteinSeriesQ_of_pos R (by decide)]
  have hq : (4 * ((6 : ℕ) : ℚ) / bernoulli (2 * 6)) = -(65520 / 691 : ℚ) := by
    norm_num [bernoulli_twelve]
  rw [hq, map_neg, map_neg, neg_mul, sub_neg_eq_add]

/-- Explicit $q$-series formula $E_{14}(q) = 1 - 24 \sum_{n \ge 1} \sigma_{13}(n) q^n$. -/
theorem eisensteinSeriesQ_seven :
    eisensteinSeriesQ R 7 = 1 - C (24 : R) * TauCeti.divisorSumSeries 13 := by
  rw [eisensteinSeriesQ_of_pos R (by decide)]
  have hq : (4 * ((7 : ℕ) : ℚ) / bernoulli (2 * 7)) = (24 : ℚ) := by
    norm_num [bernoulli_fourteen]
  rw [hq, map_ofNat]

end ExplicitEisensteinSeries

section RationalDescent

private lemma map_qDeriv {R : Type*} [CommRing R] [Algebra ℚ R] (f : ℚ⟦X⟧) :
    (qDeriv ℚ f).map (algebraMap ℚ R) = qDeriv R (f.map (algebraMap ℚ R)) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_qDeriv, coeff_qDeriv, PowerSeries.coeff_map, map_nsmul]

private lemma qDeriv_eq_X_mul_derivative {R : Type*} [CommRing R] (f : R⟦X⟧) :
    qDeriv R f = PowerSeries.X * PowerSeries.derivative f := by
  ext n
  rcases n with _ | m
  · simp [PowerSeries.coeff_mul]
  · rw [coeff_qDeriv, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, nsmul_eq_mul,
      mul_comm]
    congr 1
    push_cast
    ring

end RationalDescent

section QExpansionBridge

/-- The `q`-expansion of Mathlib's `EisensteinSeries.E2` equals `eisensteinSeriesQ ℂ 1`. -/
theorem qExpansion_E2_eq_eisensteinSeriesQ :
    qExpansion 1 EisensteinSeries.E2 = eisensteinSeriesQ ℂ 1 := by
  rw [ModularForm.qExpansion_E2, eisensteinSeriesQ_one ℂ,
    show (24 : ℂ⟦X⟧) = C (24 : ℂ) from (map_ofNat C 24).symm]

/-- For every $k \ge 2$, the `q`-expansion of `ModularForm.E` of weight $2k$ equals
`eisensteinSeriesQ ℂ k`. -/
theorem qExpansion_E_eq_eisensteinSeriesQ {k : ℕ} (hk : 2 ≤ k) :
    qExpansion 1 (ModularForm.E (by omega : 3 ≤ 2 * k)) = eisensteinSeriesQ ℂ k := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by omega : 3 ≤ 2 * k) ⟨k, by omega⟩ m]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ite_eq_right hm, coeff_eisensteinSeriesQ_of_pos ℂ (by omega : 1 ≤ k)
      (Nat.pos_of_ne_zero hm)]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
      Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- The `q`-expansion of `ModularForm.E₄` equals `eisensteinSeriesQ ℂ 2`. -/
theorem qExpansion_E₄_eq_eisensteinSeriesQ :
    qExpansion 1 ModularForm.E₄ = eisensteinSeriesQ ℂ 2 :=
  qExpansion_E_eq_eisensteinSeriesQ (k := 2) (by decide)

/-- The `q`-expansion of `ModularForm.E₆` equals `eisensteinSeriesQ ℂ 3`. -/
theorem qExpansion_E₆_eq_eisensteinSeriesQ :
    qExpansion 1 ModularForm.E₆ = eisensteinSeriesQ ℂ 3 :=
  qExpansion_E_eq_eisensteinSeriesQ (k := 3) (by decide)

end QExpansionBridge

section RamanujanDiffEq

private lemma analyticAt_cuspFunction_E2 :
    AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
  analyticAt_cuspFunction_zero one_pos EisensteinSeries.E2_periodic E2_mdifferentiable
    EisensteinSeries.isBoundedAtImInfty_E2

private lemma analyticAt_cuspFunction_E₄ :
    AnalyticAt ℂ (cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ)) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL

private lemma analyticAt_cuspFunction_E₆ :
    AnalyticAt ℂ (cuspFunction 1 (ModularForm.E₆ : ℍ → ℂ)) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆ one_pos
    one_mem_strictPeriods_SL

private lemma qDeriv_eisensteinSeriesQ_one_complex :
    qDeriv ℂ (eisensteinSeriesQ ℂ 1) =
      C (algebraMap ℚ ℂ (1 / 12)) * (eisensteinSeriesQ ℂ 1 ^ 2 - eisensteinSeriesQ ℂ 2) := by
  have hD := ModularForm.qExpansion_normalizedDerivOfComplex
    EisensteinSeries.E2_periodic E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2
  rw [← qDeriv_eq_X_mul_derivative, qExpansion_E2_eq_eisensteinSeriesQ] at hD
  rw [← hD, Derivative.normalizedDerivOfComplex_E₂]
  have hE2sq : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 ^ 2)) 0 := by
    rw [pow_two, UpperHalfPlane.cuspFunction_mul analyticAt_cuspFunction_E2.continuousAt
      analyticAt_cuspFunction_E2.continuousAt]
    exact analyticAt_cuspFunction_E2.mul analyticAt_cuspFunction_E2
  have hsub : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 ^ 2 - (ModularForm.E₄ : ℍ → ℂ)))
      0 := by
    rw [UpperHalfPlane.cuspFunction_sub hE2sq.continuousAt analyticAt_cuspFunction_E₄.continuousAt]
    exact hE2sq.sub analyticAt_cuspFunction_E₄
  rw [UpperHalfPlane.qExpansion_smul hsub,
    UpperHalfPlane.qExpansion_sub hE2sq analyticAt_cuspFunction_E₄,
    TauCeti.UpperHalfPlane.qExpansion_pow analyticAt_cuspFunction_E2 2,
    qExpansion_E2_eq_eisensteinSeriesQ, qExpansion_E₄_eq_eisensteinSeriesQ,
    PowerSeries.smul_eq_C_mul]
  congr 1
  norm_num

private lemma qDeriv_eisensteinSeriesQ_two_complex :
    qDeriv ℂ (eisensteinSeriesQ ℂ 2) =
      C (algebraMap ℚ ℂ (1 / 3)) *
        (eisensteinSeriesQ ℂ 1 * eisensteinSeriesQ ℂ 2 - eisensteinSeriesQ ℂ 3) := by
  have hD := ModularForm.qExpansion_normalizedDerivOfComplex
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ one_mem_strictPeriods_SL)
    ModularForm.E₄.holo' (ModularFormClass.bdd_at_infty ModularForm.E₄)
  rw [← qDeriv_eq_X_mul_derivative, qExpansion_E₄_eq_eisensteinSeriesQ] at hD
  rw [← hD, Derivative.normalizedDerivOfComplex_E₄]
  have hE2E4 : AnalyticAt ℂ
      (cuspFunction 1 (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ))) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul analyticAt_cuspFunction_E2.continuousAt
      analyticAt_cuspFunction_E₄.continuousAt]
    exact analyticAt_cuspFunction_E2.mul analyticAt_cuspFunction_E₄
  have hsub : AnalyticAt ℂ (cuspFunction 1
      (EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) - (ModularForm.E₆ : ℍ → ℂ))) 0 := by
    rw [UpperHalfPlane.cuspFunction_sub hE2E4.continuousAt analyticAt_cuspFunction_E₆.continuousAt]
    exact hE2E4.sub analyticAt_cuspFunction_E₆
  rw [UpperHalfPlane.qExpansion_smul hsub,
    UpperHalfPlane.qExpansion_sub hE2E4 analyticAt_cuspFunction_E₆,
    UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_E2 analyticAt_cuspFunction_E₄,
    qExpansion_E2_eq_eisensteinSeriesQ, qExpansion_E₄_eq_eisensteinSeriesQ,
    qExpansion_E₆_eq_eisensteinSeriesQ, PowerSeries.smul_eq_C_mul]
  congr 1
  norm_num

private lemma qDeriv_eisensteinSeriesQ_three_complex :
    qDeriv ℂ (eisensteinSeriesQ ℂ 3) =
      C (algebraMap ℚ ℂ (1 / 2)) *
        (eisensteinSeriesQ ℂ 1 * eisensteinSeriesQ ℂ 3 - eisensteinSeriesQ ℂ 2 ^ 2) := by
  have hD := ModularForm.qExpansion_normalizedDerivOfComplex
    (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆ one_mem_strictPeriods_SL)
    ModularForm.E₆.holo' (ModularFormClass.bdd_at_infty ModularForm.E₆)
  rw [← qDeriv_eq_X_mul_derivative, qExpansion_E₆_eq_eisensteinSeriesQ] at hD
  rw [← hD, Derivative.normalizedDerivOfComplex_E₆]
  have hE2E6 : AnalyticAt ℂ
      (cuspFunction 1 (EisensteinSeries.E2 * (ModularForm.E₆ : ℍ → ℂ))) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul analyticAt_cuspFunction_E2.continuousAt
      analyticAt_cuspFunction_E₆.continuousAt]
    exact analyticAt_cuspFunction_E2.mul analyticAt_cuspFunction_E₆
  have hE4sq : AnalyticAt ℂ (cuspFunction 1 ((ModularForm.E₄ : ℍ → ℂ) ^ 2)) 0 := by
    rw [pow_two, UpperHalfPlane.cuspFunction_mul analyticAt_cuspFunction_E₄.continuousAt
      analyticAt_cuspFunction_E₄.continuousAt]
    exact analyticAt_cuspFunction_E₄.mul analyticAt_cuspFunction_E₄
  have hsub : AnalyticAt ℂ (cuspFunction 1
      (EisensteinSeries.E2 * (ModularForm.E₆ : ℍ → ℂ) - (ModularForm.E₄ : ℍ → ℂ) ^ 2)) 0 := by
    rw [UpperHalfPlane.cuspFunction_sub hE2E6.continuousAt hE4sq.continuousAt]
    exact hE2E6.sub hE4sq
  rw [UpperHalfPlane.qExpansion_smul hsub,
    UpperHalfPlane.qExpansion_sub hE2E6 hE4sq,
    UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_E2 analyticAt_cuspFunction_E₆,
    TauCeti.UpperHalfPlane.qExpansion_pow analyticAt_cuspFunction_E₄ 2,
    qExpansion_E2_eq_eisensteinSeriesQ, qExpansion_E₄_eq_eisensteinSeriesQ,
    qExpansion_E₆_eq_eisensteinSeriesQ, PowerSeries.smul_eq_C_mul]
  congr 1
  norm_num

/-- Ramanujan's first differential equation `\eqref{diffeq}`:
$D(E_2) = \frac{E_2^2 - E_4}{12}$. -/
theorem qDeriv_eisensteinSeriesQ_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    qDeriv R (eisensteinSeriesQ R 1) =
      C (algebraMap ℚ R (1 / 12)) * (eisensteinSeriesQ R 1 ^ 2 - eisensteinSeriesQ R 2) := by
  have hrat : qDeriv ℚ (eisensteinSeriesQ ℚ 1) =
      C (1 / 12 : ℚ) * (eisensteinSeriesQ ℚ 1 ^ 2 - eisensteinSeriesQ ℚ 2) := by
    apply PowerSeries.map_injective (algebraMap ℚ ℂ) (RingHom.injective (algebraMap ℚ ℂ))
    simp only [map_qDeriv, map_eisensteinSeriesQ, map_mul, map_sub, map_pow, PowerSeries.map_C]
    exact qDeriv_eisensteinSeriesQ_one_complex
  have hR := congrArg (PowerSeries.map (algebraMap ℚ R)) hrat
  simpa [map_qDeriv, map_eisensteinSeriesQ] using hR

/-- Ramanujan's second differential equation `\eqref{diffeq}`:
$D(E_4) = \frac{E_2 E_4 - E_6}{3}$. -/
theorem qDeriv_eisensteinSeriesQ_two (R : Type*) [CommRing R] [Algebra ℚ R] :
    qDeriv R (eisensteinSeriesQ R 2) =
      C (algebraMap ℚ R (1 / 3)) *
        (eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2 - eisensteinSeriesQ R 3) := by
  have hrat : qDeriv ℚ (eisensteinSeriesQ ℚ 2) =
      C (1 / 3 : ℚ) * (eisensteinSeriesQ ℚ 1 * eisensteinSeriesQ ℚ 2 - eisensteinSeriesQ ℚ 3) := by
    apply PowerSeries.map_injective (algebraMap ℚ ℂ) (RingHom.injective (algebraMap ℚ ℂ))
    simp only [map_qDeriv, map_eisensteinSeriesQ, map_mul, map_sub, PowerSeries.map_C]
    exact qDeriv_eisensteinSeriesQ_two_complex
  have hR := congrArg (PowerSeries.map (algebraMap ℚ R)) hrat
  simpa [map_qDeriv, map_eisensteinSeriesQ] using hR

/-- Ramanujan's third differential equation `\eqref{diffeq}`:
$D(E_6) = \frac{E_2 E_6 - E_4^2}{2}$. -/
theorem qDeriv_eisensteinSeriesQ_three (R : Type*) [CommRing R] [Algebra ℚ R] :
    qDeriv R (eisensteinSeriesQ R 3) =
      C (algebraMap ℚ R (1 / 2)) *
        (eisensteinSeriesQ R 1 * eisensteinSeriesQ R 3 - eisensteinSeriesQ R 2 ^ 2) := by
  have hrat : qDeriv ℚ (eisensteinSeriesQ ℚ 3) =
      C (1 / 2 : ℚ) *
        (eisensteinSeriesQ ℚ 1 * eisensteinSeriesQ ℚ 3 - eisensteinSeriesQ ℚ 2 ^ 2) := by
    apply PowerSeries.map_injective (algebraMap ℚ ℂ) (RingHom.injective (algebraMap ℚ ℂ))
    simp only [map_qDeriv, map_eisensteinSeriesQ, map_mul, map_sub, map_pow, PowerSeries.map_C]
    exact qDeriv_eisensteinSeriesQ_three_complex
  have hR := congrArg (PowerSeries.map (algebraMap ℚ R)) hrat
  simpa [map_qDeriv, map_eisensteinSeriesQ] using hR

end RamanujanDiffEq

section LevelOneReductions

private lemma coeff_zero_eisensteinSeriesQ {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    (eisensteinSeriesQ R k).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_eisensteinSeriesQ]

private lemma coeff_one_eisensteinSeriesQ_one {R : Type*} [CommRing R] [Algebra ℚ R] :
    (eisensteinSeriesQ R 1).coeff 1 = -(24 : R) := by
  rw [eisensteinSeriesQ_one, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    TauCeti.coeff_divisorSumSeries]
  norm_num [ArithmeticFunction.sigma_apply]

private lemma coeff_one_eisensteinSeriesQ_two {R : Type*} [CommRing R] [Algebra ℚ R] :
    (eisensteinSeriesQ R 2).coeff 1 = (240 : R) := by
  rw [eisensteinSeriesQ_two, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    TauCeti.coeff_divisorSumSeries]
  norm_num [ArithmeticFunction.sigma_apply]

private lemma coeff_one_eisensteinSeriesQ_three {R : Type*} [CommRing R] [Algebra ℚ R] :
    (eisensteinSeriesQ R 3).coeff 1 = -(504 : R) := by
  rw [eisensteinSeriesQ_three, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    TauCeti.coeff_divisorSumSeries]
  norm_num [ArithmeticFunction.sigma_apply]

private lemma coeff_one_eisensteinSeriesQ_six {R : Type*} [CommRing R] [Algebra ℚ R] :
    (eisensteinSeriesQ R 6).coeff 1 = algebraMap ℚ R (65520 / 691 : ℚ) := by
  rw [eisensteinSeriesQ_six, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    TauCeti.coeff_divisorSumSeries]
  norm_num [ArithmeticFunction.sigma_apply]

private lemma coeff_one_eisensteinSeriesQ_seven {R : Type*} [CommRing R] [Algebra ℚ R] :
    (eisensteinSeriesQ R 7).coeff 1 = -(24 : R) := by
  rw [eisensteinSeriesQ_seven, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    TauCeti.coeff_divisorSumSeries]
  norm_num [ArithmeticFunction.sigma_apply]

private lemma coeff_one_mul_of_coeff_zero_one {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hf0 : f.coeff 0 = 1) (hg0 : g.coeff 0 = 1) :
    (f * g).coeff 1 = f.coeff 1 + g.coeff 1 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [hf0, hg0, add_comm]

private lemma eisensteinSeriesQ_four_eq_complex :
    eisensteinSeriesQ ℂ 4 = eisensteinSeriesQ ℂ 2 ^ 2 := by
  let F : ModularForm 𝒮ℒ (8 : ℤ) :=
    ModularForm.E (by decide : 3 ≤ 8) - ModularForm.mcast (by decide) (ModularForm.E₄.pow 2)
  have hq : qExpansion 1 F = eisensteinSeriesQ ℂ 4 - eisensteinSeriesQ ℂ 2 ^ 2 := by
    simp only [F, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      qExpansion_E_eq_eisensteinSeriesQ (k := 4) (by decide), qExpansion_E₄_eq_eisensteinSeriesQ]
  have hord : (((8 / 12 : ℕ) : ℕ∞)) < (qExpansion 1 F).order := by
    refine lt_of_lt_of_le (by decide) (PowerSeries.nat_le_order _ 1 fun i hi ↦ ?_)
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [hq, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_eisensteinSeriesQ, one_pow, sub_self]
  have hF0 : F = 0 := ModularForm.sturm_bound_levelOne_nat hord
  have hq0 : qExpansion 1 F = 0 := by rw [hF0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
  exact sub_eq_zero.mp (hq ▸ hq0)

/-- Level-1 modular form identity $E_8(q) = E_4(q)^2$. -/
theorem eisensteinSeriesQ_four_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    eisensteinSeriesQ R 4 = eisensteinSeriesQ R 2 ^ 2 := by
  have hrat : eisensteinSeriesQ ℚ 4 = eisensteinSeriesQ ℚ 2 ^ 2 := by
    apply PowerSeries.map_injective (algebraMap ℚ ℂ) (RingHom.injective (algebraMap ℚ ℂ))
    simp only [map_eisensteinSeriesQ, map_pow]
    exact eisensteinSeriesQ_four_eq_complex
  have hR := congrArg (PowerSeries.map (algebraMap ℚ R)) hrat
  simpa [map_eisensteinSeriesQ] using hR

private lemma eisensteinSeriesQ_five_eq_complex :
    eisensteinSeriesQ ℂ 5 = eisensteinSeriesQ ℂ 2 * eisensteinSeriesQ ℂ 3 := by
  let F : ModularForm 𝒮ℒ (10 : ℤ) :=
    ModularForm.E (by decide : 3 ≤ 10) -
      ModularForm.mcast (by decide) (ModularForm.E₄.mul ModularForm.E₆)
  have hq : qExpansion 1 F =
      eisensteinSeriesQ ℂ 5 - eisensteinSeriesQ ℂ 2 * eisensteinSeriesQ ℂ 3 := by
    simp only [F, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      qExpansion_E_eq_eisensteinSeriesQ (k := 5) (by decide), qExpansion_E₄_eq_eisensteinSeriesQ,
      qExpansion_E₆_eq_eisensteinSeriesQ]
  have hord : (((10 / 12 : ℕ) : ℕ∞)) < (qExpansion 1 F).order := by
    refine lt_of_lt_of_le (by decide) (PowerSeries.nat_le_order _ 1 fun i hi ↦ ?_)
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [hq, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      constantCoeff_eisensteinSeriesQ, mul_one, sub_self]
  have hF0 : F = 0 := ModularForm.sturm_bound_levelOne_nat hord
  have hq0 : qExpansion 1 F = 0 := by rw [hF0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
  exact sub_eq_zero.mp (hq ▸ hq0)

/-- Level-1 modular form identity $E_{10}(q) = E_4(q) E_6(q)$. -/
theorem eisensteinSeriesQ_five_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    eisensteinSeriesQ R 5 = eisensteinSeriesQ R 2 * eisensteinSeriesQ R 3 := by
  have hrat : eisensteinSeriesQ ℚ 5 = eisensteinSeriesQ ℚ 2 * eisensteinSeriesQ ℚ 3 := by
    apply PowerSeries.map_injective (algebraMap ℚ ℂ) (RingHom.injective (algebraMap ℚ ℂ))
    simp only [map_eisensteinSeriesQ, map_mul]
    exact eisensteinSeriesQ_five_eq_complex
  have hR := congrArg (PowerSeries.map (algebraMap ℚ R)) hrat
  simpa [map_eisensteinSeriesQ] using hR

private lemma eisensteinSeriesQ_six_eq_complex :
    eisensteinSeriesQ ℂ 6 =
      C (algebraMap ℚ ℂ (250 / 691)) * eisensteinSeriesQ ℂ 3 ^ 2 +
        C (algebraMap ℚ ℂ (441 / 691)) * eisensteinSeriesQ ℂ 2 ^ 3 := by
  let F : ModularForm 𝒮ℒ (12 : ℤ) :=
    ModularForm.E (by decide : 3 ≤ 12) -
      ((250 / 691 : ℂ) • ModularForm.mcast (by decide) (ModularForm.E₆.pow 2) +
        (441 / 691 : ℂ) • ModularForm.mcast (by decide) (ModularForm.E₄.pow 3))
  have hq : qExpansion 1 F = eisensteinSeriesQ ℂ 6 -
      (C (algebraMap ℚ ℂ (250 / 691)) * eisensteinSeriesQ ℂ 3 ^ 2 +
        C (algebraMap ℚ ℂ (441 / 691)) * eisensteinSeriesQ ℂ 2 ^ 3) := by
    dsimp only [F]
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      qExpansion_E_eq_eisensteinSeriesQ (k := 6) (by decide), qExpansion_E₄_eq_eisensteinSeriesQ,
      qExpansion_E₆_eq_eisensteinSeriesQ, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    norm_num
  have hord : (((12 / 12 : ℕ) : ℕ∞)) < (qExpansion 1 F).order := by
    refine lt_of_lt_of_le (by decide) (PowerSeries.nat_le_order _ 2 fun i hi ↦ ?_)
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · rw [hq, map_sub, map_add, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
        map_pow, map_pow, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
        constantCoeff_eisensteinSeriesQ, constantCoeff_eisensteinSeriesQ,
        constantCoeff_eisensteinSeriesQ]
      norm_num
    · have hE3sq : (eisensteinSeriesQ ℂ 3 ^ 2).coeff 1 = -(1008 : ℂ) := by
        rw [pow_two, coeff_one_mul_of_coeff_zero_one (coeff_zero_eisensteinSeriesQ 3)
          (coeff_zero_eisensteinSeriesQ 3), coeff_one_eisensteinSeriesQ_three]
        norm_num
      have hE2sq : (eisensteinSeriesQ ℂ 2 ^ 2).coeff 0 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
          ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_eisensteinSeriesQ, one_pow]
      have hE2sq1 : (eisensteinSeriesQ ℂ 2 ^ 2).coeff 1 = (480 : ℂ) := by
        rw [pow_two, coeff_one_mul_of_coeff_zero_one (coeff_zero_eisensteinSeriesQ 2)
          (coeff_zero_eisensteinSeriesQ 2), coeff_one_eisensteinSeriesQ_two]
        norm_num
      have hE2cb : (eisensteinSeriesQ ℂ 2 ^ 3).coeff 1 = (720 : ℂ) := by
        rw [pow_succ, coeff_one_mul_of_coeff_zero_one hE2sq (coeff_zero_eisensteinSeriesQ 2),
          hE2sq1, coeff_one_eisensteinSeriesQ_two]
        norm_num
      rw [hq, map_sub, map_add, coeff_one_eisensteinSeriesQ_six,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hE3sq, hE2cb]
      norm_num
  have hF0 : F = 0 := ModularForm.sturm_bound_levelOne_nat hord
  have hq0 : qExpansion 1 F = 0 := by rw [hF0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
  exact sub_eq_zero.mp (hq ▸ hq0)

/-- Level-1 modular form identity
$E_{12}(q) = \frac{250}{691} E_6(q)^2 + \frac{441}{691} E_4(q)^3$. -/
theorem eisensteinSeriesQ_six_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    eisensteinSeriesQ R 6 =
      C (algebraMap ℚ R (250 / 691)) * eisensteinSeriesQ R 3 ^ 2 +
        C (algebraMap ℚ R (441 / 691)) * eisensteinSeriesQ R 2 ^ 3 := by
  have hrat : eisensteinSeriesQ ℚ 6 =
      C (250 / 691 : ℚ) * eisensteinSeriesQ ℚ 3 ^ 2 +
        C (441 / 691 : ℚ) * eisensteinSeriesQ ℚ 2 ^ 3 := by
    apply PowerSeries.map_injective (algebraMap ℚ ℂ) (RingHom.injective (algebraMap ℚ ℂ))
    simp only [map_eisensteinSeriesQ, map_add, map_mul, map_pow, PowerSeries.map_C]
    exact eisensteinSeriesQ_six_eq_complex
  have hR := congrArg (PowerSeries.map (algebraMap ℚ R)) hrat
  simpa [map_eisensteinSeriesQ] using hR

private lemma eisensteinSeriesQ_seven_eq_complex :
    eisensteinSeriesQ ℂ 7 = eisensteinSeriesQ ℂ 2 ^ 2 * eisensteinSeriesQ ℂ 3 := by
  let F : ModularForm 𝒮ℒ (14 : ℤ) :=
    ModularForm.E (by decide : 3 ≤ 14) -
      ModularForm.mcast (by decide) ((ModularForm.E₄.pow 2).mul ModularForm.E₆)
  have hq : qExpansion 1 F =
      eisensteinSeriesQ ℂ 7 - eisensteinSeriesQ ℂ 2 ^ 2 * eisensteinSeriesQ ℂ 3 := by
    simp only [F, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      qExpansion_E_eq_eisensteinSeriesQ (k := 7) (by decide), qExpansion_E₄_eq_eisensteinSeriesQ,
      qExpansion_E₆_eq_eisensteinSeriesQ]
  have hE2sq0 : (eisensteinSeriesQ ℂ 2 ^ 2).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_eisensteinSeriesQ, one_pow]
  have hord : (((14 / 12 : ℕ) : ℕ∞)) < (qExpansion 1 F).order := by
    refine lt_of_lt_of_le (by decide) (PowerSeries.nat_le_order _ 2 fun i hi ↦ ?_)
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · simp only [hq, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
        constantCoeff_eisensteinSeriesQ, one_pow, mul_one, sub_self]
    · have hE2sq1 : (eisensteinSeriesQ ℂ 2 ^ 2).coeff 1 = (480 : ℂ) := by
        rw [pow_two, coeff_one_mul_of_coeff_zero_one (coeff_zero_eisensteinSeriesQ 2)
          (coeff_zero_eisensteinSeriesQ 2), coeff_one_eisensteinSeriesQ_two]
        norm_num
      rw [hq, map_sub, coeff_one_eisensteinSeriesQ_seven,
        coeff_one_mul_of_coeff_zero_one hE2sq0 (coeff_zero_eisensteinSeriesQ 3),
        hE2sq1, coeff_one_eisensteinSeriesQ_three]
      norm_num
  have hF0 : F = 0 := ModularForm.sturm_bound_levelOne_nat hord
  have hq0 : qExpansion 1 F = 0 := by rw [hF0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
  exact sub_eq_zero.mp (hq ▸ hq0)

/-- Level-1 modular form identity $E_{14}(q) = E_4(q)^2 E_6(q)$. -/
theorem eisensteinSeriesQ_seven_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    eisensteinSeriesQ R 7 = eisensteinSeriesQ R 2 ^ 2 * eisensteinSeriesQ R 3 := by
  have hrat : eisensteinSeriesQ ℚ 7 = eisensteinSeriesQ ℚ 2 ^ 2 * eisensteinSeriesQ ℚ 3 := by
    apply PowerSeries.map_injective (algebraMap ℚ ℂ) (RingHom.injective (algebraMap ℚ ℂ))
    simp only [map_eisensteinSeriesQ, map_mul, map_pow]
    exact eisensteinSeriesQ_seven_eq_complex
  have hR := congrArg (PowerSeries.map (algebraMap ℚ R)) hrat
  simpa [map_eisensteinSeriesQ] using hR

end LevelOneReductions

section Disproof

/-- Case-1 disproof of the printed identity $E_{14} = E_2^4 E_6$ (`main.tex:347`):
over any nontrivial commutative $\mathbb{Q}$-algebra, the linear coefficients are $-24 \neq -600$.
-/
theorem eisensteinSeriesQ_seven_ne_E2_pow_four_mul_E6
    (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    eisensteinSeriesQ R 7 ≠ eisensteinSeriesQ R 1 ^ 4 * eisensteinSeriesQ R 3 := by
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  have h01 : (eisensteinSeriesQ R 1).coeff 0 = 1 := coeff_zero_eisensteinSeriesQ 1
  have h02 : (eisensteinSeriesQ R 1 ^ 2).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, h01, one_pow]
  have h03 : (eisensteinSeriesQ R 1 ^ 3).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, h01, one_pow]
  have h04 : (eisensteinSeriesQ R 1 ^ 4).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, h01, one_pow]
  have h12 : (eisensteinSeriesQ R 1 ^ 2).coeff 1 = -(48 : R) := by
    rw [pow_two, coeff_one_mul_of_coeff_zero_one h01 h01, coeff_one_eisensteinSeriesQ_one]
    ring
  have h13 : (eisensteinSeriesQ R 1 ^ 3).coeff 1 = -(72 : R) := by
    rw [pow_succ, coeff_one_mul_of_coeff_zero_one h02 h01, h12, coeff_one_eisensteinSeriesQ_one]
    ring
  have h14 : (eisensteinSeriesQ R 1 ^ 4).coeff 1 = -(96 : R) := by
    rw [pow_succ, coeff_one_mul_of_coeff_zero_one h03 h01, h13, coeff_one_eisensteinSeriesQ_one]
    ring
  rw [coeff_one_eisensteinSeriesQ_seven,
    coeff_one_mul_of_coeff_zero_one h04 (coeff_zero_eisensteinSeriesQ 3),
    h14, coeff_one_eisensteinSeriesQ_three] at hc
  have h576 : (576 : R) = 0 := by
    calc (576 : R) = -(24 : R) - (-(96 : R) + -(504 : R)) := by ring
      _ = 0 := by rw [hc, sub_self]
  have h10 : (1 : R) = 0 := by
    calc (1 : R) = algebraMap ℚ R (1 / 576 * 576) := by norm_num
      _ = algebraMap ℚ R (1 / 576) * (576 : R) := by rw [map_mul, map_ofNat]
      _ = 0 := by rw [h576, mul_zero]
  exact one_ne_zero h10

/-- Non-vacuity witness over $\mathbb{Q}$ for the Case-1 disproof of $E_{14} = E_2^4 E_6$. -/
theorem eisensteinSeriesQ_seven_ne_E2_pow_four_mul_E6_rat :
    eisensteinSeriesQ ℚ 7 ≠ eisensteinSeriesQ ℚ 1 ^ 4 * eisensteinSeriesQ ℚ 3 :=
  eisensteinSeriesQ_seven_ne_E2_pow_four_mul_E6 ℚ

/-- Analytic $q$-expansion disproof of $E_{14} = E_2^4 E_6$ on `ℍ`. -/
theorem qExpansion_E14_ne_E2_pow_four_mul_E₆ :
    qExpansion 1 (ModularForm.E (by decide : 3 ≤ 14)) ≠
      qExpansion 1 EisensteinSeries.E2 ^ 4 * qExpansion 1 ModularForm.E₆ := by
  rw [qExpansion_E_eq_eisensteinSeriesQ (k := 7) (by decide),
    qExpansion_E2_eq_eisensteinSeriesQ, qExpansion_E₆_eq_eisensteinSeriesQ]
  exact eisensteinSeriesQ_seven_ne_E2_pow_four_mul_E6 ℂ

end Disproof

section QuasimodularStructure

private lemma eisensteinSeriesQ_eq_weighted_sum_E4_E6_complex {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℕ × ℕ → ℂ,
      eisensteinSeriesQ ℂ k =
        ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
            (fun p ↦ 2 * p.1 + 3 * p.2 = k),
          C (c p) * eisensteinSeriesQ ℂ 2 ^ p.1 * eisensteinSeriesQ ℂ 3 ^ p.2 := by
  classical
  let E2k := ModularForm.E (by omega : 3 ≤ 2 * k)
  obtain ⟨P, hP⟩ := ModularForm.evalE₄E₆_surjective (DirectSum.of (ModularForm 𝒮ℒ) (2 * k : ℤ) E2k)
  let c : ℕ × ℕ → ℂ := fun p ↦ P.coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2)
  refine ⟨c, ?_⟩
  have hcomp :
      DirectSum.of (ModularForm 𝒮ℒ) (2 * k : ℤ) E2k =
        ∑ d ∈ P.support with 2 * d 0 + 3 * d 1 = k,
          P.coeff d • (DirectSum.of (ModularForm 𝒮ℒ) 4 ModularForm.E₄ ^ d 0 *
            DirectSum.of (ModularForm 𝒮ℒ) 6 ModularForm.E₆ ^ d 1) := by
    have hP' : DirectSum.of (ModularForm 𝒮ℒ) (2 * k : ℤ) E2k =
        ∑ d ∈ P.support, P.coeff d •
          (DirectSum.of (ModularForm 𝒮ℒ) 4 ModularForm.E₄ ^ d 0 *
            DirectSum.of (ModularForm 𝒮ℒ) 6 ModularForm.E₆ ^ d 1) := by
      rw [← hP]
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MvPolynomial.monomial_fin_two, mul_assoc, map_mul,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_mul, map_pow, map_pow,
        ModularForm.evalE₄E₆_X_zero, ModularForm.evalE₄E₆_X_one]
    have h2k : E2k =
        (∑ d ∈ P.support with 2 * d 0 + 3 * d 1 = k,
          P.coeff d • (DirectSum.of (ModularForm 𝒮ℒ) 4 ModularForm.E₄ ^ d 0 *
            DirectSum.of (ModularForm 𝒮ℒ) 6 ModularForm.E₆ ^ d 1)) (2 * k : ℤ) := by
      have h0 := congrArg (fun x : DirectSum ℤ (ModularForm 𝒮ℒ) ↦ x (2 * k : ℤ)) hP'
      have hsum_apply :
          (∑ d ∈ P.support, P.coeff d •
              (DirectSum.of (ModularForm 𝒮ℒ) 4 ModularForm.E₄ ^ d 0 *
                DirectSum.of (ModularForm 𝒮ℒ) 6 ModularForm.E₆ ^ d 1)) (2 * k : ℤ) =
            ∑ d ∈ P.support,
              (P.coeff d • (DirectSum.of (ModularForm 𝒮ℒ) 4 ModularForm.E₄ ^ d 0 *
                DirectSum.of (ModularForm 𝒮ℒ) 6 ModularForm.E₆ ^ d 1)) (2 * k : ℤ) :=
        DirectSum.sum_apply _ _ _
      rw [DirectSum.of_eq_same, hsum_apply,
        ← Finset.sum_filter_add_sum_filter_not P.support (fun d ↦ 2 * d 0 + 3 * d 1 = k)] at h0
      have hzero :
          ∑ d ∈ P.support.filter (fun d ↦ ¬ 2 * d 0 + 3 * d 1 = k),
            (P.coeff d • (DirectSum.of (ModularForm 𝒮ℒ) 4 ModularForm.E₄ ^ d 0 *
              DirectSum.of (ModularForm 𝒮ℒ) 6 ModularForm.E₆ ^ d 1)) (2 * k : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hne : 2 * d 0 + 3 * d 1 ≠ k := (Finset.mem_filter.mp hd).2
        rw [DirectSum.smul_apply, DirectSum.ofPow, DirectSum.ofPow, DirectSum.of_mul_of,
          DirectSum.of_eq_of_ne _ _ _ (by simp only [Int.nsmul_eq_mul]; omega), smul_zero]
      rw [hzero, add_zero] at h0
      simpa [DirectSum.sum_apply] using h0
    have h_of_eq : ∀ {a b : ℤ} (_ : a = b) (c : ℂ) (y : ModularForm 𝒮ℒ a),
        DirectSum.of (ModularForm 𝒮ℒ) b ((c • DirectSum.of (ModularForm 𝒮ℒ) a y) b) =
          c • DirectSum.of (ModularForm 𝒮ℒ) a y := by
      rintro a _ rfl c y
      rw [DirectSum.smul_apply, DirectSum.of_eq_same, DirectSum.of_smul]
    have hsum :
        ∀ d ∈ P.support.filter (fun d ↦ 2 * d 0 + 3 * d 1 = k),
          DirectSum.of (ModularForm 𝒮ℒ) (2 * k : ℤ)
              ((P.coeff d • (DirectSum.of (ModularForm 𝒮ℒ) 4 ModularForm.E₄ ^ d 0 *
                DirectSum.of (ModularForm 𝒮ℒ) 6 ModularForm.E₆ ^ d 1)) (2 * k : ℤ)) =
            P.coeff d • (DirectSum.of (ModularForm 𝒮ℒ) 4 ModularForm.E₄ ^ d 0 *
              DirectSum.of (ModularForm 𝒮ℒ) 6 ModularForm.E₆ ^ d 1) := by
      intro d hd
      have heq : 2 * d 0 + 3 * d 1 = k := (Finset.mem_filter.mp hd).2
      rw [DirectSum.ofPow, DirectSum.ofPow, DirectSum.of_mul_of]
      exact h_of_eq (by simp only [Int.nsmul_eq_mul]; omega) _ _
    conv_lhs => rw [h2k]
    rw [DirectSum.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun d hd ↦ hsum d hd
  have hqexp := congrArg (ModularForm.qExpansionAlgHom 1 one_pos one_mem_strictPeriods_SL) hcomp
  rw [ModularForm.qExpansionAlgHom_apply, qExpansion_E_eq_eisensteinSeriesQ hk] at hqexp
  rw [hqexp, map_sum]
  let S := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
    (fun p ↦ 2 * p.1 + 3 * p.2 = k)
  have hmap :
      (∑ d ∈ P.support with 2 * d 0 + 3 * d 1 = k,
          ModularForm.qExpansionAlgHom 1 one_pos one_mem_strictPeriods_SL
            (P.coeff d • (DirectSum.of (ModularForm 𝒮ℒ) 4 ModularForm.E₄ ^ d 0 *
              DirectSum.of (ModularForm 𝒮ℒ) 6 ModularForm.E₆ ^ d 1))) =
        ∑ d ∈ P.support with 2 * d 0 + 3 * d 1 = k,
          C (c (d 0, d 1)) * eisensteinSeriesQ ℂ 2 ^ d 0 * eisensteinSeriesQ ℂ 3 ^ d 1 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, map_mul, map_pow, map_pow,
      ModularForm.qExpansionAlgHom_apply, ModularForm.qExpansionAlgHom_apply,
      qExpansion_E₄_eq_eisensteinSeriesQ, qExpansion_E₆_eq_eisensteinSeriesQ,
      PowerSeries.smul_eq_C_mul, mul_assoc]
    congr 2
    have hd_eq : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1) = d := by
      ext i
      fin_cases i <;> simp
    simp [c, hd_eq]
  rw [hmap]
  have hbij :
      (∑ d ∈ P.support with 2 * d 0 + 3 * d 1 = k,
          C (c (d 0, d 1)) * eisensteinSeriesQ ℂ 2 ^ d 0 * eisensteinSeriesQ ℂ 3 ^ d 1) =
        ∑ p ∈ S.filter (fun p ↦ Finsupp.single 0 p.1 + Finsupp.single 1 p.2 ∈ P.support),
          C (c p) * eisensteinSeriesQ ℂ 2 ^ p.1 * eisensteinSeriesQ ℂ 3 ^ p.2 := by
    refine Finset.sum_bij (fun d _ ↦ (d 0, d 1)) (fun d hd ↦ ?_) (fun d₁ _ d₂ _ h ↦ ?_)
      (fun p hp ↦ ?_) (fun d _ ↦ rfl)
    · rw [Finset.mem_filter] at hd
      have hd_eq : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1) = d := by
        ext i; fin_cases i <;> simp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, hd.2⟩, ?_⟩
      · constructor <;> exact Finset.mem_range.mpr (by omega)
      · simpa only [hd_eq] using hd.1
    · ext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · rw [Finset.mem_filter] at hp
      have hpS := Finset.mem_filter.mp hp.1
      refine ⟨Finsupp.single 0 p.1 + Finsupp.single 1 p.2, Finset.mem_filter.mpr ⟨hp.2, ?_⟩, ?_⟩
      · simpa using hpS.2
      · ext <;> simp
  rw [hbij]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpn ↦ ?_
  have hnot : Finsupp.single (0 : Fin 2) p.1 + Finsupp.single (1 : Fin 2) p.2 ∉ P.support := by
    intro hmem
    exact hpn (Finset.mem_filter.mpr ⟨hp, hmem⟩)
  have hcz : c p = 0 := MvPolynomial.notMem_support_iff.mp hnot
  simp [hcz]

private lemma eisensteinSeriesQ_eq_weighted_sum_E4_E6_rat {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℕ × ℕ → ℚ,
      eisensteinSeriesQ ℚ k =
        ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
            (fun p ↦ 2 * p.1 + 3 * p.2 = k),
          C (c p) * eisensteinSeriesQ ℚ 2 ^ p.1 * eisensteinSeriesQ ℚ 3 ^ p.2 := by
  obtain ⟨cℂ, hcℂ⟩ := eisensteinSeriesQ_eq_weighted_sum_E4_E6_complex hk
  have hinj : LinearMap.ker (Algebra.linearMap ℚ ℂ) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap ℚ ℂ))
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ) hinj
  have hπ_rat (q : ℚ) : π (algebraMap ℚ ℂ q) = q :=
    congrArg (fun f : ℚ →ₗ[ℚ] ℚ ↦ f q) hπ
  refine ⟨fun p ↦ π (cℂ p), ?_⟩
  ext n
  have hcn := congrArg (fun f : ℂ⟦X⟧ ↦ π (f.coeff n)) hcℂ
  simp only [map_sum] at hcn
  rw [← PowerSeries.map_eisensteinSeriesQ (algebraMap ℚ ℂ) k, PowerSeries.coeff_map, hπ_rat] at hcn
  rw [hcn, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hprod : eisensteinSeriesQ ℂ 2 ^ p.1 * eisensteinSeriesQ ℂ 3 ^ p.2 =
      (eisensteinSeriesQ ℚ 2 ^ p.1 * eisensteinSeriesQ ℚ 3 ^ p.2).map (algebraMap ℚ ℂ) := by
    simp only [map_mul, map_pow, map_eisensteinSeriesQ]
  rw [mul_assoc, mul_assoc, hprod, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, mul_comm (cℂ p), ← Algebra.smul_def, π.map_smul, smul_eq_mul, mul_comm]

/-- Weight-$2k$ Eisenstein series $E_{2k}(q)$ ($k \ge 2$) as a weighted-homogeneous polynomial
in $E_4(q)$ and $E_6(q)$ with rational coefficients (`main.tex:244`). -/
theorem eisensteinSeriesQ_eq_weighted_sum_E4_E6
    (R : Type*) [CommRing R] [Algebra ℚ R] {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℕ × ℕ → ℚ,
      eisensteinSeriesQ R k =
        ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
            (fun p ↦ 2 * p.1 + 3 * p.2 = k),
          C (algebraMap ℚ R (c p)) * eisensteinSeriesQ R 2 ^ p.1 *
            eisensteinSeriesQ R 3 ^ p.2 := by
  obtain ⟨c, hc⟩ := eisensteinSeriesQ_eq_weighted_sum_E4_E6_rat hk
  refine ⟨c, ?_⟩
  have hR := congrArg (PowerSeries.map (algebraMap ℚ R)) hc
  simpa [map_sum, map_mul, map_pow, PowerSeries.map_C, map_eisensteinSeriesQ] using hR

private def weightTriples (t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (t + 1) ×ˢ Finset.range (t + 1) ×ˢ Finset.range (t + 1)).filter
    (fun p ↦ p.1 + 2 * p.2.1 + 3 * p.2.2 = t)

private lemma mem_weightTriples_iff {t : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ weightTriples t ↔ p.1 + 2 * p.2.1 + 3 * p.2.2 = t := by
  simp only [weightTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩

private def IsWeightedPoly (R : Type*) [CommRing R] [Algebra ℚ R] (w : ℕ) (f : R⟦X⟧) : Prop :=
  ∃ K : ℕ × ℕ × ℕ → R,
    f = ∑ p ∈ weightTriples w,
      C (K p) * eisensteinSeriesQ R 1 ^ p.1 *
        eisensteinSeriesQ R 2 ^ p.2.1 * eisensteinSeriesQ R 3 ^ p.2.2

private lemma isWeightedPoly_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsWeightedPoly R 0 1 := by
  refine ⟨fun p ↦ if p = (0, 0, 0) then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single_of_mem (0, 0, 0) (mem_weightTriples_iff.mpr (by decide))]
  · simp
  · intro p _ hne
    simp [hne]

private lemma isWeightedPoly_C_mul {R : Type*} [CommRing R] [Algebra ℚ R] {w : ℕ}
    {f : R⟦X⟧} (c : R) (hf : IsWeightedPoly R w f) :
    IsWeightedPoly R w (C c * f) := by
  obtain ⟨K, rfl⟩ := hf
  refine ⟨fun p ↦ c * K p, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_mul]
  ring

private lemma isWeightedPoly_add {R : Type*} [CommRing R] [Algebra ℚ R] {w : ℕ}
    {f g : R⟦X⟧} (hf : IsWeightedPoly R w f) (hg : IsWeightedPoly R w g) :
    IsWeightedPoly R w (f + g) := by
  obtain ⟨K₁, rfl⟩ := hf
  obtain ⟨K₂, rfl⟩ := hg
  refine ⟨fun p ↦ K₁ p + K₂ p, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_add]
  ring

private lemma isWeightedPoly_sum {ι R : Type*} [CommRing R] [Algebra ℚ R] {w : ℕ}
    (s : Finset ι) (f : ι → R⟦X⟧) (hf : ∀ i ∈ s, IsWeightedPoly R w (f i)) :
    IsWeightedPoly R w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isWeightedPoly_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isWeightedPoly_mul {R : Type*} [CommRing R] [Algebra ℚ R] {w₁ w₂ : ℕ}
    {f g : R⟦X⟧} (hf : IsWeightedPoly R w₁ f) (hg : IsWeightedPoly R w₂ g) :
    IsWeightedPoly R (w₁ + w₂) (f * g) := by
  classical
  obtain ⟨K₁, rfl⟩ := hf
  obtain ⟨K₂, rfl⟩ := hg
  let addT : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun p q ↦ (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)
  let K : ℕ × ℕ × ℕ → R := fun r ↦
    ∑ p ∈ weightTriples w₁, ∑ q ∈ weightTriples w₂,
      if addT p q = r then K₁ p * K₂ q else 0
  refine ⟨K, ?_⟩
  let M : ℕ × ℕ × ℕ → R⟦X⟧ := fun p ↦
    eisensteinSeriesQ R 1 ^ p.1 * eisensteinSeriesQ R 2 ^ p.2.1 * eisensteinSeriesQ R 3 ^ p.2.2
  have hM_mul (p q : ℕ × ℕ × ℕ) : M p * M q = M (addT p q) := by
    simp only [M, addT, pow_add]
    ring
  have hassoc (c : R) (p : ℕ × ℕ × ℕ) :
      C c * eisensteinSeriesQ R 1 ^ p.1 * eisensteinSeriesQ R 2 ^ p.2.1 *
          eisensteinSeriesQ R 3 ^ p.2.2 =
        C c * M p := by
    simp only [M]
    ring
  simp_rw [hassoc]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hL :
      (∑ p ∈ weightTriples w₁, ∑ q ∈ weightTriples w₂, (C (K₁ p) * M p) * (C (K₂ q) * M q)) =
        ∑ p ∈ weightTriples w₁, ∑ q ∈ weightTriples w₂, C (K₁ p * K₂ q) * M (addT p q) := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← hM_mul, map_mul]
    ring
  rw [hL]
  have hR :
      (∑ r ∈ weightTriples (w₁ + w₂), C (K r) * M r) =
        ∑ r ∈ weightTriples (w₁ + w₂), ∑ p ∈ weightTriples w₁, ∑ q ∈ weightTriples w₂,
          if addT p q = r then C (K₁ p * K₂ q) * M (addT p q) else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [K, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with h
    · rw [h]
    · simp
  rw [hR]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hmem : addT p q ∈ weightTriples (w₁ + w₂) := by
    rw [mem_weightTriples_iff] at hp hq ⊢
    simp only [addT]
    omega
  rw [Finset.sum_ite_eq, ite_eq_left hmem]

private lemma isWeightedPoly_pow {R : Type*} [CommRing R] [Algebra ℚ R] {w : ℕ}
    {f : R⟦X⟧} (hf : IsWeightedPoly R w f) (m : ℕ) :
    IsWeightedPoly R (m * w) (f ^ m) := by
  induction m with
  | zero =>
    simpa using isWeightedPoly_one R
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isWeightedPoly_mul ih hf

private lemma isWeightedPoly_eisensteinSeriesQ_pos (R : Type*) [CommRing R] [Algebra ℚ R]
    {k : ℕ} (hk : 1 ≤ k) : IsWeightedPoly R k (eisensteinSeriesQ R k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨fun p ↦ if p = (1, 0, 0) then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem (1, 0, 0) (mem_weightTriples_iff.mpr (by decide))]
    · simp
    · intro p _ hne
      simp [hne]
  · obtain ⟨c, hc⟩ := eisensteinSeriesQ_eq_weighted_sum_E4_E6 R hk2
    refine ⟨fun p ↦ if p.1 = 0 then algebraMap ℚ R (c (p.2.1, p.2.2)) else 0, ?_⟩
    rw [hc, ← Finset.sum_filter_add_sum_filter_not (weightTriples k) (fun p ↦ p.1 = 0)]
    have hzero :
        (∑ p ∈ (weightTriples k).filter (fun p ↦ ¬ p.1 = 0),
          C (if p.1 = 0 then algebraMap ℚ R (c (p.2.1, p.2.2)) else 0) *
            eisensteinSeriesQ R 1 ^ p.1 * eisensteinSeriesQ R 2 ^ p.2.1 *
            eisensteinSeriesQ R 3 ^ p.2.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : p.1 ≠ 0 := (Finset.mem_filter.mp hp).2
      simp [hne]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun q _ ↦ (0, q.1, q.2)) (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_)
      (fun p hp ↦ ?_) (fun q hq ↦ ?_)
    · rw [Finset.mem_filter] at hq
      exact Finset.mem_filter.mpr ⟨mem_weightTriples_iff.mpr (by simpa using hq.2), rfl⟩
    · exact Prod.ext (congrArg (fun x ↦ x.2.1) h) (congrArg (fun x ↦ x.2.2) h)
    · rw [Finset.mem_filter] at hp
      have hpw := mem_weightTriples_iff.mp hp.1
      have hp1 : p.1 = 0 := hp.2
      refine ⟨(p.2.1, p.2.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, ?_⟩
      · constructor <;> exact Finset.mem_range.mpr (by omega)
      · omega
      · ext <;> simp [hp1]
    · simp

private lemma isWeightedPoly_prod {ι R : Type*} [CommRing R] [Algebra ℚ R]
    (s : Finset ι) (w : ι → ℕ) (f : ι → R⟦X⟧)
    (hf : ∀ i ∈ s, IsWeightedPoly R (w i) (f i)) :
    IsWeightedPoly R (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isWeightedPoly_one R
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact isWeightedPoly_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_Icc_count_mul {t : ℕ} (m : Multiset ℕ) (hm : ∀ i ∈ m, i ∈ Finset.Icc 1 t) :
    ∑ k ∈ Finset.Icc 1 t, m.count k * k = m.sum := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha : a ∈ Finset.Icc 1 t := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ i ∈ m, i ∈ Finset.Icc 1 t := fun i hi ↦ hm i (Multiset.mem_cons_of_mem hi)
    simp only [Multiset.count_cons, Multiset.sum_cons, add_mul, Finset.sum_add_distrib,
      ih hm', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', ha, ↓reduceIte]
    ring

private lemma sum_Icc_partMultiplicity_mul {t : ℕ} (μ : t.Partition) :
    ∑ k ∈ Finset.Icc 1 t, TauCeti.partMultiplicity μ k * k = t := by
  simp_rw [TauCeti.partMultiplicity_eq_count]
  rw [sum_Icc_count_mul, μ.parts_sum]
  intro i hi
  exact Finset.mem_Icc.mpr ⟨μ.parts_pos hi, μ.parts_sum ▸ Multiset.le_sum_of_mem hi⟩

/-- Ramanujan's weighted-degree quasimodular polynomial claim (`main.tex:229-230`):
every weight-$2t$ partition Eisenstein trace $\mathrm{Tr}_t(\phi; q)$ is a weighted-homogeneous
polynomial of weighted degree $t$ in $E_2(q)$, $E_4(q)$, and $E_6(q)$ (where
$\mathrm{wt}(E_2) = 1$, $\mathrm{wt}(E_4) = 2$, $\mathrm{wt}(E_6) = 3$). -/
theorem partitionEisensteinTrace_eq_weighted_poly
    (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ) (φ : t.Partition → R) :
    ∃ K : ℕ × ℕ × ℕ → R,
      partitionEisensteinTrace R t φ =
        ∑ p ∈ (Finset.range (t + 1) ×ˢ Finset.range (t + 1) ×ˢ Finset.range (t + 1)).filter
            (fun p ↦ p.1 + 2 * p.2.1 + 3 * p.2.2 = t),
          C (K p) * eisensteinSeriesQ R 1 ^ p.1 *
            eisensteinSeriesQ R 2 ^ p.2.1 * eisensteinSeriesQ R 3 ^ p.2.2 := by
  rw [partitionEisensteinTrace_def]
  refine isWeightedPoly_sum Finset.univ _ fun μ _ ↦ isWeightedPoly_C_mul (φ μ) ?_
  have hw : ∑ k ∈ Finset.Icc 1 t, TauCeti.partMultiplicity μ k * k = t :=
    sum_Icc_partMultiplicity_mul μ
  rw [partitionEisensteinSeries_def]
  simpa only [hw] using isWeightedPoly_prod (Finset.Icc 1 t)
    (fun k ↦ TauCeti.partMultiplicity μ k * k)
    (fun k ↦ eisensteinSeriesQ R k ^ TauCeti.partMultiplicity μ k) fun k hk ↦
    isWeightedPoly_pow (isWeightedPoly_eisensteinSeriesQ_pos R (Finset.mem_Icc.mp hk).1) _

/-- The $R$-subalgebra of $R⟦q⟧$ generated by $\{E_2, E_4, E_6\}$ coincides with the
subalgebra generated by all classical Eisenstein series $\{E_{2k} \mid k \ge 1\}$
(`main.tex:244`). -/
theorem adjoin_eisensteinSeriesQ_eq_algebra (R : Type*) [CommRing R] [Algebra ℚ R] :
    Algebra.adjoin R {eisensteinSeriesQ R 1, eisensteinSeriesQ R 2, eisensteinSeriesQ R 3} =
      Algebra.adjoin R (Set.range fun k : ℕ ↦ eisensteinSeriesQ R (k + 1)) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · exact Algebra.subset_adjoin ⟨0, rfl⟩
    · exact Algebra.subset_adjoin ⟨1, rfl⟩
    · exact Algebra.subset_adjoin ⟨2, rfl⟩
  · rintro _ ⟨k, rfl⟩
    dsimp only
    rcases eq_or_ne k 0 with rfl | hk
    · exact Algebra.subset_adjoin (by simp)
    · have hk2 : 2 ≤ k + 1 := by omega
      obtain ⟨c, hc⟩ := eisensteinSeriesQ_eq_weighted_sum_E4_E6 R hk2
      rw [hc]
      refine sum_mem fun p _ ↦ ?_
      rw [mul_assoc, ← PowerSeries.smul_eq_C_mul]
      refine Subalgebra.smul_mem _ (mul_mem (pow_mem ?_ _) (pow_mem ?_ _)) _
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)

/-- Over $\mathbb{C}$, the quasimodular polynomial ring $\mathbb{C}[E_2, E_4, E_6]$ equals
$\mathbb{C}[E_2, E_4, E_6, E_8, E_{10}, \dots]$ (`main.tex:244`). -/
theorem adjoin_eisensteinSeriesQ_eq :
    Algebra.adjoin ℂ {eisensteinSeriesQ ℂ 1, eisensteinSeriesQ ℂ 2, eisensteinSeriesQ ℂ 3} =
      Algebra.adjoin ℂ (Set.range fun k : ℕ ↦ eisensteinSeriesQ ℂ (k + 1)) :=
  adjoin_eisensteinSeriesQ_eq_algebra ℂ

/-- Over $\mathbb{Q}$, the polynomial ring $\mathbb{Q}[E_2, E_4, E_6]$ equals
$\mathbb{Q}[E_2, E_4, E_6, E_8, E_{10}, \dots]$. -/
theorem adjoin_eisensteinSeriesQ_rat_eq :
    Algebra.adjoin ℚ {eisensteinSeriesQ ℚ 1, eisensteinSeriesQ ℚ 2, eisensteinSeriesQ ℚ 3} =
      Algebra.adjoin ℚ (Set.range fun k : ℕ ↦ eisensteinSeriesQ ℚ (k + 1)) :=
  adjoin_eisensteinSeriesQ_eq_algebra ℚ

end QuasimodularStructure

end Papers.arxiv_2407_08437

end
