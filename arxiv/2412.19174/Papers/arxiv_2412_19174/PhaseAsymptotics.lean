module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Asymptotic expansions for the
   generalised trigonometric integral and its zeros", arXiv:2412.19174,
   https://arxiv.org/abs/2412.19174, DOI: https://doi.org/10.1016/j.jmaa.2025.129463. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2412_19174.Coefficients
public import Papers.arxiv_2412_19174.Defs
public import Papers.arxiv_2412_19174.PhaseBasic

import PaperLib.Analysis.SpecialFunctions.GeneralizedTrigIntegral
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Tower
import Papers.arxiv_2412_19174.HalfPlaneCauchy
import Papers.arxiv_2412_19174.ModulusAsymptotics
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Phase Asymptotics, Lemma 3.2(i)-(ii), Positivity of `t_n(1 - a)`, and Theorem 1.2

This module formalizes the uniform asymptotic expansion of the phase function `φ(a, z)` and
shifted phase `Φ(a, z) = φ(a, z) - π / 2`, Lemma 3.2(i)–(ii) (`\label{lemma2}`,
`paper.tex:367-382`), the Stieltjes integral representation `\eqref{tcoeffint}`, `\eqref{Rphiint}`
(`paper.tex:443-447`), strict positivity `t_n(1 - a) > 0`, and Theorem 1.2 (`\label{thm2}`,
`paper.tex:192-201, 416-469`) of Gergő Nemes, *Asymptotic expansions for the generalised
trigonometric integral and its zeros*, `arXiv:2412.19174`, under standard Lean axioms.

## Main declarations

- `deriv_shiftedPhase_asymptotic`: uniform derivative expansion `\eqref{phidasymp}` on
  `{z : ℂ | 0 ≤ z.re}` (`paper.tex:608-619`).
- `phase_sub_self_mem_Ioo`, `tendsto_shiftedPhase_sub_id_Ioi`: positive real-axis phase bounds
  and integration constant `Φ(a, x) - x → 0` as `x → +∞` (`paper.tex:186-190`).
- `shiftedPhase_eq_trunc_asymptotic`: uniform truncated expansion for `Φ(a, z)` on
  `{z : ℂ | 0 ≤ z.re}` (`paper.tex:184`).
- `shiftedPhase_sub_id_bound`, `shiftedPhase_sub_id_isBigO`: Lemma 3.2(i).
- `re_shiftedPhase_imaginary_axis_bound`, `isLittleO_re_shiftedPhase_imaginary_axis`,
  `integrableOn_rpow_mul_re_shiftedPhase`: Lemma 3.2(ii) and moment integrability on `(0, ∞)`.
- `phaseRemainder`, `shiftedPhase_eq_trunc`, `phase_eq_trunc`, `phaseRemainder_im_eq_zero`,
  `differentiableOn_phaseRemainder_re_pos`: remainder API.
- `shiftedPhase_eq_stieltjes_integral`, `phaseCoeff_eq_integral`,
  `phaseRemainder_eq_stieltjes_integral`, `phaseCoeff_pos`: integral representations
  (`\eqref{phiint}`, `\eqref{tcoeffint}`, `\eqref{Rphiint}`) and `t_n(1 - a) > 0`.
- `norm_phaseRemainder_le`, `norm_phaseRemainder_le_ite`, `phaseRemainder_enveloping`:
  Theorem 1.2 sector and positive-real enveloping bounds (`paper.tex:198-200, 451-468`).
-/

public section

namespace Papers.arxiv_2412_19174

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Interval PowerSeries Real

/-! ### 1. Uniform derivative expansion and real-axis constant of integration -/

section DerivativeAndConstant

private noncomputable def phaseDerivFun (a : ℝ) (z : ℂ) : ℂ :=
  z ^ ((a : ℂ) - 1) * Complex.genTrigAuxF (a : ℂ) z / modulusSq (a : ℂ) z

private noncomputable def derivSeriesSum (N : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  1 + ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / z ^ (2 * n + 2)

private noncomputable def phaseSeriesSum (N : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  z - ∑ n ∈ Finset.range N,
    (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) / z ^ (2 * n + 1)

private lemma aeval_phasePoly_eq_phaseCoeff (n : ℕ) (a : ℝ) :
    Polynomial.aeval (1 - (a : ℂ)) (phasePoly n) = ((phaseCoeff n (1 - a) : ℝ) : ℂ) := by
  have hx : (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) := by push_cast; rfl
  rw [hx, phaseCoeff_def, Polynomial.aeval_def, Polynomial.aeval_def]
  change Polynomial.eval₂ ((algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ))
      (algebraMap ℝ ℂ (1 - a)) (phasePoly n) =
    algebraMap ℝ ℂ (Polynomial.eval₂ (algebraMap ℤ ℝ) (1 - a) (phasePoly n))
  exact (Polynomial.hom_eval₂ (phasePoly n) (algebraMap ℤ ℝ) (algebraMap ℝ ℂ) (1 - a)).symm

private lemma aeval_ascPochhammer_eq (m : ℕ) (a : ℝ) :
    Polynomial.aeval (1 - (a : ℂ)) (ascPochhammer ℤ m) =
      (ascPochhammer ℂ m).eval (1 - (a : ℂ)) := by
  rw [Polynomial.aeval_def, ← ascPochhammer_eval₂]

private lemma antidiagonal_coeff_identity (a : ℝ) (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal m,
      ((-1 : ℂ) ^ p.1 * modulusSqCoeff p.1 (a : ℂ)) *
        (if p.2 = 0 then (1 : ℂ) else
          (-1 : ℂ) ^ (p.2 - 1) * ((phaseCoeff (p.2 - 1) (1 - a) : ℝ) : ℂ)) =
      (-1 : ℂ) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 - (a : ℂ)) := by
  let φ : Polynomial ℤ →+* ℂ := (Polynomial.aeval (1 - (a : ℂ))).toRingHom
  have hps := congrArg (fun S ↦ φ (PowerSeries.coeff m S)) modulusSqSeries_mul_phaseDerivSeries
  rw [PowerSeries.coeff_mul, map_sum] at hps
  have hL :
      ∑ p ∈ Finset.antidiagonal m,
          φ (PowerSeries.coeff p.1 modulusSqSeries * PowerSeries.coeff p.2 phaseDerivSeries) =
        ∑ p ∈ Finset.antidiagonal m,
          ((-1 : ℂ) ^ p.1 * modulusSqCoeff p.1 (a : ℂ)) *
            (if p.2 = 0 then (1 : ℂ) else
              (-1 : ℂ) ^ (p.2 - 1) * ((phaseCoeff (p.2 - 1) (1 - a) : ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul]
    congr 1
    · rw [coeff_modulusSqSeries, map_mul, map_pow, map_neg, map_one]
      exact congrArg _ (modulusSqCoeff_def p.1 (a : ℂ)).symm
    · cases hj : p.2 with
      | zero => simp [constantCoeff_phaseDerivSeries, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_one_sub_one, coeff_succ_phaseDerivSeries, map_mul, map_pow, map_neg, map_one]
        exact congrArg _ (aeval_phasePoly_eq_phaseCoeff k a)
  rw [hL] at hps
  rw [hps, coeff_auxFSeries, map_mul, map_pow, map_neg, map_one]
  exact congrArg _ (aeval_ascPochhammer_eq (2 * m) a)

private lemma poly_prod_sub_eq_high_terms (N : ℕ) (a : ℝ) :
    ∀ z : ℂ,
      let aC : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * modulusSqCoeff k (a : ℂ)
      let bC : ℕ → ℂ := fun j ↦
        if j = 0 then 1 else (-1 : ℂ) ^ (j - 1) * ((phaseCoeff (j - 1) (1 - a) : ℝ) : ℂ)
      let cC : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 - (a : ℂ))
      (∑ k ∈ Finset.range (N + 1), aC k / z ^ (2 * k)) *
          (∑ j ∈ Finset.range (N + 1), bC j / z ^ (2 * j)) -
        (∑ m ∈ Finset.range (N + 1), cC m / z ^ (2 * m)) =
        ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun p ↦ N + 1 ≤ p.1 + p.2),
          (aC p.1 * bC p.2) / z ^ (2 * (p.1 + p.2)) := by
  intro z aC bC cC
  have hprod :
      (∑ k ∈ Finset.range (N + 1), aC k / z ^ (2 * k)) *
          (∑ j ∈ Finset.range (N + 1), bC j / z ^ (2 * j)) =
        ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
          (aC p.1 * bC p.2) / z ^ (2 * (p.1 + p.2)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [div_mul_div_comm, ← pow_add, mul_add]
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) (fun p ↦ N + 1 ≤ p.1 + p.2)]
  have hlow :
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p ↦ ¬ N + 1 ≤ p.1 + p.2),
          (aC p.1 * bC p.2) / z ^ (2 * (p.1 + p.2)) =
        ∑ m ∈ Finset.range (N + 1), cC m / z ^ (2 * m) := by
    let S := Finset.sigma (Finset.range (N + 1)) fun m ↦ Finset.antidiagonal m
    have hbij :
        ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun p ↦ ¬ N + 1 ≤ p.1 + p.2),
            (aC p.1 * bC p.2) / z ^ (2 * (p.1 + p.2)) =
          ∑ x ∈ S, (aC x.2.1 * bC x.2.2) / z ^ (2 * (x.2.1 + x.2.2)) := by
      refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p⟩) (fun x ↦ x.2) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_le] at hp
        simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
        exact ⟨hp.2, trivial⟩
      · intro x hx
        simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_le]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro p _; rfl
      · intro x hx
        simp only [S, Finset.mem_sigma, Finset.mem_antidiagonal] at hx
        ext <;> simp [hx.2]
      · intro p _; rfl
    rw [hbij, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsum_anti :
        ∑ p ∈ Finset.antidiagonal m, (aC p.1 * bC p.2) / z ^ (2 * (p.1 + p.2)) =
          (∑ p ∈ Finset.antidiagonal m, aC p.1 * bC p.2) / z ^ (2 * m) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal.mp hp]
    rw [hsum_anti, antidiagonal_coeff_identity]
  rw [hlow]
  ring

/-- Uniform derivative asymptotic expansion `\eqref{phidasymp}` (`paper.tex:608-619`) on the
closed right half-plane `0 ≤ z.re` for `a < 1`. -/
theorem deriv_shiftedPhase_asymptotic {a : ℝ} (ha : a < 1) (N : ℕ) :
    ∃ C > 0, ∃ R₀ > 0, ∀ z : ℂ, 0 ≤ z.re → R₀ ≤ ‖z‖ →
      ‖deriv (shiftedPhase a) z -
        (1 + ∑ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / z ^ (2 * n + 2))‖ ≤
        C / ‖z‖ ^ (2 * N + 2) := by
  obtain ⟨R_M, hR_M_pos, hR_M⟩ := modulusSq_large_norm_lower ha
  obtain ⟨C_F, hC_F_pos, hC_F⟩ :=
    auxFRemainder_bound_re_nonneg (N + 1) (a := a) (by push_cast; linarith)
  obtain ⟨C_M, hC_M_pos, hC_M⟩ :=
    modulusSqRemainder_bound_re_nonneg (N + 1) (a := a) (by push_cast; linarith)
  let aC : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * modulusSqCoeff k (a : ℂ)
  let bC : ℕ → ℂ := fun j ↦
    if j = 0 then 1 else (-1 : ℂ) ^ (j - 1) * ((phaseCoeff (j - 1) (1 - a) : ℝ) : ℂ)
  let B_prod : ℝ :=
    ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ N + 1 ≤ p.1 + p.2),
      ‖aC p.1 * bC p.2‖
  let B_S : ℝ := 1 + ∑ n ∈ Finset.range N, |phaseCoeff n (1 - a)|
  let C : ℝ := max 1 (2 * (B_prod + C_F + C_M * B_S))
  let R₀ : ℝ := max 1 R_M
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    R₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz_re hz_norm ↦ ?_⟩
  have h1_le_norm : (1 : ℝ) ≤ ‖z‖ := (le_max_left 1 R_M).trans hz_norm
  have hnorm_pos : (0 : ℝ) < ‖z‖ := lt_of_lt_of_le zero_lt_one h1_le_norm
  have hz0 : z ≠ 0 := norm_pos_iff.mp hnorm_pos
  have hderiv :
      deriv (shiftedPhase a) z =
        (z ^ (1 - (a : ℂ)) * Complex.genTrigAuxF (a : ℂ) z) /
          (z ^ (2 - 2 * (a : ℂ)) * modulusSq (a : ℂ) z) := by
    rw [(hasDerivAt_shiftedPhase ha hz0 hz_re).deriv]
    have hpow_ne : z ^ (2 - 2 * (a : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hz0]
      exact Complex.exp_ne_zero _
    rw [← mul_div_mul_left _ _ hpow_ne, ← mul_assoc, ← Complex.cpow_add _ _ hz0,
      show (2 - 2 * (a : ℂ)) + ((a : ℂ) - 1) = 1 - (a : ℂ) by ring]
  set F_sc : ℂ := z ^ (1 - (a : ℂ)) * Complex.genTrigAuxF (a : ℂ) z
  set M_sc : ℂ := z ^ (2 - 2 * (a : ℂ)) * modulusSq (a : ℂ) z
  have hM_norm : (1 / 2 : ℝ) ≤ ‖M_sc‖ := by
    have hlow := hR_M z hz_re ((le_max_right 1 R_M).trans hz_norm)
    have hcp : ‖z ^ (2 - 2 * (a : ℂ))‖ = ‖z‖ ^ (2 - 2 * a) := by
      rw [show (2 - 2 * (a : ℂ)) = ((2 - 2 * a : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_of_ne_zero hz0, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        Real.exp_zero, div_one]
    rw [show M_sc = z ^ (2 - 2 * (a : ℂ)) * modulusSq (a : ℂ) z from rfl, norm_mul, hcp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hnorm_pos.le _))
    rw [mul_left_comm, ← Real.rpow_add hnorm_pos, show (2 - 2 * a) + (2 * a - 2) = 0 by ring,
      Real.rpow_zero, mul_one]
  have hM_ne : M_sc ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hM_norm)
  have hF_eq :
      F_sc = (∑ m ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 - (a : ℂ)) / z ^ (2 * m)) +
        auxFRemainder (N + 1) (a : ℂ) z := by
    rw [auxFRemainder_of_ne_zero (N + 1) (a : ℂ) hz0]; ring
  have hM_eq :
      M_sc = (∑ k ∈ Finset.range (N + 1), aC k / z ^ (2 * k)) +
        z * modulusSqRemainder (N + 1) (a : ℂ) z := by
    have hmod := modulusSq_eq_trunc (N + 1) (a : ℂ) hz0
    rw [show M_sc = z ^ (2 - 2 * (a : ℂ)) * modulusSq (a : ℂ) z from rfl, hmod, ← mul_assoc,
      ← Complex.cpow_add _ _ hz0, show (2 - 2 * (a : ℂ)) + (2 * (a : ℂ) - 1) = (1 : ℂ) by ring,
      Complex.cpow_one, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show z ^ (2 * k + 1) = z * z ^ (2 * k) by rw [pow_succ'] ]
    dsimp only [aC]
    rw [← mul_div_assoc, mul_div_mul_left _ _ hz0]
  let S_N : ℂ := 1 + ∑ n ∈ Finset.range N,
    (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / z ^ (2 * n + 2)
  have hS_eq : S_N = ∑ j ∈ Finset.range (N + 1), bC j / z ^ (2 * j) := by
    rw [Finset.sum_range_succ']
    simp only [bC, ↓reduceIte, mul_zero, pow_zero, div_one, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_one_sub_one]
    rw [add_comm]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [show 2 * (n + 1) = 2 * n + 2 by ring]
  have hsplit :
      deriv (shiftedPhase a) z - S_N =
        (((∑ m ∈ Finset.range (N + 1),
              (-1 : ℂ) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 - (a : ℂ)) / z ^ (2 * m)) -
            (∑ k ∈ Finset.range (N + 1), aC k / z ^ (2 * k)) * S_N) +
          auxFRemainder (N + 1) (a : ℂ) z -
          z * modulusSqRemainder (N + 1) (a : ℂ) z * S_N) / M_sc := by
    rw [hderiv, eq_div_iff hM_ne, sub_mul, div_mul_cancel₀ _ hM_ne]
    conv_lhs => rw [hF_eq, hM_eq]
    ring
  have hpoly_bd :
      ‖(∑ m ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 - (a : ℂ)) / z ^ (2 * m)) -
          (∑ k ∈ Finset.range (N + 1), aC k / z ^ (2 * k)) * S_N‖ ≤
        B_prod / ‖z‖ ^ (2 * N + 2) := by
    rw [hS_eq, ← norm_neg, neg_sub, poly_prod_sub_eq_high_terms N a z]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_le : 2 * N + 2 ≤ 2 * (p.1 + p.2) := by
      have := (Finset.mem_filter.mp hp).2; omega
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hnorm_pos _)
      (pow_le_pow_right₀ h1_le_norm hp_le)
  have hRF_bd : ‖auxFRemainder (N + 1) (a : ℂ) z‖ ≤ C_F / ‖z‖ ^ (2 * N + 2) := by
    refine (hC_F z hz_re).trans_eq ?_
    rw [show -(2 * ((N + 1 : ℕ) : ℝ)) = -((2 * N + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hnorm_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  have hRM_bd : ‖z * modulusSqRemainder (N + 1) (a : ℂ) z‖ ≤ C_M / ‖z‖ ^ (2 * N + 2) := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hC_M z hz_re) hnorm_pos.le).trans_eq ?_
    rw [show -(2 * ((N + 1 : ℕ) : ℝ) + 1) = -((2 * N + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hnorm_pos.le, Real.rpow_natCast,
      show ‖z‖ ^ (2 * N + 3) = ‖z‖ * ‖z‖ ^ (2 * N + 2) by rw [pow_succ'] ]
    field_simp [hnorm_pos.ne']
  have hS_bd : ‖S_N‖ ≤ B_S := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    exact add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_pow]
      exact div_le_self (abs_nonneg _) (one_le_pow₀ h1_le_norm)))
  have hnum_bd :
      ‖((∑ m ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 - (a : ℂ)) / z ^ (2 * m)) -
          (∑ k ∈ Finset.range (N + 1), aC k / z ^ (2 * k)) * S_N) +
        auxFRemainder (N + 1) (a : ℂ) z -
        z * modulusSqRemainder (N + 1) (a : ℂ) z * S_N‖ ≤
        (B_prod + C_F + C_M * B_S) / ‖z‖ ^ (2 * N + 2) := by
    have htri1 := norm_sub_le
      (((∑ m ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 - (a : ℂ)) / z ^ (2 * m)) -
          (∑ k ∈ Finset.range (N + 1), aC k / z ^ (2 * k)) * S_N) +
        auxFRemainder (N + 1) (a : ℂ) z)
      (z * modulusSqRemainder (N + 1) (a : ℂ) z * S_N)
    have htri2 := norm_add_le
      ((∑ m ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ m * (ascPochhammer ℂ (2 * m)).eval (1 - (a : ℂ)) / z ^ (2 * m)) -
          (∑ k ∈ Finset.range (N + 1), aC k / z ^ (2 * k)) * S_N)
      (auxFRemainder (N + 1) (a : ℂ) z)
    have hprod_bd : ‖z * modulusSqRemainder (N + 1) (a : ℂ) z * S_N‖ ≤
        (C_M * B_S) / ‖z‖ ^ (2 * N + 2) := by
      rw [norm_mul, mul_div_right_comm]
      exact mul_le_mul hRM_bd hS_bd (norm_nonneg _) (by positivity)
    linarith [show (B_prod + C_F + C_M * B_S) / ‖z‖ ^ (2 * N + 2) =
      B_prod / ‖z‖ ^ (2 * N + 2) + C_F / ‖z‖ ^ (2 * N + 2) +
        (C_M * B_S) / ‖z‖ ^ (2 * N + 2) by ring]
  rw [hsplit, norm_div]
  have hinv_le : ‖M_sc‖⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hM_norm)]
    linarith
  calc ‖_‖ / ‖M_sc‖ = ‖_‖ * ‖M_sc‖⁻¹ := div_eq_mul_inv _ _
    _ ≤ ((B_prod + C_F + C_M * B_S) / ‖z‖ ^ (2 * N + 2)) * 2 :=
      mul_le_mul hnum_bd hinv_le (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    _ = (2 * (B_prod + C_F + C_M * B_S)) / ‖z‖ ^ (2 * N + 2) := by ring
    _ ≤ C / ‖z‖ ^ (2 * N + 2) :=
      div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hnorm_pos.le _)

private lemma modulus_mul_exp_I_phase_sub_self {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    (modulus a x : ℂ) * Complex.exp (Complex.I * (((phase a (x : ℂ)).re - x : ℝ) : ℂ)) =
      Complex.genTrigAuxG (a : ℂ) (x : ℂ) + Complex.I * Complex.genTrigAuxF (a : ℂ) (x : ℂ) := by
  have hph : (((phase a (x : ℂ)).re - x : ℝ) : ℂ) = phase a (x : ℂ) - (x : ℂ) := by
    rw [Complex.ofReal_sub]
    congr 1
    exact Complex.ext (by simp) (by simp [phase_im_eq_zero ha hx.le])
  have hfg :
      Complex.genTrigAuxG (a : ℂ) (x : ℂ) + Complex.I * Complex.genTrigAuxF (a : ℂ) (x : ℂ) =
      Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ) - (x : ℂ) * Complex.I) *
        Complex.upperGamma (a : ℂ) ((x : ℂ) * Complex.exp (-(Real.pi / 2 * Complex.I))) := by
    have hxre : 0 < (x : ℂ).re := by simpa using hx
    rw [Complex.genTrigAuxG_of_re_pos (a : ℂ) hxre, Complex.genTrigAuxF_of_re_pos (a : ℂ) hxre]
    field_simp [Complex.I_ne_zero]
    ring
  rw [hph, mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, ← mul_assoc,
    exp_I_mul_phase_mul_modulus ha hx, hfg, mul_right_comm, ← Complex.exp_add]
  congr 2; ring

private lemma modulus_mul_cos_sin_phase_sub_self {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    modulus a x * Real.cos ((phase a (x : ℂ)).re - x) =
        (Complex.genTrigAuxG (a : ℂ) (x : ℂ)).re ∧
      modulus a x * Real.sin ((phase a (x : ℂ)).re - x) =
        (Complex.genTrigAuxF (a : ℂ) (x : ℂ)).re := by
  have h := modulus_mul_exp_I_phase_sub_self ha hx
  have hexp :
      (modulus a x : ℂ) * Complex.exp (Complex.I * (((phase a (x : ℂ)).re - x : ℝ) : ℂ)) =
        ((modulus a x * Real.cos ((phase a (x : ℂ)).re - x) : ℝ) : ℂ) +
          Complex.I * ((modulus a x * Real.sin ((phase a (x : ℂ)).re - x) : ℝ) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    push_cast; ring
  rw [hexp] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, one_mul, zero_add] at hre him
  exact ⟨by simpa [(Complex.genTrigAuxF_pos ha hx).2] using hre,
    by simpa [(Complex.genTrigAuxG_pos ha hx).2] using him⟩

/-- For `a < 1` and `x > 0`, `φ(a, x) - x ∈ (0, π / 2)` (`paper.tex:186-190, 205`). -/
theorem phase_sub_self_mem_Ioo {a x : ℝ} (ha : a < 1) (hx : 0 < x) :
    0 < (phase a (x : ℂ)).re - x ∧ (phase a (x : ℂ)).re - x < Real.pi / 2 := by
  let θ : ℝ → ℝ := fun t ↦ (phase a (t : ℂ)).re - t
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < Real.cos (θ t) ∧ 0 < Real.sin (θ t) := fun t ht ↦ by
    obtain ⟨hc, hs⟩ := modulus_mul_cos_sin_phase_sub_self ha ht
    have hm := modulus_pos ha ht
    have hG := (Complex.genTrigAuxG_pos ha ht).1
    have hF := (Complex.genTrigAuxF_pos ha ht).1
    exact ⟨pos_of_mul_pos_right (hc ▸ hG) hm.le, pos_of_mul_pos_right (hs ▸ hF) hm.le⟩
  have hcont : ContinuousOn θ (Ioi 0) :=
    (Complex.continuous_re.comp_continuousOn ((continuousOn_phase_re_nonneg ha).comp
      Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Ioi 0) ↦ by simpa using ht.le)).sub
      continuousOn_id
  have hlim : Tendsto θ (𝓝[>] 0) (𝓝 (Real.pi / 4 * (a + |a|))) := by
    have hph : Tendsto (fun t : ℝ ↦ (phase a (t : ℂ)).re) (𝓝[>] 0)
        (𝓝 (Real.pi / 4 * (a + |a|))) := by
      simpa only [Function.comp_def, Complex.ofReal_re] using
        (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_phase_nhdsGT_zero ha))
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa [θ] using hph.sub hid
  have hlim_bd : Real.pi / 4 * (a + |a|) ∈ Ioo (-(Real.pi / 4)) (Real.pi / 2) := by
    have h0 : 0 ≤ a + |a| := neg_le_iff_add_nonneg'.mp (neg_le_abs a)
    have h2 : a + |a| < 2 := by
      rcases le_or_gt a 0 with ha0 | ha0
      · rw [abs_of_nonpos ha0, add_neg_cancel]; exact two_pos
      · rw [abs_of_pos ha0]; linarith
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  obtain ⟨t₀, ht₀_mem, ht₀_pos⟩ :=
    ((hlim.eventually (isOpen_Ioo.mem_nhds hlim_bd)).and eventually_mem_nhdsWithin).exists
  have ht₀_gt : 0 < θ t₀ := by
    by_contra hle
    have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle)
      (by linarith [ht₀_mem.1, Real.pi_pos])
    linarith [(hpos t₀ ht₀_pos).2]
  have himg_sub : θ '' Ioi 0 ⊆ Ioo 0 (Real.pi / 2) ∪
      ({y : ℝ | y < 0} ∪ {y : ℝ | Real.pi / 2 < y}) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hc, hs⟩ := hpos t ht
    have hne0 : θ t ≠ 0 := fun h0 ↦ by rw [h0, Real.sin_zero] at hs; exact lt_irrefl 0 hs
    have hnepi2 : θ t ≠ Real.pi / 2 := fun hpi2 ↦ by
      rw [hpi2, Real.cos_pi_div_two] at hc; exact lt_irrefl 0 hc
    rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
    · right; left; exact hlt0
    · rcases lt_or_gt_of_ne hnepi2 with hltpi2 | hgtpi2
      · left; exact ⟨hgt0, hltpi2⟩
      · right; right; exact hgtpi2
  have hdisj : Disjoint (Ioo 0 (Real.pi / 2)) ({y : ℝ | y < 0} ∪ {y : ℝ | Real.pi / 2 < y}) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hy2
      rcases hy2 with hy2 | hy2 <;> linarith [hy1.1, hy1.2]
  exact ((isPreconnected_Ioi.image θ hcont).subset_left_of_subset_union isOpen_Ioo
    ((isOpen_lt continuous_id continuous_const).union (isOpen_lt continuous_const continuous_id))
    hdisj himg_sub ⟨θ t₀, ⟨t₀, ht₀_pos, rfl⟩, ⟨ht₀_gt, ht₀_mem.2⟩⟩) ⟨x, hx, rfl⟩

/-- Real-axis constant of integration (`paper.tex:186-190`): `Φ(a, x) - x → 0` as `x → +∞`. -/
theorem tendsto_shiftedPhase_sub_id_Ioi {a : ℝ} (ha : a < 1) :
    Tendsto (fun x : ℝ ↦ shiftedPhase a (x : ℂ) - (x : ℂ)) atTop (𝓝 0) := by
  have hdiv_tend : Tendsto
      (fun x : ℝ ↦ (Complex.genTrigAuxG (a : ℂ) (x : ℂ)).re /
        (Complex.genTrigAuxF (a : ℂ) (x : ℂ)).re) atTop (𝓝 0) := by
    have hG : Tendsto (fun x : ℝ ↦
        x ^ (1 - a) * (Complex.genTrigAuxG (a : ℂ) (x : ℂ)).re) atTop (𝓝 0) := by
      have ht := Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_cpow_mul_genTrigAuxG_atTop a)
      simp only [Function.comp_def, Complex.zero_re] at ht
      refine ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      rw [show (x : ℂ) ^ (1 - (a : ℂ)) = ((x ^ (1 - a) : ℝ) : ℂ) by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx.le],
        Complex.re_ofReal_mul]
    have hF : Tendsto (fun x : ℝ ↦
        x ^ (1 - a) * (Complex.genTrigAuxF (a : ℂ) (x : ℂ)).re) atTop (𝓝 1) := by
      have ht := Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_cpow_mul_genTrigAuxF_atTop a)
      simp only [Function.comp_def, Complex.one_re] at ht
      refine ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      rw [show (x : ℂ) ^ (1 - (a : ℂ)) = ((x ^ (1 - a) : ℝ) : ℂ) by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx.le],
        Complex.re_ofReal_mul]
    have hq := hG.div hF one_ne_zero
    rw [zero_div] at hq
    refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    have hxp : (x ^ (1 - a)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    dsimp only [Pi.div_def]
    field_simp [hxp]
  have harc : Tendsto (fun x : ℝ ↦
      (-Real.arctan ((Complex.genTrigAuxG (a : ℂ) (x : ℂ)).re /
        (Complex.genTrigAuxF (a : ℂ) (x : ℂ)).re) : ℂ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun x : ℝ ↦ -Real.arctan
        ((Complex.genTrigAuxG (a : ℂ) (x : ℂ)).re /
          (Complex.genTrigAuxF (a : ℂ) (x : ℂ)).re)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.arctan_zero, neg_zero] using
        (Real.continuous_arctan.continuousAt.tendsto.comp hdiv_tend).neg
    simpa only [Function.comp_def, Complex.ofReal_neg, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  refine harc.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  obtain ⟨hmem1, hmem2⟩ := phase_sub_self_mem_Ioo ha hx
  obtain ⟨hcos, hsin⟩ := modulus_mul_cos_sin_phase_sub_self ha hx
  have hm := (modulus_pos ha hx).ne'
  have hF_ne : (Complex.genTrigAuxF (a : ℂ) (x : ℂ)).re ≠ 0 :=
    (Complex.genTrigAuxF_pos ha hx).1.ne'
  have hsin_ne : Real.sin ((phase a (x : ℂ)).re - x) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hsin; exact hF_ne hsin.symm
  have htan : Real.tan (Real.pi / 2 - ((phase a (x : ℂ)).re - x)) =
      (Complex.genTrigAuxG (a : ℂ) (x : ℂ)).re /
        (Complex.genTrigAuxF (a : ℂ) (x : ℂ)).re := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      ← hcos, ← hsin]
    field_simp [hm, hsin_ne]
  rw [← htan, Real.arctan_tan (by linarith) (by linarith)]
  dsimp only
  rw [shiftedPhase_def]
  have him : (phase a (x : ℂ)).im = 0 := phase_im_eq_zero ha hx.le
  apply Complex.ext
  · simp [Complex.sub_re, Complex.ofReal_re]
    ring
  · simp [him]

private lemma modulusSq_ne_zero_of_re_nonneg {a : ℝ} (ha : a < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz_re : 0 ≤ z.re) : modulusSq (a : ℂ) z ≠ 0 := by
  rw [modulusSq_of_ne_zero _ hz0]
  have him : |(Complex.log z).im| ≤ Real.pi / 2 := by
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr hz_re
  exact modulusSqSheet_ne_zero_of_lt_one ha him

private lemma hasDerivAt_phaseDerivFun_sub_series (N : ℕ) {a : ℝ} (ha : a < 1) {w : ℂ}
    (hw0 : w ≠ 0) (hw_re : 0 ≤ w.re) :
    HasDerivAt (fun u ↦ shiftedPhase a u - phaseSeriesSum N a u)
      (phaseDerivFun a w - derivSeriesSum N a w) w := by
  have hsp := hasDerivAt_shiftedPhase ha hw0 hw_re
  have hsum : HasDerivAt (fun u : ℂ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) / u ^ (2 * n + 1))
      (∑ n ∈ Finset.range N,
        -((-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / w ^ (2 * n + 2))) w := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have hzpow : HasDerivAt (fun u : ℂ ↦ u ^ (-((2 * n + 1 : ℕ) : ℤ)))
        (((-((2 * n + 1 : ℕ) : ℤ) : ℂ)) * w ^ (-((2 * n + 1 : ℕ) : ℤ) - 1)) w := by
      simpa using hasDerivAt_zpow (-((2 * n + 1 : ℕ) : ℤ)) w (Or.inl hw0)
    have hmul := hzpow.const_mul
      ((-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1))
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · rw [div_eq_mul_inv, ← zpow_natCast u (2 * n + 1), ← zpow_neg]
    · have hn_ne : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * n))
      rw [show (-((2 * n + 1 : ℕ) : ℤ) - 1 : ℤ) = -((2 * n + 2 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, show ((-((2 * n + 1 : ℕ) : ℤ) : ℂ)) = -(2 * (n : ℂ) + 1) by
          push_cast; ring]
      field_simp [hn_ne]
  have htot := hsp.sub ((hasDerivAt_id w).sub hsum)
  refine htot.congr_deriv ?_
  simp only [phaseDerivFun, derivSeriesSum, Finset.sum_neg_distrib]
  ring

private lemma continuousOn_phaseDerivFun {a : ℝ} (ha : a < 1) :
    ContinuousOn (phaseDerivFun a) {w : ℂ | 0 ≤ w.re ∧ w ≠ 0} := by
  have hsub : {w : ℂ | 0 ≤ w.re ∧ w ≠ 0} ⊆ Complex.slitPlane := fun w hw ↦
    Complex.mem_slitPlane_iff.mpr (hw.1.eq_or_lt.symm.imp id fun hre0 him0 ↦
      hw.2 (Complex.ext hre0.symm him0))
  have hc1 : ContinuousOn (fun w : ℂ ↦ w ^ ((a : ℂ) - 1)) {w : ℂ | 0 ≤ w.re ∧ w ≠ 0} :=
    (DifferentiableOn.cpow_const differentiableOn_id fun _ hw ↦ hw).continuousOn.mono hsub
  have hc2 : ContinuousOn (Complex.genTrigAuxF (a : ℂ)) {w : ℂ | 0 ≤ w.re ∧ w ≠ 0} :=
    (Complex.differentiableOn_genTrigAuxF_slitPlane _).continuousOn.mono hsub
  have hc3 : ContinuousOn (modulusSq (a : ℂ)) {w : ℂ | 0 ≤ w.re ∧ w ≠ 0} :=
    (differentiableOn_modulusSq_slitPlane _).continuousOn.mono hsub
  exact (hc1.mul hc2).div hc3 fun w hw ↦ modulusSq_ne_zero_of_re_nonneg ha hw.2 hw.1

private lemma continuousOn_derivSeriesSum (N : ℕ) (a : ℝ) :
    ContinuousOn (derivSeriesSum N a) {w : ℂ | w ≠ 0} := by
  refine continuousOn_const.add ?_
  induction N with
  | zero => simpa using continuousOn_const
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (continuousOn_const.div (continuousOn_pow _) fun _ hw ↦ pow_ne_zero _ hw)

private lemma tendsto_const_div_ofReal_pow_add (r : ℝ) (C : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun X : ℝ ↦ C / ((r + X : ℝ) : ℂ) ^ k) atTop (𝓝 0) := by
  have hpow : Tendsto (fun X : ℝ ↦ (r + X) ^ k) atTop atTop :=
    (tendsto_pow_atTop (by omega : k ≠ 0)).comp
      (tendsto_atTop_add_const_left atTop r tendsto_id)
  have hnorm : Tendsto (fun X : ℝ ↦ ‖C‖ / (r + X) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  refine squeeze_zero_norm' ((eventually_gt_atTop (-r)).mono fun X hX ↦ ?_) hnorm
  have hrX : 0 < r + X := by linarith
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrX.le]

/-- Uniform truncated asymptotic expansion of `Φ(a, z)` on `{z : ℂ | 0 ≤ z.re}`
(`paper.tex:184`) obtained by integrating `deriv_shiftedPhase_asymptotic` along `[0, ∞)` using
`tendsto_shiftedPhase_sub_id_Ioi`. -/
theorem shiftedPhase_eq_trunc_asymptotic {a : ℝ} (ha : a < 1) (N : ℕ) :
    ∃ C > 0, ∃ R₀ > 0, ∀ z : ℂ, 0 ≤ z.re → R₀ ≤ ‖z‖ →
      ‖shiftedPhase a z -
        (z - ∑ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) /
            (2 * (n : ℂ) + 1) / z ^ (2 * n + 1))‖ ≤
        C / ‖z‖ ^ (2 * N + 1) := by
  obtain ⟨C₀, hC₀_pos, R₀, hR₀_pos, hC₀⟩ := deriv_shiftedPhase_asymptotic ha N
  let H : ℂ → ℂ := fun w ↦ shiftedPhase a w - phaseSeriesSum N a w
  let G : ℂ → ℂ := fun w ↦ phaseDerivFun a w - derivSeriesSum N a w
  have hG_eq : ∀ {w : ℂ}, w ≠ 0 → 0 ≤ w.re →
      G w = deriv (shiftedPhase a) w - derivSeriesSum N a w := fun {w} hw0 hw_re ↦ by
    dsimp only [G, phaseDerivFun]
    rw [(hasDerivAt_shiftedPhase ha hw0 hw_re).deriv]
  have hG_bd : ∀ {w : ℂ}, 0 ≤ w.re → R₀ ≤ ‖w‖ → ‖G w‖ ≤ C₀ / ‖w‖ ^ (2 * N + 2) :=
    fun {w} hw_re hw_norm ↦ by
      have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR₀_pos hw_norm)
      rw [hG_eq hw0 hw_re]
      exact hC₀ w hw_re hw_norm
  have hG_cont : ContinuousOn G {w : ℂ | 0 ≤ w.re ∧ w ≠ 0} :=
    (continuousOn_phaseDerivFun ha).sub ((continuousOn_derivSeriesSum N a).mono fun _ h ↦ h.2)
  refine ⟨2 ^ (N + 1) * C₀ / (2 * (N : ℝ) + 1), by positivity, R₀, hR₀_pos,
    fun z hz_re hz_norm ↦ ?_⟩
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hR₀_pos hz_norm
  have hlim_hor : Tendsto (fun X : ℝ ↦ H (z + (X : ℂ))) atTop (𝓝 0) := by
    have hdiff_bd : ∀ᶠ X : ℝ in atTop,
        ‖H (z + (X : ℂ)) - H ((z.re + X : ℝ) : ℂ)‖ ≤
          C₀ * |z.im| / (z.re + X) ^ (2 * N + 2) := by
      filter_upwards [eventually_ge_atTop R₀] with X hX
      set x : ℝ := z.re + X
      have hx_ge : R₀ ≤ x := by linarith
      have hx_pos : 0 < x := lt_of_lt_of_le hR₀_pos hx_ge
      let w : ℝ → ℂ := fun y ↦ (x : ℂ) + Complex.I * (y : ℂ)
      have hw_mem : ∀ y : ℝ, w y ∈ {u : ℂ | 0 ≤ u.re ∧ u ≠ 0} := fun y ↦ by
        have hre : (w y).re = x := by simp [w]
        exact ⟨hre ▸ hx_pos.le, fun h0 ↦ by rw [h0, Complex.zero_re] at hre; linarith⟩
      have hw_norm : ∀ y : ℝ, R₀ ≤ ‖w y‖ := fun y ↦ by
        have hre : (w y).re = x := by simp [w]
        exact hx_ge.trans
          ((le_abs_self x).trans (by rw [← hre]; exact Complex.abs_re_le_norm (w y)))
      have hw_cont : Continuous w :=
        continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
      have hderiv_y : ∀ y ∈ uIcc (0 : ℝ) z.im,
          HasDerivAt (fun r : ℝ ↦ H (w r)) (G (w y) * Complex.I) y := fun y _ ↦ by
        have hw_der : HasDerivAt w Complex.I y :=
          ((hasDerivAt_const y (x : ℂ)).add
            ((hasDerivAt_id y).ofReal_comp.const_mul Complex.I)).congr_deriv (by simp)
        have hH_der := hasDerivAt_phaseDerivFun_sub_series N ha (hw_mem y).2 (hw_mem y).1
        exact ((hH_der.scomp y hw_der).congr_deriv (by rw [smul_eq_mul, mul_comm]))
      have hint_y : IntervalIntegrable (fun y : ℝ ↦ G (w y) * Complex.I) volume 0 z.im :=
        ((hG_cont.comp_continuous hw_cont hw_mem).mul continuous_const).intervalIntegrable 0 z.im
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_y hint_y
      have hw_end : w z.im = z + (X : ℂ) := by
        apply Complex.ext <;> simp [w, x, add_comm]
      have hw_start : w 0 = (x : ℂ) := by simp [w]
      rw [hw_end, hw_start] at hftc
      rw [← hftc]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₀ / x ^ (2 * N + 2)) fun y _ ↦ ?_).trans_eq ?_
      · rw [norm_mul, Complex.norm_I, mul_one]
        have hx_wy : x ≤ ‖w y‖ := by
          have hre : (w y).re = x := by simp [w]
          exact (le_abs_self x).trans (by rw [← hre]; exact Complex.abs_re_le_norm (w y))
        exact (hG_bd (hw_mem y).1 (hw_norm y)).trans
          (div_le_div_of_nonneg_left hC₀_pos.le (pow_pos hx_pos _)
            (pow_le_pow_left₀ hx_pos.le hx_wy _))
      · rw [sub_zero]
        ring
    have hdiff_zero :
        Tendsto (fun X : ℝ ↦ H (z + (X : ℂ)) - H ((z.re + X : ℝ) : ℂ)) atTop (𝓝 0) :=
      squeeze_zero_norm' hdiff_bd (by
        have hpow : Tendsto (fun X : ℝ ↦ (z.re + X) ^ (2 * N + 2)) atTop atTop :=
          (tendsto_pow_atTop (Nat.succ_ne_zero _)).comp
            (tendsto_atTop_add_const_left atTop z.re tendsto_id)
        simpa using (tendsto_const_nhds.div_atTop hpow :
          Tendsto (fun X : ℝ ↦ C₀ * |z.im| / (z.re + X) ^ (2 * N + 2)) atTop (𝓝 0)))
    have hreal_zero : Tendsto (fun X : ℝ ↦ H ((z.re + X : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun X : ℝ ↦
          shiftedPhase a ((z.re + X : ℝ) : ℂ) - ((z.re + X : ℝ) : ℂ)) atTop (𝓝 0) :=
        (tendsto_shiftedPhase_sub_id_Ioi ha).comp
          (tendsto_atTop_add_const_left atTop z.re tendsto_id)
      have h2 : Tendsto (fun X : ℝ ↦ ∑ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) /
            (2 * (n : ℂ) + 1) / ((z.re + X : ℝ) : ℂ) ^ (2 * n + 1)) atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range N) fun n _ ↦
          tendsto_const_div_ofReal_pow_add z.re _ (2 * n + 1) (by omega)
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine hadd.congr fun X ↦ ?_
      dsimp only [H, phaseSeriesSum]
      ring
    simpa only [sub_add_cancel, add_zero] using hdiff_zero.add hreal_zero
  have hhor_bd : ∀ X : ℝ, 0 ≤ X →
      ‖H z‖ ≤ ‖H (z + (X : ℂ))‖ + (2 ^ (N + 1) * C₀ / (2 * (N : ℝ) + 1)) / ‖z‖ ^ (2 * N + 1) := by
    intro X hX
    let γ : ℝ → ℂ := fun t ↦ z + (t : ℂ)
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) X, γ t ∈ {u : ℂ | 0 ≤ u.re ∧ u ≠ 0} := fun t ht ↦ by
      have hre : 0 ≤ (γ t).re := by simp [γ]; linarith [ht.1]
      have hnorm_ge : ‖z‖ ^ 2 ≤ ‖γ t‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp only [γ, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
          add_zero]
        nlinarith [ht.1]
      have hnorm_le : ‖z‖ ≤ ‖γ t‖ := by
        have hsqrt := Real.sqrt_le_sqrt hnorm_ge
        rwa [Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq (norm_nonneg (γ t))] at hsqrt
      exact ⟨hre, norm_pos_iff.mp (lt_of_lt_of_le hnorm_pos hnorm_le)⟩
    have hγ_norm : ∀ t ∈ Icc (0 : ℝ) X, R₀ ≤ ‖γ t‖ := fun t ht ↦ by
      have hnorm_ge : ‖z‖ ^ 2 ≤ ‖γ t‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp only [γ, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
          add_zero]
        nlinarith [ht.1]
      have hsqrt := Real.sqrt_le_sqrt hnorm_ge
      rw [Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq (norm_nonneg (γ t))] at hsqrt
      exact hz_norm.trans hsqrt
    have hderiv_t : ∀ t ∈ uIcc (0 : ℝ) X, HasDerivAt (fun s : ℝ ↦ H (γ s)) (G (γ t)) t :=
      fun t ht ↦ by
        rw [uIcc_of_le hX] at ht
        have hγ_der : HasDerivAt γ 1 t :=
          ((hasDerivAt_const t z).add (hasDerivAt_id t).ofReal_comp).congr_deriv (by simp)
        have hH_der := hasDerivAt_phaseDerivFun_sub_series N ha (hγ_mem t ht).2 (hγ_mem t ht).1
        exact (hH_der.scomp t hγ_der).congr_deriv (by rw [smul_eq_mul, one_mul])
    have hint_t : IntervalIntegrable (fun t : ℝ ↦ G (γ t)) volume 0 X :=
      ((hG_cont.comp (continuous_const.add Complex.continuous_ofReal).continuousOn
        (fun t ht ↦ hγ_mem t (uIcc_of_le hX ▸ ht)))).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hint_t
    have hHz : H z = H (z + (X : ℂ)) - ∫ t in (0 : ℝ)..X, G (γ t) := by
      have h0 : γ 0 = z := by simp [γ]
      rw [hftc, h0]
      ring
    have hmaj_int : IntervalIntegrable
        (fun t : ℝ ↦ (2 ^ (N + 1) * C₀) * (‖z‖ + t) ^ (-(2 * (N : ℝ) + 2))) volume 0 X := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hX]
      exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (by dsimp; linarith [ht.1, hnorm_pos]))
    have hpt_le : ∀ t ∈ Ioc (0 : ℝ) X,
        ‖G (γ t)‖ ≤ (2 ^ (N + 1) * C₀) * (‖z‖ + t) ^ (-(2 * (N : ℝ) + 2)) := fun t ht ↦ by
      have hmem := hγ_mem t ⟨ht.1.le, ht.2⟩
      have hnm := hγ_norm t ⟨ht.1.le, ht.2⟩
      have hG1 := hG_bd hmem.1 hnm
      have hsq : (‖z‖ + t) ^ 2 ≤ 2 * ‖γ t‖ ^ 2 := by
        have hnsq : ‖z‖ ^ 2 + t ^ 2 ≤ ‖γ t‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.normSq_apply]
          simp only [γ, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
            add_zero]
          nlinarith [ht.1]
        nlinarith [sq_nonneg (‖z‖ - t)]
      have hpow_le : (‖z‖ + t) ^ (2 * N + 2) ≤ 2 ^ (N + 1) * ‖γ t‖ ^ (2 * N + 2) := by
        have h := pow_le_pow_left₀ (by positivity) hsq (N + 1)
        rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (N + 1) = 2 * N + 2 by ring] at h
        exact h
      have hzt_pos : 0 < ‖z‖ + t := by linarith [ht.1]
      have hγ_pos : 0 < ‖γ t‖ := lt_of_lt_of_le hR₀_pos hnm
      refine hG1.trans ?_
      rw [show -(2 * (N : ℝ) + 2) = -((2 * N + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hzt_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
        div_le_div_iff₀ (pow_pos hγ_pos _) (pow_pos hzt_pos _)]
      calc C₀ * (‖z‖ + t) ^ (2 * N + 2)
        ≤ C₀ * (2 ^ (N + 1) * ‖γ t‖ ^ (2 * N + 2)) :=
          mul_le_mul_of_nonneg_left hpow_le hC₀_pos.le
        _ = 2 ^ (N + 1) * C₀ * ‖γ t‖ ^ (2 * N + 2) := by ring
    have hint_bd : ‖∫ t in (0 : ℝ)..X, G (γ t)‖ ≤
        (2 ^ (N + 1) * C₀ / (2 * (N : ℝ) + 1)) / ‖z‖ ^ (2 * N + 1) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le hX
        (ae_of_all _ fun t ht ↦ hpt_le t ht) hmaj_int).trans ?_
      rw [intervalIntegral.integral_const_mul]
      have hcomp : ∫ t in (0 : ℝ)..X, (‖z‖ + t) ^ (-(2 * (N : ℝ) + 2)) =
          ∫ u in (0 + ‖z‖)..(X + ‖z‖), u ^ (-(2 * (N : ℝ) + 2)) := by
        simpa [add_comm] using
          (intervalIntegral.integral_comp_add_right
            (f := fun u : ℝ ↦ u ^ (-(2 * (N : ℝ) + 2))) ‖z‖ (a := 0) (b := X))
      have hrpow : ∫ u in (0 + ‖z‖)..(X + ‖z‖), u ^ (-(2 * (N : ℝ) + 2)) =
          ((X + ‖z‖) ^ (-(2 * (N : ℝ) + 2) + 1) - ‖z‖ ^ (-(2 * (N : ℝ) + 2) + 1)) /
            (-(2 * (N : ℝ) + 2) + 1) := by
        have h0notin : (0 : ℝ) ∉ [[0 + ‖z‖, X + ‖z‖]] := by
          rw [zero_add, Set.uIcc_of_le (by linarith)]
          intro h0; linarith [h0.1]
        simpa only [zero_add] using integral_rpow (a := 0 + ‖z‖) (b := X + ‖z‖)
          (Or.inr ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], h0notin⟩)
      rw [hcomp, hrpow, show -(2 * (N : ℝ) + 2) + 1 = -(2 * (N : ℝ) + 1) by ring]
      have hdiv_le :
          ((X + ‖z‖) ^ (-(2 * (N : ℝ) + 1)) - ‖z‖ ^ (-(2 * (N : ℝ) + 1))) /
              (-(2 * (N : ℝ) + 1)) ≤
            1 / (2 * (N : ℝ) + 1) / ‖z‖ ^ (2 * N + 1) := by
        have hXnn : 0 ≤ (X + ‖z‖) ^ (-(2 * (N : ℝ) + 1)) :=
          Real.rpow_nonneg (by linarith) _
        rw [div_neg, ← neg_div, neg_sub, show ‖z‖ ^ (-(2 * (N : ℝ) + 1)) =
            (‖z‖ ^ (2 * N + 1))⁻¹ by
          rw [show -(2 * (N : ℝ) + 1) = -((2 * N + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg hnorm_pos.le, Real.rpow_natCast] ]
        have hsub : (‖z‖ ^ (2 * N + 1))⁻¹ - (X + ‖z‖) ^ (-(2 * (N : ℝ) + 1)) ≤
            (‖z‖ ^ (2 * N + 1))⁻¹ := sub_le_self _ hXnn
        refine (div_le_div_of_nonneg_right hsub (by positivity)).trans_eq ?_
        ring
      exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans_eq (by ring)
    rw [hHz]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hint_bd)
  have hRHS_lim : Tendsto
      (fun X : ℝ ↦ ‖H (z + (X : ℂ))‖ + (2 ^ (N + 1) * C₀ / (2 * (N : ℝ) + 1)) / ‖z‖ ^ (2 * N + 1))
      atTop (𝓝 ((2 ^ (N + 1) * C₀ / (2 * (N : ℝ) + 1)) / ‖z‖ ^ (2 * N + 1))) := by
    simpa only [norm_zero, zero_add] using hlim_hor.norm.add tendsto_const_nhds
  exact ge_of_tendsto hRHS_lim ((eventually_ge_atTop (0 : ℝ)).mono hhor_bd)

end DerivativeAndConstant

/-! ### 2. Lemma 3.2(i)-(ii) and imaginary-axis moment integrability -/

section Lemma32

/-- Lemma 3.2(i) (`\label{lemma2}`, `paper.tex:370`): uniform bound
`‖Φ(a, z) - z‖ ≤ C / ‖z‖` on `{z : ℂ | 0 ≤ z.re ∧ R₀ ≤ ‖z‖}`. -/
theorem shiftedPhase_sub_id_bound {a : ℝ} (ha : a < 1) :
    ∃ C > 0, ∃ R₀ > 0, ∀ z : ℂ, 0 ≤ z.re → R₀ ≤ ‖z‖ →
      ‖shiftedPhase a z - z‖ ≤ C / ‖z‖ := by
  obtain ⟨C, hC_pos, R₀, hR₀_pos, hbd⟩ := shiftedPhase_eq_trunc_asymptotic ha 0
  refine ⟨C, hC_pos, R₀, hR₀_pos, fun z hz_re hz_norm ↦ ?_⟩
  simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, zero_add, pow_one] using
    hbd z hz_re hz_norm

/-- Lemma 3.2(i) (`\label{lemma2}`, `paper.tex:370`):
`Φ(a, z) - z = O(z⁻¹)` as `‖z‖ → ∞` with `0 ≤ z.re`. -/
theorem shiftedPhase_sub_id_isBigO {a : ℝ} (ha : a < 1) :
    (fun z : ℂ ↦ shiftedPhase a z - z) =O[Filter.comap norm atTop ⊓ 𝓟 {z : ℂ | 0 ≤ z.re}]
      (fun z ↦ z⁻¹) := by
  obtain ⟨C, _, R₀, _, hbd⟩ := shiftedPhase_sub_id_bound ha
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [eventually_inf_principal]
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop R₀)] with z hz_norm hz_re
  rw [norm_inv, ← div_eq_mul_inv]
  exact hbd z hz_re hz_norm

private lemma re_imag_odd_pow_eq_zero (c : ℝ) (s : ℝ) (n : ℕ) :
    ((-1 : ℂ) ^ n * (c : ℂ) / (2 * (n : ℂ) + 1) /
      (Complex.I * (s : ℂ)) ^ (2 * n + 1)).re = 0 := by
  rw [mul_pow, pow_add, pow_mul, Complex.I_sq, pow_one,
    show (-1 : ℂ) ^ n * Complex.I * (s : ℂ) ^ (2 * n + 1) =
      (-1 : ℂ) ^ n * (s : ℂ) ^ (2 * n + 1) * Complex.I by ring]
  have h1 : (-1 : ℂ) ^ n * (c : ℂ) / (2 * (n : ℂ) + 1) /
      ((-1 : ℂ) ^ n * (s : ℂ) ^ (2 * n + 1) * Complex.I) =
      (((-1 : ℝ) ^ n * c / (2 * (n : ℝ) + 1) / ((-1 : ℝ) ^ n * s ^ (2 * n + 1)) : ℝ) : ℂ) *
        (-Complex.I) := by
    push_cast
    rw [div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  rw [h1, mul_neg, Complex.neg_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, neg_zero]

/-- Super-algebraic decay bound on the imaginary axis: for every `a < 1` and `N : ℕ`,
`|(Φ(a, i * s)).re| ≤ C / s ^ (2 * N + 1)` for `s ≥ R₀`. -/
theorem re_shiftedPhase_imaginary_axis_bound {a : ℝ} (ha : a < 1) (N : ℕ) :
    ∃ C > 0, ∃ R₀ > 0, ∀ s : ℝ, R₀ ≤ s →
      |(shiftedPhase a (Complex.I * (s : ℂ))).re| ≤ C / s ^ (2 * N + 1) := by
  obtain ⟨C, hC_pos, R₀, hR₀_pos, hbd⟩ := shiftedPhase_eq_trunc_asymptotic ha N
  refine ⟨C, hC_pos, R₀, hR₀_pos, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hR₀_pos hs
  have hz_re : 0 ≤ (Complex.I * (s : ℂ)).re := by simp
  have hz_norm : ‖Complex.I * (s : ℂ)‖ = s := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  have h1 := hbd (Complex.I * (s : ℂ)) hz_re (by rw [hz_norm]; exact hs)
  rw [hz_norm] at h1
  have hre :
      (shiftedPhase a (Complex.I * (s : ℂ)) -
        (Complex.I * (s : ℂ) - ∑ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
            (Complex.I * (s : ℂ)) ^ (2 * n + 1))).re =
        (shiftedPhase a (Complex.I * (s : ℂ))).re := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
    have hsum0 : ∑ n ∈ Finset.range N,
        ((-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
          (Complex.I * (s : ℂ)) ^ (2 * n + 1)).re = 0 :=
      Finset.sum_eq_zero fun n _ ↦ re_imag_odd_pow_eq_zero (phaseCoeff n (1 - a)) s n
    rw [hsum0, sub_zero, sub_zero]
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans h1

/-- Lemma 3.2(ii) (`\label{lemma2}`, `paper.tex:371`):
`Re Φ(a, i * s) = o(s ^ (-r))` as `s → +∞` for every `r > 0`. -/
theorem isLittleO_re_shiftedPhase_imaginary_axis {a : ℝ} (ha : a < 1) {r : ℝ} (hr : 0 < r) :
    (fun s : ℝ ↦ (shiftedPhase a (Complex.I * (s : ℂ))).re) =o[atTop] (fun s : ℝ ↦ s ^ (-r)) := by
  let N : ℕ := Nat.floor r + 1
  have hr_lt : r < 2 * (N : ℝ) + 1 := by
    have h1 : r < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one r
    linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨C, _, R₀, hR₀_pos, hbd⟩ := re_shiftedPhase_imaginary_axis_bound ha N
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs h0
    exfalso; exact (Real.rpow_pos_of_pos hs (-r)).ne' h0)]
  refine squeeze_zero_norm' (a := fun s : ℝ ↦ C * s ^ (-(2 * (N : ℝ) + 1 - r)))
    ((eventually_ge_atTop (max R₀ 1)).mono fun s hs ↦ ?_)
    (by simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (N : ℝ) + 1 - r)).const_mul C)
  have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le hR₀_pos (le_max_left _ _)) hs
  have h1 := hbd s ((le_max_left R₀ 1).trans hs)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs_pos (-r))]
  have hinv : (s ^ (-r))⁻¹ = s ^ r := by rw [← Real.rpow_neg hs_pos.le, neg_neg]
  rw [div_eq_mul_inv, hinv]
  refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs_pos.le r)).trans_eq ?_
  rw [← Real.rpow_natCast s (2 * N + 1), div_eq_mul_inv, ← Real.rpow_neg hs_pos.le, mul_assoc,
    ← Real.rpow_add hs_pos, show -((2 * N + 1 : ℕ) : ℝ) + r = -(2 * (N : ℝ) + 1 - r) by
      push_cast; ring]

/-- Integrability of `s ^ (2 * n) * Re Φ(a, i * s)` on `(0, ∞)` for every `a < 1` and `n : ℕ`. -/
theorem integrableOn_rpow_mul_re_shiftedPhase {a : ℝ} (ha : a < 1) (n : ℕ) :
    IntegrableOn
      (fun s : ℝ ↦ s ^ (2 * n) * (shiftedPhase a (Complex.I * (s : ℂ))).re) (Ioi 0) := by
  obtain ⟨C, _, R₀, hR₀_pos, hbd⟩ := re_shiftedPhase_imaginary_axis_bound ha (n + 1)
  let f : ℝ → ℝ := fun s ↦ s ^ (2 * n) * (shiftedPhase a (Complex.I * (s : ℂ))).re
  have hcont : ContinuousOn f (Ici 0) :=
    (continuousOn_pow (2 * n)).mul (Complex.continuous_re.comp_continuousOn
      ((continuousOn_shiftedPhase_re_nonneg ha).comp
        (continuous_const.mul Complex.continuous_ofReal).continuousOn fun s _ ↦ by simp))
  have hint_loc : IntegrableOn f (Ioc 0 R₀) :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_tail : IntegrableOn f (Ioi R₀) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ C * s ^ (-(3 : ℝ))) (Ioi R₀) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hR₀_pos).const_mul C
    refine hdom.mono' ((hcont.mono ((Ioi_subset_Ioi hR₀_pos.le).trans
      Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := hR₀_pos.trans hs
    have h1 := hbd s hs.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs_pos.le _)]
    refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hs_pos.le _)).trans_eq ?_
    rw [show 2 * (n + 1) + 1 = (2 * n) + 3 by ring, pow_add,
      show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
      Real.rpow_natCast]
    field_simp [hs_pos.ne']
  rw [show Ioi (0 : ℝ) = Ioc 0 R₀ ∪ Ioi R₀ from (Ioc_union_Ioi_eq_Ioi hR₀_pos.le).symm]
  exact hint_loc.union hint_tail

end Lemma32

/-! ### 3. Remainder definition, integral representations, `t_n(1 - a) > 0`, and Theorem 1.2 -/

section Theorem12

/-- Asymptotic remainder `R_N^{(φ)}(a, z)` (`\eqref{phiexpansion}`, `paper.tex:194`). -/
noncomputable def phaseRemainder (N : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  shiftedPhase a z -
    (z - ∑ n ∈ Finset.range N,
      (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) / z ^ (2 * n + 1))

/-- Unfolding lemma for `phaseRemainder`. -/
theorem phaseRemainder_def (N : ℕ) (a : ℝ) (z : ℂ) :
    phaseRemainder N a z = shiftedPhase a z -
      (z - ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) / z ^ (2 * n + 1)) :=
  by with_unfolding_all rfl

/-- Truncated expansion for `shiftedPhase a z` (`paper.tex:194, 359`). -/
theorem shiftedPhase_eq_trunc (N : ℕ) (a : ℝ) (z : ℂ) :
    shiftedPhase a z =
      z - ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) / z ^ (2 * n + 1) +
        phaseRemainder N a z := by
  rw [phaseRemainder_def, add_sub_cancel]

/-- Truncated asymptotic expansion `\eqref{phiexpansion}` (`paper.tex:194`). -/
theorem phase_eq_trunc (N : ℕ) (a : ℝ) (z : ℂ) :
    phase a z =
      z + Real.pi / 2 - ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) / z ^ (2 * n + 1) +
        phaseRemainder N a z := by
  have h := shiftedPhase_eq_trunc N a z
  rw [shiftedPhase_def] at h
  linear_combination h

/-- On the positive real axis `x > 0`, `phaseRemainder N a x` is real-valued for `a < 1`. -/
theorem phaseRemainder_im_eq_zero (N : ℕ) {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) :
    (phaseRemainder N a (x : ℂ)).im = 0 := by
  rw [phaseRemainder_def, Complex.sub_im, Complex.sub_im, shiftedPhase_im_eq_zero ha hx.le,
    Complex.ofReal_im, Complex.im_sum]
  have hsum : ∑ n ∈ Finset.range N,
      ((-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
        (x : ℂ) ^ (2 * n + 1)).im = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have heq : (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
        (x : ℂ) ^ (2 * n + 1) =
        (((-1 : ℝ) ^ n * phaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) / x ^ (2 * n + 1) : ℝ) :
          ℂ) := by
      push_cast; rfl
    rw [heq, Complex.ofReal_im]
  rw [hsum, sub_zero, sub_zero]

/-- On `{z : ℂ | 0 < z.re}`, `z ↦ phaseRemainder N a z` is holomorphic (`paper.tex:192`). -/
@[fun_prop] theorem differentiableOn_phaseRemainder_re_pos (N : ℕ) {a : ℝ} (ha : a < 1) :
    DifferentiableOn ℂ (phaseRemainder N a) {z : ℂ | 0 < z.re} := by
  have hsum : DifferentiableOn ℂ (fun z : ℂ ↦ ∑ n ∈ Finset.range N,
      (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) / z ^ (2 * n + 1))
      {z : ℂ | 0 < z.re} := fun z hz ↦
    DifferentiableWithinAt.fun_sum fun n _ ↦ ((differentiableOn_const _).div
      (differentiableOn_id.pow _) fun _ hw ↦
        pow_ne_zero _ (ne_of_apply_ne Complex.re (ne_of_gt hw))) z hz
  exact ((differentiableOn_shiftedPhase_re_pos ha).sub (differentiableOn_id.sub hsum)).congr
    fun _ _ ↦ phaseRemainder_def N a _

private lemma shiftedPhase_sub_id_conj {a : ℝ} (ha : a < 1) (z : ℂ) (hz : 0 ≤ z.re) :
    shiftedPhase a (starRingEnd ℂ z) - starRingEnd ℂ z =
      starRingEnd ℂ (shiftedPhase a z - z) := by
  have harg : z.arg ≠ Real.pi := fun hpi ↦ by
    have hlt := (Complex.arg_eq_pi_iff.mp hpi).1
    linarith
  rw [map_sub, shiftedPhase_conj ha harg]

private lemma shiftedPhase_sub_id_stieltjes_trunc (N : ℕ) {a : ℝ} (ha : a < 1)
    {z : ℂ} (hz : 0 < z.re) :
    shiftedPhase a z - z =
      (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
          (((2 / Real.pi) * ∫ s in Ioi (0 : ℝ),
            s ^ (2 * n) * (shiftedPhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
          z ^ (2 * n + 1)) +
        (-1 : ℂ) ^ N / z ^ (2 * N + 1) * (2 / Real.pi) *
          ∫ s in Ioi (0 : ℝ),
            ((s ^ (2 * N) * (shiftedPhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
              (1 + ((s : ℂ) / z) ^ 2) := by
  have hpow : ∀ m ≤ N, IntegrableOn
      (fun s : ℝ ↦ s ^ (2 * m) *
        (shiftedPhase a (Complex.I * (s : ℂ)) - Complex.I * (s : ℂ)).re) (Ioi 0) :=
    fun m _ ↦ by
      simpa only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero] using integrableOn_rpow_mul_re_shiftedPhase ha m
  have htrunc := rightHalfPlane_stieltjes_trunc
    (H := fun w ↦ shiftedPhase a w - w)
    ((differentiableOn_shiftedPhase_re_pos ha).sub differentiableOn_id)
    ((continuousOn_shiftedPhase_re_nonneg ha).sub continuousOn_id)
    (shiftedPhase_sub_id_conj ha)
    (shiftedPhase_sub_id_bound ha)
    hpow hz
  have heq_f : ∀ s : ℝ, (shiftedPhase a (Complex.I * (s : ℂ)) - Complex.I * (s : ℂ)).re =
      (shiftedPhase a (Complex.I * (s : ℂ))).re := fun s ↦ by simp
  simpa only [heq_f] using htrunc

/-- Stieltjes integral representation `\eqref{phiint}` (`paper.tex:439`) for `0 < z.re` and
`a < 1`. -/
theorem shiftedPhase_eq_stieltjes_integral {a : ℝ} (ha : a < 1) {z : ℂ} (hz : 0 < z.re) :
    shiftedPhase a z = z + (1 / z) * (2 / Real.pi) *
      ∫ s in Ioi (0 : ℝ),
        ((shiftedPhase a (Complex.I * (s : ℂ))).re : ℂ) / (1 + ((s : ℂ) / z) ^ 2) := by
  have hrep := shiftedPhase_sub_id_stieltjes_trunc 0 ha hz
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_zero, zero_add, pow_one,
    one_mul] at hrep
  exact sub_eq_iff_eq_add'.mp hrep

private lemma abs_re_shiftedPhase_sub_id_trunc {a : ℝ} (ha : a < 1) (N : ℕ) :
    ∃ C > 0, ∃ R₀ > 0, ∀ z : ℂ, 0 ≤ z.re → R₀ ≤ ‖z‖ →
      ‖phaseRemainder N a z‖ ≤ C / ‖z‖ ^ (2 * N + 1) := by
  simpa only [phaseRemainder_def] using shiftedPhase_eq_trunc_asymptotic ha N

/-- Stieltjes moment formula `\eqref{tcoeffint}` (`paper.tex:443`) for `t_n(1 - a)`: for all
`n : ℕ` and `a < 1`,
`phaseCoeff n (1 - a) = -(4 * n + 2) / π *`
`∫ s in Ioi 0, s ^ (2 * n) * (shiftedPhase a (i * s)).re`. -/
theorem phaseCoeff_eq_integral (n : ℕ) {a : ℝ} (ha : a < 1) :
    phaseCoeff n (1 - a) = -(4 * (n : ℝ) + 2) / Real.pi *
      ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * (shiftedPhase a (Complex.I * (s : ℂ))).re := by
  let c : ℕ → ℝ := fun m ↦ (2 / Real.pi) *
    ∫ s in Ioi (0 : ℝ), s ^ (2 * m) * (shiftedPhase a (Complex.I * (s : ℂ))).re
  suffices hmain : ∀ m ≤ n, phaseCoeff m (1 - a) = -(2 * (m : ℝ) + 1) * c m by
    have h := hmain n le_rfl
    rw [h]
    dsimp only [c]
    ring
  intro m _
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨C, _, R₀, hR₀_pos, hbd⟩ := abs_re_shiftedPhase_sub_id_trunc ha (k + 1)
    let diff : ℝ := c k + phaseCoeff k (1 - a) / (2 * (k : ℝ) + 1)
    have hdiff_bd : ∀ x : ℝ, max R₀ 1 ≤ x →
        |diff| ≤ (C + |c (k + 1)|) / x ^ 2 := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)) hx
      have hxc_re : 0 < (x : ℂ).re := by simpa using hx_pos
      have htrunc := shiftedPhase_sub_id_stieltjes_trunc (k + 1) ha hxc_re
      have hstieltjes_bd :
          ‖(-1 : ℂ) ^ (k + 1) / (x : ℂ) ^ (2 * (k + 1) + 1) * (2 / Real.pi) *
            ∫ s in Ioi (0 : ℝ),
              ((s ^ (2 * (k + 1)) * (shiftedPhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
                (1 + ((s : ℂ) / (x : ℂ)) ^ 2)‖ ≤
            |c (k + 1)| / x ^ (2 * k + 3) := by
        have h := norm_stieltjes_remainder_le (integrableOn_rpow_mul_re_shiftedPhase ha (k + 1))
          (Or.inr fun s hs ↦ (re_shiftedPhase_imaginary_axis_mem_Ioo ha hs).2.le) hxc_re
        have harg : |(x : ℂ).arg| ≤ Real.pi / 4 := by
          rw [Complex.arg_ofReal_of_nonneg hx_pos.le, abs_zero]
          positivity
        simpa only [ite_eq_left_iff.mpr fun h ↦ absurd harg h, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hx_pos.le, show 2 * (k + 1) + 1 = 2 * k + 3 by ring] using h
      have hasymp_bd : ‖phaseRemainder (k + 1) a (x : ℂ)‖ ≤ C / x ^ (2 * k + 3) := by
        have h := hbd (x : ℂ) (by simp [hx_pos.le])
          (by simpa [Complex.norm_real, Real.norm_of_nonneg hx_pos.le] using
            (le_max_left R₀ 1).trans hx)
        simpa only [Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
          show 2 * (k + 1) + 1 = 2 * k + 3 by ring] using h
      have hsum_diff :
          (∑ m ∈ Finset.range (k + 1), (-1 : ℂ) ^ m * (c m : ℂ) / (x : ℂ) ^ (2 * m + 1)) -
            (-∑ m ∈ Finset.range (k + 1), (-1 : ℂ) ^ m *
              ((phaseCoeff m (1 - a) : ℝ) : ℂ) / (2 * (m : ℂ) + 1) / (x : ℂ) ^ (2 * m + 1)) =
            (-1 : ℂ) ^ k * (diff : ℂ) / (x : ℂ) ^ (2 * k + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, neg_add, add_sub_add_comm,
          sub_neg_eq_add, sub_neg_eq_add]
        have hlt_zero :
            (∑ m ∈ Finset.range k, (-1 : ℂ) ^ m * (c m : ℂ) / (x : ℂ) ^ (2 * m + 1)) +
              (∑ m ∈ Finset.range k, (-1 : ℂ) ^ m * ((phaseCoeff m (1 - a) : ℝ) : ℂ) /
                (2 * (m : ℂ) + 1) / (x : ℂ) ^ (2 * m + 1)) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hm_lt : m < k := Finset.mem_range.mp hm
          have hih := ih m hm_lt (hm_lt.le.trans ‹k ≤ n›)
          have h2m : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
          have heq_c : c m = -(phaseCoeff m (1 - a) / (2 * (m : ℝ) + 1)) := by
            rw [hih]; field_simp [h2m]
          rw [heq_c]
          push_cast
          ring
        rw [hlt_zero, zero_add]
        dsimp only [diff]
        push_cast
        ring
      have hrem_eq :
          (-1 : ℂ) ^ k * (diff : ℂ) / (x : ℂ) ^ (2 * k + 1) =
            phaseRemainder (k + 1) a (x : ℂ) -
              ((-1 : ℂ) ^ (k + 1) / (x : ℂ) ^ (2 * (k + 1) + 1) * (2 / Real.pi) *
                ∫ s in Ioi (0 : ℝ),
                  ((s ^ (2 * (k + 1)) * (shiftedPhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
                    (1 + ((s : ℂ) / (x : ℂ)) ^ 2)) := by
        have h1 : shiftedPhase a (x : ℂ) - (x : ℂ) =
            -∑ m ∈ Finset.range (k + 1), (-1 : ℂ) ^ m * ((phaseCoeff m (1 - a) : ℝ) : ℂ) /
              (2 * (m : ℂ) + 1) / (x : ℂ) ^ (2 * m + 1) +
              phaseRemainder (k + 1) a (x : ℂ) := by
          rw [phaseRemainder_def]; ring
        have h2 : shiftedPhase a (x : ℂ) - (x : ℂ) =
            (∑ m ∈ Finset.range (k + 1), (-1 : ℂ) ^ m * (c m : ℂ) / (x : ℂ) ^ (2 * m + 1)) +
              (-1 : ℂ) ^ (k + 1) / (x : ℂ) ^ (2 * (k + 1) + 1) * (2 / Real.pi) *
                ∫ s in Ioi (0 : ℝ),
                  ((s ^ (2 * (k + 1)) * (shiftedPhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
                    (1 + ((s : ℂ) / (x : ℂ)) ^ 2) := by
          simpa only [c] using htrunc
        rw [← hsum_diff]
        linear_combination h1 - h2
      have hnorm_diff :
          |diff| / x ^ (2 * k + 1) ≤ (C + |c (k + 1)|) / x ^ (2 * k + 3) := by
        have hlhs : ‖(-1 : ℂ) ^ k * (diff : ℂ) / (x : ℂ) ^ (2 * k + 1)‖ =
            |diff| / x ^ (2 * k + 1) := by
          rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hx_pos.le]
        rw [← hlhs, hrem_eq]
        refine (norm_sub_le _ _).trans ?_
        linarith [show C / x ^ (2 * k + 3) + |c (k + 1)| / x ^ (2 * k + 3) =
          (C + |c (k + 1)|) / x ^ (2 * k + 3) by ring]
      have hxpow_pos : 0 < x ^ (2 * k + 1) := pow_pos hx_pos _
      calc |diff| = (|diff| / x ^ (2 * k + 1)) * x ^ (2 * k + 1) := by
            field_simp [hxpow_pos.ne']
        _ ≤ ((C + |c (k + 1)|) / x ^ (2 * k + 3)) * x ^ (2 * k + 1) :=
          mul_le_mul_of_nonneg_right hnorm_diff hxpow_pos.le
        _ = (C + |c (k + 1)|) / x ^ 2 := by
          rw [show 2 * k + 3 = (2 * k + 1) + 2 by ring, pow_add]
          field_simp [hxpow_pos.ne']
    have hlim : Tendsto (fun x : ℝ ↦ (C + |c (k + 1)|) / x ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hle0 : |diff| ≤ 0 := ge_of_tendsto hlim ((eventually_ge_atTop (max R₀ 1)).mono hdiff_bd)
    have hdiff0 : diff = 0 := abs_nonpos_iff.mp hle0
    have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [diff] at hdiff0
    field_simp [h2k] at hdiff0
    linarith

/-- Stieltjes integral representation `\eqref{Rphiint}` (`paper.tex:447`) for `phaseRemainder`
when `a < 1` and `0 < z.re`. -/
theorem phaseRemainder_eq_stieltjes_integral (N : ℕ) {a : ℝ} (ha : a < 1)
    {z : ℂ} (hz : 0 < z.re) :
    phaseRemainder N a z = (-1 : ℂ) ^ N / z ^ (2 * N + 1) * (2 / Real.pi) *
      ∫ s in Ioi (0 : ℝ),
        ((s ^ (2 * N) * (shiftedPhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
          (1 + ((s : ℂ) / z) ^ 2) := by
  have htrunc := shiftedPhase_sub_id_stieltjes_trunc N ha hz
  have hsum_eq :
      ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
          (((2 / Real.pi) * ∫ s in Ioi (0 : ℝ),
            s ^ (2 * n) * (shiftedPhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
          z ^ (2 * n + 1) =
        -∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) /
          (2 * (n : ℂ) + 1) / z ^ (2 * n + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hint := phaseCoeff_eq_integral n ha
    have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hcoeff : (2 / Real.pi) *
        ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * (shiftedPhase a (Complex.I * (s : ℂ))).re =
        -(phaseCoeff n (1 - a) / (2 * (n : ℝ) + 1)) := by
      rw [hint]; field_simp [h2n, Real.pi_ne_zero]; ring
    rw [hcoeff]
    push_cast
    ring
  have hdiff :
      shiftedPhase a z - (z - ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
          ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) / z ^ (2 * n + 1)) =
        (shiftedPhase a z - z) + ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
          ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) / z ^ (2 * n + 1) := by
    ring
  rw [phaseRemainder_def, hdiff, htrunc, hsum_eq]
  ring

/-- Theorem 1.2 positivity (`\label{thm2}`, `paper.tex:200, 449`): `0 < t_n(1 - a)` for ALL
`n : ℕ` and `a < 1`. -/
theorem phaseCoeff_pos (n : ℕ) {a : ℝ} (ha : a < 1) : 0 < phaseCoeff n (1 - a) := by
  rw [phaseCoeff_eq_integral n ha]
  have heq :
      -(4 * (n : ℝ) + 2) / Real.pi *
          ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * (shiftedPhase a (Complex.I * (s : ℂ))).re =
        (4 * (n : ℝ) + 2) / Real.pi *
          ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * (-(shiftedPhase a (Complex.I * (s : ℂ))).re) := by
    have hf : (fun s : ℝ ↦ s ^ (2 * n) * (-(shiftedPhase a (Complex.I * (s : ℂ))).re)) =
        fun s : ℝ ↦ -(s ^ (2 * n) * (shiftedPhase a (Complex.I * (s : ℂ))).re) := by
      funext s; ring
    rw [hf, MeasureTheory.integral_neg]
    ring
  rw [heq]
  have hint_pos :
      0 < ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * (-(shiftedPhase a (Complex.I * (s : ℂ))).re) := by
    have hint : IntegrableOn
        (fun s : ℝ ↦ s ^ (2 * n) * (-(shiftedPhase a (Complex.I * (s : ℂ))).re)) (Ioi 0) := by
      rw [show (fun s : ℝ ↦ s ^ (2 * n) * (-(shiftedPhase a (Complex.I * (s : ℂ))).re)) =
        fun s : ℝ ↦ -(s ^ (2 * n) * (shiftedPhase a (Complex.I * (s : ℂ))).re) by
          funext s; ring]
      exact (integrableOn_rpow_mul_re_shiftedPhase ha n).neg
    have hval : ∀ s ∈ Ioi (0 : ℝ),
        0 < s ^ (2 * n) * (-(shiftedPhase a (Complex.I * (s : ℂ))).re) := fun s hs ↦
      mul_pos (pow_pos hs _) (neg_pos.mpr (re_shiftedPhase_imaginary_axis_mem_Ioo ha hs).2)
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hval s hs).le) hint]
    have hvol : 0 < volume (Ioi (0 : ℝ)) := by simp
    exact lt_of_lt_of_le hvol (measure_mono fun s hs ↦ ⟨(hval s hs).ne', hs⟩)
  exact mul_pos (div_pos (by positivity) Real.pi_pos) hint_pos

/-- Theorem 1.2 sector bound (`\label{thm2}`, `paper.tex:198`): for `a < 1`, `N : ℕ`, and
`0 < z.re`,
`‖R_N^{(φ)}(a, z)‖ ≤ (t_N(1 - a) / (2N + 1)) / ‖z‖ ^ (2N + 1) * sectorFactor z`. -/
theorem norm_phaseRemainder_le (N : ℕ) {a : ℝ} (ha : a < 1) {z : ℂ} (hz : 0 < z.re) :
    ‖phaseRemainder N a z‖ ≤
      phaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / ‖z‖ ^ (2 * N + 1) * sectorFactor z := by
  rw [phaseRemainder_eq_stieltjes_integral N ha hz]
  have hbd := norm_stieltjes_remainder_le (integrableOn_rpow_mul_re_shiftedPhase ha N)
    (Or.inr fun s hs ↦ (re_shiftedPhase_imaginary_axis_mem_Ioo ha hs).2.le) hz
  have hint :
      (2 / Real.pi) *
          ∫ s in Ioi (0 : ℝ), s ^ (2 * N) * (shiftedPhase a (Complex.I * (s : ℂ))).re =
        -(phaseCoeff N (1 - a) / (2 * (N : ℝ) + 1)) := by
    have h := phaseCoeff_eq_integral N ha
    have h2N : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    rw [h]; field_simp [h2N, Real.pi_ne_zero]; ring
  rw [hint, abs_neg, abs_of_pos (div_pos (phaseCoeff_pos N ha) (by positivity)),
    ← sectorFactor_def z] at hbd
  exact hbd

/-- Explicit piecewise sector bound of Theorem 1.2 (`\label{thm2}`, `paper.tex:198`). -/
theorem norm_phaseRemainder_le_ite (N : ℕ) {a : ℝ} (ha : a < 1) {z : ℂ} (hz : 0 < z.re) :
    ‖phaseRemainder N a z‖ ≤
      phaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / ‖z‖ ^ (2 * N + 1) *
        (if |z.arg| ≤ Real.pi / 4 then (1 : ℝ) else |Real.sin (2 * z.arg)|⁻¹) := by
  simpa only [sectorFactor_def] using norm_phaseRemainder_le N ha hz

/-- Theorem 1.2 real-axis enveloping bound (`\label{thm2}`, `paper.tex:200, 468`): for `a < 1`,
`N : ℕ`, and `x > 0`, `R_N^{(φ)}(a, x)` is strictly smaller in magnitude than the first omitted
term `t_N(1 - a) / ((2N + 1) * x ^ (2N + 1))` and has sign `(-1) ^ (N + 1)`. -/
theorem phaseRemainder_enveloping (N : ℕ) {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) :
    |(phaseRemainder N a (x : ℂ)).re| <
        phaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / x ^ (2 * N + 1) ∧
      0 < (-1 : ℝ) ^ (N + 1) * (phaseRemainder N a (x : ℂ)).re := by
  have hxc_re : 0 < (x : ℂ).re := by simpa using hx
  rw [phaseRemainder_eq_stieltjes_integral N ha hxc_re]
  obtain ⟨_, hlt, hmul⟩ := abs_stieltjes_remainder_re_lt_and_mul_pos
    (integrableOn_rpow_mul_re_shiftedPhase ha N)
    (Or.inr fun s hs ↦ (re_shiftedPhase_imaginary_axis_mem_Ioo ha hs).2) hx
  have hT_eq :
      (-1 : ℝ) ^ N *
          ((2 / Real.pi) *
            ∫ s in Ioi (0 : ℝ), s ^ (2 * N) * (shiftedPhase a (Complex.I * (s : ℂ))).re) /
          x ^ (2 * N + 1) =
        (-1 : ℝ) ^ (N + 1) * (phaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / x ^ (2 * N + 1)) := by
    have h := phaseCoeff_eq_integral N ha
    have h2N : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have hint : (2 / Real.pi) *
        ∫ s in Ioi (0 : ℝ), s ^ (2 * N) * (shiftedPhase a (Complex.I * (s : ℂ))).re =
        -(phaseCoeff N (1 - a) / (2 * (N : ℝ) + 1)) := by
      rw [h]; field_simp [h2N, Real.pi_ne_zero]; ring
    rw [hint, pow_succ']
    ring
  rw [hT_eq] at hlt hmul
  have hc_pos : 0 < phaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / x ^ (2 * N + 1) :=
    div_pos (div_pos (phaseCoeff_pos N ha) (by positivity)) (pow_pos hx _)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hc_pos] at hlt
  refine ⟨hlt, ?_⟩
  have hmul' : ((-1 : ℝ) ^ (N + 1) *
      ((-1 : ℂ) ^ N / (x : ℂ) ^ (2 * N + 1) * (2 / Real.pi) *
        ∫ s in Ioi (0 : ℝ),
          ((s ^ (2 * N) * (shiftedPhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
            (1 + ((s : ℂ) / (x : ℂ)) ^ 2)).re) *
      (phaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / x ^ (2 * N + 1)) > 0 := by
    linarith [hmul]
  exact pos_of_mul_pos_left hmul' hc_pos.le

end Theorem12

end Papers.arxiv_2412_19174
