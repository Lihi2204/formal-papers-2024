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
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2412_19174.Defs
public import Papers.arxiv_2412_19174.PhaseInverse
public import Papers.arxiv_2412_19174.ReversionCoefficients

import PaperLib.Combinatorics.Analytic.LagrangeInversion
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Trunc
import Papers.arxiv_2412_19174.Coefficients
import Papers.arxiv_2412_19174.HalfPlaneCauchy
import Papers.arxiv_2412_19174.PhaseAsymptotics

/-!
# Asymptotics of the Inverse Phase `X(a, w)`, Lemma 4.2, and Theorem 1.3

This module formalizes the uniform reversion asymptotic expansion `\eqref{Xasymp}`
(`paper.tex:225`), Lemma 4.2(i)-(ii) (`\label{lemma4}`, `paper.tex:534-546`), the Stieltjes
integral representations `\eqref{ccoeffint}` and `\eqref{Xint}` (`paper.tex:558-560`), strict
positivity `c_n(1 - a) > 0` for all `n : ℕ`, and Theorem 1.3 (`\label{thm3}`,
`paper.tex:233-242, 551-564`) of Gergő Nemes, *Asymptotic expansions for the generalised
trigonometric integral and its zeros*, `arXiv:2412.19174`, under standard Lean axioms.

## Main declarations

- `inversePhase_eq_trunc_asymptotic`: uniform truncated asymptotic expansion `\eqref{Xasymp}` on
  `{w : ℂ | 0 ≤ w.re}` derived directly from `shiftedPhase_eq_trunc_asymptotic` and formal
  polynomial truncation of Lagrange–Bürmann reversion (`ReversionCoefficients`).
- `inversePhase_sub_id_bound`, `inversePhase_sub_id_isBigO`: Lemma 4.2(i).
- `re_inversePhase_imaginary_axis_bound`, `isLittleO_re_inversePhase_imaginary_axis`,
  `integrableOn_rpow_mul_re_inversePhase`: Lemma 4.2(ii) and moment integrability on `(0, ∞)`.
- `inversePhaseRemainder`, `inversePhase_eq_trunc`, `inversePhaseRemainder_im_eq_zero`,
  `differentiableOn_inversePhaseRemainder_re_pos`: remainder API.
- `inversePhase_eq_stieltjes_integral`, `inversePhaseCoeff_eq_integral`,
  `inversePhaseRemainder_eq_stieltjes_integral`, `inversePhaseCoeff_pos`: Stieltjes integral
  representations (`\eqref{ccoeffint}`, `\eqref{Xint}`) and `c_n(1 - a) > 0`.
- `norm_inversePhaseRemainder_le`, `norm_inversePhaseRemainder_le_ite`,
  `inversePhaseRemainder_enveloping`: Theorem 1.3 sector and positive-real enveloping bounds.
-/

public section

namespace Papers.arxiv_2412_19174

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators PowerSeries Real

/-! ### 1. Polynomial truncation of Lagrange reversion and uniform expansion `(1.16)` -/

section ReversionAsymptotics

private lemma coeff_trunc_comp_trunc {R : Type*} [CommRing R] (f g : PowerSeries R)
    (hg : PowerSeries.constantCoeff g = 0) {M k : ℕ} (hk : k < M) :
    ((PowerSeries.trunc M f).comp (PowerSeries.trunc M g)).coeff k =
      PowerSeries.coeff k (f.subst g) := by
  have hgX : (PowerSeries.X : PowerSeries R) ∣ g := PowerSeries.X_dvd_iff.mpr hg
  have hvan : ∀ n : ℕ, k < n → PowerSeries.coeff k (g ^ n) = 0 := fun n hn ↦
    PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hgX n) k hn
  have hpow : ∀ n : ℕ, ((PowerSeries.trunc M g) ^ n).coeff k = PowerSeries.coeff k (g ^ n) := by
    intro n
    calc ((PowerSeries.trunc M g) ^ n).coeff k
        = PowerSeries.coeff k ((PowerSeries.trunc M g : PowerSeries R) ^ n) := by
          rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
      _ = (PowerSeries.trunc M ((PowerSeries.trunc M g : PowerSeries R) ^ n)).coeff k := by
          simp only [PowerSeries.coeff_trunc, hk, ite_true]
      _ = PowerSeries.coeff k (g ^ n) := by
          simp only [PowerSeries.trunc_trunc_pow, PowerSeries.coeff_trunc, hk, ite_true]
  rw [Polynomial.comp, PowerSeries.eval₂_trunc_eq_sum_range, Polynomial.finsetSum_coeff]
  have hlhs : ∑ i ∈ Finset.range M,
      (Polynomial.C (PowerSeries.coeff i f) * (PowerSeries.trunc M g) ^ i).coeff k =
      ∑ i ∈ Finset.range M, PowerSeries.coeff i f • PowerSeries.coeff k (g ^ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_C_mul, hpow i, smul_eq_mul]
  rw [hlhs, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hg),
    finsum_eq_sum_of_support_subset (s := Finset.range M)]
  intro n hn
  simp only [Function.mem_support] at hn
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  have h0 := hvan n (by omega)
  exact hn (by rw [h0, smul_zero])

private lemma X_pow_dvd_poly_lagrange_eq (M : ℕ) :
    Polynomial.X ^ M ∣
      PowerSeries.trunc M phaseLagrangeSeries -
        Polynomial.X * (PowerSeries.trunc M phiSeries).comp
          (PowerSeries.trunc M phaseLagrangeSeries) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, sub_eq_zero]
  have hconst : PowerSeries.constantCoeff phaseLagrangeSeries = 0 := by
    rw [phaseLagrangeSeries_def]
    exact PowerSeries.constantCoeff_lagrangeSeries _ isUnit_constantCoeff_phiSeries
  cases d with
  | zero =>
    rw [PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd hd h,
      PowerSeries.coeff_zero_eq_constantCoeff, hconst, Polynomial.mul_coeff_zero,
      Polynomial.coeff_X_zero, zero_mul]
  | succ k =>
    have hL : PowerSeries.coeff (k + 1) phaseLagrangeSeries =
        PowerSeries.coeff k (phiSeries.subst phaseLagrangeSeries) := by
      conv_lhs =>
        rw [phaseLagrangeSeries_def,
          PowerSeries.lagrangeSeries_eq_X_mul_subst phiSeries isUnit_constantCoeff_phiSeries]
      rw [PowerSeries.coeff_succ_X_mul, ← phaseLagrangeSeries_def]
    rw [PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd hd h,
      Polynomial.coeff_X_mul,
      coeff_trunc_comp_trunc phiSeries phaseLagrangeSeries hconst (by omega), hL]

private lemma X_pow_dvd_poly_lagrange_mul_inv (M : ℕ) :
    Polynomial.X ^ M ∣
      PowerSeries.trunc M phaseLagrangeSeries * PowerSeries.trunc M invPhiSubstSeries -
        Polynomial.X := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, sub_eq_zero]
  have hc : (PowerSeries.trunc M phaseLagrangeSeries *
      PowerSeries.trunc M invPhiSubstSeries).coeff d =
      (PowerSeries.trunc M (((PowerSeries.trunc M phaseLagrangeSeries *
        PowerSeries.trunc M invPhiSubstSeries : Polynomial (Polynomial ℚ)) :
          PowerSeries (Polynomial ℚ)))).coeff d := by
    rw [PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd hd h, Polynomial.coeff_coe]
  rw [hc, Polynomial.coe_mul, PowerSeries.trunc_trunc_mul_trunc, PowerSeries.coeff_trunc,
    ite_eq_left_iff.mpr fun h ↦ absurd hd h, phaseLagrangeSeries_mul_invPhiSubstSeries,
    PowerSeries.coeff_X, Polynomial.coeff_X]
  simp only [eq_comm]

private lemma sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (K : ℕ) (g : ℕ → α) :
    ∑ i ∈ Finset.range (2 * K + 1), g i =
      g 0 + ∑ n ∈ Finset.range K, (g (2 * n + 1) + g (2 * n + 2)) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Finset.sum_range_succ,
      show 2 * k + 2 = (2 * k + 1) + 1 by ring, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    abel

private lemma aeval_phasePoly_rat_complex (m : ℕ) (a : ℝ) :
    Polynomial.aeval (1 - (a : ℂ)) ((phasePoly m).map (algebraMap ℤ ℚ)) =
      ((phaseCoeff m (1 - a) : ℝ) : ℂ) := by
  have hx : (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) := by push_cast; rfl
  rw [hx, phaseCoeff_def, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) =
      (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) := RingHom.ext_int _ _
  rw [hcomp]
  exact (Polynomial.hom_eval₂ (phasePoly m) (algebraMap ℤ ℝ) (algebraMap ℝ ℂ) (1 - a)).symm

private lemma aeval_inversePhasePoly_complex (n : ℕ) (a : ℝ) :
    Polynomial.aeval (1 - (a : ℂ)) (inversePhasePoly n) =
      ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) := by
  have hx : (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) := by push_cast; rfl
  rw [hx, inversePhaseCoeff_def, Polynomial.aeval_def, Polynomial.aeval_def]
  have h1 : (algebraMap ℚ ℂ : ℚ →+* ℂ) = (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) :=
    RingHom.ext_rat _ _
  rw [h1]
  exact (Polynomial.hom_eval₂ (inversePhasePoly n) (algebraMap ℚ ℝ) (algebraMap ℝ ℂ) (1 - a)).symm

private lemma eval_map_trunc_phiSeries (N : ℕ) (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    z * ((PowerSeries.trunc (2 * N + 3) phiSeries).map
        (Polynomial.aeval (1 - (a : ℂ))).toRingHom).eval z⁻¹ =
      z - ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
          z ^ (2 * n + 1) := by
  set ev : Polynomial ℚ →+* ℂ := (Polynomial.aeval (1 - (a : ℂ))).toRingHom
  set PΦ : Polynomial ℂ := (PowerSeries.trunc (2 * N + 3) phiSeries).map ev
  have hsum : PΦ.eval z⁻¹ =
      ∑ i ∈ Finset.range (2 * N + 3), ev (PowerSeries.coeff i phiSeries) * z⁻¹ ^ i := by
    rw [Polynomial.eval_map, ← PowerSeries.eval₂_trunc_eq_sum_range]
  rw [hsum, show 2 * N + 3 = 2 * (N + 1) + 1 by ring, sum_range_two_mul_add_one]
  have h0 : ev (PowerSeries.coeff 0 phiSeries) * z⁻¹ ^ 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_phiSeries, map_one, pow_zero,
      mul_one]
  have hterms : ∑ n ∈ Finset.range (N + 1),
      (ev (PowerSeries.coeff (2 * n + 1) phiSeries) * z⁻¹ ^ (2 * n + 1) +
        ev (PowerSeries.coeff (2 * n + 2) phiSeries) * z⁻¹ ^ (2 * n + 2)) =
      -∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) *
          z⁻¹ ^ (2 * n + 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hc1 : PowerSeries.coeff (2 * n + 1) phiSeries = 0 := by
      rw [← pow_one phiSeries, coeff_two_mul_add_one_phiSeries_pow 1 n]
    have hc2 : PowerSeries.coeff (2 * n + 2) phiSeries =
        ((-1 : ℚ) ^ (n + 1) / (2 * (n : ℚ) + 1)) • (phasePoly n).map (algebraMap ℤ ℚ) := by
      rw [show 2 * n + 2 = 2 * (n + 1) by ring, ← pow_one phiSeries,
        coeff_two_mul_phiSeries_pow 1 (n + 1), pow_one, coeff_succ_phaseUnitSeries]
    have hevC : ∀ q : ℚ, ev (Polynomial.C q) = (q : ℂ) := fun q ↦ by
      dsimp only [ev]; simp [eq_ratCast]
    have hevP : ev ((phasePoly n).map (algebraMap ℤ ℚ)) = ((phaseCoeff n (1 - a) : ℝ) : ℂ) :=
      aeval_phasePoly_rat_complex n a
    rw [hc1, map_zero, zero_mul, zero_add, hc2, Polynomial.smul_eq_C_mul, map_mul, hevC, hevP]
    push_cast
    rw [pow_succ]
    ring
  rw [h0, hterms, mul_add, mul_one, mul_neg, Finset.mul_sum, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show z⁻¹ ^ (2 * n + 2) = z⁻¹ * z⁻¹ ^ (2 * n + 1) by rw [pow_succ'], inv_pow, div_eq_mul_inv]
  have hz_inv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  linear_combination (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) /
    (2 * (n : ℂ) + 1) * (z ^ (2 * n + 1))⁻¹ * hz_inv

private lemma eval_map_trunc_invPhiSubstSeries (N : ℕ) (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    w * ((PowerSeries.trunc (2 * N + 3) invPhiSubstSeries).map
        (Polynomial.aeval (1 - (a : ℂ))).toRingHom).eval w⁻¹ =
      w + ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
          w ^ (2 * n + 1) := by
  set ev : Polynomial ℚ →+* ℂ := (Polynomial.aeval (1 - (a : ℂ))).toRingHom
  set PU : Polynomial ℂ := (PowerSeries.trunc (2 * N + 3) invPhiSubstSeries).map ev
  have hsum : PU.eval w⁻¹ =
      ∑ i ∈ Finset.range (2 * N + 3), ev (PowerSeries.coeff i invPhiSubstSeries) * w⁻¹ ^ i := by
    rw [Polynomial.eval_map, ← PowerSeries.eval₂_trunc_eq_sum_range]
  rw [hsum, show 2 * N + 3 = 2 * (N + 1) + 1 by ring, sum_range_two_mul_add_one]
  have h0 : ev (PowerSeries.coeff 0 invPhiSubstSeries) * w⁻¹ ^ 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_invPhiSubstSeries, map_one,
      pow_zero, mul_one]
  have hterms : ∑ n ∈ Finset.range (N + 1),
      (ev (PowerSeries.coeff (2 * n + 1) invPhiSubstSeries) * w⁻¹ ^ (2 * n + 1) +
        ev (PowerSeries.coeff (2 * n + 2) invPhiSubstSeries) * w⁻¹ ^ (2 * n + 2)) =
      ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) *
          w⁻¹ ^ (2 * n + 2) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hevC : ∀ q : ℚ, ev (Polynomial.C q) = (q : ℂ) := fun q ↦ by
      dsimp only [ev]; simp [eq_ratCast]
    have hevP : ev (inversePhasePoly n) = ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) :=
      aeval_inversePhasePoly_complex n a
    rw [coeff_odd_invPhiSubstSeries, map_zero, zero_mul, zero_add,
      coeff_even_succ_invPhiSubstSeries, Polynomial.smul_eq_C_mul, map_mul, hevC, hevP]
    push_cast
    ring
  rw [h0, hterms, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show w⁻¹ ^ (2 * n + 2) = w⁻¹ * w⁻¹ ^ (2 * n + 1) by rw [pow_succ'], inv_pow, div_eq_mul_inv]
  have hw_inv : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  linear_combination (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) /
    (2 * (n : ℂ) + 1) * (w ^ (2 * n + 1))⁻¹ * hw_inv

private lemma norm_pow_sub_pow_le {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (i : ℕ) :
    ‖u ^ i - v ^ i‖ ≤ (i : ℝ) * ‖u - v‖ := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hsplit : u ^ (k + 1) - v ^ (k + 1) = (u - v) * u ^ k + v * (u ^ k - v ^ k) := by ring
    have hu_pow : ‖u ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
    calc ‖u ^ (k + 1) - v ^ (k + 1)‖
        ≤ ‖(u - v) * u ^ k‖ + ‖v * (u ^ k - v ^ k)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖u - v‖ * 1 + 1 * ((k : ℝ) * ‖u - v‖) := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hu_pow (norm_nonneg _))
            (mul_le_mul hv ih (norm_nonneg _) zero_le_one)
      _ = ((k + 1 : ℕ) : ℝ) * ‖u - v‖ := by push_cast; ring

private lemma poly_lipschitz_closedUnitBall (P : Polynomial ℂ) :
    ∃ L > 0, ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖P.eval u - P.eval v‖ ≤ L * ‖u - v‖ := by
  let L : ℝ := max 1 (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * (i : ℝ))
  refine ⟨L, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u v hu hv ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * u ^ i - P.coeff i * v ^ i‖ ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * (i : ℝ)) * ‖u - v‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hu hv i) (norm_nonneg _)
  exact hterm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma poly_eval_le_of_X_pow_dvd {Q : Polynomial ℂ} {M : ℕ} (hQ : Polynomial.X ^ M ∣ Q) :
    ∃ C > 0, ∀ u : ℂ, ‖u‖ ≤ 1 → ‖Q.eval u‖ ≤ C * ‖u‖ ^ M := by
  obtain ⟨R, rfl⟩ := hQ
  refine ⟨max 1 (∑ i ∈ Finset.range (R.natDegree + 1), ‖R.coeff i‖),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u hu ↦ ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans (le_max_right _ _))
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)

/-- Uniform truncated asymptotic expansion `\eqref{Xasymp}` (`paper.tex:225`) on
`{w : ℂ | 0 ≤ w.re}` for `a < 1`, proved directly from `shiftedPhase_eq_trunc_asymptotic`
and formal polynomial truncation of Lagrange–Bürmann reversion (`ReversionCoefficients`). -/
theorem inversePhase_eq_trunc_asymptotic {a : ℝ} (ha : a < 1) (N : ℕ) :
    ∃ C > 0, ∃ R₀ > 0, ∀ w : ℂ, 0 ≤ w.re → R₀ ≤ ‖w‖ →
      ‖inversePhase a w -
        (w + ∑ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) /
            (2 * (n : ℂ) + 1) / w ^ (2 * n + 1))‖ ≤
        C / ‖w‖ ^ (2 * N + 1) := by
  let M : ℕ := 2 * N + 3
  let ev : Polynomial ℚ →+* ℂ := (Polynomial.aeval (1 - (a : ℂ))).toRingHom
  let PΦ : Polynomial ℂ := (PowerSeries.trunc M phiSeries).map ev
  let PT : Polynomial ℂ := (PowerSeries.trunc M phaseLagrangeSeries).map ev
  let PU : Polynomial ℂ := (PowerSeries.trunc M invPhiSubstSeries).map ev
  have hdvd1 : Polynomial.X ^ M ∣ PT - Polynomial.X * PΦ.comp PT := by
    have h1 := (Polynomial.mapRingHom ev).map_dvd (X_pow_dvd_poly_lagrange_eq M)
    simpa [PΦ, PT, Polynomial.map_comp] using h1
  have hdvd2 : Polynomial.X ^ M ∣ PT * PU - Polynomial.X := by
    have h2 := (Polynomial.mapRingHom ev).map_dvd (X_pow_dvd_poly_lagrange_mul_inv M)
    simpa [PT, PU] using h2
  have hdvdT : Polynomial.X ^ 1 ∣ PT := by
    rw [pow_one, Polynomial.X_dvd_iff]
    dsimp only [PT]
    rw [Polynomial.coeff_map, PowerSeries.coeff_trunc,
      ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp only [M]; omega) h,
      PowerSeries.coeff_zero_eq_constantCoeff, phaseLagrangeSeries_def,
      PowerSeries.constantCoeff_lagrangeSeries _ isUnit_constantCoeff_phiSeries, map_zero]
  obtain ⟨B, hB_pos, hB⟩ := exists_bound_shiftedPhase_sub_id ha
  obtain ⟨CΦ, hCΦ_pos, RΦ, hRΦ_pos, hΦ⟩ := shiftedPhase_eq_trunc_asymptotic ha (N + 1)
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := poly_eval_le_of_X_pow_dvd hdvd1
  obtain ⟨C₂, hC₂_pos, hbd₂⟩ := poly_eval_le_of_X_pow_dvd hdvd2
  obtain ⟨CT, hCT_pos, hbdT⟩ := poly_eval_le_of_X_pow_dvd hdvdT
  obtain ⟨L, hL_pos, hLip⟩ := poly_lipschitz_closedUnitBall PΦ
  let BU : ℝ := max 1 (∑ i ∈ Finset.range (PU.natDegree + 1), ‖PU.coeff i‖)
  have hBU_pos : 0 < BU := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_Z : ℝ := 2 * (2 ^ (2 * N + 4) * CΦ + C₁)
  let C_rem : ℝ := 2 * (C₂ + C_Z * BU)
  let C_last : ℝ := |inversePhaseCoeff N (1 - a)| / (2 * (N : ℝ) + 1)
  let R₀ : ℝ := max (max 2 (max (2 * B) (2 * RΦ))) (max CT (2 * L))
  have hR₀_pos : 0 < R₀ :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_rem + C_last, by positivity, R₀, hR₀_pos, fun w hw_re hw_norm ↦ ?_⟩
  have hw2 : 2 ≤ ‖w‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hw_norm)
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hw_mem : w ∈ shiftedPhase a '' {z : ℂ | 0 < z.re} :=
    re_nonneg_subset_image_shiftedPhase ha hw_re
  set z : ℂ := inversePhase a w
  have hz_re : 0 < z.re := re_inversePhase_pos hw_mem
  have hPhi_z : shiftedPhase a z = w := shiftedPhase_inversePhase hw_mem
  have hzw_bd : ‖w - z‖ ≤ B := by
    simpa only [hPhi_z] using hB z hz_re.le
  have h2B : 2 * B ≤ ‖w‖ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hw_norm))
  have hz_norm_lo : (1 / 2 : ℝ) * ‖w‖ ≤ ‖z‖ := by
    have := norm_sub_norm_le w (w - z)
    rw [sub_sub_cancel] at this
    linarith
  have hz_norm_hi : ‖z‖ ≤ 2 * ‖w‖ := by
    have := norm_add_le (z - w) w
    rw [sub_add_cancel, norm_sub_rev] at this
    linarith
  have hz_RΦ : RΦ ≤ ‖z‖ := by
    have : 2 * RΦ ≤ ‖w‖ := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans hw_norm))
    linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  set W : ℂ := w⁻¹
  set Z : ℂ := z⁻¹
  have hW_norm : ‖W‖ = ‖w‖⁻¹ := norm_inv w
  have hZ_norm : ‖Z‖ = ‖z‖⁻¹ := norm_inv z
  have hW_pos : 0 < ‖W‖ := by rw [hW_norm]; exact inv_pos.mpr hw_pos
  have hW_le1 : ‖W‖ ≤ 1 := by
    rw [hW_norm]; exact inv_le_one_of_one_le₀ (by linarith)
  have hZ_le_2W : ‖Z‖ ≤ 2 * ‖W‖ := by
    rw [hZ_norm, hW_norm, show 2 * ‖w‖⁻¹ = ((1 / 2 : ℝ) * ‖w‖)⁻¹ by ring]
    exact inv_anti₀ (by positivity) hz_norm_lo
  have hZ_ge_halfW : (1 / 2 : ℝ) * ‖W‖ ≤ ‖Z‖ := by
    rw [hZ_norm, hW_norm, show (1 / 2 : ℝ) * ‖w‖⁻¹ = (2 * ‖w‖)⁻¹ by ring]
    exact inv_anti₀ hz_pos hz_norm_hi
  have hZ_le1 : ‖Z‖ ≤ 1 := by
    rw [hZ_norm]; exact inv_le_one_of_one_le₀ (by linarith)
  have hPT_le1 : ‖PT.eval W‖ ≤ 1 := by
    have hCT : CT ≤ ‖w‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hw_norm)
    calc ‖PT.eval W‖ ≤ CT * ‖W‖ ^ 1 := hbdT W hW_le1
      _ = CT / ‖w‖ := by rw [pow_one, hW_norm, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one hw_pos).mpr hCT
  have hΦ_z_bd : ‖w - z * PΦ.eval Z‖ ≤ CΦ / ‖z‖ ^ (2 * N + 3) := by
    have h1 := hΦ z hz_re.le hz_RΦ
    have hev : z * PΦ.eval Z = z - ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * ((phaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
          z ^ (2 * n + 1) := by
      dsimp only [Z, PΦ, M, ev]
      exact eval_map_trunc_phiSeries N a hz0
    rw [hPhi_z, ← hev] at h1
    simpa only [show 2 * (N + 1) + 1 = 2 * N + 3 by ring] using h1
  have hZ_eq_bd : ‖Z - W * PΦ.eval Z‖ ≤ (2 ^ (2 * N + 4) * CΦ) * ‖W‖ ^ M := by
    have hid : Z - W * PΦ.eval Z = W * Z * (w - z * PΦ.eval Z) := by
      dsimp only [W, Z]; field_simp [hw0, hz0]
    rw [hid, norm_mul, norm_mul, hZ_norm]
    calc ‖W‖ * ‖z‖⁻¹ * ‖w - z * PΦ.eval Z‖
        ≤ ‖W‖ * ‖z‖⁻¹ * (CΦ / ‖z‖ ^ (2 * N + 3)) :=
          mul_le_mul_of_nonneg_left hΦ_z_bd (by positivity)
      _ = CΦ * (‖W‖ * ‖Z‖ ^ (2 * N + 4)) := by
          rw [hZ_norm, show 2 * N + 4 = (2 * N + 3) + 1 by ring, pow_succ, inv_pow]; ring
      _ ≤ CΦ * (‖W‖ * (2 * ‖W‖) ^ (2 * N + 4)) := by
          gcongr
      _ = (2 ^ (2 * N + 4) * CΦ) * ‖W‖ ^ (2 * N + 5) := by
          rw [mul_pow, show 2 * N + 5 = (2 * N + 4) + 1 by ring, pow_succ']; ring
      _ ≤ (2 ^ (2 * N + 4) * CΦ) * ‖W‖ ^ M := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg _) hW_le1 (by dsimp only [M]; omega))
            (by positivity)
  have hPT_eq_bd : ‖PT.eval W - W * PΦ.eval (PT.eval W)‖ ≤ C₁ * ‖W‖ ^ M := by
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp] using hbd₁ W hW_le1
  have hZ_PT_bd : ‖Z - PT.eval W‖ ≤ C_Z * ‖W‖ ^ M := by
    have hdiff : Z - PT.eval W =
        (Z - W * PΦ.eval Z) + (W * PΦ.eval (PT.eval W) - PT.eval W) +
          W * (PΦ.eval Z - PΦ.eval (PT.eval W)) := by ring
    have htri : ‖Z - PT.eval W‖ ≤
        ‖Z - W * PΦ.eval Z‖ + ‖PT.eval W - W * PΦ.eval (PT.eval W)‖ +
          ‖W‖ * ‖PΦ.eval Z - PΦ.eval (PT.eval W)‖ := by
      have h1 := norm_add_le ((Z - W * PΦ.eval Z) + (W * PΦ.eval (PT.eval W) - PT.eval W))
        (W * (PΦ.eval Z - PΦ.eval (PT.eval W)))
      have h2 := norm_add_le (Z - W * PΦ.eval Z) (W * PΦ.eval (PT.eval W) - PT.eval W)
      rw [← hdiff, norm_mul] at h1
      rw [norm_sub_rev (W * PΦ.eval (PT.eval W)) (PT.eval W)] at h2
      linarith
    have hWL : ‖W‖ * L ≤ 1 / 2 := by
      have h2L : 2 * L ≤ ‖w‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hw_norm)
      rw [hW_norm, ← div_eq_inv_mul]
      exact (div_le_iff₀ hw_pos).mpr (by linarith)
    have hLip1 := mul_le_mul_of_nonneg_left (hLip Z (PT.eval W) hZ_le1 hPT_le1) (norm_nonneg W)
    have hhalf : (1 / 2 : ℝ) * ‖Z - PT.eval W‖ ≤
        (2 ^ (2 * N + 4) * CΦ + C₁) * ‖W‖ ^ M := by
      nlinarith [norm_nonneg (Z - PT.eval W)]
    linarith [show C_Z = 2 * (2 ^ (2 * N + 4) * CΦ + C₁) from rfl]
  have hPU_bd : ‖PU.eval W‖ ≤ BU := by
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans (le_max_right _ _))
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hW_le1)
  have hPU_diff : ‖z - w * PU.eval W‖ ≤ C_rem / ‖w‖ ^ (2 * N + 1) := by
    have hid : z - w * PU.eval W =
        ((W - PT.eval W * PU.eval W) + (PT.eval W - Z) * PU.eval W) / (Z * W) := by
      dsimp only [W, Z]
      rw [eq_div_iff (mul_ne_zero (inv_ne_zero hz0) (inv_ne_zero hw0))]
      have hz_inv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      have hw_inv : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
      calc (z - w * PU.eval w⁻¹) * (z⁻¹ * w⁻¹)
          = (z * z⁻¹) * w⁻¹ - (w * w⁻¹) * z⁻¹ * PU.eval w⁻¹ := by ring
        _ = 1 * w⁻¹ - 1 * z⁻¹ * PU.eval w⁻¹ := by rw [hz_inv, hw_inv]
        _ = (w⁻¹ - PT.eval w⁻¹ * PU.eval w⁻¹) + (PT.eval w⁻¹ - z⁻¹) * PU.eval w⁻¹ := by ring
    have hinv_bd : ‖PT.eval W * PU.eval W - W‖ ≤ C₂ * ‖W‖ ^ M := by
      simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] using hbd₂ W hW_le1
    have hnum_bd : ‖(W - PT.eval W * PU.eval W) + (PT.eval W - Z) * PU.eval W‖ ≤
        (C₂ + C_Z * BU) * ‖W‖ ^ M := by
      have h1 := norm_add_le (W - PT.eval W * PU.eval W) ((PT.eval W - Z) * PU.eval W)
      rw [norm_sub_rev W, norm_mul, norm_sub_rev (PT.eval W) Z] at h1
      have h2 := mul_le_mul hZ_PT_bd hPU_bd (norm_nonneg _) (by positivity)
      linarith
    have hden_ge : (1 / 2 : ℝ) * ‖W‖ ^ 2 ≤ ‖Z * W‖ := by
      rw [norm_mul]
      calc (1 / 2 : ℝ) * ‖W‖ ^ 2 = ((1 / 2 : ℝ) * ‖W‖) * ‖W‖ := by ring
        _ ≤ ‖Z‖ * ‖W‖ := mul_le_mul_of_nonneg_right hZ_ge_halfW (norm_nonneg W)
    rw [hid, norm_div]
    calc ‖(W - PT.eval W * PU.eval W) + (PT.eval W - Z) * PU.eval W‖ / ‖Z * W‖
        ≤ ((C₂ + C_Z * BU) * ‖W‖ ^ M) / ((1 / 2 : ℝ) * ‖W‖ ^ 2) :=
          div_le_div₀ (by positivity) hnum_bd (by positivity) hden_ge
      _ = C_rem * ‖W‖ ^ (2 * N + 1) := by
          rw [show M = (2 * N + 1) + 2 from rfl, pow_add]
          field_simp [hW_pos.ne']
          ring
      _ = C_rem / ‖w‖ ^ (2 * N + 1) := by rw [hW_norm, inv_pow, div_eq_mul_inv]
  have hevU : w * PU.eval W = w + ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) /
        (2 * (n : ℂ) + 1) / w ^ (2 * n + 1) := by
    dsimp only [W, PU, M, ev]
    exact eval_map_trunc_invPhiSubstSeries N a hw0
  rw [hevU] at hPU_diff
  have hdrop :
      z - (w + ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) /
          (2 * (n : ℂ) + 1) / w ^ (2 * n + 1)) =
        (z - (w + ∑ n ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) /
              (2 * (n : ℂ) + 1) / w ^ (2 * n + 1))) +
          (-1 : ℂ) ^ N * ((inversePhaseCoeff N (1 - a) : ℝ) : ℂ) /
            (2 * (N : ℂ) + 1) / w ^ (2 * N + 1) := by
    rw [Finset.sum_range_succ]; ring
  have hlast :
      ‖(-1 : ℂ) ^ N * ((inversePhaseCoeff N (1 - a) : ℝ) : ℂ) /
          (2 * (N : ℂ) + 1) / w ^ (2 * N + 1)‖ = C_last / ‖w‖ ^ (2 * N + 1) := by
    rw [norm_div, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_pow,
      show (2 * (N : ℂ) + 1) = ((2 * (N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) + 1)]
  rw [hdrop]
  refine (norm_add_le _ _).trans ?_
  rw [hlast]
  linarith [show (C_rem + C_last) / ‖w‖ ^ (2 * N + 1) =
    C_rem / ‖w‖ ^ (2 * N + 1) + C_last / ‖w‖ ^ (2 * N + 1) by ring]

end ReversionAsymptotics

/-! ### 2. Lemma 4.2(i)-(ii) and imaginary-axis moment integrability -/

section Lemma42

/-- Lemma 4.2(i) (`\label{lemma4}`, `paper.tex:534`): uniform bound
`‖X(a, w) - w‖ ≤ C / ‖w‖` on `{w : ℂ | 0 ≤ w.re ∧ R₀ ≤ ‖w‖}`. -/
theorem inversePhase_sub_id_bound {a : ℝ} (ha : a < 1) :
    ∃ C > 0, ∃ R₀ > 0, ∀ w : ℂ, 0 ≤ w.re → R₀ ≤ ‖w‖ →
      ‖inversePhase a w - w‖ ≤ C / ‖w‖ := by
  obtain ⟨C, hC_pos, R₀, hR₀_pos, hbd⟩ := inversePhase_eq_trunc_asymptotic ha 0
  refine ⟨C, hC_pos, R₀, hR₀_pos, fun w hw_re hw_norm ↦ ?_⟩
  simpa only [Finset.range_zero, Finset.sum_empty, add_zero, mul_zero, zero_add, pow_one] using
    hbd w hw_re hw_norm

/-- Lemma 4.2(i) (`\label{lemma4}`, `paper.tex:534`):
`X(a, w) - w = O(w⁻¹)` as `‖w‖ → ∞` with `0 ≤ w.re`. -/
theorem inversePhase_sub_id_isBigO {a : ℝ} (ha : a < 1) :
    (fun w : ℂ ↦ inversePhase a w - w) =O[Filter.comap norm atTop ⊓ 𝓟 {w : ℂ | 0 ≤ w.re}]
      (fun w ↦ w⁻¹) := by
  obtain ⟨C, _, R₀, _, hbd⟩ := inversePhase_sub_id_bound ha
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [eventually_inf_principal]
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop R₀)] with w hw_norm hw_re
  rw [norm_inv, ← div_eq_mul_inv]
  exact hbd w hw_re hw_norm

private lemma re_imag_odd_pow_eq_zero_inv (c s : ℝ) (n : ℕ) :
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
`|(X(a, i * s)).re| ≤ C / s ^ (2 * N + 1)` for `s ≥ R₀`. -/
theorem re_inversePhase_imaginary_axis_bound {a : ℝ} (ha : a < 1) (N : ℕ) :
    ∃ C > 0, ∃ R₀ > 0, ∀ s : ℝ, R₀ ≤ s →
      |(inversePhase a (Complex.I * (s : ℂ))).re| ≤ C / s ^ (2 * N + 1) := by
  obtain ⟨C, hC_pos, R₀, hR₀_pos, hbd⟩ := inversePhase_eq_trunc_asymptotic ha N
  refine ⟨C, hC_pos, R₀, hR₀_pos, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hR₀_pos hs
  have hw_re : 0 ≤ (Complex.I * (s : ℂ)).re := by simp
  have hw_norm : ‖Complex.I * (s : ℂ)‖ = s := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  have h1 := hbd (Complex.I * (s : ℂ)) hw_re (by rw [hw_norm]; exact hs)
  rw [hw_norm] at h1
  have hre :
      (inversePhase a (Complex.I * (s : ℂ)) -
        (Complex.I * (s : ℂ) + ∑ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
            (Complex.I * (s : ℂ)) ^ (2 * n + 1))).re =
        (inversePhase a (Complex.I * (s : ℂ))).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_add, Complex.re_sum]
    have hsum0 : ∑ n ∈ Finset.range N,
        ((-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
          (Complex.I * (s : ℂ)) ^ (2 * n + 1)).re = 0 :=
      Finset.sum_eq_zero fun n _ ↦ re_imag_odd_pow_eq_zero_inv (inversePhaseCoeff n (1 - a)) s n
    rw [hsum0, sub_zero]
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans h1

/-- Lemma 4.2(ii) (`\label{lemma4}`, `paper.tex:535`):
`Re X(a, i * s) = o(s ^ (-r))` as `s → +∞` for every `r > 0`. -/
theorem isLittleO_re_inversePhase_imaginary_axis {a : ℝ} (ha : a < 1) {r : ℝ} (hr : 0 < r) :
    (fun s : ℝ ↦ (inversePhase a (Complex.I * (s : ℂ))).re) =o[atTop]
      (fun s : ℝ ↦ s ^ (-r)) := by
  let N : ℕ := Nat.floor r + 1
  have hr_lt : r < 2 * (N : ℝ) + 1 := by
    have h1 : r < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one r
    linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨C, _, R₀, hR₀_pos, hbd⟩ := re_inversePhase_imaginary_axis_bound ha N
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

/-- Integrability of `s ^ (2 * n) * Re X(a, i * s)` on `(0, ∞)` for every `a < 1` and `n : ℕ`. -/
theorem integrableOn_rpow_mul_re_inversePhase {a : ℝ} (ha : a < 1) (n : ℕ) :
    IntegrableOn
      (fun s : ℝ ↦ s ^ (2 * n) * (inversePhase a (Complex.I * (s : ℂ))).re) (Ioi 0) := by
  obtain ⟨C, _, R₀, hR₀_pos, hbd⟩ := re_inversePhase_imaginary_axis_bound ha (n + 1)
  let f : ℝ → ℝ := fun s ↦ s ^ (2 * n) * (inversePhase a (Complex.I * (s : ℂ))).re
  have hcont : ContinuousOn f (Ici 0) :=
    (continuousOn_pow (2 * n)).mul (Complex.continuous_re.comp_continuousOn
      ((continuousOn_inversePhase_re_nonneg ha).comp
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

end Lemma42

/-! ### 3. Remainder, integral representations, `c_n(1 - a) > 0`, and Theorem 1.3 -/

section Theorem13

/-- Asymptotic remainder `R_N^{(X)}(a, w)` (`\eqref{Xtrunc}`, `paper.tex:235`). -/
noncomputable def inversePhaseRemainder (N : ℕ) (a : ℝ) (w : ℂ) : ℂ :=
  inversePhase a w -
    (w + ∑ n ∈ Finset.range N,
      (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
        w ^ (2 * n + 1))

/-- Unfolding lemma for `inversePhaseRemainder`. -/
theorem inversePhaseRemainder_def (N : ℕ) (a : ℝ) (w : ℂ) :
    inversePhaseRemainder N a w = inversePhase a w -
      (w + ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
          w ^ (2 * n + 1)) := by
  with_unfolding_all rfl

/-- Truncated asymptotic expansion `\eqref{Xtrunc}` (`paper.tex:235`). -/
theorem inversePhase_eq_trunc (N : ℕ) (a : ℝ) (w : ℂ) :
    inversePhase a w =
      w + ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
          w ^ (2 * n + 1) +
        inversePhaseRemainder N a w := by
  rw [inversePhaseRemainder_def, add_sub_cancel]

/-- On `x > π / 4 * (a + |a| - 2)`, `inversePhaseRemainder N a x` is real-valued for `a < 1`. -/
theorem inversePhaseRemainder_im_eq_zero (N : ℕ) {a x : ℝ} (ha : a < 1)
    (hx : Real.pi / 4 * (a + |a| - 2) < x) :
    (inversePhaseRemainder N a (x : ℂ)).im = 0 := by
  rw [inversePhaseRemainder_def, Complex.sub_im, Complex.add_im, inversePhase_im_eq_zero ha hx,
    Complex.ofReal_im, Complex.im_sum]
  have hsum : ∑ n ∈ Finset.range N,
      ((-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
        (x : ℂ) ^ (2 * n + 1)).im = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have heq : (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
        (x : ℂ) ^ (2 * n + 1) =
        (((-1 : ℝ) ^ n * inversePhaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) /
          x ^ (2 * n + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.ofReal_im]
  rw [hsum, add_zero, sub_zero]

/-- On `{w : ℂ | 0 < w.re}`, `w ↦ inversePhaseRemainder N a w` is holomorphic (`paper.tex:233`). -/
@[fun_prop] theorem differentiableOn_inversePhaseRemainder_re_pos (N : ℕ) {a : ℝ} (ha : a < 1) :
    DifferentiableOn ℂ (inversePhaseRemainder N a) {w : ℂ | 0 < w.re} := by
  have hsum : DifferentiableOn ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.range N,
      (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) /
        w ^ (2 * n + 1)) {w : ℂ | 0 < w.re} := fun w hw ↦
    DifferentiableWithinAt.fun_sum fun n _ ↦ ((differentiableOn_const _).div
      (differentiableOn_id.pow _) fun _ hu ↦
        pow_ne_zero _ (ne_of_apply_ne Complex.re (ne_of_gt hu))) w hw
  have hinv : DifferentiableOn ℂ (inversePhase a) {w : ℂ | 0 < w.re} :=
    (differentiableOn_inversePhase_re_nonneg ha).mono fun w hw ↦ by
      change 0 < w.re at hw; change 0 ≤ w.re; exact le_of_lt hw
  exact (hinv.sub (differentiableOn_id.add hsum)).congr fun _ _ ↦ inversePhaseRemainder_def N a _

private lemma inversePhase_sub_id_conj {a : ℝ} (ha : a < 1) (w : ℂ) (hw : 0 ≤ w.re) :
    inversePhase a (starRingEnd ℂ w) - starRingEnd ℂ w =
      starRingEnd ℂ (inversePhase a w - w) := by
  rw [map_sub, inversePhase_conj ha (re_nonneg_subset_image_shiftedPhase ha hw)]

private lemma inversePhase_sub_id_stieltjes_trunc (N : ℕ) {a : ℝ} (ha : a < 1)
    {w : ℂ} (hw : 0 < w.re) :
    inversePhase a w - w =
      (∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
          (((2 / Real.pi) * ∫ s in Ioi (0 : ℝ),
            s ^ (2 * n) * (inversePhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
          w ^ (2 * n + 1)) +
        (-1 : ℂ) ^ N / w ^ (2 * N + 1) * (2 / Real.pi) *
          ∫ s in Ioi (0 : ℝ),
            ((s ^ (2 * N) * (inversePhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
              (1 + ((s : ℂ) / w) ^ 2) := by
  have hpow : ∀ m ≤ N, IntegrableOn
      (fun s : ℝ ↦ s ^ (2 * m) *
        (inversePhase a (Complex.I * (s : ℂ)) - Complex.I * (s : ℂ)).re) (Ioi 0) :=
    fun m _ ↦ by
      simpa only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero] using integrableOn_rpow_mul_re_inversePhase ha m
  have htrunc := rightHalfPlane_stieltjes_trunc
    (H := fun u ↦ inversePhase a u - u)
    ((differentiableOn_inversePhase_re_nonneg ha |>.mono fun u hu ↦ by
        change 0 < u.re at hu; change 0 ≤ u.re; exact le_of_lt hu).sub
      differentiableOn_id)
    ((continuousOn_inversePhase_re_nonneg ha).sub continuousOn_id)
    (inversePhase_sub_id_conj ha)
    (inversePhase_sub_id_bound ha)
    hpow hw
  have heq_f : ∀ s : ℝ, (inversePhase a (Complex.I * (s : ℂ)) - Complex.I * (s : ℂ)).re =
      (inversePhase a (Complex.I * (s : ℂ))).re := fun s ↦ by simp
  simpa only [heq_f] using htrunc

/-- Stieltjes integral representation (`paper.tex:555`) for `X(a, w)` when `a < 1` and
`0 < w.re`. -/
theorem inversePhase_eq_stieltjes_integral {a : ℝ} (ha : a < 1) {w : ℂ} (hw : 0 < w.re) :
    inversePhase a w = w + (1 / w) * (2 / Real.pi) *
      ∫ s in Ioi (0 : ℝ),
        ((inversePhase a (Complex.I * (s : ℂ))).re : ℂ) / (1 + ((s : ℂ) / w) ^ 2) := by
  have hrep := inversePhase_sub_id_stieltjes_trunc 0 ha hw
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_zero, zero_add, pow_one,
    one_mul] at hrep
  exact sub_eq_iff_eq_add'.mp hrep

private lemma abs_inversePhaseRemainder_bound {a : ℝ} (ha : a < 1) (N : ℕ) :
    ∃ C > 0, ∃ R₀ > 0, ∀ w : ℂ, 0 ≤ w.re → R₀ ≤ ‖w‖ →
      ‖inversePhaseRemainder N a w‖ ≤ C / ‖w‖ ^ (2 * N + 1) := by
  simpa only [inversePhaseRemainder_def] using inversePhase_eq_trunc_asymptotic ha N

/-- Stieltjes moment formula `\eqref{ccoeffint}` (`paper.tex:558`) for `c_n(1 - a)`: for all
`n : ℕ` and `a < 1`,
`inversePhaseCoeff n (1 - a) = (4 * n + 2) / π *`
`∫ s in Ioi 0, s ^ (2 * n) * (inversePhase a (i * s)).re`. -/
theorem inversePhaseCoeff_eq_integral (n : ℕ) {a : ℝ} (ha : a < 1) :
    inversePhaseCoeff n (1 - a) = (4 * (n : ℝ) + 2) / Real.pi *
      ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * (inversePhase a (Complex.I * (s : ℂ))).re := by
  let c : ℕ → ℝ := fun m ↦ (2 / Real.pi) *
    ∫ s in Ioi (0 : ℝ), s ^ (2 * m) * (inversePhase a (Complex.I * (s : ℂ))).re
  suffices hmain : ∀ m ≤ n, inversePhaseCoeff m (1 - a) = (2 * (m : ℝ) + 1) * c m by
    have h := hmain n le_rfl
    rw [h]
    dsimp only [c]
    ring
  intro m _
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨C, _, R₀, _, hbd⟩ := abs_inversePhaseRemainder_bound ha (k + 1)
    let diff : ℝ := c k - inversePhaseCoeff k (1 - a) / (2 * (k : ℝ) + 1)
    have hdiff_bd : ∀ x : ℝ, max R₀ 1 ≤ x →
        |diff| ≤ (C + |c (k + 1)|) / x ^ 2 := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)) hx
      have hxc_re : 0 < (x : ℂ).re := by simpa using hx_pos
      have htrunc := inversePhase_sub_id_stieltjes_trunc (k + 1) ha hxc_re
      have hstieltjes_bd :
          ‖(-1 : ℂ) ^ (k + 1) / (x : ℂ) ^ (2 * (k + 1) + 1) * (2 / Real.pi) *
            ∫ s in Ioi (0 : ℝ),
              ((s ^ (2 * (k + 1)) * (inversePhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
                (1 + ((s : ℂ) / (x : ℂ)) ^ 2)‖ ≤
            |c (k + 1)| / x ^ (2 * k + 3) := by
        have h := norm_stieltjes_remainder_le (integrableOn_rpow_mul_re_inversePhase ha (k + 1))
          (Or.inl fun s _ ↦ (re_inversePhase_imaginary_axis_pos ha s).le) hxc_re
        have harg : |(x : ℂ).arg| ≤ Real.pi / 4 := by
          rw [Complex.arg_ofReal_of_nonneg hx_pos.le, abs_zero]
          positivity
        simpa only [ite_eq_left_iff.mpr fun h ↦ absurd harg h, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hx_pos.le, show 2 * (k + 1) + 1 = 2 * k + 3 by ring] using h
      have hasymp_bd : ‖inversePhaseRemainder (k + 1) a (x : ℂ)‖ ≤ C / x ^ (2 * k + 3) := by
        have h := hbd (x : ℂ) (by simp [hx_pos.le])
          (by simpa [Complex.norm_real, Real.norm_of_nonneg hx_pos.le] using
            (le_max_left R₀ 1).trans hx)
        simpa only [Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
          show 2 * (k + 1) + 1 = 2 * k + 3 by ring] using h
      have hsum_diff :
          (∑ m ∈ Finset.range (k + 1), (-1 : ℂ) ^ m * (c m : ℂ) / (x : ℂ) ^ (2 * m + 1)) -
            (∑ m ∈ Finset.range (k + 1), (-1 : ℂ) ^ m *
              ((inversePhaseCoeff m (1 - a) : ℝ) : ℂ) / (2 * (m : ℂ) + 1) /
                (x : ℂ) ^ (2 * m + 1)) =
            (-1 : ℂ) ^ k * (diff : ℂ) / (x : ℂ) ^ (2 * k + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, add_sub_add_comm]
        have hlt_zero :
            (∑ m ∈ Finset.range k, (-1 : ℂ) ^ m * (c m : ℂ) / (x : ℂ) ^ (2 * m + 1)) -
              (∑ m ∈ Finset.range k, (-1 : ℂ) ^ m * ((inversePhaseCoeff m (1 - a) : ℝ) : ℂ) /
                (2 * (m : ℂ) + 1) / (x : ℂ) ^ (2 * m + 1)) = 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hm_lt : m < k := Finset.mem_range.mp hm
          have hih := ih m hm_lt (hm_lt.le.trans ‹k ≤ n›)
          have h2m : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
          have heq_c : c m = inversePhaseCoeff m (1 - a) / (2 * (m : ℝ) + 1) := by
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
            inversePhaseRemainder (k + 1) a (x : ℂ) -
              ((-1 : ℂ) ^ (k + 1) / (x : ℂ) ^ (2 * (k + 1) + 1) * (2 / Real.pi) *
                ∫ s in Ioi (0 : ℝ),
                  ((s ^ (2 * (k + 1)) * (inversePhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
                    (1 + ((s : ℂ) / (x : ℂ)) ^ 2)) := by
        have h1 : inversePhase a (x : ℂ) - (x : ℂ) =
            ∑ m ∈ Finset.range (k + 1), (-1 : ℂ) ^ m * ((inversePhaseCoeff m (1 - a) : ℝ) : ℂ) /
              (2 * (m : ℂ) + 1) / (x : ℂ) ^ (2 * m + 1) +
              inversePhaseRemainder (k + 1) a (x : ℂ) := by
          rw [inversePhaseRemainder_def]; ring
        have h2 : inversePhase a (x : ℂ) - (x : ℂ) =
            (∑ m ∈ Finset.range (k + 1), (-1 : ℂ) ^ m * (c m : ℂ) / (x : ℂ) ^ (2 * m + 1)) +
              (-1 : ℂ) ^ (k + 1) / (x : ℂ) ^ (2 * (k + 1) + 1) * (2 / Real.pi) *
                ∫ s in Ioi (0 : ℝ),
                  ((s ^ (2 * (k + 1)) * (inversePhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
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

/-- Stieltjes integral representation `\eqref{Xint}` (`paper.tex:560`) for
`inversePhaseRemainder` when `a < 1` and `0 < w.re`. -/
theorem inversePhaseRemainder_eq_stieltjes_integral (N : ℕ) {a : ℝ} (ha : a < 1)
    {w : ℂ} (hw : 0 < w.re) :
    inversePhaseRemainder N a w = (-1 : ℂ) ^ N / w ^ (2 * N + 1) * (2 / Real.pi) *
      ∫ s in Ioi (0 : ℝ),
        ((s ^ (2 * N) * (inversePhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
          (1 + ((s : ℂ) / w) ^ 2) := by
  have htrunc := inversePhase_sub_id_stieltjes_trunc N ha hw
  have hsum_eq :
      ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
          (((2 / Real.pi) * ∫ s in Ioi (0 : ℝ),
            s ^ (2 * n) * (inversePhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
          w ^ (2 * n + 1) =
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) /
          (2 * (n : ℂ) + 1) / w ^ (2 * n + 1) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hint := inversePhaseCoeff_eq_integral n ha
    have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hcoeff : (2 / Real.pi) *
        ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * (inversePhase a (Complex.I * (s : ℂ))).re =
        inversePhaseCoeff n (1 - a) / (2 * (n : ℝ) + 1) := by
      rw [hint]; field_simp [h2n, Real.pi_ne_zero]; ring
    rw [hcoeff]
    push_cast
    ring
  have hdiff :
      inversePhase a w - (w + ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
          ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) / w ^ (2 * n + 1)) =
        (inversePhase a w - w) - ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n *
          ((inversePhaseCoeff n (1 - a) : ℝ) : ℂ) / (2 * (n : ℂ) + 1) / w ^ (2 * n + 1) := by
    ring
  rw [inversePhaseRemainder_def, hdiff, htrunc, hsum_eq]
  ring

/-- Theorem 1.3 positivity (`\label{thm3}`, `paper.tex:241, 562`): `0 < c_n(1 - a)` for ALL
`n : ℕ` and `a < 1`. -/
theorem inversePhaseCoeff_pos (n : ℕ) {a : ℝ} (ha : a < 1) : 0 < inversePhaseCoeff n (1 - a) := by
  rw [inversePhaseCoeff_eq_integral n ha]
  have hint_pos :
      0 < ∫ s in Ioi (0 : ℝ), s ^ (2 * n) * (inversePhase a (Complex.I * (s : ℂ))).re := by
    have hval : ∀ s ∈ Ioi (0 : ℝ),
        0 < s ^ (2 * n) * (inversePhase a (Complex.I * (s : ℂ))).re := fun s hs ↦
      mul_pos (pow_pos hs _) (re_inversePhase_imaginary_axis_pos ha s)
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hval s hs).le)
      (integrableOn_rpow_mul_re_inversePhase ha n)]
    have hvol : 0 < volume (Ioi (0 : ℝ)) := by simp
    exact lt_of_lt_of_le hvol (measure_mono fun s hs ↦ ⟨(hval s hs).ne', hs⟩)
  exact mul_pos (div_pos (by positivity) Real.pi_pos) hint_pos

/-- Theorem 1.3 sector bound (`\label{thm3}`, `paper.tex:239`): for `a < 1`, `N : ℕ`, and
`0 < w.re`,
`‖R_N^{(X)}(a, w)‖ ≤ (c_N(1 - a) / (2N + 1)) / ‖w‖ ^ (2N + 1) * sectorFactor w`. -/
theorem norm_inversePhaseRemainder_le (N : ℕ) {a : ℝ} (ha : a < 1) {w : ℂ} (hw : 0 < w.re) :
    ‖inversePhaseRemainder N a w‖ ≤
      inversePhaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / ‖w‖ ^ (2 * N + 1) * sectorFactor w := by
  rw [inversePhaseRemainder_eq_stieltjes_integral N ha hw]
  have hbd := norm_stieltjes_remainder_le (integrableOn_rpow_mul_re_inversePhase ha N)
    (Or.inl fun s _ ↦ (re_inversePhase_imaginary_axis_pos ha s).le) hw
  have hint :
      (2 / Real.pi) *
          ∫ s in Ioi (0 : ℝ), s ^ (2 * N) * (inversePhase a (Complex.I * (s : ℂ))).re =
        inversePhaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) := by
    have h := inversePhaseCoeff_eq_integral N ha
    have h2N : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    rw [h]; field_simp [h2N, Real.pi_ne_zero]; ring
  rw [hint, abs_of_pos (div_pos (inversePhaseCoeff_pos N ha) (by positivity)),
    ← sectorFactor_def w] at hbd
  exact hbd

/-- Explicit piecewise sector bound of Theorem 1.3 (`\label{thm3}`, `paper.tex:239`). -/
theorem norm_inversePhaseRemainder_le_ite (N : ℕ) {a : ℝ} (ha : a < 1) {w : ℂ} (hw : 0 < w.re) :
    ‖inversePhaseRemainder N a w‖ ≤
      inversePhaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / ‖w‖ ^ (2 * N + 1) *
        (if |w.arg| ≤ Real.pi / 4 then (1 : ℝ) else |Real.sin (2 * w.arg)|⁻¹) := by
  simpa only [sectorFactor_def] using norm_inversePhaseRemainder_le N ha hw

/-- Theorem 1.3 real-axis enveloping bound (`\label{thm3}`, `paper.tex:241`): for `a < 1`,
`N : ℕ`, and `x > 0`, `R_N^{(X)}(a, x)` is strictly smaller in magnitude than the first omitted
term `c_N(1 - a) / ((2N + 1) * x ^ (2N + 1))` and has sign `(-1) ^ N`. -/
theorem inversePhaseRemainder_enveloping (N : ℕ) {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) :
    |(inversePhaseRemainder N a (x : ℂ)).re| <
        inversePhaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / x ^ (2 * N + 1) ∧
      0 < (-1 : ℝ) ^ N * (inversePhaseRemainder N a (x : ℂ)).re := by
  have hxc_re : 0 < (x : ℂ).re := by simpa using hx
  rw [inversePhaseRemainder_eq_stieltjes_integral N ha hxc_re]
  obtain ⟨_, hlt, hmul⟩ := abs_stieltjes_remainder_re_lt_and_mul_pos
    (integrableOn_rpow_mul_re_inversePhase ha N)
    (Or.inl fun s _ ↦ re_inversePhase_imaginary_axis_pos ha s) hx
  have hT_eq :
      (-1 : ℝ) ^ N *
          ((2 / Real.pi) *
            ∫ s in Ioi (0 : ℝ), s ^ (2 * N) * (inversePhase a (Complex.I * (s : ℂ))).re) /
          x ^ (2 * N + 1) =
        (-1 : ℝ) ^ N * (inversePhaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / x ^ (2 * N + 1)) := by
    have h := inversePhaseCoeff_eq_integral N ha
    have h2N : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have hint : (2 / Real.pi) *
        ∫ s in Ioi (0 : ℝ), s ^ (2 * N) * (inversePhase a (Complex.I * (s : ℂ))).re =
        inversePhaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) := by
      rw [h]; field_simp [h2N, Real.pi_ne_zero]; ring
    rw [hint]
    ring
  rw [hT_eq] at hlt hmul
  have hc_pos : 0 < inversePhaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / x ^ (2 * N + 1) :=
    div_pos (div_pos (inversePhaseCoeff_pos N ha) (by positivity)) (pow_pos hx _)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hc_pos] at hlt
  refine ⟨hlt, ?_⟩
  have hmul' : ((-1 : ℝ) ^ N *
      ((-1 : ℂ) ^ N / (x : ℂ) ^ (2 * N + 1) * (2 / Real.pi) *
        ∫ s in Ioi (0 : ℝ),
          ((s ^ (2 * N) * (inversePhase a (Complex.I * (s : ℂ))).re : ℝ) : ℂ) /
            (1 + ((s : ℂ) / (x : ℂ)) ^ 2)).re) *
      (inversePhaseCoeff N (1 - a) / (2 * (N : ℝ) + 1) / x ^ (2 * N + 1)) > 0 := by
    linarith [hmul]
  exact pos_of_mul_pos_left hmul' hc_pos.le

end Theorem13

end Papers.arxiv_2412_19174
