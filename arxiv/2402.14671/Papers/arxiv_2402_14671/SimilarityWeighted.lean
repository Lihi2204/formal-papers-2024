module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, L. Oger, J.R. Partington,
   "Linear isometries of Hol(D)", arXiv:2402.14671, https://arxiv.org/abs/2402.14671, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14671.Similarity
public import Papers.arxiv_2402_14671.TwoSeminormSpectrum

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Weighted Composition Operators Similar to Isometries of $\mathrm{Hol}(\mathbb{D})$

Formalization of the remainder of Section 3.3 and Theorem 3.2(iii) of Chalendar--Oger--Partington,
*Linear isometries of $\mathrm{Hol}(\mathbb{D})$* (`arXiv:2402.14671`,
`main.tex`, lines 675--806 and 551--560):

- **Non-elliptic dichotomy (`pointSpectrum_weightedCompOp_non_elliptic`)**: if `extendDisc φ` is
  a non-elliptic holomorphic bijection of `Metric.ball 0 1` and `extendDisc m` is zero-free on
  `ball 0 1`, then `pointSpectrum (weightedCompOp m φ hmaps)` is either `∅` or `{μ | μ ≠ 0}`.
  Consequently, no weighted composition operator with non-elliptic symbol is similar to an
  `IsHolIsometry`.
- **Fixed-zero weight modulus (`weightedCompOp_fixed_zero_norm_eq_one`)**: if `extendDisc φ` is
  an elliptic automorphism fixing `0` and `weightedCompOp m φ hmaps` is similar to an
  `IsHolIsometry`, then `‖extendDisc m 0‖ = 1`.
- **Periodic rotation case (`weightedCompOp_periodic_similar_iff`,
  `weightedCompOp_periodic_similar_iff_prod`)**: for periodic `β : Circle` and
  `φ = (β : ℂ) • monom 1 1`, similarity of `weightedCompOp m φ hmaps` to an `IsHolIsometry` holds
  iff the cycle product `rotCompProd m β N` is constant unimodular iff
  `(pointSpectrum W ∩ {μ | ‖μ‖ = 1}).Nonempty`.
- **Aperiodic rotation case (`weightedCompOp_aperiodic_similar_iff`)**: for aperiodic `β : Circle`
  and `φ = (β : ℂ) • monom 1 1`, similarity of `weightedCompOp m φ hmaps` to an `IsHolIsometry`
  holds iff `(pointSpectrum W ∩ {μ | ‖μ‖ = 1}).Nonempty` (which also forces `m` zero-free on
  `Metric.ball 0 1`, factoring out any zero at `0` in an eigenfunction `f(z) = z ^ k * g(z)`).
- **Theorem 3.2(iii) and unified Theorem 3.2 (`weightedCompOp_similar_isHolIsometry_iff`,
  `similar_isHolIsometry_classification`)**.

## Main declarations

- `Papers.arxiv_2402_14671.pointSpectrum_weightedCompOp_non_elliptic`
- `Papers.arxiv_2402_14671.weightedCompOp_fixed_zero_norm_eq_one`
- `Papers.arxiv_2402_14671.rotCompProd`
- `Papers.arxiv_2402_14671.weightedCompOp_periodic_similar_iff_prod`
- `Papers.arxiv_2402_14671.weightedCompOp_periodic_similar_iff`
- `Papers.arxiv_2402_14671.weightedCompOp_aperiodic_similar_iff`
- `Papers.arxiv_2402_14671.weightedCompOp_similar_isHolIsometry_iff`
- `Papers.arxiv_2402_14671.similar_isHolIsometry_classification`

## Source correspondence

- `main.tex` (`arXiv:2402.14671`):
  - Section 3.3 Case 1 (lines 675--696):
    `Papers.arxiv_2402_14671.pointSpectrum_weightedCompOp_non_elliptic`.
  - Section 3.3 Fixed-zero lemma (lines 712--732):
    `Papers.arxiv_2402_14671.weightedCompOp_fixed_zero_norm_eq_one`.
  - Section 3.3 Case 2 (lines 736--780):
    `Papers.arxiv_2402_14671.rotCompProd`,
    `Papers.arxiv_2402_14671.weightedCompOp_periodic_similar_iff_prod`,
    `Papers.arxiv_2402_14671.weightedCompOp_periodic_similar_iff`.
  - Section 3.3 Case 3 (lines 782--803):
    `Papers.arxiv_2402_14671.weightedCompOp_aperiodic_similar_iff`.
  - Theorem 3.2(iii):
    `Papers.arxiv_2402_14671.weightedCompOp_similar_isHolIsometry_iff`,
    `Papers.arxiv_2402_14671.similar_isHolIsometry_classification`.

## Formalization Notes

- In `main.tex` lines 719--722, the proof of the `< 1` subcase of the fixed-zero lemma writes
  `‖U⁻¹ V^n U g‖_{∞, 0} = ‖W^n g‖_{∞, 0}` and concludes `1 = ‖V^n U g‖_{∞, 0} → 0` from
  continuity of `U`; this direction uses `V^n` in place of `(W⁻¹)^n` and applies continuity on a
  single seminorm index `0`. The formalization proves the `< 1` subcase directly by passing to
  inverse operators `W⁻¹` and `V⁻¹` (`W` is invertible by `isUnit_of_similar_isHolIsometry`),
  where `‖(extendDisc m 0)⁻¹‖ > 1` yields exponential growth at `0` against seminorm continuity
  of `U`.
- In `main.tex` line 795, the proof of the aperiodic case claims that any eigenfunction
  `f ≠ 0` of `W_{m, φ}` (`φ(z) = β z` aperiodic) for a unimodular eigenvalue `λ` has `f(z) ≠ 0`
  for all `z ∈ D`, invoking forward iterates `f(β^n z₀) = 0`. In fact `f` can vanish at `z₀ = 0`
  (e.g. `m = 1`, `W = C_β`, `λ = β`, `f(z) = z` has `f(0) = 0`). Factoring `f(z) = z ^ k * g(z)`
  with `g(0) ≠ 0` replaces `(f, λ)` by `(g, λ * β⁻¹ ^ k)`, and backward iterates `(β⁻¹) ^ n * z₀`
  force `g(z) ≠ 0` everywhere on `D` without assuming `m` is zero-free beforehand.
-/

public section

namespace Papers.arxiv_2402_14671

open Complex Filter Metric Set Topology
open scoped ComplexConjugate NNReal ENNReal

/-! ### Auxiliary helpers for conjugation, power series, and rotations -/

private lemma areSimilar_conj_power {T V : HolUnitDisc →L[ℂ] HolUnitDisc}
    (U : (HolUnitDisc →L[ℂ] HolUnitDisc)ˣ)
    (hU : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc).comp (T.comp U.val) = V) (n : ℕ) :
    (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ n * U.val = V ^ n := by
  have hmul : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T * U.val = V := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]
    exact hU
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one]; exact U.inv_mul
  | succ k ih =>
    have hmid : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (T ^ k * T) * U.val =
        ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ k * U.val) *
          ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T * U.val) := by
      calc (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (T ^ k * T) * U.val
          = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ k *
              ((U.val * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) * (T * U.val)) := by
            rw [U.mul_inv, one_mul]; simp only [mul_assoc]
        _ = ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ k * U.val) *
              ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T * U.val) := by simp only [mul_assoc]
    rw [pow_succ, hmid, ih, hmul, ← pow_succ]

private lemma areSimilar_conj_apply_pow {T V : HolUnitDisc →L[ℂ] HolUnitDisc}
    (U : (HolUnitDisc →L[ℂ] HolUnitDisc)ˣ)
    (hU : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc).comp (T.comp U.val) = V) (n : ℕ)
    (f : HolUnitDisc) :
    (T ^ n) f = (U.val : HolUnitDisc →L[ℂ] HolUnitDisc)
      ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) f)) := by
  have hVpow := areSimilar_conj_power U hU n
  have hL : (U.val : HolUnitDisc →L[ℂ] HolUnitDisc) * (V ^ n) *
      (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) = T ^ n := by
    rw [← hVpow]
    calc (U.val : HolUnitDisc →L[ℂ] HolUnitDisc) *
          ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * T ^ n * U.val) *
          (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)
        = ((U.val : HolUnitDisc →L[ℂ] HolUnitDisc) *
            (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) * T ^ n *
            ((U.val : HolUnitDisc →L[ℂ] HolUnitDisc) *
              (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) := by simp only [mul_assoc]
      _ = T ^ n := by rw [U.mul_inv, one_mul, mul_one]
  exact (congrArg (fun (L : HolUnitDisc →L[ℂ] HolUnitDisc) ↦ L f) hL).symm

private lemma taylorCoeff_smul_disc' {r : ℝ} (hr : 0 < r) (c : ℂ) (f : HolOpenDisk r) (k : ℕ) :
    ProbabilityTheory.taylorCoeff k (c • f) = c * ProbabilityTheory.taylorCoeff k f := by
  have h0 : (0 : ℂ) ∈ ProbabilityTheory.openDisk r := by simpa using hr
  have hsmul : extendDisc (c • f) =ᶠ[𝓝 0] fun z ↦ c * extendDisc f z := by
    filter_upwards [(ProbabilityTheory.openDisk r).isOpen.mem_nhds h0] with z _
    exact extendDisc_smul c f z
  simp only [ProbabilityTheory.taylorCoeff_def, ← extendDisc_def]
  rw [hsmul.iteratedDeriv_eq, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorCoeff_finset_sum_disc {r : ℝ} (hr : 0 < r) {ι : Type*} (s : Finset ι)
    (f : ι → HolOpenDisk r) (k : ℕ) :
    ProbabilityTheory.taylorCoeff k (∑ i ∈ s, f i) =
      ∑ i ∈ s, ProbabilityTheory.taylorCoeff k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ProbabilityTheory.taylorCoeff_zero_fun]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ProbabilityTheory.taylorCoeff_add hr, ih]

private lemma extendDisc_finset_sum' {r : ℝ} {ι : Type*} (s : Finset ι) (f : ι → HolOpenDisk r)
    (z : ℂ) : extendDisc (∑ i ∈ s, f i) z = ∑ i ∈ s, extendDisc (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, extendDisc_add, ih]

private lemma extendDisc_finset_prod {r : ℝ} {ι : Type*} (s : Finset ι)
    (f : ι → HolOpenDisk r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    extendDisc (∏ i ∈ s, f i) z = ∏ i ∈ s, extendDisc (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hz]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, extendDisc_mul, ih]

private lemma extendDisc_eq_tsum_taylorCoeff' (f : HolUnitDisc) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ∑' n : ℕ, ProbabilityTheory.taylorCoeff n f * z ^ n = extendDisc f z := by
  have hts := Complex.taylorSeries_eq_on_ball' (f := extendDisc f) hz
    (differentiableOn_extendDisc f)
  refine (tsum_congr fun n ↦ ?_).trans hts
  rw [ProbabilityTheory.taylorCoeff_def, ← extendDisc_def, div_eq_inv_mul, sub_zero]

private lemma taylorCoeff_tsum_powerSeries {b : ℕ → ℂ} {gfun : ℂ → ℂ}
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable (fun n : ℕ ↦ ‖b n‖ * r ^ n))
    (hg_diff : DifferentiableOn ℂ gfun (ball (0 : ℂ) 1))
    (hg_eq : ∀ z ∈ ball (0 : ℂ) 1, gfun z = ∑' n : ℕ, b n * z ^ n) (n : ℕ) :
    ProbabilityTheory.taylorCoeff n (ofDisc gfun hg_diff) = b n := by
  let g : HolUnitDisc := ofDisc gfun hg_diff
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ b
  have hrad : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_summable (r := (1 / 2 : ℝ≥0)) ?_
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using
      hsum (1 / 2) (by norm_num) (by norm_num)
  have hpow_b : HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' k : ℕ, b k * z ^ k) p 0 (1 / 2 : ℝ≥0) := by
    have hpos : (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by simp
    have h1 := (p.hasFPowerSeriesOnBall (hpos.trans_le hrad)).mono hpos hrad
    refine h1.congr fun z _ ↦ ?_
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq]
    refine tsum_congr fun k ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have hev_b : gfun =ᶠ[𝓝 0] fun z : ℂ ↦ ∑' k : ℕ, b k * z ^ k :=
    eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun z hz ↦ hg_eq z hz
  have hev_g : extendDisc g =ᶠ[𝓝 0] gfun :=
    eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) fun z hz ↦
      extendDisc_ofDisc_of_mem gfun hg_diff hz
  have hpow_ext : HasFPowerSeriesAt (extendDisc g) p 0 :=
    hpow_b.hasFPowerSeriesAt.congr (hev_g.trans hev_b).symm
  have han : AnalyticAt ℂ (extendDisc g) 0 := hpow_ext.analyticAt
  have hpow_tc := han.hasFPowerSeriesAt
  have hp_eq : FormalMultilinearSeries.ofScalars ℂ
      (fun k : ℕ ↦ iteratedDeriv k (extendDisc g) 0 / (k.factorial : ℂ)) = p :=
    hpow_tc.eq_formalMultilinearSeries hpow_ext
  have hfun := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hp_eq
  have hn := congrFun hfun n
  rw [ProbabilityTheory.taylorCoeff_def, ← extendDisc_def]
  exact hn

private lemma iterate_rot_eq (β : Circle) (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (extendDisc ((β : ℂ) • monom 1 1))^[k] z = (β : ℂ) ^ k * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hmem : (β : ℂ) ^ k * z ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball, dist_zero_right, norm_mul, norm_pow, Circle.norm_coe] using hz
    rw [extendDisc_smul, extendDisc_monom 1 hmem, pow_one, ← mul_assoc, ← pow_succ']

private lemma compOp_rot_pow_apply (β : Circle) (k : ℕ) (f : HolUnitDisc) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    extendDisc (((compOp ((β : ℂ) • monom 1 1) (mapsTo_rot β)) ^ k) f) z =
      extendDisc f ((β : ℂ) ^ k * z) := by
  rw [compOp_pow _ (mapsTo_rot β) k f hz, iterate_rot_eq β k hz]

/-! ### 1. Non-Elliptic Case (Section 3.3, Case 1, lines 675--696) -/

private lemma cayley_norm_conj_denom {c ω : ℂ} (hc : ‖c‖ < 1) (hω : ‖ω‖ = 1) :
    1 - conj c * ω ≠ 0 := by
  intro heq
  have h1 : ‖conj c * ω‖ = 1 := by
    have : conj c * ω = 1 := (sub_eq_zero.mp heq).symm
    rw [this, norm_one]
  rw [norm_mul, Complex.norm_conj, hω, mul_one] at h1
  linarith

private lemma cayley_re_pos_iff {ω z : ℂ} (hω : ‖ω‖ = 1) (hne : ω - z ≠ 0) :
    0 < ((ω + z) / (ω - z)).re ↔ z ∈ ball (0 : ℂ) 1 := by
  have hre : ((ω + z) / (ω - z)).re = (1 - ‖z‖ ^ 2) / ‖ω - z‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    have hn1 : ω.re ^ 2 + ω.im ^ 2 = 1 := by
      have hsq : Complex.normSq ω = 1 := by rw [Complex.normSq_eq_norm_sq, hω, one_pow]
      simpa [Complex.normSq_apply, sq] using hsq
    have hn2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      have hsq : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
      simpa [Complex.normSq_apply, sq] using hsq
    have hm1 : (ω + z).re * (ω - z).re + (ω + z).im * (ω - z).im = 1 - ‖z‖ ^ 2 := by
      simp only [add_re, add_im, sub_re, sub_im]
      linarith
    have hsum : (ω + z).re * (ω - z).re / ‖ω - z‖ ^ 2 +
        (ω + z).im * (ω - z).im / ‖ω - z‖ ^ 2 =
        ((ω + z).re * (ω - z).re + (ω + z).im * (ω - z).im) / ‖ω - z‖ ^ 2 := by ring
    rw [hsum, hm1]
  rw [hre, div_pos_iff_of_pos_right (pow_pos (norm_pos_iff.mpr hne) 2), sub_pos,
    mem_ball_zero_iff]
  constructor
  · intro h; nlinarith [norm_nonneg z]
  · intro h; nlinarith [norm_nonneg z]

private lemma cayley_re_zero_of_norm_eq_one {ω ζ : ℂ} (hω : ‖ω‖ = 1) (hζ : ‖ζ‖ = 1)
    (_hne : ω - ζ ≠ 0) : ((ω + ζ) / (ω - ζ)).re = 0 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq]
  have hn1 : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    have hsq : Complex.normSq ω = 1 := by rw [Complex.normSq_eq_norm_sq, hω, one_pow]
    simpa [Complex.normSq_apply, sq] using hsq
  have hn2 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have hsq : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ, one_pow]
    simpa [Complex.normSq_apply, sq] using hsq
  have hm1 : (ω + ζ).re * (ω - ζ).re + (ω + ζ).im * (ω - ζ).im = 0 := by
    simp only [add_re, add_im, sub_re, sub_im]
    linarith
  have hsum : (ω + ζ).re * (ω - ζ).re / ‖ω - ζ‖ ^ 2 +
      (ω + ζ).im * (ω - ζ).im / ‖ω - ζ‖ ^ 2 =
      ((ω + ζ).re * (ω - ζ).re + (ω + ζ).im * (ω - ζ).im) / ‖ω - ζ‖ ^ 2 := by ring
  rw [hsum, hm1, zero_div]

private lemma norm_moebius_eq_one_of_norm_eq_one {u : Circle} {c z : ℂ} (hz : ‖z‖ = 1)
    (hden : 1 - conj c * z ≠ 0) : ‖(u : ℂ) * ((z - c) / (1 - conj c * z))‖ = 1 := by
  have hn : ‖z - c‖ = ‖1 - conj c * z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have hsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
      simpa [Complex.normSq_apply, sq] using hsq
    simp only [sub_re, sub_im, mul_re, mul_im, one_re, one_im, Complex.conj_re, Complex.conj_im]
    calc (z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im)
        = (z.re ^ 2 + z.im ^ 2) + (c.re ^ 2 + c.im ^ 2) - 2 * (c.re * z.re + c.im * z.im) := by
          ring
      _ = 1 + (c.re ^ 2 + c.im ^ 2) * 1 - 2 * (c.re * z.re + c.im * z.im) := by
          rw [h1, mul_one]
      _ = 1 + (c.re ^ 2 + c.im ^ 2) * (z.re ^ 2 + z.im ^ 2) -
            2 * (c.re * z.re + c.im * z.im) := by rw [h1]
      _ = (1 - (c.re * z.re - -c.im * z.im)) * (1 - (c.re * z.re - -c.im * z.im)) +
            (0 - (c.re * z.im + -c.im * z.re)) * (0 - (c.re * z.im + -c.im * z.re)) := by ring
  rw [norm_mul, Circle.norm_coe, one_mul, norm_div, hn, div_self (norm_ne_zero_iff.mpr hden)]

/-- **Non-elliptic dichotomy** (Section 3.3 Case 1, `[ABCC, Prop. 2.3 / Thms. 6.1, 7.1]`):
if `extendDisc φ` is a bijective non-elliptic holomorphic self-map of `Metric.ball 0 1` and
`extendDisc m` is zero-free on `Metric.ball 0 1`, then the point spectrum of
`weightedCompOp m φ hmaps` is either empty or all of `ℂ \ {0}`. -/
theorem pointSpectrum_weightedCompOp_non_elliptic {m φ : HolUnitDisc}
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1))
    (hbij : Set.BijOn (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1))
    (hm0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, extendDisc m z ≠ 0)
    (hnot : ¬ Complex.IsEllipticAut (extendDisc φ)) :
    pointSpectrum (weightedCompOp m φ hmaps) = ∅ ∨
      pointSpectrum (weightedCompOp m φ hmaps) = {μ : ℂ | μ ≠ 0} := by
  classical
  let W := weightedCompOp m φ hmaps
  have huW : IsUnit W := (isUnit_weightedCompOp_iff m φ hmaps).mpr ⟨hbij, hm0⟩
  by_cases hne : (pointSpectrum W).Nonempty
  · right
    obtain ⟨μ, f, hf0, hWf⟩ := hne
    have hμ0 : μ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hWf
      have hinj := ((isUnit_iff_bijective W).mp huW).1
      exact hf0 (hinj (hWf.trans (map_zero W).symm))
    ext ν
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, hg0, hWg⟩ h0
      rw [h0, zero_smul] at hWg
      have hinj := ((isUnit_iff_bijective W).mp huW).1
      exact hg0 (hinj (hWg.trans (map_zero W).symm))
    · intro hν0
      let φinv : ℂ → ℂ := Function.invFunOn (extendDisc φ) (ball 0 1)
      have hφinv_diff : DifferentiableOn ℂ φinv (ball 0 1) := by
        rw [← hbij.image_eq]
        exact (differentiableOn_extendDisc φ).invFunOn isOpen_ball hbij.injOn
      have hφinv_maps : MapsTo φinv (ball (0 : ℂ) 1) (ball 0 1) := fun w hw ↦ by
        rw [← hbij.image_eq] at hw
        exact Function.invFunOn_mem hw
      have hleft : LeftInvOn φinv (extendDisc φ) (ball 0 1) := fun z hz ↦
        hbij.injOn (hφinv_maps (hmaps hz)) hz
          (Function.invFunOn_eq (f := extendDisc φ) (Set.mem_image_of_mem _ hz))
      have hright : RightInvOn φinv (extendDisc φ) (ball 0 1) := fun z hz ↦ by
        have hzb : z ∈ extendDisc φ '' ball (0 : ℂ) 1 := by rwa [hbij.image_eq]
        exact Function.invFunOn_eq (f := extendDisc φ) hzb
      obtain ⟨u, a, -, hauto⟩ :=
        TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
          (differentiableOn_extendDisc φ) hφinv_diff hmaps hφinv_maps hleft hright
      let c : ℂ := (a : ℂ)
      have hc : ‖c‖ < 1 := a.norm_lt_one
      let φ₀ : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - c) / (1 - conj c * z))
      have hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, extendDisc φ z = φ₀ z := fun z hz ↦ by
        let zd : Complex.UnitDisc := ⟨z, hz⟩
        have h1 := hauto zd
        rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at h1
        exact h1
      obtain ⟨ω, ⟨hω_cb, _, hball_fix, hsph⟩, -⟩ :=
        Complex.denjoy_wolff (differentiableOn_extendDisc φ) hmaps hnot
      have hω_not_ball : ω ∉ ball (0 : ℂ) 1 := fun hwb ↦
        hnot (Complex.isEllipticAut_iff.mpr
          ⟨differentiableOn_extendDisc φ, hbij, ω, hwb, (hball_fix hwb).1⟩)
      have hω_sph : ω ∈ sphere (0 : ℂ) 1 := by
        rcases (mem_closedBall_zero_iff.mp hω_cb).lt_or_eq with hlt | heq
        · exact absurd (mem_ball_zero_iff.mpr hlt) hω_not_ball
        · exact mem_sphere_zero_iff_norm.mpr heq
      have hω_norm : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω_sph
      have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
      obtain ⟨hntlim, _⟩ := hsph hω_sph
      have hrad := hntlim.tendsto_radial hω_norm
      have hφ₀_cont : ContinuousAt φ₀ ω :=
        ContinuousAt.mul continuousAt_const <|
          ContinuousAt.div (continuousAt_id.sub continuousAt_const)
            (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
            (cayley_norm_conj_denom hc hω_norm)
      have hrad₀ : Tendsto (fun r : ℝ ↦ φ₀ ((r : ℂ) * ω)) (𝓝[<] 1) (𝓝 (φ₀ ω)) :=
        hφ₀_cont.tendsto.comp ((Continuous.continuousAt (continuous_ofReal.mul continuous_const)
          |>.tendsto).mono_left nhdsWithin_le_nhds |>.trans (by simp))
      have hrad_eq : ∀ᶠ r : ℝ in 𝓝[<] 1, extendDisc φ ((r : ℂ) * ω) = φ₀ ((r : ℂ) * ω) := by
        refine eventually_of_mem (Ioo_mem_nhdsLT one_pos) fun r hr ↦ hφ_eq ((r : ℂ) * ω) ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          hω_norm, mul_one]
        exact hr.2
      have hφ₀ω : φ₀ ω = ω := tendsto_nhds_unique hrad₀ (hrad.congr' hrad_eq)
      let C : ℂ → ℂ := fun z ↦ (ω + z) / (ω - z)
      let Cinv : ℂ → ℂ := fun w ↦ ω * (w - 1) / (w + 1)
      let p₀ : ℂ := 1 - conj c * ω
      let q₀ : ℂ := 1 + conj c * ω
      let d₀ : ℂ := ω * q₀ + (u : ℂ) * (ω + c)
      let A_c : ℂ := 2 * ω * p₀ / d₀
      let B_c : ℂ := (ω * q₀ - (u : ℂ) * (ω + c)) / d₀
      have hp₀ : p₀ ≠ 0 := cayley_norm_conj_denom hc hω_norm
      have hrel : (u : ℂ) * (ω - c) = ω * p₀ := by
        have := hφ₀ω
        dsimp only [φ₀, p₀] at this ⊢
        rwa [mul_div_assoc', div_eq_iff hp₀] at this
      have hd₀_ne : d₀ ≠ 0 := by
        intro hd0
        have hmul : (ω - c) * d₀ = 2 * ω ^ 2 * (1 - conj c * c) := by
          dsimp only [d₀, q₀]
          linear_combination (ω + c) * hrel
        have hcc : 1 - conj c * c ≠ 0 := by
          intro h0
          have h1 : conj c * c = 1 := (sub_eq_zero.mp h0).symm
          have hnorm : ‖c‖ ^ 2 = 1 := by
            have h2 := congrArg Complex.re h1
            have h3 : (conj c * c).re = ‖c‖ ^ 2 := by
              rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
            rw [Complex.one_re] at h2
            linarith
          nlinarith [norm_nonneg c]
        rw [hd0, mul_zero] at hmul
        exact (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hω_ne)) hcc) hmul.symm
      have hC_alg : ∀ z ∈ ball (0 : ℂ) 1, 0 < (C z).re := fun z hz ↦ by
        have hne : ω - z ≠ 0 := fun h0 ↦ by
          have : z = ω := (sub_eq_zero.mp h0).symm
          have hzn := mem_ball_zero_iff.mp hz
          rw [this, hω_norm] at hzn
          linarith
        exact (cayley_re_pos_iff hω_norm hne).mpr hz
      have hCinv_alg : ∀ w : ℂ, 0 < w.re → Cinv w ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
        have hw1 : w + 1 ≠ 0 := fun h0 ↦ by
          have hre : (w + 1).re = 0 := by rw [h0, Complex.zero_re]
          rw [add_re, one_re] at hre
          linarith
        have hnorm : ‖Cinv w‖ < 1 := by
          dsimp only [Cinv]
          rw [norm_div, norm_mul, hω_norm, one_mul, div_lt_one (norm_pos_iff.mpr hw1)]
          rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, add_re,
            add_im, one_re, one_im, sub_zero, add_zero]
          nlinarith
        exact mem_ball_zero_iff.mpr hnorm
      have hF_rat : ∀ w : ℂ, w + 1 ≠ 0 → p₀ * w + q₀ ≠ 0 →
          C (φ₀ (Cinv w)) = A_c * w + B_c := fun w hw1 hpq ↦ by
        have h1z : 1 - conj c * Cinv w = (p₀ * w + q₀) / (w + 1) := by
          dsimp only [Cinv, p₀, q₀]; field_simp [hw1]; ring
        have hzc : Cinv w - c = ((ω - c) * w - (ω + c)) / (w + 1) := by
          dsimp only [Cinv]; field_simp [hw1]; ring
        have hφ_eq_w : φ₀ (Cinv w) =
            ((u : ℂ) * ((ω - c) * w - (ω + c))) / (p₀ * w + q₀) := by
          dsimp only [φ₀]; rw [hzc, h1z, div_div_div_cancel_right₀ hw1, mul_div_assoc]
        have hnum_w : ω + φ₀ (Cinv w) =
            (2 * ω * p₀ * w + (ω * q₀ - (u : ℂ) * (ω + c))) / (p₀ * w + q₀) := by
          rw [hφ_eq_w, eq_div_iff hpq, add_mul, div_mul_cancel₀ _ hpq]
          linear_combination w * hrel
        have hden_w : ω - φ₀ (Cinv w) = d₀ / (p₀ * w + q₀) := by
          rw [hφ_eq_w, eq_div_iff hpq, sub_mul, div_mul_cancel₀ _ hpq]
          dsimp only [d₀]; linear_combination -(w * hrel)
        dsimp only [C, A_c, B_c]
        rw [hnum_w, hden_w, div_div_div_cancel_right₀ hpq]; ring
      have hbdry_re : ∀ y : ℝ, (A_c * (I * (y : ℂ)) + B_c).re = 0 := fun y ↦ by
        let w : ℂ := I * (y : ℂ)
        have hw1 : w + 1 ≠ 0 := fun h0 ↦ by
          have : (w + 1).re = 0 := congrArg Complex.re h0
          simp [w] at this
        have hCinv_norm : ‖Cinv w‖ = 1 := by
          dsimp only [Cinv, w]
          rw [norm_div, norm_mul, hω_norm, one_mul]
          have hnorm_eq : ‖I * (y : ℂ) - 1‖ = ‖I * (y : ℂ) + 1‖ := by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
            simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp
          rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr hw1)]
        have hden_c : 1 - conj c * Cinv w ≠ 0 := by
          intro h0
          have h1 : ‖conj c * Cinv w‖ = 1 := by
            have : conj c * Cinv w = 1 := (sub_eq_zero.mp h0).symm
            rw [this, norm_one]
          rw [norm_mul, Complex.norm_conj, hCinv_norm, mul_one] at h1
          linarith
        have hpq : p₀ * w + q₀ ≠ 0 := by
          have h1z : 1 - conj c * Cinv w = (p₀ * w + q₀) / (w + 1) := by
            dsimp only [Cinv, p₀, q₀]; field_simp [hw1]; ring
          intro h0
          rw [h0, zero_div] at h1z
          exact hden_c h1z
        have hφ_norm : ‖φ₀ (Cinv w)‖ = 1 :=
          norm_moebius_eq_one_of_norm_eq_one hCinv_norm hden_c
        have hωφ_ne : ω - φ₀ (Cinv w) ≠ 0 := by
          have h1z : 1 - conj c * Cinv w = (p₀ * w + q₀) / (w + 1) := by
            dsimp only [Cinv, p₀, q₀]; field_simp [hw1]; ring
          have hzc : Cinv w - c = ((ω - c) * w - (ω + c)) / (w + 1) := by
            dsimp only [Cinv]; field_simp [hw1]; ring
          have hφ_eq_w : φ₀ (Cinv w) =
              ((u : ℂ) * ((ω - c) * w - (ω + c))) / (p₀ * w + q₀) := by
            dsimp only [φ₀]; rw [hzc, h1z, div_div_div_cancel_right₀ hw1, mul_div_assoc]
          have hden_w : ω - φ₀ (Cinv w) = d₀ / (p₀ * w + q₀) := by
            rw [hφ_eq_w, eq_div_iff hpq, sub_mul, div_mul_cancel₀ _ hpq]
            dsimp only [d₀]; linear_combination -(w * hrel)
          rw [hden_w]
          exact div_ne_zero hd₀_ne hpq
        rw [← hF_rat w hw1 hpq]
        exact cayley_re_zero_of_norm_eq_one hω_norm hφ_norm hωφ_ne
      have hB_re : B_c.re = 0 := by simpa using hbdry_re 0
      have hA_im : A_c.im = 0 := by
        have h1 := hbdry_re 1
        simp only [Complex.ofReal_one, mul_one, add_re, mul_re, I_re, I_im, hB_re,
          add_zero] at h1
        linarith
      have hF_re_pos : ∀ w : ℂ, 0 < w.re → 0 < (A_c * w + B_c).re := fun w hw ↦ by
        have hw1 : w + 1 ≠ 0 := fun h0 ↦ by
          have hre : (w + 1).re = 0 := by rw [h0, Complex.zero_re]
          rw [add_re, one_re] at hre
          linarith
        have hz := hCinv_alg w hw
        have hden_c : 1 - conj c * Cinv w ≠ 0 := by
          intro h0
          have h1 : ‖conj c * Cinv w‖ = 1 := by
            have : conj c * Cinv w = 1 := (sub_eq_zero.mp h0).symm
            rw [this, norm_one]
          rw [norm_mul, Complex.norm_conj] at h1
          have hzn := mem_ball_zero_iff.mp hz
          nlinarith [norm_nonneg c, norm_nonneg (Cinv w)]
        have hpq : p₀ * w + q₀ ≠ 0 := by
          have h1z : 1 - conj c * Cinv w = (p₀ * w + q₀) / (w + 1) := by
            dsimp only [Cinv, p₀, q₀]; field_simp [hw1]; ring
          intro h0
          rw [h0, zero_div] at h1z
          exact hden_c h1z
        rw [← hF_rat w hw1 hpq]
        have hφz : φ₀ (Cinv w) ∈ ball (0 : ℂ) 1 := by
          rw [← hφ_eq _ hz]
          exact hmaps hz
        exact hC_alg _ hφz
      have hA_re : 0 < A_c.re := by
        have h1 := hF_re_pos 1 (by norm_num)
        simp only [mul_one, add_re, hB_re, add_zero] at h1
        exact h1
      have hF_eq : ∀ z ∈ ball (0 : ℂ) 1, C (extendDisc φ z) = A_c * C z + B_c := fun z hz ↦ by
        have hCz := hC_alg z hz
        have hCw1 : C z + 1 ≠ 0 := fun h0 ↦ by
          have hre : (C z + 1).re = 0 := by rw [h0, Complex.zero_re]
          rw [add_re, one_re] at hre
          linarith
        have hCinv_Cz : Cinv (C z) = z := by
          have hωz : ω - z ≠ 0 := fun h0 ↦ by
            have : z = ω := (sub_eq_zero.mp h0).symm
            have hzn := mem_ball_zero_iff.mp hz
            rw [this, hω_norm] at hzn
            linarith
          dsimp only [Cinv, C]; field_simp [hωz, hCw1, hω_ne]; ring
        have hden_c : 1 - conj c * z ≠ 0 := by
          intro h0
          have h1 : ‖conj c * z‖ = 1 := by
            have : conj c * z = 1 := (sub_eq_zero.mp h0).symm
            rw [this, norm_one]
          rw [norm_mul, Complex.norm_conj] at h1
          have hzn := mem_ball_zero_iff.mp hz
          nlinarith [norm_nonneg c, norm_nonneg z]
        have hpq : p₀ * C z + q₀ ≠ 0 := by
          have h1z : 1 - conj c * Cinv (C z) = (p₀ * C z + q₀) / (C z + 1) := by
            dsimp only [Cinv, p₀, q₀]; field_simp [hCw1]; ring
          rw [hCinv_Cz] at h1z
          intro h0
          rw [h0, zero_div] at h1z
          exact hden_c h1z
        rw [hφ_eq z hz, ← hCinv_Cz, hF_rat (C z) hCw1 hpq, hCinv_Cz]
      have hA_coe : (A_c.re : ℂ) = A_c := Complex.ext rfl hA_im.symm
      have hB_coe : ((B_c.im : ℂ) * I) = B_c := Complex.ext (by simp [hB_re]) (by simp)
      have hC_diff : DifferentiableOn ℂ C (ball (0 : ℂ) 1) := by
        refine (differentiable_const ω |>.add differentiable_id).differentiableOn.div
          (differentiable_const ω |>.sub differentiable_id).differentiableOn fun z hz h0 ↦ ?_
        have : z = ω := (sub_eq_zero.mp h0).symm
        have hzn := mem_ball_zero_iff.mp hz
        rw [this, hω_norm] at hzn
        linarith
      have hex_k : ∃ k : ℂ → ℂ, DifferentiableOn ℂ k {w : ℂ | 0 < w.re} ∧
          (∀ w : ℂ, 0 < w.re → k w ≠ 0) ∧
          (∀ w : ℂ, 0 < w.re → k (A_c * w + B_c) = (ν / μ) * k w) := by
        by_cases hA1 : A_c.re = 1
        · have hA_eq1 : A_c = 1 := Complex.ext hA1 hA_im
          have hB_ne : B_c ≠ 0 := by
            intro hB0
            have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
            have hC0 : C (extendDisc φ 0) = C 0 := by
              rw [hF_eq 0 h0b, hA_eq1, hB0, one_mul, add_zero]
            have hφ0 : extendDisc φ 0 = 0 := by
              have hC0' : C 0 = 1 := by simp [C, div_self hω_ne]
              rw [hC0'] at hC0
              have hφ0_ne : ω - extendDisc φ 0 ≠ 0 := fun h0 ↦ by
                have : extendDisc φ 0 = ω := (sub_eq_zero.mp h0).symm
                have hzn := mem_ball_zero_iff.mp (hmaps h0b)
                rw [this, hω_norm] at hzn
                linarith
              dsimp only [C] at hC0
              rw [div_eq_one_iff_eq hφ0_ne] at hC0
              have : 2 * extendDisc φ 0 = 0 := by linear_combination hC0
              exact mul_eq_zero.mp this |>.resolve_left two_ne_zero
            exact hnot (Complex.isEllipticAut_iff.mpr
              ⟨differentiableOn_extendDisc φ, hbij, 0, h0b, hφ0⟩)
          let s : ℂ := Complex.log (ν / μ) / B_c
          refine ⟨fun w ↦ Complex.exp (s * w),
            (differentiable_const s |>.mul differentiable_id).cexp.differentiableOn,
            fun w _ ↦ Complex.exp_ne_zero _, fun w _ ↦ ?_⟩
          have hsB : s * B_c = Complex.log (ν / μ) := div_mul_cancel₀ _ hB_ne
          dsimp only
          rw [hA_eq1, one_mul, mul_add, hsB, Complex.exp_add,
            Complex.exp_log (div_ne_zero hν0 hμ0), mul_comm]
        · let a_r : ℝ := A_c.re
          let b_r : ℝ := B_c.im
          let w₀ : ℂ := -((b_r / (a_r - 1) : ℝ) : ℂ) * I
          have hw₀_re : w₀.re = 0 := by
            simp only [w₀, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re,
              mul_zero, Complex.neg_im, Complex.ofReal_im, Complex.I_im, neg_zero, mul_one,
              sub_zero]
          have haff : ∀ w : ℂ, A_c * w + B_c - w₀ = (a_r : ℂ) * (w - w₀) := fun w ↦ by
            have ha1 : (a_r : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hA1
            rw [← hA_coe, ← hB_coe]
            change ((a_r : ℂ) * w + (b_r : ℂ) * I - -((b_r / (a_r - 1) : ℝ) : ℂ) * I =
              (a_r : ℂ) * (w - -((b_r / (a_r - 1) : ℝ) : ℂ) * I))
            push_cast; field_simp [ha1]; ring
          let s : ℂ := Complex.log (ν / μ) / (Real.log a_r : ℂ)
          have hloga_ne : (Real.log a_r : ℂ) ≠ 0 := by
            exact_mod_cast (Real.log_ne_zero_of_pos_of_ne_one hA_re hA1)
          refine ⟨fun w ↦ Complex.exp (s * Complex.log (w - w₀)), fun w hw ↦ ?_,
            fun w _ ↦ Complex.exp_ne_zero _, fun w hw ↦ ?_⟩
          · have hslit : w - w₀ ∈ Complex.slitPlane :=
              Complex.slitPlane_eq_union.symm ▸ Or.inl (by simpa [sub_re, hw₀_re] using hw)
            exact ((differentiableAt_id.sub_const w₀).clog hslit
              |>.const_mul s).cexp.differentiableWithinAt
          · have hne_w : w - w₀ ≠ 0 := fun h0 ↦ by
              have : (w - w₀).re = 0 := by rw [h0]; simp
              have hre : w.re = 0 := by simpa [sub_re, hw₀_re] using this
              have hpos : (0 : ℝ) < w.re := hw
              linarith
            dsimp only
            rw [haff w, Complex.log_ofReal_mul hA_re hne_w, mul_add,
              div_mul_cancel₀ _ hloga_ne, Complex.exp_add,
              Complex.exp_log (div_ne_zero hν0 hμ0), mul_comm]
      obtain ⟨k, hk_diff, hk_ne, hk_eq⟩ := hex_k
      let h : HolUnitDisc := ofDisc (fun z ↦ k (C z)) (hk_diff.comp hC_diff hC_alg)
      let g : HolUnitDisc := h * f
      have hg0 : g ≠ 0 := by
        obtain ⟨z₀, hz₀, hfz₀⟩ : ∃ z₀ ∈ ball (0 : ℂ) 1, extendDisc f z₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hf0 (HolOpenDisk.ext_ball fun z hz ↦ by rw [hall z hz, extendDisc_zero])
        intro hg0
        have hev := congrArg (fun u : HolUnitDisc ↦ extendDisc u z₀) hg0
        rw [extendDisc_zero, extendDisc_mul, extendDisc_ofDisc_of_mem _ _ hz₀] at hev
        exact mul_ne_zero (hk_ne (C z₀) (hC_alg z₀ hz₀)) hfz₀ hev
      refine ⟨g, hg0, HolOpenDisk.ext_ball fun z hz ↦ ?_⟩
      have hφz := hmaps hz
      have hWg : extendDisc (W g) z =
          extendDisc m z * (extendDisc h (extendDisc φ z) * extendDisc f (extendDisc φ z)) := by
        simp only [W, weightedCompOp_apply, g, extendDisc_mul]
      have hWf_z : extendDisc m z * extendDisc f (extendDisc φ z) = μ * extendDisc f z := by
        have hev := congrArg (fun u : HolUnitDisc ↦ extendDisc u z) hWf
        simpa [W, weightedCompOp_apply, extendDisc_smul] using hev
      have hh_z : extendDisc h (extendDisc φ z) = (ν / μ) * extendDisc h z := by
        rw [extendDisc_ofDisc_of_mem _ _ hφz, extendDisc_ofDisc_of_mem _ _ hz, hF_eq z hz]
        exact hk_eq (C z) (hC_alg z hz)
      rw [hWg, hh_z, extendDisc_smul, extendDisc_mul]
      calc extendDisc m z * ((ν / μ) * extendDisc h z * extendDisc f (extendDisc φ z))
          = (ν / μ) * extendDisc h z * (extendDisc m z * extendDisc f (extendDisc φ z)) := by
            ring
        _ = (ν / μ) * extendDisc h z * (μ * extendDisc f z) := by rw [hWf_z]
        _ = ν * (extendDisc h z * extendDisc f z) := by field_simp [hμ0]
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-! ### 2. Fixed-Zero Weight Modulus (Section 3.3, lines 712--732) -/

/-- **Fixed-zero weight modulus** (`main.tex` lines 712--732): if `extendDisc φ` fixes `0` and
`weightedCompOp m φ hmaps` is similar to a Fréchet isometry `V`, then `‖extendDisc m 0‖ = 1`. -/
theorem weightedCompOp_fixed_zero_norm_eq_one {m φ : HolUnitDisc}
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1))
    (hφ0 : extendDisc φ 0 = 0) {V : HolUnitDisc →L[ℂ] HolUnitDisc}
    (hsim : AreSimilar (weightedCompOp m φ hmaps) V) (hV : IsHolIsometry V) :
    ‖extendDisc m 0‖ = 1 := by
  let W := weightedCompOp m φ hmaps
  obtain ⟨U, hU⟩ := hsim
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hWpow0 : ∀ (n : ℕ) (f : HolUnitDisc),
      extendDisc ((W ^ n) f) 0 = (extendDisc m 0) ^ n * extendDisc f 0 := fun n f ↦ by
    rw [weightedCompOp_pow_apply m φ hmaps n f h0, Function.IsFixedPt.iterate hφ0 n]
    have hprod : ∏ j ∈ Finset.range n, extendDisc m ((extendDisc φ)^[j] 0) =
        extendDisc m 0 ^ n := by
      have heq : ∀ j ∈ Finset.range n, extendDisc m ((extendDisc φ)^[j] 0) = extendDisc m 0 :=
        fun j _ ↦ by rw [Function.IsFixedPt.iterate hφ0 j]
      rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_range]
    rw [hprod]
  rcases lt_trichotomy ‖extendDisc m 0‖ 1 with hlt | heq | hgt
  · exfalso
    have huW : IsUnit W := isUnit_of_similar_isHolIsometry ⟨U, hU⟩ hV
    have hm0_ne : extendDisc m 0 ≠ 0 :=
      ((isUnit_weightedCompOp_iff m φ hmaps).mp huW).2 0 h0
    let UW := huW.unit
    have hUW : (UW : HolUnitDisc →L[ℂ] HolUnitDisc) = W := huW.unit_spec
    let Winv : HolUnitDisc →L[ℂ] HolUnitDisc := ↑UW⁻¹
    let UV := hV.isUnit.unit
    have hUV : (UV : HolUnitDisc →L[ℂ] HolUnitDisc) = V := hV.isUnit.unit_spec
    let Vinv : HolUnitDisc →L[ℂ] HolUnitDisc := ↑UV⁻¹
    have hVinv_iso : IsHolIsometry Vinv := fun f k ↦ by
      have hVV : V (Vinv f) = f := by
        have hm : (UV : HolUnitDisc →L[ℂ] HolUnitDisc) * Vinv = 1 := UV.mul_inv
        rw [hUV] at hm
        exact congrArg (fun L : HolUnitDisc →L[ℂ] HolUnitDisc ↦ L f) hm
      calc discExhaustionSeminorm k (Vinv f)
          = discExhaustionSeminorm k (V (Vinv f)) := (hV (Vinv f) k).symm
        _ = discExhaustionSeminorm k f := by rw [hVV]
    have hsim_inv : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc).comp (Winv.comp U.val) = Vinv := by
      have hmul : ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * Winv * U.val) * V = 1 := by
        have hV_eq : V = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * W * U.val := by
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_assoc]
          exact hU.symm
        calc ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * Winv * U.val) * V
            = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * Winv *
                ((U.val * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) * W * U.val) := by
              rw [hV_eq]; simp only [mul_assoc]
          _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (Winv * W) * U.val := by
              rw [U.mul_inv, one_mul]; simp only [mul_assoc]
          _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * U.val := by
              have hww : Winv * (UW : HolUnitDisc →L[ℂ] HolUnitDisc) = 1 := UW.inv_mul
              rw [hUW] at hww; rw [hww, mul_one]
          _ = 1 := U.inv_mul
      have hUV_eq : ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * Winv * U.val) = Vinv := by
        calc ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * Winv * U.val)
            = ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * Winv * U.val) *
                ((UV : HolUnitDisc →L[ℂ] HolUnitDisc) * Vinv) := by rw [UV.mul_inv, mul_one]
          _ = (((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * Winv * U.val) * V) * Vinv := by
              rw [hUV]; simp only [mul_assoc]
          _ = Vinv := by rw [hmul, one_mul]
      rw [← hUV_eq]; rfl
    have hWinv_one_step : ∀ f : HolUnitDisc,
        extendDisc (Winv f) 0 = (extendDisc m 0)⁻¹ * extendDisc f 0 := fun f ↦ by
      have hWW : W (Winv f) = f := by
        have hm : (UW : HolUnitDisc →L[ℂ] HolUnitDisc) * Winv = 1 := UW.mul_inv
        rw [hUW] at hm
        exact congrArg (fun L : HolUnitDisc →L[ℂ] HolUnitDisc ↦ L f) hm
      have hev := congrArg (fun g : HolUnitDisc ↦ extendDisc g 0) hWW
      rw [weightedCompOp_apply, hφ0] at hev
      rw [← hev, inv_mul_cancel_left₀ hm0_ne]
    have hWinv_pow0 : ∀ n : ℕ, extendDisc ((Winv ^ n) 1) 0 = (extendDisc m 0)⁻¹ ^ n := by
      intro n
      induction n with
      | zero => simp [h0]
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          hWinv_one_step, ih, pow_succ']
    let q : Seminorm ℂ HolUnitDisc := (discExhaustionSeminorm 1).comp U.val.toLinearMap
    have hqc : Continuous q :=
      (withSeminorms_discExhaustionSeminorm.continuous_seminorm 1).comp U.val.continuous
    obtain ⟨s, C, -, hC⟩ :=
      Seminorm.bound_of_continuous withSeminorms_discExhaustionSeminorm q hqc
    let M : ℝ := (C : ℝ) * (s.sup discExhaustionSeminorm)
      ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)
    have hbdd : ∀ n : ℕ, ‖(extendDisc m 0)⁻¹‖ ^ n ≤ M := fun n ↦ by
      have heq := areSimilar_conj_apply_pow U hsim_inv n 1
      calc ‖(extendDisc m 0)⁻¹‖ ^ n
          = ‖extendDisc ((Winv ^ n) 1) 0‖ := by rw [hWinv_pow0 n, norm_pow]
        _ = discExhaustionSeminorm 1 ((Winv ^ n) 1) := (discExhaustionSeminorm_one _).symm
        _ = q ((Vinv ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) := by rw [heq]; rfl
        _ ≤ (C • s.sup discExhaustionSeminorm)
              ((Vinv ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) := hC _
        _ = (C : ℝ) * (s.sup discExhaustionSeminorm)
              ((Vinv ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) := rfl
        _ = M := by
            congr 1; rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply]; congr 1
            exact Finset.sup_congr rfl fun k _ ↦ Subtype.ext (hVinv_iso.pow n _ k)
    have hgt_inv : 1 < ‖(extendDisc m 0)⁻¹‖ := by
      rw [norm_inv]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hm0_ne, hlt⟩
    obtain ⟨N, hN⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hgt_inv).eventually_gt_atTop M).exists
    linarith [hbdd N]
  · exact heq
  · exfalso
    let q : Seminorm ℂ HolUnitDisc := (discExhaustionSeminorm 1).comp U.val.toLinearMap
    have hqc : Continuous q :=
      (withSeminorms_discExhaustionSeminorm.continuous_seminorm 1).comp U.val.continuous
    obtain ⟨s, C, -, hC⟩ :=
      Seminorm.bound_of_continuous withSeminorms_discExhaustionSeminorm q hqc
    let M : ℝ := (C : ℝ) * (s.sup discExhaustionSeminorm)
      ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)
    have hbdd : ∀ n : ℕ, ‖extendDisc m 0‖ ^ n ≤ M := fun n ↦ by
      have heq := areSimilar_conj_apply_pow U hU n 1
      calc ‖extendDisc m 0‖ ^ n
          = ‖extendDisc ((W ^ n) 1) 0‖ := by rw [hWpow0 n 1, extendDisc_one h0, mul_one, norm_pow]
        _ = discExhaustionSeminorm 1 ((W ^ n) 1) := (discExhaustionSeminorm_one _).symm
        _ = q ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) := by rw [heq]; rfl
        _ ≤ (C • s.sup discExhaustionSeminorm)
              ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) := hC _
        _ = (C : ℝ) * (s.sup discExhaustionSeminorm)
              ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) := rfl
        _ = M := by
            congr 1; rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply]; congr 1
            exact Finset.sup_congr rfl fun k _ ↦ Subtype.ext (hV.pow n _ k)
    obtain ⟨N, hN⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop M).exists
    linarith [hbdd N]

/-! ### 3. Periodic Rotation Case (Section 3.3, Case 2, lines 736--780) -/

/-- Cycle product `m_N(z) = ∏_{k=0}^{N-1} m(β^k z)` associated with `β : Circle` and `N : ℕ`. -/
@[expose] noncomputable def rotCompProd (m : HolUnitDisc) (β : Circle) (N : ℕ) : HolUnitDisc :=
  ∏ k ∈ Finset.range N, ((compOp ((β : ℂ) • monom 1 1) (mapsTo_rot β)) ^ k) m

theorem rotCompProd_def (m : HolUnitDisc) (β : Circle) (N : ℕ) :
    rotCompProd m β N =
      ∏ k ∈ Finset.range N, ((compOp ((β : ℂ) • monom 1 1) (mapsTo_rot β)) ^ k) m := rfl

@[simp, grind =]
theorem extendDisc_rotCompProd (m : HolUnitDisc) (β : Circle) (N : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    extendDisc (rotCompProd m β N) z =
      ∏ k ∈ Finset.range N, extendDisc m ((β : ℂ) ^ k * z) := by
  rw [rotCompProd_def, extendDisc_finset_prod _ _ hz]
  exact Finset.prod_congr rfl fun k _ ↦ compOp_rot_pow_apply β k m hz

private lemma rotCompProd_mul_eq_pow (m : HolUnitDisc) (β : Circle) (N₀ q : ℕ)
    (hβN : β ^ N₀ = 1) : rotCompProd m β (N₀ * q) = (rotCompProd m β N₀) ^ q := by
  refine HolOpenDisk.ext_ball fun z hz ↦ ?_
  rw [extendDisc_rotCompProd m β (N₀ * q) hz, extendDisc_pow _ q hz,
    extendDisc_rotCompProd m β N₀ hz]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hpow : (β : ℂ) ^ (N₀ * q + k) = (β : ℂ) ^ k := by
      rw [pow_add, pow_mul, ← Circle.coe_pow, hβN, Circle.coe_one, one_pow, one_mul]
    rw [hpow]

private lemma weightedCompOp_periodic_pow_eq (m : HolUnitDisc) {β : Circle} {N : ℕ}
    (hβN : β ^ N = 1) :
    (weightedCompOp m ((β : ℂ) • monom 1 1) (mapsTo_rot β)) ^ N = mulOp (rotCompProd m β N) := by
  ext1 f
  refine HolOpenDisk.ext_ball fun z hz ↦ ?_
  rw [weightedCompOp_pow_apply m _ (mapsTo_rot β) N f hz, mulOp_apply, extendDisc_mul,
    extendDisc_rotCompProd m β N hz, iterate_rot_eq β N hz, ← Circle.coe_pow, hβN,
    Circle.coe_one, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by rw [iterate_rot_eq β j hz]

private lemma weightedCompOp_periodic_conj_of_prod_const (m : HolUnitDisc) {β : Circle}
    (hβ : IsPeriodicRotation β) {u : Circle}
    (hconst : rotCompProd m β (orderOf β) = (u : ℂ) • (1 : HolUnitDisc)) :
    ∃ (w : HolUnitDisc) (α₀ : Circle),
      IsUnit (mulOp w) ∧
      (∀ f : HolUnitDisc,
        mulOp w (weightedCompOp m ((β : ℂ) • monom 1 1) (mapsTo_rot β) f) =
          rotIsoOp α₀ β (mulOp w f)) := by
  classical
  let N₀ : ℕ := orderOf β
  have hfin : IsOfFinOrder β := isOfFinOrder_iff_pow_eq_one.mpr hβ
  have hN₀_pos : 0 < N₀ := orderOf_pos_iff.mpr hfin
  have hβN : β ^ N₀ = 1 := pow_orderOf_eq_one β
  have hm0 : ∀ z ∈ ball (0 : ℂ) 1, extendDisc m z ≠ 0 := fun z hz hmz ↦ by
    have hprod := congrArg (fun f : HolUnitDisc ↦ extendDisc f z) hconst
    rw [extendDisc_rotCompProd m β N₀ hz, extendDisc_smul, extendDisc_one hz, mul_one] at hprod
    have h0_mem : (0 : ℕ) ∈ Finset.range N₀ := Finset.mem_range.mpr hN₀_pos
    have hzero : ∏ k ∈ Finset.range N₀, extendDisc m ((β : ℂ) ^ k * z) = 0 :=
      Finset.prod_eq_zero h0_mem (by simpa using hmz)
    rw [hzero] at hprod
    exact Circle.coe_ne_zero u hprod.symm
  obtain ⟨Ltilde, hLexp⟩ := exists_holOpenDisk_exp_eq m hm0
  let Crot : HolUnitDisc →L[ℂ] HolUnitDisc := compOp ((β : ℂ) • monom 1 1) (mapsTo_rot β)
  let S : HolUnitDisc := ∑ k ∈ Finset.range N₀, (Crot ^ k) Ltilde
  have hSexp : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (extendDisc S z) = (u : ℂ) := fun z hz ↦ by
    have hsum : extendDisc S z =
        ∑ k ∈ Finset.range N₀, extendDisc Ltilde ((β : ℂ) ^ k * z) := by
      dsimp only [S]
      rw [extendDisc_finset_sum']
      exact Finset.sum_congr rfl fun k _ ↦ compOp_rot_pow_apply β k Ltilde hz
    rw [hsum, Complex.exp_sum]
    have hprod : ∏ k ∈ Finset.range N₀, Complex.exp (extendDisc Ltilde ((β : ℂ) ^ k * z)) =
        ∏ k ∈ Finset.range N₀, extendDisc m ((β : ℂ) ^ k * z) := by
      refine Finset.prod_congr rfl fun k _ ↦ hLexp ((β : ℂ) ^ k * z) ?_
      simpa [mem_ball, dist_zero_right, norm_mul, norm_pow, Circle.norm_coe] using hz
    rw [hprod, ← extendDisc_rotCompProd m β N₀ hz, hconst, extendDisc_smul,
      extendDisc_one hz, mul_one]
  have hSderiv : ∀ z ∈ ball (0 : ℂ) 1, deriv (extendDisc S) z = 0 := fun z hz ↦ by
    have hev : (fun w ↦ Complex.exp (extendDisc S w)) =ᶠ[𝓝 z] fun _ ↦ (u : ℂ) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) hSexp
    have hderiv0 : deriv (fun w ↦ Complex.exp (extendDisc S w)) z = 0 := by
      rw [hev.deriv_eq, deriv_const]
    have hSd : DifferentiableAt ℂ (extendDisc S) z :=
      (differentiableOn_extendDisc S).differentiableAt (isOpen_ball.mem_nhds hz)
    have hchain : HasDerivAt (fun w ↦ Complex.exp (extendDisc S w))
        (Complex.exp (extendDisc S z) * deriv (extendDisc S) z) z :=
      (hSd.hasDerivAt).cexp
    rw [hchain.deriv] at hderiv0
    exact (mul_eq_zero.mp hderiv0).resolve_left (Complex.exp_ne_zero _)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hS_const : S = (extendDisc S 0) • (1 : HolUnitDisc) := HolOpenDisk.ext_ball fun z hz ↦ by
    rw [extendDisc_smul, extendDisc_one hz, mul_one]
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (differentiableOn_extendDisc S) hSderiv hz h0
  let c : ℕ → ℂ := fun n ↦ ProbabilityTheory.taylorCoeff n Ltilde
  have hS_coeff : ∀ n : ℕ, ProbabilityTheory.taylorCoeff n S =
      (∑ k ∈ Finset.range N₀, ((β : ℂ) ^ k) ^ n) * c n := fun n ↦ by
    dsimp only [S, c]
    rw [taylorCoeff_finset_sum_disc zero_lt_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : (Crot ^ k) Ltilde = ofDisc (fun z ↦ extendDisc Ltilde ((β : ℂ) ^ k * z))
        ((differentiableOn_extendDisc Ltilde).comp
          (differentiable_const ((β : ℂ) ^ k) |>.mul differentiable_id).differentiableOn
          fun z hz ↦ by simpa [mem_ball, dist_zero_right, norm_mul, norm_pow,
            Circle.norm_coe] using hz) := HolOpenDisk.ext_ball fun z hz ↦ by
      rw [compOp_rot_pow_apply β k Ltilde hz, extendDisc_ofDisc_of_mem _ _ hz]
    rw [hck]
    exact taylorCoeff_comp_smul zero_lt_one Ltilde
      (by simp [norm_pow, Circle.norm_coe]) n
  have hS_zero : ∀ n : ℕ, 0 < n → ProbabilityTheory.taylorCoeff n S = 0 := fun n hn ↦ by
    rw [hS_const, taylorCoeff_smul_disc' zero_lt_one, ← monom_zero 1,
      taylorCoeff_monom zero_lt_one n 0, ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne'), mul_zero]
  have hc_dvd_zero : ∀ n : ℕ, 0 < n → N₀ ∣ n → c n = 0 := fun n hn hdvd ↦ by
    have hs := hS_zero n hn
    rw [hS_coeff n] at hs
    obtain ⟨m, rfl⟩ := hdvd
    have hpow1 : (β : ℂ) ^ (N₀ * m) = 1 := by
      rw [pow_mul, ← Circle.coe_pow, hβN, Circle.coe_one, one_pow]
    have hsum_N₀ : ∑ k ∈ Finset.range N₀, ((β : ℂ) ^ k) ^ (N₀ * m) = (N₀ : ℂ) := by
      have h1 : ∀ k ∈ Finset.range N₀, ((β : ℂ) ^ k) ^ (N₀ * m) = (1 : ℂ) := fun k _ ↦ by
        rw [← pow_mul, mul_comm k (N₀ * m), pow_mul, hpow1, one_pow]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum_N₀] at hs
    exact (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr hN₀_pos.ne')
  have hc0_eq : c 0 = extendDisc Ltilde 0 := by
    dsimp only [c]
    rw [ProbabilityTheory.taylorCoeff_def, ← extendDisc_def, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
  have hS0_eq : extendDisc S 0 = (N₀ : ℂ) * c 0 := by
    dsimp only [S]
    rw [extendDisc_finset_sum']
    have h1 : ∀ k ∈ Finset.range N₀, extendDisc ((Crot ^ k) Ltilde) 0 = c 0 := fun k _ ↦ by
      rw [compOp_rot_pow_apply β k Ltilde h0, mul_zero, hc0_eq]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hc0_re : (c 0).re = 0 := by
    have hexp_norm : ‖Complex.exp (extendDisc S 0)‖ = 1 := by
      rw [hSexp 0 h0, Circle.norm_coe]
    rw [hS0_eq, Complex.norm_exp, mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Real.exp_eq_one_iff] at hexp_norm
    exact (mul_eq_zero.mp hexp_norm).resolve_left (Nat.cast_ne_zero.mpr hN₀_pos.ne')
  let α₀ : Circle := ⟨Complex.exp (c 0), mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_exp, hc0_re, Real.exp_zero])⟩
  let b : ℕ → ℂ := fun n ↦ if N₀ ∣ n then 0 else c n / ((β : ℂ) ^ n - 1)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ¬ (N₀ ∣ n) → δ ≤ ‖(β : ℂ) ^ n - 1‖ := by
    by_cases h1 : 1 < N₀
    · let S_rem : Finset ℝ := (Finset.Ioo 0 N₀).image (fun r ↦ ‖(β : ℂ) ^ r - 1‖)
      have hSne : S_rem.Nonempty := ⟨‖(β : ℂ) ^ 1 - 1‖,
        Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr ⟨zero_lt_one, h1⟩)⟩
      refine ⟨S_rem.min' hSne, ?_, fun n hn ↦ ?_⟩
      · rw [Finset.lt_min'_iff]
        rintro y hy
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hr0, hrN⟩ := Finset.mem_Ioo.mp hr
        rw [norm_pos_iff, sub_ne_zero]
        intro hpow
        have hβr : β ^ r = 1 := Circle.coe_injective (by simpa using hpow)
        exact pow_ne_one_of_lt_orderOf hr0.ne' hrN hβr
      · have hr_mem : n % N₀ ∈ Finset.Ioo 0 N₀ := Finset.mem_Ioo.mpr
          ⟨Nat.pos_of_ne_zero fun h0' ↦ hn (Nat.dvd_of_mod_eq_zero h0'), Nat.mod_lt n hN₀_pos⟩
        have hpow_mod : (β : ℂ) ^ n = (β : ℂ) ^ (n % N₀) := by
          have hdiv : n = N₀ * (n / N₀) + n % N₀ := (Nat.div_add_mod n N₀).symm
          conv_lhs => rw [hdiv, pow_add, pow_mul, ← Circle.coe_pow, hβN, Circle.coe_one,
            one_pow, one_mul]
        rw [hpow_mod]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr_mem)
    · refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
      have hN1 : N₀ = 1 := by omega
      exact absurd (hN1 ▸ one_dvd n) hn
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := hδ_ex
  have hbn_le : ∀ n : ℕ, ‖b n‖ ≤ δ⁻¹ * ‖c n‖ := fun n ↦ by
    dsimp only [b]
    split_ifs with hd
    · rw [norm_zero]; positivity
    · rw [norm_div, div_eq_mul_inv, mul_comm ‖c n‖]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ_pos (hδ_bd n hd)) (norm_nonneg _)
  have hsum_b : ∀ r : ℝ, 0 < r → r < 1 → Summable (fun n : ℕ ↦ ‖b n‖ * r ^ n) := by
    intro r hr0 hr1
    let s : ℝ := (r + 1) / 2
    have hs0 : 0 < s := by dsimp [s]; linarith
    have hs1 : s < 1 := by dsimp [s]; linarith
    have hrs : r < s := by dsimp [s]; linarith
    have hq0 : 0 < r / s := div_pos hr0 hs0
    have hq1 : r / s < 1 := (div_lt_one hs0).mpr hrs
    let M : ℝ := δ⁻¹ * ProbabilityTheory.supNormClosedBall s Ltilde
    have hdom : Summable (fun n : ℕ ↦ M * (r / s) ^ n) :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left M
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n))
      (fun n ↦ ?_) hdom
    have htc := ProbabilityTheory.norm_taylorCoeff_le_supNormClosedBall_div hs0 hs1 n Ltilde
    have hrpow : (r / s) ^ n = r ^ n / s ^ n := div_pow r s n
    calc ‖b n‖ * r ^ n
        ≤ (δ⁻¹ * ‖c n‖) * r ^ n := mul_le_mul_of_nonneg_right (hbn_le n) (pow_nonneg hr0.le n)
      _ ≤ (δ⁻¹ * (ProbabilityTheory.supNormClosedBall s Ltilde / s ^ n)) * r ^ n := by
          gcongr
      _ = M * (r / s) ^ n := by rw [hrpow]; dsimp only [M]; ring
  let wtilde_fun : ℂ → ℂ := fun z ↦ ∑' n : ℕ, b n * z ^ n
  have hwtilde_diff : DifferentiableOn ℂ wtilde_fun (ball (0 : ℂ) 1) := by
    intro z hz
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let r : ℝ := (‖z‖ + 1) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hzr : z ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; dsimp [r]; linarith
    have hd_r : DifferentiableOn ℂ wtilde_fun (ball (0 : ℂ) r) :=
      Complex.differentiableOn_tsum_of_summable_norm (hsum_b r hr0 hr1)
        (fun n ↦ (differentiable_const _ |>.mul (differentiable_id.pow n)).differentiableOn)
        isOpen_ball (fun n w hw ↦ by
          have hwn : ‖w‖ ≤ r := (mem_ball_zero_iff.mp hw).le
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg w) hwn n) (norm_nonneg _))
    exact ((hd_r z hzr).differentiableAt (isOpen_ball.mem_nhds hzr)).differentiableWithinAt
  let wtilde : HolUnitDisc := ofDisc wtilde_fun hwtilde_diff
  have hwtilde_tc : ∀ n : ℕ, ProbabilityTheory.taylorCoeff n wtilde = b n :=
    taylorCoeff_tsum_powerSeries hsum_b hwtilde_diff (fun _ _ ↦ rfl)
  let D : HolUnitDisc := wtilde - Crot wtilde + (Ltilde - c 0 • (1 : HolUnitDisc))
  have hD_tc : ∀ n : ℕ, ProbabilityTheory.taylorCoeff n D = 0 := fun n ↦ by
    have hCrot_tc : ProbabilityTheory.taylorCoeff n (Crot wtilde) = (β : ℂ) ^ n * b n := by
      have hck : Crot wtilde = ofDisc (fun z ↦ extendDisc wtilde ((β : ℂ) * z))
          ((differentiableOn_extendDisc wtilde).comp
            (differentiable_const (β : ℂ) |>.mul differentiable_id).differentiableOn
            fun z hz ↦ by simpa [mem_ball, dist_zero_right, norm_mul] using hz) :=
        HolOpenDisk.ext_ball fun z hz ↦ by
          rw [compOp_apply _ (mapsTo_rot β) _ hz, extendDisc_smul, extendDisc_monom 1 hz,
            pow_one, extendDisc_ofDisc_of_mem _ _ hz]
      rw [hck, taylorCoeff_comp_smul zero_lt_one wtilde (by simp), hwtilde_tc n]
    have h1_tc : ProbabilityTheory.taylorCoeff n (c 0 • (1 : HolUnitDisc)) =
        if n = 0 then c 0 else 0 := by
      rw [taylorCoeff_smul_disc' zero_lt_one, ← monom_zero 1, taylorCoeff_monom zero_lt_one n 0]
      split_ifs <;> simp
    dsimp only [D]
    rw [ProbabilityTheory.taylorCoeff_add zero_lt_one,
      ProbabilityTheory.taylorCoeff_sub zero_lt_one,
      ProbabilityTheory.taylorCoeff_sub zero_lt_one,
      hwtilde_tc n, hCrot_tc, h1_tc]
    change (b n - (β : ℂ) ^ n * b n) + (c n - if n = 0 then c 0 else 0) = 0
    rcases n with _ | n
    · have h0_dvd : N₀ ∣ 0 := dvd_zero N₀
      simp [b, h0_dvd]
    · have hne0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), sub_zero]
      by_cases hdvd : N₀ ∣ n + 1
      · simp [b, hdvd, hc_dvd_zero (n + 1) (Nat.succ_pos n) hdvd]
      · dsimp only [b]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd)]
        have hβn_ne : (β : ℂ) ^ (n + 1) - 1 ≠ 0 := by
          rw [← norm_pos_iff]
          exact hδ_pos.trans_le (hδ_bd (n + 1) hdvd)
        field_simp [hβn_ne]; ring
  have hD_zero : D = 0 := HolOpenDisk.ext_ball fun z hz ↦ by
    rw [← extendDisc_eq_tsum_taylorCoeff' D hz, extendDisc_zero]
    simp [hD_tc]
  have hwtilde_id : ∀ z ∈ ball (0 : ℂ) 1,
      extendDisc wtilde z - extendDisc wtilde ((β : ℂ) * z) + extendDisc Ltilde z = c 0 := by
    intro z hz
    have hev := congrArg (fun f : HolUnitDisc ↦ extendDisc f z) hD_zero
    have hCz : extendDisc (Crot wtilde) z = extendDisc wtilde ((β : ℂ) * z) := by
      rw [compOp_apply _ (mapsTo_rot β) _ hz, extendDisc_smul, extendDisc_monom 1 hz, pow_one]
    simp only [D, extendDisc_add, extendDisc_sub, extendDisc_smul, extendDisc_one hz, mul_one,
      extendDisc_zero, hCz] at hev
    linear_combination hev
  let w : HolUnitDisc := ofDisc (fun z ↦ Complex.exp (extendDisc wtilde z))
    (differentiableOn_extendDisc wtilde).cexp
  have hw0 : ∀ z ∈ ball (0 : ℂ) 1, extendDisc w z ≠ 0 := fun z hz ↦ by
    rw [extendDisc_ofDisc_of_mem _ _ hz]
    exact Complex.exp_ne_zero _
  refine ⟨w, α₀, (isUnit_mulOp_iff w).mpr hw0, fun f ↦ HolOpenDisk.ext_ball fun z hz ↦ ?_⟩
  have hbz : (β : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball, dist_zero_right, norm_mul] using hz
  rw [mulOp_apply, extendDisc_mul, weightedCompOp_apply, extendDisc_smul, extendDisc_monom 1 hz,
    pow_one, rotIsoOp_apply, mulOp_apply, extendDisc_mul]
  have hrel_w : extendDisc w z * extendDisc m z = (α₀ : ℂ) * extendDisc w ((β : ℂ) * z) := by
    rw [extendDisc_ofDisc_of_mem _ _ hz, extendDisc_ofDisc_of_mem _ _ hbz, ← hLexp z hz,
      ← Complex.exp_add]
    change Complex.exp (extendDisc wtilde z + extendDisc Ltilde z) =
      Complex.exp (c 0) * Complex.exp (extendDisc wtilde ((β : ℂ) * z))
    rw [← Complex.exp_add]; congr 1; linear_combination hwtilde_id z hz
  calc extendDisc w z * (extendDisc m z * extendDisc f ((β : ℂ) * z))
      = (extendDisc w z * extendDisc m z) * extendDisc f ((β : ℂ) * z) := by ring
    _ = ((α₀ : ℂ) * extendDisc w ((β : ℂ) * z)) * extendDisc f ((β : ℂ) * z) := by rw [hrel_w]
    _ = (α₀ : ℂ) * (extendDisc w ((β : ℂ) * z) * extendDisc f ((β : ℂ) * z)) := by ring

/-- **Periodic weighted composition characterization** (`main.tex` lines 736--780):
for any periodic rotation `β : Circle` and period `N > 0` (`β ^ N = 1`),
`(W_{m, β z}) ^ N = M_{m_N}`, and `W_{m, β z}` is similar to an `IsHolIsometry` iff `m_N` is
constant unimodular iff `σ_p(W_{m, β z}) ∩ T ≠ ∅`. -/
theorem weightedCompOp_periodic_similar_iff_prod (m : HolUnitDisc) {β : Circle}
    {N : ℕ} (hN : 0 < N) (hβN : β ^ N = 1) :
    let φ : HolUnitDisc := (β : ℂ) • monom 1 1
    let W := weightedCompOp m φ (mapsTo_rot β)
    let mN := rotCompProd m β N
    (W ^ N = mulOp mN) ∧
      ((∃ V : HolUnitDisc →L[ℂ] HolUnitDisc, IsHolIsometry V ∧ AreSimilar W V) ↔
        ∃ u : Circle, mN = (u : ℂ) • (1 : HolUnitDisc)) ∧
      ((∃ V : HolUnitDisc →L[ℂ] HolUnitDisc, IsHolIsometry V ∧ AreSimilar W V) ↔
        (pointSpectrum W ∩ {μ : ℂ | ‖μ‖ = 1}).Nonempty) := by
  intro φ W mN
  have hpowN : W ^ N = mulOp mN := weightedCompOp_periodic_pow_eq m hβN
  have hper : IsPeriodicRotation β := ⟨N, hN, hβN⟩
  have h1 : (∃ V : HolUnitDisc →L[ℂ] HolUnitDisc, IsHolIsometry V ∧ AreSimilar W V) →
      ∃ u : Circle, mN = (u : ℂ) • (1 : HolUnitDisc) := by
    rintro ⟨V, hV, hsim⟩
    refine (mulOp_similar_isHolIsometry_iff mN).mp ⟨V ^ N, hV.pow N, ?_⟩
    rw [← hpowN]; exact hsim.pow N
  have h2 : (∃ u : Circle, mN = (u : ℂ) • (1 : HolUnitDisc)) →
      ∃ V : HolUnitDisc →L[ℂ] HolUnitDisc, IsHolIsometry V ∧ AreSimilar W V := by
    rintro ⟨u, hu⟩
    let N₀ : ℕ := orderOf β
    have hfin : IsOfFinOrder β := isOfFinOrder_iff_pow_eq_one.mpr hper
    have hN₀_pos : 0 < N₀ := orderOf_pos_iff.mpr hfin
    have hβN₀ : β ^ N₀ = 1 := pow_orderOf_eq_one β
    obtain ⟨q, hq⟩ := orderOf_dvd_of_pow_eq_one hβN
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
      rw [hq0, mul_zero] at hq; exact hN.ne' hq
    have hmN_pow : mN = (rotCompProd m β N₀) ^ q := by
      dsimp only [mN]; rw [hq]; exact rotCompProd_mul_eq_pow m β N₀ q hβN₀
    let m₀ := rotCompProd m β N₀
    have hm₀_pow : ∀ z ∈ ball (0 : ℂ) 1, (extendDisc m₀ z) ^ q = (u : ℂ) := fun z hz ↦ by
      have hev := congrArg (fun f : HolUnitDisc ↦ extendDisc f z) (hu.symm.trans hmN_pow)
      rw [extendDisc_smul, extendDisc_one hz, mul_one, extendDisc_pow _ q hz] at hev
      exact hev.symm
    have hm₀_ne : ∀ z ∈ ball (0 : ℂ) 1, extendDisc m₀ z ≠ 0 := fun z hz h0 ↦ by
      have hp := hm₀_pow z hz
      rw [h0, zero_pow hq_pos.ne'] at hp
      exact Circle.coe_ne_zero u hp.symm
    have hm₀_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv (extendDisc m₀) z = 0 := fun z hz ↦ by
      have hev : (fun w ↦ (extendDisc m₀ w) ^ q) =ᶠ[𝓝 z] fun _ ↦ (u : ℂ) :=
        eventually_of_mem (isOpen_ball.mem_nhds hz) hm₀_pow
      have hderiv0 : deriv (fun w ↦ (extendDisc m₀ w) ^ q) z = 0 := by
        rw [hev.deriv_eq, deriv_const]
      have hm₀d : DifferentiableAt ℂ (extendDisc m₀) z :=
        (differentiableOn_extendDisc m₀).differentiableAt (isOpen_ball.mem_nhds hz)
      have hchain : HasDerivAt (fun w ↦ (extendDisc m₀ w) ^ q)
          ((q : ℂ) * (extendDisc m₀ z) ^ (q - 1) * deriv (extendDisc m₀) z) z := by
        simpa using (hm₀d.hasDerivAt).fun_pow q
      rw [hchain.deriv] at hderiv0
      have hqne : (q : ℂ) * (extendDisc m₀ z) ^ (q - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hq_pos.ne') (pow_ne_zero _ (hm₀_ne z hz))
      exact (mul_eq_zero.mp hderiv0).resolve_left hqne
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hm₀_norm : ‖extendDisc m₀ 0‖ = 1 := by
      have hpow_norm : ‖extendDisc m₀ 0‖ ^ q = 1 := by
        rw [← norm_pow, hm₀_pow 0 h0, Circle.norm_coe]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq_pos.ne').mp hpow_norm
    let u₀ : Circle := ⟨extendDisc m₀ 0, mem_sphere_zero_iff_norm.mpr hm₀_norm⟩
    have hm₀_const : m₀ = (u₀ : ℂ) • (1 : HolUnitDisc) := HolOpenDisk.ext_ball fun z hz ↦ by
      rw [extendDisc_smul, extendDisc_one hz, mul_one]
      exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (differentiableOn_extendDisc m₀) hm₀_deriv hz h0
    obtain ⟨w, α₀, huw, hconj⟩ :=
      weightedCompOp_periodic_conj_of_prod_const m hper hm₀_const
    let Uw := huw.unit
    have hUw : (Uw : HolUnitDisc →L[ℂ] HolUnitDisc) = mulOp w := huw.unit_spec
    refine ⟨rotIsoOp α₀ β, IsHolIsometry.rotIsoOp α₀ β, Uw⁻¹, ?_⟩
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, inv_inv]
    change (Uw : HolUnitDisc →L[ℂ] HolUnitDisc) (W ((↑Uw⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) f)) =
      rotIsoOp α₀ β f
    rw [hUw, hconj]
    have hUU : (Uw : HolUnitDisc →L[ℂ] HolUnitDisc)
        ((↑Uw⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) f) = f :=
      congrArg (fun L : HolUnitDisc →L[ℂ] HolUnitDisc ↦ L f) Uw.mul_inv
    rw [← hUw, hUU]
  have h3 : (∃ V : HolUnitDisc →L[ℂ] HolUnitDisc, IsHolIsometry V ∧ AreSimilar W V) →
      (pointSpectrum W ∩ {μ : ℂ | ‖μ‖ = 1}).Nonempty := by
    rintro ⟨V, hV, hsim⟩
    obtain ⟨α, β', rfl⟩ := (isHolIsometry_iff_exists_rotIsoOp V).mp hV
    have hmem : (α : ℂ) ∈ pointSpectrum (rotIsoOp α β') := by
      rw [pointSpectrum_rotIsoOp]; exact ⟨0, by simp⟩
    rw [← hsim.pointSpectrum_eq] at hmem
    exact ⟨(α : ℂ), hmem, Circle.norm_coe α⟩
  have h4 : (pointSpectrum W ∩ {μ : ℂ | ‖μ‖ = 1}).Nonempty →
      ∃ u : Circle, mN = (u : ℂ) • (1 : HolUnitDisc) := by
    rintro ⟨μ, ⟨f, hf0, hWf⟩, hμ_norm⟩
    have hWN : (W ^ N) f = μ ^ N • f := by
      have hpow_eig : ∀ j : ℕ, (W ^ j) f = μ ^ j • f := fun j ↦ by
        induction j with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ih, map_smul, hWf, smul_smul, mul_comm (μ ^ k) μ, ← pow_succ']
      exact hpow_eig N
    rw [hpowN, mulOp_apply] at hWN
    obtain ⟨z₀, hz₀, hfz₀⟩ : ∃ z₀ ∈ ball (0 : ℂ) 1, extendDisc f z₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf0 (HolOpenDisk.ext_ball fun z hz ↦ by rw [hall z hz, extendDisc_zero])
    have hcont : ContinuousAt (extendDisc f) z₀ :=
      (differentiableOn_extendDisc f).continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)
    have hev_nz : ∀ᶠ z in 𝓝 z₀, extendDisc f z ≠ 0 := hcont.eventually_ne hfz₀
    have hev_eq : extendDisc mN =ᶠ[𝓝 z₀] extendDisc ((μ ^ N) • (1 : HolUnitDisc)) := by
      filter_upwards [hev_nz, isOpen_ball.mem_nhds hz₀] with z hfz hz
      have hev := congrArg (fun h : HolUnitDisc ↦ extendDisc h z) hWN
      rw [extendDisc_mul, extendDisc_smul] at hev
      rw [extendDisc_smul, extendDisc_one hz, mul_one]
      exact mul_right_cancel₀ hfz hev
    let u : Circle := ⟨μ ^ N, mem_sphere_zero_iff_norm.mpr (by rw [norm_pow, hμ_norm, one_pow])⟩
    exact ⟨u, eq_of_eventuallyEq_ball hz₀ hev_eq⟩
  exact ⟨hpowN, ⟨h1, h2⟩, ⟨h3, fun h ↦ h2 (h4 h)⟩⟩

/-- Periodic rotation case (Section 3.3 Case 2): `W_{m, β z}` (`β` periodic) is similar to an
`IsHolIsometry` if and only if `(pointSpectrum W ∩ {μ | ‖μ‖ = 1}).Nonempty`. -/
theorem weightedCompOp_periodic_similar_iff (m : HolUnitDisc) {β : Circle}
    (hβ : IsPeriodicRotation β) :
    let φ : HolUnitDisc := (β : ℂ) • monom 1 1
    let W := weightedCompOp m φ (mapsTo_rot β)
    (∃ V : HolUnitDisc →L[ℂ] HolUnitDisc, IsHolIsometry V ∧ AreSimilar W V) ↔
      (pointSpectrum W ∩ {μ : ℂ | ‖μ‖ = 1}).Nonempty := by
  obtain ⟨N, hN, hβN⟩ := hβ
  exact (weightedCompOp_periodic_similar_iff_prod m hN hβN).2.2

/-! ### 4. Aperiodic Rotation Case (Section 3.3, Case 3, lines 782--803) -/

/-- **Aperiodic rotation case** (Section 3.3 Case 3, `main.tex` lines 782--803): for an aperiodic
rotation `β : Circle` and `φ = (β : ℂ) • monom 1 1`, `W_{m, φ}` is similar to an `IsHolIsometry`
if and only if `(pointSpectrum W ∩ {μ | ‖μ‖ = 1}).Nonempty` (which also forces `extendDisc m` to
be zero-free on `Metric.ball 0 1`). -/
theorem weightedCompOp_aperiodic_similar_iff (m : HolUnitDisc) {β : Circle}
    (hβ : IsAperiodicRotation β) :
    let φ : HolUnitDisc := (β : ℂ) • monom 1 1
    let W := weightedCompOp m φ (mapsTo_rot β)
    (∃ V : HolUnitDisc →L[ℂ] HolUnitDisc, IsHolIsometry V ∧ AreSimilar W V) ↔
      (pointSpectrum W ∩ {μ : ℂ | ‖μ‖ = 1}).Nonempty := by
  intro φ W
  constructor
  · rintro ⟨V, hV, hsim⟩
    obtain ⟨α, β', rfl⟩ := (isHolIsometry_iff_exists_rotIsoOp V).mp hV
    have hmem : (α : ℂ) ∈ pointSpectrum (rotIsoOp α β') := by
      rw [pointSpectrum_rotIsoOp]; exact ⟨0, by simp⟩
    rw [← hsim.pointSpectrum_eq] at hmem
    exact ⟨(α : ℂ), hmem, Circle.norm_coe α⟩
  · rintro ⟨lam, ⟨f, hf0, hWf⟩, hlam_norm⟩
    obtain ⟨k, g, hg0_zero, hfg⟩ := exists_eq_pow_mul_ne_zero zero_lt_one hf0
    let lam₁ : ℂ := lam * ((β : ℂ)⁻¹) ^ k
    have hlam₁_norm : ‖lam₁‖ = 1 := by
      dsimp only [lam₁]
      rw [norm_mul, norm_pow, norm_inv, Circle.norm_coe, inv_one, one_pow, mul_one, hlam_norm]
    have hlam₁_ne : lam₁ ≠ 0 := by
      rw [← norm_ne_zero_iff, hlam₁_norm]; exact one_ne_zero
    have hWg : W g = lam₁ • g := by
      have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      have hev_eq : extendDisc (W g) =ᶠ[𝓝 (1 / 2 : ℂ)] extendDisc (lam₁ • g) := by
        have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
        refine eventually_of_mem (hopen.mem_nhds ⟨hhalf, by simp⟩) fun z hz ↦ ?_
        have hzb : z ∈ ball (0 : ℂ) 1 := hz.1
        have hbz : (β : ℂ) * z ∈ ball (0 : ℂ) 1 := by
          simpa [mem_ball, dist_zero_right, norm_mul] using hzb
        have hWf_z := congrArg (fun h : HolUnitDisc ↦ extendDisc h z) hWf
        rw [weightedCompOp_apply, extendDisc_smul, extendDisc_smul, extendDisc_monom 1 hzb,
          pow_one, hfg z hzb, hfg ((β : ℂ) * z) hbz, mul_pow] at hWf_z
        have hzk : z ^ k ≠ 0 := pow_ne_zero k hz.2
        have hmul : z ^ k * (extendDisc m z * (β : ℂ) ^ k * extendDisc g ((β : ℂ) * z)) =
            z ^ k * (lam * extendDisc g z) := by linear_combination hWf_z
        have hcancel := mul_left_cancel₀ hzk hmul
        rw [weightedCompOp_apply, extendDisc_smul, extendDisc_monom 1 hzb, pow_one,
          extendDisc_smul]
        dsimp only [lam₁]
        calc extendDisc m z * extendDisc g ((β : ℂ) * z)
            = (extendDisc m z * (β : ℂ) ^ k * extendDisc g ((β : ℂ) * z)) * ((β : ℂ)⁻¹) ^ k := by
              rw [mul_assoc (extendDisc m z), mul_assoc (extendDisc m z),
                mul_comm ((β : ℂ) ^ k) (extendDisc g _), ← mul_assoc, ← mul_assoc]
              simp only [mul_assoc]
              rw [← mul_pow, mul_inv_cancel₀ (Circle.coe_ne_zero β), one_pow, mul_one]
          _ = (lam * extendDisc g z) * ((β : ℂ)⁻¹) ^ k := by rw [hcancel]
          _ = lam * ((β : ℂ)⁻¹) ^ k * extendDisc g z := by ring
      exact eq_of_eventuallyEq_ball hhalf hev_eq
    have hg_ne : ∀ z ∈ ball (0 : ℂ) 1, extendDisc g z ≠ 0 := by
      intro z₀ hz₀ hgz₀
      have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hg0_zero (h0 ▸ hgz₀)
      have hback : ∀ n : ℕ, extendDisc g (((β : ℂ)⁻¹) ^ n * z₀) = 0 := by
        intro n
        induction n with
        | zero => simpa using hgz₀
        | succ n ih =>
          let w : ℂ := ((β : ℂ)⁻¹) ^ (n + 1) * z₀
          have hwb : w ∈ ball (0 : ℂ) 1 := by
            simpa [w, mem_ball, dist_zero_right, norm_mul, norm_pow, norm_inv,
              Circle.norm_coe] using hz₀
          have hbw : (β : ℂ) * w = ((β : ℂ)⁻¹) ^ n * z₀ := by
            dsimp only [w]
            rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero β),
              one_mul]
          have hev := congrArg (fun h : HolUnitDisc ↦ extendDisc h w) hWg
          rw [weightedCompOp_apply, extendDisc_smul, extendDisc_monom 1 hwb, pow_one, hbw, ih,
            mul_zero, extendDisc_smul] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left hlam₁_ne
      let seq : ℕ → ℂ := fun n ↦ ((β : ℂ)⁻¹) ^ n * z₀
      have hseq_mem : ∀ n : ℕ, seq n ∈ closedBall (0 : ℂ) ‖z₀‖ := fun n ↦ by
        simp only [seq, mem_closedBall_zero_iff, norm_mul, norm_pow, norm_inv, Circle.norm_coe,
          inv_one, one_pow, one_mul, le_rfl]
      obtain ⟨ζ, hζ_cb, σ, hσ_mono, hσ_tend⟩ :=
        (isCompact_closedBall (0 : ℂ) ‖z₀‖).tendsto_subseq hseq_mem
      have hζ_ball : ζ ∈ ball (0 : ℂ) 1 :=
        closedBall_subset_ball (mem_ball_zero_iff.mp hz₀) hζ_cb
      have hseq_inj : Function.Injective seq := by
        intro m n hmn
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hβmn : β ^ (n - m) = 1 := by
            have hpow_eq : ((β : ℂ)⁻¹) ^ m = ((β : ℂ)⁻¹) ^ n :=
              mul_right_cancel₀ hz₀_ne hmn
            have hpow_c : (β⁻¹ : Circle) ^ m = (β⁻¹ : Circle) ^ n :=
              Circle.coe_injective (by simpa [Circle.coe_pow, Circle.coe_inv] using hpow_eq)
            have hpow' : β ^ n = β ^ m := by
              simpa only [inv_pow, inv_inj] using hpow_c.symm
            rw [← mul_right_inj (β ^ m), ← pow_add, add_comm m (n - m),
              Nat.sub_add_cancel hlt.le, mul_one]
            exact hpow'
          exact hβ (n - m) (Nat.sub_pos_of_lt hlt) hβmn
        · have hβmn : β ^ (m - n) = 1 := by
            have hpow_eq : ((β : ℂ)⁻¹) ^ n = ((β : ℂ)⁻¹) ^ m :=
              mul_right_cancel₀ hz₀_ne hmn.symm
            have hpow_c : (β⁻¹ : Circle) ^ n = (β⁻¹ : Circle) ^ m :=
              Circle.coe_injective (by simpa [Circle.coe_pow, Circle.coe_inv] using hpow_eq)
            have hpow' : β ^ m = β ^ n := by
              simpa only [inv_pow, inv_inj] using hpow_c.symm
            rw [← mul_right_inj (β ^ n), ← pow_add, add_comm n (m - n),
              Nat.sub_add_cancel hgt.le, mul_one]
            exact hpow'
          exact hβ (m - n) (Nat.sub_pos_of_lt hgt) hβmn
      have hacc : AccPt ζ (𝓟 {z : ℂ | extendDisc g z = extendDisc (0 : HolUnitDisc) z}) := by
        rw [accPt_iff_nhds]
        intro U hU
        obtain ⟨N, hN⟩ := (hσ_tend.eventually hU).exists_forall_of_atTop
        by_cases hN_eq : seq (σ N) = ζ
        · refine ⟨seq (σ (N + 1)), ⟨hN (N + 1) (Nat.le_succ N), ?_⟩, ?_⟩
          · rw [Set.mem_ofPred_eq, extendDisc_zero]; exact hback (σ (N + 1))
          · intro heq
            have hlt : σ N < σ (N + 1) := hσ_mono (Nat.lt_succ_self N)
            exact hlt.ne' (hseq_inj (heq.trans hN_eq.symm))
        · refine ⟨seq (σ N), ⟨hN N le_rfl, ?_⟩, hN_eq⟩
          rw [Set.mem_ofPred_eq, extendDisc_zero]; exact hback (σ N)
      have hg_zero : g = 0 := eq_of_accPt_ball hζ_ball hacc
      exact hg0_zero (by rw [hg_zero, extendDisc_zero])
    have hu_g : IsUnit (mulOp g) := (isUnit_mulOp_iff g).mpr hg_ne
    let Ug := hu_g.unit
    have hUg : (Ug : HolUnitDisc →L[ℂ] HolUnitDisc) = mulOp g := hu_g.unit_spec
    let Λ₁ : Circle := ⟨lam₁, mem_sphere_zero_iff_norm.mpr hlam₁_norm⟩
    refine ⟨rotIsoOp Λ₁ β, IsHolIsometry.rotIsoOp Λ₁ β, Ug, ?_⟩
    ext1 h
    have hU_comm : W (mulOp g h) = mulOp g (rotIsoOp Λ₁ β h) := by
      refine HolOpenDisk.ext_ball fun z hz ↦ ?_
      have hWg_z := congrArg (fun u : HolUnitDisc ↦ extendDisc u z) hWg
      rw [weightedCompOp_apply, extendDisc_smul, extendDisc_monom 1 hz, pow_one,
        extendDisc_smul] at hWg_z
      rw [weightedCompOp_apply, mulOp_apply, extendDisc_mul, extendDisc_smul,
        extendDisc_monom 1 hz, pow_one]
      have hR : extendDisc (mulOp g (rotIsoOp Λ₁ β h)) z =
          extendDisc g z * ((Λ₁ : ℂ) * extendDisc h ((β : ℂ) * z)) := by
        rw [mulOp_apply, extendDisc_mul, rotIsoOp_apply]
      rw [hR]
      calc extendDisc m z * (extendDisc g ((β : ℂ) * z) * extendDisc h ((β : ℂ) * z))
          = (extendDisc m z * extendDisc g ((β : ℂ) * z)) * extendDisc h ((β : ℂ) * z) := by ring
        _ = ((Λ₁ : ℂ) * extendDisc g z) * extendDisc h ((β : ℂ) * z) := by rw [hWg_z]
        _ = extendDisc g z * ((Λ₁ : ℂ) * extendDisc h ((β : ℂ) * z)) := by ring
    simp only [ContinuousLinearMap.comp_apply]
    change (↑Ug⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) (W ((Ug : HolUnitDisc →L[ℂ] HolUnitDisc) h)) =
      rotIsoOp Λ₁ β h
    rw [hUg, hU_comm, ← hUg]
    exact congrArg (fun L : HolUnitDisc →L[ℂ] HolUnitDisc ↦ L (rotIsoOp Λ₁ β h)) Ug.inv_mul

/-! ### 5. Reduction for Elliptic Symbols and Theorem 3.2(iii) -/

private lemma weightedCompOp_conj_rot_of_isEllipticAut {m φ : HolUnitDisc}
    (hmaps : Set.MapsTo (extendDisc φ) (ball (0 : ℂ) 1) (ball 0 1))
    (hell : Complex.IsEllipticAut (extendDisc φ)) :
    ∃ (ψ : HolUnitDisc)
      (hψ : Set.MapsTo (extendDisc ψ) (ball (0 : ℂ) 1) (ball 0 1))
      (β : Circle),
      AreSimilar (weightedCompOp m φ hmaps)
        (weightedCompOp (compOp ψ hψ m) ((β : ℂ) • monom 1 1) (mapsTo_rot β)) := by
  obtain ⟨ψ, hψ, β, hψ_sq, hconj⟩ := exists_compOp_conj_rotIsoOp_of_isEllipticAut hmaps hell
  let U : (HolUnitDisc →L[ℂ] HolUnitDisc)ˣ :=
    ⟨compOp ψ hψ, compOp ψ hψ,
      by rw [ContinuousLinearMap.mul_def, hψ_sq]; rfl,
      by rw [ContinuousLinearMap.mul_def, hψ_sq]; rfl⟩
  refine ⟨ψ, hψ, β, U, ?_⟩
  ext1 f
  refine HolOpenDisk.ext_ball fun z hz ↦ ?_
  have hψφψ : ∀ w ∈ ball (0 : ℂ) 1,
      extendDisc ψ (extendDisc φ (extendDisc ψ w)) = (β : ℂ) * w := fun w hw ↦ by
    have hev := congrArg (fun L : HolUnitDisc →L[ℂ] HolUnitDisc ↦ extendDisc (L (monom 1 1)) w)
      hconj
    have hbw : (β : ℂ) * w ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball, dist_zero_right, norm_mul, Circle.norm_coe] using hw
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      compOp_apply ψ hψ _ hw, compOp_apply φ hmaps _ (hψ hw),
      compOp_apply ψ hψ _ (hmaps (hψ hw)), extendDisc_monom 1 (hψ (hmaps (hψ hw))), pow_one,
      rotIsoOp_apply, Circle.coe_one, one_mul, extendDisc_monom 1 hbw, pow_one] at hev
    exact hev
  simp only [ContinuousLinearMap.comp_apply]
  change extendDisc (compOp ψ hψ (weightedCompOp m φ hmaps (compOp ψ hψ f))) z =
    extendDisc (weightedCompOp (compOp ψ hψ m) ((β : ℂ) • monom 1 1) (mapsTo_rot β) f) z
  rw [compOp_apply ψ hψ _ hz, weightedCompOp_apply, compOp_apply ψ hψ _ (hmaps (hψ hz)),
    hψφψ z hz, weightedCompOp_apply, compOp_apply ψ hψ m hz, extendDisc_smul,
    extendDisc_monom 1 hz, pow_one]

/-- **Theorem 3.2(iii)**: A weighted composition operator `weightedCompOp m φ hmaps` on
`HolUnitDisc` is similar to a Fréchet isometry `V` if and only if `extendDisc φ` is an elliptic
automorphism of `Metric.ball 0 1` (`Complex.IsEllipticAut (extendDisc φ)`) and
`pointSpectrum (weightedCompOp m φ hmaps)` intersects the unit circle `{μ : ℂ | ‖μ‖ = 1}`. -/
theorem weightedCompOp_similar_isHolIsometry_iff (m φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    (∃ V : HolUnitDisc →L[ℂ] HolUnitDisc,
        IsHolIsometry V ∧ AreSimilar (weightedCompOp m φ hmaps) V) ↔
      Complex.IsEllipticAut (extendDisc φ) ∧
        (pointSpectrum (weightedCompOp m φ hmaps) ∩ {μ : ℂ | ‖μ‖ = 1}).Nonempty := by
  let W := weightedCompOp m φ hmaps
  constructor
  · rintro ⟨V, hV, hsim⟩
    have huW : IsUnit W := isUnit_of_similar_isHolIsometry hsim hV
    obtain ⟨hbij, hm0⟩ := (isUnit_weightedCompOp_iff m φ hmaps).mp huW
    have hell : Complex.IsEllipticAut (extendDisc φ) := by
      by_contra hnot
      have hspec_eq : pointSpectrum W = pointSpectrum V := hsim.pointSpectrum_eq
      obtain ⟨α, β', rfl⟩ := (isHolIsometry_iff_exists_rotIsoOp V).mp hV
      have hne : (pointSpectrum W).Nonempty := by
        refine ⟨(α : ℂ), ?_⟩
        rw [hspec_eq, pointSpectrum_rotIsoOp]; exact ⟨0, by simp⟩
      have hnot_two : (2 : ℂ) ∉ pointSpectrum W := by
        rw [hspec_eq, pointSpectrum_rotIsoOp]
        rintro ⟨k, hk⟩
        have hnorm := congrArg norm hk
        rw [norm_mul, Circle.norm_coe, norm_pow, Circle.norm_coe, one_pow, mul_one] at hnorm
        norm_num at hnorm
      rcases pointSpectrum_weightedCompOp_non_elliptic hmaps hbij hm0 hnot with he | hall
      · exact hne.ne_empty he
      · rw [hall] at hnot_two; exact hnot_two (by norm_num)
    obtain ⟨α, β', rfl⟩ := (isHolIsometry_iff_exists_rotIsoOp V).mp hV
    have hmem : (α : ℂ) ∈ pointSpectrum W := by
      rw [hsim.pointSpectrum_eq, pointSpectrum_rotIsoOp]; exact ⟨0, by simp⟩
    exact ⟨hell, ⟨(α : ℂ), hmem, Circle.norm_coe α⟩⟩
  · rintro ⟨hell, hne⟩
    obtain ⟨ψ, hψ, β, hsim_rot⟩ := weightedCompOp_conj_rot_of_isEllipticAut hmaps hell
    let Wrot := weightedCompOp (compOp ψ hψ m) ((β : ℂ) • monom 1 1) (mapsTo_rot β)
    have hne_rot : (pointSpectrum Wrot ∩ {μ : ℂ | ‖μ‖ = 1}).Nonempty := by
      rwa [← hsim_rot.pointSpectrum_eq]
    have hsim_V : ∃ V : HolUnitDisc →L[ℂ] HolUnitDisc, IsHolIsometry V ∧ AreSimilar Wrot V := by
      by_cases hper : IsPeriodicRotation β
      · exact (weightedCompOp_periodic_similar_iff (compOp ψ hψ m) hper).mpr hne_rot
      · have haper : IsAperiodicRotation β :=
          (not_isPeriodicRotation_iff_isAperiodicRotation β).mp hper
        exact (weightedCompOp_aperiodic_similar_iff (compOp ψ hψ m) haper).mpr hne_rot
    obtain ⟨V, hV, hWrotV⟩ := hsim_V
    exact ⟨V, hV, hsim_rot.trans hWrotV⟩

/-- **Theorem 3.2**: unified classification of
composition, multiplication, and weighted composition operators on `HolUnitDisc` that are similar
to a linear Fréchet isometry of `HolUnitDisc`. -/
theorem similar_isHolIsometry_classification :
    (∀ (φ : HolUnitDisc)
        (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)),
        (∃ V : HolUnitDisc →L[ℂ] HolUnitDisc,
            IsHolIsometry V ∧ AreSimilar (compOp φ hmaps) V) ↔
          Complex.IsEllipticAut (extendDisc φ)) ∧
      (∀ m : HolUnitDisc,
        (∃ V : HolUnitDisc →L[ℂ] HolUnitDisc,
            IsHolIsometry V ∧ AreSimilar (mulOp m) V) ↔
          ∃ α : Circle, m = (α : ℂ) • (1 : HolUnitDisc)) ∧
      (∀ (m φ : HolUnitDisc)
        (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)),
        (∃ V : HolUnitDisc →L[ℂ] HolUnitDisc,
            IsHolIsometry V ∧ AreSimilar (weightedCompOp m φ hmaps) V) ↔
          Complex.IsEllipticAut (extendDisc φ) ∧
            (pointSpectrum (weightedCompOp m φ hmaps) ∩ {μ : ℂ | ‖μ‖ = 1}).Nonempty) :=
  ⟨compOp_similar_isHolIsometry_iff, mulOp_similar_isHolIsometry_iff,
    weightedCompOp_similar_isHolIsometry_iff⟩

end Papers.arxiv_2402_14671

end
