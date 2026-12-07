module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tseganesh Getachew Gebrehana and Hunduma Legesse
Geleta, "Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc", arXiv:2410.22045
(v1), https://arxiv.org/abs/2410.22045v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Papers.arxiv_2410_22045.HilbertSpace

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Harmonic Littlewood–Paley Identity on $H_h^2(\mathbb{D})$

This module formalizes the harmonic Littlewood–Paley identity from Section 3 of Tseganesh Getachew
Gebrehana and Hunduma Legesse Geleta, *"Hilbert Space of Complex-Valued Harmonic Functions in the
Unit Disc"* (`arXiv:2410.22045v1`), expressing $\|f\|_{H_h^2}^2$ in terms of $|f(0)|^2$ and the
weighted planar integral of the squared Wirtinger derivatives
$|\partial_z f(z)|^2 + |\partial_{\bar z} f(z)|^2$ against $\log(1 / |z|)\,dA(z)$ on the open
unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$.

## Main declarations

* `Papers.arxiv_2410_22045.normalizedAreaMeasure`: the normalized planar Lebesgue measure
  $dA = \pi^{-1}\,dx\,dy$ on `ℂ`, with `normalizedAreaMeasure_unitDisc` proving
  `normalizedAreaMeasure (Metric.ball (0 : ℂ) 1) = 1`.
* `Papers.arxiv_2410_22045.integrableOn_pow_mul_log_inv_Ioo`,
  `integral_pow_mul_log_inv_Ioo`, `integral_pow_two_mul_add_one_mul_log_inv_Ioo`: the radial
  Mellin integral $\int_0^1 r^k \log(1/r)\,dr = (k + 1)^{-2}$ and its specialization to
  $k = 2m + 1$.
* `Papers.arxiv_2410_22045.littlewoodPaleyIntegrand`: the Wirtinger Littlewood–Paley density
  $(|\partial_z F(z)|^2 + |\partial_{\bar z} F(z)|^2)\log(1 / |z|)$.
* `Papers.arxiv_2410_22045.HarmonicHardySpace.hasSum_angularSlice_littlewoodPaley`,
  `HarmonicHardySpace.integrableOn_littlewoodPaley`,
  `HarmonicHardySpace.norm_sq_eq_littlewoodPaley`,
  `HarmonicHardySpace.norm_sq_eq_littlewoodPaley_of_eqOn`,
  `HarmonicHardySpace.norm_sq_eq_littlewoodPaley_analytic`: angular slice evaluation,
  integrability on `Metric.ball (0 : ℂ) 1`, the harmonic Littlewood–Paley identity, its extension
  to arbitrary maps agreeing with `f` on the unit disc, and its holomorphic specialization.
* `Papers.arxiv_2410_22045.littlewoodPaley_unsquared_counterexample`,
  `littlewoodPaley_complex_deriv_counterexample`,
  `littlewoodPaley_formal_sum_deriv_counterexample`: counterexamples documenting the statement
  discrepancies in `arXiv:2410.22045v1`.

## Source correspondence

Corresponds to `arXiv:2410.22045v1`, Section 3 (`main.tex`, lines 216–250):

* Normalized planar Lebesgue measure (`main.tex`, line 222): `normalizedAreaMeasure`,
  `normalizedAreaMeasure_def`, `setIntegral_normalizedAreaMeasure`,
  `integrableOn_normalizedAreaMeasure_iff`, `normalizedAreaMeasure_unitDisc`.
* Radial Mellin integral (`main.tex`, lines 241–243): `integrableOn_pow_mul_log_inv_Ioo`,
  `integral_pow_mul_log_inv_Ioo`, `integral_pow_two_mul_add_one_mul_log_inv_Ioo`.
* Harmonic Littlewood–Paley identity (`main.tex`, lines 218–250): `littlewoodPaleyIntegrand`,
  `HarmonicHardySpace.hasSum_angularSlice_littlewoodPaley`,
  `HarmonicHardySpace.integrableOn_littlewoodPaley`,
  `HarmonicHardySpace.norm_sq_eq_littlewoodPaley`,
  `HarmonicHardySpace.norm_sq_eq_littlewoodPaley_of_eqOn`,
  `HarmonicHardySpace.norm_sq_eq_littlewoodPaley_analytic`.

## Formalization Notes

* **Missing exponent `2` on the LHS norm (`main.tex`, lines 220, 244, 247)**:
  `arXiv:2410.22045v1` writes $\|f\|_{H_h^2}$ instead of $\|f\|_{H_h^2}^2$. For the constant
  function $f(z) = 2$, $\|f\|_{H_h^2} = 2$ while $|f(0)|^2 + 2 \int_{\mathbb{D}} \cdots = 4$
  (`littlewoodPaley_unsquared_counterexample`).
* **Meaning of $|f'(z)|^2$ for non-analytic harmonic functions (`main.tex`, lines 220, 241)**:
  For a general harmonic function $f = h + \overline{g}$, the angular mean square of the radial
  series equals $\sum_{n=1}^\infty n^2(|a_n|^2 + |b_n|^2)r^{2n-2}$, which corresponds to
  $|\partial_z f(z)|^2 + |\partial_{\bar z} f(z)|^2 = |h'(z)|^2 + |g'(z)|^2$. For $f(z) = \bar z$
  (`littlewoodPaley_complex_deriv_counterexample`), $\|f\|_{H_h^2}^2 = 1$, the complex derivative
  `deriv f.diskFunction z` fails to exist anywhere on $\mathbb{D}$, while using
  $|\partial_z f(z)|^2$ alone genuinely gives $0 \neq 1$; interpreting $|f'(z)|^2$ as
  $|h'(z) + \overline{g'(z)}|^2$ gives $4 \neq 2$ for $f(z) = z + \bar z$
  (`littlewoodPaley_formal_sum_deriv_counterexample`).
-/

public section

namespace Papers.arxiv_2410_22045

open Complex (I measurable_planarWirtingerDeriv measurable_planarWirtingerDerivBar norm_conj
  planarWirtingerDeriv planarWirtingerDerivBar planarWirtingerDerivBar_conj
  planarWirtingerDerivBar_of_differentiableAt planarWirtingerDeriv_conj
  planarWirtingerDeriv_of_differentiableAt)
open Filter MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal Topology

/-! ### Normalized planar Lebesgue measure -/

/-- The normalized planar Lebesgue measure $dA = \pi^{-1}\,dx\,dy$ on `ℂ`, giving unit total
measure to the open unit disc `Metric.ball (0 : ℂ) 1`. -/
noncomputable def normalizedAreaMeasure : Measure ℂ :=
  ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ)

/-- Definitional formula for `normalizedAreaMeasure`. -/
lemma normalizedAreaMeasure_def :
    normalizedAreaMeasure = ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ) := by rfl

/-- Set integral against `normalizedAreaMeasure` equals `π⁻¹` times the Lebesgue set integral. -/
@[simp]
theorem setIntegral_normalizedAreaMeasure (s : Set ℂ) (g : ℂ → ℝ) :
    ∫ z in s, g z ∂normalizedAreaMeasure = Real.pi⁻¹ * ∫ z in s, g z := by
  rw [normalizedAreaMeasure_def, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), smul_eq_mul]

/-- Equivalence of `IntegrableOn` with respect to `normalizedAreaMeasure` and Lebesgue `volume`. -/
theorem integrableOn_normalizedAreaMeasure_iff {E : Type*} [NormedAddCommGroup E]
    (s : Set ℂ) (g : ℂ → E) :
    IntegrableOn g s normalizedAreaMeasure ↔ IntegrableOn g s volume := by
  rw [IntegrableOn, IntegrableOn, normalizedAreaMeasure_def, Measure.restrict_smul]
  exact integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
    ENNReal.ofReal_ne_top

/-- The normalized planar Lebesgue measure of the open unit disc `Metric.ball (0 : ℂ) 1` is `1`. -/
@[simp]
theorem normalizedAreaMeasure_unitDisc :
    normalizedAreaMeasure (ball (0 : ℂ) 1) = 1 := by
  rw [normalizedAreaMeasure_def, smul_apply, Complex.volume_ball, ENNReal.ofReal_one,
    one_pow, one_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), inv_mul_cancel₀ Real.pi_pos.ne',
    ENNReal.ofReal_one]

/-! ### Radial Mellin integral -/

private noncomputable def mellinLogPrimitive (k : ℕ) (r : ℝ) : ℝ :=
  -(r ^ k * (r * Real.log r)) / ((k : ℝ) + 1) + r ^ (k + 1) / ((k : ℝ) + 1) ^ 2

private lemma continuous_mellinLogPrimitive (k : ℕ) : Continuous (mellinLogPrimitive k) := by
  change Continuous (fun r : ℝ ↦
    -(r ^ k * (r * Real.log r)) / ((k : ℝ) + 1) + r ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
  exact (((continuous_pow k).mul Real.continuous_mul_log).neg.div_const _).add
    ((continuous_pow (k + 1)).div_const _)

private lemma hasDerivAt_mellinLogPrimitive {k : ℕ} {r : ℝ} (hr : 0 < r) :
    HasDerivAt (mellinLogPrimitive k) (r ^ k * Real.log (1 / r)) r := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * r ^ k) r := by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) r
  have h2 : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr.ne'
  have hprod : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) * Real.log x)
      (((k : ℝ) + 1) * r ^ k * Real.log r + r ^ (k + 1) * r⁻¹) r := by
    simpa only [Nat.cast_add, Nat.cast_one] using HasDerivAt.fun_mul h1 h2
  have hdiv : HasDerivAt (fun x : ℝ ↦ -(x ^ (k + 1) * Real.log x) / ((k : ℝ) + 1) +
      x ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
      (-(((k : ℝ) + 1) * r ^ k * Real.log r + r ^ (k + 1) * r⁻¹) / ((k : ℝ) + 1) +
        (((k : ℝ) + 1) * r ^ k) / ((k : ℝ) + 1) ^ 2) r := by
    refine ((hprod.neg.div_const _).add ?_)
    simpa only [Nat.cast_add, Nat.cast_one] using h1.div_const (((k : ℝ) + 1) ^ 2)
  have heq : (fun x : ℝ ↦ -(x ^ (k + 1) * Real.log x) / ((k : ℝ) + 1) +
      x ^ (k + 1) / ((k : ℝ) + 1) ^ 2) = mellinLogPrimitive k := by
    ext x
    change -(x ^ (k + 1) * Real.log x) / ((k : ℝ) + 1) + x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 =
      -(x ^ k * (x * Real.log x)) / ((k : ℝ) + 1) + x ^ (k + 1) / ((k : ℝ) + 1) ^ 2
    rw [pow_succ', mul_assoc]
    ring
  rw [heq] at hdiv
  convert hdiv using 1
  have hr_ne : r ≠ 0 := hr.ne'
  rw [one_div, Real.log_inv]
  have hpow : r ^ (k + 1) * r⁻¹ = r ^ k := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hr_ne, mul_one]
  rw [hpow]
  field_simp [hk1]
  ring

/-- Integrability of `r ↦ r ^ k * Real.log (1 / r)` on `Set.Ioo (0 : ℝ) 1` for every `k : ℕ`. -/
theorem integrableOn_pow_mul_log_inv_Ioo (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * Real.log (1 / r)) (Ioo (0 : ℝ) 1) volume := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  refine intervalIntegral.integrableOn_deriv_of_nonneg
    (continuous_mellinLogPrimitive k).continuousOn
    (fun r hr ↦ hasDerivAt_mellinLogPrimitive hr.1) (fun r hr ↦ ?_)
  have hlog : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr.1).mpr hr.2.le)
  exact mul_nonneg (pow_nonneg hr.1.le k) hlog

/-- Radial Mellin integral evaluation:
`∫ r in Set.Ioo (0 : ℝ) 1, r ^ k * Real.log (1 / r) = 1 / ((k + 1 : ℝ) ^ 2)`. -/
theorem integral_pow_mul_log_inv_Ioo (k : ℕ) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ k * Real.log (1 / r) = 1 / ((k + 1 : ℝ) ^ 2) := by
  have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ k * Real.log (1 / r)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_pow_mul_log_inv_Ioo k)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (continuous_mellinLogPrimitive k).continuousOn
      (fun r hr ↦ hasDerivAt_mellinLogPrimitive hr.1) hint]
  simp [mellinLogPrimitive]

/-- Specialization of `integral_pow_mul_log_inv_Ioo` to `k = 2 * m + 1`:
`∫ r in Set.Ioo (0 : ℝ) 1, r ^ (2 * m + 1) * Real.log (1 / r) = 1 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2)`. -/
theorem integral_pow_two_mul_add_one_mul_log_inv_Ioo (m : ℕ) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * m + 1) * Real.log (1 / r) =
      1 / (4 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [integral_pow_mul_log_inv_Ioo (2 * m + 1)]
  push_cast
  ring

/-! ### Harmonic Littlewood–Paley integrand and angular slice evaluation -/

/-- The harmonic Littlewood–Paley integrand
`(‖∂_z F(z)‖^2 + ‖∂_{\bar z} F(z)‖^2) * log (1 / ‖z‖)`. -/
noncomputable def littlewoodPaleyIntegrand (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  (‖planarWirtingerDeriv F z‖ ^ 2 + ‖planarWirtingerDerivBar F z‖ ^ 2) * Real.log (1 / ‖z‖)

/-- Function-level unfolding of `littlewoodPaleyIntegrand`. -/
lemma littlewoodPaleyIntegrand_def (F : ℂ → ℂ) :
    littlewoodPaleyIntegrand F = fun z ↦
      (‖planarWirtingerDeriv F z‖ ^ 2 + ‖planarWirtingerDerivBar F z‖ ^ 2) *
        Real.log (1 / ‖z‖) := by rfl

/-- Pointwise evaluation of `littlewoodPaleyIntegrand`. -/
@[simp, grind =]
lemma littlewoodPaleyIntegrand_apply (F : ℂ → ℂ) (z : ℂ) :
    littlewoodPaleyIntegrand F z =
      (‖planarWirtingerDeriv F z‖ ^ 2 + ‖planarWirtingerDerivBar F z‖ ^ 2) *
        Real.log (1 / ‖z‖) := by rfl

/-- Nonnegativity of `littlewoodPaleyIntegrand` everywhere on `Metric.ball (0 : ℂ) 1`. -/
theorem littlewoodPaleyIntegrand_nonneg (F : ℂ → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ littlewoodPaleyIntegrand F z := by
  rw [littlewoodPaleyIntegrand_apply]
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlog : 0 ≤ Real.log (1 / ‖z‖) := Real.log_nonneg ((one_le_div hz_pos).mpr hnorm.le)
    positivity

private lemma hasSum_angularSlice_analytic {H : ℂ → ℂ} {d : ℕ → ℂ}
    (hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ d m * z ^ m) (H z))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ ‖d m‖ ^ 2 * r ^ (2 * m))
      ((2 * π)⁻¹ * ∫ θ in -π..π, ‖H (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2) := by
  have hT : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let g : AddCircle (2 * π) → ℂ := fun x ↦ H ((r : ℂ) * (AddCircle.toCircle x : ℂ))
  have hmem : ∀ x : AddCircle (2 * π), (r : ℂ) * (AddCircle.toCircle x : ℂ) ∈ ball (0 : ℂ) 1 := by
    intro x
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hg_cont : Continuous g :=
    hH_an.continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)) hmem
  let gC : C(AddCircle (2 * π), ℂ) := ⟨g, hg_cont⟩
  let c : ℤ → ℂ := fun i ↦ if 0 ≤ i then d i.toNat * (r : ℂ) ^ i.toNat else 0
  have hhas : ∀ x : AddCircle (2 * π), HasSum (fun i : ℤ ↦ fourier i x • c i) (gC x) := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H θ =>
      have htoCircle : (AddCircle.toCircle (θ : AddCircle (2 * π)) : ℂ) =
          Complex.exp ((θ : ℂ) * I) := by
        rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_self Real.two_pi_pos.ne', one_mul]
      have harg_mem : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
        rw [← htoCircle]; exact hmem (θ : AddCircle (2 * π))
      have hgC_eq : gC (θ : AddCircle (2 * π)) = H ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
        change H ((r : ℂ) * (AddCircle.toCircle (θ : AddCircle (2 * π)) : ℂ)) = _
        rw [htoCircle]
      have hnat : HasSum (fun m : ℕ ↦ fourier (m : ℤ) (θ : AddCircle (2 * π)) • c m)
          (gC (θ : AddCircle (2 * π))) := by
        rw [hgC_eq]
        refine (hH_sum _ harg_mem).congr_fun fun m ↦ ?_
        have hcoe_cast : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
        have hfour : fourier (m : ℤ) (θ : AddCircle (2 * π)) =
            (Complex.exp ((θ : ℂ) * I)) ^ m := by
          rw [fourier_coe_apply, ← Complex.exp_nat_mul]
          congr 1
          have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
          push_cast
          field_simp [hpi]
        simp only [c, hcoe_cast, ↓reduceIte, Int.toNat_natCast, smul_eq_mul, hfour, mul_pow]
        ring
      have hnat_int : HasSum (fun i : ℤ ↦ fourier i (θ : AddCircle (2 * π)) • c i)
          (gC (θ : AddCircle (2 * π))) := by
        refine (Nat.cast_injective.hasSum_iff ?_).mp hnat
        intro i hi
        rcases le_or_gt (0 : ℤ) i with hi0 | hi0
        · exact False.elim (hi ⟨i.toNat, Int.toNat_of_nonneg hi0⟩)
        · have hc0 : c i = 0 := by
            dsimp [c]
            split_ifs with hle
            · exact False.elim ((not_le.mpr hi0) hle)
            · rfl
          rw [hc0, smul_zero]
      exact hnat_int
  have hfc : fourierCoeff gC = c := fourierCoeff_eq_of_hasSum hhas
  let gL2 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * π)) :=
    ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ gC
  have hparseval := hasSum_sq_fourierCoeff gL2
  have hfc_L2 : ∀ i : ℤ, fourierCoeff gL2 i = c i := fun i ↦ by
    rw [fourierCoeff_toLp, hfc]
  have hsplit := hparseval.nat_add_neg_add_one
  have hLHS : (fun n : ℕ ↦ ‖fourierCoeff gL2 n‖ ^ 2 + ‖fourierCoeff gL2 (-(n + 1))‖ ^ 2) =
      fun m : ℕ ↦ ‖d m‖ ^ 2 * r ^ (2 * m) := by
    ext m
    rw [hfc_L2 m, hfc_L2 (-( (m : ℤ) + 1))]
    have hc_m : c m = d m * (r : ℂ) ^ m := by simp [c]
    have hc_neg : c (-((m : ℤ) + 1)) = 0 := by
      dsimp [c]
      split_ifs with hle
      · omega
      · rfl
    rw [hc_m, hc_neg, norm_zero, zero_pow two_ne_zero, add_zero, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr.1.le, mul_pow, ← pow_mul, mul_comm m 2]
  have hRHS : (∫ t : AddCircle (2 * π), ‖gL2 t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      (2 * π)⁻¹ * ∫ θ in -π..π, ‖H (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 := by
    have hae : (fun t : AddCircle (2 * π) ↦ ‖gL2 t‖ ^ 2) =ᵐ[AddCircle.haarAddCircle]
        fun t ↦ ‖gC t‖ ^ 2 := by
      filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle gC] with t ht
      change ‖(gC.toAEEqFun AddCircle.haarAddCircle) t‖ ^ 2 = ‖gC t‖ ^ 2
      rw [ht]
    have hpre : ∫ t : AddCircle (2 * π), ‖gC t‖ ^ 2 ∂AddCircle.haarAddCircle =
        (2 * π)⁻¹ * ∫ θ in -π..-π + 2 * π, ‖gC (θ : AddCircle (2 * π))‖ ^ 2 := by
      rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
        AddCircle.intervalIntegral_preimage (2 * π) (-π) (fun t ↦ ‖gC t‖ ^ 2)]
    rw [integral_congr_ae hae, hpre]
    congr 1
    have hpi_eq : -π + 2 * π = π := by ring
    rw [hpi_eq]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    change ‖g (θ : AddCircle (2 * π))‖ ^ 2 = _
    have htoCircle : (AddCircle.toCircle (θ : AddCircle (2 * π)) : ℂ) =
        Complex.exp ((θ : ℂ) * I) := by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_self Real.two_pi_pos.ne', one_mul]
    simp only [g, htoCircle]
  rw [hLHS, hRHS] at hsplit
  exact hsplit

namespace HarmonicHardySpace

/-- Angular slice evaluation of the Wirtinger energy for `f : HarmonicHardySpace` and
`r ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem hasSum_angularSlice_littlewoodPaley (f : HarmonicHardySpace) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) ^ 2 *
        (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2) * r ^ (2 * m))
      ((2 * π)⁻¹ * ∫ θ in -π..π,
        (‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
          ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2)) := by
  have han₁ : AnalyticOnNhd ℂ (deriv f.analyticPart) (ball (0 : ℂ) 1) :=
    fun w hw ↦ (f.analyticOnNhd_analyticPart w hw).deriv
  have han₂ : AnalyticOnNhd ℂ (deriv f.antiAnalyticPart) (ball (0 : ℂ) 1) :=
    fun w hw ↦ (f.analyticOnNhd_antiAnalyticPart w hw).deriv
  have hsum₁ := hasSum_angularSlice_analytic han₁
    (fun z hz ↦ f.hasSum_deriv_analyticPart hz) hr
  have hsum₂ := hasSum_angularSlice_analytic han₂
    (fun z hz ↦ f.hasSum_deriv_antiAnalyticPart hz) hr
  have hint₁ : IntervalIntegrable
      (fun θ : ℝ ↦ ‖deriv f.analyticPart (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2) volume (-π) π := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine (han₁.continuousOn.comp_continuous ?_ ?_).norm.pow 2
    · fun_prop
    · intro θ
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr.2
  have hint₂ : IntervalIntegrable (fun θ : ℝ ↦
      ‖deriv f.antiAnalyticPart (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2) volume (-π) π := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine (han₂.continuousOn.comp_continuous ?_ ?_).norm.pow 2
    · fun_prop
    · intro θ
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr.2
  have hcomb := hsum₁.add hsum₂
  have hcongr_LHS : (fun m : ℕ ↦
      ‖((m + 1 : ℕ) : ℂ) * f.analyticCoeff (m + 1)‖ ^ 2 * r ^ (2 * m) +
      ‖((m + 1 : ℕ) : ℂ) * f.antiAnalyticCoeff (m + 1)‖ ^ 2 * r ^ (2 * m)) =
      fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 *
        (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2) * r ^ (2 * m) := by
    ext m
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    ring
  have hcongr_RHS : (2 * π)⁻¹ * (∫ θ in -π..π,
      ‖deriv f.analyticPart (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2) +
      (2 * π)⁻¹ * (∫ θ in -π..π,
        ‖deriv f.antiAnalyticPart (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2) =
      (2 * π)⁻¹ * ∫ θ in -π..π,
        (‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
          ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2) := by
    rw [← mul_add, ← intervalIntegral.integral_add hint₁ hint₂]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr.2
    rw [f.planarWirtingerDeriv_diskFunction hz,
      f.planarWirtingerDerivBar_diskFunction hz, norm_conj]
  rw [hcongr_RHS] at hcomb
  exact hcomb.congr_fun fun m ↦ (congrFun hcongr_LHS m).symm

/-! ### Littlewood–Paley integrability and norm identity -/

private lemma measurable_littlewoodPaleyIntegrand (F : ℂ → ℂ) :
    Measurable (littlewoodPaleyIntegrand F) := by
  have h : littlewoodPaleyIntegrand F = fun z ↦
      (‖planarWirtingerDeriv F z‖ ^ 2 + ‖planarWirtingerDerivBar F z‖ ^ 2) *
        Real.log (1 / ‖z‖) := rfl
  rw [h]
  refine (((measurable_planarWirtingerDeriv F).norm.pow_const 2).add
    ((measurable_planarWirtingerDerivBar F).norm.pow_const 2)).mul ?_
  exact (measurable_const.div continuous_norm.measurable).log

private lemma mul_exp_mem_unitBall {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr.2

private lemma lintegral_littlewoodPaley_polar (f : HarmonicHardySpace) :
    (∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (littlewoodPaleyIntegrand f.diskFunction z) ∂normalizedAreaMeasure) =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal (r * Real.log (1 / r)) *
            ENNReal.ofReal
              (‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
                ‖planarWirtingerDerivBar f.diskFunction
                  (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2) := by
  rw [normalizedAreaMeasure_def, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator measurableSet_ball]
  have hpolar : (∫⁻ p : ℂ, (ball (0 : ℂ) 1).indicator
      (fun z ↦ ENNReal.ofReal (littlewoodPaleyIntegrand f.diskFunction z)) p) =
      ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • (ball (0 : ℂ) 1).indicator
          (fun z ↦ ENNReal.ofReal (littlewoodPaleyIntegrand f.diskFunction z))
          (Complex.polarCoord.symm p) :=
    (Complex.lintegral_comp_polarCoord_symm
      ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal (littlewoodPaleyIntegrand f.diskFunction z)))).symm
  have htarget_eq : (∫⁻ p in Complex.polarCoord.target,
      ENNReal.ofReal p.1 • (ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal (littlewoodPaleyIntegrand f.diskFunction z))
        (Complex.polarCoord.symm p)) =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π,
        ENNReal.ofReal (p.1 * Real.log (1 / p.1)) *
          ENNReal.ofReal
            (‖planarWirtingerDeriv f.diskFunction (p.1 * Complex.exp ((p.2 : ℂ) * I))‖ ^ 2 +
              ‖planarWirtingerDerivBar f.diskFunction
                (p.1 * Complex.exp ((p.2 : ℂ) * I))‖ ^ 2) := by
    have hsplit_target : Complex.polarCoord.target =
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) ∪ (Ici (1 : ℝ) ×ˢ Ioo (-π) π) := by
      ext ⟨r, θ⟩
      simp only [Complex.polarCoord_target, mem_prod, mem_Ioi, mem_Ioo, mem_union, mem_Ici]
      constructor
      · rintro ⟨hr0, hθ⟩
        rcases lt_or_ge r 1 with hr1 | hr1
        · exact Or.inl ⟨⟨hr0, hr1⟩, hθ⟩
        · exact Or.inr ⟨hr1, hθ⟩
      · rintro (⟨⟨hr0, _⟩, hθ⟩ | ⟨hr1, hθ⟩)
        · exact ⟨hr0, hθ⟩
        · exact ⟨zero_lt_one.trans_le hr1, hθ⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π) (Ici (1 : ℝ) ×ˢ Ioo (-π) π) := by
      rw [Set.disjoint_left]
      rintro ⟨r, θ⟩ ⟨⟨_, hr1⟩, _⟩ ⟨hr1', _⟩
      exact absurd (lt_of_lt_of_le hr1 hr1') (lt_irrefl r)
    rw [hsplit_target, lintegral_union (measurableSet_Ici.prod measurableSet_Ioo) hdisj]
    have hzero : (∫⁻ p in Ici (1 : ℝ) ×ˢ Ioo (-π) π,
        ENNReal.ofReal p.1 • (ball (0 : ℂ) 1).indicator
          (fun z ↦ ENNReal.ofReal (littlewoodPaleyIntegrand f.diskFunction z))
          (Complex.polarCoord.symm p)) = 0 := by
      refine setLIntegral_eq_zero (measurableSet_Ici.prod measurableSet_Ioo) ?_
      rintro ⟨r, θ⟩ ⟨hr1, _⟩
      have hnot : Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm,
          abs_of_nonneg (zero_le_one.trans hr1)]
        exact not_lt.mpr hr1
      change ENNReal.ofReal r • (ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal (littlewoodPaleyIntegrand f.diskFunction z))
        (Complex.polarCoord.symm (r, θ)) = 0
      rw [indicator_of_notMem hnot, smul_zero]
    rw [hzero, add_zero]
    refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hmem : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr.1]
      exact hr.2
    have hpolar_exp : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
      simp
    have hnorm_polar : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr.1]
    have hsq_nn : 0 ≤ ‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
        ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 := by
      positivity
    change ENNReal.ofReal r • (ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal (littlewoodPaleyIntegrand f.diskFunction z))
        (Complex.polarCoord.symm (r, θ)) =
      ENNReal.ofReal (r * Real.log (1 / r)) *
        ENNReal.ofReal
          (‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
            ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2)
    rw [smul_eq_mul, indicator_of_mem hmem, littlewoodPaleyIntegrand_apply, hnorm_polar, hpolar_exp,
      ENNReal.ofReal_mul hsq_nn, mul_comm _ (ENNReal.ofReal (Real.log (1 / r))),
      ← mul_assoc, ← ENNReal.ofReal_mul hr.1.le]
  have hprod_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.1 * Real.log (1 / p.1)) *
        ENNReal.ofReal
          (‖planarWirtingerDeriv f.diskFunction (p.1 * Complex.exp ((p.2 : ℂ) * I))‖ ^ 2 +
            ‖planarWirtingerDerivBar f.diskFunction
              (p.1 * Complex.exp ((p.2 : ℂ) * I))‖ ^ 2)) := by
    refine (ENNReal.measurable_ofReal.comp
      (measurable_fst.mul (measurable_const.div measurable_fst).log)).mul ?_
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) := by fun_prop
    have h1 := ((measurable_planarWirtingerDeriv f.diskFunction).comp hmap.measurable).norm
    have h2 := ((measurable_planarWirtingerDerivBar f.diskFunction).comp hmap.measurable).norm
    exact ENNReal.measurable_ofReal.comp ((h1.pow_const 2).add (h2.pow_const 2))
  rw [hpolar, htarget_eq, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hprod_meas.aemeasurable]

private lemma lintegral_angularSlice_littlewoodPaley (f : HarmonicHardySpace) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ θ in Ioo (-π) π,
      ENNReal.ofReal (r * Real.log (1 / r)) *
        ENNReal.ofReal
          (‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
            ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2)) =
      ENNReal.ofReal (2 * π) *
        ∑' m : ℕ,
          ENNReal.ofReal
            (((m + 1 : ℕ) : ℝ) ^ 2 *
              (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2)) *
            ENNReal.ofReal (r ^ (2 * m + 1) * Real.log (1 / r)) := by
  have hθ_meas : Measurable (fun θ : ℝ ↦
      ENNReal.ofReal
        (‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
          ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2)) := by
    have hmap : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by fun_prop
    have h1 := ((measurable_planarWirtingerDeriv f.diskFunction).comp hmap.measurable).norm
    have h2 := ((measurable_planarWirtingerDerivBar f.diskFunction).comp hmap.measurable).norm
    exact ENNReal.measurable_ofReal.comp ((h1.pow_const 2).add (h2.pow_const 2))
  rw [lintegral_const_mul _ hθ_meas]
  have hθ_cont : Continuous (fun θ : ℝ ↦
      ‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
        ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2) := by
    have hmap : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by fun_prop
    have heq_ball : ∀ θ : ℝ,
        ‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
          ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 =
        ‖deriv f.analyticPart (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
          ‖deriv f.antiAnalyticPart (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 := by
      intro θ
      have hz := mul_exp_mem_unitBall hr θ
      rw [f.planarWirtingerDeriv_diskFunction hz,
        f.planarWirtingerDerivBar_diskFunction hz, norm_conj]
    simp_rw [heq_ball]
    have han₁ : ContinuousOn (deriv f.analyticPart) (ball (0 : ℂ) 1) :=
      fun w hw ↦ (f.analyticOnNhd_analyticPart w hw).deriv.continuousAt.continuousWithinAt
    have han₂ : ContinuousOn (deriv f.antiAnalyticPart) (ball (0 : ℂ) 1) :=
      fun w hw ↦ (f.analyticOnNhd_antiAnalyticPart w hw).deriv.continuousAt.continuousWithinAt
    exact ((han₁.comp_continuous hmap (mul_exp_mem_unitBall hr)).norm.pow 2).add
      ((han₂.comp_continuous hmap (mul_exp_mem_unitBall hr)).norm.pow 2)
  have hθ_int : IntegrableOn (fun θ : ℝ ↦
      ‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
        ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2)
      (Ioo (-π) π) volume :=
    (hθ_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hθ_lint : (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal
      (‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
        ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2)) =
      ENNReal.ofReal (∫ θ in -π..π,
        (‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
          ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hθ_int (Eventually.of_forall fun _ ↦ by positivity),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  have hslice := f.hasSum_angularSlice_littlewoodPaley hr
  have hslice_tsum : (∫ θ in -π..π,
      (‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
        ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2)) =
      (2 * π) * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 *
        (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2) * r ^ (2 * m) := by
    have h2pi_ne : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hts := hslice.tsum_eq
    rw [mul_comm (2 * π), eq_comm, ← eq_mul_inv_iff_mul_eq₀ h2pi_ne, mul_comm _ (2 * π)⁻¹]
    exact hts
  have hpow_nn : ∀ m : ℕ, 0 ≤ r ^ (2 * m) := fun m ↦ pow_nonneg hr.1.le (2 * m)
  rw [hθ_lint, hslice_tsum, ENNReal.ofReal_mul Real.two_pi_pos.le,
    ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (hpow_nn m)) hslice.summable]
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (r * Real.log (1 / r))) (ENNReal.ofReal (2 * π)),
    mul_assoc]
  congr 1
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hlog_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr.1).mpr hr.2.le)
  have hr_log_nn : 0 ≤ r * Real.log (1 / r) := mul_nonneg hr.1.le hlog_nn
  have hcoeff_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 *
      (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2) := by positivity
  rw [← ENNReal.ofReal_mul hr_log_nn, ← ENNReal.ofReal_mul hcoeff_nn]
  congr 1
  ring

private lemma lintegral_littlewoodPaley_eq (f : HarmonicHardySpace) :
    (∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (littlewoodPaleyIntegrand f.diskFunction z) ∂normalizedAreaMeasure) =
      ENNReal.ofReal (1 / 2) * ∑' m : ℕ, ENNReal.ofReal
        (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2) := by
  rw [lintegral_littlewoodPaley_polar f]
  have hrad_congr : (∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ θ in Ioo (-π) π,
      ENNReal.ofReal (r * Real.log (1 / r)) *
        ENNReal.ofReal
          (‖planarWirtingerDeriv f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2 +
            ‖planarWirtingerDerivBar f.diskFunction (r * Complex.exp ((θ : ℂ) * I))‖ ^ 2)) =
      ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * π) *
          ∑' m : ℕ,
            ENNReal.ofReal
              (((m + 1 : ℕ) : ℝ) ^ 2 *
                (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2)) *
              ENNReal.ofReal (r ^ (2 * m + 1) * Real.log (1 / r)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun _ hr ↦ lintegral_angularSlice_littlewoodPaley f hr
  rw [hrad_congr]
  have htsum_meas : Measurable (fun r : ℝ ↦ ∑' m : ℕ,
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 *
        (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2)) *
        ENNReal.ofReal (r ^ (2 * m + 1) * Real.log (1 / r))) := by
    refine Measurable.tsum fun m ↦ ?_
    exact measurable_const.mul (ENNReal.measurable_ofReal.comp
      (((measurable_id.pow_const (2 * m + 1)).mul (measurable_const.div measurable_id).log)))
  rw [lintegral_const_mul _ htsum_meas]
  have htsum_l : (∫⁻ r in Ioo (0 : ℝ) 1, ∑' m : ℕ,
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 *
        (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2)) *
        ENNReal.ofReal (r ^ (2 * m + 1) * Real.log (1 / r))) =
      ∑' m : ℕ, ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 *
          (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2)) *
          ENNReal.ofReal (r ^ (2 * m + 1) * Real.log (1 / r)) := by
    refine lintegral_tsum fun m ↦ ?_
    exact (measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const (2 * m + 1)).mul
        (measurable_const.div measurable_id).log))).aemeasurable
  rw [htsum_l]
  have hterm : ∀ m : ℕ,
      (∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 *
          (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2)) *
          ENNReal.ofReal (r ^ (2 * m + 1) * Real.log (1 / r))) =
        ENNReal.ofReal (1 / 4) *
          ENNReal.ofReal (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2) := by
    intro m
    have hr_log_meas : Measurable (fun r : ℝ ↦
        ENNReal.ofReal (r ^ (2 * m + 1) * Real.log (1 / r))) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_id.pow_const (2 * m + 1)).mul (measurable_const.div measurable_id).log)
    rw [lintegral_const_mul _ hr_log_meas]
    have hmellin_int : IntegrableOn (fun r : ℝ ↦ r ^ (2 * m + 1) * Real.log (1 / r))
        (Ioo (0 : ℝ) 1) volume := integrableOn_pow_mul_log_inv_Ioo (2 * m + 1)
    have hmellin_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun r : ℝ ↦ r ^ (2 * m + 1) * Real.log (1 / r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact mul_nonneg (pow_nonneg hr.1.le _) (Real.log_nonneg ((one_le_div hr.1).mpr hr.2.le))
    rw [← ofReal_integral_eq_lintegral_ofReal hmellin_int hmellin_nn,
      integral_pow_two_mul_add_one_mul_log_inv_Ioo m,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm1]
  simp_rw [hterm, ENNReal.tsum_mul_left, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) Real.two_pi_pos.le)]
  congr 1
  field_simp [Real.pi_pos.ne']
  norm_num

/-- Explicit integrability of the Littlewood–Paley integrand on `Metric.ball (0 : ℂ) 1` with
respect to `normalizedAreaMeasure` for every `f : HarmonicHardySpace`. -/
theorem integrableOn_littlewoodPaley (f : HarmonicHardySpace) :
    IntegrableOn
      (fun z : ℂ ↦
        (‖planarWirtingerDeriv f.diskFunction z‖ ^ 2 +
          ‖planarWirtingerDerivBar f.diskFunction z‖ ^ 2) * Real.log (1 / ‖z‖))
      (ball (0 : ℂ) 1) normalizedAreaMeasure := by
  change Integrable (littlewoodPaleyIntegrand f.diskFunction)
    (normalizedAreaMeasure.restrict (ball (0 : ℂ) 1))
  refine ⟨(measurable_littlewoodPaleyIntegrand f.diskFunction).aestronglyMeasurable, ?_⟩
  have hnn : 0 ≤ᵐ[normalizedAreaMeasure.restrict (ball (0 : ℂ) 1)]
      littlewoodPaleyIntegrand f.diskFunction := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact littlewoodPaleyIntegrand_nonneg f.diskFunction hz
  rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_littlewoodPaley_eq f]
  have hs_succ : Summable (fun m : ℕ ↦
      ‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr f.summable_coeff_norm_sq
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs_succ.tsum_ofReal_lt_top

/-- **Harmonic Littlewood–Paley Identity**: for every `f ∈ HarmonicHardySpace`,
`‖f‖ ^ 2 = ‖f 0‖ ^ 2 + 2 * ∫ z in ball 0 1, (‖∂_z f(z)‖^2 + ‖∂_{\bar z} f(z)‖^2) * log (1 / ‖z‖)`
with respect to `normalizedAreaMeasure`. -/
theorem norm_sq_eq_littlewoodPaley (f : HarmonicHardySpace) :
    ‖f‖ ^ 2 = ‖f ⟨0, mem_ball_self zero_lt_one⟩‖ ^ 2 +
      2 * ∫ z in ball (0 : ℂ) 1,
        (‖planarWirtingerDeriv f.diskFunction z‖ ^ 2 +
          ‖planarWirtingerDerivBar f.diskFunction z‖ ^ 2) *
        Real.log (1 / ‖z‖) ∂normalizedAreaMeasure := by
  have hnn : 0 ≤ᵐ[normalizedAreaMeasure.restrict (ball (0 : ℂ) 1)]
      littlewoodPaleyIntegrand f.diskFunction := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact littlewoodPaleyIntegrand_nonneg f.diskFunction hz
  have hs_succ : Summable (fun m : ℕ ↦
      ‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr f.summable_coeff_norm_sq
  have hint_val : (∫ z in ball (0 : ℂ) 1, littlewoodPaleyIntegrand f.diskFunction z
      ∂normalizedAreaMeasure) =
      (1 / 2 : ℝ) * ∑' m : ℕ,
        (‖f.analyticCoeff (m + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (m + 1)‖ ^ 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn
      (measurable_littlewoodPaleyIntegrand f.diskFunction).aestronglyMeasurable,
      lintegral_littlewoodPaley_eq f,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_succ,
      ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity))]
  change ‖f‖ ^ 2 = ‖f ⟨0, mem_ball_self zero_lt_one⟩‖ ^ 2 +
    2 * ∫ z in ball (0 : ℂ) 1, littlewoodPaleyIntegrand f.diskFunction z ∂normalizedAreaMeasure
  rw [hint_val, f.apply_zero, f.norm_sq_eq_analyticCoeff_zero_add_tsum_succ]
  ring

private lemma eqOn_littlewoodPaleyIntegrand_of_eqOn {f : HarmonicHardySpace} {F : ℂ → ℂ}
    (hF : ∀ z : ball (0 : ℂ) 1, F z = f z) :
    EqOn (littlewoodPaleyIntegrand F) (littlewoodPaleyIntegrand f.diskFunction)
      (ball (0 : ℂ) 1) := by
  intro z hz
  have hev : F =ᶠ[𝓝 z] f.diskFunction := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [hF ⟨w, hw⟩, f.diskFunction_coe ⟨w, hw⟩]
  rw [littlewoodPaleyIntegrand_apply, littlewoodPaleyIntegrand_apply,
    hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar]

/-- Integrability of the Littlewood–Paley integrand on `Metric.ball (0 : ℂ) 1` for any ambient
function `F : ℂ → ℂ` agreeing with `f : HarmonicHardySpace` on the open unit disc. -/
theorem integrableOn_littlewoodPaley_of_eqOn (f : HarmonicHardySpace) {F : ℂ → ℂ}
    (hF : ∀ z : ball (0 : ℂ) 1, F z = f z) :
    IntegrableOn
      (fun z : ℂ ↦
        (‖planarWirtingerDeriv F z‖ ^ 2 + ‖planarWirtingerDerivBar F z‖ ^ 2) * Real.log (1 / ‖z‖))
      (ball (0 : ℂ) 1) normalizedAreaMeasure :=
  (f.integrableOn_littlewoodPaley).congr_fun
    (fun _ hz ↦ (eqOn_littlewoodPaleyIntegrand_of_eqOn hF hz).symm) measurableSet_ball

/-- **Harmonic Littlewood–Paley Identity (arbitrary extension)**: for any `f ∈ HarmonicHardySpace`
and any ambient map `F : ℂ → ℂ` agreeing with `f` on `Metric.ball (0 : ℂ) 1`,
`‖f‖ ^ 2 = ‖f 0‖ ^ 2 + 2 * ∫ z in ball 0 1, (‖∂_z F(z)‖^2 + ‖∂_{\bar z} F(z)‖^2) * log (1 / ‖z‖)`
with respect to `normalizedAreaMeasure`. -/
theorem norm_sq_eq_littlewoodPaley_of_eqOn (f : HarmonicHardySpace) {F : ℂ → ℂ}
    (hF : ∀ z : ball (0 : ℂ) 1, F z = f z) :
    ‖f‖ ^ 2 = ‖f ⟨0, mem_ball_self zero_lt_one⟩‖ ^ 2 +
      2 * ∫ z in ball (0 : ℂ) 1,
        (‖planarWirtingerDeriv F z‖ ^ 2 + ‖planarWirtingerDerivBar F z‖ ^ 2) *
        Real.log (1 / ‖z‖) ∂normalizedAreaMeasure := by
  rw [f.norm_sq_eq_littlewoodPaley]
  congr 2
  exact setIntegral_congr_fun measurableSet_ball
    (fun z hz ↦ (eqOn_littlewoodPaleyIntegrand_of_eqOn hF hz).symm)

private lemma antiAnalyticPart_eq_zero_of_antiAnalyticCoeff_eq_zero {f : HarmonicHardySpace}
    (hf : f.antiAnalyticCoeff = 0) : f.antiAnalyticPart = 0 := by
  ext z
  rw [f.antiAnalyticPart_eq_tsum, hf]
  simp

/-- **Analytic Littlewood–Paley Identity**: when `f ∈ HarmonicHardySpace` is holomorphic on the
unit disc (`f.antiAnalyticCoeff = 0`),
`‖f‖ ^ 2 = ‖f 0‖ ^ 2 + 2 * ∫ z in ball 0 1, ‖deriv f.diskFunction z‖ ^ 2 * log (1 / ‖z‖) dA`. -/
theorem norm_sq_eq_littlewoodPaley_analytic (f : HarmonicHardySpace)
    (hf : f.antiAnalyticCoeff = 0) :
    ‖f‖ ^ 2 = ‖f ⟨0, mem_ball_self zero_lt_one⟩‖ ^ 2 +
      2 * ∫ z in ball (0 : ℂ) 1,
        ‖deriv f.diskFunction z‖ ^ 2 * Real.log (1 / ‖z‖) ∂normalizedAreaMeasure := by
  have hg0 : f.antiAnalyticPart = 0 := antiAnalyticPart_eq_zero_of_antiAnalyticCoeff_eq_zero hf
  have hdisk : f.diskFunction = f.analyticPart := by
    ext z
    rw [f.diskFunction_eq_add_conj, hg0]
    simp
  rw [f.norm_sq_eq_littlewoodPaley]
  congr 2
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hdiff : DifferentiableAt ℂ f.diskFunction z := by
    rw [hdisk]
    exact (f.analyticOnNhd_analyticPart z hz).differentiableAt
  rw [planarWirtingerDeriv_of_differentiableAt hdiff,
    planarWirtingerDerivBar_of_differentiableAt hdiff, norm_zero, zero_pow two_ne_zero, add_zero]

end HarmonicHardySpace

/-! ### Counterexamples for source statement discrepancies -/

/-- Counterexample showing the exponent `2` on `‖f‖ ^ 2` is essential: for `f := const 2`,
`‖f‖ = 2`, whereas the Littlewood–Paley right-hand side equals `4`. -/
theorem littlewoodPaley_unsquared_counterexample :
    let f : HarmonicHardySpace := HarmonicHardySpace.const 2
    ‖f‖ = 2 ∧
      ‖f ⟨0, mem_ball_self zero_lt_one⟩‖ ^ 2 +
        2 * ∫ z in ball (0 : ℂ) 1,
          (‖planarWirtingerDeriv f.diskFunction z‖ ^ 2 +
            ‖planarWirtingerDerivBar f.diskFunction z‖ ^ 2) *
          Real.log (1 / ‖z‖) ∂normalizedAreaMeasure = 4 ∧
      ‖f‖ ≠
        ‖f ⟨0, mem_ball_self zero_lt_one⟩‖ ^ 2 +
          2 * ∫ z in ball (0 : ℂ) 1,
            (‖planarWirtingerDeriv f.diskFunction z‖ ^ 2 +
              ‖planarWirtingerDerivBar f.diskFunction z‖ ^ 2) *
            Real.log (1 / ‖z‖) ∂normalizedAreaMeasure := by
  intro f
  have hnorm : ‖f‖ = 2 := by
    simp [f, HarmonicHardySpace.norm_const]
  have hrhs :
      ‖f ⟨0, mem_ball_self zero_lt_one⟩‖ ^ 2 +
        2 * ∫ z in ball (0 : ℂ) 1,
          (‖planarWirtingerDeriv f.diskFunction z‖ ^ 2 +
            ‖planarWirtingerDerivBar f.diskFunction z‖ ^ 2) *
          Real.log (1 / ‖z‖) ∂normalizedAreaMeasure = 4 := by
    rw [← f.norm_sq_eq_littlewoodPaley, hnorm]
    norm_num
  refine ⟨hnorm, hrhs, ?_⟩
  rw [hnorm, hrhs]
  norm_num

/-- Counterexample showing that `|f'(z)|^2` in the harmonic Littlewood–Paley identity cannot be
interpreted as the complex derivative or as `‖planarWirtingerDeriv f.diskFunction z‖ ^ 2` alone:
for `f(z) = conj z` (`HarmonicHardySpace.antiMonomial 1 le_rfl`), `‖f‖ ^ 2 = 1`, `f.diskFunction`
is nowhere complex-differentiable on `Metric.ball (0 : ℂ) 1`, and the `planarWirtingerDeriv`-only
right-hand side genuinely evaluates to `0` (`0 ≠ 1`). -/
theorem littlewoodPaley_complex_deriv_counterexample :
    let f : HarmonicHardySpace := HarmonicHardySpace.antiMonomial 1 le_rfl
    ‖f‖ ^ 2 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ¬ DifferentiableAt ℂ f.diskFunction z) ∧
      ‖f ⟨0, mem_ball_self zero_lt_one⟩‖ ^ 2 +
        2 * ∫ z in ball (0 : ℂ) 1,
          ‖planarWirtingerDeriv f.diskFunction z‖ ^ 2 *
            Real.log (1 / ‖z‖) ∂normalizedAreaMeasure = 0 := by
  intro f
  have hnorm : ‖f‖ ^ 2 = 1 := by
    simp [f, HarmonicHardySpace.norm_antiMonomial]
  have hdisk : f.diskFunction = conj := by
    ext z
    rw [f.diskFunction_eq_add_conj, f.analyticPart_eq_tsum, f.antiAnalyticPart_eq_tsum]
    have hfun : (fun k : ℕ ↦ f.antiAnalyticCoeff k * z ^ k) =
        fun k : ℕ ↦ if k = 1 then z else 0 := by
      ext k
      rcases eq_or_ne k 1 with rfl | hk
      · simp [f]
      · simp [f, hk]
    simp [f, tsum_ite_eq]
  have hnot_diff : ∀ z ∈ ball (0 : ℂ) 1, ¬ DifferentiableAt ℂ f.diskFunction z := by
    intro z _ hdiff
    rw [hdisk] at hdiff
    have hbar := planarWirtingerDerivBar_of_differentiableAt hdiff
    rw [planarWirtingerDerivBar_conj] at hbar
    exact one_ne_zero hbar
  have h0 : f ⟨0, mem_ball_self zero_lt_one⟩ = 0 := by
    simp [f]
  refine ⟨hnorm, hnot_diff, ?_⟩
  simp [h0, hdisk, planarWirtingerDeriv_conj]

/-- Counterexample showing that `|f'(z)|^2` in the harmonic Littlewood–Paley identity cannot be
interpreted as `‖deriv f.analyticPart z + conj (deriv f.antiAnalyticPart z)‖ ^ 2`: for
`f(z) = z + conj z`, `‖f‖ ^ 2 = 2`, whereas that expression yields `4`. -/
theorem littlewoodPaley_formal_sum_deriv_counterexample :
    let f : HarmonicHardySpace :=
      HarmonicHardySpace.monomial 1 + HarmonicHardySpace.antiMonomial 1 le_rfl
    ‖f‖ ^ 2 = 2 ∧
      ‖f ⟨0, mem_ball_self zero_lt_one⟩‖ ^ 2 +
        2 * ∫ z in ball (0 : ℂ) 1,
          ‖deriv f.analyticPart z + conj (deriv f.antiAnalyticPart z)‖ ^ 2 *
            Real.log (1 / ‖z‖) ∂normalizedAreaMeasure = 4 := by
  intro f
  have hnorm : ‖f‖ ^ 2 = 2 := by
    rw [f.norm_sq_eq_tsum]
    have hfun : (fun k : ℕ ↦ ‖f.analyticCoeff k‖ ^ 2 + ‖f.antiAnalyticCoeff k‖ ^ 2) =
        fun k : ℕ ↦ if k = 1 then (2 : ℝ) else 0 := by
      ext k
      rcases eq_or_ne k 1 with rfl | hk
      · simp [f]; norm_num
      · simp [f, hk]
    rw [hfun, tsum_ite_eq]
  have h0 : f ⟨0, mem_ball_self zero_lt_one⟩ = 0 := by
    rw [HarmonicHardySpace.apply_zero]
    simp [f]
  have han : f.analyticPart = id := by
    ext z
    rw [f.analyticPart_eq_tsum]
    have hfun : (fun k : ℕ ↦ f.analyticCoeff k * z ^ k) =
        fun k : ℕ ↦ if k = 1 then z else 0 := by
      ext k
      rcases eq_or_ne k 1 with rfl | hk
      · simp [f]
      · simp [f, hk]
    rw [hfun, tsum_ite_eq, id_eq]
  have hanti : f.antiAnalyticPart = id := by
    ext z
    rw [f.antiAnalyticPart_eq_tsum]
    have hfun : (fun k : ℕ ↦ f.antiAnalyticCoeff k * z ^ k) =
        fun k : ℕ ↦ if k = 1 then z else 0 := by
      ext k
      rcases eq_or_ne k 1 with rfl | hk
      · simp [f]
      · simp [f, hk]
    rw [hfun, tsum_ite_eq, id_eq]
  have hlog_int :
      ∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) ∂normalizedAreaMeasure = 1 / 2 := by
    let g := HarmonicHardySpace.monomial 1
    have hg_an : g.analyticPart = id := by
      ext z
      rw [g.analyticPart_eq_tsum]
      have hfun : (fun k : ℕ ↦ g.analyticCoeff k * z ^ k) =
          fun k : ℕ ↦ if k = 1 then z else 0 := by
        ext k
        rcases eq_or_ne k 1 with rfl | hk
        · simp [g]
        · simp [g, hk]
      rw [hfun, tsum_ite_eq, id_eq]
    have hg_anti : g.antiAnalyticPart = 0 := by
      ext z; simp [g, g.antiAnalyticPart_eq_tsum]
    have hdisk_g : g.diskFunction = id := by
      ext z; rw [g.diskFunction_eq_add_conj, hg_an, hg_anti]; simp
    have hlp := g.norm_sq_eq_littlewoodPaley_analytic (by ext k; simp [g])
    have hnorm_g : ‖g‖ ^ 2 = 1 := by simp [g, HarmonicHardySpace.norm_monomial]
    have h0_g : g ⟨0, mem_ball_self zero_lt_one⟩ = 0 := by simp [g]
    rw [hnorm_g, h0_g, norm_zero, zero_pow two_ne_zero, zero_add, hdisk_g] at hlp
    simp only [deriv_id, norm_one, one_pow, one_mul] at hlp
    linarith
  refine ⟨hnorm, ?_⟩
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_add, han, hanti]
  have hconst : ∀ z : ℂ,
      ‖deriv (id : ℂ → ℂ) z + conj (deriv (id : ℂ → ℂ) z)‖ ^ 2 * Real.log (1 / ‖z‖) =
        4 * Real.log (1 / ‖z‖) := fun z ↦ by
    simp only [deriv_id, map_one]
    have htwo : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    rw [htwo]
    norm_num
  simp_rw [hconst, integral_const_mul, hlog_int]
  norm_num

end Papers.arxiv_2410_22045
