module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.GaussianMasslessModel
public import Papers.arxiv_2405_05056.QuarticOneCutHeatKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Massless Spectral Densities, Moments, and Second-Order Phase Transition

Formalization of the massless spectral estimator analysis, moments, Jacobi recurrence, binomial
Dirac convolution, and second-order phase transition in Khalkhali, Pagliaroli, and Verhoeven,
*Large N limit of fuzzy geometries coupled to fermions* (`arXiv:2405.05056`), under standard
Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped Topology NNReal

/-! ## Section 1: Initial Value Theorem and Low-Energy `1 + a` Spectral Limits -/

/-- Spectral dimension estimator `d_s(t)` associated to a spectral density `ρ_D : ℝ → ℝ`. -/
def densitySpectralDim (ρD : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * ((t * ∫ x : ℝ, x ^ 2 * Real.exp (-(t * x ^ 2)) * ρD x) /
    ∫ x : ℝ, Real.exp (-(t * x ^ 2)) * ρD x)
theorem densitySpectralDim_def : densitySpectralDim = fun ρD t ↦ 2 * ((t * ∫ x : ℝ, x ^ 2 *
    Real.exp (-(t * x ^ 2)) * ρD x) / ∫ x : ℝ, Real.exp (-(t * x ^ 2)) * ρD x) := by rfl
@[simp] theorem densitySpectralDim_apply (ρD : ℝ → ℝ) (t : ℝ) : densitySpectralDim ρD t =
    2 * ((t * ∫ x : ℝ, x ^ 2 * Real.exp (-(t * x ^ 2)) * ρD x) /
      ∫ x : ℝ, Real.exp (-(t * x ^ 2)) * ρD x) := by rfl

/-- Spectral variance estimator `v_s(t)` associated to a spectral density `ρ_D : ℝ → ℝ`. -/
def densitySpectralVar (ρD : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * ((t ^ 2 * ∫ x : ℝ, x ^ 4 * Real.exp (-(t * x ^ 2)) * ρD x) /
      (∫ x : ℝ, Real.exp (-(t * x ^ 2)) * ρD x) -
    ((t * ∫ x : ℝ, x ^ 2 * Real.exp (-(t * x ^ 2)) * ρD x) /
      (∫ x : ℝ, Real.exp (-(t * x ^ 2)) * ρD x)) ^ 2)
theorem densitySpectralVar_def : densitySpectralVar = fun ρD t ↦
    2 * ((t ^ 2 * ∫ x : ℝ, x ^ 4 * Real.exp (-(t * x ^ 2)) * ρD x) /
        (∫ x : ℝ, Real.exp (-(t * x ^ 2)) * ρD x) -
      ((t * ∫ x : ℝ, x ^ 2 * Real.exp (-(t * x ^ 2)) * ρD x) /
        (∫ x : ℝ, Real.exp (-(t * x ^ 2)) * ρD x)) ^ 2) := by rfl
@[simp] theorem densitySpectralVar_apply (ρD : ℝ → ℝ) (t : ℝ) : densitySpectralVar ρD t =
    2 * ((t ^ 2 * ∫ x : ℝ, x ^ 4 * Real.exp (-(t * x ^ 2)) * ρD x) /
        (∫ x : ℝ, Real.exp (-(t * x ^ 2)) * ρD x) -
      ((t * ∫ x : ℝ, x ^ 2 * Real.exp (-(t * x ^ 2)) * ρD x) /
        (∫ x : ℝ, Real.exp (-(t * x ^ 2)) * ρD x)) ^ 2) := by rfl

/-- Initial value theorem for scaled integrals: if `f` is integrable, `g` is bounded, each
`x ↦ f x * g (α * x)` is a.e. strongly measurable, and `g x → L` as `x → 0`, then
`∫ f(x) g(α x) dx → L ∫ f(x) dx` as `α → 0`. -/
theorem tendsto_integral_mul_comp_mul {f g : ℝ → ℝ} {L : ℝ} (hf : Integrable f volume)
    (hbound : ∃ C, ∀ x, |g x| ≤ C)
    (hmeas : ∀ α : ℝ, AEStronglyMeasurable (fun x : ℝ ↦ f x * g (α * x)) volume)
    (htend : Tendsto g (𝓝 0) (𝓝 L)) :
    Tendsto (fun α : ℝ ↦ ∫ x : ℝ, f x * g (α * x)) (𝓝 0) (𝓝 (L * ∫ x : ℝ, f x)) := by
  rcases hbound with ⟨C, hC⟩
  simpa [integral_mul_const, mul_comm L] using
    (tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ C * ‖f x‖)
      (Eventually.of_forall hmeas) (Eventually.of_forall fun α ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm C ‖f x‖, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC (α * x)) (abs_nonneg _))
      (hf.norm.const_mul C) (Eventually.of_forall fun x ↦ tendsto_const_nhds.mul
        (htend.comp (by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const x))) :
      Tendsto (fun α : ℝ ↦ ∫ x : ℝ, f x * g (α * x)) (𝓝 0) (𝓝 (∫ x : ℝ, f x * L)))

private theorem integrable_abs_rpow_mul_exp_neg_sq {q : ℝ} (hq : -1 < q) :
    Integrable (fun s : ℝ ↦ |s| ^ q * Real.exp (-(s ^ 2))) volume := by
  have hint : IntegrableOn (fun s : ℝ ↦ |s| ^ q * Real.exp (-(s ^ 2))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one hq).congr_fun
      (fun s hs ↦ by dsimp only; rw [abs_of_pos (mem_Ioi.mp hs), neg_one_mul]) measurableSet_Ioi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi,
    ← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  exact ⟨by simpa only [Function.comp_def, abs_neg, neg_sq, neg_preimage, neg_Iio, neg_zero] using
    hint, hint⟩

private theorem integral_abs_rpow_mul_exp_neg_sq {q : ℝ} (hq : -1 < q) :
    (∫ s : ℝ, |s| ^ q * Real.exp (-(s ^ 2))) = Real.Gamma ((q + 1) / 2) := by
  rw [show (fun s : ℝ ↦ |s| ^ q * Real.exp (-(s ^ 2))) = fun s ↦ |s| ^ q * Real.exp (-(|s| ^ 2))
      from funext fun s ↦ by rw [sq_abs],
    integral_comp_abs (f := fun s : ℝ ↦ s ^ q * Real.exp (-(s ^ 2))),
    show (∫ s in Ioi (0 : ℝ), s ^ q * Real.exp (-(s ^ 2))) =
      (1 / 2 : ℝ) * Real.Gamma ((q + 1) / 2) by
        simpa [Real.rpow_two] using
          integral_rpow_mul_exp_neg_rpow (p := 2) (q := q) (by norm_num) hq]
  ring

private theorem tendsto_rescaled_power_ratio {a L : ℝ} (ha : -1 < a) (hL : 0 < L)
    {ρD : ℝ → ℝ} (hmeas : Measurable ρD) (hnonneg : ∀ x, 0 ≤ ρD x)
    (hbound : ∃ C, ∀ x ≠ 0, |x| ^ (-a) * ρD x ≤ C)
    (htend : Tendsto (fun x ↦ |x| ^ (-a) * ρD x) (𝓝[≠] 0) (𝓝 L)) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ (t ^ k * ∫ x : ℝ, x ^ (2 * k) * Real.exp (-(t * x ^ 2)) * ρD x) /
          ∫ x : ℝ, Real.exp (-(t * x ^ 2)) * ρD x)
      atTop (𝓝 (Real.Gamma ((k : ℝ) + (a + 1) / 2) / Real.Gamma ((a + 1) / 2))) := by
  rcases hbound with ⟨C, hC⟩
  let g : ℝ → ℝ := fun u ↦ if u = 0 then L else |u| ^ (-a) * ρD u
  have hg_meas : Measurable g := Measurable.ite (measurableSet_singleton 0) measurable_const
    ((continuous_abs.measurable.pow_const (-a)).mul hmeas)
  have hg_bound : ∃ M, ∀ u, |g u| ≤ M := ⟨max C L, fun u ↦ by
    by_cases hu : u = 0
    · simp [g, hu, abs_of_pos hL]
    · simp only [g, ite_eq_right_iff.mpr fun h ↦ absurd h hu,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg u) _) (hnonneg u))]
      exact (hC u hu).trans (le_max_left C L)⟩
  have hg_tend : Tendsto g (𝓝 0) (𝓝 L) := by
    rw [← nhdsNE_sup_pure (0 : ℝ), tendsto_sup]
    exact ⟨htend.congr' (Eventually.mono self_mem_nhdsWithin fun u hu ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h hu).symm), by simp [Tendsto, g]⟩
  have hmom : ∀ m : ℕ, Tendsto (fun t : ℝ ↦ (Real.sqrt t) ^ (1 + a) *
        (t ^ m * ∫ x : ℝ, x ^ (2 * m) * Real.exp (-(t * x ^ 2)) * ρD x))
      atTop (𝓝 (L * Real.Gamma ((m : ℝ) + (a + 1) / 2))) := fun m ↦ by
    let f : ℝ → ℝ := fun s ↦ |s| ^ ((2 * m : ℝ) + a) * Real.exp (-(s ^ 2))
    have hq : -1 < (2 * m : ℝ) + a := by linarith [show (0 : ℝ) ≤ 2 * m by positivity]
    have hf_int := integrable_abs_rpow_mul_exp_neg_sq hq
    have hivt := (tendsto_integral_mul_comp_mul hf_int hg_bound (fun α ↦
      hf_int.aestronglyMeasurable.mul
        (hg_meas.comp (measurable_const_mul α)).aestronglyMeasurable) hg_tend).comp
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_id))
    have hval := integral_abs_rpow_mul_exp_neg_sq hq
    rw [show ((2 * m : ℝ) + a + 1) / 2 = (m : ℝ) + (a + 1) / 2 by ring] at hval
    refine hval ▸ hivt.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun t ht ↦ by
      symm; dsimp only [Function.comp_def, id_eq]; let r : ℝ := Real.sqrt t
      have hrp : 0 < r := Real.sqrt_pos.mpr ht; have hrs : r ^ 2 = t := Real.sq_sqrt ht.le
      have hcomp := Measure.integral_comp_inv_mul_left
        (fun x : ℝ ↦ t ^ m * (x ^ (2 * m) * Real.exp (-(t * x ^ 2)) * ρD x)) r
      rw [abs_of_pos hrp, smul_eq_mul] at hcomp
      rw [show r ^ (1 + a) = r ^ a * r by rw [add_comm, Real.rpow_add hrp, Real.rpow_one],
        mul_assoc, ← integral_const_mul (t ^ m), ← hcomp, ← integral_const_mul]
      refine integral_congr_ae ((ae_iff.mpr (by simp [measure_singleton]) :
          ∀ᵐ s : ℝ ∂volume, s ≠ 0).mono fun s hs ↦ ?_)
      have hus : r⁻¹ * s ≠ 0 := mul_ne_zero (inv_ne_zero hrp.ne') hs
      have htm : t ^ m * (r⁻¹ * s) ^ (2 * m) = |s| ^ (2 * m : ℝ) := by
        rw [← hrs, ← pow_mul r 2 m, ← mul_pow, mul_inv_cancel_left₀ hrp.ne', pow_mul, ← sq_abs,
          ← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
      have hra : r ^ a * |r⁻¹ * s| ^ a = |s| ^ a := by
        rw [abs_mul, abs_inv, abs_of_pos hrp, ← Real.mul_rpow hrp.le (by positivity),
          mul_inv_cancel_left₀ hrp.ne']
      dsimp only [f, g]
      rw [Real.rpow_add (abs_pos.mpr hs), ← hra, ite_eq_right_iff.mpr fun h ↦ absurd h hus,
        show t * (r⁻¹ * s) ^ 2 = s ^ 2 by rw [mul_pow, inv_pow, ← hrs]; field_simp,
        show (|s| ^ (2 * m : ℝ) * (r ^ a * |r⁻¹ * s| ^ a) * Real.exp (-(s ^ 2))) *
            (|r⁻¹ * s| ^ (-a) * ρD (r⁻¹ * s)) = |s| ^ (2 * m : ℝ) * (r ^ a *
              (|r⁻¹ * s| ^ a * |r⁻¹ * s| ^ (-a))) * Real.exp (-(s ^ 2)) * ρD (r⁻¹ * s) by ring,
        ← Real.rpow_add (abs_pos.mpr hus), add_neg_cancel, Real.rpow_zero, mul_one, ← htm]; ring)
  have h0 := hmom 0; simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, mul_zero] at h0
  have hdiv := (hmom k).div h0 (mul_pos hL (Real.Gamma_pos_of_pos (by linarith))).ne'
  rw [show L * Real.Gamma ((k : ℝ) + (a + 1) / 2) / (L * Real.Gamma ((a + 1) / 2)) =
      Real.Gamma ((k : ℝ) + (a + 1) / 2) / Real.Gamma ((a + 1) / 2) by field_simp [hL.ne']] at hdiv
  exact hdiv.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun t ht ↦
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr ht) _).ne')

/-- Low-energy limit for the spectral dimension estimator: if `ρ_D(x) ~ L |x|^a` near `0`
(`a > -1`, `L > 0`), then `d_s(t) → 1 + a` as `t → ∞`. -/
theorem tendsto_spectralDim_atTop_one_add {a L : ℝ} (ha : -1 < a) (hL : 0 < L)
    {ρD : ℝ → ℝ} (hmeas : Measurable ρD) (hnonneg : ∀ x, 0 ≤ ρD x)
    (hbound : ∃ C, ∀ x ≠ 0, |x| ^ (-a) * ρD x ≤ C)
    (htend : Tendsto (fun x ↦ |x| ^ (-a) * ρD x) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (densitySpectralDim ρD) atTop (𝓝 (1 + a)) := by
  have h1 := tendsto_rescaled_power_ratio ha hL hmeas hnonneg hbound htend 1
  simp only [Nat.cast_one, pow_one, mul_one] at h1
  have hapos : 0 < (a + 1) / 2 := by linarith
  have hlim : 2 * (Real.Gamma (1 + (a + 1) / 2) / Real.Gamma ((a + 1) / 2)) = 1 + a := by
    rw [add_comm (1 : ℝ), Real.Gamma_add_one hapos.ne']
    field_simp [(Real.Gamma_pos_of_pos hapos).ne']; ring
  simpa [densitySpectralDim_def, hlim] using h1.const_mul 2

/-- Low-energy limit for the spectral variance estimator: if `ρ_D(x) ~ L |x|^a` near `0`
(`a > -1`, `L > 0`), then `v_s(t) → 1 + a` as `t → ∞`. -/
theorem tendsto_spectralVar_atTop_one_add {a L : ℝ} (ha : -1 < a) (hL : 0 < L)
    {ρD : ℝ → ℝ} (hmeas : Measurable ρD) (hnonneg : ∀ x, 0 ≤ ρD x)
    (hbound : ∃ C, ∀ x ≠ 0, |x| ^ (-a) * ρD x ≤ C)
    (htend : Tendsto (fun x ↦ |x| ^ (-a) * ρD x) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (densitySpectralVar ρD) atTop (𝓝 (1 + a)) := by
  have h1 := tendsto_rescaled_power_ratio ha hL hmeas hnonneg hbound htend 1
  have h2 := tendsto_rescaled_power_ratio ha hL hmeas hnonneg hbound htend 2
  simp only [Nat.cast_one, pow_one, mul_one, Nat.cast_ofNat, show 2 * 2 = 4 by norm_num] at h1 h2
  have hapos : 0 < (a + 1) / 2 := by linarith
  have hg1 : Real.Gamma (1 + (a + 1) / 2) = ((a + 1) / 2) * Real.Gamma ((a + 1) / 2) := by
    rw [add_comm (1 : ℝ), Real.Gamma_add_one hapos.ne']
  have hlim : 2 * (Real.Gamma (2 + (a + 1) / 2) / Real.Gamma ((a + 1) / 2) -
      (Real.Gamma (1 + (a + 1) / 2) / Real.Gamma ((a + 1) / 2)) ^ 2) = 1 + a := by
    rw [show (2 : ℝ) + (a + 1) / 2 = ((a + 1) / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith), show (a + 1) / 2 + 1 = 1 + (a + 1) / 2 by ring, hg1]
    field_simp [(Real.Gamma_pos_of_pos hapos).ne']; ring
  simpa [densitySpectralVar_def, hlim] using (h2.sub (h1.pow 2)).const_mul 2

/-! ## Section 2: Gaussian Massless Density Normalization and Second Moment -/

private theorem integral_mul_gaussianMasslessDensity {β_sum g2 : ℝ} (hβ : 0 < β_sum)
    (hg2 : 0 < g2) (f : ℝ → ℝ) :
    (∫ x : ℝ, f x * gaussianMasslessDensity β_sum g2 x) =
      ∫ x : ℝ, f x ∂gaussianMasslessMeasure β_sum g2 := by
  rw [gaussianMasslessMeasure_apply, integral_withDensity_eq_integral_toReal_smul
    ((continuous_gaussianMasslessDensity β_sum g2).measurable.ennreal_ofReal)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianMasslessDensity_nonneg hβ hg2 x),
      mul_comm])

/-- Normalization of the Gaussian massless density (`β_sum > 0`, `g_2 > 0`): `∫ ρ_H(x) dx = 1`. -/
theorem integral_gaussianMasslessDensity_eq_one {β_sum g2 : ℝ} (hβ : 0 < β_sum) (hg2 : 0 < g2) :
    (∫ x : ℝ, gaussianMasslessDensity β_sum g2 x) = 1 := by
  let v : ℝ≥0 := ⟨β_sum / (16 * g2), by positivity⟩
  rw [show (∫ x : ℝ, gaussianMasslessDensity β_sum g2 x) =
      ∫ x : ℝ, (1 : ℝ) * gaussianMasslessDensity β_sum g2 x by simp only [one_mul],
    integral_mul_gaussianMasslessDensity hβ hg2, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, gaussianMasslessMeasure_eq_semicircleReal hβ hg2,
    (TauCeti.Probability.isProbabilityMeasure_semicircleReal 0 v).measure_univ, ENNReal.toReal_one]

/-- Second moment of the Gaussian massless density: `∫ x^2 ρ_H(x) dx = β_sum / (16 g_2)`. -/
theorem integral_sq_mul_gaussianMasslessDensity {β_sum g2 : ℝ} (hβ : 0 < β_sum) (hg2 : 0 < g2) :
    (∫ x : ℝ, x ^ 2 * gaussianMasslessDensity β_sum g2 x) = β_sum / (16 * g2) := by
  let v : ℝ≥0 := ⟨β_sum / (16 * g2), by positivity⟩
  have hvar := TauCeti.Probability.variance_id_semicircleReal 0 v
  rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hvar
  simp only [id_eq, TauCeti.Probability.integral_id_semicircleReal, sub_zero] at hvar
  rw [integral_mul_gaussianMasslessDensity hβ hg2, gaussianMasslessMeasure_eq_semicircleReal hβ hg2]
  exact hvar

/-! ## Section 3: Quartic One-Cut Moments, Catalan Formula, and Counterexample Witness -/

private theorem sqrt_sub_sq_eq_zero_of_notMem_Icc {a x : ℝ} (ha : 0 ≤ a) (hx : x ∉ Icc (-a) a) :
    Real.sqrt (a ^ 2 - x ^ 2) = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [show a ^ 2 < x ^ 2 by rcases hx with h | h <;>
    nlinarith])

private theorem integral_semicircle_subst_poly {a : ℝ} (ha : 0 ≤ a) {h : ℝ → ℝ}
    (hh : Continuous h) :
    (∫ x : ℝ, h x * Real.sqrt (a ^ 2 - x ^ 2)) =
      a ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, h (-a * Real.cos θ) * Real.sin θ ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _))]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [sqrt_sub_sq_eq_zero_of_notMem_Icc ha hx, mul_zero],
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi)
      (fun θ _ ↦ by simpa [neg_mul] using (Real.hasDerivAt_cos θ).const_mul (-a))
      (by fun_prop : Continuous fun θ : ℝ ↦ a * Real.sin θ).continuousOn
      (by fun_prop : Continuous fun x : ℝ ↦ h x * Real.sqrt (a ^ 2 - x ^ 2))
    simp only [Real.cos_zero, mul_one, Real.cos_pi, mul_neg_one, neg_neg] at hsub
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsqrt : Real.sqrt (a ^ 2 - (-a * Real.cos θ) ^ 2) = a * Real.sin θ := by
      rw [show a ^ 2 - (-a * Real.cos θ) ^ 2 = (a * Real.sin θ) ^ 2 by
        calc a ^ 2 - (-a * Real.cos θ) ^ 2 = a ^ 2 * (1 - Real.cos θ ^ 2) := by ring
          _ = (a * Real.sin θ) ^ 2 := by rw [← Real.sin_sq]; ring, Real.sqrt_sq (by positivity)]
    dsimp only [Function.comp_def]
    rw [show -(a * Real.cos θ) = -a * Real.cos θ by ring, hsqrt]; ring

private theorem integral_cos_pow_even_eq_sin_pow_even (k : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k) := by
  have hc : Continuous fun θ : ℝ ↦ Real.sin θ ^ (2 * k) := by fun_prop
  have hs1 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi)
    (fun φ : ℝ ↦ Real.sin φ ^ (2 * k)) (Real.pi / 2)
  have hs2 := intervalIntegral.integral_comp_add_right (a := -Real.pi / 2) (b := 0)
    (fun φ : ℝ ↦ Real.sin φ ^ (2 * k)) Real.pi
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k)) =
      ∫ φ in (-Real.pi / 2)..(Real.pi / 2), Real.sin φ ^ (2 * k) := by
    rw [show (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k)) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin (Real.pi / 2 - θ) ^ (2 * k) from
      intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.sin_pi_div_two_sub], hs1]; ring_nf
  have h2 : (∫ φ in (-Real.pi / 2)..(0 : ℝ), Real.sin φ ^ (2 * k)) =
      ∫ φ in (Real.pi / 2)..Real.pi, Real.sin φ ^ (2 * k) := by
    rw [show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring, zero_add] at hs2
    rw [← hs2]; exact intervalIntegral.integral_congr fun φ _ ↦ by simp [Real.sin_add_pi, pow_mul]
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-Real.pi / 2) 0) (hc.intervalIntegrable 0 (Real.pi / 2))
  have hb := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (Real.pi / 2)) (hc.intervalIntegrable (Real.pi / 2) Real.pi)
  linarith

/-- Semicircle even-moment Catalan identity (`0 ≤ a`, `n : ℕ`):
`∫ x^{2n} √(a^2 - x^2) dx = (π a^2 / 2) (a / 2)^{2n} C_n`. -/
theorem integral_pow_two_mul_sqrt_sub_sq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) * Real.sqrt (a ^ 2 - x ^ 2)) =
      (Real.pi * a ^ 2 / 2) * (a / 2) ^ (2 * n) * (catalan n : ℝ) := by
  have hsubst := integral_semicircle_subst_poly ha (h := fun x : ℝ ↦ x ^ (2 * n)) (by fun_prop)
  have htrig : (∫ θ in (0 : ℝ)..Real.pi, (-a * Real.cos θ) ^ (2 * n) * Real.sin θ ^ 2) =
      a ^ (2 * n) * ((∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * n)) -
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * (n + 1))) := by
    rw [show (∫ θ in (0 : ℝ)..Real.pi, (-a * Real.cos θ) ^ (2 * n) * Real.sin θ ^ 2) =
        a ^ (2 * n) * ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ ^ (2 * n) - Real.cos θ ^ (2 * (n + 1)))
      by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by
          rw [mul_pow, pow_mul, neg_sq, ← pow_mul, Real.sin_sq,
            show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_cos_pow_even_eq_sin_pow_even n, integral_cos_pow_even_eq_sin_pow_even (n + 1)]
  have hdiff : ∀ m : ℕ, (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * m)) -
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * (m + 1))) =
        (Real.pi / 2) * (1 / 2 : ℝ) ^ (2 * m) * (catalan m : ℝ) := by
    intro m; induction m with
    | zero => simp [catalan_zero]; ring
    | succ m ih =>
      have hrel : ∀ k : ℕ, (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * (k + 1))) =
          ((2 * (k : ℝ) + 1) / (2 * k + 2)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * k) :=
        fun k ↦ by simp only [integral_sin_pow_even, Finset.prod_range_succ]; ring
      have hLHS : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * (m + 1))) -
            (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * (m + 1 + 1))) =
          ((2 * (m : ℝ) + 1) / (2 * (m + 2))) * ((∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * m)) -
            ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * (m + 1))) := by
        rw [hrel (m + 1), hrel m]; push_cast
        field_simp [(by positivity : 2 * (m : ℝ) + 2 ≠ 0),
          (by positivity : 2 * ((m : ℝ) + 1) + 2 ≠ 0)]; ring
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have hcat : (catalan (m + 1) : ℝ) =
          (2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 2)) * (catalan m : ℝ) := by
        field_simp [hm2]
        nlinarith [show ((m : ℝ) + 2) * catalan (m + 1) = Nat.centralBinom (m + 1) from by
            exact_mod_cast succ_mul_catalan_eq_centralBinom (m + 1),
          show ((m : ℝ) + 1) * Nat.centralBinom (m + 1) =
            2 * (2 * (m : ℝ) + 1) * Nat.centralBinom m from by
              exact_mod_cast Nat.succ_mul_centralBinom_succ m,
          show ((m : ℝ) + 1) * catalan m = Nat.centralBinom m from by
            exact_mod_cast succ_mul_catalan_eq_centralBinom m]
      rw [hLHS, ih, hcat, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; field_simp [hm2]
  rw [hsubst, htrig, hdiff n]; simp only [div_eq_mul_inv, mul_pow, one_mul]; ring

/-- Sharp Catalan even-moment formula (`B ≠ 0`, `0 ≤ a`, with `24 g_4 μ_2`):
`∫ x^{2n} ρ_H(x) dx =
(a^2 / B) (a/2)^{2n} (2 g_4 a^2 C_{n+1} + (4 g_4 a^2 + 24 g_4 μ_2 + 4 g_2) C_n)`. -/
theorem quarticOneCut_even_moment_eq_catalan (B g4 g2 a : ℝ) (hB : B ≠ 0) (ha : 0 ≤ a)
    (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) * quarticOneCutDensity B g4 g2 a x) =
      (a ^ 2 / B) * (a / 2) ^ (2 * n) *
        (2 * g4 * a ^ 2 * (catalan (n + 1) : ℝ) +
          (4 * g4 * a ^ 2 + 24 * g4 * quarticOneCutSecondMoment B g4 g2 a + 4 * g2) *
            (catalan n : ℝ)) := by
  let c0 : ℝ := (2 / (B * Real.pi)) *
    (4 * g4 * a ^ 2 + 24 * g4 * quarticOneCutSecondMoment B g4 g2 a + 4 * g2)
  let c2 : ℝ := (2 / (B * Real.pi)) * (8 * g4)
  have hsplit : (fun x : ℝ ↦ x ^ (2 * n) * quarticOneCutDensity B g4 g2 a x) =
      fun x : ℝ ↦ c2 * (x ^ (2 * (n + 1)) * Real.sqrt (a ^ 2 - x ^ 2)) +
        c0 * (x ^ (2 * n) * Real.sqrt (a ^ 2 - x ^ 2)) := by
    ext x; rw [quarticOneCutDensity_apply, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    dsimp [c0, c2]; ring
  have hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ (2 * k) * Real.sqrt (a ^ 2 - x ^ 2)) :=
    fun k ↦ (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a)) fun x hx ↦
        by by_contra hn; exact hx (by dsimp only; rw [sqrt_sub_sq_eq_zero_of_notMem_Icc ha hn,
          mul_zero]))
  rw [hsplit, integral_add ((hint (n + 1)).const_mul c2) ((hint n).const_mul c0),
    integral_const_mul, integral_const_mul, integral_pow_two_mul_sqrt_sub_sq ha (n + 1),
    integral_pow_two_mul_sqrt_sub_sq ha n]
  dsimp [c0, c2]; rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
  field_simp [hB, Real.pi_pos.ne']; ring

private theorem quarticOneCutSecondMoment_eq_of_poly {B g4 g2 a : ℝ} (hB : B ≠ 0) (ha : a ≠ 0)
    (hden : B - 6 * g4 * a ^ 4 ≠ 0)
    (hpoly : 12 * g4 ^ 2 * a ^ 8 + 12 * B * g4 * a ^ 4 + 4 * B * g2 * a ^ 2 - B ^ 2 = 0) :
    quarticOneCutSecondMoment B g4 g2 a = a ^ 2 * (2 * g4 * a ^ 4 + B) / (4 * B) := by
  have hg2 : g2 = (B ^ 2 - 12 * g4 ^ 2 * a ^ 8 - 12 * B * g4 * a ^ 4) / (4 * B * a ^ 2) := by
    field_simp [hB, ha]; linarith
  rw [quarticOneCutSecondMoment_apply, hg2, div_eq_div_iff hden (mul_ne_zero (by norm_num) hB)]
  field_simp [hB, ha]; ring

/-- Normalization of the quartic massless one-cut density: `∫ ρ_H(x) dx = 1`. -/
theorem integral_quarticOneCutDensity_eq_one {B g4 g2 a : ℝ} (hB : 0 < B) (ha : 0 < a)
    (hden : B - 6 * g4 * a ^ 4 ≠ 0)
    (hpoly : 12 * g4 ^ 2 * a ^ 8 + 12 * B * g4 * a ^ 4 + 4 * B * g2 * a ^ 2 - B ^ 2 = 0) :
    (∫ x : ℝ, quarticOneCutDensity B g4 g2 a x) = 1 := by
  have h0 := quarticOneCut_even_moment_eq_catalan B g4 g2 a hB.ne' ha.le 0
  simp only [mul_zero, pow_zero, one_mul, mul_one, zero_add, catalan_one, catalan_zero,
    Nat.cast_one] at h0
  have hg2 : g2 = (B ^ 2 - 12 * g4 ^ 2 * a ^ 8 - 12 * B * g4 * a ^ 4) / (4 * B * a ^ 2) := by
    field_simp [hB.ne', ha.ne']; linarith
  rw [h0, quarticOneCutSecondMoment_eq_of_poly hB.ne' ha.ne' hden hpoly, hg2]
  field_simp [hB.ne', ha.ne']; ring

/-- Second moment of the quartic massless one-cut density equals `quarticOneCutSecondMoment`. -/
theorem integral_sq_mul_quarticOneCutDensity {B g4 g2 a : ℝ} (hB : 0 < B) (ha : 0 < a)
    (hden : B - 6 * g4 * a ^ 4 ≠ 0)
    (hpoly : 12 * g4 ^ 2 * a ^ 8 + 12 * B * g4 * a ^ 4 + 4 * B * g2 * a ^ 2 - B ^ 2 = 0) :
    (∫ x : ℝ, x ^ 2 * quarticOneCutDensity B g4 g2 a x) =
      quarticOneCutSecondMoment B g4 g2 a := by
  have h1 := quarticOneCut_even_moment_eq_catalan B g4 g2 a hB.ne' ha.le 1
  rw [mul_one, show (1 : ℕ) + 1 = 2 by rfl, catalan_two, catalan_one] at h1; push_cast at h1
  have hg2 : g2 = (B ^ 2 - 12 * g4 ^ 2 * a ^ 8 - 12 * B * g4 * a ^ 4) / (4 * B * a ^ 2) := by
    field_simp [hB.ne', ha.ne']; linarith
  rw [h1, mul_one, quarticOneCutSecondMoment_eq_of_poly hB.ne' ha.ne' hden hpoly, hg2]
  field_simp [hB.ne', ha.ne']; ring

/-- Counterexample witness for the quartic one-cut Catalan moment formula: at `B = 4`,
`g_4 = 1/3`, `g_2 = -1/12`, `a = 1`, literal `24 μ_2` gives `13/6 ≠ 1`, whereas sharp
`24 g_4 μ_2` is `1`. -/
theorem erratum_oneCut_moment_missing_g4 :
    let B : ℝ := 4; let g4 : ℝ := 1 / 3; let g2 : ℝ := -1 / 12; let a : ℝ := 1
    let μ₂ := quarticOneCutSecondMoment B g4 g2 a
    12 * g4 ^ 2 * a ^ 8 + 12 * B * g4 * a ^ 4 + 4 * B * g2 * a ^ 2 - B ^ 2 = 0 ∧
      B - 6 * g4 * a ^ 4 ≠ 0 ∧ (∀ x : ℝ, 0 ≤ quarticOneCutDensity B g4 g2 a x) ∧
      (∫ x : ℝ, quarticOneCutDensity B g4 g2 a x) = 1 ∧
      (a ^ 2 / B) * (a / 2) ^ (2 * 0) * (2 * g4 * a ^ 2 * (catalan 1 : ℝ) +
        (4 * g4 * a ^ 2 + 24 * μ₂ + 4 * g2) * (catalan 0 : ℝ)) ≠ 1 ∧
      (a ^ 2 / B) * (a / 2) ^ (2 * 0) * (2 * g4 * a ^ 2 * (catalan 1 : ℝ) +
        (4 * g4 * a ^ 2 + 24 * g4 * μ₂ + 4 * g2) * (catalan 0 : ℝ)) = 1 := by
  obtain ⟨hpoly, _, hnonneg⟩ := quartic_oneCut_nonvacuous_witness
  have hden : (4 : ℝ) - 6 * (1 / 3 : ℝ) * (1 : ℝ) ^ 4 ≠ 0 := by norm_num
  refine ⟨hpoly, hden, hnonneg,
    integral_quarticOneCutDensity_eq_one (by norm_num) (by norm_num) hden hpoly,
    by simp [quarticOneCutSecondMoment_apply, catalan_one, catalan_zero]; norm_num,
    by simp [quarticOneCutSecondMoment_apply, catalan_one, catalan_zero]; norm_num⟩


/-! ## Section 4: Quartic Two-Cut Density, Moments, and Convolution -/

/-- Outer squared endpoint `a^2 = -g_2 / (8 g_4) + √(B / (8 g_4))` in the two-cut phase. -/
def quarticTwoCutRadiusOuterSq (B g4 g2 : ℝ) : ℝ := -g2 / (8 * g4) + Real.sqrt (B / (8 * g4))

theorem quarticTwoCutRadiusOuterSq_def : quarticTwoCutRadiusOuterSq = fun B g4 g2 ↦
    -g2 / (8 * g4) + Real.sqrt (B / (8 * g4)) := by rfl

@[simp] theorem quarticTwoCutRadiusOuterSq_apply (B g4 g2 : ℝ) :
    quarticTwoCutRadiusOuterSq B g4 g2 = -g2 / (8 * g4) + Real.sqrt (B / (8 * g4)) := by rfl

/-- Inner squared endpoint `b^2 = -g_2 / (8 g_4) - √(B / (8 g_4))` in the two-cut phase. -/
def quarticTwoCutRadiusInnerSq (B g4 g2 : ℝ) : ℝ := -g2 / (8 * g4) - Real.sqrt (B / (8 * g4))

theorem quarticTwoCutRadiusInnerSq_def : quarticTwoCutRadiusInnerSq = fun B g4 g2 ↦
    -g2 / (8 * g4) - Real.sqrt (B / (8 * g4)) := by rfl

@[simp] theorem quarticTwoCutRadiusInnerSq_apply (B g4 g2 : ℝ) :
    quarticTwoCutRadiusInnerSq B g4 g2 = -g2 / (8 * g4) - Real.sqrt (B / (8 * g4)) := by rfl

/-- Equilibrium spectral density `ρ_H` in the quartic massless two-cut phase. -/
def quarticTwoCutDensity (B g4 g2 x : ℝ) : ℝ :=
  (2 / (B * Real.pi)) * 8 * g4 * |x| * Real.sqrt ((x ^ 2 - quarticTwoCutRadiusInnerSq B g4 g2) *
    (quarticTwoCutRadiusOuterSq B g4 g2 - x ^ 2))

theorem quarticTwoCutDensity_def : quarticTwoCutDensity = fun B g4 g2 x ↦
    (2 / (B * Real.pi)) * 8 * g4 * |x| * Real.sqrt ((x ^ 2 - quarticTwoCutRadiusInnerSq B g4 g2) *
      (quarticTwoCutRadiusOuterSq B g4 g2 - x ^ 2)) := by rfl

@[simp] theorem quarticTwoCutDensity_apply (B g4 g2 x : ℝ) : quarticTwoCutDensity B g4 g2 x =
    (2 / (B * Real.pi)) * 8 * g4 * |x| * Real.sqrt ((x ^ 2 - quarticTwoCutRadiusInnerSq B g4 g2) *
      (quarticTwoCutRadiusOuterSq B g4 g2 - x ^ 2)) := by rfl

theorem quarticTwoCutDensity_neg (B g4 g2 x : ℝ) :
    quarticTwoCutDensity B g4 g2 (-x) = quarticTwoCutDensity B g4 g2 x := by
  simp [quarticTwoCutDensity_apply]

theorem quarticTwoCutDensity_nonneg {B g4 : ℝ} (hB : 0 < B) (hg4 : 0 ≤ g4) (g2 x : ℝ) :
    0 ≤ quarticTwoCutDensity B g4 g2 x := by
  rw [quarticTwoCutDensity_apply]; positivity

private theorem mul_sqrt_div_eq {B g4 : ℝ} (hB : 0 ≤ B) (hg4 : 0 < g4) :
    8 * g4 * Real.sqrt (B / (8 * g4)) = Real.sqrt (8 * g4 * B) := by
  have hs : Real.sqrt (8 * g4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [Real.sqrt_div hB, Real.sqrt_mul (by positivity) B]
  nth_rw 1 [← Real.mul_self_sqrt (by positivity : 0 ≤ 8 * g4)]; field_simp [hs]

/-- Critical hypersurface characterization (`b^2 = 0 ↔ g_2 = -√(8 g_4 B)`). -/
theorem quarticTwoCutRadiusInnerSq_eq_zero_iff {B g4 : ℝ} (hB : 0 < B) (hg4 : 0 < g4)
    (g2 : ℝ) : quarticTwoCutRadiusInnerSq B g4 g2 = 0 ↔ g2 = -Real.sqrt (8 * g4 * B) := by
  rw [quarticTwoCutRadiusInnerSq_apply, sub_eq_zero,
    ← (mul_right_injective₀ (by positivity : 8 * g4 ≠ 0)).eq_iff,
    show 8 * g4 * (-g2 / (8 * g4)) = -g2 by field_simp [hg4.ne'], mul_sqrt_div_eq hB.le hg4,
    neg_eq_iff_eq_neg]

/-- Two-cut support separation (`0 < b^2 ↔ g_2 < -√(8 g_4 B)`). -/
theorem quarticTwoCutRadiusInnerSq_pos_iff {B g4 : ℝ} (hB : 0 < B) (hg4 : 0 < g4) (g2 : ℝ) :
    0 < quarticTwoCutRadiusInnerSq B g4 g2 ↔ g2 < -Real.sqrt (8 * g4 * B) := by
  rw [quarticTwoCutRadiusInnerSq_apply, sub_pos,
    ← mul_lt_mul_iff_right₀ (by positivity : 0 < 8 * g4),
    show 8 * g4 * (-g2 / (8 * g4)) = -g2 by field_simp [hg4.ne'],
    mul_sqrt_div_eq hB.le hg4, lt_neg]

private theorem quarticTwoCut_even_moment_eq_trig {B g4 g2 : ℝ} (hB : 0 < B) (hg4 : 0 < g4)
    (hg2 : g2 ≤ -Real.sqrt (8 * g4 * B)) (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) * quarticTwoCutDensity B g4 g2 x) =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        (-g2 / (8 * g4) - Real.sqrt (B / (8 * g4)) * Real.cos θ) ^ n * Real.sin θ ^ 2 := by
  let c : ℝ := -g2 / (8 * g4); let r : ℝ := Real.sqrt (B / (8 * g4))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = B / (8 * g4) := Real.sq_sqrt (by positivity)
  have hle_b2 : 0 ≤ c - r := nonneg_of_mul_nonneg_right (by
    rw [show 8 * g4 * (c - r) = -g2 - Real.sqrt (8 * g4 * B) by
      dsimp [c, r]; rw [mul_sub, mul_sqrt_div_eq hB.le hg4]; field_simp [hg4.ne']]
    linarith) (by positivity)
  let G : ℝ → ℝ := fun u ↦ u ^ n * Real.sqrt (r ^ 2 - (u - c) ^ 2)
  have heven_eq : (∫ x : ℝ, x ^ (2 * n) * quarticTwoCutDensity B g4 g2 x) =
      (2 / (B * Real.pi)) * 8 * g4 * (2 * ∫ x in Ioi (0 : ℝ), x * G (x ^ 2)) := by
    rw [show (fun x : ℝ ↦ x ^ (2 * n) * quarticTwoCutDensity B g4 g2 x) = fun x ↦
        ((2 / (B * Real.pi)) * 8 * g4) * (|x| * G (|x| ^ 2)) by
      ext x; rw [quarticTwoCutDensity_apply, quarticTwoCutRadiusInnerSq_apply,
        quarticTwoCutRadiusOuterSq_apply, sq_abs, pow_mul]; dsimp [G, c, r]
      rw [show (x ^ 2 - (-g2 / (8 * g4) - Real.sqrt (B / (8 * g4)))) *
          (-g2 / (8 * g4) + Real.sqrt (B / (8 * g4)) - x ^ 2) =
          Real.sqrt (B / (8 * g4)) ^ 2 - (x ^ 2 - -g2 / (8 * g4)) ^ 2 by ring]; ring,
      integral_const_mul, integral_comp_abs (f := fun x : ℝ ↦ x * G (x ^ 2))]
  let b : ℝ := Real.sqrt (c - r); let a : ℝ := Real.sqrt (c + r)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _; have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hb2 : b ^ 2 = c - r := Real.sq_sqrt hle_b2
  have ha2 : a ^ 2 = c + r := Real.sq_sqrt (by linarith)
  have hsq_np : ∀ y : ℝ, (y ≤ c - r ∨ c + r ≤ y) → r ^ 2 - (y - c) ^ 2 ≤ 0 := fun y hy ↦ by
    rw [show r ^ 2 - (y - c) ^ 2 = (c + r - y) * (y - (c - r)) by ring]
    rcases hy with h | h <;> nlinarith
  have hsub_x : (∫ x in Ioi (0 : ℝ), x * G (x ^ 2)) = ∫ x in Ioc b a, x * G (x ^ 2) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx ↦ lt_of_le_of_lt hb0 hx.1) fun x hx ↦ ?_
    rw [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and_or, not_lt, not_le] at hx
    dsimp [G]; rw [Real.sqrt_eq_zero_of_nonpos (hsq_np (x ^ 2) (by
      rcases hx.2 with h | h <;> [left; right] <;> nlinarith [hb0, hb2, hba, ha2, hx.1])),
      mul_zero, mul_zero]
  have hIoi_eq : (2 * ∫ x in Ioi (0 : ℝ), x * G (x ^ 2)) = ∫ u : ℝ, G u := by
    have hsubst := intervalIntegral.integral_comp_mul_deriv (a := b) (b := a)
      (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * t).continuousOn (by fun_prop : Continuous G)
    dsimp only [Function.comp_def] at hsubst
    rw [hsub_x, ← intervalIntegral.integral_of_le hba,
      show (2 * ∫ x in b..a, x * G (x ^ 2)) = ∫ x in b..a, G (x ^ 2) * (2 * x) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      hsubst, hb2, ha2, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    dsimp [G]; rw [Real.sqrt_eq_zero_of_nonpos (hsq_np u (by
      rcases hu with h | h <;> [left; right] <;> linarith)), mul_zero]
  have hshift : (∫ u : ℝ, G u) = ∫ v : ℝ, (c + v) ^ n * Real.sqrt (r ^ 2 - v ^ 2) := by
    simpa [G] using integral_sub_right_eq_self (μ := volume)
      (fun v : ℝ ↦ (c + v) ^ n * Real.sqrt (r ^ 2 - v ^ 2)) c
  rw [heven_eq, hIoi_eq, hshift,
    integral_semicircle_subst_poly hr_pos.le (h := fun v : ℝ ↦ (c + v) ^ n) (by fun_prop),
    ← mul_assoc, show (2 / (B * Real.pi)) * 8 * g4 * r ^ 2 = 2 / Real.pi by
      rw [hr_sq]; field_simp [hB.ne', hg4.ne', Real.pi_pos.ne']]
  exact congrArg ((2 / Real.pi) * ·) (intervalIntegral.integral_congr fun θ _ ↦ by
    dsimp [c, r]; ring_nf)

/-- Normalization of the quartic massless two-cut density: `∫ ρ_H(x) dx = 1`. -/
theorem integral_quarticTwoCutDensity_eq_one {B g4 g2 : ℝ} (hB : 0 < B) (hg4 : 0 < g4)
    (hg2 : g2 ≤ -Real.sqrt (8 * g4 * B)) :
    (∫ x : ℝ, quarticTwoCutDensity B g4 g2 x) = 1 := by
  have hm := quarticTwoCut_even_moment_eq_trig hB hg4 hg2 0
  simp only [mul_zero, pow_zero, one_mul] at hm
  rw [hm, show (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2) = Real.pi / 2 by simp]
  field_simp [Real.pi_pos.ne']

/-- Second moment of the quartic massless two-cut density: `∫ x^2 ρ_H(x) dx = -g_2 / (8 g_4)`. -/
theorem integral_sq_mul_quarticTwoCutDensity {B g4 g2 : ℝ} (hB : 0 < B) (hg4 : 0 < g4)
    (hg2 : g2 ≤ -Real.sqrt (8 * g4 * B)) :
    (∫ x : ℝ, x ^ 2 * quarticTwoCutDensity B g4 g2 x) = -g2 / (8 * g4) := by
  have hm := quarticTwoCut_even_moment_eq_trig hB hg4 hg2 1; simp only [mul_one, pow_one] at hm
  let c : ℝ := -g2 / (8 * g4); let r : ℝ := Real.sqrt (B / (8 * g4))
  have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 3 / 3) (Real.cos θ * Real.sin θ ^ 2) θ := fun θ _ ↦
    ((Real.hasDerivAt_sin θ).fun_pow 3).div_const 3 |>.congr_deriv (by norm_num; ring)
  have hcos : (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ ^ 2) = 0 := by
    simpa [Real.sin_zero, Real.sin_pi] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [hm, show (fun θ : ℝ ↦ (c - r * Real.cos θ) * Real.sin θ ^ 2) = fun θ ↦
        c * Real.sin θ ^ 2 - r * (Real.cos θ * Real.sin θ ^ 2) from funext fun θ ↦ by ring,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hcos, mul_zero, sub_zero,
    show (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2) = Real.pi / 2 by simp]
  dsimp [c]; field_simp [Real.pi_pos.ne']

/-- Three-term Jacobi moment recurrence for the quartic massless two-cut density. -/
theorem quarticTwoCut_moment_recurrence {B g4 g2 : ℝ} (hB : 0 < B) (hg4 : 0 < g4)
    (hg2 : g2 ≤ -Real.sqrt (8 * g4 * B)) (n : ℕ) :
    let μ : ℕ → ℝ := fun k ↦ ∫ x : ℝ, x ^ (2 * k) * quarticTwoCutDensity B g4 g2 x
    μ (n + 2) =
      -(1 / 4 : ℝ) * (((2 * (n : ℝ) + 5) / (2 * (n : ℝ) + 8)) * (g2 / g4)) * μ (n + 1) -
        (((n : ℝ) + 1) / ((n : ℝ) + 4)) * ((1 / 64 : ℝ) * (g2 ^ 2 / g4 ^ 2) -
          (1 / 8 : ℝ) * (B / g4)) * μ n := by
  intro μ; let c : ℝ := -g2 / (8 * g4); let r : ℝ := Real.sqrt (B / (8 * g4))
  have hr_sq : r ^ 2 = B / (8 * g4) := Real.sq_sqrt (by positivity)
  let w : ℝ → ℝ := fun θ ↦ c - r * Real.cos θ
  let F' : ℝ → ℝ := fun θ ↦ ((n : ℝ) + 1) * w θ ^ n * (r * Real.sin θ) * Real.sin θ ^ 3 +
    w θ ^ (n + 1) * (3 * Real.sin θ ^ 2 * Real.cos θ)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ w t ^ (n + 1) * Real.sin t ^ 3) (F' θ) θ := fun θ _ ↦ by
    have hwp := (by simpa [w, neg_mul] using ((Real.hasDerivAt_cos θ).const_mul r).const_sub c :
      HasDerivAt w (r * Real.sin θ) θ).fun_pow (n + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hwp
    exact hwp.mul (((Real.hasDerivAt_sin θ).fun_pow 3).congr_deriv (by norm_num))
  have hzero_F : (∫ θ in (0 : ℝ)..Real.pi, r * F' θ) = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous F').intervalIntegrable _ _)]
    simp [Real.sin_zero, Real.sin_pi]
  have hrel : ∀ θ : ℝ, r * F' θ = (-((n : ℝ) + 4)) * (w θ ^ (n + 2) * Real.sin θ ^ 2) +
      ((2 * (n : ℝ) + 5) * c) * (w θ ^ (n + 1) * Real.sin θ ^ 2) +
      (((n : ℝ) + 1) * (r ^ 2 - c ^ 2)) * (w θ ^ n * Real.sin θ ^ 2) := fun θ ↦ by
    have hrc : r * Real.cos θ = c - w θ := by dsimp [w]; ring
    have hrs2 : r ^ 2 * Real.sin θ ^ 2 = -(w θ) ^ 2 + 2 * c * w θ + (r ^ 2 - c ^ 2) := by
      rw [Real.sin_sq]
      calc r ^ 2 * (1 - Real.cos θ ^ 2) = r ^ 2 - (r * Real.cos θ) ^ 2 := by ring
        _ = _ := by rw [hrc]; ring
    dsimp [F']; rw [show r * (((n : ℝ) + 1) * w θ ^ n * (r * Real.sin θ) * Real.sin θ ^ 3 +
        w θ ^ (n + 1) * (3 * Real.sin θ ^ 2 * Real.cos θ)) =
      ((n : ℝ) + 1) * w θ ^ n * (r ^ 2 * Real.sin θ ^ 2) * Real.sin θ ^ 2 +
        3 * w θ ^ (n + 1) * (r * Real.cos θ) * Real.sin θ ^ 2 by ring, hrs2, hrc,
      show w θ ^ (n + 2) = w θ ^ n * w θ ^ 2 by ring,
      show w θ ^ (n + 1) = w θ ^ n * w θ by ring]; ring
  let I : ℕ → ℝ := fun k ↦ ∫ θ in (0 : ℝ)..Real.pi, w θ ^ k * Real.sin θ ^ 2
  have hI_int : ∀ k : ℕ, IntervalIntegrable (fun θ ↦ w θ ^ k * Real.sin θ ^ 2) volume 0 Real.pi :=
    fun k ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [show (fun θ : ℝ ↦ r * F' θ) = _ from funext hrel,
    intervalIntegral.integral_add (((hI_int (n + 2)).const_mul _).add
      ((hI_int (n + 1)).const_mul _)) ((hI_int n).const_mul _),
    intervalIntegral.integral_add ((hI_int (n + 2)).const_mul _) ((hI_int (n + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hzero_F
  have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
  have hn8 : 2 * (n : ℝ) + 8 ≠ 0 := by positivity
  have hμ_I : ∀ k : ℕ, μ k = (2 / Real.pi) * I k := fun k ↦
    quarticTwoCut_even_moment_eq_trig hB hg4 hg2 k
  rw [hμ_I (n + 2), hμ_I (n + 1), hμ_I n,
    show I (n + 2) = (((2 * (n : ℝ) + 5) * c) * I (n + 1) +
      ((n : ℝ) + 1) * (r ^ 2 - c ^ 2) * I n) / ((n : ℝ) + 4) by
        field_simp [hn4]; linarith [hzero_F]]
  dsimp [c]; rw [hr_sq]; field_simp [hn4, hn8, Real.pi_pos.ne', hg4.ne']; ring

/-- Binomial convolution formula for Dirac even moments under `μ × μ`. -/
theorem integral_sub_pow_prod_eq_binomial (μ : Measure ℝ) (n : ℕ)
    (hint : ∀ j ≤ 2 * n, Integrable (fun x : ℝ ↦ x ^ j) μ) :
    (∫ p : ℝ × ℝ, (p.1 - p.2) ^ (2 * n) ∂(μ.prod μ)) =
      ∑ j ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) j : ℝ) * (-1) ^ j *
          (∫ x : ℝ, x ^ (2 * n - j) ∂μ) * (∫ x : ℝ, x ^ j ∂μ) := by
  have _ : IsFiniteMeasure μ := by simpa [integrable_const_iff] using hint 0 (Nat.zero_le _)
  rw [show (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (2 * n)) = fun p ↦ ∑ j ∈ Finset.range (2 * n + 1),
        ((Nat.choose (2 * n) j : ℝ) * (-1) ^ j) * (p.1 ^ (2 * n - j) * p.2 ^ j) by
      ext p; rw [sub_eq_neg_add, add_pow (-p.2) p.1 (2 * n)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_eq_neg_one_mul, mul_pow]; ring,
    integral_finsetSum _ fun j hj ↦ ((hint (2 * n - j) (Nat.sub_le _ _)).mul_prod
      (hint j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ ↦ x ^ (2 * n - j)) (fun y : ℝ ↦ y ^ j)]
  ring

/-! ## Section 5: Second-Order Phase Transition of `μ₂` -/

/-- One-cut quadratic coupling `g_2` expressed as a function of `A = a^2`. -/
def oneCutG2OfASq (B g4 A : ℝ) : ℝ :=
  (B ^ 2 - 12 * g4 ^ 2 * A ^ 4 - 12 * B * g4 * A ^ 2) / (4 * B * A)

theorem oneCutG2OfASq_def : oneCutG2OfASq = fun B g4 A ↦
    (B ^ 2 - 12 * g4 ^ 2 * A ^ 4 - 12 * B * g4 * A ^ 2) / (4 * B * A) := by rfl

@[simp] theorem oneCutG2OfASq_apply (B g4 A : ℝ) : oneCutG2OfASq B g4 A =
    (B ^ 2 - 12 * g4 ^ 2 * A ^ 4 - 12 * B * g4 * A ^ 2) / (4 * B * A) := by rfl

/-- One-cut second moment `μ_2` expressed as a function of `A = a^2`. -/
def oneCutMu2OfASq (B g4 A : ℝ) : ℝ := A * (2 * g4 * A ^ 2 + B) / (4 * B)

theorem oneCutMu2OfASq_def :
    oneCutMu2OfASq = fun B g4 A ↦ A * (2 * g4 * A ^ 2 + B) / (4 * B) := by rfl

@[simp] theorem oneCutMu2OfASq_apply (B g4 A : ℝ) :
    oneCutMu2OfASq B g4 A = A * (2 * g4 * A ^ 2 + B) / (4 * B) := by rfl

/-- Value of `oneCutG2OfASq` at `A_crit = √(B / (2 g_4))` equals `g_{2,crit} = -√(8 g_4 B)`. -/
theorem oneCutG2OfASq_crit {B g4 : ℝ} (hB : 0 < B) (hg4 : 0 < g4) :
    oneCutG2OfASq B g4 (Real.sqrt (B / (2 * g4))) = -Real.sqrt (8 * g4 * B) := by
  let A : ℝ := Real.sqrt (B / (2 * g4))
  have hA0 : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hA2 : A ^ 2 = B / (2 * g4) := Real.sq_sqrt (by positivity)
  have hprod : A * Real.sqrt (8 * g4 * B) = 2 * B := by
    dsimp [A]; rw [← Real.sqrt_mul (by positivity),
      show (B / (2 * g4)) * (8 * g4 * B) = (2 * B) ^ 2 by field_simp [hg4.ne']; ring,
      Real.sqrt_sq (by positivity)]
  rw [oneCutG2OfASq_apply]; change (B ^ 2 - 12 * g4 ^ 2 * A ^ 4 - 12 * B * g4 * A ^ 2) /
    (4 * B * A) = -Real.sqrt (8 * g4 * B)
  rw [show A ^ 4 = (B / (2 * g4)) ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2], hA2,
    show B ^ 2 - 12 * g4 ^ 2 * (B / (2 * g4)) ^ 2 - 12 * B * g4 * (B / (2 * g4)) =
      -(4 * B * (A * Real.sqrt (8 * g4 * B))) by rw [hprod]; field_simp [hg4.ne']; ring]
  field_simp [hB.ne', hA0.ne']

/-- Value of `oneCutMu2OfASq` at `A_crit = √(B / (2 g_4))` equals `√(B / (8 g_4))`. -/
theorem oneCutMu2OfASq_crit {B g4 : ℝ} (hB : 0 < B) (hg4 : 0 < g4) :
    oneCutMu2OfASq B g4 (Real.sqrt (B / (2 * g4))) = Real.sqrt (B / (8 * g4)) := by
  let A : ℝ := Real.sqrt (B / (2 * g4))
  have hA2 : A ^ 2 = B / (2 * g4) := Real.sq_sqrt (by positivity)
  rw [oneCutMu2OfASq_apply]; change A * (2 * g4 * A ^ 2 + B) / (4 * B) = Real.sqrt (B / (8 * g4))
  rw [hA2, show A * (2 * g4 * (B / (2 * g4)) + B) / (4 * B) = A / 2 by
    field_simp [hB.ne', hg4.ne']; ring]
  dsimp [A]; rw [show B / (8 * g4) = (B / (2 * g4)) / 2 ^ 2 by ring]
  nth_rw 2 [Real.sqrt_div (by positivity)]; rw [Real.sqrt_sq (by norm_num)]

/-- Bridge between `oneCutG2OfASq` and the quartic one-cut endpoint polynomial (`a = √A`). -/
theorem oneCut_quartic_eq_of_oneCutG2OfASq {B g4 A : ℝ} (hB : B ≠ 0) (hA : 0 < A) :
    let a := Real.sqrt A
    12 * g4 ^ 2 * a ^ 8 + 12 * B * g4 * a ^ 4 + 4 * B * oneCutG2OfASq B g4 A * a ^ 2 -
      B ^ 2 = 0 := by
  intro a; have ha2 : a ^ 2 = A := Real.sq_sqrt hA.le
  rw [show a ^ 8 = A ^ 4 by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, ha2],
    show a ^ 4 = A ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ha2],
    ha2, oneCutG2OfASq_apply]
  field_simp [hB, hA.ne']; ring

/-- Bridge between `oneCutMu2OfASq` and `quarticOneCutSecondMoment` (`a = √A`). -/
theorem oneCutMu2OfASq_eq_quarticOneCutSecondMoment {B g4 A : ℝ} (hB : B ≠ 0) (hA : 0 < A)
    (hden : B - 6 * g4 * A ^ 2 ≠ 0) :
    quarticOneCutSecondMoment B g4 (oneCutG2OfASq B g4 A) (Real.sqrt A) =
      oneCutMu2OfASq B g4 A := by
  let a := Real.sqrt A; have ha2 : a ^ 2 = A := Real.sq_sqrt hA.le
  rw [quarticOneCutSecondMoment_apply, oneCutG2OfASq_apply, oneCutMu2OfASq_apply]
  change (2 * g4 * a ^ 6 + (B ^ 2 - 12 * g4 ^ 2 * A ^ 4 - 12 * B * g4 * A ^ 2) /
      (4 * B * A) * a ^ 4) / (B - 6 * g4 * a ^ 4) = A * (2 * g4 * A ^ 2 + B) / (4 * B)
  rw [show a ^ 6 = A ^ 3 by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, ha2],
    show a ^ 4 = A ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ha2],
    div_eq_div_iff hden (mul_ne_zero (by norm_num) hB)]
  field_simp [hB, hA.ne']; ring

/-- Strict derivative of `oneCutG2OfASq B g4` at `A ≠ 0` (`B ≠ 0`). -/
theorem hasStrictDerivAt_oneCutG2OfASq {B g4 A : ℝ} (hB : B ≠ 0) (hA : A ≠ 0) :
    HasStrictDerivAt (oneCutG2OfASq B g4) (-((B + 6 * g4 * A ^ 2) ^ 2 / (4 * B * A ^ 2))) A := by
  rw [show oneCutG2OfASq B g4 = fun x : ℝ ↦ (B / 4) * x⁻¹ - 3 * g4 * x - (3 * g4 ^ 2 / B) * x ^ 3
    from funext fun x ↦ by
      rw [oneCutG2OfASq_apply]; by_cases hx : x = 0 <;> [simp [hx]; (field_simp [hB, hx]; ring)]]
  refine ((((hasStrictDerivAt_inv hA).const_mul (B / 4)).sub
    ((hasStrictDerivAt_id A).const_mul (3 * g4))).sub
    ((hasStrictDerivAt_pow 3 A).const_mul (3 * g4 ^ 2 / B))).congr_deriv ?_
  norm_num; field_simp [hB, hA]; ring

/-- Strict derivative of `oneCutMu2OfASq B g4` at any `A : ℝ`. -/
theorem hasStrictDerivAt_oneCutMu2OfASq (B g4 A : ℝ) :
    HasStrictDerivAt (oneCutMu2OfASq B g4) ((B + 6 * g4 * A ^ 2) / (4 * B)) A := by
  rw [show oneCutMu2OfASq B g4 = fun x : ℝ ↦ (2 * g4 * x ^ 3 + B * x) / (4 * B) from
    funext fun x ↦ by rw [oneCutMu2OfASq_apply]; ring]
  refine ((((hasStrictDerivAt_pow 3 A).const_mul (2 * g4)).add
    ((hasStrictDerivAt_id A).const_mul B)).div_const (4 * B)).congr_deriv (by norm_num; ring)

/-- `oneCutG2OfASq B g4` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_oneCutG2OfASq {B g4 : ℝ} (hB : 0 < B) (hg4 : 0 ≤ g4) :
    StrictAntiOn (oneCutG2OfASq B g4) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (ContinuousOn.div
    ((by fun_prop :
        Continuous fun A : ℝ ↦ B ^ 2 - 12 * g4 ^ 2 * A ^ 4 - 12 * B * g4 * A ^ 2).continuousOn)
    (by fun_prop : Continuous fun A : ℝ ↦ 4 * B * A).continuousOn
    fun A hA ↦ by positivity [mem_Ioi.mp hA]) fun A hA ↦ ?_
  rw [interior_Ioi] at hA
  rw [(hasStrictDerivAt_oneCutG2OfASq hB.ne' (mem_Ioi.mp hA).ne').hasDerivAt.deriv]
  exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos (by positivity)) (by positivity [mem_Ioi.mp hA]))

/-- Parametric first-derivative ratio `d μ_2 / d g_2 = -A^2 / (B + 6 g_4 A^2)`. -/
theorem oneCut_mu2_deriv_ratio {B g4 : ℝ} (hB : 0 < B) (hg4 : 0 < g4) :
    (∀ A > 0, ((B + 6 * g4 * A ^ 2) / (4 * B)) /
        (-((B + 6 * g4 * A ^ 2) ^ 2 / (4 * B * A ^ 2))) = -(A ^ 2) / (B + 6 * g4 * A ^ 2)) ∧
      -(Real.sqrt (B / (2 * g4)) ^ 2) / (B + 6 * g4 * Real.sqrt (B / (2 * g4)) ^ 2) =
        -1 / (8 * g4) := by
  refine ⟨fun A hA ↦ by field_simp [hB.ne', hA.ne', (by positivity : B + 6 * g4 * A ^ 2 ≠ 0)], ?_⟩
  rw [Real.sq_sqrt (by positivity)]; field_simp [hB.ne', hg4.ne']; norm_num

/-- Parametric second-derivative ratio `d^2 μ_2 / d g_2^2 = 8 B^2 A^3 / (B + 6 g_4 A^2)^4`. -/
theorem oneCut_mu2_secondDeriv_ratio {B g4 : ℝ} (hB : 0 < B) (hg4 : 0 < g4) :
    (∀ A > 0, HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / (B + 6 * g4 * x ^ 2))
        (-2 * A * B / (B + 6 * g4 * A ^ 2) ^ 2) A ∧
      (-2 * A * B / (B + 6 * g4 * A ^ 2) ^ 2) /
          (-((B + 6 * g4 * A ^ 2) ^ 2 / (4 * B * A ^ 2))) =
        8 * B ^ 2 * A ^ 3 / (B + 6 * g4 * A ^ 2) ^ 4) ∧
      8 * B ^ 2 * Real.sqrt (B / (2 * g4)) ^ 3 /
          (B + 6 * g4 * Real.sqrt (B / (2 * g4)) ^ 2) ^ 4 =
        1 / (64 * Real.sqrt (2 * B * g4 ^ 3)) := by
  refine ⟨fun A hA ↦ ⟨?_, by
    field_simp [hB.ne', hA.ne', (by positivity : B + 6 * g4 * A ^ 2 ≠ 0)]; ring⟩, ?_⟩
  · have hnum : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-2 * A) A := by
      simpa using (hasDerivAt_pow 2 A).fun_neg
    have hden : HasDerivAt (fun x : ℝ ↦ B + 6 * g4 * x ^ 2) (12 * g4 * A) A :=
      (((hasDerivAt_pow 2 A).const_mul (6 * g4)).const_add B).congr_deriv (by norm_num; ring)
    exact (hnum.div hden (by positivity)).congr_deriv (by ring)
  · let A : ℝ := Real.sqrt (B / (2 * g4))
    have hA2 : A ^ 2 = B / (2 * g4) := Real.sq_sqrt (by positivity)
    have hsum : B + 6 * g4 * A ^ 2 = 4 * B := by rw [hA2]; field_simp [hg4.ne']; ring
    have hprod : A * Real.sqrt (2 * B * g4 ^ 3) = B * g4 := by
      dsimp [A]; rw [← Real.sqrt_mul (by positivity),
        show (B / (2 * g4)) * (2 * B * g4 ^ 3) = (B * g4) ^ 2 by field_simp [hg4.ne'],
        Real.sqrt_sq (by positivity)]
    have hsq_pos : 0 < Real.sqrt (2 * B * g4 ^ 3) := Real.sqrt_pos.mpr (by positivity)
    change 8 * B ^ 2 * A ^ 3 / (B + 6 * g4 * A ^ 2) ^ 4 = 1 / (64 * Real.sqrt (2 * B * g4 ^ 3))
    rw [hsum, show A ^ 3 = (B / (2 * g4)) * A by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add,
        pow_one, hA2],
      show 8 * B ^ 2 * (B / (2 * g4) * A) =
        8 * B ^ 2 * (B / (2 * g4) * (B * g4 / Real.sqrt (2 * B * g4 ^ 3))) by
          rw [← hprod]; field_simp [hsq_pos.ne']]
    field_simp [hB.ne', hg4.ne', hsq_pos.ne']; norm_num

/-- Second-order phase transition of `μ_2` across `g_{2,crit}`: `μ_2` and `∂μ_2/∂g_2` agree
from both sides, while `∂^2 μ_2 / ∂g_2^2` jumps from `0` to `1 / (64 √(2 B g_4^3))`. -/
theorem quartic_phaseTransition_secondOrder {B g4 : ℝ} (hB : 0 < B) (hg4 : 0 < g4) :
    let A_crit := Real.sqrt (B / (2 * g4))
    let g2_crit := -Real.sqrt (8 * g4 * B)
    ∃ A_inv : ℝ → ℝ,
      let μ₂ : ℝ → ℝ := fun g2 ↦
        if g2 ≤ g2_crit then ∫ x : ℝ, x ^ 2 * quarticTwoCutDensity B g4 g2 x
        else quarticOneCutSecondMoment B g4 g2 (Real.sqrt (A_inv g2))
      A_inv g2_crit = A_crit ∧
      (∀ᶠ g2 in 𝓝[>] g2_crit,
        A_inv g2 ∈ Ioo 0 A_crit ∧ oneCutG2OfASq B g4 (A_inv g2) = g2 ∧
          B - 6 * g4 * A_inv g2 ^ 2 ≠ 0) ∧
      Tendsto μ₂ (𝓝[<] g2_crit) (𝓝 (Real.sqrt (B / (8 * g4)))) ∧
      Tendsto μ₂ (𝓝[>] g2_crit) (𝓝 (Real.sqrt (B / (8 * g4)))) ∧
      Tendsto (deriv μ₂) (𝓝[<] g2_crit) (𝓝 (-1 / (8 * g4))) ∧
      Tendsto (deriv μ₂) (𝓝[>] g2_crit) (𝓝 (-1 / (8 * g4))) ∧
      Tendsto (deriv (deriv μ₂)) (𝓝[<] g2_crit) (𝓝 0) ∧
      Tendsto (deriv (deriv μ₂)) (𝓝[>] g2_crit)
        (𝓝 (1 / (64 * Real.sqrt (2 * B * g4 ^ 3)))) ∧
      (0 : ℝ) ≠ 1 / (64 * Real.sqrt (2 * B * g4 ^ 3)) := by
  intro A_crit g2_crit
  let g2' : ℝ → ℝ := fun A ↦ -((B + 6 * g4 * A ^ 2) ^ 2 / (4 * B * A ^ 2))
  have hA_pos : 0 < A_crit := Real.sqrt_pos.mpr (by positivity)
  have hg2' : ∀ A > 0, g2' A ≠ 0 := fun A hA ↦
    (neg_lt_zero.mpr (div_pos (sq_pos_of_pos (by positivity)) (by positivity))).ne
  have hs_crit := hasStrictDerivAt_oneCutG2OfASq hB.ne' hA_pos.ne' (g4 := g4)
  let hf_eq := hs_crit.hasStrictFDerivAt_equiv (hg2' A_crit hA_pos)
  let e := hf_eq.toOpenPartialHomeomorph (oneCutG2OfASq B g4)
  let A_inv : ℝ → ℝ := hs_crit.localInverse (oneCutG2OfASq B g4) (g2' A_crit) A_crit
    (hg2' A_crit hA_pos)
  have hA_inv_eq : A_inv = e.symm := hf_eq.localInverse_def
  have hcrit_img : oneCutG2OfASq B g4 A_crit = g2_crit := oneCutG2OfASq_crit hB hg4
  have hmem_tgt : g2_crit ∈ e.target := hcrit_img ▸ hf_eq.image_mem_toOpenPartialHomeomorph_target
  have hA_inv_crit : A_inv g2_crit = A_crit := hcrit_img ▸ hf_eq.localInverse_apply_image
  have hcont_at : ContinuousAt A_inv g2_crit := hA_inv_eq ▸ e.continuousAt_symm hmem_tgt
  have hden_ev : ∀ᶠ g2 in 𝓝 g2_crit, B - 6 * g4 * A_inv g2 ^ 2 ≠ 0 := by
    have hcd : B - 6 * g4 * A_crit ^ 2 ≠ 0 := by
      rw [Real.sq_sqrt (by positivity), show B - 6 * g4 * (B / (2 * g4)) = -(2 * B) by
        field_simp [hg4.ne']; ring]; linarith
    exact ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt.comp
      hcont_at).eventually_ne (by simpa [hA_inv_crit] using hcd)
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.mp
    ((e.open_target.eventually_mem hmem_tgt).and
      ((hcrit_img ▸ hs_crit.eventually_right_inverse (hg2' A_crit hA_pos)).and
        ((hcont_at.tendsto.eventually (Ioi_mem_nhds (hA_inv_crit.symm ▸ hA_pos))).and hden_ev)))
  have hderiv_inv : ∀ g2 ∈ U, HasDerivAt A_inv (g2' (A_inv g2))⁻¹ g2 := fun g2 hg2 ↦ by
    obtain ⟨htgt, _, hAp, _⟩ := hU_sub hg2
    exact HasDerivAt.of_local_left_inverse (hA_inv_eq ▸ e.continuousAt_symm htgt)
      (hasStrictDerivAt_oneCutG2OfASq hB.ne' hAp.ne').hasDerivAt (hg2' _ hAp)
      (Eventually.mono (hU_open.mem_nhds hg2) fun _ hy ↦ (hU_sub hy).2.1)
  let μ₂ : ℝ → ℝ := fun g2 ↦
    if g2 ≤ g2_crit then ∫ x : ℝ, x ^ 2 * quarticTwoCutDensity B g4 g2 x
    else quarticOneCutSecondMoment B g4 g2 (Real.sqrt (A_inv g2))
  let μ_oc : ℝ → ℝ := fun g2 ↦ oneCutMu2OfASq B g4 (A_inv g2)
  let D1 : ℝ → ℝ := fun g2 ↦ -((A_inv g2) ^ 2) / (B + 6 * g4 * (A_inv g2) ^ 2)
  let D2 : ℝ → ℝ := fun g2 ↦ 8 * B ^ 2 * (A_inv g2) ^ 3 / (B + 6 * g4 * (A_inv g2) ^ 2) ^ 4
  have hμ_oc_d1 : ∀ g2 ∈ U, HasDerivAt μ_oc (D1 g2) g2 := fun g2 hg2 ↦
    ((hasStrictDerivAt_oneCutMu2OfASq B g4 (A_inv g2)).hasDerivAt.comp g2
      (hderiv_inv g2 hg2)).congr_deriv ((oneCut_mu2_deriv_ratio hB hg4).1 _ (hU_sub hg2).2.2.1)
  have hμ_oc_d2 : ∀ g2 ∈ U, HasDerivAt (deriv μ_oc) (D2 g2) g2 := fun g2 hg2 ↦ by
    obtain ⟨hD1r, hD2r⟩ := (oneCut_mu2_secondDeriv_ratio hB hg4).1 _ (hU_sub hg2).2.2.1
    exact ((hD1r.comp g2 (hderiv_inv g2 hg2)).congr_of_eventuallyEq
      (Eventually.mono (hU_open.mem_nhds hg2) fun y hy ↦ (hμ_oc_d1 y hy).deriv)).congr_deriv hD2r
  have hev_tc : ∀ g2 ∈ Iio g2_crit, μ₂ =ᶠ[𝓝 g2] fun y : ℝ ↦ -y / (8 * g4) := fun g2 hg2 ↦
    Eventually.mono (isOpen_Iio.mem_nhds hg2) fun y (hy : y < g2_crit) ↦ by
      dsimp only [μ₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy.le h,
        integral_sq_mul_quarticTwoCutDensity hB hg4 hy.le]
  have htc_d : ∀ y ∈ Iio g2_crit, HasDerivAt μ₂ (-1 / (8 * g4)) y := fun y hy ↦
    ((by simpa using (hasDerivAt_id y).neg.div_const (8 * g4) :
      HasDerivAt (fun z : ℝ ↦ -z / (8 * g4)) (-1 / (8 * g4)) y).congr_of_eventuallyEq
      (hev_tc y hy))
  have hev_oc : ∀ g2 ∈ U ∩ Ioi g2_crit, μ₂ =ᶠ[𝓝 g2] μ_oc := fun g2 hg2 ↦
    Eventually.mono ((hU_open.inter isOpen_Ioi).mem_nhds hg2) fun y ⟨hyU, (hy_gt : g2_crit < y)⟩ ↦
      by obtain ⟨_, hinv, hAp, hden⟩ := hU_sub hyU; dsimp only [μ₂]
         rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy_gt)]
         nth_rw 1 [← hinv]; rw [oneCutMu2OfASq_eq_quarticOneCutSecondMoment hB.ne' hAp hden]
  have hmem_right : ∀ᶠ g2 in 𝓝[>] g2_crit, g2 ∈ U ∩ Ioi g2_crit :=
    ((hU_open.eventually_mem hU_mem).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hAc : Real.sqrt (B / (2 * g4)) = A_inv g2_crit := hA_inv_crit.symm
  have hden0 : B + 6 * g4 * A_inv g2_crit ^ 2 ≠ 0 := by rw [hA_inv_crit]; positivity
  refine ⟨A_inv, hA_inv_crit, hmem_right.mono fun g2 ⟨hg2U, (hg2_gt : g2_crit < g2)⟩ ↦ ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, hinv, hAp, hden⟩ := hU_sub hg2U; refine ⟨⟨hAp, ?_⟩, hinv, hden⟩; by_contra hle
    have hcmp := (strictAntiOn_oneCutG2OfASq hB hg4.le).antitoneOn hA_pos hAp (not_lt.mp hle)
    rw [hcrit_img, hinv] at hcmp; exact absurd hcmp (not_le.mpr hg2_gt)
  · have hval : -g2_crit / (8 * g4) = Real.sqrt (B / (8 * g4)) := by
      dsimp [g2_crit]; rw [neg_neg, ← mul_sqrt_div_eq hB.le hg4]; field_simp [hg4.ne']
    exact ((hval ▸ (continuous_neg.div_const (8 * g4)).continuousWithinAt.tendsto) :
        Tendsto (fun y ↦ -y / (8 * g4)) (𝓝[<] g2_crit) _).congr'
      (Eventually.mono self_mem_nhdsWithin fun g2 hg2 ↦ (hev_tc g2 hg2).eq_of_nhds.symm)
  · have htend : Tendsto μ_oc (𝓝[>] g2_crit) (𝓝 (Real.sqrt (B / (8 * g4)))) := by
      rw [← oneCutMu2OfASq_crit hB hg4, hAc]
      exact ((hasStrictDerivAt_oneCutMu2OfASq B g4 _).hasDerivAt.continuousAt.comp
        hcont_at).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.congr' (hmem_right.mono fun g2 hg2 ↦ (hev_oc g2 hg2).eq_of_nhds.symm)
  · exact tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun g2 hg2 ↦
      (htc_d g2 hg2).deriv.symm)
  · have htend : Tendsto D1 (𝓝[>] g2_crit) (𝓝 (-1 / (8 * g4))) := by
      rw [← (oneCut_mu2_deriv_ratio hB hg4).2, hAc]
      exact ((hcont_at.pow 2).neg.div (continuousAt_const.add
        (continuousAt_const.mul (hcont_at.pow 2))) hden0).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.congr' (hmem_right.mono fun g2 hg2 ↦ by
      rw [(hev_oc g2 hg2).deriv_eq, (hμ_oc_d1 g2 hg2.1).deriv])
  · exact tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun g2 hg2 ↦ by
      have hev_d1 : deriv μ₂ =ᶠ[𝓝 g2] fun _ : ℝ ↦ -1 / (8 * g4) :=
        Eventually.mono (isOpen_Iio.mem_nhds hg2) fun y hy ↦ (htc_d y hy).deriv
      rw [hev_d1.deriv_eq, deriv_const])
  · have htend : Tendsto D2 (𝓝[>] g2_crit) (𝓝 (1 / (64 * Real.sqrt (2 * B * g4 ^ 3)))) := by
      rw [← (oneCut_mu2_secondDeriv_ratio hB hg4).2, hAc]
      exact ((continuousAt_const.mul (hcont_at.pow 3)).div
        ((continuousAt_const.add (continuousAt_const.mul (hcont_at.pow 2))).pow 4)
        (pow_ne_zero 4 hden0)).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.congr' (hmem_right.mono fun g2 hg2 ↦ by
      have hev_d1 : deriv μ₂ =ᶠ[𝓝 g2] deriv μ_oc :=
        Eventually.mono ((hU_open.inter isOpen_Ioi).mem_nhds hg2) fun y hy ↦ (hev_oc y hy).deriv_eq
      rw [hev_d1.deriv_eq, (hμ_oc_d2 g2 hg2.1).deriv])
  · exact (one_div_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))).ne

end Papers.arxiv_2405_05056
