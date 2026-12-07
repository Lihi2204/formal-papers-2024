module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v2, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/


public import Papers.arxiv_2411_03145.FourierMoments

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Compactly Supported Smooth Densities and Iterated Series Approximation

Formalizes Corollary 4.4 (`\label{cor:densityC0infty}`, ll. 927–942) and Remark 4.5
(`\label{eq:gapprox}`, ll. 945–955) of Philipp J. di Dio, *"Absolutely Continuous Representing
Measures of Moment Sequences with an Emphasis on the Regularity of the Densities"*
(`arXiv:2411.03145v2`), proved under standard Lean axioms.

## Main declarations

* `density_of_contDiff_compact`, `exists_nonzero_density_of_contDiff_compact`.
* `truncMvCharFinset`, `truncMvCharSimplexFinset`,
  `tendsto_iterated_truncated_fourierMomentDensity`,
  `tendsto_iterated_truncated_fourierMomentDensity_totalDeg`,
  `gapprox_prefactor_counterexample`.

## Source correspondence (`main.tex`)

Corollary 4.4 (`\label{cor:densityC0infty}`, ll. 927–942) and Remark 4.5 (`\label{eq:gapprox}`,
ll. 945–955).

## Formalization notes

1. **Missing `(2π)^{-n}` prefactor and total-degree truncation in Remark 4.5 (`\label{eq:gapprox}`,
   `main.tex:945-955`)**:
   - **Discrepancy**: Equation `(\ref{eq:gapprox})` (`main.tex:949`) writes
     `g(x) = lim_{R → ∞} lim_{d → ∞} ∫_{[-R, R]^n} e^{-i ⟨x, z⟩} ∑_{|α| ≤ d} ... dz`,
     omitting the `(2π)^{-n}` inverse-Fourier prefactor present in `(\ref{eq:density})`
     (`main.tex:876`) and Corollary 4.4 (`main.tex:939`).
   - **Witness**: `gapprox_prefactor_counterexample` constructs `n = 1` and a smooth compactly
     supported nonnegative bump density `g ∈ C_c^∞(ℝ¹, ℝ)` with `g 0 = 1`, showing that the
     unscaled iterated limit at `x = 0` converges to `(2π : ℂ) ≠ (1 : ℂ) = (g 0 : ℂ)`.
   - **Repair**: Restoring `((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •` yields both the total-degree
     truncation theorem `tendsto_iterated_truncated_fourierMomentDensity_totalDeg` (over
     `truncMvCharSimplexFinset n d = {α | ∑ j, α j ≤ d}`) and the hypercube-truncation theorem
     `tendsto_iterated_truncated_fourierMomentDensity` (over `truncMvCharFinset n d`).
-/

public section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff FourierTransform Real

/-! ### Compactly Supported Smooth Densities and Iterated Series Approximation -/

/-- **Corollary 4.4 (`cor:densityC0infty`)**: if `g : EuclideanSpace ℝ (Fin n) → ℝ` is smooth and
compactly supported with moments `s α := ∫ x, (∏ j, x j ^ α j) * g x`, then the moment
characteristic series `mvCharSeriesReal (ofRealSeq s)` is entire and Lebesgue-integrable on `ℝⁿ`,
and `g x = fourierMomentDensityReal s x` holds for every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem density_of_contDiff_compact {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_diff : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) :
    let s : (Fin n → ℕ) → ℝ := fun α ↦ ∫ x, (∏ j, x j ^ α j) * g x
    IsEntireMvCharSeries (ofRealSeq s) ∧
      Integrable (mvCharSeriesReal (ofRealSeq s)) volume ∧
      ∀ x : EuclideanSpace ℝ (Fin n), g x = fourierMomentDensityReal s x := by
  classical
  intro s
  let gc : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (g x : ℂ)
  have hgc_supp : HasCompactSupport gc := hg_supp.comp_left Complex.ofReal_zero
  have hgc_diff : ContDiff ℝ (⊤ : ℕ∞) gc := Complex.ofRealCLM.contDiff.comp hg_diff
  let φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ := hgc_supp.toSchwartzMap hgc_diff
  have hφ_apply (x : EuclideanSpace ℝ (Fin n)) : φ x = (g x : ℂ) := rfl
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hg_zero_ball {x : EuclideanSpace ℝ (Fin n)} (hx : R < ‖x‖) : g x = 0 := by
    by_contra hgx
    have hmem : x ∈ tsupport g := subset_tsupport g hgx
    have hnorm := mem_closedBall_zero_iff.mp (hR hmem)
    linarith
  have hg_mom (α : Fin n → ℕ) :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ j, x j ^ α j) * g x) volume := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ j, x j ^ α j) * g x) := by
      have (j : Fin n) := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
      fun_prop
    exact hcont.integrable_of_hasCompactSupport hg_supp.mul_left
  have hdom (z : EuclideanSpace ℝ (Fin n)) :
      Integrable (fun x ↦ Real.exp (∑ j : Fin n, |z j| * |x j|) * ‖gc x‖) volume := by
    have hcont : Continuous
        (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (∑ j : Fin n, |z j| * |x j|) * ‖gc x‖) := by
      have (j : Fin n) := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
      have hgc_c : Continuous gc := Complex.continuous_ofReal.comp hg_diff.continuous
      fun_prop
    exact hcont.integrable_of_hasCompactSupport hgc_supp.norm.mul_left
  have hs_c (α : Fin n → ℕ) :
      (∫ x, ((∏ j, x j ^ α j : ℝ) : ℂ) * gc x) = ofRealSeq s α := by
    rw [show (fun x ↦ ((∏ j, x j ^ α j : ℝ) : ℂ) * gc x) =
        fun x ↦ (((∏ j, x j ^ α j) * g x : ℝ) : ℂ) by ext x; simp [gc],
      integral_complex_ofReal, ofRealSeq_apply]
  have hfour (z : EuclideanSpace ℝ (Fin n)) :
      (∫ x, Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * gc x) =
        mvCharSeriesReal (ofRealSeq s) z := by
    refine fourier_integral_eq_mvCharSeriesReal_of_exp_dom ?_ hs_c (hdom z)
    intro α
    exact (Complex.ofRealCLM.integrable_comp (hg_mom α)).congr (.of_forall fun x ↦ by simp [gc])
  have hpow_le (x : EuclideanSpace ℝ (Fin n)) (α : Fin n → ℕ) :
      |∏ j, x j ^ α j| ≤ (max R 1) ^ (∑ j : Fin n, α j) ∨ g x = 0 := by
    by_cases hx : ‖x‖ ≤ R
    · left; rw [Finset.abs_prod]; simp_rw [abs_pow]
      calc ∏ j : Fin n, |x j| ^ α j
          ≤ ∏ j : Fin n, (max R 1) ^ α j := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _)
              ((PiLp.norm_apply_le x j).trans (hx.trans (le_max_left R 1))) _
        _ = (max R 1) ^ (∑ j : Fin n, α j) := by rw [Finset.prod_pow_eq_pow_sum]
    · right; exact hg_zero_ball (lt_of_not_ge hx)
  have hs_bound (α : Fin n → ℕ) :
      ‖ofRealSeq s α‖ ≤ (max R 1) ^ (∑ j : Fin n, α j) * ∫ x, |g x| := by
    rw [ofRealSeq_apply, Complex.norm_real]
    refine (norm_integral_le_integral_norm (fun x ↦ (∏ j, x j ^ α j) * g x)).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hg_mom α).norm
      (((hg_mom 0).norm.const_mul ((max R 1) ^ (∑ j : Fin n, α j))).congr
        (.of_forall fun x ↦ by simp)) fun x ↦ ?_
    rcases hpow_le x α with hx | hgx
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    · simp [hgx]
  have hs_entire : IsEntireMvCharSeries (ofRealSeq s) := by
    rw [isEntireMvCharSeries_iff]; intro z
    let f1d : Fin n → ℕ → ℝ :=
      fun j m ↦ (max R 1 * ‖z j‖) ^ m / (m.factorial : ℝ)
    have hf1d (j : Fin n) : Summable (f1d j) := Real.summable_pow_div_factorial _
    have hdom_sum : Summable (fun α : Fin n → ℕ ↦ (∫ x, |g x|) * ∏ j : Fin n, f1d j (α j)) :=
      ((TauCeti.summable_norm_prod_of_summable_norm fun j ↦
        (hf1d j).congr fun m ↦ (Real.norm_of_nonneg (by positivity)).symm).congr fun α ↦
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)).mul_left _
    refine Summable.of_norm (hdom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun α ↦ ?_)
    rw [mvCharSeriesTerm_apply, norm_mul, norm_div, norm_mul, Complex.norm_pow, Complex.norm_I,
      one_pow, one_mul, norm_prod, norm_prod]
    simp_rw [Complex.norm_natCast, norm_pow]
    have hprod_z : (∏ j : Fin n, ‖z j‖ ^ α j) * (max R 1) ^ (∑ j, α j) =
        ∏ j : Fin n, (max R 1 * ‖z j‖) ^ α j := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [mul_pow, mul_comm]
    calc ‖ofRealSeq s α‖ / (∏ j, ((α j).factorial : ℝ)) * ∏ j, ‖z j‖ ^ α j
        ≤ ((max R 1) ^ (∑ j, α j) * ∫ x, |g x|) / (∏ j, ((α j).factorial : ℝ)) *
            ∏ j, ‖z j‖ ^ α j := by gcongr; exact hs_bound α
      _ = (∫ x, |g x|) * ∏ j : Fin n, f1d j (α j) := by
          dsimp [f1d]; rw [Finset.prod_div_distrib, ← hprod_z]; ring
  have hf_eq (z : EuclideanSpace ℝ (Fin n)) :
      mvCharSeriesReal (ofRealSeq s) z = 𝓕⁻ (φ : EuclideanSpace ℝ (Fin n) → ℂ)
        ((2 * Real.pi)⁻¹ • z) := by
    rw [← hfour z, Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    rw [hφ_apply, smul_eq_mul, real_inner_smul_right]; congr 2; push_cast
    field_simp [Real.pi_ne_zero]
  have hf_int : Integrable (mvCharSeriesReal (ofRealSeq s)) volume := by
    have hfourInv : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
        𝓕⁻ (φ : EuclideanSpace ℝ (Fin n) → ℂ) w) volume := by
      simpa only [← SchwartzMap.fourierInv_coe] using (𝓕⁻ φ).integrable
    have hcomp := hfourInv.comp_smul (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))
    exact hcomp.congr (.of_forall fun z ↦ (hf_eq z).symm)
  have hg_eq (x : EuclideanSpace ℝ (Fin n)) : g x = fourierMomentDensityReal s x := by
    have hinv_sch : (𝓕 (𝓕⁻ φ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) = φ :=
      FourierInvPair.fourier_fourierInv_eq φ
    have hinv := congrArg (fun ψ : SchwartzMap _ ℂ ↦ ψ x) hinv_sch
    have hfour_eq : (𝓕 ((𝓕⁻ φ : SchwartzMap _ ℂ) : EuclideanSpace ℝ (Fin n) → ℂ)) x =
        (g x : ℂ) := by
      rw [← SchwartzMap.fourier_coe, hinv, hφ_apply]
    have hdens : fourierMomentDensity (ofRealSeq s) x =
        𝓕 ((𝓕⁻ φ : SchwartzMap _ ℂ) : EuclideanSpace ℝ (Fin n) → ℂ) x := by
      rw [fourierMomentDensity_eq_fourier_comp_smul]
      refine integral_congr_ae (.of_forall fun v ↦ ?_); dsimp only
      rw [hf_eq, smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
        one_smul, SchwartzMap.fourierInv_coe]
    have hre := congrArg Complex.re (hdens.trans hfour_eq)
    rw [← fourierMomentDensityReal_apply, Complex.ofReal_re] at hre
    exact hre.symm
  exact ⟨hs_entire, hf_int, hg_eq⟩

/-- Non-vacuity witness for Corollary 4.4 (`cor:densityC0infty`): a smooth compactly supported
radial bump function `g : EuclideanSpace ℝ (Fin 1) → ℝ` with `g ≠ 0` and `g 0 = 1` satisfies all
hypotheses and conclusions of `density_of_contDiff_compact`. -/
theorem exists_nonzero_density_of_contDiff_compact :
    ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ g ≠ 0 ∧ g 0 = 1 ∧
        let s : (Fin 1 → ℕ) → ℝ := fun α ↦ ∫ x, (∏ j, x j ^ α j) * g x
        IsEntireMvCharSeries (ofRealSeq s) ∧
          Integrable (mvCharSeriesReal (ofRealSeq s)) volume ∧
          ∀ x : EuclideanSpace ℝ (Fin 1), g x = fourierMomentDensityReal s x := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb0 : (b : EuclideanSpace ℝ (Fin 1) → ℝ) 0 = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun h ↦ by simp [h] at hb0, hb0,
    density_of_contDiff_compact b.contDiff b.hasCompactSupport⟩

/-- Multi-index hypercube finset `[0, d]^n` (`{α : Fin n → ℕ | ∀ j, α j ≤ d}`), used to exhaust
the multivariate characteristic power series in `Remark 4.5` (`eq:gapprox`). -/
def truncMvCharFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)

/-- Definitional unfolding of `Papers.arxiv_2411_03145.truncMvCharFinset`. -/
theorem truncMvCharFinset_def (n d : ℕ) :
    truncMvCharFinset n d = Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1) := by rfl

@[simp, grind =]
theorem mem_truncMvCharFinset_iff {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ truncMvCharFinset n d ↔ ∀ j : Fin n, α j ≤ d := by
  simp [truncMvCharFinset, Fintype.mem_piFinset]

/-- Total-degree multi-index simplex finset `{α : Fin n → ℕ | |α| ≤ d}` (`|α| = ∑ j, α j`),
matching the truncation condition `|\alpha| ≤ d` in Remark 4.5 (`eq:gapprox`). -/
def truncMvCharSimplexFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  (truncMvCharFinset n d).filter fun α ↦ ∑ j : Fin n, α j ≤ d

/-- Definitional unfolding of `Papers.arxiv_2411_03145.truncMvCharSimplexFinset`. -/
theorem truncMvCharSimplexFinset_def (n d : ℕ) :
    truncMvCharSimplexFinset n d =
      (truncMvCharFinset n d).filter fun α ↦ ∑ j : Fin n, α j ≤ d := by rfl

@[simp, grind =]
theorem mem_truncMvCharSimplexFinset_iff {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ truncMvCharSimplexFinset n d ↔ ∑ j : Fin n, α j ≤ d := by
  rw [truncMvCharSimplexFinset_def, Finset.mem_filter, mem_truncMvCharFinset_iff,
    and_iff_right_iff_imp]
  intro h j
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans h

private lemma tendsto_truncMvCharFinset (n : ℕ) :
    Tendsto (truncMvCharFinset n) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨B.sup fun α ↦ Finset.univ.sup α, fun d hd α hα ↦ mem_truncMvCharFinset_iff.mpr
    fun j ↦ (Finset.le_sup (f := fun j ↦ α j) (Finset.mem_univ j)).trans
      ((Finset.le_sup (f := fun α ↦ Finset.univ.sup α) hα).trans hd)⟩

private lemma tendsto_truncMvCharSimplexFinset (n : ℕ) :
    Tendsto (truncMvCharSimplexFinset n) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨B.sup fun α ↦ ∑ j : Fin n, α j, fun d hd α hα ↦
    mem_truncMvCharSimplexFinset_iff.mpr
      ((Finset.le_sup (f := fun α ↦ ∑ j : Fin n, α j) hα).trans hd)⟩

private lemma tendsto_iterated_truncated_fourierMomentDensity_of_tendsto {n : ℕ}
    {s : (Fin n → ℕ) → ℝ} (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hf : Integrable (mvCharSeriesReal (ofRealSeq s)) volume) (x : EuclideanSpace ℝ (Fin n))
    (trunc : ℕ → Finset (Fin n → ℕ)) (htrunc : Tendsto trunc atTop atTop) :
    (∀ R : ℝ, Tendsto (fun d : ℕ ↦ ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •
        ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          ∑ α ∈ trunc d,
            mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α)
      atTop (𝓝 (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •
        ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          mvCharSeriesReal (ofRealSeq s) z))) ∧
    Tendsto (fun R : ℝ ↦ ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •
        ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          mvCharSeriesReal (ofRealSeq s) z)
      atTop (𝓝 (fourierMomentDensityReal s x : ℂ)) := by
  classical
  refine ⟨fun R ↦ ?_, ?_⟩
  · let w : Fin n → ℂ := fun _ ↦ ((max R 0 : ℝ) : ℂ)
    let M : ℝ := ∑' α : Fin n → ℕ, ‖mvCharSeriesTerm (ofRealSeq s) w α‖
    have hw_sum : Summable (fun α : Fin n → ℕ ↦ ‖mvCharSeriesTerm (ofRealSeq s) w α‖) :=
      summable_norm_mvCharSeriesTerm hs w
    let F : ℕ → EuclideanSpace ℝ (Fin n) → ℂ := fun d z ↦
      Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
        ∑ α ∈ trunc d, mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α
    have hμ_fin : IsFiniteMeasure (volume.restrict (centeredBox (n := n) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_centeredBox R).measure_lt_top⟩
    have hF_meas (d : ℕ) :
        AEStronglyMeasurable (F d) (volume.restrict (centeredBox (n := n) R)) := by
      have hc_exp : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-Complex.I * (inner ℝ x z : ℂ))) := by
        have := (continuous_const.inner continuous_id : Continuous fun z ↦ inner ℝ x z)
        fun_prop
      have hc_sum : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
          ∑ α ∈ trunc d, mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α) := by
        have hterm (α : Fin n → ℕ) : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
            mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α) := by
          have hcoord (j : Fin n) : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
              euclideanToComplexVec z j) :=
            (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)).congr
              fun z ↦ (euclideanToComplexVec_apply z j).symm
          rw [show (fun z ↦ mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α) =
              fun z ↦ (Complex.I ^ (∑ j, α j) * ofRealSeq s α / ∏ j, ((α j).factorial : ℂ)) *
                ∏ j, (euclideanToComplexVec z j) ^ α j from
            funext fun z ↦ mvCharSeriesTerm_apply _ _ α]
          fun_prop
        fun_prop
      exact (hc_exp.mul hc_sum).aestronglyMeasurable
    have hF_bound (d : ℕ) : ∀ᵐ z ∂(volume.restrict (centeredBox (n := n) R)), ‖F d z‖ ≤ M := by
      refine (ae_restrict_iff' (isCompact_centeredBox R).measurableSet).mpr
        (.of_forall fun z hz ↦ ?_)
      have hexp_norm : ‖Complex.exp (-Complex.I * (inner ℝ x z : ℂ))‖ = 1 := by
        rw [show -Complex.I * (inner ℝ x z : ℂ) = ((-inner ℝ x z : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [show ‖F d z‖ = ‖Complex.exp (-Complex.I * (inner ℝ x z : ℂ))‖ *
          ‖∑ α ∈ trunc d,
            mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α‖ from norm_mul _ _,
        hexp_norm, one_mul]
      refine (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun α _ ↦ ?_).trans (hw_sum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
      rw [mvCharSeriesTerm_apply, mvCharSeriesTerm_apply, norm_mul, norm_mul, norm_prod, norm_prod]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_)
        (norm_nonneg _)
      rw [norm_pow, norm_pow]; gcongr
      rw [euclideanToComplexVec_apply, Complex.norm_real, Real.norm_eq_abs]
      dsimp [w]; rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right R 0)]
      exact ((mem_centeredBox_iff.mp hz) j).trans (le_max_left R 0)
    have hF_lim : ∀ᵐ z ∂(volume.restrict (centeredBox (n := n) R)),
        Tendsto (fun d : ℕ ↦ F d z) atTop
          (𝓝 (Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
            mvCharSeriesReal (ofRealSeq s) z)) := by
      refine .of_forall fun z ↦ Tendsto.const_mul _ ?_
      rw [mvCharSeriesReal_apply, mvCharSeries_apply]
      have hhas : Tendsto (fun d : Finset (Fin n → ℕ) ↦
          ∑ α ∈ d, mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α) atTop
          (𝓝 (∑' α : Fin n → ℕ, mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α)) :=
        (isEntireMvCharSeries_iff.mp hs (euclideanToComplexVec z)).hasSum
      exact hhas.comp htrunc
    exact (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (.of_forall hF_meas) (.of_forall hF_bound) (integrable_const M) hF_lim).const_smul _
  · rw [← fourierMomentDensity_ofRealSeq_eq_re hs x, fourierMomentDensity_apply]
    refine Tendsto.const_smul ?_ _
    let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖mvCharSeriesReal (ofRealSeq s) z‖
    have hbox_int (R : ℝ) : AEStronglyMeasurable (fun z ↦ (centeredBox (n := n) R).indicator
        (fun z ↦ Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          mvCharSeriesReal (ofRealSeq s) z) z) volume := by
      have hc : Continuous (fun z ↦ Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          mvCharSeriesReal (ofRealSeq s) z) := by
        have := (continuous_const.inner continuous_id : Continuous fun z ↦ inner ℝ x z)
        exact (by fun_prop : Continuous fun z ↦ Complex.exp (-Complex.I * (inner ℝ x z : ℂ))).mul
          (continuous_mvCharSeriesReal hs)
      exact hc.aestronglyMeasurable.indicator (isCompact_centeredBox R).measurableSet
    have hbox_bound (R : ℝ) : ∀ᵐ z ∂volume,
        ‖(centeredBox (n := n) R).indicator (fun z ↦ Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          mvCharSeriesReal (ofRealSeq s) z) z‖ ≤ bound z := by
      refine .of_forall fun z ↦ (norm_indicator_le_norm_self _ _).trans_eq ?_
      rw [norm_mul, show -Complex.I * (inner ℝ x z : ℂ) = ((-inner ℝ x z : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hbox_lim : ∀ᵐ z ∂volume, Tendsto (fun R : ℝ ↦ (centeredBox (n := n) R).indicator
        (fun z ↦ Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          mvCharSeriesReal (ofRealSeq s) z) z) atTop
        (𝓝 (Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          mvCharSeriesReal (ofRealSeq s) z)) := by
      refine .of_forall fun z ↦ tendsto_const_nhds.congr' ?_
      let Mz : ℝ := ∑ j : Fin n, |z j|
      filter_upwards [Filter.eventually_ge_atTop Mz] with R hR
      rw [Set.indicator_of_mem (mem_centeredBox_iff.mpr fun j ↦
        (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans hR)]
    have hdom := tendsto_integral_filter_of_dominated_convergence bound
      (.of_forall hbox_int) (.of_forall hbox_bound) hf.norm hbox_lim
    refine hdom.congr fun R ↦ ?_
    exact integral_indicator (isCompact_centeredBox R).measurableSet

/-- **Repaired Remark 4.5 (`eq:gapprox`) over hypercube truncations `|α|_∞ ≤ d` with `(2π)^{-n}`
prefactor**: under `IsEntireMvCharSeries (ofRealSeq s)` and
`Integrable (mvCharSeriesReal (ofRealSeq s)) volume`, for every `x : EuclideanSpace ℝ (Fin n)`:
1. For each box radius `R`, the truncated polynomial integrals
   `(2π)^{-n} ∫_{[-R, R]^n} exp(-i ⟪x, z⟫) ∑_{|α|_∞ ≤ d} mvCharSeriesTerm ...` converge as
   `d → ∞` to `(2π)^{-n} ∫_{[-R, R]^n} exp(-i ⟪x, z⟫) mvCharSeriesReal (ofRealSeq s) z dz`.
2. As `R → ∞`, those box integrals converge to `fourierMomentDensityReal s x`. -/
theorem tendsto_iterated_truncated_fourierMomentDensity {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hf : Integrable (mvCharSeriesReal (ofRealSeq s)) volume) (x : EuclideanSpace ℝ (Fin n)) :
    (∀ R : ℝ, Tendsto (fun d : ℕ ↦ ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •
        ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          ∑ α ∈ truncMvCharFinset n d,
            mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α)
      atTop (𝓝 (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •
        ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          mvCharSeriesReal (ofRealSeq s) z))) ∧
    Tendsto (fun R : ℝ ↦ ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •
        ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          mvCharSeriesReal (ofRealSeq s) z)
      atTop (𝓝 (fourierMomentDensityReal s x : ℂ)) :=
  tendsto_iterated_truncated_fourierMomentDensity_of_tendsto hs hf x
    (truncMvCharFinset n) (tendsto_truncMvCharFinset n)

/-- **Repaired Remark 4.5 (`eq:gapprox`) over total-degree truncations `|α| ≤ d` with `(2π)^{-n}`
prefactor**: under `IsEntireMvCharSeries (ofRealSeq s)` and
`Integrable (mvCharSeriesReal (ofRealSeq s)) volume`, for every `x : EuclideanSpace ℝ (Fin n)`:
1. For each box radius `R`, the truncated polynomial integrals
   `(2π)^{-n} ∫_{[-R, R]^n} exp(-i ⟪x, z⟫) ∑_{|α| ≤ d} mvCharSeriesTerm ...` converge as `d → ∞`
   to `(2π)^{-n} ∫_{[-R, R]^n} exp(-i ⟪x, z⟫) mvCharSeriesReal (ofRealSeq s) z dz`.
2. As `R → ∞`, those box integrals converge to `fourierMomentDensityReal s x`. -/
theorem tendsto_iterated_truncated_fourierMomentDensity_totalDeg {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hf : Integrable (mvCharSeriesReal (ofRealSeq s)) volume) (x : EuclideanSpace ℝ (Fin n)) :
    (∀ R : ℝ, Tendsto (fun d : ℕ ↦ ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •
        ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          ∑ α ∈ truncMvCharSimplexFinset n d,
            mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α)
      atTop (𝓝 (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •
        ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          mvCharSeriesReal (ofRealSeq s) z))) ∧
    Tendsto (fun R : ℝ ↦ ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •
        ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
          mvCharSeriesReal (ofRealSeq s) z)
      atTop (𝓝 (fourierMomentDensityReal s x : ℂ)) :=
  tendsto_iterated_truncated_fourierMomentDensity_of_tendsto hs hf x
    (truncMvCharSimplexFinset n) (tendsto_truncMvCharSimplexFinset n)

/-- Counterexample to the literal unscaled formula `(\ref{eq:gapprox})` in Remark 4.5
(`main.tex:949`): for `n = 1`, a smooth compactly supported nonnegative bump density
`g : EuclideanSpace ℝ (Fin 1) → ℝ` with `g 0 = 1` and moment sequence
`s α = ∫ y, (∏ j, y j ^ α j) * g y` satisfies all hypotheses of Corollary 4.4 and Theorem 4.1,
yet at `x = 0` the unscaled iterated limit `lim_{R → ∞} lim_{d → ∞} ∫_{[-R, R]^1} ...` converges
to `(2π : ℂ) ≠ (1 : ℂ) = (g 0 : ℂ)` (missing the `(2π)^{-n}` prefactor). -/
theorem gapprox_prefactor_counterexample :
    ∃ (s : (Fin 1 → ℕ) → ℝ) (g : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ (⊤ : ℕ∞) g ∧
        HasCompactSupport g ∧
        (∀ y : EuclideanSpace ℝ (Fin 1), 0 ≤ g y) ∧
        (∀ α : Fin 1 → ℕ, s α = ∫ y : EuclideanSpace ℝ (Fin 1), (∏ j, y j ^ α j) * g y) ∧
        IsEntireMvCharSeries (ofRealSeq s) ∧
        Integrable (mvCharSeriesReal (ofRealSeq s)) volume ∧
        (∀ y : EuclideanSpace ℝ (Fin 1), g y = fourierMomentDensityReal s y) ∧
        (∀ R : ℝ, Tendsto (fun d : ℕ ↦
            ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
              ∑ α ∈ truncMvCharSimplexFinset 1 d,
                mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α)
          atTop (𝓝 (∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
            mvCharSeriesReal (ofRealSeq s) z))) ∧
        ∃ L : ℂ,
          Tendsto (fun R : ℝ ↦
              ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
                mvCharSeriesReal (ofRealSeq s) z)
            atTop (𝓝 L) ∧
          L ≠ (g x : ℂ) ∧
          L ≠ (fourierMomentDensityReal s x : ℂ) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := b
  let s : (Fin 1 → ℕ) → ℝ := fun α ↦ ∫ y : EuclideanSpace ℝ (Fin 1), (∏ j, y j ^ α j) * g y
  let x : EuclideanSpace ℝ (Fin 1) := 0
  obtain ⟨hs, hf, hg_eq⟩ := density_of_contDiff_compact b.contDiff b.hasCompactSupport
  obtain ⟨h_inner, h_outer⟩ := tendsto_iterated_truncated_fourierMomentDensity_totalDeg hs hf x
  have hscale (w : ℂ) :
      ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(1 : ℝ)) : ℝ) • w) = w := by
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, Real.rpow_neg_one,
      mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.ofReal_one, one_mul]
  have h_inner_unscaled (R : ℝ) : Tendsto (fun d : ℕ ↦
      ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
        ∑ α ∈ truncMvCharSimplexFinset 1 d,
          mvCharSeriesTerm (ofRealSeq s) (euclideanToComplexVec z) α)
      atTop (𝓝 (∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
        mvCharSeriesReal (ofRealSeq s) z)) := by
    simpa only [Nat.cast_one, hscale] using (h_inner R).const_mul ((2 * Real.pi : ℝ) : ℂ)
  have h_outer_unscaled : Tendsto (fun R : ℝ ↦
      ∫ z in centeredBox R, Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) *
        mvCharSeriesReal (ofRealSeq s) z)
      atTop (𝓝 (((2 * Real.pi : ℝ) : ℂ) * (fourierMomentDensityReal s x : ℂ))) := by
    simpa only [Nat.cast_one, hscale] using h_outer.const_mul ((2 * Real.pi : ℝ) : ℂ)
  have hgx : g x = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hdensx : fourierMomentDensityReal s x = 1 := (hg_eq x).symm.trans hgx
  have hne : ((2 * Real.pi : ℝ) : ℂ) * (fourierMomentDensityReal s x : ℂ) ≠ (1 : ℂ) := by
    rw [hdensx, Complex.ofReal_one, mul_one]
    intro h
    have hpi := Complex.ofReal_injective h
    linarith [Real.two_le_pi]
  exact ⟨s, g, x, b.contDiff, b.hasCompactSupport, fun _ ↦ b.nonneg, fun _ ↦ rfl, hs, hf, hg_eq,
    h_inner_unscaled, _, h_outer_unscaled, by simpa only [hgx, Complex.ofReal_one] using hne,
    by simpa only [hdensx, Complex.ofReal_one] using hne⟩

end Papers.arxiv_2411_03145
