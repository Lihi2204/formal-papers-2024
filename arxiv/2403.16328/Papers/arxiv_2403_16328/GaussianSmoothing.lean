module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Gaussian Smoothing and Compact-Support Characteristic Convergence

This module establishes the Gaussian smoothing and Fourier-inversion step for the
uniform-over-dimension Lévy continuity theorem (`\label{levy}` from `arXiv:2403.16328`) on
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2403_16328.tendsto_compactSupport_of_tendsto_sup_norm_charFun`: on
  `EuclideanSpace ℝ (Fin d)`, pointwise-in-`t` uniform-over-`ι` convergence of characteristic
  functions implies uniform-over-`ι` convergence of integrals of compactly supported continuous
  functions (without any tightness hypothesis on `ν` or countability assumption on `ι`, under
  standard Lean axioms).

## Source correspondence

Formalizes the Gaussian convolution and Fourier-inversion step in Theorem from
`arXiv:2403.16328`.

## Formalization Notes

None for this step (the compact-support convergence holds without uniform tightness).
-/

public section

open MeasureTheory Filter Set Metric
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2403_16328

/-! ### Helper lemmas for real suprema and characteristic functions -/

private lemma iSup_nonneg_of_nonneg {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i, f i := by
  by_cases hι : Nonempty ι
  · by_cases hb : BddAbove (range f)
    · exact (hf hι.some).trans (le_ciSup hb hι.some)
    · rw [Real.iSup_of_not_bddAbove hb]
  · rw [not_nonempty_iff] at hι
    simp

private lemma iSup_lt_of_forall_le {ι : Type*} {f : ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∃ c < ε, ∀ i, f i ≤ c) : ⨆ i, f i < ε := by
  obtain ⟨c, hc, hle⟩ := h
  by_cases hι : Nonempty ι
  · exact (ciSup_le hle).trans_lt hc
  · rw [not_nonempty_iff] at hι
    simpa using hε

private lemma tendsto_iSup_zero_of_bound {ι : Type*} {f : ℕ → ι → ℝ} {g : ℕ → ℝ}
    (hf : ∀ n p, 0 ≤ f n p) (hle : ∀ n p, f n p ≤ g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨆ p, f n p) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact squeeze_zero (fun n ↦ iSup_nonneg_of_nonneg (hf n)) (fun n ↦ ciSup_le (hle n)) hg

private lemma norm_charFun_sub_le_two {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (ρ₁ ρ₂ : Measure E)
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] (t : E) :
    ‖charFun ρ₁ t - charFun ρ₂ t‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by
    linarith [norm_charFun_le_one (μ := ρ₁) t, norm_charFun_le_one (μ := ρ₂) t])

/-! ### Gaussian smoothing and Fourier inversion on `EuclideanSpace ℝ (Fin d)` -/

section GaussianSmoothing

private noncomputable def gaussKernel (d : ℕ) (σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((√(2 * Real.pi) * σ) ^ d)⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖z‖ ^ 2)

private lemma gaussKernel_nonneg {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ gaussKernel d σ z := by
  unfold gaussKernel
  positivity

private lemma continuous_gaussKernel (d : ℕ) (σ : ℝ) : Continuous (gaussKernel d σ) := by
  unfold gaussKernel
  exact continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))

private lemma norm_cexp_neg_mul_norm_sq {d : ℕ} (a : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-((a : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2)‖ = Real.exp (-a * ‖t‖ ^ 2) := by
  have harg : -((a : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2 = ((-a * ‖t‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma integrable_rexp_neg_mul_sq_norm (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖z‖ ^ 2)) volume := by
  have hcexp := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin d) (b := (b : ℂ)) (by simpa using hb) 0 0
  refine hcexp.re.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  have hexp : -(b : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * (⟪(0 : EuclideanSpace ℝ (Fin d)), z⟫ : ℂ) =
      ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  change (Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 +
    0 * (⟪(0 : EuclideanSpace ℝ (Fin d)), z⟫ : ℂ))).re = Real.exp (-b * ‖z‖ ^ 2)
  rw [hexp, Complex.exp_ofReal_re]

private lemma integrable_gaussKernel (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussKernel d σ) volume :=
  (integrable_rexp_neg_mul_sq_norm d (by positivity)).const_mul _

private lemma integral_gaussKernel_eq_one (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ z, gaussKernel d σ z = 1 := by
  unfold gaussKernel
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    finrank_euclideanSpace_fin]
  have ha : 0 < √(2 * Real.pi) * σ := by positivity
  have hdiv : Real.pi / (2 * σ ^ 2)⁻¹ = (√(2 * Real.pi) * σ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  rw [hdiv, ← Real.rpow_natCast (√(2 * Real.pi) * σ) 2, ← Real.rpow_mul ha.le,
    show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring,
    Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero d ha.ne')]

private lemma ofReal_gaussKernel_eq_fourier (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (w : EuclideanSpace ℝ (Fin d)) :
    (gaussKernel d σ w : ℂ) =
      (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        ∫ t : EuclideanSpace ℝ (Fin d),
          Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2 + Complex.I * (⟪w, t⟫ : ℂ)) := by
  have hb : 0 < (((σ ^ 2 / 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb Complex.I w,
    Fintype.card_fin]
  have hbase_nonneg : 0 ≤ Real.pi / (σ ^ 2 / 2) := by positivity
  have hr : 0 < √(2 * Real.pi) / σ := by positivity
  have hbase_eq : Real.pi / (σ ^ 2 / 2) = (√(2 * Real.pi) / σ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hσ.ne']
  have hcpow : ((Real.pi : ℂ) / Complex.ofReal (σ ^ 2 / 2)) ^ ((d : ℂ) / 2) =
      Complex.ofReal ((√(2 * Real.pi) / σ) ^ d) := by
    have hd2 : ((d : ℂ) / 2) = Complex.ofReal ((d : ℝ) / 2) := by push_cast; rfl
    rw [← Complex.ofReal_div, hd2, ← Complex.ofReal_cpow hbase_nonneg, hbase_eq,
      ← Real.rpow_natCast (√(2 * Real.pi) / σ) 2, ← Real.rpow_mul hr.le,
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
  have hexp_arg : Complex.I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * ((σ ^ 2 / 2 : ℝ) : ℂ)) =
      ((-(2 * σ ^ 2)⁻¹ * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.I_sq]; push_cast; field_simp [hσ.ne']; ring
  have hpref : ((2 * Real.pi) ^ d)⁻¹ * (√(2 * Real.pi) / σ) ^ d =
      ((√(2 * Real.pi) * σ) ^ d)⁻¹ := by
    have hsq : (2 * Real.pi) ^ d = (√(2 * Real.pi) ^ d) ^ 2 := by
      rw [← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by positivity)]
    have hs_ne : √(2 * Real.pi) ^ d ≠ 0 := pow_ne_zero d (by positivity)
    have hsig_ne : σ ^ d ≠ 0 := pow_ne_zero d hσ.ne'
    rw [hsq, div_pow, mul_pow]; field_simp [hs_ne, hsig_ne]
  rw [hcpow, hexp_arg, ← Complex.ofReal_exp]
  unfold gaussKernel
  rw [← hpref]; push_cast; ring

private noncomputable def gaussSmooth {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, g (x + z) * gaussKernel d σ z

private lemma continuous_gaussSmooth {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (gaussSmooth g σ) := by
  refine continuous_of_dominated
    (fun x ↦ ((hg_cont.comp (continuous_const.add continuous_id)).mul
      (continuous_gaussKernel d σ)).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun z ↦ ?_)
    ((integrable_gaussKernel d hσ).const_mul M)
    (Filter.Eventually.of_forall fun z ↦
      (hg_cont.comp (continuous_id.add continuous_const)).mul continuous_const)
  rw [norm_mul, Real.norm_of_nonneg (gaussKernel_nonneg hσ z)]
  exact mul_le_mul_of_nonneg_right (hM (x + z)) (gaussKernel_nonneg hσ z)

private lemma norm_gaussSmooth_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussSmooth g σ x‖ ≤ M := by
  have hint : Integrable (fun z ↦ M * gaussKernel d σ z) volume :=
    (integrable_gaussKernel d hσ).const_mul M
  have hint_g : Integrable (fun z ↦ g (x + z) * gaussKernel d σ z) volume := by
    refine hint.mono' (((hg_cont.comp (continuous_const.add continuous_id)).mul
      (continuous_gaussKernel d σ)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (gaussKernel_nonneg hσ z)]
    exact mul_le_mul_of_nonneg_right (hM (x + z)) (gaussKernel_nonneg hσ z)
  calc ‖gaussSmooth g σ x‖
    _ ≤ ∫ z, ‖g (x + z) * gaussKernel d σ z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * gaussKernel d σ z := integral_mono hint_g.norm hint fun z ↦ by
      rw [norm_mul, Real.norm_of_nonneg (gaussKernel_nonneg hσ z)]
      exact mul_le_mul_of_nonneg_right (hM (x + z)) (gaussKernel_nonneg hσ z)
    _ = M := by rw [integral_const_mul, integral_gaussKernel_eq_one d hσ, mul_one]

private lemma gaussSmooth_eq_smul_kernel_one {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussSmooth g σ x = ∫ w, g (x + σ • w) * gaussKernel d 1 w := by
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun z : EuclideanSpace ℝ (Fin d) ↦ g (x + z) * gaussKernel d σ z) σ (hR := hσ.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
  have hscale : ∀ w : EuclideanSpace ℝ (Fin d),
      σ ^ d * (g (x + σ • w) * gaussKernel d σ (σ • w)) =
        g (x + σ • w) * gaussKernel d 1 w := fun w ↦ by
    unfold gaussKernel
    rw [norm_smul, Real.norm_of_nonneg hσ.le, mul_one]
    have hpow : σ ^ d * ((√(2 * Real.pi) * σ) ^ d)⁻¹ = ((√(2 * Real.pi)) ^ d)⁻¹ := by
      rw [mul_pow, mul_inv, mul_comm ((√(2 * Real.pi)) ^ d)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero d hσ.ne'), one_mul]
    have hexp : -(2 * σ ^ 2)⁻¹ * (σ * ‖w‖) ^ 2 = -(2 * 1 ^ 2)⁻¹ * ‖w‖ ^ 2 := by
      field_simp [hσ.ne']
    rw [hexp]
    calc σ ^ d * (g (x + σ • w) * (((√(2 * Real.pi) * σ) ^ d)⁻¹ *
            Real.exp (-(2 * 1 ^ 2)⁻¹ * ‖w‖ ^ 2)))
      _ = g (x + σ • w) * ((σ ^ d * ((√(2 * Real.pi) * σ) ^ d)⁻¹) *
            Real.exp (-(2 * 1 ^ 2)⁻¹ * ‖w‖ ^ 2)) := by ring
      _ = g (x + σ • w) * (((√(2 * Real.pi)) ^ d)⁻¹ *
            Real.exp (-(2 * 1 ^ 2)⁻¹ * ‖w‖ ^ 2)) := by rw [hpow]
  have hmul : gaussSmooth g σ x = σ ^ d * ∫ w, g (x + σ • w) * gaussKernel d σ (σ • w) := by
    unfold gaussSmooth
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hσ.ne'), one_mul]
  rw [hmul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hscale)

private lemma exists_pos_sigma_abs_gaussSmooth_sub_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, ∀ x, |gaussSmooth g σ x - g x| ≤ ε := by
  obtain ⟨M₀, hM₀⟩ := (hg_supp.isCompact_range hg_cont).isBounded.exists_norm_le
  set M : ℝ := max M₀ 0
  have hM : ∀ x, ‖g x‖ ≤ M := fun x ↦ (hM₀ (g x) (mem_range_self x)).trans (le_max_left _ _)
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (hg_supp.uniformContinuous_of_continuous hg_cont) (ε / 2) (half_pos hε)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    {w' : EuclideanSpace ℝ (Fin d) | δ * ((k + 1 : ℕ) : ℝ) ≤ ‖w'‖}
  let tail : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k w ↦ (S k).indicator (gaussKernel d 1) w
  have htail_meas : ∀ k, AEStronglyMeasurable (tail k) volume := fun k ↦
    ((integrable_gaussKernel d zero_lt_one).aestronglyMeasurable).indicator
      ((isClosed_le continuous_const continuous_norm).measurableSet)
  have htail_bound : ∀ k w, ‖tail k w‖ ≤ gaussKernel d 1 w := fun k w ↦ by
    by_cases hw : w ∈ S k
    · change ‖(S k).indicator (gaussKernel d 1) w‖ ≤ gaussKernel d 1 w
      rw [indicator_of_mem hw, Real.norm_of_nonneg (gaussKernel_nonneg zero_lt_one w)]
    · change ‖(S k).indicator (gaussKernel d 1) w‖ ≤ gaussKernel d 1 w
      rw [indicator_of_notMem hw, norm_zero]
      exact gaussKernel_nonneg zero_lt_one w
  have htail_lim : ∀ w, Tendsto (fun k ↦ tail k w) atTop (𝓝 0) := fun w ↦ by
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (‖w‖ / δ)) fun k hk ↦ ?_
    have h1 : ‖w‖ / δ ≤ (Nat.ceil (‖w‖ / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (‖w‖ / δ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_of_le hk
    have hgt : ‖w‖ < δ * ((k + 1 : ℕ) : ℝ) := (div_lt_iff₀' hδ_pos).mp (h1.trans_lt h2)
    exact indicator_of_notMem (fun hm : w ∈ S k ↦ not_le.mpr hgt hm) _
  have htail_tend : Tendsto (fun k ↦ (2 * M) * ∫ w, tail k w) atTop (𝓝 0) := by
    have hint_tend : Tendsto (fun k ↦ ∫ w, tail k w) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence (gaussKernel d 1) htail_meas
        (integrable_gaussKernel d zero_lt_one)
        (fun k ↦ Filter.Eventually.of_forall (htail_bound k))
        (Filter.Eventually.of_forall htail_lim)
    simpa using hint_tend.const_mul (2 * M)
  obtain ⟨k, hk⟩ := (htail_tend.eventually (Iio_mem_nhds (half_pos hε))).exists
  set σ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have hσ_pos : 0 < σ := by positivity
  refine ⟨σ, hσ_pos, fun x ↦ ?_⟩
  rw [gaussSmooth_eq_smul_kernel_one g hσ_pos x]
  have hg_self : g x = ∫ w, g x * gaussKernel d 1 w := by
    rw [integral_const_mul, integral_gaussKernel_eq_one d zero_lt_one, mul_one]
  have hint1 : Integrable (fun w ↦ g (x + σ • w) * gaussKernel d 1 w) volume := by
    have hcont1 : Continuous (fun w ↦ g (x + σ • w) * gaussKernel d 1 w) :=
      (hg_cont.comp (by fun_prop : Continuous fun w ↦ x + σ • w)).mul
        (continuous_gaussKernel d 1)
    refine ((integrable_gaussKernel d zero_lt_one).const_mul M).mono'
      hcont1.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (gaussKernel_nonneg zero_lt_one w)]
    exact mul_le_mul_of_nonneg_right (hM _) (gaussKernel_nonneg zero_lt_one w)
  have hint2 : Integrable (fun w ↦ g x * gaussKernel d 1 w) volume :=
    (integrable_gaussKernel d zero_lt_one).const_mul (g x)
  have hdiff_eq : (∫ w, g (x + σ • w) * gaussKernel d 1 w) - g x =
      ∫ w, (g (x + σ • w) - g x) * gaussKernel d 1 w := by
    conv_lhs => rw [hg_self]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)
  rw [hdiff_eq]
  have htail_int : Integrable (tail k) volume :=
    (integrable_gaussKernel d zero_lt_one).mono' (htail_meas k)
      (Filter.Eventually.of_forall (htail_bound k))
  have hdom_int :
      Integrable (fun w ↦ (ε / 2) * gaussKernel d 1 w + (2 * M) * tail k w) volume :=
    ((integrable_gaussKernel d zero_lt_one).const_mul (ε / 2)).add (htail_int.const_mul (2 * M))
  have hpt : ∀ w, ‖(g (x + σ • w) - g x) * gaussKernel d 1 w‖ ≤
      (ε / 2) * gaussKernel d 1 w + (2 * M) * tail k w := fun w ↦ by
    have hgk := gaussKernel_nonneg zero_lt_one w
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hgk]
    by_cases hw : w ∈ S k
    · have h2M : |g (x + σ • w) - g x| ≤ 2 * M := by
        have h1 := hM (x + σ • w); rw [Real.norm_eq_abs] at h1
        have h2 := hM x; rw [Real.norm_eq_abs] at h2
        exact (abs_sub _ _).trans (by linarith)
      rw [show tail k w = gaussKernel d 1 w from indicator_of_mem hw _]
      linarith [mul_le_mul_of_nonneg_right h2M hgk, mul_nonneg (half_pos hε).le hgk]
    · have hw_lt : ‖w‖ < δ * ((k + 1 : ℕ) : ℝ) := lt_of_not_ge hw
      have hdist : dist (x + σ • w) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ_pos.le]
        dsimp [σ]
        rw [one_div_mul_eq_div]
        exact (div_lt_iff₀ (by positivity)).mpr hw_lt
      have hlt : |g (x + σ • w) - g x| ≤ ε / 2 := by
        simpa [Real.dist_eq] using (hδ_uc hdist).le
      rw [show tail k w = 0 from indicator_of_notMem hw _, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right hlt hgk
  calc |∫ w, (g (x + σ • w) - g x) * gaussKernel d 1 w|
    _ = ‖∫ w, (g (x + σ • w) - g x) * gaussKernel d 1 w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ w, ‖(g (x + σ • w) - g x) * gaussKernel d 1 w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, ((ε / 2) * gaussKernel d 1 w + (2 * M) * tail k w) :=
      integral_mono (((hint1.sub hint2).congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.sub_apply]; ring)).norm) hdom_int hpt
    _ = ε / 2 + (2 * M) * ∫ w, tail k w := by
      rw [integral_add ((integrable_gaussKernel d zero_lt_one).const_mul _)
        (htail_int.const_mul _), integral_const_mul, integral_gaussKernel_eq_one d zero_lt_one,
        mul_one, integral_const_mul]
    _ ≤ ε := by linarith

private noncomputable def dampedFourier {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (∫ u, (g u : ℂ) * Complex.exp ((⟪u, t⟫ : ℂ) * Complex.I)) *
    Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2)

private lemma continuous_dampedFourier {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (σ : ℝ) :
    Continuous (dampedFourier g σ) := by
  have hg_int : Integrable (fun u ↦ ‖g u‖) volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).norm
  have hfour_cont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
      ∫ u, (g u : ℂ) * Complex.exp ((⟪u, t⟫ : ℂ) * Complex.I)) := by
    refine continuous_of_dominated (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (fun _ ↦ Filter.Eventually.of_forall fun u ↦ ?_) hg_int
      (Filter.Eventually.of_forall fun _ ↦ by fun_prop)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  exact hfour_cont.mul (by fun_prop)

private lemma norm_dampedFourier_le {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    ‖dampedFourier g σ t‖ ≤ (∫ u, ‖g u‖) * Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) := by
  unfold dampedFourier
  rw [norm_mul, norm_cexp_neg_mul_norm_sq (σ ^ 2 / 2) t]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc ‖∫ u, (g u : ℂ) * Complex.exp ((⟪u, t⟫ : ℂ) * Complex.I)‖
    _ ≤ ∫ u, ‖(g u : ℂ) * Complex.exp ((⟪u, t⟫ : ℂ) * Complex.I)‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ u, ‖g u‖ := integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real])

private lemma integrable_dampedFourier {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (dampedFourier g σ) volume :=
  ((integrable_rexp_neg_mul_sq_norm d (b := σ ^ 2 / 2) (by positivity)).const_mul
    (∫ u, ‖g u‖)).mono' (continuous_dampedFourier hg_cont hg_supp σ).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_dampedFourier_le g σ))

private lemma gaussSmooth_ofReal_eq_fourier {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (gaussSmooth g σ x : ℂ) =
      (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        ∫ t, dampedFourier g σ t * Complex.exp ((⟪x, -t⟫ : ℂ) * Complex.I) := by
  have hshift : gaussSmooth g σ x = ∫ u, g u * gaussKernel d σ (u - x) := by
    unfold gaussSmooth
    simpa [add_sub_cancel_left] using
      integral_add_left_eq_self (fun u ↦ g u * gaussKernel d σ (u - x)) x
  have hcast : ((∫ u, g u * gaussKernel d σ (u - x) : ℝ) : ℂ) =
      ∫ u, (g u : ℂ) * (gaussKernel d σ (u - x) : ℂ) := by
    simpa [Complex.ofReal_mul] using
      (Complex.ofRealLI.integral_comp_comm (fun u ↦ g u * gaussKernel d σ (u - x))).symm
  rw [hshift, hcast]
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    (g p.1 : ℂ) * Complex.exp ((⟪p.1, p.2⟫ : ℂ) * Complex.I) *
      Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (‖p.2‖ : ℂ) ^ 2) *
      Complex.exp ((⟪x, -p.2⟫ : ℂ) * Complex.I)
  have hF_int : Integrable F (volume.prod volume) := by
    have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖g p.1‖ * Real.exp (-(σ ^ 2 / 2) * ‖p.2‖ ^ 2)) (volume.prod volume) :=
      ((hg_cont.integrable_of_hasCompactSupport hg_supp).norm).smul_prod
        (integrable_rexp_neg_mul_sq_norm d (by positivity))
    refine hdom.mono' (Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    change ‖(g p.1 : ℂ) * Complex.exp ((⟪p.1, p.2⟫ : ℂ) * Complex.I) *
        Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (‖p.2‖ : ℂ) ^ 2) *
        Complex.exp ((⟪x, -p.2⟫ : ℂ) * Complex.I)‖ ≤
      ‖g p.1‖ * Real.exp (-(σ ^ 2 / 2) * ‖p.2‖ ^ 2)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, Complex.norm_real,
      norm_cexp_neg_mul_norm_sq (σ ^ 2 / 2) p.2]
  have hu_eq : ∀ u : EuclideanSpace ℝ (Fin d),
      (g u : ℂ) * (gaussKernel d σ (u - x) : ℂ) =
        (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ * ∫ t, F (u, t) := fun u ↦ by
    rw [ofReal_gaussKernel_eq_fourier d hσ (u - x), ← mul_assoc, mul_comm (g u : ℂ), mul_assoc,
      ← integral_const_mul]
    exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp only [F]
      rw [mul_assoc (g u : ℂ), mul_assoc (g u : ℂ), ← Complex.exp_add, ← Complex.exp_add]
      congr 2; rw [inner_sub_left, inner_neg_right]; push_cast; ring))
  simp_rw [hu_eq]
  rw [integral_const_mul, integral_integral_swap hF_int]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    dsimp only [F]
    have hassoc : ∀ u : EuclideanSpace ℝ (Fin d),
        (g u : ℂ) * Complex.exp ((⟪u, t⟫ : ℂ) * Complex.I) *
            Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2) *
            Complex.exp ((⟪x, -t⟫ : ℂ) * Complex.I) =
          ((g u : ℂ) * Complex.exp ((⟪u, t⟫ : ℂ) * Complex.I)) *
            (Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2) *
              Complex.exp ((⟪x, -t⟫ : ℂ) * Complex.I)) := fun _ ↦ by ring
    simp_rw [hassoc]; rw [integral_mul_const, ← mul_assoc]; rfl))

private lemma integral_gaussSmooth_ofReal_eq_fourier {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {σ : ℝ} (hσ : 0 < σ) (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] :
    ((∫ x, gaussSmooth g σ x ∂ρ : ℝ) : ℂ) =
      (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        ∫ t, dampedFourier g σ t * charFun ρ (-t) := by
  have hcast : ((∫ x, gaussSmooth g σ x ∂ρ : ℝ) : ℂ) = ∫ x, (gaussSmooth g σ x : ℂ) ∂ρ :=
    (Complex.ofRealLI.integral_comp_comm (gaussSmooth g σ)).symm
  rw [hcast]
  simp_rw [gaussSmooth_ofReal_eq_fourier hg_cont hg_supp hσ]
  rw [integral_const_mul]
  let H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    dampedFourier g σ p.2 * Complex.exp ((⟪p.1, -p.2⟫ : ℂ) * Complex.I)
  have hH_cont : Continuous H :=
    ((continuous_dampedFourier hg_cont hg_supp σ).comp continuous_snd).mul (by fun_prop)
  have hH_int : Integrable H (ρ.prod volume) := by
    refine ((integrable_dampedFourier hg_cont hg_supp hσ).norm.comp_snd ρ).mono'
      hH_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    change ‖dampedFourier g σ p.2 * Complex.exp ((⟪p.1, -p.2⟫ : ℂ) * Complex.I)‖ ≤
      ‖dampedFourier g σ p.2‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [integral_integral_swap hH_int]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    dsimp only [H]; rw [integral_const_mul, charFun_apply])

private lemma abs_integral_gaussSmooth_sub_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {σ : ℝ} (hσ : 0 < σ) (ρ₁ ρ₂ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
    |∫ x, gaussSmooth g σ x ∂ρ₁ - ∫ x, gaussSmooth g σ x ∂ρ₂| ≤
      ((2 * Real.pi) ^ d)⁻¹ * (∫ u, ‖g u‖) *
        ∫ t, Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * ‖charFun ρ₁ (-t) - charFun ρ₂ (-t)‖ := by
  have hdamp_int := integrable_dampedFourier hg_cont hg_supp hσ
  have hprod_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      Integrable (fun t ↦ dampedFourier g σ t * charFun ρ (-t)) volume := fun ρ _ ↦ by
    refine hdamp_int.norm.mono'
      ((continuous_dampedFourier hg_cont hg_supp σ).mul
        (continuous_charFun.comp continuous_neg)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one (-t))
  have hsub_c : (((∫ x, gaussSmooth g σ x ∂ρ₁ - ∫ x, gaussSmooth g σ x ∂ρ₂ : ℝ)) : ℂ) =
      (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        ∫ t, dampedFourier g σ t * (charFun ρ₁ (-t) - charFun ρ₂ (-t)) := by
    rw [Complex.ofReal_sub, integral_gaussSmooth_ofReal_eq_fourier hg_cont hg_supp hσ ρ₁,
      integral_gaussSmooth_ofReal_eq_fourier hg_cont hg_supp hσ ρ₂, ← mul_sub,
      ← integral_sub (hprod_int ρ₁) (hprod_int ρ₂)]
    exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (mul_sub _ _ _).symm))
  have hnorm := congrArg Norm.norm hsub_c
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ d)] at hnorm
  rw [hnorm]
  have hsub_int : Integrable (fun t ↦ dampedFourier g σ t * (charFun ρ₁ (-t) - charFun ρ₂ (-t)))
      volume := ((hprod_int ρ₁).sub (hprod_int ρ₂)).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hgauss_int := integrable_rexp_neg_mul_sq_norm d (b := σ ^ 2 / 2) (by positivity)
  have hrhs_int : Integrable
      (fun t ↦ (∫ u, ‖g u‖) *
        (Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * ‖charFun ρ₁ (-t) - charFun ρ₂ (-t)‖)) volume := by
    refine ((hgauss_int.const_mul 2).const_mul (∫ u, ‖g u‖)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun t ↦ ?_)
    have h2 := norm_charFun_sub_le_two ρ₁ ρ₂ (-t)
    have hg0 : 0 ≤ ∫ u, ‖g u‖ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hg0 (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))]
    have hmul2 :
        Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * ‖charFun ρ₁ (-t) - charFun ρ₂ (-t)‖ ≤
          Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(σ ^ 2 / 2) * ‖t‖ ^ 2)).le
    exact mul_le_mul_of_nonneg_left (by linarith) hg0
  calc ((2 * Real.pi) ^ d)⁻¹ * ‖∫ t, dampedFourier g σ t * (charFun ρ₁ (-t) - charFun ρ₂ (-t))‖
    _ ≤ ((2 * Real.pi) ^ d)⁻¹ *
          ∫ t, ‖dampedFourier g σ t * (charFun ρ₁ (-t) - charFun ρ₂ (-t))‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ t, (∫ u, ‖g u‖) *
          (Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * ‖charFun ρ₁ (-t) - charFun ρ₂ (-t)‖) :=
      mul_le_mul_of_nonneg_left (integral_mono hsub_int.norm hrhs_int fun t ↦ by
        rw [norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (norm_dampedFourier_le g σ t) (norm_nonneg _))
        (by positivity)
    _ = ((2 * Real.pi) ^ d)⁻¹ * (∫ u, ‖g u‖) *
          ∫ t, Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * ‖charFun ρ₁ (-t) - charFun ρ₂ (-t)‖ := by
      rw [integral_const_mul, ← mul_assoc]

/-- On `EuclideanSpace ℝ (Fin d)`, pointwise-in-`t` uniform-over-`ι` convergence of characteristic
functions implies uniform-over-`ι` convergence of integrals of compactly supported continuous
functions. -/
theorem tendsto_compactSupport_of_tendsto_sup_norm_charFun {ι : Type*} {d : ℕ}
    {μ : ℕ → ι → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : ι → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ n p, IsProbabilityMeasure (μ n p)] [∀ p, IsProbabilityMeasure (ν p)]
    (hchar : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ ⨆ p : ι, ‖charFun (μ n p) t - charFun (ν p) t‖) atTop (𝓝 0))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun n ↦ ⨆ p : ι, |∫ x, g x ∂(μ n p) - ∫ x, g x ∂(ν p)|) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := (hg_supp.isCompact_range hg_cont).isBounded.exists_norm_le
  set M : ℝ := max M₀ 0
  have hM : ∀ x, ‖g x‖ ≤ M := fun x ↦ (hM₀ (g x) (mem_range_self x)).trans (le_max_left _ _)
  obtain ⟨σ, hσ_pos, hσ_approx⟩ :=
    exists_pos_sigma_abs_gaussSmooth_sub_le hg_cont hg_supp (show 0 < ε / 4 by positivity)
  have hg_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      Integrable g ρ := fun ρ _ ↦ hg_cont.integrable_of_hasCompactSupport hg_supp
  have hgs_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      Integrable (gaussSmooth g σ) ρ := fun ρ _ ↦
    Integrable.of_bound (continuous_gaussSmooth hg_cont hM hσ_pos).aestronglyMeasurable M
      (Filter.Eventually.of_forall (norm_gaussSmooth_le hg_cont hM hσ_pos))
  have happrox_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      |∫ x, gaussSmooth g σ x ∂ρ - ∫ x, g x ∂ρ| ≤ ε / 4 := fun ρ _ ↦ by
    rw [← integral_sub (hgs_int ρ) (hg_int ρ)]
    calc |∫ x, (gaussSmooth g σ x - g x) ∂ρ|
      _ = ‖∫ x, (gaussSmooth g σ x - g x) ∂ρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖gaussSmooth g σ x - g x‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, ε / 4 ∂ρ := integral_mono ((hgs_int ρ).sub (hg_int ρ)).norm (integrable_const _)
          fun x ↦ by rw [Real.norm_eq_abs]; exact hσ_approx x
      _ = ε / 4 := by simp
  let Ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n t ↦
    ⨆ q : ι, ‖charFun (μ n q) (-t) - charFun (ν q) (-t)‖
  have hΨ_bdd : ∀ n t, BddAbove (range fun q : ι ↦
      ‖charFun (μ n q) (-t) - charFun (ν q) (-t)‖) := fun n t ↦
    ⟨2, by rintro _ ⟨q, rfl⟩; exact norm_charFun_sub_le_two (μ n q) (ν q) (-t)⟩
  have hΨ_nonneg : ∀ n t, 0 ≤ Ψ n t := fun _ _ ↦ iSup_nonneg_of_nonneg fun _ ↦ norm_nonneg _
  have hΨ_le_two : ∀ n t, Ψ n t ≤ 2 :=
    fun n t ↦ ciSup_le fun q ↦ norm_charFun_sub_le_two (μ n q) (ν q) (-t)
  have hΨ_meas : ∀ n, Measurable (Ψ n) := fun n ↦
    (lowerSemicontinuous_ciSup (hΨ_bdd n) fun _ ↦ Continuous.lowerSemicontinuous
      ((continuous_charFun.comp continuous_neg).sub
        (continuous_charFun.comp continuous_neg)).norm).measurable
  have hgauss_int := integrable_rexp_neg_mul_sq_norm d (b := σ ^ 2 / 2) (by positivity)
  have hΦ_bound : ∀ n t, ‖Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * Ψ n t‖ ≤
      2 * Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) := fun n t ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hΨ_nonneg n t))]
    linarith [mul_le_mul_of_nonneg_left (hΨ_le_two n t)
      (Real.exp_pos (-(σ ^ 2 / 2) * ‖t‖ ^ 2)).le]
  have hΦ_int : ∀ n, Integrable (fun t ↦ Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * Ψ n t) volume :=
    fun n ↦ (hgauss_int.const_mul 2).mono'
      (((Continuous.measurable (by fun_prop)).mul (hΨ_meas n)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (hΦ_bound n))
  let C : ℝ := ((2 * Real.pi) ^ d)⁻¹ * ∫ u, ‖g u‖
  have hC_nonneg : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hpt_lim : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * Ψ n t) atTop (𝓝 0) := fun t ↦ by
    have ht := (hchar (-t)).const_mul (Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2))
    rwa [mul_zero] at ht
  have hInt_tend : Tendsto
      (fun n ↦ C * ∫ t, Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * Ψ n t) atTop (𝓝 0) := by
    have h0 : Tendsto
        (fun n ↦ ∫ t, Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * Ψ n t) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence
        (fun t ↦ 2 * Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2))
        (fun n ↦ (hΦ_int n).aestronglyMeasurable) (hgauss_int.const_mul 2)
        (fun n ↦ Filter.Eventually.of_forall (hΦ_bound n)) (Filter.Eventually.of_forall hpt_lim)
    simpa using h0.const_mul C
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hInt_tend) (ε / 4) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_nonneg_of_nonneg fun _ ↦ abs_nonneg _)]
  have hmid_lt : C * ∫ t, Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * Ψ n t < ε / 4 := by
    have hnonneg : 0 ≤ C * ∫ t, Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * Ψ n t :=
      mul_nonneg hC_nonneg
        (integral_nonneg fun t ↦ mul_nonneg (Real.exp_pos _).le (hΨ_nonneg n t))
    have hN' := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hN'
  refine iSup_lt_of_forall_le hε
    ⟨ε / 2 + C * ∫ t, Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * Ψ n t, by linarith, fun p ↦ ?_⟩
  have hmid_p : |∫ x, gaussSmooth g σ x ∂(μ n p) - ∫ x, gaussSmooth g σ x ∂(ν p)| ≤
      C * ∫ t, Real.exp (-(σ ^ 2 / 2) * ‖t‖ ^ 2) * Ψ n t := by
    refine (abs_integral_gaussSmooth_sub_le hg_cont hg_supp hσ_pos (μ n p) (ν p)).trans ?_
    refine mul_le_mul_of_nonneg_left (integral_mono ?_ (hΦ_int n) fun t ↦ ?_) hC_nonneg
    · refine (hgauss_int.const_mul 2).mono'
        (Continuous.aestronglyMeasurable
          ((Continuous.mul (by fun_prop)
            (((continuous_charFun.comp continuous_neg).sub
              (continuous_charFun.comp continuous_neg)).norm))))
        (Filter.Eventually.of_forall fun t ↦ ?_)
      have h2 := norm_charFun_sub_le_two (μ n p) (ν p) (-t)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      linarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(σ ^ 2 / 2) * ‖t‖ ^ 2)).le]
    · exact mul_le_mul_of_nonneg_left (le_ciSup (hΨ_bdd n t) p) (Real.exp_pos _).le
  have h1 := happrox_int (μ n p)
  rw [abs_sub_comm] at h1
  have h3 := happrox_int (ν p)
  have htri : |∫ x, g x ∂(μ n p) - ∫ x, g x ∂(ν p)| ≤
      |∫ x, g x ∂(μ n p) - ∫ x, gaussSmooth g σ x ∂(μ n p)| +
      |∫ x, gaussSmooth g σ x ∂(μ n p) - ∫ x, gaussSmooth g σ x ∂(ν p)| +
      |∫ x, gaussSmooth g σ x ∂(ν p) - ∫ x, g x ∂(ν p)| := by
    rw [show ∫ x, g x ∂(μ n p) - ∫ x, g x ∂(ν p) =
      (∫ x, g x ∂(μ n p) - ∫ x, gaussSmooth g σ x ∂(μ n p)) +
      (∫ x, gaussSmooth g σ x ∂(μ n p) - ∫ x, gaussSmooth g σ x ∂(ν p)) +
      (∫ x, gaussSmooth g σ x ∂(ν p) - ∫ x, g x ∂(ν p)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

end GaussianSmoothing

/-! ### Non-vacuity witness -/

section NonVacuity

private lemma tendsto_norm_cexp_mul_I_sub_one {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖Complex.exp (((u n : ℝ) : ℂ) * Complex.I) - 1‖) atTop (𝓝 0) := by
  have harg : Tendsto (fun n ↦ ((u n : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp hu).mul_const Complex.I
  have hsub :=
    ((Complex.continuous_exp.tendsto 0).comp harg).sub (tendsto_const_nhds (x := (1 : ℂ)))
  rw [Complex.exp_zero, sub_self] at hsub
  simpa using hsub.norm

private example :
    ∃ (μ : ℕ → ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
      (ν : ℕ → Measure (EuclideanSpace ℝ (Fin 2))),
      (∀ n p, IsProbabilityMeasure (μ n p)) ∧ (∀ p, IsProbabilityMeasure (ν p)) ∧
      (∀ p q, p ≠ q → ν p ≠ ν q) ∧
      (∀ t : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun n ↦ ⨆ p : ℕ, ‖charFun (μ n p) t - charFun (ν p) t‖) atTop (𝓝 0)) ∧
      (∀ g : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous g → HasCompactSupport g →
        Tendsto (fun n ↦ ⨆ p : ℕ, |∫ x, g x ∂(μ n p) - ∫ x, g x ∂(ν p)|) atTop (𝓝 0)) := by
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun p ↦
    WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ) / ((p : ℝ) + 1))
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin 2)) := fun p ↦ Measure.dirac (w p)
  let μ : ℕ → ℕ → Measure (EuclideanSpace ℝ (Fin 2)) := fun n p ↦ Measure.dirac (w p + w n)
  have hdistinct : ∀ p q, p ≠ q → ν p ≠ ν q := by
    intro p q hpq hEq
    have hval : (ν p) {w p} = (ν q) {w p} := congrArg (fun m ↦ m {w p}) hEq
    have hne : w p ≠ w q := by
      intro hw_eq
      have h0 : w p 0 = w q 0 := congrArg (fun v ↦ v 0) hw_eq
      have hp0 : (p : ℝ) + 1 ≠ 0 := by positivity
      have hq0 : (q : ℝ) + 1 ≠ 0 := by positivity
      dsimp [w] at h0
      field_simp [hp0, hq0] at h0
      exact hpq (Nat.cast_injective (by linarith : (p : ℝ) = (q : ℝ)))
    simp [ν, Measure.dirac_apply' _ (measurableSet_singleton _), hne.symm] at hval
  have hchar : ∀ t : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun n ↦ ⨆ p : ℕ, ‖charFun (μ n p) t - charFun (ν p) t‖) atTop (𝓝 0) := fun t ↦ by
    have hnorm_eq : ∀ n p, ‖charFun (μ n p) t - charFun (ν p) t‖ =
        ‖Complex.exp ((⟪w n, t⟫ : ℂ) * Complex.I) - 1‖ := fun n p ↦ by
      simp only [μ, ν, charFun_dirac]
      rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add,
        show Complex.exp ((⟪w p, t⟫ : ℂ) * Complex.I) *
            Complex.exp ((⟪w n, t⟫ : ℂ) * Complex.I) -
            Complex.exp ((⟪w p, t⟫ : ℂ) * Complex.I) =
          Complex.exp ((⟪w p, t⟫ : ℂ) * Complex.I) *
            (Complex.exp ((⟪w n, t⟫ : ℂ) * Complex.I) - 1) by ring,
        norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hwn : Tendsto (fun n ↦ ⟪w n, t⟫) atTop (𝓝 0) := by
      have heq : ∀ n, ⟪w n, t⟫ = ((1 : ℝ) / ((n : ℝ) + 1)) * (t 0 + t 1) := fun n ↦ by
        simp [w, PiLp.inner_apply, Fin.sum_univ_two]; ring
      simp_rw [heq]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (t 0 + t 1)
    exact tendsto_iSup_zero_of_bound (fun _ _ ↦ norm_nonneg _)
      (fun n p ↦ (hnorm_eq n p).le) (tendsto_norm_cexp_mul_I_sub_one hwn)
  exact ⟨μ, ν, fun _ _ ↦ inferInstance, fun _ ↦ inferInstance, hdistinct, hchar,
    fun g hg_cont hg_supp ↦
      tendsto_compactSupport_of_tendsto_sup_norm_charFun hchar hg_cont hg_supp⟩

end NonVacuity

end Papers.arxiv_2403_16328
