/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Carbajal, José Luis Romero, "Model
   agnostic signal encoding by leaky integrate and fire, performance and uncertainty",
   arXiv:2412.12994, https://arxiv.org/abs/2412.12994, DOI:
   https://doi.org/10.1016/j.acha.2026.101856. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12994.PerfectRecovery
public import Papers.arxiv_2412_12994.Sensitivity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.CDF
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

/-!
# Main Reconstruction, Model-Agnostic Stability, and Wasserstein-1 Theorems

This module formalizes the main theorems of Carbajal–Romero (`arXiv:2412.12994`):

1. **Bandwidth-1 temporal-uncertainty bound (`thm:bw-1`, Proposition 3.4)**:
   `prop_bandwidth_one` combines the perfect-timing estimate (`PerfectRecovery.lean`), leakage
   sensitivity (`Sensitivity.lean`), and Wiener amalgam spike sensitivity (`Sensitivity.lean`)
   to bound `‖f - f₁‖_{L^∞[T₁, T₂]}` in terms of `Δ₁`, `Δ_α`, and `Δ_t`.
2. **General-bandwidth rescaling theorem (`thm:main_plus`, Theorem 3.5)**:
   `main_plus_cutoff`, `main_plus`, and `main_plus_of_one_le` derive the error bound for arbitrary
   target bandwidth `Ω > 0` via the dilation `f̃(x) = Ω⁻¹ f(x / Ω)`.
3. **Main reconstruction theorem (`thm:main`, Theorem 2.1, and `\eqref{eq_xc_simple}`)**:
   `main_theorem` and `main_theorem_simple` specialize to `Ω ≥ 1` (and the large-bandwidth regime
   `α₀ + Δ_α ≤ Ω`), with an absolute constant `C > 0` derived from `gevreyFreqCutoff`.
4. **Model-agnostic inverse stability (`coro_1`, Theorem 2.2)**:
   `IsModelClass` and `model_encoding_stability` establish uniform `L^∞[T₁, T₂]`
   separation `‖f₁ - f₂‖_{L^∞[T₁, T₂]} ≤ C θ Ω [1 + n Δ_α / (α₀ - Δ_α) + Δ_t n Ω]` for any two
   signals in a class satisfying `(M1)`–`(M2)` that share spike count and firing phases.
5. **Wasserstein-1 spike-train identity (`\eqref{eq_wa}`)**:
   `empiricalSpikeMeasure`, `wassersteinEDist_one_empiricalSpikeMeasure`, and
   `transportCost_empiricalSpikeMeasure_eq_iInf` prove `W₁(μ₁, μ₂) = Δ_t / n` via
   `TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub`.
6. **Non-vacuity witness**:
   `exists_nonzero_lif_signal_witness` constructs a nonzero `L¹`-Fourier signal (`gevreyFreqCutoff`)
   firing at least one LIF spike on `[0, T]` with a nonempty inference window `[T₁, T₂]`, strictly
   positive spike perturbation `Δ_t > 0`, and nontrivial Wasserstein-1 discrepancy.

## Main declarations

- `Papers.«arxiv-2412.12994».prop_bandwidth_one`
- `Papers.«arxiv-2412.12994».main_plus_cutoff`, `Papers.«arxiv-2412.12994».main_plus`,
  `Papers.«arxiv-2412.12994».main_plus_of_one_le`
- `Papers.«arxiv-2412.12994».main_theorem`, `Papers.«arxiv-2412.12994».main_theorem_simple`
- `Papers.«arxiv-2412.12994».IsModelClass`,
  `Papers.«arxiv-2412.12994».model_encoding_stability`
- `Papers.«arxiv-2412.12994».empiricalSpikeMeasure`,
  `Papers.«arxiv-2412.12994».wassersteinEDist_one_empiricalSpikeMeasure`,
  `Papers.«arxiv-2412.12994».transportCost_empiricalSpikeMeasure_eq_iInf`
- `Papers.«arxiv-2412.12994».exists_nonzero_lif_signal_witness`

## Source correspondence

Corresponds to Sections 2.4–2.5 (`\label{thm:main}`, `\eqref{eq_xc_simple}`, `(M1)`–`(M2)`,
`\label{coro_1}`, `\eqref{eq_wa}`) and Sections 3.3–3.4 (`\label{thm:bw-1}`,
`\label{thm:main_plus}`) of `if_arxiv_v2.tex`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Convolution FourierTransform ENNReal

namespace Papers.arxiv_2412_12994

open Gevrey

/-! ### Section 1: Convolution `L¹ * L^∞` Bounds and Auxiliary Order Lemmas -/

private lemma memLp_top_convolution_of_integrable {g h : ℝ → ℂ} (hg : Integrable g)
    (hh : MemLp h ∞ volume) :
    MemLp (MeasureTheory.convolution g h (ContinuousLinearMap.mul ℂ ℂ) volume) ∞ volume := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hmeas : AEStronglyMeasurable (MeasureTheory.convolution g h L volume) volume :=
    hg.aestronglyMeasurable.convolution L hh.aestronglyMeasurable
  refine memLp_top_of_bound hmeas ((∫ x : ℝ, ‖g x‖) * linftyNorm h) (ae_of_all _ fun t ↦ ?_)
  have hen := MeasureTheory.eNorm_convolution_le (p := 1) (q := ∞) L hg.aestronglyMeasurable
    hh.aestronglyMeasurable t
  have hL_le : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℂ ℂ
  have hL1 : ‖L‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr hL_le
  have h1 : eLpNorm g 1 volume = ENNReal.ofReal (∫ x : ℝ, ‖g x‖) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hg]
  have h2 : eLpNorm h ∞ volume = ENNReal.ofReal (linftyNorm h) := by
    rw [linftyNorm_def, ENNReal.ofReal_toReal hh.eLpNorm_lt_top.ne]
  rw [h1, h2] at hen
  have hnn : 0 ≤ (∫ x : ℝ, ‖g x‖) * linftyNorm h :=
    mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (linftyNorm_nonneg h)
  have hle_mul :
      ‖L‖ₑ * ENNReal.ofReal (∫ x : ℝ, ‖g x‖) * ENNReal.ofReal (linftyNorm h) ≤
        ENNReal.ofReal ((∫ x : ℝ, ‖g x‖) * linftyNorm h) := by
    calc
      ‖L‖ₑ * ENNReal.ofReal (∫ x : ℝ, ‖g x‖) * ENNReal.ofReal (linftyNorm h)
        ≤ 1 * ENNReal.ofReal (∫ x : ℝ, ‖g x‖) * ENNReal.ofReal (linftyNorm h) := by gcongr
      _ = ENNReal.ofReal ((∫ x : ℝ, ‖g x‖) * linftyNorm h) := by
          rw [one_mul, ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hen' := hen.trans hle_mul
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hnn] at hen'

/-- Young's `L¹ * L^∞` convolution inequality:
`‖K * g‖_{L^∞} ≤ (∫ ‖K‖) * ‖g‖_{L^∞}`. -/
theorem linftyNorm_convolution_le_integral_mul_linftyNorm {K g : ℝ → ℂ} (hK : Integrable K)
    (hg : MemLp g ∞ volume) :
    linftyNorm (MeasureTheory.convolution K g (ContinuousLinearMap.mul ℂ ℂ) volume) ≤
      (∫ x : ℝ, ‖K x‖) * linftyNorm g := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hmeas : AEStronglyMeasurable (MeasureTheory.convolution K g L volume) volume :=
    hK.aestronglyMeasurable.convolution L hg.aestronglyMeasurable
  have hnn : 0 ≤ (∫ x : ℝ, ‖K x‖) * linftyNorm g :=
    mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (linftyNorm_nonneg g)
  refine linftyNorm_le_of_ae_bound hnn hmeas (ae_of_all _ fun t ↦ ?_)
  have hen := MeasureTheory.eNorm_convolution_le (p := 1) (q := ∞) L hK.aestronglyMeasurable
    hg.aestronglyMeasurable t
  have hL1 : ‖L‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  have h1 : eLpNorm K 1 volume = ENNReal.ofReal (∫ x : ℝ, ‖K x‖) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK.aestronglyMeasurable,
      ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hK]
  have h2 : eLpNorm g ∞ volume = ENNReal.ofReal (linftyNorm g) := by
    rw [linftyNorm_def, ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne]
  rw [h1, h2] at hen
  have hle_mul :
      ‖L‖ₑ * ENNReal.ofReal (∫ x : ℝ, ‖K x‖) * ENNReal.ofReal (linftyNorm g) ≤
        ENNReal.ofReal ((∫ x : ℝ, ‖K x‖) * linftyNorm g) := by
    calc
      ‖L‖ₑ * ENNReal.ofReal (∫ x : ℝ, ‖K x‖) * ENNReal.ofReal (linftyNorm g)
        ≤ 1 * ENNReal.ofReal (∫ x : ℝ, ‖K x‖) * ENNReal.ofReal (linftyNorm g) := by gcongr
      _ = ENNReal.ofReal ((∫ x : ℝ, ‖K x‖) * linftyNorm g) := by
          rw [one_mul, ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hen' := hen.trans hle_mul
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hnn] at hen'

private lemma linftyNorm_add_le {f g : ℝ → ℂ} (hf : MemLp f ∞ volume) (hg : MemLp g ∞ volume) :
    linftyNorm (fun x ↦ f x + g x) ≤ linftyNorm f + linftyNorm g := by
  rw [linftyNorm_def, linftyNorm_def, linftyNorm_def,
    ← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_add_le (f := f) (g := g) le_top)

private lemma linftyNorm_smul_real (c : ℝ) (f : ℝ → ℂ) :
    linftyNorm (fun x ↦ (c : ℂ) * f x) = |c| * linftyNorm f := by
  rw [linftyNorm_def, linftyNorm_def]
  have hfun : (fun x ↦ (c : ℂ) * f x) = (c : ℂ) • f := rfl
  rw [hfun, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm, Complex.nnNorm_real,
    ENNReal.coe_toReal]
  simp

private lemma memLp_top_bandAnsatz {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {Ω : ℝ} (hΩ : 0 < Ω) {n : ℕ} {τ' : Fin n → ℝ} (hmono : StrictMono τ')
    {q : Fin n → ℂ} (hq : ∀ k : Fin n, ‖q k‖ = 1) {α₀ θ : ℝ} (hα₀ : 0 ≤ α₀) (hθ : 0 ≤ θ) :
    MemLp (bandAnsatz ψ Ω τ' q α₀ θ) ∞ volume := by
  have hK := integrable_bandAnsatzKernel hψ hΩ α₀
  have heq : bandAnsatz ψ Ω τ' q α₀ θ =
      MeasureTheory.convolution (bandAnsatzKernel ψ Ω α₀) (potential τ' q α₀ θ)
        (ContinuousLinearMap.mul ℂ ℂ) volume :=
    funext (bandAnsatz_eq_convolution_potential hK hmono q hα₀ θ)
  rw [heq]
  exact memLp_top_convolution_of_integrable hK (memLp_top_potential τ' hq hα₀ hθ)

private lemma posLog_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : posLog a ≤ posLog b := by
  rw [posLog_def, posLog_def]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · exact max_le_max le_rfl (Real.log_le_log ha_pos hab)

private lemma logUncertainty_mono {pu₁ fu₁ pu₂ fu₂ θ : ℝ} (hpu_nn : 0 ≤ pu₁)
    (hpu : pu₁ ≤ pu₂) (hfu : fu₁ ≤ fu₂) (hθ : 0 < θ) :
    logUncertainty pu₁ fu₁ θ ≤ logUncertainty pu₂ fu₂ θ := by
  rw [logUncertainty_def, logUncertainty_def]
  refine posLog_mono (div_nonneg (le_max_of_le_left hpu_nn) hθ.le) ?_
  exact div_le_div_of_nonneg_right (max_le_max hpu hfu) hθ.le

private lemma inferenceWindow_Icc_subset_of_le {σ₁ σ₂ α₀ Δ_α Ω T : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) (hα_low : 0 < α₀ - Δ_α) (hΩ : 0 < Ω) :
    Set.Icc (inferenceWindow σ₂ α₀ Δ_α Ω T).1 (inferenceWindow σ₂ α₀ Δ_α Ω T).2 ⊆
      Set.Icc (inferenceWindow σ₁ α₀ Δ_α Ω T).1 (inferenceWindow σ₁ α₀ Δ_α Ω T).2 := by
  intro t ht
  simp only [inferenceWindow_def, Set.mem_Icc] at ht ⊢
  have hsq : σ₁ ^ 2 ≤ σ₂ ^ 2 := pow_le_pow_left₀ hσ₁ hσ 2
  have hdiv : σ₁ / (α₀ - Δ_α) ≤ σ₂ / (α₀ - Δ_α) := div_le_div_of_nonneg_right hσ hα_low.le
  have h4 : (4 / Ω) * σ₁ ^ 2 ≤ (4 / Ω) * σ₂ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (div_nonneg (by norm_num) hΩ.le)
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma lastTime_rescale {n : ℕ} (Ω : ℝ) (τ : Fin n → ℝ) :
    lastTime (fun k ↦ Ω * τ k) = Ω * lastTime τ := by
  by_cases hn : n = 0
  · subst hn; rw [lastTime_zero, lastTime_zero, mul_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [lastTime_pos hn_pos, lastTime_pos hn_pos]

/-! ### Section 2: Step 2 & Proposition 3.4 (`thm:bw-1`, Bandwidth 1 with Temporal Uncertainty) -/

/-- Step 2 of Proposition 3.4: sensitivity of `(α ψ + ψ') * u_{τ, α}` with respect to `α`:
`‖(α ψ + ψ') * u_{τ, α} - (α₀ ψ + ψ') * u_{τ, α₀}‖_∞ ≤
  8 C (α₀ + Δ_α + 1) θ (Δ_α n / (α₀ - Δ_α))`. -/
theorem norm_convolution_bandAnsatzKernel_leakage_sub_le
    {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {n : ℕ} (τ : Fin n → ℝ) {q : Fin n → ℂ} (hq : ∀ k : Fin n, ‖q k‖ = 1)
    {α₀ Δ_α α θ : ℝ} (hα_low : 0 < α₀ - Δ_α) (hα_spec : |α - α₀| ≤ Δ_α)
    (hα : 0 < α) (hθ : 0 ≤ θ) :
    linftyNorm (fun t ↦
      MeasureTheory.convolution (bandAnsatzKernel ψ 1 α) (potential τ q α θ)
          (ContinuousLinearMap.mul ℂ ℂ) volume t -
        MeasureTheory.convolution (bandAnsatzKernel ψ 1 α₀) (potential τ q α₀ θ)
          (ContinuousLinearMap.mul ℂ ℂ) volume t) ≤
      8 * C * (α₀ + Δ_α + 1) * θ * (Δ_α * (n / (α₀ - Δ_α))) := by
  have hΔ_nn : 0 ≤ Δ_α := (abs_nonneg _).trans hα_spec
  have hα₀_pos : 0 < α₀ := by linarith
  have hα_le : α ≤ α₀ + Δ_α := by linarith [(abs_le.mp hα_spec).2]
  let L := ContinuousLinearMap.mul ℂ ℂ
  let Kα := bandAnsatzKernel ψ 1 α
  let Kα₀ := bandAnsatzKernel ψ 1 α₀
  let uα := potential τ q α θ
  let uα₀ := potential τ q α₀ θ
  have hKα_int : Integrable Kα := integrable_bandAnsatzKernel_one hψ α
  have hKα₀_int : Integrable Kα₀ := integrable_bandAnsatzKernel_one hψ α₀
  have hψ_int : Integrable ψ := integrable_of_isFreqCutoff hψ
  have huα_mem : MemLp uα ∞ volume := memLp_top_potential τ hq hα.le hθ
  have huα₀_mem : MemLp uα₀ ∞ volume := memLp_top_potential τ hq hα₀_pos.le hθ
  have hdu_mem : MemLp (fun y ↦ uα y - uα₀ y) ∞ volume := huα_mem.sub huα₀_mem
  have hsplit :
      (fun t ↦ MeasureTheory.convolution Kα uα L volume t -
          MeasureTheory.convolution Kα₀ uα₀ L volume t) =
        fun t ↦ MeasureTheory.convolution Kα (fun y ↦ uα y - uα₀ y) L volume t +
          ((α - α₀ : ℝ) : ℂ) * MeasureTheory.convolution ψ uα₀ L volume t := by
    ext t
    have ex1 : ConvolutionExistsAt Kα uα t L volume :=
      ConvolutionExists.of_memLp_memLp L (memLp_one_iff_integrable.mpr hKα_int) huα_mem t
    have ex2 : ConvolutionExistsAt Kα₀ uα₀ t L volume :=
      ConvolutionExists.of_memLp_memLp L (memLp_one_iff_integrable.mpr hKα₀_int) huα₀_mem t
    have ex3 : ConvolutionExistsAt Kα (fun y ↦ uα y - uα₀ y) t L volume :=
      ConvolutionExists.of_memLp_memLp L (memLp_one_iff_integrable.mpr hKα_int) hdu_mem t
    have ex4 : ConvolutionExistsAt ψ uα₀ t L volume :=
      ConvolutionExists.of_memLp_memLp L (memLp_one_iff_integrable.mpr hψ_int) huα₀_mem t
    have h1 : Integrable (fun x : ℝ ↦ Kα x * uα (t - x)) := by
      simpa [ConvolutionExistsAt, L] using ex1
    have h2 : Integrable (fun x : ℝ ↦ Kα₀ x * uα₀ (t - x)) := by
      simpa [ConvolutionExistsAt, L] using ex2
    have h3 : Integrable (fun x : ℝ ↦ Kα x * (uα (t - x) - uα₀ (t - x))) := by
      simpa [ConvolutionExistsAt, L] using ex3
    have h4 : Integrable (fun x : ℝ ↦ ψ x * uα₀ (t - x)) := by
      simpa [ConvolutionExistsAt, L] using ex4
    rw [MeasureTheory.convolution_mul, MeasureTheory.convolution_mul,
      MeasureTheory.convolution_mul, MeasureTheory.convolution_mul]
    rw [← integral_const_mul, ← integral_add h3 (h4.const_mul _), ← integral_sub h1 h2]
    congr 1 with x
    have hk_diff : Kα x - Kα₀ x = ((α - α₀ : ℝ) : ℂ) * ψ x := by
      simp only [Kα, Kα₀, bandAnsatzKernel_one]
      push_cast
      ring
    calc
      Kα x * uα (t - x) - Kα₀ x * uα₀ (t - x)
        = Kα x * (uα (t - x) - uα₀ (t - x)) + (Kα x - Kα₀ x) * uα₀ (t - x) := by ring
      _ = Kα x * (uα (t - x) - uα₀ (t - x)) + ((α - α₀ : ℝ) : ℂ) * (ψ x * uα₀ (t - x)) := by
          rw [hk_diff]; ring
  rw [hsplit]
  have hm1 : MemLp (MeasureTheory.convolution Kα (fun y ↦ uα y - uα₀ y) L volume) ∞ volume :=
    memLp_top_convolution_of_integrable hKα_int hdu_mem
  have hm2 : MemLp (fun t ↦ ((α - α₀ : ℝ) : ℂ) * MeasureTheory.convolution ψ uα₀ L volume t)
      ∞ volume :=
    (memLp_top_convolution_of_integrable hψ_int huα₀_mem).const_mul _
  have htri := linftyNorm_add_le hm1 hm2
  have hKα_l1 : ∫ x : ℝ, ‖Kα x‖ ≤ 4 * C * (α + 1) :=
    integral_norm_bandAnsatzKernel_one_le hψ hα.le
  have hdu_bd : linftyNorm (fun y ↦ uα y - uα₀ y) ≤ θ * Δ_α * ((n : ℝ) / (α₀ - Δ_α)) :=
    potential_leakage_linfty_bound τ hq hα_spec hα_low hθ
  have hb1 : linftyNorm (MeasureTheory.convolution Kα (fun y ↦ uα y - uα₀ y) L volume) ≤
      4 * C * (α₀ + Δ_α + 1) * θ * (Δ_α * ((n : ℝ) / (α₀ - Δ_α))) := by
    have hc1 := linftyNorm_convolution_le_integral_mul_linftyNorm hKα_int hdu_mem
    have hKα_le : ∫ x : ℝ, ‖Kα x‖ ≤ 4 * C * (α₀ + Δ_α + 1) := by
      refine hKα_l1.trans ?_
      gcongr
      exact mul_nonneg (by norm_num) hψ.pos.le
    have hdu_nn : 0 ≤ linftyNorm (fun y ↦ uα y - uα₀ y) := linftyNorm_nonneg _
    have hbd1 : (∫ x : ℝ, ‖Kα x‖) * linftyNorm (fun y ↦ uα y - uα₀ y) ≤
        (4 * C * (α₀ + Δ_α + 1)) * (θ * Δ_α * ((n : ℝ) / (α₀ - Δ_α))) :=
      mul_le_mul hKα_le hdu_bd hdu_nn (mul_nonneg (mul_nonneg (by norm_num) hψ.pos.le)
        (by linarith))
    refine hc1.trans (hbd1.trans_eq ?_)
    ring
  have hψ_l1 : ∫ x : ℝ, ‖ψ x‖ ≤ 4 * C := by
    have hpt : ∀ x : ℝ, ‖ψ x‖ ≤ C * Real.exp (-Real.sqrt |x|) := fun x ↦ hψ.norm_le x
    have hint := integral_mono hψ_int.norm (integrable_exp_neg_sqrt_abs.const_mul C) hpt
    refine hint.trans_eq ?_
    rw [integral_const_mul, integral_exp_neg_sqrt_abs]
    ring
  have huα₀_bd : linftyNorm uα₀ ≤ (n : ℝ) * θ :=
    linftyNorm_le_of_ae_bound (mul_nonneg (Nat.cast_nonneg n) hθ) huα₀_mem.aestronglyMeasurable
      (ae_of_all _ (norm_potential_le τ hq hα₀_pos.le hθ))
  have hb2 :
      linftyNorm (fun t ↦ ((α - α₀ : ℝ) : ℂ) * MeasureTheory.convolution ψ uα₀ L volume t) ≤
        4 * C * (α₀ + Δ_α + 1) * θ * (Δ_α * ((n : ℝ) / (α₀ - Δ_α))) := by
    rw [linftyNorm_smul_real]
    have hconv_ψ : linftyNorm (MeasureTheory.convolution ψ uα₀ L volume) ≤ 4 * C * ((n : ℝ) * θ) :=
      (linftyNorm_convolution_le_integral_mul_linftyNorm hψ_int huα₀_mem).trans
        (mul_le_mul hψ_l1 huα₀_bd (linftyNorm_nonneg _) (mul_nonneg (by norm_num) hψ.pos.le))
    have hα_ratio : 1 ≤ (α₀ + Δ_α + 1) / (α₀ - Δ_α) :=
      (one_le_div hα_low).mpr (by linarith)
    have hmul1 : |α - α₀| * linftyNorm (MeasureTheory.convolution ψ uα₀ L volume) ≤
        Δ_α * (4 * C * ((n : ℝ) * θ)) :=
      mul_le_mul hα_spec hconv_ψ (linftyNorm_nonneg _) hΔ_nn
    have hmul2 : Δ_α * (4 * C * ((n : ℝ) * θ)) ≤
        Δ_α * (4 * C * ((n : ℝ) * θ)) * ((α₀ + Δ_α + 1) / (α₀ - Δ_α)) :=
      le_mul_of_one_le_right (mul_nonneg hΔ_nn (mul_nonneg (mul_nonneg (by norm_num) hψ.pos.le)
        (mul_nonneg (Nat.cast_nonneg n) hθ))) hα_ratio
    refine (hmul1.trans hmul2).trans_eq ?_
    ring
  refine htri.trans ?_
  calc
    linftyNorm (MeasureTheory.convolution Kα (fun y ↦ uα y - uα₀ y) L volume) +
        linftyNorm (fun t ↦ ((α - α₀ : ℝ) : ℂ) * MeasureTheory.convolution ψ uα₀ L volume t)
      ≤ 4 * C * (α₀ + Δ_α + 1) * θ * (Δ_α * ((n : ℝ) / (α₀ - Δ_α))) +
          4 * C * (α₀ + Δ_α + 1) * θ * (Δ_α * ((n : ℝ) / (α₀ - Δ_α))) := add_le_add hb1 hb2
    _ = 8 * C * (α₀ + Δ_α + 1) * θ * (Δ_α * ((n : ℝ) / (α₀ - Δ_α))) := by ring

/-- Proposition 3.4 (`thm:bw-1` / `\eqref{eq_xa}`): bandwidth-`1` reconstruction bound under
both leakage uncertainty `|α - α₀| ≤ Δ_α` and spike-timing uncertainty `Δ_t = ∑ |t_j - t'_j|`.
Note: only `StrictMono τ'` and `∀ k, 0 ≤ τ' k` are required (generalizing `τ' k ≤ T`). -/
theorem prop_bandwidth_one
    {ψ : ℝ → ℂ} {C : ℝ} (hψ : IsFreqCutoff ψ C)
    {f fHat : ℝ → ℂ} (hf : HasFourierTransformL1 f fHat)
    {Δ₁ : ℝ} (hbw : HasApproxBandwidth fHat 1 Δ₁)
    {α₀ Δ_α α θ T : ℝ} (hα_low : 0 < α₀ - Δ_α) (hα_spec : |α - α₀| ≤ Δ_α)
    {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ} (hlif : IsLIFOutput f α θ T n τ q)
    {τ' : Fin n → ℝ} (hτ' : StrictMono τ') (hτ'_nn : ∀ k : Fin n, 0 ≤ τ' k) :
    let (T₁, T₂) := inferenceWindow
      (logUncertainty (pastCharge f α₀ Δ_α) (futureCharge f (lastTime τ) α₀ Δ_α) θ)
      α₀ Δ_α 1 T
    linftyNormOn (Set.Icc T₁ T₂) (fun t ↦ f t - bandAnsatz ψ 1 τ' q α₀ θ t) ≤
      Δ₁ + θ * (28 * C) * (α₀ + Δ_α + 1) *
        (1 + Δ_α * ((n : ℝ) / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ))) := by
  dsimp only
  have hΔ_nn : 0 ≤ Δ_α := (abs_nonneg _).trans hα_spec
  have hα₀_pos : 0 < α₀ := by linarith
  have hα_pos : 0 < α := hlif.alpha_pos
  have hθ_pos : 0 < θ := hlif.theta_pos
  have hC_pos : 0 < C := hψ.pos
  have hα_le : α ≤ α₀ + Δ_α := by linarith [(abs_le.mp hα_spec).2]
  let σ : ℝ := logUncertainty (pastCharge f α₀ Δ_α) (futureCharge f (lastTime τ) α₀ Δ_α) θ
  let s : Set ℝ := Set.Icc (inferenceWindow σ α₀ Δ_α 1 T).1 (inferenceWindow σ α₀ Δ_α 1 T).2
  let L := ContinuousLinearMap.mul ℂ ℂ
  let Kα := bandAnsatzKernel ψ 1 α
  let Kα₀ := bandAnsatzKernel ψ 1 α₀
  let uα := potential τ q α θ
  let uα₀ := potential τ q α₀ θ
  let u'α₀ := potential τ' q α₀ θ
  have hKα_int : Integrable Kα := integrable_bandAnsatzKernel_one hψ α
  have hKα₀_int : Integrable Kα₀ := integrable_bandAnsatzKernel_one hψ α₀
  have huα_mem : MemLp uα ∞ volume := memLp_top_potential τ hlif.norm_phase hα_pos.le hθ_pos.le
  have huα₀_mem : MemLp uα₀ ∞ volume :=
    memLp_top_potential τ hlif.norm_phase hα₀_pos.le hθ_pos.le
  have hu'α₀_mem : MemLp u'α₀ ∞ volume :=
    memLp_top_potential τ' hlif.norm_phase hα₀_pos.le hθ_pos.le
  have hdu'_mem : MemLp (fun y ↦ uα₀ y - u'α₀ y) ∞ volume := huα₀_mem.sub hu'α₀_mem
  have h1_mem : MemLp (fun t ↦ f t - MeasureTheory.convolution Kα uα L volume t) ∞
      (volume.restrict s) :=
    (hf.memLp_top.sub (memLp_top_convolution_of_integrable hKα_int huα_mem)).restrict s
  have h2_mem : MemLp (fun t ↦ MeasureTheory.convolution Kα uα L volume t -
      MeasureTheory.convolution Kα₀ uα₀ L volume t) ∞ (volume.restrict s) :=
    ((memLp_top_convolution_of_integrable hKα_int huα_mem).sub
      (memLp_top_convolution_of_integrable hKα₀_int huα₀_mem)).restrict s
  have h3_mem : MemLp (MeasureTheory.convolution Kα₀ (fun y ↦ uα₀ y - u'α₀ y) L volume) ∞
      (volume.restrict s) :=
    (memLp_top_convolution_of_integrable hKα₀_int hdu'_mem).restrict s
  have hsplit : (fun t ↦ f t - bandAnsatz ψ 1 τ' q α₀ θ t) =
      fun t ↦
        ((f t - MeasureTheory.convolution Kα uα L volume t) +
          (MeasureTheory.convolution Kα uα L volume t -
            MeasureTheory.convolution Kα₀ uα₀ L volume t)) +
          MeasureTheory.convolution Kα₀ (fun y ↦ uα₀ y - u'α₀ y) L volume t := by
    ext t
    rw [bandAnsatz_eq_convolution_potential hKα₀_int hτ' q hα₀_pos.le θ t]
    have ex1 : ConvolutionExistsAt Kα₀ uα₀ t L volume :=
      ConvolutionExists.of_memLp_memLp L (memLp_one_iff_integrable.mpr hKα₀_int) huα₀_mem t
    have ex2 : ConvolutionExistsAt Kα₀ u'α₀ t L volume :=
      ConvolutionExists.of_memLp_memLp L (memLp_one_iff_integrable.mpr hKα₀_int) hu'α₀_mem t
    have hi1 : Integrable (fun x : ℝ ↦ Kα₀ x * uα₀ (t - x)) := by
      simpa [ConvolutionExistsAt, L] using ex1
    have hi2 : Integrable (fun x : ℝ ↦ Kα₀ x * u'α₀ (t - x)) := by
      simpa [ConvolutionExistsAt, L] using ex2
    have hconv_sub :
        MeasureTheory.convolution Kα₀ uα₀ L volume t -
            MeasureTheory.convolution Kα₀ u'α₀ L volume t =
          MeasureTheory.convolution Kα₀ (fun y ↦ uα₀ y - u'α₀ y) L volume t := by
      rw [MeasureTheory.convolution_mul, MeasureTheory.convolution_mul,
        MeasureTheory.convolution_mul, ← integral_sub hi1 hi2]
      congr 1 with x
      ring
    rw [← hconv_sub]
    ring
  rw [hsplit]
  have htri1 := linftyNormOn_add_le (h1_mem.add h2_mem) h3_mem
  have htri2 := linftyNormOn_add_le h1_mem h2_mem
  have hstep1 :
      linftyNormOn s (fun t ↦ f t - MeasureTheory.convolution Kα uα L volume t) ≤
        Δ₁ + θ * (28 * C) * (α₀ + Δ_α + 1) * 1 := by
    have hpr := perfect_reconstruction_bound hψ hf hbw hΔ_nn hα_low hα_spec hlif
    have hle : Δ₁ + 28 * C * (α + 1) * θ ≤ Δ₁ + θ * (28 * C) * (α₀ + Δ_α + 1) * 1 := by
      have hmul : 28 * C * (α + 1) * θ ≤ 28 * C * (α₀ + Δ_α + 1) * θ := by
        gcongr
      linarith
    exact hpr.trans hle
  have hstep2 :
      linftyNormOn s (fun t ↦ MeasureTheory.convolution Kα uα L volume t -
          MeasureTheory.convolution Kα₀ uα₀ L volume t) ≤
        θ * (28 * C) * (α₀ + Δ_α + 1) * (Δ_α * ((n : ℝ) / (α₀ - Δ_α))) := by
    have hm := (memLp_top_convolution_of_integrable hKα_int huα_mem).sub
      (memLp_top_convolution_of_integrable hKα₀_int huα₀_mem)
    have hle1 := (linftyNormOn_le_linftyNorm s hm).trans
      (norm_convolution_bandAnsatzKernel_leakage_sub_le hψ τ hlif.norm_phase hα_low hα_spec
        hα_pos hθ_pos.le)
    have hfac_nn : 0 ≤ (α₀ + Δ_α + 1) * θ * (Δ_α * ((n : ℝ) / (α₀ - Δ_α))) := by positivity
    refine hle1.trans ?_
    calc
      8 * C * (α₀ + Δ_α + 1) * θ * (Δ_α * ((n : ℝ) / (α₀ - Δ_α)))
        = (8 * C) * ((α₀ + Δ_α + 1) * θ * (Δ_α * ((n : ℝ) / (α₀ - Δ_α)))) := by ring
      _ ≤ (28 * C) * ((α₀ + Δ_α + 1) * θ * (Δ_α * ((n : ℝ) / (α₀ - Δ_α)))) := by
          gcongr
          linarith
      _ = θ * (28 * C) * (α₀ + Δ_α + 1) * (Δ_α * ((n : ℝ) / (α₀ - Δ_α))) := by ring
  have hstep3 :
      linftyNormOn s (MeasureTheory.convolution Kα₀ (fun y ↦ uα₀ y - u'α₀ y) L volume) ≤
        θ * (28 * C) * (α₀ + Δ_α + 1) * (spikeUncertainty τ τ' * (α₀ + (n : ℝ))) := by
    have hm := memLp_top_convolution_of_integrable hKα₀_int hdu'_mem
    have hτ_nn : ∀ k : Fin n, 0 ≤ τ k := fun k ↦ (hlif.times_pos k).le
    have hconv := (linftyNormOn_le_linftyNorm s hm).trans
      (linftyNorm_convolution_bandAnsatzKernel_potential_sub_le hψ τ τ' hlif.strictMono_times
        hτ' hτ_nn hτ'_nn hlif.norm_phase hα₀_pos hθ_pos.le)
    have hwa :
        wienerCutoffConst * (α₀ + 1) * C * (spikeUncertainty τ τ' * θ * (α₀ + 4 * (n : ℝ))) ≤
          θ * (28 * C) * (α₀ + Δ_α + 1) * (spikeUncertainty τ τ' * (α₀ + (n : ℝ))) := by
      rw [wienerCutoffConst_def]
      have hα_bd : α₀ + 1 ≤ α₀ + Δ_α + 1 := by linarith
      have hn_bd : α₀ + 4 * (n : ℝ) ≤ 4 * (α₀ + (n : ℝ)) := by linarith
      have hsu_nn : 0 ≤ spikeUncertainty τ τ' := spikeUncertainty_nonneg τ τ'
      have h1 : 7 * (α₀ + 1) * C * (spikeUncertainty τ τ' * θ * (α₀ + 4 * (n : ℝ))) ≤
          7 * (α₀ + Δ_α + 1) * C * (spikeUncertainty τ τ' * θ * (4 * (α₀ + (n : ℝ)))) := by
        gcongr
      refine h1.trans_eq ?_
      ring
    exact hconv.trans hwa
  refine htri1.trans ?_
  calc
    linftyNormOn s (fun t ↦ (f t - MeasureTheory.convolution Kα uα L volume t) +
          (MeasureTheory.convolution Kα uα L volume t -
            MeasureTheory.convolution Kα₀ uα₀ L volume t)) +
        linftyNormOn s (MeasureTheory.convolution Kα₀ (fun y ↦ uα₀ y - u'α₀ y) L volume)
      ≤ (linftyNormOn s (fun t ↦ f t - MeasureTheory.convolution Kα uα L volume t) +
          linftyNormOn s (fun t ↦ MeasureTheory.convolution Kα uα L volume t -
            MeasureTheory.convolution Kα₀ uα₀ L volume t)) +
          linftyNormOn s (MeasureTheory.convolution Kα₀ (fun y ↦ uα₀ y - u'α₀ y) L volume) :=
        add_le_add htri2 le_rfl
    _ ≤ (Δ₁ + θ * (28 * C) * (α₀ + Δ_α + 1) * 1 +
          θ * (28 * C) * (α₀ + Δ_α + 1) * (Δ_α * ((n : ℝ) / (α₀ - Δ_α)))) +
          θ * (28 * C) * (α₀ + Δ_α + 1) * (spikeUncertainty τ τ' * (α₀ + (n : ℝ))) :=
        add_le_add (add_le_add hstep1 hstep2) hstep3
    _ = Δ₁ + θ * (28 * C) * (α₀ + Δ_α + 1) *
          (1 + Δ_α * ((n : ℝ) / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ))) := by
        ring

/-! ### Section 3: Theorem 3.5 (`thm:main_plus`) and Theorem 2.1 (`thm:main`) -/

/-- General-bandwidth version of Proposition 3.4 parameterized by an arbitrary frequency cut-off
`(ψ, C₀)` satisfying `IsFreqCutoff ψ C₀` (Section 3.3, `\label{thm:main_plus}`, `\eqref{eq_xc}`). -/
theorem main_plus_cutoff
    {ψ : ℝ → ℂ} {C₀ : ℝ} (hψ : IsFreqCutoff ψ C₀)
    {f fHat : ℝ → ℂ} (hf : HasFourierTransformL1 f fHat)
    {Ω : ℝ} (hΩ : 0 < Ω) {α₀ Δ_α α θ T : ℝ}
    (hbw : HasApproxBandwidth fHat Ω θ)
    (hα_low : 0 < α₀ - Δ_α) (hα_spec : |α - α₀| ≤ Δ_α)
    {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ} (hlif : IsLIFOutput f α θ T n τ q)
    {τ' : Fin n → ℝ} (hτ' : StrictMono τ') (hτ'_nn : ∀ k : Fin n, 0 ≤ τ' k) :
    let (T₁, T₂) := inferenceWindow
      (logUncertainty (pastCharge f α₀ Δ_α) (futureCharge f (lastTime τ) α₀ Δ_α) θ)
      α₀ Δ_α Ω T
    linftyNormOn (Set.Icc T₁ T₂) (fun t ↦ f t - bandAnsatz ψ Ω τ' q α₀ θ t) ≤
      max 1 (28 * C₀) * θ *
        (1 + (α₀ + Δ_α + Ω) *
          (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω))) := by
  dsimp only
  have hΔ_nn : 0 ≤ Δ_α := (abs_nonneg _).trans hα_spec
  have hα₀_nn : 0 ≤ α₀ := by linarith
  have hθ_pos : 0 < θ := hlif.theta_pos
  have hC₀_pos : 0 < C₀ := hψ.pos
  let pu : ℝ := pastCharge f α₀ Δ_α
  let fu : ℝ := futureCharge f (lastTime τ) α₀ Δ_α
  let σ : ℝ := logUncertainty pu fu θ
  let f_t : ℝ → ℂ := fun x ↦ (Ω : ℂ)⁻¹ * f (x / Ω)
  let fHat_t : ℝ → ℂ := fun ξ ↦ fHat (Ω * ξ)
  let τ_t : Fin n → ℝ := fun k ↦ Ω * τ k
  let τ'_t : Fin n → ℝ := fun k ↦ Ω * τ' k
  have hf_t : HasFourierTransformL1 f_t fHat_t := hf.rescale hΩ
  have hbw_t : HasApproxBandwidth fHat_t 1 (θ / Ω) := hbw.rescale hΩ
  have hα_low_t : 0 < α₀ / Ω - Δ_α / Ω := by
    rw [← sub_div]
    exact div_pos hα_low hΩ
  have hα_spec_t : |α / Ω - α₀ / Ω| ≤ Δ_α / Ω := by
    rw [← sub_div, abs_div, abs_of_pos hΩ]
    exact div_le_div_of_nonneg_right hα_spec hΩ.le
  have hlif_t : IsLIFOutput f_t (α / Ω) θ (Ω * T) n τ_t q :=
    (IsLIFOutput.rescale hΩ).mp hlif
  have hτ'_t : StrictMono τ'_t := fun i j hij ↦ mul_lt_mul_of_pos_left (hτ' hij) hΩ
  have hτ'_nn_t : ∀ k : Fin n, 0 ≤ τ'_t k := fun k ↦ mul_nonneg hΩ.le (hτ'_nn k)
  have hpb := prop_bandwidth_one hψ hf_t hbw_t hα_low_t hα_spec_t hlif_t hτ'_t hτ'_nn_t
  have hpu_t : pastCharge f_t (α₀ / Ω) (Δ_α / Ω) = pu := pastCharge_rescale hΩ
  have hfu_t : futureCharge f_t (lastTime τ_t) (α₀ / Ω) (Δ_α / Ω) = fu := by
    rw [lastTime_rescale]
    exact futureCharge_rescale hΩ
  have hσ_t :
      logUncertainty (pastCharge f_t (α₀ / Ω) (Δ_α / Ω))
          (futureCharge f_t (lastTime τ_t) (α₀ / Ω) (Δ_α / Ω)) θ = σ := by
    rw [hpu_t, hfu_t]
  have hwin1 :
      (inferenceWindow σ (α₀ / Ω) (Δ_α / Ω) 1 (Ω * T)).1 =
        Ω * (inferenceWindow σ α₀ Δ_α Ω T).1 := by
    simp only [inferenceWindow_def]
    field_simp [hΩ.ne', hα_low.ne']
  have hwin2 :
      (inferenceWindow σ (α₀ / Ω) (Δ_α / Ω) 1 (Ω * T)).2 =
        Ω * (inferenceWindow σ α₀ Δ_α Ω T).2 := by
    simp only [inferenceWindow_def]
    field_simp [hΩ.ne']
  dsimp only at hpb
  rw [hσ_t, hwin1, hwin2] at hpb
  have hlhs_eq :
      linftyNormOn
          (Set.Icc (inferenceWindow σ α₀ Δ_α Ω T).1 (inferenceWindow σ α₀ Δ_α Ω T).2)
          (fun t ↦ f t - bandAnsatz ψ Ω τ' q α₀ θ t) =
        Ω * linftyNormOn
          (Set.Icc (Ω * (inferenceWindow σ α₀ Δ_α Ω T).1)
            (Ω * (inferenceWindow σ α₀ Δ_α Ω T).2))
          (fun x ↦ f_t x - bandAnsatz ψ 1 τ'_t q (α₀ / Ω) θ x) := by
    have hfun : (fun t ↦ f t - bandAnsatz ψ Ω τ' q α₀ θ t) =
        fun t ↦ (Ω : ℂ) * (f_t (Ω * t) - bandAnsatz ψ 1 τ'_t q (α₀ / Ω) θ (Ω * t)) := by
      ext t
      have hf_eq : (Ω : ℂ) * f_t (Ω * t) = f t := by
        dsimp only [f_t]
        rw [mul_div_cancel_left₀ t hΩ.ne', ← mul_assoc,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hΩ.ne'), one_mul]
      have hba_eq : (Ω : ℂ) * bandAnsatz ψ 1 τ'_t q (α₀ / Ω) θ (Ω * t) =
          bandAnsatz ψ Ω τ' q α₀ θ t :=
        bandAnsatz_rescale hψ hΩ hτ' q hα₀_nn θ t
      rw [mul_sub, hf_eq, hba_eq]
    rw [hfun, linftyNormOn_smul_real, abs_of_pos hΩ,
      linftyNormOn_Icc_comp_mul hΩ (fun x ↦ f_t x - bandAnsatz ψ 1 τ'_t q (α₀ / Ω) θ x)]
  rw [hlhs_eq]
  have hmul_pb := mul_le_mul_of_nonneg_left hpb hΩ.le
  have hrhs_eq :
      Ω * (θ / Ω + θ * (28 * C₀) * (α₀ / Ω + Δ_α / Ω + 1) *
          (1 + (Δ_α / Ω) * ((n : ℝ) / (α₀ / Ω - Δ_α / Ω)) +
            spikeUncertainty τ_t τ'_t * (α₀ / Ω + (n : ℝ)))) =
        θ + (28 * C₀) * θ * (α₀ + Δ_α + Ω) *
          (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω)) := by
    rw [spikeUncertainty_rescale Ω hΩ.le τ τ']
    field_simp [hΩ.ne', hα_low.ne']
  rw [hrhs_eq] at hmul_pb
  refine hmul_pb.trans ?_
  let K : ℝ := max 1 (28 * C₀)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 28 * C₀ ≤ K := le_max_right _ _
  have hfac_nn :
      0 ≤ (α₀ + Δ_α + Ω) *
        (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω)) := by
    have hsu_nn : 0 ≤ spikeUncertainty τ τ' := spikeUncertainty_nonneg τ τ'
    positivity
  calc
    θ + (28 * C₀) * θ * (α₀ + Δ_α + Ω) *
        (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω))
      = 1 * θ + (28 * C₀) * (θ * ((α₀ + Δ_α + Ω) *
          (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω)))) := by
        ring
    _ ≤ K * θ + K * (θ * ((α₀ + Δ_α + Ω) *
          (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω)))) := by
        gcongr
    _ = K * θ *
          (1 + (α₀ + Δ_α + Ω) *
            (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω))) := by
        ring

/-- Parameterized version of Theorem 2.1 (`thm:main` / `\eqref{eq_xc_0}`) for `1 ≤ Ω`. -/
theorem main_theorem_cutoff
    {ψ : ℝ → ℂ} {C₀ : ℝ} (hψ : IsFreqCutoff ψ C₀)
    {f fHat : ℝ → ℂ} (hf : HasFourierTransformL1 f fHat)
    {Ω : ℝ} (hΩ : 1 ≤ Ω) {α₀ Δ_α α θ T : ℝ}
    (hbw : HasApproxBandwidth fHat Ω θ)
    (hα_low : 0 < α₀ - Δ_α) (hα_spec : |α - α₀| ≤ Δ_α)
    {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ} (hlif : IsLIFOutput f α θ T n τ q)
    {τ' : Fin n → ℝ} (hτ' : StrictMono τ') (hτ'_nn : ∀ k : Fin n, 0 ≤ τ' k) :
    let (T₁, T₂) := inferenceWindow
      (logUncertainty (pastCharge f α₀ Δ_α) (futureCharge f (lastTime τ) α₀ Δ_α) θ)
      α₀ Δ_α Ω T
    linftyNormOn (Set.Icc T₁ T₂) (fun t ↦ f t - bandAnsatz ψ Ω τ' q α₀ θ t) ≤
      (2 * max 1 (28 * C₀)) * θ * (α₀ + Δ_α + Ω) *
        (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω)) := by
  have hΩ_pos : 0 < Ω := lt_of_lt_of_le zero_lt_one hΩ
  have hΔ_nn : 0 ≤ Δ_α := (abs_nonneg _).trans hα_spec
  have hbase := main_plus_cutoff hψ hf hΩ_pos hbw hα_low hα_spec hlif hτ' hτ'_nn
  have h1 : 1 ≤ α₀ + Δ_α + Ω := by linarith
  have hsu_nn : 0 ≤ spikeUncertainty τ τ' := spikeUncertainty_nonneg τ τ'
  have h2 : 1 ≤ 1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) +
      spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω) := by
    have hnn1 : 0 ≤ (n : ℝ) * (Δ_α / (α₀ - Δ_α)) := by positivity
    have hnn2 : 0 ≤ spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω) := by
      refine mul_nonneg hsu_nn ?_
      have hα₀ : 0 < α₀ := by linarith
      positivity
    linarith
  have h12 : 1 ≤ (α₀ + Δ_α + Ω) *
      (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω)) :=
    one_le_mul_of_one_le_of_one_le h1 h2
  have hK_nn : 0 ≤ max 1 (28 * C₀) := le_trans zero_le_one (le_max_left _ _)
  have hθ_nn : 0 ≤ θ := hlif.theta_pos.le
  refine hbase.trans ?_
  have hle : max 1 (28 * C₀) * θ * (1 + (α₀ + Δ_α + Ω) *
      (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω))) ≤
      max 1 (28 * C₀) * θ * (2 * ((α₀ + Δ_α + Ω) *
        (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω)))) := by
    gcongr
    linarith
  exact hle.trans_eq (by ring)

/-- Parameterized simplified estimate `\eqref{eq_xc_simple}` under `1 ≤ Ω` and `α₀ + Δ_α ≤ Ω`. -/
theorem main_theorem_simple_cutoff
    {ψ : ℝ → ℂ} {C₀ : ℝ} (hψ : IsFreqCutoff ψ C₀)
    {f fHat : ℝ → ℂ} (hf : HasFourierTransformL1 f fHat)
    {Ω : ℝ} (hΩ : 1 ≤ Ω) {α₀ Δ_α α θ T : ℝ}
    (hbw : HasApproxBandwidth fHat Ω θ)
    (hα_low : 0 < α₀ - Δ_α) (hα_spec : |α - α₀| ≤ Δ_α) (hunder : α₀ + Δ_α ≤ Ω)
    {n : ℕ} {τ : Fin n → ℝ} {q : Fin n → ℂ} (hlif : IsLIFOutput f α θ T n τ q)
    {τ' : Fin n → ℝ} (hτ' : StrictMono τ') (hτ'_nn : ∀ k : Fin n, 0 ≤ τ' k) :
    let (T₁, T₂) := inferenceWindow
      (logUncertainty (pastCharge f α₀ Δ_α) (futureCharge f (lastTime τ) α₀ Δ_α) θ)
      α₀ Δ_α Ω T
    linftyNormOn (Set.Icc T₁ T₂) (fun t ↦ f t - bandAnsatz ψ Ω τ' q α₀ θ t) ≤
      (8 * max 1 (28 * C₀)) * θ * Ω *
        (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (n : ℝ) * Ω) := by
  have hmain := main_theorem_cutoff hψ hf hΩ hbw hα_low hα_spec hlif hτ' hτ'_nn
  have hΔ_nn : 0 ≤ Δ_α := (abs_nonneg _).trans hα_spec
  have hΩ_pos : 0 < Ω := lt_of_lt_of_le zero_lt_one hΩ
  have hsu_nn : 0 ≤ spikeUncertainty τ τ' := spikeUncertainty_nonneg τ τ'
  have hsum_α : α₀ + Δ_α + Ω ≤ 2 * Ω := by linarith
  have hspike : spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω) ≤
      2 * (spikeUncertainty τ τ' * (n : ℝ) * Ω) := by
    by_cases hn : n = 0
    · subst hn
      have hsu0 : spikeUncertainty τ τ' = 0 := by simp [spikeUncertainty_def]
      simp [hsu0]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hα_le_nΩ : α₀ ≤ (n : ℝ) * Ω := by
        have h1 : α₀ ≤ Ω := by linarith
        have h2 : Ω ≤ (n : ℝ) * Ω := le_mul_of_one_le_left hΩ_pos.le hn1
        exact h1.trans h2
      have hbd : α₀ + (n : ℝ) * Ω ≤ 2 * ((n : ℝ) * Ω) := by linarith
      calc
        spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω)
          ≤ spikeUncertainty τ τ' * (2 * ((n : ℝ) * Ω)) :=
            mul_le_mul_of_nonneg_left hbd hsu_nn
        _ = 2 * (spikeUncertainty τ τ' * (n : ℝ) * Ω) := by ring
  have hbr :
      1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω) ≤
        2 * (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (n : ℝ) * Ω) := by
    have hnn1 : 0 ≤ (n : ℝ) * (Δ_α / (α₀ - Δ_α)) := by positivity
    linarith
  have hbr_nn :
      0 ≤ 1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω) := by
    have hα₀ : 0 < α₀ := by linarith
    have hnn1 : 0 ≤ (n : ℝ) * (Δ_α / (α₀ - Δ_α)) := by positivity
    have hnn2 : 0 ≤ spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω) := mul_nonneg hsu_nn (by positivity)
    linarith
  have hKθ_nn : 0 ≤ (2 * max 1 (28 * C₀)) * θ :=
    mul_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left _ _)))
      hlif.theta_pos.le
  refine hmain.trans ?_
  calc
    (2 * max 1 (28 * C₀)) * θ * (α₀ + Δ_α + Ω) *
        (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω))
      ≤ (2 * max 1 (28 * C₀)) * θ * (2 * Ω) *
          (2 * (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (n : ℝ) * Ω)) := by
        gcongr
    _ = (8 * max 1 (28 * C₀)) * θ * Ω *
          (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (n : ℝ) * Ω) := by
        ring

/-- Theorem 3.5 (`thm:main_plus`, `\eqref{eq_xc}`) for all target bandwidths `Ω > 0`, using the
fixed Gevrey frequency cut-off `gevreyFreqCutoff` and a genuine absolute constant `C > 0`. -/
theorem main_plus :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f fHat : ℝ → ℂ), HasFourierTransformL1 f fHat →
      ∀ (Ω α₀ Δ_α α θ T : ℝ), 0 < Ω →
      HasApproxBandwidth fHat Ω θ →
      0 < α₀ - Δ_α → |α - α₀| ≤ Δ_α →
      ∀ (n : ℕ) (τ : Fin n → ℝ) (q : Fin n → ℂ),
      IsLIFOutput f α θ T n τ q →
      ∀ (τ' : Fin n → ℝ), StrictMono τ' → (∀ k : Fin n, 0 ≤ τ' k) →
      let (T₁, T₂) := inferenceWindow
        (logUncertainty (pastCharge f α₀ Δ_α) (futureCharge f (lastTime τ) α₀ Δ_α) θ)
        α₀ Δ_α Ω T
      linftyNormOn (Set.Icc T₁ T₂)
          (fun t ↦ f t - bandAnsatz gevreyFreqCutoff Ω τ' q α₀ θ t) ≤
        C * θ * (1 + (α₀ + Δ_α + Ω) *
          (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω))) := by
  obtain ⟨C₀, hψ⟩ := exists_isFreqCutoff_gevreyFreqCutoff
  refine ⟨max 1 (28 * C₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro f fHat hf Ω α₀ Δ_α α θ T hΩ hbw hα_low hα_spec n τ q hlif τ' hτ' hτ'_nn
  exact main_plus_cutoff hψ hf hΩ hbw hα_low hα_spec hlif hτ' hτ'_nn

/-- Theorem 3.5 (`thm:main_plus`, `\eqref{eq_xc_plus}`) when `1 ≤ Ω`. -/
theorem main_plus_of_one_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f fHat : ℝ → ℂ), HasFourierTransformL1 f fHat →
      ∀ (Ω α₀ Δ_α α θ T : ℝ), 1 ≤ Ω →
      HasApproxBandwidth fHat Ω θ →
      0 < α₀ - Δ_α → |α - α₀| ≤ Δ_α →
      ∀ (n : ℕ) (τ : Fin n → ℝ) (q : Fin n → ℂ),
      IsLIFOutput f α θ T n τ q →
      ∀ (τ' : Fin n → ℝ), StrictMono τ' → (∀ k : Fin n, 0 ≤ τ' k) →
      let (T₁, T₂) := inferenceWindow
        (logUncertainty (pastCharge f α₀ Δ_α) (futureCharge f (lastTime τ) α₀ Δ_α) θ)
        α₀ Δ_α Ω T
      linftyNormOn (Set.Icc T₁ T₂)
          (fun t ↦ f t - bandAnsatz gevreyFreqCutoff Ω τ' q α₀ θ t) ≤
        C * θ * (α₀ + Δ_α + Ω) *
          (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω)) := by
  obtain ⟨C₀, hψ⟩ := exists_isFreqCutoff_gevreyFreqCutoff
  refine ⟨2 * max 1 (28 * C₀), by positivity, ?_⟩
  intro f fHat hf Ω α₀ Δ_α α θ T hΩ hbw hα_low hα_spec n τ q hlif τ' hτ' hτ'_nn
  exact main_theorem_cutoff hψ hf hΩ hbw hα_low hα_spec hlif hτ' hτ'_nn

/-- **Theorem 2.1 (`thm:main`, `\eqref{eq_xc_0}`)**: main reconstruction guarantee for the
bandwidth-based Ansatz `bandAnsatz gevreyFreqCutoff Ω τ' q α₀ θ` with an absolute constant `C > 0`.
Only `StrictMono τ'` and `∀ k, 0 ≤ τ' k` are used (generalizing `τ' k ≤ T`). -/
theorem main_theorem :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f fHat : ℝ → ℂ), HasFourierTransformL1 f fHat →
      ∀ (Ω α₀ Δ_α α θ T : ℝ), 1 ≤ Ω →
      HasApproxBandwidth fHat Ω θ →
      0 < α₀ - Δ_α → |α - α₀| ≤ Δ_α →
      ∀ (n : ℕ) (τ : Fin n → ℝ) (q : Fin n → ℂ),
      IsLIFOutput f α θ T n τ q →
      ∀ (τ' : Fin n → ℝ), StrictMono τ' → (∀ k : Fin n, 0 ≤ τ' k) →
      let (T₁, T₂) := inferenceWindow
        (logUncertainty (pastCharge f α₀ Δ_α) (futureCharge f (lastTime τ) α₀ Δ_α) θ)
        α₀ Δ_α Ω T
      linftyNormOn (Set.Icc T₁ T₂)
          (fun t ↦ f t - bandAnsatz gevreyFreqCutoff Ω τ' q α₀ θ t) ≤
        C * θ * (α₀ + Δ_α + Ω) *
          (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (α₀ + (n : ℝ) * Ω)) :=
  main_plus_of_one_le

/-- **Simplified main estimate (`\eqref{eq_xc_simple}`)**: under `α₀ + Δ_α ≤ Ω`
(`\eqref{eq_under}`), `‖f - f_Ω‖_{L^∞[T₁, T₂]} ≤ C θ Ω [1 + n Δ_α / (α₀ - Δ_α) + Δ_t n Ω]` for
an absolute constant `C > 0`. -/
theorem main_theorem_simple :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f fHat : ℝ → ℂ), HasFourierTransformL1 f fHat →
      ∀ (Ω α₀ Δ_α α θ T : ℝ), 1 ≤ Ω →
      HasApproxBandwidth fHat Ω θ →
      0 < α₀ - Δ_α → |α - α₀| ≤ Δ_α → α₀ + Δ_α ≤ Ω →
      ∀ (n : ℕ) (τ : Fin n → ℝ) (q : Fin n → ℂ),
      IsLIFOutput f α θ T n τ q →
      ∀ (τ' : Fin n → ℝ), StrictMono τ' → (∀ k : Fin n, 0 ≤ τ' k) →
      let (T₁, T₂) := inferenceWindow
        (logUncertainty (pastCharge f α₀ Δ_α) (futureCharge f (lastTime τ) α₀ Δ_α) θ)
        α₀ Δ_α Ω T
      linftyNormOn (Set.Icc T₁ T₂)
          (fun t ↦ f t - bandAnsatz gevreyFreqCutoff Ω τ' q α₀ θ t) ≤
        C * θ * Ω *
          (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ τ' * (n : ℝ) * Ω) := by
  obtain ⟨C₀, hψ⟩ := exists_isFreqCutoff_gevreyFreqCutoff
  refine ⟨8 * max 1 (28 * C₀), by positivity, ?_⟩
  intro f fHat hf Ω α₀ Δ_α α θ T hΩ hbw hα_low hα_spec hunder n τ q hlif τ' hτ' hτ'_nn
  exact main_theorem_simple_cutoff hψ hf hΩ hbw hα_low hα_spec hunder hlif hτ' hτ'_nn

/-! ### Section 4: Model-Agnostic Inverse Stability (`coro_1`, Theorem 2.2) -/

/-- Model-class conditions `(M1)` and `(M2)` from Section 2.5 of Carbajal–Romero
(`arXiv:2412.12994`):
- `(M1)`: `Ω ≥ 1`, and every `f ∈ 𝒞` admits an `L¹` Fourier transform `fHat` with approximate
  bandwidth `Ω` at tolerance `θ`;
- `(M2)`: every `f ∈ 𝒞` has past charge `≤ Δ_C` and future charge `≤ Δ_C` after its LIF output's
  last firing time on `[0, T]`. -/
def IsModelClass (𝒞 : Set (ℝ → ℂ)) (α₀ Δ_α α θ T Δ_C Ω : ℝ) : Prop :=
  1 ≤ Ω ∧
    (∀ f ∈ 𝒞, ∃ fHat : ℝ → ℂ, HasFourierTransformL1 f fHat ∧ HasApproxBandwidth fHat Ω θ) ∧
    (∀ f ∈ 𝒞, pastCharge f α₀ Δ_α ≤ Δ_C ∧
      ∀ (n : ℕ) (τ : Fin n → ℝ) (q : Fin n → ℂ),
        IsLIFOutput f α θ T n τ q → futureCharge f (lastTime τ) α₀ Δ_α ≤ Δ_C)

theorem isModelClass_def (𝒞 : Set (ℝ → ℂ)) (α₀ Δ_α α θ T Δ_C Ω : ℝ) :
    IsModelClass 𝒞 α₀ Δ_α α θ T Δ_C Ω =
      (1 ≤ Ω ∧
        (∀ f ∈ 𝒞, ∃ fHat : ℝ → ℂ, HasFourierTransformL1 f fHat ∧ HasApproxBandwidth fHat Ω θ) ∧
        (∀ f ∈ 𝒞, pastCharge f α₀ Δ_α ≤ Δ_C ∧
          ∀ (n : ℕ) (τ : Fin n → ℝ) (q : Fin n → ℂ),
            IsLIFOutput f α θ T n τ q → futureCharge f (lastTime τ) α₀ Δ_α ≤ Δ_C)) := rfl

@[simp, grind =]
theorem isModelClass_iff {𝒞 : Set (ℝ → ℂ)} {α₀ Δ_α α θ T Δ_C Ω : ℝ} :
    IsModelClass 𝒞 α₀ Δ_α α θ T Δ_C Ω ↔
      1 ≤ Ω ∧
        (∀ f ∈ 𝒞, ∃ fHat : ℝ → ℂ, HasFourierTransformL1 f fHat ∧ HasApproxBandwidth fHat Ω θ) ∧
        (∀ f ∈ 𝒞, pastCharge f α₀ Δ_α ≤ Δ_C ∧
          ∀ (n : ℕ) (τ : Fin n → ℝ) (q : Fin n → ℂ),
            IsLIFOutput f α θ T n τ q → futureCharge f (lastTime τ) α₀ Δ_α ≤ Δ_C) := Iff.rfl

/-- **Theorem 2.2 (`coro_1`, `\eqref{eq_fii}`)**: model-agnostic inverse stability of LIF
encoding. Any two signals `f₁, f₂ ∈ 𝒞` satisfying `(M1)`–`(M2)` that produce `n` spikes at times
`τ₁, τ₂` with identical firing phases `q` under a sampler with `α ∈ [α₀ - Δ_α, α₀ + Δ_α]` and
`α₀ + Δ_α ≤ Ω` satisfy
`‖f₁ - f₂‖_{L^∞[T₁, T₂]} ≤ C θ Ω [1 + n Δ_α / (α₀ - Δ_α) + Δ_t n Ω]`
for an absolute constant `C > 0`. -/
theorem model_encoding_stability :
    ∃ C : ℝ, 0 < C ∧
      ∀ (𝒞 : Set (ℝ → ℂ)) (α₀ Δ_α α θ T Δ_C Ω : ℝ),
      IsModelClass 𝒞 α₀ Δ_α α θ T Δ_C Ω →
      0 < α₀ - Δ_α → |α - α₀| ≤ Δ_α → α₀ + Δ_α ≤ Ω →
      ∀ (f₁ f₂ : ℝ → ℂ), f₁ ∈ 𝒞 → f₂ ∈ 𝒞 →
      ∀ (n : ℕ) (τ₁ τ₂ : Fin n → ℝ) (q : Fin n → ℂ),
      IsLIFOutput f₁ α θ T n τ₁ q → IsLIFOutput f₂ α θ T n τ₂ q →
      let σ := logUncertainty Δ_C Δ_C θ
      let (T₁, T₂) := inferenceWindow σ α₀ Δ_α Ω T
      linftyNormOn (Set.Icc T₁ T₂) (fun t ↦ f₁ t - f₂ t) ≤
        C * θ * Ω *
          (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ₁ τ₂ * (n : ℝ) * Ω) := by
  obtain ⟨C₀, hψ⟩ := exists_isFreqCutoff_gevreyFreqCutoff
  refine ⟨16 * max 1 (28 * C₀), by positivity, ?_⟩
  intro 𝒞 α₀ Δ_α α θ T Δ_C Ω hM hα_low hα_spec hunder f₁ f₂ hf₁_mem hf₂_mem n τ₁ τ₂ q
    hlif₁ hlif₂
  dsimp only
  obtain ⟨hΩ, hM1, hM2⟩ := hM
  obtain ⟨fHat₁, hf₁, hbw₁⟩ := hM1 f₁ hf₁_mem
  obtain ⟨fHat₂, hf₂, hbw₂⟩ := hM1 f₂ hf₂_mem
  obtain ⟨hpu₁, hfu₁_all⟩ := hM2 f₁ hf₁_mem
  obtain ⟨hpu₂, hfu₂_all⟩ := hM2 f₂ hf₂_mem
  have hfu₁ : futureCharge f₁ (lastTime τ₁) α₀ Δ_α ≤ Δ_C := hfu₁_all n τ₁ q hlif₁
  have hfu₂ : futureCharge f₂ (lastTime τ₂) α₀ Δ_α ≤ Δ_C := hfu₂_all n τ₂ q hlif₂
  have hΔ_nn : 0 ≤ Δ_α := (abs_nonneg _).trans hα_spec
  have hα₀_pos : 0 < α₀ := by linarith
  have hΩ_pos : 0 < Ω := lt_of_lt_of_le zero_lt_one hΩ
  have hθ_pos : 0 < θ := hlif₁.theta_pos
  let pu₁ := pastCharge f₁ α₀ Δ_α
  let fu₁ := futureCharge f₁ (lastTime τ₁) α₀ Δ_α
  let σ₁ := logUncertainty pu₁ fu₁ θ
  let pu₂ := pastCharge f₂ α₀ Δ_α
  let fu₂ := futureCharge f₂ (lastTime τ₂) α₀ Δ_α
  let σ₂ := logUncertainty pu₂ fu₂ θ
  let σ_C := logUncertainty Δ_C Δ_C θ
  let s_C := Set.Icc (inferenceWindow σ_C α₀ Δ_α Ω T).1 (inferenceWindow σ_C α₀ Δ_α Ω T).2
  let s₁ := Set.Icc (inferenceWindow σ₁ α₀ Δ_α Ω T).1 (inferenceWindow σ₁ α₀ Δ_α Ω T).2
  let s₂ := Set.Icc (inferenceWindow σ₂ α₀ Δ_α Ω T).1 (inferenceWindow σ₂ α₀ Δ_α Ω T).2
  have hσ₁_le : σ₁ ≤ σ_C :=
    logUncertainty_mono (pastCharge_nonneg hf₁.memLp_top hΔ_nn hα_low) hpu₁ hfu₁ hθ_pos
  have hσ₂_le : σ₂ ≤ σ_C :=
    logUncertainty_mono (pastCharge_nonneg hf₂.memLp_top hΔ_nn hα_low) hpu₂ hfu₂ hθ_pos
  have hsub₁ : s_C ⊆ s₁ :=
    inferenceWindow_Icc_subset_of_le (logUncertainty_nonneg _ _ _) hσ₁_le hα_low hΩ_pos
  have hsub₂ : s_C ⊆ s₂ :=
    inferenceWindow_Icc_subset_of_le (logUncertainty_nonneg _ _ _) hσ₂_le hα_low hΩ_pos
  let fΩ : ℝ → ℂ := bandAnsatz gevreyFreqCutoff Ω τ₂ q α₀ θ
  have hfΩ_mem : MemLp fΩ ∞ volume :=
    memLp_top_bandAnsatz hψ hΩ_pos hlif₂.strictMono_times hlif₂.norm_phase hα₀_pos.le hθ_pos.le
  have hτ₂_nn : ∀ k : Fin n, 0 ≤ τ₂ k := fun k ↦ (hlif₂.times_pos k).le
  have hb₁_win := main_theorem_simple_cutoff hψ hf₁ hΩ hbw₁ hα_low hα_spec hunder hlif₁
    hlif₂.strictMono_times hτ₂_nn
  have hb₂_win := main_theorem_simple_cutoff hψ hf₂ hΩ hbw₂ hα_low hα_spec hunder hlif₂
    hlif₂.strictMono_times hτ₂_nn
  have hb₁ : linftyNormOn s_C (fun t ↦ f₁ t - fΩ t) ≤
      (8 * max 1 (28 * C₀)) * θ * Ω *
        (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ₁ τ₂ * (n : ℝ) * Ω) :=
    (linftyNormOn_mono_set hsub₁ ((hf₁.memLp_top.sub hfΩ_mem).restrict s₁)).trans hb₁_win
  have hb₂ : linftyNormOn s_C (fun t ↦ f₂ t - fΩ t) ≤
      (8 * max 1 (28 * C₀)) * θ * Ω *
        (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ₁ τ₂ * (n : ℝ) * Ω) := by
    have hsu2 : spikeUncertainty τ₂ τ₂ = 0 := by simp [spikeUncertainty_def]
    have hmono_win := (linftyNormOn_mono_set hsub₂
      ((hf₂.memLp_top.sub hfΩ_mem).restrict s₂)).trans hb₂_win
    rw [hsu2] at hmono_win
    refine hmono_win.trans ?_
    have hsu_nn : 0 ≤ spikeUncertainty τ₁ τ₂ := spikeUncertainty_nonneg τ₁ τ₂
    have hKθΩ_nn : 0 ≤ (8 * max 1 (28 * C₀)) * θ * Ω :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left _ _)))
        hθ_pos.le) hΩ_pos.le
    gcongr
  have hdiff_eq : (fun t ↦ f₁ t - f₂ t) = fun t ↦ (f₁ t - fΩ t) - (f₂ t - fΩ t) := by
    ext t; ring
  rw [show Set.Icc (inferenceWindow σ_C α₀ Δ_α Ω T).1 (inferenceWindow σ_C α₀ Δ_α Ω T).2 = s_C
    from rfl, hdiff_eq]
  have htri := linftyNormOn_sub_le ((hf₁.memLp_top.sub hfΩ_mem).restrict s_C)
    ((hf₂.memLp_top.sub hfΩ_mem).restrict s_C)
  refine htri.trans ?_
  calc
    linftyNormOn s_C (fun t ↦ f₁ t - fΩ t) + linftyNormOn s_C (fun t ↦ f₂ t - fΩ t)
      ≤ (8 * max 1 (28 * C₀)) * θ * Ω *
            (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ₁ τ₂ * (n : ℝ) * Ω) +
          (8 * max 1 (28 * C₀)) * θ * Ω *
            (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ₁ τ₂ * (n : ℝ) * Ω) :=
        add_le_add hb₁ hb₂
    _ = (16 * max 1 (28 * C₀)) * θ * Ω *
          (1 + (n : ℝ) * (Δ_α / (α₀ - Δ_α)) + spikeUncertainty τ₁ τ₂ * (n : ℝ) * Ω) := by
        ring

/-! ### Section 5: Wasserstein-1 Spike-Train Distance Identity (`\eqref{eq_wa}`) -/

/-- Normalized empirical spike-train probability measure `μ = n⁻¹ ∑_{j=1}^n δ_{t_j}`. -/
noncomputable def empiricalSpikeMeasure {n : ℕ} (t : Fin n → ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ k : Fin n, Measure.dirac (t k)

theorem empiricalSpikeMeasure_def {n : ℕ} (t : Fin n → ℝ) :
    empiricalSpikeMeasure t = (n : ℝ≥0∞)⁻¹ • ∑ k : Fin n, Measure.dirac (t k) := rfl

theorem isProbabilityMeasure_empiricalSpikeMeasure {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) :
    IsProbabilityMeasure (empiricalSpikeMeasure t) := by
  refine ⟨?_⟩
  rw [empiricalSpikeMeasure_def, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)

private lemma cdf_empiricalSpikeMeasure {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (s : ℝ) :
    ProbabilityTheory.cdf (empiricalSpikeMeasure t) s =
      (1 / (n : ℝ)) * ∑ k : Fin n, if t k ≤ s then (1 : ℝ) else 0 := by
  have hprob : IsProbabilityMeasure (empiricalSpikeMeasure t) :=
    isProbabilityMeasure_empiricalSpikeMeasure hn t
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, empiricalSpikeMeasure_def,
    smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  have hsum :
      (∑ k : Fin n, (Measure.dirac (t k)) (Set.Iic s)) =
        ENNReal.ofReal (∑ k : Fin n, if t k ≤ s then (1 : ℝ) else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by split_ifs <;> norm_num)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    by_cases hk : t k ≤ s
    · simp [Set.mem_Iic, hk]
    · simp [Set.mem_Iic, hk]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num), one_div]

private lemma abs_indicator_sub_eq_indicator_Ico (a b s : ℝ) :
    |(if a ≤ s then (1 : ℝ) else 0) - (if b ≤ s then (1 : ℝ) else 0)| =
      (Set.Ico (min a b) (max a b)).indicator (fun _ ↦ (1 : ℝ)) s := by
  rcases le_total a b with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    by_cases h1 : a ≤ s <;> by_cases h2 : b ≤ s
    · have hnot : s ∉ Set.Ico a b := fun hs ↦ not_lt_of_ge h2 hs.2
      simp [h1, h2, hnot]
    · have hmem : s ∈ Set.Ico a b := ⟨h1, lt_of_not_ge h2⟩
      simp [h1, h2, hmem]
    · exfalso; exact h1 (hle.trans h2)
    · have hnot : s ∉ Set.Ico a b := fun hs ↦ h1 hs.1
      simp [h1, h2, hnot]
  · rw [min_eq_right hle, max_eq_left hle]
    by_cases h1 : a ≤ s <;> by_cases h2 : b ≤ s
    · have hnot : s ∉ Set.Ico b a := fun hs ↦ not_lt_of_ge h1 hs.2
      simp [h1, h2, hnot]
    · exfalso; exact h2 (hle.trans h1)
    · have hmem : s ∈ Set.Ico b a := ⟨h2, lt_of_not_ge h1⟩
      simp [h1, h2, hmem]
    · have hnot : s ∉ Set.Ico b a := fun hs ↦ h2 hs.1
      simp [h1, h2, hnot]

private lemma abs_sum_indicator_sub_eq_sum {n : ℕ} {t₁ t₂ : Fin n → ℝ}
    (ht₁ : Monotone t₁) (ht₂ : Monotone t₂) (s : ℝ) :
    |∑ k : Fin n,
        ((if t₁ k ≤ s then (1 : ℝ) else 0) - (if t₂ k ≤ s then (1 : ℝ) else 0))| =
      ∑ k : Fin n,
        (Set.Ico (min (t₁ k) (t₂ k)) (max (t₁ k) (t₂ k))).indicator (fun _ ↦ (1 : ℝ)) s := by
  let d : Fin n → ℝ := fun k ↦
    (if t₁ k ≤ s then (1 : ℝ) else 0) - (if t₂ k ≤ s then (1 : ℝ) else 0)
  have hsign : (∀ k : Fin n, 0 ≤ d k) ∨ (∀ k : Fin n, d k ≤ 0) := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    have h1 : t₂ k₁ ≤ s ∧ s < t₁ k₁ := by
      by_cases h1a : t₁ k₁ ≤ s <;> by_cases h1b : t₂ k₁ ≤ s
      · simp [d, h1a, h1b] at hk₁
      · simp [d, h1a, h1b] at hk₁; norm_num at hk₁
      · exact ⟨h1b, lt_of_not_ge h1a⟩
      · simp [d, h1a, h1b] at hk₁
    have h2 : t₁ k₂ ≤ s ∧ s < t₂ k₂ := by
      by_cases h2a : t₁ k₂ ≤ s <;> by_cases h2b : t₂ k₂ ≤ s
      · simp [d, h2a, h2b] at hk₂
      · exact ⟨h2a, lt_of_not_ge h2b⟩
      · simp [d, h2a, h2b] at hk₂; norm_num at hk₂
      · simp [d, h2a, h2b] at hk₂
    rcases le_total k₁ k₂ with hle | hle
    · linarith [ht₁ hle]
    · linarith [ht₂ hle]
  have habs_sum : |∑ k : Fin n, d k| = ∑ k : Fin n, |d k| := by
    rcases hsign with hpos | hneg
    · rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hpos k)]
      exact Finset.sum_congr rfl fun k _ ↦ (abs_of_nonneg (hpos k)).symm
    · rw [abs_of_nonpos (Finset.sum_nonpos fun k _ ↦ hneg k), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (abs_of_nonpos (hneg k)).symm
  rw [habs_sum]
  exact Finset.sum_congr rfl fun k _ ↦ abs_indicator_sub_eq_indicator_Ico (t₁ k) (t₂ k) s

/-- **Wasserstein-1 distance identity (`\eqref{eq_wa}`)**: for `n > 0` and monotone spike-time
sequences `t₁, t₂ : Fin n → ℝ`, the Wasserstein-1 distance between their normalized empirical
measures equals `(1 / n) * Δ_t`:
`W₁(μ₁, μ₂) = ENNReal.ofReal ((1 / n) * spikeUncertainty t₁ t₂)`. -/
theorem wassersteinEDist_one_empiricalSpikeMeasure {n : ℕ} (hn : 0 < n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : Monotone t₁) (ht₂ : Monotone t₂) :
    TauCeti.wassersteinEDist 1 (empiricalSpikeMeasure t₁) (empiricalSpikeMeasure t₂) =
      ENNReal.ofReal ((1 / (n : ℝ)) * spikeUncertainty t₁ t₂) := by
  have hprob₁ : IsProbabilityMeasure (empiricalSpikeMeasure t₁) :=
    isProbabilityMeasure_empiricalSpikeMeasure hn t₁
  have hprob₂ : IsProbabilityMeasure (empiricalSpikeMeasure t₂) :=
    isProbabilityMeasure_empiricalSpikeMeasure hn t₂
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  let I_k : Fin n → Set ℝ := fun k ↦ Set.Ico (min (t₁ k) (t₂ k)) (max (t₁ k) (t₂ k))
  have hpt : ∀ s : ℝ,
      ‖ProbabilityTheory.cdf (empiricalSpikeMeasure t₁) s -
          ProbabilityTheory.cdf (empiricalSpikeMeasure t₂) s‖ₑ =
        (n : ℝ≥0∞)⁻¹ * ∑ k : Fin n, (I_k k).indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
    intro s
    rw [cdf_empiricalSpikeMeasure hn t₁ s, cdf_empiricalSpikeMeasure hn t₂ s, ← mul_sub,
      ← Finset.sum_sub_distrib, Real.eNorm_eq_ofReal_abs, abs_mul,
      abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)),
      abs_sum_indicator_sub_eq_sum ht₁ ht₂ s,
      ENNReal.ofReal_mul (one_div_nonneg.mpr (Nat.cast_nonneg n)),
      one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hs : s ∈ I_k k <;> simp [I_k, hs]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦
      (measurable_const.indicator measurableSet_Ico)),
    lintegral_finsetSum _ fun k _ ↦ measurable_const.indicator measurableSet_Ico]
  have hterm : ∀ k : Fin n,
      (∫⁻ s : ℝ, (I_k k).indicator (fun _ ↦ (1 : ℝ≥0∞)) s) = ENNReal.ofReal |t₁ k - t₂ k| := by
    intro k
    dsimp only [I_k]
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, one_mul,
      Real.volume_Ico, max_sub_min_eq_abs, abs_sub_comm]
  have hsum_term :
      (∑ k : Fin n, ∫⁻ s : ℝ, (I_k k).indicator (fun _ ↦ (1 : ℝ≥0∞)) s) =
        ∑ k : Fin n, ENNReal.ofReal |t₁ k - t₂ k| :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  have hinv_eq : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast]
  rw [hsum_term, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ abs_nonneg _), ← spikeUncertainty_def,
    hinv_eq, ← ENNReal.ofReal_mul (one_div_nonneg.mpr (Nat.cast_nonneg n))]

/-- Real-valued Wasserstein-1 distance identity: `W₁(μ₁, μ₂).toReal = (1 / n) * Δ_t`. -/
theorem toReal_wassersteinEDist_one_empiricalSpikeMeasure {n : ℕ} (hn : 0 < n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : Monotone t₁) (ht₂ : Monotone t₂) :
    (TauCeti.wassersteinEDist 1 (empiricalSpikeMeasure t₁) (empiricalSpikeMeasure t₂)).toReal =
      (1 / (n : ℝ)) * spikeUncertainty t₁ t₂ := by
  rw [wassersteinEDist_one_empiricalSpikeMeasure hn ht₁ ht₂,
    ENNReal.toReal_ofReal (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n))
      (spikeUncertainty_nonneg t₁ t₂))]

/-- Coupling-infimum representation matching `\eqref{eq_wa}` (`if_arxiv_v2.tex`): for strictly
increasing spike trains `t₁, t₂ : Fin n → ℝ` (`n > 0`),
`W₁(μ₁, μ₂) = ⨅ cpl, ∑ j, ∑ k, cpl {(t₁ j, t₂ k)} * |t₁ j - t₂ k|`
over couplings `cpl` of `μ₁` and `μ₂`. -/
theorem transportCost_empiricalSpikeMeasure_eq_iInf {n : ℕ} (_hn : 0 < n)
    {t₁ t₂ : Fin n → ℝ} (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂) :
    TauCeti.wassersteinEDist 1 (empiricalSpikeMeasure t₁) (empiricalSpikeMeasure t₂) =
      ⨅ (cpl : Measure (ℝ × ℝ)),
        ⨅ (_ : TauCeti.IsCoupling cpl (empiricalSpikeMeasure t₁) (empiricalSpikeMeasure t₂)),
          ∑ j : Fin n, ∑ k : Fin n, cpl {(t₁ j, t₂ k)} * ENNReal.ofReal |t₁ j - t₂ k| := by
  have hd : Measurable fun z : ℝ × ℝ ↦ edist z.1 z.2 := measurable_edist
  have hbr := TauCeti.wassersteinEDist_rpow_eq_transportCost hd one_ne_zero ENNReal.one_ne_top
    (empiricalSpikeMeasure t₁) (empiricalSpikeMeasure t₂)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hbr
  rw [hbr, TauCeti.transportCost_def]
  refine iInf_congr fun cpl ↦ iInf_congr fun hcpl ↦ ?_
  let S₁ : Finset ℝ := Finset.univ.image t₁
  let S₂ : Finset ℝ := Finset.univ.image t₂
  let S : Finset (ℝ × ℝ) := S₁ ×ˢ S₂
  have hnull₁ : empiricalSpikeMeasure t₁ (S₁ : Set ℝ)ᶜ = 0 := by
    rw [empiricalSpikeMeasure_def, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
    have hzero : (∑ k : Fin n, (Measure.dirac (t₁ k)) (S₁ : Set ℝ)ᶜ) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Measure.dirac_apply' _ (Finset.measurableSet S₁).compl]
      have hk_mem : t₁ k ∈ (S₁ : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      simp [Set.mem_compl_iff, hk_mem]
    rw [hzero, mul_zero]
  have hnull₂ : empiricalSpikeMeasure t₂ (S₂ : Set ℝ)ᶜ = 0 := by
    rw [empiricalSpikeMeasure_def, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
    have hzero : (∑ k : Fin n, (Measure.dirac (t₂ k)) (S₂ : Set ℝ)ᶜ) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Measure.dirac_apply' _ (Finset.measurableSet S₂).compl]
      have hk_mem : t₂ k ∈ (S₂ : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      simp [Set.mem_compl_iff, hk_mem]
    rw [hzero, mul_zero]
  have hnullS : cpl (S : Set (ℝ × ℝ))ᶜ = 0 := by
    have hsub : (S : Set (ℝ × ℝ))ᶜ ⊆
        ((S₁ : Set ℝ)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (S₂ : Set ℝ)ᶜ) := by
      rintro ⟨x, y⟩ hxy
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_product, not_and_or] at hxy
      rcases hxy with hx | hy
      · exact Or.inl ⟨hx, trivial⟩
      · exact Or.inr ⟨trivial, hy⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [hcpl.measure_prod_univ (Finset.measurableSet S₁).compl]
      exact hnull₁
    · rw [hcpl.measure_univ_prod (Finset.measurableSet S₂).compl]
      exact hnull₂
  have hsplit : (∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂cpl) = ∑ z ∈ S, cpl {z} * edist z.1 z.2 := by
    have hcompl_zero : (∫⁻ z in (S : Set (ℝ × ℝ))ᶜ, edist z.1 z.2 ∂cpl) = 0 := by
      rw [Measure.restrict_eq_zero.mpr hnullS, lintegral_zero_measure]
    rw [← lintegral_add_compl (fun z : ℝ × ℝ ↦ edist z.1 z.2) (Finset.measurableSet S),
      hcompl_zero, add_zero, ← lintegral_indicator (Finset.measurableSet S)]
    have hfun : (S : Set (ℝ × ℝ)).indicator (fun z : ℝ × ℝ ↦ edist z.1 z.2) =
        fun z : ℝ × ℝ ↦ ∑ w ∈ S, ({w} : Set (ℝ × ℝ)).indicator (fun _ ↦ edist w.1 w.2) z := by
      ext z
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hz), Finset.sum_eq_single z]
        · simp
        · intro w _ hne
          simp [Set.mem_singleton_iff, hne.symm]
        · intro hmem; exact absurd hz hmem
      · rw [Set.indicator_of_notMem (by simpa using hz), Finset.sum_eq_zero]
        intro w hw
        have hne : z ≠ w := fun heq ↦ hz (heq ▸ hw)
        simp [Set.mem_singleton_iff, hne]
    rw [hfun, lintegral_finsetSum S fun w _ ↦
        measurable_const.indicator (measurableSet_singleton w)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [lintegral_indicator (measurableSet_singleton w), setLIntegral_const, mul_comm]
  rw [hsplit]
  have hprod :
      (∑ z ∈ S, cpl {z} * edist z.1 z.2) =
        ∑ x ∈ S₁, ∑ y ∈ S₂, cpl {(x, y)} * edist x y :=
    Finset.sum_product (s := S₁) (t := S₂) (f := fun z ↦ cpl {z} * edist z.1 z.2)
  rw [hprod, Finset.sum_image (fun i _ j _ hij ↦ ht₁.injective hij)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_image (fun i _ j _ hij ↦ ht₂.injective hij)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [edist_dist, Real.dist_eq]

/-! ### Section 6: Intended-Domain Joint Non-Vacuity Witness -/

/-- **Intended-domain joint non-vacuity witness**: `gevreyFreqCutoff` is a nonzero smooth
`L¹`-Fourier signal (`2 ≤ (f 0).re`, `HasFourierTransformL1 f gevreyFreqCutoffHat`,
`HasApproxBandwidth gevreyFreqCutoffHat Ω θ` with `Ω = 2 ≥ 1`) that genuinely fires at least
one LIF spike (`1 ≤ n`) on `[0, T]` with `α₀ = 1`, `Δ_α = 1 / 4`, `α = 1` (`α₀ + Δ_α ≤ Ω`),
nonempty inference window `T₁ < T₂`, perturbed spike train `τ' k = τ k / 2` having strictly
positive spike uncertainty `Δ_t > 0` and Wasserstein-1 discrepancy `W₁ > 0`, and model-class
membership `IsModelClass {f} α₀ Δ_α α θ T Δ_C Ω`. -/
theorem exists_nonzero_lif_signal_witness :
    ∃ (f fHat : ℝ → ℂ) (α₀ Δ_α α θ T Δ_C Ω : ℝ) (n : ℕ)
      (τ τ' : Fin n → ℝ) (q : Fin n → ℂ),
      2 ≤ (f 0).re ∧
      HasFourierTransformL1 f fHat ∧
      1 ≤ Ω ∧ α₀ + Δ_α ≤ Ω ∧ 0 < α₀ - Δ_α ∧ |α - α₀| ≤ Δ_α ∧ 0 < θ ∧ 0 ≤ T ∧
      HasApproxBandwidth fHat Ω θ ∧
      IsLIFOutput f α θ T n τ q ∧
      1 ≤ n ∧
      StrictMono τ' ∧ (∀ k : Fin n, 0 ≤ τ' k ∧ τ' k ≤ T) ∧
      0 < spikeUncertainty τ τ' ∧
      (inferenceWindow (logUncertainty Δ_C Δ_C θ) α₀ Δ_α Ω T).1 <
        (inferenceWindow (logUncertainty Δ_C Δ_C θ) α₀ Δ_α Ω T).2 ∧
      IsModelClass {f} α₀ Δ_α α θ T Δ_C Ω ∧
      0 < (TauCeti.wassersteinEDist 1
        (empiricalSpikeMeasure τ) (empiricalSpikeMeasure τ')).toReal := by
  let f : ℝ → ℂ := gevreyFreqCutoff
  let fHat : ℝ → ℂ := gevreyFreqCutoffHat
  have hfHat_int : Integrable fHat :=
    contDiff_gevreyFreqCutoffHat.continuous.integrable_of_hasCompactSupport
      hasCompactSupport_gevreyFreqCutoffHat
  have hf_meas : AEStronglyMeasurable f volume :=
    contDiff_gevreyFreqCutoff.continuous.aestronglyMeasurable
  have hf_ae : f =ᵐ[volume] 𝓕⁻ fHat := ae_of_all _ fun x ↦ by
    dsimp only [f, fHat]
    rw [gevreyFreqCutoff_def]
  have hf_has : HasFourierTransformL1 f fHat :=
    HasFourierTransformL1.of_ae_eq_fourierInv hfHat_int hf_meas hf_ae
  have hbw : ∀ θ : ℝ, 0 ≤ θ → HasApproxBandwidth fHat 2 θ := fun θ hθ ↦ by
    refine ⟨hfHat_int, ?_⟩
    have hzero : ∫ ξ in {ξ : ℝ | (2 : ℝ) < |ξ|}, ‖fHat ξ‖ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
      have h0 : fHat ξ = 0 := by
        have hf0 := fourier_gevreyFreqCutoff_eq_zero_of_two_lt_abs hξ
        rwa [fourier_gevreyFreqCutoff] at hf0
      simp [h0]
    rwa [hzero]
  have hf0_ge : 2 ≤ (f 0).re := by
    have hf0_eq : f 0 = ∫ ξ : ℝ, fHat ξ := by
      dsimp only [f, fHat]
      rw [gevreyFreqCutoff_def, Real.fourierInv_eq]
      simp
    have hre_eq : (f 0).re = ∫ ξ : ℝ, (fHat ξ).re := by
      rw [hf0_eq]
      exact (Complex.reCLM.integral_comp_comm hfHat_int).symm
    have hre_nonneg : ∀ ξ : ℝ, 0 ≤ (fHat ξ).re := gevreyFreqCutoffHat_re_nonneg
    have hre_int : Integrable (fun ξ : ℝ ↦ (fHat ξ).re) :=
      Complex.reCLM.integrable_comp hfHat_int
    have hsub_le : (∫ ξ in Set.Icc (-1 : ℝ) 1, (fHat ξ).re) ≤ ∫ ξ : ℝ, (fHat ξ).re :=
      setIntegral_le_integral hre_int (ae_of_all _ hre_nonneg)
    have hIcc_eq : (∫ ξ in Set.Icc (-1 : ℝ) 1, (fHat ξ).re) = 2 := by
      have hcongr : Set.EqOn (fun ξ : ℝ ↦ (fHat ξ).re) (fun _ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) :=
        fun ξ hξ ↦ by
          have habs : |ξ| ≤ 1 := abs_le.mpr hξ
          have h1 := fourier_gevreyFreqCutoff_eq_one_of_abs_le_one habs
          rw [fourier_gevreyFreqCutoff] at h1
          have h1' : fHat ξ = 1 := h1
          simp [h1']
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    linarith [hre_eq, hsub_le, hIcc_eq]
  have hcont_re : Continuous (fun x : ℝ ↦ (f x).re) :=
    Complex.continuous_re.comp contDiff_gevreyFreqCutoff.continuous
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (hcont_re.continuousAt (x := (0 : ℝ))) 1 one_pos
  let δ₀ : ℝ := δ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hδ_pos
  have hf_re_ge : ∀ x ∈ Set.Icc 0 δ₀, 1 ≤ (f x).re := fun x hx ↦ by
    have hdist : dist x 0 < δ := by
      have hx2 : x ≤ δ / 2 := hx.2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      linarith
    have hlt := hδ_ball hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hlt.1, hf0_ge]
  have hleaky_re_pos : 0 < (leakyIntegral f 1 0 δ₀).re := by
    rw [leakyIntegral_def, intervalIntegral.integral_of_le hδ₀_pos.le]
    have hint_leaky : IntegrableOn
        (fun x : ℝ ↦ f x * Complex.exp (((1 : ℝ) : ℂ) * ((x : ℂ) - δ₀))) (Set.Ioc 0 δ₀) :=
      (intervalIntegrable_leaky_integrand hf_has.memLp_top 1 δ₀ 0 δ₀).1
    have hre_comm :
        (∫ x in Set.Ioc 0 δ₀, f x * Complex.exp (((1 : ℝ) : ℂ) * ((x : ℂ) - δ₀))).re =
          ∫ x in Set.Ioc 0 δ₀, (f x * Complex.exp (((1 : ℝ) : ℂ) * ((x : ℂ) - δ₀))).re :=
      (Complex.reCLM.integral_comp_comm hint_leaky).symm
    rw [hre_comm]
    have hlow : ∀ x ∈ Set.Ioc 0 δ₀, Real.exp (-δ₀) ≤
        (f x * Complex.exp (((1 : ℝ) : ℂ) * ((x : ℂ) - δ₀))).re := fun x hx ↦ by
      have hexp_eq :
          Complex.exp (((1 : ℝ) : ℂ) * ((x : ℂ) - δ₀)) = ((Real.exp (x - δ₀) : ℝ) : ℂ) := by
        rw [Complex.ofReal_one, one_mul, Complex.ofReal_exp]
        push_cast
        rfl
      rw [hexp_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hx1 : 1 ≤ (f x).re := hf_re_ge x ⟨hx.1.le, hx.2⟩
      have hexp_mono : Real.exp (-δ₀) ≤ Real.exp (x - δ₀) :=
        Real.exp_le_exp.mpr (by linarith [hx.1])
      calc
        Real.exp (-δ₀) = 1 * Real.exp (-δ₀) := (one_mul _).symm
        _ ≤ (f x).re * Real.exp (-δ₀) := mul_le_mul_of_nonneg_right hx1 (Real.exp_pos _).le
        _ ≤ (f x).re * Real.exp (x - δ₀) := mul_le_mul_of_nonneg_left hexp_mono (by linarith)
    have hint_const : IntegrableOn (fun _ : ℝ ↦ Real.exp (-δ₀)) (Set.Ioc 0 δ₀) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hint_re : IntegrableOn
        (fun x : ℝ ↦ (f x * Complex.exp (((1 : ℝ) : ℂ) * ((x : ℂ) - δ₀))).re) (Set.Ioc 0 δ₀) :=
      Complex.reCLM.integrable_comp hint_leaky
    have hmono := setIntegral_mono_on hint_const hint_re measurableSet_Ioc hlow
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hδ₀_pos.le, sub_zero] at hmono
    have hprod_pos : 0 < δ₀ * Real.exp (-δ₀) := mul_pos hδ₀_pos (Real.exp_pos _)
    linarith
  have hleaky_pos : 0 < ‖leakyIntegral f 1 0 δ₀‖ :=
    lt_of_lt_of_le hleaky_re_pos (Complex.re_le_norm _)
  let θ : ℝ := ‖leakyIntegral f 1 0 δ₀‖ / 2
  have hθ_pos : 0 < θ := half_pos hleaky_pos
  let α₀ : ℝ := 1
  let Δ_α : ℝ := 1 / 4
  let α : ℝ := 1
  let Ω : ℝ := 2
  let Δ_C : ℝ := linftyNorm f / (3 / 4)
  let σ_C : ℝ := logUncertainty Δ_C Δ_C θ
  let T : ℝ := max δ₀ (σ_C / (3 / 4) + 4 * σ_C ^ 2 + 1)
  have hT_nn : 0 ≤ T := le_trans hδ₀_pos.le (le_max_left _ _)
  obtain ⟨n, τ, q, hlif⟩ := exists_isLIFOutput hf_has.memLp_top one_pos hθ_pos hT_nn
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    have hlast0 : lastTime τ = 0 := lastTime_zero τ
    have hstop := hlif.2.2.2.2.2.2.2.1 δ₀ ⟨hlast0 ▸ hδ₀_pos.le, le_max_left _ _⟩
    rw [hlast0] at hstop
    dsimp only [θ] at hstop
    linarith
  let τ' : Fin n → ℝ := fun k ↦ (1 / 2 : ℝ) * τ k
  have hτ' : StrictMono τ' := fun i j hij ↦
    mul_lt_mul_of_pos_left (hlif.strictMono_times hij) (by norm_num)
  have hτ'_bounds : ∀ k : Fin n, 0 ≤ τ' k ∧ τ' k ≤ T := fun k ↦
    ⟨mul_nonneg (by norm_num) (hlif.times_pos k).le,
      (mul_le_of_le_one_left (hlif.times_pos k).le (by norm_num)).trans (hlif.times_le_T k)⟩
  have hsu_pos : 0 < spikeUncertainty τ τ' := by
    let k₀ : Fin n := ⟨0, hn_pos⟩
    have hterm_pos : 0 < |τ k₀ - τ' k₀| := by
      have hk0 : 0 < τ k₀ := hlif.times_pos k₀
      have heq : τ k₀ - τ' k₀ = τ k₀ / 2 := by dsimp only [τ']; ring
      rw [heq, abs_of_pos (half_pos hk0)]
      exact half_pos hk0
    have hle_sum : |τ k₀ - τ' k₀| ≤ ∑ k : Fin n, |τ k - τ' k| :=
      Finset.single_le_sum (f := fun k : Fin n ↦ |τ k - τ' k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ k₀)
    rw [spikeUncertainty_def]
    linarith
  have hwin_lt :
      (inferenceWindow σ_C α₀ Δ_α Ω T).1 < (inferenceWindow σ_C α₀ Δ_α Ω T).2 := by
    simp only [inferenceWindow_def, α₀, Δ_α, Ω]
    have hT_ge : σ_C / (3 / 4) + 4 * σ_C ^ 2 + 1 ≤ T := le_max_right _ _
    have hnorm1 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    have hnorm2 : (4 : ℝ) / 2 = 2 := by norm_num
    rw [hnorm1, hnorm2]
    linarith
  have hMC : IsModelClass {f} α₀ Δ_α α θ T Δ_C Ω := by
    refine ⟨by norm_num [Ω], ?_, ?_⟩
    · intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact ⟨fHat, hf_has, hbw θ hθ_pos.le⟩
    · intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      refine ⟨?_, fun n' τ_tmp q' _ ↦ ?_⟩
      · simpa only [α₀, Δ_α, Δ_C, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using
          pastCharge_le_safe hf_has.memLp_top (by norm_num : (0 : ℝ) ≤ 1 / 4)
            (by norm_num : (0 : ℝ) < 1 - 1 / 4)
      · simpa only [α₀, Δ_α, Δ_C, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using
          futureCharge_le_safe hf_has.memLp_top (lastTime τ_tmp) (by norm_num : (0 : ℝ) ≤ 1 / 4)
            (by norm_num : (0 : ℝ) < 1 - 1 / 4)
  have hw_pos :
      0 < (TauCeti.wassersteinEDist 1
        (empiricalSpikeMeasure τ) (empiricalSpikeMeasure τ')).toReal := by
    rw [toReal_wassersteinEDist_one_empiricalSpikeMeasure hn_pos hlif.strictMono_times.monotone
      hτ'.monotone]
    exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn_pos)) hsu_pos
  exact ⟨f, fHat, α₀, Δ_α, α, θ, T, Δ_C, Ω, n, τ, τ', q, hf0_ge, hf_has, by norm_num [Ω],
    by norm_num [α₀, Δ_α, Ω], by norm_num [α₀, Δ_α], by norm_num [α, α₀, Δ_α], hθ_pos, hT_nn,
    hbw θ hθ_pos.le, hlif, hn_pos, hτ', hτ'_bounds, hsu_pos, hwin_lt, hMC, hw_pos⟩

end Papers.arxiv_2412_12994
