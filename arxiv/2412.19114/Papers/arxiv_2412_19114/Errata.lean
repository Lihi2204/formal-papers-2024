module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jathin Korrapati, Tanish Baranwal, Rahul
   Shah, "Discrete vs. Continuous Trade-offs for Generative Models", arXiv:2412.19114 (v1),
   https://arxiv.org/abs/2412.19114v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19114.DiffusionBounds

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Formalized Discrepancies and Sharp Counterexamples for `arXiv:2412.19114v1`

This module formalizes concrete, kernel-checked counterexamples and sharp repairs for two
mathematical discrepancies in *Discrete vs. Continuous Trade-offs for Generative Models*
(`arXiv:2412.19114v1`):

1. **Quadratic drift sign under process (1) (`main.tex:307-309`)**: at `main.tex:308`, substituting
   `√h g̃_k = (h / √2) Δ_b + √h g_k` into `-1/4 * h ‖Δ_b‖² + (1/√2) ⟪(h/√2) Δ_b, Δ_b⟫` produces
   `+1/4 * h ‖Δ_b‖²` rather than `-1/4 * h ‖Δ_b‖²` (and the paper corrects to `+1/4` at
   `main.tex:321`). We exhibit a concrete 1D example (`d = 1`, `h = 1`, `b = 1`, `b' = 0`, `g = 0`)
   showing that the LHS ratio is `exp (1 / 4) ≠ exp (-1 / 4)`, paired with the sharp corrected
   identity `stepLikelihoodRatio_eq_processOne`.
2. **Invalid `TV(q, p_T) ≤ W₂(q, p_T)` comparison (`main.tex:191`)**: `main.tex:191` claims
   `TV(q, p_T) ≤ W_2(q, p_T)`. Even on `EuclideanSpace ℝ (Fin 1)` for nondegenerate Gaussian
   probability measures with finite `KL(· ‖ γ¹)` (hence smooth densities and mutual absolute
   continuity with `γ¹`), `W₂` does not control `TV`: taking `μ = N(0, 1/100)` and
   `ν = N((1/2) e₀, 1/100)` gives `W₂(μ, ν) ≤ 1/2` by translation coupling, whereas
   Chebyshev's inequality on `{x | x 0 ≤ 1/4}` gives `TV(μ, ν) = (1/2) * tvDist μ ν ≥ 17/25 > 1/2`.
   In `DiffusionBounds.lean`, the target initialization TV bound
   (`half_tvDist_ouForwardLaw_stdGaussian_le`, `main.tex:194`) and combined SGM error bound
   (`sgm_half_tvDist_bound`, `main.tex:201-203`) are proved unconditionally for all `q` with
   `klDiv q γ^d ≠ ∞` and all `T ≥ 0` via Pinsker's inequality, OU data processing, and OU
   Gaussian-kernel KL convexity + Talagrand's inequality, bypassing `TV ≤ W₂`.

## Main declarations

* `Papers.arxiv_2412_19114.erratum_processOne_likelihoodRatio_counterexample`: concrete
  counterexample showing the `-1/4` expression at `main.tex:308` differs from the LHS ratio.
* `Papers.arxiv_2412_19114.erratum_tv_le_wassersteinTwo_counterexample`: concrete nondegenerate
  1D Gaussian counterexample with finite `KL(· ‖ γ¹)` disproving `TV(μ, ν) ≤ W₂(μ, ν)`.

## Source correspondence

* `main.tex:307-309`: sign discrepancy (`-1/4` instead of `+1/4`) under process (1) noise.
* `main.tex:191`: invalid inequality `TV(q, p_T) ≤ W_2(q, p_T)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_19114

section Counterexamples

/-- **Counterexample to the `-1/4` expression in `main.tex:308`**: for `d = 1`, `h = 1`, `b = 1`,
`b' = 0`, and `g = 0`, the exact one-step likelihood ratio under process (1) is `Real.exp (1/4)`,
whereas the `-1/4` expression printed at `main.tex:308` evaluates to `Real.exp (-1/4)`. The sharp
corrected identity is proved in `stepLikelihoodRatio_eq_processOne`. -/
theorem erratum_processOne_likelihoodRatio_counterexample :
    ∃ (h : ℝ) (_ : 0 < h) (b b' g : EuclideanSpace ℝ (Fin 1)),
      Real.exp (-‖(h • b + Real.sqrt (2 * h) • g) - h • b‖ ^ 2 / (4 * h)) /
          Real.exp (-‖(h • b + Real.sqrt (2 * h) • g) - h • b'‖ ^ 2 / (4 * h)) ≠
        Real.exp (-(h / 4) * ‖b - b'‖ ^ 2 +
          (1 / Real.sqrt 2) * ⟪Real.sqrt h • g, b - b'⟫) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine ⟨1, one_pos, e, 0, 0, ?_⟩
  rw [stepLikelihoodRatio_eq_processOne one_pos e 0 0]
  have he : ‖e‖ = 1 := by simp [e]
  simp only [sub_zero, smul_zero, inner_zero_left, mul_zero, add_zero, he, one_pow, mul_one]
  intro heq
  have hinj := Real.exp_injective heq
  linarith

/-- **Counterexample to `TV(μ, ν) ≤ W₂(μ, ν)` in `main.tex:191` under finite-KL Gaussians**:
on `EuclideanSpace ℝ (Fin 1)`, the nondegenerate Gaussian probability measures
`μ = multivariateGaussian 0 ((1 / 100 : ℝ) • 1)` and
`ν = multivariateGaussian ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) ((1 / 100 : ℝ) • 1)`
both have finite KL divergence relative to `stdGaussian (EuclideanSpace ℝ (Fin 1))` (and are
mutually absolutely continuous with Lebesgue measure), satisfy `W₂(μ, ν) ≤ 1 / 2` by translation
coupling, and satisfy `TV(μ, ν) = tvDist μ ν / 2 ≥ 17 / 25 > 1 / 2` by Chebyshev's inequality on
`{x | x 0 ≤ 1 / 4}`. -/
theorem erratum_tv_le_wassersteinTwo_counterexample :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure μ)
      (_ : IsProbabilityMeasure ν),
      klDiv μ (stdGaussian (EuclideanSpace ℝ (Fin 1))) ≠ ∞ ∧
      klDiv ν (stdGaussian (EuclideanSpace ℝ (Fin 1))) ≠ ∞ ∧
      TauCeti.wassersteinEDist 2 μ ν < ENNReal.ofReal (tvDist μ ν / 2) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let m : E := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  let S : Matrix (Fin 1) (Fin 1) ℝ := (1 / 100 : ℝ) • 1
  let μ : Measure E := multivariateGaussian 0 S
  let ν : Measure E := multivariateGaussian m S
  have hS : S.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hstd : stdGaussian E = multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    change stdGaussian (EuclideanSpace ℝ (Fin 1)) =
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    simp [multivariateGaussian]
  refine ⟨μ, ν, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · change klDiv μ (stdGaussian E) ≠ ∞
    rw [hstd]
    exact klDiv_multivariateGaussian_ne_top hS h1
  · change klDiv ν (stdGaussian E) ≠ ∞
    rw [hstd]
    exact klDiv_multivariateGaussian_ne_top hS h1
  · let T : E → E := fun z ↦ m + (1 : ℝ) • z
    have hT_meas : Measurable T := by fun_prop
    have hν_eq : ν = μ.map T := by
      simpa [μ, ν, T] using
        (TauCeti.Probability.map_add_smul_multivariateGaussian (0 : E) hS.posSemidef m 1).symm
    have he_norm : ‖(EuclideanSpace.single 0 1 : E)‖ = 1 := by simp
    have hm_norm : ‖m‖ = 1 / 2 := by
      simp [m, norm_smul, he_norm]
    have hw2 : TauCeti.wassersteinEDist 2 μ ν ≤ ENNReal.ofReal (1 / 2) := by
      rw [hν_eq]
      calc
        TauCeti.wassersteinEDist 2 μ (μ.map T)
            ≤ eLpNorm (fun x ↦ edist x (T x)) 2 μ :=
              TauCeti.wassersteinEDist_map_le measurable_edist hT_meas.aemeasurable 2
        _ = ENNReal.ofReal (1 / 2) := by
            have hconst : (fun x ↦ edist x (T x)) = fun _ : E ↦ ENNReal.ofReal (1 / 2) := by
              funext x
              have hT_sub : dist x (T x) = ‖m‖ := by
                simp [T, dist_eq_norm]
              rw [edist_dist, hT_sub, hm_norm]
            rw [hconst, eLpNorm_const (ENNReal.ofReal (1 / 2)) (by norm_num)
              (IsProbabilityMeasure.ne_zero μ), eNorm_eq_self, measure_univ, ENNReal.one_rpow,
              mul_one]
    have hmem : MemLp id 2 μ := IsGaussian.memLp_two_id
    have hinner_sq : ∀ x : E,
        ⟪x - 0, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (x - 0)⟫ = (x 0) ^ 2 := by
      intro x
      have h1x : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x = x := by
        ext i
        simp
      rw [sub_zero, h1x, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [sq]
    have hquad_int : Integrable (fun x : E ↦ (x 0) ^ 2) μ := by
      have hi := integrable_inner_toEuclideanLin_sub_of_memLp_two hmem
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
      refine hi.congr (ae_of_all _ fun x ↦ hinner_sq x)
    have hquad_eq : ∫ x : E, (x 0) ^ 2 ∂μ = 1 / 100 := by
      have htrace := integral_inner_toEuclideanLin_sub_eq_trace_add hmem
        (Matrix.isHermitian_one (n := Fin 1) (α := ℝ)) 0
      have hlhs :
          ∫ x : E, ⟪x - 0, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (x - 0)⟫ ∂μ =
            ∫ x : E, (x 0) ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all _ hinner_sq)
      rw [hlhs, integral_id_multivariateGaussian,
        TauCeti.Probability.covMatrix_multivariateGaussian 0 hS.posSemidef, one_mul, sub_self,
        map_zero, inner_zero_right, add_zero] at htrace
      simpa [S, Matrix.trace] using htrace
    have hmarkov : (μ {x : E | (1 / 16 : ℝ) ≤ (x 0) ^ 2}).toReal ≤ 4 / 25 := by
      have hmul := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun x : E ↦ sq_nonneg (x 0)) hquad_int (1 / 16 : ℝ)
      rw [hquad_eq, Measure.real_def] at hmul
      linarith
    let A : Set E := {x : E | x 0 ≤ 1 / 4}
    have hA_meas : MeasurableSet A :=
      measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
        measurable_const
    have hAc_sub : Aᶜ ⊆ {x : E | (1 / 16 : ℝ) ≤ (x 0) ^ 2} := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A] at hx ⊢
      nlinarith
    have hμAc : (μ Aᶜ).toReal ≤ 4 / 25 := by
      calc
        (μ Aᶜ).toReal ≤ (μ {x : E | (1 / 16 : ℝ) ≤ (x 0) ^ 2}).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hAc_sub)
        _ ≤ 4 / 25 := hmarkov
    have hμA : 21 / 25 ≤ (μ A).toReal := by
      have hcompl := prob_compl_eq_one_sub (μ := μ) hA_meas
      have hreal : (μ Aᶜ).toReal = 1 - (μ A).toReal := by
        rw [hcompl, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith
    have hpre_sub : T ⁻¹' A ⊆ {x : E | (1 / 16 : ℝ) ≤ (x 0) ^ 2} := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, T] at hx ⊢
      have hm0 : m 0 = 1 / 2 := by
        change (1 / 2 : ℝ) * (Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 1) 0 = 1 / 2
        simp
      have hx0 : x 0 ≤ -1 / 4 := by
        have hadd : (m + (1 : ℝ) • x) 0 = m 0 + x 0 := by
          rw [one_smul]
          rfl
        linarith
      nlinarith
    have hνA : (ν A).toReal ≤ 4 / 25 := by
      rw [hν_eq, Measure.map_apply hT_meas hA_meas]
      calc
        (μ (T ⁻¹' A)).toReal ≤ (μ {x : E | (1 / 16 : ℝ) ≤ (x 0) ^ 2}).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hpre_sub)
        _ ≤ 4 / 25 := hmarkov
    have hetv : ENNReal.ofReal (34 / 25) ≤ etvDist μ ν := by
      have hsup : μ A - ν A ≤ ⨆ (B : Set E) (_ : MeasurableSet B), μ B - ν B :=
        le_iSup₂ (f := fun B _ ↦ μ B - ν B) A hA_meas
      have hetv_eq : etvDist μ ν = 2 * ⨆ (B : Set E) (_ : MeasurableSet B), μ B - ν B :=
        etvDist_eq_two_mul_iSup_sub (by simp)
      have hμA_enn : ENNReal.ofReal (21 / 25) ≤ μ A := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
        exact ENNReal.ofReal_le_ofReal hμA
      have hνA_enn : ν A ≤ ENNReal.ofReal (4 / 25) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν A)]
        exact ENNReal.ofReal_le_ofReal hνA
      have hdiff : ENNReal.ofReal (17 / 25) ≤ μ A - ν A := by
        calc
          ENNReal.ofReal (17 / 25)
              = ENNReal.ofReal (21 / 25) - ENNReal.ofReal (4 / 25) := by
                rw [← ENNReal.ofReal_sub _ (by norm_num)]
                norm_num
          _ ≤ μ A - ν A := tsub_le_tsub hμA_enn hνA_enn
      calc
        ENNReal.ofReal (34 / 25) = 2 * ENNReal.ofReal (17 / 25) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        _ ≤ 2 * (μ A - ν A) := by gcongr
        _ ≤ 2 * ⨆ (B : Set E) (_ : MeasurableSet B), μ B - ν B := by gcongr
        _ = etvDist μ ν := hetv_eq.symm
    have htv_ge : 17 / 25 ≤ tvDist μ ν / 2 := by
      have hetv_ne_top : etvDist μ ν ≠ ⊤ := by
        have hle := etvDist_le_of_forall_le_add (μ := μ) (ν := ν) (c := 1) (d := 1)
          (fun B _ ↦ le_trans prob_le_one (by simp))
          (fun B _ ↦ le_trans prob_le_one (by simp))
        exact ne_top_of_le_ne_top (by norm_num) hle
      have hmono := ENNReal.toReal_mono hetv_ne_top hetv
      rw [ENNReal.toReal_ofReal (by norm_num)] at hmono
      change 34 / 25 ≤ tvDist μ ν at hmono
      linarith
    have hlt : ENNReal.ofReal (1 / 2) < ENNReal.ofReal (tvDist μ ν / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact lt_of_le_of_lt hw2 hlt

end Counterexamples

end Papers.arxiv_2412_19114
