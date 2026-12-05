module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parsa Moradi, Behrooz Tahmasebi, Mohammad
   Ali Maddah-Ali, "Coded Computing for Resilient Distributed Computing: A Learning-Theoretic
   Framework", arXiv:2406.00300 (v1), https://arxiv.org/abs/2406.00300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SmoothingSplineRates
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2406_00300.IntermediateBounds
public import Papers.arxiv_2406_00300.RidgeAndRepresenter

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Ragozin Decoder Rates, Noiseless Convergence Bound, and Optimal Encoder Design

Formalizes Appendix A.2 Ragozin deterministic smoothing-spline bounds (Theorem 6) and the
stochastic bias--variance decomposition (Eq. 39), Main Theorem 1 and Appendix B.1 noiseless coded
computing bounds, Main Theorem 3 and Appendix B.3 noiseless
RKHS encoder design and kernel-span minimizer existence,
Proposition 1 and Appendix B.4 quadratic smoothing-spline encoder relaxation with `(α, x)`-uniform
Sobolev norm bounds, and the noiseless convergence rate of Main
Theorem 4 and Appendix B.5.

## Main declarations
* `knotDeltaMax_eq_betaDeltaMax`, `knotDeltaMin_eq_betaDeltaMin`, `thm6_ragozin_noiseless`,
  `thm6_ragozin_decoder_bounds`, `eq39_spline_bias_variance`, `eq39_optimalDecoder_bias_variance`,
  `eq39_optimalDecoder_workerNoise`: knot-gap bridges, Theorem 6, and Eq. (39).
* `noiselessDecoder`, `thm1Dtilde`, `thm1Const`, `thm1_decLoss_noiseless`,
  `thm1_conv_rate_noiseless`: noiseless `LeTCC` decoder, constants, and Main Theorem 1.
* `encoderLamNoiseless`, `continuousOn_encoderPsi`, `tendsto_encoderPsi_atTop`,
  `thm3_optimal_encoder_noiseless`, `thm3_exists_kernel_optimal_encoder_noiseless`: Main Theorem 3.
* `polyToIntervalH2`, `prop1M1`, `prop1M2`, `encoderLinearUpperBound`, `prop1M`,
  `prop1_encoder_optimal`, `prop1_letccRisk_le_encoderLinearUpperBound`: Proposition 1.
* `thm4_conv_rate_noiseless`: Main Theorem 4 `O(((S + 1) / N)^3)` noiseless convergence rate.

## Source correspondence
`neurips_2024.tex` (`arXiv:2406.00300v1`):
* `\label{th:lit_spline_noiseless}`,
  `\label{eq:smooth_spline_linear_eq}`: `knotDeltaMax_eq_betaDeltaMax`,
  `knotDeltaMin_eq_betaDeltaMin`, `thm6_ragozin_noiseless`, `thm6_ragozin_decoder_bounds`,
  `eq39_spline_bias_variance`, `eq39_optimalDecoder_bias_variance`,
  `eq39_optimalDecoder_workerNoise`.
* `\label{th:conv_rate_noiseless}`, `\label{app:proof_noiseless}`:
  `noiselessDecoder`, `thm1Dtilde`, `thm1Const`, `thm1_decLoss_noiseless`,
  `thm1_conv_rate_noiseless`.
* `\label{th:optimcal_encdoer}`, `\label{eq:optim_lambda_rate}`:
  `encoderLamNoiseless`, `continuousOn_encoderPsi`, `tendsto_encoderPsi_atTop`,
  `thm3_optimal_encoder_noiseless`, `thm3_exists_kernel_optimal_encoder_noiseless`.
* `\label{prop:encoder_optimal}`,
  `\label{app:proof_cor_optimal_enc}`: `polyToIntervalH2`, `prop1M1`, `prop1M2`,
  `encoderLinearUpperBound`, `prop1M`, `prop1_encoder_optimal`,
  `prop1_letccRisk_le_encoderLinearUpperBound`.
* `\label{th:conv_rate}`, `\label{app:proof_convrate}`: `thm4_conv_rate_noiseless`.
-/

public section
noncomputable section
namespace Papers.arxiv_2406_00300

open MeasureTheory Set SmoothingSpline intervalIntegral
open scoped ENNReal NNReal InnerProductSpace Polynomial

/-! ### 1. Knot-Gap Bridges, Ragozin Theorem 6, and Eq. (39) Bias--Variance Decomposition -/

private lemma extKnot_eq_betaExtKnot {N : ℕ} (β : Fin N → ℝ) (i : Fin (N + 2)) :
    extKnot (-1) 1 β i = betaExtKnot β i := by
  rw [betaExtKnot_def]
  by_cases hi0 : i.1 = 0
  · have h0 : i = 0 := Fin.ext hi0; subst h0; simp
  · by_cases hiN : i.1 - 1 < N
    · have hi_eq : i = ⟨(⟨i.1 - 1, hiN⟩ : Fin N).1 + 1, by omega⟩ := Fin.ext (by simp; omega)
      simp only [hi0, ↓reduceIte, hiN, ↓reduceDIte]
      exact (congrArg (extKnot (-1) 1 β) hi_eq).trans (extKnot_succ (-1) 1 β ⟨i.1 - 1, hiN⟩)
    · have hi_eq : i = ⟨N + 1, by omega⟩ := Fin.ext (by simp; omega)
      simp only [hi0, ↓reduceIte, hiN, ↓reduceDIte]
      exact (congrArg (extKnot (-1) 1 β) hi_eq).trans (extKnot_last (-1) 1 β)

/-- Maximum consecutive knot gap `SmoothingSpline.knotDeltaMax (-1) 1 β` equals `betaDeltaMax β`. -/
theorem knotDeltaMax_eq_betaDeltaMax {N : ℕ} (β : Fin N → ℝ) :
    knotDeltaMax (-1) 1 β = betaDeltaMax β := by
  rw [betaDeltaMax_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ by
    rw [extKnot_eq_betaExtKnot, extKnot_eq_betaExtKnot]

/-- Minimum consecutive interior knot gap `SmoothingSpline.knotDeltaMin β` equals `betaDeltaMin
β`. -/
theorem knotDeltaMin_eq_betaDeltaMin {N : ℕ} (β : Fin N → ℝ) :
    knotDeltaMin β = betaDeltaMin β := by
  rw [betaDeltaMin_def]
  change (if h : 2 ≤ N then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    (fun i : Fin (N - 1) ↦ β ⟨i.1 + 1, by omega⟩ - β ⟨i.1, by omega⟩) else 0) = _
  split_ifs <;> rfl

private lemma knotDeltaMax_subKnots_eq {N : ℕ} (β : Fin N → ℝ) (A : Finset (Fin N)) :
    knotDeltaMax (-1) 1 (subKnots β A) = subBetaDeltaMax β A :=
  (knotDeltaMax_eq_betaDeltaMax (subKnots β A)).trans (subBetaDeltaMax_def β A).symm

private lemma knotDeltaMin_subKnots_eq {N : ℕ} (β : Fin N → ℝ) (A : Finset (Fin N)) :
    knotDeltaMin (subKnots β A) = subBetaDeltaMin β A :=
  (knotDeltaMin_eq_betaDeltaMin (subKnots β A)).trans (subBetaDeltaMin_def β A).symm

/-- **Theorem 6: Ragozin (1983)
deterministic smoothing-spline derivative error bound** across `0 ≤ j ≤ m` on `IntervalHm`. -/
theorem thm6_ragozin_noiseless {a b : ℝ} {m n j : ℕ} (hab : a < b) (hm : 1 ≤ m) (hm_le : m ≤ n)
    {t : Fin n → ℝ} (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc a b) {lam : ℝ} (hlam : 0 < lam)
    (hj : j ≤ m) (f : IntervalHm a b m ℝ) :
    derivL2Sq j (f - smoothingSplineHm hab.le hm t ht (distinctKnots_of_strictMono hm_le hmono)
        hlam (fun i ↦ f.eval (t i))) ≤
      ragozinH m j * (1 + ragozinL a b m t lam / (b - a) ^ (2 * m)) ^ ((j : ℝ) / (m : ℝ)) *
        (ragozinL a b m t lam) ^ (((m - j : ℕ) : ℝ) / (m : ℝ)) * derivL2Sq m f :=
  ragozin_error_bound hab hm hm_le hmono ht hlam hj f

private lemma derivL2Sq_zero_symm_eq (h : IntervalH2 (-1) 1 ℝ) :
    derivL2Sq 0 ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm h) =
      ∫ s in Ioo (-1 : ℝ) 1, (h.eval s) ^ 2 := by
  rw [derivL2Sq_zero_eq (by norm_num : 1 ≤ 2)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hev := IntervalHm.equivIntervalH2_eval (by norm_num : (-1 : ℝ) ≤ 1)
    ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm h) (Ioo_subset_Icc_self hs)
  rw [(IntervalHm.equivIntervalH2 (-1) 1 ℝ).apply_symm_apply h] at hev; rw [← hev]

private lemma derivL2Sq_one_symm_eq (h : IntervalH2 (-1) 1 ℝ) :
    derivL2Sq 1 ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm h) =
      ∫ s in Ioo (-1 : ℝ) 1, (h.deriv1 s) ^ 2 := by
  rw [derivL2Sq_lt (by norm_num : 1 < 2)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  have hd1 := IntervalHm.equivIntervalH2_deriv1 ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm h) s
  rw [(IntervalHm.equivIntervalH2 (-1) 1 ℝ).apply_symm_apply h] at hd1; rw [← hd1]

private lemma derivL2Sq_two_symm_eq (h : IntervalH2 (-1) 1 ℝ) :
    derivL2Sq 2 ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm h) = ‖h.deriv2‖ ^ 2 := by
  rw [derivL2Sq_self]; rfl

private lemma derivL2Sq_neg_eq {a b : ℝ} {m : ℕ} (hab : a ≤ b) (j : ℕ) (u : IntervalHm a b m ℝ) :
    derivL2Sq j (-u) = derivL2Sq j u := by
  rw [← neg_one_smul ℝ u, derivL2Sq_smul hab j (-1) u]; ring

/-- **Specialization of Ragozin Theorem 6 to `optimalDecoder` on `(-1, 1)` (`m = 2`)**. -/
theorem thm6_ragozin_decoder_bounds {N : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {lam_d : ℝ} (hlam : 0 < lam_d) (g : IntervalH2 (-1) 1 ℝ) :
    let u_dec := optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ g.eval (subKnots β A r))
    let L := ragozinL (-1) 1 2 (subKnots β A) lam_d
    (∫ s in Ioo (-1 : ℝ) 1, ((u_dec - g).eval s) ^ 2) ≤ L * ‖g.deriv2‖ ^ 2 ∧
      (∫ s in Ioo (-1 : ℝ) 1, ((u_dec - g).eval s) ^ 2) ≤ ragozinH 2 0 * L * ‖g.deriv2‖ ^ 2 ∧
      (∫ s in Ioo (-1 : ℝ) 1, ((u_dec - g).deriv1 s) ^ 2) ≤
        ragozinH 2 1 * (1 + L / 16) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) * ‖g.deriv2‖ ^ 2 := by
  dsimp only
  let E_iso := IntervalHm.equivIntervalH2 (-1) 1 ℝ
  let G : IntervalHm (-1) 1 2 ℝ := E_iso.symm g
  have hab : (-1 : ℝ) < 1 := by norm_num
  have ht : ∀ r : Fin A.card, subKnots β A r ∈ Icc (-1 : ℝ) 1 :=
    fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r)
  have hmono : StrictMono (subKnots β A) := strictMono_subKnots hβ A
  have hy_eq : (fun r ↦ g.eval (subKnots β A r)) = fun r ↦ G.eval (subKnots β A r) := funext
    fun r ↦ by
      have hev := IntervalHm.equivIntervalH2_eval hab.le G (ht r)
      rwa [E_iso.apply_symm_apply g] at hev
  set u_dec := optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ g.eval (subKnots β A r))
  set S_hm := smoothingSplineHm hab.le (by norm_num) (subKnots β A) ht
    (distinctKnots_of_strictMono hA hmono) hlam (fun r ↦ G.eval (subKnots β A r))
  have hsymm : E_iso.symm (u_dec - g) = -(G - S_hm) := by
    rw [map_sub, equivIntervalH2_symm_optimalDecoder, hy_eq, neg_sub]
  have h0 : (∫ s in Ioo (-1 : ℝ) 1, ((u_dec - g).eval s) ^ 2) = derivL2Sq 0 (G - S_hm) := by
    rw [← derivL2Sq_zero_symm_eq (u_dec - g), hsymm, derivL2Sq_neg_eq hab.le]
  have h1 : (∫ s in Ioo (-1 : ℝ) 1, ((u_dec - g).deriv1 s) ^ 2) = derivL2Sq 1 (G - S_hm) := by
    rw [← derivL2Sq_one_symm_eq (u_dec - g), hsymm, derivL2Sq_neg_eq hab.le]
  have hb_l2 := ragozin_l2_error_bound hab (by norm_num) hA hmono ht hlam G
  have hb0 := thm6_ragozin_noiseless hab (by norm_num) hA hmono ht hlam (by norm_num : 0 ≤ 2) G
  have hb1 := thm6_ragozin_noiseless hab (by norm_num) hA hmono ht hlam (by norm_num : 1 ≤ 2) G
  rw [derivL2Sq_two_symm_eq g] at hb_l2 hb0 hb1
  refine ⟨h0 ▸ hb_l2, h0 ▸ hb0.trans_eq ?_, h1 ▸ hb1.trans_eq ?_⟩
  · rw [show ((0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one,
      show ((2 - 0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  · rw [show (1 - (-1 : ℝ)) ^ (2 * 2) = 16 by norm_num,
      show ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num]

/-- **Eq. (39): Exact stochastic smoothing-spline
bias--variance decomposition** under zero-mean square-integrable observation noise. -/
theorem eq39_spline_bias_variance {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {a b : ℝ} {m n : ℕ} (hab : a ≤ b) (hm : 1 ≤ m)
    (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc a b)
    (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx)) {lam : ℝ} (hlam : 0 < lam)
    (j : ℕ) (f : IntervalHm a b m ℝ) {ε : Ω → Fin n → ℝ}
    (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ)
    (hε_mean : ∀ i : Fin n, ∫ ω, ε ω i ∂ℙ = 0) :
    (∫ ω, derivL2Sq j (f - smoothingSplineHmLinear hab hm t ht hdistinct hlam
        (fun i ↦ f.eval (t i) + ε ω i)) ∂ℙ) =
      derivL2Sq j (f - smoothingSplineHmLinear hab hm t ht hdistinct hlam (fun i ↦ f.eval (t i))) +
      ∫ ω, derivL2Sq j (smoothingSplineHmLinear hab hm t ht hdistinct hlam (ε ω)) ∂ℙ :=
  smoothingSpline_bias_variance_eq ℙ hab hm t ht hdistinct hlam j f hε_mem hε_mean

/-- **Specialization of Eq. (39) to `optimalDecoder` on `(-1, 1)` (`m = 2`)** for `subKnots β A`
and `subNoise ε A`. -/
theorem eq39_optimalDecoder_bias_variance {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {lam_d : ℝ} (hlam : 0 < lam_d) (g : IntervalH2 (-1) 1 ℝ) {ε : Ω_prob → Fin N → Vec 1}
    (hε_mem : ∀ r : Fin A.card, MemLp (fun ω ↦ subNoise ε A ω r) 2 ℙ)
    (hε_mean : ∀ r : Fin A.card, ∫ ω, subNoise ε A ω r ∂ℙ = 0) :
    let u_noisy := fun ω ↦ optimalDecoder β hβ hβ_mem A hA hlam
      (fun r ↦ g.eval (subKnots β A r) + subNoise ε A ω r)
    let u_clean := optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ g.eval (subKnots β A r))
    let u_noise := fun ω ↦ optimalDecoder β hβ hβ_mem A hA hlam (subNoise ε A ω)
    (∫ ω, (∫ s in Ioo (-1 : ℝ) 1, ((u_noisy ω - g).eval s) ^ 2) ∂ℙ) =
        (∫ s in Ioo (-1 : ℝ) 1, ((u_clean - g).eval s) ^ 2) +
          ∫ ω, (∫ s in Ioo (-1 : ℝ) 1, ((u_noise ω).eval s) ^ 2) ∂ℙ ∧
      (∫ ω, (∫ s in Ioo (-1 : ℝ) 1, ((u_noisy ω - g).deriv1 s) ^ 2) ∂ℙ) =
        (∫ s in Ioo (-1 : ℝ) 1, ((u_clean - g).deriv1 s) ^ 2) +
          ∫ ω, (∫ s in Ioo (-1 : ℝ) 1, ((u_noise ω).deriv1 s) ^ 2) ∂ℙ := by
  dsimp only
  let G : IntervalHm (-1) 1 2 ℝ := (IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm g
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have ht : ∀ r : Fin A.card, subKnots β A r ∈ Icc (-1 : ℝ) 1 :=
    fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r)
  have hd := distinct_subKnots hβ hA
  have hy_eq : ∀ r, g.eval (subKnots β A r) = G.eval (subKnots β A r) := fun r ↦ by
    have hev := IntervalHm.equivIntervalH2_eval hab G (ht r)
    rwa [(IntervalHm.equivIntervalH2 (-1) 1 ℝ).apply_symm_apply g] at hev
  have hsub : ∀ (j : ℕ) (y : Fin A.card → ℝ),
      derivL2Sq j ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm
        (optimalDecoder β hβ hβ_mem A hA hlam y - g)) =
      derivL2Sq j (G - smoothingSplineHmLinear hab (by norm_num) (subKnots β A) ht hd hlam y) :=
    fun j y ↦ by
      rw [map_sub, equivIntervalH2_symm_optimalDecoder, ← neg_sub G, derivL2Sq_neg_eq hab]; rfl
  have hlin : ∀ (j : ℕ) (y : Fin A.card → ℝ),
      derivL2Sq j ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm
        (optimalDecoder β hβ hβ_mem A hA hlam y)) =
      derivL2Sq j (smoothingSplineHmLinear hab (by norm_num) (subKnots β A) ht hd hlam y) :=
    fun _ _ ↦ by rw [equivIntervalH2_symm_optimalDecoder]; rfl
  refine ⟨?_, ?_⟩
  · simp_rw [← derivL2Sq_zero_symm_eq, hsub, hlin, hy_eq]
    exact eq39_spline_bias_variance ℙ hab (by norm_num) (subKnots β A) ht hd hlam 0 G hε_mem hε_mean
  · simp_rw [← derivL2Sq_one_symm_eq, hsub, hlin, hy_eq]
    exact eq39_spline_bias_variance ℙ hab (by norm_num) (subKnots β A) ht hd hlam 1 G hε_mem hε_mean

/-- **Bias--variance upper bound for `optimalDecoder` under `IsWorkerNoise`**. -/
theorem eq39_optimalDecoder_workerNoise {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {lam_d σ₀ : ℝ} (hlam : 0 < lam_d) (g : IntervalH2 (-1) 1 ℝ) {ε : Ω_prob → Fin N → Vec 1}
    (hε : IsWorkerNoise ℙ σ₀ ε) :
    let u_noisy := fun ω ↦ optimalDecoder β hβ hβ_mem A hA hlam
      (fun r ↦ g.eval (subKnots β A r) + subNoise ε A ω r)
    let u_clean := optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ g.eval (subKnots β A r))
    let u_card := fun r : Fin A.card ↦ optimalDecoder β hβ hβ_mem A hA hlam (Pi.single r (1 : ℝ))
    (∫ ω, (∫ s in Ioo (-1 : ℝ) 1, ((u_noisy ω - g).eval s) ^ 2) ∂ℙ) ≤
        (∫ s in Ioo (-1 : ℝ) 1, ((u_clean - g).eval s) ^ 2) +
          σ₀ ^ 2 * ∑ r : Fin A.card, ∫ s in Ioo (-1 : ℝ) 1, ((u_card r).eval s) ^ 2 ∧
      (∫ ω, (∫ s in Ioo (-1 : ℝ) 1, ((u_noisy ω - g).deriv1 s) ^ 2) ∂ℙ) ≤
        (∫ s in Ioo (-1 : ℝ) 1, ((u_clean - g).deriv1 s) ^ 2) +
          σ₀ ^ 2 * ∑ r : Fin A.card, ∫ s in Ioo (-1 : ℝ) 1, ((u_card r).deriv1 s) ^ 2 := by
  dsimp only
  obtain ⟨_, hmem, hmean, hvar, huncorr⟩ := hε.subNoise_props A
  obtain ⟨heq0, heq1⟩ := eq39_optimalDecoder_bias_variance ℙ β hβ hβ_mem A hA hlam g hmem hmean
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have ht : ∀ r : Fin A.card, subKnots β A r ∈ Icc (-1 : ℝ) 1 :=
    fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r)
  have hd := distinct_subKnots hβ hA
  have hlin : ∀ (j : ℕ) (y : Fin A.card → ℝ),
      derivL2Sq j ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm
        (optimalDecoder β hβ hβ_mem A hA hlam y)) =
      derivL2Sq j (smoothingSplineHmLinear hab (by norm_num) (subKnots β A) ht hd hlam y) :=
    fun _ _ ↦ by rw [equivIntervalH2_symm_optimalDecoder]; rfl
  have hv0 := smoothingSpline_variance_le_sum_basis ℙ hab (by norm_num) (subKnots β A) ht hd hlam
    0 hmem hvar huncorr
  have hv1 := smoothingSpline_variance_le_sum_basis ℙ hab (by norm_num) (subKnots β A) ht hd hlam
    1 hmem hvar huncorr
  rw [heq0, heq1]; simp_rw [← derivL2Sq_zero_symm_eq, ← derivL2Sq_one_symm_eq, hlin]
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Main Theorem 1: Upper Bound for Noiseless Computation -/

/-- Random noiseless second-order smoothing-spline decoder fitted at surviving worker knots
`ℱ ω`. -/
def noiselessDecoder {Ω_prob : Type*} {N S : ℕ} (ℱ : Ω_prob → Finset (Fin N))
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    (hℱ_card : ∀ ω, N - S ≤ (ℱ ω).card) (hNS : 2 ≤ N - S) {lam_d : ℝ} (hlam : 0 < lam_d)
    (f : ℝ → ℝ) (u_enc : IntervalH2 (-1) 1 ℝ) (ω : Ω_prob) : IntervalH2 (-1) 1 ℝ :=
  optimalDecoder β hβ hβ_mem (ℱ ω) (hNS.trans (hℱ_card ω)) hlam
    (fun r ↦ f (u_enc.eval (subKnots β (ℱ ω) r)))

/-- Definitional unfolding of `noiselessDecoder`. -/
theorem noiselessDecoder_def {Ω_prob : Type*} {N S : ℕ} (ℱ : Ω_prob → Finset (Fin N))
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    (hℱ_card : ∀ ω, N - S ≤ (ℱ ω).card) (hNS : 2 ≤ N - S) {lam_d : ℝ} (hlam : 0 < lam_d)
    (f : ℝ → ℝ) (u_enc : IntervalH2 (-1) 1 ℝ) (ω : Ω_prob) :
    noiselessDecoder ℱ β hβ hβ_mem hℱ_card hNS hlam f u_enc ω =
      optimalDecoder β hβ hβ_mem (ℱ ω) (hNS.trans (hℱ_card ω)) hlam
        (fun r ↦ f (u_enc.eval (subKnots β (ℱ ω) r))) := by rfl

/-- Ragozin mesh-scale prefactor `\widetilde{D}(B)` in Appendix B.1. -/
def thm1Dtilde (B : ℝ) : ℝ := 432 * max B 1 ^ 3 + ragozinD 2 * (4 * max B 1) ^ 4

/-- Definitional unfolding of `thm1Dtilde`. -/
theorem thm1Dtilde_def (B : ℝ) :
    thm1Dtilde B = 432 * max B 1 ^ 3 + ragozinD 2 * (4 * max B 1) ^ 4 := by rfl

/-- Explicit positive constant `C_1(B)` in Main Theorem 1. -/
def thm1Const (B : ℝ) : ℝ :=
  8 * Real.sqrt (ragozinH 2 0 * thm1Dtilde B) *
    Real.sqrt (ragozinH 2 1 * Real.sqrt (1 + thm1Dtilde B / 16) * Real.sqrt (thm1Dtilde B))

/-- Definitional unfolding of `thm1Const`. -/
theorem thm1Const_def (B : ℝ) :
    thm1Const B = 8 * Real.sqrt (ragozinH 2 0 * thm1Dtilde B) *
      Real.sqrt (ragozinH 2 1 * Real.sqrt (1 + thm1Dtilde B / 16) * Real.sqrt (thm1Dtilde B)) := by
  rfl

private lemma thm1Dtilde_pos (B : ℝ) : 0 < thm1Dtilde B := by
  rw [thm1Dtilde_def]
  have : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have := ragozinD_pos 2; positivity

private lemma thm1Dtilde_mono : Monotone thm1Dtilde := fun B₁ B₂ hB ↦ by
  rw [thm1Dtilde_def, thm1Dtilde_def]
  have hm : max B₁ 1 ≤ max B₂ 1 := max_le_max_right 1 hB
  have h0 : 0 ≤ max B₁ 1 := le_trans zero_le_one (le_max_right B₁ 1)
  have hD : 0 ≤ ragozinD 2 := (ragozinD_pos 2).le
  nlinarith [pow_le_pow_left₀ h0 hm 3, mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) 4 : (4 * max B₁ 1) ^ 4 ≤ (4 * max B₂ 1) ^ 4) hD]

/-- Strict positivity `0 < thm1Const B` for all `B : ℝ`. -/
theorem thm1Const_pos (B : ℝ) : 0 < thm1Const B := by
  rw [thm1Const_def]
  have := thm1Dtilde_pos B; have := ragozinH_pos 2 0; have := ragozinH_pos 2 1; positivity

/-- Monotonicity of `thm1Const` in the quasi-uniformity bound `B`. -/
theorem thm1Const_mono : Monotone thm1Const := fun B₁ B₂ hB ↦ by
  rw [thm1Const_def, thm1Const_def]
  have hD := thm1Dtilde_mono hB
  have hH0 := (ragozinH_pos 2 0).le; have hH1 := (ragozinH_pos 2 1).le
  have hs1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD hH0)
  have hs2 := Real.sqrt_le_sqrt (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith :
      1 + thm1Dtilde B₁ / 16 ≤ 1 + thm1Dtilde B₂ / 16)) hH1)
    (Real.sqrt_le_sqrt hD) (Real.sqrt_nonneg _) (by positivity))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by norm_num)) hs2
    (Real.sqrt_nonneg _) (by positivity)

private lemma ragozinL_subKnots_le_thm1Dtilde {N S : ℕ} (hNS : 2 ≤ N - S)
    {β : Fin N → ℝ} (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B) {A : Finset (Fin N)}
    (hcard : N - S ≤ A.card) {lam_d : ℝ} (hlam_nn : 0 ≤ lam_d) (hlam_le : lam_d ≤ ((N : ℝ) ^ 4)⁻¹) :
    ragozinL (-1) 1 2 (subKnots β A) lam_d ≤ thm1Dtilde B * (((S + 1 : ℝ) / (N : ℝ)) ^ 4) ∧
      1 + ragozinL (-1) 1 2 (subKnots β A) lam_d / 16 ≤ 1 + thm1Dtilde B / 16 := by
  have hA : 2 ≤ A.card := hNS.trans hcard
  have hSN : S + 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hB1 : B ≤ max B 1 := le_max_left B 1
  have hB1_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hmax_nn : 0 ≤ subBetaDeltaMax β A := by
    rw [subBetaDeltaMax_def]
    exact (betaDeltaMax_pos (strictMono_subKnots hβ A) (subKnots_mem_Ioo hβ_mem A)).le
  have hmin_pos : 0 < subBetaDeltaMin β A :=
    lt_of_lt_of_le (betaDeltaMin_pos hβ (by omega)) (betaDeltaMin_le_subBetaDeltaMin hβ hA)
  have hratio : subBetaDeltaMax β A / subBetaDeltaMin β A ≤ (S + 1 : ℝ) * max B 1 :=
    (subBetaMeshRatio_le hβ hβ_mem hcard hA hB).trans
      (mul_le_mul_of_nonneg_left hB1 (by positivity))
  have hdmax : subBetaDeltaMax β A ≤ 4 * max B 1 * (S + 1 : ℝ) / (N : ℝ) :=
    (subBetaDeltaMax_le_four_mul_div hβ hβ_mem hcard hA hB).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hN_pos.le)
  have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (A.card_le_univ.trans_eq (Fintype.card_fin N))
  have hprod_card : (A.card : ℝ) * subBetaDeltaMax β A ≤ 4 * max B 1 * (S + 1 : ℝ) :=
    (mul_le_mul hcard_le hdmax hmax_nn hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
  have hP_le : ragozinP 2 (subBetaDeltaMax β A / subBetaDeltaMin β A) ≤
      216 * max B 1 ^ 2 * (S + 1 : ℝ) ^ 2 := by
    refine (ragozinP_mono 2 (div_nonneg hmax_nn hmin_pos.le) hratio).trans_eq ?_
    change 2 * (2 : ℝ) ^ 2 * ((2 + 1 : ℕ) : ℝ) ^ (2 * 2 - 1) *
      ((S + 1 : ℝ) * max B 1) ^ (2 * (2 - 1)) = _; push_cast; ring
  have hS3_lam : (S + 1 : ℝ) ^ 3 * lam_d ≤ ((S + 1 : ℝ) / (N : ℝ)) ^ 4 := by
    have hpow : (S + 1 : ℝ) ^ 3 ≤ (S + 1 : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) S]) (by norm_num)
    calc (S + 1 : ℝ) ^ 3 * lam_d
        ≤ (S + 1 : ℝ) ^ 4 * lam_d := mul_le_mul_of_nonneg_right hpow hlam_nn
      _ ≤ (S + 1 : ℝ) ^ 4 * ((N : ℝ) ^ 4)⁻¹ := mul_le_mul_of_nonneg_left hlam_le (by positivity)
      _ = ((S + 1 : ℝ) / (N : ℝ)) ^ 4 := by rw [div_pow, div_eq_mul_inv]
  have h12 : ragozinP 2 (subBetaDeltaMax β A / subBetaDeltaMin β A) *
      ((A.card : ℝ) * subBetaDeltaMax β A) ≤ 864 * max B 1 ^ 3 * (S + 1 : ℝ) ^ 3 :=
    (mul_le_mul hP_le hprod_card (mul_nonneg (Nat.cast_nonneg _) hmax_nn)
      (by positivity)).trans_eq (by ring)
  have hterm1 : ragozinP 2 (subBetaDeltaMax β A / subBetaDeltaMin β A) *
      ((A.card : ℝ) * subBetaDeltaMax β A) * (lam_d / 2) ≤
      432 * max B 1 ^ 3 * (((S + 1 : ℝ) / (N : ℝ)) ^ 4) :=
    calc _ ≤ (864 * max B 1 ^ 3 * (S + 1 : ℝ) ^ 3) * (lam_d / 2) :=
          mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = 432 * max B 1 ^ 3 * ((S + 1 : ℝ) ^ 3 * lam_d) := by ring
      _ ≤ 432 * max B 1 ^ 3 * (((S + 1 : ℝ) / (N : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hS3_lam (by positivity)
  have hterm2 : ragozinD 2 * subBetaDeltaMax β A ^ 4 ≤
      ragozinD 2 * (4 * max B 1) ^ 4 * (((S + 1 : ℝ) / (N : ℝ)) ^ 4) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmax_nn hdmax 4)
      (ragozinD_pos 2).le).trans_eq (by rw [mul_div_assoc, mul_pow]; ring)
  have hL_eq : ragozinL (-1) 1 2 (subKnots β A) lam_d =
      ragozinP 2 (subBetaDeltaMax β A / subBetaDeltaMin β A) *
        ((A.card : ℝ) * subBetaDeltaMax β A) * (lam_d / 2) +
      ragozinD 2 * subBetaDeltaMax β A ^ 4 := by
    change ragozinP 2 _ * (_ * _) * (lam_d / 2) + ragozinD 2 * _ ^ (2 * 2) = _
    rw [knotDeltaMax_subKnots_eq, knotDeltaMin_subKnots_eq]
  have hL_bd : ragozinL (-1) 1 2 (subKnots β A) lam_d ≤
      thm1Dtilde B * (((S + 1 : ℝ) / (N : ℝ)) ^ 4) := by rw [hL_eq, thm1Dtilde_def]; linarith
  have hfrac : ((S + 1 : ℝ) / (N : ℝ)) ^ 4 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hN_pos).mpr (by exact_mod_cast hSN))
  have hL_top : ragozinL (-1) 1 2 (subKnots β A) lam_d ≤ thm1Dtilde B :=
    hL_bd.trans ((mul_le_mul_of_nonneg_left hfrac (thm1Dtilde_pos B).le).trans_eq (mul_one _))
  exact ⟨hL_bd, by linarith⟩

private lemma memLp_noiselessDecoder_eval {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {lam_d : ℝ} (hlam : 0 < lam_d) (f : ℝ → ℝ) (u_enc : IntervalH2 (-1) 1 ℝ) (t : ℝ) :
    MemLp (fun ω ↦ (noiselessDecoder ℱ β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t) 2 ℙ := by
  classical
  let valAt : Finset (Fin N) → ℝ := fun A ↦ if hA : 2 ≤ A.card then
    (optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ f (u_enc.eval (subKnots β A r)))).eval t else 0
  have heq : (fun ω ↦ (noiselessDecoder ℱ β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t) =
      fun ω ↦ valAt (ℱ ω) := funext fun ω ↦ by
    simp only [valAt, noiselessDecoder_def, hNS.trans (hℱ.card_ge ω), ↓reduceDIte]
  rw [heq]
  refine MemLp.of_bound (hℱ.measurable_comp valAt).aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun A : Finset (Fin N) ↦ |valAt A|)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.le_sup' (fun A : Finset (Fin N) ↦ |valAt A|) (Finset.mem_univ (ℱ ω))

/-- **Noiseless decoder generalization loss bound**:
`ℒ_dec(f̂) ≤ C_1(B) ((S + 1) / N)^3 ‖(f ∘ u_enc)''‖_{L^2}^2`. -/
theorem thm1_decLoss_noiseless {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam_d : ℝ} (hlam : 0 < lam_d) (hlam_le : lam_d ≤ ((N : ℝ) ^ 4)⁻¹)
    (α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) (u_enc : IntervalH2 (-1) 1 ℝ) :
    decLossScalar ℙ α f u_enc.eval
        (fun ω t ↦ (noiselessDecoder ℱ β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t) ≤
      thm1Const B * (((S + 1 : ℝ) / (N : ℝ)) ^ 3) *
        ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) f hf_c2 u_enc).deriv2‖ ^ 2 := by
  classical
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  set g := compIntervalH2 hab f hf_c2 u_enc
  let lossAt : Finset (Fin N) → ℝ := fun A ↦ if hA : 2 ≤ A.card then (2 / (K : ℝ)) * ∑ k : Fin K,
    ((optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ f (u_enc.eval (subKnots β A r)))).eval (α k) -
      f (u_enc.eval (α k))) ^ 2 else 0
  have hdec_eq : decLossScalar ℙ α f u_enc.eval
      (fun ω t ↦ (noiselessDecoder ℱ β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t) =
      ∫ ω, lossAt (ℱ ω) ∂ℙ := by
    rw [decLossScalar_def]
    refine congrArg (fun φ : Ω_prob → ℝ ↦ ∫ ω, φ ω ∂ℙ) (funext fun ω ↦ ?_)
    simp only [lossAt, noiselessDecoder_def, hNS.trans (hℱ.card_ge ω), ↓reduceDIte]
  rw [hdec_eq]
  refine hℱ.integral_le_of_forall ℙ fun A hcard ↦ ?_
  have hA : 2 ≤ A.card := hNS.trans hcard
  simp only [lossAt, hA, ↓reduceDIte]
  have hy_eq : (fun r : Fin A.card ↦ f (u_enc.eval (subKnots β A r))) =
      fun r ↦ g.eval (subKnots β A r) := funext fun r ↦
    (compIntervalH2_eval hab f hf_c2 u_enc
      (Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r))).symm
  set u_A := optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ g.eval (subKnots β A r))
  have hsum_eq : (∑ k : Fin K, ((optimalDecoder β hβ hβ_mem A hA hlam
        (fun r ↦ f (u_enc.eval (subKnots β A r)))).eval (α k) - f (u_enc.eval (α k))) ^ 2) =
      ∑ k : Fin K, ((u_A - g).eval (α k)) ^ 2 := by
    rw [hy_eq]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [IntervalH2.eval_sub hab u_A g (hα k), compIntervalH2_eval hab f hf_c2 u_enc (hα k)]
  rw [hsum_eq]
  obtain ⟨x₀, hx₀, hz⟩ := exists_zero_crossing_noiseless_decoder β hβ hβ_mem A hA hlam g
  have havg := avg_eval_sq_le_eight_sqrt_of_zero_crossing (u_A - g)
    ⟨x₀, Ioo_subset_Icc_self hx₀, hz⟩ hα
  obtain ⟨_, hb0, hb1⟩ := thm6_ragozin_decoder_bounds β hβ hβ_mem A hA hlam g
  obtain ⟨hL_bd, hL16_bd⟩ := ragozinL_subKnots_le_thm1Dtilde hNS hβ hβ_mem hB hcard hlam.le hlam_le
  set L := ragozinL (-1) 1 2 (subKnots β A) lam_d
  set ρ : ℝ := (S + 1 : ℝ) / (N : ℝ)
  have hρ_nn : 0 ≤ ρ := by positivity
  have hL_nn : 0 ≤ L := (ragozinL_pos (by norm_num) 2 (subKnots β A) hlam.le).le
  have hD_nn : 0 ≤ thm1Dtilde B := (thm1Dtilde_pos B).le
  have hH0_nn : 0 ≤ ragozinH 2 0 := (ragozinH_pos 2 0).le
  have hH1_nn : 0 ≤ ragozinH 2 1 := (ragozinH_pos 2 1).le
  have hI0_le : (∫ s in Ioo (-1 : ℝ) 1, ((u_A - g).eval s) ^ 2) ≤
      (ragozinH 2 0 * thm1Dtilde B) * (ρ ^ 2 * ‖g.deriv2‖) ^ 2 :=
    (hb0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL_bd hH0_nn) (sq_nonneg _))).trans_eq (by ring)
  have hsqrt0 : Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, ((u_A - g).eval s) ^ 2) ≤
      Real.sqrt (ragozinH 2 0 * thm1Dtilde B) * (ρ ^ 2 * ‖g.deriv2‖) :=
    (Real.sqrt_le_sqrt hI0_le).trans_eq <| by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (sq_nonneg ρ) (norm_nonneg _))]
  have hL_half : L ^ (1 / 2 : ℝ) ≤ Real.sqrt (thm1Dtilde B) * ρ ^ 2 := by
    rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_le_sqrt hL_bd).trans_eq <| by
      rw [Real.sqrt_mul hD_nn, show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg ρ)]
  have hL16_half : (1 + L / 16) ^ (1 / 2 : ℝ) ≤ Real.sqrt (1 + thm1Dtilde B / 16) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hL16_bd
  have hI1_le : (∫ s in Ioo (-1 : ℝ) 1, ((u_A - g).deriv1 s) ^ 2) ≤
      (ragozinH 2 1 * Real.sqrt (1 + thm1Dtilde B / 16) * Real.sqrt (thm1Dtilde B)) *
        (ρ * ‖g.deriv2‖) ^ 2 := by
    have hprod_half : ragozinH 2 1 * (1 + L / 16) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤
        ragozinH 2 1 * Real.sqrt (1 + thm1Dtilde B / 16) * (Real.sqrt (thm1Dtilde B) * ρ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL16_half hH1_nn) hL_half
        (Real.rpow_nonneg hL_nn _) (by positivity)
    exact (hb1.trans (mul_le_mul_of_nonneg_right hprod_half (sq_nonneg _))).trans_eq (by ring)
  have hsqrt1 : Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, ((u_A - g).deriv1 s) ^ 2) ≤
      Real.sqrt (ragozinH 2 1 * Real.sqrt (1 + thm1Dtilde B / 16) * Real.sqrt (thm1Dtilde B)) *
        (ρ * ‖g.deriv2‖) :=
    (Real.sqrt_le_sqrt hI1_le).trans_eq <| by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg hρ_nn (norm_nonneg _))]
  exact havg.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsqrt0 (by norm_num)) hsqrt1
    (Real.sqrt_nonneg _) (by positivity)).trans_eq (by rw [thm1Const_def]; ring))

/-- **Main Theorem 1: Upper bound for
noiseless coded computation (`σ₀ = 0`).** -/
theorem thm1_conv_rate_noiseless {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam_d : ℝ} (hlam : 0 < lam_d) (hlam_le : lam_d ≤ ((N : ℝ) ^ 4)⁻¹)
    (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) {q : ℝ} (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|)
    (u_enc : IntervalH2 (-1) 1 ℝ) :
    letccRiskScalar ℙ x α f
        (fun ω t ↦ (noiselessDecoder ℱ β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t) ≤
      thm1Const B * (((S + 1 : ℝ) / (N : ℝ)) ^ 3) *
          ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) f hf_c2 u_enc).deriv2‖ ^ 2 +
        (2 * q ^ 2 / (K : ℝ)) * ∑ k : Fin K, (u_enc.eval (α k) - x k) ^ 2 := by
  have hdecomp := letccRiskScalar_le_decLossScalar_add_encLossScalar ℙ x α f u_enc.eval
    (fun ω t ↦ (noiselessDecoder ℱ β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t)
    (fun k ↦ memLp_noiselessDecoder_eval ℙ hℱ hNS β hβ hβ_mem hlam f u_enc (α k))
  have hdec := thm1_decLoss_noiseless ℙ hℱ hNS β hβ hβ_mem hB hlam hlam_le α hα f hf_c2 u_enc
  have henc := encLoss_scalar_le_of_lipschitz x α f u_enc.eval hlip
  linarith

/-! ### 3. Main Theorem 3 (Noiseless): Regularized Encoder Objective & Representer Minimizer -/

/-- Noiseless encoder regularization weight `\lambda_e = C_1(B) ((S + 1) / N)^3 (q^2 + \nu^2)`. -/
def encoderLamNoiseless (N S : ℕ) (B q ν : ℝ) : ℝ :=
  thm1Const B * (((S + 1 : ℝ) / (N : ℝ)) ^ 3) * (q ^ 2 + ν ^ 2)

/-- Definitional unfolding of `encoderLamNoiseless`. -/
theorem encoderLamNoiseless_def (N S : ℕ) (B q ν : ℝ) :
    encoderLamNoiseless N S B q ν =
      thm1Const B * (((S + 1 : ℝ) / (N : ℝ)) ^ 3) * (q ^ 2 + ν ^ 2) := by rfl

/-- Nonnegativity of `encoderLamNoiseless`. -/
theorem encoderLamNoiseless_nonneg (N S : ℕ) (B q ν : ℝ) :
    0 ≤ encoderLamNoiseless N S B q ν := by
  rw [encoderLamNoiseless_def]; have := thm1Const_pos B; positivity

/-- Strict positivity of `encoderLamNoiseless` when `1 ≤ N` and `0 < q^2 + ν^2`. -/
theorem encoderLamNoiseless_pos {N : ℕ} (hN : 1 ≤ N) (S : ℕ) (B : ℝ) {q ν : ℝ}
    (hqν : 0 < q ^ 2 + ν ^ 2) : 0 < encoderLamNoiseless N S B q ν := by
  rw [encoderLamNoiseless_def]
  have := thm1Const_pos B; have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  positivity

/-- Continuity of the quadratic encoder penalty `encoderPsi` on `[0, \infty)`. -/
theorem continuousOn_encoderPsi : ContinuousOn encoderPsi (Ici 0) := by
  rw [show encoderPsi = fun t ↦ 73 * t + 4 * 73 ^ 2 * t ^ 2 from funext encoderPsi_def]; fun_prop

/-- Coercivity `encoderPsi t \to +\infty` as `t \to +\infty`. -/
theorem tendsto_encoderPsi_atTop : Filter.Tendsto encoderPsi Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b, fun t ht ↦ by
    rw [encoderPsi_def]
    nlinarith [sq_nonneg t, (le_max_left 0 b).trans ht, (le_max_right 0 b).trans ht]⟩

/-- **Main Theorem 3, noiseless case:** for `C^2`, `q`-Lipschitz `f` with `|f''| ≤ ν`, the noiseless
`LeTCC` risk is bounded by `encoderRegObjective` with `encoderPsi` and `encoderLamNoiseless`. -/
theorem thm3_optimal_encoder_noiseless {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam_d : ℝ} (hlam : 0 < lam_d) (hlam_le : lam_d ≤ ((N : ℝ) ^ 4)⁻¹)
    (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) {q ν : ℝ}
    (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|)
    (hν : ∀ s : ℝ, |deriv (deriv f) s| ≤ ν) (u_enc : IntervalH2 (-1) 1 ℝ) :
    letccRiskScalar ℙ x α f
        (fun ω t ↦ (noiselessDecoder ℱ β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t) ≤
      encoderRegObjective α x q (encoderLamNoiseless N S B q ν) encoderPsi u_enc := by
  have h1 := thm1_conv_rate_noiseless ℙ hℱ hNS β hβ hβ_mem hB hlam hlam_le x α hα f hf_c2 hlip u_enc
  have h71 := eq71_comp_deriv2_sq_le hf_c2 hlip hν u_enc
  have hmul := mul_le_mul_of_nonneg_left h71
    (mul_nonneg (thm1Const_pos B).le (by positivity : (0 : ℝ) ≤ ((S + 1 : ℝ) / (N : ℝ)) ^ 3))
  rw [encoderRegObjective_def, encoderLamNoiseless_def]; linarith

/-- **Existence and kernel-span representation of a global optimal noiseless encoder**. -/
theorem thm3_exists_kernel_optimal_encoder_noiseless {N S K : ℕ} {α : Fin K → ℝ}
    (hα : ∀ k : Fin K, α k ∈ Icc (-1 : ℝ) 1) (x : Fin K → ℝ) {B q ν : ℝ}
    (hlam_e : 0 < encoderLamNoiseless N S B q ν) :
    (∃ u_star : IntervalH2 (-1) 1 ℝ,
      IsMinOn (encoderRegObjective α x q (encoderLamNoiseless N S B q ν) encoderPsi)
          Set.univ u_star ∧
        ∃ z : Fin K → ℝ, ∀ t ∈ Icc (-1 : ℝ) 1,
          u_star.eval t = ∑ k : Fin K, z k * intervalHmKernel (-1) 1 2 t (α k)) ∧
    ∀ u : IntervalH2 (-1) 1 ℝ,
      IsMinOn (encoderRegObjective α x q (encoderLamNoiseless N S B q ν) encoderPsi) Set.univ u →
        ∃ z : Fin K → ℝ, ∀ t ∈ Icc (-1 : ℝ) 1,
          u.eval t = ∑ k : Fin K, z k * intervalHmKernel (-1) 1 2 t (α k) :=
  ⟨exists_isMinOn_encoderRegObjective hα q hlam_e continuousOn_encoderPsi encoderPsi_mono
    tendsto_encoderPsi_atTop,
   fun _ hu ↦ thm3_encoder_representer_span hα hlam_e strictMonoOn_encoderPsi hu⟩

/-! ### 4. Proposition 1: Quadratic Smoothing-Spline Encoder Relaxation -/

private lemma poly_deriv2_memLp {a b : ℝ} (hab : a ≤ b) (P : ℝ[X]) :
    MemLp (fun t ↦ P.derivative.derivative.eval t) 2 (volume.restrict (Ioc a b)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hcont : Continuous fun t : ℝ ↦ P.derivative.derivative.eval t :=
    P.derivative.derivative.continuous
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    hcont.norm.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable ‖P.derivative.derivative.eval x₀‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hx₀ (Ioc_subset_Icc_self ht)

/-- Canonical embedding of a real polynomial `P : ℝ[X]` into `IntervalH2 a b ℝ` (`a ≤ b`). -/
def polyToIntervalH2 {a b : ℝ} (hab : a ≤ b) (P : ℝ[X]) : IntervalH2 a b ℝ :=
  ⟨P.eval a, P.derivative.eval a, (poly_deriv2_memLp hab P).toLp _⟩

/-- Almost-everywhere formula `(polyToIntervalH2 hab P).deriv2 =ᵐ P''.eval` on `(a, b]`. -/
theorem polyToIntervalH2_deriv2_ae {a b : ℝ} (hab : a ≤ b) (P : ℝ[X]) :
    ((polyToIntervalH2 hab P).deriv2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioc a b)]
      fun t ↦ P.derivative.derivative.eval t :=
  (poly_deriv2_memLp hab P).coeFn_toLp

/-- Pointwise first derivative `(polyToIntervalH2 hab P).deriv1 t = P'.eval t` on `[a, b]`. -/
theorem polyToIntervalH2_deriv1 {a b : ℝ} (hab : a ≤ b) (P : ℝ[X]) {t : ℝ} (ht : t ∈ Icc a b) :
    (polyToIntervalH2 hab P).deriv1 t = P.derivative.eval t := by
  rw [IntervalH2.deriv1_def, intervalIntegral.integral_of_le ht.1]
  have hae := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
    (polyToIntervalH2_deriv2_ae hab P)
  have hftc : (∫ s in Ioc a t, P.derivative.derivative.eval s) =
      P.derivative.eval t - P.derivative.eval a := by
    rw [← intervalIntegral.integral_of_le ht.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      P.derivative.continuous.continuousOn (fun s _ ↦ P.derivative.hasDerivAt s)
      (P.derivative.derivative.continuous.intervalIntegrable a t)
  change P.derivative.eval a + _ = P.derivative.eval t
  rw [MeasureTheory.integral_congr_ae hae, hftc, add_sub_cancel]

/-- Pointwise evaluation `(polyToIntervalH2 hab P).eval t = P.eval t` on `[a, b]`. -/
theorem polyToIntervalH2_eval {a b : ℝ} (hab : a ≤ b) (P : ℝ[X]) {t : ℝ} (ht : t ∈ Icc a b) :
    (polyToIntervalH2 hab P).eval t = P.eval t := by
  rw [IntervalH2.eval_def]
  have hcongr : (∫ r in a..t, (polyToIntervalH2 hab P).deriv1 r) =
      ∫ r in a..t, P.derivative.eval r :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le ht.1] at hr; exact polyToIntervalH2_deriv1 hab P ⟨hr.1, hr.2.trans ht.2⟩
  have hftc : (∫ r in a..t, P.derivative.eval r) = P.eval t - P.eval a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 P.continuous.continuousOn
      (fun r _ ↦ P.hasDerivAt r) (P.derivative.continuous.intervalIntegrable a t)
  change P.eval a + _ = P.eval t; rw [hcongr, hftc, add_sub_cancel]

/-- Linear penalty coefficient `m_1 = 73` in Proposition 1. -/
def prop1M1 : ℝ := 73

/-- Definitional unfolding of `prop1M1`. -/
theorem prop1M1_def : prop1M1 = 73 := by rfl

/-- Quadratic penalty coefficient `m_2 = 4 · 73^2` in Proposition 1. -/
def prop1M2 : ℝ := 4 * 73 ^ 2

/-- Definitional unfolding of `prop1M2`. -/
theorem prop1M2_def : prop1M2 = 4 * 73 ^ 2 := by rfl

/-- Quadratic smoothing-spline encoder relaxation `\widetilde{R}(u)` in Proposition 1. -/
def encoderLinearUpperBound {K : ℕ} (α x : Fin K → ℝ) (q lam_e M : ℝ)
    (u : IntervalH2 (-1) 1 ℝ) : ℝ :=
  (2 * q ^ 2 / (K : ℝ)) * (∑ k : Fin K, (u.eval (α k) - x k) ^ 2) +
    lam_e * (prop1M1 + prop1M2 * M) * (M + ‖u.deriv2‖ ^ 2)

/-- Definitional unfolding of `encoderLinearUpperBound`. -/
theorem encoderLinearUpperBound_def {K : ℕ} (α x : Fin K → ℝ) (q lam_e M : ℝ)
    (u : IntervalH2 (-1) 1 ℝ) :
    encoderLinearUpperBound α x q lam_e M u =
      (2 * q ^ 2 / (K : ℝ)) * (∑ k : Fin K, (u.eval (α k) - x k) ^ 2) +
        lam_e * (prop1M1 + prop1M2 * M) * (M + ‖u.deriv2‖ ^ 2) := by rfl

/-- Explicit `(α, x)`-only Kimeldorf--Wahba squared-norm bound `M(α, x)` in Proposition 1. -/
def prop1M {K : ℕ} (α x : Fin K → ℝ) : ℝ :=
  let u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
    (Lagrange.interpolate Finset.univ α x)
  let I0 := 4 * ragozinP 2 (betaDeltaMax α / betaDeltaMin α) * betaDeltaMax α *
      (∑ k : Fin K, (x k) ^ 2) + ragozinD 2 * betaDeltaMax α ^ 4 * ‖u_lagr.deriv2‖ ^ 2
  9 * (1 + interpConst 2 1) * (I0 + ‖u_lagr.deriv2‖ ^ 2)

/-- Definitional unfolding of `prop1M`. -/
theorem prop1M_def {K : ℕ} (α x : Fin K → ℝ) :
    prop1M α x =
      let u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
        (Lagrange.interpolate Finset.univ α x)
      let I0 := 4 * ragozinP 2 (betaDeltaMax α / betaDeltaMin α) * betaDeltaMax α *
          (∑ k : Fin K, (x k) ^ 2) + ragozinD 2 * betaDeltaMax α ^ 4 * ‖u_lagr.deriv2‖ ^ 2
      9 * (1 + interpConst 2 1) * (I0 + ‖u_lagr.deriv2‖ ^ 2) := by rfl

private lemma lagrange_polyToIntervalH2_eval {K : ℕ} {α : Fin K → ℝ}
    (hα_inj : Function.Injective α) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1) (x : Fin K → ℝ) (k : Fin K) :
    (polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
      (Lagrange.interpolate Finset.univ α x)).eval (α k) = x k := by
  rw [polyToIntervalH2_eval (by norm_num) _ (hα k)]
  exact Lagrange.eval_interpolate_at_node x hα_inj.injOn (Finset.mem_univ k)

private lemma encoderLinearUpperBound_eq_splineObjective {K : ℕ} {α : Fin K → ℝ}
    (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1) (x : Fin K → ℝ) {q : ℝ} (hq : 0 < q) (lam_e M : ℝ)
    (u : IntervalH2 (-1) 1 ℝ) :
    encoderLinearUpperBound α x q lam_e M u =
      (2 * q ^ 2) * smoothingSplineHmObjective α x (lam_e * (prop1M1 + prop1M2 * M) / (2 * q ^ 2))
          ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm u) +
        lam_e * (prop1M1 + prop1M2 * M) * M := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hq2_ne : (2 * q ^ 2 : ℝ) ≠ 0 := by positivity
  rw [encoderLinearUpperBound_def]
  change _ = (2 * q ^ 2) * ((1 / (K : ℝ)) *
      (∑ k : Fin K, ‖((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm u).eval (α k) - x k‖ ^ 2) +
      (lam_e * (prop1M1 + prop1M2 * M) / (2 * q ^ 2)) * ‖u.deriv2‖ ^ 2) +
    lam_e * (prop1M1 + prop1M2 * M) * M
  have hsum : (∑ k : Fin K,
        ‖((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm u).eval (α k) - x k‖ ^ 2) =
      ∑ k : Fin K, (u.eval (α k) - x k) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
    have hev := IntervalHm.equivIntervalH2_eval hab
      ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm u) (hα k)
    rw [(IntervalHm.equivIntervalH2 (-1) 1 ℝ).apply_symm_apply u] at hev
    rw [← hev, Real.norm_eq_abs, sq_abs]
  rw [hsum]; field_simp [hq2_ne]; ring

/-- **Proposition 1:
Quadratic smoothing-spline encoder relaxation and `(α, x)`-uniform Sobolev norm bound.** -/
theorem prop1_encoder_optimal {K : ℕ} (hK : 2 ≤ K) {α : Fin K → ℝ}
    (hα_mono : StrictMono α) (hα_mem : ∀ k, α k ∈ Ioo (-1 : ℝ) 1) (x : Fin K → ℝ) :
    0 ≤ prop1M α x ∧
      (∀ (q lam_e : ℝ) (u_enc : IntervalH2 (-1) 1 ℝ),
        0 ≤ lam_e → ‖u_enc‖ ^ 2 ≤ prop1M α x →
          encoderRegObjective α x q lam_e encoderPsi u_enc ≤
            encoderLinearUpperBound α x q lam_e (prop1M α x) u_enc) ∧
      (∀ {q lam_e : ℝ}, 0 < q → 0 < lam_e →
        ∃! u_star : IntervalH2 (-1) 1 ℝ,
          IsMinOn (encoderLinearUpperBound α x q lam_e (prop1M α x)) Set.univ u_star) ∧
      (∀ {q lam_e : ℝ} (u_star : IntervalH2 (-1) 1 ℝ), 0 < q → 0 < lam_e →
        IsMinOn (encoderLinearUpperBound α x q lam_e (prop1M α x)) Set.univ u_star →
          ‖u_star‖ ^ 2 ≤ prop1M α x) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hα_icc : ∀ k, α k ∈ Icc (-1 : ℝ) 1 := fun k ↦ Ioo_subset_Icc_self (hα_mem k)
  have hd_pos : 0 < betaDeltaMax α := betaDeltaMax_pos hα_mono hα_mem
  have hP_nn : 0 ≤ ragozinP 2 (betaDeltaMax α / betaDeltaMin α) := ragozinP_nonneg 2 _
  have hD_pos : 0 < ragozinD 2 := ragozinD_pos 2
  have hIC_pos : 0 < interpConst 2 1 := by
    have hH := ragozinH_pos 2 1; change 0 < 2 * interpConst 2 1 at hH; linarith
  have hM_nn : 0 ≤ prop1M α x := by
    rw [prop1M_def]; dsimp only
    have : 0 ≤ ∑ k : Fin K, (x k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; positivity
  refine ⟨hM_nn, ?_, ?_, ?_⟩
  · intro q lam_e u_enc hlam_nn hu_le
    rw [encoderRegObjective_def, encoderLinearUpperBound_def, encoderPsi_def, prop1M1_def,
      prop1M2_def]
    set t := ‖u_enc‖ ^ 2
    have hpsi_le : 73 * t + 4 * 73 ^ 2 * t ^ 2 ≤ (73 + 4 * 73 ^ 2 * prop1M α x) * t := by
      nlinarith [sq_nonneg ‖u_enc‖]
    have hprod_le := hpsi_le.trans (mul_le_mul_of_nonneg_left
      (by linarith [sq_nonneg ‖u_enc.deriv2‖] : t ≤ prop1M α x + ‖u_enc.deriv2‖ ^ 2)
      (by positivity))
    linarith [mul_le_mul_of_nonneg_left hprod_le hlam_nn]
  · intro q lam_e hq hlam_e
    set M := prop1M α x
    have hc_pos : 0 < prop1M1 + prop1M2 * M := by rw [prop1M1_def, prop1M2_def]; positivity
    set μ := lam_e * (prop1M1 + prop1M2 * M) / (2 * q ^ 2)
    have hμ : 0 < μ := by dsimp [μ]; positivity
    obtain ⟨w_star, hw_min, hw_uniq⟩ := existsUnique_isMinOn_smoothingSplineHmObjective
      (a := -1) (b := 1) (m := 2) (E := ℝ) hab.le (by norm_num) α hα_icc
      (distinctKnots_of_strictMono hK hα_mono) hμ x
    let E_iso := IntervalHm.equivIntervalH2 (-1) 1 ℝ
    have hq2_pos : 0 < 2 * q ^ 2 := by positivity
    have hiff : ∀ u : IntervalH2 (-1) 1 ℝ,
        IsMinOn (encoderLinearUpperBound α x q lam_e M) Set.univ u ↔
          IsMinOn (smoothingSplineHmObjective α x μ) Set.univ (E_iso.symm u) :=
      fun u ↦ ⟨fun hu w _ ↦ by
        have h1 : encoderLinearUpperBound α x q lam_e M u ≤
            encoderLinearUpperBound α x q lam_e M (E_iso w) := hu (Set.mem_univ (E_iso w))
        rw [encoderLinearUpperBound_eq_splineObjective hα_icc x hq lam_e M u,
          encoderLinearUpperBound_eq_splineObjective hα_icc x hq lam_e M (E_iso w),
          E_iso.symm_apply_apply w] at h1
        exact (mul_le_mul_iff_right₀ hq2_pos).mp (by dsimp only [E_iso, μ] at h1 ⊢; linarith),
      fun hw v _ ↦ by
        have h1 : smoothingSplineHmObjective α x μ (E_iso.symm u) ≤
            smoothingSplineHmObjective α x μ (E_iso.symm v) := hw (Set.mem_univ (E_iso.symm v))
        change encoderLinearUpperBound α x q lam_e M u ≤ encoderLinearUpperBound α x q lam_e M v
        rw [encoderLinearUpperBound_eq_splineObjective hα_icc x hq lam_e M u,
          encoderLinearUpperBound_eq_splineObjective hα_icc x hq lam_e M v]
        dsimp only [E_iso, μ] at h1 ⊢; linarith [mul_le_mul_of_nonneg_left h1 hq2_pos.le]⟩
    exact ⟨E_iso w_star, (hiff (E_iso w_star)).mpr (by rwa [E_iso.symm_apply_apply]),
      fun u hu ↦ E_iso.symm.injective
        ((hw_uniq (E_iso.symm u) ((hiff u).mp hu)).trans (E_iso.symm_apply_apply w_star).symm)⟩
  · intro q lam_e u_star hq hlam_e hu_min
    set M := prop1M α x
    set C_reg := lam_e * (prop1M1 + prop1M2 * M)
    have hC_pos : 0 < C_reg := by dsimp [C_reg]; rw [prop1M1_def, prop1M2_def]; positivity
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hqK_pos : 0 < 2 * q ^ 2 / (K : ℝ) := by positivity
    have hmin0 : encoderLinearUpperBound α x q lam_e M u_star ≤
        encoderLinearUpperBound α x q lam_e M 0 := hu_min (Set.mem_univ 0)
    rw [encoderLinearUpperBound_def, encoderLinearUpperBound_def, show
        (∑ k : Fin K, ((0 : IntervalH2 (-1) 1 ℝ).eval (α k) - x k) ^ 2) = ∑ k : Fin K, (x k) ^ 2
        from Finset.sum_congr rfl fun k _ ↦ by
          rw [IntervalH2.eval_zero (hα_icc k), zero_sub, neg_sq],
      IntervalH2.zero_deriv2, norm_zero, zero_pow two_ne_zero, add_zero] at hmin0
    have hres_le : (∑ k : Fin K, (u_star.eval (α k) - x k) ^ 2) ≤ ∑ k : Fin K, (x k) ^ 2 :=
      (mul_le_mul_iff_right₀ hqK_pos).mp (by nlinarith [sq_nonneg ‖u_star.deriv2‖])
    have hval_le : (∑ k : Fin K, (u_star.eval (α k)) ^ 2) ≤ 4 * ∑ k : Fin K, (x k) ^ 2 := by
      have hpt : (∑ k : Fin K, (u_star.eval (α k)) ^ 2) ≤
          2 * (∑ k : Fin K, (u_star.eval (α k) - x k) ^ 2) + 2 * ∑ k : Fin K, (x k) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg ((u_star.eval (α k) - x k) - x k)]
      linarith
    set u_lagr := polyToIntervalH2 hab.le (Lagrange.interpolate Finset.univ α x)
    have hmin_lagr : encoderLinearUpperBound α x q lam_e M u_star ≤
        encoderLinearUpperBound α x q lam_e M u_lagr := hu_min (Set.mem_univ u_lagr)
    rw [encoderLinearUpperBound_def, encoderLinearUpperBound_def, show
        (∑ k : Fin K, (u_lagr.eval (α k) - x k) ^ 2) = 0 from Finset.sum_eq_zero fun k _ ↦ by
          rw [lagrange_polyToIntervalH2_eval hα_mono.injective hα_icc x k, sub_self, sq, mul_zero],
      mul_zero, zero_add] at hmin_lagr
    have hd2_le : ‖u_star.deriv2‖ ^ 2 ≤ ‖u_lagr.deriv2‖ ^ 2 := by
      have hdata_nn : 0 ≤ (2 * q ^ 2 / (K : ℝ)) * ∑ k : Fin K, (u_star.eval (α k) - x k) ^ 2 :=
        mul_nonneg hqK_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [(mul_le_mul_iff_right₀ hC_pos).mp
        (show C_reg * (M + ‖u_star.deriv2‖ ^ 2) ≤ C_reg * (M + ‖u_lagr.deriv2‖ ^ 2) by
          dsimp [C_reg]; linarith)]
    let w_star := (IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm u_star
    have hw_eval : (∑ k : Fin K, (w_star.eval (α k)) ^ 2) =
        ∑ k : Fin K, (u_star.eval (α k)) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
      have hev := IntervalHm.equivIntervalH2_eval hab.le w_star (hα_icc k)
      rw [(IntervalHm.equivIntervalH2 (-1) 1 ℝ).apply_symm_apply u_star] at hev; rw [← hev]
    set I0_bd := 4 * ragozinP 2 (betaDeltaMax α / betaDeltaMin α) * betaDeltaMax α *
        (∑ k : Fin K, (x k) ^ 2) + ragozinD 2 * betaDeltaMax α ^ 4 * ‖u_lagr.deriv2‖ ^ 2
    have hrag0 := derivL2Sq_zero_le_ragozin hab (by norm_num : 1 ≤ 2) hK hα_mono hα_icc w_star
    rw [knotDeltaMax_eq_betaDeltaMax, knotDeltaMin_eq_betaDeltaMin, hw_eval,
      derivL2Sq_two_symm_eq u_star] at hrag0
    have hI0_le : derivL2Sq 0 w_star ≤ I0_bd := by
      have h1 : ragozinP 2 (betaDeltaMax α / betaDeltaMin α) * ((K : ℝ) * betaDeltaMax α) *
          ((1 / (K : ℝ)) * ∑ k : Fin K, (u_star.eval (α k)) ^ 2) ≤
          4 * ragozinP 2 (betaDeltaMax α / betaDeltaMin α) * betaDeltaMax α *
            (∑ k : Fin K, (x k) ^ 2) := by
        rw [show ragozinP 2 (betaDeltaMax α / betaDeltaMin α) * ((K : ℝ) * betaDeltaMax α) *
            ((1 / (K : ℝ)) * ∑ k : Fin K, (u_star.eval (α k)) ^ 2) =
          ragozinP 2 (betaDeltaMax α / betaDeltaMin α) * betaDeltaMax α *
            ∑ k : Fin K, (u_star.eval (α k)) ^ 2 by field_simp [hK_pos.ne']]
        exact (mul_le_mul_of_nonneg_left hval_le (mul_nonneg hP_nn hd_pos.le)).trans_eq (by ring)
      exact hrag0.trans (add_le_add h1 (mul_le_mul_of_nonneg_left hd2_le (by positivity)))
    have hgn := derivL2Sq_interp_le hab (by norm_num : 1 ≤ 2) zero_lt_one
      (by norm_num : (1 : ℝ) ≤ 1 - (-1)) w_star
    rw [inv_one, one_pow, one_mul, one_mul, derivL2Sq_two_symm_eq u_star] at hgn
    have hI1_le : derivL2Sq 1 w_star ≤ interpConst 2 1 * (I0_bd + ‖u_lagr.deriv2‖ ^ 2) :=
      hgn.trans (mul_le_mul_of_nonneg_left (add_le_add hI0_le hd2_le) hIC_pos.le)
    have hsob_eq : u_star.sobolevH2Norm ^ 2 =
        derivL2Sq 0 w_star + derivL2Sq 1 w_star + ‖u_star.deriv2‖ ^ 2 := by
      rw [u_star.sobolevH2Norm_sq, derivL2Sq_zero_symm_eq u_star, derivL2Sq_one_symm_eq u_star,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      simp_rw [Real.norm_eq_abs, sq_abs]
    have h9 := (cor4_norm_equiv_unit u_star).1
    have hM_eq : prop1M α x = 9 * (1 + interpConst 2 1) * (I0_bd + ‖u_lagr.deriv2‖ ^ 2) := by
      rw [prop1M_def]
    dsimp only [M]; rw [hM_eq]; linarith

/-- **Proposition 1(i) end-to-end risk bound (`\label{prop:encoder_optimal}`, line 425):**
any encoder `u_enc` with `‖u_enc‖^2 ≤ prop1M α x` satisfies
`\mathcal{R}(\hat{f}) \le \widetilde{R}(u_{\mathrm{enc}})`. -/
theorem prop1_letccRisk_le_encoderLinearUpperBound {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ} (hK : 2 ≤ K)
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam_d : ℝ} (hlam : 0 < lam_d) (hlam_le : lam_d ≤ ((N : ℝ) ^ 4)⁻¹)
    (x : Fin K → ℝ) {α : Fin K → ℝ} (hα_mono : StrictMono α)
    (hα_mem : ∀ k, α k ∈ Ioo (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) {q ν : ℝ}
    (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|)
    (hν : ∀ s : ℝ, |deriv (deriv f) s| ≤ ν)
    {u_enc : IntervalH2 (-1) 1 ℝ} (hu_enc : ‖u_enc‖ ^ 2 ≤ prop1M α x) :
    letccRiskScalar ℙ x α f
        (fun ω t ↦ (noiselessDecoder ℱ β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t) ≤
      encoderLinearUpperBound α x q (encoderLamNoiseless N S B q ν) (prop1M α x) u_enc :=
  (thm3_optimal_encoder_noiseless ℙ hℱ hNS β hβ hβ_mem hB hlam hlam_le x α
    (fun k ↦ Ioo_subset_Icc_self (hα_mem k)) f hf_c2 hlip hν u_enc).trans
    ((prop1_encoder_optimal hK hα_mono hα_mem x).2.1 q (encoderLamNoiseless N S B q ν) u_enc
      (encoderLamNoiseless_nonneg N S B q ν) hu_enc)

/-! ### 5. Main Theorem 4 (Noiseless): `O(((S + 1) / N)^3)` Convergence Rate -/

/-- **Main Theorem 4, noiseless convergence rate:** both the Lagrange interpolating polynomial
encoder `u_lagr`
(depending solely on `(α, x)` with zero training loss) and every global minimizer `u_star` of
`encoderRegObjective` achieve `\mathcal{R}(\hat{f}) \le C_1(B) (q^2 + \nu^2)
\psi(\|u_{\mathrm{lagr}}\|^2) ((S + 1) / N)^3`. -/
theorem thm4_conv_rate_noiseless {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam_d : ℝ} (hlam : 0 < lam_d) (hlam_le : lam_d ≤ ((N : ℝ) ^ 4)⁻¹)
    (x : Fin K → ℝ) {α : Fin K → ℝ} (hα_inj : Function.Injective α)
    (hα_mem : ∀ k, α k ∈ Ioo (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) {q ν : ℝ}
    (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|)
    (hν : ∀ s : ℝ, |deriv (deriv f) s| ≤ ν) :
    let u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
      (Lagrange.interpolate Finset.univ α x)
    letccRiskScalar ℙ x α f
        (fun ω t ↦ (noiselessDecoder ℱ β hβ hβ_mem hℱ.card_ge hNS hlam f u_lagr ω).eval t) ≤
      thm1Const B * (q ^ 2 + ν ^ 2) * encoderPsi (‖u_lagr‖ ^ 2) *
        (((S + 1 : ℝ) / (N : ℝ)) ^ 3) ∧
    ∀ u_star : IntervalH2 (-1) 1 ℝ,
      IsMinOn (encoderRegObjective α x q (encoderLamNoiseless N S B q ν) encoderPsi)
        Set.univ u_star →
        letccRiskScalar ℙ x α f
            (fun ω t ↦ (noiselessDecoder ℱ β hβ hβ_mem hℱ.card_ge hNS hlam f u_star ω).eval t) ≤
          thm1Const B * (q ^ 2 + ν ^ 2) * encoderPsi (‖u_lagr‖ ^ 2) *
            (((S + 1 : ℝ) / (N : ℝ)) ^ 3) := by
  dsimp only
  have hα_icc : ∀ k, α k ∈ Icc (-1 : ℝ) 1 := fun k ↦ Ioo_subset_Icc_self (hα_mem k)
  set u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
    (Lagrange.interpolate Finset.univ α x)
  have hlagr_obj : encoderRegObjective α x q (encoderLamNoiseless N S B q ν) encoderPsi u_lagr =
      thm1Const B * (q ^ 2 + ν ^ 2) * encoderPsi (‖u_lagr‖ ^ 2) *
        (((S + 1 : ℝ) / (N : ℝ)) ^ 3) := by
    rw [encoderRegObjective_def, encoderLamNoiseless_def, show
      (∑ k : Fin K, (u_lagr.eval (α k) - x k) ^ 2) = 0 from Finset.sum_eq_zero fun k _ ↦ by
        rw [lagrange_polyToIntervalH2_eval hα_inj hα_icc x k, sub_self, sq, mul_zero],
      mul_zero, zero_add]; ring
  exact ⟨(thm3_optimal_encoder_noiseless ℙ hℱ hNS β hβ hβ_mem hB hlam hlam_le x α hα_icc f
      hf_c2 hlip hν u_lagr).trans_eq hlagr_obj,
    fun u_star hu_star ↦
      ((thm3_optimal_encoder_noiseless ℙ hℱ hNS β hβ hβ_mem hB hlam hlam_le x α hα_icc f
        hf_c2 hlip hν u_star).trans (hu_star (Set.mem_univ u_lagr))).trans_eq hlagr_obj⟩

end Papers.arxiv_2406_00300
