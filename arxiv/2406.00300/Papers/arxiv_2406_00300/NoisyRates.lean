module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parsa Moradi, Behrooz Tahmasebi, Mohammad
   Ali Maddah-Ali, "Coded Computing for Resilient Distributed Computing: A Learning-Theoretic
   Framework", arXiv:2406.00300 (v3), https://arxiv.org/abs/2406.00300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SplineInfluenceSpectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2406_00300.NoiselessAndEncoder

/-!
# Utreras Variance Bounds and Main Theorem 2 (Noisy Decoder Convergence Rates)

Formalizes Appendix A.2 Utreras stochastic smoothing-spline variance and MISE bounds (Theorem 7),
and Main Theorem 2 and Appendix B.2 noisy coded computing upper bounds (both unconditional bounds
under `betaDeltaMax β / betaDeltaMin β ≤ B` alone and realization-scoped `_of_survMeshRatio`
bounds). Main Theorems 3 and 4 (noisy), Appendix G noisy multi-output bounds, and non-vacuity
witnesses live in `Papers.arxiv_2406_00300.NoisyEncoderAndMultiOutput`.

## Source correspondence
`neurips_2024.tex` (`arXiv:2406.00300v3`):
* `\label{th:lit_spline_noisy}`: `thm7_utreras_noisy`, `thm7_utreras_small_lam`,
  `thm7_utreras_lam0_sharpness`, `thm7_optimalDecoder_mise_bounds`.
* `\label{th:conv_rate_noisy}`,
  `\label{sec:proof_noisy}`: `noisyDecoder`, `thm2Poly4`, `thm2Const2`, `thm2QMax`, `thm2CLam0`,
  `monotoneOn_thm2CLam0`, `thm2QMax_uncond_le`, `thm2CLam0_uncond_le`, `thm2OptLam`,
  `thm2OptLam_mem_Icc_iff`, `thm2_decLoss_noisy_general_lam`, `thm2_conv_rate_noisy_general_lam`,
  `thm2_conv_rate_noisy`, and realization-scoped `*_of_survMeshRatio` variants.
-/

public section
noncomputable section
namespace Papers.arxiv_2406_00300

open MeasureTheory Set SmoothingSpline intervalIntegral
open scoped ENNReal NNReal InnerProductSpace Polynomial

/-! ### 1. Appendix A.2 Theorem 7: Utreras (1988) Noisy Smoothing-Spline Variance Bound -/

/-- **Theorem 7: Utreras (1988) stochastic smoothing-spline
derivative variance bound** across all `0 ≤ j ≤ m` and `0 < lam ≤ lam₀` with
`1 ≤ n * lam ^ (1 / (2m))`. -/
theorem thm7_utreras_noisy {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {a b B : ℝ} {m n j : ℕ} (hab : a < b) (hm : 1 ≤ m) (hm_le : m ≤ n) (hn2 : 2 ≤ n)
    {t : Fin n → ℝ} (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc a b)
    (hB : knotDeltaMax a b t / knotDeltaMin t ≤ B) {lam lam₀ σ₀ : ℝ}
    (hlam : 0 < lam) (hj : j ≤ m) (hlam₀ : 0 < lam₀) (hle₀ : lam ≤ lam₀)
    (hdens : 1 ≤ (n : ℝ) * lam ^ (1 / (2 * (m : ℝ))))
    {ε : Ω → Fin n → ℝ} (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ)
    (hε_var : ∀ i : Fin n, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ σ₀ ^ 2)
    (hε_uncorr : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0) :
    (∫ ω, derivL2Sq j (smoothingSplineHmLinear hab.le hm t ht
        (distinctKnots_of_strictMono hm_le hmono) hlam (ε ω)) ∂ℙ) ≤
      (utrerasQ a b m j B lam₀ * σ₀ ^ 2 / (n : ℝ)) *
        lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) :=
  utreras_variance_bound ℙ hab hm hm_le hn2 hmono ht hB hlam hj hlam₀ hle₀ hdens
    hε_mem hε_var hε_uncorr

/-- **Small-`\lambda` Utreras (1988) variance bound** (`\label{th:lit_spline_noisy}`, line 1329)
when `lam ≤ (b - a) ^ (2m)`. -/
theorem thm7_utreras_small_lam {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {a b B : ℝ} {m n j : ℕ} (hab : a < b) (hm : 1 ≤ m) (hm_le : m ≤ n) (hn2 : 2 ≤ n)
    {t : Fin n → ℝ} (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc a b)
    (hB : knotDeltaMax a b t / knotDeltaMin t ≤ B) {lam lam₀ σ₀ : ℝ}
    (hlam : 0 < lam) (hj : j ≤ m) (hlam₀ : 0 < lam₀) (hle₀ : lam ≤ lam₀)
    (hsmall : lam ≤ (b - a) ^ (2 * m)) (hdens : 1 ≤ (n : ℝ) * lam ^ (1 / (2 * (m : ℝ))))
    {ε : Ω → Fin n → ℝ} (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ)
    (hε_var : ∀ i : Fin n, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ σ₀ ^ 2)
    (hε_uncorr : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0) :
    (∫ ω, derivL2Sq j (smoothingSplineHmLinear hab.le hm t ht
        (distinctKnots_of_strictMono hm_le hmono) hlam (ε ω)) ∂ℙ) ≤
      ((utrerasW a b m j B * lam₀ ^ (1 / (2 * (m : ℝ))) + utrerasWTilde a b m j B) *
        σ₀ ^ 2 / (n : ℝ)) * lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) :=
  utreras_variance_bound_small_lam ℙ hab hm hm_le hn2 hmono ht hB hlam hj hlam₀ hle₀ hsmall
    hdens hε_mem hε_var hε_uncorr

/-- **Large-`\lambda_0` polynomial-nullspace sharpness for `j = 1, m = 2`**: refutes subcritical
`w * lam₀ ^ (1 / 4) + wTilde` growth across
unbounded `lam₀ > 0`. -/
theorem thm7_utreras_lam0_sharpness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℙ : Measure Ω) (_ : IsProbabilityMeasure ℙ)
      (t : Fin 2 → ℝ) (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc (-1 : ℝ) 1)
      (B : ℝ) (ε : Ω → Fin 2 → ℝ),
      1 ≤ B ∧ knotDeltaMax (-1) 1 t / knotDeltaMin t ≤ B ∧
      (∀ i : Fin 2, MemLp (fun ω ↦ ε ω i) 2 ℙ) ∧ (∀ i : Fin 2, ∫ ω, ε ω i ∂ℙ = 0) ∧
      (∀ i : Fin 2, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ (1 : ℝ) ^ 2) ∧
      (∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0) ∧
      (∀ {lam : ℝ} (hlam : 0 < lam),
        ∫ ω, derivL2Sq 1 (smoothingSplineHmLinear (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : 1 ≤ 2)
            t ht (distinctKnots_of_strictMono le_rfl hmono) hlam (ε ω)) ∂ℙ = 4) ∧
      ¬∃ w wTilde : ℝ, ∀ {lam₀ lam : ℝ}, 0 < lam₀ → ∀ (hlam : 0 < lam), lam ≤ lam₀ →
        1 ≤ (2 : ℝ) * lam ^ (1 / (2 * (2 : ℝ))) →
        (∫ ω, derivL2Sq 1 (smoothingSplineHmLinear (by norm_num : (-1 : ℝ) ≤ 1)
            (by norm_num : 1 ≤ 2) t ht (distinctKnots_of_strictMono le_rfl hmono) hlam
            (ε ω)) ∂ℙ) ≤
          ((w * lam₀ ^ (1 / (2 * (2 : ℝ))) + wTilde) * (1 : ℝ) ^ 2 / (2 : ℝ)) *
            lam ^ (-((2 * (1 : ℝ) + 1) / (2 * (2 : ℝ)))) :=
  not_utreras_subcritical_lam0_growth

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

/-- **Combined Ragozin--Utreras MISE bounds for `optimalDecoder` on `(-1, 1)` (`m = 2`)**. -/
theorem thm7_optimalDecoder_mise_bounds {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {B_A lam₀ lam_d σ₀ : ℝ} (hB_A : subBetaDeltaMax β A / subBetaDeltaMin β A ≤ B_A)
    (hlam₀ : 0 < lam₀) (hlam : 0 < lam_d) (hle₀ : lam_d ≤ lam₀)
    (hdens : 1 ≤ (A.card : ℝ) * lam_d ^ (1 / 4 : ℝ)) (g : IntervalH2 (-1) 1 ℝ)
    {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε) :
    let u_A := fun ω ↦ optimalDecoder β hβ hβ_mem A hA hlam
      (fun r ↦ g.eval (subKnots β A r) + subNoise ε A ω r)
    let L_A := ragozinL (-1) 1 2 (subKnots β A) lam_d
    Integrable (fun ω ↦ ∫ s in Ioo (-1 : ℝ) 1, ((u_A ω - g).eval s) ^ 2) ℙ ∧
      Integrable (fun ω ↦ ∫ s in Ioo (-1 : ℝ) 1, ((u_A ω - g).deriv1 s) ^ 2) ℙ ∧
      (∫ ω, (∫ s in Ioo (-1 : ℝ) 1, ((u_A ω - g).eval s) ^ 2) ∂ℙ) ≤
        ragozinH 2 0 * L_A * ‖g.deriv2‖ ^ 2 +
          (utrerasQ (-1) 1 2 0 B_A lam₀ * σ₀ ^ 2 / (A.card : ℝ)) * lam_d ^ (-(1 / 4 : ℝ)) ∧
      (∫ ω, (∫ s in Ioo (-1 : ℝ) 1, ((u_A ω - g).deriv1 s) ^ 2) ∂ℙ) ≤
        ragozinH 2 1 * (1 + L_A / 16) ^ (1 / 2 : ℝ) * L_A ^ (1 / 2 : ℝ) * ‖g.deriv2‖ ^ 2 +
          (utrerasQ (-1) 1 2 1 B_A lam₀ * σ₀ ^ 2 / (A.card : ℝ)) * lam_d ^ (-(3 / 4 : ℝ)) := by
  dsimp only
  let E_iso := IntervalHm.equivIntervalH2 (-1) 1 ℝ
  let G : IntervalHm (-1) 1 2 ℝ := E_iso.symm g
  have hab : (-1 : ℝ) < 1 := by norm_num
  have ht : ∀ r : Fin A.card, subKnots β A r ∈ Icc (-1 : ℝ) 1 :=
    fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r)
  have hmono : StrictMono (subKnots β A) := strictMono_subKnots hβ A
  have hB' : knotDeltaMax (-1) 1 (subKnots β A) / knotDeltaMin (subKnots β A) ≤ B_A := by
    rwa [knotDeltaMax_eq_betaDeltaMax, knotDeltaMin_eq_betaDeltaMin,
      ← subBetaDeltaMax_def, ← subBetaDeltaMin_def]
  have hdens' : 1 ≤ (A.card : ℝ) * lam_d ^ (1 / (2 * (2 : ℝ))) := by
    rwa [show (1 / (2 * (2 : ℝ))) = (1 / 4 : ℝ) by norm_num]
  obtain ⟨_, hmem, hmean, hvar, huncorr⟩ := hε.subNoise_props A
  have hy_eq : ∀ r, g.eval (subKnots β A r) = G.eval (subKnots β A r) := fun r ↦ by
    have hev := IntervalHm.equivIntervalH2_eval hab.le G (ht r)
    rwa [E_iso.apply_symm_apply g] at hev
  set u_A := fun ω ↦ optimalDecoder β hβ hβ_mem A hA hlam
    (fun r ↦ g.eval (subKnots β A r) + subNoise ε A ω r)
  set hd := distinctKnots_of_strictMono hA hmono
  have herr_eq : ∀ (j : ℕ) (ω : Ω_prob), derivL2Sq j (E_iso.symm (u_A ω - g)) =
      derivL2Sq j (G - smoothingSplineHmLinear hab.le (by norm_num) (subKnots β A) ht hd hlam
        (fun r ↦ G.eval (subKnots β A r) + subNoise ε A ω r)) := fun j ω ↦ by
    rw [map_sub, equivIntervalH2_symm_optimalDecoder, ← neg_sub G, derivL2Sq_neg_eq hab.le]
    simp_rw [hy_eq]; rfl
  rw [show (fun ω ↦ ∫ s in Ioo (-1 : ℝ) 1, ((u_A ω - g).eval s) ^ 2) = fun ω ↦
      derivL2Sq 0 (G - smoothingSplineHmLinear hab.le (by norm_num) (subKnots β A) ht hd hlam
        (fun r ↦ G.eval (subKnots β A r) + subNoise ε A ω r)) from
        funext fun ω ↦ (derivL2Sq_zero_symm_eq (u_A ω - g)).symm.trans (herr_eq 0 ω),
    show (fun ω ↦ ∫ s in Ioo (-1 : ℝ) 1, ((u_A ω - g).deriv1 s) ^ 2) = fun ω ↦
      derivL2Sq 1 (G - smoothingSplineHmLinear hab.le (by norm_num) (subKnots β A) ht hd hlam
        (fun r ↦ G.eval (subKnots β A r) + subNoise ε A ω r)) from
        funext fun ω ↦ (derivL2Sq_one_symm_eq (u_A ω - g)).symm.trans (herr_eq 1 ω)]
  have hm0 := ragozin_utreras_mise_bound ℙ hab (by norm_num) hA hA hmono ht hB' hlam
    (by norm_num : 0 ≤ 2) hlam₀ hle₀ hdens' G hmem hmean hvar huncorr
  have hm1 := ragozin_utreras_mise_bound ℙ hab (by norm_num) hA hA hmono ht hB' hlam
    (by norm_num : 1 ≤ 2) hlam₀ hle₀ hdens' G hmem hmean hvar huncorr
  rw [derivL2Sq_two_symm_eq g] at hm0 hm1
  refine ⟨integrable_derivL2Sq_smoothingSpline_error ℙ hab.le (by norm_num) (subKnots β A)
      ht hd hlam 0 G hmem,
    integrable_derivL2Sq_smoothingSpline_error ℙ hab.le (by norm_num) (subKnots β A)
      ht hd hlam 1 G hmem, hm0.trans_eq ?_, hm1.trans_eq ?_⟩
  · rw [show ((0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one,
      show ((2 - 0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      show -((2 * ((0 : ℕ) : ℝ) + 1) / (2 * ((2 : ℕ) : ℝ))) = -(1 / 4 : ℝ) by norm_num]
  · rw [show (1 - (-1 : ℝ)) ^ (2 * 2) = 16 by norm_num,
      show ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num,
      show -((2 * ((1 : ℕ) : ℝ) + 1) / (2 * ((2 : ℕ) : ℝ))) = -(3 / 4 : ℝ) by norm_num]

/-! ### 2. Main Theorem 2: Upper Bound for Noisy Computation -/

/-- Random noisy second-order smoothing-spline decoder fitted at surviving worker knots `ℱ ω` with
additive observation noise `subNoise ε (ℱ ω) ω`. -/
def noisyDecoder {Ω_prob : Type*} {N S : ℕ} (ℱ : Ω_prob → Finset (Fin N))
    (ε : Ω_prob → Fin N → Vec 1) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (hℱ_card : ∀ ω, N - S ≤ (ℱ ω).card) (hNS : 2 ≤ N - S)
    {lam_d : ℝ} (hlam : 0 < lam_d) (f : ℝ → ℝ) (u_enc : IntervalH2 (-1) 1 ℝ) (ω : Ω_prob) :
    IntervalH2 (-1) 1 ℝ :=
  optimalDecoder β hβ hβ_mem (ℱ ω) (hNS.trans (hℱ_card ω)) hlam
    (fun r ↦ f (u_enc.eval (subKnots β (ℱ ω) r)) + subNoise ε (ℱ ω) ω r)
/-- Definitional unfolding of `noisyDecoder`. -/
theorem noisyDecoder_def {Ω_prob : Type*} {N S : ℕ} (ℱ : Ω_prob → Finset (Fin N))
    (ε : Ω_prob → Fin N → Vec 1) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (hℱ_card : ∀ ω, N - S ≤ (ℱ ω).card) (hNS : 2 ≤ N - S)
    {lam_d : ℝ} (hlam : 0 < lam_d) (f : ℝ → ℝ) (u_enc : IntervalH2 (-1) 1 ℝ) (ω : Ω_prob) :
    noisyDecoder ℱ ε β hβ hβ_mem hℱ_card hNS hlam f u_enc ω =
      optimalDecoder β hβ hβ_mem (ℱ ω) (hNS.trans (hℱ_card ω)) hlam
        (fun r ↦ f (u_enc.eval (subKnots β (ℱ ω) r)) + subNoise ε (ℱ ω) ω r) := by rfl

/-- Explicit degree-`4` polynomial `p_4(S)` in `S`. -/
def thm2Poly4 (B : ℝ) (S : ℕ) : ℝ :=
  1 + ragozinP 2 ((S + 1 : ℝ) * max B 1) * (2 * max B 1 * (S + 1 : ℝ)) +
    ragozinD 2 * (4 * max B 1 * (S + 1 : ℝ)) ^ 4
/-- Definitional unfolding of `thm2Poly4`. -/
theorem thm2Poly4_def (B : ℝ) (S : ℕ) :
    thm2Poly4 B S = 1 + ragozinP 2 ((S + 1 : ℝ) * max B 1) * (2 * max B 1 * (S + 1 : ℝ)) +
      ragozinD 2 * (4 * max B 1 * (S + 1 : ℝ)) ^ 4 := by rfl
/-- Lower bound `1 ≤ thm2Poly4 B S` for all `B : ℝ` and `S : ℕ`. -/
theorem one_le_thm2Poly4 (B : ℝ) (S : ℕ) : 1 ≤ thm2Poly4 B S := by
  rw [thm2Poly4_def]; have : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right B 1)
  linarith [mul_nonneg (ragozinP_nonneg 2 ((S + 1 : ℝ) * max B 1))
      (by positivity : 0 ≤ 2 * max B 1 * (S + 1 : ℝ)),
    mul_nonneg (ragozinD_pos 2).le (pow_nonneg (by positivity : 0 ≤ 4 * max B 1 * (S + 1 : ℝ)) 4)]
/-- Strict positivity `0 < thm2Poly4 B S`. -/
theorem thm2Poly4_pos (B : ℝ) (S : ℕ) : 0 < thm2Poly4 B S :=
  lt_of_lt_of_le zero_lt_one (one_le_thm2Poly4 B S)
/-- Universal constant `C_2 = \max(H(2, 0), H(2, 1))` in Main Theorem 2. -/
def thm2Const2 : ℝ := max (ragozinH 2 0) (ragozinH 2 1)
/-- Definitional unfolding of `thm2Const2`. -/
theorem thm2Const2_def : thm2Const2 = max (ragozinH 2 0) (ragozinH 2 1) := by rfl
/-- Strict positivity `0 < thm2Const2`. -/
theorem thm2Const2_pos : 0 < thm2Const2 := by
  rw [thm2Const2_def]; exact lt_of_lt_of_le (ragozinH_pos 2 0) (le_max_left _ _)
/-- Combined Utreras variance constant `Q_{\max}`. -/
def thm2QMax (B_surv lam₀ : ℝ) : ℝ :=
  max (utrerasQ (-1) 1 2 0 (max B_surv 1) lam₀) (utrerasQ (-1) 1 2 1 (max B_surv 1) lam₀)
/-- Definitional unfolding of `thm2QMax`. -/
theorem thm2QMax_def (B_surv lam₀ : ℝ) :
    thm2QMax B_surv lam₀ = max (utrerasQ (-1) 1 2 0 (max B_surv 1) lam₀)
      (utrerasQ (-1) 1 2 1 (max B_surv 1) lam₀) := by rfl
/-- Strict positivity of `thm2QMax B_surv lam₀` for `0 < lam₀`. -/
theorem thm2QMax_pos (B_surv : ℝ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) : 0 < thm2QMax B_surv lam₀ := by
  rw [thm2QMax_def]; exact lt_of_lt_of_le (utrerasQ_pos (by norm_num) (by norm_num) 0
    (lt_of_lt_of_le zero_lt_one (le_max_right B_surv 1)) hlam₀) (le_max_left _ _)
/-- General-`\lambda_d` bias prefactor. -/
def thm2BiasPrefactor (lam₀ : ℝ) : ℝ :=
  (4 + lam₀ ^ (1 / 4 : ℝ)) * thm2Const2 * Real.sqrt (1 + lam₀ / 16)
/-- Definitional unfolding of `thm2BiasPrefactor`. -/
theorem thm2BiasPrefactor_def (lam₀ : ℝ) :
    thm2BiasPrefactor lam₀ =
      (4 + lam₀ ^ (1 / 4 : ℝ)) * thm2Const2 * Real.sqrt (1 + lam₀ / 16) := by rfl
/-- General-`\lambda_d` variance prefactor. -/
def thm2VarPrefactor (B_surv lam₀ : ℝ) : ℝ := (4 + lam₀ ^ (1 / 4 : ℝ)) * thm2QMax B_surv lam₀
/-- Definitional unfolding of `thm2VarPrefactor`. -/
theorem thm2VarPrefactor_def (B_surv lam₀ : ℝ) :
    thm2VarPrefactor B_surv lam₀ = (4 + lam₀ ^ (1 / 4 : ℝ)) * thm2QMax B_surv lam₀ := by rfl
/-- Monotone increasing upper-cutoff factor `C(\lambda_0)` in Main Theorem 2. -/
def thm2CLam0 (B_surv lam₀ : ℝ) : ℝ :=
  (4 + lam₀ ^ (1 / 4 : ℝ)) ^ (5 / 2 : ℝ) * Real.sqrt (1 + lam₀ / 16) *
    (thm2QMax B_surv lam₀) ^ (3 / 2 : ℝ)
/-- Definitional unfolding of `thm2CLam0`. -/
theorem thm2CLam0_def (B_surv lam₀ : ℝ) :
    thm2CLam0 B_surv lam₀ = (4 + lam₀ ^ (1 / 4 : ℝ)) ^ (5 / 2 : ℝ) * Real.sqrt (1 + lam₀ / 16) *
      (thm2QMax B_surv lam₀) ^ (3 / 2 : ℝ) := by rfl
/-- Strict positivity `0 < thm2CLam0 B_surv lam₀` for `0 < lam₀`. -/
theorem thm2CLam0_pos (B_surv : ℝ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    0 < thm2CLam0 B_surv lam₀ := by
  rw [thm2CLam0_def]; have := thm2QMax_pos B_surv hlam₀
  have := Real.sqrt_pos.mpr (by linarith : 0 < 1 + lam₀ / 16); positivity

private lemma monotoneOn_utrerasQ (B_s : ℝ) (hBs : 0 < B_s) (j : ℕ) :
    MonotoneOn (utrerasQ (-1) 1 2 j B_s) (Ioi 0) := fun x (hx : 0 < x) y (_ : 0 < y) hxy ↦ by
  rw [utrerasQ_def, utrerasQ_def]
  have hW := (utrerasW_pos (by norm_num : (-1 : ℝ) < 1) (by norm_num : 1 ≤ 2) j hBs).le
  exact add_le_add (mul_le_mul_of_nonneg_left (max_le_max
    (Real.rpow_le_rpow hx.le hxy (by positivity))
    (Real.rpow_le_rpow hx.le hxy (by positivity))) hW) le_rfl

/-- **Monotonicity of `thm2CLam0 B_surv` on `(0, \infty)`** (`\label{th:conv_rate_noisy}`,
line 392). -/
theorem monotoneOn_thm2CLam0 (B_surv : ℝ) : MonotoneOn (thm2CLam0 B_surv) (Ioi 0) :=
  fun x (hx : 0 < x) y (hy : 0 < y) hxy ↦ by
    rw [thm2CLam0_def, thm2CLam0_def]
    have hBs : 0 < max B_surv 1 := lt_of_lt_of_le zero_lt_one (le_max_right B_surv 1)
    have hf1 : (4 + x ^ (1 / 4 : ℝ)) ^ (5 / 2 : ℝ) ≤ (4 + y ^ (1 / 4 : ℝ)) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity)
        (add_le_add le_rfl (Real.rpow_le_rpow hx.le hxy (by positivity))) (by positivity)
    have hQ : thm2QMax B_surv x ≤ thm2QMax B_surv y := by
      rw [thm2QMax_def, thm2QMax_def]
      exact max_le_max (monotoneOn_utrerasQ _ hBs 0 hx hy hxy)
        (monotoneOn_utrerasQ _ hBs 1 hx hy hxy)
    exact mul_le_mul (mul_le_mul hf1 (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_le_rpow (thm2QMax_pos B_surv hx).le hQ (by positivity))
      (Real.rpow_nonneg (thm2QMax_pos B_surv hx).le _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _))

private lemma splineTraceConst_uncond_le (S : ℕ) (B : ℝ) :
    splineTraceConst (-1) 1 2 (max ((S + 1 : ℝ) * B) 1) ≤
      (S + 1 : ℝ) ^ (1 / 4 : ℝ) * splineTraceConst (-1) 1 2 (max B 1) := by
  set s : ℝ := S + 1; set B₁ : ℝ := max B 1; set B₂ : ℝ := max (s * B) 1
  have hs : 1 ≤ s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) S]
  have hB1 : 1 ≤ B₁ := le_max_right B 1
  have hB2_le : B₂ ≤ s * B₁ :=
    max_le (mul_le_mul_of_nonneg_left (le_max_left B 1) (by positivity)) (by nlinarith)
  have hspec : splineSpecConst (-1) 1 2 B₂ ≤ s * splineSpecConst (-1) 1 2 B₁ := by
    rw [splineSpecConst_def, splineSpecConst_def]
    nlinarith [show (1 - (-1 : ℝ)) ^ (2 * 2 - 1) = 8 by norm_num]
  have hspec_nn : 0 ≤ splineSpecConst (-1) 1 2 B₂ :=
    (splineSpecConst_pos (by norm_num : (-1 : ℝ) < 1) 2 (by positivity : 0 ≤ B₂)).le
  rw [splineTraceConst_def, splineTraceConst_def]
  have hrp : splineSpecConst (-1) 1 2 B₂ ^ (1 / (2 * (2 : ℝ))) ≤
      s ^ (1 / 4 : ℝ) * splineSpecConst (-1) 1 2 B₁ ^ (1 / (2 * (2 : ℝ))) :=
    (Real.rpow_le_rpow hspec_nn hspec (by positivity)).trans_eq <| by
      rw [Real.mul_rpow (by positivity) (splineSpecConst_pos (by norm_num : (-1 : ℝ) < 1) 2
        (by positivity : 0 ≤ B₁)).le]; congr 1; congr 1; norm_num
  have hcoef : (0 : ℝ) ≤ (2 : ℝ) * (1 + 2 ^ (2 * 2 - 1)) := by norm_num
  exact (mul_le_mul_of_nonneg_left hrp hcoef).trans_eq (mul_left_comm _ _ _)

private lemma utrerasZeroConst_add_one_uncond_le (S : ℕ) (B : ℝ) :
    utrerasZeroConst (-1) 1 2 (max ((S + 1 : ℝ) * B) 1) + 1 ≤
      (S + 1 : ℝ) ^ 4 * (utrerasZeroConst (-1) 1 2 (max B 1) + 1) := by
  set s : ℝ := S + 1; set B₁ : ℝ := max B 1; set B₂ : ℝ := max (s * B) 1
  have hs : 1 ≤ s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) S]
  have hB1 : 1 ≤ B₁ := le_max_right B 1
  have hB2_nn : 0 ≤ B₂ := le_trans zero_le_one (le_max_right _ 1)
  have hB2_le : B₂ ≤ s * B₁ :=
    max_le (mul_le_mul_of_nonneg_left (le_max_left B 1) (by positivity)) (by nlinarith)
  have hs14 : (1 : ℝ) ≤ s ^ 4 := one_le_pow₀ hs
  have hs24 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have hs34 : s ^ 3 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have hP : ragozinP 2 B₂ ≤ s ^ 2 * ragozinP 2 B₁ := by
    have h1 : ragozinP 2 B₂ ≤ ragozinP 2 (s * B₁) := ragozinP_mono 2 hB2_nn hB2_le
    have h2 : ragozinP 2 (s * B₁) = s ^ 2 * ragozinP 2 B₁ := by
      change 2 * (2 : ℝ) ^ 2 * ((2 + 1 : ℕ) : ℝ) ^ (2 * 2 - 1) * (s * B₁) ^ (2 * (2 - 1)) =
        s ^ 2 * (2 * (2 : ℝ) ^ 2 * ((2 + 1 : ℕ) : ℝ) ^ (2 * 2 - 1) * B₁ ^ (2 * (2 - 1))); ring
    exact h1.trans_eq h2
  have hterm1 : ragozinP 2 B₂ * (2 * B₂ * (1 - (-1))) ≤
      s ^ 4 * (ragozinP 2 B₁ * (2 * B₁ * (1 - (-1)))) := by
    have h1 : ragozinP 2 B₂ * (2 * B₂ * (1 - (-1))) ≤
        (s ^ 2 * ragozinP 2 B₁) * (2 * (s * B₁) * (1 - (-1))) :=
      mul_le_mul hP (by linarith) (mul_nonneg (mul_nonneg zero_le_two hB2_nn) (by norm_num))
        (mul_nonneg (sq_nonneg s) (ragozinP_nonneg 2 B₁))
    have h2 : (s ^ 2 * ragozinP 2 B₁) * (2 * (s * B₁) * (1 - (-1))) =
        s ^ 3 * (ragozinP 2 B₁ * (2 * B₁ * (1 - (-1)))) := by ring
    exact (h1.trans_eq h2).trans
      (mul_le_mul_of_nonneg_right hs34 (mul_nonneg (ragozinP_nonneg 2 B₁) (by positivity)))
  have hterm2 : ragozinD 2 * (2 * B₂ * (1 - (-1))) ^ (2 * 2) ≤
      s ^ 4 * (ragozinD 2 * (2 * B₁ * (1 - (-1))) ^ (2 * 2)) := by
    have h1 : (2 * B₂ * (1 - (-1))) ^ 4 ≤ (s * (2 * B₁ * (1 - (-1)))) ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hB2_nn) (by norm_num)) (by linarith) 4
    exact (mul_le_mul_of_nonneg_left h1 (ragozinD_pos 2).le).trans_eq (by ring)
  rw [utrerasZeroConst_def, utrerasZeroConst_def]; linarith

/-- Polynomial `(S + 1)^{17/4}` upper bound on `thm2QMax ((S + 1) * B) lam₀`. -/
theorem thm2QMax_uncond_le (S : ℕ) (B : ℝ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    thm2QMax ((S + 1 : ℝ) * B) lam₀ ≤ (S + 1 : ℝ) ^ (17 / 4 : ℝ) * thm2QMax B lam₀ := by
  let B₁ : ℝ := max B 1; let B₂ : ℝ := max ((S + 1 : ℝ) * B) 1
  have hs : (1 : ℝ) ≤ (S + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) S]
  have hs_pos : (0 : ℝ) < (S + 1 : ℝ) := by linarith
  have hs_q : (1 : ℝ) ≤ (S + 1 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hs (by norm_num)
  have hB1_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hB2_pos : 0 < B₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have htr : splineTraceConst (-1) 1 2 B₂ ≤
      (S + 1 : ℝ) ^ (1 / 4 : ℝ) * splineTraceConst (-1) 1 2 B₁ :=
    splineTraceConst_uncond_le S B
  have hzc : utrerasZeroConst (-1) 1 2 B₂ + 1 ≤
      (S + 1 : ℝ) ^ 4 * (utrerasZeroConst (-1) 1 2 B₁ + 1) :=
    utrerasZeroConst_add_one_uncond_le S B
  have htr2_nn : 0 ≤ splineTraceConst (-1) 1 2 B₂ :=
    (splineTraceConst_pos (by norm_num : (-1 : ℝ) < 1) (by norm_num) hB2_pos.le).le
  have hzc2_nn : 0 ≤ utrerasZeroConst (-1) 1 2 B₂ + 1 :=
    by linarith [utrerasZeroConst_pos (by norm_num : (-1 : ℝ) < 1) 2 hB2_pos]
  have hmul_s : (S + 1 : ℝ) ^ 4 * (S + 1 : ℝ) ^ (1 / 4 : ℝ) = (S + 1 : ℝ) ^ (17 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (S + 1 : ℝ) 4, ← Real.rpow_add hs_pos]; congr 1; norm_num
  have hQ_le : ∀ j : ℕ, utrerasQ (-1) 1 2 j B₂ lam₀ ≤
      (S + 1 : ℝ) ^ (17 / 4 : ℝ) * utrerasQ (-1) 1 2 j B₁ lam₀ := fun j ↦ by
    have hM_nn : 0 ≤ max 1 (interpConst 2 j) := le_trans zero_le_one (le_max_left _ _)
    have hzc1_nn : 0 ≤ utrerasZeroConst (-1) 1 2 B₁ + 1 :=
      by linarith [utrerasZeroConst_pos (by norm_num : (-1 : ℝ) < 1) 2 hB1_pos]
    have hWT : utrerasWTilde (-1) 1 2 j B₂ ≤
        (S + 1 : ℝ) ^ (17 / 4 : ℝ) * utrerasWTilde (-1) 1 2 j B₁ := by
      rw [utrerasWTilde_def, utrerasWTilde_def]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hzc hM_nn) htr htr2_nn
        (mul_nonneg hM_nn (mul_nonneg (pow_nonneg hs_pos.le 4) hzc1_nn))
      exact hm.trans_eq <| by
        rw [show max 1 (interpConst 2 j) * ((S + 1 : ℝ) ^ 4 * (utrerasZeroConst (-1) 1 2 B₁ + 1)) *
            ((S + 1 : ℝ) ^ (1 / 4 : ℝ) * splineTraceConst (-1) 1 2 B₁) =
            ((S + 1 : ℝ) ^ 4 * (S + 1 : ℝ) ^ (1 / 4 : ℝ)) *
              (max 1 (interpConst 2 j) * (utrerasZeroConst (-1) 1 2 B₁ + 1) *
                splineTraceConst (-1) 1 2 B₁) by ring,
          hmul_s]
    have hW : utrerasW (-1) 1 2 j B₂ ≤
        (S + 1 : ℝ) ^ (17 / 4 : ℝ) * utrerasW (-1) 1 2 j B₁ := by
      rw [utrerasW_def, utrerasW_def]
      have hsub : ((2 : ℕ) : ℝ) + ((1 - (-1 : ℝ))⁻¹) ^ (2 * j) *
            (((2 : ℕ) : ℝ) + splineTraceConst (-1) 1 2 B₂ * (1 - (-1 : ℝ))⁻¹) ≤
          (S + 1 : ℝ) ^ (1 / 4 : ℝ) * (((2 : ℕ) : ℝ) + ((1 - (-1 : ℝ))⁻¹) ^ (2 * j) *
            (((2 : ℕ) : ℝ) + splineTraceConst (-1) 1 2 B₁ * (1 - (-1 : ℝ))⁻¹)) := by
        have hp_nn : 0 ≤ ((1 - (-1 : ℝ))⁻¹) ^ (2 * j) := by positivity
        have hs1 : ((2 : ℕ) : ℝ) ≤ (S + 1 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) :=
          le_mul_of_one_le_left (by norm_num) hs_q
        have hs2 : ((1 - (-1 : ℝ))⁻¹) ^ (2 * j) * ((2 : ℕ) : ℝ) ≤
            (S + 1 : ℝ) ^ (1 / 4 : ℝ) * (((1 - (-1 : ℝ))⁻¹) ^ (2 * j) * ((2 : ℕ) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) hs_q
        have hs3 : ((1 - (-1 : ℝ))⁻¹) ^ (2 * j) *
              (splineTraceConst (-1) 1 2 B₂ * (1 - (-1 : ℝ))⁻¹) ≤
            (S + 1 : ℝ) ^ (1 / 4 : ℝ) * (((1 - (-1 : ℝ))⁻¹) ^ (2 * j) *
              (splineTraceConst (-1) 1 2 B₁ * (1 - (-1 : ℝ))⁻¹)) := by
          have h1 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right htr (by norm_num : (0 : ℝ) ≤ (1 - (-1 : ℝ))⁻¹)) hp_nn
          exact h1.trans_eq (by ring)
        nlinarith [mul_add ((S + 1 : ℝ) ^ (1 / 4 : ℝ)) ((2 : ℕ) : ℝ)
          (((1 - (-1 : ℝ))⁻¹) ^ (2 * j) * (((2 : ℕ) : ℝ) + splineTraceConst (-1) 1 2 B₁ *
            (1 - (-1 : ℝ))⁻¹))]
      have hsub2_nn : 0 ≤ ((2 : ℕ) : ℝ) + ((1 - (-1 : ℝ))⁻¹) ^ (2 * j) *
          (((2 : ℕ) : ℝ) + splineTraceConst (-1) 1 2 B₂ * (1 - (-1 : ℝ))⁻¹) := by
        have hp_nn : 0 ≤ ((1 - (-1 : ℝ))⁻¹) ^ (2 * j) := by positivity
        have h1 : 0 ≤ ((2 : ℕ) : ℝ) + splineTraceConst (-1) 1 2 B₂ * (1 - (-1 : ℝ))⁻¹ :=
          add_nonneg (by norm_num) (mul_nonneg htr2_nn (by norm_num))
        exact add_nonneg (by norm_num) (mul_nonneg hp_nn h1)
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hzc hM_nn) hsub hsub2_nn
        (mul_nonneg hM_nn (mul_nonneg (pow_nonneg hs_pos.le 4) hzc1_nn))
      exact hm.trans_eq <| by
        rw [show max 1 (interpConst 2 j) * ((S + 1 : ℝ) ^ 4 * (utrerasZeroConst (-1) 1 2 B₁ + 1)) *
            ((S + 1 : ℝ) ^ (1 / 4 : ℝ) * (((2 : ℕ) : ℝ) + ((1 - (-1 : ℝ))⁻¹) ^ (2 * j) *
              (((2 : ℕ) : ℝ) + splineTraceConst (-1) 1 2 B₁ * (1 - (-1 : ℝ))⁻¹))) =
            ((S + 1 : ℝ) ^ 4 * (S + 1 : ℝ) ^ (1 / 4 : ℝ)) *
              (max 1 (interpConst 2 j) * (utrerasZeroConst (-1) 1 2 B₁ + 1) * (((2 : ℕ) : ℝ) +
                ((1 - (-1 : ℝ))⁻¹) ^ (2 * j) *
                (((2 : ℕ) : ℝ) + splineTraceConst (-1) 1 2 B₁ * (1 - (-1 : ℝ))⁻¹))) by ring,
          hmul_s]
    rw [utrerasQ_def, utrerasQ_def]
    have hl : 0 ≤ max (lam₀ ^ (1 / (2 * (2 : ℝ)))) (lam₀ ^ ((2 * (j : ℝ) + 1) / (2 * (2 : ℝ)))) :=
      le_trans (Real.rpow_nonneg hlam₀.le _) (le_max_left _ _)
    have hWm := mul_le_mul_of_nonneg_right hW hl
    linarith
  rw [thm2QMax_def, thm2QMax_def]
  exact max_le ((hQ_le 0).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
    ((hQ_le 1).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

/-- Polynomial `(S + 1)^{51/8}` upper bound on `thm2CLam0 ((S + 1) * B) lam₀`. -/
theorem thm2CLam0_uncond_le (S : ℕ) (B : ℝ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    thm2CLam0 ((S + 1 : ℝ) * B) lam₀ ≤ (S + 1 : ℝ) ^ (51 / 8 : ℝ) * thm2CLam0 B lam₀ := by
  have hQ_pos := thm2QMax_pos B hlam₀
  have hQs_nn : 0 ≤ thm2QMax ((S + 1 : ℝ) * B) lam₀ :=
    (thm2QMax_pos ((S + 1 : ℝ) * B) hlam₀).le
  have hpow : thm2QMax ((S + 1 : ℝ) * B) lam₀ ^ (3 / 2 : ℝ) ≤
      (S + 1 : ℝ) ^ (51 / 8 : ℝ) * thm2QMax B lam₀ ^ (3 / 2 : ℝ) :=
    (Real.rpow_le_rpow hQs_nn (thm2QMax_uncond_le S B hlam₀) (by positivity)).trans_eq <| by
      rw [Real.mul_rpow (by positivity) hQ_pos.le, ← Real.rpow_mul (by positivity)]
      congr 2; norm_num
  rw [thm2CLam0_def, thm2CLam0_def]
  have hpref : 0 ≤ (4 + lam₀ ^ (1 / 4 : ℝ)) ^ (5 / 2 : ℝ) * Real.sqrt (1 + lam₀ / 16) := by
    positivity
  exact (mul_le_mul_of_nonneg_left hpow hpref).trans_eq (by ring)

/-- Optimal noisy decoder regularization parameter `\lambda_d^*` (`\label{sec:proof_noisy}`,
line 1747). -/
def thm2OptLam (B B_surv : ℝ) (S N : ℕ) (lam₀ σ₀ D2_upper : ℝ) : ℝ :=
  ((2 * (thm2VarPrefactor B_surv lam₀ * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)))) /
    (3 * (thm2BiasPrefactor lam₀ * thm2Poly4 B S * D2_upper))) ^ (4 / 5 : ℝ)
/-- Definitional unfolding of `thm2OptLam`. -/
theorem thm2OptLam_def (B B_surv : ℝ) (S N : ℕ) (lam₀ σ₀ D2_upper : ℝ) :
    thm2OptLam B B_surv S N lam₀ σ₀ D2_upper =
      ((2 * (thm2VarPrefactor B_surv lam₀ * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)))) /
        (3 * (thm2BiasPrefactor lam₀ * thm2Poly4 B S * D2_upper))) ^ (4 / 5 : ℝ) := by rfl
/-- Strict positivity of `thm2OptLam` whenever `S < N`, `0 < lam₀`, `0 < σ₀`, and `0 < D2_upper`. -/
theorem thm2OptLam_pos (B B_surv : ℝ) {S N : ℕ} (hSN : S < N) {lam₀ σ₀ D2_upper : ℝ}
    (hlam₀ : 0 < lam₀) (hσ₀ : 0 < σ₀) (hD2 : 0 < D2_upper) :
    0 < thm2OptLam B B_surv S N lam₀ σ₀ D2_upper := by
  rw [thm2OptLam_def, thm2VarPrefactor_def, thm2BiasPrefactor_def]
  have : (0 : ℝ) < ((N - S : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hSN)
  have := thm2QMax_pos B_surv hlam₀; have := thm2Const2_pos; have := thm2Poly4_pos B S
  have : 0 < Real.sqrt (1 + lam₀ / 16) := Real.sqrt_pos.mpr (by linarith)
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma memLp_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {g : ι → Ω → ℝ} {p : ℝ≥0∞} (hg : ∀ i ∈ s, MemLp (g i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, g i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma optimalDecoder_eval_memLp {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {lam_d σ₀ : ℝ} (hlam : 0 < lam_d) {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε)
    (y₀ : Fin A.card → ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    MemLp (fun ω ↦ (optimalDecoder β hβ hβ_mem A hA hlam
      (fun r ↦ y₀ r + subNoise ε A ω r)).eval t) 2 ℙ := by
  let L_ev : (Fin A.card → ℝ) →L[ℝ] ℝ :=
    (IntervalH2.evalCLM (by norm_num : (-1 : ℝ) ≤ 1) t ht).comp
      (optimalDecoderLinear β hβ hβ_mem A hA hlam)
  obtain ⟨_, hmem, _, _, _⟩ := hε.subNoise_props A
  have heq : (fun ω ↦ (optimalDecoder β hβ hβ_mem A hA hlam
        (fun r ↦ y₀ r + subNoise ε A ω r)).eval t) =
      fun ω ↦ L_ev y₀ + ∑ r : Fin A.card, subNoise ε A ω r * L_ev (Pi.single r 1) := by
    ext ω; rw [optimalDecoder_def, ← IntervalH2.evalCLM_apply (by norm_num : (-1 : ℝ) ≤ 1) t ht]
    change L_ev (y₀ + subNoise ε A ω) = _
    have hsub : subNoise ε A ω = ∑ r : Fin A.card, subNoise ε A ω r • Pi.single r (1 : ℝ) := by
      ext r; rw [Finset.sum_apply, Finset.sum_eq_single r
        (fun j _ hne ↦ by simp [Pi.single_eq_of_ne (Ne.symm hne)])
        (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]; simp
    rw [map_add, congrArg L_ev hsub, map_sum]
    exact congrArg (L_ev y₀ + ·) (Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul])
  rw [heq]
  exact (memLp_const (L_ev y₀)).add
    (memLp_sum_finset Finset.univ fun r _ ↦ (hmem r).mul_const _)

/-- Square-integrability of evaluations of `noisyDecoder` at any `t ∈ [-1, 1]`. -/
theorem memLp_noisyDecoder_eval {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {lam_d : ℝ} (hlam : 0 < lam_d) (f : ℝ → ℝ) (u_enc : IntervalH2 (-1) 1 ℝ)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    MemLp (fun ω ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t) 2 ℙ := by
  classical
  let sV := Finset.univ.filter (fun A : Finset (Fin N) ↦ 2 ≤ A.card)
  let φ : (A : Finset (Fin N)) → Ω_prob → ℝ := fun A ω ↦
    if hA : 2 ≤ A.card then (optimalDecoder β hβ hβ_mem A hA hlam
      (fun r ↦ f (u_enc.eval (subKnots β A r)) + subNoise ε A ω r)).eval t else 0
  have heq : (fun ω ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t) =
      fun ω ↦ ∑ A ∈ sV, {ω' | ℱ ω' = A}.indicator (φ A) ω := by
    ext ω; rw [Finset.sum_eq_single (ℱ ω)]
    · have hA : 2 ≤ (ℱ ω).card := hNS.trans (hℱ.card_ge ω)
      simp [φ, hA, noisyDecoder_def, Set.indicator_of_mem]
    · intro A _ hne; simp [Set.indicator_of_notMem, hne.symm]
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNS.trans (hℱ.card_ge ω)⟩)).elim
  rw [heq]
  refine memLp_sum_finset sV fun A hA_mem ↦ ?_
  have hA : 2 ≤ A.card := (Finset.mem_filter.mp hA_mem).2
  rw [show φ A = fun ω ↦ (optimalDecoder β hβ hβ_mem A hA hlam
      (fun r ↦ f (u_enc.eval (subKnots β A r)) + subNoise ε A ω r)).eval t by ext ω; simp [φ, hA]]
  exact (optimalDecoder_eval_memLp ℙ β hβ hβ_mem A hA hlam hε _ ht).indicator
    (hℱ.measurableSet_eq A).nullMeasurableSet

private lemma ragozinL_subKnots_le_thm2Poly4 {N S : ℕ} (hNS : 2 ≤ N - S)
    {β : Fin N → ℝ} (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B) {A : Finset (Fin N)}
    (hcard : N - S ≤ A.card) {lam_d lam₀ : ℝ} (hlam_pos : 0 < lam_d)
    (hlam_lo : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ lam_d) (hlam_hi : lam_d ≤ lam₀) :
    ragozinL (-1) 1 2 (subKnots β A) lam_d ≤ thm2Poly4 B S * lam_d ∧
      1 + ragozinL (-1) 1 2 (subKnots β A) lam_d / 16 ≤ (1 + lam₀ / 16) * thm2Poly4 B S := by
  have hA : 2 ≤ A.card := hNS.trans hcard
  have hSN : S < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNS_pos : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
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
  have hdmax_N : subBetaDeltaMax β A ≤ 4 * max B 1 * (S + 1 : ℝ) / (N : ℝ) :=
    (subBetaDeltaMax_le_four_mul_div hβ hβ_mem hcard hA hB).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        hN_pos.le)
  have hdmax_NS : subBetaDeltaMax β A ≤ 4 * max B 1 * (S + 1 : ℝ) / ((N - S : ℕ) : ℝ) :=
    (subBetaDeltaMax_le_four_mul_div_sub hβ hβ_mem hcard hA hSN hB).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        hNS_pos.le)
  have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (A.card_le_univ.trans_eq (Fintype.card_fin N))
  have hprod_card : (A.card : ℝ) * subBetaDeltaMax β A ≤ 4 * max B 1 * (S + 1 : ℝ) :=
    (mul_le_mul hcard_le hdmax_N hmax_nn hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
  have hP_le := ragozinP_mono 2 (div_nonneg hmax_nn hmin_pos.le) hratio
  have hterm1 : ragozinP 2 (subBetaDeltaMax β A / subBetaDeltaMin β A) *
      ((A.card : ℝ) * subBetaDeltaMax β A) * (lam_d / 2) ≤
      ragozinP 2 ((S + 1 : ℝ) * max B 1) * (2 * max B 1 * (S + 1 : ℝ)) * lam_d :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hP_le hprod_card
      (mul_nonneg (Nat.cast_nonneg _) hmax_nn) (ragozinP_nonneg 2 _))
      (by positivity)).trans_eq (by ring)
  have hdmax_pow : subBetaDeltaMax β A ^ 4 ≤ (4 * max B 1 * (S + 1 : ℝ)) ^ 4 * lam_d :=
    (pow_le_pow_left₀ hmax_nn hdmax_NS 4).trans <| by
      rw [div_pow, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hlam_lo (by positivity)
  have hterm2 : ragozinD 2 * subBetaDeltaMax β A ^ 4 ≤
      ragozinD 2 * (4 * max B 1 * (S + 1 : ℝ)) ^ 4 * lam_d :=
    (mul_le_mul_of_nonneg_left hdmax_pow (ragozinD_pos 2).le).trans_eq (by ring)
  have hL_eq : ragozinL (-1) 1 2 (subKnots β A) lam_d =
      ragozinP 2 (subBetaDeltaMax β A / subBetaDeltaMin β A) *
        ((A.card : ℝ) * subBetaDeltaMax β A) * (lam_d / 2) +
      ragozinD 2 * subBetaDeltaMax β A ^ 4 := by
    change ragozinP 2 _ * (_ * _) * (lam_d / 2) + ragozinD 2 * _ ^ (2 * 2) = _
    rw [knotDeltaMax_eq_betaDeltaMax, knotDeltaMin_eq_betaDeltaMin,
      ← subBetaDeltaMax_def, ← subBetaDeltaMin_def]
  have hL_bd : ragozinL (-1) 1 2 (subKnots β A) lam_d ≤ thm2Poly4 B S * lam_d := by
    rw [hL_eq, thm2Poly4_def]; linarith
  have hL_lam0 := hL_bd.trans (mul_le_mul_of_nonneg_left hlam_hi (thm2Poly4_pos B S).le)
  exact ⟨hL_bd, by linarith [one_le_thm2Poly4 B S]⟩

private lemma dens_of_inv_pow4_le {N S : ℕ} (hNS : 2 ≤ N - S) {A : Finset (Fin N)}
    (hcard : N - S ≤ A.card) {lam_d : ℝ} (hlam_lo : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ lam_d) :
    0 < lam_d ∧ 1 ≤ (A.card : ℝ) * lam_d ^ (1 / 4 : ℝ) := by
  have hNS_pos : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
  have hlam : 0 < lam_d := lt_of_lt_of_le (by positivity) hlam_lo
  refine ⟨hlam, ?_⟩
  have hrpow := Real.rpow_le_rpow (by positivity) hlam_lo (by positivity : (0 : ℝ) ≤ 1 / 4)
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hNS_pos.le,
    show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hrpow
  have hm := mul_le_mul_of_nonneg_left hrpow hNS_pos.le
  rw [mul_inv_cancel₀ hNS_pos.ne'] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))

private lemma fiber_mise_combo_le {E₀ E₁ L_A lam_d lam₀ B B_surv σ₀ D2 : ℝ} {N S A_card : ℕ}
    (hNS : 2 ≤ N - S) (hcard : N - S ≤ A_card) (hlam : 0 < lam_d) (hlam₀ : 0 < lam₀)
    (hle₀ : lam_d ≤ lam₀) (hD2_nn : 0 ≤ D2) (hL_nn : 0 ≤ L_A)
    (hL_bd : L_A ≤ thm2Poly4 B S * lam_d)
    (hL16_bd : 1 + L_A / 16 ≤ (1 + lam₀ / 16) * thm2Poly4 B S)
    (hb0 : E₀ ≤ ragozinH 2 0 * L_A * D2 +
      (utrerasQ (-1) 1 2 0 (max B_surv 1) lam₀ * σ₀ ^ 2 / (A_card : ℝ)) * lam_d ^ (-(1 / 4 : ℝ)))
    (hb1 : E₁ ≤ ragozinH 2 1 * (1 + L_A / 16) ^ (1 / 2 : ℝ) * L_A ^ (1 / 2 : ℝ) * D2 +
      (utrerasQ (-1) 1 2 1 (max B_surv 1) lam₀ * σ₀ ^ 2 / (A_card : ℝ)) *
        lam_d ^ (-(3 / 4 : ℝ))) :
    E₀ + 4 * (Real.sqrt E₀ * Real.sqrt E₁) ≤
      thm2BiasPrefactor lam₀ * thm2Poly4 B S * D2 * lam_d ^ (3 / 4 : ℝ) +
        thm2VarPrefactor B_surv lam₀ * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) * lam_d ^ (-(1 / 2 : ℝ)) := by
  have hNS_pos : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
  have hBs : 0 < max B_surv 1 := lt_of_lt_of_le zero_lt_one (le_max_right B_surv 1)
  set P4 := thm2Poly4 B S; have hP4_pos : 0 < P4 := thm2Poly4_pos B S
  set s16 := Real.sqrt (1 + lam₀ / 16)
  have hs16_ge1 : 1 ≤ s16 := by rw [Real.le_sqrt zero_le_one (by positivity)]; linarith
  set M_b := thm2Const2 * s16 * P4; have hMb_pos : 0 < M_b := by have := thm2Const2_pos; positivity
  set V := thm2QMax B_surv lam₀ * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ))
  have hV_nn : 0 ≤ V := by have := thm2QMax_pos B_surv hlam₀; positivity
  set U := M_b * D2 * lam_d ^ (1 / 2 : ℝ) + V * lam_d ^ (-(3 / 4 : ℝ))
  have hU_nn : 0 ≤ U := by positivity
  have hQ_le : ∀ j, utrerasQ (-1) 1 2 j (max B_surv 1) lam₀ ≤ thm2QMax B_surv lam₀ →
      utrerasQ (-1) 1 2 j (max B_surv 1) lam₀ * σ₀ ^ 2 / (A_card : ℝ) ≤ V := fun j hj ↦ by
    have hQ_nn := (utrerasQ_pos (by norm_num : (-1 : ℝ) < 1) (by norm_num : 1 ≤ 2) j hBs hlam₀).le
    exact (div_le_div_of_nonneg_left (mul_nonneg hQ_nn (sq_nonneg σ₀)) hNS_pos
      (by exact_mod_cast hcard)).trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hj (sq_nonneg σ₀)) hNS_pos.le).trans_eq (mul_div_assoc _ _ _))
  have hQ0_le := hQ_le 0 (by rw [thm2QMax_def]; exact le_max_left _ _)
  have hQ1_le := hQ_le 1 (by rw [thm2QMax_def]; exact le_max_right _ _)
  have hE1_le : E₁ ≤ U := by
    have hprod_sqrt : (1 + L_A / 16) ^ (1 / 2 : ℝ) * L_A ^ (1 / 2 : ℝ) ≤
        s16 * P4 * lam_d ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      refine (mul_le_mul (Real.sqrt_le_sqrt hL16_bd) (Real.sqrt_le_sqrt hL_bd)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hP4_pos.le,
        show s16 * Real.sqrt P4 * (Real.sqrt P4 * Real.sqrt lam_d) =
          s16 * (Real.sqrt P4 * Real.sqrt P4) * Real.sqrt lam_d by ring,
        Real.mul_self_sqrt hP4_pos.le]
    have hH1 : ragozinH 2 1 ≤ thm2Const2 := by rw [thm2Const2_def]; exact le_max_right _ _
    have hm := mul_le_mul hH1 hprod_sqrt (by positivity) thm2Const2_pos.le
    have hb1_bias : ragozinH 2 1 * (1 + L_A / 16) ^ (1 / 2 : ℝ) * L_A ^ (1 / 2 : ℝ) * D2 ≤
        M_b * D2 * lam_d ^ (1 / 2 : ℝ) := by
      have hm' := mul_le_mul_of_nonneg_right hm hD2_nn
      dsimp [M_b]; linarith [show thm2Const2 * (s16 * P4 * lam_d ^ (1 / 2 : ℝ)) * D2 =
        thm2Const2 * s16 * P4 * D2 * lam_d ^ (1 / 2 : ℝ) by ring,
        show ragozinH 2 1 * ((1 + L_A / 16) ^ (1 / 2 : ℝ) * L_A ^ (1 / 2 : ℝ)) * D2 =
        ragozinH 2 1 * (1 + L_A / 16) ^ (1 / 2 : ℝ) * L_A ^ (1 / 2 : ℝ) * D2 by ring]
    have hb1_var := mul_le_mul_of_nonneg_right hQ1_le (Real.rpow_nonneg hlam.le (-(3 / 4 : ℝ)))
    dsimp [U]; linarith
  have hE0_le : E₀ ≤ lam_d ^ (1 / 2 : ℝ) * U := by
    have hH0 : ragozinH 2 0 ≤ thm2Const2 * s16 :=
      (by rw [thm2Const2_def]; exact le_max_left _ _ : ragozinH 2 0 ≤ thm2Const2).trans
        (le_mul_of_one_le_right thm2Const2_pos.le hs16_ge1)
    have hb0_bias : ragozinH 2 0 * L_A * D2 ≤ M_b * D2 * lam_d :=
      (mul_le_mul_of_nonneg_right (mul_le_mul hH0 hL_bd hL_nn
        (mul_nonneg thm2Const2_pos.le (by linarith))) hD2_nn).trans_eq (by dsimp [M_b]; ring)
    have hb0_var := mul_le_mul_of_nonneg_right hQ0_le (Real.rpow_nonneg hlam.le (-(1 / 4 : ℝ)))
    have hp1 : lam_d ^ (1 / 2 : ℝ) * lam_d ^ (1 / 2 : ℝ) = lam_d := by
      rw [← Real.rpow_add hlam]; norm_num
    have hp2 : lam_d ^ (1 / 2 : ℝ) * lam_d ^ (-(3 / 4 : ℝ)) = lam_d ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hlam]; congr 1; norm_num
    have hexp_eq : lam_d ^ (1 / 2 : ℝ) * U = M_b * D2 * lam_d + V * lam_d ^ (-(1 / 4 : ℝ)) := by
      dsimp [U]; linear_combination M_b * D2 * hp1 + V * hp2
    rw [hexp_eq]; linarith
  have hsqrt_prod : Real.sqrt E₀ * Real.sqrt E₁ ≤ lam_d ^ (1 / 4 : ℝ) * U :=
    (mul_le_mul (Real.sqrt_le_sqrt hE0_le) (Real.sqrt_le_sqrt hE1_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq <| by
      rw [Real.sqrt_mul (Real.rpow_nonneg hlam.le _), mul_assoc, Real.mul_self_sqrt hU_nn,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]; norm_num
  have hE0_quarter : E₀ ≤ lam₀ ^ (1 / 4 : ℝ) * (lam_d ^ (1 / 4 : ℝ) * U) := by
    have hsplit : lam_d ^ (1 / 2 : ℝ) = lam_d ^ (1 / 4 : ℝ) * lam_d ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hlam]; congr 1; norm_num
    rw [hsplit, mul_assoc] at hE0_le
    exact hE0_le.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hlam.le hle₀ (by positivity)) (by positivity))
  have hp3 : lam_d ^ (1 / 4 : ℝ) * lam_d ^ (1 / 2 : ℝ) = lam_d ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hlam]; congr 1; norm_num
  have hp4 : lam_d ^ (1 / 4 : ℝ) * lam_d ^ (-(3 / 4 : ℝ)) = lam_d ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hlam]; congr 1; norm_num
  refine (by linarith : E₀ + 4 * (Real.sqrt E₀ * Real.sqrt E₁) ≤
    (4 + lam₀ ^ (1 / 4 : ℝ)) * (lam_d ^ (1 / 4 : ℝ) * U)).trans_eq ?_
  dsimp [U, M_b, V, P4, s16]; rw [thm2BiasPrefactor_def, thm2VarPrefactor_def]
  linear_combination (4 + lam₀ ^ (1 / 4 : ℝ)) * thm2Const2 * Real.sqrt (1 + lam₀ / 16) *
      thm2Poly4 B S * D2 * hp3 +
    (4 + lam₀ ^ (1 / 4 : ℝ)) * thm2QMax B_surv lam₀ * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) * hp4

/-- **General-`\lambda_d` noisy decoder loss bound under a realization-scoped surviving mesh-ratio
bound**: assumes only `∀ ω, subBetaDeltaMax β (ℱ ω) /
subBetaDeltaMin β (ℱ ω) ≤ B_surv` on realized non-straggler subsets. -/
theorem thm2_decLoss_noisy_general_lam_of_survMeshRatio {Ω_prob : Type*}
    [MeasurableSpace Ω_prob] (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B B_surv : ℝ}
    (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    (hB_surv : ∀ ω, subBetaDeltaMax β (ℱ ω) / subBetaDeltaMin β (ℱ ω) ≤ B_surv)
    {lam_d lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hlam_lo : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ lam_d)
    (hlam_hi : lam_d ≤ lam₀) (α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) (u_enc : IntervalH2 (-1) 1 ℝ) :
    decLossScalar ℙ α f u_enc.eval
        (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (lt_of_lt_of_le (by
            have : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
            positivity) hlam_lo) f u_enc ω).eval t) ≤
      thm2BiasPrefactor lam₀ * thm2Poly4 B S *
          ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) f hf_c2 u_enc).deriv2‖ ^ 2 *
          lam_d ^ (3 / 4 : ℝ) +
        thm2VarPrefactor B_surv lam₀ * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) * lam_d ^ (-(1 / 2 : ℝ)) := by
  classical
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hNS_pos : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
  have hlam : 0 < lam_d := lt_of_lt_of_le (by positivity) hlam_lo
  set g := compIntervalH2 hab f hf_c2 u_enc
  let G : Finset (Fin N) → (Fin N → Vec 1) → ℝ := fun A v ↦
    if hA : 2 ≤ A.card then (2 / (K : ℝ)) * ∑ k : Fin K,
      ((optimalDecoder β hβ hβ_mem A hA hlam
        (fun r ↦ f (u_enc.eval (subKnots β A r)) + v (A.orderEmbOfFin rfl r) 0)).eval (α k) -
        f (u_enc.eval (α k))) ^ 2 else 0
  have hdec_eq : decLossScalar ℙ α f u_enc.eval
        (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t) =
      ∫ ω, G (ℱ ω) (ε ω) ∂ℙ := by
    rw [decLossScalar_def]
    refine congrArg (fun φ : Ω_prob → ℝ ↦ ∫ ω, φ ω ∂ℙ) (funext fun ω ↦ ?_)
    have hA : 2 ≤ (ℱ ω).card := hNS.trans (hℱ.card_ge ω)
    simp only [G, hA, ↓reduceDIte, noisyDecoder_def, subNoise_apply]
  have hG_int : ∀ A : Finset (Fin N), N - S ≤ A.card → Integrable (fun ω ↦ G A (ε ω)) ℙ :=
    fun A hcard ↦ by
      have hA : 2 ≤ A.card := hNS.trans hcard
      rw [show (fun ω ↦ G A (ε ω)) = fun ω ↦ (2 / (K : ℝ)) * ∑ k : Fin K,
          ((optimalDecoder β hβ hβ_mem A hA hlam
            (fun r ↦ f (u_enc.eval (subKnots β A r)) + subNoise ε A ω r)).eval (α k) -
            f (u_enc.eval (α k))) ^ 2 by ext ω; simp [G, hA, subNoise_apply]]
      exact (integrable_finsetSum Finset.univ fun k _ ↦
        ((optimalDecoder_eval_memLp ℙ β hβ hβ_mem A hA hlam hε _ (hα k)).sub
          (memLp_const _)).integrable_sq).const_mul _
  rw [hdec_eq]
  refine integral_straggler_noise_le_of_forall_sample hℱ hε hindep G (fun A hcard ↦ ?_) hG_int
    (fun ω₀ ↦ ?_)
  · have hA : 2 ≤ A.card := hNS.trans hcard
    have hy : Continuous fun (e : Fin N → Fin 1 → ℝ) (r : Fin A.card) ↦
        f (u_enc.eval (subKnots β A r)) + e (A.orderEmbOfFin rfl r) 0 :=
      continuous_pi fun r ↦ continuous_const.add
        ((continuous_apply 0).comp (continuous_apply (A.orderEmbOfFin rfl r)))
    have hcont : Continuous fun e : Fin N → Fin 1 → ℝ ↦ (2 / (K : ℝ)) * ∑ k : Fin K,
        (IntervalH2.evalCLM hab (α k) (hα k) (optimalDecoderLinear β hβ hβ_mem A hA hlam
          (fun r ↦ f (u_enc.eval (subKnots β A r)) + e (A.orderEmbOfFin rfl r) 0)) -
          f (u_enc.eval (α k))) ^ 2 := by fun_prop
    have hfun_eq : (fun e : Fin N → Fin 1 → ℝ ↦ G A (fun n ↦ WithLp.toLp 2 (e n))) = fun e ↦
        (2 / (K : ℝ)) * ∑ k : Fin K, (IntervalH2.evalCLM hab (α k) (hα k)
          (optimalDecoderLinear β hβ hβ_mem A hA hlam
            (fun r ↦ f (u_enc.eval (subKnots β A r)) + e (A.orderEmbOfFin rfl r) 0)) -
          f (u_enc.eval (α k))) ^ 2 := by ext e; simp [G, hA, optimalDecoder_def]
    rw [hfun_eq]; exact hcont.measurable
  · set A := ℱ ω₀
    have hcard : N - S ≤ A.card := hℱ.card_ge ω₀
    have hA : 2 ≤ A.card := hNS.trans hcard
    set u_A := fun ω ↦ optimalDecoder β hβ hβ_mem A hA hlam
      (fun r ↦ g.eval (subKnots β A r) + subNoise ε A ω r)
    have hGA_eq : ∀ ω, G A (ε ω) = (2 / (K : ℝ)) * ∑ k : Fin K,
        ((u_A ω - g).eval (α k)) ^ 2 := fun ω ↦ by
      simp only [G, hA, ↓reduceDIte]
      have harg : (fun r : Fin A.card ↦ f (u_enc.eval (subKnots β A r)) +
            ε ω (A.orderEmbOfFin rfl r) 0) =
          fun r ↦ g.eval (subKnots β A r) + subNoise ε A ω r := by
        ext r; rw [compIntervalH2_eval hab f hf_c2 u_enc
          (Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r)), subNoise_apply]
      rw [harg]
      exact congrArg ((2 / (K : ℝ)) * ·) (Finset.sum_congr rfl fun k _ ↦ by
        rw [IntervalH2.eval_sub hab (u_A ω) g (hα k), compIntervalH2_eval hab f hf_c2 u_enc (hα k)])
    obtain ⟨hint0, hint1, hb0, hb1⟩ := thm7_optimalDecoder_mise_bounds ℙ β hβ hβ_mem A hA
      ((hB_surv ω₀).trans (le_max_left B_surv 1)) hlam₀ hlam hlam_hi
      (dens_of_inv_pow4_le hNS hcard hlam_lo).2 g hε
    set X : Ω_prob → ℝ := fun ω ↦ ∫ s in Ioo (-1 : ℝ) 1, ((u_A ω - g).eval s) ^ 2
    set Y : Ω_prob → ℝ := fun ω ↦ ∫ s in Ioo (-1 : ℝ) 1, ((u_A ω - g).deriv1 s) ^ 2
    obtain ⟨hint_cs, hcs_le⟩ := integral_sqrt_mul_sqrt_le ℙ
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) hint0 hint1
    have hpt : ∀ ω, G A (ε ω) ≤ X ω + 4 * (Real.sqrt (X ω) * Real.sqrt (Y ω)) := fun ω ↦ by
      rw [hGA_eq ω]; exact (avg_eval_sq_le_l2_add_four_sqrt (u_A ω - g) hα).trans_eq (by ring)
    have h1 := integral_mono (hG_int A hcard) (hint0.add (hint_cs.const_mul 4)) hpt
    dsimp only [Pi.add_apply] at h1
    rw [integral_add hint0 (hint_cs.const_mul 4), MeasureTheory.integral_const_mul] at h1
    obtain ⟨hL_bd, hL16_bd⟩ := ragozinL_subKnots_le_thm2Poly4 hNS hβ hβ_mem hB hcard hlam
      hlam_lo hlam_hi
    exact (by linarith : ∫ ω, G A (ε ω) ∂ℙ ≤
        (∫ ω, X ω ∂ℙ) + 4 * (Real.sqrt (∫ ω, X ω ∂ℙ) * Real.sqrt (∫ ω, Y ω ∂ℙ))).trans
      (fiber_mise_combo_le hNS hcard hlam hlam₀ hlam_hi (sq_nonneg _)
        (ragozinL_pos (by norm_num) 2 (subKnots β A) hlam.le).le hL_bd hL16_bd hb0 hb1)

/-- **General-`\lambda_d` noisy decoder generalization loss bound**:
unconditional form under `betaDeltaMax β / betaDeltaMin β ≤ B` alone, using the worst-case
surviving mesh ratio `(S + 1) * B` inside `thm2VarPrefactor`. -/
theorem thm2_decLoss_noisy_general_lam {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam_d lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hlam_lo : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ lam_d)
    (hlam_hi : lam_d ≤ lam₀) (α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) (u_enc : IntervalH2 (-1) 1 ℝ) :
    decLossScalar ℙ α f u_enc.eval
        (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (lt_of_lt_of_le (by
            have : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
            positivity) hlam_lo) f u_enc ω).eval t) ≤
      thm2BiasPrefactor lam₀ * thm2Poly4 B S *
          ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) f hf_c2 u_enc).deriv2‖ ^ 2 *
          lam_d ^ (3 / 4 : ℝ) +
        thm2VarPrefactor ((S + 1 : ℝ) * B) lam₀ * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) *
          lam_d ^ (-(1 / 2 : ℝ)) :=
  thm2_decLoss_noisy_general_lam_of_survMeshRatio ℙ hℱ hNS hε hindep β hβ hβ_mem hB
    (fun ω ↦ subBetaMeshRatio_le hβ hβ_mem (hℱ.card_ge ω) (hNS.trans (hℱ.card_ge ω)) hB)
    hlam₀ hlam_lo hlam_hi α hα f hf_c2 u_enc

/-- **General-`\lambda_d` noisy `LeTCC` risk bound under a realization-scoped surviving mesh-ratio
bound**. -/
theorem thm2_conv_rate_noisy_general_lam_of_survMeshRatio {Ω_prob : Type*}
    [MeasurableSpace Ω_prob] (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B B_surv : ℝ}
    (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    (hB_surv : ∀ ω, subBetaDeltaMax β (ℱ ω) / subBetaDeltaMin β (ℱ ω) ≤ B_surv)
    {lam_d lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hlam_lo : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ lam_d)
    (hlam_hi : lam_d ≤ lam₀) (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) {q : ℝ} (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|)
    (u_enc : IntervalH2 (-1) 1 ℝ) :
    letccRiskScalar ℙ x α f
        (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (lt_of_lt_of_le (by
            have : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
            positivity) hlam_lo) f u_enc ω).eval t) ≤
      thm2BiasPrefactor lam₀ * thm2Poly4 B S *
          ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) f hf_c2 u_enc).deriv2‖ ^ 2 *
          lam_d ^ (3 / 4 : ℝ) +
        thm2VarPrefactor B_surv lam₀ * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) * lam_d ^ (-(1 / 2 : ℝ)) +
        (2 * q ^ 2 / (K : ℝ)) * ∑ k : Fin K, (u_enc.eval (α k) - x k) ^ 2 := by
  have hNS_pos : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
  have hlam : 0 < lam_d := lt_of_lt_of_le (by positivity) hlam_lo
  linarith [letccRiskScalar_le_decLossScalar_add_encLossScalar ℙ x α f u_enc.eval
      (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS hlam f u_enc ω).eval t)
      (fun k ↦ memLp_noisyDecoder_eval ℙ hℱ hNS hε β hβ hβ_mem hlam f u_enc (hα k)),
    thm2_decLoss_noisy_general_lam_of_survMeshRatio ℙ hℱ hNS hε hindep β hβ hβ_mem hB hB_surv
      hlam₀ hlam_lo hlam_hi α hα f hf_c2 u_enc,
    encLoss_scalar_le_of_lipschitz x α f u_enc.eval hlip]

/-- **General-`\lambda_d` noisy `LeTCC` risk bound:** unconditional form under `betaDeltaMax β /
betaDeltaMin β ≤ B`
alone. -/
theorem thm2_conv_rate_noisy_general_lam {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam_d lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hlam_lo : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ lam_d)
    (hlam_hi : lam_d ≤ lam₀) (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) {q : ℝ} (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|)
    (u_enc : IntervalH2 (-1) 1 ℝ) :
    letccRiskScalar ℙ x α f
        (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (lt_of_lt_of_le (by
            have : (0 : ℝ) < ((N - S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - S)
            positivity) hlam_lo) f u_enc ω).eval t) ≤
      thm2BiasPrefactor lam₀ * thm2Poly4 B S *
          ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) f hf_c2 u_enc).deriv2‖ ^ 2 *
          lam_d ^ (3 / 4 : ℝ) +
        thm2VarPrefactor ((S + 1 : ℝ) * B) lam₀ * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) *
          lam_d ^ (-(1 / 2 : ℝ)) +
        (2 * q ^ 2 / (K : ℝ)) * ∑ k : Fin K, (u_enc.eval (α k) - x k) ^ 2 :=
  thm2_conv_rate_noisy_general_lam_of_survMeshRatio ℙ hℱ hNS hε hindep β hβ hβ_mem hB
    (fun ω ↦ subBetaMeshRatio_le hβ hβ_mem (hℱ.card_ge ω) (hNS.trans (hℱ.card_ge ω)) hB)
    hlam₀ hlam_lo hlam_hi x α hα f hf_c2 hlip u_enc

private lemma opt_lam_three_fourths_neg_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let lam_star := ((2 * b) / (3 * a)) ^ (4 / 5 : ℝ)
    a * lam_star ^ (3 / 4 : ℝ) + b * lam_star ^ (-(1 / 2 : ℝ)) ≤
      4 * b ^ (3 / 5 : ℝ) * a ^ (2 / 5 : ℝ) := by
  dsimp only; set r := (2 * b) / (3 * a)
  have hr : 0 < r := by dsimp [r]; positivity
  have h1 : a * (r ^ (4 / 5 : ℝ)) ^ (3 / 4 : ℝ) =
      (2 / 3 : ℝ) ^ (3 / 5 : ℝ) * a ^ (2 / 5 : ℝ) * b ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_mul hr.le, show (4 / 5 : ℝ) * (3 / 4 : ℝ) = (3 / 5 : ℝ) by norm_num,
      show r = (2 / 3 : ℝ) * b * a⁻¹ by dsimp [r]; ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr ha.le), Real.mul_rpow (by norm_num) hb.le,
      Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
    have ha_c : a * a ^ (-(3 / 5 : ℝ)) = a ^ (2 / 5 : ℝ) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one a]
      rw [← Real.rpow_add ha]; congr 1; norm_num
    linear_combination (2 / 3 : ℝ) ^ (3 / 5 : ℝ) * b ^ (3 / 5 : ℝ) * ha_c
  have h2 : b * (r ^ (4 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) =
      (3 / 2 : ℝ) ^ (2 / 5 : ℝ) * a ^ (2 / 5 : ℝ) * b ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_mul hr.le, show (4 / 5 : ℝ) * (-(1 / 2 : ℝ)) = -(2 / 5 : ℝ) by norm_num,
      Real.rpow_neg hr.le, ← Real.inv_rpow hr.le,
      show r⁻¹ = (3 / 2 : ℝ) * a * b⁻¹ by dsimp [r]; field_simp [ha.ne', hb.ne'],
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hb.le), Real.mul_rpow (by norm_num) ha.le,
      Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
    have hb_c : b * b ^ (-(2 / 5 : ℝ)) = b ^ (3 / 5 : ℝ) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one b]
      rw [← Real.rpow_add hb]; congr 1; norm_num
    linear_combination (3 / 2 : ℝ) ^ (2 / 5 : ℝ) * a ^ (2 / 5 : ℝ) * hb_c
  have hc1 : (2 / 3 : ℝ) ^ (3 / 5 : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow (by norm_num) (by norm_num : (2 / 3 : ℝ) ≤ 1)
      (by norm_num)).trans_eq (Real.one_rpow _)
  have hc2 : (3 / 2 : ℝ) ^ (2 / 5 : ℝ) ≤ 3 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one _)
  rw [h1, h2]; nlinarith [show 0 ≤ a ^ (2 / 5 : ℝ) * b ^ (3 / 5 : ℝ) by positivity]

/-- **Equivalence of the `\lambda_d^*` cutoff condition `((N - S)^4)⁻¹ ≤ thm2OptLam ≤ lam₀` with
the two-sided ratio inequality `\label{eq:th2_opt_lambda}`.** -/
theorem thm2OptLam_mem_Icc_iff (B B_surv : ℝ) {S N : ℕ} (hSN : S < N) {lam₀ σ₀ D2_upper : ℝ}
    (hlam₀ : 0 < lam₀) (hσ₀ : 0 < σ₀) (hD2 : 0 < D2_upper) :
    ((((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ thm2OptLam B B_surv S N lam₀ σ₀ D2_upper ∧
        thm2OptLam B B_surv S N lam₀ σ₀ D2_upper ≤ lam₀) ↔
      (1 / (((N - S : ℕ) : ℝ) ^ (1 / 5 : ℝ) * lam₀ ^ (1 / 4 : ℝ)) ≤
          ((3 * (thm2BiasPrefactor lam₀ * thm2Poly4 B S * D2_upper)) /
            (2 * thm2VarPrefactor B_surv lam₀ * σ₀ ^ 2)) ^ (1 / 5 : ℝ) ∧
        ((3 * (thm2BiasPrefactor lam₀ * thm2Poly4 B S * D2_upper)) /
            (2 * thm2VarPrefactor B_surv lam₀ * σ₀ ^ 2)) ^ (1 / 5 : ℝ) ≤
          ((N - S : ℕ) : ℝ) ^ (4 / 5 : ℝ)) := by
  have hNS_pos : (0 : ℝ) < ((N - S : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hSN)
  have hV_pos : 0 < thm2VarPrefactor B_surv lam₀ := by
    rw [thm2VarPrefactor_def]; have := thm2QMax_pos B_surv hlam₀; positivity
  have hB_pos : 0 < thm2BiasPrefactor lam₀ * thm2Poly4 B S * D2_upper := by
    rw [thm2BiasPrefactor_def]; have := thm2Const2_pos; have := thm2Poly4_pos B S
    have := Real.sqrt_pos.mpr (by linarith : 0 < 1 + lam₀ / 16); positivity
  set R := (3 * (thm2BiasPrefactor lam₀ * thm2Poly4 B S * D2_upper)) /
    (2 * thm2VarPrefactor B_surv lam₀ * σ₀ ^ 2)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set L := thm2OptLam B B_surv S N lam₀ σ₀ D2_upper
  have hL_pos : 0 < L := thm2OptLam_pos B B_surv hSN hlam₀ hσ₀ hD2
  have hL_inv_q : (L⁻¹) ^ (1 / 4 : ℝ) = R ^ (1 / 5 : ℝ) * ((N - S : ℕ) : ℝ) ^ (1 / 5 : ℝ) := by
    dsimp [L]; rw [thm2OptLam_def, ← Real.inv_rpow (by positivity),
      ← Real.rpow_mul (by positivity), show (4 / 5 : ℝ) * (1 / 4 : ℝ) = (1 / 5 : ℝ) by norm_num,
      show ((2 * (thm2VarPrefactor B_surv lam₀ * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)))) /
          (3 * (thm2BiasPrefactor lam₀ * thm2Poly4 B S * D2_upper)))⁻¹ = R * ((N - S : ℕ) : ℝ) by
        dsimp [R]; field_simp [hNS_pos.ne', hV_pos.ne', hB_pos.ne', hσ₀.ne'],
      Real.mul_rpow hR_pos.le hNS_pos.le]
  have hlo_iff : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ L ↔
      R ^ (1 / 5 : ℝ) ≤ ((N - S : ℕ) : ℝ) ^ (4 / 5 : ℝ) := by
    have h1 : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ L ↔ L⁻¹ ≤ ((N - S : ℕ) : ℝ) ^ 4 :=
      ⟨fun h ↦ (inv_le_comm₀ (by positivity) hL_pos).mp h,
       fun h ↦ (inv_le_comm₀ hL_pos (by positivity)).mp h⟩
    have h2 : L⁻¹ ≤ ((N - S : ℕ) : ℝ) ^ 4 ↔ (L⁻¹) ^ (1 / 4 : ℝ) ≤ ((N - S : ℕ) : ℝ) := by
      refine ⟨fun h ↦ (Real.rpow_le_rpow (inv_nonneg.mpr hL_pos.le) h (by positivity)).trans_eq ?_,
        fun h ↦ ?_⟩
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hNS_pos.le]; norm_num
      · have hp := Real.rpow_le_rpow (by positivity) h (by positivity : (0 : ℝ) ≤ (4 : ℕ))
        rwa [Real.rpow_natCast, Real.rpow_natCast, ← Real.rpow_natCast (L⁻¹ ^ _),
          ← Real.rpow_mul (inv_nonneg.mpr hL_pos.le),
          show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    rw [h1, h2, hL_inv_q]
    conv_lhs => enter [2]; rw [show ((N - S : ℕ) : ℝ) =
      ((N - S : ℕ) : ℝ) ^ (4 / 5 : ℝ) * ((N - S : ℕ) : ℝ) ^ (1 / 5 : ℝ) by
        rw [← Real.rpow_add hNS_pos]; norm_num]
    exact mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hNS_pos (1 / 5 : ℝ))
  have hhi_iff : L ≤ lam₀ ↔
      1 / (((N - S : ℕ) : ℝ) ^ (1 / 5 : ℝ) * lam₀ ^ (1 / 4 : ℝ)) ≤ R ^ (1 / 5 : ℝ) := by
    have h1 : L ≤ lam₀ ↔ lam₀⁻¹ ≤ L⁻¹ := (inv_le_inv₀ hlam₀ hL_pos).symm
    have h2 : lam₀⁻¹ ≤ L⁻¹ ↔ (lam₀ ^ (1 / 4 : ℝ))⁻¹ ≤ (L⁻¹) ^ (1 / 4 : ℝ) := by
      rw [← Real.inv_rpow hlam₀.le]
      refine ⟨fun h ↦ Real.rpow_le_rpow (by positivity) h (by positivity), fun h ↦ ?_⟩
      have hp := Real.rpow_le_rpow (by positivity) h (by positivity : (0 : ℝ) ≤ 4)
      rwa [← Real.rpow_mul (inv_nonneg.mpr hlam₀.le), ← Real.rpow_mul (inv_nonneg.mpr hL_pos.le),
        show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hp
    rw [h1, h2, hL_inv_q, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hNS_pos _)
      (Real.rpow_pos_of_pos hlam₀ _))]
    have hlam4 : 0 < lam₀ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlam₀ _
    constructor <;> intro h
    · have hm := mul_le_mul_of_nonneg_right h hlam4.le
      rwa [inv_mul_cancel₀ hlam4.ne', mul_assoc] at hm
    · have hm := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hlam4.le)
      rwa [mul_assoc (R ^ (1 / 5 : ℝ)), mul_assoc (((N - S : ℕ) : ℝ) ^ (1 / 5 : ℝ)),
        mul_inv_cancel₀ hlam4.ne', mul_one, one_mul] at hm
  rw [hlo_iff, hhi_iff, and_comm]

/-- **Main Theorem 2 under a realization-scoped surviving mesh-ratio bound**: assumes
`∀ ω, subBetaDeltaMax β (ℱ ω) / subBetaDeltaMin β (ℱ ω) ≤ B_surv` on realized surviving worker
subsets, yielding an `S`-independent prefactor `thm2CLam0 B_surv lam₀`. -/
theorem thm2_conv_rate_noisy_of_survMeshRatio {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B B_surv : ℝ}
    (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    (hB_surv : ∀ ω, subBetaDeltaMax β (ℱ ω) / subBetaDeltaMin β (ℱ ω) ≤ B_surv)
    {lam₀ D2_upper : ℝ} (hlam₀ : 0 < lam₀) (hD2_pos : 0 < D2_upper)
    (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) {q : ℝ} (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|)
    (u_enc : IntervalH2 (-1) 1 ℝ)
    (hD2_le : ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) f hf_c2 u_enc).deriv2‖ ^ 2 ≤ D2_upper)
    (hlam_lo : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤ thm2OptLam B B_surv S N lam₀ σ₀ D2_upper)
    (hlam_hi : thm2OptLam B B_surv S N lam₀ σ₀ D2_upper ≤ lam₀) :
    letccRiskScalar ℙ x α f
        (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (thm2OptLam_pos B B_surv (Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS))
            hlam₀ hσ₀ hD2_pos) f u_enc ω).eval t) ≤
      4 * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) ^ (3 / 5 : ℝ) *
          (thm2Const2 * thm2CLam0 B_surv lam₀ * thm2Poly4 B S * D2_upper) ^ (2 / 5 : ℝ) +
        (2 * q ^ 2 / (K : ℝ)) * ∑ k : Fin K, (u_enc.eval (α k) - x k) ^ 2 := by
  have hSN : S < N := Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS)
  have hNS_pos : (0 : ℝ) < ((N - S : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hSN)
  have hgen := thm2_conv_rate_noisy_general_lam_of_survMeshRatio ℙ hℱ hNS hε hindep β hβ hβ_mem
    hB hB_surv hlam₀ hlam_lo hlam_hi x α hα f hf_c2 hlip u_enc
  set a := thm2BiasPrefactor lam₀ * thm2Poly4 B S * D2_upper
  set b := thm2VarPrefactor B_surv lam₀ * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ))
  have h4_pos : 0 < 4 + lam₀ ^ (1 / 4 : ℝ) := by positivity
  have hs16_pos : 0 < Real.sqrt (1 + lam₀ / 16) := Real.sqrt_pos.mpr (by linarith)
  have hQ_pos := thm2QMax_pos B_surv hlam₀
  have hC2_pos := thm2Const2_pos; have hP4_pos := thm2Poly4_pos B S
  have ha_pos : 0 < a := by dsimp [a]; rw [thm2BiasPrefactor_def]; positivity
  have hb_pos : 0 < b := by dsimp [b]; rw [thm2VarPrefactor_def]; positivity
  have hBP_nn : 0 ≤ thm2BiasPrefactor lam₀ * thm2Poly4 B S := by
    rw [thm2BiasPrefactor_def]; positivity
  have hbias_mono : thm2BiasPrefactor lam₀ * thm2Poly4 B S *
        ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) f hf_c2 u_enc).deriv2‖ ^ 2 *
        (thm2OptLam B B_surv S N lam₀ σ₀ D2_upper) ^ (3 / 4 : ℝ) ≤
      a * (thm2OptLam B B_surv S N lam₀ σ₀ D2_upper) ^ (3 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD2_le hBP_nn)
      (Real.rpow_nonneg (thm2OptLam_pos B B_surv hSN hlam₀ hσ₀ hD2_pos).le _)
  have hopt := opt_lam_three_fourths_neg_half ha_pos hb_pos
  rw [← thm2OptLam_def B B_surv S N lam₀ σ₀ D2_upper] at hopt
  have hprod_eq : b ^ (3 / 5 : ℝ) * a ^ (2 / 5 : ℝ) =
      (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) ^ (3 / 5 : ℝ) *
        (thm2Const2 * thm2CLam0 B_surv lam₀ * thm2Poly4 B S * D2_upper) ^ (2 / 5 : ℝ) := by
    have hV_nn : 0 ≤ thm2VarPrefactor B_surv lam₀ := by rw [thm2VarPrefactor_def]; positivity
    have hb_rpow : b ^ (3 / 5 : ℝ) = (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) ^ (3 / 5 : ℝ) *
        ((thm2VarPrefactor B_surv lam₀) ^ (3 / 2 : ℝ)) ^ (2 / 5 : ℝ) := by
      dsimp [b]; rw [Real.mul_rpow hV_nn (by positivity), ← Real.rpow_mul hV_nn,
        show (3 / 2 : ℝ) * (2 / 5 : ℝ) = (3 / 5 : ℝ) by norm_num, mul_comm]
    have h4_52 : (4 + lam₀ ^ (1 / 4 : ℝ)) ^ (3 / 2 : ℝ) * (4 + lam₀ ^ (1 / 4 : ℝ)) =
        (4 + lam₀ ^ (1 / 4 : ℝ)) ^ (5 / 2 : ℝ) := by
      conv_lhs => enter [2]; rw [← Real.rpow_one (4 + lam₀ ^ (1 / 4 : ℝ))]
      rw [← Real.rpow_add h4_pos]; congr 1; norm_num
    have hV_mul : (thm2VarPrefactor B_surv lam₀) ^ (3 / 2 : ℝ) * a =
        thm2Const2 * thm2CLam0 B_surv lam₀ * thm2Poly4 B S * D2_upper := by
      dsimp [a]; rw [thm2VarPrefactor_def, thm2BiasPrefactor_def, thm2CLam0_def,
        Real.mul_rpow h4_pos.le hQ_pos.le]
      linear_combination thm2Const2 * Real.sqrt (1 + lam₀ / 16) *
        thm2QMax B_surv lam₀ ^ (3 / 2 : ℝ) * thm2Poly4 B S * D2_upper * h4_52
    rw [hb_rpow, mul_assoc, ← Real.mul_rpow (by positivity) ha_pos.le, hV_mul]
  rw [mul_assoc 4, hprod_eq, ← mul_assoc] at hopt; linarith

/-- **Main Theorem 2:
Upper bound for noisy coded computation** at optimal regularization `\lambda_d^*` assuming only
`betaDeltaMax β / betaDeltaMin β ≤ B`, yielding the exact Theorem 2 inequality with surviving
mesh-ratio factor `(S + 1) * B` inside `thm2CLam0`. -/
theorem thm2_conv_rate_noisy {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε)
    (hindep : StragglerNoiseIndep ℙ ℱ ε) (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {B lam₀ D2_upper : ℝ}
    (hB : betaDeltaMax β / betaDeltaMin β ≤ B) (hlam₀ : 0 < lam₀) (hD2_pos : 0 < D2_upper)
    (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) {q : ℝ} (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|)
    (u_enc : IntervalH2 (-1) 1 ℝ)
    (hD2_le : ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) f hf_c2 u_enc).deriv2‖ ^ 2 ≤ D2_upper)
    (hlam_lo : (((N - S : ℕ) : ℝ) ^ 4)⁻¹ ≤
      thm2OptLam B ((S + 1 : ℝ) * B) S N lam₀ σ₀ D2_upper)
    (hlam_hi : thm2OptLam B ((S + 1 : ℝ) * B) S N lam₀ σ₀ D2_upper ≤ lam₀) :
    letccRiskScalar ℙ x α f
        (fun ω t ↦ (noisyDecoder ℱ ε β hβ hβ_mem hℱ.card_ge hNS
          (thm2OptLam_pos B ((S + 1 : ℝ) * B)
            (Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le zero_lt_two hNS)) hlam₀ hσ₀ hD2_pos)
          f u_enc ω).eval t) ≤
      4 * (σ₀ ^ 2 / ((N - S : ℕ) : ℝ)) ^ (3 / 5 : ℝ) *
          (thm2Const2 * thm2CLam0 ((S + 1 : ℝ) * B) lam₀ * thm2Poly4 B S * D2_upper) ^
            (2 / 5 : ℝ) +
        (2 * q ^ 2 / (K : ℝ)) * ∑ k : Fin K, (u_enc.eval (α k) - x k) ^ 2 :=
  thm2_conv_rate_noisy_of_survMeshRatio ℙ hℱ hNS hσ₀ hε hindep β hβ hβ_mem hB
    (fun ω ↦ subBetaMeshRatio_le hβ hβ_mem (hℱ.card_ge ω) (hNS.trans (hℱ.card_ge ω)) hB)
    hlam₀ hD2_pos x α hα f hf_c2 hlip u_enc hD2_le hlam_lo hlam_hi

end Papers.arxiv_2406_00300
