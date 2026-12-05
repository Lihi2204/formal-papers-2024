module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.BetaConsistency

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Ratio Consistency of the Variance Estimator `σ̂_n²`

Establishes ratio consistency of the first variance estimator component `σ̂_{n,1}² / σ_{n,1}² →_P 1`
(`lem:rho1`), asymptotic negligibility of the second component `(σ̂_{n,2}² - σ_{n,2}²) / σ_n² →_P 0`
(`lem:rho2`), and overall ratio consistency `σ̂_n² / σ_n² →_P 1` and `σ̂_n / σ_n →_P 1` (`prop:rho`)
under the elliptical null array model and standard Lean axioms.

## Main declarations

* `tendstoInProb_hatSigmaSq1_div_sigmaSq1`: `σ̂_{n,1}² / σ_{n,1}² →_P 1` (`lem:rho1`).
* `tendstoInProbZero_hatSigmaSq2_sub_div_sigmaSq`:
  `(σ̂_{n,2}² - σ_{n,2}²) / σ_n² →_P 0` (`lem:rho2`).
* `tendstoInProb_hatSigmaSq_div_sigmaSq`: `σ̂_n² / σ_n² →_P 1` (`prop:rho`).
* `tendstoInProb_hatSigma_div_sigmaParam`: `σ̂_n / σ_n →_P 1`.

## Source correspondence

Formalizes Proposition C.1 (`prop:rho`), Lemma C.1 (`lem:rho1`), and Lemma C.2 (`lem:rho2`) in
`JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None for the results formalized in this file.
-/

public section
noncomputable section
open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2408_05514

section VarianceEstimatorConsistency

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma tendsto_truncThresh_mul_sqrt (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ 3 * truncThresh (p k) * √(p k : ℝ)) atTop (𝓝 0) := by
  have hp_top : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop := tendsto_p_atTop h
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have h0 : Tendsto (fun k ↦ 3 * (Real.log (p k : ℝ) / (p k : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
    have hc := (hlog.comp hp_top).const_mul 3
    simpa only [Function.comp_def, mul_zero] using hc
  refine h0.congr' ?_
  filter_upwards [Eventually.of_forall h.p_pos] with k hp
  have hpr : (0 : ℝ) < p k := Nat.cast_pos.mpr hp
  rw [truncThresh_def, Real.sqrt_eq_rpow]
  have hrpow : (p k : ℝ) ^ (-(3 / 4 : ℝ)) * (p k : ℝ) ^ (1 / 2 : ℝ) =
      ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hpr, ← Real.rpow_neg hpr.le]
    congr 1; norm_num
  calc 3 * (Real.log (p k : ℝ) / (p k : ℝ) ^ (1 / 4 : ℝ))
      = 3 * (((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹ * Real.log (p k : ℝ)) := by ring
    _ = 3 * ((p k : ℝ) ^ (-(3 / 4 : ℝ)) * (p k : ℝ) ^ (1 / 2 : ℝ) * Real.log (p k : ℝ)) := by
        rw [hrpow]
    _ = 3 * ((p k : ℝ) ^ (-(3 / 4 : ℝ)) * Real.log (p k : ℝ)) * (p k : ℝ) ^ (1 / 2 : ℝ) := by
        ring

/-- **Lemma C.1 (`lem:rho1`)**: ratio consistency of the first variance component estimator
`σ̂_{n,1}² / σ_{n,1}² →_P 1`. -/
theorem tendstoInProb_hatSigmaSq1_div_sigmaSq1 (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ hatSigmaSq1 (sampleArr S u ξ k ω) / sigmaSq1 (S k)) (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  rw [tendstoInProb_def]
  have hr4 := tendstoInProbZero_matEntryL4Pow_corr_sampleCovFull h
  have hr2 := boundedInProb_matEntryL2Sq_corr_sampleCovFull h
  have hbeta := tendstoInProbZero_hatBeta h
  have hone : BoundedInProb P (fun _ _ ↦ (1 : ℝ)) :=
    boundedInProb_of_eventually_abs_le one_pos (Eventually.of_forall fun _ ↦ by norm_num)
  have hr4_bdd : BoundedInProb P (fun k ω ↦
      matEntryL4Pow (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) /
        matEntryL4Pow (corrMatrix (S k))) := by
    have h1 := (BoundedInProb.of_tendstoInProbZero hr4).add hone
    have heq : (fun k ω ↦ matEntryL4Pow (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) /
          matEntryL4Pow (corrMatrix (S k))) =
        fun k ω ↦ (matEntryL4Pow (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) -
          matEntryL4Pow (corrMatrix (S k))) / matEntryL4Pow (corrMatrix (S k)) + 1 := by
      ext k ω
      have hl4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) :=
        lt_of_lt_of_le (Nat.cast_pos.mpr (h.p_pos k)) (card_le_matEntryL4Pow_corrMatrix (S k))
      field_simp [hl4_pos.ne']; ring
    rwa [heq]
  have hr2_bdd : BoundedInProb P (fun k ω ↦
      matEntryL2Sq (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) /
        matEntryL2Sq (corrMatrix (S k))) := by
    have h1 := hr2.add hone
    have heq : (fun k ω ↦ matEntryL2Sq (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) /
          matEntryL2Sq (corrMatrix (S k))) =
        fun k ω ↦ (matEntryL2Sq (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) -
          matEntryL2Sq (corrMatrix (S k))) / matEntryL2Sq (corrMatrix (S k)) + 1 := by
      ext k ω
      have hl2_pos : 0 < matEntryL2Sq (corrMatrix (S k)) := by
        have hp : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
        have hdiag : (p k : ℝ) ≤ matEntryL2Sq (corrMatrix (S k)) := by
          rw [matEntryL2Sq_def]
          calc (p k : ℝ) = ∑ j : Fin (p k), (1 : ℝ) := by simp
            _ = ∑ j : Fin (p k), (corrMatrix (S k) j j) ^ 2 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [corrMatrix_diag_of_pos (h.sigma_diag_pos k) j, one_pow]
            _ ≤ ∑ j : Fin (p k), ∑ l : Fin (p k), (corrMatrix (S k) j l) ^ 2 :=
                Finset.sum_le_sum fun j _ ↦
                  Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        linarith
      field_simp [hl2_pos.ne']; ring
    rwa [heq]
  have hterm2 : TendstoInProbZero P (fun k ω ↦
      hatBeta (sampleArr S u ξ k ω) *
        (matEntryL4Pow (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) /
          matEntryL4Pow (corrMatrix (S k)))) :=
    hbeta.mul_boundedInProb hr4_bdd
  have hterm3 : TendstoInProbZero P (fun k ω ↦
      3 * truncAt (1 - hatBeta (sampleArr S u ξ k ω) + hatGamma (sampleArr S u ξ k ω))
        (truncThresh (p k)) *
        (matEntryL2Sq (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) /
          matEntryL4Pow (corrMatrix (S k)))) := by
    have haux := (tendstoInProbZero_of_tendsto_zero (P := P)
      (tendsto_truncThresh_mul_sqrt h)).mul_boundedInProb hr2_bdd
    refine haux.mono_const_mul_le one_pos (Eventually.of_forall fun k ω ↦ ?_)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hl4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) :=
      lt_of_lt_of_le hp_pos (card_le_matEntryL4Pow_corrMatrix (S k))
    have hl2_pos : 0 < matEntryL2Sq (corrMatrix (S k)) := by
      rw [matEntryL2Sq_def]
      calc (0 : ℝ) < (p k : ℝ) := hp_pos
        _ = ∑ j : Fin (p k), (1 : ℝ) := by simp
        _ = ∑ j : Fin (p k), (corrMatrix (S k) j j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [corrMatrix_diag_of_pos (h.sigma_diag_pos k) j, one_pow]
        _ ≤ ∑ j : Fin (p k), ∑ l : Fin (p k), (corrMatrix (S k) j l) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦
              Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have htr_nn : 0 ≤ truncThresh (p k) := truncThresh_nonneg (h.p_pos k)
    have hle_tr := abs_truncAt_le_right
      (1 - hatBeta (sampleArr S u ξ k ω) + hatGamma (sampleArr S u ξ k ω)) htr_nn
    have hratio : matEntryL2Sq (corrMatrix (S k)) / matEntryL4Pow (corrMatrix (S k)) ≤
        √(p k : ℝ) := by
      rw [div_le_iff₀ hl4_pos]
      exact matEntryL2Sq_corrMatrix_le_sqrt_mul_l4Pow (S k)
    have hrhat_nn : 0 ≤ matEntryL2Sq (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) :=
      matEntryL2Sq_nonneg _
    rw [one_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_div, abs_of_nonneg hrhat_nn, abs_of_pos hl4_pos,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * truncThresh (p k) * √(p k : ℝ)),
      abs_div, abs_of_nonneg hrhat_nn, abs_of_pos hl2_pos]
    calc 3 * |truncAt (1 - hatBeta (sampleArr S u ξ k ω) + hatGamma (sampleArr S u ξ k ω))
            (truncThresh (p k))| *
          (matEntryL2Sq (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) /
            matEntryL4Pow (corrMatrix (S k)))
        ≤ 3 * truncThresh (p k) *
            (matEntryL2Sq (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) /
              matEntryL4Pow (corrMatrix (S k))) := by gcongr
      _ = 3 * truncThresh (p k) *
            (matEntryL2Sq (corrMatrix (S k)) / matEntryL4Pow (corrMatrix (S k))) *
            (matEntryL2Sq (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) /
              matEntryL2Sq (corrMatrix (S k))) := by
          field_simp [hl2_pos.ne', hl4_pos.ne']
      _ ≤ 3 * truncThresh (p k) * √(p k : ℝ) *
            (matEntryL2Sq (corrMatrix (sampleCovFull (sampleArr S u ξ k ω))) /
              matEntryL2Sq (corrMatrix (S k))) := by gcongr
  have hcomb := (hr4.sub hterm2).add hterm3
  refine hcomb.mono_const_mul_le one_pos (Eventually.of_forall fun k ω ↦ ?_)
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hl4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) :=
    lt_of_lt_of_le hp_pos (card_le_matEntryL4Pow_corrMatrix (S k))
  have h3p_ne : (3 : ℝ) * (p k : ℝ) ≠ 0 := by positivity
  rw [one_mul, hatSigmaSq1_def, divOne_of_ne_zero h3p_ne, sigmaSq1_def, hatC_def]
  exact le_of_eq (congrArg abs (by field_simp [hp_pos.ne', hl4_pos.ne']; ring))

private lemma sigmaSq_mul_denom_ge (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    (nu (S k) 2 ^ 2 + nu (S k) 1 ^ 4 / (p k : ℝ)) / 3 ≤
      sigmaSq (S k) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2 / (8 * (p k : ℝ)) := by
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hnu := nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)
  have hden_pos : 0 < nu (S k) 1 ^ 2 + 2 * nu (S k) 2 := by linarith [sq_pos_of_pos hnu.1, hnu.2.1]
  have hnu4_nn : 0 ≤ nu (S k) 4 := nu_nonneg (h.sigma_posSemidef k) 4
  have hsig1_lb : (8 : ℝ) / 3 ≤ sigmaSq1 (S k) := eight_div_three_le_sigmaSq1 (h.p_pos k) (S k)
  have hsig2_eq : sigmaSq2 (S k) =
      8 * (p k : ℝ) * (2 * nu (S k) 4 + nu (S k) 2 ^ 2) / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2 :=
    by rw [sigmaSq2_def, divOne_of_ne_zero (pow_ne_zero 2 hden_pos.ne')]
  have hden_ge : nu (S k) 1 ^ 4 ≤ (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2 := by
    have : nu (S k) 1 ^ 2 ≤ nu (S k) 1 ^ 2 + 2 * nu (S k) 2 := by linarith [hnu.2.1]
    nlinarith [sq_nonneg (nu (S k) 1)]
  have hterm2 : nu (S k) 1 ^ 4 / (3 * (p k : ℝ)) ≤
      sigmaSq1 (S k) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2 / (8 * (p k : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc nu (S k) 1 ^ 4 * (8 * (p k : ℝ))
        = (8 / 3 : ℝ) * nu (S k) 1 ^ 4 * (3 * (p k : ℝ)) := by ring
      _ ≤ sigmaSq1 (S k) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2 * (3 * (p k : ℝ)) := by gcongr
  have hterm1 : sigmaSq2 (S k) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2 /
      (8 * (p k : ℝ)) = 2 * nu (S k) 4 + nu (S k) 2 ^ 2 := by
    rw [hsig2_eq]; field_simp [hp_pos.ne', hden_pos.ne']
  rw [sigmaSq_def, add_mul, add_div, add_div, hterm1]
  have hdiv_eq : nu (S k) 1 ^ 4 / (3 * (p k : ℝ)) = (nu (S k) 1 ^ 4 / (p k : ℝ)) / 3 := by ring
  linarith [sq_nonneg (nu (S k) 2)]

/-- **Lemma C.2 (`lem:rho2`)**: asymptotic negligibility of the second variance component error
`(σ̂_{n,2}² - σ_{n,2}²) / σ_n² →_P 0`. -/
theorem tendstoInProbZero_hatSigmaSq2_sub_div_sigmaSq (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProbZero P (fun k ω ↦
      (hatSigmaSq2 (sampleArr S u ξ k ω) - sigmaSq2 (S k)) / sigmaSq (S k)) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  let d (k : ℕ) : ℝ := nu (S k) 2 ^ 2 + nu (S k) 1 ^ 4 / (p k : ℝ)
  let D₀ (k : ℕ) : ℝ := (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2
  let D (k : ℕ) (ω : Ω k) : ℝ :=
    (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2 +
      2 * (nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
        divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ))) ^ 2
  let N₀ (k : ℕ) : ℝ := 2 * nu (S k) 4 + nu (S k) 2 ^ 2
  let N (k : ℕ) (ω : Ω k) : ℝ :=
    2 * nu (sampleCovFull (sampleArr S u ξ k ω)) 4 +
      (nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
        divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) ^ 2
  have hone : BoundedInProb P (fun _ _ ↦ (1 : ℝ)) :=
    boundedInProb_of_eventually_abs_le one_pos (Eventually.of_forall fun _ ↦ by norm_num)
  have hD_inv : TendstoInProbZero P (fun k ω ↦ D₀ k / D k ω - 1) := by
    simpa only [tendstoInProb_def, D₀, D] using tendstoInProb_hatSigmaSq2_denom_inv h
  have hD_bdd : BoundedInProb P (fun k ω ↦ D₀ k / D k ω) := by
    have h1 := (BoundedInProb.of_tendstoInProbZero hD_inv).add hone
    have heq : (fun k ω ↦ D₀ k / D k ω) = fun k ω ↦ D₀ k / D k ω - 1 + 1 :=
      funext₂ fun _ _ ↦ by ring
    rwa [heq]
  have hnu4 := tendstoInProbZero_sampleCovFull_nu_four_sub h
  have hnu2_sq_diff : TendstoInProbZero P (fun k ω ↦
      ((nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
        divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) ^ 2 -
          nu (S k) 2 ^ 2) / d k) := by
    have hr := tendstoInProb_sampleCovFull_corr_nu_two_div h
    rw [tendstoInProb_def] at hr
    have hsq : TendstoInProbZero P (fun k ω ↦
        ((nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
          divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) /
            nu (S k) 2) ^ 2 - 1) := by
      have hplus : BoundedInProb P (fun k ω ↦
          (nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
            divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) /
              nu (S k) 2 + 1) := by
        have h2 := ((BoundedInProb.of_tendstoInProbZero hr).add hone).add hone
        have heq : (fun k ω ↦
            (nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
              divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) /
                nu (S k) 2 + 1) =
            fun k ω ↦
              ((nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
                divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) /
                  nu (S k) 2 - 1 + 1) + 1 := funext₂ fun _ _ ↦ by ring
        rwa [heq]
      refine (hr.mul_boundedInProb hplus).mono_const_mul_le one_pos
        (Eventually.of_forall fun k ω ↦ ?_)
      rw [one_mul]; exact le_of_eq (congrArg abs (by ring))
    refine hsq.mono_const_mul_le one_pos (Eventually.of_forall fun k ω ↦ ?_)
    have hnu := nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)
    have hnu1 := hnu.1; have hnu2 := hnu.2.1
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hd_pos : 0 < d k := by dsimp only [d]; positivity
    have hle : nu (S k) 2 ^ 2 / d k ≤ 1 :=
      (div_le_one hd_pos).mpr (le_add_of_nonneg_right (by positivity))
    have heq : ((nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
          divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) ^ 2 -
            nu (S k) 2 ^ 2) / d k =
        (nu (S k) 2 ^ 2 / d k) *
          (((nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
            divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) /
              nu (S k) 2) ^ 2 - 1) := by
      field_simp [hnu2.ne', hd_pos.ne']
    rw [one_mul, heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ nu (S k) 2 ^ 2 / d k)]
    exact mul_le_of_le_one_left (abs_nonneg _) hle
  have hN_diff : TendstoInProbZero P (fun k ω ↦ (N k ω - N₀ k) / d k) := by
    refine ((hnu4.const_mul 2).add hnu2_sq_diff).mono_const_mul_le one_pos
      (Eventually.of_forall fun k ω ↦ ?_)
    rw [one_mul]; dsimp only [N, N₀, d]
    exact le_of_eq (congrArg abs (by ring))
  have hcore : TendstoInProbZero P (fun k ω ↦
      (D₀ k / D k ω - 1) * (N₀ k / d k) + (D₀ k / D k ω) * ((N k ω - N₀ k) / d k)) := by
    have hN0_le : ∀ k, |N₀ k / d k| ≤ 3 := fun k ↦ by
      have hnu := nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)
      have hnu1 := hnu.1; have hnu2 := hnu.2.1
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hd_pos : 0 < d k := by dsimp only [d]; positivity
      have hnu4_nn : 0 ≤ nu (S k) 4 := nu_nonneg (h.sigma_posSemidef k) 4
      have hnu4_le : nu (S k) 4 ≤ nu (S k) 2 ^ 2 := nu_four_le_nu_two_sq (h.sigma_posSemidef k)
      rw [abs_of_nonneg (div_nonneg (by dsimp only [N₀]; positivity) hd_pos.le),
        div_le_iff₀ hd_pos]
      dsimp only [N₀, d]
      nlinarith [div_nonneg (pow_nonneg hnu1.le 4) hp_pos.le]
    exact (hD_inv.mul_boundedInProb (boundedInProb_of_eventually_abs_le (by norm_num : (0 : ℝ) < 3)
      (Eventually.of_forall hN0_le))).add (hD_bdd.mul_tendstoInProbZero hN_diff)
  have hmain := hcore.const_mul 3
  intro ε hε
  refine squeeze_zero (fun k ↦ measureReal_nonneg) (fun k ↦ ?_)
    (by simpa only [add_zero] using (hD_inv (1 / 2) (by norm_num)).add (hmain ε hε))
  have hsub : {ω | ε ≤ |(hatSigmaSq2 (sampleArr S u ξ k ω) - sigmaSq2 (S k)) / sigmaSq (S k)|} ⊆
      {ω | (1 / 2 : ℝ) ≤ |D₀ k / D k ω - 1|} ∪
      {ω | ε ≤ |3 * ((D₀ k / D k ω - 1) * (N₀ k / d k) +
        (D₀ k / D k ω) * ((N k ω - N₀ k) / d k))|} := by
    intro ω hω
    by_cases hgood : (1 / 2 : ℝ) ≤ |D₀ k / D k ω - 1|
    · exact Or.inl hgood
    · right
      push Not at hgood
      have hratio_pos : 0 < D₀ k / D k ω := by linarith [(abs_lt.mp hgood).1]
      have hD_ne : D k ω ≠ 0 := by
        intro h0; rw [h0, div_zero] at hratio_pos; exact lt_irrefl 0 hratio_pos
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hnu := nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)
      have hnu1 := hnu.1; have hnu2 := hnu.2.1
      have hD0_pos : 0 < D₀ k := sq_pos_of_pos (by linarith [sq_pos_of_pos hnu1, hnu2])
      have hd_pos : 0 < d k := by dsimp only [d]; positivity
      have hsig_pos : 0 < sigmaSq (S k) := by
        have h1 := eight_div_three_le_sigmaSq1 (h.p_pos k) (S k)
        have h2 := sigmaSq2_nonneg (h.sigma_posSemidef k)
        rw [sigmaSq_def]; linarith
      have hcoef_le : 8 * (p k : ℝ) * d k / (sigmaSq (S k) * D₀ k) ≤ 3 := by
        have hlb := sigmaSq_mul_denom_ge h k
        rw [div_le_iff₀ (mul_pos hsig_pos hD0_pos)]
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity : (0 : ℝ) < 8 * p k)] at hlb
        dsimp only [d, D₀] at *; linarith
      have heq : (hatSigmaSq2 (sampleArr S u ξ k ω) - sigmaSq2 (S k)) / sigmaSq (S k) =
          (8 * (p k : ℝ) * d k / (sigmaSq (S k) * D₀ k)) *
            ((D₀ k / D k ω - 1) * (N₀ k / d k) + (D₀ k / D k ω) * ((N k ω - N₀ k) / d k)) := by
        rw [hatSigmaSq2_def, sigmaSq2_def, divOne_of_ne_zero hD_ne, divOne_of_ne_zero hD0_pos.ne']
        change (8 * (p k : ℝ) * N k ω / D k ω - 8 * (p k : ℝ) * N₀ k / D₀ k) / sigmaSq (S k) = _
        field_simp [hD_ne, hD0_pos.ne', hsig_pos.ne', hd_pos.ne']
        ring
      have hle : |(hatSigmaSq2 (sampleArr S u ξ k ω) - sigmaSq2 (S k)) / sigmaSq (S k)| ≤
          |3 * ((D₀ k / D k ω - 1) * (N₀ k / d k) +
            (D₀ k / D k ω) * ((N k ω - N₀ k) / d k))| := by
        rw [heq, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 8 * (p k : ℝ) * d k /
          (sigmaSq (S k) * D₀ k)), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _)
      exact hω.trans hle
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Proposition C.1 (`prop:rho`)**: ratio consistency of the total variance estimator
`σ̂_n² / σ_n² →_P 1`. -/
theorem tendstoInProb_hatSigmaSq_div_sigmaSq (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ hatSigmaSq (sampleArr S u ξ k ω) / sigmaSq (S k)) (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  rw [tendstoInProb_def]
  have h1 := tendstoInProb_hatSigmaSq1_div_sigmaSq1 h
  rw [tendstoInProb_def] at h1
  have h1' : TendstoInProbZero P (fun k ω ↦
      (sigmaSq1 (S k) / sigmaSq (S k)) *
        (hatSigmaSq1 (sampleArr S u ξ k ω) / sigmaSq1 (S k) - 1)) := by
    refine h1.mono_const_mul_le one_pos (Eventually.of_forall fun k ω ↦ ?_)
    have hsig1_pos : 0 < sigmaSq1 (S k) :=
      lt_of_lt_of_le (by norm_num) (eight_div_three_le_sigmaSq1 (h.p_pos k) (S k))
    have hsig2_nn : 0 ≤ sigmaSq2 (S k) := sigmaSq2_nonneg (h.sigma_posSemidef k)
    have hsig_pos : 0 < sigmaSq (S k) := by rw [sigmaSq_def]; linarith
    have hle : sigmaSq1 (S k) / sigmaSq (S k) ≤ 1 := by
      rw [div_le_one hsig_pos, sigmaSq_def]; linarith
    rw [one_mul, abs_mul, abs_of_pos (div_pos hsig1_pos hsig_pos)]
    exact mul_le_of_le_one_left (abs_nonneg _) hle
  have h2 := tendstoInProbZero_hatSigmaSq2_sub_div_sigmaSq h
  refine (h1'.add h2).mono_const_mul_le one_pos (Eventually.of_forall fun k ω ↦ ?_)
  have hsig1_pos : 0 < sigmaSq1 (S k) :=
    lt_of_lt_of_le (by norm_num) (eight_div_three_le_sigmaSq1 (h.p_pos k) (S k))
  have hsig2_nn : 0 ≤ sigmaSq2 (S k) := sigmaSq2_nonneg (h.sigma_posSemidef k)
  have hsig_pos : 0 < sigmaSq (S k) := by rw [sigmaSq_def]; linarith
  rw [one_mul, hatSigmaSq_def, sigmaSq_def]
  exact le_of_eq (congrArg abs (by
    rw [← sigmaSq_def]
    field_simp [hsig1_pos.ne', hsig_pos.ne']
    rw [sigmaSq_def]; ring))

/-- Ratio consistency of the standard deviation estimator `σ̂_n / σ_n →_P 1`. -/
theorem tendstoInProb_hatSigma_div_sigmaParam (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ hatSigma (sampleArr S u ξ k ω) / sigmaParam (S k)) (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  rw [tendstoInProb_def]
  have hsq := tendstoInProb_hatSigmaSq_div_sigmaSq h
  rw [tendstoInProb_def] at hsq
  refine hsq.sqrt_one.mono_const_mul_le one_pos (Eventually.of_forall fun k ω ↦ ?_)
  have hsig_pos : 0 < sigmaSq (S k) := by
    have h1 := eight_div_three_le_sigmaSq1 (h.p_pos k) (S k)
    have h2 := sigmaSq2_nonneg (h.sigma_posSemidef k)
    rw [sigmaSq_def]; linarith
  rw [one_mul, hatSigma_def, sigmaParam_def, ← Real.sqrt_div' _ hsig_pos.le]

end VarianceEstimatorConsistency

end Papers.arxiv_2408_05514
