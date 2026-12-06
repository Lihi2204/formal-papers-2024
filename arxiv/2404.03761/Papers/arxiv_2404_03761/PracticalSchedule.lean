module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_03761.HandcraftedDNN
public import Papers.arxiv_2404_03761.WeightedCS

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Practical Existence Schedule, Perturbation Lemmas, and Zero-Minimizer Existence

Formalizes the DNN emulation accuracy schedule `deltaDNN`, perturbed rNSP parameter `tauPert`,
regularization schedule `lamDNN` (depending only on `m` and `ε`), sampling-matrix perturbation
and Legendre-projection norm bounds, and exact `0`-minimizer existence on `handcraftedDNNClass`
(`exists_dnnZeroMinimizer`) for Section 8 of `arXiv:2404.03761v1`. Declarations independent of
`polyWRIPConst` (`deltaDNN`, `deltaDNN_pos`, `sqrt_card_hyperbolicCross_mul_deltaDNN`,
`exp_neg_le_factorial_mul_rpow`, `hilbertL2Norm_starProjection_legendreCoeff_le_one`,
`hasHilbertWeightedRNSP_polySamplingMatrix_equiv`, `hilbertL2Norm_pruneVec_le`,
`dnnTrainingObj_range_eq_prefix`, `exists_dnnZeroMinimizer`) hold under standard Lean axioms, while
`tauPert`, `lamDNN`, and their `polyWRIPConst`-dependent bounds (`etaDNN_le_one_tenth`,
`tauPert_bounds`, `lamDNN_pos`, `inv_lamDNN_le_of_lt`) depend on `WeightedCS.polyWRIPConst` and
thus on `ProbabilityTheory.bounded_riesz_system_rip`
(`PaperLib.Statistics.HighDimensional.BoundedRieszRIP`, via
`WeightedBoundedRIP.bounded_orthonormal_wrip_and_heavy_col_of_floor`).

## Main declarations

* **Emulation & regularization schedules**: `deltaDNN`, `tauPert`, `lamDNN`, `lamDNN_pos`,
  `dnnTrainingObj_range_eq_prefix`.
* **Perturbation & projection helpers**: `etaDNN_le_one_tenth`, `tauPert_bounds`,
  `inv_lamDNN_le_of_lt`, `sqrt_card_hyperbolicCross_mul_deltaDNN`,
  `exp_neg_le_factorial_mul_rpow`, `hilbertL2Norm_starProjection_legendreCoeff_le_one`,
  `hasHilbertWeightedRNSP_polySamplingMatrix_equiv`, `hilbertL2Norm_pruneVec_le`.
* **Minimizer existence**: `exists_dnnZeroMinimizer`.
-/

public section

open Filter MeasureTheory NeuralNetwork ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2404_03761

private lemma matActHilbert_eq_sum {ι J V : Type*} [Fintype J] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (A : Matrix ι J ℝ) (z : J → V) (i : ι) :
    matActHilbert A z i = ∑ j, A i j • z j := by rfl

private lemma hilbertL2Norm_eq_sqrt {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    (z : J → V) : hilbertL2Norm z = Real.sqrt (∑ j, ‖z j‖ ^ 2) := by rfl

private lemma hilbertWeightedL1Norm_eq_sum {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    (w : J → ℝ) (z : J → V) : hilbertWeightedL1Norm w z = ∑ j, w j * ‖z j‖ := by rfl

private lemma weightedSqrtLassoObj_eq {ι J V : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (w : J → ℝ) (lam : ℝ) (A : Matrix ι J ℝ)
    (f : ι → V) (z : J → V) :
    weightedSqrtLassoObj w lam A f z =
      lam * hilbertWeightedL1Norm w z + hilbertL2Norm (matActHilbert A z - f) := by rfl

private lemma expandInBasis_eq_sum {J V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : ℕ} (φ : Fin K → V) (Z : Matrix J (Fin K) ℝ) (j : J) :
    expandInBasis φ Z j = ∑ k, Z j k • φ k := by rfl

/-! ### 1. Schedule `(deltaDNN, tauPert, lamDNN)`, Perturbation Bounds, and Minimizer Existence -/

section PracticalScheduleAndHelpers

/-- Tanh polynomial-emulation tolerance `δ_nn(m, ε) = exp(-m) / (20 m √|Λ|)` depending only on
`m` and `ε`. -/
noncomputable def deltaDNN (m : ℕ) (ε : ℝ) : ℝ :=
  Real.exp (-(m : ℝ)) /
    (20 * (m : ℝ) * Real.sqrt ((hyperbolicCross (polyTruncSize m ε)).card : ℝ))

theorem deltaDNN_def (m : ℕ) (ε : ℝ) :
    deltaDNN m ε = Real.exp (-(m : ℝ)) /
      (20 * (m : ℝ) * Real.sqrt ((hyperbolicCross (polyTruncSize m ε)).card : ℝ)) := by rfl

theorem deltaDNN_pos {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < deltaDNN m ε := by
  have hn1 := one_le_polyTruncSize hm hε0 hε1
  have hcard : 0 < (hyperbolicCross (polyTruncSize m ε)).card :=
    Finset.card_pos.mpr ⟨0, zero_mem_hyperbolicCross hn1⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [deltaDNN_def]
  exact div_pos (Real.exp_pos _) (mul_pos (mul_pos (by norm_num) hm_pos)
    (Real.sqrt_pos.mpr (by exact_mod_cast hcard)))

/-- Perturbed rNSP amplification parameter `τ'(m, ε) = τ₀ / (1 - τ₀ δ_nn √k_max)` depending only
on `m` and `ε`. -/
noncomputable def tauPert (m : ℕ) (ε : ℝ) : ℝ :=
  let τ₀ : ℝ := 1 / Real.sqrt (4 / 5)
  let kMax : ℝ := max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε))
  τ₀ / (1 - τ₀ * deltaDNN m ε * Real.sqrt kMax)

theorem tauPert_def (m : ℕ) (ε : ℝ) :
    tauPert m ε = (1 / Real.sqrt (4 / 5)) /
      (1 - (1 / Real.sqrt (4 / 5)) * deltaDNN m ε *
        Real.sqrt (max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε)))) := by rfl

/-- Regularization parameter `λ_nn(m, ε) = 1 / (2 τ'(m, ε) √k_max)` involving only `m` and `ε`. -/
noncomputable def lamDNN (m : ℕ) (ε : ℝ) : ℝ :=
  let kMax : ℝ := max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε))
  if 3 ≤ m ∧ 0 < ε ∧ ε < 1 then 1 / (2 * tauPert m ε * Real.sqrt kMax) else 1

theorem lamDNN_def (m : ℕ) (ε : ℝ) :
    lamDNN m ε = if 3 ≤ m ∧ 0 < ε ∧ ε < 1 then
      1 / (2 * tauPert m ε *
        Real.sqrt (max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε)))) else 1 := by rfl

theorem etaDNN_le_one_tenth {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let τ₀ : ℝ := 1 / Real.sqrt (4 / 5)
    let kMax : ℝ := max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε))
    0 < τ₀ * deltaDNN m ε * Real.sqrt kMax ∧
      τ₀ * deltaDNN m ε * Real.sqrt kMax ≤ 1 / 10 := by
  intro τ₀ kMax
  have hn1 := one_le_polyTruncSize hm hε0 hε1
  have hcard1 : (1 : ℝ) ≤ ((hyperbolicCross (polyTruncSize m ε)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_hyperbolicCross hn1⟩
  have hsqrtΛ : 1 ≤ Real.sqrt ((hyperbolicCross (polyTruncSize m ε)).card : ℝ) := by
    simpa using Real.sqrt_le_sqrt hcard1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hτ₀_pos : 0 < τ₀ := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hτ₀_le : τ₀ ≤ 6 / 5 := by
    rw [show τ₀ = 1 / Real.sqrt (4 / 5) from rfl, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    refine (sq_le_sq₀ (by norm_num) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hk_pos : 0 < kMax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk_le_m : kMax ≤ (m : ℝ) := by
    refine max_le hm1 ?_
    have hden : 1 ≤ polyWRIPConst * polyLearningL m ε :=
      one_le_mul_of_one_le_of_one_le (by linarith [five_le_polyWRIPConst])
        (one_lt_polyLearningL hm hε0 hε1).le
    exact div_le_self hm_pos.le hden
  have hsqrt_k : Real.sqrt kMax ≤ (m : ℝ) :=
    (Real.sqrt_le_sqrt hk_le_m).trans (Real.sqrt_le_iff.mpr ⟨hm_pos.le, by nlinarith⟩)
  have hexp_le : Real.exp (-(m : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hδ_pos := deltaDNN_pos hm hε0 hε1
  refine ⟨mul_pos (mul_pos hτ₀_pos hδ_pos) (Real.sqrt_pos.mpr hk_pos), ?_⟩
  have hδ_le : deltaDNN m ε ≤ 1 / (20 * (m : ℝ)) := by
    rw [deltaDNN_def]
    exact div_le_div₀ (by positivity) hexp_le (mul_pos (by norm_num) hm_pos)
      (le_mul_of_one_le_right (by positivity) hsqrtΛ)
  calc τ₀ * deltaDNN m ε * Real.sqrt kMax
      ≤ (6 / 5) * (1 / (20 * (m : ℝ))) * (m : ℝ) :=
        mul_le_mul (mul_le_mul hτ₀_le hδ_le hδ_pos.le (by norm_num)) hsqrt_k
          (Real.sqrt_nonneg _) (by positivity)
    _ = 6 / 100 := by field_simp [hm_pos.ne']; norm_num
    _ ≤ 1 / 10 := by norm_num

theorem tauPert_bounds {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < tauPert m ε ∧ tauPert m ε ≤ 4 / 3 := by
  obtain ⟨_, hη1⟩ := etaDNN_le_one_tenth hm hε0 hε1
  have hτ₀_pos : 0 < 1 / Real.sqrt (4 / 5) := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hτ₀_le : 1 / Real.sqrt (4 / 5) ≤ 6 / 5 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    refine (sq_le_sq₀ (by norm_num) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hden : (9 / 10 : ℝ) ≤ 1 - (1 / Real.sqrt (4 / 5)) * deltaDNN m ε *
      Real.sqrt (max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε))) := by linarith
  rw [tauPert_def]
  refine ⟨div_pos hτ₀_pos (by linarith), ?_⟩
  exact (div_le_div₀ (by norm_num) hτ₀_le (by positivity) hden).trans (by norm_num)

theorem lamDNN_pos (m : ℕ) (ε : ℝ) : 0 < lamDNN m ε := by
  rw [lamDNN_def]; split_ifs with h
  · have hτ := (tauPert_bounds h.1 h.2.1 h.2.2).1
    have hk : 0 < Real.sqrt (max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε))) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    positivity
  · norm_num

theorem inv_lamDNN_le_of_lt {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm_small : (m : ℝ) < polyWRIPConst * polyLearningL m ε) : (lamDNN m ε)⁻¹ ≤ 3 := by
  have hden : 0 < polyWRIPConst * polyLearningL m ε :=
    mul_pos polyWRIPConst_pos (polyLearningL_pos hm hε0 hε1)
  have hmax : max 1 ((m : ℝ) / (polyWRIPConst * polyLearningL m ε)) = 1 :=
    max_eq_left ((div_le_one hden).mpr hm_small.le)
  rw [lamDNN_def]
  split_ifs with h
  · rw [hmax, Real.sqrt_one, mul_one, one_div, inv_inv]
    linarith [(tauPert_bounds hm hε0 hε1).2]
  · exact absurd ⟨hm, hε0, hε1⟩ h

theorem sqrt_card_hyperbolicCross_mul_deltaDNN {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    Real.sqrt ((hyperbolicCross (polyTruncSize m ε)).card : ℝ) * deltaDNN m ε =
      Real.exp (-(m : ℝ)) / (20 * (m : ℝ)) := by
  have hn1 := one_le_polyTruncSize hm hε0 hε1
  have hsqrt_pos : 0 < Real.sqrt ((hyperbolicCross (polyTruncSize m ε)).card : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_hyperbolicCross hn1⟩)
  rw [deltaDNN_def]; field_simp [hsqrt_pos.ne']

theorem exp_neg_le_factorial_mul_rpow {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.exp (-(m : ℝ)) ≤
      ((Nat.ceil (1 / p)).factorial : ℝ) *
        ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) := by
  let N : ℕ := Nat.ceil (1 / p)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hL_pos := polyLearningL_pos hm hε0 hε1
  have hL1 := one_lt_polyLearningL hm hε0 hε1
  have hmL_pos : 0 < (m : ℝ) / polyLearningL m ε := div_pos hm_pos hL_pos
  have hexp_tay : (m : ℝ) ^ N / (N.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le N
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hpowN : (m : ℝ) ^ N * Real.exp (-(m : ℝ)) ≤ (N.factorial : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc (m : ℝ) ^ N = (N.factorial : ℝ) * ((m : ℝ) ^ N / (N.factorial : ℝ)) := by
          field_simp [hfac_pos.ne']
      _ ≤ (N.factorial : ℝ) * Real.exp (m : ℝ) := mul_le_mul_of_nonneg_left hexp_tay hfac_pos.le
  have hceil : 1 / p ≤ (N : ℝ) := Nat.le_ceil (1 / p)
  have hexp_le_N : 1 / p - 1 / (2 : ℝ) ≤ (N : ℝ) := by linarith
  have hrpow_le_N : (m : ℝ) ^ (1 / p - 1 / (2 : ℝ)) ≤ (m : ℝ) ^ N := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hm1 hexp_le_N
  have hexp_m : Real.exp (-(m : ℝ)) ≤ (N.factorial : ℝ) * (m : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := by
    have hmul : (m : ℝ) ^ (1 / p - 1 / (2 : ℝ)) * Real.exp (-(m : ℝ)) ≤ (N.factorial : ℝ) :=
      (mul_le_mul_of_nonneg_right hrpow_le_N (Real.exp_pos _).le).trans hpowN
    have hinv : ((m : ℝ) ^ (1 / p - 1 / (2 : ℝ)))⁻¹ = (m : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := by
      rw [← Real.rpow_neg hm_pos.le]; congr 1; ring
    have hpos_p : 0 < (m : ℝ) ^ (1 / p - 1 / (2 : ℝ)) := Real.rpow_pos_of_pos hm_pos _
    calc Real.exp (-(m : ℝ))
        = (m : ℝ) ^ (1 / (2 : ℝ) - 1 / p) *
            ((m : ℝ) ^ (1 / p - 1 / (2 : ℝ)) * Real.exp (-(m : ℝ))) := by
          rw [← hinv, inv_mul_cancel_left₀ hpos_p.ne']
      _ ≤ (m : ℝ) ^ (1 / (2 : ℝ) - 1 / p) * (N.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hm_pos.le _)
      _ = (N.factorial : ℝ) * (m : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := mul_comm _ _
  have hmL_le : (m : ℝ) / polyLearningL m ε ≤ (m : ℝ) := div_le_self hm_pos.le hL1.le
  have hexp_nonpos : 1 / (2 : ℝ) - 1 / p ≤ 0 := by
    have : 1 < 1 / p := (one_lt_div hp0).mpr hp1; linarith
  have hrpow_m : (m : ℝ) ^ (1 / (2 : ℝ) - 1 / p) ≤
      ((m : ℝ) / polyLearningL m ε) ^ (1 / (2 : ℝ) - 1 / p) :=
    Real.rpow_le_rpow_of_nonpos hmL_pos hmL_le hexp_nonpos
  exact hexp_m.trans (mul_le_mul_of_nonneg_left hrpow_m hfac_pos.le)

theorem dnnTrainingObj_range_eq_prefix {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m n N K : ℕ} (y : Fin m → UnitCubeInf) (d : Fin m → V) (lam : ℝ) (w : Fin N → ℝ)
    (φ : Fin K → V) (h : Fin N → ℝ) (Φ : ANN) (hin : Φ.inDim = (Finset.range n).card)
    (hout : Φ.outDim = K) :
    dnnTrainingObj m (Finset.range n) y d lam w φ h Φ hin hout =
      Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m,
        ‖dnnApproxFuncPrefix φ Φ (hin.trans (Finset.card_range n)) hout (y i) - d i‖ ^ 2) +
        lam * dnnRegularizer w φ h Φ := by
  rw [dnnTrainingObj_def]
  congr 2; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [dnnApproxFunc_range_eq_prefix]

theorem hilbertL2Norm_starProjection_legendreCoeff_le_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (V_h : Submodule ℝ V) [FiniteDimensional ℝ V_h]
    (Λ : Finset (ℕ →₀ ℕ)) (e : Fin Λ.card ≃ Λ) {b : ℕ → ℝ} {f : UnitCubeInf → V}
    (hf : InHoloClass b f) :
    hilbertL2Norm (fun j : Fin Λ.card ↦ V_h.starProjection (legendreCoeff f (e j).1)) ≤ 1 := by
  have hf_cont := continuous_of_inHoloClass hf
  have hsum := summable_norm_sq_legendreCoeff_of_continuous hf_cont
  have hparse := parseval_legendre_of_continuous hf_cont
  have hf_l2 : l2BochnerNorm f ≤ 1 :=
    l2BochnerNorm_le_of_norm_le zero_le_one (norm_apply_le_one_of_inHoloClass hf)
  have hf_sq : ∫ x : UnitCubeInf, ‖f x‖ ^ 2 ∂uniformCubeMeasure ≤ 1 := by
    have h1 := pow_le_pow_left₀ (l2BochnerNorm_nonneg f) hf_l2 2
    rwa [l2BochnerNorm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), one_pow] at h1
  rw [hilbertL2Norm_eq_sqrt, Real.sqrt_le_iff]; refine ⟨zero_le_one, ?_⟩
  calc ∑ j : Fin Λ.card, ‖V_h.starProjection (legendreCoeff f (e j).1)‖ ^ 2
      ≤ ∑ j : Fin Λ.card, ‖legendreCoeff f (e j).1‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (V_h.norm_starProjection_apply_le _) 2
    _ = ∑ ν ∈ Λ, ‖legendreCoeff f ν‖ ^ 2 := by
        rw [← Finset.sum_coe_sort Λ (fun ν ↦ ‖legendreCoeff f ν‖ ^ 2)]
        exact Fintype.sum_equiv e _ (fun x : Λ ↦ ‖legendreCoeff f x.1‖ ^ 2) fun _ ↦ rfl
    _ ≤ ∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2 := hsum.sum_le_tsum Λ fun _ _ ↦ sq_nonneg _
    _ = ∫ x : UnitCubeInf, ‖f x‖ ^ 2 ∂uniformCubeMeasure := hparse.symm
    _ ≤ 1 ^ 2 := by simpa using hf_sq

theorem hasHilbertWeightedRNSP_polySamplingMatrix_equiv {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ} (Λ : Finset (ℕ →₀ ℕ))
    (e : Fin Λ.card ≃ Λ) (y : Fin m → UnitCubeInf) {k ρ τ : ℝ}
    (hRNSP : HasHilbertWeightedRNSP (fun j : ↥Λ ↦ legendreWeight j.1) k ρ τ
      (Matrix.normalizedSamplingMatrix m (fun j : ↥Λ ↦ legendreMultiCube j.1) y) V) :
    HasHilbertWeightedRNSP (fun j : Fin Λ.card ↦ legendreWeight (e j).1) k ρ τ
      (polySamplingMatrix m Λ e y) V := by
  classical
  intro S hS v
  let S' : Finset ↥Λ := S.image e
  let v' : ↥Λ → V := fun ν ↦ v (e.symm ν)
  have hS' : Matrix.weightedSupportCard (fun j : ↥Λ ↦ legendreWeight j.1) S' ≤ k := by
    rw [Matrix.weightedSupportCard_def, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
    exact (Matrix.weightedSupportCard_def _ _).symm.trans_le hS
  have hbase := hRNSP S' hS' v'
  have hsumS : ∑ j ∈ S, ‖v j‖ ^ 2 = ∑ ν ∈ S', ‖v' ν‖ ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [v']
  have hmem : ∀ j : Fin Λ.card, e j ∈ S' ↔ j ∈ S := fun j ↦
    ⟨fun h ↦ by rcases Finset.mem_image.mp h with ⟨i, hi, hei⟩; rwa [e.injective hei] at hi,
      fun h ↦ Finset.mem_image_of_mem e h⟩
  have hsumSc : ∑ j ∈ Sᶜ, legendreWeight (e j).1 * ‖v j‖ =
      ∑ ν ∈ S'ᶜ, legendreWeight ν.1 * ‖v' ν‖ := by
    have eq0 : ∑ j ∈ Sᶜ, legendreWeight (e j).1 * ‖v j‖ =
        ∑ j : Fin Λ.card, if j ∈ Sᶜ then legendreWeight (e j).1 * ‖v j‖ else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have eq1 : ∑ j ∈ Sᶜ, legendreWeight (e j).1 * ‖v j‖ =
        ∑ j : Fin Λ.card, (if e j ∈ S'ᶜ then legendreWeight (e j).1 * ‖v (e.symm (e j))‖ else 0)
        := eq0.trans (Finset.sum_congr rfl fun j _ ↦ by simp [hmem j])
    have hR := Fintype.sum_equiv e (fun j : Fin Λ.card ↦
        if e j ∈ S'ᶜ then legendreWeight (e j).1 * ‖v' (e j)‖ else 0)
      (fun ν : ↥Λ ↦ if ν ∈ S'ᶜ then legendreWeight ν.1 * ‖v' ν‖ else 0) (fun _ ↦ rfl)
    rw [eq1, hR, Finset.sum_ite_mem, Finset.univ_inter]
  have hact : matActHilbert (polySamplingMatrix m Λ e y) v =
      matActHilbert (Matrix.normalizedSamplingMatrix m (fun ν : ↥Λ ↦ legendreMultiCube ν.1) y)
        v' := by
    ext i; simp only [matActHilbert_eq_sum]
    exact Fintype.sum_equiv e
      (fun j : Fin Λ.card ↦ polySamplingMatrix m Λ e y i j • v j)
      (fun ν : ↥Λ ↦
        Matrix.normalizedSamplingMatrix m (fun μ : ↥Λ ↦ legendreMultiCube μ.1) y i ν • v' ν)
      fun j ↦ by simp [polySamplingMatrix_apply, Matrix.normalizedSamplingMatrix_apply, v']
  rwa [hsumS, hsumSc, hact]

theorem hilbertL2Norm_pruneVec_le {J V : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] (S : Finset J) (z : J → V) :
    hilbertL2Norm (pruneVec S z) ≤ hilbertL2Norm z := by
  rw [hilbertL2Norm_eq_sqrt, hilbertL2Norm_eq_sqrt]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ by
    by_cases hj : j ∈ S <;> simp [pruneVec_apply, hj])

/-- Every training problem over `handcraftedDNNClass` admits an exact `0`-minimizer. -/
theorem exists_dnnZeroMinimizer {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (V_h : Submodule ℝ V) {K : ℕ} (φ : Module.Basis (Fin K) ℝ V_h)
    {m : ℕ} (hm : 1 ≤ m) (Λ : Finset (ℕ →₀ ℕ)) (Θ : Finset ℕ)
    (hsupp : ∀ ν ∈ Λ, ν.support ⊆ Θ) (e : Fin Λ.card ≃ Λ) {δ : ℝ} (hδ : 0 < δ)
    (y : Fin m → UnitCubeInf) (d : Fin m → V) {lam : ℝ} (hlam : 0 < lam) :
    let w : Fin Λ.card → ℝ := fun j ↦ legendreWeight (e j).1
    let φV : Fin K → V := fun k ↦ (φ k : V)
    let h := handcraftedScale Λ e δ
    let 𝒩 := handcraftedDNNClass Λ Θ hsupp e hδ K
    ∃ ΦHat : ANN, IsDNNGammaMinimizer m Θ y d lam w φV h 𝒩 0 ΦHat := by
  intro w φV h 𝒩
  have : FiniteDimensional ℝ V_h := Module.Finite.of_basis φ
  let hfin : ∀ j : Fin Λ.card, 0 < h j := fun j ↦ handcraftedScale_pos Λ e hδ j
  let hw_pos : ∀ j : Fin Λ.card, 0 < w j := fun j ↦ legendreWeight_pos (e j).1
  obtain ⟨c_lo, _, hc_lo, _, hnorm_eq⟩ := exists_norm_equiv_dnnRegularizer φ hw_pos hfin
    (outDim_handcraftedFeatureDNN Λ Θ hsupp e hδ)
    (extractOutputWeights_handcrafted Λ Θ hsupp e hδ)
  let N := Λ.card
  let E : Type := Fin K × Fin N → ℝ
  let ofE : E → Matrix (Fin N) (Fin K) ℝ := fun W ↦
    ((Matrix.of fun k j ↦ W (k, j)) * Matrix.diagonal h).transpose
  let toE : Matrix (Fin N) (Fin K) ℝ → E := fun Z p ↦
    (Z.transpose * Matrix.diagonal (fun j ↦ (h j)⁻¹)) p.1 p.2
  have htoOf : ∀ W : E,
      (ofE W).transpose * Matrix.diagonal (fun j ↦ (h j)⁻¹) = Matrix.of fun k j ↦ W (k, j) := by
    intro W; dsimp only [ofE]; rw [Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal, show (fun j : Fin N ↦ h j * (h j)⁻¹) = fun _ ↦ (1 : ℝ) from
        funext fun j ↦ mul_inv_cancel₀ (hfin j).ne', Matrix.diagonal_one, Matrix.mul_one]
  have hofTo : ∀ Z : Matrix (Fin N) (Fin K) ℝ, ofE (toE Z) = Z := fun Z ↦ by
    ext j k
    simp only [ofE, toE, Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.of_apply]
    field_simp [(hfin j).ne']
  let obj : E → ℝ := fun W ↦ weightedSqrtLassoObj w lam
    (handcraftedSamplingMatrix Λ Θ hsupp e hδ m y) (fun i ↦ (1 / Real.sqrt (m : ℝ)) • d i)
    (expandInBasis φV (ofE W))
  have hobj_cont : Continuous obj := by
    have hZ_cont : Continuous fun W : E ↦ expandInBasis φV (ofE W) := by
      refine continuous_pi fun j ↦ continuous_finsetSum _ fun k _ ↦ ?_
      have hcoord : Continuous fun W : E ↦ ofE W j k := by
        simp only [ofE, Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.of_apply]
        exact (continuous_apply (k, j)).mul continuous_const
      exact hcoord.smul continuous_const
    have hact_cont : Continuous fun z : Fin N → V ↦
        matActHilbert (handcraftedSamplingMatrix Λ Θ hsupp e hδ m y) z :=
      continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
        continuous_const.smul (continuous_apply j)
    have hl2_cont : Continuous fun z : Fin N → V ↦
        hilbertL2Norm (matActHilbert (handcraftedSamplingMatrix Λ Θ hsupp e hδ m y) z -
          fun i ↦ (1 / Real.sqrt (m : ℝ)) • d i) :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp (hact_cont.sub
          (continuous_const : Continuous fun _ : Fin N → V ↦
            fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) • d i))).norm.pow 2)
    have hl1_cont : Continuous fun z : Fin N → V ↦ hilbertWeightedL1Norm w z :=
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j).norm
    exact (continuous_const.mul (hl1_cont.comp hZ_cont)).add (hl2_cont.comp hZ_cont)
  have hcoerc : ∀ W : E, c_lo * lam * ‖W‖ ≤ obj W := fun W ↦ by
    have hlo := (hnorm_eq (ofE W)).1
    dsimp only [obj]
    rw [htoOf W, dnnRegularizer_handcrafted] at hlo
    have hW_le : ‖W‖ ≤ Real.sqrt (∑ k : Fin K, ∑ j : Fin N, (W (k, j)) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun p ↦ ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      calc (W p) ^ 2 = (W (p.1, p.2)) ^ 2 := rfl
        _ ≤ ∑ j : Fin N, (W (p.1, j)) ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin N ↦ (W (p.1, j)) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p.2)
        _ ≤ ∑ k : Fin K, ∑ j : Fin N, (W (k, j)) ^ 2 :=
            Finset.single_le_sum (f := fun k : Fin K ↦ ∑ j : Fin N, (W (k, j)) ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p.1)
    have hl2_nn : 0 ≤ hilbertL2Norm
        (matActHilbert (handcraftedSamplingMatrix Λ Θ hsupp e hδ m y)
          (expandInBasis φV (ofE W)) - fun i ↦ (1 / Real.sqrt (m : ℝ)) • d i) :=
      hilbertL2Norm_nonneg _
    have hclo_l1 : c_lo * ‖W‖ ≤ hilbertWeightedL1Norm w (expandInBasis φV (ofE W)) :=
      (mul_le_mul_of_nonneg_left hW_le hc_lo.le).trans
        (by simpa [Matrix.of_apply] using hlo)
    rw [weightedSqrtLassoObj_eq]
    nlinarith [mul_le_mul_of_nonneg_left hclo_l1 hlam.le]
  let R : ℝ := (obj 0 + 1) / (c_lo * lam)
  have hR_nn : 0 ≤ R := div_nonneg (by
    have h0_nn : 0 ≤ obj 0 := by
      dsimp only [obj]; rw [weightedSqrtLassoObj_eq]
      exact add_nonneg (mul_nonneg hlam.le (hilbertWeightedL1Norm_nonneg
        (fun j ↦ (hw_pos j).le) _)) (hilbertL2Norm_nonneg _)
    linarith) (mul_pos hc_lo hlam).le
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) R := Metric.mem_closedBall_self hR_nn
  obtain ⟨WStar, _, hWStar_min⟩ :=
    (isCompact_closedBall (0 : E) R).exists_isMinOn ⟨0, h0_mem⟩ hobj_cont.continuousOn
  let ZStar : Matrix (Fin N) (Fin K) ℝ := ofE WStar
  let ΦHat : ANN := handcraftedDNN Λ Θ hsupp e hδ ZStar
  refine ⟨ΦHat, (isDNNGammaMinimizer_handcrafted_iff Λ Θ hsupp e hδ hm φ y d lam w 0
    ΦHat).mpr ⟨mem_handcraftedDNNClass_iff.mpr ⟨ZStar, rfl⟩, ?_⟩⟩
  refine ⟨fun j ↦ by rw [expandInBasis_eq_sum]; exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (φ k).2, fun z hz ↦ ?_⟩
  let Z : Matrix (Fin N) (Fin K) ℝ := Matrix.of fun j k ↦ φ.repr ⟨z j, hz j⟩ k
  have hexp : expandInBasis φV Z = z := by
    ext j; rw [expandInBasis_eq_sum]
    have hr := congrArg (Subtype.val : V_h → V) (φ.sum_repr ⟨z j, hz j⟩)
    rw [Submodule.coe_sum] at hr; simpa [Z, φV] using hr
  have hminW : obj WStar ≤ obj (toE Z) := by
    by_cases hball : toE Z ∈ Metric.closedBall (0 : E) R
    · exact hWStar_min hball
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball
      have h1 : obj WStar ≤ obj 0 := hWStar_min h0_mem
      have h2 : obj 0 + 1 = c_lo * lam * R := by dsimp only [R]; field_simp [hc_lo.ne', hlam.ne']
      have h3 : c_lo * lam * R < c_lo * lam * ‖toE Z‖ :=
        mul_lt_mul_of_pos_left hball (mul_pos hc_lo hlam)
      linarith [hcoerc (toE Z)]
  simpa [obj, ΦHat, extractOutputWeights_handcrafted, hofTo Z, hexp, add_zero] using hminW

end PracticalScheduleAndHelpers

end Papers.arxiv_2404_03761
