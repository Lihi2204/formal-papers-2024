module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_08288.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2402_08288.DistanceOracle
import Papers.arxiv_2402_08288.MainResult
import Papers.arxiv_2402_08288.MainResultCounterexampleAux
import Papers.arxiv_2402_08288.MainResultCounterexampleGauss
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Literal-Statement Counterexample for Theorem `thm:main_result` Without Remark `remark_N_large`

Proves that Theorem `thm:main_result` (`main.tex:212-222`) fails without the sample-size threshold
deferred in the manuscript to Remark `remark_N_large` (`main.tex:613-630`). Specifically, even if
`N ≥ C_N max(1, log(1/δ))` holds for an arbitrary constant `C_N ≥ 0`, no measurable estimator `φ`
can satisfy the directional error bound of `thm:main_result` uniformly over all centred Gaussian
measures `N(0, Σ)` (`SatisfiesBasicAssumption μ (3^(1/4))`) when `d / N` is large compared to
`(max κ_up 1)^2` and `Σ = v vᵀ + I_d` violates the tail-eigenvalue-ratio condition of
Remark `remark_N_large`.

## Main declarations

* `counterexample_literal_main_result_no_remark_N_large`: refutes literal `thm:main_result`
  (`main.tex:212-222`) without Remark `remark_N_large`, even when `N ≥ C_N max(1, log(1/δ))`.
* `counterexample_literal_main_result_floor`: matching corollary with `⌊κ_E log(1/δ)⌋` and
  `tailEigenSum` as in `main_result`.
-/

public section

namespace Papers.arxiv_2402_08288

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

/-! ### Helper Definitions and Lemmas for the Counterexample -/

private noncomputable def ceGoodSet (d N : ℕ) (K_up δ : ℝ)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
  {p | ∀ u ∈ unitSphere d,
    |quadForm (φ p.2 δ - spikeCov p.1) u| ≤ goodRhsSimple d N K_up δ p.1 u}

private lemma measurableSet_ceGoodSet {d N : ℕ} {K_up δ : ℝ}
    {φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hφ_meas : Measurable (fun x ↦ φ x δ)) :
    MeasurableSet (ceGoodSet d N K_up δ φ) := by
  obtain ⟨Q, hQ_sub, hQ_cnt, hQ_dense⟩ := exists_countable_dense_subset (unitSphere d)
  have hGoodSet_eq : ceGoodSet d N K_up δ φ =
      ⋂ u ∈ Q, {p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) |
        |quadForm (φ p.2 δ - spikeCov p.1) u| ≤ goodRhsSimple d N K_up δ p.1 u} := by
    ext ⟨v, x⟩
    simp only [ceGoodSet, Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h u hu ↦ h u (hQ_sub hu), fun h u hu ↦ ?_⟩
    have hmem_cl : u ∈ closure Q := hQ_dense hu
    have hcont_l : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
        |quadForm (φ x δ - spikeCov v) w|) := by
      have hq : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
          quadForm (φ x δ - spikeCov v) w) := by
        simp_rw [quadForm_def]
        exact continuous_id.inner
          ((φ x δ - spikeCov v).toEuclideanLin.continuous_of_finiteDimensional)
      exact hq.abs
    have hcont_r : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
        goodRhsSimple d N K_up δ v w) :=
      continuous_goodRhsSimple_right d N K_up δ v
    exact isClosed_le hcont_l hcont_r |>.closure_subset_iff.mpr
      (fun w hw ↦ h w hw) hmem_cl
  rw [hGoodSet_eq]
  refine MeasurableSet.biInter hQ_cnt fun u _ ↦ ?_
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      |quadForm (φ p.2 δ - spikeCov p.1) u|) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
          |quadForm (φ p.2 δ - spikeCov p.1) u|) =
        fun p ↦ |quadForm (φ p.2 δ) u - quadForm (spikeCov p.1) u| := by
      ext p
      simp only [quadForm_eq_dotProduct, Matrix.sub_mulVec, dotProduct_sub]
    rw [heq]
    let Lq : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A ↦ quadForm A u
        map_add' := fun A B ↦ by
          simp only [quadForm_eq_dotProduct, Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c A ↦ by
          simp only [quadForm_eq_dotProduct, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
            RingHom.id_apply] }
    have hq_cont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ quadForm A u) :=
      LinearMap.continuous_of_finiteDimensional Lq
    have h1a : Measurable (fun p :
        EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
        quadForm (φ p.2 δ) u) :=
      hq_cont.measurable.comp (hφ_meas.comp measurable_snd)
    have h1b : Measurable (fun p :
        EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
        quadForm (spikeCov p.1) u) :=
      (hq_cont.comp (continuous_spikeCov d)).measurable.comp measurable_fst
    exact continuous_abs.measurable.comp (h1a.sub h1b)
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      goodRhsSimple d N K_up δ p.1 u) :=
    (continuous_goodRhsSimple_left d N K_up δ u).measurable.comp measurable_fst
  exact measurableSet_le h1 h2

private noncomputable def ceX {d N : ℕ} (σ₀ : ℝ) (w : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin N)) (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ (g.ofLp i * σ₀) • w + Z i

private noncomputable def ceTau2 {N : ℕ} (σ₀ : ℝ) (g : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (σ₀ ^ (-2 : ℤ) + ‖g‖ ^ 2)⁻¹

private noncomputable def ceMHat {d N : ℕ} (σ₀ : ℝ) (g : EuclideanSpace ℝ (Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ceTau2 σ₀ g • ∑ i : Fin N, g.ofLp i • X i

private noncomputable def ceEta {d N : ℕ} (σ₀ : ℝ) (w : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin N)) (Z : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  σ₀ • w - ceMHat σ₀ g (ceX σ₀ w g Z)

private def ceEgSet (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {g | |‖g‖ ^ 2 - (N : ℝ)| ≤ (N : ℝ) / 2}

private def ceEwSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | |‖w‖ ^ 2 - (d : ℝ)| ≤ (d : ℝ) / 2}

private lemma measurableSet_ceEgSet (N : ℕ) : MeasurableSet (ceEgSet N) :=
  measurableSet_le ((continuous_norm.pow 2).sub continuous_const).abs.measurable measurable_const

private lemma measurableSet_ceEwSet (d : ℕ) : MeasurableSet (ceEwSet d) :=
  measurableSet_le ((continuous_norm.pow 2).sub continuous_const).abs.measurable measurable_const

private lemma ce_Eg_bad_le {N : ℕ} (hN1000 : 1000 ≤ N) :
    (stdGaussian (EuclideanSpace ℝ (Fin N))).real (ceEgSet N)ᶜ ≤ 1 / 100 := by
  let ν_g := stdGaussian (EuclideanSpace ℝ (Fin N))
  have hsub : (ceEgSet N)ᶜ ⊆ {g : EuclideanSpace ℝ (Fin N) | (N : ℝ) / 2 < |‖g‖ ^ 2 - (N : ℝ)|} :=
    fun g hg ↦ by simpa [ceEgSet] using hg
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hconc := measureReal_norm_sq_sub_gt_le (k := N) (τ := 1) (c := (N : ℝ) / 2)
    (by positivity)
  have heq_map : (stdGaussian (EuclideanSpace ℝ (Fin N))).map ((1 : ℝ) • ·) = ν_g := by
    convert Measure.map_id (μ := ν_g) using 2
    ext x; simp
  rw [heq_map] at hconc
  simp only [one_pow, one_mul, mul_one] at hconc
  have hle : 2 * (N : ℝ) / ((N : ℝ) / 2) ^ 2 ≤ 1 / 100 := by
    have hN_r : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hconc.trans hle)

private lemma ce_Ew_bad_le {d : ℕ} (hd20000 : 20000 ≤ d) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (ceEwSet d)ᶜ ≤ 1 / 100 := by
  let ν_W := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hsub : (ceEwSet d)ᶜ ⊆ {w : EuclideanSpace ℝ (Fin d) | (d : ℝ) / 2 < |‖w‖ ^ 2 - (d : ℝ)|} :=
    fun w hw ↦ by simpa [ceEwSet] using hw
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hconc := measureReal_norm_sq_sub_gt_le (k := d) (τ := 1) (c := (d : ℝ) / 2)
    (by positivity)
  have heq_map : (stdGaussian (EuclideanSpace ℝ (Fin d))).map ((1 : ℝ) • ·) = ν_W := by
    convert Measure.map_id (μ := ν_W) using 2
    ext x; simp
  rw [heq_map] at hconc
  simp only [one_pow, one_mul, mul_one] at hconc
  have hle : 2 * (d : ℝ) / ((d : ℝ) / 2) ^ 2 ≤ 1 / 100 := by
    have hd_r : (20000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd20000
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hconc.trans hle)

private lemma ce_mHat_lo_of_Ew_eta {d N : ℕ} {K_up σ₀ : ℝ}
    (hd_pos_nat : 0 < d) (hN_pos_nat : 0 < N)
    (hKup_ge1 : 1 ≤ K_up) (hσ₀_pos : 0 < σ₀) (hσ₀_sq : σ₀ ^ 2 = (d : ℝ) ^ 3)
    (hd_N : 100000000 * K_up ^ 2 * (N : ℝ) ≤ (d : ℝ))
    (w : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin N))
    (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (hw : w ∈ ceEwSet d) (hη : ‖ceEta σ₀ w g Z‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)) :
    100 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤ ‖ceMHat σ₀ g (ceX σ₀ w g Z)‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  set M : ℝ := (d : ℝ) ^ 4
  have hw_sq : (d : ℝ) / 2 ≤ ‖w‖ ^ 2 := by
    have h_abs : |‖w‖ ^ 2 - (d : ℝ)| ≤ (d : ℝ) / 2 := hw
    linarith [(abs_le.mp h_abs).1]
  have hv_sq : M / 2 ≤ ‖σ₀ • w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hσ₀_pos.le, mul_pow, hσ₀_sq]
    dsimp only [M]
    nlinarith
  have hv_norm : Real.sqrt (M / 2) ≤ ‖σ₀ • w‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hv_sq⟩
  have hη_norm : ‖ceEta σ₀ w g Z‖ ≤ Real.sqrt (200 * (d : ℝ) / (N : ℝ)) := by
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    exact hη
  have htri : ‖σ₀ • w‖ - ‖ceEta σ₀ w g Z‖ ≤ ‖ceMHat σ₀ g (ceX σ₀ w g Z)‖ := by
    have heq : σ₀ • w = ceMHat σ₀ g (ceX σ₀ w g Z) + ceEta σ₀ w g Z := by
      simp only [ceEta]; abel
    have h1 := norm_add_le (ceMHat σ₀ g (ceX σ₀ w g Z)) (ceEta σ₀ w g Z)
    rw [← heq] at h1
    linarith
  have hdN_le_M : 100000000 * K_up ^ 2 * ((d : ℝ) / (N : ℝ)) ≤ M := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos_nat
    have hK_le_KN : 100000000 * K_up ^ 2 ≤ 100000000 * K_up ^ 2 * (N : ℝ) :=
      le_mul_of_one_le_right (by positivity) hN1
    have hK_le_d : 100000000 * K_up ^ 2 ≤ (d : ℝ) := hK_le_KN.trans hd_N
    have h1 : 100000000 * K_up ^ 2 * ((d : ℝ) / (N : ℝ)) ≤ (d : ℝ) ^ 2 / (N : ℝ) := by
      calc 100000000 * K_up ^ 2 * ((d : ℝ) / (N : ℝ))
          ≤ (d : ℝ) * ((d : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hK_le_d (div_nonneg hd_pos.le hN_pos.le)
        _ = (d : ℝ) ^ 2 / (N : ℝ) := by ring
    have h2 : (d : ℝ) ^ 2 / (N : ℝ) ≤ (d : ℝ) ^ 2 := div_le_self (by positivity) hN1
    have h3 : (d : ℝ) ^ 2 ≤ M := by
      dsimp only [M]
      have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos_nat
      nlinarith
    exact h1.trans (h2.trans h3)
  have hbig : 100 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) +
      Real.sqrt (200 * (d : ℝ) / (N : ℝ)) ≤ Real.sqrt (M / 2) := by
    have hsq : (100 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) +
        Real.sqrt (200 * (d : ℝ) / (N : ℝ))) ^ 2 ≤ M / 2 := by
      have h1 : Real.sqrt (200 * (d : ℝ) / (N : ℝ)) ≤
          15 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) := by
        rw [show 200 * (d : ℝ) / (N : ℝ) = 200 * ((d : ℝ) / (N : ℝ)) by ring,
          Real.sqrt_mul (by norm_num)]
        have h200 : Real.sqrt 200 ≤ 15 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have h200K : Real.sqrt 200 ≤ 15 * K_up :=
          h200.trans (le_mul_of_one_le_right (by norm_num) hKup_ge1)
        exact mul_le_mul_of_nonneg_right h200K (Real.sqrt_nonneg _)
      have hsum : 100 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) +
          Real.sqrt (200 * (d : ℝ) / (N : ℝ)) ≤
          115 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) := by linarith
      have hsq1 : (115 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ))) ^ 2 =
          13225 * K_up ^ 2 * ((d : ℝ) / (N : ℝ)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hd_pos.le hN_pos.le)]
        ring
      have hsq0 : (100 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) +
          Real.sqrt (200 * (d : ℝ) / (N : ℝ))) ^ 2 ≤
          13225 * K_up ^ 2 * ((d : ℝ) / (N : ℝ)) := by
        rw [← hsq1]
        exact pow_le_pow_left₀ (by positivity) hsum 2
      have h_half : 13225 * K_up ^ 2 * ((d : ℝ) / (N : ℝ)) ≤
          (1 / 2 : ℝ) * (100000000 * K_up ^ 2 * ((d : ℝ) / (N : ℝ))) := by
        have hnn : 0 ≤ K_up ^ 2 * ((d : ℝ) / (N : ℝ)) := by positivity
        calc 13225 * K_up ^ 2 * ((d : ℝ) / (N : ℝ))
            = 13225 * (K_up ^ 2 * ((d : ℝ) / (N : ℝ))) := by ring
          _ ≤ 50000000 * (K_up ^ 2 * ((d : ℝ) / (N : ℝ))) :=
              mul_le_mul_of_nonneg_right (by norm_num) hnn
          _ = (1 / 2 : ℝ) * (100000000 * K_up ^ 2 * ((d : ℝ) / (N : ℝ))) := by ring
      calc (100 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) +
            Real.sqrt (200 * (d : ℝ) / (N : ℝ))) ^ 2
          ≤ 13225 * K_up ^ 2 * ((d : ℝ) / (N : ℝ)) := hsq0
        _ ≤ (1 / 2 : ℝ) * (100000000 * K_up ^ 2 * ((d : ℝ) / (N : ℝ))) := h_half
        _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_left hdN_le_M (by norm_num)
        _ = M / 2 := by ring
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact hsq
  linarith

private lemma ce_eta_bad_of_g {d N : ℕ} {σ₀ : ℝ}
    (hσ₀_pos : 0 < σ₀) (hd20000 : 20000 ≤ d) (hN_pos_nat : 0 < N)
    (g : EuclideanSpace ℝ (Fin N)) (hg : g ∈ ceEgSet N) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).real
      {p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) |
        ‖ceEta σ₀ p.1 g p.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}ᶜ ≤ 1 / 100 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hg_lo : (N : ℝ) / 2 ≤ ‖g‖ ^ 2 := by
    have hg_abs : |‖g‖ ^ 2 - (N : ℝ)| ≤ (N : ℝ) / 2 := hg
    have := (abs_le.mp hg_abs).1; linarith
  have hτ2_hi : ceTau2 σ₀ g ≤ 2 / (N : ℝ) := by
    dsimp only [ceTau2]
    rw [← one_div, div_le_div_iff₀ (by positivity) hN_pos]
    have h0 : 0 ≤ σ₀ ^ (-2 : ℤ) := by positivity
    nlinarith
  have hτ2_pos : 0 < ceTau2 σ₀ g :=
    inv_pos.mpr (add_pos_of_pos_of_nonneg (zpow_pos hσ₀_pos _) (sq_nonneg _))
  set τ := Real.sqrt (ceTau2 σ₀ g)
  have hτ_sq : τ ^ 2 = ceTau2 σ₀ g := Real.sq_sqrt hτ2_pos.le
  have hlaw : Measure.map (fun p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      ceEta σ₀ p.1 g p.2)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (τ • ·) := by
    dsimp only [τ, ceEta, ceMHat, ceTau2, ceX]
    exact (indepFun_X_eta_and_law_eta (d := d) hσ₀_pos g).2
  have hηm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      ceEta σ₀ p.1 g p.2) := by
    have hXm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
        ceX σ₀ p.1 g p.2) := measurable_pi_iff.mpr fun i ↦
      (measurable_fst.const_smul (g.ofLp i * σ₀)).add
        ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_fst.const_smul σ₀).sub
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp hXm).const_smul (g.ofLp i)).const_smul (ceTau2 σ₀ g))
  have hpre : ({p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) |
        ‖ceEta σ₀ p.1 g p.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}ᶜ) =
      (fun p ↦ ceEta σ₀ p.1 g p.2) ⁻¹'
        {η : EuclideanSpace ℝ (Fin d) | 200 * (d : ℝ) / (N : ℝ) < ‖η‖ ^ 2} := by
    ext p; simp
  have hopen : MeasurableSet {η : EuclideanSpace ℝ (Fin d) | 200 * (d : ℝ) / (N : ℝ) < ‖η‖ ^ 2} :=
    (isOpen_lt continuous_const (continuous_norm.pow 2)).measurableSet
  rw [hpre, measureReal_def, ← Measure.map_apply hηm hopen, hlaw, ← measureReal_def]
  have hsub : {η : EuclideanSpace ℝ (Fin d) | 200 * (d : ℝ) / (N : ℝ) < ‖η‖ ^ 2} ⊆
      {η | 198 * (d : ℝ) / (N : ℝ) < |‖η‖ ^ 2 - τ ^ 2 * (d : ℝ)|} := by
    intro η hη
    simp only [Set.mem_ofPred_eq] at hη ⊢
    have hτd : τ ^ 2 * (d : ℝ) ≤ 2 * (d : ℝ) / (N : ℝ) := by
      rw [hτ_sq]
      calc ceTau2 σ₀ g * (d : ℝ) ≤ (2 / (N : ℝ)) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hτ2_hi hd_pos.le
        _ = 2 * (d : ℝ) / (N : ℝ) := by ring
    have hdiff : 200 * (d : ℝ) / (N : ℝ) - 2 * (d : ℝ) / (N : ℝ) = 198 * (d : ℝ) / (N : ℝ) := by
      ring
    have h1 : 198 * (d : ℝ) / (N : ℝ) < ‖η‖ ^ 2 - τ ^ 2 * (d : ℝ) := by linarith
    exact lt_of_lt_of_le h1 (le_abs_self _)
  have hconc := measureReal_norm_sq_sub_gt_le (k := d) (τ := τ)
    (c := 198 * (d : ℝ) / (N : ℝ)) (by positivity)
  have hle : 2 * (d : ℝ) * τ ^ 4 / (198 * (d : ℝ) / (N : ℝ)) ^ 2 ≤ 1 / 100 := by
    have hτ4 : τ ^ 4 ≤ (2 / (N : ℝ)) ^ 2 := by
      rw [show τ ^ 4 = (τ ^ 2) ^ 2 by ring, hτ_sq]
      exact pow_le_pow_left₀ hτ2_pos.le hτ2_hi 2
    have hd_r : (20000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd20000
    rw [div_le_iff₀ (by positivity)]
    have hmul : 2 * (d : ℝ) * τ ^ 4 ≤ 2 * (d : ℝ) * (2 / (N : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hτ4 (by positivity)
    have hden : (198 * (d : ℝ) / (N : ℝ)) ^ 2 = 39204 * (d : ℝ) ^ 2 / (N : ℝ) ^ 2 := by ring
    have hnum : 2 * (d : ℝ) * (2 / (N : ℝ)) ^ 2 = 8 * (d : ℝ) / (N : ℝ) ^ 2 := by ring
    rw [hden]
    have h1 : 2 * (d : ℝ) * τ ^ 4 ≤ 8 * (d : ℝ) / (N : ℝ) ^ 2 := by linarith
    have h2 : 8 * (d : ℝ) / (N : ℝ) ^ 2 ≤ 1 / 100 * (39204 * (d : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
      rw [show (1 / 100 : ℝ) * (39204 * (d : ℝ) ^ 2 / (N : ℝ) ^ 2) =
          (39204 * (d : ℝ) ^ 2 / 100) / (N : ℝ) ^ 2 by ring,
        div_le_div_iff₀ (pow_pos hN_pos 2) (pow_pos hN_pos 2)]
      have hd_sq : 8 * (d : ℝ) ≤ 39204 * (d : ℝ) ^ 2 / 100 := by nlinarith
      exact mul_le_mul_of_nonneg_right hd_sq (pow_pos hN_pos 2).le
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hconc.trans hle)

private lemma ce_P_good_ge {d N : ℕ} {K_up δ σ₀ : ℝ}
    {φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hGoodSet_meas : MeasurableSet (ceGoodSet d N K_up δ φ))
    (hprob_v : ∀ v : EuclideanSpace ℝ (Fin d),
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 (spikeCov v)).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) | (v, x) ∈ ceGoodSet d N K_up δ φ}) :
    1 - δ ≤
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
          (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))).real
        ((fun q : EuclideanSpace ℝ (Fin d) ×
            (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
            (σ₀ • q.1, ceX σ₀ q.1 q.2.1 q.2.2)) ⁻¹' ceGoodSet d N K_up δ φ) := by
  let ν_W := stdGaussian (EuclideanSpace ℝ (Fin d))
  let ν_g := stdGaussian (EuclideanSpace ℝ (Fin N))
  let ν_Z := Measure.pi (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
  let P_all := ν_W.prod (ν_g.prod ν_Z)
  let E_good := (fun q : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
      (σ₀ • q.1, ceX σ₀ q.1 q.2.1 q.2.2)) ⁻¹' ceGoodSet d N K_up δ φ
  have hX_all_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
      (σ₀ • q.1, ceX σ₀ q.1 q.2.1 q.2.2)) := by
    refine Measurable.prodMk (measurable_fst.const_smul σ₀) ?_
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hc : Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
        (q.2.1.ofLp i * σ₀) • q.1) :=
      ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
        (continuous_fst.comp continuous_snd)).mul continuous_const).smul continuous_fst
    exact hc.measurable.add ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hE_good_meas : MeasurableSet E_good := hX_all_meas hGoodSet_meas
  have hprod_apply : P_all E_good =
      ∫⁻ w : EuclideanSpace ℝ (Fin d),
        (ν_g.prod ν_Z) {r | (σ₀ • w, ceX σ₀ w r.1 r.2) ∈ ceGoodSet d N K_up δ φ} ∂ν_W := by
    rw [Measure.prod_apply hE_good_meas]
    rfl
  have hinner_ge : ∀ w : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (1 - δ) ≤
        (ν_g.prod ν_Z) {r | (σ₀ • w, ceX σ₀ w r.1 r.2) ∈ ceGoodSet d N K_up δ φ} := by
    intro w
    have hmap_w : Measure.map (fun r : EuclideanSpace ℝ (Fin N) ×
        (Fin N → EuclideanSpace ℝ (Fin d)) ↦ ceX σ₀ w r.1 r.2) (ν_g.prod ν_Z) =
        Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 (spikeCov (σ₀ • w)) :=
      map_pi_spikeCov (d := d) (N := N) σ₀ w
    have hmeas_w : Measurable (fun r : EuclideanSpace ℝ (Fin N) ×
        (Fin N → EuclideanSpace ℝ (Fin d)) ↦ ceX σ₀ w r.1 r.2) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      have hc : Continuous (fun r : EuclideanSpace ℝ (Fin N) ×
          (Fin N → EuclideanSpace ℝ (Fin d)) ↦ (r.1.ofLp i * σ₀) • w) :=
        ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst).mul
          continuous_const).smul continuous_const
      exact hc.measurable.add ((measurable_pi_apply i).comp measurable_snd)
    have hs_meas : MeasurableSet {x : Fin N → EuclideanSpace ℝ (Fin d) |
        (σ₀ • w, x) ∈ ceGoodSet d N K_up δ φ} :=
      (measurable_const.prodMk measurable_id) hGoodSet_meas
    have heq_pre : {r : EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d)) |
          (σ₀ • w, ceX σ₀ w r.1 r.2) ∈ ceGoodSet d N K_up δ φ} =
        (fun r ↦ ceX σ₀ w r.1 r.2) ⁻¹' {x | (σ₀ • w, x) ∈ ceGoodSet d N K_up δ φ} := rfl
    rw [heq_pre, ← Measure.map_apply hmeas_w hs_meas, hmap_w]
    have hprob := hprob_v (σ₀ • w)
    rw [measureReal_def] at hprob
    exact ENNReal.ofReal_le_of_le_toReal hprob
  have hge_lint : ENNReal.ofReal (1 - δ) ≤ P_all E_good := by
    rw [hprod_apply]
    calc ENNReal.ofReal (1 - δ)
        = ∫⁻ _w : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (1 - δ) ∂ν_W := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ w : EuclideanSpace ℝ (Fin d),
            (ν_g.prod ν_Z) {r | (σ₀ • w, ceX σ₀ w r.1 r.2) ∈ ceGoodSet d N K_up δ φ} ∂ν_W :=
          lintegral_mono hinner_ge
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P_all E_good)).mp hge_lint

private lemma ce_bad_eta_slice_le {d N : ℕ} {σ₀ : ℝ}
    (hσ₀_pos : 0 < σ₀) (hd20000 : 20000 ≤ d) (hN_pos_nat : 0 < N) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))).real
      {q : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) |
        q.2.1 ∈ ceEgSet N ∧ q.1 ∈ ceEwSet d ∧
          ¬ ‖ceEta σ₀ q.1 q.2.1 q.2.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)} ≤ 1 / 100 := by
  let ν_W := stdGaussian (EuclideanSpace ℝ (Fin d))
  let ν_g := stdGaussian (EuclideanSpace ℝ (Fin N))
  let ν_Z := Measure.pi (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
  let P_all := ν_W.prod (ν_g.prod ν_Z)
  let S3 : Set (EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)))) :=
    {q | q.1 ∈ ceEgSet N ∧ q.2.1 ∈ ceEwSet d ∧
      ¬ ‖ceEta σ₀ q.2.1 q.1 q.2.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}
  have hS3_meas : MeasurableSet S3 := by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin N) ×
        (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
        ‖ceEta σ₀ q.2.1 q.1 q.2.2‖ ^ 2) := by
      have hXm : Measurable (fun q : EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
          ceX σ₀ q.2.1 q.1 q.2.2) := measurable_pi_iff.mpr fun i ↦
        (((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst).mul
          continuous_const).smul (continuous_fst.comp continuous_snd)).measurable.add
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
      have hτm : Measurable (fun q : EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
          ceTau2 σ₀ q.1) := by
        have hgn : Continuous (fun g : EuclideanSpace ℝ (Fin N) ↦
            (σ₀ ^ (-2 : ℤ) + ‖g‖ ^ 2)⁻¹) :=
          (continuous_const.add (continuous_norm.pow 2)).inv₀ fun g ↦
            (add_pos_of_pos_of_nonneg (zpow_pos hσ₀_pos _) (sq_nonneg _)).ne'
        exact hgn.measurable.comp measurable_fst
      have hηm : Measurable (fun q : EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
          ceEta σ₀ q.2.1 q.1 q.2.2) :=
        ((measurable_fst.comp measurable_snd).const_smul σ₀).sub
          (hτm.smul (Finset.measurable_sum Finset.univ fun i _ ↦
            (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
              continuous_fst).measurable.smul ((measurable_pi_apply i).comp hXm)))
      exact (continuous_norm.pow 2).measurable.comp hηm
    have hSη : MeasurableSet {q : EuclideanSpace ℝ (Fin N) ×
        (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) |
        200 * (d : ℝ) / (N : ℝ) < ‖ceEta σ₀ q.2.1 q.1 q.2.2‖ ^ 2} :=
      measurableSet_lt measurable_const hm
    have heqS : S3 = (ceEgSet N ×ˢ (ceEwSet d ×ˢ Set.univ)) ∩
        {q | 200 * (d : ℝ) / (N : ℝ) < ‖ceEta σ₀ q.2.1 q.1 q.2.2‖ ^ 2} := by
      ext ⟨g, w, Z⟩; simp [S3, and_assoc]
    rw [heqS]
    exact ((measurableSet_ceEgSet N).prod
      ((measurableSet_ceEwSet d).prod MeasurableSet.univ)).inter hSη
  let φ_perm : EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) →
      EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
    fun q ↦ (q.2.1, (q.1, q.2.2))
  have hmp_perm : MeasurePreserving φ_perm (ν_g.prod (ν_W.prod ν_Z)) P_all := by
    have h1 := (measurePreserving_prodAssoc ν_g ν_W ν_Z).symm
    have h2 := (Measure.measurePreserving_swap (μ := ν_g) (ν := ν_W)).prod
      (MeasurePreserving.id ν_Z)
    have h3 := measurePreserving_prodAssoc ν_W ν_g ν_Z
    convert (h3.comp h2).comp h1
    ext ⟨g, w, Z⟩ <;> rfl
  have hS3_orig_meas : MeasurableSet {q : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) |
      q.2.1 ∈ ceEgSet N ∧ q.1 ∈ ceEwSet d ∧
        ¬ ‖ceEta σ₀ q.1 q.2.1 q.2.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)} := by
    have hperm_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
        (q.2.1, (q.1, q.2.2))) :=
      (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact hperm_meas hS3_meas
  have hpre3 : φ_perm ⁻¹' {q | q.2.1 ∈ ceEgSet N ∧ q.1 ∈ ceEwSet d ∧
      ¬ ‖ceEta σ₀ q.1 q.2.1 q.2.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)} = S3 := by
    ext ⟨g, w, Z⟩; simp [φ_perm, S3]
  rw [measureReal_def, ← hmp_perm.measure_preimage hS3_orig_meas.nullMeasurableSet, hpre3,
    Measure.prod_apply hS3_meas]
  have hinner3 : ∀ g : EuclideanSpace ℝ (Fin N),
      (ν_W.prod ν_Z) (Prod.mk g ⁻¹' S3) ≤ ENNReal.ofReal (1 / 100) := fun g ↦ by
    by_cases hg : g ∈ ceEgSet N
    · have hsub : Prod.mk g ⁻¹' S3 ⊆ {p : EuclideanSpace ℝ (Fin d) ×
          (Fin N → EuclideanSpace ℝ (Fin d)) |
          ‖ceEta σ₀ p.1 g p.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}ᶜ := fun p hp ↦ hp.2.2
      have hle := measure_mono (μ := ν_W.prod ν_Z) hsub
      have hbad := ce_eta_bad_of_g hσ₀_pos hd20000 hN_pos_nat g hg
      rw [measureReal_def] at hbad
      calc (ν_W.prod ν_Z) (Prod.mk g ⁻¹' S3)
          ≤ (ν_W.prod ν_Z) {p : EuclideanSpace ℝ (Fin d) ×
              (Fin N → EuclideanSpace ℝ (Fin d)) |
              ‖ceEta σ₀ p.1 g p.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}ᶜ := hle
        _ = ENNReal.ofReal (((ν_W.prod ν_Z) {p : EuclideanSpace ℝ (Fin d) ×
              (Fin N → EuclideanSpace ℝ (Fin d)) |
              ‖ceEta σ₀ p.1 g p.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}ᶜ).toReal) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (1 / 100) := ENNReal.ofReal_le_ofReal hbad
    · have hemp : Prod.mk g ⁻¹' S3 = ∅ := by
        ext p; simp [S3, hg]
      rw [hemp, measure_empty]
      exact bot_le
  have hle_tot : ∫⁻ g : EuclideanSpace ℝ (Fin N),
      (ν_W.prod ν_Z) (Prod.mk g ⁻¹' S3) ∂ν_g ≤ ENNReal.ofReal (1 / 100) := by
    calc ∫⁻ g : EuclideanSpace ℝ (Fin N), (ν_W.prod ν_Z) (Prod.mk g ⁻¹' S3) ∂ν_g
        ≤ ∫⁻ _g : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (1 / 100) ∂ν_g :=
          lintegral_mono hinner3
      _ = ENNReal.ofReal (1 / 100) := by rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle_tot

private lemma ce_exists_good_slice {d N : ℕ} {K_up δ σ₀ : ℝ}
    {φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hd20000 : 20000 ≤ d) (hN1000 : 1000 ≤ N) (hσ₀_pos : 0 < σ₀) (hδ_le_1000 : δ ≤ 1 / 1000)
    (hGoodSet_meas : MeasurableSet (ceGoodSet d N K_up δ φ))
    (hprob_v : ∀ v : EuclideanSpace ℝ (Fin d),
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 (spikeCov v)).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) | (v, x) ∈ ceGoodSet d N K_up δ φ}) :
    ∃ g ∈ ceEgSet N,
      (9 / 10 : ℝ) ≤
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).real
          ({p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) |
              (σ₀ • p.1, ceX σ₀ p.1 g p.2) ∈ ceGoodSet d N K_up δ φ} ∩
            ({p | p.1 ∈ ceEwSet d} ∩
              {p | ‖ceEta σ₀ p.1 g p.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)})) := by
  let ν_W := stdGaussian (EuclideanSpace ℝ (Fin d))
  let ν_g := stdGaussian (EuclideanSpace ℝ (Fin N))
  let ν_Z := Measure.pi (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
  let P_all := ν_W.prod (ν_g.prod ν_Z)
  let E_good : Set (EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d)))) :=
    (fun q ↦ (σ₀ • q.1, ceX σ₀ q.1 q.2.1 q.2.2)) ⁻¹' ceGoodSet d N K_up δ φ
  have hX_all_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
      (σ₀ • q.1, ceX σ₀ q.1 q.2.1 q.2.2)) := by
    refine Measurable.prodMk (measurable_fst.const_smul σ₀) ?_
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have hc : Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
        (q.2.1.ofLp i * σ₀) • q.1) :=
      ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
        (continuous_fst.comp continuous_snd)).mul continuous_const).smul continuous_fst
    exact hc.measurable.add ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hE_good_meas : MeasurableSet E_good := hX_all_meas hGoodSet_meas
  have hP_good : 1 - δ ≤ P_all.real E_good := ce_P_good_ge hGoodSet_meas hprob_v
  have hP_good_compl : P_all.real E_goodᶜ ≤ 1 / 1000 := by
    rw [probReal_compl_eq_one_sub hE_good_meas]
    linarith
  have hEg_bad : ν_g.real (ceEgSet N)ᶜ ≤ 1 / 100 := ce_Eg_bad_le hN1000
  have hEw_bad : ν_W.real (ceEwSet d)ᶜ ≤ 1 / 100 := ce_Ew_bad_le hd20000
  by_contra hnone
  push Not at hnone
  let BadAll : Set (EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d)))) :=
    E_goodᶜ ∪ {q | q.1 ∉ ceEwSet d} ∪ {q | q.2.1 ∉ ceEgSet N} ∪
      {q | q.2.1 ∈ ceEgSet N ∧ q.1 ∈ ceEwSet d ∧
        ¬ ‖ceEta σ₀ q.1 q.2.1 q.2.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}
  have hBad_le : P_all.real BadAll ≤ 1 / 1000 + 1 / 100 + 1 / 100 + 1 / 100 := by
    have h1 : P_all.real {q : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) | q.1 ∉ ceEwSet d} =
        ν_W.real (ceEwSet d)ᶜ := by
      rw [measureReal_def, measureReal_def]
      have heq : {q : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) | q.1 ∉ ceEwSet d} =
          (ceEwSet d)ᶜ ×ˢ Set.univ := by
        ext q; simp
      rw [heq, Measure.prod_prod, measure_univ, mul_one]
    have h2 : P_all.real {q : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) | q.2.1 ∉ ceEgSet N} =
        ν_g.real (ceEgSet N)ᶜ := by
      rw [measureReal_def, measureReal_def]
      have heq : {q : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) |
          q.2.1 ∉ ceEgSet N} = Set.univ ×ˢ ((ceEgSet N)ᶜ ×ˢ Set.univ) := by
        ext q; simp
      rw [heq, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
    have h3 : P_all.real {q : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) |
        q.2.1 ∈ ceEgSet N ∧ q.1 ∈ ceEwSet d ∧
          ¬ ‖ceEta σ₀ q.1 q.2.1 q.2.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)} ≤ 1 / 100 :=
      ce_bad_eta_slice_le hσ₀_pos hd20000 (by omega)
    have hbad_u : P_all.real BadAll ≤
        P_all.real E_goodᶜ +
          P_all.real {q | q.1 ∉ ceEwSet d} +
          P_all.real {q | q.2.1 ∉ ceEgSet N} +
          P_all.real {q | q.2.1 ∈ ceEgSet N ∧ q.1 ∈ ceEwSet d ∧
            ¬ ‖ceEta σ₀ q.1 q.2.1 q.2.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)} := by
      dsimp only [BadAll]
      have hu1 := measureReal_union_le (μ := P_all)
        (E_goodᶜ ∪ {q | q.1 ∉ ceEwSet d} ∪ {q | q.2.1 ∉ ceEgSet N})
        {q | q.2.1 ∈ ceEgSet N ∧ q.1 ∈ ceEwSet d ∧
          ¬ ‖ceEta σ₀ q.1 q.2.1 q.2.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}
      have hu2 := measureReal_union_le (μ := P_all)
        (E_goodᶜ ∪ {q | q.1 ∉ ceEwSet d}) {q | q.2.1 ∉ ceEgSet N}
      have hu3 := measureReal_union_le (μ := P_all) E_goodᶜ {q | q.1 ∉ ceEwSet d}
      linarith
    linarith
  let GoodAll_S : Set (EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)))) :=
    {q | q.1 ∈ ceEgSet N ∧
      (σ₀ • q.2.1, ceX σ₀ q.2.1 q.1 q.2.2) ∈ ceGoodSet d N K_up δ φ ∧
      q.2.1 ∈ ceEwSet d ∧ ‖ceEta σ₀ q.2.1 q.1 q.2.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}
  let φ_perm : EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) →
      EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
    fun q ↦ (q.2.1, (q.1, q.2.2))
  have hmp_perm : MeasurePreserving φ_perm (ν_g.prod (ν_W.prod ν_Z)) P_all := by
    have h1 := (measurePreserving_prodAssoc ν_g ν_W ν_Z).symm
    have h2 := (Measure.measurePreserving_swap (μ := ν_g) (ν := ν_W)).prod
      (MeasurePreserving.id ν_Z)
    have h3 := measurePreserving_prodAssoc ν_W ν_g ν_Z
    convert (h3.comp h2).comp h1
    ext ⟨g, w, Z⟩ <;> rfl
  have hGoodAll_S_meas : MeasurableSet GoodAll_S := by
    have h_good_meas : MeasurableSet {q : EuclideanSpace ℝ (Fin N) ×
        (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) |
        (σ₀ • q.2.1, ceX σ₀ q.2.1 q.1 q.2.2) ∈ ceGoodSet d N K_up δ φ} := by
      have hm : Measurable (fun q : EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
          (σ₀ • q.2.1, ceX σ₀ q.2.1 q.1 q.2.2)) := by
        refine Measurable.prodMk ((measurable_fst.comp measurable_snd).const_smul σ₀) ?_
        refine measurable_pi_iff.mpr fun i ↦ ?_
        have hc : Continuous (fun q : EuclideanSpace ℝ (Fin N) ×
            (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
            (q.1.ofLp i * σ₀) • q.2.1) :=
          ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst).mul
            continuous_const).smul (continuous_fst.comp continuous_snd)
        exact hc.measurable.add ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
      exact hm hGoodSet_meas
    have h_eta_meas : MeasurableSet {q : EuclideanSpace ℝ (Fin N) ×
        (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) |
        ‖ceEta σ₀ q.2.1 q.1 q.2.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)} := by
      have hm : Measurable (fun q : EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
          ‖ceEta σ₀ q.2.1 q.1 q.2.2‖ ^ 2) := by
        have hXm : Measurable (fun q : EuclideanSpace ℝ (Fin N) ×
            (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
            ceX σ₀ q.2.1 q.1 q.2.2) := measurable_pi_iff.mpr fun i ↦
          (((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst).mul
            continuous_const).smul (continuous_fst.comp continuous_snd)).measurable.add
            ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
        have hτm : Measurable (fun q : EuclideanSpace ℝ (Fin N) ×
            (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦ ceTau2 σ₀ q.1) := by
          have hgn : Continuous (fun g : EuclideanSpace ℝ (Fin N) ↦
              (σ₀ ^ (-2 : ℤ) + ‖g‖ ^ 2)⁻¹) :=
            (continuous_const.add (continuous_norm.pow 2)).inv₀ fun g ↦
              (add_pos_of_pos_of_nonneg (zpow_pos hσ₀_pos _) (sq_nonneg _)).ne'
          exact hgn.measurable.comp measurable_fst
        have hηm : Measurable (fun q : EuclideanSpace ℝ (Fin N) ×
            (EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
            ceEta σ₀ q.2.1 q.1 q.2.2) :=
          ((measurable_fst.comp measurable_snd).const_smul σ₀).sub
            (hτm.smul (Finset.measurable_sum Finset.univ fun i _ ↦
              (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
                continuous_fst).measurable.smul ((measurable_pi_apply i).comp hXm)))
        exact (continuous_norm.pow 2).measurable.comp hηm
      exact measurableSet_le hm measurable_const
    have heq : GoodAll_S = (ceEgSet N ×ˢ (ceEwSet d ×ˢ Set.univ)) ∩
        {q | (σ₀ • q.2.1, ceX σ₀ q.2.1 q.1 q.2.2) ∈ ceGoodSet d N K_up δ φ} ∩
        {q | ‖ceEta σ₀ q.2.1 q.1 q.2.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)} := by
      ext ⟨g, w, Z⟩
      simp only [GoodAll_S, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, Set.mem_ofPred_eq,
        and_true]
      tauto
    rw [heq]
    exact (((measurableSet_ceEgSet N).prod
      ((measurableSet_ceEwSet d).prod MeasurableSet.univ)).inter h_good_meas).inter h_eta_meas
  have hsub_compl : BadAllᶜ ⊆ φ_perm '' GoodAll_S := by
    intro ⟨w, g, Z⟩ h
    refine ⟨(g, (w, Z)), ?_, rfl⟩
    simp only [Set.mem_compl_iff, BadAll, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    rcases h with ⟨⟨⟨hg1, hw⟩, hg⟩, hη⟩
    have hη' : ‖ceEta σ₀ w g Z‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ) := by
      by_contra hnot
      exact hη ⟨hg, hw, hnot⟩
    exact ⟨hg, hg1, hw, hη'⟩
  have hGoodAll_le : P_all.real (φ_perm '' GoodAll_S) ≤ 9 / 10 := by
    have hpre : φ_perm ⁻¹' (φ_perm '' GoodAll_S) = GoodAll_S := by
      ext ⟨g, w, Z⟩
      simp only [Set.mem_preimage, Set.mem_image]
      refine ⟨fun ⟨⟨g', w', Z'⟩, h1, h2⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
      have h1' : w' = w := congr_arg Prod.fst h2
      have h2' : g' = g := congr_arg (Prod.fst ∘ Prod.snd) h2
      have h3' : Z' = Z := congr_arg (Prod.snd ∘ Prod.snd) h2
      subst h1'; subst h2'; subst h3'; exact h1
    have him_meas : MeasurableSet (φ_perm '' GoodAll_S) := by
      have him_eq : φ_perm '' GoodAll_S = (fun q : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin N) × (Fin N → EuclideanSpace ℝ (Fin d))) ↦
          (q.2.1, (q.1, q.2.2))) ⁻¹' GoodAll_S := by
        ext ⟨w, g, Z⟩; simp [φ_perm]
      rw [him_eq]
      exact ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) hGoodAll_S_meas
    rw [measureReal_def, ← hmp_perm.measure_preimage him_meas.nullMeasurableSet, hpre,
      Measure.prod_apply hGoodAll_S_meas]
    have hslice : ∀ g : EuclideanSpace ℝ (Fin N),
        (ν_W.prod ν_Z) (Prod.mk g ⁻¹' GoodAll_S) ≤ ENNReal.ofReal (9 / 10) := fun g ↦ by
      by_cases hg : g ∈ ceEgSet N
      · have heq : Prod.mk g ⁻¹' GoodAll_S =
            {p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) |
              (σ₀ • p.1, ceX σ₀ p.1 g p.2) ∈ ceGoodSet d N K_up δ φ} ∩
            ({p | p.1 ∈ ceEwSet d} ∩
              {p | ‖ceEta σ₀ p.1 g p.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}) := by
          ext p; simp [GoodAll_S, hg]
        rw [heq]
        have hlt := hnone g hg
        rw [measureReal_def] at hlt
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal hlt.le
      · have hemp : Prod.mk g ⁻¹' GoodAll_S = ∅ := by
          ext p; simp [GoodAll_S, hg]
        rw [hemp, measure_empty]
        exact bot_le
    have htot : ∫⁻ g : EuclideanSpace ℝ (Fin N),
        (ν_W.prod ν_Z) (Prod.mk g ⁻¹' GoodAll_S) ∂ν_g ≤ ENNReal.ofReal (9 / 10) := by
      calc ∫⁻ g : EuclideanSpace ℝ (Fin N), (ν_W.prod ν_Z) (Prod.mk g ⁻¹' GoodAll_S) ∂ν_g
          ≤ ∫⁻ _g : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (9 / 10) ∂ν_g :=
            lintegral_mono hslice
        _ = ENNReal.ofReal (9 / 10) := by rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) htot
  have hBadAll_compl_le : P_all.real BadAllᶜ ≤ 9 / 10 :=
    (measureReal_mono hsub_compl (measure_ne_top _ _)).trans hGoodAll_le
  have h1_le : (1 : ℝ) ≤ P_all.real BadAll + P_all.real BadAllᶜ := by
    rw [← probReal_univ (μ := P_all)]
    exact (measureReal_mono (fun x _ ↦ em (x ∈ BadAll)) (measure_ne_top _ _)).trans
      (measureReal_union_le BadAll BadAllᶜ)
  linarith

private lemma ce_exists_good_X {d N : ℕ} {K_up δ σ₀ : ℝ}
    {φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hd_pos_nat : 0 < d) (hN_pos_nat : 0 < N)
    (hKup_ge1 : 1 ≤ K_up) (hσ₀_pos : 0 < σ₀) (hσ₀_sq : σ₀ ^ 2 = (d : ℝ) ^ 3)
    (hd_N : 100000000 * K_up ^ 2 * (N : ℝ) ≤ (d : ℝ))
    (hGoodSet_meas : MeasurableSet (ceGoodSet d N K_up δ φ))
    (g : EuclideanSpace ℝ (Fin N))
    (hg_ge : (9 / 10 : ℝ) ≤
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).real
        ({p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) |
            (σ₀ • p.1, ceX σ₀ p.1 g p.2) ∈ ceGoodSet d N K_up δ φ} ∩
          ({p | p.1 ∈ ceEwSet d} ∩
            {p | ‖ceEta σ₀ p.1 g p.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}))) :
    ∃ X : Fin N → EuclideanSpace ℝ (Fin d),
      100 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤ ‖ceMHat σ₀ g X‖ ∧
      (8 / 10 : ℝ) ≤ ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (Real.sqrt (ceTau2 σ₀ g) • ·)).real
        {η | (ceMHat σ₀ g X + η, X) ∈ ceGoodSet d N K_up δ φ} := by
  let ν_W := stdGaussian (EuclideanSpace ℝ (Fin d))
  let ν_Z := Measure.pi (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
  set τ2 := ceTau2 σ₀ g
  set τ := Real.sqrt τ2
  obtain ⟨hind_Xη, hlaw_η⟩ := indepFun_X_eta_and_law_eta (d := d) hσ₀_pos g
  let X_g : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) := fun p ↦ ceX σ₀ p.1 g p.2
  let η_g : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun p ↦ ceEta σ₀ p.1 g p.2
  have hX_g_meas : Measurable X_g := measurable_pi_iff.mpr fun i ↦
    (measurable_fst.const_smul (g.ofLp i * σ₀)).add ((measurable_pi_apply i).comp measurable_snd)
  have hη_g_meas : Measurable η_g := (measurable_fst.const_smul σ₀).sub
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp hX_g_meas).const_smul (g.ofLp i)).const_smul τ2)
  have hmap_Xη := (indepFun_iff_map_prod_eq_prod_map_map hX_g_meas.aemeasurable
    hη_g_meas.aemeasurable).mp hind_Xη
  have hlaw_η' : (ν_W.prod ν_Z).map η_g = (stdGaussian (EuclideanSpace ℝ (Fin d))).map (τ • ·) := by
    dsimp only [η_g, ceEta, ceMHat, τ, τ2, ceTau2, ceX]
    exact hlaw_η
  rw [hlaw_η'] at hmap_Xη
  let μ_X := (ν_W.prod ν_Z).map X_g
  let γ_τ := (stdGaussian (EuclideanSpace ℝ (Fin d))).map (τ • ·)
  let Good_Xη : Set ((Fin N → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
    {q | 100 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤ ‖ceMHat σ₀ g q.1‖ ∧
      (ceMHat σ₀ g q.1 + q.2, q.1) ∈ ceGoodSet d N K_up δ φ}
  have hmHat_meas : Measurable (ceMHat σ₀ g) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i :
        Measurable fun X : Fin N → EuclideanSpace ℝ (Fin d) ↦ X i).const_smul
        (g.ofLp i)).const_smul τ2
  have hGood_Xη_meas : MeasurableSet Good_Xη :=
    (measurableSet_le measurable_const
      ((continuous_norm.measurable.comp hmHat_meas).comp measurable_fst)).inter
      ((((hmHat_meas.comp measurable_fst).add measurable_snd).prodMk measurable_fst) hGoodSet_meas)
  have hsub_Xη :
      ({p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) |
          (σ₀ • p.1, ceX σ₀ p.1 g p.2) ∈ ceGoodSet d N K_up δ φ} ∩
        ({p | p.1 ∈ ceEwSet d} ∩
          {p | ‖ceEta σ₀ p.1 g p.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)})) ⊆
        (fun p ↦ (X_g p, η_g p)) ⁻¹' Good_Xη := by
    intro ⟨w, Z⟩ ⟨hgood, hw, hη⟩
    simp only [Set.mem_preimage, Good_Xη, Set.mem_ofPred_eq]
    have heq_v : ceMHat σ₀ g (X_g (w, Z)) + η_g (w, Z) = σ₀ • w := by
      simp only [η_g, ceEta, X_g]; abel
    rw [heq_v]
    exact ⟨ce_mHat_lo_of_Ew_eta hd_pos_nat hN_pos_nat hKup_ge1 hσ₀_pos hσ₀_sq hd_N w g Z hw hη,
      hgood⟩
  have hXη_ge : (9 / 10 : ℝ) ≤ (μ_X.prod γ_τ).real Good_Xη := by
    rw [← hmap_Xη, measureReal_def, Measure.map_apply (hX_g_meas.prodMk hη_g_meas) hGood_Xη_meas,
      ← measureReal_def]
    exact hg_ge.trans (measureReal_mono hsub_Xη (measure_ne_top _ _))
  by_contra hnone
  push Not at hnone
  have hle : (μ_X.prod γ_τ) Good_Xη ≤ ENNReal.ofReal (8 / 10) := by
    rw [Measure.prod_apply hGood_Xη_meas]
    have hslice : ∀ X, γ_τ (Prod.mk X ⁻¹' Good_Xη) ≤ ENNReal.ofReal (8 / 10) := fun X ↦ by
      by_cases hm : 100 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤ ‖ceMHat σ₀ g X‖
      · have hlt := hnone X hm
        have heq : Prod.mk X ⁻¹' Good_Xη =
            {η | (ceMHat σ₀ g X + η, X) ∈ ceGoodSet d N K_up δ φ} := by
          ext η
          simp only [Set.mem_preimage, Good_Xη, Set.mem_ofPred_eq, hm, true_and]
        rw [heq]
        rw [measureReal_def] at hlt
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal hlt.le
      · have hemp : Prod.mk X ⁻¹' Good_Xη = ∅ := by
          ext η
          simp only [Set.mem_preimage, Good_Xη, Set.mem_ofPred_eq, hm, false_and,
            Set.mem_empty_iff_false]
        rw [hemp, measure_empty]
        exact bot_le
    calc ∫⁻ X, γ_τ (Prod.mk X ⁻¹' Good_Xη) ∂μ_X
        ≤ ∫⁻ _X, ENNReal.ofReal (8 / 10) ∂μ_X := lintegral_mono hslice
      _ = ENNReal.ofReal (8 / 10) := by rw [lintegral_const, measure_univ, mul_one]
  have hreal : (μ_X.prod γ_τ).real Good_Xη ≤ 8 / 10 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle
  linarith

private lemma ce_contradiction_of_slice {d N : ℕ} {K_up δ σ₀ : ℝ}
    {φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hd20000 : 20000 ≤ d) (hN1000 : 1000 ≤ N)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hKup_ge1 : 1 ≤ K_up)
    (hN_log : 10000 * K_up ^ 2 * Real.log (1 / δ) ≤ (N : ℝ))
    (hd_N : 100000000 * K_up ^ 2 * (N : ℝ) ≤ (d : ℝ))
    (hσ₀_pos : 0 < σ₀) (hσ₀_sq : σ₀ ^ 2 = (d : ℝ) ^ 3)
    (hGoodSet_meas : MeasurableSet (ceGoodSet d N K_up δ φ))
    (g : EuclideanSpace ℝ (Fin N)) (hg_mem : g ∈ ceEgSet N)
    (hg_ge : (9 / 10 : ℝ) ≤
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).real
        ({p : EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) |
            (σ₀ • p.1, ceX σ₀ p.1 g p.2) ∈ ceGoodSet d N K_up δ φ} ∩
          ({p | p.1 ∈ ceEwSet d} ∩
            {p | ‖ceEta σ₀ p.1 g p.2‖ ^ 2 ≤ 200 * (d : ℝ) / (N : ℝ)}))) :
    False := by
  have hd_pos_nat : 0 < d := by omega
  have hN_pos_nat : 0 < N := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  set τ2 := ceTau2 σ₀ g
  set τ := Real.sqrt τ2
  have hg_lo : (N : ℝ) / 2 ≤ ‖g‖ ^ 2 := by
    have hg_abs : |‖g‖ ^ 2 - (N : ℝ)| ≤ (N : ℝ) / 2 := hg_mem
    have := (abs_le.mp hg_abs).1; linarith
  have hg_hi : ‖g‖ ^ 2 ≤ 2 * (N : ℝ) := by
    have hg_abs : |‖g‖ ^ 2 - (N : ℝ)| ≤ (N : ℝ) / 2 := hg_mem
    have := (abs_le.mp hg_abs).2; linarith
  have hτ2_pos : 0 < τ2 :=
    inv_pos.mpr (add_pos_of_pos_of_nonneg (zpow_pos hσ₀_pos _) (sq_nonneg _))
  have hτ2_lo : 1 / (3 * (N : ℝ)) ≤ τ2 := by
    dsimp only [τ2, ceTau2]
    rw [← one_div, div_le_div_iff₀ (by positivity)
      (add_pos_of_pos_of_nonneg (zpow_pos hσ₀_pos _) (sq_nonneg _))]
    have hσinv : σ₀ ^ (-2 : ℤ) ≤ 1 := by
      rw [show σ₀ ^ (-2 : ℤ) = (σ₀ ^ 2)⁻¹ by norm_num, hσ₀_sq, inv_le_one_iff₀]
      right
      have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos_nat
      exact one_le_pow₀ hd_r
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos_nat
    nlinarith
  have hτ2_hi : τ2 ≤ 2 / (N : ℝ) := by
    dsimp only [τ2, ceTau2]
    rw [← one_div, div_le_div_iff₀ (by positivity) hN_pos]
    have : 0 ≤ σ₀ ^ (-2 : ℤ) := by positivity
    nlinarith
  have hτ_sq : τ ^ 2 = τ2 := Real.sq_sqrt hτ2_pos.le
  obtain ⟨X, hmHat_X, hγ_ge⟩ :=
    ce_exists_good_X hd_pos_nat hN_pos_nat hKup_ge1 hσ₀_pos hσ₀_sq hd_N hGoodSet_meas g hg_ge
  let γ_τ := (stdGaussian (EuclideanSpace ℝ (Fin d))).map (τ • ·)
  set mHat : EuclideanSpace ℝ (Fin d) := ceMHat σ₀ g X
  have hmHat_pos : 0 < ‖mHat‖ := by
    have : 0 < 100 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ)) := by positivity
    linarith
  set vHat : EuclideanSpace ℝ (Fin d) := ‖mHat‖⁻¹ • mHat
  have hvHat_norm : ‖vHat‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hmHat_pos.ne']
  set A : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (φ X δ + (φ X δ)ᵀ)
  have hA : A.IsHermitian := by
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, star_trivial, add_comm]
  have hquad_A : ∀ u : EuclideanSpace ℝ (Fin d), quadForm A u = quadForm (φ X δ) u := by
    intro u
    rw [quadForm_eq_dotProduct, quadForm_eq_dotProduct]
    have hT : u.ofLp ⬝ᵥ (φ X δ)ᵀ.mulVec u.ofLp = u.ofLp ⬝ᵥ (φ X δ).mulVec u.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    simp only [A, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul, hT]
    ring
  set B : ℝ := 1 + 2 * K_up * Real.sqrt ((d : ℝ) / (N : ℝ))
  set i₀ : Fin d := badEigIdx (by omega) hA B
  set e_min : EuclideanSpace ℝ (Fin d) := hA.eigenvectorBasis i₀
  have he_min_norm : ‖e_min‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i₀
  set w_min : EuclideanSpace ℝ (Fin d) := e_min - ⟪e_min, vHat⟫ • vHat
  have hw_min_norm : ‖w_min‖ ≤ 1 := by
    have hsq : ‖w_min‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w_min, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, he_min_norm, hvHat_norm, one_pow, mul_one,
        real_inner_comm vHat e_min]
      nlinarith [sq_nonneg ⟪e_min, vHat⟫]
    exact le_of_sq_le_sq (by simpa using hsq) zero_le_one
  have hw_min_inner : ∀ η : EuclideanSpace ℝ (Fin d),
      ⟪e_min, η - ⟪η, vHat⟫ • vHat⟫ = ⟪w_min, η⟫ := by
    intro η
    simp only [w_min, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_comm vHat η]
    ring
  set S_good : Set (EuclideanSpace ℝ (Fin d)) := {η | (mHat + η, X) ∈ ceGoodSet d N K_up δ φ}
  set S_norm : Set (EuclideanSpace ℝ (Fin d)) :=
    {η | |‖η‖ ^ 2 - τ ^ 2 * (d : ℝ)| ≤ (d : ℝ) / (10 * (N : ℝ))}
  set S_vHat : Set (EuclideanSpace ℝ (Fin d)) := {η | ⟪vHat, η⟫ ^ 2 ≤ 400 / (N : ℝ)}
  set S_emin : Set (EuclideanSpace ℝ (Fin d)) := {η | ⟪w_min, η⟫ ^ 2 ≤ 400 / (N : ℝ)}
  set S_z : Set (EuclideanSpace ℝ (Fin d)) :=
    {η | ⟪A.toEuclideanLin vHat, η - ⟪η, vHat⟫ • vHat⟫ ≤ 0}
  have hgood_bad : γ_τ.real S_goodᶜ ≤ 2 / 10 := by
    have hS_good_meas : MeasurableSet S_good :=
      ((measurable_const.add measurable_id).prodMk measurable_const) hGoodSet_meas
    rw [probReal_compl_eq_one_sub hS_good_meas]
    linarith
  have hnorm_bad : γ_τ.real S_normᶜ ≤ 4 / 100 := by
    have hsub : S_normᶜ ⊆ {η | (d : ℝ) / (10 * (N : ℝ)) < |‖η‖ ^ 2 - τ ^ 2 * (d : ℝ)|} :=
      fun η hη ↦ by simpa [S_norm] using hη
    have hconc := measureReal_norm_sq_sub_gt_le (k := d) (τ := τ)
      (c := (d : ℝ) / (10 * (N : ℝ))) (by positivity)
    have hle : 2 * (d : ℝ) * τ ^ 4 / ((d : ℝ) / (10 * (N : ℝ))) ^ 2 ≤ 4 / 100 := by
      have hτ4 : τ ^ 4 ≤ (2 / (N : ℝ)) ^ 2 := by
        rw [show τ ^ 4 = (τ ^ 2) ^ 2 by ring, hτ_sq]
        exact pow_le_pow_left₀ hτ2_pos.le hτ2_hi 2
      have hd_r : (20000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd20000
      have hnum : 2 * (d : ℝ) * τ ^ 4 ≤ 8 * (d : ℝ) / (N : ℝ) ^ 2 := by
        have h1 : 2 * (d : ℝ) * τ ^ 4 ≤ 2 * (d : ℝ) * (2 / (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hτ4 (by positivity)
        have h2 : 2 * (d : ℝ) * (2 / (N : ℝ)) ^ 2 = 8 * (d : ℝ) / (N : ℝ) ^ 2 := by ring
        linarith
      have hden : ((d : ℝ) / (10 * (N : ℝ))) ^ 2 = (d : ℝ) ^ 2 / (100 * (N : ℝ) ^ 2) := by ring
      rw [div_le_iff₀ (by positivity), hden]
      have h3 : 8 * (d : ℝ) / (N : ℝ) ^ 2 ≤
          4 / 100 * ((d : ℝ) ^ 2 / (100 * (N : ℝ) ^ 2)) := by
        rw [show (4 / 100 : ℝ) * ((d : ℝ) ^ 2 / (100 * (N : ℝ) ^ 2)) =
            (4 * (d : ℝ) ^ 2 / 10000) / (N : ℝ) ^ 2 by ring,
          div_le_div_iff₀ (pow_pos hN_pos 2) (pow_pos hN_pos 2)]
        have hd_sq : 8 * (d : ℝ) ≤ 4 * (d : ℝ) ^ 2 / 10000 := by nlinarith
        exact mul_le_mul_of_nonneg_right hd_sq (pow_pos hN_pos 2).le
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hconc.trans hle)
  have hvHat_bad : γ_τ.real S_vHatᶜ ≤ 1 / 100 := by
    have hsub : S_vHatᶜ ⊆ {η | 400 / (N : ℝ) < ⟪vHat, η⟫ ^ 2} :=
      fun η hη ↦ by simpa [S_vHat] using hη
    have hconc := measureReal_inner_sq_gt_le (k := d) (τ := τ) (c := 400 / (N : ℝ))
      (by positivity) hvHat_norm.le
    have hle : τ ^ 2 / (400 / (N : ℝ)) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity), hτ_sq]
      have h4 : 2 / (N : ℝ) ≤ 1 / 100 * (400 / (N : ℝ)) := by
        have : 1 / 100 * (400 / (N : ℝ)) - 2 / (N : ℝ) = 2 / (N : ℝ) := by ring
        linarith [div_pos (by norm_num : (0 : ℝ) < 2) hN_pos]
      exact hτ2_hi.trans h4
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hconc.trans hle)
  have hemin_bad : γ_τ.real S_eminᶜ ≤ 1 / 100 := by
    have hsub : S_eminᶜ ⊆ {η | 400 / (N : ℝ) < ⟪w_min, η⟫ ^ 2} :=
      fun η hη ↦ by simpa [S_emin] using hη
    have hconc := measureReal_inner_sq_gt_le (k := d) (τ := τ) (c := 400 / (N : ℝ))
      (by positivity) hw_min_norm
    have hle : τ ^ 2 / (400 / (N : ℝ)) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity), hτ_sq]
      have h4 : 2 / (N : ℝ) ≤ 1 / 100 * (400 / (N : ℝ)) := by
        have : 1 / 100 * (400 / (N : ℝ)) - 2 / (N : ℝ) = 2 / (N : ℝ) := by ring
        linarith [div_pos (by norm_num : (0 : ℝ) < 2) hN_pos]
      exact hτ2_hi.trans h4
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hconc.trans hle)
  have hz_bad : γ_τ.real S_zᶜ ≤ 1 / 2 := by
    have hz_half := measureReal_inner_perp_le_zero_ge_half (d := d) (τ := τ)
      vHat (A.toEuclideanLin vHat) hvHat_norm
    have hS_z_meas : MeasurableSet S_z := by
      have hsub : Continuous (fun η : EuclideanSpace ℝ (Fin d) ↦ η - ⟪η, vHat⟫ • vHat) :=
        continuous_id.sub
          ((continuous_id.inner (𝕜 := ℝ) continuous_const).smul continuous_const)
      have hcont : Continuous (fun η : EuclideanSpace ℝ (Fin d) ↦
          ⟪A.toEuclideanLin vHat, η - ⟪η, vHat⟫ • vHat⟫) :=
        continuous_const.inner (𝕜 := ℝ) hsub
      exact measurableSet_le hcont.measurable measurable_const
    rw [probReal_compl_eq_one_sub hS_z_meas]
    linarith
  have hex_η : ∃ η : EuclideanSpace ℝ (Fin d),
      η ∈ S_good ∧ η ∈ S_norm ∧ η ∈ S_vHat ∧ η ∈ S_emin ∧ η ∈ S_z := by
    by_contra hnone
    have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆
        S_goodᶜ ∪ S_normᶜ ∪ S_vHatᶜ ∪ S_eminᶜ ∪ S_zᶜ := by
      intro η _
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact hnone ⟨η, hnot.1.1.1.1, hnot.1.1.1.2, hnot.1.1.2, hnot.1.2, hnot.2⟩
    have h1 : (1 : ℝ) ≤ γ_τ.real (S_goodᶜ ∪ S_normᶜ ∪ S_vHatᶜ ∪ S_eminᶜ ∪ S_zᶜ) := by
      rw [← probReal_univ (μ := γ_τ)]
      exact measureReal_mono huniv (measure_ne_top _ _)
    have hu1 := measureReal_union_le (μ := γ_τ) (S_goodᶜ ∪ S_normᶜ ∪ S_vHatᶜ ∪ S_eminᶜ) S_zᶜ
    have hu2 := measureReal_union_le (μ := γ_τ) (S_goodᶜ ∪ S_normᶜ ∪ S_vHatᶜ) S_eminᶜ
    have hu3 := measureReal_union_le (μ := γ_τ) (S_goodᶜ ∪ S_normᶜ) S_vHatᶜ
    have hu4 := measureReal_union_le (μ := γ_τ) S_goodᶜ S_normᶜ
    linarith
  obtain ⟨η, hη_good, hη_norm, hη_vHat, hη_emin, hη_z⟩ := hex_η
  have hη_vHat_sq : ⟪η, vHat⟫ ^ 2 ≤ 400 / (N : ℝ) := by
    rw [real_inner_comm]
    exact hη_vHat
  have hη_par : |⟪η, vHat⟫| ≤ ‖mHat‖ / 2 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos_nat
    have hsq : |⟪η, vHat⟫| ^ 2 ≤ (‖mHat‖ / 2) ^ 2 := by
      rw [sq_abs]
      have hd_r : (20000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd20000
      have hm_sq : 10000 * ((d : ℝ) / (N : ℝ)) ≤ ‖mHat‖ ^ 2 := by
        have h100 : 100 * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤ ‖mHat‖ := by
          have := mul_le_mul_of_nonneg_left hKup_ge1
            (by positivity : 0 ≤ 100 * Real.sqrt ((d : ℝ) / (N : ℝ)))
          linarith
        have h1 : (100 * Real.sqrt ((d : ℝ) / (N : ℝ))) ^ 2 ≤ ‖mHat‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) h100 2
        rw [mul_pow, Real.sq_sqrt (div_nonneg hd_pos.le hN_pos.le)] at h1
        linarith
      have h400 : 400 / (N : ℝ) ≤ 2500 * ((d : ℝ) / (N : ℝ)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hN_pos hN_pos]
        have h400_le : (400 : ℝ) ≤ 2500 * (d : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right h400_le hN_pos.le
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hperp_sq_eq : ‖η - ⟪η, vHat⟫ • vHat‖ ^ 2 = ‖η‖ ^ 2 - ⟪η, vHat⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, hvHat_norm, one_pow, mul_one, real_inner_comm vHat η]
    ring
  have hη_norm_lo : τ ^ 2 * (d : ℝ) - (d : ℝ) / (10 * (N : ℝ)) ≤ ‖η‖ ^ 2 := by
    have h_abs : |‖η‖ ^ 2 - τ ^ 2 * (d : ℝ)| ≤ (d : ℝ) / (10 * (N : ℝ)) := hη_norm
    have := (abs_le.mp h_abs).1; linarith
  have hη_norm_hi : ‖η‖ ^ 2 ≤ τ ^ 2 * (d : ℝ) + (d : ℝ) / (10 * (N : ℝ)) := by
    have h_abs : |‖η‖ ^ 2 - τ ^ 2 * (d : ℝ)| ≤ (d : ℝ) / (10 * (N : ℝ)) := hη_norm
    have := (abs_le.mp h_abs).2; linarith
  have hτd_lo : (d : ℝ) / (3 * (N : ℝ)) ≤ τ ^ 2 * (d : ℝ) := by
    rw [hτ_sq]
    calc (d : ℝ) / (3 * (N : ℝ)) = (1 / (3 * (N : ℝ))) * (d : ℝ) := by ring
      _ ≤ τ2 * (d : ℝ) := mul_le_mul_of_nonneg_right hτ2_lo hd_pos.le
  have hτd_hi : τ ^ 2 * (d : ℝ) ≤ 2 * (d : ℝ) / (N : ℝ) := by
    rw [hτ_sq]
    calc τ2 * (d : ℝ) ≤ (2 / (N : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_right hτ2_hi hd_pos.le
      _ = 2 * (d : ℝ) / (N : ℝ) := by ring
  have hη_perp_lo : (d : ℝ) / (6 * (N : ℝ)) ≤ ‖η - ⟪η, vHat⟫ • vHat‖ ^ 2 := by
    have hd_r : (20000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd20000
    have h400 : 400 / (N : ℝ) ≤ (d : ℝ) / (50 * (N : ℝ)) := by
      rw [div_le_div_iff₀ hN_pos (by positivity)]
      have h20000 : (400 : ℝ) * 50 ≤ (d : ℝ) := by linarith
      calc (400 : ℝ) * (50 * (N : ℝ)) = (400 * 50) * (N : ℝ) := by ring
        _ ≤ (d : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right h20000 hN_pos.le
    rw [hperp_sq_eq]
    have hcomb : (d : ℝ) / (3 * (N : ℝ)) - (d : ℝ) / (10 * (N : ℝ)) - (d : ℝ) / (50 * (N : ℝ)) =
        (32 / 150 : ℝ) * ((d : ℝ) / (N : ℝ)) := by ring
    have h6 : (d : ℝ) / (6 * (N : ℝ)) ≤ (32 / 150 : ℝ) * ((d : ℝ) / (N : ℝ)) := by
      rw [show (d : ℝ) / (6 * (N : ℝ)) = (1 / 6 : ℝ) * ((d : ℝ) / (N : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hη_perp_hi : ‖η - ⟪η, vHat⟫ • vHat‖ ^ 2 ≤ 4 * (d : ℝ) / (N : ℝ) := by
    rw [hperp_sq_eq]
    have h1 : 0 ≤ (d : ℝ) / (N : ℝ) := by positivity
    have h2 : 0 ≤ ⟪η, vHat⟫ ^ 2 := sq_nonneg _
    have hsum : 2 * (d : ℝ) / (N : ℝ) + (d : ℝ) / (10 * (N : ℝ)) ≤ 4 * (d : ℝ) / (N : ℝ) := by
      have : 4 * (d : ℝ) / (N : ℝ) - (2 * (d : ℝ) / (N : ℝ) + (d : ℝ) / (10 * (N : ℝ))) =
          (19 / 10 : ℝ) * ((d : ℝ) / (N : ℝ)) := by ring
      linarith
    linarith
  have hη_emin' : ⟪e_min, η - ⟪η, vHat⟫ • vHat⟫ ^ 2 ≤ 400 / (N : ℝ) := by
    rw [hw_min_inner]
    exact hη_emin
  have hGood_A : ∀ u ∈ unitSphere d,
      |quadForm A u - (⟪u, mHat + η⟫ ^ 2 + 1)| ≤ goodRhsSimple d N K_up δ (mHat + η) u := by
    intro u hu
    have hsub : quadForm (φ X δ - spikeCov (mHat + η)) u =
        quadForm A u - (⟪u, mHat + η⟫ ^ 2 + 1) := by
      rw [quadForm_eq_dotProduct, Matrix.sub_mulVec, dotProduct_sub, ← quadForm_eq_dotProduct,
        ← quadForm_eq_dotProduct, hquad_A, quadForm_spikeCov, mem_unitSphere_iff.mp hu, one_pow]
    rw [← hsub]
    exact hη_good u hu
  exact spikeCov_det_contradiction (by omega : 100 ≤ d) (by omega : 1 ≤ N) hδ0 hδ1 hKup_ge1
    hN_log hd_N hA hmHat_X hη_par hη_perp_lo hη_perp_hi hη_z hη_emin' hGood_A

/-! ### Literal-Statement Counterexamples to Theorem `thm:main_result` -/

/-- Counterexample showing that Theorem `thm:main_result` (`main.tex:212-222`) fails
without the tail-eigenvalue-ratio sample-size condition from Remark `remark_N_large`
(`main.tex:613-630`), even when `N ≥ C_N max(1, log(1/δ))` holds for an arbitrary prescribed
`C_N ≥ 0` and even over centred multivariate Gaussian measures (`SatisfiesBasicAssumption`) and
all measurable (not necessarily PSD) matrix-valued estimators `φ`. -/
theorem counterexample_literal_main_result_no_remark_N_large
    {κ_E κ_up C_N : ℝ} (hκE : 0 < κ_E) (hκup : 0 < κ_up) (hCN : 0 ≤ C_N) :
    ∃ (d N : ℕ) (δ : ℝ), 0 < d ∧ 0 < N ∧ 0 < δ ∧ δ < 1 ∧
      C_N * max 1 (Real.log (1 / δ)) ≤ (N : ℝ) ∧
      ∀ (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ),
        Measurable (fun x ↦ φ x δ) →
        ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
          SatisfiesBasicAssumption μ ((3 : ℝ) ^ (1 / 4 : ℝ)) ∧
          (Measure.pi fun _ : Fin N ↦ μ).real
            {x : Fin N → EuclideanSpace ℝ (Fin d) |
              ∀ u ∈ unitSphere d,
                |quadForm (φ x δ - TauCeti.covMatrix μ) u| ≤
                  κ_up * (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                    max (marginalStd μ u)
                      (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ)
                        (max 1 (Nat.ceil (κ_E * Real.log (1 / δ)))))) *
                    Real.sqrt ((∑ i : Fin d,
                      if (κ_E / 2) * Real.log (1 / δ) ≤ (i.1 + 1 : ℝ) then
                        orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1) else 0) / (N : ℝ)))} <
            1 - δ := by
  have _ := hCN
  set K_up : ℝ := max κ_up 1
  have hKup_ge1 : 1 ≤ K_up := le_max_right _ _
  have hκ_le_K : κ_up ≤ K_up := le_max_left _ _
  set δ : ℝ := min (1 / 1000 : ℝ) (Real.exp (-(4 / κ_E)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ_le_1000 : δ ≤ 1 / 1000 := min_le_left _ _
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ_le_1000 (by norm_num)
  have hlog_ge4 : 4 / κ_E ≤ Real.log (1 / δ) := by
    have hle : δ ≤ Real.exp (-(4 / κ_E)) := min_le_right _ _
    have hinv : Real.exp (4 / κ_E) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      calc Real.exp (4 / κ_E) * δ ≤ Real.exp (4 / κ_E) * Real.exp (-(4 / κ_E)) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    calc 4 / κ_E = Real.log (Real.exp (4 / κ_E)) := (Real.log_exp _).symm
      _ ≤ Real.log (1 / δ) := Real.log_le_log (Real.exp_pos _) hinv
  have hlog_ge1 : 1 ≤ Real.log (1 / δ) := by
    have hinv : Real.exp 1 ≤ 1 / δ := by
      have hexp : Real.exp 1 ≤ 1000 :=
        lt_trans Real.exp_one_lt_d9 (by norm_num) |>.le
      rw [le_div_iff₀ hδ0]
      nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / δ) := Real.log_le_log (Real.exp_pos 1) hinv
  have hmax_log : max 1 (Real.log (1 / δ)) = Real.log (1 / δ) := max_eq_right hlog_ge1
  set N : ℕ := max 1000 (Nat.ceil (max (C_N * Real.log (1 / δ))
    (10000 * K_up ^ 2 * Real.log (1 / δ))))
  have hN1000 : 1000 ≤ N := le_max_left _ _
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hN_CN : C_N * max 1 (Real.log (1 / δ)) ≤ (N : ℝ) := by
    rw [hmax_log]
    exact (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1000 _))
  have hN_log : 10000 * K_up ^ 2 * Real.log (1 / δ) ≤ (N : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1000 _))
  set k_ceil : ℕ := max 1 (Nat.ceil (κ_E * Real.log (1 / δ)))
  set d : ℕ := max 20000 (max (k_ceil + 2) (Nat.ceil (100000000 * K_up ^ 2 * (N : ℝ))))
  have hd20000 : 20000 ≤ d := le_max_left _ _
  have hd_pos_nat : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
  have hd_N : 100000000 * K_up ^ 2 * (N : ℝ) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 20000 _))
  have hk_ceil_ge2 : 2 ≤ k_ceil := by
    have h4 : 4 ≤ κ_E * Real.log (1 / δ) := by
      rw [← div_le_iff₀' hκE]; exact hlog_ge4
    have h2 : 2 ≤ Nat.ceil (κ_E * Real.log (1 / δ)) := by
      have hceil : (2 : ℝ) ≤ (Nat.ceil (κ_E * Real.log (1 / δ)) : ℝ) :=
        le_trans (by norm_num) (h4.trans (Nat.le_ceil _))
      exact_mod_cast hceil
    exact le_trans h2 (le_max_right 1 _)
  have hk_ceil_le_d : k_ceil ≤ d := by
    have h1 : k_ceil ≤ k_ceil + 2 := by omega
    exact h1.trans ((le_max_left _ _).trans (le_max_right 20000 _))
  have hlog_half : 2 ≤ (κ_E / 2) * Real.log (1 / δ) := by
    rw [← div_le_iff₀' (by positivity : 0 < κ_E / 2)]
    linarith
  refine ⟨d, N, δ, hd_pos_nat, hN_pos_nat, hδ0, hδ1, hN_CN, fun φ hφ_meas ↦ ?_⟩
  by_contra hall
  push Not at hall
  set M : ℝ := (d : ℝ) ^ 4
  have hM_pos : 0 < M := by positivity
  set σ₀ : ℝ := Real.sqrt (M / (d : ℝ))
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr (div_pos hM_pos hd_pos)
  have hσ₀_sq : σ₀ ^ 2 = (d : ℝ) ^ 3 := by
    rw [Real.sq_sqrt (div_nonneg hM_pos.le hd_pos.le)]
    dsimp only [M]
    field_simp [hd_pos.ne']
  have hGoodSimple_of_bound : ∀ (v : EuclideanSpace ℝ (Fin d))
      (x : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ u ∈ unitSphere d,
        |quadForm (φ x δ - spikeCov v) u| ≤
          κ_up * (marginalVar (multivariateGaussian 0 (spikeCov v)) u *
              Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
            max (marginalStd (multivariateGaussian 0 (spikeCov v)) u)
              (Real.sqrt (orderedEigenvalue (spikeCov v) k_ceil)) *
            Real.sqrt ((∑ i : Fin d,
              if (κ_E / 2) * Real.log (1 / δ) ≤ (i.1 + 1 : ℝ) then
                orderedEigenvalue (spikeCov v) (i.1 + 1) else 0) / (N : ℝ)))) →
      (v, x) ∈ ceGoodSet d N K_up δ φ := by
    intro v x hx u hu
    have hS_posDef := spikeCov_posDef v
    have hS_psd := hS_posDef.posSemidef
    have hBasic := satisfiesBasicAssumption_multivariateGaussian hS_posDef
    have hcov : TauCeti.covMatrix (multivariateGaussian 0 (spikeCov v)) = spikeCov v :=
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_psd
    have hmem2 : MemLp id 2 (multivariateGaussian 0 (spikeCov v)) := hBasic.1.memLp_two
    have hmean : ∫ y, y ∂(multivariateGaussian 0 (spikeCov v)) = 0 := hBasic.1.2.2.1
    have hvar_eq : marginalVar (multivariateGaussian 0 (spikeCov v)) u = ⟪u, v⟫ ^ 2 + 1 := by
      rw [marginalVar_eq_quadForm_covMatrix hmem2 hmean u, hcov, quadForm_spikeCov,
        mem_unitSphere_iff.mp hu, one_pow]
    have hstd_eq : marginalStd (multivariateGaussian 0 (spikeCov v)) u =
        Real.sqrt (⟪u, v⟫ ^ 2 + 1) := by
      rw [marginalStd_def, hvar_eq]
    have hlam_eq : orderedEigenvalue (spikeCov v) k_ceil = 1 :=
      orderedEigenvalue_spikeCov_eq_one v hk_ceil_ge2 hk_ceil_le_d
    have hmax_std : max (marginalStd (multivariateGaussian 0 (spikeCov v)) u)
        (Real.sqrt (orderedEigenvalue (spikeCov v) k_ceil)) =
        Real.sqrt (⟪u, v⟫ ^ 2 + 1) := by
      rw [hstd_eq, hlam_eq, Real.sqrt_one]
      exact max_eq_left (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ⟪u, v⟫]))
    have htail_le : (∑ i : Fin d,
        if (κ_E / 2) * Real.log (1 / δ) ≤ (i.1 + 1 : ℝ) then
          orderedEigenvalue (spikeCov v) (i.1 + 1) else 0) ≤ (d : ℝ) := by
      calc (∑ i : Fin d, if (κ_E / 2) * Real.log (1 / δ) ≤ (i.1 + 1 : ℝ) then
              orderedEigenvalue (spikeCov v) (i.1 + 1) else 0)
          ≤ ∑ _i : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs with hi
            · have hi2 : 2 ≤ i.1 + 1 := by
                have h2 : (2 : ℝ) ≤ (i.1 + 1 : ℝ) := hlog_half.trans hi
                exact_mod_cast h2
              rw [orderedEigenvalue_spikeCov_eq_one v hi2 (by omega)]
            · exact zero_le_one
        _ = (d : ℝ) := by simp
    have hxu := hx u hu
    rw [hvar_eq, hmax_std] at hxu
    have hsqrt_tail : Real.sqrt ((∑ i : Fin d,
        if (κ_E / 2) * Real.log (1 / δ) ≤ (i.1 + 1 : ℝ) then
          orderedEigenvalue (spikeCov v) (i.1 + 1) else 0) / (N : ℝ)) ≤
        Real.sqrt ((d : ℝ) / (N : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right htail_le hN_pos.le)
    have hterm_nn : 0 ≤ (⟪u, v⟫ ^ 2 + 1) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
        Real.sqrt (⟪u, v⟫ ^ 2 + 1) * Real.sqrt ((d : ℝ) / (N : ℝ)) := by positivity
    calc |quadForm (φ x δ - spikeCov v) u|
        ≤ κ_up * ((⟪u, v⟫ ^ 2 + 1) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
            Real.sqrt (⟪u, v⟫ ^ 2 + 1) * Real.sqrt ((d : ℝ) / (N : ℝ))) := by
          refine hxu.trans (mul_le_mul_of_nonneg_left ?_ hκup.le)
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_tail (Real.sqrt_nonneg _))
      _ ≤ goodRhsSimple d N K_up δ v u := by
          rw [goodRhsSimple_eq]
          exact mul_le_mul_of_nonneg_right hκ_le_K hterm_nn
  have hprob_v : ∀ v : EuclideanSpace ℝ (Fin d),
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 (spikeCov v)).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) | (v, x) ∈ ceGoodSet d N K_up δ φ} := by
    intro v
    have hS_posDef := spikeCov_posDef v
    have hBasic := satisfiesBasicAssumption_multivariateGaussian hS_posDef
    have hcov : TauCeti.covMatrix (multivariateGaussian 0 (spikeCov v)) = spikeCov v :=
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_posDef.posSemidef
    have h1 := hall (multivariateGaussian 0 (spikeCov v)) hBasic
    rw [hcov] at h1
    exact h1.trans (measureReal_mono (fun x hx ↦ hGoodSimple_of_bound v x hx) (measure_ne_top _ _))
  have hGoodSet_meas := measurableSet_ceGoodSet (d := d) (N := N) (K_up := K_up) (δ := δ) hφ_meas
  obtain ⟨g, hg_mem, hg_ge⟩ :=
    ce_exists_good_slice hd20000 hN1000 hσ₀_pos hδ_le_1000 hGoodSet_meas hprob_v
  exact ce_contradiction_of_slice hd20000 hN1000 hδ0 hδ1 hKup_ge1 hN_log hd_N hσ₀_pos hσ₀_sq
    hGoodSet_meas g hg_mem hg_ge

/-- Corollary of `counterexample_literal_main_result_no_remark_N_large` matching the exact
floor-index and `tailEigenSum` RHS shape of `main_result` (`main.tex:212-222`): even when
`N ≥ C_N max(1, log(1/δ))`, Theorem `thm:main_result` fails without the Remark `remark_N_large`
tail-eigenvalue-ratio condition. -/
theorem counterexample_literal_main_result_floor
    {κ_E κ_up C_N : ℝ} (hκE : 0 < κ_E) (hκup : 0 < κ_up) (hCN : 0 ≤ C_N) :
    ∃ (d N : ℕ) (δ : ℝ), 0 < d ∧ 0 < N ∧ 0 < δ ∧ δ < 1 ∧
      C_N * max 1 (Real.log (1 / δ)) ≤ (N : ℝ) ∧
      ∀ (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ),
        Measurable (fun x ↦ φ x δ) →
        ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
          SatisfiesBasicAssumption μ ((3 : ℝ) ^ (1 / 4 : ℝ)) ∧
          (Measure.pi fun _ : Fin N ↦ μ).real
            {x : Fin N → EuclideanSpace ℝ (Fin d) |
              ∀ u ∈ unitSphere d,
                |quadForm (φ x δ - TauCeti.covMatrix μ) u| ≤
                  κ_up * (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                    max (marginalStd μ u)
                      (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ)
                        (max 1 (Nat.floor (κ_E * Real.log (1 / δ)))))) *
                    Real.sqrt (tailEigenSum (TauCeti.covMatrix μ)
                      ((max 1 (Nat.floor (κ_E * Real.log (1 / δ))) + 1) / 2) / (N : ℝ)))} <
            1 - δ := by
  have hκE2 : 0 < κ_E / 2 := by positivity
  obtain ⟨d, N, δ, hd, hN, hδ0, hδ1, hNCN, hex⟩ :=
    counterexample_literal_main_result_no_remark_N_large hκE2 hκup hCN
  refine ⟨d, N, δ, hd, hN, hδ0, hδ1, hNCN, fun φ hφ ↦ ?_⟩
  obtain ⟨μ, hBasic, hlt⟩ := hex φ hφ
  have : IsProbabilityMeasure μ := hBasic.1.1
  refine ⟨μ, hBasic, lt_of_le_of_lt (measureReal_mono ?_ (measure_ne_top _ _)) hlt⟩
  intro x hx u hu
  have hS_psd : (TauCeti.covMatrix μ).PosSemidef := hBasic.2.2.2.posSemidef
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  set y : ℝ := κ_E * Real.log (1 / δ)
  have hy_nn : 0 ≤ y := mul_nonneg hκE.le hlog_nn
  set r_floor : ℕ := max 1 (Nat.floor y)
  set k_ceil : ℕ := max 1 (Nat.ceil ((κ_E / 2) * Real.log (1 / δ)))
  have hceil_le_floor : k_ceil ≤ r_floor := by
    by_cases hy2 : y ≤ 2
    · have h1 : Nat.ceil ((κ_E / 2) * Real.log (1 / δ)) ≤ 1 := by
        refine Nat.ceil_le.mpr ?_
        have : (κ_E / 2) * Real.log (1 / δ) = y / 2 := by dsimp only [y]; ring
        linarith
      have h2 : k_ceil ≤ 1 := max_le le_rfl h1
      exact h2.trans (le_max_left 1 _)
    · push Not at hy2
      have hlt_c : (κ_E / 2) * Real.log (1 / δ) ≤ y - 1 := by
        have : (κ_E / 2) * Real.log (1 / δ) = y / 2 := by dsimp only [y]; ring
        linarith
      have hceil_lt : (Nat.ceil ((κ_E / 2) * Real.log (1 / δ)) : ℝ) < (Nat.floor y : ℝ) + 1 := by
        have hc1 : (Nat.ceil ((κ_E / 2) * Real.log (1 / δ)) : ℝ) <
            (κ_E / 2) * Real.log (1 / δ) + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg hκE2.le hlog_nn)
        have hf1 : y - 1 < (Nat.floor y : ℝ) := Nat.sub_one_lt_floor y
        linarith
      have hc_le_f : Nat.ceil ((κ_E / 2) * Real.log (1 / δ)) ≤ Nat.floor y := by
        have : Nat.ceil ((κ_E / 2) * Real.log (1 / δ)) < Nat.floor y + 1 := by
          exact_mod_cast hceil_lt
        omega
      exact max_le (le_max_left 1 _) (hc_le_f.trans (le_max_right 1 _))
  have heig_le : orderedEigenvalue (TauCeti.covMatrix μ) r_floor ≤
      orderedEigenvalue (TauCeti.covMatrix μ) k_ceil :=
    orderedEigenvalue_antitone hS_psd (le_max_left 1 _) hceil_le_floor
  have htail_le : tailEigenSum (TauCeti.covMatrix μ) ((r_floor + 1) / 2) ≤
      ∑ i : Fin d,
        if ((κ_E / 2) / 2) * Real.log (1 / δ) ≤ (i.1 + 1 : ℝ) then
          orderedEigenvalue (TauCeti.covMatrix μ) (i.1 + 1) else 0 := by
    rw [tailEigenSum_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      have hk_eq : ((κ_E / 2) / 2) * Real.log (1 / δ) = y / 4 := by dsimp only [y]; ring
      rw [hk_eq]
      have hdiv2 : r_floor ≤ 2 * ((r_floor + 1) / 2) := by omega
      have hdiv_r : (r_floor : ℝ) ≤ 2 * (i.1 + 1 : ℝ) := by
        have : r_floor ≤ 2 * (i.1 + 1) := hdiv2.trans (by omega)
        exact_mod_cast this
      by_cases hy2 : y ≤ 2
      · have h1r : (1 : ℝ) ≤ (r_floor : ℝ) := by exact_mod_cast le_max_left 1 (Nat.floor y)
        linarith
      · push Not at hy2
        have hf1 : y - 1 < (Nat.floor y : ℝ) := Nat.sub_one_lt_floor y
        have hfr : (Nat.floor y : ℝ) ≤ (r_floor : ℝ) := by
          exact_mod_cast le_max_right 1 (Nat.floor y)
        linarith
    · exact orderedEigenvalue_nonneg hS_psd (i.1 + 1)
    · exact le_rfl
  have hxu := hx u hu
  refine hxu.trans (mul_le_mul_of_nonneg_left ?_ hκup.le)
  refine add_le_add le_rfl (mul_le_mul (max_le_max le_rfl (Real.sqrt_le_sqrt heig_le)) ?_
    (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)))
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right htail_le (Nat.cast_nonneg N))

end Papers.arxiv_2402_08288
