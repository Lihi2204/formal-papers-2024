module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.ForwardState

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Theorem 3.1 and Corollary 3.1

This module formalizes Theorem 3.1 (`\label{th: connection}`, `lines 406–503`) and Corollary 3.1
(`\label{coro: 1}`, `lines 504–508`) of Wencan Wang and Huanjun Zhang, *Indefinite linear
quadratic control of mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`),
connecting Assumption `A3` on Problem `(BLQ)` to uniform convexity and unique solvability of the
forward problem `(FLQ_λ)`.

## Main declarations

- `Papers.arxiv_2412_20650.exists_forward_uniformConvex_of_isAssumptionA3`
- `Papers.arxiv_2412_20650.exists_forward_uniformConvex_of_isAssumptionA3_of_GHat`
- `Papers.arxiv_2412_20650.exists_unique_isForwardOptimalControl_of_isAssumptionA3`

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Section 3.1 (`lines 406–508`).
- In `line 409`, Theorem 3.1 states `-G ≥ 0, -\widehat{G} ≥ 0`, whereas `line 496` and
  Corollary 3.1 (`line 506`) use the weaker hypothesis `-G ≥ 0, -\widetilde{G} ≥ 0` (which on
  `IsStandardWienerFiltration` holds directly since `ℱ 0`-measurable variables are a.e. constant).
  Both versions are proved.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section ForwardConnection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Theorem 3.1 (`\label{th: connection}`, `lines 406–503` of `main.tex`)**:
Under Assumptions `A1`–`A3`, there exist `ρ > 0` and `lam₀ > 0` such that for all `lam ≥ lam₀`:
(a) `forwardCostFunctional ... lam 0 u v` is uniformly coercive on `L²_𝔽 × L²_𝔽`;
(b) if `(-w.G).PosSemidef ∧ (-w.GTilde).PosSemidef`, the same uniform coercivity lower bound holds
for every `ξ ∈ L²_{ℱ_0}`. -/
theorem exists_forward_uniformConvex_of_isAssumptionA3
    (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (ha3 : IsAssumptionA3 hSW T c w) :
    ∃ ρ > 0, ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      (∀ u v, MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
        ρ * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) ≤
          forwardCostFunctional hSW T c w lam 0 u v) ∧
      ((-w.G).PosSemidef → (-w.GTilde).PosSemidef →
        ∀ ξ, MemAtTimeL2 ℱ P 0 ξ →
          ∀ u v, MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
            ρ * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) ≤
              forwardCostFunctional hSW T c w lam ξ u v) := by
  have := hSW.isProbabilityMeasure
  obtain ⟨α, hα, hA3⟩ := ha3
  obtain ⟨K₀, hK₀, hK_bd⟩ := exists_energy_bound_isStateBSDESol (ℱ := ℱ) (P := P) hc
  let K_bsde : ℝ := max 1 K₀
  have hK_bsde : 1 ≤ K_bsde := le_max_left _ _
  have hK_le : K₀ ≤ K_bsde := le_max_right _ _
  obtain ⟨M_w, hM_w, hM, hMHat⟩ := exists_common_weights_bound hw
  let μ : ℝ := 6 * M_w * (K_bsde + 1) / α
  have hμ : 0 < μ := by positivity
  let C_G : ℝ := (‖w.G‖ + ‖w.GHat‖) * K_bsde
  let lam₀ : ℝ := 2 * (3 * M_w * (μ + 1) * K_bsde + (1 / 2 : ℝ) * C_G + 1)
  let ρ : ℝ := min (α / (2 * (1 + 2 * K_bsde))) (1 / (2 * K_bsde))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hlam₀ : 0 < lam₀ := by positivity
  refine ⟨ρ, hρ, lam₀, hlam₀, ?_⟩
  intro lam hlam
  have hmain {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemAtTimeL2 ℱ P 0 ξ)
      {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
      (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
      let X := forwardStateX hSW T c ξ u v
      let y₀ := stateBSDEY hSW T c 0 0 u
      (α / 2) * expectedTimeEnergy P T u +
          (lam / 2 - 3 * M_w * (μ + 1) * K_bsde) * ∫ ω, ‖X T ω‖ ^ 2 ∂P -
          (1 / 2 : ℝ) * (∫ ω, ⟪matVecMul w.G (y₀ 0 ω), y₀ 0 ω⟫_ℝ ∂P +
            ⟪matVecMul w.GHat (expectedProcess P y₀ 0), expectedProcess P y₀ 0⟫_ℝ) ≤
        forwardCostFunctional hSW T c w lam ξ u v ∧
      expectedTimeEnergy P T v ≤ 2 * K_bsde * expectedTimeEnergy P T u +
        2 * K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P := by
    intro X y₀
    have hc0 : IsAssumptionA1 ℱ P T c 0 := ⟨hc, memProgressiveL2_zero ℱ P T⟩
    have hζ0 := memAtTimeL2_zero ℱ P T (E := EuclideanSpace ℝ (Fin n))
    have hX_sol := isForwardStateSol_forwardStateX hSW hc hξ hu hv
    have hX_bsde := hX_sol.isStateBSDESol hc hu hv
    have hXT : MemAtTimeL2 ℱ P T (X T) := memAtTimeL2_forwardStateX_T hSW hc hξ hu hv
    set z₀ := stateBSDEZ hSW T c 0 0 u
    set y₁ := stateBSDEY hSW T c 0 (X T) 0
    set z₁ := stateBSDEZ hSW T c 0 (X T) 0
    have hy₀_sol := isStateBSDESol_stateBSDE hSW hc0 hζ0 hu
    have hy₁_sol := isStateBSDESol_stateBSDE hSW hc0 hXT (memProgressiveL2_zero ℱ P T)
    have hsum_sol := by
      simpa only [zero_add, add_zero] using hy₀_sol.add hSW.ae_continuous hc hu
        (memProgressiveL2_zero ℱ P T) hy₁_sol
    have hX_eq := hX_bsde.ae_eq_on_Icc hSW.ae_continuous hc hsum_sol
    have hv_eq := hX_bsde.ae_eq_prod hSW.ae_continuous hc hsum_sol
    have hbd0 := hK_bd hSW.ae_continuous (memProgressiveL2_zero ℱ P T) hu hy₀_sol
    have hbd1 := hK_bd hSW.ae_continuous (memProgressiveL2_zero ℱ P T)
      (memProgressiveL2_zero ℱ P T) hy₁_sol
    have hz0_int : ∫ ω, ‖(0 : Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P = 0 := by simp
    have hf0_en : expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) = 0 := by
      simp [expectedTimeEnergy_apply]
    have hu0_en : expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) = 0 := by
      simp [expectedTimeEnergy_apply]
    have hsSup0_nn : 0 ≤ ∫ ω, (sSup ((fun t ↦ ‖y₀ t ω‖) '' Icc 0 T)) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsSup1_nn : 0 ≤ ∫ ω, (sSup ((fun t ↦ ‖y₁ t ω‖) '' Icc 0 T)) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hy0_nn := expectedTimeEnergy_nonneg P T y₀; have hz0_nn := expectedTimeEnergy_nonneg P T z₀
    have hy1_nn := expectedTimeEnergy_nonneg P T y₁; have hz1_nn := expectedTimeEnergy_nonneg P T z₁
    have hu_nn := expectedTimeEnergy_nonneg P T u
    have hXT_nn : 0 ≤ ∫ ω, ‖X T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hE0_le : expectedTimeEnergy P T y₀ + expectedTimeEnergy P T z₀ ≤
        K_bsde * expectedTimeEnergy P T u := by
      rw [hz0_int, hf0_en, zero_add, zero_add] at hbd0
      have : K₀ * expectedTimeEnergy P T u ≤ K_bsde * expectedTimeEnergy P T u :=
        mul_le_mul_of_nonneg_right hK_le hu_nn
      linarith [hbd0.1]
    have hE1_le : expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁ ≤
        K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P := by
      rw [hf0_en, hu0_en, add_zero, add_zero] at hbd1
      have : K₀ * ∫ ω, ‖X T ω‖ ^ 2 ∂P ≤ K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P :=
        mul_le_mul_of_nonneg_right hK_le hXT_nn
      linarith [hbd1.1]
    have hv_bd : expectedTimeEnergy P T v ≤
        2 * K_bsde * expectedTimeEnergy P T u + 2 * K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P := by
      have hv_eq_en : expectedTimeEnergy P T v = expectedTimeEnergy P T (z₀ + z₁) := by
        simp only [expectedTimeEnergy_apply]
        exact integral_congr_ae (hv_eq.mono fun p hp ↦ by
          dsimp only [Function.uncurry, Pi.add_apply] at hp ⊢; rw [hp])
      have htri : expectedTimeEnergy P T (z₀ + z₁) ≤
          2 * expectedTimeEnergy P T z₀ + 2 * expectedTimeEnergy P T z₁ := by
        have h := integral_exp_add_norm_sq_le 0 hy₀_sol.2.1 hy₁_sol.2.1
        dsimp only [z₀, z₁]
        simp only [expectedTimeEnergy_apply, Pi.add_apply]
        simpa only [zero_mul, Real.exp_zero, one_mul] using h
      linarith
    have hF_congr : forwardCostFunctional hSW T c w lam ξ u v =
        forwardCostOfTriple P T w lam (y₀ + y₁) (z₀ + z₁) (u + 0) := by
      rw [forwardCostFunctional_def]
      exact forwardCostOfTriple_congr_on_Icc hX_eq hv_eq
        (.of_forall fun p ↦ by simp [Function.uncurry])
    have hy₀_mem0 := memAtTimeL2_stateBSDEY_zero hSW hc0 hζ0 hu
    have hy₁_mem0 := memAtTimeL2_stateBSDEY_zero hSW hc0 hXT (memProgressiveL2_zero ℱ P T)
    have hquad_exp : forwardCostOfTriple P T w lam (y₀ + y₁) (z₀ + z₁) (u + 0) =
        homogCostFunctional hSW T c w 0 u +
        (1 / 2 : ℝ) * lam * ∫ ω, ⟪(y₀ + y₁) T ω, (y₀ + y₁) T ω⟫_ℝ ∂P -
        (1 / 2 : ℝ) * (∫ ω, ⟪matVecMul w.G (y₀ 0 ω), y₀ 0 ω⟫_ℝ ∂P +
          ⟪matVecMul w.GHat (expectedProcess P y₀ 0), expectedProcess P y₀ 0⟫_ℝ) +
        (1 / 2 : ℝ) * (2 * quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 }
          y₁ z₁ 0 y₀ z₀ u +
          2 * quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 y₁ z₁ 0) := by
      have hqt := quadraticCostOfTriple_add_smul
        ((isBoundedSymmWeights_zeroG hw).isAssumptionA2_zero_nh ℱ P (Ω := Ω)) hy₀_mem0 hy₁_mem0
        hy₀_sol.1.memProgressiveL2 hy₀_sol.2.1 hu
        hy₁_sol.1.memProgressiveL2 hy₁_sol.2.1 (memProgressiveL2_zero ℱ P T) 1
      rw [costFirstVariation_def, costLinearOfTriple_zero, add_zero] at hqt
      simp only [one_smul, one_pow, one_mul] at hqt
      rw [forwardCostOfTriple_eq_terminal_add_quadraticCost]
      have hqt' : quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 (y₀ + y₁) (z₀ + z₁)
            (u + 0) =
          quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 y₀ z₀ u +
            quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 } y₁ z₁ 0 y₀ z₀ u +
            quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 y₁ z₁ 0 := by
        linarith
      have hJ0_eq : homogCostFunctional hSW T c w 0 u =
          (1 / 2 : ℝ) * (∫ ω, ⟪matVecMul w.G (y₀ 0 ω), y₀ 0 ω⟫_ℝ ∂P +
            ⟪matVecMul w.GHat (expectedProcess P y₀ 0), expectedProcess P y₀ 0⟫_ℝ) +
            quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 y₀ z₀ u := by
        simp only [homogCostFunctional_def, costFunctional_def, quadraticCostOfTriple_def,
          NonhomogTerms.zero_g, NonhomogTerms.zero_q, NonhomogTerms.zero_rho1,
          NonhomogTerms.zero_rho2, Pi.zero_apply, inner_zero_left, integral_zero, mul_zero,
          add_zero, zero_matVecMul, zero_add]
        ring
      rw [hqt', hJ0_eq]; ring
    have hXT_norm : ∫ ω, ⟪(y₀ + y₁) T ω, (y₀ + y₁) T ω⟫_ℝ ∂P = ∫ ω, ‖X T ω‖ ^ 2 ∂P := by
      refine integral_congr_ae (hX_eq.mono fun ω hω ↦ ?_)
      dsimp only [y₀, y₁]
      rw [← hω T ⟨zero_le, le_rfl⟩, real_inner_self_eq_norm_sq]
    have hcross_bd :
        |2 * quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 } y₁ z₁ 0 y₀ z₀ u +
          2 * quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 y₁ z₁ 0| ≤
        6 * M_w * (μ + 1) * K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P + α * expectedTimeEnergy P T u := by
      have hex0 : ∀ t, expectedProcess P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) t = 0 :=
        fun t ↦ by simp [expectedProcess_apply]
      have h0_eq : 2 * quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 y₁ z₁ 0 =
          quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 } y₁ z₁ 0 y₁ z₁ 0 := by
        rw [quadraticCostOfTriple_eq_half_bilin_add_linear, costLinearOfTriple_zero]; ring
      have hbi_prod : |∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
            (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
            (y₁ p.1 p.2) (z₁ p.1 p.2) 0 (y₀ p.1 p.2) (z₀ p.1 p.2) (u p.1 p.2)
            ∂((timeMeasure T).prod P)| ≤
          3 * M_w * ((μ / 2) * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) +
            (1 / (2 * μ)) * (expectedTimeEnergy P T y₀ + expectedTimeEnergy P T z₀ +
              expectedTimeEnergy P T u)) := by
        have hbi := integrable_runningBilinForm_prod hw.memDetLinfty_Q hw.memDetLinfty_S1
          hw.memDetLinfty_S2 hw.memDetLinfty_R11 hw.memDetLinfty_R12 hw.memDetLinfty_R22
          hy₁_sol.1.memProgressiveL2 hy₁_sol.2.1 (memProgressiveL2_zero ℱ P T)
          hy₀_sol.1.memProgressiveL2 hy₀_sol.2.1 hu
        have iy₁ := integrable_norm_sq_prod hy₁_sol.1.memProgressiveL2
        have iz₁ := integrable_norm_sq_prod hy₁_sol.2.1
        have iy₀ := integrable_norm_sq_prod hy₀_sol.1.memProgressiveL2
        have iz₀ := integrable_norm_sq_prod hy₀_sol.2.1
        have iu_p := integrable_norm_sq_prod hu
        have i02 : Integrable (fun p : ℝ≥0 × Ω ↦ ‖y₀ p.1 p.2‖ ^ 2 + ‖z₀ p.1 p.2‖ ^ 2)
            ((timeMeasure T).prod P) := iy₀.add iz₀
        have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ 3 * M_w * (μ / 2) *
            (‖y₁ p.1 p.2‖ ^ 2 + ‖z₁ p.1 p.2‖ ^ 2)) ((timeMeasure T).prod P) :=
          (iy₁.add iz₁).const_mul (3 * M_w * (μ / 2))
        have h2 : Integrable (fun p : ℝ≥0 × Ω ↦ 3 * M_w * (1 / (2 * μ)) *
            (‖y₀ p.1 p.2‖ ^ 2 + ‖z₀ p.1 p.2‖ ^ 2 + ‖u p.1 p.2‖ ^ 2)) ((timeMeasure T).prod P) :=
          (i02.add iu_p).const_mul (3 * M_w * (1 / (2 * μ)))
        have hae := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
          (ae_timeMeasure_of_ae_Icc hM)
        refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hbi.norm (h1.add h2)
          ?_).trans_eq ?_)
        · filter_upwards [hae] with p ⟨hq, hs1, hs2, hr11, hr12, hr22⟩
          rw [Real.norm_eq_abs]
          refine (runningBilinForm_young_bound (by positivity) hμ hq hs1 hs2 hr11 hr12 hr22
            (y₁ p.1 p.2) (z₁ p.1 p.2) 0 (y₀ p.1 p.2) (z₀ p.1 p.2) (u p.1 p.2)).trans_eq ?_
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            add_zero, Pi.add_apply]; ring
        · dsimp only [Pi.add_apply]
          rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
            integral_add iy₁ iz₁, integral_add i02 iu_p, integral_add iy₀ iz₀]
          simp only [← expectedTimeEnergy_apply]; ring
      have hbi_hat : |∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
            (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ))
            (expectedProcess P y₁ t) (expectedProcess P z₁ t) 0
            (expectedProcess P y₀ t) (expectedProcess P z₀ t) (expectedProcess P u t)
            ∂(timeMeasure T)| ≤
          3 * M_w * ((μ / 2) * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) +
            (1 / (2 * μ)) * (expectedTimeEnergy P T y₀ + expectedTimeEnergy P T z₀ +
              expectedTimeEnergy P T u)) := by
        have hbi := integrable_runningBilinForm_hat_time hw
          hy₁_sol.1.memProgressiveL2 hy₁_sol.2.1 (memProgressiveL2_zero ℱ P T)
          hy₀_sol.1.memProgressiveL2 hy₀_sol.2.1 hu
        simp only [hex0] at hbi
        have he_int {k : ℕ} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)}
            (hf : MemProgressiveL2 ℱ P T f) :
            Integrable (fun t : ℝ≥0 ↦ ‖expectedProcess P f t‖ ^ 2) (timeMeasure T) := by
          simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
            (integrable_norm_sq_prod hf.expectedProcess).integral_prod_left
        have iy₁ := he_int hy₁_sol.1.memProgressiveL2
        have iz₁ := he_int hy₁_sol.2.1
        have iy₀ := he_int hy₀_sol.1.memProgressiveL2
        have iz₀ := he_int hy₀_sol.2.1
        have iu_t := he_int hu
        have i02 : Integrable (fun t : ℝ≥0 ↦
            ‖expectedProcess P y₀ t‖ ^ 2 + ‖expectedProcess P z₀ t‖ ^ 2) (timeMeasure T) :=
          iy₀.add iz₀
        have h1 : Integrable (fun t : ℝ≥0 ↦ 3 * M_w * (μ / 2) *
            (‖expectedProcess P y₁ t‖ ^ 2 + ‖expectedProcess P z₁ t‖ ^ 2)) (timeMeasure T) :=
          (iy₁.add iz₁).const_mul (3 * M_w * (μ / 2))
        have h2 : Integrable (fun t : ℝ≥0 ↦ 3 * M_w * (1 / (2 * μ)) *
            (‖expectedProcess P y₀ t‖ ^ 2 + ‖expectedProcess P z₀ t‖ ^ 2 +
              ‖expectedProcess P u t‖ ^ 2)) (timeMeasure T) :=
          (i02.add iu_t).const_mul (3 * M_w * (1 / (2 * μ)))
        have hle := (norm_integral_le_integral_norm _).trans (integral_mono_ae hbi.norm
          (h1.add h2) ?_)
        · dsimp only [Pi.add_apply] at hle
          rw [Real.norm_eq_abs, integral_add h1 h2, integral_const_mul, integral_const_mul,
            integral_add iy₁ iz₁, integral_add i02 iu_t, integral_add iy₀ iz₀] at hle
          have e1 := expectedTimeEnergy_expectedProcess_le hy₁_sol.1.memProgressiveL2
          have e2 := expectedTimeEnergy_expectedProcess_le hy₁_sol.2.1
          have e3 := expectedTimeEnergy_expectedProcess_le hy₀_sol.1.memProgressiveL2
          have e4 := expectedTimeEnergy_expectedProcess_le hy₀_sol.2.1
          have e5 := expectedTimeEnergy_expectedProcess_le hu
          have hm1 : 3 * M_w * (μ / 2) *
              (∫ t, ‖expectedProcess P y₁ t‖ ^ 2 ∂(timeMeasure T) +
                ∫ t, ‖expectedProcess P z₁ t‖ ^ 2 ∂(timeMeasure T)) ≤
              3 * M_w * (μ / 2) * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) :=
            mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity)
          have hm2 : 3 * M_w * (1 / (2 * μ)) *
              (∫ t, ‖expectedProcess P y₀ t‖ ^ 2 ∂(timeMeasure T) +
                ∫ t, ‖expectedProcess P z₀ t‖ ^ 2 ∂(timeMeasure T) +
                ∫ t, ‖expectedProcess P u t‖ ^ 2 ∂(timeMeasure T)) ≤
              3 * M_w * (1 / (2 * μ)) *
                (expectedTimeEnergy P T y₀ + expectedTimeEnergy P T z₀ +
                  expectedTimeEnergy P T u) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add e3 e4) e5) (by positivity)
          refine (hle.trans (add_le_add hm1 hm2)).trans_eq ?_; ring
        · filter_upwards [ae_timeMeasure_of_ae_Icc hMHat] with t ⟨hq, hs1, hs2, hr11, hr12, hr22⟩
          rw [Real.norm_eq_abs]
          refine (runningBilinForm_young_bound (by positivity) hμ hq hs1 hs2 hr11 hr12 hr22
            (expectedProcess P y₁ t) (expectedProcess P z₁ t) 0 (expectedProcess P y₀ t)
            (expectedProcess P z₀ t) (expectedProcess P u t)).trans_eq ?_
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            add_zero, Pi.add_apply]; ring
      have hself_prod : |∫ p, runningBilinForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
            (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
            (y₁ p.1 p.2) (z₁ p.1 p.2) 0 (y₁ p.1 p.2) (z₁ p.1 p.2) 0 ∂((timeMeasure T).prod P)| ≤
          3 * M_w * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) := by
        have hbi := integrable_runningBilinForm_prod hw.memDetLinfty_Q hw.memDetLinfty_S1
          hw.memDetLinfty_S2 hw.memDetLinfty_R11 hw.memDetLinfty_R12 hw.memDetLinfty_R22
          hy₁_sol.1.memProgressiveL2 hy₁_sol.2.1 (memProgressiveL2_zero ℱ P T)
          hy₁_sol.1.memProgressiveL2 hy₁_sol.2.1 (memProgressiveL2_zero ℱ P T)
        have iy₁ := integrable_norm_sq_prod hy₁_sol.1.memProgressiveL2
        have iz₁ := integrable_norm_sq_prod hy₁_sol.2.1
        have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ 3 * M_w * (‖y₁ p.1 p.2‖ ^ 2 + ‖z₁ p.1 p.2‖ ^ 2))
            ((timeMeasure T).prod P) := (iy₁.add iz₁).const_mul (3 * M_w)
        have hae := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
          (ae_timeMeasure_of_ae_Icc hM)
        refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hbi.norm h1 ?_).trans_eq
          ?_)
        · filter_upwards [hae] with p ⟨hq, hs1, hs2, hr11, hr12, hr22⟩
          rw [Real.norm_eq_abs]
          have := runningBilinForm_young_bound (by positivity) one_pos hq hs1 hs2 hr11 hr12 hr22
            (y₁ p.1 p.2) (z₁ p.1 p.2) 0 (y₁ p.1 p.2) (z₁ p.1 p.2) 0
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            add_zero, mul_one] at this
          refine this.trans_eq ?_; ring
        · rw [integral_const_mul, integral_add iy₁ iz₁]
          simp only [expectedTimeEnergy_def]; rfl
      have hself_hat : |∫ t, runningBilinForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ))
            (w.R11Hat (t : ℝ)) (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ))
            (expectedProcess P y₁ t) (expectedProcess P z₁ t) 0
            (expectedProcess P y₁ t) (expectedProcess P z₁ t) 0 ∂(timeMeasure T)| ≤
          3 * M_w * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) := by
        have hbi := integrable_runningBilinForm_hat_time hw
          hy₁_sol.1.memProgressiveL2 hy₁_sol.2.1 (memProgressiveL2_zero ℱ P T)
          hy₁_sol.1.memProgressiveL2 hy₁_sol.2.1 (memProgressiveL2_zero ℱ P T)
        simp only [hex0] at hbi
        have he_int {k : ℕ} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k)}
            (hf : MemProgressiveL2 ℱ P T f) :
            Integrable (fun t : ℝ≥0 ↦ ‖expectedProcess P f t‖ ^ 2) (timeMeasure T) := by
          simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
            (integrable_norm_sq_prod hf.expectedProcess).integral_prod_left
        have iy₁ := he_int hy₁_sol.1.memProgressiveL2
        have iz₁ := he_int hy₁_sol.2.1
        have h1 : Integrable (fun t : ℝ≥0 ↦
            3 * M_w * (‖expectedProcess P y₁ t‖ ^ 2 + ‖expectedProcess P z₁ t‖ ^ 2))
            (timeMeasure T) := (iy₁.add iz₁).const_mul (3 * M_w)
        have hle := (norm_integral_le_integral_norm _).trans (integral_mono_ae hbi.norm h1 ?_)
        · rw [Real.norm_eq_abs, integral_const_mul, integral_add iy₁ iz₁] at hle
          have e1 := expectedTimeEnergy_expectedProcess_le hy₁_sol.1.memProgressiveL2
          have e2 := expectedTimeEnergy_expectedProcess_le hy₁_sol.2.1
          exact hle.trans (mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity))
        · filter_upwards [ae_timeMeasure_of_ae_Icc hMHat] with t ⟨hq, hs1, hs2, hr11, hr12, hr22⟩
          rw [Real.norm_eq_abs]
          have := runningBilinForm_young_bound (by positivity) one_pos hq hs1 hs2 hr11 hr12 hr22
            (expectedProcess P y₁ t) (expectedProcess P z₁ t) 0
            (expectedProcess P y₁ t) (expectedProcess P z₁ t) 0
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            add_zero, mul_one] at this
          refine this.trans_eq ?_; ring
      have hbi_tot : |quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 } y₁ z₁ 0 y₀ z₀ u| ≤
          6 * M_w * ((μ / 2) * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) +
            (1 / (2 * μ)) * (expectedTimeEnergy P T y₀ + expectedTimeEnergy P T z₀ +
              expectedTimeEnergy P T u)) := by
        simp only [quadraticCostBilinOfTriple_def, zero_matVecMul, inner_zero_left, integral_zero,
          zero_add, Pi.zero_apply, hex0]
        refine (abs_add_le _ _).trans ((add_le_add hbi_prod hbi_hat).trans_eq ?_); ring
      have hself_tot :
          |quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 } y₁ z₁ 0 y₁ z₁ 0| ≤
            6 * M_w * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) := by
        simp only [quadraticCostBilinOfTriple_def, zero_matVecMul, inner_zero_left, integral_zero,
          zero_add, Pi.zero_apply, hex0]
        have hsum_le : 3 * M_w * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) +
            3 * M_w * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) =
            6 * M_w * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) := by ring
        exact (abs_add_le _ _).trans ((add_le_add hself_prod hself_hat).trans_eq hsum_le)
      have h_ab : |2 * quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 } y₁ z₁ 0 y₀ z₀ u +
            2 * quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 y₁ z₁ 0| ≤
          2 * |quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 } y₁ z₁ 0 y₀ z₀ u| +
            |quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 } y₁ z₁ 0 y₁ z₁ 0| := by
        rw [h0_eq]
        exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; norm_num) le_rfl)
      have h_s1 : 2 * (6 * M_w *
            ((μ / 2) * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) +
            (1 / (2 * μ)) * (expectedTimeEnergy P T y₀ + expectedTimeEnergy P T z₀ +
              expectedTimeEnergy P T u))) +
            6 * M_w * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) =
          6 * M_w * ((μ + 1) * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) +
            (1 / μ) * (expectedTimeEnergy P T y₀ + expectedTimeEnergy P T z₀ +
              expectedTimeEnergy P T u)) := by
        field_simp [hμ.ne']; ring
      have h_s2 : 6 * M_w * ((μ + 1) * (expectedTimeEnergy P T y₁ + expectedTimeEnergy P T z₁) +
            (1 / μ) * (expectedTimeEnergy P T y₀ + expectedTimeEnergy P T z₀ +
              expectedTimeEnergy P T u)) ≤
          6 * M_w * ((μ + 1) * (K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P) +
            (1 / μ) * ((K_bsde + 1) * expectedTimeEnergy P T u)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hE1_le (by positivity))
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
      have h_s3 : 6 * M_w * ((μ + 1) * (K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P) +
            (1 / μ) * ((K_bsde + 1) * expectedTimeEnergy P T u)) =
          6 * M_w * (μ + 1) * K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P + α * expectedTimeEnergy P T u := by
        have hMne : M_w ≠ 0 := by linarith
        dsimp only [μ]; field_simp [hMne, hα.ne']
      exact h_ab.trans ((add_le_add (mul_le_mul_of_nonneg_left hbi_tot (by norm_num))
        hself_tot).trans (h_s1 ▸ h_s2.trans_eq h_s3))
    have hA3_u := hA3 u hu
    have hlow : -(3 * M_w * (μ + 1) * K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P +
          (α / 2) * expectedTimeEnergy P T u) ≤
        (1 / 2 : ℝ) * (2 * quadraticCostBilinOfTriple P T { w with G := 0, GHat := 0 }
          y₁ z₁ 0 y₀ z₀ u +
          2 * quadraticCostOfTriple P T { w with G := 0, GHat := 0 } 0 y₁ z₁ 0) := by
      have h1 := (abs_le.mp hcross_bd).1
      linarith
    refine ⟨?_, hv_bd⟩
    rw [hF_congr, hquad_exp, hXT_norm]
    have hl1 : (1 / 2 : ℝ) * lam * ∫ ω, ‖X T ω‖ ^ 2 ∂P -
        3 * M_w * (μ + 1) * K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P =
        (lam / 2 - 3 * M_w * (μ + 1) * K_bsde) * ∫ ω, ‖X T ω‖ ^ 2 ∂P := by ring
    linarith [hlow, hA3_u, hl1]
  constructor
  · intro u v hu hv
    have h0 := hmain (memAtTimeL2_zero ℱ P 0) hu hv
    set X := forwardStateX hSW T c 0 u v
    set y₀ := stateBSDEY hSW T c 0 0 u
    have hc0 : IsAssumptionA1 ℱ P T c 0 := ⟨hc, memProgressiveL2_zero ℱ P T⟩
    have hζ0 := memAtTimeL2_zero ℱ P T (E := EuclideanSpace ℝ (Fin n))
    have hy₀_sol := isStateBSDESol_stateBSDE hSW hc0 hζ0 hu
    have hXT : MemAtTimeL2 ℱ P T (X T) :=
      memAtTimeL2_forwardStateX_T hSW hc (memAtTimeL2_zero ℱ P 0) hu hv
    have hy₁_sol := isStateBSDESol_stateBSDE hSW hc0 hXT (memProgressiveL2_zero ℱ P T)
    set y₁ := stateBSDEY hSW T c 0 (X T) 0
    have hX_sol := isForwardStateSol_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0) hu hv
    have hX_bsde := hX_sol.isStateBSDESol hc hu hv
    have hsum_sol := by
      simpa only [zero_add, add_zero] using hy₀_sol.add hSW.ae_continuous hc hu
        (memProgressiveL2_zero ℱ P T) hy₁_sol
    have hX_eq := hX_bsde.ae_eq_on_Icc hSW.ae_continuous hc hsum_sol
    have hX0 := hX_sol.2.zero_ae_eq hSW.ae_continuous
    have hy0_eq : y₀ 0 =ᵐ[P] -y₁ 0 := by
      filter_upwards [hX_eq, hX0] with ω hω h0ω
      have h00 := hω 0 ⟨le_rfl, zero_le⟩
      rw [h0ω] at h00
      exact eq_neg_of_add_eq_zero_left (by simpa [Pi.add_apply] using h00.symm)
    have hbd1 := (hK_bd hSW.ae_continuous (memProgressiveL2_zero ℱ P T)
      (memProgressiveL2_zero ℱ P T) hy₁_sol).2
    have hfn0 : expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) = 0 := by
      simp [expectedTimeEnergy_apply]
    have hfm0 : expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) = 0 := by
      simp [expectedTimeEnergy_apply]
    rw [hfn0, hfm0, add_zero, add_zero] at hbd1
    have hXT_nn : 0 ≤ ∫ ω, ‖X T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hy1_bd : ∫ ω, ‖y₁ 0 ω‖ ^ 2 ∂P ≤ K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P :=
      hbd1.trans (mul_le_mul_of_nonneg_right hK_le hXT_nn)
    have hy0_mem0 := memAtTimeL2_stateBSDEY_zero hSW hc0 hζ0 hu
    have hG_bd : ∫ ω, ⟪matVecMul w.G (y₀ 0 ω), y₀ 0 ω⟫_ℝ ∂P ≤
        ‖w.G‖ * K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P := by
      have h1 : ∫ ω, ⟪matVecMul w.G (y₀ 0 ω), y₀ 0 ω⟫_ℝ ∂P =
          ∫ ω, ⟪matVecMul w.G (y₁ 0 ω), y₁ 0 ω⟫_ℝ ∂P :=
        integral_congr_ae (hy0_eq.mono fun ω hω ↦ by simp [hω])
      have hy1_mem0 := memAtTimeL2_stateBSDEY_zero hSW hc0 hXT (memProgressiveL2_zero ℱ P T)
      have h2 : ∫ ω, ⟪matVecMul w.G (y₁ 0 ω), y₁ 0 ω⟫_ℝ ∂P ≤ ‖w.G‖ * ∫ ω, ‖y₁ 0 ω‖ ^ 2 ∂P := by
        rw [← integral_const_mul]
        refine integral_mono ((hy1_mem0.matVecMul w.G).2.integrable_inner hy1_mem0.2)
          (hy1_mem0.2.norm.integrable_sq.const_mul _) fun ω ↦ ?_
        have := (abs_real_inner_le_norm (matVecMul w.G (y₁ 0 ω)) (y₁ 0 ω)).trans
          (mul_le_mul_of_nonneg_right (norm_matVecMul_le w.G (y₁ 0 ω)) (norm_nonneg _))
        linarith [(abs_le.mp this).2, show ‖w.G‖ * ‖y₁ 0 ω‖ * ‖y₁ 0 ω‖ = ‖w.G‖ * ‖y₁ 0 ω‖ ^ 2 by
          ring]
      exact h1 ▸ h2.trans (by nlinarith [norm_nonneg w.G])
    have hGHat_bd : ⟪matVecMul w.GHat (expectedProcess P y₀ 0), expectedProcess P y₀ 0⟫_ℝ ≤
        ‖w.GHat‖ * K_bsde * ∫ ω, ‖X T ω‖ ^ 2 ∂P := by
      have he_eq : expectedProcess P y₀ 0 = -expectedProcess P y₁ 0 := by
        simp only [expectedProcess_apply]
        rw [integral_congr_ae hy0_eq]; simp only [Pi.neg_apply, integral_neg]
      have hy1_mem0 := memAtTimeL2_stateBSDEY_zero hSW hc0 hXT (memProgressiveL2_zero ℱ P T)
      have hj : ‖expectedProcess P y₁ 0‖ ^ 2 ≤ ∫ ω, ‖y₁ 0 ω‖ ^ 2 ∂P := by
        rw [expectedProcess_apply]
        have hsq : (fun ω ↦ ‖y₁ 0 ω‖ ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (fun ω ↦ ‖y₁ 0 ω‖) := rfl
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
          ((convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
            (.of_forall fun ω ↦ norm_nonneg (y₁ 0 ω)) (hy1_mem0.2.integrable one_le_two).norm
            (hsq ▸ hy1_mem0.2.norm.integrable_sq))
      rw [he_eq, matVecMul_neg, inner_neg_left, inner_neg_right, neg_neg]
      have h1 := (abs_real_inner_le_norm (matVecMul w.GHat (expectedProcess P y₁ 0))
        (expectedProcess P y₁ 0)).trans (mul_le_mul_of_nonneg_right
        (norm_matVecMul_le w.GHat (expectedProcess P y₁ 0)) (norm_nonneg _))
      have h2 : ‖w.GHat‖ * ‖expectedProcess P y₁ 0‖ * ‖expectedProcess P y₁ 0‖ =
          ‖w.GHat‖ * ‖expectedProcess P y₁ 0‖ ^ 2 := by ring
      nlinarith [norm_nonneg w.GHat, (abs_le.mp h1).2]
    have h_lam : 1 ≤ lam / 2 - 3 * M_w * (μ + 1) * K_bsde - (1 / 2 : ℝ) * C_G := by
      dsimp only [lam₀] at hlam; linarith
    have hρ1 : ρ * (1 + 2 * K_bsde) ≤ α / 2 := by
      have h1 : ρ ≤ α / (2 * (1 + 2 * K_bsde)) := min_le_left _ _
      have h2 : ρ * (1 + 2 * K_bsde) ≤ (α / (2 * (1 + 2 * K_bsde))) * (1 + 2 * K_bsde) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : α / (2 * (1 + 2 * K_bsde)) * (1 + 2 * K_bsde) = α / 2 := by
        field_simp [show 1 + 2 * K_bsde ≠ 0 by positivity]
      linarith
    have hρ2 : 2 * ρ * K_bsde ≤ 1 := by
      have h1 : ρ ≤ 1 / (2 * K_bsde) := min_le_right _ _
      have h2 : ρ * (2 * K_bsde) ≤ (1 / (2 * K_bsde)) * (2 * K_bsde) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (1 / (2 * K_bsde)) * (2 * K_bsde) = 1 := by
        field_simp [show K_bsde ≠ 0 by positivity]
      linarith
    have hu_nn := expectedTimeEnergy_nonneg P T u
    nlinarith [h0.1, h0.2]
  · intro _ hGTilde ξ hξ u v hu hv
    have h0 := hmain hξ hu hv
    set X := forwardStateX hSW T c ξ u v
    set y₀ := stateBSDEY hSW T c 0 0 u
    have hc0 : IsAssumptionA1 ℱ P T c 0 := ⟨hc, memProgressiveL2_zero ℱ P T⟩
    have hζ0 := memAtTimeL2_zero ℱ P T (E := EuclideanSpace ℝ (Fin n))
    have hy0_mem0 := memAtTimeL2_stateBSDEY_zero hSW hc0 hζ0 hu
    have hy0_det := hSW.ae_eq_integral_of_memAtTimeL2_zero hy0_mem0
    have hG_det : ∫ ω, ⟪matVecMul w.G (y₀ 0 ω), y₀ 0 ω⟫_ℝ ∂P +
          ⟪matVecMul w.GHat (expectedProcess P y₀ 0), expectedProcess P y₀ 0⟫_ℝ =
        ⟪matVecMul w.GTilde (expectedProcess P y₀ 0), expectedProcess P y₀ 0⟫_ℝ := by
      have hG_eq : ∫ ω, ⟪matVecMul w.G (y₀ 0 ω), y₀ 0 ω⟫_ℝ ∂P =
          ⟪matVecMul w.G (expectedProcess P y₀ 0), expectedProcess P y₀ 0⟫_ℝ := by
        have hcongr : (fun ω ↦ ⟪matVecMul w.G (y₀ 0 ω), y₀ 0 ω⟫_ℝ) =ᵐ[P]
            fun _ ↦ ⟪matVecMul w.G (expectedProcess P y₀ 0), expectedProcess P y₀ 0⟫_ℝ :=
          hy0_det.mono fun ω hω ↦ by
            change ⟪matVecMul w.G (stateBSDEY hSW T c 0 0 u 0 ω),
              stateBSDEY hSW T c 0 0 u 0 ω⟫_ℝ = _
            rw [hω, expectedProcess_apply]
        rw [integral_congr_ae hcongr, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [hG_eq, MeanFieldWeights.GTilde_def, add_matVecMul, inner_add_left]
    have hneg_GT : -(∫ ω, ⟪matVecMul w.G (y₀ 0 ω), y₀ 0 ω⟫_ℝ ∂P +
        ⟪matVecMul w.GHat (expectedProcess P y₀ 0), expectedProcess P y₀ 0⟫_ℝ) ≥ 0 := by
      rw [hG_det]
      simpa only [neg_matVecMul, inner_neg_left] using
        posSemidef_inner_matVecMul_nonneg hGTilde (expectedProcess P y₀ 0)
    have hXT_nn : 0 ≤ ∫ ω, ‖X T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hu_nn := expectedTimeEnergy_nonneg P T u
    have h_lam : 1 ≤ lam / 2 - 3 * M_w * (μ + 1) * K_bsde := by
      have hCG_nn : 0 ≤ C_G := by dsimp only [C_G]; positivity
      dsimp only [lam₀] at hlam; linarith
    have hρ1 : ρ * (1 + 2 * K_bsde) ≤ α / 2 := by
      have h1 : ρ ≤ α / (2 * (1 + 2 * K_bsde)) := min_le_left _ _
      have h2 : ρ * (1 + 2 * K_bsde) ≤ (α / (2 * (1 + 2 * K_bsde))) * (1 + 2 * K_bsde) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : α / (2 * (1 + 2 * K_bsde)) * (1 + 2 * K_bsde) = α / 2 := by
        field_simp [show 1 + 2 * K_bsde ≠ 0 by positivity]
      linarith
    have hρ2 : 2 * ρ * K_bsde ≤ 1 := by
      have h1 : ρ ≤ 1 / (2 * K_bsde) := min_le_right _ _
      have h2 : ρ * (2 * K_bsde) ≤ (1 / (2 * K_bsde)) * (2 * K_bsde) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (1 / (2 * K_bsde)) * (2 * K_bsde) = 1 := by
        field_simp [show K_bsde ≠ 0 by positivity]
      linarith
    nlinarith [h0.1, h0.2]

/-- Direct specialization of Theorem 3.1 (`line 409`) under `-G ≥ 0` and `-GHat ≥ 0`. -/
theorem exists_forward_uniformConvex_of_isAssumptionA3_of_GHat
    (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (ha3 : IsAssumptionA3 hSW T c w)
    (hG : (-w.G).PosSemidef) (hGHat : (-w.GHat).PosSemidef) :
    ∃ ρ > 0, ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∀ ξ, MemAtTimeL2 ℱ P 0 ξ →
      ∀ u v, MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
        ρ * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) ≤
          forwardCostFunctional hSW T c w lam ξ u v := by
  obtain ⟨ρ, hρ, lam₀, hlam₀, hmain⟩ :=
    exists_forward_uniformConvex_of_isAssumptionA3 hSW hc hw ha3
  have hGT : (-w.GTilde).PosSemidef := by
    rw [MeanFieldWeights.GTilde_def, neg_add]; exact hG.add hGHat
  exact ⟨ρ, hρ, lam₀, hlam₀, fun lam hlam ξ hξ u v hu hv ↦
    (hmain lam hlam).2 hG hGT ξ hξ u v hu hv⟩

/-- **Corollary 3.1 (`\label{coro: 1}`, `lines 504–508` of `main.tex`)**:
Under Assumptions `A1`–`A3`, for `lam ≥ lam₀`, Problem `(FLQ_\lambda)` admits a unique optimal
control pair `(u*, v*)` for every initial condition `ξ ∈ L²_{ℱ_0}`, and if
`(-w.G).PosSemidef ∧ (-w.GTilde).PosSemidef`, then `forwardValueFunction ... lam ξ ≥ 0`. -/
theorem exists_unique_isForwardOptimalControl_of_isAssumptionA3
    (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (ha3 : IsAssumptionA3 hSW T c w) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      (∀ ξ, MemAtTimeL2 ℱ P 0 ξ →
        ∃ uStar vStar, IsForwardOptimalControl hSW T c w lam ξ uStar vStar ∧
          ∀ u' v', IsForwardOptimalControl hSW T c w lam ξ u' v' →
            Function.uncurry u' =ᵐ[(timeMeasure T).prod P] Function.uncurry uStar ∧
            Function.uncurry v' =ᵐ[(timeMeasure T).prod P] Function.uncurry vStar) ∧
      ((-w.G).PosSemidef → (-w.GTilde).PosSemidef →
        ∀ ξ, MemAtTimeL2 ℱ P 0 ξ → 0 ≤ forwardValueFunction hSW T c w lam ξ) := by
  have := hSW.isProbabilityMeasure
  obtain ⟨ρ, hρ, lam₀, hlam₀, hconv⟩ := exists_forward_uniformConvex_of_isAssumptionA3 hSW hc hw ha3
  obtain ⟨K_sde, hK_sde, hsde_bd⟩ := exists_sSup_bound_isForwardStateSol (ℱ := ℱ) (P := P) hc
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨C_B, hCB, hB_bd⟩ := exists_forwardCostBilinOfQuad_bound (ℱ := ℱ) (P := P) hw lam
  have hstate_en {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemAtTimeL2 ℱ P 0 ξ)
      {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
      (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
      ∫ ω, ‖forwardStateX hSW T c ξ u v T ω‖ ^ 2 ∂P +
          expectedTimeEnergy P T (forwardStateX hSW T c ξ u v) +
          expectedTimeEnergy P T v + expectedTimeEnergy P T u ≤
        (K_sde + 1) * (∫ ω, ‖ξ ω‖ ^ 2 ∂P + expectedTimeEnergy P T u +
          expectedTimeEnergy P T v) := by
    have hsol := isForwardStateSol_forwardStateX hSW hc hξ hu hv
    have hbd := hsde_bd hSW.ae_continuous hu hv hsol
    have hsSup_nn :
        0 ≤ ∫ ω, (sSup ((fun t ↦ ‖forwardStateX hSW T c ξ u v t ω‖) '' Icc 0 T)) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hξ_nn : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hu_nn := expectedTimeEnergy_nonneg P T u
    have hv_nn := expectedTimeEnergy_nonneg P T v
    linarith
  have hexist : ∀ ξ, MemAtTimeL2 ℱ P 0 ξ →
      ∃ uStar vStar, IsForwardOptimalControl hSW T c w lam ξ uStar vStar ∧
        ∀ u' v', IsForwardOptimalControl hSW T c w lam ξ u' v' →
          Function.uncurry u' =ᵐ[(timeMeasure T).prod P] Function.uncurry uStar ∧
          Function.uncurry v' =ᵐ[(timeMeasure T).prod P] Function.uncurry vStar := by
    intro ξ hξ
    let S : Set ℝ := {r : ℝ | ∃ u v, MemProgressiveL2 ℱ P T u ∧ MemProgressiveL2 ℱ P T v ∧
      r = forwardCostFunctional hSW T c w lam ξ u v}
    have hS_ne : S.Nonempty :=
      ⟨forwardCostFunctional hSW T c w lam ξ 0 0, 0, 0,
        memProgressiveL2_zero ℱ P T, memProgressiveL2_zero ℱ P T, rfl⟩
    let Eξ : ℝ := (K_sde + 1) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P
    let r₀ : ℝ := ρ / (C_B * (K_sde + 1))
    have hr₀ : 0 < r₀ := by positivity
    have hS_bdd : BddBelow S := by
      refine ⟨forwardCostFunctional hSW T c w lam ξ 0 0 -
          C_B * (1 / (2 * r₀)) * Eξ, ?_⟩
      rintro _ ⟨u, v, hu, hv, rfl⟩
      have h00 := forwardCostFunctional_add_smul hSW hc hw lam hξ
        (memProgressiveL2_zero ℱ P T) (memProgressiveL2_zero ℱ P T) hu hv 1
      simp only [zero_add, one_smul, one_pow, one_mul] at h00
      have hX0 := memContinuousL2_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0) hu hv
      have hXξ := memContinuousL2_forwardStateX hSW hc hξ (memProgressiveL2_zero ℱ P T)
        (memProgressiveL2_zero ℱ P T)
      have hb := hB_bd (hX0.memAtTimeL2 le_rfl) (hXξ.memAtTimeL2 le_rfl)
        hX0.memProgressiveL2 hv hu hXξ.memProgressiveL2 (memProgressiveL2_zero ℱ P T)
        (memProgressiveL2_zero ℱ P T) r₀ hr₀
      have he1 := hstate_en (memAtTimeL2_zero ℱ P 0) hu hv
      have he2 := hstate_en hξ (memProgressiveL2_zero ℱ P T) (memProgressiveL2_zero ℱ P T)
      have hz0 : ∫ ω, ‖(0 : Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P = 0 := by simp
      have h0_en : expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) = 0 := by
        simp [expectedTimeEnergy_apply]
      have h0_enm : expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) = 0 := by
        simp [expectedTimeEnergy_apply]
      rw [hz0, zero_add] at he1
      rw [h0_en, h0_enm, add_zero, add_zero] at he2
      have hc0 := (hconv lam hlam).1 u v hu hv
      have hr_id : C_B * (r₀ / 2) * (K_sde + 1) = ρ / 2 := by
        dsimp only [r₀]; field_simp [hCB.ne', show K_sde + 1 ≠ 0 by positivity]
      have hlow : -(C_B * (r₀ / 2) * (∫ ω, ‖forwardStateX hSW T c 0 u v T ω‖ ^ 2 ∂P +
            expectedTimeEnergy P T (forwardStateX hSW T c 0 u v) +
            expectedTimeEnergy P T v + expectedTimeEnergy P T u) +
          C_B * (1 / (2 * r₀)) * (∫ ω, ‖forwardStateX hSW T c ξ 0 0 T ω‖ ^ 2 ∂P +
            expectedTimeEnergy P T (forwardStateX hSW T c ξ 0 0) +
            expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) +
            expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)))) ≤
          forwardCostBilinOfQuad P T w lam (forwardStateX hSW T c 0 u v) v u
            (forwardStateX hSW T c ξ 0 0) 0 0 := by
        have h1 := (abs_le.mp hb).1
        simpa only [mul_add, mul_assoc] using h1
      have h00_u : (fun t ω ↦ (u t ω)) = u := rfl
      have h00_v : (fun t ω ↦ (v t ω)) = v := rfl
      rw [h00_u, h00_v] at h00
      have h1_mul : C_B * (r₀ / 2) * (∫ ω, ‖forwardStateX hSW T c 0 u v T ω‖ ^ 2 ∂P +
          expectedTimeEnergy P T (forwardStateX hSW T c 0 u v) +
          expectedTimeEnergy P T v + expectedTimeEnergy P T u) ≤
          (ρ / 2) * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) := by
        calc _ ≤ C_B * (r₀ / 2) * ((K_sde + 1) * (expectedTimeEnergy P T u +
                expectedTimeEnergy P T v)) := mul_le_mul_of_nonneg_left he1 (by positivity)
          _ = _ := by rw [← mul_assoc, hr_id]
      have h2_mul : C_B * (1 / (2 * r₀)) * (∫ ω, ‖forwardStateX hSW T c ξ 0 0 T ω‖ ^ 2 ∂P +
          expectedTimeEnergy P T (forwardStateX hSW T c ξ 0 0) +
          expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) +
          expectedTimeEnergy P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))) ≤
          C_B * (1 / (2 * r₀)) * Eξ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [h0_en, h0_enm]; linarith
      rw [h0_en, h0_enm] at hlow h2_mul
      have hu_nn := expectedTimeEnergy_nonneg P T u
      have hv_nn := expectedTimeEnergy_nonneg P T v
      have hρ_nn : 0 ≤ (ρ / 2) * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) := by
        positivity
      calc forwardCostFunctional hSW T c w lam ξ 0 0 - C_B * (1 / (2 * r₀)) * Eξ
          ≤ forwardCostFunctional hSW T c w lam ξ 0 0 - C_B * (1 / (2 * r₀)) * Eξ +
              (ρ / 2) * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) :=
            le_add_of_nonneg_right hρ_nn
        _ ≤ forwardCostFunctional hSW T c w lam ξ 0 0 -
              C_B * (1 / (2 * r₀)) * (∫ ω, ‖forwardStateX hSW T c ξ 0 0 T ω‖ ^ 2 ∂P +
                expectedTimeEnergy P T (forwardStateX hSW T c ξ 0 0) + 0 + 0) +
              (ρ - (ρ / 2)) * (expectedTimeEnergy P T u + expectedTimeEnergy P T v) := by
            nlinarith [h2_mul]
        _ ≤ forwardCostFunctional hSW T c w lam ξ 0 0 +
              forwardCostBilinOfQuad P T w lam (forwardStateX hSW T c 0 u v) v u
                (forwardStateX hSW T c ξ 0 0) 0 0 +
              forwardCostFunctional hSW T c w lam 0 u v := by
            linarith [hlow, h1_mul, hc0]
        _ = forwardCostFunctional hSW T c w lam ξ u v := by linarith [h00]
    let V := sInf S
    have hstep_min (k : ℕ) : ∃ u v, MemProgressiveL2 ℱ P T u ∧ MemProgressiveL2 ℱ P T v ∧
        forwardCostFunctional hSW T c w lam ξ u v < V + (ρ / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
      have hlt : V < V + (ρ / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
        linarith [show (0 : ℝ) < (ρ / 16 : ℝ) * (1 / 4 : ℝ) ^ k by positivity]
      obtain ⟨r, ⟨u, v, hu, hv, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hlt
      exact ⟨u, v, hu, hv, hr⟩
    choose uk vk huk hvk hJk using hstep_min
    have hdiff_bd (k : ℕ) :
        expectedTimeEnergy P T (uk (k + 1) - uk k) +
          expectedTimeEnergy P T (vk (k + 1) - vk k) ≤ (1 / 4 : ℝ) ^ k := by
      have hpara := forwardCostFunctional_parallelogram hSW hc hw lam hξ
        (huk (k + 1)) (hvk (k + 1)) (huk k) (hvk k)
      have hV_bar : V ≤ forwardCostFunctional hSW T c w lam ξ
          (fun t ω ↦ (1 / 2 : ℝ) • (uk (k + 1) t ω + uk k t ω))
          (fun t ω ↦ (1 / 2 : ℝ) • (vk (k + 1) t ω + vk k t ω)) :=
        csInf_le hS_bdd ⟨_, _, ((huk (k + 1)).add (huk k)).smul (1 / 2 : ℝ),
          ((hvk (k + 1)).add (hvk k)).smul (1 / 2 : ℝ), rfl⟩
      have hcoerc := (hconv lam hlam).1
        (fun t ω ↦ (1 / 2 : ℝ) • (uk (k + 1) t ω - uk k t ω))
        (fun t ω ↦ (1 / 2 : ℝ) • (vk (k + 1) t ω - vk k t ω))
        (((huk (k + 1)).sub (huk k)).smul (1 / 2 : ℝ))
        (((hvk (k + 1)).sub (hvk k)).smul (1 / 2 : ℝ))
      have hsc_u : expectedTimeEnergy P T
          (fun t ω ↦ (1 / 2 : ℝ) • (uk (k + 1) t ω - uk k t ω)) =
          (1 / 4 : ℝ) * expectedTimeEnergy P T (uk (k + 1) - uk k) := by
        simp only [expectedTimeEnergy_apply, Pi.sub_apply, norm_smul, Real.norm_of_nonneg
          (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, integral_const_mul]; norm_num
      have hsc_v : expectedTimeEnergy P T
          (fun t ω ↦ (1 / 2 : ℝ) • (vk (k + 1) t ω - vk k t ω)) =
          (1 / 4 : ℝ) * expectedTimeEnergy P T (vk (k + 1) - vk k) := by
        simp only [expectedTimeEnergy_apply, Pi.sub_apply, norm_smul, Real.norm_of_nonneg
          (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, integral_const_mul]; norm_num
      rw [hsc_u, hsc_v] at hcoerc
      have hcoerc' : (ρ / 2 : ℝ) * (expectedTimeEnergy P T (uk (k + 1) - uk k) +
          expectedTimeEnergy P T (vk (k + 1) - vk k)) ≤
          2 * forwardCostFunctional hSW T c w lam 0
            (fun t ω ↦ (1 / 2 : ℝ) • (uk (k + 1) t ω - uk k t ω))
            (fun t ω ↦ (1 / 2 : ℝ) • (vk (k + 1) t ω - vk k t ω)) := by
        calc (ρ / 2 : ℝ) * (expectedTimeEnergy P T (uk (k + 1) - uk k) +
              expectedTimeEnergy P T (vk (k + 1) - vk k))
            = 2 * (ρ * ((1 / 4 : ℝ) * expectedTimeEnergy P T (uk (k + 1) - uk k) +
                (1 / 4 : ℝ) * expectedTimeEnergy P T (vk (k + 1) - vk k))) := by ring
          _ ≤ 2 * forwardCostFunctional hSW T c w lam 0
              (fun t ω ↦ (1 / 2 : ℝ) • (uk (k + 1) t ω - uk k t ω))
              (fun t ω ↦ (1 / 2 : ℝ) • (vk (k + 1) t ω - vk k t ω)) := by
              exact mul_le_mul_of_nonneg_left hcoerc (by norm_num)
      have hJ1 := hJk (k + 1); have hJ0 := hJk k
      have hpow : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
      have h4k : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
      have h5 : (ρ / 16 : ℝ) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) + (ρ / 16 : ℝ) * (1 / 4 : ℝ) ^ k <
          (ρ / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
        have hid : (ρ / 16 : ℝ) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) + (ρ / 16 : ℝ) * (1 / 4 : ℝ) ^ k =
            (5 / 64 : ℝ) * (ρ * (1 / 4 : ℝ) ^ k) := by ring
        have hid2 : (ρ / 2 : ℝ) * (1 / 4 : ℝ) ^ k = (32 / 64 : ℝ) * (ρ * (1 / 4 : ℝ) ^ k) := by
          ring
        rw [hid, hid2]; nlinarith [mul_pos hρ h4k]
      rw [hpow] at hJ1
      have hlt_mul : (ρ / 2 : ℝ) * (expectedTimeEnergy P T (uk (k + 1) - uk k) +
          expectedTimeEnergy P T (vk (k + 1) - vk k)) < (ρ / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
        linarith
      exact (lt_of_mul_lt_mul_left hlt_mul (by positivity)).le
    obtain ⟨uStar, huStar, huLim⟩ := exists_memProgressiveL2_of_geometric huk zero_le_one
      fun k ↦ by have := expectedTimeEnergy_nonneg P T (vk (k + 1) - vk k); linarith [hdiff_bd k]
    obtain ⟨vStar, hvStar, hvLim⟩ := exists_memProgressiveL2_of_geometric hvk zero_le_one
      fun k ↦ by have := expectedTimeEnergy_nonneg P T (uk (k + 1) - uk k); linarith [hdiff_bd k]
    have hJk_tend : Tendsto (fun k ↦ forwardCostFunctional hSW T c w lam ξ (uk k) (vk k))
        atTop (𝓝 (forwardCostFunctional hSW T c w lam ξ uStar vStar)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hXstar := memContinuousL2_forwardStateX hSW hc hξ huStar hvStar
      let E_star : ℝ := ∫ ω, ‖forwardStateX hSW T c ξ uStar vStar T ω‖ ^ 2 ∂P +
        expectedTimeEnergy P T (forwardStateX hSW T c ξ uStar vStar) +
        expectedTimeEnergy P T vStar + expectedTimeEnergy P T uStar
      have hE_star_nn : 0 ≤ E_star := by
        refine add_nonneg (add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (expectedTimeEnergy_nonneg _ _ _)) (expectedTimeEnergy_nonneg _ _ _))
          (expectedTimeEnergy_nonneg _ _ _)
      let r₁ : ℝ := 2 * C_B * (E_star + 1) / ε
      have hr₁ : 0 < r₁ := by positivity
      let M₁ : ℝ := C_B * (r₁ / 2) * (K_sde + 1) + (1 / 2 : ℝ) * C_B * (K_sde + 1) + 1
      have hM₁ : 0 < M₁ := by positivity
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp huLim (ε / (4 * M₁)) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hvLim (ε / (4 * M₁)) (by positivity)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have hdu_k : expectedTimeEnergy P T (uk k - uStar) < ε / (4 * M₁) := by
        have h := hN₁ k ((le_max_left _ _).trans hk)
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (expectedTimeEnergy_nonneg P T (uk k - uStar))] at h
      have hdv_k : expectedTimeEnergy P T (vk k - vStar) < ε / (4 * M₁) := by
        have h := hN₂ k ((le_max_right _ _).trans hk)
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (expectedTimeEnergy_nonneg P T (vk k - vStar))] at h
      have hexp := forwardCostFunctional_add_smul hSW hc hw lam hξ huStar hvStar
        ((huk k).sub huStar) ((hvk k).sub hvStar) 1
      have hu_eq : uStar + (fun t ω ↦ (1 : ℝ) • (uk k - uStar) t ω) = uk k := by
        ext t ω i; simp
      have hv_eq : vStar + (fun t ω ↦ (1 : ℝ) • (vk k - vStar) t ω) = vk k := by
        ext t ω i; simp
      rw [hu_eq, hv_eq, one_mul, one_pow, one_mul] at hexp
      have hX_del := memContinuousL2_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0)
        ((huk k).sub huStar) ((hvk k).sub hvStar)
      have hb_cross := hB_bd (hX_del.memAtTimeL2 le_rfl) (hXstar.memAtTimeL2 le_rfl)
        hX_del.memProgressiveL2 ((hvk k).sub hvStar) ((huk k).sub huStar)
        hXstar.memProgressiveL2 hvStar huStar r₁ hr₁
      have hb_quad := hB_bd (hX_del.memAtTimeL2 le_rfl) (hX_del.memAtTimeL2 le_rfl)
        hX_del.memProgressiveL2 ((hvk k).sub hvStar) ((huk k).sub huStar)
        hX_del.memProgressiveL2 ((hvk k).sub hvStar) ((huk k).sub huStar) 1 one_pos
      have hself_eq : forwardCostFunctional hSW T c w lam 0 (uk k - uStar) (vk k - vStar) =
          (1 / 2 : ℝ) * forwardCostBilinOfQuad P T w lam
            (forwardStateX hSW T c 0 (uk k - uStar) (vk k - vStar)) (vk k - vStar) (uk k - uStar)
            (forwardStateX hSW T c 0 (uk k - uStar) (vk k - vStar)) (vk k - vStar)
            (uk k - uStar) := by
        simp only [forwardCostFunctional_def, forwardCostOfTriple_def, forwardCostBilinOfQuad_def,
          quadraticCostBilinOfTriple_def, zero_matVecMul, inner_zero_left, integral_zero, zero_add,
          runningQuadForm_eq_runningBilinForm, add_assoc]
      have he_del := hstate_en (memAtTimeL2_zero ℱ P 0) ((huk k).sub huStar) ((hvk k).sub hvStar)
      have hz0 : ∫ ω, ‖(0 : Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P = 0 := by simp
      rw [hz0, zero_add] at he_del
      let E_del : ℝ := ∫ ω, ‖forwardStateX hSW T c 0 (uk k - uStar) (vk k - vStar) T ω‖ ^ 2 ∂P +
        expectedTimeEnergy P T (forwardStateX hSW T c 0 (uk k - uStar) (vk k - vStar)) +
        expectedTimeEnergy P T (vk k - vStar) + expectedTimeEnergy P T (uk k - uStar)
      let duv : ℝ := expectedTimeEnergy P T (uk k - uStar) + expectedTimeEnergy P T (vk k - vStar)
      have he_del' : E_del ≤ (K_sde + 1) * duv := he_del
      have h1_star : C_B * (1 / (2 * r₁)) * E_star < ε / 4 := by
        have h1 : C_B * (1 / (2 * r₁)) * (E_star + 1) = ε / 4 := by
          dsimp only [r₁]; field_simp [hCB.ne', hε.ne']; ring
        have hpos : 0 < C_B * (1 / (2 * r₁)) := by positivity
        linarith
      have hself_bd : |forwardCostFunctional hSW T c w lam 0 (uk k - uStar) (vk k - vStar)| ≤
          (1 / 2 : ℝ) * C_B * (K_sde + 1) * duv := by
        have hq : |forwardCostBilinOfQuad P T w lam
            (forwardStateX hSW T c 0 (uk k - uStar) (vk k - vStar)) (vk k - vStar) (uk k - uStar)
            (forwardStateX hSW T c 0 (uk k - uStar) (vk k - vStar)) (vk k - vStar)
            (uk k - uStar)| ≤ C_B * E_del :=
          hb_quad.trans_eq (by ring)
        calc |forwardCostFunctional hSW T c w lam 0 (uk k - uStar) (vk k - vStar)|
            = (1 / 2 : ℝ) * |forwardCostBilinOfQuad P T w lam
                (forwardStateX hSW T c 0 (uk k - uStar) (vk k - vStar)) (vk k - vStar)
                (uk k - uStar) (forwardStateX hSW T c 0 (uk k - uStar) (vk k - vStar))
                (vk k - vStar) (uk k - uStar)| := by
              rw [hself_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          _ ≤ (1 / 2 : ℝ) * (C_B * E_del) := mul_le_mul_of_nonneg_left hq (by positivity)
          _ ≤ (1 / 2 : ℝ) * (C_B * ((K_sde + 1) * duv)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_del' hCB.le) (by positivity)
          _ = (1 / 2 : ℝ) * C_B * (K_sde + 1) * duv := by ring
      have hcross_bd' : |forwardCostBilinOfQuad P T w lam
            (forwardStateX hSW T c 0 (uk k - uStar) (vk k - vStar)) (vk k - vStar) (uk k - uStar)
            (forwardStateX hSW T c ξ uStar vStar) vStar uStar| ≤
          C_B * (r₁ / 2) * (K_sde + 1) * duv + ε / 4 := by
        have hc1 : C_B * (r₁ / 2 * E_del + 1 / (2 * r₁) * E_star) =
            C_B * (r₁ / 2) * E_del + C_B * (1 / (2 * r₁)) * E_star := by ring
        have hc2 : C_B * (r₁ / 2) * E_del ≤ C_B * (r₁ / 2) * ((K_sde + 1) * duv) :=
          mul_le_mul_of_nonneg_left he_del' (by positivity)
        have hc3 : C_B * (r₁ / 2) * ((K_sde + 1) * duv) =
            C_B * (r₁ / 2) * (K_sde + 1) * duv := by ring
        have hc_base : |forwardCostBilinOfQuad P T w lam
            (forwardStateX hSW T c 0 (uk k - uStar) (vk k - vStar)) (vk k - vStar) (uk k - uStar)
            (forwardStateX hSW T c ξ uStar vStar) vStar uStar| ≤
            C_B * (r₁ / 2 * E_del + 1 / (2 * r₁) * E_star) := hb_cross
        linarith
      rw [Real.dist_eq, hexp]
      have htri := abs_add_le
        (forwardCostBilinOfQuad P T w lam
          (forwardStateX hSW T c 0 (uk k - uStar) (vk k - vStar)) (vk k - vStar) (uk k - uStar)
          (forwardStateX hSW T c ξ uStar vStar) vStar uStar)
        (forwardCostFunctional hSW T c w lam 0 (uk k - uStar) (vk k - vStar))
      have hduv_lt : duv < ε / (2 * M₁) := by
        have h_half : ε / (4 * M₁) + ε / (4 * M₁) = ε / (2 * M₁) := by
          field_simp [hM₁.ne']; ring
        dsimp only [duv]; linarith [hdu_k, hdv_k, h_half]
      have hM_mul : M₁ * duv < M₁ * (ε / (2 * M₁)) := mul_lt_mul_of_pos_left hduv_lt hM₁
      have hM_eq : M₁ * (ε / (2 * M₁)) = ε / 2 := by field_simp [hM₁.ne']
      have hM_expand : C_B * (r₁ / 2) * (K_sde + 1) * duv +
          (1 / 2 : ℝ) * C_B * (K_sde + 1) * duv ≤ M₁ * duv := by
        have hduv_nn : 0 ≤ duv := add_nonneg (expectedTimeEnergy_nonneg P T (uk k - uStar))
          (expectedTimeEnergy_nonneg P T (vk k - vStar))
        dsimp only [M₁]; linarith
      linarith
    have hV_eq : forwardCostFunctional hSW T c w lam ξ uStar vStar = V := by
      apply le_antisymm
      · have h_rhs_tend : Tendsto (fun k : ℕ ↦ V + (ρ / 16 : ℝ) * (1 / 4 : ℝ) ^ k)
            atTop (𝓝 V) := by
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)))
        exact le_of_tendsto_of_tendsto hJk_tend h_rhs_tend (.of_forall fun k ↦ (hJk k).le)
      · exact csInf_le hS_bdd ⟨uStar, vStar, huStar, hvStar, rfl⟩
    have hopt : IsForwardOptimalControl hSW T c w lam ξ uStar vStar :=
      ⟨huStar, hvStar, fun u v hu hv ↦ hV_eq ▸ csInf_le hS_bdd ⟨u, v, hu, hv, rfl⟩⟩
    refine ⟨uStar, vStar, hopt, fun u' v' hopt' ↦ ?_⟩
    have hpara := forwardCostFunctional_parallelogram hSW hc hw lam hξ hopt'.1 hopt'.2.1
      huStar hvStar
    have hV_bar : V ≤ forwardCostFunctional hSW T c w lam ξ
        (fun t ω ↦ (1 / 2 : ℝ) • (u' t ω + uStar t ω))
        (fun t ω ↦ (1 / 2 : ℝ) • (v' t ω + vStar t ω)) :=
      csInf_le hS_bdd ⟨_, _, (hopt'.1.add huStar).smul (1 / 2 : ℝ),
        (hopt'.2.1.add hvStar).smul (1 / 2 : ℝ), rfl⟩
    have hcoerc := (hconv lam hlam).1
      (fun t ω ↦ (1 / 2 : ℝ) • (u' t ω - uStar t ω))
      (fun t ω ↦ (1 / 2 : ℝ) • (v' t ω - vStar t ω))
      ((hopt'.1.sub huStar).smul (1 / 2 : ℝ)) ((hopt'.2.1.sub hvStar).smul (1 / 2 : ℝ))
    have hsc_u : expectedTimeEnergy P T
        (fun t ω ↦ (1 / 2 : ℝ) • (u' t ω - uStar t ω)) =
        (1 / 4 : ℝ) * expectedTimeEnergy P T (u' - uStar) := by
      simp only [expectedTimeEnergy_apply, Pi.sub_apply, norm_smul, Real.norm_of_nonneg
        (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, integral_const_mul]; norm_num
    have hsc_v : expectedTimeEnergy P T
        (fun t ω ↦ (1 / 2 : ℝ) • (v' t ω - vStar t ω)) =
        (1 / 4 : ℝ) * expectedTimeEnergy P T (v' - vStar) := by
      simp only [expectedTimeEnergy_apply, Pi.sub_apply, norm_smul, Real.norm_of_nonneg
        (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, integral_const_mul]; norm_num
    rw [hsc_u, hsc_v] at hcoerc
    have h_eq1 : forwardCostFunctional hSW T c w lam ξ u' v' = V := by
      rw [← hV_eq]; exact le_antisymm (hopt'.2.2 uStar vStar huStar hvStar)
        (hopt.2.2 u' v' hopt'.1 hopt'.2.1)
    have hle0 : expectedTimeEnergy P T (u' - uStar) + expectedTimeEnergy P T (v' - vStar) ≤ 0 := by
      nlinarith
    exact ⟨ae_eq_of_expectedTimeEnergy_sub_le_zero hopt'.1 huStar
        (by linarith [expectedTimeEnergy_nonneg P T (v' - vStar)]),
      ae_eq_of_expectedTimeEnergy_sub_le_zero hopt'.2.1 hvStar
        (by linarith [expectedTimeEnergy_nonneg P T (u' - uStar)])⟩
  refine ⟨hexist, fun hG hGTilde ξ hξ ↦ ?_⟩
  obtain ⟨uStar, vStar, hopt, _⟩ := hexist ξ hξ
  rw [forwardValueFunction_eq_of_isForwardOptimalControl hopt]
  have hc0 := (hconv lam hlam).2 hG hGTilde ξ hξ uStar vStar hopt.1 hopt.2.1
  have hu_nn := expectedTimeEnergy_nonneg P T uStar
  have hv_nn := expectedTimeEnergy_nonneg P T vStar
  nlinarith

end ForwardConnection

end Papers.arxiv_2412_20650

end

