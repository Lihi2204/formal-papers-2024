module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2410_09214.TraceParallelSlices
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Papers.arxiv_2410_09214.CubeSkeleton
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Coarea Reconstruction and Averaged Collar Normal-Trace Limits (Theorems 4.1 & 4.4)

This module formalizes Section 4 (lines 1571–1798) of Gui-Qiang G. Chen, Christopher Irving, and
Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), building on `BoundaryDistPairing` and `TraceParallelSlices` under standard
Lean axioms.

## Main declarations & source correspondence

- Lines 1591–1743 (`\label{thm:reconstruct_normaltrace}`, `\label{eq:disint_equality}`,
  `\label{eq:tau_weak_1}`, `\label{eq:almost_tausing}`):
  `realSingularMeasurePart_anzellottiPairingFrontierDist_eq_zero`,
  `absolutelyContinuous_tau_anzellottiPairingFrontierDist`,
  `variation_anzellottiPairingFrontierDist_levelSet_eq_zero`,
  `integrableOn_integral_parallelTraceMeasure`, `integral_Ioi_parallelTraceMeasure_eq`,
  `integrableOn_normalTraceW1Infty_parallelSet`, and `integral_Ioi_normalTraceW1Infty_parallelSet`.
- Lines 1753–1797 (`\label{thm:averaged_trace}`, `\label{eq:normaltrace_averaged_limit}`,
  `\label{eq:diff_disint_prelimit}`): `setIntegral_collar_anzellottiPairingFrontierDist_eq`,
  `tendsto_averaged_collar_anzellottiPairingFrontierDist`, `collarPairingMeasure`,
  `tendsto_integral_collarPairingMeasure_c1`,
  `existsUnique_hasNormalTraceMeasure_of_collarLimInf_lt_top`,
  `existsUnique_hasNormalTraceMeasure_of_liminf_lt_top`, and
  `tendsto_integral_collarPairingMeasure_of_bounded`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

section Helpers
variable {n : ℕ}

private lemma enorm_integral_mulRR_le_variation (σ : SignM n) {φ : Euc (Fin n) → ℝ}
    (h1 : ∀ x, |φ x| ≤ 1) : ‖∫ᵛ x, φ x ∂[mulRR; σ]‖ₑ ≤ σ.variation univ := by
  have hop : ‖mulRR‖ₑ ≤ 1 := by simp [← ofReal_norm]
  calc ‖∫ᵛ x, φ x ∂[mulRR; σ]‖ₑ
      ≤ 1 * ‖mulRR‖ₑ * σ.variation univ :=
        VectorMeasure.eNorm_integral_le_of_eNorm_le_const (ae_of_all _ fun x ↦ by
          rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_le_one]; exact h1 x)
    _ ≤ 1 * 1 * σ.variation univ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop zero_le_one) (by positivity)
    _ = σ.variation univ := by rw [one_mul, one_mul]

private lemma polarDecomposition_ae (ν : SignM n) :
    ∃ D₁ : Euc (Fin n) → ℝ, Measurable D₁ ∧ (∀ x, |D₁ x| = 1) ∧
      D₁ =ᵐ[ν.variation] ν.rnDeriv ν.variation ∧ ν.variation.withDensityᵥ D₁ = ν := by
  let m := ν.variation; let g_rn := ν.rnDeriv m
  have hg_meas : Measurable g_rn := SignedMeasure.measurable_rnDeriv ν m
  let A₁ : Set (Euc (Fin n)) := {x | |g_rn x| = 1}
  have hA₁ : MeasurableSet A₁ :=
    (continuous_abs.measurable.comp hg_meas) (measurableSet_singleton 1)
  classical
  let D₁ : Euc (Fin n) → ℝ := A₁.piecewise g_rn (fun _ ↦ 1)
  have hD₁_ae : D₁ =ᵐ[m] g_rn :=
    ((VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν).mono fun x hx ↦ by
      rwa [VectorMeasure.scalarRNDeriv_real, Real.norm_eq_abs] at hx).mono
      fun x (hx : x ∈ A₁) ↦ by simp [D₁, hx]
  refine ⟨D₁, hg_meas.piecewise hA₁ measurable_const, fun x ↦ ?_, hD₁_ae, ?_⟩
  · by_cases hx : x ∈ A₁
    · simp only [D₁, piecewise_eq_of_mem _ _ _ hx]; exact hx
    · simp [D₁, hx]
  · rw [WithDensityᵥEq.congr_ae hD₁_ae]
    exact SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation ν m Measure.AbsolutelyContinuous.rfl


end Helpers

/-! ### 3. Absolute continuity of `τ` and coarea reconstruction (Theorem 4.1,
`\label{thm:reconstruct_normaltrace}`) -/

section CoareaReconstruction
variable {n : ℕ}

private lemma weak_deriv_anzellottiPairingFrontierDist (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) (hfr : (frontier U).Nonempty)
    {g : Euc (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ Ioi 0) :
    -∫ᵛ x in U, deriv ψ (frontierDist U x) * g x ∂[mulRR; anzellottiPairingFrontierDist Ω F U] =
      ∫ᵛ x in U, ψ (frontierDist U x) * g x ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) F] +
        ∫ᵛ x in U, ψ (frontierDist U x) ∂[mulRR; F.withDensity (gradient g) (innerSL ℝ)] := by
  have hbdd_U : Bornology.IsBounded U :=
    (isCompactlyContained_iff_isBounded_and_closure_subset.mp hUΩ).1
  obtain ⟨δ, hδ, hδ_sub⟩ := hcψ.isCompact.exists_cthickening_subset_open isOpen_Ioi hsψ
  have hψ_zero {t : ℝ} (ht_le : t ≤ δ) : ψ t = 0 := by
    by_contra hne
    exact (lt_irrefl (0 : ℝ)) (hδ_sub (mem_cthickening_of_dist_le 0 t δ _ (subset_tsupport ψ hne)
      (by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (hsψ (subset_tsupport ψ hne))]
        exact ht_le)))
  let d_t := truncFrontierDist U
  have hd_univ := isBoundedLipschitzOn_truncFrontierDist univ U
  have hd_Ω := isBoundedLipschitzOn_truncFrontierDist (Ω : Set _) U
  have hg_Ω := isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set _) hg hcg
  let h₀ : Euc (Fin n) → ℝ := fun x ↦ ψ (d_t x) * g x
  have hh₀_univ : IsBoundedLipschitzOn univ h₀ :=
    (hd_univ.comp_contDiff hψ).mul (isBoundedLipschitzOn_of_contDiff_hasCompactSupport univ hg hcg)
  have hh₀_Ω : IsBoundedLipschitzOn (Ω : Set _) h₀ := (hd_Ω.comp_contDiff hψ).mul hg_Ω
  have hh₀_vanish {x : Euc (Fin n)} (hxU : x ∈ U) (hxnot : x ∉ parallelSet U (δ / 2)) :
      h₀ x = 0 := by
    have hle : frontierDist U x ≤ δ / 2 := not_lt.mp fun hgt ↦ hxnot
      (by rw [parallelSet_eq_setOf_frontierDist_gt (half_pos hδ) hfr]; exact ⟨hxU, hgt⟩)
    dsimp only [h₀, d_t]
    rw [truncFrontierDist_eq_of_mem_closure hbdd_U (subset_closure hxU),
      hψ_zero (hle.trans (by linarith)), zero_mul]
  let φ_t : Euc (Fin n) → ℝ := U.indicator h₀
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hh₀_univ.exists_nonneg_bound
  obtain ⟨K₀, hK₀⟩ := hh₀_univ.exists_lipschitzOnWith
  have hφ_t_bl : IsBoundedLipschitzOn (Ω : Set _) φ_t := by
    refine isBoundedLipschitzOn_iff.mpr ⟨⟨M₀, fun x _ ↦ by
      by_cases hx : x ∈ U
      · simp only [φ_t, indicator_of_mem hx]; exact hM₀ x (mem_univ x)
      · simp [φ_t, hx, hM₀_nn]⟩, ⟨K₀ + Real.toNNReal (M₀ * (2 / δ)),
        LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩⟩
    have hK_add (z w : Euc (Fin n)) (hz : z ∈ U) (hw : w ∉ U) :
        |h₀ z| ≤ ((K₀ + Real.toNNReal (M₀ * (2 / δ)) : ℝ≥0) : ℝ) * dist z w := by
      by_cases hzp : z ∈ parallelSet U (δ / 2)
      · rw [parallelSet_eq_setOf_frontierDist_gt (half_pos hδ) hfr] at hzp
        have h1 : 1 ≤ (2 / δ) * dist z w := by
          rw [div_mul_eq_mul_div, one_le_div hδ]
          linarith [hzp.2.le.trans (frontierDist_le_dist_of_notMem hU hz hw)]
        calc |h₀ z| ≤ M₀ * ((2 / δ) * dist z w) :=
              (hM₀ z (mem_univ z)).trans (by simpa using mul_le_mul_of_nonneg_left h1 hM₀_nn)
          _ ≤ ((K₀ + Real.toNNReal (M₀ * (2 / δ)) : ℝ≥0) : ℝ) * dist z w := by
            have hle_c : M₀ * (2 / δ) ≤ ((K₀ + Real.toNNReal (M₀ * (2 / δ)) : ℝ≥0) : ℝ) := by
              rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
              linarith [K₀.coe_nonneg]
            calc M₀ * ((2 / δ) * dist z w) = (M₀ * (2 / δ)) * dist z w := by ring
              _ ≤ ((K₀ + Real.toNNReal (M₀ * (2 / δ)) : ℝ≥0) : ℝ) * dist z w :=
                mul_le_mul_of_nonneg_right hle_c dist_nonneg
      · rw [hh₀_vanish hz hzp, abs_zero]; positivity
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · simp only [φ_t, indicator_of_mem hxU, indicator_of_mem hyU]
      refine (hK₀.dist_le_mul x (mem_univ x) y (mem_univ y)).trans (mul_le_mul_of_nonneg_right
        (by rw [NNReal.coe_add]; linarith [(Real.toNNReal (M₀ * (2 / δ))).coe_nonneg]) dist_nonneg)
    · simp only [φ_t, indicator_of_mem hxU, indicator_of_notMem hyU, Real.dist_eq, sub_zero]
      exact hK_add x y hxU hyU
    · simp only [φ_t, indicator_of_notMem hxU, indicator_of_mem hyU, Real.dist_eq, zero_sub,
        abs_neg]
      exact (hK_add y x hyU hxU).trans_eq (by rw [dist_comm])
    · simp only [φ_t, indicator_of_notMem hxU, indicator_of_notMem hyU, dist_self]; positivity
  let w := w1pTopOfBoundedLipschitz Ω hφ_t_bl
  have hw_eq : w1pTopRep Ω w = φ_t := funext fun x ↦
    (em (x ∈ (Ω : Set _))).elim (w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hφ_t_bl) fun hxΩ ↦
      (w1pTopRep_of_notMem Ω w hxΩ).trans
        (indicator_of_notMem (fun hxU ↦ hxΩ (hUΩ.subset hxU)) h₀).symm
  have hts_w : tsupport (w1pTopRep Ω w) ⊆ U := by
    rw [hw_eq]
    refine (closure_minimal (fun x hx ↦ ?_) isClosed_closure).trans
      (closure_parallelSet_subset hU (half_pos hδ))
    by_cases hxU : x ∈ U
    · exact subset_closure (by_contra fun hnp ↦ hx (by simp [φ_t, hxU, hh₀_vanish hxU hnp]))
    · exact False.elim (hx (by simp [φ_t, hxU]))
  have htr0 := normalTraceW1Infty_eq_zero_of_disjoint_tsupport_frontier Ω hF hU.measurableSet hUΩ
    (u := w) (disjoint_left.mpr fun _ hm hxfr ↦ (hU.frontier_eq ▸ hxfr).2 (hts_w hm))
  rw [normalTraceW1Infty_eq_neg_integral_sub] at htr0
  have hdiv_term : ∫ᵛ x in U, w1pTopRep Ω w x ∂[mulRR; divMeasure (Ω : Set _) F] =
      ∫ᵛ x in U, ψ (frontierDist U x) * g x ∂[mulRR; divMeasure (Ω : Set _) F] := by
    rw [hw_eq]
    exact VectorMeasure.setIntegral_congr_fun fun x hxU ↦ by
      simp [φ_t, hxU, h₀, d_t, truncFrontierDist_eq_of_mem_closure hbdd_U (subset_closure hxU)]
  have hanz_val : (anzellottiPairing Ω F w) U = (anzellottiPairingLip Ω F hh₀_Ω) U := by
    have hres := anzellottiPairing_restrict_eq_of_eqOn Ω hF hU hUΩ.subset
      (u₁ := w) (u₂ := w1pTopOfBoundedLipschitz Ω hh₀_Ω) fun x hxU ↦ by
        rw [hw_eq, w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hh₀_Ω (hUΩ.subset hxU)]
        exact indicator_of_mem hxU h₀
    simpa [anzellottiPairingLip_def, VectorMeasure.restrict_apply _ hU.measurableSet
      MeasurableSet.univ] using congrArg (fun σ : SignM n ↦ σ univ) hres
  have hg_anz : anzellottiPairingLip Ω F hg_Ω = F.withDensity (gradient g) (innerSL ℝ) := by
    rw [anzellottiPairingLip_def]
    exact anzellottiPairing_eq_withDensity_of_contDiff Ω hF hg
      (value_w1pTopOfBoundedLipschitz_ae Ω hg_Ω)
  obtain ⟨Bψ, _, hBψ⟩ := (hd_Ω.comp_contDiff hψ).exists_nonneg_bound
  have hint_ψ : (F.withDensity (gradient g) (innerSL ℝ)).Integrable
      ((Ω : Set _).indicator (ψ ∘ d_t)) :=
    integrable_of_bdd_indicator_open Ω.isOpen
      (hψ.continuous.comp (lipschitzWith_truncFrontierDist U).continuous).continuousOn Bψ hBψ
  obtain ⟨Bd, hBd⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := frontierDistBound U)).image
    (hψ.continuous_deriv le_rfl).norm).bddAbove
  have hdψ_bdd (x : Euc (Fin n)) : |(Ω : Set _).indicator (deriv ψ ∘ d_t) x| ≤ max Bd 0 := by
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      exact ((Real.norm_eq_abs _).symm.trans_le
        (hBd ⟨d_t x, truncFrontierDist_mem_Icc U x, rfl⟩)).trans (le_max_left _ _)
    · simp [hx]
  have hdψ_meas : Measurable ((Ω : Set _).indicator (deriv ψ ∘ d_t)) :=
    measurable_indicator_of_continuousOn_open Ω.isOpen
      ((hψ.continuous_deriv le_rfl).comp
        (lipschitzWith_truncFrontierDist U).continuous).continuousOn
  have hint_dψ :
      (anzellottiPairingLip Ω F hd_Ω).Integrable ((Ω : Set _).indicator (deriv ψ ∘ d_t)) :=
    Integrable.of_bound hdψ_meas.aestronglyMeasurable (max Bd 0)
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hdψ_bdd x))
  obtain ⟨Bg, _, hBg⟩ := hg_Ω.exists_nonneg_bound
  have hint_gd : (anzellottiPairingLip Ω F hd_Ω).Integrable
      ((Ω : Set _).indicator g * (Ω : Set _).indicator (deriv ψ ∘ d_t)) :=
    Integrable.of_bound ((measurable_indicator_of_continuousOn_open Ω.isOpen
      hg.continuous.continuousOn).mul hdψ_meas).aestronglyMeasurable (Bg * max Bd 0)
      (ae_of_all _ fun x ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ?_ (hdψ_bdd x) (abs_nonneg _) (by positivity)
        by_cases hx : x ∈ Ω
        · rw [indicator_of_mem hx]; exact hBg x hx
        · rw [indicator_of_notMem hx, abs_zero]; positivity)
  have ht1_eq : signedSmul ((Ω : Set _).indicator (ψ ∘ d_t))
      (F.withDensity (gradient g) (innerSL ℝ)) U =
      ∫ᵛ x in U, ψ (frontierDist U x) ∂[mulRR; F.withDensity (gradient g) (innerSL ℝ)] := by
    rw [signedSmul_apply hint_ψ]
    exact VectorMeasure.setIntegral_congr_fun fun x hxU ↦ by
      simp [hUΩ.subset hxU, d_t, truncFrontierDist_eq_of_mem_closure hbdd_U (subset_closure hxU)]
  have ht2_eq : signedSmul ((Ω : Set _).indicator g)
      (signedSmul ((Ω : Set _).indicator (deriv ψ ∘ d_t)) (anzellottiPairingLip Ω F hd_Ω)) U =
      ∫ᵛ x in U, deriv ψ (frontierDist U x) * g x
        ∂[mulRR; anzellottiPairingFrontierDist Ω F U] := by
    rw [signedSmul_signedSmul hint_dψ, signedSmul_apply hint_gd,
      anzellottiPairingFrontierDist_eq_restrict_of_isBounded Ω F hbdd_U,
      VectorMeasure.restrict_restrict _ hU.measurableSet hU.measurableSet, inter_self]
    exact VectorMeasure.setIntegral_congr_fun fun x hxU ↦ by
      simp [hUΩ.subset hxU, d_t, truncFrontierDist_eq_of_mem_closure hbdd_U (subset_closure hxU),
        mul_comm]
  rw [hanz_val, anzellottiPairingLip_mul Ω hF (hd_Ω.comp_contDiff hψ) hg_Ω, hg_anz,
    anzellottiPairingLip_comp_contDiff Ω hF hψ hd_Ω, add_apply, ht1_eq, ht2_eq, hdiv_term] at htr0
  linarith [htr0]

private lemma ae_slice_integral_c1_eq_zero_of_weak_deriv (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) (hfr : (frontier U).Nonempty)
    {τ : Measure ℝ} {μSlice : ℝ → SignM n}
    (hdis : IsLevelSetDisintegration U (anzellottiPairingFrontierDist Ω F U) τ μSlice)
    {g : Euc (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g) :
    ∀ᵐ t ∂realSingularMeasurePart volume τ, ∫ᵛ x, g x ∂[mulRR; μSlice t] = 0 := by
  let μ := anzellottiPairingFrontierDist Ω F U
  let _ : IsFiniteMeasure τ := hdis.isFiniteMeasure_tau
  have hU_ne : U.Nonempty := by rw [nonempty_iff_ne_empty]; rintro rfl; simp at hfr
  have hU_univ : U ≠ Set.univ := by rintro rfl; simp at hfr
  obtain ⟨Mg, hMg⟩ := hg.continuous.norm.bddAbove_range_of_hasCompactSupport hcg.norm
  have hg_bdd (x : Euc (Fin n)) : |g x| ≤ max Mg 0 :=
    ((Real.norm_eq_abs _).symm.trans_le (hMg ⟨x, rfl⟩)).trans (le_max_left _ _)
  let fg : ℝ → ℝ := fun t ↦ ∫ᵛ x, g x ∂[mulRR; μSlice t]
  have hfg_meas : Measurable fg :=
    hdis.measurable_integral hg.continuous.measurable ⟨max Mg 0, hg_bdd⟩
  have hfg_int : Integrable fg τ := Integrable.of_bound hfg_meas.aestronglyMeasurable (max Mg 0)
    ((hdis.ae_variation_eq_one hU).mono fun t ⟨_, hv1⟩ ↦
      (Real.norm_eq_abs _).trans_le
        (abs_slice_integral_le hv1 (le_max_right _ _) (ae_of_all _ hg_bdd)))
  let τg : SignedMeasure ℝ := τ.withDensityᵥ fg
  have hτg_compl : τg.variation (Ioi (0 : ℝ))ᶜ = 0 := by
    rw [Measure.variation_withDensityᵥ hfg_int, withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_eq_zero.mpr (isMeasureConcentratedOn_iff.mp hdis.concentrated_tau),
      lintegral_zero_measure]
  let lam : SignM n :=
    (signedSmul g (divMeasure (Ω : Set _) F) + F.withDensity (gradient g) (innerSL ℝ)).restrict U
  obtain ⟨σg, lamSlice, hdis_l⟩ := exists_isLevelSetDisintegration hU hU_ne hU_univ lam
    (isConcentratedOn_restrict_self _ hU.measurableSet)
  let _ : IsFiniteMeasure σg := hdis_l.isFiniteMeasure_tau
  let fl : ℝ → ℝ := fun t ↦ ∫ᵛ _, (1 : ℝ) ∂[mulRR; lamSlice t]
  have hfl_int : Integrable fl σg := Integrable.of_bound
    (hdis_l.measurable_integral measurable_const ⟨1, fun _ ↦ by simp⟩).aestronglyMeasurable 1
    ((hdis_l.ae_variation_eq_one hU).mono fun t ⟨_, hv1⟩ ↦
      (Real.norm_eq_abs _).trans_le
        (abs_slice_integral_le hv1 zero_le_one (ae_of_all _ fun _ ↦ by simp)))
  let νg : SignedMeasure ℝ := σg.withDensityᵥ fl
  have hνg_compl : νg.variation (Ioi (0 : ℝ))ᶜ = 0 := by
    rw [Measure.variation_withDensityᵥ hfl_int, withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_eq_zero.mpr (isMeasureConcentratedOn_iff.mp hdis_l.concentrated_tau),
      lintegral_zero_measure]
  have hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
      -∫ᵛ t, deriv ψ t ∂[mulRR; τg] = ∫ᵛ t, ψ t ∂[mulRR; νg] := fun ψ hψ hcψ hsψ ↦ by
    have hc_dψ : HasCompactSupport (deriv ψ) :=
      hcψ.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun t ht ↦ by_contra fun h ↦
        ht ((notMem_tsupport_iff_eventuallyEq.mp h).deriv_eq.trans (by simp)))
      (isClosed_tsupport ψ))
    obtain ⟨Md, hMd⟩ :=
      (hψ.continuous_deriv le_rfl).norm.bddAbove_range_of_hasCompactSupport hc_dψ.norm
    obtain ⟨Mψ, hMψ⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hcψ.norm
    have hlhs : ∫ᵛ t, deriv ψ t ∂[mulRR; τg] =
        ∫ᵛ x in U, deriv ψ (frontierDist U x) * g x ∂[mulRR; μ] := by
      rw [VectorMeasure.integral_mul_withDensityᵥ hfg_int]
      have hd_eq := hdis.integral_eq
        (((hψ.continuous_deriv le_rfl).comp (continuous_frontierDist U)).measurable.mul
          hg.continuous.measurable) ⟨max Md 0 * max Mg 0, fun x ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [abs_mul]
          exact mul_le_mul (((Real.norm_eq_abs _).symm.trans_le (hMd ⟨_, rfl⟩)).trans
            (le_max_left _ _)) (hg_bdd x) (abs_nonneg _) (le_max_right _ _)⟩
      rw [VectorMeasure.integral_indicator hU.measurableSet] at hd_eq
      change ∫ t, deriv ψ t * fg t ∂τ = _
      have hd_eq' : ∫ᵛ x in U, deriv ψ (frontierDist U x) * g x ∂[mulRR; μ] =
          ∫ t, ∫ᵛ x, deriv ψ (frontierDist U x) * g x ∂[mulRR; μSlice t] ∂τ := hd_eq
      rw [hd_eq']
      refine integral_congr_ae (hdis.ae_slice.mono fun t ⟨_, hconc, _⟩ ↦ ?_)
      have hcongr : (fun x ↦ deriv ψ (frontierDist U x) * g x) =ᵐ[(μSlice t).variation]
          fun x ↦ deriv ψ t • g x :=
        (measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc)).mono
          fun x hx ↦ by dsimp only; rw [(not_not.mp hx).2, smul_eq_mul]
      change deriv ψ t * ∫ᵛ x, g x ∂[mulRR; μSlice t] =
        ∫ᵛ x, deriv ψ (frontierDist U x) * g x ∂[mulRR; μSlice t]
      rw [VectorMeasure.integral_congr_ae hcongr, VectorMeasure.integral_fun_smul, smul_eq_mul]
    have hrhs : ∫ᵛ t, ψ t ∂[mulRR; νg] =
        ∫ᵛ x in U, ψ (frontierDist U x) * g x ∂[mulRR; divMeasure (Ω : Set _) F] +
          ∫ᵛ x in U, ψ (frontierDist U x) ∂[mulRR; F.withDensity (gradient g) (innerSL ℝ)] := by
      rw [VectorMeasure.integral_mul_withDensityᵥ hfl_int]
      have hψd_cont : Continuous (fun x ↦ ψ (frontierDist U x)) :=
        hψ.continuous.comp (continuous_frontierDist U)
      have hψd_bdd (x : Euc (Fin n)) : |ψ (frontierDist U x)| ≤ max Mψ 0 :=
        ((Real.norm_eq_abs _).symm.trans_le (hMψ ⟨_, rfl⟩)).trans (le_max_left _ _)
      have hd_eq := hdis_l.integral_eq hψd_cont.measurable ⟨max Mψ 0, hψd_bdd⟩
      rw [VectorMeasure.integral_indicator hU.measurableSet] at hd_eq
      have hlam_eq : ∫ᵛ x in U, ψ (frontierDist U x) ∂[mulRR; lam] = ∫ t, ψ t * fl t ∂σg := by
        rw [hd_eq]
        refine integral_congr_ae (hdis_l.ae_slice.mono fun t ⟨_, hconc, _⟩ ↦ ?_)
        have hcongr :
            (fun x ↦ ψ (frontierDist U x)) =ᵐ[(lamSlice t).variation] fun _ ↦ ψ t • (1 : ℝ) :=
          (measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc)).mono
            fun x hx ↦ by dsimp only; rw [(not_not.mp hx).2, smul_eq_mul, mul_one]
        change ∫ᵛ (x : Euc (Fin n)), ψ (frontierDist U x) ∂[mulRR; lamSlice t] =
          ψ t * ∫ᵛ _, (1 : ℝ) ∂[mulRR; lamSlice t]
        rw [VectorMeasure.integral_congr_ae hcongr, VectorMeasure.integral_fun_smul, smul_eq_mul]
      rw [← hlam_eq]; change ∫ᵛ x in U, ψ (frontierDist U x) ∂[mulRR; ((signedSmul g
        (divMeasure (Ω : Set _) F) + F.withDensity (gradient g) (innerSL ℝ)).restrict U)] = _
      rw [VectorMeasure.restrict_restrict _ hU.measurableSet hU.measurableSet, inter_self,
        VectorMeasure.restrict_add, VectorMeasure.integral_add_vectorMeasure
          (Integrable.of_bound hψd_cont.aestronglyMeasurable (max Mψ 0)
            (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hψd_bdd x)))
          (Integrable.of_bound hψd_cont.aestronglyMeasurable (max Mψ 0)
            (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hψd_bdd x)))]
      congr 1
      rw [← VectorMeasure.integral_indicator hU.measurableSet,
        integral_signedSmul (hg.continuous.integrable_of_hasCompactSupport hcg),
        ← VectorMeasure.integral_indicator hU.measurableSet]
      exact VectorMeasure.integral_congr_ae
        (ae_of_all _ fun x ↦ by by_cases hx : x ∈ U <;> simp [hx])
    rw [hlhs, hrhs]
    exact weak_deriv_anzellottiPairingFrontierDist Ω hF hU hUΩ hfr hg hcg hψ hcψ hsψ
  have hac : τg.variation ≪ volume :=
    (exists_bv_density_of_distributional_deriv_eq τg νg hτg_compl hνg_compl hweak).1.trans
      Measure.restrict_le_self.absolutelyContinuous
  have hms := Measure.mutuallySingular_singularPart τ volume
  have hS_compl : τg.variation hms.nullSetᶜ = 0 := hac hms.measure_compl_nullSet
  rw [Measure.variation_withDensityᵥ hfg_int, withDensity_apply _ hms.measurableSet_nullSet.compl]
    at hS_compl
  have h1 : ∫⁻ t in hms.nullSetᶜ, ‖fg t‖ₑ ∂(realSingularMeasurePart volume τ) = 0 :=
    nonpos_iff_eq_zero.mp <| (lintegral_mono' (Measure.restrict_mono subset_rfl
      (realSingularMeasurePart_eq_singularPart volume τ ▸ Measure.singularPart_le τ volume))
      le_rfl).trans_eq hS_compl
  have h2 : ∫⁻ t in hms.nullSet, ‖fg t‖ₑ ∂(realSingularMeasurePart volume τ) = 0 := by
    rw [realSingularMeasurePart_eq_singularPart volume τ,
      Measure.restrict_eq_zero.mpr hms.measure_nullSet, lintegral_zero_measure]
  have hsum := lintegral_add_compl (f := fun t ↦ ‖fg t‖ₑ) (μ := realSingularMeasurePart volume τ)
    hms.measurableSet_nullSet
  rw [h2, h1, add_zero] at hsum
  exact ((lintegral_eq_zero_iff hfg_meas.eNorm).mp hsum.symm).mono fun _ ht ↦ eNorm_eq_zero.mp ht

/-- **Theorem 4.1(a) (`\label{thm:reconstruct_normaltrace}`, `main.tex` lines 1615 & 1646–1732)**:
for any $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$, open $U \Subset \Omega$, and level-set
disintegration $(\tau, \mu_t)$ of `anzellottiPairingFrontierDist Ω F U`, the singular part
`realSingularMeasurePart volume τ` vanishes identically. -/
theorem realSingularMeasurePart_anzellottiPairingFrontierDist_eq_zero
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {τ : Measure ℝ}
    {μSlice : ℝ → SignM n}
    (hdis : IsLevelSetDisintegration U (anzellottiPairingFrontierDist Ω F U) τ μSlice) :
    realSingularMeasurePart volume τ = 0 := by
  let μ := anzellottiPairingFrontierDist Ω F U
  let _ : IsFiniteMeasure τ := hdis.isFiniteMeasure_tau
  let τSing : Measure ℝ := realSingularMeasurePart volume τ
  have hτSing_eq : τSing = τ.singularPart volume := realSingularMeasurePart_eq_singularPart volume τ
  let _ : IsFiniteMeasure τSing :=
    hτSing_eq ▸ isFiniteMeasure_of_le τ (Measure.singularPart_le τ volume)
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
  · have hτ0 : τ = 0 := by
      have := hdis.tau_eq_map_variation hU
      rw [anzellottiPairingFrontierDist_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ.subset hfr_emp]
        at this
      simpa using this
    change τSing = 0; rw [hτSing_eq, hτ0, Measure.singularPart_zero]
  · have hμ_conc : IsConcentratedOn μ U :=
      isConcentratedOn_anzellottiPairingFrontierDist Ω F hU.measurableSet
    obtain ⟨D₁, hD₁_meas, hD₁_abs, hD₁_ae, _⟩ := polarDecomposition_ae μ
    have hD₁_polar : D₁ =ᵐ[μ.variation] signedMeasureDensity μ.variation μ :=
      hD₁_ae.trans (signedMeasureDensity_ae_eq_rnDeriv μ.variation μ).symm
    let κ₀ : Kernel ℝ (Euc (Fin n)) :=
      ⟨fun t ↦ (μSlice t).variation, Measure.measurable_of_measurable_coe _ fun _ hB ↦
        hdis.measurable_variation_apply hB⟩
    have hκ_bind : κ₀ ∘ₘ τ = μ.variation := by
      ext B hB
      rw [Measure.bind_apply hB κ₀.aemeasurable, ← measure_inter_add_sdiff B hU.measurableSet,
        inter_comm B U, measure_mono_null (fun _ (hx : _ ∈ B \ U) ↦ hx.2)
          (isConcentratedOn_iff.mp hμ_conc), add_zero, hdis.variation_apply_eq hB]; rfl
    obtain ⟨Z, hZ_sub, hZ_meas, hZ_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hD₁_polar)
    have hZ_slice : ∀ᵐ t ∂τ, D₁ =ᵐ[(μSlice t).variation] signedMeasureDensity μ.variation μ := by
      have hlint : ∫⁻ t, (μSlice t).variation Z ∂τ = 0 := by
        rw [← hκ_bind, Measure.bind_apply hZ_meas κ₀.aemeasurable] at hZ_null; exact hZ_null
      filter_upwards [(lintegral_eq_zero_iff (hdis.measurable_variation_apply hZ_meas)).mp hlint]
        with t htZ
      exact ae_iff.mpr (measure_mono_null hZ_sub htZ)
    have hae_D₁_one : ∀ᵐ t ∂τ, ∫ᵛ x, D₁ x ∂[mulRR; μSlice t] = 1 := by
      filter_upwards [hdis.ae_variation_eq_one hU, hZ_slice,
        ae_signedMeasureDensity_slice_eq hU hμ_conc hdis] with t ⟨_, hv1⟩ htZ hts
      let mt := (μSlice t).variation
      have hrn_eq : (μSlice t).rnDeriv mt =ᵐ[mt] D₁ :=
        ((signedMeasureDensity_ae_eq_rnDeriv mt (μSlice t)).symm.trans hts).trans htZ.symm
      have hprod : (fun x ↦ D₁ x * (μSlice t).rnDeriv mt x) =ᵐ[mt] fun _ ↦ (1 : ℝ) :=
        hrn_eq.mono fun x hx ↦ by
          dsimp only; rw [hx, ← abs_mul_abs_self (D₁ x), hD₁_abs x, mul_one]
      have hw_rec : mt.withDensityᵥ ((μSlice t).rnDeriv mt) = μSlice t :=
        SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation (μSlice t) mt
          Measure.AbsolutelyContinuous.rfl
      rw [← hw_rec, VectorMeasure.integral_mul_withDensityᵥ (SignedMeasure.integrable_rnDeriv _ _),
        integral_congr_ae hprod, integral_const, smul_eq_mul, mul_one, Measure.real_def,
        hv1, ENNReal.toReal_one]
    have huniv_zero : τSing univ = 0 := by
      refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      rw [zero_add]
      have hD₁_int : Integrable D₁ μ.variation := Integrable.of_bound hD₁_meas.aestronglyMeasurable
        1 (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x])
      obtain ⟨g, hcg, hg_cd, hg_err⟩ := MemLp.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
        (memLp_one_iff_integrable.mpr hD₁_int) (NNReal.coe_pos.mpr hε)
      have hae_sing : ∀ᵐ t ∂τSing, (1 : ℝ≥0∞) ≤ ∫⁻ x, ‖D₁ x - g x‖ₑ ∂(μSlice t).variation := by
        filter_upwards [hae_D₁_one.filter_mono (ae_mono (hτSing_eq ▸ Measure.singularPart_le τ
          volume)), ae_slice_integral_c1_eq_zero_of_weak_deriv Ω hF hU hUΩ hfr hdis
          (hg_cd.of_le (by simp)) hcg] with t ht1 htg
        have hsub1 : ∫ᵛ x, (D₁ x - g x) ∂[mulRR; μSlice t] = 1 := by
          rw [VectorMeasure.integral_fun_sub (Integrable.of_bound hD₁_meas.aestronglyMeasurable 1
              (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x]))
            (hg_cd.continuous.integrable_of_hasCompactSupport hcg), ht1, htg, sub_zero]
        have hop1 : ‖mulRR‖ₑ ≤ 1 := by simp [← ofReal_norm]
        calc (1 : ℝ≥0∞) = ‖∫ᵛ x, (D₁ x - g x) ∂[mulRR; μSlice t]‖ₑ := by rw [hsub1]; simp
          _ ≤ ‖mulRR‖ₑ * ∫⁻ x, ‖D₁ x - g x‖ₑ ∂(μSlice t).variation :=
              VectorMeasure.eNorm_integral_le_lintegral_eNorm
          _ ≤ 1 * ∫⁻ x, ‖D₁ x - g x‖ₑ ∂(μSlice t).variation :=
              mul_le_mul_of_nonneg_right hop1 (by positivity)
          _ = ∫⁻ x, ‖D₁ x - g x‖ₑ ∂(μSlice t).variation := one_mul _
      have hf_meas : Measurable (D₁ - g) := hD₁_meas.sub hg_cd.continuous.measurable
      have hsing_le_τ : τSing ≤ τ := hτSing_eq ▸ Measure.singularPart_le τ volume
      have hbind_eq : ∫⁻ t, (∫⁻ x, ‖(D₁ - g) x‖ₑ ∂(κ₀ t)) ∂τ =
          ∫⁻ x, ‖(D₁ - g) x‖ₑ ∂(κ₀ ∘ₘ τ) :=
        (Measure.lintegral_bind κ₀.aemeasurable hf_meas.eNorm.aemeasurable).symm
      have hl1 : τSing univ ≤ ∫⁻ t, (∫⁻ x, ‖(D₁ - g) x‖ₑ ∂(μSlice t).variation) ∂τSing := by
        simpa using lintegral_mono_ae hae_sing
      have hl2 : ∫⁻ t, (∫⁻ x, ‖(D₁ - g) x‖ₑ ∂(μSlice t).variation) ∂τSing ≤
          ∫⁻ t, (∫⁻ x, ‖(D₁ - g) x‖ₑ ∂(κ₀ t)) ∂τ := lintegral_mono' hsing_le_τ le_rfl
      have hl3 : ∫⁻ x, ‖(D₁ - g) x‖ₑ ∂μ.variation ≤ (ε : ℝ≥0∞) := by
        rw [← eLpNorm_one_eq_lintegral_eNorm hf_meas.aestronglyMeasurable]
        exact hg_err.trans_eq ENNReal.ofReal_coe_nnreal
      exact hl1.trans (hl2.trans (hbind_eq.symm ▸ (hκ_bind.symm ▸ hl3)))
    exact Measure.measure_univ_eq_zero.mp huniv_zero

/-- **Absolute continuity of the disintegration parameter (`τ ≪ volume`)** in Theorem 4.1. -/
theorem absolutelyContinuous_tau_anzellottiPairingFrontierDist
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {τ : Measure ℝ}
    {μSlice : ℝ → SignM n}
    (hdis : IsLevelSetDisintegration U (anzellottiPairingFrontierDist Ω F U) τ μSlice) :
    τ ≪ volume := by
  let _ : IsFiniteMeasure τ := hdis.isFiniteMeasure_tau
  rw [← Measure.singularPart_eq_zero τ volume, ← realSingularMeasurePart_eq_singularPart volume τ]
  exact realSingularMeasurePart_anzellottiPairingFrontierDist_eq_zero Ω hF hU hUΩ hdis

/-- Because `τ ≪ volume` is atomless, every positive level set `{x ∈ U | frontierDist U x = t}`
(`t > 0`) has zero `anzellottiPairingFrontierDist Ω F U`-total variation. -/
theorem variation_anzellottiPairingFrontierDist_levelSet_eq_zero
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {t : ℝ} (_ : 0 < t) :
    (anzellottiPairingFrontierDist Ω F U).variation {x ∈ U | frontierDist U x = t} = 0 := by
  obtain ⟨τ, μSlice, hdis⟩ :=
    exists_isLevelSetDisintegration_anzellottiPairingFrontierDist Ω hF hU hUΩ.subset
  have hτ0 : τ {t} = 0 :=
    (absolutelyContinuous_tau_anzellottiPairingFrontierDist Ω hF hU hUΩ hdis) Real.volume_singleton
  rwa [hdis.tau_eq_map_variation hU, Measure.map_apply (continuous_frontierDist U).measurable
    (measurableSet_singleton t), Measure.restrict_apply
    ((continuous_frontierDist U).measurable (measurableSet_singleton t)), inter_comm] at hτ0

/-- Integrability on `(0, ∞)` of `t ↦ ∫ᵛ x, φ x ∂[mulRR; parallelTraceMeasure Ω F U t]` for any
Borel function `φ` bounded on `U` (Theorem 4.1(c)). -/
theorem integrableOn_integral_parallelTraceMeasure (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {φ : Euc (Fin n) → ℝ}
    (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x ∈ U, |φ x| ≤ C) :
    IntegrableOn (fun t ↦ ∫ᵛ x, φ x ∂[mulRR; parallelTraceMeasure Ω F U t]) (Ioi 0) volume := by
  obtain ⟨C, hC⟩ := hbdd
  let dis := exists_isLevelSetDisintegration_anzellottiPairingFrontierDist Ω hF hU hUΩ.subset
  let μSlice := dis.choose_spec.choose; have hdis := dis.choose_spec.choose_spec
  have hint := (integrable_slice_mul_rnDeriv hU hdis (hφ.indicator hU.measurableSet)
    (le_max_right C 0) fun x ↦ by
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx]; exact (hC x hx).trans (le_max_left _ _)
      · simp [hx]).integrableOn (s := Ioi 0)
  refine hint.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [parallelTraceMeasure_eq_smul Ω hF hU hUΩ.subset ht,
    VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, mul_comm]
  exact congrArg (· * (dis.choose.rnDeriv volume t).toReal) <| VectorMeasure.integral_congr_ae
    ((measure_eq_zero_iff_ae_notMem.mp
      (isConcentratedOn_iff.mp (hdis.concentrated_levelSet ht))).mono
      fun x hx ↦ indicator_of_mem (not_not.mp hx).1 φ)

/-- **Theorem 4.1(c) (`\label{thm:reconstruct_normaltrace}`, bounded Borel coarea reconstruction,
`main.tex` lines 1599–1600)**: for any Borel function `φ` bounded on `U`,
$\int_0^\infty (\int_{\partial U^t} \varphi\,\mathrm{d}(\mathbf{F} \cdot \nu)_{\partial U^t})\,
\mathrm{d}t = \int_U \varphi\,\mathrm{d}(\overline{\nabla d_U \cdot \mathbf{F}} \mathbin{\llcorner}
U)$. -/
theorem integral_Ioi_parallelTraceMeasure_eq (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {φ : Euc (Fin n) → ℝ}
    (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x ∈ U, |φ x| ≤ C) :
    ∫ t in Ioi (0 : ℝ), (∫ᵛ x, φ x ∂[mulRR; parallelTraceMeasure Ω F U t]) ∂volume =
      ∫ᵛ x in U, φ x ∂[mulRR; anzellottiPairingFrontierDist Ω F U] := by
  let dis := exists_isLevelSetDisintegration_anzellottiPairingFrontierDist Ω hF hU hUΩ.subset
  let τ := dis.choose; let μSlice := dis.choose_spec.choose
  have hdis := dis.choose_spec.choose_spec; let _ : IsFiniteMeasure τ := hdis.isFiniteMeasure_tau
  have hτ_ac : τ = volume.withDensity (τ.rnDeriv volume) := by
    have h0 := realSingularMeasurePart_anzellottiPairingFrontierDist_eq_zero Ω hF hU hUΩ hdis
    rw [realSingularMeasurePart_eq_singularPart] at h0
    conv_lhs => rw [← τ.rnDeriv_add_singularPart volume, h0, add_zero]
  rw [hdis.setIntegral_eq_setIntegral_Ioi hU hφ hbdd]
  change ∫ t in Ioi (0 : ℝ), (∫ᵛ x, φ x ∂[mulRR; parallelTraceMeasure Ω F U t]) ∂volume =
    ∫ t in Ioi 0, ∫ᵛ x in {x ∈ U | frontierDist U x = t}, φ x ∂[mulRR; μSlice t] ∂τ
  conv_rhs => rw [hτ_ac]
  rw [withDensity_restrict_eq _ _ measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv τ volume)
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top τ volume))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [parallelTraceMeasure_eq_smul Ω hF hU hUΩ.subset ht,
    VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
  congr 1
  exact (VectorMeasure.setIntegral_eq_integral_of_ae_compl_eq_zero (B := mulRR)
    (isClosed_levelSet_frontierDist hU ht).measurableSet
    ((measure_eq_zero_iff_ae_notMem.mp
      (isConcentratedOn_iff.mp (hdis.concentrated_levelSet ht))).mono
      fun _ h1 h2 ↦ absurd h2 h1)).symm

/-- Integrability on `(0, ∞)` of `t ↦ normalTraceW1Infty Ω F (parallelSet U t) u` for every
$u \in W^{1,\infty}(\Omega)$. -/
theorem integrableOn_normalTraceW1Infty_parallelSet (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) (u : TauCeti.W1p volume Ω ⊤) :
    IntegrableOn (fun t ↦ normalTraceW1Infty Ω F (parallelSet U t) u) (Ioi 0) volume := by
  obtain ⟨N, _, _, hN0, hmain, -⟩ := exists_null_parallelTraceMeasure Ω hF hU hUΩ
  refine (integrableOn_integral_parallelTraceMeasure Ω hF hU hUΩ (measurable_w1pTopRep Ω u)
    ⟨‖TauCeti.W1p.value u‖, fun x _ ↦ abs_w1pTopRep_le Ω u x⟩).congr ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr <|
    (measure_eq_zero_iff_ae_notMem.mp hN0).mono fun t htnot htpos ↦
      ((hmain t ⟨htpos, htnot⟩).2.2 u).symm

/-- **Theorem 4.1(b) (`\label{thm:reconstruct_normaltrace}`, `\label{eq:disint_equality}`,
`main.tex` lines 1591–1597)**: for every $u \in W^{1,\infty}(\Omega)$,
$\int_0^\infty \langle \mathbf{F} \cdot \nu, u \rangle_{\partial U^t}\,\mathrm{d}t =
\int_U u\,\mathrm{d}(\overline{\nabla d_U \cdot \mathbf{F}} \mathbin{\llcorner} U)$. -/
theorem integral_Ioi_normalTraceW1Infty_parallelSet (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) (u : TauCeti.W1p volume Ω ⊤) :
    ∫ t in Ioi (0 : ℝ), normalTraceW1Infty Ω F (parallelSet U t) u ∂volume =
      ∫ᵛ x in U, w1pTopRep Ω u x ∂[mulRR; anzellottiPairingFrontierDist Ω F U] := by
  obtain ⟨N, _, _, hN0, hmain, -⟩ := exists_null_parallelTraceMeasure Ω hF hU hUΩ
  rw [← integral_Ioi_parallelTraceMeasure_eq Ω hF hU hUΩ (measurable_w1pTopRep Ω u)
    ⟨‖TauCeti.W1p.value u‖, fun x _ ↦ abs_w1pTopRep_le Ω u x⟩]
  exact integral_congr_ae <| (ae_restrict_iff' measurableSet_Ioi).mpr <|
    (measure_eq_zero_iff_ae_notMem.mp hN0).mono fun t htnot htpos ↦ (hmain t ⟨htpos, htnot⟩).2.2 u

end CoareaReconstruction

/-! ### 4. Averaged collar normal-trace limit and measure representation (Theorem 4.4,
`\label{thm:averaged_trace}`) -/

section AveragedCollarTrace
variable {n : ℕ}

/-- **Collar pre-limit coarea identity (`\label{eq:diff_disint_prelimit}`, `main.tex` line 1778)**:
because `τ ≪ volume` has no atoms, for **every** $\varepsilon > 0$ (with zero exceptional set) and
every $u \in W^{1,\infty}(\Omega)$,
$\int_{U \setminus \overline{U^\varepsilon}} u\,\mathrm{d}(\overline{\nabla d_U \cdot \mathbf{F}}
\mathbin{\llcorner} U) = \int_0^\varepsilon \langle \mathbf{F} \cdot \nu, u \rangle_{\partial U^t}\,
\mathrm{d}t$. -/
theorem setIntegral_collar_anzellottiPairingFrontierDist_eq (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {ε : ℝ} (hε : 0 < ε)
    (u : TauCeti.W1p volume Ω ⊤) :
    ∫ᵛ x in U \ closure (parallelSet U ε), w1pTopRep Ω u x
        ∂[mulRR; anzellottiPairingFrontierDist Ω F U] =
      ∫ t in Ioo 0 ε, normalTraceW1Infty Ω F (parallelSet U t) u ∂volume := by
  let μ := anzellottiPairingFrontierDist Ω F U
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
  · have htr0 (t : ℝ) (ht : 0 < t) : normalTraceW1Infty Ω F (parallelSet U t) u = 0 := by
      have hp : parallelSet U t = U := by
        ext x; simp [parallelSet_of_pos U ht, hfr_emp, ENNReal.ofReal_lt_top]
      rw [hp]
      exact normalTraceW1Infty_eq_zero_of_disjoint_tsupport_frontier Ω hF hU.measurableSet hUΩ
        (by simp [hfr_emp])
    change ∫ᵛ x in U \ closure (parallelSet U ε), w1pTopRep Ω u x ∂[mulRR; μ] = _
    rw [show μ = 0 from
        anzellottiPairingFrontierDist_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ.subset hfr_emp,
      VectorMeasure.restrict_zero, VectorMeasure.integral_zero_vectorMeasure]
    exact (setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ∈ Ioo 0 ε) ↦ htr0 t ht.1).symm
  · let S₀ : Set (Euc (Fin n)) := {x ∈ U | frontierDist U x < ε}
    let S₁ : Set (Euc (Fin n)) := U \ closure (parallelSet U ε)
    have hS₀_open : IsOpen S₀ := hU.inter (isOpen_Iio.preimage (continuous_frontierDist U))
    have hS₁_open : IsOpen S₁ := hU.sdiff isClosed_closure
    have hS₀_sub : S₀ ⊆ S₁ := fun x ⟨hxU, hlt⟩ ↦
      setOf_infEDist_lt_subset_sdiff_closure_parallelSet U hε ⟨hxU, by
        rw [frontierDist_def, Metric.infDist] at hlt
        exact (ENNReal.lt_ofReal_iff_toReal_lt (Metric.infEDist_ne_top hfr)).mpr hlt⟩
    have hdiff_sub : S₁ \ S₀ ⊆ {x ∈ U | frontierDist U x = ε} := fun x ⟨⟨hxU, hxcl⟩, hnotlt⟩ ↦ by
      have hle : frontierDist U x ≤ ε := not_lt.mp fun hgt ↦ hxcl <| subset_closure <| by
        rw [parallelSet_eq_setOf_frontierDist_gt hε hfr]; exact ⟨hxU, hgt⟩
      exact ⟨hxU, le_antisymm hle (not_lt.mp fun hlt ↦ hnotlt ⟨hxU, hlt⟩)⟩
    have hdiff_zero : ∫ᵛ x in S₁ \ S₀, w1pTopRep Ω u x ∂[mulRR; μ] = 0 := by
      rw [← signedSmul_apply (integrable_w1pTopRep _ Ω u)]
      refine signedMeasure_apply_eq_zero_of_variation_eq_zero <| nonpos_iff_eq_zero.mp ?_
      have hvar_ss := (variation_signedSmul_le_smul μ
        (ae_of_all _ (abs_w1pTopRep_le Ω u))) (S₁ \ S₀)
      rw [smul_apply, smul_eq_mul,
        show μ.variation (S₁ \ S₀) = 0 from
          measure_mono_null hdiff_sub
            (variation_anzellottiPairingFrontierDist_levelSet_eq_zero Ω hF hU hUΩ hε),
        mul_zero] at hvar_ss
      exact hvar_ss
    have hcol_eq : ∫ᵛ x in S₁, w1pTopRep Ω u x ∂[mulRR; μ] =
        ∫ᵛ x in S₀, w1pTopRep Ω u x ∂[mulRR; μ] := by
      have hsp := signedMeasure_apply_sdiff_add (σ := signedSmul (w1pTopRep Ω u) μ)
        hS₁_open.measurableSet hS₀_open.measurableSet hS₀_sub
      simp only [signedSmul_apply (integrable_w1pTopRep _ Ω u)] at hsp; linarith [hsp, hdiff_zero]
    rw [hcol_eq]
    have hφ_int_U : ∫ᵛ x in S₀, w1pTopRep Ω u x ∂[mulRR; μ] =
        ∫ᵛ x in U, S₀.indicator (w1pTopRep Ω u) x ∂[mulRR; μ] := by
      rw [← VectorMeasure.integral_indicator hS₀_open.measurableSet,
        ← VectorMeasure.integral_indicator hU.measurableSet]
      exact VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ S₀
        · simp [hx, hx.1]
        · by_cases hxU : x ∈ U <;> simp [hx, hxU])
    rw [hφ_int_U, ← integral_Ioi_parallelTraceMeasure_eq Ω hF hU hUΩ
      ((measurable_w1pTopRep Ω u).indicator hS₀_open.measurableSet)
      ⟨‖TauCeti.W1p.value u‖, fun x _ ↦ by
        by_cases hx : x ∈ S₀
        · simp only [indicator_of_mem hx]; exact abs_w1pTopRep_le Ω u x
        · simp [indicator_of_notMem hx, norm_nonneg _]⟩]
    have hU_ne : U.Nonempty := by rw [nonempty_iff_ne_empty]; rintro rfl; simp at hfr
    have hU_univ : U ≠ Set.univ := by rintro rfl; simp at hfr
    obtain ⟨N, _, _, hN0, hmain, -⟩ := exists_null_parallelTraceMeasure Ω hF hU hUΩ
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0, measure_eq_zero_iff_ae_notMem.mp
      (volume_frontier_parallelSet_ne_levelSet hU hU_ne hU_univ)] with t htnot hfr_eq
    by_cases ht_pos : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht_pos)]
      obtain ⟨hconc_t, _, htr_t⟩ := hmain t ⟨ht_pos, htnot⟩
      have hlvl_eq : frontier (parallelSet U t) = {x ∈ U | frontierDist U x = t} :=
        by_contra fun hne ↦ hfr_eq ⟨ht_pos, hne⟩
      have hcompl := measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp (hlvl_eq ▸ hconc_t))
      by_cases ht_lt : t < ε
      · rw [indicator_of_mem (⟨ht_pos, ht_lt⟩ : t ∈ Ioo 0 ε), htr_t u]
        exact VectorMeasure.integral_congr_ae (hcompl.mono fun x hx ↦ by
          have hxL := not_not.mp hx
          have hxS : x ∈ S₀ := ⟨hxL.1, hxL.2.trans_lt ht_lt⟩
          exact indicator_of_mem hxS (w1pTopRep Ω u))
      · rw [indicator_of_notMem (fun (hI : t ∈ Ioo 0 ε) ↦ ht_lt hI.2)]
        exact VectorMeasure.integral_eq_zero_of_ae (hcompl.mono fun x hx ↦ by
          have hxL := not_not.mp hx; exact indicator_of_notMem (fun (hS : x ∈ S₀) ↦
            ht_lt (hxL.2 ▸ hS.2)) (w1pTopRep Ω u))
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht_pos),
        indicator_of_notMem (fun (hI : t ∈ Ioo 0 ε) ↦ ht_pos hI.1)]

/-- **Theorem 4.4(a) (`\label{thm:averaged_trace}`, `\label{eq:normaltrace_averaged_limit}`,
`main.tex` lines 1753–1760)**: for any $\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$, open
$U \Subset \Omega$, and $u \in W^{1,\infty}(\Omega)$,
$\varepsilon^{-1} \int_{U \setminus \overline{U^\varepsilon}} u\,\mathrm{d}(\overline{\nabla d_U
\cdot \mathbf{F}} \mathbin{\llcorner} U) \to \langle \mathbf{F} \cdot \nu, u \rangle_{\partial U}$
as $\varepsilon \to 0^+$. -/
theorem tendsto_averaged_collar_anzellottiPairingFrontierDist (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n))))
    (u : TauCeti.W1p volume Ω ⊤) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ᵛ x in U \ closure (parallelSet U ε), w1pTopRep Ω u x
        ∂[mulRR; anzellottiPairingFrontierDist Ω F U]) (𝓝[>] 0)
      (𝓝 (normalTraceW1Infty Ω F U u)) := by
  let f : ℝ → ℝ := fun t ↦ normalTraceW1Infty Ω F (parallelSet U t) u
  let L : ℝ := normalTraceW1Infty Ω F U u
  have hf_int := integrableOn_normalTraceW1Infty_parallelSet Ω hF hU hUΩ u
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_normalTraceW1Infty_parallelSet Ω F hU u) (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε ⟨hε_pos, hε_lt⟩
  rw [setIntegral_collar_anzellottiPairingFrontierDist_eq Ω hF hU hUΩ hε_pos u, Real.dist_eq]
  have hconst_int : ε⁻¹ * ∫ _ in Ioo (0 : ℝ) ε, L ∂volume = L := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hε_pos.le, smul_eq_mul, inv_mul_cancel_left₀ hε_pos.ne']
  change |(ε⁻¹ * ∫ t in Ioo 0 ε, f t) - L| < η
  rw [← hconst_int, ← mul_sub, ← integral_sub (hf_int.mono_set fun _ (ht : _ ∈ Ioo 0 ε) ↦ ht.1)
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
    abs_mul, abs_of_pos (inv_pos.mpr hε_pos), ← Real.norm_eq_abs]
  have hnorm_le : ‖∫ t in Ioo 0 ε, (f t - L) ∂volume‖ ≤ (η / 2) * ε := by
    have h1 := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioo (0 : ℝ) ε))
        (C := η / 2) <| (ae_restrict_mem measurableSet_Ioo).mono fun t (ht : t ∈ Ioo 0 ε) ↦ by
      have hd := hδ ht.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans hε_lt)
      rw [Real.dist_eq] at hd; exact (Real.norm_eq_abs _).trans_le hd.le
    simpa [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hε_pos.le] using h1
  calc ε⁻¹ * ‖∫ t in Ioo 0 ε, (f t - L) ∂volume‖
      ≤ ε⁻¹ * ((η / 2) * ε) := mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hε_pos.le)
    _ = η / 2 := by field_simp [hε_pos.ne']
    _ < η := half_lt_self hη

/-- Scaled collar signed measure $\varepsilon^{-1} (\overline{\nabla d_U \cdot \mathbf{F}}
\mathbin{\llcorner} (U \setminus \overline{U^\varepsilon}))$ from the proof of Theorem 4.4
(`main.tex` line 1790). -/
noncomputable def collarPairingMeasure (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (U : Set (Euc (Fin n))) (ε : ℝ) : SignM n :=
  ε⁻¹ • (anzellottiPairingFrontierDist Ω F U).restrict (U \ closure (parallelSet U ε))

/-- Distributional / $C_{\mathrm{c}}^1(\Omega)$ convergence of `collarPairingMeasure Ω F U ε` to
`normalTraceC1 Ω F U` as $\varepsilon \to 0^+$ (`main.tex` line 1790). -/
theorem tendsto_integral_collarPairingMeasure_c1 (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ (Ω : Set (Euc (Fin n)))) :
    Tendsto (fun ε : ℝ ↦ ∫ᵛ x, φ x ∂[mulRR; collarPairingMeasure Ω F U ε]) (𝓝[>] 0)
      (𝓝 (normalTraceC1 (Ω : Set (Euc (Fin n))) F U φ)) := by
  let u := w1pTopOfBoundedLipschitz Ω
    (isBoundedLipschitzOn_of_contDiff_hasCompactSupport (Ω : Set _) hφ hcφ)
  rw [← normalTraceW1Infty_eq_normalTraceC1 Ω hF hU.measurableSet hφ hcφ hsupp]
  refine (tendsto_averaged_collar_anzellottiPairingFrontierDist Ω hF hU hUΩ u).congr'
    (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
  dsimp [collarPairingMeasure]; rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
  congr 1; exact VectorMeasure.setIntegral_congr_fun fun x hx ↦
    w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ (hUΩ.subset hx.1)

/-- **Theorem 4.4(b) (`\label{thm:averaged_trace}`, measure-representation criterion, `main.tex`
lines 1761–1766)**: if `collarLimInf (anzellottiPairingFrontierDist Ω F U).variation U < ⊤`
(equivalently $U \in \mathcal{O}_{|\overline{\nabla d_U \cdot \mathbf{F}} \mathbin{\llcorner} U|}$),
then there exists a unique signed Radon measure `ν` representing the normal trace on `∂U`,
concentrated on `frontier U`, with sharp total-variation bound
`ν.variation univ ≤ collarLimInf (anzellottiPairingFrontierDist Ω F U).variation U`. -/
theorem existsUnique_hasNormalTraceMeasure_of_collarLimInf_lt_top (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n))))
    (hlim : collarLimInf (anzellottiPairingFrontierDist Ω F U).variation U < ⊤) :
    ∃ ν : SignM n, HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν ∧
      IsConcentratedOn ν (frontier U) ∧
      ν.variation univ ≤ collarLimInf (anzellottiPairingFrontierDist Ω F U).variation U ∧
      ∀ ν' : SignM n, HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν' → ν' = ν := by
  let μ := anzellottiPairingFrontierDist Ω F U; let L : ℝ≥0∞ := collarLimInf μ.variation U
  have h_c1_bound {φ : Euc (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
      (hsupp : tsupport φ ⊆ (Ω : Set _)) (hbdd : ∀ x, |φ x| ≤ 1) :
      ‖normalTraceC1 (Ω : Set _) F U φ‖ₑ ≤ L := by
    have ht_enorm : Tendsto (fun ε : ℝ ↦ ‖∫ᵛ x, φ x ∂[mulRR; collarPairingMeasure Ω F U ε]‖ₑ)
        (𝓝[>] 0) (𝓝 ‖normalTraceC1 (Ω : Set _) F U φ‖ₑ) :=
      (continuous_eNorm.tendsto _).comp
        (tendsto_integral_collarPairingMeasure_c1 Ω hF hU hUΩ hφ hcφ hsupp)
    rw [← ht_enorm.liminf_eq, show L = collarLimInf μ.variation U from rfl,
      collarLimInf_eq_liminf_sdiff_closure_parallelSet]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcm : MeasurableSet (U \ closure (parallelSet U ε)) :=
      (hU.sdiff isClosed_closure).measurableSet
    have hvar_eq : (collarPairingMeasure Ω F U ε).variation univ =
        ENNReal.ofReal ε⁻¹ * μ.variation (U \ closure (parallelSet U ε)) := by
      dsimp [collarPairingMeasure]
      rw [VectorMeasure.variation_smul, VectorMeasure.variation_restrict hcm, smul_apply,
        Measure.restrict_apply_univ, ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal,
        coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    rw [← hvar_eq]; exact enorm_integral_mulRR_le_variation _ hbdd
  have hFE : IsExtendedDivMeasure (Ω : Set _) (F.restrict U) := by
    refine isExtendedDivMeasure_iff.mpr ⟨(isConcentratedOn_restrict_self F hU.measurableSet).mono
      hUΩ.subset, ?_⟩
    rw [divTotalVariation_eq_iSup_smooth Ω.isOpen]
    refine (iSup_le fun φ ↦ iSup_le fun hφ ↦ iSup_le fun hcφ ↦ iSup_le fun hsφ ↦
      iSup_le fun hbφ ↦ ?_).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hlim, measure_lt_top (divMeasure (Ω : Set _) F).variation univ⟩)
    have hgrad_neg : gradient (-φ) = -gradient φ := by ext x i; simp [gradient, fderiv_neg]
    have hnt := normalTraceC1_eq_restrict (Ω : Set _) F hU.measurableSet (-φ)
    rw [hgrad_neg, VectorMeasure.integral_neg, neg_neg, VectorMeasure.integral_neg] at hnt
    have heq_g : ∫ᵛ x, gradient φ x ∂[innerSL ℝ; F.restrict U] =
        normalTraceC1 (Ω : Set _) F U (-φ) -
          ∫ᵛ x, φ x ∂[mulRR; (divMeasure (Ω : Set _) F).restrict U] := by linarith
    rw [heq_g]
    refine (Real.ofReal_le_eNorm _).trans ((eNorm_sub_le).trans (add_le_add ?_ ?_))
    · exact h_c1_bound (hφ.neg.of_le (by simp)) hcφ.neg
        ((tsupport_neg φ).trans_subset hsφ) (fun x ↦ by simpa using hbφ x)
    · exact (enorm_integral_mulRR_le_variation _ hbφ).trans <| by
        rw [VectorMeasure.variation_restrict hU.measurableSet, Measure.restrict_apply_univ]
        exact measure_mono (subset_univ U)
  obtain ⟨ν, hν⟩ := (exists_hasNormalTraceMeasure_iff Ω.isOpen hF hU.measurableSet).mpr hFE
  have hν_fr : IsConcentratedOn ν (frontier U) :=
    isConcentratedOn_frontier_of_hasNormalTraceMeasure Ω hF hU.measurableSet hUΩ hν
  have hν_var : ν.variation univ ≤ L := by
    obtain ⟨D₁, hD₁_meas, hD₁_abs, _, hν_rec⟩ := polarDecomposition_ae ν
    have hD₁_int_ν : Integrable D₁ ν.variation := Integrable.of_bound hD₁_meas.aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x])
    have hvar_eq_int : ν.variation.real univ = ∫ᵛ x, D₁ x ∂[mulRR; ν] := by
      conv_rhs => rw [← hν_rec]
      rw [VectorMeasure.integral_mul_withDensityᵥ hD₁_int_ν,
        show (fun x ↦ D₁ x * D₁ x) = fun _ ↦ (1 : ℝ) from funext fun x ↦ by
          rw [← abs_mul_abs_self (D₁ x), hD₁_abs x, mul_one],
        integral_const, smul_eq_mul, mul_one]
    let θ : ℝ → ℝ := fun t ↦ Real.sin ((Real.pi / 2) * t)
    have hθ_cd : ContDiff ℝ ∞ θ := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hθ_deriv (t : ℝ) : HasDerivAt θ ((Real.pi / 2) * Real.cos ((Real.pi / 2) * t)) t := by
      simpa [θ, Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin ((Real.pi / 2) * t)).comp t ((hasDerivAt_id t).const_mul (Real.pi / 2))
    have hθ_lip : LipschitzWith (Real.toNNReal (Real.pi / 2)) θ :=
      lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hθ_deriv t).differentiableAt) fun t ↦ by
        rw [(hθ_deriv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul,
          abs_of_pos (half_pos Real.pi_pos), Real.coe_toNNReal _ (half_pos Real.pi_pos).le]
        exact mul_le_of_le_one_right (half_pos Real.pi_pos).le (Real.abs_cos_le_one _)
    have hθ_fix {a : ℝ} (ha : |a| = 1) : θ a = a := by
      rcases abs_eq (zero_le_one' ℝ) |>.mp ha with rfl | rfl <;> simp [θ]
    obtain ⟨χ, hχ1, hχ01⟩ := TestFunction.exists_eventually_eq_one (Ω := Ω) (n := ⊤)
      hUΩ.isCompact_closure hUΩ.closure_subset
    have hreal_le : ν.variation.real univ ≤ L.toReal := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have hpos_r : 0 < η / (Real.pi + 1) := div_pos hη (by linarith [Real.pi_pos])
      obtain ⟨g₀, hcg₀, hg₀_cd, hg₀_err⟩ := MemLp.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
        (memLp_one_iff_integrable.mpr hD₁_int_ν) hpos_r
      let ψ : Euc (Fin n) → ℝ := fun x ↦ χ x * θ (g₀ x)
      have hψ_cd : ContDiff ℝ 1 ψ := (χ.contDiff.mul (hθ_cd.comp hg₀_cd)).of_le (by simp)
      have hψ_hc : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
      have hψ_supp : tsupport ψ ⊆ (Ω : Set _) := tsupport_mul_subset_left.trans χ.tsupport_subset
      have hψ_bdd (x : Euc (Fin n)) : |ψ x| ≤ 1 := by
        simp only [ψ, abs_mul, abs_of_nonneg (hχ01 x).1]
        exact (mul_le_mul (hχ01 x).2 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      have hψ_int_le : |∫ᵛ x, ψ x ∂[mulRR; ν]| ≤ L.toReal := by
        rw [← (hasNormalTraceMeasure_iff.mp hν).2 ψ hψ_cd hψ_hc hψ_supp]
        have htr := ENNReal.toReal_mono hlim.ne (h_c1_bound hψ_cd hψ_hc hψ_supp hψ_bdd)
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htr
      have hdiff_ae : ∀ᵐ x ∂ν.variation, |D₁ x - ψ x| ≤ (Real.pi / 2) * |D₁ x - g₀ x| := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hν_fr)]
          with x hxnot
        have hχx : (χ : Euc (Fin n) → ℝ) x = 1 :=
          hχ1.self_of_nhdsSet x (frontier_subset_closure (not_not.mp hxnot))
        have hψx : ψ x = θ (g₀ x) := by dsimp [ψ]; rw [hχx, one_mul]
        have hl := hθ_lip.dist_le_mul (D₁ x) (g₀ x)
        rw [Real.coe_toNNReal _ (half_pos Real.pi_pos).le, Real.dist_eq, Real.dist_eq,
          hθ_fix (hD₁_abs x), ← hψx] at hl
        exact hl
      have hnorm_sub_int : ∫ x, ‖D₁ x - g₀ x‖ ∂ν.variation ≤ η / (Real.pi + 1) := by
        have hmeas_sub : AEStronglyMeasurable (D₁ - g₀) ν.variation :=
          (hD₁_meas.sub hg₀_cd.continuous.measurable).aestronglyMeasurable
        rw [eLpNorm_one_eq_lintegral_eNorm hmeas_sub] at hg₀_err
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₀_err
        rwa [ENNReal.toReal_ofReal hpos_r.le, ← integral_norm_eq_lintegral_eNorm hmeas_sub] at h1
      have hrem_le : |∫ᵛ x, (D₁ x - ψ x) ∂[mulRR; ν]| ≤ η := by
        rw [← hν_rec, VectorMeasure.integral_mul_withDensityᵥ hD₁_int_ν]
        have h1 : |∫ x, (D₁ x - ψ x) * D₁ x ∂ν.variation| ≤
            ∫ x, (Real.pi / 2) * ‖D₁ x - g₀ x‖ ∂ν.variation := by
          refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
            (integral_mono_ae ?_ ((hD₁_int_ν.sub
              (hg₀_cd.continuous.integrable_of_hasCompactSupport hcg₀)).norm.const_mul
              (Real.pi / 2)) ?_)
          · exact ((hD₁_int_ν.sub (hψ_cd.continuous.integrable_of_hasCompactSupport hψ_hc)).mul_bdd
              hD₁_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, hD₁_abs x])).norm
          · filter_upwards [hdiff_ae] with x hx
            rw [Real.norm_eq_abs, abs_mul, hD₁_abs x, mul_one, Real.norm_eq_abs]; exact hx
        rw [integral_const_mul] at h1
        exact h1.trans ((mul_le_mul (by linarith [Real.pi_pos]) hnorm_sub_int (by positivity)
          (by linarith [Real.pi_pos])).trans_eq (mul_div_cancel₀ η (by linarith [Real.pi_pos])))
      have hsplit : ∫ᵛ x, D₁ x ∂[mulRR; ν] =
          ∫ᵛ x, ψ x ∂[mulRR; ν] + ∫ᵛ x, (D₁ x - ψ x) ∂[mulRR; ν] := by
        have hψi : ν.Integrable ψ := hψ_cd.continuous.integrable_of_hasCompactSupport hψ_hc
        have hsubi : ν.Integrable (fun x ↦ D₁ x - ψ x) := hD₁_int_ν.sub hψi
        have hadd := VectorMeasure.integral_fun_add (B := mulRR) hψi hsubi
        have heq1 : (fun x ↦ ψ x + (D₁ x - ψ x)) = D₁ := funext fun _ ↦ by ring
        rw [heq1] at hadd; exact hadd
      rw [hvar_eq_int, hsplit]
      linarith [le_abs_self (∫ᵛ x, ψ x ∂[mulRR; ν]), le_abs_self (∫ᵛ x, (D₁ x - ψ x) ∂[mulRR; ν]),
        hψ_int_le, hrem_le]
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν.variation univ),
      ← ENNReal.ofReal_toReal (show L ≠ ⊤ from hlim.ne)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  exact ⟨ν, hν, hν_fr, hν_var, fun ν' hν' ↦ hν'.unique Ω.isOpen hν⟩

/-- Literal `Filter.liminf` spelling of Theorem 4.4(b) (`\label{thm:averaged_trace}`, `main.tex`
lines 1762–1766). -/
theorem existsUnique_hasNormalTraceMeasure_of_liminf_lt_top (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n))))
    (hlim : Filter.liminf (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ *
      (anzellottiPairingFrontierDist Ω F U).variation (U \ closure (parallelSet U ε)))
      (𝓝[>] 0) < ⊤) :
    ∃ ν : SignM n, HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν ∧
      IsConcentratedOn ν (frontier U) ∧
      ν.variation univ ≤ collarLimInf (anzellottiPairingFrontierDist Ω F U).variation U ∧
      ∀ ν' : SignM n, HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν' → ν' = ν :=
  existsUnique_hasNormalTraceMeasure_of_collarLimInf_lt_top Ω hF hU hUΩ
    ((collarLimInf_eq_liminf_sdiff_closure_parallelSet _ U).trans_lt hlim)

/-- Weak-* convergence on $C_{\mathrm{c}}(\Omega)$ of `collarPairingMeasure Ω F U (εs k)` to the
normal trace measure `ν` along any variation-bounded sequence $\varepsilon_k \to 0^+$ (`main.tex`
lines 1788–1796). -/
theorem tendsto_integral_collarPairingMeasure_of_bounded (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) {ν : SignM n}
    (hν : HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F U ν) {εs : ℕ → ℝ}
    (hεs : Tendsto εs atTop (𝓝[>] 0)) {M : ℝ≥0∞} (hM : M < ⊤)
    (hbdd : ∀ k : ℕ, (collarPairingMeasure Ω F U (εs k)).variation univ ≤ M)
    {φ : Euc (Fin n) → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ (Ω : Set (Euc (Fin n)))) :
    Tendsto (fun k ↦ ∫ᵛ x, φ x ∂[mulRR; collarPairingMeasure Ω F U (εs k)]) atTop
      (𝓝 (∫ᵛ x, φ x ∂[mulRR; ν])) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδ, hδΩ⟩ := hcφ.isCompact.exists_cthickening_subset_open Ω.isOpen hsupp
  let C : ℝ := 3 * (M.toReal + ν.variation.real univ + 1); have hC : 0 < C := by positivity
  obtain ⟨ψ, -, hψ_dist⟩ := hφ.exists_testFunction_dist_le (Ω := Ω) hcφ.isCompact subset_rfl
    hδ hδΩ (div_pos hη hC)
  have ht_ψ : Tendsto (fun k ↦ ∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x
      ∂[mulRR; collarPairingMeasure Ω F U (εs k)]) atTop (𝓝 (∫ᵛ x, ψ x ∂[mulRR; ν])) := by
    rw [← (hasNormalTraceMeasure_iff.mp hν).2 ψ (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport
      ψ.tsupport_subset]
    exact (tendsto_integral_collarPairingMeasure_c1 Ω hF hU hUΩ (ψ.contDiff.of_le (by simp))
      ψ.hasCompactSupport ψ.tsupport_subset).comp hεs
  filter_upwards [Metric.tendsto_nhds.mp ht_ψ (η / 3) (by positivity)] with k hk
  let σk := collarPairingMeasure Ω F U (εs k)
  have h_err (σ : SignM n) :
      |∫ᵛ x, φ x ∂[mulRR; σ] - ∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; σ]| ≤
        (η / C) * σ.variation.real univ := by
    rw [← VectorMeasure.integral_fun_sub (hφ.integrable_of_hasCompactSupport hcφ)
      (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport), ← Real.norm_eq_abs]
    exact (VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]; exact hψ_dist x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (div_pos hη hC).le (by simp))
        measureReal_nonneg)
  have h1 : |∫ᵛ x, φ x ∂[mulRR; σk] - ∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; σk]| ≤ η / 3 := by
    refine (h_err σk).trans ((mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hM.ne (hbdd k))
      (div_pos hη hC).le).trans ?_)
    have hM_le : M.toReal * 3 ≤ C := by
      dsimp [C]; linarith [measureReal_nonneg (μ := ν.variation) (s := univ)]
    calc (η / C) * M.toReal = η * (M.toReal * 3 / C) / 3 := by ring
      _ ≤ η * 1 / 3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((div_le_one hC).mpr hM_le) hη.le) (by norm_num)
      _ = η / 3 := by ring
  have h2 : |∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; ν] - ∫ᵛ x, φ x ∂[mulRR; ν]| ≤ η / 3 := by
    rw [abs_sub_comm]; refine (h_err ν).trans ?_
    have hν_le : ν.variation.real univ * 3 ≤ C := by
      dsimp [C]; linarith [ENNReal.toReal_nonneg (a := M)]
    calc (η / C) * ν.variation.real univ = η * (ν.variation.real univ * 3 / C) / 3 := by ring
      _ ≤ η * 1 / 3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((div_le_one hC).mpr hν_le) hη.le) (by norm_num)
      _ = η / 3 := by ring
  rw [Real.dist_eq] at hk ⊢
  linarith [abs_sub_le (∫ᵛ x, φ x ∂[mulRR; σk]) (∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; σk])
    (∫ᵛ x, φ x ∂[mulRR; ν]), abs_sub_le (∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; σk])
    (∫ᵛ x, (ψ : Euc (Fin n) → ℝ) x ∂[mulRR; ν]) (∫ᵛ x, φ x ∂[mulRR; ν]), h1, hk, h2]

end AveragedCollarTrace

end Papers.arxiv_2410_09214
