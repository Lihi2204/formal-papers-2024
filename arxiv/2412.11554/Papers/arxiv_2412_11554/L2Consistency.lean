module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v4),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2412_11554.BregmanTruncation
public import Papers.arxiv_2412_11554.Defs

import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Statistics.SampleCovariance.EntrywiseConcentration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2412_11554.PopulationAndUniqueness
import Papers.arxiv_2412_11554.RestrictedStrongConvexity
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Finite-Sample L1 and Frobenius Estimation Error Bounds for ACCORD

This module formalizes the deterministic M-estimator analysis, the finite-sample high-dimensional
entrywise L1 and Frobenius consistency theorem under sub-Gaussian coordinates, and row-sparsity
and minimum-eigenvalue upper bounds on `kappaOmega` for `arXiv:2412.11554v4`, using standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Matrix

section DeterministicMEstimator

private theorem abs_frobInner_le_entryMaxNorm_mul_entryL1Norm {p : ℕ}
    (G Δ : Matrix (Fin p) (Fin p) ℝ) :
    |Matrix.frobInner G Δ| ≤ Matrix.entryMaxNorm G * Δ.entryL1Norm := by
  rw [Matrix.frobInner_eq_sum]
  calc |∑ i : Fin p, ∑ j : Fin p, G i j * Δ i j|
      ≤ ∑ i : Fin p, |∑ j : Fin p, G i j * Δ i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin p, ∑ j : Fin p, |G i j * Δ i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin p, ∑ j : Fin p, |G i j| * |Δ i j| := by simp_rw [abs_mul]
    _ ≤ ∑ i : Fin p, ∑ j : Fin p, Matrix.entryMaxNorm G * |Δ i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (Matrix.abs_entry_le_entryMaxNorm G i j) (abs_nonneg _)
    _ = Matrix.entryMaxNorm G * Δ.entryL1Norm := by
        rw [Matrix.entryL1Norm_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

private theorem entryL1Norm_sub_add_le_on_support {p : ℕ} (S : Finset (Fin p × Fin p))
    {Ω Δ : Matrix (Fin p) (Fin p) ℝ} (hΩ : ∀ ij, ij ∉ S → Ω ij.1 ij.2 = 0) :
    Ω.entryL1Norm - (Ω + Δ).entryL1Norm ≤ entryL1NormOn S Δ - entryL1NormOn Sᶜ Δ := by
  rw [← entryL1NormOn_add_compl S Ω, ← entryL1NormOn_add_compl S (Ω + Δ)]
  have hΩc : entryL1NormOn Sᶜ Ω = 0 := by
    rw [entryL1NormOn_def]
    exact Finset.sum_eq_zero fun ij hij ↦ by
      rw [hΩ ij (Finset.mem_compl.mp hij), abs_zero]
  have hΩΔc : entryL1NormOn Sᶜ (Ω + Δ) = entryL1NormOn Sᶜ Δ := by
    rw [entryL1NormOn_def, entryL1NormOn_def]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    simp [hΩ ij (Finset.mem_compl.mp hij)]
  have hS_le : entryL1NormOn S Ω - entryL1NormOn S (Ω + Δ) ≤ entryL1NormOn S Δ := by
    rw [entryL1NormOn_def, entryL1NormOn_def, entryL1NormOn_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ij _ ↦ ?_
    simp only [Matrix.add_apply]
    have htri := abs_add_le (Ω ij.1 ij.2 + Δ ij.1 ij.2) (-Δ ij.1 ij.2)
    rw [add_neg_cancel_right, abs_neg] at htri
    linarith
  linarith

/-- Deterministic M-estimator error bound for the ACCORD penalized objective: under positive
semidefinite `S`, positive definite `ΘStar`, dual feasibility `‖∇ℓ(Ω*)‖_∞ ≤ λ / 2`, restricted
strong convexity on `accordDom p`, and sufficient sample size, the error `ΩHat - Ω*` lies in
`accordRestrictedCone (matrixSupport ΘStar)` and satisfies Frobenius and `ℓ₁` norm bounds. -/
theorem deterministic_accord_l1_frob_bound
    {n p : ℕ} {S ΘStar ΩHat : Matrix (Fin p) (Fin p) ℝ} {lam κ c₀ : ℝ}
    (hS : S.PosSemidef) (hΘ : ΘStar.PosDef) (hlam : 0 < lam)
    (hκ : 0 < κ) (hc₀ : 0 < c₀)
    (hOpt : IsAccordEstimator S lam ΩHat)
    (hgrad : Matrix.entryMaxNorm (accordEmpGrad S (trueAccordParam ΘStar)) ≤ lam / 2)
    (hrsc : ∀ Δ : Matrix (Fin p) (Fin p) ℝ, trueAccordParam ΘStar + Δ ∈ accordDom p →
      κ * Δ.frobNorm ^ 2 -
          c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm * Δ.entryL1Norm ≤
        accordBregmanError S (trueAccordParam ΘStar) Δ)
    (hsample :
      Real.sqrt ((matrixSupport ΘStar).card * Real.log (p : ℝ) / (n : ℝ)) ≤ κ / (8 * c₀)) :
    (ΩHat - trueAccordParam ΘStar) ∈ accordRestrictedCone (matrixSupport ΘStar) ∧
      (ΩHat - trueAccordParam ΘStar).frobNorm ≤
        4 * κ⁻¹ * lam * Real.sqrt ((matrixSupport ΘStar).card : ℝ) ∧
      (ΩHat - trueAccordParam ΘStar).entryL1Norm ≤
        16 * κ⁻¹ * lam * ((matrixSupport ΘStar).card : ℝ) := by
  let ΩStar : Matrix (Fin p) (Fin p) ℝ := trueAccordParam ΘStar
  let S_supp : Finset (Fin p × Fin p) := matrixSupport ΘStar
  let Δ : Matrix (Fin p) (Fin p) ℝ := ΩHat - ΩStar
  have hΘ_dom : ΘStar ∈ accordDom p := PosDef.mem_accordDom hΘ
  have hΩ_dom : ΩStar ∈ accordDom p := trueAccordParam_mem_accordDom hΘ_dom
  rcases isAccordEstimator_iff.mp hOpt with ⟨hHat_dom, hMin⟩
  have hΩΔ_dom : ΩStar + Δ ∈ accordDom p := by simpa [Δ, add_sub_cancel] using hHat_dom
  have hOpt_le := hMin ΩStar hΩ_dom
  rw [accordObj_def, accordObj_def] at hOpt_le
  have hbreg_eq : accordBregmanError S ΩStar Δ =
      accordRisk S ΩHat - accordRisk S ΩStar - Matrix.frobInner (accordEmpGrad S ΩStar) Δ := by
    rw [accordBregmanError_def, show ΩStar + Δ = ΩHat by simp [Δ]]
  have hgrad_bd : -Matrix.frobInner (accordEmpGrad S ΩStar) Δ ≤ (lam / 2) * Δ.entryL1Norm := by
    have h1 := (neg_le_abs (Matrix.frobInner (accordEmpGrad S ΩStar) Δ)).trans
      (abs_frobInner_le_entryMaxNorm_mul_entryL1Norm (accordEmpGrad S ΩStar) Δ)
    exact h1.trans (mul_le_mul_of_nonneg_right hgrad (Matrix.entryL1Norm_nonneg Δ))
  have hΩStar_supp : ∀ ij, ij ∉ S_supp → ΩStar ij.1 ij.2 = 0 := fun ij hij ↦ by
    by_contra hne
    have hmem : ij ∈ matrixSupport ΩStar := mem_matrixSupport_iff.mpr hne
    rw [matrixSupport_trueAccordParam hΘ_dom] at hmem
    exact hij hmem
  have hl1_diff : ΩStar.entryL1Norm - (ΩStar + Δ).entryL1Norm ≤
      entryL1NormOn S_supp Δ - entryL1NormOn S_suppᶜ Δ := by
    have h := entryL1Norm_sub_add_le_on_support S_supp hΩStar_supp (Δ := Δ)
    simpa [show ΩStar + Δ = ΩHat by simp [Δ]] using h
  have hl1_split := entryL1NormOn_add_compl S_supp Δ
  have hgrad_split : (lam / 2) * Δ.entryL1Norm =
      (lam / 2) * entryL1NormOn S_supp Δ + (lam / 2) * entryL1NormOn S_suppᶜ Δ := by
    rw [← hl1_split]; ring
  have hbreg_le : accordBregmanError S ΩStar Δ ≤
      (3 * lam / 2) * entryL1NormOn S_supp Δ - (lam / 2) * entryL1NormOn S_suppᶜ Δ := by
    have hmul : lam * ΩStar.entryL1Norm - lam * ΩHat.entryL1Norm ≤
        lam * entryL1NormOn S_supp Δ - lam * entryL1NormOn S_suppᶜ Δ := by
      have h1 := mul_le_mul_of_nonneg_left hl1_diff hlam.le
      rw [show ΩStar + Δ = ΩHat by simp [Δ]] at h1
      linarith
    linarith
  have hbreg_nn : 0 ≤ accordBregmanError S ΩStar Δ :=
    accordBregmanError_nonneg_of_posSemidef hS hΩ_dom hΩΔ_dom
  have hcone : Δ ∈ accordRestrictedCone S_supp := by
    rw [mem_accordRestrictedCone_iff]
    have hmul : (lam / 2) * entryL1NormOn S_suppᶜ Δ ≤
        (lam / 2) * (3 * entryL1NormOn S_supp Δ) := by
      linarith
    exact le_of_mul_le_mul_left hmul (half_pos hlam)
  have hrsc_half :=
    (accordBregmanError_ge_half_kappa_on_cone hc₀ (hrsc Δ hΩΔ_dom) hcone hsample).2
  have hbreg_le_S : accordBregmanError S ΩStar Δ ≤ (3 * lam / 2) * entryL1NormOn S_supp Δ := by
    have hnn : 0 ≤ (lam / 2) * entryL1NormOn S_suppᶜ Δ :=
      mul_nonneg (half_pos hlam).le (entryL1NormOn_nonneg S_suppᶜ Δ)
    linarith
  have hcs := entryL1NormOn_le_sqrt_card_mul_frobNorm S_supp Δ
  have hquad_le : (κ / 2) * Δ.frobNorm ^ 2 ≤
      (3 * lam / 2) * (Real.sqrt (S_supp.card : ℝ) * Δ.frobNorm) :=
    hrsc_half.trans (hbreg_le_S.trans (mul_le_mul_of_nonneg_left hcs (by positivity)))
  have hfrob : Δ.frobNorm ≤ 4 * κ⁻¹ * lam * Real.sqrt (S_supp.card : ℝ) := by
    rcases eq_or_lt_of_le (Matrix.frobNorm_nonneg Δ) with hf0 | hf_pos
    · rw [← hf0]; positivity
    · have hlin : (κ / 2) * Δ.frobNorm ≤ (3 * lam / 2) * Real.sqrt (S_supp.card : ℝ) := by
        have hmul : ((κ / 2) * Δ.frobNorm) * Δ.frobNorm ≤
            ((3 * lam / 2) * Real.sqrt (S_supp.card : ℝ)) * Δ.frobNorm := by
          linarith [show (κ / 2) * Δ.frobNorm ^ 2 = ((κ / 2) * Δ.frobNorm) * Δ.frobNorm by ring,
            show (3 * lam / 2) * (Real.sqrt (S_supp.card : ℝ) * Δ.frobNorm) =
              ((3 * lam / 2) * Real.sqrt (S_supp.card : ℝ)) * Δ.frobNorm by ring]
        exact le_of_mul_le_mul_right hmul hf_pos
      have h3 : Δ.frobNorm ≤ 3 * κ⁻¹ * lam * Real.sqrt (S_supp.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2 * κ⁻¹ by positivity)
        have hl : 2 * κ⁻¹ * ((κ / 2) * Δ.frobNorm) = Δ.frobNorm := by field_simp [hκ.ne']
        have hr : 2 * κ⁻¹ * ((3 * lam / 2) * Real.sqrt (S_supp.card : ℝ)) =
            3 * κ⁻¹ * lam * Real.sqrt (S_supp.card : ℝ) := by ring
        linarith
      have hnonneg : 0 ≤ κ⁻¹ * lam * Real.sqrt (S_supp.card : ℝ) := by positivity
      linarith
  have hl1 : Δ.entryL1Norm ≤ 16 * κ⁻¹ * lam * (S_supp.card : ℝ) := by
    have hcone_l1 := entryL1Norm_le_sqrt_of_mem_accordRestrictedCone hcone
    have h1 : 4 * Real.sqrt (S_supp.card : ℝ) * Δ.frobNorm ≤
        4 * Real.sqrt (S_supp.card : ℝ) * (4 * κ⁻¹ * lam * Real.sqrt (S_supp.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hfrob (by positivity)
    have hsq : Real.sqrt (S_supp.card : ℝ) * Real.sqrt (S_supp.card : ℝ) = (S_supp.card : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc Δ.entryL1Norm ≤ 4 * Real.sqrt (S_supp.card : ℝ) * Δ.frobNorm := hcone_l1
      _ ≤ 4 * Real.sqrt (S_supp.card : ℝ) * (4 * κ⁻¹ * lam * Real.sqrt (S_supp.card : ℝ)) := h1
      _ = 16 * κ⁻¹ * lam * (Real.sqrt (S_supp.card : ℝ) * Real.sqrt (S_supp.card : ℝ)) := by ring
      _ = 16 * κ⁻¹ * lam * (S_supp.card : ℝ) := by rw [hsq]
  exact ⟨hcone, hfrob, hl1⟩

end DeterministicMEstimator

section HighDimL2Consistency

private lemma kappaOmega_pos_of_posDef {p : ℕ} (hp : 1 ≤ p) {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar.PosDef) : 0 < kappaOmega ΘStar := by
  let i₀ : Fin p := ⟨0, hp⟩
  have hpos : 0 < trueAccordParam ΘStar i₀ i₀ :=
    mem_accordDom_iff.mp (trueAccordParam_mem_accordDom (PosDef.mem_accordDom hΘ)) i₀
  have hle : |trueAccordParam ΘStar i₀ i₀| ≤ kappaOmega ΘStar :=
    (Matrix.abs_entry_le_entryMaxNorm (trueAccordParam ΘStar) i₀ i₀).trans
      ((entryMaxNorm_le_linftyOpNorm _).trans_eq (kappaOmega_def ΘStar).symm)
  exact lt_of_lt_of_le (abs_pos.mpr hpos.ne') hle

/-- Finite-sample `ℓ₁` and Frobenius estimation error bounds for the ACCORD estimator under
independent observations with sub-Gaussian standardized coordinates and uniform `(2, 2 + η)`
directional moment conditions. -/
theorem accord_l2_consistency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {ν : Measure (Fin p → ℝ)}
    {X : Fin n → Ω → Fin p → ℝ} (hindep : iIndepFun X μ)
    (hlaw : ∀ k : Fin n, HasLaw (X k) ν μ)
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hcov : ∀ k : Fin n, ∀ i j : Fin p, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j)
    (hSigma : SigmaStar = ΘStar⁻¹)
    {σ α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (hsubG : ∀ k : Fin n, ∀ j : Fin p,
      HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (SigmaStar j j)) (σ ^ 2).toNNReal μ)
    (hmom : ∀ y : Fin p → ℝ, (∑ j : Fin p, y j ^ 2 = 1) →
      α ≤ ∫ x, (∑ j : Fin p, x j * y j) ^ 2 ∂ν ∧
        ∫ x, |∑ j : Fin p, x j * y j| ^ (2 + η) ∂ν ≤ β ^ (2 + η)) :
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
    let κ : ℝ := rscKappa α
    let c₀ : ℝ := max (rscC0 α β η σ M) (rscKappa α / 2)
    let c₁ : ℝ := rscC1 α β η
    let c₂ : ℝ := rscC2 α β η
    let lam : ℝ :=
      64 * (1 + 4 * σ ^ 2) * kappaOmega ΘStar * M * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))
    (0 < κ ∧ 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂) ∧
      (max ((64 * c₀ ^ 2 / κ ^ 2) * ((matrixSupport ΘStar).card : ℝ) * Real.log (p : ℝ))
          ((1 / 16 : ℝ) * Real.log (p : ℝ)) < (n : ℝ) →
        1 - c₁ * Real.exp (-c₂ * (n : ℝ)) - 4 / (p : ℝ) ^ 2 ≤
          μ.real {ω |
            (∃ ΩHat,
              IsAccordEstimator (TauCeti.sampleSecondMoment fun k j ↦ X k ω j) lam ΩHat) ∧
              ∀ ΩHat,
                IsAccordEstimator (TauCeti.sampleSecondMoment fun k j ↦ X k ω j) lam ΩHat →
                  (ΩHat - trueAccordParam ΘStar).entryL1Norm ≤
                      16 * κ⁻¹ * lam * ((matrixSupport ΘStar).card : ℝ) ∧
                    (ΩHat - trueAccordParam ΘStar).frobNorm ≤
                      4 * κ⁻¹ * lam * Real.sqrt ((matrixSupport ΘStar).card : ℝ)}) := by
  intro M κ c₀ c₁ c₂ lam
  have hκ_pos : 0 < κ := rscKappa_pos hα
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (rscC0_pos hα hβ σ M) (le_max_left _ _)
  have hc₁_pos : 0 < c₁ := rscC1_pos α β η
  have hc₂_pos : 0 < c₂ := rscC2_pos hα hβ
  refine ⟨⟨hκ_pos, hc₀_pos, hc₁_pos, hc₂_pos⟩, fun hsample_cond ↦ ?_⟩
  by_cases hp3 : p < 3
  · have hp_cases : p = 1 ∨ p = 2 := by omega
    have hexp_pos : 0 < c₁ * Real.exp (-c₂ * (n : ℝ)) := mul_pos hc₁_pos (Real.exp_pos _)
    have hp4_ge1 : 1 ≤ 4 / (p : ℝ) ^ 2 := by
      rcases hp_cases with rfl | rfl <;> norm_num
    have hnonpos : 1 - c₁ * Real.exp (-c₂ * (n : ℝ)) - 4 / (p : ℝ) ^ 2 ≤ 0 := by linarith
    exact hnonpos.trans measureReal_nonneg
  · have hp_ge3 : 3 ≤ p := by omega
    have hp_real_gt1 : (1 : ℝ) < (p : ℝ) := by
      have : (3 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp_ge3
      linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_real_gt1
    obtain ⟨hdiag_ge, _, _, hΘ_pd, hInv⟩ := posDef_cov_and_prec_of_second_moment hn hp hlaw hcov
      hSigma hα hsubG fun y hy ↦ (hmom y hy).1
    have hdiag_pos : ∀ j : Fin p, 0 < SigmaStar j j := fun j ↦ hα.trans_le (hdiag_ge j)
    have hdiag_le : ∀ j : Fin p, SigmaStar j j ≤ M := fun j ↦
      Finset.le_sup' (fun i ↦ SigmaStar i i) (Finset.mem_univ j)
    have hM_pos : 0 < M := (hdiag_pos ⟨0, hp⟩).trans_le (hdiag_le ⟨0, hp⟩)
    have hΘ_dom : ΘStar ∈ accordDom p := PosDef.mem_accordDom hΘ_pd
    have hκΩ_pos : 0 < kappaOmega ΘStar := kappaOmega_pos_of_posDef hp hΘ_pd
    have hq_pos : 0 < 1 + 4 * σ ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos hlog_pos hn_pos)
    have hlam_pos : 0 < lam := by
      dsimp only [lam]; positivity
    have hcard_pos : (1 : ℝ) ≤ ((matrixSupport ΘStar).card : ℝ) := by
      have hmem : (⟨0, hp⟩, ⟨0, hp⟩) ∈ matrixSupport ΘStar :=
        mem_matrixSupport_iff.mpr (mem_accordDom_iff.mp hΘ_dom ⟨0, hp⟩).ne'
      exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
    have hn_gt_rsc :
        (64 * c₀ ^ 2 / κ ^ 2) * ((matrixSupport ΘStar).card : ℝ) * Real.log (p : ℝ) < (n : ℝ) :=
      (le_max_left _ _).trans_lt hsample_cond
    have h16_le : 16 ≤ 64 * c₀ ^ 2 / κ ^ 2 := by
      have hc₀_ge : κ / 2 ≤ c₀ := le_max_right _ _
      have hsq : (κ / 2) ^ 2 ≤ c₀ ^ 2 := pow_le_pow_left₀ (by positivity) hc₀_ge 2
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 64 / κ ^ 2 by positivity)
      have hl : 64 / κ ^ 2 * (κ / 2) ^ 2 = 16 := by field_simp [hκ_pos.ne']; ring
      have hr : 64 / κ ^ 2 * c₀ ^ 2 = 64 * c₀ ^ 2 / κ ^ 2 := by ring
      linarith
    have hn_gt_16log : 16 * Real.log (p : ℝ) < (n : ℝ) := by
      have hle : 16 * Real.log (p : ℝ) ≤
          (64 * c₀ ^ 2 / κ ^ 2) * ((matrixSupport ΘStar).card : ℝ) * Real.log (p : ℝ) := by
        have h1 : 16 ≤ (64 * c₀ ^ 2 / κ ^ 2) * ((matrixSupport ΘStar).card : ℝ) := by
          nlinarith
        exact mul_le_mul_of_nonneg_right h1 hlog_pos.le
      exact hle.trans_lt hn_gt_rsc
    have hsample_rsc :
        Real.sqrt ((matrixSupport ΘStar).card * Real.log (p : ℝ) / (n : ℝ)) ≤ κ / (8 * c₀) := by
      have hsq : ((matrixSupport ΘStar).card : ℝ) * Real.log (p : ℝ) / (n : ℝ) ≤
          (κ / (8 * c₀)) ^ 2 := by
        rw [div_le_iff₀ hn_pos]
        have h1 : ((matrixSupport ΘStar).card : ℝ) * Real.log (p : ℝ) ≤
            (n : ℝ) / (64 * c₀ ^ 2 / κ ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        refine h1.trans_eq ?_
        field_simp [hκ_pos.ne', hc₀_pos.ne']
        ring
      calc Real.sqrt ((matrixSupport ΘStar).card * Real.log (p : ℝ) / (n : ℝ))
          ≤ Real.sqrt ((κ / (8 * c₀)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = κ / (8 * c₀) := Real.sqrt_sq (by positivity)
    set t : ℝ := 32 * (1 + 4 * σ ^ 2) * M * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))
    have ht_nn : 0 ≤ t := by positivity
    have hlog_div_le : Real.log (p : ℝ) / (n : ℝ) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    have hsqrt_le : Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) ≤ 1 / 4 := by
      calc Real.sqrt (Real.log (p : ℝ) / (n : ℝ))
          ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 1 / 4 := Real.sqrt_sq (by norm_num)
    have ht_le : t ≤ 8 * (1 + 4 * σ ^ 2) * M := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_le
        (show 0 ≤ 32 * (1 + 4 * σ ^ 2) * M by positivity)
      exact h1.trans_eq (by ring)
    let A_rsc : Set Ω := {ω | ∀ Δ : Matrix (Fin p) (Fin p) ℝ,
      trueAccordParam ΘStar + Δ ∈ accordDom p →
        rscKappa α * Δ.frobNorm ^ 2 -
            rscC0 α β η σ M * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) *
              Δ.frobNorm * Δ.entryL1Norm ≤
          accordBregmanError (TauCeti.sampleSecondMoment fun k j ↦ X k ω j)
            (trueAccordParam ΘStar) Δ}
    let B_bad : Set Ω := {ω | ∃ i j : Fin p,
      t < |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - SigmaStar i j|}
    let A_good : Set Ω := {ω |
      (∃ ΩHat,
        IsAccordEstimator (TauCeti.sampleSecondMoment fun k j ↦ X k ω j) lam ΩHat) ∧
        ∀ ΩHat,
          IsAccordEstimator (TauCeti.sampleSecondMoment fun k j ↦ X k ω j) lam ΩHat →
            (ΩHat - trueAccordParam ΘStar).entryL1Norm ≤
                16 * κ⁻¹ * lam * ((matrixSupport ΘStar).card : ℝ) ∧
              (ΩHat - trueAccordParam ΘStar).frobNorm ≤
                4 * κ⁻¹ * lam * Real.sqrt ((matrixSupport ΘStar).card : ℝ)}
    have hArsc := accord_restricted_strong_convexity hn hp hindep hlaw hcov hSigma hα hβ hη hsubG
      hmom
    change 1 - c₁ * Real.exp (-c₂ * (n : ℝ)) ≤ μ.real A_rsc at hArsc
    have hBbad_le := measureReal_exists_abs_sampleSecondMoment_sub_gt_le_of_hasSubgaussianMGF
      hn hindep hcov hdiag_pos hdiag_le hsubG ht_nn ht_le
    have hBbad_p2 : μ.real B_bad ≤ 4 / (p : ℝ) ^ 2 := by
      have hexp_eq : -(n : ℝ) * t ^ 2 / (128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2) =
          -((8 : ℕ) : ℝ) * Real.log (p : ℝ) := by
        dsimp only [t]
        rw [mul_pow, Real.sq_sqrt (div_pos hlog_pos hn_pos).le]
        have hq0 : (1 + 4 * σ ^ 2) ≠ 0 := hq_pos.ne'
        have hM0 : M ≠ 0 := hM_pos.ne'
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        norm_num; field_simp; ring
      have hexp_val : Real.exp (-((8 : ℕ) : ℝ) * Real.log (p : ℝ)) = ((p : ℝ) ^ 8)⁻¹ := by
        rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp_pos]
      have hp_pow : (p : ℝ) ^ 2 / (p : ℝ) ^ 8 ≤ 1 / (p : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := one_le_pow₀ hp_real_gt1.le
        rw [div_le_div_iff₀ (pow_pos hp_pos 8) (pow_pos hp_pos 2)]
        calc (p : ℝ) ^ 2 * (p : ℝ) ^ 2 = (p : ℝ) ^ 4 := by ring
          _ ≤ (p : ℝ) ^ 4 * (p : ℝ) ^ 4 := le_mul_of_one_le_right (by positivity) h1
          _ = 1 * (p : ℝ) ^ 8 := by ring
      refine hBbad_le.trans ?_
      rw [Fintype.card_fin, hexp_eq, hexp_val]
      calc 4 * (p : ℝ) ^ 2 * ((p : ℝ) ^ 8)⁻¹ = 4 * ((p : ℝ) ^ 2 / (p : ℝ) ^ 8) := by ring
        _ ≤ 4 * (1 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hp_pow (by norm_num)
        _ = 4 / (p : ℝ) ^ 2 := by ring
    have hsub : A_rsc ∩ B_badᶜ ⊆ A_good := by
      rintro ω ⟨hω_rsc, hω_good⟩
      let S := TauCeti.sampleSecondMoment fun k j ↦ X k ω j
      have hS_psd : S.PosSemidef := sampleSecondMoment_posSemidef _
      refine ⟨exists_isAccordEstimator hS_psd hlam_pos, fun ΩHat hOpt ↦ ?_⟩
      have hS_diff_le : Matrix.entryMaxNorm (S - SigmaStar) ≤ t := by
        rw [entryMaxNorm_le_iff_of_nonneg ht_nn]
        intro i j
        have hnot :
            ¬ t < |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - SigmaStar i j| :=
          fun hlt ↦ hω_good ⟨i, j, hlt⟩
        rw [Matrix.sub_apply]
        exact le_of_not_gt hnot
      have hgrad_eq : accordEmpGrad S (trueAccordParam ΘStar) =
          trueAccordParam ΘStar * (S - SigmaStar) := by
        rw [accordEmpGrad_def, ← trueAccordParam_mul_cov hΘ_dom hInv, Matrix.mul_sub]
        abel
      have hgrad_bd :
          Matrix.entryMaxNorm (accordEmpGrad S (trueAccordParam ΘStar)) ≤ lam / 2 := by
        rw [hgrad_eq]
        calc Matrix.entryMaxNorm (trueAccordParam ΘStar * (S - SigmaStar))
            ≤ Matrix.linftyOpNorm (trueAccordParam ΘStar) *
                Matrix.entryMaxNorm (S - SigmaStar) :=
              entryMaxNorm_mul_le _ _
          _ = kappaOmega ΘStar * Matrix.entryMaxNorm (S - SigmaStar) := by rw [kappaOmega_def]
          _ ≤ kappaOmega ΘStar * t := mul_le_mul_of_nonneg_left hS_diff_le (kappaOmega_nonneg _)
          _ = lam / 2 := by dsimp only [t, lam]; ring
      have hrsc_ω : ∀ Δ : Matrix (Fin p) (Fin p) ℝ, trueAccordParam ΘStar + Δ ∈ accordDom p →
          κ * Δ.frobNorm ^ 2 -
              c₀ * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm * Δ.entryL1Norm ≤
            accordBregmanError S (trueAccordParam ΘStar) Δ := fun Δ hΔ ↦ by
        have hc₀_le : rscC0 α β η σ M ≤ c₀ := le_max_left _ _
        have hnn : 0 ≤ Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm * Δ.entryL1Norm :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Matrix.frobNorm_nonneg Δ))
            (Matrix.entryL1Norm_nonneg Δ)
        have hdiff : rscC0 α β η σ M *
            (Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm * Δ.entryL1Norm) ≤
            c₀ * (Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * Δ.frobNorm * Δ.entryL1Norm) :=
          mul_le_mul_of_nonneg_right hc₀_le hnn
        have hωr := hω_rsc Δ hΔ
        dsimp only [κ]
        linarith
      obtain ⟨_, hfrob, hl1⟩ := deterministic_accord_l1_frob_bound hS_psd hΘ_pd hlam_pos hκ_pos
        hc₀_pos hOpt hgrad_bd hrsc_ω hsample_rsc
      exact ⟨hl1, hfrob⟩
    have hsplit : A_rsc ⊆ (A_rsc ∩ B_badᶜ) ∪ B_bad := fun ω hω ↦ by
      by_cases hb : ω ∈ B_bad
      · exact Or.inr hb
      · exact Or.inl ⟨hω, hb⟩
    have hmeas_chain : μ.real A_rsc ≤ μ.real A_good + μ.real B_bad := by
      have h1 : μ.real A_rsc ≤ μ.real ((A_rsc ∩ B_badᶜ) ∪ B_bad) :=
        measureReal_mono hsplit (measure_ne_top μ _)
      have h2 : μ.real ((A_rsc ∩ B_badᶜ) ∪ B_bad) ≤ μ.real (A_rsc ∩ B_badᶜ) + μ.real B_bad :=
        measureReal_union_le _ _
      have h3 : μ.real (A_rsc ∩ B_badᶜ) ≤ μ.real A_good :=
        measureReal_mono hsub (measure_ne_top μ _)
      linarith
    linarith

end HighDimL2Consistency

section RemarkBounds

/-- Every entry of a symmetric positive semidefinite matrix satisfies
`|Θ_{ij}| ≤ √(Θ_{ii} Θ_{jj})`. -/
theorem abs_entry_le_sqrt_diag_mul_of_posSemidef {p : ℕ}
    {Θ : Matrix (Fin p) (Fin p) ℝ} (hΘ : Θ.PosSemidef) (i j : Fin p) :
    |Θ i j| ≤ Real.sqrt (Θ i i * Θ j j) := by
  have hSymm : Θ.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hΘ.isHermitian.eq
  have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * Θ i i + 2 * a * b * Θ i j + b ^ 2 * Θ j j := fun a b ↦ by
    let v : Fin p → ℝ := a • Pi.single i 1 + b • Pi.single j 1
    have hnn : 0 ≤ dotProduct v (Θ *ᵥ v) := by simpa using hΘ.dotProduct_mulVec_nonneg v
    have hsingle : ∀ k l : Fin p,
        dotProduct (Pi.single k (1 : ℝ)) (Θ *ᵥ Pi.single l (1 : ℝ)) = Θ k l := fun k l ↦ by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hval : dotProduct v (Θ *ᵥ v) = a ^ 2 * Θ i i + 2 * a * b * Θ i j + b ^ 2 * Θ j j := by
      simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hsingle, hSymm.apply j i]
      ring
    linarith
  have hii_nn : 0 ≤ Θ i i := by simpa using hquad 1 0
  have hjj_nn : 0 ≤ Θ j j := by simpa using hquad 0 1
  have hsq : Θ i j ^ 2 ≤ Θ i i * Θ j j := by
    rcases eq_or_lt_of_le hii_nn with hii0 | hii_pos
    · have h0 := hquad (-(Θ j j + 1)) (Θ i j)
      rw [← hii0, mul_zero, zero_add] at h0
      have hij0 : Θ i j = 0 := by nlinarith
      simp [hij0, ← hii0]
    · have h0 := hquad (-Θ i j) (Θ i i)
      have hfactor : (-Θ i j) ^ 2 * Θ i i + 2 * (-Θ i j) * Θ i i * Θ i j + Θ i i ^ 2 * Θ j j =
          Θ i i * (Θ i i * Θ j j - Θ i j ^ 2) := by ring
      rw [hfactor] at h0
      nlinarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Upper bound `κ_{Ω*} ≤ maxRowDegree Θ* * max_i √(Θ*_{ii})` for positive definite `Θ*` and
`1 ≤ p`. -/
theorem kappaOmega_le_maxRowDegree_mul_sup_sqrt_diag {p : ℕ} (hp : 1 ≤ p)
    {ΘStar : Matrix (Fin p) (Fin p) ℝ} (hΘ : ΘStar.PosDef) :
    kappaOmega ΘStar ≤ (maxRowDegree ΘStar : ℝ) *
      Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i ↦ Real.sqrt (ΘStar i i)) := by
  have hDom : ΘStar ∈ accordDom p := PosDef.mem_accordDom hΘ
  let i₀ : Fin p := ⟨0, hp⟩
  let M_rt : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ (fun i ↦ Real.sqrt (ΘStar i i))
  have hM_nn : 0 ≤ M_rt :=
    (Real.sqrt_nonneg _).trans
      (Finset.le_sup' (fun i ↦ Real.sqrt (ΘStar i i)) (Finset.mem_univ i₀))
  have hsupp : matrixSupport (trueAccordParam ΘStar) ⊆ matrixSupport ΘStar :=
    (matrixSupport_trueAccordParam hDom).subset
  have hentry : Matrix.entryMaxNorm (trueAccordParam ΘStar) ≤ M_rt := by
    rw [entryMaxNorm_le_iff_of_nonneg hM_nn]
    intro i j
    have hii_pos : 0 < ΘStar i i := mem_accordDom_iff.mp hDom i
    have hsi : 0 < Real.sqrt (ΘStar i i) := Real.sqrt_pos.mpr hii_pos
    have habs := abs_entry_le_sqrt_diag_mul_of_posSemidef hΘ.posSemidef i j
    rw [Real.sqrt_mul hii_pos.le] at habs
    rw [trueAccordParam_apply, abs_mul, abs_of_pos (inv_pos.mpr hsi)]
    have hle : (Real.sqrt (ΘStar i i))⁻¹ * |ΘStar i j| ≤ Real.sqrt (ΘStar j j) := by
      calc (Real.sqrt (ΘStar i i))⁻¹ * |ΘStar i j|
          ≤ (Real.sqrt (ΘStar i i))⁻¹ * (Real.sqrt (ΘStar i i) * Real.sqrt (ΘStar j j)) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = Real.sqrt (ΘStar j j) := by rw [← mul_assoc, inv_mul_cancel₀ hsi.ne', one_mul]
    exact hle.trans (Finset.le_sup' (fun k ↦ Real.sqrt (ΘStar k k)) (Finset.mem_univ j))
  rw [kappaOmega_def]
  exact (linftyOpNorm_le_of_support_subset hsupp).trans
    (mul_le_mul_of_nonneg_left hentry (Nat.cast_nonneg _))

/-- Diagonal bound `Θ*_{ii} ≤ α⁻¹` and `κ_{Ω*} ≤ maxRowDegree Θ* / √α` whenever `Θ* Σ* = 1` and
the minimum Rayleigh quotient of `Σ*` on the unit sphere is at least `α > 0`. -/
theorem kappaOmega_le_maxRowDegree_div_sqrt_of_minEig {p : ℕ}
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ} (hΘ : ΘStar.PosDef)
    (hInv : ΘStar * SigmaStar = 1) {α : ℝ} (hα : 0 < α)
    (hmineig : ∀ y : Fin p → ℝ, (∑ j : Fin p, y j ^ 2 = 1) →
      α ≤ dotProduct y (SigmaStar *ᵥ y)) :
    (∀ i : Fin p, ΘStar i i ≤ α⁻¹) ∧
      kappaOmega ΘStar ≤ (maxRowDegree ΘStar : ℝ) / Real.sqrt α := by
  have hUnit : IsUnit ΘStar.det := isUnit_iff_ne_zero.mpr hΘ.det_pos.ne'
  have hSigma_eq : SigmaStar = ΘStar⁻¹ := by
    calc SigmaStar = ΘStar⁻¹ * (ΘStar * SigmaStar) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul ΘStar hUnit, Matrix.one_mul]
      _ = ΘStar⁻¹ := by rw [hInv, Matrix.mul_one]
  have hInvL : SigmaStar * ΘStar = 1 := by
    rw [hSigma_eq, Matrix.nonsing_inv_mul ΘStar hUnit]
  have hdiag : ∀ i : Fin p, ΘStar i i ≤ α⁻¹ := fun i ↦ by
    have hii_pos : 0 < ΘStar i i := hΘ.diag_pos
    let ei : Fin p → ℝ := Pi.single i 1
    let v : Fin p → ℝ := ΘStar *ᵥ ei
    have hv_apply : ∀ k : Fin p, v k = ΘStar k i := fun k ↦ by
      simp [v, ei]
    have hv_norm2_pos : 0 < ∑ j : Fin p, v j ^ 2 := by
      refine lt_of_lt_of_le (sq_pos_of_ne_zero (hv_apply i ▸ hii_pos.ne')) ?_
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    let r : ℝ := Real.sqrt (∑ j : Fin p, v j ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_norm2_pos
    let y : Fin p → ℝ := r⁻¹ • v
    have hy : ∑ j : Fin p, y j ^ 2 = 1 := by
      simp only [y, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow]
      rw [Real.sq_sqrt hv_norm2_pos.le, inv_mul_cancel₀ hv_norm2_pos.ne']
    have heig := hmineig y hy
    have hquad_y : dotProduct y (SigmaStar *ᵥ y) =
        r⁻¹ ^ 2 * dotProduct v (SigmaStar *ᵥ v) := by
      simp only [y, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    have hSv : SigmaStar *ᵥ v = ei := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, hInvL, Matrix.one_mulVec]
    have hvSv : dotProduct v (SigmaStar *ᵥ v) = ΘStar i i := by
      rw [hSv]
      simp [dotProduct, hv_apply, ei, Pi.single_apply]
    rw [hquad_y, hvSv] at heig
    have hr2 : r ^ 2 = ∑ j : Fin p, v j ^ 2 := Real.sq_sqrt hv_norm2_pos.le
    have hv_ge : ΘStar i i ^ 2 ≤ ∑ j : Fin p, v j ^ 2 := by
      simpa [hv_apply] using Finset.single_le_sum (f := fun j : Fin p ↦ v j ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hmul : α * r ^ 2 ≤ ΘStar i i := by
      have h1 := mul_le_mul_of_nonneg_left heig (sq_nonneg r)
      have hl : r ^ 2 * (r⁻¹ ^ 2 * ΘStar i i) = ΘStar i i := by field_simp [hr_pos.ne']
      linarith
    have hsq_le : α * ΘStar i i ^ 2 ≤ ΘStar i i := by
      have h1 : α * ΘStar i i ^ 2 ≤ α * r ^ 2 :=
        mul_le_mul_of_nonneg_left (hv_ge.trans_eq hr2.symm) hα.le
      exact h1.trans hmul
    have hα_le : α * ΘStar i i ≤ 1 := by
      have h1 : (α * ΘStar i i) * ΘStar i i ≤ 1 * ΘStar i i := by nlinarith
      exact le_of_mul_le_mul_right h1 hii_pos
    rw [inv_eq_one_div, le_div_iff₀ hα]
    linarith
  refine ⟨hdiag, ?_⟩
  by_cases hp : 1 ≤ p
  · have hsup_le :
        Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i ↦ Real.sqrt (ΘStar i i)) ≤
          (Real.sqrt α)⁻¹ := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact (Real.sqrt_le_sqrt (hdiag i)).trans_eq (Real.sqrt_inv α)
    calc kappaOmega ΘStar
        ≤ (maxRowDegree ΘStar : ℝ) *
            Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i ↦ Real.sqrt (ΘStar i i)) :=
          kappaOmega_le_maxRowDegree_mul_sup_sqrt_diag hp hΘ
      _ ≤ (maxRowDegree ΘStar : ℝ) * (Real.sqrt α)⁻¹ :=
          mul_le_mul_of_nonneg_left hsup_le (Nat.cast_nonneg _)
      _ = (maxRowDegree ΘStar : ℝ) / Real.sqrt α := by rw [div_eq_mul_inv]
  · have hp0 : p = 0 := by omega
    subst hp0
    have hz : kappaOmega ΘStar = 0 := by
      rw [kappaOmega_def, Matrix.linftyOpNorm_def]
      simp
    rw [hz]
    positivity

end RemarkBounds

section NonvacuityWitness

private def radBool3 (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def boolUniformMeasure3 : Measure Bool :=
  (1 / 2 : ℝ≥0) • Measure.dirac false + (1 / 2 : ℝ≥0) • Measure.dirac true

private theorem boolUniformMeasure3_map_radBool :
    boolUniformMeasure3.map radBool3 = TauCeti.Probability.rademacherMeasure := by
  have hm : Measurable radBool3 := measurable_of_countable _
  rw [boolUniformMeasure3, TauCeti.Probability.rademacherMeasure_eq, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable]
  simp [hm, radBool3]

private instance instIsProbabilityMeasureBoolUniformMeasure3 :
    IsProbabilityMeasure boolUniformMeasure3 :=
  ⟨by rw [← Set.preimage_univ (f := radBool3), ← Measure.map_apply (measurable_of_countable _)
    MeasurableSet.univ, boolUniformMeasure3_map_radBool, measure_univ]⟩

/-- Joint non-vacuity witness for `accord_l2_consistency` and `accord_restricted_strong_convexity`:
at `p = 3`, `Σ* = Θ* = 1`, `(α, β, η, σ) = (1, 2, 1, 1)`, and i.i.d. Rademacher coordinate vectors,
for sufficiently large `n ≥ 1` all hypotheses hold simultaneously together with the sample-size
condition and a strictly positive high-probability lower bound
`0 < 1 - c₁ * exp (-c₂ * n) - 4 / 3²`. -/
theorem accord_l2_consistency_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (n : ℕ) (_ : 1 ≤ n) (ν : Measure (Fin 3 → ℝ))
      (X : Fin n → Ω → Fin 3 → ℝ) (SigmaStar ΘStar : Matrix (Fin 3) (Fin 3) ℝ)
      (σ α β η : ℝ),
      iIndepFun X μ ∧ (∀ k : Fin n, HasLaw (X k) ν μ) ∧
        (∀ k : Fin n, ∀ i j : Fin 3, ∫ ω, X k ω i * X k ω j ∂μ = SigmaStar i j) ∧
        SigmaStar = ΘStar⁻¹ ∧ 0 < α ∧ 0 < β ∧ 0 < η ∧
        (∀ k : Fin n, ∀ j : Fin 3,
          HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (SigmaStar j j))
            (σ ^ 2).toNNReal μ) ∧
        (∀ y : Fin 3 → ℝ, (∑ j : Fin 3, y j ^ 2 = 1) →
          α ≤ ∫ x, (∑ j : Fin 3, x j * y j) ^ 2 ∂ν ∧
            ∫ x, |∑ j : Fin 3, x j * y j| ^ (2 + η) ∂ν ≤ β ^ (2 + η)) ∧
        (let M : ℝ :=
           Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i ↦ SigmaStar i i
         let κ : ℝ := rscKappa α
         let c₀ : ℝ := max (rscC0 α β η σ M) (rscKappa α / 2)
         let c₁ : ℝ := rscC1 α β η
         let c₂ : ℝ := rscC2 α β η
         max ((64 * c₀ ^ 2 / κ ^ 2) * ((matrixSupport ΘStar).card : ℝ) * Real.log (3 : ℝ))
             ((1 / 16 : ℝ) * Real.log (3 : ℝ)) < (n : ℝ) ∧
           0 < 1 - c₁ * Real.exp (-c₂ * (n : ℝ)) - 4 / (3 : ℝ) ^ 2) := by
  let Sigma₀ : Matrix (Fin 3) (Fin 3) ℝ := 1
  let Θ₀ : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hM_eq : (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun i : Fin 3 ↦ Sigma₀ i i) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [Sigma₀])
      ((Finset.le_sup' (fun i : Fin 3 ↦ Sigma₀ i i) (Finset.mem_univ 0)).trans_eq'
        (by simp [Sigma₀]))
  let κ : ℝ := rscKappa 1
  let c₀ : ℝ := max (rscC0 1 2 1 1 1) (rscKappa 1 / 2)
  let c₁ : ℝ := rscC1 1 2 1
  let c₂ : ℝ := rscC2 1 2 1
  have hc₁_pos : 0 < c₁ := rscC1_pos 1 2 1
  have hc₂_pos : 0 < c₂ := rscC2_pos zero_lt_one (by norm_num)
  let B : ℝ := max
    (max ((64 * c₀ ^ 2 / κ ^ 2) * ((matrixSupport Θ₀).card : ℝ) * Real.log (3 : ℝ))
      ((1 / 16 : ℝ) * Real.log (3 : ℝ)))
    (max 1 (2 * c₁ / c₂))
  obtain ⟨n, hnB⟩ := exists_nat_gt B
  have hn_ge1 : 1 ≤ n := by
    have h1 : (1 : ℝ) < (n : ℝ) :=
      ((le_max_left 1 (2 * c₁ / c₂)).trans (le_max_right _ _)).trans_lt hnB
    exact Nat.succ_le_of_lt (by exact_mod_cast (zero_lt_one.trans h1))
  let ν₀ : Measure (Fin 3 → Bool) := Measure.pi fun _ : Fin 3 ↦ boolUniformMeasure3
  let Ω := Fin n → Fin 3 → Bool
  let μ : Measure Ω := Measure.pi fun _ : Fin n ↦ ν₀
  let radVec3 : (Fin 3 → Bool) → (Fin 3 → ℝ) := fun v j ↦ radBool3 (v j)
  have hm_rad : Measurable radBool3 := measurable_of_countable _
  have hm_vec : Measurable radVec3 := measurable_pi_iff.mpr fun j ↦
    hm_rad.comp (measurable_pi_apply j)
  let ν : Measure (Fin 3 → ℝ) := ν₀.map radVec3
  let X : Fin n → Ω → Fin 3 → ℝ := fun k ω ↦ radVec3 (ω k)
  have hlaw_row (k : Fin n) := (measurePreserving_eval (fun _ : Fin n ↦ ν₀) k).hasLaw
  have hlaw_coord (a : Fin 3) := (measurePreserving_eval (fun _ ↦ boolUniformMeasure3) a).hasLaw
  have hlaw_rad (k : Fin n) (i : Fin 3) : HasLaw (fun ω : Ω ↦ radBool3 (ω k i))
      TauCeti.Probability.rademacherMeasure μ :=
    ⟨(hm_rad.comp ((measurable_pi_apply i).comp (measurable_pi_apply k))).aemeasurable, by
      change Measure.map (radBool3 ∘ fun ω : Ω ↦ ω k i) μ = _
      rw [← Measure.map_map hm_rad ((measurable_pi_apply i).comp (measurable_pi_apply k)),
        ((hlaw_coord i).fun_comp (hlaw_row k)).map_eq, boolUniformMeasure3_map_radBool]⟩
  have hindep : iIndepFun X μ :=
    iIndepFun_pi (X := fun (_ : Fin n) (v : Fin 3 → Bool) ↦ radVec3 v) fun _ ↦
      hm_vec.aemeasurable
  have hlaw : ∀ k : Fin n, HasLaw (X k) ν μ := fun k ↦
    ⟨(hm_vec.comp (measurable_pi_apply k)).aemeasurable, by
      change Measure.map (radVec3 ∘ fun ω : Ω ↦ ω k) μ = ν₀.map radVec3
      rw [← Measure.map_map hm_vec (measurable_pi_apply k), (hlaw_row k).map_eq]⟩
  have hind_ν : iIndepFun (fun a (v : Fin 3 → Bool) ↦ radBool3 (v a)) ν₀ :=
    iIndepFun_pi (X := fun (_ : Fin 3) b ↦ radBool3 b) fun _ ↦ hm_rad.aemeasurable
  have hmean_rad (i : Fin 3) : ∫ v : Fin 3 → Bool, radBool3 (v i) ∂ν₀ = 0 :=
    (HasLaw.mk (hm_rad.comp (measurable_pi_apply i)).aemeasurable (by
      rw [← Measure.map_map hm_rad (measurable_pi_apply i), (hlaw_coord i).map_eq,
        boolUniformMeasure3_map_radBool])).integral_eq.trans
      TauCeti.Probability.integral_id_rademacherMeasure
  have hcov_ν (i j : Fin 3) :
      ∫ v : Fin 3 → Bool, radBool3 (v i) * radBool3 (v j) ∂ν₀ = Sigma₀ i j := by
    by_cases hij : i = j
    · subst hij; simp [show ∀ v : Fin 3 → Bool, radBool3 (v i) * radBool3 (v i) = 1 from
        fun v ↦ by simp only [radBool3]; cases v i <;> norm_num, Sigma₀]
    · have hprod := (hind_ν.indepFun hij).integral_bilin Integrable.of_finite
        Integrable.of_finite (ContinuousLinearMap.mul ℝ ℝ)
      simpa [ContinuousLinearMap.mul_apply', hmean_rad i, Sigma₀, hij] using hprod
  have hcov (k : Fin n) (i j : Fin 3) : ∫ ω, X k ω i * X k ω j ∂μ = Sigma₀ i j := by
    have hc : ∫ ω, X k ω i * X k ω j ∂μ =
        ∫ v : Fin 3 → Bool, radBool3 (v i) * radBool3 (v j) ∂ν₀ := by
      change ∫ ω, (fun v : Fin 3 → Bool ↦ radBool3 (v i) * radBool3 (v j)) ((fun ω ↦ ω k) ω)
        ∂μ = _
      exact (hlaw_row k).integral_comp (Measurable.of_discrete
        (f := fun v ↦ radBool3 (v i) * radBool3 (v j))).aestronglyMeasurable
    exact hc.trans (hcov_ν i j)
  have hsubG (k : Fin n) (j : Fin 3) :
      HasSubgaussianMGF (fun ω ↦ X k ω j / Real.sqrt (Sigma₀ j j)) ((1 : ℝ) ^ 2).toNNReal μ := by
    have hdiag : Sigma₀ j j = 1 := by simp [Sigma₀]
    rw [show (fun ω ↦ X k ω j / Real.sqrt (Sigma₀ j j)) = fun ω ↦ radBool3 (ω k j) from
      funext fun ω ↦ by simp [X, radVec3, hdiag], show ((1 : ℝ) ^ 2).toNNReal = 1 by ext; simp]
    exact hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hlaw_rad k j)
  have hmom : ∀ y : Fin 3 → ℝ, (∑ j : Fin 3, y j ^ 2 = 1) →
      (1 : ℝ) ≤ ∫ x, (∑ j : Fin 3, x j * y j) ^ 2 ∂ν ∧
        ∫ x, |∑ j : Fin 3, x j * y j| ^ (2 + (1 : ℝ)) ∂ν ≤ (2 : ℝ) ^ (2 + (1 : ℝ)) := by
    intro y hy
    have hmap2 : ∫ x, (∑ j : Fin 3, x j * y j) ^ 2 ∂ν =
        ∫ v : Fin 3 → Bool, (∑ j : Fin 3, radVec3 v j * y j) ^ 2 ∂ν₀ :=
      MeasureTheory.integral_map hm_vec.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))
    have hmap3 : ∫ x, |∑ j : Fin 3, x j * y j| ^ (2 + (1 : ℝ)) ∂ν =
        ∫ v : Fin 3 → Bool, |∑ j : Fin 3, radVec3 v j * y j| ^ (2 + (1 : ℝ)) ∂ν₀ :=
      MeasureTheory.integral_map hm_vec.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))
    refine ⟨?_, ?_⟩
    · rw [hmap2]
      have hsq : (fun v : Fin 3 → Bool ↦ (∑ j : Fin 3, radVec3 v j * y j) ^ 2) =
          fun v ↦ ∑ j : Fin 3, ∑ l : Fin 3, (y j * y l) * (radBool3 (v j) * radBool3 (v l)) := by
        ext v; rw [sq, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun l _ ↦ by dsimp [radVec3]; ring
      rw [hsq, MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      simp_rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
        integral_const_mul, hcov_ν]
      have hsum : (∑ j : Fin 3, ∑ l : Fin 3, y j * y l * Sigma₀ j l) = ∑ j : Fin 3, y j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Sigma₀, hlj.symm]) (by simp)]
        simp [Sigma₀, sq]
      rw [hsum, hy]
    · rw [hmap3]
      have hbd : ∀ v : Fin 3 → Bool,
          |∑ j : Fin 3, radVec3 v j * y j| ^ (2 + (1 : ℝ)) ≤ (2 : ℝ) ^ (2 + (1 : ℝ)) := by
        intro v
        have htri : |∑ j : Fin 3, radVec3 v j * y j| ≤ ∑ j : Fin 3, |y j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, show |radVec3 v j| = 1 by
            dsimp [radVec3, radBool3]; cases v j <;> norm_num, one_mul]
        have hsum_sq : (∑ j : Fin 3, |y j|) ^ 2 ≤ 4 := by
          rw [Fin.sum_univ_three] at hy ⊢
          nlinarith [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2),
            sq_nonneg (|y 0| - |y 1|), sq_nonneg (|y 0| - |y 2|), sq_nonneg (|y 1| - |y 2|)]
        have hle2 : |∑ j : Fin 3, radVec3 v j * y j| ≤ 2 :=
          htri.trans (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) (by nlinarith))
        exact Real.rpow_le_rpow (abs_nonneg _) hle2 (by norm_num)
      have hint := MeasureTheory.integral_mono (μ := ν₀) Integrable.of_finite
        (integrable_const _) hbd
      simpa using hint
  refine ⟨Ω, inferInstance, μ, inferInstance, n, hn_ge1, ν, X, Sigma₀, Θ₀, 1, 1, 2, 1,
    hindep, hlaw, hcov, by simp [Sigma₀, Θ₀], zero_lt_one, by norm_num, zero_lt_one,
    hsubG, hmom, ?_⟩
  dsimp only
  rw [hM_eq]
  refine ⟨(le_max_left _ (max 1 (2 * c₁ / c₂))).trans_lt hnB, ?_⟩
  have hnc : 2 * c₁ / c₂ < (n : ℝ) :=
    ((le_max_right 1 _).trans (le_max_right _ (max 1 (2 * c₁ / c₂)))).trans_lt hnB
  have hexp_ge : 2 * c₁ < Real.exp (c₂ * (n : ℝ)) := by
    have hmul : 2 * c₁ < c₂ * (n : ℝ) := ((div_lt_iff₀ hc₂_pos).mp hnc).trans_eq (mul_comm _ _)
    linarith [Real.add_one_le_exp (c₂ * (n : ℝ))]
  have hexp_lt : c₁ * Real.exp (-c₂ * (n : ℝ)) < 1 / 2 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  linarith

end NonvacuityWitness

end Papers.arxiv_2412_11554
