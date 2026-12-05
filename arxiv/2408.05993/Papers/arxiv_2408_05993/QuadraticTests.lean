module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario V. Wüthrich, "Auto-Calibration Tests
   for Discrete Finite Regression Functions", arXiv:2408.05993 (v1),
   https://arxiv.org/abs/2408.05993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05993.CurveArea

import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Unweighted Quadratic and Standardized Chi-Squared Tests

Formalizes the quadratic test variants in the Supplementary Example (`Manuscript.tex`, eqs. (A.4)
and (A.5)) of Mario V. Wüthrich, *Auto-Calibration Tests for Discrete Finite Regression Functions*
(`arXiv:2408.05993v1`):
1. Unweighted `L²`-norm test `n Ṽ_n^2 = n ∑_{k=1}^K (S_n^{(k)})^2 ⇒ ∑_{k=1}^K p_k τ_k^2 χ_k^2`
   (`Manuscript.tex`, eq. (A.4)).
2. Standardized Pearson-type `χ²` test `n ∑_{k=1}^K (S_n^{(k)})^2 / (p_k τ_k^2) ⇒ χ_K^2`
   (`Manuscript.tex`, eq. (A.5)).

## Main declarations
- `Papers.arxiv_2408_05993.tendstoInDistribution_mul_unweightedScoreSqSum`
- `Papers.arxiv_2408_05993.tendstoInDistribution_mul_chiSqTestStat`

## Source correspondence
- `Manuscript.tex` (`arXiv:2408.05993v1`), Supplementary
  Example, lines 768–785.

## Formalization Notes
- None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_05993

public section

section SupplementaryQuadraticTests

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- **Unweighted quadratic test asymptotics** (`Manuscript.tex`, eq. (A.4)):
Under auto-calibration of `π` for `(Y, X)`,
`n Ṽ_n^2 = n ∑_{k=1}^K (S_n^{(k)})^2 ⇒ ∑_{k=1}^K p_k τ_k^2 χ_k^2` as `n → ∞`,
where `(χ_k^2)_{k=1}^K` are i.i.d. `χ²(1)` random variables. -/
theorem tendstoInDistribution_mul_unweightedScoreSqSum {K : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {χSq : Fin K → Ω' → ℝ}
    (hχ_indep : iIndepFun χSq P')
    (hχ_law : ∀ k : Fin K, HasLaw (χSq k) (TauCeti.Probability.chiSquaredMeasure 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * unweightedScoreSqSum π levels Y_seq X_seq n ω)
      Filter.atTop
      (fun ω' ↦ ∑ k : Fin K,
        (levelProb P X π levels k * condVarLevel P Y X π levels k) * χSq k ω')
      (fun _ ↦ P) P' := by
  let σ : Fin K → ℝ := fun k ↦ √(levelProb P X π levels k * condVarLevel P Y X π levels k)
  let P_std : Measure (Fin K → ℝ) := Measure.pi (fun _ : Fin K ↦ gaussianReal 0 1)
  have : IsProbabilityMeasure P_std := Measure.pi.instIsProbabilityMeasure _
  let Z_std : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K) :=
    fun η ↦ WithLp.toLp 2 (fun k ↦ σ k * η k)
  let g : EuclideanSpace ℝ (Fin K) → ℝ := fun z ↦ ∑ k : Fin K, z k ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hclt := (tendstoInDistribution_sqrt_mul_empScoreVec hY hπ hX hcal hMono hRange hp
    hindep hident (hasLaw_stdGaussian_mul_score levels)).continuous_comp hg_cont
  have hpt (n : ℕ) (ω : Ω) :
      (n : ℝ) * unweightedScoreSqSum π levels Y_seq X_seq n ω =
        g (√(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω) := by
    rw [unweightedScoreSqSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PiLp.smul_apply, empScoreVec_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have hlim_law : P_std.map (g ∘ Z_std) =
      P'.map (fun ω' ↦ ∑ k : Fin K,
        (levelProb P X π levels k * condVarLevel P Y X π levels k) * χSq k ω') := by
    let ψ : (Fin K → ℝ) → ℝ := fun y ↦ ∑ k : Fin K,
      (levelProb P X π levels k * condVarLevel P Y X π levels k) * y k
    have hψ_meas : Measurable ψ :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
    have h1 : g ∘ Z_std = ψ ∘ (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) := by
      ext η
      simp only [Function.comp_apply, g, Z_std, ψ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hσ_sq : σ k ^ 2 = levelProb P X π levels k * condVarLevel P Y X π levels k :=
        Real.sq_sqrt (mul_nonneg (levelProb_nonneg P X π levels k)
          (condVarLevel_nonneg P Y X π levels k))
      calc
        (σ k * η k) ^ 2 = σ k ^ 2 * η k ^ 2 := by ring
        _ = (levelProb P X π levels k * condVarLevel P Y X π levels k) * η k ^ 2 := by
            rw [hσ_sq]
    have hsq1 : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
    have hsq_pi : P_std.map (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) =
        Measure.pi (fun _ : Fin K ↦ TauCeti.Probability.chiSquaredMeasure 1) := by
      have hmap_pi : P_std.map (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) =
          Measure.pi (fun _ : Fin K ↦ (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2)) :=
        Measure.pi_map_pi (fun _ : Fin K ↦ hsq1.aemeasurable)
      simp_rw [TauCeti.Probability.gaussianReal_map_sq] at hmap_pi
      exact hmap_pi
    have hχ_pi : P'.map (fun ω' k ↦ χSq k ω') =
        Measure.pi (fun _ : Fin K ↦ TauCeti.Probability.chiSquaredMeasure 1) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hχ_law k).aemeasurable)).mp hχ_indep]
      congr 1
      exact funext fun k ↦ (hχ_law k).map_eq
    have hsq_meas : Measurable (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) :=
      measurable_pi_iff.mpr fun k ↦ hsq1.comp (measurable_pi_apply k)
    have hχ_aemeas : AEMeasurable (fun ω' k ↦ χSq k ω') P' :=
      AEMeasurable.of_eval fun k ↦ (hχ_law k).aemeasurable
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hsq_meas.aemeasurable,
      hsq_pi, ← hχ_pi, AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hχ_aemeas]
    rfl
  have hseq_fun :
      (fun (n : ℕ) ω ↦ (n : ℝ) * unweightedScoreSqSum π levels Y_seq X_seq n ω) =
        fun (n : ℕ) ↦ g ∘ fun ω ↦ √(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω :=
    funext fun n ↦ funext fun ω ↦ hpt n ω
  rw [hseq_fun]
  refine {
    forall_aemeasurable := hclt.forall_aemeasurable
    aemeasurable_limit :=
      Finset.aemeasurable_fun_sum _ fun k _ ↦ (hχ_law k).aemeasurable.const_mul _
    tendsto := ?_
  }
  convert hclt.tendsto using 1
  exact congrArg nhds (Subtype.ext hlim_law.symm)

/-- **Standardized `χ²(K)` test asymptotics** (`Manuscript.tex`, eq. (A.5)):
Under auto-calibration of `π` for `(Y, X)` with positive conditional variances `τ_k^2 > 0`,
`n ∑_{k=1}^K (S_n^{(k)})^2 / (p_k τ_k^2) ⇒ χ_K^2` as `n → ∞`. -/
theorem tendstoInDistribution_mul_chiSqTestStat {K : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    (hτ : ∀ k : Fin K, 0 < condVarLevel P Y X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {W : Ω' → ℝ}
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure (K : ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * chiSqTestStat P Y X π levels Y_seq X_seq n ω)
      Filter.atTop W (fun _ ↦ P) P' := by
  let σ : Fin K → ℝ := fun k ↦ √(levelProb P X π levels k * condVarLevel P Y X π levels k)
  let P_std : Measure (Fin K → ℝ) := Measure.pi (fun _ : Fin K ↦ gaussianReal 0 1)
  have : IsProbabilityMeasure P_std := Measure.pi.instIsProbabilityMeasure _
  let Z_std : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K) :=
    fun η ↦ WithLp.toLp 2 (fun k ↦ σ k * η k)
  let g : EuclideanSpace ℝ (Fin K) → ℝ := fun z ↦
    ∑ k : Fin K, z k ^ 2 / (levelProb P X π levels k * condVarLevel P Y X π levels k)
  have hg_cont : Continuous g := by fun_prop
  have hclt := (tendstoInDistribution_sqrt_mul_empScoreVec hY hπ hX hcal hMono hRange hp
    hindep hident (hasLaw_stdGaussian_mul_score levels)).continuous_comp hg_cont
  have hpt (n : ℕ) (ω : Ω) :
      (n : ℝ) * chiSqTestStat P Y X π levels Y_seq X_seq n ω =
        g (√(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω) := by
    rw [chiSqTestStat_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PiLp.smul_apply, empScoreVec_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hlim_law : P_std.map (g ∘ Z_std) = P'.map W := by
    let ψ : (Fin K → ℝ) → ℝ := fun y ↦ ∑ k : Fin K, y k
    have hψ_meas : Measurable ψ :=
      Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
    have h1 : g ∘ Z_std = ψ ∘ (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) := by
      ext η
      simp only [Function.comp_apply, g, Z_std, ψ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpos : 0 < levelProb P X π levels k * condVarLevel P Y X π levels k :=
        mul_pos (hp k) (hτ k)
      have hσ_sq : σ k ^ 2 = levelProb P X π levels k * condVarLevel P Y X π levels k :=
        Real.sq_sqrt hpos.le
      have hne : levelProb P X π levels k * condVarLevel P Y X π levels k ≠ 0 := hpos.ne'
      calc
        (σ k * η k) ^ 2 / (levelProb P X π levels k * condVarLevel P Y X π levels k)
            = σ k ^ 2 * η k ^ 2 / (levelProb P X π levels k * condVarLevel P Y X π levels k) := by
              ring
        _ = (levelProb P X π levels k * condVarLevel P Y X π levels k) * η k ^ 2 /
              (levelProb P X π levels k * condVarLevel P Y X π levels k) := by rw [hσ_sq]
        _ = η k ^ 2 := mul_div_cancel_left₀ (η k ^ 2) hne
    have hsq1 : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
    have hsq_pi : P_std.map (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) =
        Measure.pi (fun _ : Fin K ↦ TauCeti.Probability.chiSquaredMeasure 1) := by
      have hmap_pi : P_std.map (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) =
          Measure.pi (fun _ : Fin K ↦ (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2)) :=
        Measure.pi_map_pi (fun _ : Fin K ↦ hsq1.aemeasurable)
      simp_rw [TauCeti.Probability.gaussianReal_map_sq] at hmap_pi
      exact hmap_pi
    have hsq_meas : Measurable (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) :=
      measurable_pi_iff.mpr fun k ↦ hsq1.comp (measurable_pi_apply k)
    have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    let P_chi : Measure (Fin K → ℝ) :=
      Measure.pi (fun _ : Fin K ↦ TauCeti.Probability.chiSquaredMeasure 1)
    have hchi_indep : iIndepFun (fun k (y : Fin K → ℝ) ↦ y k) P_chi :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hchi_law (k : Fin K) :
        HasLaw (fun y : Fin K → ℝ ↦ y k) (TauCeti.Probability.chiSquaredMeasure 1) P_chi :=
      ⟨(measurable_pi_apply k).aemeasurable,
        (measurePreserving_eval (fun _ : Fin K ↦ TauCeti.Probability.chiSquaredMeasure 1) k).map_eq⟩
    have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hchi_indep hchi_law
    have hsum_k : (∑ _ : Fin K, (1 : ℝ)) = (K : ℝ) := by simp
    rw [hsum_k] at hsum_law
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hsq_meas.aemeasurable,
      hsq_pi, hsum_law.map_eq, hW.map_eq]
  have hseq_fun :
      (fun (n : ℕ) ω ↦ (n : ℝ) * chiSqTestStat P Y X π levels Y_seq X_seq n ω) =
        fun (n : ℕ) ↦ g ∘ fun ω ↦ √(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω :=
    funext fun n ↦ funext fun ω ↦ hpt n ω
  rw [hseq_fun]
  refine {
    forall_aemeasurable := hclt.forall_aemeasurable
    aemeasurable_limit := hW.aemeasurable
    tendsto := ?_
  }
  convert hclt.tendsto using 1
  exact congrArg nhds (Subtype.ext hlim_law.symm)

end SupplementaryQuadraticTests

end

end Papers.arxiv_2408_05993
