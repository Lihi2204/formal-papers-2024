module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Flood, Sayed Mostafa, "Survey Data
   Integration for Distribution Function Estimation", arXiv:2409.14284,
   https://arxiv.org/abs/2409.14284. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14284.AsymptoticAssumptions

/-!
# Asymptotic Consistency for CDF and Variance Estimation

This module formalizes uniform continuity of absolutely continuous error CDFs, measurability of
the residual-based CDF estimators, the core weighted `L¹` perturbation bound, Lemma 1, Theorem 2,
and Theorem 4 from Section 3.2 and Appendix A of Flood and Mostafa,
*Survey Data Integration for Distribution Function Estimation* (`arXiv:2409.14284`), under standard
Lean axioms.

## Main declarations

* `uniformContinuous_cdf_of_absolutelyContinuous`, `measurable_residualCdfEstAt`,
  `measurable_residualCdfEst`.
* `tendstoInProb_sum_abs_empResidualCdf_sub`, `tendstoInProb_residualCdfEst_sub`,
  `tendstoInProb_residualCdfEst_quadDiff`.
* `tendsto_integral_residualCdfEst_sub`, `tendsto_variance_residualCdfEst_sub`,
  `tendstoInProb_varEst_sub`.

## Source correspondence

Source file: `manuscript.tex`.

* `\label{lemma_1}`: `tendstoInProb_residualCdfEst_sub`, `tendstoInProb_residualCdfEst_quadDiff`.
* `\label{theorem_2}`: `tendsto_integral_residualCdfEst_sub`, `tendsto_variance_residualCdfEst_sub`.
* `\label{theorem_4}`: `tendstoInProb_varEst_sub`.

## Formalization Notes

In `manuscript.tex` (`arXiv:2409.14284`, Appendix A), Lemma 1
partitions the parameter neighborhood into finite cells and applies Assumption 7
at the random argument `s = n_B^{1/2} (\hat{\beta} - \beta^*)`. Since Assumption 7
only constrains deterministic `s` and omits equicontinuity on `(m(X_u; \beta) - m(X_u; \beta^*)) /
\nu(X_u)`, passing from grid centers to `\hat{\beta}` requires an explicit regression-ratio modulus.
We add `HasLocalRegressionModulus` to Lemma 1, Theorem 2, and Theorem 4, and omit the unused
`HasHTVarianceBound`, `HasPositiveSelectionSeq`, and `HasLocalPseudoCdfVariation`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_14284

section AsymptoticTheorems

/-- The CDF of any probability measure on `ℝ` absolutely continuous with respect to Lebesgue
measure is uniformly continuous on `ℝ`. -/
theorem uniformContinuous_cdf_of_absolutelyContinuous {μ_ε : Measure ℝ}
    [IsProbabilityMeasure μ_ε] (hac : μ_ε ≪ volume) : UniformContinuous (cdf μ_ε) := by
  have hns : NullSingletonClass μ_ε := ⟨fun x ↦ hac (measure_singleton x)⟩
  have hcont : Continuous (cdf μ_ε) := Measure.continuous_cdf_of_noAtoms μ_ε
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨A, hA⟩ := eventually_atBot.mp
    ((tendsto_cdf_atBot μ_ε).eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop μ_ε).eventually (Metric.ball_mem_nhds 1 (half_pos hε)))
  let R := max (|A| + 1) (|B| + 1)
  have hA_le : -R + 1 ≤ A := by linarith [le_max_left (|A| + 1) (|B| + 1), neg_abs_le A]
  have hB_le : B ≤ R - 1 := by linarith [le_max_right (|A| + 1) (|B| + 1), le_abs_self B]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -R) (b := R)).uniformContinuousOn_of_continuous hcont.continuousOn) ε hε
  refine ⟨min 1 δ₀, lt_min one_pos hδ₀_pos, fun x y hxy ↦ ?_⟩
  have hxy1 : |x - y| < 1 := by rw [← Real.dist_eq]; exact hxy.trans_le (min_le_left _ _)
  have h1 := (abs_lt.mp hxy1).1; have h2 := (abs_lt.mp hxy1).2
  by_cases hx_low : x < -R
  · exact (dist_triangle_right _ _ 0).trans_lt ((add_lt_add (by simpa using hA x (by linarith))
      (by simpa using hA y (by linarith))).trans_eq (add_halves ε))
  · by_cases hx_high : R < x
    · exact (dist_triangle_right _ _ 1).trans_lt ((add_lt_add (by simpa using hB x (by linarith))
        (by simpa using hB y (by linarith))).trans_eq (add_halves ε))
    · by_cases hy_low : y < -R
      · exact (dist_triangle_right _ _ 0).trans_lt ((add_lt_add (by simpa using hA x (by linarith))
          (by simpa using hA y (by linarith))).trans_eq (add_halves ε))
      · by_cases hy_high : R < y
        · exact (dist_triangle_right _ _ 1).trans_lt ((add_lt_add
            (by simpa using hB x (by linarith)) (by simpa using hB y (by linarith))).trans_eq
            (add_halves ε))
        · exact hδ₀ x ⟨not_lt.mp hx_low, not_lt.mp hx_high⟩
            y ⟨not_lt.mp hy_low, not_lt.mp hy_high⟩ (hxy.trans_le (min_le_right _ _))

private lemma measurable_residualCdfEst_gen {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {p q : ℕ} (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hA : ∀ u : U, MeasurableSet {ω | u ∈ A ω}) (hB : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY : ∀ u : U, Measurable (fun ω ↦ Y ω u))
    (hmβ : ∀ u : U, Measurable (fun ω ↦ m (X u) (β ω))) :
    Measurable (fun ω ↦ residualCdfEstAt μ A B Y X m ν (β ω) t ω) := by
  classical
  have hB_card : Measurable (fun ω ↦ (#(B ω) : ℝ)) := by
    rw [show (fun ω ↦ (#(B ω) : ℝ)) = fun ω ↦ ∑ j : U, {ω' | j ∈ B ω'}.indicator
      (fun _ ↦ (1 : ℝ)) ω from funext fun ω ↦ by
      rw [show (#(B ω) : ℝ) = ∑ _j ∈ B ω, (1 : ℝ) by simp]
      exact sum_sample_eq_sum_indicator B (fun _ ↦ (1 : ℝ)) ω]
    exact Finset.measurable_fun_sum Finset.univ fun j _ ↦ measurable_const.indicator (hB j)
  rw [show (fun ω ↦ residualCdfEstAt μ A B Y X m ν (β ω) t ω) = fun ω ↦
      (Fintype.card U : ℝ)⁻¹ * ∑ i : U, {ω' | i ∈ A ω'}.indicator (fun ω' ↦
        (inclusionProb μ A i)⁻¹ * ((#(B ω') : ℝ)⁻¹ * ∑ j : U, {ω'' | j ∈ B ω''}.indicator
          (fun ω'' ↦ if modelResidual (Y ω'') X m ν j (β ω'') ≤ stdThreshold X m ν i t (β ω'')
            then (1 : ℝ) else 0) ω')) ω from funext fun ω ↦ by
    rw [residualCdfEstAt_apply]; congr 1
    rw [show A ω = Finset.univ.filter (fun i : U ↦ i ∈ A ω) by ext; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : i ∈ A ω
    · rw [ite_eq_left hi, Set.indicator_of_mem (show ω ∈ {ω' | i ∈ A ω'} from hi),
        empResidualCdf_apply]; congr 2
      rw [show B ω = Finset.univ.filter (fun j : U ↦ j ∈ B ω) by ext; simp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : j ∈ B ω
      · rw [ite_eq_left hj, Set.indicator_of_mem (show ω ∈ {ω'' | j ∈ B ω''} from hj)]
      · rw [ite_eq_right hj, Set.indicator_of_notMem (show ω ∉ {ω'' | j ∈ B ω''} from hj)]
    · rw [ite_eq_right hi, Set.indicator_of_notMem (show ω ∉ {ω' | i ∈ A ω'} from hi)]]
  refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦
    Measurable.indicator (measurable_const.mul (hB_card.inv.mul
      (Finset.measurable_fun_sum Finset.univ fun j _ ↦ Measurable.indicator ?_ (hB j)))) (hA i))
  have hdiff_meas : Measurable (fun ω ↦
      modelResidual (Y ω) X m ν j (β ω) - stdThreshold X m ν i t (β ω)) :=
    (((hY j).sub (hmβ j)).div_const _).sub ((measurable_const.sub (hmβ i)).div_const _)
  rw [show (fun ω ↦ if modelResidual (Y ω) X m ν j (β ω) ≤ stdThreshold X m ν i t (β ω)
      then (1 : ℝ) else 0) = ((fun ω ↦ modelResidual (Y ω) X m ν j (β ω) -
        stdThreshold X m ν i t (β ω)) ⁻¹' Set.Iic 0).indicator (fun _ ↦ (1 : ℝ)) from
      funext fun ω ↦ by simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_Iic, sub_nonpos]]
  exact measurable_const.indicator (hdiff_meas measurableSet_Iic)

/-- Measurability of `residualCdfEstAt` when `A`, `B`, and `Y` are measurable. -/
theorem measurable_residualCdfEstAt {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β : EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hA : ∀ u : U, MeasurableSet {ω | u ∈ A ω}) (hB : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY : ∀ u : U, Measurable (fun ω ↦ Y ω u)) : Measurable (residualCdfEstAt μ A B Y X m ν β t) :=
  measurable_residualCdfEst_gen μ A B Y X m ν (fun _ ↦ β) t hA hB hY fun _ ↦ measurable_const

/-- Measurability of `residualCdfEst` when `A`, `B`, `Y`, `β_hat`, and `β ↦ m (X u) β` are
measurable. -/
theorem measurable_residualCdfEst {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_hat : Ω → EuclideanSpace ℝ (Fin q)) (t : ℝ)
    (hA : ∀ u : U, MeasurableSet {ω | u ∈ A ω}) (hB : ∀ u : U, MeasurableSet {ω | u ∈ B ω})
    (hY : ∀ u : U, Measurable (fun ω ↦ Y ω u))
    (hβ : Measurable β_hat) (hm : ∀ u : U, Measurable (fun β ↦ m (X u) β)) :
    Measurable (residualCdfEst μ A B Y X m ν β_hat t) :=
  measurable_residualCdfEst_gen μ A B Y X m ν β_hat t hA hB hY fun u ↦ (hm u).comp hβ

private lemma ite_one_zero_le_ite_one_zero {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then (1 : ℝ) else 0) ≤ if Q then 1 else 0 := by
  split_ifs with hp hq <;> first | (norm_num; done) | exact absurd (h hp) hq

private lemma modelResidual_le_stdThreshold_iff {U : Type*} {p q : ℕ}
    (y : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (i j : U) (t : ℝ) (β β_star : EuclideanSpace ℝ (Fin q)) :
    modelResidual y X m ν j β ≤ stdThreshold X m ν i t β ↔
      modelResidual y X m ν j β_star ≤ stdThreshold X m ν i t β_star +
        ((m (X j) β - m (X j) β_star) / ν (X j) - (m (X i) β - m (X i) β_star) / ν (X i)) := by
  simp only [modelResidual_apply, stdThreshold_apply]
  rw [show (y j - m (X j) β) / ν (X j) =
      (y j - m (X j) β_star) / ν (X j) - (m (X j) β - m (X j) β_star) / ν (X j) by
    rw [← sub_div]; ring_nf, show (t - m (X i) β) / ν (X i) =
      (t - m (X i) β_star) / ν (X i) - (m (X i) β - m (X i) β_star) / ν (X i) by
    rw [← sub_div]; ring_nf]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma abs_empResidualCdf_sub_le_of_mem_closedBall {U : Type*} {p q : ℕ}
    (B₀ : Finset U) (y₀ : U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    {δ τ t : ℝ} (hτ : 0 ≤ τ) {β : EuclideanSpace ℝ (Fin q)}
    (hβ : β ∈ Metric.closedBall β_star δ) (i : U) (E : Finset U)
    (hE : ∀ u : U, u ∉ E → ∀ β' ∈ Metric.closedBall β_star δ,
      |(m (X u) β' - m (X u) β_star) / ν (X u)| ≤ τ) (hi : i ∉ E) (hnB : 1 ≤ #B₀) :
    |empResidualCdf B₀ y₀ X m ν β (stdThreshold X m ν i t β) -
        empResidualCdf B₀ y₀ X m ν β_star (stdThreshold X m ν i t β_star)| ≤
      (empResidualCdf B₀ y₀ X m ν β_star (stdThreshold X m ν i t β_star + 2 * τ) -
          empResidualCdf B₀ y₀ X m ν β_star (stdThreshold X m ν i t β_star - 2 * τ)) +
        (#E : ℝ) / #B₀ := by
  classical
  set R_star := stdThreshold X m ν i t β_star; have hi_bound := hE i hi β hβ
  have hB_pos : (0 : ℝ) < #B₀ := Nat.cast_pos.mpr hnB
  have h_pt : ∀ j ∈ B₀,
      |(if modelResidual y₀ X m ν j β ≤ stdThreshold X m ν i t β then (1 : ℝ) else 0) -
          (if modelResidual y₀ X m ν j β_star ≤ R_star then 1 else 0)| ≤
        ((if modelResidual y₀ X m ν j β_star ≤ R_star + 2 * τ then (1 : ℝ) else 0) -
          (if modelResidual y₀ X m ν j β_star ≤ R_star - 2 * τ then 1 else 0)) +
          if j ∈ E then 1 else 0 := by
    intro j _; by_cases hj : j ∈ E
    · have h1 : |(if modelResidual y₀ X m ν j β ≤ stdThreshold X m ν i t β then (1 : ℝ) else 0) -
          (if modelResidual y₀ X m ν j β_star ≤ R_star then 1 else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ (if modelResidual y₀ X m ν j β_star ≤ R_star + 2 * τ then 1 else 0) -
          if modelResidual y₀ X m ν j β_star ≤ R_star - 2 * τ then 1 else 0 := sub_nonneg.mpr
        (ite_one_zero_le_ite_one_zero (Q := modelResidual y₀ X m ν j β_star ≤ R_star + 2 * τ)
          fun h ↦ h.trans (by linarith))
      rw [ite_eq_left hj]; linarith
    · rw [ite_eq_right hj, add_zero]; have hj_bound := hE j hj β hβ
      have hdiff_le : |(m (X j) β - m (X j) β_star) / ν (X j) -
          (m (X i) β - m (X i) β_star) / ν (X i)| ≤ 2 * τ := (abs_sub _ _).trans (by linarith)
      have hiff := modelResidual_le_stdThreshold_iff y₀ X m ν i j t β β_star
      have h1 := ite_one_zero_le_ite_one_zero
        (Q := modelResidual y₀ X m ν j β_star ≤ R_star + 2 * τ)
        fun h ↦ (hiff.mp h).trans (by linarith [(abs_le.mp hdiff_le).2])
      have h2 := ite_one_zero_le_ite_one_zero
        (Q := modelResidual y₀ X m ν j β ≤ stdThreshold X m ν i t β)
        fun (h : modelResidual y₀ X m ν j β_star ≤ R_star - 2 * τ) ↦
          hiff.mpr (h.trans (by linarith [(abs_le.mp hdiff_le).1]))
      have h3 := ite_one_zero_le_ite_one_zero
        (Q := modelResidual y₀ X m ν j β_star ≤ R_star + 2 * τ)
        fun (h : modelResidual y₀ X m ν j β_star ≤ R_star) ↦ h.trans (by linarith)
      have h4 := ite_one_zero_le_ite_one_zero (Q := modelResidual y₀ X m ν j β_star ≤ R_star)
        fun (h : modelResidual y₀ X m ν j β_star ≤ R_star - 2 * τ) ↦ h.trans (by linarith)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hE_sum : ∑ j ∈ B₀, (if j ∈ E then (1 : ℝ) else 0) ≤ #E := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hsum : |∑ j ∈ B₀, ((if modelResidual y₀ X m ν j β ≤ stdThreshold X m ν i t β then (1 : ℝ)
        else 0) - (if modelResidual y₀ X m ν j β_star ≤ R_star then 1 else 0))| ≤
      (∑ j ∈ B₀, ((if modelResidual y₀ X m ν j β_star ≤ R_star + 2 * τ then (1 : ℝ) else 0) -
        (if modelResidual y₀ X m ν j β_star ≤ R_star - 2 * τ then 1 else 0))) + #E :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h_pt).trans
      (by rw [Finset.sum_add_distrib]; exact add_le_add_right hE_sum _))
  simp only [empResidualCdf_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hB_pos.le)]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hB_pos.le)
  rwa [mul_add, ← div_eq_inv_mul (#E : ℝ) (#B₀ : ℝ)] at hmul

private lemma inclusionProb_pos_and_inv_le_of_bounds {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} {A : Ω → Finset U} {nA : ℕ} {c₁ ηA : ℝ} (hc₁ : 0 < c₁) (hnA : 1 ≤ nA)
    (hN : 1 ≤ Fintype.card U) (hNA : (Fintype.card U : ℝ) / nA ≤ 2 / ηA)
    (hπ : ∀ u : U, c₁ ≤ (Fintype.card U : ℝ) * inclusionProb μ A u / nA) (u : U) :
    0 < inclusionProb μ A u ∧ (inclusionProb μ A u)⁻¹ ≤ 2 / (c₁ * ηA) := by
  have hN_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr hN
  have hnA_pos : (0 : ℝ) < nA := Nat.cast_pos.mpr hnA
  have hπ_pos : 0 < inclusionProb μ A u := by
    have hu := hπ u; by_contra! hle
    rw [le_antisymm hle (inclusionProb_nonneg μ A u), mul_zero, zero_div] at hu; linarith
  have hpi_ge : c₁ * nA / Fintype.card U ≤ inclusionProb μ A u := by
    rw [div_le_iff₀ hN_pos]; have h1 := (le_div_iff₀ hnA_pos).mp (hπ u); linarith
  have hinv_le : (inclusionProb μ A u)⁻¹ ≤ (Fintype.card U : ℝ) / (c₁ * nA) := by
    rw [← one_div, div_le_div_iff₀ hπ_pos (by positivity)]; rw [div_le_iff₀ hN_pos] at hpi_ge
    linarith
  refine ⟨hπ_pos, hinv_le.trans ?_⟩
  calc (Fintype.card U : ℝ) / (c₁ * nA) = c₁⁻¹ * ((Fintype.card U : ℝ) / nA) := by ring
    _ ≤ c₁⁻¹ * (2 / ηA) := mul_le_mul_of_nonneg_left hNA (inv_nonneg.mpr hc₁.le)
    _ = 2 / (c₁ * ηA) := by ring

private lemma tendsto_inv_sqrt_atTop_nhds_zero {nB : ℕ → ℕ}
    (h : Tendsto (fun k ↦ (nB k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ (Real.sqrt (nB k : ℝ))⁻¹) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h.eventually_gt_atTop (ε⁻¹ ^ 2)); refine ⟨K, fun k hk ↦ ?_⟩
  have hk_pos : 0 < Real.sqrt (nB k : ℝ) :=
    Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg _) (hK k hk))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr hk_pos.le), inv_lt_comm₀ hk_pos hε]
  exact Real.lt_sqrt_of_sq_lt (hK k hk)

private lemma sum_cond_inclusionProb_inv_eq_one {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Ω → Finset U} (hN1 : 1 ≤ Fintype.card U)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω}) (hπ_pos : ∀ u : U, 0 < inclusionProb μ A u) :
    ∑ p : Finset U × Finset U, μ.real {ω | A ω = p.1 ∧ B ω = p.2} *
      ((Fintype.card U : ℝ)⁻¹ * ∑ i ∈ p.1, (inclusionProb μ A i)⁻¹) = 1 := by
  classical
  have hA : Measurable A := measurable_finset_of_mem hA_meas
  have hB : Measurable B := measurable_finset_of_mem hB_meas
  have hS_meas (sA sB : Finset U) : MeasurableSet {ω | A ω = sA ∧ B ω = sB} :=
    (hA (measurableSet_singleton sA)).inter (hB (measurableSet_singleton sB))
  have hsumB (sA : Finset U) :
      (∑ sB : Finset U, μ.real {ω | A ω = sA ∧ B ω = sB}) = μ.real {ω | A ω = sA} := by
    rw [← (by ext ω; simp : (⋃ sB ∈ (Finset.univ : Finset (Finset U)), {ω | A ω = sA ∧ B ω = sB}) =
      {ω | A ω = sA}), measureReal_biUnion_finset (fun s₁ _ s₂ _ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.2.symm.trans h2.2))
      (fun sB _ ↦ hS_meas sA sB)]
  have hdisjA : PairwiseDisjoint (Set.univ : Set (Finset U)) (fun sA ↦ {ω | A ω = sA}) := by
    intro s₁ _ s₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hsum_mem (u : U) : (∑ sA ∈ Finset.univ.filter (fun sA : Finset U ↦ u ∈ sA),
      μ.real {ω | A ω = sA}) = inclusionProb μ A u := by
    have hunion : (⋃ sA ∈ Finset.univ.filter (fun sA : Finset U ↦ u ∈ sA), {ω | A ω = sA}) =
        {ω | u ∈ A ω} := by
      ext ω; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨sA, hu, hEq⟩ ↦ hEq ▸ hu, fun hu ↦ ⟨A ω, hu, rfl⟩⟩
    rw [inclusionProb_def, ← hunion, measureReal_biUnion_finset (hdisjA.subset (Set.subset_univ _))
      (fun sA _ ↦ hA (measurableSet_singleton sA))]
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ∑ p : Finset U × Finset U, μ.real {ω | A ω = p.1 ∧ B ω = p.2} *
        ((Fintype.card U : ℝ)⁻¹ * ∑ i ∈ p.1, (inclusionProb μ A i)⁻¹)
      = ∑ sA : Finset U, ∑ sB : Finset U, μ.real {ω | A ω = sA ∧ B ω = sB} *
          ((Fintype.card U : ℝ)⁻¹ * ∑ i ∈ sA, (inclusionProb μ A i)⁻¹) := Fintype.sum_prod_type _
    _ = ∑ sA : Finset U, μ.real {ω | A ω = sA} *
          ((Fintype.card U : ℝ)⁻¹ * ∑ i ∈ sA, (inclusionProb μ A i)⁻¹) :=
        Finset.sum_congr rfl fun sA _ ↦ by rw [← Finset.sum_mul, hsumB sA]
    _ = (Fintype.card U : ℝ)⁻¹ * ∑ sA : Finset U, ∑ i : U,
          if i ∈ sA then μ.real {ω | A ω = sA} * (inclusionProb μ A i)⁻¹ else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sA _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (Fintype.card U : ℝ)⁻¹ * ∑ i : U, ∑ sA : Finset U,
          if i ∈ sA then μ.real {ω | A ω = sA} * (inclusionProb μ A i)⁻¹ else 0 := by
        rw [Finset.sum_comm]
    _ = (Fintype.card U : ℝ)⁻¹ * ∑ i : U, (1 : ℝ) := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter, ← Finset.sum_mul, hsum_mem i, mul_inv_cancel₀ (hπ_pos i).ne']
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hN_ne]

private lemma cond_integral_empResidualCdf_eq {Ω U : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (ν_p : Measure Ω) [IsProbabilityMeasure ν_p] (sB : Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))
    (μ_ε_star : Measure ℝ) [IsProbabilityMeasure μ_ε_star] (hsB : 1 ≤ #sB)
    (hLaw : ∀ j : sB, HasLaw (fun ω ↦ modelResidual (Y ω) X m ν j.1 β_star) μ_ε_star ν_p)
    (r : ℝ) :
    Integrable (fun ω ↦ empResidualCdf sB (Y ω) X m ν β_star r) ν_p ∧
      ∫ ω, empResidualCdf sB (Y ω) X m ν β_star r ∂ν_p = cdf μ_ε_star r := by
  have hpre (j : sB) : (fun ω ↦ if modelResidual (Y ω) X m ν j.1 β_star ≤ r then (1 : ℝ) else 0) =
      fun ω ↦ (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) (modelResidual (Y ω) X m ν j.1 β_star) := by
    ext ω; simp only [Set.indicator_apply, Set.mem_Iic]
  have hind_int (j : sB) : Integrable (fun ω ↦
      if modelResidual (Y ω) X m ν j.1 β_star ≤ r then (1 : ℝ) else 0) ν_p := by
    rw [hpre j]; exact Integrable.of_mem_Icc 0 1
      ((measurable_const.indicator measurableSet_Iic).comp_aemeasurable (hLaw j).aemeasurable)
      (ae_of_all _ fun ω ↦ by
        by_cases h : modelResidual (Y ω) X m ν j.1 β_star ∈ Set.Iic r
        · rw [Set.indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
        · rw [Set.indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩)
  have hemp_fun : (fun ω ↦ empResidualCdf sB (Y ω) X m ν β_star r) = fun ω ↦ (#sB : ℝ)⁻¹ *
      ∑ j : sB, if modelResidual (Y ω) X m ν j.1 β_star ≤ r then (1 : ℝ) else 0 := by
    ext ω; rw [empResidualCdf_apply]; congr 1; exact (Finset.sum_coe_sort sB _).symm
  refine ⟨by
    rw [hemp_fun]; exact (integrable_finsetSum Finset.univ fun j _ ↦ hind_int j).const_mul _, ?_⟩
  have hind_eval (j : sB) : ∫ ω, (if modelResidual (Y ω) X m ν j.1 β_star ≤ r then (1 : ℝ) else 0)
      ∂ν_p = cdf μ_ε_star r := by
    rw [hpre j, ← integral_map (hLaw j).aemeasurable
      (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable, (hLaw j).map_eq,
      integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, cdf_eq_real]
  rw [hemp_fun, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hind_int j]
  simp_rw [hind_eval, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

private lemma term2_markov_bound {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A B : Ω → Finset U) (Y : Ω → U → ℝ)
    (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (nB : ℕ) (β_star : EuclideanSpace ℝ (Fin q))
    (μ_ε_star : Measure ℝ) [IsProbabilityMeasure μ_ε_star] (t τ η_cdf c : ℝ) (hc : 0 < c)
    (hτ : 0 ≤ τ) (hnB : 1 ≤ nB) (hN1 : 1 ≤ Fintype.card U)
    (hA_meas : ∀ u : U, MeasurableSet {ω | u ∈ A ω})
    (hB_meas : ∀ u : U, MeasurableSet {ω | u ∈ B ω}) (hB_card : ∀ ω, #(B ω) = nB)
    (hπ_pos : ∀ u : U, 0 < inclusionProb μ A u)
    (hLaw : ∀ sA sB : Finset U, μ {ω | A ω = sA ∧ B ω = sB} ≠ 0 → ∀ j : sB,
      HasLaw (fun ω ↦ modelResidual (Y ω) X m ν j.1 β_star) μ_ε_star
        (μ[| {ω | A ω = sA ∧ B ω = sB}]))
    (h_cdf : ∀ r : ℝ, cdf μ_ε_star (r + 2 * τ) - cdf μ_ε_star (r - 2 * τ) ≤ η_cdf) :
    μ.real {ω | c ≤ (Fintype.card U : ℝ)⁻¹ * ∑ i ∈ A ω, (inclusionProb μ A i)⁻¹ *
      (empResidualCdf (B ω) (Y ω) X m ν β_star (stdThreshold X m ν i t β_star + 2 * τ) -
        empResidualCdf (B ω) (Y ω) X m ν β_star (stdThreshold X m ν i t β_star - 2 * τ))} ≤
      c⁻¹ * η_cdf := by
  classical
  let T₂ : Ω → ℝ := fun ω ↦ (Fintype.card U : ℝ)⁻¹ * ∑ i ∈ A ω, (inclusionProb μ A i)⁻¹ *
    (empResidualCdf (B ω) (Y ω) X m ν β_star (stdThreshold X m ν i t β_star + 2 * τ) -
      empResidualCdf (B ω) (Y ω) X m ν β_star (stdThreshold X m ν i t β_star - 2 * τ))
  have hA := measurable_finset_of_mem hA_meas; have hB := measurable_finset_of_mem hB_meas
  have hS_meas (sA sB : Finset U) : MeasurableSet {ω | A ω = sA ∧ B ω = sB} :=
    (hA (measurableSet_singleton sA)).inter (hB (measurableSet_singleton sB))
  have hcover : {ω | c ≤ T₂ ω} ⊆ ⋃ p ∈ (Finset.univ : Finset (Finset U × Finset U)),
      {ω | A ω = p.1 ∧ B ω = p.2} ∩ {ω | c ≤ T₂ ω} := fun ω hω ↦
    Set.mem_biUnion (Finset.mem_univ (A ω, B ω)) ⟨⟨rfl, rfl⟩, hω⟩
  have h_fiber : ∀ p : Finset U × Finset U,
      μ.real ({ω | A ω = p.1 ∧ B ω = p.2} ∩ {ω | c ≤ T₂ ω}) ≤
        μ.real {ω | A ω = p.1 ∧ B ω = p.2} * (c⁻¹ * η_cdf *
          ((Fintype.card U : ℝ)⁻¹ * ∑ i ∈ p.1, (inclusionProb μ A i)⁻¹)) := by
    rintro ⟨sA, sB⟩; by_cases hp0 : μ {ω | A ω = sA ∧ B ω = sB} = 0
    · rw [measureReal_mono_null Set.inter_subset_left (by simp [Measure.real, hp0]),
        show μ.real {ω | A ω = sA ∧ B ω = sB} = 0 by simp [Measure.real, hp0], zero_mul]
    · let ν_p := μ[| {ω | A ω = sA ∧ B ω = sB}]
      have hν_prob : IsProbabilityMeasure ν_p := cond_isProbabilityMeasure hp0
      let T_p : Ω → ℝ := fun ω ↦ (Fintype.card U : ℝ)⁻¹ * ∑ i ∈ sA, (inclusionProb μ A i)⁻¹ *
        (empResidualCdf sB (Y ω) X m ν β_star (stdThreshold X m ν i t β_star + 2 * τ) -
          empResidualCdf sB (Y ω) X m ν β_star (stdThreshold X m ν i t β_star - 2 * τ))
      have hinter_eq : {ω | A ω = sA ∧ B ω = sB} ∩ {ω | c ≤ T₂ ω} =
          {ω | A ω = sA ∧ B ω = sB} ∩ {ω | c ≤ T_p ω} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, T₂, T_p]
        exact ⟨fun ⟨⟨h1, h2⟩, h⟩ ↦ ⟨⟨h1, h2⟩, by rwa [h1, h2] at h⟩,
          fun ⟨⟨h1, h2⟩, h⟩ ↦ ⟨⟨h1, h2⟩, by rwa [← h1, ← h2] at h⟩⟩
      have hcond_eq : μ.real ({ω | A ω = sA ∧ B ω = sB} ∩ {ω | c ≤ T_p ω}) =
          μ.real {ω | A ω = sA ∧ B ω = sB} * ν_p.real {ω | c ≤ T_p ω} := by
        rw [Measure.real, Measure.real, Measure.real, cond_apply (hS_meas sA sB)]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_inv]
        field_simp [(ENNReal.toReal_pos hp0 (measure_ne_top μ _)).ne']
      have hsB_pos : 1 ≤ #sB := by
        have hne : {ω | A ω = sA ∧ B ω = sB}.Nonempty :=
          (Set.nonempty_iff_ne_empty (s := {ω | A ω = sA ∧ B ω = sB})).mpr fun h ↦
            hp0 (by rw [h, measure_empty])
        obtain ⟨ω₀, _, hB₀⟩ := hne; rw [← hB₀, hB_card ω₀]; exact hnB
      have h_ce (r : ℝ) := cond_integral_empResidualCdf_eq ν_p sB Y X m ν β_star μ_ε_star hsB_pos
        (hLaw sA sB hp0) r
      have hterm_int (i : U) : Integrable (fun ω ↦ (inclusionProb μ A i)⁻¹ *
          (empResidualCdf sB (Y ω) X m ν β_star (stdThreshold X m ν i t β_star + 2 * τ) -
            empResidualCdf sB (Y ω) X m ν β_star (stdThreshold X m ν i t β_star - 2 * τ))) ν_p :=
        ((h_ce _).1.sub (h_ce _).1).const_mul _
      have hTp_exp : ∫ ω, T_p ω ∂ν_p ≤
          η_cdf * ((Fintype.card U : ℝ)⁻¹ * ∑ i ∈ sA, (inclusionProb μ A i)⁻¹) := by
        simp only [T_p]; rw [integral_const_mul, integral_finsetSum sA fun i _ ↦ hterm_int i]
        rw [show ∑ i ∈ sA, ∫ ω, (inclusionProb μ A i)⁻¹ * (empResidualCdf sB (Y ω) X m ν β_star
            (stdThreshold X m ν i t β_star + 2 * τ) - empResidualCdf sB (Y ω) X m ν β_star
            (stdThreshold X m ν i t β_star - 2 * τ)) ∂ν_p = ∑ i ∈ sA, (inclusionProb μ A i)⁻¹ *
            (cdf μ_ε_star (stdThreshold X m ν i t β_star + 2 * τ) -
              cdf μ_ε_star (stdThreshold X m ν i t β_star - 2 * τ)) from
          Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_const_mul, integral_sub (h_ce _).1 (h_ce _).1, (h_ce _).2, (h_ce _).2]]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (h_cdf _) (inv_nonneg.mpr (hπ_pos i).le))
          (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by rw [← Finset.sum_mul]; ring)
      have hTp_nonneg : ∀ ω, 0 ≤ T_p ω := fun ω ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hπ_pos i).le) (sub_nonneg.mpr
          (monotone_empResidualCdf sB (Y ω) X m ν β_star (by linarith))))
      have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hTp_nonneg)
        ((integrable_finsetSum sA fun i _ ↦ hterm_int i).const_mul _) c
      rw [hinter_eq, hcond_eq]
      exact mul_le_mul_of_nonneg_left (((le_inv_mul_iff₀ hc).mpr
        ((mul_comm c (ν_p.real {ω | c ≤ T_p ω})) ▸ hmark)).trans
        ((mul_le_mul_of_nonneg_left hTp_exp (inv_nonneg.mpr hc.le)).trans_eq (by ring)))
        measureReal_nonneg
  calc μ.real {ω | c ≤ T₂ ω}
      ≤ ∑ p : Finset U × Finset U, μ.real ({ω | A ω = p.1 ∧ B ω = p.2} ∩ {ω | c ≤ T₂ ω}) :=
        (measureReal_mono hcover (measure_ne_top μ _)).trans
          (measureReal_biUnion_finset_le Finset.univ _)
    _ ≤ ∑ p : Finset U × Finset U, μ.real {ω | A ω = p.1 ∧ B ω = p.2} * (c⁻¹ * η_cdf *
          ((Fintype.card U : ℝ)⁻¹ * ∑ i ∈ p.1, (inclusionProb μ A i)⁻¹)) :=
        Finset.sum_le_sum fun p _ ↦ h_fiber p
    _ = c⁻¹ * η_cdf * ∑ p : Finset U × Finset U, μ.real {ω | A ω = p.1 ∧ B ω = p.2} *
          ((Fintype.card U : ℝ)⁻¹ * ∑ i ∈ p.1, (inclusionProb μ A i)⁻¹) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ = c⁻¹ * η_cdf := by rw [sum_cond_inclusionProb_inv_eq_one hN1 hA_meas hB_meas hπ_pos, mul_one]

section MainTheorems

variable {U : ℕ → Type*} [∀ k, Fintype (U k)] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {p q : ℕ} (μ : (k : ℕ) → Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
  (A B : (k : ℕ) → Ω k → Finset (U k)) (Y : (k : ℕ) → Ω k → U k → ℝ)
  (X : (k : ℕ) → U k → EuclideanSpace ℝ (Fin p))
  (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
  (ν : EuclideanSpace ℝ (Fin p) → ℝ) (nA nB : ℕ → ℕ)
  (β_hat : (k : ℕ) → Ω k → EuclideanSpace ℝ (Fin q)) (β_star : EuclideanSpace ℝ (Fin q))
  (C_β : Set (EuclideanSpace ℝ (Fin q))) (μ_ε_star : Measure ℝ) [IsProbabilityMeasure μ_ε_star]

/-- Core weighted `L¹` residual-CDF perturbation bound: under `HasSamplingFractionLimits`,
`HasInclusionProbBounds`, `HasRootConsistentParam`, `HasAsymptoticIIDPseudoResiduals`, and
`HasLocalRegressionModulus`, the inverse-probability-weighted average absolute difference
`N⁻¹ ∑_{i ∈ A} π_i⁻¹ |Ĝ(R_i(t; β̂); β̂) - Ĝ(R_i(t; β*); β*)|` converges to `0` in probability. -/
theorem tendstoInProb_sum_abs_empResidualCdf_sub (t : ℝ)
    (hA_meas : ∀ k u, MeasurableSet {ω | u ∈ A k ω})
    (hB_meas : ∀ k u, MeasurableSet {ω | u ∈ B k ω})
    (hA1 : HasSamplingFractionLimits U nA nB) (hA2 : HasInclusionProbBounds μ A nA)
    (hA4 : HasRootConsistentParam μ nB β_hat β_star C_β)
    (hA5 : HasAsymptoticIIDPseudoResiduals μ A B Y X m ν nB β_star μ_ε_star)
    (hMod : HasLocalRegressionModulus X m ν β_star) :
    TendstoInProb μ (fun k ω ↦ (Fintype.card (U k) : ℝ)⁻¹ * ∑ i ∈ A k ω,
      (inclusionProb (μ k) (A k) i)⁻¹ * |empResidualCdf (B k ω) (Y k ω) (X k) m ν (β_hat k ω)
        (stdThreshold (X k) m ν i t (β_hat k ω)) - empResidualCdf (B k ω) (Y k ω) (X k) m ν β_star
        (stdThreshold (X k) m ν i t β_star)|) 0 := by
  classical
  intro ε hε; refine (tendsto_zero_iff_eventually_lt_of_nonneg (Eventually.of_forall fun _ ↦
    measureReal_nonneg)).mpr fun η hη ↦ ?_
  have ⟨c₁, hc₁, _, _, hπ_bnd⟩ := hA2; obtain ⟨ηA, _, ηB, _, hA1_ev⟩ := hA1.exists_eventually_bounds
  let C_π : ℝ := 2 / (c₁ * ηA); let C_B : ℝ := 2 / ηB
  let ε₀ : ℝ := min (ε * η / 16) (ε / (4 * C_π * C_B)); let η_cdf : ℝ := ε * η / 12
  have hCπ_pos : 0 < C_π := by positivity
  have hCB_pos : 0 < C_B := by positivity
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  obtain ⟨δ_cdf, hδ_cdf_pos, h_cdf⟩ := Metric.uniformContinuous_iff.mp
    (uniformContinuous_cdf_of_absolutelyContinuous hA5.2.1) η_cdf (by positivity)
  let τ : ℝ := δ_cdf / 5; have hτ_pos : 0 < τ := by positivity
  have h_cdf_step (r : ℝ) : cdf μ_ε_star (r + 2 * τ) - cdf μ_ε_star (r - 2 * τ) ≤ η_cdf :=
    (le_abs_self _).trans (h_cdf (by rw [Real.dist_eq, show r + 2 * τ - (r - 2 * τ) = 4 * τ by
      ring, abs_of_pos (by positivity)]; dsimp [τ]; linarith)).le
  obtain ⟨δ, hδ_pos, hMod_ev⟩ := hMod ε₀ hε₀_pos τ hτ_pos
  have hβ_ev : ∀ᶠ k in atTop, (μ k).real {ω | β_hat k ω ∉ Metric.closedBall β_star δ} < η / 3 := by
    have hlim := ((tendsto_zero_iff_eventually_lt_of_nonneg (Eventually.of_forall fun _ ↦
      measureReal_nonneg)).mp ((hA4.2.2.tendstoInProb_zero
      (tendsto_inv_sqrt_atTop_nhds_zero hA1.tendsto_nB)) δ hδ_pos)) (η / 3) (by positivity)
    filter_upwards [hlim] with k hk; refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hk
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, not_le, dist_zero_right] at hω ⊢
    rw [dist_eq_norm] at hω; exact hω.le
  filter_upwards [hA1_ev, hMod_ev, hβ_ev] with k ⟨hnA1, _, hN1, hNA_le, hNB_le⟩ hk_mod hk_β
  have hN_pos : (0 : ℝ) < Fintype.card (U k) := Nat.cast_pos.mpr hN1
  have hnB_pos : (0 : ℝ) < nB k := Nat.cast_pos.mpr (by omega)
  let π := inclusionProb (μ k) (A k)
  have hπ_info := fun u : U k ↦
    inclusionProb_pos_and_inv_le_of_bounds hc₁ hnA1 hN1 hNA_le (fun v ↦ (hπ_bnd k v).1) u
  have hπ_pos (u : U k) : 0 < π u := (hπ_info u).1
  let E : Finset (U k) := @Finset.filter (U k) (fun u : U k ↦ ¬ ∀ β ∈ Metric.closedBall β_star δ,
      |(m (X k u) β - m (X k u) β_star) / ν (X k u)| ≤ τ) (Classical.decPred _) Finset.univ
  have hE_not : ∀ u : U k, u ∉ E → ∀ β ∈ Metric.closedBall β_star δ,
      |(m (X k u) β - m (X k u) β_star) / ν (X k u)| ≤ τ := fun u hu ↦ by
    by_contra! hnot; exact hu ((mem_classical_filter_univ_iff _ u).mpr (by push Not; exact hnot))
  let W : Ω k → ℝ := fun ω ↦ (Fintype.card (U k) : ℝ)⁻¹ * ∑ i ∈ A k ω, (π i)⁻¹ *
    |empResidualCdf (B k ω) (Y k ω) (X k) m ν (β_hat k ω) (stdThreshold (X k) m ν i t (β_hat k ω)) -
      empResidualCdf (B k ω) (Y k ω) (X k) m ν β_star (stdThreshold (X k) m ν i t β_star)|
  let Term₁ : Ω k → ℝ := fun ω ↦ (Fintype.card (U k) : ℝ)⁻¹ * ∑ i ∈ A k ω,
    (π i)⁻¹ * (if i ∈ E then (1 : ℝ) else 0)
  let Term₂ : Ω k → ℝ := fun ω ↦ (Fintype.card (U k) : ℝ)⁻¹ * ∑ i ∈ A k ω, (π i)⁻¹ *
    (empResidualCdf (B k ω) (Y k ω) (X k) m ν β_star (stdThreshold (X k) m ν i t β_star + 2 * τ) -
      empResidualCdf (B k ω) (Y k ω) (X k) m ν β_star (stdThreshold (X k) m ν i t β_star - 2 * τ))
  have h_pt_bound (ω : Ω k) (hω_ball : β_hat k ω ∈ Metric.closedBall β_star δ) :
      W ω ≤ Term₁ ω + Term₂ ω + C_π * C_B * ε₀ := by
    have hsum_bound : ∑ i ∈ A k ω, (π i)⁻¹ * |empResidualCdf (B k ω) (Y k ω) (X k) m ν (β_hat k ω)
          (stdThreshold (X k) m ν i t (β_hat k ω)) - empResidualCdf (B k ω) (Y k ω) (X k) m ν
          β_star (stdThreshold (X k) m ν i t β_star)| ≤
        (∑ i ∈ A k ω, (π i)⁻¹ * (if i ∈ E then (1 : ℝ) else 0)) +
          (∑ i ∈ A k ω, (π i)⁻¹ * (empResidualCdf (B k ω) (Y k ω) (X k) m ν β_star
            (stdThreshold (X k) m ν i t β_star + 2 * τ) - empResidualCdf (B k ω) (Y k ω) (X k) m ν
            β_star (stdThreshold (X k) m ν i t β_star - 2 * τ))) +
          (∑ i ∈ A k ω, (π i)⁻¹ * ((#E : ℝ) / nB k)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hπ_pos i).le)
      by_cases hi : i ∈ E
      · rw [ite_eq_left hi]
        have hdiff_le : |empResidualCdf (B k ω) (Y k ω) (X k) m ν (β_hat k ω)
              (stdThreshold (X k) m ν i t (β_hat k ω)) - empResidualCdf (B k ω) (Y k ω) (X k) m ν
              β_star (stdThreshold (X k) m ν i t β_star)| ≤ 1 := abs_sub_le_iff.mpr ⟨by
          linarith [empResidualCdf_le_one (B k ω) (Y k ω) (X k) m ν (β_hat k ω)
            (stdThreshold (X k) m ν i t (β_hat k ω)), empResidualCdf_nonneg (B k ω) (Y k ω) (X k)
            m ν β_star (stdThreshold (X k) m ν i t β_star)], by
          linarith [empResidualCdf_le_one (B k ω) (Y k ω) (X k) m ν β_star (stdThreshold (X k) m ν i
            t β_star), empResidualCdf_nonneg (B k ω) (Y k ω) (X k) m ν (β_hat k ω)
            (stdThreshold (X k) m ν i t (β_hat k ω))]⟩
        have hT2 := sub_nonneg.mpr (monotone_empResidualCdf (B k ω) (Y k ω) (X k) m ν β_star
          (show stdThreshold (X k) m ν i t β_star - 2 * τ ≤
            stdThreshold (X k) m ν i t β_star + 2 * τ by linarith))
        linarith [(by positivity : (0 : ℝ) ≤ (#E : ℝ) / nB k)]
      · rw [ite_eq_right hi, zero_add, ← hA5.1 k ω]
        exact abs_empResidualCdf_sub_le_of_mem_closedBall (B k ω) (Y k ω) (X k) m ν β_star
          hτ_pos.le hω_ball i E hE_not hi (by rw [hA5.1 k ω]; omega)
    have hthird : (Fintype.card (U k) : ℝ)⁻¹ * ∑ i ∈ A k ω, (π i)⁻¹ * ((#E : ℝ) / nB k) ≤
        C_π * C_B * ε₀ := by
      have hsum_le : ∑ i ∈ A k ω, (π i)⁻¹ * ((#E : ℝ) / nB k) ≤
          #(A k ω) * (C_π * ((#E : ℝ) / nB k)) :=
        (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hπ_info i).2 (by positivity)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
      have hfracE : (#E : ℝ) / nB k ≤ C_B * ε₀ := by
        rw [show (#E : ℝ) / nB k = ((#E : ℝ) / Fintype.card (U k)) *
          ((Fintype.card (U k) : ℝ) / nB k) by field_simp [hN_pos.ne', hnB_pos.ne']]
        exact (mul_le_mul hk_mod hNB_le (by positivity) hε₀_pos.le).trans_eq (mul_comm _ _)
      calc (Fintype.card (U k) : ℝ)⁻¹ * ∑ i ∈ A k ω, _
          ≤ ((#(A k ω) : ℝ) / Fintype.card (U k)) * (C_π * ((#E : ℝ) / nB k)) :=
            (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)).trans_eq (by ring)
        _ ≤ 1 * (C_π * (C_B * ε₀)) := mul_le_mul
            ((div_le_one hN_pos).mpr (by exact_mod_cast Finset.card_le_univ (A k ω)))
            (mul_le_mul_of_nonneg_left hfracE hCπ_pos.le) (by positivity) zero_le_one
        _ = C_π * C_B * ε₀ := by ring
    exact ((mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr hN_pos.le)).trans_eq
      (by rw [mul_add, mul_add])).trans (add_le_add_right hthird _)
  have hthird_lt : C_π * C_B * ε₀ < ε / 3 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (ε * η / 16) (ε / (4 * C_π * C_B)))
      (mul_nonneg hCπ_pos.le hCB_pos.le)
    rw [show C_π * C_B * (ε / (4 * C_π * C_B)) = ε / 4 by
      field_simp [hCπ_pos.ne', hCB_pos.ne']] at h1; linarith
  have hsub : {ω | ε ≤ dist (W ω) 0} ⊆ {ω | β_hat k ω ∉ Metric.closedBall β_star δ} ∪
      {ω | ε / 3 ≤ Term₁ ω} ∪ {ω | ε / 3 ≤ Term₂ ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hπ_pos i).le) (abs_nonneg _)))] at hω
    by_contra! hnot; linarith [h_pt_bound ω hnot.1.1, hnot.1.2, hnot.2]
  have hT1_exp : ∫ ω, Term₁ ω ∂(μ k) ≤ ε₀ := by
    simp only [Term₁]; rw [integral_const_mul, integral_sum_sample_eq (hA_meas k)]
    rw [(Finset.sum_congr rfl fun u _ ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ (hπ_pos u).ne', one_mul]).trans
      (by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]), inv_mul_eq_div]; exact hk_mod
  have hT1_prob : (μ k).real {ω | ε / 3 ≤ Term₁ ω} < η / 3 := by
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ mul_nonneg
      (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (inv_nonneg.mpr (hπ_pos i).le) (by by_cases hi : i ∈ E <;> simp [hi])))
      ((integrable_sum_sample (μ := μ k) (hA_meas k) fun u ↦ (π u)⁻¹ *
        if u ∈ E then (1 : ℝ) else 0).const_mul _) (ε / 3)
    have h1 : (μ k).real {ω | ε / 3 ≤ Term₁ ω} ≤ (ε / 3)⁻¹ * ε₀ :=
      (le_inv_mul_iff₀ (by positivity : 0 < ε / 3)).mpr ((mul_comm (ε / 3) _) ▸ hmark.trans hT1_exp)
    have h3 : (ε / 3)⁻¹ * ε₀ ≤ 3 * η / 16 :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
        (by field_simp [hε.ne'])
    linarith
  have hT2_prob : (μ k).real {ω | ε / 3 ≤ Term₂ ω} < η / 3 := by
    have hmark := term2_markov_bound (μ k) (A k) (B k) (Y k) (X k) m ν (nB k) β_star μ_ε_star t τ
      η_cdf (ε / 3) (by positivity) hτ_pos.le (by omega) hN1 (hA_meas k) (hB_meas k) (hA5.1 k)
      hπ_pos (fun sA sB hp0 ↦ (hA5.2.2 k sA sB hp0).2) h_cdf_step
    have hcalc : (ε / 3)⁻¹ * η_cdf = η / 4 := by dsimp [η_cdf]; field_simp [hε.ne']; ring
    exact hmark.trans_lt (by linarith)
  calc (μ k).real {ω | ε ≤ dist (W ω) 0}
      ≤ (μ k).real ({ω | β_hat k ω ∉ Metric.closedBall β_star δ} ∪ {ω | ε / 3 ≤ Term₁ ω} ∪
          {ω | ε / 3 ≤ Term₂ ω}) := measureReal_mono hsub
    _ ≤ (μ k).real ({ω | β_hat k ω ∉ Metric.closedBall β_star δ} ∪ {ω | ε / 3 ≤ Term₁ ω}) +
          (μ k).real {ω | ε / 3 ≤ Term₂ ω} := measureReal_union_le _ _
    _ ≤ (μ k).real {ω | β_hat k ω ∉ Metric.closedBall β_star δ} +
          (μ k).real {ω | ε / 3 ≤ Term₁ ω} + (μ k).real {ω | ε / 3 ≤ Term₂ ω} := by
        linarith [measureReal_union_le (μ := μ k)
          {ω | β_hat k ω ∉ Metric.closedBall β_star δ} {ω | ε / 3 ≤ Term₁ ω}]
    _ < η / 3 + η / 3 + η / 3 := add_lt_add (add_lt_add hk_β hT1_prob) hT2_prob
    _ = η := by ring

/-- Asymptotic equivalence of the feasible and infeasible residual-based CDF estimators
`F̂_R(t; β̂) - F̂_R(t; β*) = o_P(1)`. -/
theorem tendstoInProb_residualCdfEst_sub (t : ℝ)
    (hA_meas : ∀ k u, MeasurableSet {ω | u ∈ A k ω})
    (hB_meas : ∀ k u, MeasurableSet {ω | u ∈ B k ω})
    (hA1 : HasSamplingFractionLimits U nA nB) (hA2 : HasInclusionProbBounds μ A nA)
    (hA4 : HasRootConsistentParam μ nB β_hat β_star C_β)
    (hA5 : HasAsymptoticIIDPseudoResiduals μ A B Y X m ν nB β_star μ_ε_star)
    (hMod : HasLocalRegressionModulus X m ν β_star) :
    TendstoInProb μ (fun k ω ↦ residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω -
      residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω) 0 := by
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ measureReal_mono fun ω hω ↦ ?_)
    ((tendstoInProb_sum_abs_empResidualCdf_sub μ A B Y X m ν nA nB β_hat β_star C_β μ_ε_star t
      hA_meas hB_meas hA1 hA2 hA4 hA5 hMod) ε hε)
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  have hle : |residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω -
      residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω| ≤
      (Fintype.card (U k) : ℝ)⁻¹ * ∑ i ∈ A k ω, (inclusionProb (μ k) (A k) i)⁻¹ *
        |empResidualCdf (B k ω) (Y k ω) (X k) m ν (β_hat k ω)
            (stdThreshold (X k) m ν i t (β_hat k ω)) -
          empResidualCdf (B k ω) (Y k ω) (X k) m ν β_star
            (stdThreshold (X k) m ν i t β_star)| := by
    rw [residualCdfEst_apply, residualCdfEstAt_apply, residualCdfEstAt_apply, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (inclusionProb_nonneg (μ k) (A k) i))]
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (inv_nonneg.mpr (inclusionProb_nonneg (μ k) (A k) i)) (abs_nonneg _)))]
  exact hω.trans hle

/-- Four-term asymptotic stochastic equicontinuity difference:
`F̂_R(t; β̂) - F̂_R(t; β*) - F(t; β̂) + F(t; β*) = o_P(1)`. -/
theorem tendstoInProb_residualCdfEst_quadDiff (F_lim : ℝ → EuclideanSpace ℝ (Fin q) → ℝ) (t : ℝ)
    (hA_meas : ∀ k u, MeasurableSet {ω | u ∈ A k ω})
    (hB_meas : ∀ k u, MeasurableSet {ω | u ∈ B k ω})
    (hA1 : HasSamplingFractionLimits U nA nB) (hA2 : HasInclusionProbBounds μ A nA)
    (hA4 : HasRootConsistentParam μ nB β_hat β_star C_β)
    (hA5 : HasAsymptoticIIDPseudoResiduals μ A B Y X m ν nB β_star μ_ε_star)
    (hA6 : HasSmoothPseudoCdfLimit μ Y X m ν C_β F_lim t)
    (hMod : HasLocalRegressionModulus X m ν β_star) :
    TendstoInProb μ (fun k ω ↦ residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω -
      residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω -
      F_lim t (β_hat k ω) + F_lim t β_star) 0 := by
  have h1 := tendstoInProb_residualCdfEst_sub μ A B Y X m ν nA nB β_hat β_star C_β μ_ε_star t
    hA_meas hB_meas hA1 hA2 hA4 hA5 hMod
  obtain ⟨_, V, hV_nhdsSet, hV_unif, _⟩ := hA6
  have hF_cont : ContinuousAt (F_lim t) β_star :=
    hV_unif.continuousOn.continuousAt (mem_nhdsSet_iff_forall.mp hV_nhdsSet β_star hA4.2.1)
  have hβ_prob : TendstoInProb μ β_hat β_star := fun ε hε ↦ by
    simpa [dist_eq_norm] using
      (hA4.2.2.tendstoInProb_zero (tendsto_inv_sqrt_atTop_nhds_zero hA1.tendsto_nB)) ε hε
  have hF_diff : TendstoInProb μ (fun k ω ↦ F_lim t (β_hat k ω) - F_lim t β_star) 0 :=
    fun ε hε ↦ by simpa [Real.dist_eq] using (hβ_prob.continuousAt_comp hF_cont) ε hε
  rw [show (fun k ω ↦ residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω -
      residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω -
      F_lim t (β_hat k ω) + F_lim t β_star) =
      fun k ω ↦ (residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω -
        residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω) -
        (F_lim t (β_hat k ω) - F_lim t β_star) by funext k ω; ring]
  simpa only [sub_zero] using h1.sub hF_diff

private lemma residualCdfEstAt_bdd_of_bounds {Ω' U' : Type*} [MeasurableSpace Ω'] [Fintype U']
    {p' q' : ℕ} (μ' : Measure Ω') (A' B' : Ω' → Finset U') (Y' : Ω' → U' → ℝ)
    (X' : U' → EuclideanSpace ℝ (Fin p'))
    (m' : EuclideanSpace ℝ (Fin p') → EuclideanSpace ℝ (Fin q') → ℝ)
    (ν' : EuclideanSpace ℝ (Fin p') → ℝ) (β : EuclideanSpace ℝ (Fin q')) (t : ℝ)
    {nA' : ℕ} {c₁ ηA : ℝ} (hc₁ : 0 < c₁) (hηA : 0 < ηA) (hnA : 1 ≤ nA')
    (hN : 1 ≤ Fintype.card U') (hNA : (Fintype.card U' : ℝ) / nA' ≤ 2 / ηA)
    (hπ : ∀ u : U', c₁ ≤ (Fintype.card U' : ℝ) * inclusionProb μ' A' u / nA') (ω : Ω') :
    |residualCdfEstAt μ' A' B' Y' X' m' ν' β t ω| ≤ 2 / (c₁ * ηA) := by
  have hN_pos : (0 : ℝ) < Fintype.card U' := Nat.cast_pos.mpr hN
  have hπ_info := fun u ↦ inclusionProb_pos_and_inv_le_of_bounds hc₁ hnA hN hNA hπ u
  have hnonneg : 0 ≤ residualCdfEstAt μ' A' B' Y' X' m' ν' β t ω := by
    rw [residualCdfEstAt_apply]; exact mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hπ_info i).1.le)
        (empResidualCdf_nonneg _ _ _ _ _ _ _))
  rw [abs_of_nonneg hnonneg, residualCdfEstAt_apply]
  have hsum_le : ∑ i ∈ A' ω, (inclusionProb μ' A' i)⁻¹ *
      empResidualCdf (B' ω) (Y' ω) X' m' ν' β (stdThreshold X' m' ν' i t β) ≤
      #(A' ω) * (2 / (c₁ * ηA)) :=
    (Finset.sum_le_sum fun i _ ↦ ((mul_le_mul_of_nonneg_left (empResidualCdf_le_one _ _ _ _ _ _ _)
      (inv_nonneg.mpr (hπ_info i).1.le)).trans_eq (mul_one _)).trans (hπ_info i).2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  calc (Fintype.card U' : ℝ)⁻¹ * ∑ i ∈ A' ω, _
      ≤ ((#(A' ω) : ℝ) / Fintype.card U') * (2 / (c₁ * ηA)) :=
        (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)).trans_eq (by ring)
    _ ≤ 1 * (2 / (c₁ * ηA)) := mul_le_mul_of_nonneg_right
        ((div_le_one hN_pos).mpr (by exact_mod_cast Finset.card_le_univ (A' ω))) (by positivity)
    _ = 2 / (c₁ * ηA) := one_mul _

omit [∀ k, IsProbabilityMeasure (μ k)] in
private lemma residualCdfEst_bdd_eventually (t : ℝ)
    (hA1 : HasSamplingFractionLimits U nA nB) (hA2 : HasInclusionProbBounds μ A nA) :
    ∃ C ≥ 0, ∀ᶠ k in atTop, ∀ ω,
      |residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω| ≤ C ∧
      |residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω| ≤ C := by
  obtain ⟨c₁, hc₁, _, _, hπ_bnd⟩ := hA2
  obtain ⟨ηA, hηA, _, _, hA1_ev⟩ := hA1.exists_eventually_bounds
  refine ⟨2 / (c₁ * ηA), by positivity, ?_⟩
  filter_upwards [hA1_ev] with k ⟨hnA1, _, hN1, hNA_le, _⟩ ω
  exact ⟨residualCdfEstAt_bdd_of_bounds (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k ω) t
      hc₁ hηA hnA1 hN1 hNA_le (fun u ↦ (hπ_bnd k u).1) ω,
    residualCdfEstAt_bdd_of_bounds (μ k) (A k) (B k) (Y k) (X k) m ν β_star t
      hc₁ hηA hnA1 hN1 hNA_le (fun u ↦ (hπ_bnd k u).1) ω⟩

/-- Asymptotic equivalence of expectations:
`𝔼[F̂_R(t; β̂)] - 𝔼[F̂_R(t; β*)] → 0`. -/
theorem tendsto_integral_residualCdfEst_sub (t : ℝ)
    (hA_meas : ∀ k u, MeasurableSet {ω | u ∈ A k ω})
    (hB_meas : ∀ k u, MeasurableSet {ω | u ∈ B k ω})
    (hY_meas : ∀ k u, Measurable (fun ω ↦ Y k ω u)) (hβ_meas : ∀ k, Measurable (β_hat k))
    (hm_meas : ∀ x, Measurable (m x))
    (hA1 : HasSamplingFractionLimits U nA nB) (hA2 : HasInclusionProbBounds μ A nA)
    (hA4 : HasRootConsistentParam μ nB β_hat β_star C_β)
    (hA5 : HasAsymptoticIIDPseudoResiduals μ A B Y X m ν nB β_star μ_ε_star)
    (hMod : HasLocalRegressionModulus X m ν β_star) :
    Tendsto (fun k ↦ (∫ ω, residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω ∂(μ k)) -
      ∫ ω, residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω ∂(μ k))
      atTop (nhds 0) :=
  tendsto_integral_sub_of_tendstoInProb μ
    (fun k ↦ residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t)
    (fun k ↦ residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t)
    (fun k ↦ (measurable_residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t
      (hA_meas k) (hB_meas k) (hY_meas k) (hβ_meas k) fun u ↦ hm_meas (X k u)).aestronglyMeasurable)
    (fun k ↦ (measurable_residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t
      (hA_meas k) (hB_meas k) (hY_meas k)).aestronglyMeasurable)
    (residualCdfEst_bdd_eventually μ A B Y X m ν nA nB β_hat β_star t hA1 hA2)
    (tendstoInProb_residualCdfEst_sub μ A B Y X m ν nA nB β_hat β_star C_β μ_ε_star t
      hA_meas hB_meas hA1 hA2 hA4 hA5 hMod)

/-- Asymptotic equivalence of variances:
`Var[F̂_R(t; β̂)] - Var[F̂_R(t; β*)] → 0`. -/
theorem tendsto_variance_residualCdfEst_sub (t : ℝ)
    (hA_meas : ∀ k u, MeasurableSet {ω | u ∈ A k ω})
    (hB_meas : ∀ k u, MeasurableSet {ω | u ∈ B k ω})
    (hY_meas : ∀ k u, Measurable (fun ω ↦ Y k ω u)) (hβ_meas : ∀ k, Measurable (β_hat k))
    (hm_meas : ∀ x, Measurable (m x))
    (hA1 : HasSamplingFractionLimits U nA nB) (hA2 : HasInclusionProbBounds μ A nA)
    (hA4 : HasRootConsistentParam μ nB β_hat β_star C_β)
    (hA5 : HasAsymptoticIIDPseudoResiduals μ A B Y X m ν nB β_star μ_ε_star)
    (hMod : HasLocalRegressionModulus X m ν β_star) :
    Tendsto (fun k ↦ Var[residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t; μ k] -
      Var[residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t; μ k]) atTop (nhds 0) :=
  tendsto_variance_sub_of_tendstoInProb μ
    (fun k ↦ residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t)
    (fun k ↦ residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t)
    (fun k ↦ (measurable_residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t
      (hA_meas k) (hB_meas k) (hY_meas k) (hβ_meas k) fun u ↦ hm_meas (X k u)).aestronglyMeasurable)
    (fun k ↦ (measurable_residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t
      (hA_meas k) (hB_meas k) (hY_meas k)).aestronglyMeasurable)
    (residualCdfEst_bdd_eventually μ A B Y X m ν nA nB β_hat β_star t hA1 hA2)
    (tendstoInProb_residualCdfEst_sub μ A B Y X m ν nA nB β_hat β_star C_β μ_ε_star t
      hA_meas hB_meas hA1 hA2 hA4 hA5 hMod)

end MainTheorems

private lemma varEstAt_summand_eq {πh πi πhi nB Gh Gi Ghi : ℝ}
    (hπh : πh ≠ 0) (hπi : πi ≠ 0) (hπhi : πhi ≠ 0) :
    πhi⁻¹ * (πhi / (πh * πi) - 1) * (nB * Gh * Gi - Ghi) +
        πhi⁻¹ * (πhi / (πh * πi)) * (Ghi - Gh * Gi) =
      nB * ((πhi - πh * πi) / πhi) * πh⁻¹ * πi⁻¹ * (Gh * Gi) -
        πh⁻¹ * πi⁻¹ * (Gh * Gi) + πhi⁻¹ * Ghi := by field_simp [hπh, hπi, hπhi]; ring

private lemma abs_mul_sub_mul_le_one {a b c d : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) : |a * b - c * d| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨by nlinarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2],
    by nlinarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]⟩

private lemma varEst_sub_varEstAt_abs_le {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] {p q : ℕ}
    (μ : Measure Ω) (A B : Ω → Finset U) (Y : Ω → U → ℝ) (X : U → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_hat : Ω → EuclideanSpace ℝ (Fin q))
    (β_star : EuclideanSpace ℝ (Fin q)) (t : ℝ) {nB : ℕ} {C_π M₁ M₂ : ℝ}
    (hnB2 : 2 ≤ nB) (hN1 : 1 ≤ Fintype.card U) (hCπ : 0 ≤ C_π) (hB_card : ∀ ω, #(B ω) = nB)
    (hπ_pos : ∀ u : U, 0 < inclusionProb μ A u) (hπ_inv : ∀ u : U, (inclusionProb μ A u)⁻¹ ≤ C_π)
    (ω : Ω) (hπ2_pos : ∀ h ∈ A ω, ∀ i ∈ A ω, 0 < jointInclusionProb μ A h i)
    (hM_bounds : ∀ h ∈ A ω, ∀ i ∈ A ω,
      M₁ ≤ (jointInclusionProb μ A h i - inclusionProb μ A h * inclusionProb μ A i) /
        jointInclusionProb μ A h i ∧
      (jointInclusionProb μ A h i - inclusionProb μ A h * inclusionProb μ A i) /
        jointInclusionProb μ A h i ≤ M₂) :
    |varEst μ A B Y X m ν β_hat t ω - varEstAt μ A B Y X m ν β_star t ω| ≤
      4 * max |M₁| |M₂| * C_π * ((Fintype.card U : ℝ)⁻¹ * ∑ i ∈ A ω, (inclusionProb μ A i)⁻¹ *
          |empResidualCdf (B ω) (Y ω) X m ν (β_hat ω) (stdThreshold X m ν i t (β_hat ω)) -
            empResidualCdf (B ω) (Y ω) X m ν β_star (stdThreshold X m ν i t β_star)|) +
        (1 + max 0 (1 - M₁)) * C_π ^ 2 / ((nB : ℝ) - 1) := by
  let π := inclusionProb μ A; let π₂ := jointInclusionProb μ A
  have hπ_ne (u : U) : π u ≠ 0 := (hπ_pos u).ne'
  have hπ2_ne {h i : U} (hh : h ∈ A ω) (hi : i ∈ A ω) : π₂ h i ≠ 0 := (hπ2_pos h hh i hi).ne'
  have hN_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr hN1
  have hnB_ge2 : (2 : ℝ) ≤ nB := by exact_mod_cast hnB2
  have hnB_sub_pos : (0 : ℝ) < (nB : ℝ) - 1 := by linarith
  have hnB_div_le : (nB : ℝ) / ((nB : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hnB_sub_pos]; linarith
  let G := fun β h ↦ empResidualCdf (B ω) (Y ω) X m ν β (stdThreshold X m ν h t β)
  let Gmin := fun β h i ↦ empResidualCdf (B ω) (Y ω) X m ν β
    (min (stdThreshold X m ν h t β) (stdThreshold X m ν i t β))
  let Δ₁ := fun h i ↦ (π₂ h i - π h * π i) / π₂ h i
  let c_den := (((nB : ℝ) - 1) * (Fintype.card U : ℝ) ^ 2)⁻¹
  have hc_den_nonneg : 0 ≤ c_den := by positivity
  let Q₁ := ((nB : ℝ) / ((nB : ℝ) - 1)) * ((Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ h ∈ A ω, ∑ i ∈ A ω,
    Δ₁ h i * (π h)⁻¹ * (π i)⁻¹ * (G (β_hat ω) h * G (β_hat ω) i - G β_star h * G β_star i)
  let Q₂ := -c_den * ∑ h ∈ A ω, ∑ i ∈ A ω,
    (π h)⁻¹ * (π i)⁻¹ * (G (β_hat ω) h * G (β_hat ω) i - G β_star h * G β_star i)
  let Q₃ := c_den * ∑ h ∈ A ω, ∑ i ∈ A ω, (π₂ h i)⁻¹ * (Gmin (β_hat ω) h i - Gmin β_star h i)
  have hvar_eq (β : EuclideanSpace ℝ (Fin q)) : varEstAt μ A B Y X m ν β t ω =
      ((nB : ℝ) / ((nB : ℝ) - 1)) * ((Fintype.card U : ℝ) ^ 2)⁻¹ * ∑ h ∈ A ω, ∑ i ∈ A ω,
        Δ₁ h i * (π h)⁻¹ * (π i)⁻¹ * (G β h * G β i) -
      c_den * ∑ h ∈ A ω, ∑ i ∈ A ω, (π h)⁻¹ * (π i)⁻¹ * (G β h * G β i) +
      c_den * ∑ h ∈ A ω, ∑ i ∈ A ω, (π₂ h i)⁻¹ * Gmin β h i := by
    rw [varEstAt_apply, varEstComp1At_apply, varEstComp2At_apply]; simp_rw [hB_card ω]
    change c_den * ∑ h ∈ A ω, ∑ i ∈ A ω, _ + c_den * ∑ h ∈ A ω, ∑ i ∈ A ω, _ = _
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hinner : ∑ h ∈ A ω, (∑ i ∈ A ω, ((π₂ h i)⁻¹ * (π₂ h i / (π h * π i) - 1) *
            ((nB : ℝ) * G β h * G β i - Gmin β h i)) +
          ∑ i ∈ A ω, ((π₂ h i)⁻¹ * (π₂ h i / (π h * π i)) * (Gmin β h i - G β h * G β i))) =
        ∑ h ∈ A ω, ∑ i ∈ A ω, ((nB : ℝ) * Δ₁ h i * (π h)⁻¹ * (π i)⁻¹ * (G β h * G β i) -
            (π h)⁻¹ * (π i)⁻¹ * (G β h * G β i) + (π₂ h i)⁻¹ * Gmin β h i) := by
      refine Finset.sum_congr rfl fun h hh ↦ ?_; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦
        varEstAt_summand_eq (hπ_ne h) (hπ_ne i) (hπ2_ne hh hi)
    rw [hinner]; simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [show ∑ h ∈ A ω, ∑ i ∈ A ω, (nB : ℝ) * Δ₁ h i * (π h)⁻¹ * (π i)⁻¹ * (G β h * G β i) =
      (nB : ℝ) * ∑ h ∈ A ω, ∑ i ∈ A ω, Δ₁ h i * (π h)⁻¹ * (π i)⁻¹ * (G β h * G β i) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    dsimp [c_den]; field_simp [hN_pos.ne', hnB_sub_pos.ne']
  have hdecomp :
      varEst μ A B Y X m ν β_hat t ω - varEstAt μ A B Y X m ν β_star t ω = Q₁ + Q₂ + Q₃ := by
    rw [varEst_eq_varEstAt, hvar_eq (β_hat ω), hvar_eq β_star]
    have hd (f₁ f₂ : U → U → ℝ) (c : ℝ) : c * ∑ h ∈ A ω, ∑ i ∈ A ω, f₁ h i -
        c * ∑ h ∈ A ω, ∑ i ∈ A ω, f₂ h i = c * ∑ h ∈ A ω, ∑ i ∈ A ω, (f₁ h i - f₂ h i) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun h _ ↦ ?_; rw [Finset.sum_sub_distrib]
    have h1 := hd (fun h i ↦ Δ₁ h i * (π h)⁻¹ * (π i)⁻¹ * (G (β_hat ω) h * G (β_hat ω) i))
      (fun h i ↦ Δ₁ h i * (π h)⁻¹ * (π i)⁻¹ * (G β_star h * G β_star i))
      (((nB : ℝ) / ((nB : ℝ) - 1)) * ((Fintype.card U : ℝ) ^ 2)⁻¹)
    have h2 := hd (fun h i ↦ (π h)⁻¹ * (π i)⁻¹ * (G (β_hat ω) h * G (β_hat ω) i))
      (fun h i ↦ (π h)⁻¹ * (π i)⁻¹ * (G β_star h * G β_star i)) c_den
    have h3 := hd (fun h i ↦ (π₂ h i)⁻¹ * Gmin (β_hat ω) h i)
      (fun h i ↦ (π₂ h i)⁻¹ * Gmin β_star h i) c_den
    simp_rw [← mul_sub] at h1 h2 h3; dsimp [Q₁, Q₂, Q₃]; linarith
  have hG_01 (β h) : G β h ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨empResidualCdf_nonneg _ _ _ _ _ _ _, empResidualCdf_le_one _ _ _ _ _ _ _⟩
  have hGmin_01 (β h i) : Gmin β h i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨empResidualCdf_nonneg _ _ _ _ _ _ _, empResidualCdf_le_one _ _ _ _ _ _ _⟩
  have hG_prod_diff (h i) : |G (β_hat ω) h * G (β_hat ω) i - G β_star h * G β_star i| ≤
      |G (β_hat ω) i - G β_star i| + |G (β_hat ω) h - G β_star h| := by
    rw [show G (β_hat ω) h * G (β_hat ω) i - G β_star h * G β_star i = G (β_hat ω) h *
      (G (β_hat ω) i - G β_star i) + (G (β_hat ω) h - G β_star h) * G β_star i by ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg (hG_01 _ _).1, abs_of_nonneg (hG_01 _ _).1]
      exact (add_le_add (mul_le_mul_of_nonneg_right (hG_01 _ _).2 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hG_01 _ _).2 (abs_nonneg _))).trans_eq (by ring))
  have hcardA : (#(A ω) : ℝ) ≤ Fintype.card U := by exact_mod_cast Finset.card_le_univ (A ω)
  have hmax_nonneg : 0 ≤ max |M₁| |M₂| := le_max_of_le_left (abs_nonneg M₁)
  have hQ1_le : |Q₁| ≤ 4 * max |M₁| |M₂| * C_π * ((Fintype.card U : ℝ)⁻¹ * ∑ i ∈ A ω,
      (π i)⁻¹ * |G (β_hat ω) i - G β_star i|) := by
    have hΔ_le {h i : U} (hh : h ∈ A ω) (hi : i ∈ A ω) : |Δ₁ h i| ≤ max |M₁| |M₂| := abs_le.mpr
      ⟨by linarith [(hM_bounds h hh i hi).1, neg_abs_le M₁, le_max_left |M₁| |M₂|],
        (hM_bounds h hh i hi).2.trans ((le_abs_self M₂).trans (le_max_right |M₁| |M₂|))⟩
    have hsum_le : |∑ h ∈ A ω, ∑ i ∈ A ω, Δ₁ h i * (π h)⁻¹ * (π i)⁻¹ *
          (G (β_hat ω) h * G (β_hat ω) i - G β_star h * G β_star i)| ≤
        max |M₁| |M₂| * ∑ h ∈ A ω, ∑ i ∈ A ω, (π h)⁻¹ * (π i)⁻¹ *
          (|G (β_hat ω) i - G β_star i| + |G (β_hat ω) h - G β_star h|) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh ↦ ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hπ_pos h).le),
        abs_of_nonneg (inv_nonneg.mpr (hπ_pos i).le)]
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hΔ_le hh hi) (inv_nonneg.mpr (hπ_pos h).le)) (inv_nonneg.mpr (hπ_pos i).le))
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (hG_prod_diff h i) (mul_nonneg
        (mul_nonneg hmax_nonneg (inv_nonneg.mpr (hπ_pos h).le))
        (inv_nonneg.mpr (hπ_pos i).le)))).trans_eq (by ring)
    have hdouble : ∑ h ∈ A ω, ∑ i ∈ A ω, (π h)⁻¹ * (π i)⁻¹ *
          (|G (β_hat ω) i - G β_star i| + |G (β_hat ω) h - G β_star h|) =
        2 * (∑ h ∈ A ω, (π h)⁻¹) * (∑ i ∈ A ω, (π i)⁻¹ * |G (β_hat ω) i - G β_star i|) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [show ∑ h ∈ A ω, ∑ i ∈ A ω, (π h)⁻¹ * (π i)⁻¹ * |G (β_hat ω) i - G β_star i| =
        (∑ h ∈ A ω, (π h)⁻¹) * (∑ i ∈ A ω, (π i)⁻¹ * |G (β_hat ω) i - G β_star i|) by
        simp_rw [mul_assoc]; rw [← Finset.sum_mul_sum],
        show ∑ h ∈ A ω, ∑ i ∈ A ω, (π h)⁻¹ * (π i)⁻¹ * |G (β_hat ω) h - G β_star h| =
        (∑ h ∈ A ω, (π h)⁻¹ * |G (β_hat ω) h - G β_star h|) * (∑ i ∈ A ω, (π i)⁻¹) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun h _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]; ring
    have hpi_sum_le : (Fintype.card U : ℝ)⁻¹ * ∑ h ∈ A ω, (π h)⁻¹ ≤ C_π :=
      ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun h _ ↦ hπ_inv h).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])) (inv_nonneg.mpr hN_pos.le)).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_right ((div_le_one hN_pos).mpr hcardA) hCπ).trans_eq
        (one_mul _))
    have hW_nonneg : 0 ≤ (Fintype.card U : ℝ)⁻¹ * ∑ i ∈ A ω, (π i)⁻¹ *
        |G (β_hat ω) i - G β_star i| := mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hπ_pos i).le) (abs_nonneg _))
    dsimp [Q₁]; rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hnB_sub_pos.le),
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), mul_assoc]
    calc ((nB : ℝ) / ((nB : ℝ) - 1)) * (((Fintype.card U : ℝ) ^ 2)⁻¹ * |∑ h ∈ A ω, ∑ i ∈ A ω, _|)
        ≤ 2 * (((Fintype.card U : ℝ) ^ 2)⁻¹ * (max |M₁| |M₂| *
            (2 * (∑ h ∈ A ω, (π h)⁻¹) * (∑ i ∈ A ω, (π i)⁻¹ * |G (β_hat ω) i - G β_star i|)))) := by
          rw [← hdouble]; exact mul_le_mul hnB_div_le
            (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (sq_nonneg _)))
            (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (abs_nonneg _)) zero_le_two
      _ = 4 * max |M₁| |M₂| * ((Fintype.card U : ℝ)⁻¹ * ∑ h ∈ A ω, (π h)⁻¹) *
            ((Fintype.card U : ℝ)⁻¹ * ∑ i ∈ A ω, (π i)⁻¹ * |G (β_hat ω) i - G β_star i|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_sum_le
            (mul_nonneg zero_le_four hmax_nonneg)) hW_nonneg
  have hQ2_le : |Q₂| ≤ C_π ^ 2 / ((nB : ℝ) - 1) := by
    have hsum_le : |∑ h ∈ A ω, ∑ i ∈ A ω, (π h)⁻¹ * (π i)⁻¹ *
          (G (β_hat ω) h * G (β_hat ω) i - G β_star h * G β_star i)| ≤
        (Fintype.card U : ℝ) ^ 2 * C_π ^ 2 :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦
        Finset.abs_sum_le_sum_abs _ _)).trans ((Finset.sum_le_sum fun h _ ↦
        Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hπ_pos h).le),
            abs_of_nonneg (inv_nonneg.mpr (hπ_pos i).le)]
          exact (mul_le_mul (mul_le_mul (hπ_inv h) (hπ_inv i) (inv_nonneg.mpr (hπ_pos i).le) hCπ)
            (abs_mul_sub_mul_le_one (hG_01 _ _) (hG_01 _ _) (hG_01 _ _) (hG_01 _ _))
            (abs_nonneg _) (by positivity)).trans_eq (by ring)).trans
        ((by simp only [Finset.sum_const, nsmul_eq_mul]; ring : ∑ _h ∈ A ω, ∑ _i ∈ A ω, C_π ^ 2 =
          (#(A ω) : ℝ) ^ 2 * C_π ^ 2).trans_le (by gcongr)))
    dsimp [Q₂]; rw [abs_mul, abs_neg, abs_of_nonneg hc_den_nonneg]
    exact (mul_le_mul_of_nonneg_left hsum_le hc_den_nonneg).trans_eq
      (by dsimp [c_den]; field_simp [hN_pos.ne', hnB_sub_pos.ne'])
  have hM1_max_nonneg : 0 ≤ max 0 (1 - M₁) := le_max_left 0 (1 - M₁)
  have hQ3_le : |Q₃| ≤ max 0 (1 - M₁) * C_π ^ 2 / ((nB : ℝ) - 1) := by
    have hπ2_inv_le {h i : U} (hh : h ∈ A ω) (hi : i ∈ A ω) :
        (π₂ h i)⁻¹ ≤ max 0 (1 - M₁) * C_π ^ 2 := by
      have hm1 := (hM_bounds h hh i hi).1
      have hratio : π h * π i / π₂ h i ≤ max 0 (1 - M₁) := by
        rw [show (π₂ h i - π h * π i) / π₂ h i = 1 - π h * π i / π₂ h i by
          rw [sub_div, div_self (hπ2_ne hh hi)]] at hm1
        exact (by linarith : π h * π i / π₂ h i ≤ 1 - M₁).trans (le_max_right 0 (1 - M₁))
      have hmul := mul_le_mul_of_nonneg_right hratio
        (mul_nonneg (inv_nonneg.mpr (hπ_pos h).le) (inv_nonneg.mpr (hπ_pos i).le))
      rw [show (π h * π i / π₂ h i) * ((π h)⁻¹ * (π i)⁻¹) = (π₂ h i)⁻¹ by
        field_simp [hπ_ne h, hπ_ne i, hπ2_ne hh hi]] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_left ((mul_le_mul (hπ_inv h) (hπ_inv i)
        (inv_nonneg.mpr (hπ_pos i).le) hCπ).trans_eq (sq C_π).symm) hM1_max_nonneg)
    have hsum_le : |∑ h ∈ A ω, ∑ i ∈ A ω, (π₂ h i)⁻¹ * (Gmin (β_hat ω) h i - Gmin β_star h i)| ≤
        (Fintype.card U : ℝ) ^ 2 * (max 0 (1 - M₁) * C_π ^ 2) :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦
        Finset.abs_sum_le_sum_abs _ _)).trans ((Finset.sum_le_sum fun h hh ↦
        Finset.sum_le_sum fun i hi ↦ by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (hπ2_pos h hh i hi).le)]
          have hg1 : |Gmin (β_hat ω) h i - Gmin β_star h i| ≤ 1 := abs_sub_le_iff.mpr
            ⟨by linarith [(hGmin_01 (β_hat ω) h i).2, (hGmin_01 β_star h i).1],
              by linarith [(hGmin_01 β_star h i).2, (hGmin_01 (β_hat ω) h i).1]⟩
          exact (mul_le_mul (hπ2_inv_le hh hi) hg1 (abs_nonneg _)
            (by positivity)).trans_eq (mul_one _)).trans
        ((by simp only [Finset.sum_const, nsmul_eq_mul]; ring : ∑ _h ∈ A ω, ∑ _i ∈ A ω,
          max 0 (1 - M₁) * C_π ^ 2 = (#(A ω) : ℝ) ^ 2 * (max 0 (1 - M₁) * C_π ^ 2)).trans_le
          (by gcongr)))
    dsimp [Q₃]; rw [abs_mul, abs_of_nonneg hc_den_nonneg]
    exact (mul_le_mul_of_nonneg_left hsum_le hc_den_nonneg).trans_eq
      (by dsimp [c_den]; field_simp [hN_pos.ne', hnB_sub_pos.ne'])
  rw [hdecomp]
  have hsum23 : C_π ^ 2 / ((nB : ℝ) - 1) + max 0 (1 - M₁) * C_π ^ 2 / ((nB : ℝ) - 1) =
      (1 + max 0 (1 - M₁)) * C_π ^ 2 / ((nB : ℝ) - 1) := by ring
  have htri : |Q₁ + Q₂ + Q₃| ≤ |Q₁| + |Q₂| + |Q₃| :=
    (abs_add_le _ _).trans (by linarith [abs_add_le Q₁ Q₂])
  linarith

private lemma measure_exists_mem_jointInclusionProb_le_zero {Ω U : Type*} [MeasurableSpace Ω]
    [Finite U] (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → Finset U) :
    μ {ω | ∃ h ∈ A ω, ∃ i ∈ A ω, jointInclusionProb μ A h i ≤ 0} = 0 := by
  refine measure_mono_null (t := ⋃ h : U, ⋃ i : U,
      if jointInclusionProb μ A h i ≤ 0 then {ω | h ∈ A ω ∧ i ∈ A ω} else ∅)
    (fun ω ⟨h, hh, i, hi, hle⟩ ↦ mem_iUnion.mpr ⟨h, mem_iUnion.mpr ⟨i, by
      simp only [hle, ↓reduceIte]; exact ⟨hh, hi⟩⟩⟩)
    (measure_iUnion_null fun h ↦ measure_iUnion_null fun i ↦ ?_)
  split_ifs with hle
  · have h0 : μ.real {ω | h ∈ A ω ∧ i ∈ A ω} = 0 :=
      le_antisymm (by rwa [← jointInclusionProb_apply]) measureReal_nonneg
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← Measure.real, h0, ENNReal.ofReal_zero]
  · exact measure_empty

/-- Consistency of the obtainable linearization variance estimator `V̂(t; β̂) - Ṽ(t; β*) = o_P(1)`.
-/
theorem tendstoInProb_varEst_sub {U : ℕ → Type*} [∀ k, Fintype (U k)] {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {p q : ℕ} (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)] (A B : (k : ℕ) → Ω k → Finset (U k))
    (Y : (k : ℕ) → Ω k → U k → ℝ) (X : (k : ℕ) → U k → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (nA nB : ℕ → ℕ)
    (β_hat : (k : ℕ) → Ω k → EuclideanSpace ℝ (Fin q)) (β_star : EuclideanSpace ℝ (Fin q))
    (C_β : Set (EuclideanSpace ℝ (Fin q))) (μ_ε_star : Measure ℝ)
    [IsProbabilityMeasure μ_ε_star] (t : ℝ)
    (hA_meas : ∀ k u, MeasurableSet {ω | u ∈ A k ω})
    (hB_meas : ∀ k u, MeasurableSet {ω | u ∈ B k ω})
    (hA1 : HasSamplingFractionLimits U nA nB) (hA2 : HasInclusionProbBounds μ A nA)
    (hA4 : HasRootConsistentParam μ nB β_hat β_star C_β)
    (hA5 : HasAsymptoticIIDPseudoResiduals μ A B Y X m ν nB β_star μ_ε_star)
    (hMod : HasLocalRegressionModulus X m ν β_star)
    (hM : ∃ M₁ M₂ : ℝ, ∀ k ω, ∀ h ∈ A k ω, ∀ i ∈ A k ω,
      M₁ ≤ (jointInclusionProb (μ k) (A k) h i - inclusionProb (μ k) (A k) h *
        inclusionProb (μ k) (A k) i) / jointInclusionProb (μ k) (A k) h i ∧
      (jointInclusionProb (μ k) (A k) h i - inclusionProb (μ k) (A k) h *
        inclusionProb (μ k) (A k) i) / jointInclusionProb (μ k) (A k) h i ≤ M₂) :
    TendstoInProb μ (fun k ω ↦ varEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω -
      varEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω) 0 := by
  have ⟨c₁, hc₁, _, _, hπ_bnd⟩ := hA2; obtain ⟨ηA, _, _, _, hA1_ev⟩ := hA1.exists_eventually_bounds
  obtain ⟨M₁, M₂, hM_bounds⟩ := hM
  let C_π : ℝ := 2 / (c₁ * ηA); have hCπ_pos : 0 < C_π := by positivity
  let W : (k : ℕ) → Ω k → ℝ := fun k ω ↦ (Fintype.card (U k) : ℝ)⁻¹ * ∑ i ∈ A k ω,
    (inclusionProb (μ k) (A k) i)⁻¹ * |empResidualCdf (B k ω) (Y k ω) (X k) m ν (β_hat k ω)
      (stdThreshold (X k) m ν i t (β_hat k ω)) - empResidualCdf (B k ω) (Y k ω) (X k) m ν β_star
      (stdThreshold (X k) m ν i t β_star)|
  have hQ1_prob : TendstoInProb μ (fun k ω ↦ 4 * max |M₁| |M₂| * C_π * W k ω) 0 := by
    simpa only [mul_zero] using (tendstoInProb_sum_abs_empResidualCdf_sub μ A B Y X m ν nA nB β_hat
      β_star C_β μ_ε_star t hA_meas hB_meas hA1 hA2 hA4 hA5 hMod).const_mul
      (4 * max |M₁| |M₂| * C_π)
  have h_det_tend : Tendsto (fun k ↦ (1 + max 0 (1 - M₁)) * C_π ^ 2 / ((nB k : ℝ) - 1)) atTop
      (nhds 0) :=
    tendsto_const_nhds.div_atTop (hA1.tendsto_nB.atTop_add tendsto_const_nhds)
  intro ε hε; refine (tendsto_zero_iff_eventually_lt_of_nonneg (Eventually.of_forall fun _ ↦
    measureReal_nonneg)).mpr fun η hη ↦ ?_
  have hQ1_ev := ((tendsto_zero_iff_eventually_lt_of_nonneg (Eventually.of_forall fun _ ↦
    measureReal_nonneg)).mp (hQ1_prob (ε / 2) (half_pos hε))) η hη
  filter_upwards [hA1_ev, h_det_tend.eventually (gt_mem_nhds (half_pos hε)), hQ1_ev] with
    k ⟨hnA1, hnB2, hN1, hNA_le, _⟩ hk_det hk_Q1
  have hN_pos : (0 : ℝ) < Fintype.card (U k) := Nat.cast_pos.mpr hN1
  have hπ_info := fun u : U k ↦
    inclusionProb_pos_and_inv_le_of_bounds hc₁ hnA1 hN1 hNA_le (fun v ↦ (hπ_bnd k v).1) u
  let E_zero : Set (Ω k) := {ω | ∃ h ∈ A k ω, ∃ i ∈ A k ω, jointInclusionProb (μ k) (A k) h i ≤ 0}
  have hE_zero : (μ k).real E_zero = 0 := by
    simp [Measure.real, E_zero, measure_exists_mem_jointInclusionProb_le_zero (μ k) (A k)]
  have hsub : {ω | ε ≤ dist (varEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω -
        varEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω) 0} ⊆
      {ω | ε / 2 ≤ dist (4 * max |M₁| |M₂| * C_π * W k ω) 0} ∪ E_zero := fun ω hω ↦ by
    by_cases hbad : ω ∈ E_zero
    · exact Or.inr hbad
    · refine Or.inl ?_
      have hπ2_pos : ∀ h ∈ A k ω, ∀ i ∈ A k ω, 0 < jointInclusionProb (μ k) (A k) h i := by
        intro h hh i hi; by_contra hnot
        exact hbad ⟨h, hh, i, hi, not_lt.mp hnot⟩
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
      have hle := varEst_sub_varEstAt_abs_le (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) β_star t
        hnB2 hN1 hCπ_pos.le (hA5.1 k) (fun u ↦ (hπ_info u).1) (fun u ↦ (hπ_info u).2) ω
        hπ2_pos (hM_bounds k ω)
      have hW_nonneg : 0 ≤ W k ω := mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hπ_info i).1.le) (abs_nonneg _))
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (le_max_of_le_left (abs_nonneg _))) hCπ_pos.le) hW_nonneg)]
      linarith
  exact ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
    (by rw [hE_zero, add_zero]))).trans_lt hk_Q1

end AsymptoticTheorems

end Papers.arxiv_2409_14284
