module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02262.ClassificationTheorem

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cognitive Radio Interference Classification Application (`arXiv:2404.02262v1`)

Formalizes the Section 4 cognitive radio primary-user interference classification application
(`\label{sec_conc}`, lines 436–442) of Ghurumuruhan Ganesan (`arXiv:2404.02262v1`), together with
a binary-indicator specialization and explicit non-atomic inhomogeneous witnesses on `ℝ^d`.

## Main declarations

- `cognitiveRadioInterference_optimal_and_universal_consistency`: optimality `E^* = U^* = L^*`
  and universal consistency of `universalInhomClassifier (canonicalRadiusSeq d)` for
  `[0, 1]`-valued interference probabilities with `ℙ(hLim(X) = 1 / 2) = 0`.
- `cognitiveRadioInterference_of_indicator`: automatic `{0, 1}`-valued limit and tie-free
  optimality when each `h_i` is a primary-user interference indicator.
- `exists_inhomogeneous_cognitive_radio_witness`: explicit construction of a non-atomic
  probability measure `μ`, a non-constant limiting indicator `hLim` on the support of `μ`, and
  `{0, 1}`-valued interference indicators `h_i` yielding pairwise distinct joint laws
  `inhomLabelJointMeasure μ (h i)` on `ℝ^d` (`d > 0`).
- `exists_inhomogeneous_nontrivial_bayes_classification_witness`: explicit non-atomic
  inhomogeneous witness for Theorem 3.1 (`\label{thm_ax}`) with pairwise distinct joint laws
  `inhomLabelJointMeasure μ (h i)` and strictly non-degenerate Bayes error
  `L^* = 1 / 4 ∈ (0, 1 / 2)`.

## Formalization notes

Uses deterministic boundary tie-breaking in Eq. (3.10) and `0`-indexed streams.
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

local notation "ℝ^" d:max => EuclideanSpace ℝ (Fin d)

section CognitiveRadioInterferenceClassification

/-- **Cognitive radio primary-user interference classification model**: for `[0, 1]`-valued
interference probabilities `h_i` converging uniformly in absolute Cesàro mean to `hLim` with
`μ {x | hLim x = 1 / 2} = 0`, `E^* = U^* = L^*` and
`universalInhomClassifier (canonicalRadiusSeq d)` achieves `L^*`. -/
theorem cognitiveRadioInterference_optimal_and_universal_consistency {d : ℕ} (hd : 0 < d)
    (μ : Measure (ℝ^d)) [IsProbabilityMeasure μ] {h : ℕ → ℝ^d → ℝ} (hh_meas : ∀ i, Measurable (h i))
    (hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1) {hLim : ℝ^d → ℝ}
    (hab : HasUniformCesaroAbsConvergence h hLim) (h_no_tie : μ {x | hLim x = 1 / 2} = 0) :
    optimalClassErrorInf μ h = bayesClassError μ hLim ∧
      universalClassErrorInf μ h = bayesClassError μ hLim ∧
      Tendsto (classAvgError μ h (universalInhomClassifier (canonicalRadiusSeq d))) atTop
        (𝓝 (bayesClassError μ hLim)) ∧
      IsUniversallyConsistentClassifier μ h
        (universalInhomClassifier (canonicalRadiusSeq d)) :=
  ⟨optimalClassErrorInf_eq_bayesClassError μ hh_meas hh_mem hab,
    universalClassErrorInf_eq_bayesClassError μ hh_meas hh_mem hab,
    tendsto_classAvgError_universalInhomClassifier μ hh_meas hh_mem
      hab.hasUniformCesaroConvergence h_no_tie (isAdmissibleRadiusSeq_canonicalRadiusSeq hd),
    isUniversallyConsistentClassifier_universalInhomClassifier μ hh_meas hh_mem
      hab h_no_tie (isAdmissibleRadiusSeq_canonicalRadiusSeq hd)⟩

/-- **Binary-indicator primary-user interference specialization**: when each
`h_i : ℝ^d → ℝ` takes values in `{0, 1}` and `HasUniformCesaroAbsConvergence h hLim` holds, the
limit `hLim` is automatically `{0, 1}`-valued, so `μ {x | hLim x = 1 / 2} = 0` holds
automatically and `E^* = U^* = L^*` follows. -/
theorem cognitiveRadioInterference_of_indicator {d : ℕ} (hd : 0 < d)
    (μ : Measure (ℝ^d)) [IsProbabilityMeasure μ] {h : ℕ → ℝ^d → ℝ} (hh_meas : ∀ i, Measurable (h i))
    (hh_ind : ∀ i x, h i x = 0 ∨ h i x = 1) {hLim : ℝ^d → ℝ}
    (hab : HasUniformCesaroAbsConvergence h hLim) :
    (∀ x, hLim x = 0 ∨ hLim x = 1) ∧
      optimalClassErrorInf μ h = bayesClassError μ hLim ∧
      universalClassErrorInf μ h = bayesClassError μ hLim ∧
      Tendsto (classAvgError μ h (universalInhomClassifier (canonicalRadiusSeq d))) atTop
        (𝓝 (bayesClassError μ hLim)) ∧
      IsUniversallyConsistentClassifier μ h
        (universalInhomClassifier (canonicalRadiusSeq d)) := by
  have hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1 := fun i x ↦ by
    rcases hh_ind i x with h0 | h1
    · simp [h0]
    · simp [h1]
  have hhLim_ind : ∀ x, hLim x = 0 ∨ hLim x = 1 := fun x ↦ by
    by_contra hnot; push Not at hnot
    let δ : ℝ := min |hLim x| |hLim x - 1|
    have hδ : 0 < δ := lt_min (abs_pos.mpr hnot.1) (abs_pos.mpr (sub_ne_zero.mpr hnot.2))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hasUniformCesaroAbsConvergence_iff.mp hab) δ hδ)
    have hlt := hN (max N 1) (le_max_left N 1) x
    have hge : δ ≤ inhomCesaroMean (fun i ↦ |h i x - hLim x|) (max N 1) := by
      refine (inhomCesaroMean_const (by omega : max N 1 ≠ 0)).symm.le.trans
        (inhomCesaroMean_le_of_forall_le fun i _ ↦ ?_)
      rcases hh_ind i x with h0 | h1
      · rw [h0, zero_sub, abs_neg]; exact min_le_left _ _
      · rw [h1, abs_sub_comm]; exact min_le_right _ _
    linarith
  have h_no_tie : μ {x | hLim x = 1 / 2} = 0 := by
    have hemp : {x : ℝ^d | hLim x = 1 / 2} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rcases hhLim_ind x with h0 | h1 <;> linarith
    rw [hemp, measure_empty]
  exact ⟨hhLim_ind, cognitiveRadioInterference_optimal_and_universal_consistency hd μ hh_meas hh_mem
    hab h_no_tie⟩

private noncomputable def unitBallProbMeasure (d : ℕ) : Measure (ℝ^d) :=
  (ENNReal.ofReal (unitBallVolume d)⁻¹) • volume.restrict (closedBall (0 : ℝ^d) 1)

private lemma isProbabilityMeasure_unitBallProbMeasure (d : ℕ) :
    IsProbabilityMeasure (unitBallProbMeasure d) := ⟨by
  have hvol_eq : volume (closedBall (0 : ℝ^d) 1) = ENNReal.ofReal (unitBallVolume d) := by
    rw [unitBallVolume_def, measureReal_def, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  simp only [unitBallProbMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, hvol_eq]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (unitBallVolume_pos d).le),
    inv_mul_cancel₀ (unitBallVolume_pos d).ne', ENNReal.ofReal_one]⟩

private lemma nullSingletonClass_unitBallProbMeasure {d : ℕ} (hd : 0 < d) :
    NullSingletonClass (unitBallProbMeasure d) := by
  let e : ℝ^d := WithLp.toLp 2 (fun j : Fin d ↦ if j.1 = 0 then (1 : ℝ) else 0)
  have he_ne : (0 : ℝ^d) ≠ e := fun h0 ↦ by
    have hval := congrArg (fun v : ℝ^d ↦ v ⟨0, hd⟩) h0; simp [e] at hval
  have : Nontrivial (ℝ^d) := ⟨⟨0, e, he_ne⟩⟩
  exact ⟨fun x ↦ by
    simp only [unitBallProbMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton x)]
    rw [measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]⟩

private lemma unitBallProbMeasure_real_pos_of_ball_subset {d : ℕ} {s : Set (ℝ^d)} {c : ℝ^d}
    {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ s) (hs_ball : ball c r ⊆ closedBall (0 : ℝ^d) 1) :
    0 < (unitBallProbMeasure d).real s := by
  have := isProbabilityMeasure_unitBallProbMeasure d
  rw [measureReal_def]
  refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
  have hball_pos : 0 < volume (ball c r) := Metric.measure_ball_pos volume c hr
  have hle : volume (ball c r) ≤ volume.restrict (closedBall (0 : ℝ^d) 1) s := by
    rw [Measure.restrict_apply' measurableSet_closedBall]
    exact measure_mono (subset_inter hsub hs_ball)
  have hconst_pos : 0 < ENNReal.ofReal (unitBallVolume d)⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr (unitBallVolume_pos d))
  simpa [unitBallProbMeasure] using
    ENNReal.mul_pos hconst_pos.ne' (lt_of_lt_of_le hball_pos hle).ne'

/-- **Non-vacuity and inhomogeneous cognitive radio witness**: in every positive dimension `d > 0`,
there exist a non-atomic probability measure `μ` on `ℝ^d`, a non-constant limiting indicator
`hLim` on the support of `μ`, and measurable `{0, 1}`-valued interference indicators `h_i`
producing pairwise distinct joint distributions `inhomLabelJointMeasure μ (h i)` and satisfying
all hypotheses and conclusions of `cognitiveRadioInterference_of_indicator` simultaneously. -/
theorem exists_inhomogeneous_cognitive_radio_witness {d : ℕ} (hd : 0 < d) :
    ∃ (μ : Measure (ℝ^d)) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
      (h : ℕ → ℝ^d → ℝ) (hLim : ℝ^d → ℝ),
      (∀ i, Measurable (h i)) ∧ (∀ i x, h i x = 0 ∨ h i x = 1) ∧
      (∀ i j, i ≠ j → h i ≠ h j) ∧
      (∀ i j, i ≠ j → inhomLabelJointMeasure μ (h i) ≠ inhomLabelJointMeasure μ (h j)) ∧
      0 < μ.real {x | hLim x = 1} ∧ 0 < μ.real {x | hLim x = 0} ∧
      HasUniformCesaroAbsConvergence h hLim ∧
      optimalClassErrorInf μ h = bayesClassError μ hLim ∧
      universalClassErrorInf μ h = bayesClassError μ hLim ∧
      Tendsto (classAvgError μ h (universalInhomClassifier (canonicalRadiusSeq d))) atTop
        (𝓝 (bayesClassError μ hLim)) ∧
      IsUniversallyConsistentClassifier μ h
        (universalInhomClassifier (canonicalRadiusSeq d)) := by
  classical
  let μ : Measure (ℝ^d) := unitBallProbMeasure d
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_unitBallProbMeasure d
  have hμ_nullSingle : NullSingletonClass μ := nullSingletonClass_unitBallProbMeasure hd
  let e0 : ℝ^d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let A : ℕ → Set (ℝ^d) := fun i ↦
    {x | (2 : ℝ) ^ (-(i : ℤ) - 2) < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (-(i : ℤ) - 1)}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hA_half : ∀ i, ∀ x ∈ A i, ‖x‖ ≤ 1 / 2 := fun i x hx ↦ by
    have hpow : (2 : ℝ) ^ (-(i : ℤ) - 1) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact hx.2.trans (hpow.trans (by norm_num))
  have hA_disj : ∀ ⦃i j : ℕ⦄, i ≠ j → Disjoint (A i) (A j) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hpow : (2 : ℝ) ^ (-(j : ℤ) - 1) ≤ (2 : ℝ) ^ (-(i : ℤ) - 2) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith [hxi.1, hxj.2]
      · have hpow : (2 : ℝ) ^ (-(i : ℤ) - 1) ≤ (2 : ℝ) ^ (-(j : ℤ) - 2) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith [hxj.1, hxi.2]
  have hA_pos : ∀ i, 0 < μ.real (A i) := fun i ↦ by
    let r : ℝ := (2 : ℝ) ^ (-(i : ℤ) - 2)
    have hr_pos : 0 < r := zpow_pos (by norm_num) _
    have hr2 : (2 : ℝ) ^ (-(i : ℤ) - 1) = 2 * r := by
      have : (-(i : ℤ) - 1 : ℤ) = (-(i : ℤ) - 2) + 1 := by omega
      rw [this, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have hsub : ball (((3 / 2 : ℝ) * r) • e0) ((1 / 4 : ℝ) * r) ⊆ A i := fun x hx ↦ by
      rw [mem_ball, dist_eq_norm] at hx
      have hc : ‖((3 / 2 : ℝ) * r) • e0‖ = (3 / 2 : ℝ) * r := by
        rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hlo : ‖((3 / 2 : ℝ) * r) • e0‖ - ‖x - ((3 / 2 : ℝ) * r) • e0‖ ≤ ‖x‖ := by
        have := norm_sub_norm_le (((3 / 2 : ℝ) * r) • e0) x
        rw [norm_sub_rev] at this; linarith
      have hhi : ‖x‖ ≤ ‖((3 / 2 : ℝ) * r) • e0‖ + ‖x - ((3 / 2 : ℝ) * r) • e0‖ := by
        simpa using norm_add_le (((3 / 2 : ℝ) * r) • e0) (x - ((3 / 2 : ℝ) * r) • e0)
      exact ⟨by linarith, by rw [hr2]; linarith⟩
    refine unitBallProbMeasure_real_pos_of_ball_subset (by positivity) hsub
      (hsub.trans fun x hx ↦ ?_)
    rw [mem_closedBall, dist_zero_right]; linarith [hA_half i x hx]
  let hLim : ℝ^d → ℝ := fun x ↦ if ‖x‖ ≤ 1 / 2 then 1 else 0
  let h : ℕ → ℝ^d → ℝ := fun i x ↦ if x ∈ A i then 0 else hLim x
  have hhLim_meas : Measurable hLim :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const)
      measurable_const measurable_const
  have hh_meas : ∀ i, Measurable (h i) := fun i ↦
    Measurable.ite (hA_meas i) measurable_const hhLim_meas
  have hh_ind : ∀ i x, h i x = 0 ∨ h i x = 1 := fun i x ↦ by
    dsimp only [h, hLim]; split_ifs <;> simp
  have hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1 := fun i x ↦ by
    rcases hh_ind i x with h0 | h1
    · simp [h0]
    · simp [h1]
  have hjoint_ne : ∀ i j, i ≠ j →
      inhomLabelJointMeasure μ (h i) ≠ inhomLabelJointMeasure μ (h j) := fun i j hij heq ↦ by
    have hval := congrArg (fun ν : Measure (ℝ^d × Fin 2) ↦ ν.real (A i ×ˢ {(1 : Fin 2)})) heq
    rw [inhomLabelJointMeasure_real_prod_singleton_one μ (hh_meas i) (hh_mem i) (hA_meas i),
      inhomLabelJointMeasure_real_prod_singleton_one μ (hh_meas j) (hh_mem j) (hA_meas i)] at hval
    have hi0 : ∫ x in A i, h i x ∂μ = 0 := by
      have : EqOn (h i) (fun _ ↦ (0 : ℝ)) (A i) := fun x hx ↦ by simp [h, hx]
      rw [setIntegral_congr_fun (hA_meas i) this, setIntegral_const, smul_zero]
    have hj1 : ∫ x in A i, h j x ∂μ = μ.real (A i) := by
      have : EqOn (h j) (fun _ ↦ (1 : ℝ)) (A i) := fun x hx ↦ by
        have hnot : x ∉ A j := Set.disjoint_left.mp (hA_disj hij) hx
        simp [h, hLim, hnot]; linarith [hA_half i x hx]
      rw [setIntegral_congr_fun (hA_meas i) this, setIntegral_const, smul_eq_mul, mul_one]
    rw [hi0, hj1] at hval; linarith [hA_pos i]
  have hh_ne : ∀ i j, i ≠ j → h i ≠ h j := fun i j hij heq ↦
    hjoint_ne i j hij (by rw [heq])
  have hhLim_pos1 : 0 < μ.real {x | hLim x = 1} := by
    refine unitBallProbMeasure_real_pos_of_ball_subset (c := 0) (r := 1 / 2) (by norm_num)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [mem_ball, dist_zero_right] at hx; simp [hLim]; linarith
    · rw [mem_ball, dist_zero_right] at hx; rw [mem_closedBall, dist_zero_right]; linarith
  have hhLim_pos0 : 0 < μ.real {x | hLim x = 0} := by
    refine unitBallProbMeasure_real_pos_of_ball_subset (c := (3 / 4 : ℝ) • e0) (r := 1 / 8)
      (by norm_num) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [mem_ball, dist_eq_norm] at hx
      have hc : ‖(3 / 4 : ℝ) • e0‖ = 3 / 4 := by
        rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hlo : ‖(3 / 4 : ℝ) • e0‖ - ‖x - (3 / 4 : ℝ) • e0‖ ≤ ‖x‖ := by
        have := norm_sub_norm_le ((3 / 4 : ℝ) • e0) x; rw [norm_sub_rev] at this; linarith
      simp [hLim]; linarith
    · rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall, dist_zero_right]
      have hc : ‖(3 / 4 : ℝ) • e0‖ = 3 / 4 := by
        rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hhi : ‖x‖ ≤ ‖(3 / 4 : ℝ) • e0‖ + ‖x - (3 / 4 : ℝ) • e0‖ := by
        simpa using norm_add_le ((3 / 4 : ℝ) • e0) (x - (3 / 4 : ℝ) • e0)
      linarith
  have hab : HasUniformCesaroAbsConvergence h hLim := by
    rw [hasUniformCesaroAbsConvergence_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn x
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_le : ∑ i ∈ Finset.range n, |h i x - hLim x| ≤ 1 := by
      have hfilter : ∑ i ∈ Finset.range n, |h i x - hLim x| =
          ∑ _i ∈ (Finset.range n).filter (fun i ↦ x ∈ A i), (1 : ℝ) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hxi : x ∈ A i
        · have h1 : hLim x = 1 := by simp [hLim]; linarith [hA_half i x hxi]
          simp [h, hxi, h1]
        · simp [h, hxi]
      rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.range n).filter (fun i ↦ x ∈ A i)).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦ by
          by_contra hne
          exact Set.disjoint_left.mp (hA_disj hne) (Finset.mem_filter.mp ha).2
            (Finset.mem_filter.mp hb).2
      exact_mod_cast hcard
    rw [inhomCesaroMean_apply]
    have h1 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |h i x - hLim x| ≤ (n : ℝ)⁻¹ := by
      simpa using mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    have h2 : (n : ℝ)⁻¹ < ε := by
      rw [← one_div, div_lt_iff₀ hn_pos]
      have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
      nlinarith [(div_lt_iff₀ hε).mp hN]
    exact lt_of_le_of_lt h1 h2
  obtain ⟨_, hE, hU, hT, hC⟩ := cognitiveRadioInterference_of_indicator hd μ hh_meas hh_ind hab
  exact ⟨μ, hμ_prob, hμ_nullSingle, h, hLim, hh_meas, hh_ind, hh_ne, hjoint_ne, hhLim_pos1,
    hhLim_pos0, hab, hE, hU, hT, hC⟩

/-- **Non-degenerate Bayes error inhomogeneous classification witness**: in every positive
dimension `d > 0`, there exist a non-atomic probability measure `μ` on `ℝ^d`, measurable
`[0, 1]`-valued conditional label probabilities `h_i` inducing pairwise distinct joint laws
`inhomLabelJointMeasure μ (h i)`, and a limiting function `hLim` with `μ {x | hLim x = 1 / 2} = 0`
and strictly interior Bayes error `bayesClassError μ hLim = 1 / 4 ∈ (0, 1 / 2)` satisfying all
hypotheses and conclusions of Theorem 3.1 (`\label{thm_ax}`). -/
theorem exists_inhomogeneous_nontrivial_bayes_classification_witness {d : ℕ} (hd : 0 < d) :
    ∃ (μ : Measure (ℝ^d)) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
      (h : ℕ → ℝ^d → ℝ) (hLim : ℝ^d → ℝ),
      (∀ i, Measurable (h i)) ∧ (∀ i x, h i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i j, i ≠ j → inhomLabelJointMeasure μ (h i) ≠ inhomLabelJointMeasure μ (h j)) ∧
      HasUniformCesaroAbsConvergence h hLim ∧ μ {x | hLim x = 1 / 2} = 0 ∧
      bayesClassError μ hLim = 1 / 4 ∧
      (0 < bayesClassError μ hLim ∧ bayesClassError μ hLim < 1 / 2) ∧
      optimalClassErrorInf μ h = bayesClassError μ hLim ∧
      universalClassErrorInf μ h = bayesClassError μ hLim ∧
      Tendsto (classAvgError μ h (universalInhomClassifier (canonicalRadiusSeq d))) atTop
        (𝓝 (bayesClassError μ hLim)) ∧
      IsUniversallyConsistentClassifier μ h
        (universalInhomClassifier (canonicalRadiusSeq d)) := by
  let μ : Measure (ℝ^d) := unitBallProbMeasure d
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_unitBallProbMeasure d
  have hμ_nullSingle : NullSingletonClass μ := nullSingletonClass_unitBallProbMeasure hd
  let hLim : ℝ^d → ℝ := fun x ↦ if ‖x‖ ≤ 1 / 2 then (3 / 4 : ℝ) else 1 / 4
  let h : ℕ → ℝ^d → ℝ := fun i x ↦ hLim x + (8 * ((i : ℝ) + 1))⁻¹
  have hhLim_meas : Measurable hLim :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const)
      measurable_const measurable_const
  have hh_meas : ∀ i, Measurable (h i) := fun i ↦ hhLim_meas.add measurable_const
  have hstep_le : ∀ i : ℕ, (8 * ((i : ℝ) + 1))⁻¹ ≤ (1 / 8 : ℝ) := fun i ↦ by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1 := fun i x ↦ by
    have hpos : 0 < (8 * ((i : ℝ) + 1))⁻¹ := by positivity
    have hle := hstep_le i
    dsimp only [h, hLim]; split_ifs <;> constructor <;> linarith
  have hhLim_int : Integrable hLim μ :=
    Integrable.of_mem_Icc 0 1 hhLim_meas.aemeasurable (ae_of_all _ fun x ↦ by
      dsimp only [hLim]; split_ifs <;> norm_num)
  have hjoint_ne : ∀ i j, i ≠ j →
      inhomLabelJointMeasure μ (h i) ≠ inhomLabelJointMeasure μ (h j) := fun i j hij heq ↦ by
    have hval := congrArg (fun ν : Measure (ℝ^d × Fin 2) ↦ ν.real (Set.univ ×ˢ {(1 : Fin 2)})) heq
    rw [inhomLabelJointMeasure_real_prod_singleton_one μ (hh_meas i) (hh_mem i) MeasurableSet.univ,
      inhomLabelJointMeasure_real_prod_singleton_one μ (hh_meas j) (hh_mem j) MeasurableSet.univ,
      setIntegral_univ, setIntegral_univ] at hval
    have hint_eq : ∀ k : ℕ, ∫ x, h k x ∂μ = (∫ x, hLim x ∂μ) + (8 * ((k : ℝ) + 1))⁻¹ := fun k ↦ by
      dsimp only [h]
      rw [integral_add hhLim_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    rw [hint_eq i, hint_eq j] at hval
    have hinv : (8 * ((i : ℝ) + 1))⁻¹ = (8 * ((j : ℝ) + 1))⁻¹ := by linarith
    have hlin : 8 * ((i : ℝ) + 1) = 8 * ((j : ℝ) + 1) := inv_injective hinv
    exact hij (Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ)))
  have hab : HasUniformCesaroAbsConvergence h hLim := by
    have ha : Tendsto (fun i : ℕ ↦ (8 * ((i : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
      have hden : Tendsto (fun i : ℕ ↦ 8 * ((i : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      exact tendsto_inv_atTop_zero.comp hden
    have hces := tendsto_inhomCesaroMean_of_tendsto ha
    rw [hasUniformCesaroAbsConvergence_iff]; intro ε hε
    filter_upwards [hces.eventually (gt_mem_nhds hε)] with n hn x
    have hpt : (fun i ↦ |h i x - hLim x|) = fun i : ℕ ↦ (8 * ((i : ℝ) + 1))⁻¹ := by
      ext i; dsimp only [h]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    simpa [hpt] using hn
  have h_no_tie : μ {x | hLim x = 1 / 2} = 0 := by
    have hemp : {x : ℝ^d | hLim x = 1 / 2} = ∅ := by
      ext x; simp only [hLim, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      split_ifs <;> norm_num
    rw [hemp, measure_empty]
  have hbayes : bayesClassError μ hLim = 1 / 4 := by
    rw [bayesClassError_def]
    have hconst : (fun x : ℝ^d ↦ min (hLim x) (1 - hLim x)) = fun _ ↦ (1 / 4 : ℝ) := by
      ext x; dsimp only [hLim]; split_ifs <;> norm_num
    rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  obtain ⟨hE, hU, hT, hC⟩ :=
    cognitiveRadioInterference_optimal_and_universal_consistency hd μ hh_meas hh_mem hab h_no_tie
  exact ⟨μ, hμ_prob, hμ_nullSingle, h, hLim, hh_meas, hh_mem, hjoint_ne, hab, h_no_tie, hbayes,
    ⟨by linarith, by linarith⟩, hE, hU, hT, hC⟩

end CognitiveRadioInterferenceClassification

end Papers.arxiv_2404_02262
