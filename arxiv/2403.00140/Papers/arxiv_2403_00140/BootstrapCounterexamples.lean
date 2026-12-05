module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v1),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.TwoGroupCounterexampleBase

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Bootstrap Variance-Degeneracy Counterexample

This module constructs a genuine-carrier counterexample showing that non-degenerate residual
variance `0 < Var[ε; P]` is necessary for bootstrap percentile confidence-interval consistency in
`\label{prop:bootM}` and `\label{prop:bootW}` of Polina Arsenteva, Mohamed Amine Benadjaoud, and
Hervé Cardot, *"Bootstrap inference for linear regression between variables that are never jointly
observed: application in in vivo experiments"*, `arXiv:2403.00140v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.exists_bootM_bootW_zero_variance_counterexample`: when `Var[ε; P] = 0`
  and `slopeVec β = 0`, all moment, rank, compactness, interiority, and sampling hypotheses hold,
  yet both moment and optimal-transport bootstrap percentile intervals collapse to point masses with
  coverage `1 ≠ 1 - α`.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v1`).

- `\label{prop:bootM}` and `\label{prop:bootW}` (`Vivo_LR_11-24.tex:326-338`):
  `exists_bootM_bootW_zero_variance_counterexample`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section BootstrapZeroVarianceCounterexample

private lemma measure_pi_dirac {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] (a : ∀ i, α i) :
    Measure.pi (fun i ↦ Measure.dirac (a i)) = Measure.dirac a := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases hmem : a ∈ Set.univ.pi s
  · have h0 : ∀ i, a i ∈ s i := fun i ↦ hmem i (Set.mem_univ i)
    simp [Finset.prod_eq_one, h0]
  · obtain ⟨i, hi⟩ : ∃ i, a i ∉ s i := by simpa [Set.mem_univ_pi] using hmem
    rw [Set.indicator_of_notMem hmem, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]

private lemma genInvCdf_cdf_dirac {c u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    genInvCdf (cdf (Measure.dirac c)) u = c := by
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [(isCdf_cdf _).genInvCdf_le_iff hu0 hu1, ← gaussianReal_zero_var c,
    TauCeti.Probability.cdf_gaussianReal_zero]
  by_cases hx : c ≤ x
  · simp [hx, hu1.le]
  · simp [hx, not_le.mpr hu0]

private lemma bootstrapSampleLaw_const {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} [NeZero n] (c : α) :
    bootstrapSampleLaw (Fin n) (fun _ : Fin n ↦ c) = Measure.dirac (fun _ : Fin n ↦ c) := by
  rw [bootstrapSampleLaw_eq_pi]
  have hemp : (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin n ↦ c) : Measure α) =
      Measure.dirac c := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top _),
      one_smul]
  simp_rw [hemp]; exact measure_pi_dirac _

/-- **Zero-variance bootstrap degeneracy counterexample**: for `PX = Measure.dirac 0`, `Pε =
Measure.dirac 0`, `μX = ![0, 1]`,
`β = (1, 0)`, `w = uniformGroupWeights 2`, and `Θ = affineBox (1/2) (3/2) (1/2) (3/2) 0 (1/2)`, all
model, fourth-moment, full-rank, weight, compactness, and sampling assumptions hold while
`Var[ε; P] = 0`, and for every `α ∈ (0, 1)` and every sample size `n`, the stratified bootstrap
percentile confidence intervals for both `momentBetaEst` and every `IsOtEstimator` degenerate to
point masses and cover the true parameters with probability `1 ≠ 1 - α`. -/
theorem exists_bootM_bootW_zero_variance_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ωs : Type) (_ : MeasurableSpace Ωs) (Ps : Measure Ωs) (_ : IsProbabilityMeasure Ps)
      (X : Ω → EuclideanSpace ℝ (Fin 1)) (Y : Ω → ℝ) (G : Ω → Fin 2) (ε : Ω → ℝ)
      (β : EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → ℝ)
      (Xs : Fin 2 → ℕ → Ωs → EuclideanSpace ℝ (Fin 1)) (Ys : Fin 2 → ℕ → Ωs → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin 3))),
      IsGroupedLinearModel P X Y G ε β ∧
      MemLp X 4 P ∧ MemLp Y 4 P ∧ Var[ε; P] = 0 ∧
      HasFullDesignRank (condMeanX P X G) ∧
      IsProbabilityWeights w ∧ (∀ k : Fin 2, 0 < w k) ∧
      IsCompact Θ ∧ (interior Θ).Nonempty ∧ 0 ∉ Θ ∧ Θ ⊆ {θ | 0 ≤ paramSigmaSq θ} ∧
      joinParam β (Var[ε; P]) ∈ Θ ∧
      IsTwoCohortSample P Ps X Y G Xs Ys ∧
      (∀ (n : ℕ) (i : Fin 2) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
        let nx : Fin 2 → ℕ := fun _ ↦ n + 1
        Ps.real {ω | β i ∈ bootstrapPercentileCI (prefixX Xs nx ω) (prefixY Ys nx ω)
          (fun p ↦ momentBetaEst w p.1 p.2 i) α} = 1 ∧
        ¬ Tendsto (fun m ↦ Ps.real {ω | β i ∈ bootstrapPercentileCI
          (prefixX Xs (fun _ ↦ m + 1) ω) (prefixY Ys (fun _ ↦ m + 1) ω)
          (fun p ↦ momentBetaEst w p.1 p.2 i) α}) atTop (𝓝 (1 - α))) ∧
      (∃ θHat : ℕ → Ωs → EuclideanSpace ℝ (Fin 3),
        (∀ n, Measurable (θHat n)) ∧
        ∀ n, ∀ᵐ ω ∂Ps, IsOtEstimator Θ w (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω) (θHat n ω)) ∧
      ∀ (n : ℕ)
        (θHatStar : (((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
          ((k : Fin 2) → Fin (n + 1) → ℝ)) → EuclideanSpace ℝ (Fin 3)),
        (let x₀ : (k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1) :=
            fun k _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ ![0, 1] k
         let y₀ : (k : Fin 2) → Fin (n + 1) → ℝ := fun _ _ ↦ 1
         IsOtEstimator Θ w x₀ y₀ (θHatStar (x₀, y₀))) →
        ∀ (j : Fin 3) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
          let nx : Fin 2 → ℕ := fun _ ↦ n + 1
          Ps.real {ω | joinParam β (Var[ε; P]) j ∈ bootstrapPercentileCI
            (prefixX Xs nx ω) (prefixY Ys nx ω) (fun p ↦ θHatStar p j) α} = 1 := by
  let μX : Fin 2 → ℝ := ![0, 1]
  let P := twoGroupMeasure (Measure.dirac 0) (Measure.dirac 0)
  let X := twoGroupX μX; let Y := twoGroupY μX 1 0; let β := joinBeta 1 (WithLp.toLp 2 ![0])
  let w : Fin 2 → ℝ := uniformGroupWeights 2
  let Θ : Set (EuclideanSpace ℝ (Fin 3)) := affineBox (1 / 2) (3 / 2) (1 / 2) (3 / 2) 0 (1 / 2)
  obtain ⟨hmodel, hX4, hY4, hvar_eq, _, hRank, _, _, _⟩ := twoGroup_dirac_setup μX
    (by simp [μX]) 1 0 (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    (MemLp.of_bound (μ := Measure.dirac 0) aestronglyMeasurable_id 0 (by rw [ae_iff]; simp))
    (by simp)
  have hvar0 : Var[twoGroupEps; P] = 0 := hvar_eq.trans (by simp)
  have hw := uniformGroupWeights_two_isProb
  let θ₀ := joinParam β (Var[twoGroupEps; P])
  have hθ₀_0 : θ₀ 0 = 1 := by
    change joinParam β (Var[twoGroupEps; P]) (0 : Fin 2).castSucc = 1
    rw [joinParam_castSucc, joinBeta_zero]
  have hθ₀_1 : θ₀ 1 = 0 := by
    change joinParam β (Var[twoGroupEps; P]) (1 : Fin 2).castSucc = 0
    rw [joinParam_castSucc, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, joinBeta_succ]; rfl
  have hθ₀_2 : θ₀ (Fin.last 2) = 0 := by
    change joinParam β (Var[twoGroupEps; P]) (Fin.last 2) = 0; rw [joinParam_last, hvar0]
  have hθ₀_mem : θ₀ ∈ Θ := mem_affineBox_iff.mpr
    ⟨by rw [hθ₀_0]; norm_num, by rw [hθ₀_0, hθ₀_1]; norm_num, by rw [hθ₀_2]; norm_num⟩
  obtain ⟨Ωs, mΩs, Ps, Xs, Ys, hPs_prob, hsamp⟩ :=
    exists_isTwoCohortSample P X Y twoGroupG twoGroupEps β hmodel
  have hs := isTwoCohortSample_def P Ps X Y twoGroupG Xs Ys ▸ hsamp
  have hae_Y : ∀ᵐ ω ∂Ps, ∀ (k : Fin 2) (i : ℕ), Ys k i ω = 1 := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ ?_
    have hlaw := (hs.2.2.2.2.2.2.2.2 k i).map_eq
    rw [twoGroup_cond_map_Y_dirac_zero (Pε := Measure.dirac 0) μX 1 0 k,
      Measure.map_dirac' (by fun_prop)] at hlaw
    simp only [zero_mul, add_zero] at hlaw
    rw [ae_iff, show {ω | Ys k i ω ≠ 1} = (Ys k i) ⁻¹' ({(1 : ℝ)}ᶜ) from rfl,
      ← Measure.map_apply (hs.2.1 k i) (measurableSet_singleton _).compl, hlaw]
    simp
  have hboot_cov (n : ℕ) {TStar : (((k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1)) ×
        ((k : Fin 2) → Fin (n + 1) → ℝ)) → ℝ} {c : ℝ}
      (hc : TStar (fun k _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k, fun _ _ ↦ 1) = c)
      {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
      Ps.real {ω | c ∈ bootstrapPercentileCI (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) TStar α} = 1 := by
    let x₀ : (k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1) :=
      fun k _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k
    let y₀ : (k : Fin 2) → Fin (n + 1) → ℝ := fun _ _ ↦ 1
    have hlaw : (stratifiedBootstrapSampleLaw x₀ y₀).map TStar = Measure.dirac c := by
      rw [stratifiedBootstrapSampleLaw_def]
      simp_rw [show ∀ k : Fin 2, bootstrapSampleLaw (Fin (n + 1)) (x₀ k) =
          Measure.dirac (x₀ k) from fun k ↦ bootstrapSampleLaw_const _,
        show ∀ k : Fin 2, bootstrapSampleLaw (Fin (n + 1)) (y₀ k) =
          Measure.dirac (y₀ k) from fun k ↦ bootstrapSampleLaw_const _,
        measure_pi_dirac, Measure.dirac_prod_dirac, Measure.map_dirac]
      exact congrArg Measure.dirac hc
    have hae_mem : ∀ᵐ ω ∂Ps, c ∈ bootstrapPercentileCI (prefixX Xs (fun _ ↦ n + 1) ω)
        (prefixY Ys (fun _ ↦ n + 1) ω) TStar α := by
      filter_upwards [ae_Xs_eq_const_of_dirac_zero μX hsamp, hae_Y] with ω hX_ω hY_ω
      have hpx : prefixX Xs (fun _ ↦ n + 1) ω = x₀ := by
        ext k i j; rw [prefixX_apply, hX_ω k i.1]
      have hpy : prefixY Ys (fun _ ↦ n + 1) ω = y₀ := by
        ext k i; rw [prefixY_apply, hY_ω k i.1]
      rw [hpx, hpy, mem_bootstrapPercentileCI_iff, bootstrapPercentileLower_def,
        bootstrapPercentileUpper_def, hlaw,
        genInvCdf_cdf_dirac (half_pos hα.1) (by linarith [hα.2]),
        genInvCdf_cdf_dirac (by linarith [hα.2]) (by linarith [hα.1])]
      exact ⟨le_rfl, le_rfl⟩
    let S : Set Ωs := {ω | c ∈ bootstrapPercentileCI (prefixX Xs (fun _ ↦ n + 1) ω)
      (prefixY Ys (fun _ ↦ n + 1) ω) TStar α}
    have hSc : Ps Sᶜ = 0 := ae_iff.mp hae_mem
    have h1 : Ps S = 1 := le_antisymm ((measure_mono (Set.subset_univ S)).trans_eq measure_univ)
      (by have h := measure_union_le (μ := Ps) S Sᶜ
          rw [Set.union_compl_self, measure_univ, hSc, add_zero] at h; exact h)
    rw [Measure.real, h1, ENNReal.toReal_one]
  refine ⟨(Fin 2 × ℝ) × ℝ, inferInstance, P, inferInstance, Ωs, mΩs, Ps, hPs_prob,
    X, Y, twoGroupG, twoGroupEps, β, w, Xs, Ys, Θ, hmodel,
    memLp_twoGroupX μX (MemLp.of_bound aestronglyMeasurable_id 0 (by rw [ae_iff]; simp)),
    hY4, hvar0, hRank, hw,
    (isProbabilityWeights_iff.mp hw).1, isCompact_affineBox _ _ _ _ _ _,
    ⟨WithLp.toLp 2 ![1, 0, 1 / 4],
      mem_interior_affineBox (by norm_num) (by norm_num) (by norm_num)⟩,
    fun h ↦ by have h' := (mem_affineBox_iff.mp h).1; simp at h'; norm_num at h',
    fun θ h ↦ by
      rw [Set.mem_ofPred_eq, paramSigmaSq_apply]; exact (mem_affineBox_iff.mp h).2.2.1,
    hθ₀_mem, hsamp, ?_, ?_, ?_⟩
  · intro n i α hα
    have hmY_one (k_n : ℕ) :
        sampleGroupMeanY (fun (_ : Fin 2) (_ : Fin (k_n + 1)) ↦ (1 : ℝ)) = fun _ ↦ 1 :=
      funext fun _ ↦ by
        rw [sampleGroupMeanY_apply]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_add, Nat.cast_one]
        exact inv_mul_cancel₀ (by positivity)
    have hβ_const (k_n : ℕ) : momentBetaEst w
        (fun k (_ : Fin (k_n + 1)) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k)
        (fun (_ : Fin 2) (_ : Fin (k_n + 1)) ↦ (1 : ℝ)) i = β i := by
      have hmX : sampleGroupMeanX (fun k (_ : Fin (k_n + 1)) ↦
          WithLp.toLp 2 fun _ : Fin 1 ↦ μX k) = fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
        funext fun k ↦ sampleGroupMeanX_const_fin_one (Nat.succ_pos k_n)
      rw [momentBetaEst_def, hmX, hmY_one k_n,
        momentMap_fin_one_twoGroup (isProbabilityWeights_iff.mp hw).1 (by simp [μX])]
      simp [μX, β]
    refine ⟨hboot_cov n (hβ_const n) hα, fun hlim ↦ ?_⟩
    have h1 : ∀ m : ℕ, Ps.real {ω | β i ∈ bootstrapPercentileCI
        (prefixX Xs (fun _ ↦ m + 1) ω) (prefixY Ys (fun _ ↦ m + 1) ω)
        (fun p ↦ momentBetaEst w p.1 p.2 i) α} = 1 :=
      fun m ↦ hboot_cov m (hβ_const m) hα
    simp_rw [h1] at hlim
    have hne : (1 : ℝ) = 1 - α := tendsto_nhds_unique tendsto_const_nhds hlim
    linarith [hα.1]
  · refine ⟨fun n ω ↦ affineBoxOpt (1 / 2) (3 / 2) (1 / 2) (3 / 2) 0 (1 / 2)
      (sampleGroupMeanY (prefixY Ys (fun _ ↦ n + 1) ω))
      (sampleGroupStdY (prefixY Ys (fun _ ↦ n + 1) ω)),
      fun n ↦ measurable_affineBoxOpt _ _ _ _ _ _ hs.2.1 _, fun n ↦ ?_⟩
    filter_upwards [ae_sampleGroupMeanX_and_covX_dirac_zero μX hsamp] with ω hX_c
    obtain ⟨hmX, hGx⟩ := hX_c (fun _ ↦ n + 1) fun _ ↦ Nat.succ_pos n
    exact (affineBox_ot_properties (by norm_num) (by norm_num) le_rfl (by norm_num) hmX hGx).1
  · intro n θHatStar hEst j α hα
    let x₀ : (k : Fin 2) → Fin (n + 1) → EuclideanSpace ℝ (Fin 1) :=
      fun k _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k
    let y₀ : (k : Fin 2) → Fin (n + 1) → ℝ := fun _ _ ↦ 1
    have hEst' := isOtEstimator_iff.mp hEst
    have hEst'_mem := mem_affineBox_iff.mp hEst'.1
    have h_eq : θHatStar (x₀, y₀) = θ₀ := by
      have hmX : sampleGroupMeanX x₀ = fun k ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ μX k :=
        funext fun k ↦ sampleGroupMeanX_const_fin_one (Nat.succ_pos n)
      have hGx : sampleGroupCovX x₀ = 0 := funext fun k ↦ sampleGroupCovX_const_fin_one μX k
      have hmY : sampleGroupMeanY y₀ = fun _ ↦ 1 := funext fun k ↦ by
        simp [y₀, sampleGroupMeanY_apply]; field_simp
      have hσY : sampleGroupStdY y₀ = 0 := funext fun k ↦ by
        rw [sampleGroupStdY_apply, sampleGroupVarY_eq_sq_sub, hmY]
        simp [y₀]
      have hloss0 : otEmpiricalLoss w x₀ y₀ (θHatStar (x₀, y₀)) = 0 := by
        have hle := hEst'.2 θ₀ hθ₀_mem
        have hge : 0 ≤ otEmpiricalLoss w x₀ y₀ (θHatStar (x₀, y₀)) := by
          rw [otEmpiricalLoss_apply]
          exact otLoss_nonneg (fun k ↦ ((isProbabilityWeights_iff.mp hw).1 k).le) _ _ _ _ _
        have h0 : otEmpiricalLoss w x₀ y₀ θ₀ = 0 := by
          rw [otEmpiricalLoss_apply, hmX, hGx,
            otLoss_fin_one_zero_cov (sampleGroupMeanY y₀) (sampleGroupStdY y₀)
              (by rw [paramSigmaSq_apply, hθ₀_2]),
            hmY, hσY, hθ₀_0, hθ₀_1, hθ₀_2]
          norm_num
        linarith
      rw [otEmpiricalLoss_apply, hmX, hGx,
        otLoss_fin_one_zero_cov (sampleGroupMeanY y₀) (sampleGroupStdY y₀)
          (by rw [paramSigmaSq_apply]; exact hEst'_mem.2.2.1),
        hmY, hσY] at hloss0
      simp only [Pi.zero_apply, sub_zero, add_zero, zero_div, zero_pow two_ne_zero, mul_zero,
        add_zero] at hloss0
      have h_nonneg1 : 0 ≤ (θHatStar (x₀, y₀) 0 - 1) ^ 2 := sq_nonneg _
      have h_nonneg2 : 0 ≤ (θHatStar (x₀, y₀) 0 + θHatStar (x₀, y₀) 1 - 1) ^ 2 := sq_nonneg _
      have h_nonneg3 : 0 ≤ (√(θHatStar (x₀, y₀) (Fin.last 2))) ^ 2 := sq_nonneg _
      have h0 : θHatStar (x₀, y₀) 0 = 1 := by
        linarith [sq_eq_zero_iff.mp (by linarith : (θHatStar (x₀, y₀) 0 - 1) ^ 2 = 0)]
      have h1 : θHatStar (x₀, y₀) 1 = 0 := by
        linarith [sq_eq_zero_iff.mp (by linarith :
          (θHatStar (x₀, y₀) 0 + θHatStar (x₀, y₀) 1 - 1) ^ 2 = 0)]
      have h2 : θHatStar (x₀, y₀) (Fin.last 2) = 0 := by
        rw [← Real.sq_sqrt hEst'_mem.2.2.1]; linarith
      ext k; fin_cases k
      · simpa using h0.trans hθ₀_0.symm
      · simpa using h1.trans hθ₀_1.symm
      · simpa [Fin.last] using h2.trans hθ₀_2.symm
    have hc : θHatStar (x₀, y₀) j = θ₀ j := congrArg (fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ j) h_eq
    exact hboot_cov n hc hα

end BootstrapZeroVarianceCounterexample

end Papers.arxiv_2403_00140
