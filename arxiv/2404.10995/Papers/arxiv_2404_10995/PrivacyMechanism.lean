module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, Hoi-To Wai,
"Clipped SGD Algorithms for Performative Prediction: Tight Bounds for Clipping Bias and Remedies",
arXiv:2404.10995 (v2), https://arxiv.org/abs/2404.10995. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.DifferentialPrivacy.SubsampledGaussian
public import Papers.arxiv_2404_10995.Rollout

import Papers.arxiv_2404_10995.RolloutConstruct

/-!
# Shifted Finite-Database PCSGD Mechanism and Differential Privacy Guarantee

Formalizes Definition 6, the shifted finite-database performative
prediction mechanism, and Corollary 1 with its moments-accountant proof in Appendix E of
Qiang Li, Michal Yemini, and Hoi-To Wai, `arXiv:2404.10995v2`:

1. **Definition 6 (`def:privacy`, lines 428–433)**: eventwise characterization
   `isDifferentiallyPrivate_iff_measureReal_le` of `InformationTheory.IsDifferentiallyPrivate`.
2. **Shifted finite-database `PCSGD` mechanism (`eq:shift_data` line 438, `algo:pcsgd-dp`
   lines 441–444)**: decision-dependent shifted database law `shiftedDatabaseDist`, transcript
   iterate projection `transcriptLastIter`, adaptive Markov transition kernel
   `pcsgdDPTransitionKernel` with generative product-pushforward bridge
   `pcsgdDPTransitionKernel_eq_shiftedDatabaseDist_law`, and `T`-step transcript and final-iterate
   mechanisms `pcsgdDPTranscriptMechanism` and `pcsgdDPFinalMechanism`.
3. **Repaired Corollary 1 (`thm:dp`, lines 450–455) and Appendix E (`app:privacy`,
   lines 1394–1441)**: one-step shift-invariant subsampled Gaussian moments bound
   `privacyLogMGF_pcsgdDPTransitionKernel_le` and `(ε, δ)`-differential privacy of both the full
   `T`-step training transcript (`isDifferentiallyPrivate_pcsgdDPTranscriptMechanism`) and final
   iterate (`isDifferentiallyPrivate_pcsgdDPFinalMechanism`) under explicit noise multiplier `35`
   and `ε ≤ min (T / m ^ 2) (2 * Real.log (1 / δ))`.

## Formalization Notes

- **Unscaled noise multiplier in Corollary 1 (`arXiv:2404.10995v2`)**: Appendix E
  suppresses universal constants from the subsampled Gaussian moments accountant (`\mathcal{O}(·)`
  at line 1430), while Corollary 1 states `σ_DP = c * Real.sqrt (T * Real.log (1 / δ)) / (m * ε)`
  without a leading constant factor (see `exists_cor_dp_literal_counterexample` in
  `Papers.arxiv_2404_10995.PrivacyTradeoff`). Scaling by `35` under
  `ε ≤ min (T / m ^ 2) (2 * Real.log (1 / δ))` restores `(ε, δ)`-differential privacy
  (`isDifferentiallyPrivate_pcsgdDPTranscriptMechanism`).
-/

@[expose] public section

namespace Papers.arxiv_2404_10995

open Filter InformationTheory MeasureTheory Performative ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Definition 6 (`def:privacy`) and shifted finite-database `PCSGD` mechanism -/

section Mechanism

/-- **Definition 6 (`def:privacy`, lines 428–433)**: a finite-measure randomized mechanism
`M : (Fin m → Z) → Measure R` is `(ε, δ)`-differentially private if and only if for every pair of
adjacent databases `D, D'` differing in at most one sample and every measurable output set `S`,
`(M D).real S ≤ Real.exp ε * (M D').real S + δ`. -/
theorem isDifferentiallyPrivate_iff_measureReal_le {Z R : Type*} [MeasurableSpace R] {m : ℕ}
    (M : (Fin m → Z) → Measure R) [∀ D, IsFiniteMeasure (M D)] (ε δ : ℝ) :
    IsDifferentiallyPrivate M ε δ ↔
      ∀ D D' : Fin m → Z, AdjacentDatasets D D' →
        ∀ S : Set R, MeasurableSet S → (M D).real S ≤ Real.exp ε * (M D').real S + δ := by
  rw [isDifferentiallyPrivate_iff]
  refine ⟨fun h D D' hAdj S hS ↦ ((h D D' hAdj).approxIndistinguishableReal hS).1,
    fun h D D' hAdj ↦ (isApproxIndistinguishable_iff_forall ε δ (M D) (M D')).mpr fun S hS ↦
      ⟨h D D' hAdj S hS, h D' D hAdj.symm S hS⟩⟩

private lemma finset_sum_measure_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (A : Set X) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma map_finset_sum_smul {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (r : ι → ℝ≥0∞) (μ : ι → Measure X) {f : X → Y} (hf : Measurable f) :
    (∑ i ∈ s, r i • μ i).map f = ∑ i ∈ s, r i • (μ i).map f := by
  ext A hA; simp only [Measure.map_apply hf hA, finset_sum_measure_apply, smul_apply, smul_eq_mul]

private lemma lintegral_finset_sum_measure {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (f : X → ℝ≥0∞) : ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma isProbabilityMeasure_fin_unif_sum {X : Type*} [MeasurableSpace X] {m : ℕ} [NeZero m]
    (μ : Fin m → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (∑ i : Fin m, ENNReal.ofReal (1 / (m : ℝ)) • μ i) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨by
    simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
      mul_one_div_cancel hm_pos.ne', ENNReal.ofReal_one]⟩

private lemma measurable_clipVec_any {d : ℕ} (c : ℝ) :
    Measurable (clipVec c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  rw [show (clipVec c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
    fun v ↦ min 1 (c / ‖v‖) • v from funext (clipVec_def c)]
  exact (measurable_const.min (measurable_const.div measurable_norm)).smul measurable_id

/-- **Shifted finite-database performative distribution (`eq:shift_data`, line 438)**: draws index
`i ∈ Fin m` uniformly and outputs `D₀ i + shift i θ s` for `s ∼ ν_shift`. -/
noncomputable def shiftedDatabaseDist {E Z S : Type*} [Add Z] [MeasurableSpace Z]
    [MeasurableSpace S] {m : ℕ} (D₀ : Fin m → Z) (ν_shift : Measure S)
    (shift : Fin m → E → S → Z) (θ : E) : Measure Z :=
  ∑ i : Fin m, ENNReal.ofReal (1 / (m : ℝ)) • ν_shift.map (fun s ↦ D₀ i + shift i θ s)

/-- Definitional unfolding of `shiftedDatabaseDist`. -/
theorem shiftedDatabaseDist_def {E Z S : Type*} [Add Z] [MeasurableSpace Z] [MeasurableSpace S]
    {m : ℕ} (D₀ : Fin m → Z) (ν_shift : Measure S) (shift : Fin m → E → S → Z) (θ : E) :
    shiftedDatabaseDist D₀ ν_shift shift θ =
      ∑ i : Fin m, ENNReal.ofReal (1 / (m : ℝ)) • ν_shift.map (fun s ↦ D₀ i + shift i θ s) :=
  rfl

/-- For `m ≥ 1` (`[NeZero m]`), measurable addition on `Z`, a probability shift law `ν_shift`, and
jointly measurable shifts, `shiftedDatabaseDist D₀ ν_shift shift θ` is a probability measure. -/
theorem isProbabilityMeasure_shiftedDatabaseDist {E Z S : Type*} [MeasurableSpace E] [Add Z]
    [MeasurableSpace Z] [MeasurableAdd Z] [MeasurableSpace S] {m : ℕ} [NeZero m]
    (D₀ : Fin m → Z) (ν_shift : Measure S) [IsProbabilityMeasure ν_shift]
    {shift : Fin m → E → S → Z} (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (θ : E) :
    IsProbabilityMeasure (shiftedDatabaseDist D₀ ν_shift shift θ) := by
  have _ : ∀ i : Fin m, IsProbabilityMeasure (ν_shift.map (fun s ↦ D₀ i + shift i θ s)) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff
      (((measurable_const_add (D₀ i)).comp
        ((hshift i).comp measurable_prodMk_left)).aemeasurable)).mpr inferInstance
  exact isProbabilityMeasure_fin_unif_sum _

/-- Measurability of `θ ↦ shiftedDatabaseDist D₀ ν_shift shift θ`. -/
theorem measurable_shiftedDatabaseDist {E Z S : Type*} [MeasurableSpace E] [Add Z]
    [MeasurableSpace Z] [MeasurableAdd Z] [MeasurableSpace S] {m : ℕ} (D₀ : Fin m → Z)
    (ν_shift : Measure S) [IsProbabilityMeasure ν_shift] {shift : Fin m → E → S → Z}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) :
    Measurable (shiftedDatabaseDist D₀ ν_shift shift) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun θ ↦ shiftedDatabaseDist D₀ ν_shift shift θ A) =
      fun θ ↦ ∑ i : Fin m,
        ENNReal.ofReal (1 / (m : ℝ)) * (ν_shift.map (fun s ↦ D₀ i + shift i θ s)) A := by
    ext θ
    simp only [shiftedDatabaseDist_def, finset_sum_measure_apply, smul_apply, smul_eq_mul]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul ?_ _
  exact (Measure.measurable_coe hA).comp
    (measurable_map_pushforward ν_shift ((measurable_const_add (D₀ i)).comp (hshift i)))

/-- Extracts the current iterate `θ_t` from a `t`-step interaction transcript in
`TranscriptSpace E (fun _ ↦ E) t`. -/
def transcriptLastIter {E : Type*} :
    ∀ t : ℕ, TranscriptSpace E (fun _ ↦ E) t → E
  | 0 => id
  | _ + 1 => Prod.snd

/-- Definitional characterization of `transcriptLastIter`. -/
theorem transcriptLastIter_def {E : Type*} (t : ℕ) :
    transcriptLastIter (E := E) t =
      match t with
      | 0 => id
      | _ + 1 => Prod.snd := by
  cases t <;> rfl

/-- Base evaluation of `transcriptLastIter` at `t = 0`. -/
@[simp, grind =]
theorem transcriptLastIter_zero {E : Type*} (x₀ : TranscriptSpace E (fun _ ↦ E) 0) :
    transcriptLastIter 0 x₀ = x₀ :=
  rfl

/-- Step evaluation of `transcriptLastIter` at `t + 1`. -/
@[simp, grind =]
theorem transcriptLastIter_succ {E : Type*} (t : ℕ)
    (hist : TranscriptSpace E (fun _ ↦ E) (t + 1)) :
    transcriptLastIter (t + 1) hist = hist.2 :=
  rfl

/-- Measurability of `transcriptLastIter t` with respect to `instMeasurableSpaceTranscriptSpace`. -/
theorem measurable_transcriptLastIter {E : Type*} [MeasurableSpace E] (t : ℕ) :
    Measurable (transcriptLastIter (E := E) t) := by
  cases t with
  | zero => exact measurable_id
  | succ _ => exact measurable_snd

section FiberLaws

variable {d m : ℕ} {Z S : Type*} [Add Z]

/-- Shift-realization-conditioned noisy clipped gradient law at `(θ_t, s)`: draws `i ∈ Fin m`
uniformly and adds `ζ ∼ multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))` to
`clipVec c (g θ_t (D₀ i + shift i θ_t s))`. -/
noncomputable def pcsgdDPNoisyGradLaw (c σ_DP : ℝ) (D₀ : Fin m → Z)
    (shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (θ_t : EuclideanSpace ℝ (Fin d)) (s : S) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin m,
    ENNReal.ofReal (1 / (m : ℝ)) •
      multivariateGaussian (clipVec c (g θ_t (D₀ i + shift i θ_t s)))
        ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `pcsgdDPNoisyGradLaw`. -/
theorem pcsgdDPNoisyGradLaw_def (c σ_DP : ℝ) (D₀ : Fin m → Z)
    (shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (θ_t : EuclideanSpace ℝ (Fin d)) (s : S) :
    pcsgdDPNoisyGradLaw c σ_DP D₀ shift g θ_t s =
      ∑ i : Fin m,
        ENNReal.ofReal (1 / (m : ℝ)) •
          multivariateGaussian (clipVec c (g θ_t (D₀ i + shift i θ_t s)))
            ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  rfl

/-- Shift-realization-conditioned one-step iterate law of `algo:pcsgd-dp`: pushes
`pcsgdDPNoisyGradLaw` forward under `y ↦ Optimization.metricProj X (θ_t - γ_step • y)`. -/
noncomputable def pcsgdDPShiftFiberLaw (X : Set (EuclideanSpace ℝ (Fin d))) (c σ_DP γ_step : ℝ)
    (D₀ : Fin m → Z) (shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (θ_t : EuclideanSpace ℝ (Fin d)) (s : S) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (pcsgdDPNoisyGradLaw c σ_DP D₀ shift g θ_t s).map
    (fun y ↦ Optimization.metricProj X (θ_t - γ_step • y))

/-- Definitional unfolding of `pcsgdDPShiftFiberLaw`. -/
theorem pcsgdDPShiftFiberLaw_def (X : Set (EuclideanSpace ℝ (Fin d))) (c σ_DP γ_step : ℝ)
    (D₀ : Fin m → Z) (shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (θ_t : EuclideanSpace ℝ (Fin d)) (s : S) :
    pcsgdDPShiftFiberLaw X c σ_DP γ_step D₀ shift g θ_t s =
      (pcsgdDPNoisyGradLaw c σ_DP D₀ shift g θ_t s).map
        (fun y ↦ Optimization.metricProj X (θ_t - γ_step • y)) :=
  rfl

private lemma pcsgdDPShiftFiberLaw_eq_sum_map_zero (X : Set (EuclideanSpace ℝ (Fin d)))
    (c σ_DP γ_step : ℝ) (D₀ : Fin m → Z) (shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (θ_t : EuclideanSpace ℝ (Fin d)) (s : S) :
    pcsgdDPShiftFiberLaw X c σ_DP γ_step D₀ shift g θ_t s =
      ∑ i : Fin m,
        ENNReal.ofReal (1 / (m : ℝ)) •
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
              ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
            (fun ζ ↦ pcsgdStep X c γ_step θ_t (g θ_t (D₀ i + shift i θ_t s)) ζ) := by
  set v : ℝ≥0 := ⟨σ_DP ^ 2, sq_nonneg _⟩
  have hv_coe : (v : ℝ) = σ_DP ^ 2 := NNReal.coe_mk _ _
  have hproj_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Optimization.metricProj X (θ_t - γ_step • y)) :=
    (Optimization.lipschitzWith_one_metricProj X).continuous.measurable.comp
      (measurable_const.sub (measurable_id.const_smul γ_step))
  rw [pcsgdDPShiftFiberLaw_def, pcsgdDPNoisyGradLaw_def,
    map_finset_sum_smul Finset.univ _ _ hproj_meas]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  set u : EuclideanSpace ℝ (Fin d) := clipVec c (g θ_t (D₀ i + shift i θ_t s))
  have htrans : multivariateGaussian u ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))).map (· + u) := by
    simpa [zero_add] using (multivariateGaussian_smul_one_map_add_const 0 u v).symm
  rw [← hv_coe, htrans, Measure.map_map hproj_meas (measurable_add_const u)]
  congr 1; ext ζ
  simp only [Function.comp_apply, pcsgdStep_def, add_comm ζ u, u]

section MeasurableFiber

variable [MeasurableSpace Z] [MeasurableAdd Z] [MeasurableSpace S]

/-- Joint measurability of `(θ_t, s) ↦ pcsgdDPShiftFiberLaw X c σ_DP γ_step D₀ shift g θ_t s`. -/
theorem measurable_pcsgdDPShiftFiberLaw (X : Set (EuclideanSpace ℝ (Fin d)))
    (c σ_DP γ_step : ℝ) (D₀ : Fin m → Z)
    {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × S ↦
      pcsgdDPShiftFiberLaw X c σ_DP γ_step D₀ shift g p.1 p.2) := by
  set μ_ζ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hproj : Measurable (Optimization.metricProj X) :=
    (Optimization.lipschitzWith_one_metricProj X).continuous.measurable
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × S ↦
      pcsgdDPShiftFiberLaw X c σ_DP γ_step D₀ shift g p.1 p.2 A) =
      fun p ↦ ∑ i : Fin m, ENNReal.ofReal (1 / (m : ℝ)) *
        (μ_ζ.map (fun ζ ↦ pcsgdStep X c γ_step p.1 (g p.1 (D₀ i + shift i p.1 p.2)) ζ)) A := by
    ext p; rw [pcsgdDPShiftFiberLaw_eq_sum_map_zero]
    simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul, μ_ζ]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul ?_ _
  have hu_i : Measurable (fun p : EuclideanSpace ℝ (Fin d) × S ↦
      clipVec c (g p.1 (D₀ i + shift i p.1 p.2))) :=
    (measurable_clipVec_any c).comp
      (hg.comp (measurable_fst.prodMk ((measurable_const_add (D₀ i)).comp (hshift i))))
  have hF_i : Measurable (Function.uncurry fun (p : EuclideanSpace ℝ (Fin d) × S)
      (ζ : EuclideanSpace ℝ (Fin d)) ↦ pcsgdStep X c γ_step p.1 (g p.1 (D₀ i + shift i p.1 p.2))
        ζ) := by
    have hstep_eq : (Function.uncurry fun (p : EuclideanSpace ℝ (Fin d) × S)
        (ζ : EuclideanSpace ℝ (Fin d)) ↦
          pcsgdStep X c γ_step p.1 (g p.1 (D₀ i + shift i p.1 p.2)) ζ) =
        fun q : (EuclideanSpace ℝ (Fin d) × S) × EuclideanSpace ℝ (Fin d) ↦
          Optimization.metricProj X
            (q.1.1 - γ_step • (clipVec c (g q.1.1 (D₀ i + shift i q.1.1 q.1.2)) + q.2)) := by
      ext ⟨p, ζ⟩; rfl
    rw [hstep_eq]
    exact hproj.comp ((measurable_fst.comp measurable_fst).sub
      (((hu_i.comp measurable_fst).add measurable_snd).const_smul γ_step))
  exact (Measure.measurable_coe hA).comp (measurable_map_pushforward μ_ζ hF_i)

/-- Kernel mapping shift realization `s : S` to `pcsgdDPShiftFiberLaw` at fixed iterate `θ_t`. -/
noncomputable def pcsgdDPShiftFiberKernel (X : Set (EuclideanSpace ℝ (Fin d)))
    (c σ_DP γ_step : ℝ) (D₀ : Fin m → Z)
    {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g))
    (θ_t : EuclideanSpace ℝ (Fin d)) : Kernel S (EuclideanSpace ℝ (Fin d)) where
  toFun s := pcsgdDPShiftFiberLaw X c σ_DP γ_step D₀ shift g θ_t s
  measurable' := by
    have hp : Measurable (fun s : S ↦ (θ_t, s)) := measurable_const.prodMk measurable_id
    rw [show (fun s : S ↦ pcsgdDPShiftFiberLaw X c σ_DP γ_step D₀ shift g θ_t s) =
      (fun p : EuclideanSpace ℝ (Fin d) × S ↦
        pcsgdDPShiftFiberLaw X c σ_DP γ_step D₀ shift g p.1 p.2) ∘ (fun s : S ↦ (θ_t, s))
      from funext fun _ ↦ rfl]
    exact (measurable_pcsgdDPShiftFiberLaw X c σ_DP γ_step D₀ hshift hg).comp hp

private lemma isMarkovKernel_pcsgdDPShiftFiberKernel [NeZero m]
    (X : Set (EuclideanSpace ℝ (Fin d))) (c σ_DP γ_step : ℝ) (D₀ : Fin m → Z)
    {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g))
    (θ_t : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (pcsgdDPShiftFiberKernel X c σ_DP γ_step D₀ hshift hg θ_t) := by
  refine ⟨fun s ↦ ?_⟩
  change IsProbabilityMeasure (pcsgdDPShiftFiberLaw X c σ_DP γ_step D₀ shift g θ_t s)
  have _ : IsProbabilityMeasure (pcsgdDPNoisyGradLaw c σ_DP D₀ shift g θ_t s) :=
    isProbabilityMeasure_fin_unif_sum _
  have hproj_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Optimization.metricProj X (θ_t - γ_step • y)) :=
    (Optimization.lipschitzWith_one_metricProj X).continuous.measurable.comp
      (measurable_const.sub (measurable_id.const_smul γ_step))
  exact (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mpr inferInstance

/-- **One-step shifted subsampled clipped Gaussian transition kernel** for `PCSGD`
(`eq:shift_data` line 438, `algo:pcsgd-dp` lines 441–444): given `t`-step transcript `hist` with
current iterate `θ_t = transcriptLastIter t hist`, marginalizes `pcsgdDPShiftFiberLaw` at step
size `γ (t + 1)` over the shift randomness `s ∼ ν_shift`. -/
noncomputable def pcsgdDPTransitionKernel (X : Set (EuclideanSpace ℝ (Fin d)))
    (ν_shift : Measure S) [IsProbabilityMeasure ν_shift]
    {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g))
    (c σ_DP : ℝ) (γ : ℕ → ℝ) (D₀ : Fin m → Z) (t : ℕ) :
    Kernel (TranscriptSpace (EuclideanSpace ℝ (Fin d)) (fun _ ↦ EuclideanSpace ℝ (Fin d)) t)
      (EuclideanSpace ℝ (Fin d)) where
  toFun hist :=
    (pcsgdDPShiftFiberKernel X c σ_DP (γ (t + 1)) D₀ hshift hg (transcriptLastIter t hist)) ∘ₘ
      ν_shift
  measurable' := by
    have hθ : Measurable (fun θ_t : EuclideanSpace ℝ (Fin d) ↦
        (pcsgdDPShiftFiberKernel X c σ_DP (γ (t + 1)) D₀ hshift hg θ_t) ∘ₘ ν_shift) := by
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      have heq : (fun θ_t : EuclideanSpace ℝ (Fin d) ↦
          ((pcsgdDPShiftFiberKernel X c σ_DP (γ (t + 1)) D₀ hshift hg θ_t) ∘ₘ ν_shift) A) =
          fun θ_t ↦ ∫⁻ s, pcsgdDPShiftFiberLaw X c σ_DP (γ (t + 1)) D₀ shift g θ_t s A ∂ν_shift :=
        funext fun θ_t ↦ Measure.bind_apply hA (Kernel.measurable
          (pcsgdDPShiftFiberKernel X c σ_DP (γ (t + 1)) D₀ hshift hg θ_t)).aemeasurable
      rw [heq]
      exact ((Measure.measurable_coe hA).comp
        (measurable_pcsgdDPShiftFiberLaw X c σ_DP (γ (t + 1)) D₀ hshift hg)).lintegral_prod_right'
    exact hθ.comp (measurable_transcriptLastIter t)

/-- Setwise evaluation of `pcsgdDPTransitionKernel` on a measurable set `A`. -/
theorem pcsgdDPTransitionKernel_apply (X : Set (EuclideanSpace ℝ (Fin d)))
    (ν_shift : Measure S) [IsProbabilityMeasure ν_shift]
    {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g))
    (c σ_DP : ℝ) (γ : ℕ → ℝ) (D₀ : Fin m → Z) (t : ℕ)
    (hist : TranscriptSpace (EuclideanSpace ℝ (Fin d)) (fun _ ↦ EuclideanSpace ℝ (Fin d)) t)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    pcsgdDPTransitionKernel X ν_shift hshift hg c σ_DP γ D₀ t hist A =
      ∫⁻ s, pcsgdDPShiftFiberLaw X c σ_DP (γ (t + 1)) D₀ shift g
        (transcriptLastIter t hist) s A ∂ν_shift := by
  let κ := pcsgdDPShiftFiberKernel X c σ_DP (γ (t + 1)) D₀ hshift hg (transcriptLastIter t hist)
  exact Measure.bind_apply hA (Kernel.measurable κ).aemeasurable

/-- For `m ≥ 1` (`[NeZero m]`), `pcsgdDPTransitionKernel` is a Markov kernel. -/
instance instIsMarkovKernelPcsgdDPTransitionKernel [NeZero m] (X : Set (EuclideanSpace ℝ (Fin d)))
    (ν_shift : Measure S) [IsProbabilityMeasure ν_shift]
    {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g))
    (c σ_DP : ℝ) (γ : ℕ → ℝ) (D₀ : Fin m → Z) (t : ℕ) :
    IsMarkovKernel (pcsgdDPTransitionKernel X ν_shift hshift hg c σ_DP γ D₀ t) := by
  refine ⟨fun hist ↦ ?_⟩
  have _ := isMarkovKernel_pcsgdDPShiftFiberKernel X c σ_DP (γ (t + 1)) D₀ hshift hg
    (transcriptLastIter t hist)
  change IsProbabilityMeasure
    ((pcsgdDPShiftFiberKernel X c σ_DP (γ (t + 1)) D₀ hshift hg (transcriptLastIter t hist)) ∘ₘ
      ν_shift)
  infer_instance

/-- Explicit `1 ≤ m` wrapper for `instIsMarkovKernelPcsgdDPTransitionKernel`. -/
theorem isMarkovKernel_pcsgdDPTransitionKernel (hm : 1 ≤ m) (X : Set (EuclideanSpace ℝ (Fin d)))
    (ν_shift : Measure S) [IsProbabilityMeasure ν_shift]
    {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g))
    (c σ_DP : ℝ) (γ : ℕ → ℝ) (D₀ : Fin m → Z) (t : ℕ) :
    IsMarkovKernel (pcsgdDPTransitionKernel X ν_shift hshift hg c σ_DP γ D₀ t) := by
  have _ : NeZero m := ⟨by omega⟩
  infer_instance

/-- Equivalence between `pcsgdDPTransitionKernel` and one-step sampling of
`Z_{t+1} ∼ shiftedDatabaseDist D₀ ν_shift shift θ_t` and independent Gaussian noise
`ζ_{t+1} ∼ multivariateGaussian 0 ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))` pushed through
`pcsgdStep` (`eq:shift_data` + `algo:pcsgd-dp`). -/
theorem pcsgdDPTransitionKernel_eq_shiftedDatabaseDist_law (X : Set (EuclideanSpace ℝ (Fin d)))
    (ν_shift : Measure S) [IsProbabilityMeasure ν_shift]
    {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g))
    (c σ_DP : ℝ) (γ : ℕ → ℝ) (D₀ : Fin m → Z) (t : ℕ)
    (hist : TranscriptSpace (EuclideanSpace ℝ (Fin d)) (fun _ ↦ EuclideanSpace ℝ (Fin d)) t) :
    pcsgdDPTransitionKernel X ν_shift hshift hg c σ_DP γ D₀ t hist =
      ((shiftedDatabaseDist D₀ ν_shift shift (transcriptLastIter t hist)).prod
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
            ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))).map
        (fun p : Z × EuclideanSpace ℝ (Fin d) ↦
          pcsgdStep X c (γ (t + 1)) (transcriptLastIter t hist)
            (g (transcriptLastIter t hist) p.1) p.2) := by
  set θ_t := transcriptLastIter t hist
  set μ_ζ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    ((σ_DP ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hp_θ : Measurable (fun z : Z ↦ (θ_t, z)) := measurable_const.prodMk measurable_id
  have hg_θ : Measurable (g θ_t) := hg.comp hp_θ
  have hstep_meas : Measurable (fun p : Z × EuclideanSpace ℝ (Fin d) ↦
      pcsgdStep X c (γ (t + 1)) θ_t (g θ_t p.1) p.2) := by
    have heq : (fun p : Z × EuclideanSpace ℝ (Fin d) ↦
        pcsgdStep X c (γ (t + 1)) θ_t (g θ_t p.1) p.2) =
        fun p ↦ Optimization.metricProj X (θ_t - γ (t + 1) • (clipVec c (g θ_t p.1) + p.2)) :=
      funext fun _ ↦ rfl
    rw [heq]
    exact (Optimization.lipschitzWith_one_metricProj X).continuous.measurable.comp
      (measurable_const.sub ((((measurable_clipVec_any c).comp
        (hg_θ.comp measurable_fst)).add measurable_snd).const_smul (γ (t + 1))))
  ext A hA
  rw [pcsgdDPTransitionKernel_apply X ν_shift hshift hg c σ_DP γ D₀ t hist hA,
    Measure.map_apply hstep_meas hA, Measure.prod_apply (hstep_meas hA), shiftedDatabaseDist_def]
  have hsum_int : Measurable (fun z : Z ↦ μ_ζ (Prod.mk z ⁻¹' (fun p : Z × EuclideanSpace ℝ (Fin d) ↦
      pcsgdStep X c (γ (t + 1)) θ_t (g θ_t p.1) p.2) ⁻¹' A)) :=
    measurable_measure_prodMk_left (hstep_meas hA)
  have hsh_meas : ∀ i : Fin m, Measurable (fun s : S ↦ D₀ i + shift i θ_t s) := fun i ↦ by
    have hp_s : Measurable (fun s : S ↦ (θ_t, s)) := measurable_const.prodMk measurable_id
    exact (measurable_const_add (D₀ i)).comp ((hshift i).comp hp_s)
  have hrhs : ∫⁻ z, μ_ζ (Prod.mk z ⁻¹' (fun p : Z × EuclideanSpace ℝ (Fin d) ↦
      pcsgdStep X c (γ (t + 1)) θ_t (g θ_t p.1) p.2) ⁻¹' A)
        ∂(∑ i : Fin m, ENNReal.ofReal (1 / (m : ℝ)) • ν_shift.map (fun s ↦ D₀ i + shift i θ_t s)) =
      ∑ i : Fin m, ENNReal.ofReal (1 / (m : ℝ)) * ∫⁻ s, μ_ζ ((fun ζ ↦ pcsgdStep X c (γ (t + 1))
        θ_t (g θ_t (D₀ i + shift i θ_t s)) ζ) ⁻¹' A) ∂ν_shift := by
    rw [lintegral_finset_sum_measure]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hsum_int (hsh_meas i)]; rfl
  rw [hrhs]
  have hlhs : (fun s : S ↦ pcsgdDPShiftFiberLaw X c σ_DP (γ (t + 1)) D₀ shift g θ_t s A) =
      fun s ↦ ∑ i : Fin m, ENNReal.ofReal (1 / (m : ℝ)) * μ_ζ ((fun ζ ↦ pcsgdStep X c (γ (t + 1))
        θ_t (g θ_t (D₀ i + shift i θ_t s)) ζ) ⁻¹' A) := by
    ext s; rw [pcsgdDPShiftFiberLaw_eq_sum_map_zero]
    simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul, μ_ζ]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (ENNReal.ofReal (1 / (m : ℝ)) * ·) ?_
    have hp_z : Measurable (fun ζ : EuclideanSpace ℝ (Fin d) ↦ (D₀ i + shift i θ_t s, ζ)) :=
      measurable_const.prodMk measurable_id
    exact Measure.map_apply (hstep_meas.comp hp_z) hA
  have hmeas_term : ∀ i : Fin m, Measurable (fun s : S ↦
      μ_ζ ((fun ζ ↦ pcsgdStep X c (γ (t + 1)) θ_t (g θ_t (D₀ i + shift i θ_t s)) ζ) ⁻¹' A)) :=
    fun i ↦ hsum_int.comp (hsh_meas i)
  rw [hlhs, lintegral_finsetSum Finset.univ fun i _ ↦ (hmeas_term i).const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul _ (hmeas_term i)

section TrajectoryMechanisms

variable (X : Set (EuclideanSpace ℝ (Fin d))) (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
  (ν_shift : Measure S) [IsProbabilityMeasure ν_shift]
  {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
  {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g))

/-- **`T`-step transcript DP mechanism (`algo:pcsgd-dp`, line 434)**: joint law of the full
training trajectory `(θ_0, θ_1, ..., θ_T)` generated from initial iterate distribution `μ₀` on
database `D₀ : Fin m → Z`. -/
noncomputable def pcsgdDPTranscriptMechanism (c σ_DP : ℝ) (γ : ℕ → ℝ) (T : ℕ) (D₀ : Fin m → Z) :
    Measure (TranscriptSpace (EuclideanSpace ℝ (Fin d)) (fun _ ↦ EuclideanSpace ℝ (Fin d)) T) :=
  iterTranscriptMeasure μ₀ (pcsgdDPTransitionKernel X ν_shift hshift hg c σ_DP γ D₀) T

/-- Definitional unfolding of `pcsgdDPTranscriptMechanism`. -/
theorem pcsgdDPTranscriptMechanism_def (c σ_DP : ℝ) (γ : ℕ → ℝ) (T : ℕ) (D₀ : Fin m → Z) :
    pcsgdDPTranscriptMechanism X μ₀ ν_shift hshift hg c σ_DP γ T D₀ =
      iterTranscriptMeasure μ₀ (pcsgdDPTransitionKernel X ν_shift hshift hg c σ_DP γ D₀) T :=
  rfl

/-- Probability-measure instance for `pcsgdDPTranscriptMechanism` when `m ≥ 1`. -/
instance instIsProbabilityMeasurePcsgdDPTranscriptMechanism [NeZero m] [IsProbabilityMeasure μ₀]
    (c σ_DP : ℝ) (γ : ℕ → ℝ) (T : ℕ) (D₀ : Fin m → Z) :
    IsProbabilityMeasure (pcsgdDPTranscriptMechanism X μ₀ ν_shift hshift hg c σ_DP γ T D₀) := by
  rw [pcsgdDPTranscriptMechanism_def]; infer_instance

/-- **`T`-step final-iterate DP mechanism (`algo:pcsgd-dp`)**: law of the final iterate `θ_T`
obtained by projecting `pcsgdDPTranscriptMechanism` via `transcriptLastIter T`. -/
noncomputable def pcsgdDPFinalMechanism (c σ_DP : ℝ) (γ : ℕ → ℝ) (T : ℕ) (D₀ : Fin m → Z) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (pcsgdDPTranscriptMechanism X μ₀ ν_shift hshift hg c σ_DP γ T D₀).map (transcriptLastIter T)

/-- Definitional unfolding of `pcsgdDPFinalMechanism`. -/
theorem pcsgdDPFinalMechanism_def (c σ_DP : ℝ) (γ : ℕ → ℝ) (T : ℕ) (D₀ : Fin m → Z) :
    pcsgdDPFinalMechanism X μ₀ ν_shift hshift hg c σ_DP γ T D₀ =
      (pcsgdDPTranscriptMechanism X μ₀ ν_shift hshift hg c σ_DP γ T D₀).map
        (transcriptLastIter T) :=
  rfl

/-- Probability-measure instance for `pcsgdDPFinalMechanism` when `m ≥ 1`. -/
instance instIsProbabilityMeasurePcsgdDPFinalMechanism [NeZero m] [IsProbabilityMeasure μ₀]
    (c σ_DP : ℝ) (γ : ℕ → ℝ) (T : ℕ) (D₀ : Fin m → Z) :
    IsProbabilityMeasure (pcsgdDPFinalMechanism X μ₀ ν_shift hshift hg c σ_DP γ T D₀) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_transcriptLastIter T).aemeasurable).mpr
    inferInstance

end TrajectoryMechanisms

end MeasurableFiber

end FiberLaws

end Mechanism

/-! ### Repaired Corollary 1 (`thm:dp`) and Appendix E (`app:privacy`) -/

section RepairedCorollary1

private lemma noisyGradLaw_decompose_gt_one {d m : ℕ} (hm : 2 ≤ m) {v : ℝ≥0}
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (i₀ : Fin m) :
    (∑ j : Fin m, ENNReal.ofReal (1 / (m : ℝ)) •
        multivariateGaussian (u j) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ENNReal.ofReal (1 - 1 / (m : ℝ)) •
          (∑ k : {j : Fin m // j ≠ i₀},
            ENNReal.ofReal (1 / ((m : ℝ) - 1)) •
              multivariateGaussian (u k.1) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) +
        ENNReal.ofReal (1 / (m : ℝ)) •
          multivariateGaussian (u i₀) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have h1q : 0 ≤ 1 - 1 / (m : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hm_pos.le)
  have hprod : (1 - 1 / (m : ℝ)) * (1 / ((m : ℝ) - 1)) = 1 / (m : ℝ) := by
    field_simp [hm_pos.ne', hm1_pos.ne']
  ext A _
  simp only [add_apply, smul_apply, smul_eq_mul, finset_sum_measure_apply, Finset.mul_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_comm]
  congr 1
  have hbij : ∑ j ∈ Finset.univ.erase i₀,
      ENNReal.ofReal (1 / (m : ℝ)) *
        multivariateGaussian (u j) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) A =
      ∑ k : {j : Fin m // j ≠ i₀},
        ENNReal.ofReal (1 / (m : ℝ)) *
          multivariateGaussian (u k.1) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) A :=
    Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [hbij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul h1q, hprod]

variable {d m : ℕ} {Z S : Type*} [Add Z] [MeasurableSpace Z] [MeasurableAdd Z] [MeasurableSpace S]

/-- **One-step shift-invariant subsampled Gaussian moments bound (Appendix E, lines 1424–1431)**:
marginalizing over the shift seed `s ∼ ν_shift` (`privacyLogMGF n ν_shift ν_shift = 0`) and
projecting onto `X` preserves the single-step subsampled clipped Gaussian moments bound
`3 * (2 * n + 1) ^ 2 * (1 / m) ^ 2 * (2 * c) ^ 2 / σ_DP ^ 2` across adjacent databases. -/
theorem privacyLogMGF_pcsgdDPTransitionKernel_le (hm : 1 ≤ m) (X : Set (EuclideanSpace ℝ (Fin d)))
    (ν_shift : Measure S) [IsProbabilityMeasure ν_shift]
    {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g))
    {c σ_DP : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ_DP) (γ : ℕ → ℝ) {D₀ D₀' : Fin m → Z}
    (hAdj : AdjacentDatasets D₀ D₀') {n : ℕ} (hn : 1 ≤ n)
    (hΔ : (2 * (n : ℝ) + 1) * (2 * c) ^ 2 / σ_DP ^ 2 ≤ 1) (t : ℕ)
    (hist : TranscriptSpace (EuclideanSpace ℝ (Fin d)) (fun _ ↦ EuclideanSpace ℝ (Fin d)) t) :
    privacyLogMGF (n : ℝ)
      (pcsgdDPTransitionKernel X ν_shift hshift hg c σ_DP γ D₀ t hist)
      (pcsgdDPTransitionKernel X ν_shift hshift hg c σ_DP γ D₀' t hist) ≤
        ENNReal.ofReal
          (3 * (2 * (n : ℝ) + 1) ^ 2 * (1 / (m : ℝ)) ^ 2 * (2 * c) ^ 2 / σ_DP ^ 2) := by
  have _ : NeZero m := ⟨by omega⟩
  set θ_t := transcriptLastIter t hist
  set v : ℝ≥0 := ⟨σ_DP ^ 2, sq_nonneg _⟩
  have hv_coe : (v : ℝ) = σ_DP ^ 2 := NNReal.coe_mk _ _
  have hv : 0 < v := by exact_mod_cast sq_pos_of_pos hσ
  have hΔ_v : (2 * (n : ℝ) + 1) * (2 * c) ^ 2 / (v : ℝ) ≤ 1 := hv_coe.symm ▸ hΔ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let κ₁ := pcsgdDPShiftFiberKernel X c σ_DP (γ (t + 1)) D₀ hshift hg θ_t
  let κ₂ := pcsgdDPShiftFiberKernel X c σ_DP (γ (t + 1)) D₀' hshift hg θ_t
  have _ := isMarkovKernel_pcsgdDPShiftFiberKernel X c σ_DP (γ (t + 1)) D₀ hshift hg θ_t
  have _ := isMarkovKernel_pcsgdDPShiftFiberKernel X c σ_DP (γ (t + 1)) D₀' hshift hg θ_t
  set C_step : ℝ≥0∞ :=
    ENNReal.ofReal (3 * (2 * (n : ℝ) + 1) ^ 2 * (1 / (m : ℝ)) ^ 2 * (2 * c) ^ 2 / σ_DP ^ 2)
  have hcomp : privacyLogMGF (n : ℝ) (κ₁ ∘ₘ ν_shift) (κ₂ ∘ₘ ν_shift) ≤
      privacyLogMGF (n : ℝ) ν_shift ν_shift + C_step := by
    refine privacyLogMGF_comp_le hn_pos fun s ↦ ?_
    have _ : IsProbabilityMeasure (pcsgdDPNoisyGradLaw c σ_DP D₀ shift g θ_t s) :=
      isProbabilityMeasure_fin_unif_sum _
    have _ : IsProbabilityMeasure (pcsgdDPNoisyGradLaw c σ_DP D₀' shift g θ_t s) :=
      isProbabilityMeasure_fin_unif_sum _
    have hproj_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        Optimization.metricProj X (θ_t - γ (t + 1) • y)) :=
      (Optimization.lipschitzWith_one_metricProj X).continuous.measurable.comp
        (measurable_const.sub (measurable_id.const_smul (γ (t + 1))))
    refine (privacyLogMGF_map_le (n : ℝ) hproj_meas).trans ?_
    dsimp only [C_step]
    rw [← hv_coe]
    rw [adjacentDatasets_iff] at hAdj; rcases hAdj with ⟨i₀, hEq⟩
    let u : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ clipVec c (g θ_t (D₀ j + shift j θ_t s))
    let u' : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ clipVec c (g θ_t (D₀' j + shift j θ_t s))
    have hnorm_u : ∀ j, ‖u j‖ ≤ c := fun _ ↦ norm_clipVec_le hc
    have hnorm_u' : ∀ j, ‖u' j‖ ≤ c := fun _ ↦ norm_clipVec_le hc
    have hq : 1 / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (Nat.one_le_cast.mpr hm) (by positivity)⟩
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hi₀ : i₀ = 0 := Fin.ext (by omega)
      subst hi₀
      have h1 : pcsgdDPNoisyGradLaw c σ_DP D₀ shift g θ_t s =
          ENNReal.ofReal (1 - 1 / ((1 : ℕ) : ℝ)) •
            (∑ _ : Unit, ENNReal.ofReal 1 •
              multivariateGaussian (u 0) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) +
          ENNReal.ofReal (1 / ((1 : ℕ) : ℝ)) •
            multivariateGaussian (u 0) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [pcsgdDPNoisyGradLaw_def, ← hv_coe]
        simp [u]
      have h2 : pcsgdDPNoisyGradLaw c σ_DP D₀' shift g θ_t s =
          ENNReal.ofReal (1 - 1 / ((1 : ℕ) : ℝ)) •
            (∑ _ : Unit, ENNReal.ofReal 1 •
              multivariateGaussian (u 0) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) +
          ENNReal.ofReal (1 / ((1 : ℕ) : ℝ)) •
            multivariateGaussian (u' 0) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [pcsgdDPNoisyGradLaw_def, ← hv_coe]
        simp [u']
      rw [h1, h2]
      exact privacyLogMGF_subsampled_multivariateGaussian_replacement_le
        (q := 1 / ((1 : ℕ) : ℝ)) (Δ := 2 * c) (g := fun _ : Unit ↦ u 0) hn hq hv
        (fun _ ↦ zero_le_one) (by simp)
        (fun _ ↦ ⟨by rw [sub_self, norm_zero]; linarith,
          (norm_sub_le (u' 0) (u 0)).trans (by linarith [hnorm_u' 0, hnorm_u 0])⟩) hΔ_v
    · have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2; linarith
      have hcard : Fintype.card {j : Fin m // j ≠ i₀} = m - 1 := by
        classical
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq i₀]
      have hw_sum : ∑ _ : {j : Fin m // j ≠ i₀}, (1 / ((m : ℝ) - 1)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
          Nat.cast_sub hm, Nat.cast_one, mul_one_div_cancel hm1_pos.ne']
      have h1 : pcsgdDPNoisyGradLaw c σ_DP D₀ shift g θ_t s =
          ENNReal.ofReal (1 - 1 / (m : ℝ)) •
            (∑ k : {j : Fin m // j ≠ i₀},
              ENNReal.ofReal (1 / ((m : ℝ) - 1)) •
                multivariateGaussian (u k.1) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) +
          ENNReal.ofReal (1 / (m : ℝ)) •
            multivariateGaussian (u i₀) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [pcsgdDPNoisyGradLaw_def, ← hv_coe]
        exact noisyGradLaw_decompose_gt_one hm2 u i₀
      have h2 : pcsgdDPNoisyGradLaw c σ_DP D₀' shift g θ_t s =
          ENNReal.ofReal (1 - 1 / (m : ℝ)) •
            (∑ k : {j : Fin m // j ≠ i₀},
              ENNReal.ofReal (1 / ((m : ℝ) - 1)) •
                multivariateGaussian (u k.1) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) +
          ENNReal.ofReal (1 / (m : ℝ)) •
            multivariateGaussian (u' i₀) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [pcsgdDPNoisyGradLaw_def, ← hv_coe]
        refine (noisyGradLaw_decompose_gt_one hm2 u' i₀).trans ?_
        congr 2; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [u, u']; rw [hEq k.1 k.2]
      rw [h1, h2]
      exact privacyLogMGF_subsampled_multivariateGaussian_replacement_le (Δ := 2 * c) hn hq hv
        (fun _ ↦ by positivity) hw_sum
        (fun k ↦ ⟨(norm_sub_le _ _).trans (by linarith [hnorm_u i₀, hnorm_u k.1]),
          (norm_sub_le _ _).trans (by linarith [hnorm_u' i₀, hnorm_u k.1])⟩) hΔ_v
  rw [privacyLogMGF_self, zero_add] at hcomp
  exact hcomp

/-- **Repaired Corollary 1 (`thm:dp`, lines 450–455 & Appendix E, lines 1394–1441)**: for
`1 ≤ m`, `1 ≤ T`, `0 < c`, `δ ∈ (0, 1)`, `0 < ε ≤ min (T / m ^ 2) (2 * Real.log (1 / δ))`, and
`35 * c * Real.sqrt (T * Real.log (1 / δ)) / (m * ε) ≤ σ_DP`, the `T`-step transcript mechanism
`pcsgdDPTranscriptMechanism` is `(ε, δ)`-differentially private. -/
theorem isDifferentiallyPrivate_pcsgdDPTranscriptMechanism (hm : 1 ≤ m)
    (X : Set (EuclideanSpace ℝ (Fin d))) (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₀] (ν_shift : Measure S) [IsProbabilityMeasure ν_shift]
    {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g))
    {c σ_DP ε δ : ℝ} (hc : 0 < c) {T : ℕ} (hT : 1 ≤ T) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hε_max : ε ≤ min ((T : ℝ) / (m : ℝ) ^ 2) (2 * Real.log (1 / δ)))
    (hσ : 35 * c * Real.sqrt ((T : ℝ) * Real.log (1 / δ)) / ((m : ℝ) * ε) ≤ σ_DP) (γ : ℕ → ℝ) :
    IsDifferentiallyPrivate
      (pcsgdDPTranscriptMechanism X μ₀ ν_shift hshift hg c σ_DP γ T) ε δ := by
  have _ : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
  have hσ_pos : 0 < σ_DP := (div_pos (mul_pos (by positivity)
    (Real.sqrt_pos.mpr (mul_pos hT_pos hlog_pos))) (mul_pos hm_pos hε)).trans_le hσ
  have hε_Tm : ε ≤ (T : ℝ) / (m : ℝ) ^ 2 := hε_max.trans (min_le_left _ _)
  have hε_log : ε ≤ 2 * Real.log (1 / δ) := hε_max.trans (min_le_right _ _)
  set L₀ : ℝ := 2 * Real.log (1 / δ) / ε
  have hL₀_pos : 0 < L₀ := zero_lt_one.trans_le ((one_le_div hε).mpr hε_log)
  set n : ℕ := Nat.ceil L₀
  have hn1 : 1 ≤ n := Nat.ceil_pos.mpr hL₀_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hL₀_le_n : L₀ ≤ (n : ℝ) := Nat.le_ceil L₀
  have h2n1_L₀ : 2 * (n : ℝ) + 1 ≤ 5 * L₀ := by
    linarith [Nat.ceil_lt_add_one hL₀_pos.le, (one_le_div hε).mpr hε_log]
  have h2n1_3n : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by
    linarith [(Nat.one_le_cast (α := ℝ)).mpr hn1]
  have hσ_sq : 1225 * c ^ 2 * (T : ℝ) * Real.log (1 / δ) / ((m : ℝ) ^ 2 * ε ^ 2) ≤ σ_DP ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hσ 2
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hT_pos.le hlog_pos.le)] at hsq
    exact (by ring : 1225 * c ^ 2 * (T : ℝ) * Real.log (1 / δ) / ((m : ℝ) ^ 2 * ε ^ 2) =
      35 ^ 2 * c ^ 2 * ((T : ℝ) * Real.log (1 / δ)) / ((m : ℝ) ^ 2 * ε ^ 2)).trans_le hsq
  have hΔ : (2 * (n : ℝ) + 1) * (2 * c) ^ 2 / σ_DP ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hσ_pos)]
    have hm2ε_le_T : (m : ℝ) ^ 2 * ε ≤ (T : ℝ) := by
      linarith [(le_div_iff₀ (sq_pos_of_pos hm_pos)).mp hε_Tm]
    have hnum_le : (2 * (n : ℝ) + 1) * (2 * c) ^ 2 ≤ 40 * c ^ 2 * Real.log (1 / δ) / ε := by
      have h5 : 5 * L₀ * (4 * c ^ 2) = 40 * c ^ 2 * Real.log (1 / δ) / ε := by
        dsimp only [L₀]; field_simp [hε.ne']; ring
      nlinarith [sq_nonneg c]
    have hden_ge : 1225 * c ^ 2 * Real.log (1 / δ) / ε ≤
        1225 * c ^ 2 * (T : ℝ) * Real.log (1 / δ) / ((m : ℝ) ^ 2 * ε ^ 2) := by
      rw [show 1225 * c ^ 2 * Real.log (1 / δ) / ε =
        1225 * c ^ 2 * ((m : ℝ) ^ 2 * ε) * Real.log (1 / δ) / ((m : ℝ) ^ 2 * ε ^ 2) by
          field_simp [hm_pos.ne', hε.ne']]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm2ε_le_T (by positivity)) hlog_pos.le) (by positivity)
    exact hnum_le.trans ((div_le_div_of_nonneg_right (by nlinarith [sq_pos_of_pos hc]) hε.le).trans
      (hden_ge.trans hσ_sq))
  set c_step : ℝ := 3 * (2 * (n : ℝ) + 1) ^ 2 * (1 / (m : ℝ)) ^ 2 * (2 * c) ^ 2 / σ_DP ^ 2
  set B : ℝ := (T : ℝ) * c_step
  have hB_nn : 0 ≤ B := mul_nonneg hT_pos.le (by positivity)
  have hB_le : B ≤ (1 / 2) * (n : ℝ) * ε := by
    have hB_eq : B = 12 * c ^ 2 * (T : ℝ) * (2 * (n : ℝ) + 1) ^ 2 / ((m : ℝ) ^ 2 * σ_DP ^ 2) := by
      dsimp only [B, c_step]; field_simp [hm_pos.ne', hσ_pos.ne']; ring
    rw [hB_eq, div_le_iff₀ (mul_pos (sq_pos_of_pos hm_pos) (sq_pos_of_pos hσ_pos))]
    have hsq_2n1 : (2 * (n : ℝ) + 1) ^ 2 ≤ 30 * (n : ℝ) * Real.log (1 / δ) / ε := by
      have hmul := mul_le_mul h2n1_3n h2n1_L₀ (by positivity) (by positivity)
      exact (by ring : (2 * (n : ℝ) + 1) ^ 2 = (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1)).trans_le
        (hmul.trans_eq (by dsimp only [L₀]; ring))
    have hlhs_le : 12 * c ^ 2 * (T : ℝ) * (2 * (n : ℝ) + 1) ^ 2 ≤
        360 * c ^ 2 * (T : ℝ) * Real.log (1 / δ) * (n : ℝ) / ε :=
      (mul_le_mul_of_nonneg_left hsq_2n1 (by positivity)).trans_eq (by ring)
    have hrhs_ge : (1225 / 2) * c ^ 2 * (T : ℝ) * Real.log (1 / δ) * (n : ℝ) / ε ≤
        (1 / 2) * (n : ℝ) * ε * ((m : ℝ) ^ 2 * σ_DP ^ 2) :=
      (by field_simp [hm_pos.ne', hε.ne'] :
        (1225 / 2) * c ^ 2 * (T : ℝ) * Real.log (1 / δ) * (n : ℝ) / ε =
        ((1 / 2) * (n : ℝ) * ε * (m : ℝ) ^ 2) *
          (1225 * c ^ 2 * (T : ℝ) * Real.log (1 / δ) / ((m : ℝ) ^ 2 * ε ^ 2))).trans_le
        ((mul_le_mul_of_nonneg_left hσ_sq (by positivity)).trans_eq (by ring))
    exact hlhs_le.trans ((div_le_div_of_nonneg_right
      (by nlinarith [mul_pos (mul_pos (sq_pos_of_pos hc) hT_pos) (mul_pos hlog_pos hn_pos)])
      hε.le).trans hrhs_ge)
  have hδ_conv : Real.exp (B - (n : ℝ) * ε) ≤ δ := by
    have hnε_ge : 2 * Real.log (1 / δ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hL₀_le_n
    exact (Real.exp_le_exp.mpr (by rw [one_div, Real.log_inv] at hnε_ge; linarith)).trans_eq
      (Real.exp_log hδ.1)
  have htraj : ∀ {D₁ D₂ : Fin m → Z}, AdjacentDatasets D₁ D₂ →
      privacyLogMGF (n : ℝ)
        (pcsgdDPTranscriptMechanism X μ₀ ν_shift hshift hg c σ_DP γ T D₁)
        (pcsgdDPTranscriptMechanism X μ₀ ν_shift hshift hg c σ_DP γ T D₂) ≤
          ENNReal.ofReal B := fun hAdj ↦
    (privacyLogMGF_iterCompProd_le μ₀ hn_pos T fun t _ hist ↦
      privacyLogMGF_pcsgdDPTransitionKernel_le hm X ν_shift hshift hg hc.le hσ_pos γ hAdj hn1 hΔ
        t hist).trans_eq
      (by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T)])
  rw [isDifferentiallyPrivate_iff]
  intro D₀ D₀' hAdj
  exact isApproxIndistinguishable_of_privacyLogMGF_le hn_pos hB_nn (htraj hAdj) (htraj hAdj.symm)
    hδ_conv

/-- **Final-iterate Corollary 1**: under the hypotheses of
`isDifferentiallyPrivate_pcsgdDPTranscriptMechanism`, the final iterate `pcsgdDPFinalMechanism` is
`(ε, δ)`-differentially private. -/
theorem isDifferentiallyPrivate_pcsgdDPFinalMechanism (hm : 1 ≤ m)
    (X : Set (EuclideanSpace ℝ (Fin d))) (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ₀] (ν_shift : Measure S) [IsProbabilityMeasure ν_shift]
    {shift : Fin m → EuclideanSpace ℝ (Fin d) → S → Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hshift : ∀ i, Measurable (Function.uncurry (shift i))) (hg : Measurable (Function.uncurry g))
    {c σ_DP ε δ : ℝ} (hc : 0 < c) {T : ℕ} (hT : 1 ≤ T) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hε_max : ε ≤ min ((T : ℝ) / (m : ℝ) ^ 2) (2 * Real.log (1 / δ)))
    (hσ : 35 * c * Real.sqrt ((T : ℝ) * Real.log (1 / δ)) / ((m : ℝ) * ε) ≤ σ_DP) (γ : ℕ → ℝ) :
    IsDifferentiallyPrivate
      (pcsgdDPFinalMechanism X μ₀ ν_shift hshift hg c σ_DP γ T) ε δ :=
  (isDifferentiallyPrivate_pcsgdDPTranscriptMechanism hm X μ₀ ν_shift hshift hg hc hT hδ hε hε_max
    hσ γ).map (measurable_transcriptLastIter T)

end RepairedCorollary1

end Papers.arxiv_2404_10995
