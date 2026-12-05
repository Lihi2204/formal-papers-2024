module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lubicz, Maciej Skorski, "Quantifying
   Jitter Transfer for Differential Measurement: Enhancing Security of Oscillator-Based TRNGs",
   arXiv:2410.08259 (v1), https://arxiv.org/abs/2410.08259. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Distributions.InverseGaussian.Transforms
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Inverse Gaussian Hitting Law and Post-Stopping Strong Markov Property

Inverse Gaussian first-passage law for positively drifted Brownian motion and the strong Markov
post-stopping Brownian increment laws used by `RisingEdgesAndPhases.lean`, proved under standard
Lean axioms from `FirstPassage` and `StoppingApproximation`:
* `hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure`: for `0 < μ` and `0 < a`, the
  finite-part hitting time `(levelPassageTime (driftedBrownian μ 1 W) a ω).untopD 0` has law
  `inverseGaussianMeasure (a / μ) (a ^ 2)`.
* `measurable_postStopping`, `isPreBrownianReal_postStopping`, `isBrownianReal_postStopping`, and
  `indep_postStopping_stoppedMeasurableSpace`: measurability, Brownian distribution, and full
  independence from the stopped $\sigma$-algebra `hτ.measurableSpace` for the post-stopping
  increment process `fun t ω ↦ W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_08259

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Section 1: Inverse Gaussian First-Passage Law -/

private lemma hasLaw_of_laplace_nnreal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : Ω → ℝ≥0} [IsProbabilityMeasure P] (hY : Measurable Y)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, 0 ≤ x)
    (hlap : ∀ lam : ℝ, 0 ≤ lam → ∫ ω, exp (-lam * (Y ω : ℝ)) ∂P = mgf id ν (-lam)) :
    HasLaw (fun ω ↦ (Y ω : ℝ)) ν P := by
  let ν₀ : Measure ℝ≥0 := ν.map Real.toNNReal
  have hmap_ν₀ : ν₀.map (fun x : ℝ≥0 ↦ (x : ℝ)) = ν := by
    dsimp [ν₀]
    rw [Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hsupp] with x hx
    simp [hx]
  have heq_nnreal : P.map Y = ν₀ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun lam hlam ↦ ?_
    rw [integral_map hY.aemeasurable (by fun_prop), hlap lam hlam, ← hmap_ν₀, mgf,
      integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop)]
    simp [id_eq]
  refine ⟨(NNReal.continuous_coe.measurable.comp hY).aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ (Y ω : ℝ)) = (fun x : ℝ≥0 ↦ (x : ℝ)) ∘ Y := rfl
  rw [hcomp, ← Measure.map_map NNReal.continuous_coe.measurable hY, heq_nnreal, hmap_ν₀]

/-- **Inverse Gaussian first-passage law for positively drifted Brownian motion**: for `0 < μ` and
`0 < a`, the finite-part evaluation of `levelPassageTime (driftedBrownian μ 1 W) a` has law
`inverseGaussianMeasure (a / μ) (a ^ 2)`. -/
theorem hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {μ : ℝ} (hμ : 0 < μ) {a : ℝ} (ha : 0 < a) :
    HasLaw
      (fun ω ↦ (((levelPassageTime (driftedBrownian μ 1 W) a ω).untopD 0 : ℝ≥0) : ℝ))
      (TauCeti.Probability.inverseGaussianMeasure (a / μ) (a ^ 2)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmean_pos : 0 < a / μ := div_pos ha hμ
  have hshape_pos : 0 < a ^ 2 := pow_pos ha 2
  let _ := isProbabilityMeasure_inverseGaussianMeasure hmean_pos hshape_pos
  let τ := levelPassageTime (driftedBrownian μ 1 W) a
  have hτ_meas : Measurable τ :=
    measurable_levelPassageTime (fun t ↦ measurable_driftedBrownian μ 1
      (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) t)
      (fun ω ↦ continuous_driftedBrownian μ 1 (hcont ω)) a
  have hae_fin : ∀ᵐ ω ∂P, τ ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr
      (hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 hμ.le ha)
  refine hasLaw_of_laplace_nnreal (Y := fun ω ↦ (τ ω).untopD 0) (hτ_meas.untopD 0)
    ((ae_pos_inverseGaussianMeasure (a / μ) (a ^ 2)).mono fun _ hx ↦ hx.le) fun lam hlam ↦ ?_
  have hlap := hW.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
    hcont h0 μ ha hlam
  have hcongr : (fun ω ↦ exp (-lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ))) =ᵐ[P]
      {ω' | τ ω' < ⊤}.indicator (fun ω' ↦ exp (-lam * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) :=
    hae_fin.mono fun ω (hω : _ ∈ {ω' | _ < ⊤}) ↦ (indicator_of_mem hω _).symm
  have ht_le : -lam ≤ a ^ 2 / (2 * (a / μ) ^ 2) := (neg_nonpos.mpr hlam).trans (by positivity)
  rw [integral_congr_ae hcongr, hlap,
    mgf_id_inverseGaussianMeasure hmean_pos hshape_pos ht_le]
  congr 1
  have hrad_eq : 1 - 2 * (a / μ) ^ 2 * (-lam) / a ^ 2 = (μ ^ 2 + 2 * lam) / μ ^ 2 := by
    field_simp [ha.ne', hμ.ne']; ring
  rw [hrad_eq, sqrt_div (by positivity), sqrt_sq hμ.le]
  field_simp [ha.ne', hμ.ne']

/-! ### Section 2: Dyadic Stopping Approximation and Measurability -/

/-- Post-stopping shifted process `W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω`. -/
@[expose] def shiftedBrownian {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω

theorem shiftedBrownian_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    shiftedBrownian W τ = fun t ω ↦ W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω := rfl

theorem shiftedBrownian_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) :
    shiftedBrownian W τ t ω = W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω := rfl

theorem shiftedBrownian_zero {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    shiftedBrownian W τ 0 ω = 0 := by
  simp [shiftedBrownian]

private def postStopping {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω

private lemma postStopping_zero {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    postStopping W τ 0 ω = 0 := by
  simp [postStopping]

private def dyadPoint (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

private lemma dyadPoint_strictMono (n : ℕ) : StrictMono (dyadPoint n) := by
  intro a b hab
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

private lemma dyadPoint_mono (n : ℕ) : Monotone (dyadPoint n) :=
  (dyadPoint_strictMono n).monotone

private lemma dyadicCeilTime_mem_range_of_ne_top (n : ℕ) {u : WithTop ℝ≥0} (hu : u ≠ ⊤) :
    ∃ k : ℕ, dyadicCeilTime n u = (dyadPoint n k : WithTop ℝ≥0) := by
  cases u with
  | top => exact absurd rfl hu
  | coe r => exact ⟨⌈r * 2 ^ n⌉₊, dyadicCeilTime_coe n r⟩

private lemma dyadicCeilTime_untopD_tendsto (u : WithTop ℝ≥0) :
    Tendsto (fun n ↦ (dyadicCeilTime n u).untopD 0) atTop (𝓝 (u.untopD 0)) := by
  cases u with
  | top => simp
  | coe r =>
    have htend := tendsto_dyadicCeilTime (r : WithTop ℝ≥0)
    have hcont : ContinuousAt (WithTop.untopD 0) (r : WithTop ℝ≥0) := by
      have heq : (WithTop.untopD (0 : ℝ≥0)) =ᶠ[𝓝 (r : WithTop ℝ≥0)] WithTop.untopA := by
        filter_upwards [isOpen_ne.mem_nhds (WithTop.coe_ne_top (a := r))] with x hx
        cases x with
        | top => exact absurd rfl hx
        | coe _ => rfl
      exact (WithTop.tendsto_untopA (WithTop.coe_ne_top (a := r))).congr' heq.symm
    exact hcont.tendsto.comp htend

private lemma tendsto_eval_dyadicCeil {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : Continuous (W · ω)) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    Tendsto (fun n ↦ W (t + (dyadicCeilTime n (τ ω)).untopD 0) ω) atTop
      (𝓝 (W (t + (τ ω).untopD 0) ω)) :=
  (hω.tendsto _).comp (tendsto_const_nhds.add (dyadicCeilTime_untopD_tendsto (τ ω)))

private lemma dyadicCell_eq_zero {Ω : Type*} {τ : Ω → WithTop ℝ≥0} (n : ℕ) :
    {ω | dyadicCeilTime n (τ ω) = (dyadPoint n 0 : WithTop ℝ≥0)} =
      {ω | dyadicCeilTime n (τ ω) ≤ (dyadPoint n 0 : WithTop ℝ≥0)} := by
  ext ω; simp [dyadPoint]

private lemma dyadicCell_eq_diff {Ω : Type*} {τ : Ω → WithTop ℝ≥0} (n k : ℕ) :
    {ω | dyadicCeilTime n (τ ω) = (dyadPoint n (k + 1) : WithTop ℝ≥0)} =
      {ω | dyadicCeilTime n (τ ω) ≤ (dyadPoint n (k + 1) : WithTop ℝ≥0)} \
        {ω | dyadicCeilTime n (τ ω) ≤ (dyadPoint n k : WithTop ℝ≥0)} := by
  ext ω
  simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]
  constructor
  · intro h
    rw [h]
    exact ⟨le_rfl, WithTop.coe_lt_coe.mpr (dyadPoint_strictMono n (Nat.lt_succ_self k))⟩
  · rintro ⟨hle, hgt⟩
    have hne : τ ω ≠ ⊤ := fun htop ↦ by
      rw [htop, dyadicCeilTime_top] at hle
      exact WithTop.not_top_le_coe _ hle
    obtain ⟨j, hj⟩ := dyadicCeilTime_mem_range_of_ne_top n hne
    rw [hj] at hle hgt ⊢
    have hj1 : j ≤ k + 1 := (dyadPoint_strictMono n).le_iff_le.mp (WithTop.coe_le_coe.mp hle)
    have hj0 : k < j := (dyadPoint_strictMono n).lt_iff_lt.mp (WithTop.coe_lt_coe.mp hgt)
    have hjk : j = k + 1 := by omega
    rw [hjk]

private lemma measurableSet_inter_dyadicCell {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (n k : ℕ) :
    MeasurableSet[ℱ (dyadPoint n k)]
      (A ∩ {ω | dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0)}) := by
  have hτn : IsStoppingTime ℱ (fun ω ↦ dyadicCeilTime n (τ ω)) := hτ.dyadicCeilTime n
  have hA' : MeasurableSet[hτn.measurableSpace] A :=
    hτ.measurableSpace_mono hτn (fun ω ↦ le_dyadicCeilTime n (τ ω)) A hA
  cases k with
  | zero =>
    rw [dyadicCell_eq_zero]
    exact hA'.2 (dyadPoint n 0)
  | succ k =>
    rw [dyadicCell_eq_diff, inter_sdiff_distrib_left]
    exact (hA'.2 (dyadPoint n (k + 1))).diff
      (ℱ.mono (dyadPoint_mono n (Nat.le_succ k)) _ (hA'.2 (dyadPoint n k)))

private lemma measurable_of_countable_disjoint_cover {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {E : ℕ → Set Ω} (hE_meas : ∀ k, MeasurableSet (E k))
    (g : ℕ → Ω → α) (hg : ∀ k, Measurable (g k))
    (g₀ : Ω → α) (hg₀ : Measurable g₀)
    (f : Ω → α) (hf_mem : ∀ k ω, ω ∈ E k → f ω = g k ω)
    (hf_compl : ∀ ω, ω ∉ ⋃ k, E k → f ω = g₀ ω) :
    Measurable f := by
  intro s hs
  have hEq : f ⁻¹' s = ((⋃ k, E k)ᶜ ∩ g₀ ⁻¹' s) ∪ ⋃ k, (E k ∩ g k ⁻¹' s) := by
    ext ω
    by_cases hmem : ω ∈ ⋃ k, E k
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hmem, not_true_eq_false,
        false_and, false_or, mem_iUnion]
      exact ⟨fun hfs ↦ ⟨k, hk, by rwa [← hf_mem k ω hk]⟩, fun ⟨j, hj, hgj⟩ ↦ by rwa [hf_mem j ω hj]⟩
    · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hmem, not_false_eq_true,
        true_and, mem_iUnion]
      have hnone : ¬ ∃ j, ω ∈ E j ∧ g j ω ∈ s :=
        fun ⟨j, hj, _⟩ ↦ hmem (mem_iUnion.mpr ⟨j, hj⟩)
      simp only [hnone, or_false, hf_compl ω hmem]
  rw [hEq]
  exact ((MeasurableSet.iUnion hE_meas).compl.inter (hg₀ hs)).union
    (MeasurableSet.iUnion fun k ↦ (hE_meas k).inter (hg k hs))

private lemma measurable_eval_dyadicCeil {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_meas : ∀ s, Measurable (W s)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (n : ℕ) (t : ℝ≥0) :
    Measurable (fun ω ↦ W (t + (dyadicCeilTime n (τ ω)).untopD 0) ω) := by
  let E : ℕ → Set Ω := fun k ↦ {ω | dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0)}
  have hE_meas (k : ℕ) : MeasurableSet (E k) := by
    have h := measurableSet_inter_dyadicCell hτ MeasurableSet.univ n k
    simpa only [univ_inter] using ℱ.le (dyadPoint n k) _ h
  refine measurable_of_countable_disjoint_cover hE_meas
    (fun k ω ↦ W (t + dyadPoint n k) ω) (fun k ↦ hW_meas (t + dyadPoint n k))
    (fun ω ↦ W t ω) (hW_meas t) _ (fun k ω hk ↦ ?_) (fun ω hnot ↦ ?_)
  · have hEq : dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0) := hk
    rw [hEq]; rfl
  · have htop : τ ω = ⊤ := by
      by_contra hne
      obtain ⟨k, hk⟩ := dyadicCeilTime_mem_range_of_ne_top n hne
      exact hnot (mem_iUnion.mpr ⟨k, hk⟩)
    simp [htop]

/-- If `W` has measurable coordinates and everywhere-continuous sample paths, and `τ` is an
`ℱ`-stopping time, then `ω ↦ W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω` is measurable
for every `t : ℝ≥0`. -/
theorem measurable_postStopping {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_meas : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    Measurable (fun ω ↦ W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n ω ↦ W (t + (dyadicCeilTime n (τ ω)).untopD 0) ω -
      W ((dyadicCeilTime n (τ ω)).untopD 0) ω)
    (fun n ↦ (measurable_eval_dyadicCeil hW_meas hτ n t).sub
      (by simpa only [zero_add] using measurable_eval_dyadicCeil hW_meas hτ n 0)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact (tendsto_eval_dyadicCeil (hcont ω) τ t).sub
    (by simpa only [zero_add] using tendsto_eval_dyadicCeil (hcont ω) τ 0)

/-! ### Section 3: Strong Markov Factorization, Brownian Law, and Independence -/

private lemma measure_inter_shifted_increments_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (u : ℝ≥0) :
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), Monotone t →
      ∀ (C : Set Ω), MeasurableSet[ℱ u] C →
      ∀ (s : Fin m → Set ℝ), (∀ i, MeasurableSet (s i)) →
        P (C ∩ ⋂ i : Fin m, {ω | W (t i.succ + u) ω - W (t i.castSucc + u) ω ∈ s i}) =
          P C * ∏ i : Fin m, gaussianReal 0 (t i.succ - t i.castSucc) (s i)
  | 0, _, _, C, _, _, _ => by simp
  | m + 1, t, ht, C, hC, s, hs => by
    let t' : Fin (m + 1) → ℝ≥0 := fun j ↦ t j.castSucc
    have ht' : Monotone t' := fun j k hjk ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hjk)
    let s' : Fin m → Set ℝ := fun i ↦ s i.castSucc
    have hs' : ∀ i, MeasurableSet (s' i) := fun i ↦ hs i.castSucc
    let D : Set Ω :=
      C ∩ ⋂ i : Fin m, {ω | W (t' i.succ + u) ω - W (t' i.castSucc + u) ω ∈ s' i}
    let lastEv : Set Ω :=
      {ω | W (t (Fin.last m).succ + u) ω - W (t (Fin.last m).castSucc + u) ω ∈ s (Fin.last m)}
    have hsplit :
        C ∩ ⋂ i : Fin (m + 1), {ω | W (t i.succ + u) ω - W (t i.castSucc + u) ω ∈ s i} =
          D ∩ lastEv := by
      ext ω
      simp only [D, lastEv, mem_inter_iff, mem_iInter, mem_ofPred_eq, t', s',
        Fin.forall_fin_succ']
      tauto
    have hD_meas : MeasurableSet[ℱ (t (Fin.last m).castSucc + u)] D := by
      refine (ℱ.mono le_add_self _ hC).inter (MeasurableSet.iInter fun i ↦ ?_)
      have h1 : t' i.succ + u ≤ t (Fin.last m).castSucc + u :=
        add_le_add (ht (Fin.le_def.mpr (Nat.succ_le_of_lt i.isLt))) le_rfl
      have h2 : t' i.castSucc + u ≤ t (Fin.last m).castSucc + u :=
        add_le_add (ht (Fin.le_def.mpr i.isLt.le)) le_rfl
      have hm1 : Measurable[ℱ (t (Fin.last m).castSucc + u)] (W (t' i.succ + u)) :=
        (hW.adapted _).mono (ℱ.mono h1) le_rfl
      have hm2 : Measurable[ℱ (t (Fin.last m).castSucc + u)] (W (t' i.castSucc + u)) :=
        (hW.adapted _).mono (ℱ.mono h2) le_rfl
      exact (hm1.sub hm2) (hs' i)
    have hle_last : t (Fin.last m).castSucc + u ≤ t (Fin.last m).succ + u :=
      add_le_add (ht (Fin.castSucc_le_succ _)) le_rfl
    have hind : Indep (.comap (W (t (Fin.last m).succ + u) -
        W (t (Fin.last m).castSucc + u)) inferInstance)
        (ℱ (t (Fin.last m).castSucc + u)) P :=
      hW.indep_sub hle_last
    have hlast_meas : MeasurableSet[.comap (W (t (Fin.last m).succ + u) -
        W (t (Fin.last m).castSucc + u)) inferInstance] lastEv :=
      ⟨s (Fin.last m), hs (Fin.last m), rfl⟩
    have hfactor : P (D ∩ lastEv) = P D * P lastEv := by
      rw [Indep_iff] at hind
      rw [inter_comm, hind lastEv D hlast_meas hD_meas, mul_comm]
    have hlaw_last : P lastEv = gaussianReal 0 (t (Fin.last m).succ - t (Fin.last m).castSucc)
        (s (Fin.last m)) := by
      have hsub : (t (Fin.last m).succ + u) - (t (Fin.last m).castSucc + u) =
          t (Fin.last m).succ - t (Fin.last m).castSucc := add_tsub_add_eq_tsub_right _ _ _
      have hlaw := hW.toIsPreBrownianReal.hasLaw_sub_of_le hle_last
      rw [hsub] at hlaw
      exact hlaw.measure_eq (hs (Fin.last m))
    have hPD := measure_inter_shifted_increments_det hW u m t' ht' C hC s' hs'
    rw [hsplit, hfactor, hPD, hlaw_last, Fin.prod_univ_castSucc, mul_assoc]
    rfl

private lemma map_restrict_shifted_increments_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (u : ℝ≥0) {m : ℕ} (t : Fin (m + 1) → ℝ≥0)
    (ht : Monotone t) {C : Set Ω} (hC : MeasurableSet[ℱ u] C) :
    (P.restrict C).map
        (fun ω (i : Fin m) ↦ W (t i.succ + u) ω - W (t i.castSucc + u) ω) =
      P C • Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Δ : Ω → Fin m → ℝ := fun ω i ↦ W (t i.succ + u) ω - W (t i.castSucc + u) ω
  have hΔ_meas : Measurable Δ :=
    measurable_pi_iff.mpr fun i ↦
      ((hW.adapted _).mono (ℱ.le _) le_rfl).sub ((hW.adapted _).mono (ℱ.le _) le_rfl)
  let γ : Fin m → Measure ℝ := fun i ↦ gaussianReal 0 (t i.succ - t i.castSucc)
  by_cases hPC : P C = 0
  · have hzero : P.restrict C = 0 := Measure.restrict_eq_zero.mpr hPC
    simp [hzero, hPC]
  · have hPC_top : P C ≠ ⊤ := measure_ne_top P C
    have hprob : IsProbabilityMeasure ((P C)⁻¹ • (P.restrict C)) :=
      ⟨by simp [ENNReal.inv_mul_cancel hPC hPC_top]⟩
    have hpi : ((P C)⁻¹ • (P.restrict C)).map Δ = Measure.pi γ := by
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hΔ_meas (MeasurableSet.univ_pi hs), smul_apply,
        Measure.restrict_apply (hΔ_meas (MeasurableSet.univ_pi hs)), smul_eq_mul, inter_comm]
      have hpre : Δ ⁻¹' Set.univ.pi s =
          ⋂ i : Fin m, {ω | W (t i.succ + u) ω - W (t i.castSucc + u) ω ∈ s i} := by
        ext ω; simp [Δ]
      rw [hpre, measure_inter_shifted_increments_det hW u m t ht C hC s hs, ← mul_assoc,
        ENNReal.inv_mul_cancel hPC hPC_top, one_mul]
    refine Measure.ext fun S hS ↦ ?_
    have hS_eq := congrArg (fun ν : Measure (Fin m → ℝ) ↦ ν S) hpi
    rw [Measure.map_apply hΔ_meas hS, smul_apply, smul_eq_mul] at hS_eq
    rw [Measure.map_apply hΔ_meas hS, smul_apply, smul_eq_mul, ← hS_eq, ← mul_assoc,
      ENNReal.mul_inv_cancel hPC hPC_top, one_mul]

private lemma tendsto_postStopping_increments_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (τ : Ω → WithTop ℝ≥0) {m : ℕ} (t : Fin (m + 1) → ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n (i : Fin m) ↦
        W (t i.succ + (dyadicCeilTime n (τ ω)).untopD 0) ω -
          W (t i.castSucc + (dyadicCeilTime n (τ ω)).untopD 0) ω)
      atTop (𝓝 (fun i : Fin m ↦ postStopping W τ (t i.succ) ω -
        postStopping W τ (t i.castSucc) ω)) := by
  filter_upwards [hcont] with ω hω
  rw [tendsto_pi_nhds]
  intro i
  have h1 := tendsto_eval_dyadicCeil hω τ (t i.succ)
  have h2 := tendsto_eval_dyadicCeil hω τ (t i.castSucc)
  have hsub : W (t i.succ + (τ ω).untopD 0) ω - W (t i.castSucc + (τ ω).untopD 0) ω =
      postStopping W τ (t i.succ) ω - postStopping W τ (t i.castSucc) ω := by
    simp only [postStopping]; ring
  simpa only [hsub] using h1.sub h2

private lemma map_restrict_postStopping_increments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map
        (fun ω (i : Fin m) ↦ postStopping W τ (t i.succ) ω -
          postStopping W τ (t i.castSucc) ω) =
      P A • Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let γ : Measure (Fin m → ℝ) :=
    Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc))
  let Δn : ℕ → Ω → Fin m → ℝ := fun n ω i ↦
    W (t i.succ + (dyadicCeilTime n (τ ω)).untopD 0) ω -
      W (t i.castSucc + (dyadicCeilTime n (τ ω)).untopD 0) ω
  let Δ : Ω → Fin m → ℝ := fun ω i ↦
    postStopping W τ (t i.succ) ω - postStopping W τ (t i.castSucc) ω
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hΔn_meas (n : ℕ) : Measurable (Δn n) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_eval_dyadicCeil hW_meas hτ n (t i.succ)).sub
        (measurable_eval_dyadicCeil hW_meas hτ n (t i.castSucc))
  have hΔ_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Δn n ω) atTop (𝓝 (Δ ω)) :=
    tendsto_postStopping_increments_ae hcont τ t
  have hΔ_aemeas : AEMeasurable Δ P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hΔn_meas n).aemeasurable) hΔ_tend
  have hΔ_aemeas_A : AEMeasurable Δ (P.restrict A) := hΔ_aemeas.restrict
  have hint_eq (g : (Fin m → ℝ) →ᵇ ℝ) :
      ∫ x, g x ∂((P.restrict A).map Δ) = ∫ x, g x ∂(P A • γ) := by
    have hg_step (n : ℕ) : ∫ ω in A, g (Δn n ω) ∂P = P.real A * ∫ x, g x ∂γ := by
      let E : ℕ → Set Ω := fun k ↦ {ω | dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0)}
      have hE_disj : Pairwise (Function.onFun Disjoint E) := fun j k hjk ↦ by
        rw [Function.onFun, Set.disjoint_left]
        intro ω hωj hωk
        exact hjk ((dyadPoint_strictMono n).injective (WithTop.coe_injective (hωj.symm.trans hωk)))
      have hAE_filt (k : ℕ) : MeasurableSet[ℱ (dyadPoint n k)] (A ∩ E k) :=
        measurableSet_inter_dyadicCell hτ hA n k
      have hAE_meas (k : ℕ) : MeasurableSet (A ∩ E k) := ℱ.le (dyadPoint n k) _ (hAE_filt k)
      have hAE_disj : Pairwise (Function.onFun Disjoint fun k ↦ A ∩ E k) :=
        fun j k hjk ↦ (hE_disj hjk).mono inter_subset_right inter_subset_right
      have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ k, E k := by
        filter_upwards [hτ_fin] with ω hω
        obtain ⟨k, hk⟩ := dyadicCeilTime_mem_range_of_ne_top n hω
        exact mem_iUnion.mpr ⟨k, hk⟩
      have hA_ae : (A : Set Ω) =ᵐ[P] ⋃ k, (A ∩ E k) := by
        rw [← inter_iUnion]
        filter_upwards [hcover] with ω hω
        exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
      have hg_int : Integrable (fun ω ↦ g (Δn n ω)) P :=
        Integrable.of_bound (g.continuous.measurable.comp (hΔn_meas n)).aestronglyMeasurable ‖g‖
          (Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _)
      have hterm (k : ℕ) : ∫ ω in A ∩ E k, g (Δn n ω) ∂P = P.real (A ∩ E k) * ∫ x, g x ∂γ := by
        have hcongr : EqOn (fun ω ↦ g (Δn n ω))
            (fun ω ↦ g (fun i ↦ W (t i.succ + dyadPoint n k) ω -
              W (t i.castSucc + dyadPoint n k) ω)) (A ∩ E k) := fun ω hω ↦ by
          have hk : dyadicCeilTime n (τ ω) = (dyadPoint n k : WithTop ℝ≥0) := hω.2
          exact congrArg g (funext fun i ↦ by dsimp only [Δn]; rw [hk]; rfl)
        rw [setIntegral_congr_fun (hAE_meas k) hcongr]
        have hmap := map_restrict_shifted_increments_det hW (dyadPoint n k) t ht (hAE_filt k)
        have hmeas_k : Measurable (fun ω (i : Fin m) ↦
            W (t i.succ + dyadPoint n k) ω - W (t i.castSucc + dyadPoint n k) ω) :=
          measurable_pi_iff.mpr fun i ↦ (hW_meas _).sub (hW_meas _)
        rw [← integral_map hmeas_k.aemeasurable g.continuous.aestronglyMeasurable, hmap,
          integral_smul_measure]
        simp [Measure.real, smul_eq_mul, γ]
      rw [setIntegral_congr_set hA_ae, integral_iUnion hAE_meas hAE_disj hg_int.integrableOn]
      simp_rw [hterm, tsum_mul_right]
      congr 1
      have hsum_P : ∑' k, P (A ∩ E k) = P A := by
        rw [← measure_iUnion hAE_disj hAE_meas, measure_congr hA_ae]
      simp only [Measure.real]
      rw [← hsum_P]
      exact (ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top P _).symm
    have hlim : Tendsto (fun n ↦ ∫ ω in A, g (Δn n ω) ∂P) atTop (𝓝 (∫ ω in A, g (Δ ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
        (fun n ↦ (g.continuous.measurable.comp (hΔn_meas n)).aestronglyMeasurable)
        (integrable_const ‖g‖) (fun n ↦ Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _) ?_
      filter_upwards [ae_restrict_of_ae hΔ_tend] with ω hω
      exact (g.continuous.tendsto _).comp hω
    have hlim_const : Tendsto (fun n ↦ ∫ ω in A, g (Δn n ω) ∂P) atTop
        (𝓝 (P.real A * ∫ x, g x ∂γ)) := by
      simp_rw [hg_step]; exact tendsto_const_nhds
    have hEq_A : ∫ ω in A, g (Δ ω) ∂P = P.real A * ∫ x, g x ∂γ :=
      tendsto_nhds_unique hlim hlim_const
    rw [integral_map hΔ_aemeas_A g.continuous.aestronglyMeasurable, hEq_A, integral_smul_measure]
    simp [Measure.real, smul_eq_mul]
  have _ : IsFiniteMeasure ((P.restrict A).map Δ) :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable hΔ_aemeas_A MeasurableSet.univ]
      exact measure_lt_top _ _⟩
  have _ : IsFiniteMeasure (P A • γ) := ⟨by simp⟩
  exact MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure hint_eq

private lemma hasLaw_postStopping_increments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (fun ω (i : Fin m) ↦ postStopping W τ (t i.succ) ω -
        postStopping W τ (t i.castSucc) ω)
      (Measure.pi (fun i : Fin m ↦ gaussianReal 0 (t i.succ - t i.castSucc))) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hΔ_aemeas : AEMeasurable (fun ω (i : Fin m) ↦ postStopping W τ (t i.succ) ω -
      postStopping W τ (t i.castSucc) ω) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n ↦ (measurable_pi_iff.mpr fun (i : Fin m) ↦
        (measurable_eval_dyadicCeil hW_meas hτ n (t i.succ)).sub
          (measurable_eval_dyadicCeil hW_meas hτ n (t i.castSucc))).aemeasurable)
      (tendsto_postStopping_increments_ae hcont τ t)
  refine ⟨hΔ_aemeas, ?_⟩
  have h := map_restrict_postStopping_increments hW hcont hτ hτ_fin t ht MeasurableSet.univ
  simpa only [Measure.restrict_univ, measure_univ, one_smul] using h

/-- **Strong Markov pre-Brownian property**: for a filtered pre-Brownian motion `W` with a.s.
continuous paths and an a.s. finite `ℱ`-stopping time `τ`, the post-`τ` increment process
`fun t ω ↦ W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω` is a pre-Brownian motion under `P`. -/
theorem isPreBrownianReal_postStopping {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsPreBrownianReal (fun t ω ↦ W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  change IsPreBrownianReal (postStopping W τ) P
  refine HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun u ↦ ?_) (fun n t ht ↦ ?_)
  · let t2 : Fin 2 → ℝ≥0 := ![0, u]
    have ht2 : Monotone t2 := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [t2]
    have hlaw := hasLaw_postStopping_increments hW hcont hτ hτ_fin t2 ht2
    have hproj : HasLaw (fun ω ↦ postStopping W τ (t2 (0 : Fin 1).succ) ω -
        postStopping W τ (t2 (0 : Fin 1).castSucc) ω)
        (gaussianReal 0 (t2 (0 : Fin 1).succ - t2 (0 : Fin 1).castSucc)) P := by
      have hmp := measurePreserving_eval
        (fun i : Fin 1 ↦ gaussianReal 0 (t2 i.succ - t2 i.castSucc)) (0 : Fin 1)
      refine ⟨(measurable_pi_apply (0 : Fin 1)).comp_aemeasurable hlaw.aemeasurable, ?_⟩
      have h1 := hmp.map_eq
      rw [← hlaw.map_eq,
        AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
          hlaw.aemeasurable] at h1
      exact h1
    simp only [t2, Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, postStopping_zero, sub_zero, tsub_zero] at hproj
    exact hproj
  · have hlaw := hasLaw_postStopping_increments hW hcont hτ hτ_fin t ht
    let Δ : Fin n → Ω → ℝ := fun i ω ↦
      postStopping W τ (t i.succ) ω - postStopping W τ (t i.castSucc) ω
    have hΔ_ae (i : Fin n) : AEMeasurable (Δ i) P :=
      (measurable_pi_apply i).comp_aemeasurable hlaw.aemeasurable
    have hΔ_map (i : Fin n) : P.map (Δ i) = gaussianReal 0 (t i.succ - t i.castSucc) := by
      have hmp := measurePreserving_eval
        (fun j : Fin n ↦ gaussianReal 0 (t j.succ - t j.castSucc)) i
      have h1 := hmp.map_eq
      rw [← hlaw.map_eq,
        AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
          hlaw.aemeasurable] at h1
      exact h1
    rw [iIndepFun_iff_map_fun_eq_pi_map hΔ_ae]
    simpa only [hΔ_map] using hlaw.map_eq

/-- **Strong Markov Brownian motion theorem**: if `W` is a filtered pre-Brownian motion with a.s.
continuous sample paths and `τ` is an a.s. finite `ℱ`-stopping time, then the post-`τ` increment
process `fun t ω ↦ W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω` is a standard Brownian
motion (`IsBrownianReal`) under `P`. -/
theorem isBrownianReal_postStopping {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsBrownianReal (fun t ω ↦ W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω) P where
  toIsPreBrownianReal := isPreBrownianReal_postStopping hW hcont hτ hτ_fin
  cont := hcont.mono fun _ hω ↦
    (hω.comp (continuous_id.add continuous_const)).sub continuous_const

private lemma comap_postStopping_restrict_le_of_subset {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) {I J : Finset ℝ≥0} (hIJ : I ⊆ J) :
    MeasurableSpace.comap (fun ω (u : I) ↦ postStopping W τ u ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (u : J) ↦ postStopping W τ u ω) inferInstance := by
  have h : (fun ω (u : I) ↦ postStopping W τ u ω) =
      (fun (x : J → ℝ) (u : I) ↦ x ⟨u.1, hIJ u.2⟩) ∘
        (fun ω (u : J) ↦ postStopping W τ u ω) := rfl
  rw [h, ← MeasurableSpace.comap_comp]
  have hm : Measurable (fun (x : J → ℝ) (u : I) ↦ x ⟨u.1, hIJ u.2⟩) :=
    measurable_pi_iff.mpr fun u : I ↦ measurable_pi_apply (⟨u.1, hIJ u.2⟩ : J)
  exact MeasurableSpace.comap_mono hm.comap_le

/-- **Full strong Markov independence**: if `W` is a filtered pre-Brownian motion with
everywhere-continuous sample paths and `τ` is an a.s. finite `ℱ`-stopping time, then the post-`τ`
increment process `ω ↦ (t ↦ W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)` is independent of
the stopped $\sigma$-algebra `hτ.measurableSpace`. -/
theorem indep_postStopping_stoppedMeasurableSpace {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    Indep (.comap (fun ω t ↦ W (t + (τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω) inferInstance)
      hτ.measurableSpace P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  change Indep (.comap (fun ω t ↦ postStopping W τ t ω) inferInstance) hτ.measurableSpace P
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hsh_meas : ∀ t, Measurable (postStopping W τ t) :=
    fun t ↦ measurable_postStopping hW_meas hcont hτ t
  have hcomap_eq :
      MeasurableSpace.comap (fun ω t ↦ postStopping W τ t ω) inferInstance =
        ⨆ I : Finset ℝ≥0,
          MeasurableSpace.comap (fun ω (u : I) ↦ postStopping W τ u ω) inferInstance := by
    apply le_antisymm
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun t ↦ le_iSup_of_le ({t} : Finset ℝ≥0) ?_
      rw [MeasurableSpace.comap_comp]
      have heq : (Function.eval t ∘ fun ω s ↦ postStopping W τ s ω) =
          (fun x : ({t} : Finset ℝ≥0) → ℝ ↦ x ⟨t, Finset.mem_singleton_self t⟩) ∘
            (fun ω (u : ({t} : Finset ℝ≥0)) ↦ postStopping W τ u ω) := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    · refine iSup_le fun I ↦ ?_
      have heq : (fun ω (u : I) ↦ postStopping W τ u ω) =
          (fun x : ℝ≥0 → ℝ ↦ fun u : I ↦ x u) ∘ (fun ω t ↦ postStopping W τ t ω) := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_pi_iff.mpr fun u : I ↦ measurable_pi_apply (u : ℝ≥0)).comap_le
  rw [hcomap_eq]
  refine indep_iSup_of_directed_le (fun I ↦ ?_) (fun I ↦ ?_) hτ.measurableSpace_le ?_
  · let J : Finset ℝ≥0 := insert 0 I
    have h0J : (0 : ℝ≥0) ∈ J := Finset.mem_insert_self 0 I
    have hJ_pos : 0 < J.card := Finset.card_pos.mpr ⟨0, h0J⟩
    let m : ℕ := J.card - 1
    have hm : J.card = m + 1 := (Nat.sub_add_cancel hJ_pos).symm
    let e : Fin (m + 1) ↪o ℝ≥0 := J.orderEmbOfFin hm
    have he0 : e 0 = 0 := by
      have h0_range : (0 : ℝ≥0) ∈ Set.range e := by
        rw [J.range_orderEmbOfFin hm]; exact h0J
      obtain ⟨j, hj⟩ := Set.mem_range.mp h0_range
      exact le_antisymm (by simpa [hj] using e.monotone (Fin.zero_le j)) bot_le
    let Δ : Ω → Fin m → ℝ := fun ω i ↦
      postStopping W τ (e i.succ) ω - postStopping W τ (e i.castSucc) ω
    have hΔ_meas : Measurable Δ :=
      measurable_pi_iff.mpr fun i ↦ (hsh_meas _).sub (hsh_meas _)
    have hΔ_indep : Indep (.comap Δ inferInstance) hτ.measurableSpace P := by
      rw [Indep_iff]
      rintro _ A ⟨S, hS, rfl⟩ hA
      have hmapA := map_restrict_postStopping_increments hW (Eventually.of_forall hcont)
        hτ hτ_fin e e.monotone hA
      have hlaw := hasLaw_postStopping_increments hW (Eventually.of_forall hcont)
        hτ hτ_fin e e.monotone
      have hleft : P (Δ ⁻¹' S ∩ A) = ((P.restrict A).map Δ) S := by
        rw [Measure.map_apply hΔ_meas hS, Measure.restrict_apply (hΔ_meas hS)]
      rw [hleft, hmapA, smul_apply, smul_eq_mul, ← hlaw.measure_eq hS, mul_comm]
      rfl
    have hle_comap :
        MeasurableSpace.comap (fun ω (u : I) ↦ postStopping W τ u ω) inferInstance ≤
          MeasurableSpace.comap Δ inferInstance := by
      let idx : I → Fin (m + 1) := fun u ↦
        (Set.mem_range.mp (by
          rw [J.range_orderEmbOfFin hm]; exact Finset.mem_insert_of_mem u.2)).choose
      have hidx (u : I) : e (idx u) = u :=
        (Set.mem_range.mp (by
          rw [J.range_orderEmbOfFin hm]; exact Finset.mem_insert_of_mem u.2)).choose_spec
      let L : (Fin m → ℝ) → (I → ℝ) := fun x u ↦
        ∑ i : Fin m, if i.castSucc < idx u then x i else 0
      have hL_meas : Measurable L :=
        measurable_pi_iff.mpr fun u ↦
          Finset.measurable_sum _ fun i _ ↦ by
            by_cases hlt : i.castSucc < idx u
            · simpa only [hlt, ↓reduceIte] using measurable_pi_apply i
            · simpa only [hlt, ↓reduceIte] using measurable_const
      have hcomp : (fun ω (u : I) ↦ postStopping W τ u ω) = L ∘ Δ := by
        ext ω u
        dsimp only [Function.comp_apply, L]
        rw [← hidx u]
        have htele (k : ℕ) (hk : k ≤ m) :
            ∑ i : Fin m, (if (i : ℕ) < k then Δ ω i else 0) =
              postStopping W τ (e ⟨k, Nat.lt_succ_of_le hk⟩) ω := by
          induction k with
          | zero => simp [he0, postStopping_zero]
          | succ k ih =>
            have hk' : k ≤ m := Nat.le_of_succ_le hk
            let kFin : Fin m := ⟨k, hk⟩
            have hsplit : (∑ i : Fin m, if (i : ℕ) < k + 1 then Δ ω i else 0) =
                (∑ i : Fin m, if (i : ℕ) < k then Δ ω i else 0) + Δ ω kFin := by
              rw [← Finset.sum_filter, ← Finset.sum_filter]
              have hfilter : Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k + 1) =
                  insert kFin (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k)) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, kFin]
                omega
              have hnotmem : kFin ∉ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k) := by
                simp [kFin]
              rw [hfilter, Finset.sum_insert hnotmem, add_comm]
            rw [hsplit, ih hk']
            dsimp only [Δ, kFin]
            have hcs : kFin.castSucc = ⟨k, Nat.lt_succ_of_le hk'⟩ := rfl
            have hsc : kFin.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
            rw [hcs, hsc]
            ring
        simpa only [Fin.lt_def, Fin.val_castSucc] using
          (htele (idx u).val (Nat.le_of_lt_succ (idx u).isLt)).symm
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hL_meas.comap_le
    exact indep_of_indep_of_le_left hΔ_indep hle_comap
  · exact (measurable_pi_iff.mpr fun u : I ↦ hsh_meas u).comap_le
  · intro I₁ I₂
    exact ⟨I₁ ∪ I₂,
      comap_postStopping_restrict_le_of_subset W τ (Finset.subset_union_left),
      comap_postStopping_restrict_le_of_subset W τ (Finset.subset_union_right)⟩

theorem measurable_shiftedBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_meas : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous (W · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    Measurable (shiftedBrownian W τ t) :=
  measurable_postStopping hW_meas hcont hτ t

theorem isPreBrownianReal_shiftedBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsPreBrownianReal (shiftedBrownian W τ) P :=
  isPreBrownianReal_postStopping hW hcont hτ hτ_fin

theorem isBrownianReal_shiftedBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    IsBrownianReal (shiftedBrownian W τ) P :=
  isBrownianReal_postStopping hW hcont hτ hτ_fin

theorem indep_shiftedBrownian_stoppedMeasurableSpace {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    Indep (.comap (fun ω t ↦ shiftedBrownian W τ t ω) inferInstance) hτ.measurableSpace P :=
  indep_postStopping_stoppedMeasurableSpace hW hcont hτ hτ_fin

end Papers.arxiv_2410_08259

end
