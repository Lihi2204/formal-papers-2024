module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Random Sampling Formula for Occupation Times and Areas

This module formalizes Proposition 1 (`prop:sampling`) of Aurzada–Döring–Pitters
(`arXiv:2406.09886`), together with joint-measurability and compact-support moment-determinacy
utilities used throughout the formalization:

- `Papers.«arxiv-2406.09886».occupationTime`: the occupation time (or area)
  $\int_I \mathbf{1}_{\{X_t \in S\}} \, \alpha(dt)$ spent by a process `X` in a set `S`.
- `Papers.«arxiv-2406.09886».sampling_indicator_moment_prod`: product-space Fubini form of the
  sampling moment identity $\mathbb{E}[A^m] = |\alpha|^m \mathbb{P}(X_{U_1} \in S, \dots,
  X_{U_m} \in S)$.
- `Papers.«arxiv-2406.09886».sampling_indicator_moment`: the random-variable statement of
  Proposition 1 for an independent i.i.d. $(\alpha / |\alpha|)$-sample $U_1, \dots, U_m$ on the
  same probability space as $X$, together with the continuous-path form
  `sampling_indicator_moment_of_continuous`.
- `Papers.«arxiv-2406.09886».eq_betaMeasure_of_moments`,
  `Papers.«arxiv-2406.09886».eq_arcsineMeasure_of_moments`, and
  `Papers.«arxiv-2406.09886».eq_uniformMeasure_zero_one_of_moments`: compact-support moment
  determinacy on `[0, 1]`.

## Source correspondence

- `occupation_time.tex`: Proposition 1 (`prop:sampling`), lines
  252–266.

## Formalization notes

None (note that `α ≠ 0` is required so that the normalized sampling measure `α / |α|` is a
probability measure).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_09886

section OccupationTime

/-- The occupation time (or area) $\int_I \mathbf{1}_{\{X_t \in S\}} \, \alpha(dt)$ spent by a
stochastic process `X : I → Ω → 𝓧` in a set `S : Set 𝓧` with respect to a measure `α` on `I`. -/
noncomputable def occupationTime {I Ω 𝓧 : Type*} [MeasurableSpace I] (α : Measure I)
    (X : I → Ω → 𝓧) (S : Set 𝓧) (ω : Ω) : ℝ :=
  ∫ t, Set.indicator S (fun _ ↦ (1 : ℝ)) (X t ω) ∂α

/-- Unfolding identity for `occupationTime`. -/
theorem occupationTime_def {I Ω 𝓧 : Type*} [MeasurableSpace I] (α : Measure I)
    (X : I → Ω → 𝓧) (S : Set 𝓧) (ω : Ω) :
    occupationTime α X S ω = ∫ t, Set.indicator S (fun _ ↦ (1 : ℝ)) (X t ω) ∂α :=
  rfl

/-- An occupation time is always nonnegative. -/
theorem occupationTime_nonneg {I Ω 𝓧 : Type*} [MeasurableSpace I] (α : Measure I)
    (X : I → Ω → 𝓧) (S : Set 𝓧) (ω : Ω) : 0 ≤ occupationTime α X S ω := by
  refine integral_nonneg fun t ↦ ?_
  by_cases h : X t ω ∈ S <;> simp [h]

/-- On a finite measure space `(I, α)`, the occupation time in `S` is bounded above by the total
mass `α.real Set.univ`. -/
theorem occupationTime_le_measureReal_univ {I Ω 𝓧 : Type*} [MeasurableSpace I]
    {α : Measure I} [IsFiniteMeasure α] (X : I → Ω → 𝓧) {S : Set 𝓧} (ω : Ω) :
    occupationTime α X S ω ≤ α.real Set.univ := by
  by_cases hint : Integrable (fun t ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) (X t ω)) α
  · calc
      occupationTime α X S ω ≤ ∫ _ : I, (1 : ℝ) ∂α := by
        refine integral_mono hint (integrable_const (1 : ℝ)) fun t ↦ ?_
        by_cases h : X t ω ∈ S <;> simp [h]
      _ = α.real Set.univ := by simp
  · rw [occupationTime_def, integral_undef hint]
    exact measureReal_nonneg

/-- Jointly measurable processes induce `α`-integrable indicator slices at every sample point `ω`.
-/
theorem integrable_indicator_occupationTime {I Ω 𝓧 : Type*}
    [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {α : Measure I} [IsFiniteMeasure α]
    {X : I → Ω → 𝓧} (hX : Measurable (fun p : Ω × I ↦ X p.2 p.1))
    {S : Set 𝓧} (hS : MeasurableSet S) (ω : Ω) :
    Integrable (fun t ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) (X t ω)) α := by
  have hmeas : Measurable (fun t ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) (X t ω)) :=
    (measurable_const.indicator hS).comp (hX.comp (measurable_const.prodMk measurable_id))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases h : X t ω ∈ S <;> simp [h]

/-- Jointly measurable processes yield measurable occupation-time random variables. -/
theorem measurable_occupationTime {I Ω 𝓧 : Type*}
    [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {α : Measure I} [SigmaFinite α]
    {X : I → Ω → 𝓧} (hX : Measurable (fun p : Ω × I ↦ X p.2 p.1))
    {S : Set 𝓧} (hS : MeasurableSet S) :
    Measurable (occupationTime α X S) := by
  have hind : Measurable (Function.uncurry fun ω t ↦
      Set.indicator S (fun _ ↦ (1 : ℝ)) (X t ω)) :=
    (measurable_const.indicator hS).comp hX
  exact hind.stronglyMeasurable.integral_prod_right'.measurable

/-- Jointly measurable processes on finite measure spaces yield occupation times in `Lᵖ` for
every exponent `p`, and in particular integrable moments of every order. -/
theorem memLp_occupationTime {I Ω 𝓧 : Type*}
    [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {α : Measure I} [IsFiniteMeasure α] {P : Measure Ω} [IsFiniteMeasure P]
    {X : I → Ω → 𝓧} (hX : Measurable (fun p : Ω × I ↦ X p.2 p.1))
    {S : Set 𝓧} (hS : MeasurableSet S) (p : ℝ≥0∞) :
    MemLp (occupationTime α X S) p P := by
  refine MemLp.of_bound (measurable_occupationTime hX hS).aestronglyMeasurable
    (α.real Set.univ) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (occupationTime_nonneg α X S ω)]
  exact occupationTime_le_measureReal_univ X ω

/-- For `t ≥ 0`, the Lebesgue occupation time over `Set.Ioc 0 t` equals the Mathlib interval
integral `∫ s in 0..t, indicator S 1 (X s ω)`. -/
theorem occupationTime_Ioc_eq_intervalIntegral {Ω 𝓧 : Type*}
    {X : ℝ → Ω → 𝓧} (S : Set 𝓧) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    occupationTime (volume.restrict (Set.Ioc 0 t)) X S ω =
      ∫ s in (0 : ℝ)..t, Set.indicator S (fun _ ↦ (1 : ℝ)) (X s ω) := by
  rw [occupationTime_def, intervalIntegral.integral_of_le ht]

/-- Replacing `Set.Ioc 0 t` by `Set.Icc 0 t` does not alter the Lebesgue occupation time. -/
theorem occupationTime_Icc_eq_Ioc {Ω 𝓧 : Type*}
    {X : ℝ → Ω → 𝓧} (S : Set 𝓧) (t : ℝ) (ω : Ω) :
    occupationTime (volume.restrict (Set.Icc 0 t)) X S ω =
      occupationTime (volume.restrict (Set.Ioc 0 t)) X S ω := by
  simp only [occupationTime_def]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]

end OccupationTime

section JointMeasurability

/-- A process on a separable pseudometric index space with measurable marginals and continuous
sample paths is jointly measurable with respect to the product σ-algebra. -/
theorem measurable_uncurry_of_continuous {I Ω 𝓧 : Type*}
    [PseudoMetricSpace I] [SeparableSpace I] [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace Ω] [TopologicalSpace 𝓧] [PseudoMetrizableSpace 𝓧]
    [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    {X : I → Ω → 𝓧} (hX_meas : ∀ t, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) :
    Measurable (fun p : Ω × I ↦ X p.2 p.1) := by
  rcases isEmpty_or_nonempty I with _ | _
  · intro s _
    rw [Set.eq_empty_of_isEmpty ((fun p : Ω × I ↦ X p.2 p.1) ⁻¹' s)]
    exact MeasurableSet.empty
  classical
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq I
  have hex (n : ℕ) (t : I) : ∃ k, k ≤ n ∧ ∀ j ≤ n, dist t (D k) ≤ dist t (D j) := by
    obtain ⟨k, hk, hmin⟩ := (Finset.range (n + 1)).exists_min_image
      (fun j ↦ dist t (D j)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk),
      fun j hj ↦ hmin j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  let nearest : ℕ → I → ℕ := fun n t ↦ Nat.find (hex n t)
  have hnearest_le (n : ℕ) (t : I) : nearest n t ≤ n := (Nat.find_spec (hex n t)).1
  have hnearest_min (n : ℕ) (t : I) {j : ℕ} (hj : j ≤ n) :
      dist t (D (nearest n t)) ≤ dist t (D j) :=
    (Nat.find_spec (hex n t)).2 j hj
  have hnearest_meas (n : ℕ) : Measurable (nearest n) := by
    refine measurable_to_countable' fun k ↦ ?_
    by_cases hk : k ≤ n
    · have hpre : nearest n ⁻¹' {k} =
          (⋂ j ∈ Finset.range (n + 1), {t | dist t (D k) ≤ dist t (D j)}) ∩
            (⋂ j ∈ Finset.range k, {t | dist t (D k) < dist t (D j)}) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
          Set.mem_ofPred_eq]
        constructor
        · rintro rfl
          refine ⟨fun j hj ↦ hnearest_min n t (Nat.lt_succ_iff.mp hj), fun j hj ↦ ?_⟩
          refine lt_of_le_of_ne (hnearest_min n t (hj.le.trans hk)) fun heq ↦ ?_
          exact Nat.find_min (hex n t) hj
            ⟨hj.le.trans hk, fun i hi ↦ heq.symm.trans_le (hnearest_min n t hi)⟩
        · rintro ⟨hle, hlt⟩
          refine le_antisymm ?_ ?_
          · exact Nat.find_min' (hex n t) ⟨hk, fun j hj ↦ hle j (Nat.lt_succ_of_le hj)⟩
          · by_contra hlt_k
            rw [not_le] at hlt_k
            have h1 := hlt (nearest n t) hlt_k
            have h2 := hnearest_min n t hk
            linarith
      rw [hpre]
      refine MeasurableSet.inter ?_ ?_
      · refine MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ ?_
        exact measurableSet_le ((continuous_id.dist continuous_const).measurable)
          ((continuous_id.dist continuous_const).measurable)
      · refine MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ ?_
        exact measurableSet_lt ((continuous_id.dist continuous_const).measurable)
          ((continuous_id.dist continuous_const).measurable)
    · have hpre : nearest n ⁻¹' {k} = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro heq
        exact hk (heq ▸ hnearest_le n t)
      rw [hpre]
      exact MeasurableSet.empty
  refine measurable_of_tendsto_metrizable
    (f := fun n (p : Ω × I) ↦ X (D (nearest n p.2)) p.1)
    (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun ⟨ω, t⟩ ↦ ?_)
  · refine (measurable_from_prod_countable_left
      (f := fun q : Ω × ℕ ↦ X (D q.2) q.1) fun k ↦ hX_meas (D k)).comp
      (measurable_fst.prodMk ((hnearest_meas n).comp measurable_snd))
  · refine (hX_cont ω).tendsto t |>.comp ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := hD.exists_dist_lt t hε
    refine ⟨m, fun n hn ↦ ?_⟩
    rw [dist_comm]
    exact (hnearest_min n t hn).trans_lt (by simpa [dist_comm] using hm)

end JointMeasurability

section SamplingFormula

/-- Normalization `(α Set.univ)⁻¹ • α` of a nonzero finite measure `α` is a probability measure.
-/
theorem isProbabilityMeasure_norm {I : Type*} [MeasurableSpace I] {α : Measure I}
    [IsFiniteMeasure α] (hα : α ≠ 0) :
    IsProbabilityMeasure ((α Set.univ)⁻¹ • α) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
  · exact Measure.measure_univ_ne_zero.mpr hα
  · exact measure_ne_top α Set.univ

/-- **Random sampling formula (Proposition 1, `prop:sampling`)**, factor-space form:
if `X t ω = eval (Z ω) t` with `eval : 𝓦 × I → 𝓧` measurable, and `U : Fin m → Ω → I` is an
i.i.d. `(α / |α|)`-sample independent of `Z`, then
`𝔼[(occupationTime α X S)^m] = |α|^m * ℙ(∀ i, X (U i) ∈ S)`. -/
theorem sampling_indicator_moment {I Ω 𝓧 𝓦 : Type*}
    [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓦]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {α : Measure I} [IsFiniteMeasure α] (hα : α ≠ 0)
    {Z : Ω → 𝓦} (hZ : Measurable Z)
    {eval : 𝓦 → I → 𝓧} (heval : Measurable (fun p : 𝓦 × I ↦ eval p.1 p.2))
    {S : Set 𝓧} (hS : MeasurableSet S)
    {m : ℕ} {U : Fin m → Ω → I}
    (hU_ind : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) ((α Set.univ)⁻¹ • α) P)
    (hUZ : IndepFun (fun ω i ↦ U i ω) Z P) :
    ∫ ω, (occupationTime α (fun t ω ↦ eval (Z ω) t) S ω) ^ m ∂P =
      (α.real Set.univ) ^ m * P.real {ω | ∀ i : Fin m, eval (Z ω) (U i ω) ∈ S} := by
  let μ : Measure I := (α Set.univ)⁻¹ • α
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_norm hα
  have hα_eq : α = α Set.univ • μ := by
    rw [smul_smul, ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr hα)
      (measure_ne_top α Set.univ), one_smul]
  let μPi : Measure (Fin m → I) := Measure.pi fun _ ↦ μ
  have hpow (ω : Ω) : (occupationTime α (fun t ω ↦ eval (Z ω) t) S ω) ^ m =
      (α.real Set.univ) ^ m *
        ∫ u : Fin m → I, ∏ i : Fin m, Set.indicator S (fun _ ↦ (1 : ℝ)) (eval (Z ω) (u i))
          ∂μPi := by
    have hoc : occupationTime α (fun t ω ↦ eval (Z ω) t) S ω =
        α.real Set.univ * ∫ t, Set.indicator S (fun _ ↦ (1 : ℝ)) (eval (Z ω) t) ∂μ := by
      rw [occupationTime_def]
      conv_lhs => rw [hα_eq]
      rw [integral_smul_measure, smul_eq_mul, ← measureReal_def]
    rw [hoc, mul_pow, integral_fintype_prod_eq_pow
      (fun t ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) (eval (Z ω) t)) (μ := μ), Fintype.card_fin]
  simp_rw [hpow, integral_const_mul]
  congr 1
  let PZ : Measure 𝓦 := P.map Z
  let F : 𝓦 × (Fin m → I) → ℝ := fun p ↦
    ∏ i : Fin m, Set.indicator S (fun _ ↦ (1 : ℝ)) (eval p.1 (p.2 i))
  have hF_meas : Measurable F := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    exact (measurable_const.indicator hS).comp
      (heval.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hF_int : Integrable F (PZ.prod μPi) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ by
      by_cases h : eval p.1 (p.2 i) ∈ S <;> simp [h])]
    exact Finset.prod_le_one₀
      (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun i _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
  have hU_pi : HasLaw (fun ω i ↦ U i ω) μPi P := hU_ind.hasLaw_pi hU_law
  have hpair : HasLaw (fun ω ↦ (Z ω, fun i ↦ U i ω)) (PZ.prod μPi) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hZ.aemeasurable) hU_pi).mp hUZ.symm
  have hinner_meas : Measurable (fun w : 𝓦 ↦ ∫ u : Fin m → I, F (w, u) ∂μPi) :=
    (hF_meas.stronglyMeasurable (f := Function.uncurry fun w u ↦ F (w, u))).integral_prod_right'
      |>.measurable
  let V : Ω → Fin m → I := hU_pi.aemeasurable.mk (fun ω i ↦ U i ω)
  have hV_meas : Measurable V := hU_pi.aemeasurable.measurable_mk
  have hUV : (fun ω i ↦ U i ω) =ᵐ[P] V := hU_pi.aemeasurable.ae_eq_mk
  have hset_congr : {ω | ∀ i : Fin m, eval (Z ω) (U i ω) ∈ S} =ᵐ[P]
      {ω | ∀ i : Fin m, eval (Z ω) (V ω i) ∈ S} := by
    filter_upwards [hUV] with ω hω
    have hfun (i : Fin m) : U i ω = V ω i := congrFun hω i
    simp only [hfun]
  have hV_set_meas : MeasurableSet {ω | ∀ i : Fin m, eval (Z ω) (V ω i) ∈ S} := by
    have hF_V : Measurable (fun ω ↦ F (Z ω, V ω)) := hF_meas.comp (hZ.prodMk hV_meas)
    have hpred : {ω | ∀ i : Fin m, eval (Z ω) (V ω i) ∈ S} = (fun ω ↦ F (Z ω, V ω)) ⁻¹' {1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, F]
      constructor
      · intro h; exact Finset.prod_eq_one fun i _ ↦ by simp [h i]
      · intro h i
        by_contra hi
        have h0 : ∏ j : Fin m, Set.indicator S (fun _ ↦ (1 : ℝ)) (eval (Z ω) (V ω j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        linarith
    rw [hpred]
    exact hF_V (measurableSet_singleton 1)
  have hnull_meas : NullMeasurableSet {ω | ∀ i : Fin m, eval (Z ω) (U i ω) ∈ S} P :=
    hV_set_meas.nullMeasurableSet.congr hset_congr.symm
  calc
    ∫ ω, ∫ u : Fin m → I, F (Z ω, u) ∂μPi ∂P
        = ∫ w, ∫ u : Fin m → I, F (w, u) ∂μPi ∂PZ :=
      (integral_map hZ.aemeasurable hinner_meas.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂(PZ.prod μPi) := (MeasureTheory.integral_prod F hF_int).symm
    _ = ∫ ω, F (Z ω, fun i ↦ U i ω) ∂P :=
      (hpair.integral_comp hF_meas.aestronglyMeasurable).symm
    _ = P.real {ω | ∀ i : Fin m, eval (Z ω) (U i ω) ∈ S} := by
      have hind_eq : (fun ω ↦ F (Z ω, fun i ↦ U i ω)) =
          Set.indicator {ω | ∀ i : Fin m, eval (Z ω) (U i ω) ∈ S} (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases h : ∀ i : Fin m, eval (Z ω) (U i ω) ∈ S
        · simp [F, h]
        · rw [Set.indicator_of_notMem h]
          push Not at h
          obtain ⟨i, hi⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hind_eq, integral_indicator₀ hnull_meas, setIntegral_one_eq_measureReal]

/-- Product-space Fubini form of Proposition 1 (`prop:sampling`): for any jointly measurable
process `X : I → Ω → 𝓧` on `(Ω, P)`,
`𝔼[(occupationTime α X S)^m] = |α|^m * (P.prod (Measure.pi fun _ ↦ α/|α|)).real {p | ∀ i, ...}`.
-/
theorem sampling_indicator_moment_prod {I Ω 𝓧 : Type*}
    [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {α : Measure I} [IsFiniteMeasure α] (hα : α ≠ 0)
    {X : I → Ω → 𝓧} (hX : Measurable (fun p : Ω × I ↦ X p.2 p.1))
    {S : Set 𝓧} (hS : MeasurableSet S) (m : ℕ) :
    ∫ ω, (occupationTime α X S ω) ^ m ∂P =
      (α.real Set.univ) ^ m *
        (P.prod (Measure.pi fun _ : Fin m ↦ (α Set.univ)⁻¹ • α)).real
          {p | ∀ i : Fin m, X (p.2 i) p.1 ∈ S} := by
  let μ : Measure I := (α Set.univ)⁻¹ • α
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_norm hα
  have hα_eq : α = α Set.univ • μ := by
    rw [smul_smul, ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr hα)
      (measure_ne_top α Set.univ), one_smul]
  let μPi : Measure (Fin m → I) := Measure.pi fun _ ↦ μ
  have hpow (ω : Ω) : (occupationTime α X S ω) ^ m =
      (α.real Set.univ) ^ m *
        ∫ u : Fin m → I, ∏ i : Fin m, Set.indicator S (fun _ ↦ (1 : ℝ)) (X (u i) ω) ∂μPi := by
    have hoc : occupationTime α X S ω =
        α.real Set.univ * ∫ t, Set.indicator S (fun _ ↦ (1 : ℝ)) (X t ω) ∂μ := by
      rw [occupationTime_def]
      conv_lhs => rw [hα_eq]
      rw [integral_smul_measure, smul_eq_mul, ← measureReal_def]
    rw [hoc, mul_pow, integral_fintype_prod_eq_pow
      (fun t ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) (X t ω)) (μ := μ), Fintype.card_fin]
  simp_rw [hpow, integral_const_mul]
  congr 1
  let F : Ω × (Fin m → I) → ℝ := fun p ↦
    ∏ i : Fin m, Set.indicator S (fun _ ↦ (1 : ℝ)) (X (p.2 i) p.1)
  have hF_meas : Measurable F := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    exact (measurable_const.indicator hS).comp
      (hX.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hF_int : Integrable F (P.prod μPi) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ by
      by_cases h : X (p.2 i) p.1 ∈ S <;> simp [h])]
    exact Finset.prod_le_one₀
      (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun i _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
  have hset_meas : MeasurableSet {p : Ω × (Fin m → I) | ∀ i : Fin m, X (p.2 i) p.1 ∈ S} := by
    have hpred : {p : Ω × (Fin m → I) | ∀ i : Fin m, X (p.2 i) p.1 ∈ S} = F ⁻¹' {1} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, F]
      constructor
      · intro h; exact Finset.prod_eq_one fun i _ ↦ by simp [h i]
      · intro h i
        by_contra hi
        have h0 : ∏ j : Fin m, Set.indicator S (fun _ ↦ (1 : ℝ)) (X (p.2 j) p.1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        linarith
    rw [hpred]
    exact hF_meas (measurableSet_singleton 1)
  calc
    ∫ ω, ∫ u : Fin m → I, F (ω, u) ∂μPi ∂P
        = ∫ p, F p ∂(P.prod μPi) := (MeasureTheory.integral_prod F hF_int).symm
    _ = (P.prod μPi).real {p | ∀ i : Fin m, X (p.2 i) p.1 ∈ S} := by
      have hind_eq : F =
          Set.indicator {p : Ω × (Fin m → I) | ∀ i : Fin m, X (p.2 i) p.1 ∈ S}
            (fun _ ↦ (1 : ℝ)) := by
        ext p
        by_cases h : ∀ i : Fin m, X (p.2 i) p.1 ∈ S
        · simp [F, h]
        · rw [Set.indicator_of_notMem h]
          push Not at h
          obtain ⟨i, hi⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hind_eq, integral_indicator hset_meas, setIntegral_one_eq_measureReal]

private structure PathProxy (Ω : Type*) where
  val : Ω

/-- Continuous-process form of Proposition 1 (`prop:sampling`): for a process `X : I → Ω → 𝓧`
with continuous paths on a separable pseudometric index space `I`, any i.i.d. `(α / |α|)`-sample
`U : Fin m → Ω → I` independent of the process `(ω ↦ fun t ↦ X t ω)` satisfies
`𝔼[(occupationTime α X S)^m] = |α|^m * ℙ(∀ i, X (U i) ∈ S)`. -/
theorem sampling_indicator_moment_of_continuous {I Ω 𝓧 : Type*}
    [PseudoMetricSpace I] [SeparableSpace I] [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace Ω] [TopologicalSpace 𝓧] [PseudoMetrizableSpace 𝓧]
    [MeasurableSpace 𝓧] [BorelSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {α : Measure I} [IsFiniteMeasure α] (hα : α ≠ 0)
    {X : I → Ω → 𝓧} (hX_meas : ∀ t, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    {S : Set 𝓧} (hS : MeasurableSet S)
    {m : ℕ} {U : Fin m → Ω → I}
    (hU_ind : iIndepFun U P)
    (hU_law : ∀ i, HasLaw (U i) ((α Set.univ)⁻¹ • α) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω t ↦ X t ω) P) :
    ∫ ω, (occupationTime α X S ω) ^ m ∂P =
      (α.real Set.univ) ^ m * P.real {ω | ∀ i : Fin m, X (U i ω) ω ∈ S} := by
  let f : PathProxy Ω → I → 𝓧 := fun w t ↦ X t w.val
  let mProxy : MeasurableSpace (PathProxy Ω) := MeasurableSpace.comap f MeasurableSpace.pi
  have hf_meas : @Measurable (PathProxy Ω) (I → 𝓧) mProxy MeasurableSpace.pi f :=
    Measurable.of_comap_le le_rfl
  have hZ : @Measurable Ω (PathProxy Ω) ‹_› mProxy PathProxy.mk := by
    refine measurable_iff_comap_le.mpr ?_
    have hcomp : MeasurableSpace.comap (fun ω t ↦ X t ω) MeasurableSpace.pi ≤ ‹MeasurableSpace Ω› :=
      (measurable_pi_iff.mpr hX_meas).comap_le
    simpa [mProxy, MeasurableSpace.comap_comp, Function.comp_def, f] using hcomp
  have heval : @Measurable (PathProxy Ω × I) 𝓧 (@Prod.instMeasurableSpace _ _ mProxy ‹_›) ‹_›
      (fun p : PathProxy Ω × I ↦ f p.1 p.2) := by
    refine @measurable_uncurry_of_continuous I (PathProxy Ω) 𝓧 _ _ _ _ mProxy _ _ _ _
      (fun t w ↦ f w t) (fun t ↦ ?_) (fun w ↦ hX_cont w.val)
    exact (measurable_pi_apply t).comp hf_meas
  have hUZ : @IndepFun Ω (Fin m → I) (PathProxy Ω) ‹_› _ mProxy
      (fun ω i ↦ U i ω) PathProxy.mk P := by
    rw [IndepFun_iff_Indep] at hUX ⊢
    simpa [mProxy, MeasurableSpace.comap_comp, Function.comp_def, f] using hUX
  exact @sampling_indicator_moment I Ω 𝓧 (PathProxy Ω) _ _ _ mProxy P _ α _ hα
    PathProxy.mk hZ f heval S hS m U hU_ind hU_law hUZ

end SamplingFormula

section MomentDeterminacy

/-- Any real random variable taking values a.s. in `[0, 1]` whose natural moments match those of
`betaMeasure a b` (`a > 0`, `b > 0`) has law `betaMeasure a b`. -/
theorem eq_betaMeasure_of_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : AEMeasurable Y P)
    (hY_mem : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmom : ∀ m : ℕ, ∫ ω, (Y ω) ^ m ∂P = ∫ x, x ^ m ∂betaMeasure a b) :
    HasLaw Y (betaMeasure a b) P := by
  have _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  refine ⟨hY_meas, ?_⟩
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_ fun m ↦ ?_
  · rw [Measure.map_apply_of_aemeasurable hY_meas measurableSet_Icc.compl]
    exact ae_iff.mp hY_mem
  · exact ae_iff.mp (TauCeti.Probability.ae_mem_Icc_betaMeasure a b)
  · rw [integral_map hY_meas (continuous_pow m).aestronglyMeasurable]
    exact hmom m

/-- Any real random variable taking values a.s. in `[0, 1]` with `𝔼[Y^m] = 1 / (m + 1)` for all
`m : ℕ` has law `uniformMeasure 0 1`. -/
theorem eq_uniformMeasure_zero_one_of_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : AEMeasurable Y P)
    (hY_mem : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1)
    (hmom : ∀ m : ℕ, ∫ ω, (Y ω) ^ m ∂P = 1 / ((m : ℝ) + 1)) :
    HasLaw Y (TauCeti.Probability.uniformMeasure 0 1) P := by
  rw [← TauCeti.Probability.betaMeasure_one_one]
  refine eq_betaMeasure_of_moments hY_meas hY_mem one_pos one_pos fun m ↦ ?_
  rw [hmom m, TauCeti.Probability.betaMeasure_one_one,
    TauCeti.Probability.integral_uniformMeasure zero_le_one]
  norm_num

/-- Any real random variable taking values a.s. in `[0, 1]` whose natural moments match those of
`arcsineMeasure` has law `arcsineMeasure`. -/
theorem eq_arcsineMeasure_of_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : AEMeasurable Y P)
    (hY_mem : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1)
    (hmom : ∀ m : ℕ, ∫ ω, (Y ω) ^ m ∂P = ∫ x, x ^ m ∂TauCeti.Probability.arcsineMeasure) :
    HasLaw Y TauCeti.Probability.arcsineMeasure P := by
  rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
  refine eq_betaMeasure_of_moments hY_meas hY_mem (by norm_num) (by norm_num) fun m ↦ ?_
  simpa [TauCeti.Probability.arcsineMeasure_eq_betaMeasure] using hmom m

end MomentDeterminacy

end Papers.arxiv_2406_09886
