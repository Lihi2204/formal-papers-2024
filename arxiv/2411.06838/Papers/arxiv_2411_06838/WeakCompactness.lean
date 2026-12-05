module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Tornabene, Marco Veneroni,
   Giuseppe Savaré, "Generalized Wasserstein Barycenters", arXiv:2411.06838,
   https://arxiv.org/abs/2411.06838. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06838.StrongWeakCoupling
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Generalized Wasserstein Barycenters: Weak Wasserstein Compactness (Corollary 2.4)

This module formalizes Corollary 2.4 (`cor:NS`, adapted from Naldi–Savaré Cor. 3.6) of
Tornabene, Veneroni, and Savaré, *Generalized Wasserstein Barycenters* (`arXiv:2411.06838v2`):
- `tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove` (Corollary 2.4-(i)): convergence in
  `𝒫₂^w(H)` is equivalent to narrow convergence in `ProbabilityMeasure (WeakBilin (innerₗ H))`
  plus uniform boundedness of second moments `sup_n m₂²(μ_n) < ∞`;
- `secondMomentSq_le_liminf_of_tendsto_weakWassersteinTopology`: lower semicontinuity of `m₂²`
  along sequences converging in `𝒫₂^w(H)`;
- `tendsto_weakWasserstein_of_tendsto` and `continuous_wasserstein_to_weakWasserstein`: strong
  `W₂` convergence implies convergence in `𝒫₂^w(H)`;
- `IsRelativelySeqCompact` and `isRelativelySeqCompact_weakWasserstein_iff_bddAbove`
  (Corollary 2.4-(ii)): relative sequential compactness in `𝒫₂^w(H)` is equivalent to uniform
  boundedness of squared second moments `sup_{μ ∈ K} m₂²(μ) < ∞`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_06838

open scoped Papers.arxiv_2411_06838

section WeakCompactness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def zeroProdCoupling [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : TauCeti.WassersteinSpace 2 H) :
    StrongWeakCoupling H :=
  ⟨((μ : ProbabilityMeasure H) : Measure H).map (fun y : H ↦ ((0 : H), y)), by
    have hm : Measurable (fun y : H ↦ ((0 : H), y)) := measurable_const.prodMk measurable_id
    refine ⟨⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_⟩
    rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    simpa [Function.comp_def] using integrable_norm_sq μ⟩

private theorem isWeakSubquadraticTest_zero_apply {ζ : H × H → ℝ}
    (hζ : IsStrongWeakSubquadraticTest ζ) :
    IsWeakSubquadraticTest (fun y : H ↦ ζ (0, y)) := by
  rw [isWeakSubquadraticTest_iff]
  have hζ' := (isStrongWeakSubquadraticTest_iff ζ).1 hζ
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun w : WeakBilin (innerₗ H) ↦ ((0 : H), w)) :=
      continuous_const.prodMk continuous_id
    exact fun _ _ h ↦ hζ'.1 ((hcont.tendsto _).comp h)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨A, hA, hAζ⟩ := hζ'.2 (ε / 2) (half_pos hε)
    have hR : 0 ≤ Real.sqrt (2 * A / ε) := Real.sqrt_nonneg _
    have hmem : (Metric.closedBall (0 : H) (Real.sqrt (2 * A / ε)))ᶜ ∈ cobounded H :=
      (Metric.hasBasis_cobounded_compl_closedBall (0 : H)).mem_of_mem trivial
    filter_upwards [hmem] with y hy
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have hsq : Real.sqrt (2 * A / ε) ^ 2 = 2 * A / ε := Real.sq_sqrt (by positivity)
    have hsq_gt : 2 * A / ε < ‖y‖ ^ 2 := by nlinarith
    have hden : 0 < 1 + ‖y‖ ^ 2 := by positivity
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hden, div_lt_iff₀ hden]
    have h0 := hAζ 0 y
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at h0
    have hA_lt : A < (ε / 2) * ‖y‖ ^ 2 := by
      have := (div_lt_iff₀ hε).1 hsq_gt; linarith
    linarith

private theorem isStrongWeakSubquadraticTest_snd_of_weak [CompleteSpace H] [SeparableSpace H]
    {ξ : H → ℝ} (hξ : IsWeakSubquadraticTest ξ) :
    IsStrongWeakSubquadraticTest (fun z : H × H ↦ ξ z.2) := by
  rw [isStrongWeakSubquadraticTest_iff]
  have hξ' := (isWeakSubquadraticTest_iff ξ).1 hξ
  refine ⟨fun _ _ h ↦ hξ'.1 ((continuous_snd.tendsto _).comp h), fun ε hε ↦ ?_⟩
  have hcob := Metric.tendsto_nhds.1 hξ'.2 ε hε
  obtain ⟨R₀, hR₀⟩ := (Metric.isCobounded_iff_closedBall_compl_subset 0).1
    (Bornology.isCobounded_def.2 hcob)
  let R : ℝ := max R₀ 0
  let B : Set (WeakBilin (innerₗ H)) := {w | ‖(toWeak H).symm w‖ ≤ R}
  have hB_comp : IsCompact B := isCompact_weak_closedBall R
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB_comp
  have : MetrizableSpace B := metrizableSpace_weak_closedBall R
  have : Nonempty B := ⟨⟨(0 : WeakBilin (innerₗ H)), by
    change ‖(toWeak H).symm (0 : WeakBilin (innerₗ H))‖ ≤ R
    rw [map_zero, norm_zero]
    exact le_max_right _ _⟩⟩
  have hcont_B : Continuous (fun w : B ↦ ξ ((toWeak H).symm w.1)) :=
    SeqContinuous.continuous fun _ _ h ↦ hξ'.1 (continuous_subtype_val.tendsto _ |>.comp h)
  obtain ⟨wmax, _, hwmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    hcont_B.norm.continuousOn
  let M : ℝ := max (|ξ ((toWeak H).symm wmax.1)|) ε
  refine ⟨M, le_trans hε.le (le_max_right _ _), fun x y ↦ ?_⟩
  by_cases hy : ‖y‖ ≤ R
  · let w : B := ⟨toWeak H y, by
      change ‖(toWeak H).symm (toWeak H y)‖ ≤ R
      rw [LinearEquiv.symm_apply_apply]
      exact hy⟩
    have hle_max : |ξ y| ≤ |ξ ((toWeak H).symm wmax.1)| := by
      have hw_eval : ξ ((toWeak H).symm w.1) = ξ y := by
        dsimp [w]; rw [LinearEquiv.symm_apply_apply]
      have hmax : ‖ξ ((toWeak H).symm w.1)‖ ≤ ‖ξ ((toWeak H).symm wmax.1)‖ :=
        hwmax (mem_univ w)
      simpa only [Real.norm_eq_abs, hw_eval] using hmax
    have hle_M : |ξ y| ≤ M := hle_max.trans (le_max_left _ _)
    calc |ξ y| ≤ M * 1 := by linarith
      _ ≤ M * (1 + ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖x‖])
            (le_trans hε.le (le_max_right _ _))
      _ ≤ M * (1 + ‖x‖ ^ 2) + ε * ‖y‖ ^ 2 := by
          linarith [mul_nonneg hε.le (sq_nonneg ‖y‖)]
  · push Not at hy
    have hnot_ball : y ∈ (Metric.closedBall (0 : H) R₀)ᶜ := by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      exact (le_max_left R₀ 0).trans_lt hy
    have hdiv := hR₀ hnot_ball
    rw [mem_ofPred_eq, Real.dist_eq, sub_zero, abs_div,
      abs_of_pos (by positivity : 0 < 1 + ‖y‖ ^ 2),
      div_lt_iff₀ (by positivity : 0 < 1 + ‖y‖ ^ 2)] at hdiv
    have hεM : ε ≤ M := le_max_right _ _
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

/-- **Corollary 2.4-(i)**: Convergence `μ_n → μ` in `𝒫₂^w(H)` is equivalent to narrow convergence
in `ProbabilityMeasure (WeakBilin (innerₗ H))` together with uniform boundedness of the squared
second moments `sup_n m₂²(μ_n) < ∞`. -/
theorem tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {μs : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H} :
    Tendsto μs atTop (@nhds _ (weakWassersteinTopology H) μ) ↔
      Tendsto (fun n ↦ toWeakProbabilityMeasure (μs n)) atTop
        (𝓝 (toWeakProbabilityMeasure μ)) ∧
      BddAbove (Set.range fun n ↦ secondMomentSq (μs n)) := by
  have hm_prod : Measurable (fun y : H ↦ ((0 : H), y)) := measurable_const.prodMk measurable_id
  have hint_fst (ν : TauCeti.WassersteinSpace 2 H) :
      ∫ z, ‖z.1‖ ^ 2 ∂(zeroProdCoupling ν).1 = 0 := by
    dsimp [zeroProdCoupling]; rw [integral_map hm_prod.aemeasurable (by fun_prop)]; simp
  have hint_snd (ν : TauCeti.WassersteinSpace 2 H) :
      ∫ z, ‖z.2‖ ^ 2 ∂(zeroProdCoupling ν).1 = secondMomentSq ν := by
    dsimp [zeroProdCoupling]
    rw [integral_map hm_prod.aemeasurable (by fun_prop), secondMomentSq_def]
  have hint_zero (ν : TauCeti.WassersteinSpace 2 H) {ζ : H × H → ℝ}
      (hζ : StronglyMeasurable ζ) :
      ∫ z, ζ z ∂(zeroProdCoupling ν).1 =
        ∫ y, ζ (0, y) ∂((ν : ProbabilityMeasure H) : Measure H) := by
    dsimp [zeroProdCoupling]; rw [integral_map hm_prod.aemeasurable hζ.aestronglyMeasurable]
  have hsw_iff :
      Tendsto μs atTop (@nhds _ (weakWassersteinTopology H) μ) ↔
        Tendsto (fun n ↦ zeroProdCoupling (μs n)) atTop
          (@nhds _ (strongWeakCouplingTopology H) (zeroProdCoupling μ)) := by
    rw [tendsto_weakWassersteinTopology_iff, tendsto_strongWeakCouplingTopology_iff]
    constructor
    · intro hμ ζ hζ
      have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
      have heq_ζ : ζ = fun x : H × H ↦ ζ (x.1, (toWeak H).symm (toWeak H x.2)) := by
        ext x; rw [LinearEquiv.symm_apply_apply]
      have hζ_cont : Continuous ζ := by
        rw [heq_ζ]
        exact SeqContinuous.continuous fun _ _ h ↦ ((isStrongWeakSubquadraticTest_iff ζ).1 hζ).1
          (((continuous_fst.prodMk (continuous_toWeak.comp continuous_snd)).tendsto _).comp h)
      simp_rw [hint_zero _ hζ_cont.stronglyMeasurable]
      exact hμ (fun y ↦ ζ (0, y)) (isWeakSubquadraticTest_zero_apply hζ)
    · intro hγ ξ hξ
      have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
      have heq_ξ : ξ = fun x : H ↦ ξ ((toWeak H).symm (toWeak H x)) := by
        ext x; rw [LinearEquiv.symm_apply_apply]
      have hξ_cont : Continuous ξ := by
        rw [heq_ξ]
        exact SeqContinuous.continuous fun _ _ h ↦
          ((isWeakSubquadraticTest_iff ξ).1 hξ).1 ((continuous_toWeak.tendsto _).comp h)
      have hlim := hγ (fun z : H × H ↦ ξ z.2) (isStrongWeakSubquadraticTest_snd_of_weak hξ)
      have heq (ν : TauCeti.WassersteinSpace 2 H) :
          ∫ z, ξ z.2 ∂(zeroProdCoupling ν).1 =
            ∫ x, ξ x ∂((ν : ProbabilityMeasure H) : Measure H) :=
        hint_zero ν (hξ_cont.comp continuous_snd).stronglyMeasurable
      simpa only [heq] using hlim
  have hnarrow_iff :
      Tendsto (fun n ↦ toStrongWeakProbabilityMeasure (zeroProdCoupling (μs n))) atTop
        (𝓝 (toStrongWeakProbabilityMeasure (zeroProdCoupling μ))) ↔
      Tendsto (fun n ↦ toWeakProbabilityMeasure (μs n)) atTop
        (𝓝 (toWeakProbabilityMeasure μ)) := by
    have hcont_w : Continuous (fun w : WeakBilin (innerₗ H) ↦ ((0 : H), w)) :=
      continuous_const.prodMk continuous_id
    have hmap_eq (ν : TauCeti.WassersteinSpace 2 H) :
        toStrongWeakProbabilityMeasure (zeroProdCoupling ν) =
          (toWeakProbabilityMeasure ν).map (fun w : WeakBilin (innerₗ H) ↦ ((0 : H), w)) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, toStrongWeakProbabilityMeasure_def,
        toWeakProbabilityMeasure_def]
      dsimp [zeroProdCoupling]
      rw [Measure.map_map measurable_toSW hm_prod,
        Measure.map_map hcont_w.measurable measurable_toWeak]
      rfl
    simp_rw [hmap_eq]
    constructor
    · intro h
      have heq (ν : TauCeti.WassersteinSpace 2 H)
          (g : BoundedContinuousFunction (WeakBilin (innerₗ H)) ℝ) :
          ∫ x, g x ∂(toWeakProbabilityMeasure ν : Measure (WeakBilin (innerₗ H))) =
            ∫ z, g z.2 ∂(((toWeakProbabilityMeasure ν).map
                (fun w : WeakBilin (innerₗ H) ↦ ((0 : H), w)) :
                ProbabilityMeasure (H × WeakBilin (innerₗ H))) :
              Measure (H × WeakBilin (innerₗ H))) := by
        change _ = ∫ z, g z.2 ∂((toWeakProbabilityMeasure ν : Measure (WeakBilin (innerₗ H))).map
          (fun w : WeakBilin (innerₗ H) ↦ ((0 : H), w)))
        have hg_snd : AEStronglyMeasurable (fun z : H × WeakBilin (innerₗ H) ↦ g z.2)
            ((toWeakProbabilityMeasure ν : Measure (WeakBilin (innerₗ H))).map
              (fun w : WeakBilin (innerₗ H) ↦ ((0 : H), w))) :=
          (g.continuous.comp continuous_snd).aestronglyMeasurable
        rw [integral_map hcont_w.measurable.aemeasurable hg_snd]
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h ⊢
      intro g
      have hg := h (g.compContinuous ⟨Prod.snd, continuous_snd⟩)
      simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at hg
      simpa only [heq] using hg
    · intro h
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h ⊢
      intro g
      have heq (ν : TauCeti.WassersteinSpace 2 H) :
          ∫ z, g z ∂(((toWeakProbabilityMeasure ν).map
              (fun w : WeakBilin (innerₗ H) ↦ ((0 : H), w)) :
              ProbabilityMeasure (H × WeakBilin (innerₗ H))) :
            Measure (H × WeakBilin (innerₗ H))) =
          ∫ w, g (0, w) ∂(toWeakProbabilityMeasure ν : Measure (WeakBilin (innerₗ H))) := by
        change ∫ z, g z ∂((toWeakProbabilityMeasure ν : Measure (WeakBilin (innerₗ H))).map
          (fun w : WeakBilin (innerₗ H) ↦ ((0 : H), w))) = _
        rw [integral_map hcont_w.measurable.aemeasurable g.continuous.aestronglyMeasurable]
      simp_rw [heq]
      exact h (g.compContinuous ⟨fun w ↦ (0, w), hcont_w⟩)
  rw [hsw_iff, tendsto_strongWeakCoupling_iff, hnarrow_iff]
  simp_rw [hint_fst, hint_snd]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, tendsto_const_nhds, h3⟩⟩

/-- Lower semicontinuity of the squared second moment `m₂²` along sequences converging in
`𝒫₂^w(H)`. -/
theorem secondMomentSq_le_liminf_of_tendsto_weakWassersteinTopology
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {μs : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto μs atTop (@nhds _ (weakWassersteinTopology H) μ)) :
    secondMomentSq μ ≤ liminf (fun n ↦ secondMomentSq (μs n)) atTop := by
  obtain ⟨hnarrow, hbdd⟩ := tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove.1 hμ
  exact secondMomentSq_le_liminf_of_tendsto_weakProba hnarrow hbdd

/-- Strong `W₂` convergence implies convergence in `𝒫₂^w(H)`. -/
theorem tendsto_weakWasserstein_of_tendsto
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {μs : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto μs atTop (@nhds _ (weakWassersteinTopology H) μ) := by
  rw [tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove]
  refine ⟨?_, ?_⟩
  · have hprob : Tendsto (fun n ↦ (μs n : ProbabilityMeasure H)) atTop
        (𝓝 (μ : ProbabilityMeasure H)) :=
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp hμ
    have hmap_eq (ν : TauCeti.WassersteinSpace 2 H) :
        toWeakProbabilityMeasure ν =
          (ν : ProbabilityMeasure H).map (toWeak H) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, toWeakProbabilityMeasure_def]
    simp_rw [hmap_eq]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprob continuous_toWeak
  · have hdist : Tendsto (fun n ↦ dist (μs n) zeroDirac ^ 2) atTop (𝓝 (dist μ zeroDirac ^ 2)) :=
      ((hμ.dist tendsto_const_nhds).pow 2)
    have hseq : Tendsto (fun n ↦ secondMomentSq (μs n)) atTop (𝓝 (secondMomentSq μ)) := by
      simpa only [secondMomentSq_eq_dist_sq_dirac] using hdist
    exact hseq.bddAbove_range

/-- The identity map from `(𝒫₂(H), W₂)` to `𝒫₂^w(H)` is continuous. -/
theorem continuous_wasserstein_to_weakWasserstein
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] :
    @Continuous (TauCeti.WassersteinSpace 2 H) (TauCeti.WassersteinSpace 2 H)
      inferInstance (weakWassersteinTopology H) id :=
  @SeqContinuous.continuous _ _ inferInstance (weakWassersteinTopology H) _ _
    fun _ _ h ↦ tendsto_weakWasserstein_of_tendsto h

/-- Relative sequential compactness of a subset `K ⊆ X` with respect to a topology `t` on `X`:
every sequence in `K` admits a subsequence converging in `(X, t)`. -/
def IsRelativelySeqCompact {X : Type*} (t : TopologicalSpace X) (K : Set X) : Prop :=
  ∀ μs : ℕ → X, (∀ n, μs n ∈ K) →
    ∃ μ : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (@nhds _ t μ)

/-- Characterization lemma for `IsRelativelySeqCompact`. -/
theorem isRelativelySeqCompact_iff {X : Type*} (t : TopologicalSpace X) (K : Set X) :
    IsRelativelySeqCompact t K ↔
      ∀ μs : ℕ → X, (∀ n, μs n ∈ K) →
        ∃ μ : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (@nhds _ t μ) := by
  unfold IsRelativelySeqCompact
  exact Iff.rfl

/-- **Corollary 2.4-(ii)**: A subset `K ⊆ 𝒫₂(H)` is relatively sequentially compact in `𝒫₂^w(H)` if
and only if `sup_{μ ∈ K} m₂²(μ) < ∞`. -/
theorem isRelativelySeqCompact_weakWasserstein_iff_bddAbove
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (K : Set (TauCeti.WassersteinSpace 2 H)) :
    IsRelativelySeqCompact (weakWassersteinTopology H) K ↔
      BddAbove (secondMomentSq '' K) := by
  constructor
  · intro hK
    by_contra hnot
    have hex (n : ℕ) : ∃ μ ∈ K, (n : ℝ) < secondMomentSq μ := by
      by_contra hall; push Not at hall
      exact hnot ⟨(n : ℝ), by rintro _ ⟨μ, hμ, rfl⟩; exact hall μ hμ⟩
    choose μs hμK hμgt using hex
    obtain ⟨μ, φ, hφ, hlim⟩ := hK μs hμK
    obtain ⟨_, hbdd⟩ := tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove.1 hlim
    obtain ⟨S, hS⟩ := hbdd
    obtain ⟨k, hk⟩ := exists_nat_gt S
    have hle1 : S < secondMomentSq (μs (φ k)) := by
      have h1 : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
      exact hk.trans (h1.trans_lt (hμgt (φ k)))
    have hle2 : secondMomentSq (μs (φ k)) ≤ S := hS ⟨k, rfl⟩
    linarith
  · rintro ⟨S, hS⟩ μs hμK
    let M : ℝ := max S 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hμ_le (n : ℕ) : secondMomentSq (μs n) ≤ M :=
      (hS ⟨μs n, hμK n, rfl⟩).trans (le_max_left _ _)
    let ps : ℕ → ProbabilityMeasure (WeakBilin (innerₗ H)) :=
      fun n ↦ toWeakProbabilityMeasure (μs n)
    let u : ℕ → ℝ≥0 := fun m ↦ ⟨M / ((m : ℝ) + 1) ^ 2, by positivity⟩
    have hu : Tendsto u atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      have hden : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2) atTop atTop :=
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcoe : (fun m : ℕ ↦ (u m : ℝ)) = fun m : ℕ ↦ M / ((m : ℝ) + 1) ^ 2 := by
        ext m; rfl
      rw [hcoe, NNReal.coe_zero]
      exact tendsto_const_nhds.div_atTop hden
    let B : ℕ → Set (WeakBilin (innerₗ H)) := fun m ↦ {y | ‖(toWeak H).symm y‖ ≤ (m : ℝ) + 1}
    have hB_comp (m : ℕ) : IsCompact (B m) := isCompact_weak_closedBall ((m : ℝ) + 1)
    have hB_mono : Monotone B := fun a b hab y hy ↦ by
      change ‖(toWeak H).symm y‖ ≤ (a : ℝ) + 1 at hy
      change ‖(toWeak H).symm y‖ ≤ (b : ℝ) + 1
      have hcast : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    have hB_met (m : ℕ) : MetrizableSpace (B m) := metrizableSpace_weak_closedBall ((m : ℝ) + 1)
    have hps (m n : ℕ) : ps n (B m)ᶜ ≤ u m := by
      rw [← NNReal.coe_le_coe]
      change (toWeakProbabilityMeasure (μs n) : Measure (WeakBilin (innerₗ H))).real (B m)ᶜ ≤
        M / ((m : ℝ) + 1) ^ 2
      let E : Set H := {x : H | (m : ℝ) + 1 < ‖x‖}
      have hE_meas : MeasurableSet E := (isOpen_lt continuous_const continuous_norm).measurableSet
      have hpre : toWeak H ⁻¹' (B m)ᶜ = E := by
        ext x
        simp only [mem_preimage, mem_compl_iff, B, E, mem_ofPred_eq, not_le]
        rw [LinearEquiv.symm_apply_apply]
      have hreal_eq :
          (toWeakProbabilityMeasure (μs n) : Measure (WeakBilin (innerₗ H))).real (B m)ᶜ =
            ((μs n : ProbabilityMeasure H) : Measure H).real E := by
        rw [Measure.real, Measure.real, toWeakProbabilityMeasure_def,
          Measure.map_apply measurable_toWeak (hB_comp m).isClosed.measurableSet.compl, hpre]
      rw [hreal_eq]
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      have hint_sq := integrable_norm_sq (μs n)
      calc ((μs n : ProbabilityMeasure H) : Measure H).real E
          = ∫ _ in E, (1 : ℝ) ∂((μs n : ProbabilityMeasure H) : Measure H) := by
              simp [Measure.real]
        _ ≤ ∫ x in E, (‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2)
              ∂((μs n : ProbabilityMeasure H) : Measure H) := by
            refine setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
              (hint_sq.div_const _).integrableOn hE_meas fun x hx ↦ ?_
            rw [one_le_div (sq_pos_of_pos hm1)]
            exact pow_le_pow_left₀ hm1.le (le_of_lt hx) 2
        _ ≤ ∫ x, (‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2) ∂((μs n : ProbabilityMeasure H) : Measure H) :=
            setIntegral_le_integral (hint_sq.div_const _) (.of_forall fun _ ↦ by positivity)
        _ = secondMomentSq (μs n) / ((m : ℝ) + 1) ^ 2 := by
            rw [integral_div, secondMomentSq_def]
        _ ≤ M / ((m : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_right (hμ_le n) (sq_nonneg _)
    obtain ⟨p, φ, hφ_mono, hφ_lim⟩ :=
      exists_subseq_tendsto_probabilityMeasure_of_tight_exhaustion
        boundedContinuousFunction_separatesPoints_weakBilin
        (fun _ _ h ↦ eq_of_forall_integral_boundedContinuousFunction_weakBilin h)
        hu hB_comp hB_mono hB_met ps hps
    let μ_prob : ProbabilityMeasure H := p.map (toWeak H).symm
    have hmap_toWeak :
        (μ_prob : Measure H).map (toWeak H) = (p : Measure (WeakBilin (innerₗ H))) := by
      dsimp [μ_prob]
      rw [Measure.map_map measurable_toWeak measurable_toWeak_symm]
      have hid : (toWeak H : H → WeakBilin (innerₗ H)) ∘ (toWeak H).symm = id := by
        ext y; exact LinearEquiv.apply_symm_apply _ _
      rw [hid, Measure.map_id]
    have hfin_mom : TauCeti.HasFiniteMoment 2 (μ_prob : Measure H) := by
      rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num) 0]
      obtain ⟨g, hg_cont, hg_nonneg, hg_le_k, hg_le_norm_sq, hg_mono, hg_tendsto⟩ :=
        norm_sq_trunc_monotone_approx (H := H)
      have hed_eq (x : H) : edist (0 : H) x ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (‖x‖ ^ 2) := by
        rw [ENNReal.toReal_ofNat, edist_zero_left, ENNReal.rpow_two,
          ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm]
      have hlint_eq :
          ∫⁻ x, edist (0 : H) x ^ (2 : ℝ≥0∞).toReal ∂(μ_prob : Measure H) =
            ∫⁻ y, ENNReal.ofReal (‖(toWeak H).symm y‖ ^ 2)
              ∂(p : Measure (WeakBilin (innerₗ H))) := by
        simp_rw [hed_eq]
        change ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2)
          ∂((p : Measure (WeakBilin (innerₗ H))).map (toWeak H).symm) = _
        have hm_f : Measurable (fun x : H ↦ ENNReal.ofReal (‖x‖ ^ 2)) :=
          (continuous_norm.pow 2).measurable.ennreal_ofReal
        rw [lintegral_map hm_f measurable_toWeak_symm]
      have hle_M (k : ℕ) :
          ∫⁻ y, ENNReal.ofReal (g k y) ∂(p : Measure (WeakBilin (innerₗ H))) ≤
            ENNReal.ofReal M := by
        let gk_bcf : BoundedContinuousFunction (WeakBilin (innerₗ H)) ℝ :=
          ⟨⟨g k, hg_cont k⟩, 2 * (k : ℝ), fun y₁ y₂ ↦ by
            rw [Real.dist_eq, abs_le]
            have h1 := hg_nonneg k y₁; have h2 := hg_nonneg k y₂
            have hk1 := hg_le_k k y₁; have hk2 := hg_le_k k y₂
            constructor <;> linarith⟩
        have hlim_k :
            Tendsto (fun i ↦ ∫ y, gk_bcf y ∂(ps (φ i) : Measure (WeakBilin (innerₗ H)))) atTop
              (𝓝 (∫ y, gk_bcf y ∂(p : Measure (WeakBilin (innerₗ H))))) :=
          (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hφ_lim) gk_bcf
        have hbd_i (i : ℕ) :
            ∫ y, gk_bcf y ∂(ps (φ i) : Measure (WeakBilin (innerₗ H))) ≤ M := by
          have hmeas_w : AEStronglyMeasurable
              (fun y : WeakBilin (innerₗ H) ↦ ‖(toWeak H).symm y‖ ^ 2)
              (Measure.map (toWeak H) ((μs (φ i) : ProbabilityMeasure H) : Measure H)) :=
            ((measurable_norm.comp
              measurable_toWeak_symm).pow_const 2).aestronglyMeasurable
          have heq_f : (fun y : WeakBilin (innerₗ H) ↦ ‖(toWeak H).symm y‖ ^ 2) ∘ toWeak H =
              fun x : H ↦ ‖x‖ ^ 2 := by
            ext x; simp
          have hint_sq_w :
              Integrable (fun y : WeakBilin (innerₗ H) ↦ ‖(toWeak H).symm y‖ ^ 2)
                (ps (φ i) : Measure (WeakBilin (innerₗ H))) := by
            dsimp [ps]
            rw [toWeakProbabilityMeasure_def,
              integrable_map_measure hmeas_w measurable_toWeak.aemeasurable, heq_f]
            exact integrable_norm_sq (μs (φ i))
          have hint_gk :
              Integrable gk_bcf (ps (φ i) : Measure (WeakBilin (innerₗ H))) :=
            gk_bcf.integrable _
          calc ∫ y, gk_bcf y ∂(ps (φ i) : Measure (WeakBilin (innerₗ H)))
              ≤ ∫ y, ‖(toWeak H).symm y‖ ^ 2 ∂(ps (φ i) : Measure (WeakBilin (innerₗ H))) :=
                integral_mono hint_gk hint_sq_w (hg_le_norm_sq k)
            _ = secondMomentSq (μs (φ i)) := by
                dsimp [ps]
                rw [toWeakProbabilityMeasure_def,
                  integral_map measurable_toWeak.aemeasurable hmeas_w]
                change ∫ x, ((fun y : WeakBilin (innerₗ H) ↦ ‖(toWeak H).symm y‖ ^ 2) ∘
                  toWeak H) x ∂((μs (φ i) : ProbabilityMeasure H) : Measure H) = _
                rw [heq_f, secondMomentSq_def]
            _ ≤ M := hμ_le (φ i)
        have hp_le_M : ∫ y, gk_bcf y ∂(p : Measure (WeakBilin (innerₗ H))) ≤ M :=
          le_of_tendsto hlim_k (.of_forall hbd_i)
        change ∫⁻ y, ENNReal.ofReal (gk_bcf y) ∂(p : Measure (WeakBilin (innerₗ H))) ≤
          ENNReal.ofReal M
        rw [← ofReal_integral_eq_lintegral_ofReal (gk_bcf.integrable _)
          (.of_forall fun y ↦ hg_nonneg k y)]
        exact ENNReal.ofReal_le_ofReal hp_le_M
      have hmct :
          Tendsto (fun k ↦ ∫⁻ y, ENNReal.ofReal (g k y) ∂(p : Measure (WeakBilin (innerₗ H))))
            atTop (𝓝 (∫⁻ y, ENNReal.ofReal (‖(toWeak H).symm y‖ ^ 2)
              ∂(p : Measure (WeakBilin (innerₗ H))))) :=
        lintegral_tendsto_of_tendsto_of_monotone
          (fun k ↦ (hg_cont k).measurable.ennreal_ofReal.aemeasurable)
          (.of_forall fun y a b hab ↦ ENNReal.ofReal_le_ofReal (hg_mono y hab))
          (.of_forall fun y ↦ ENNReal.continuous_ofReal.tendsto _ |>.comp (hg_tendsto y))
      have hsup_le :
          ∫⁻ y, ENNReal.ofReal (‖(toWeak H).symm y‖ ^ 2) ∂(p : Measure (WeakBilin (innerₗ H))) ≤
            ENNReal.ofReal M :=
        le_of_tendsto hmct (.of_forall hle_M)
      rw [hlint_eq]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup_le
    let μ : TauCeti.WassersteinSpace 2 H := TauCeti.WassersteinSpace.mk μ_prob hfin_mom
    refine ⟨μ, φ, hφ_mono, ?_⟩
    rw [tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove]
    refine ⟨?_, ⟨M, by rintro _ ⟨i, rfl⟩; exact hμ_le (φ i)⟩⟩
    have hμ_weak : toWeakProbabilityMeasure μ = p := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [toWeakProbabilityMeasure_def]
      simpa [μ] using hmap_toWeak
    rwa [hμ_weak]

end WeakCompactness

end Papers.arxiv_2411_06838
