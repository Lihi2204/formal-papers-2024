module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Francis C. Motta, Kevin McGoff, Breschine
Cummins, and Steven B. Haase, "Generalized Measures of Population Synchrony", arXiv:2406.15987
(v1), https://arxiv.org/abs/2406.15987v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Papers.arxiv_2406_15987.Defs

/-!
# Generalized Measures of Population Synchrony: Structural Properties

Fundamental properties of population synchrony from Section 3 and
Appendices A–D of Francis C. Motta, Kevin McGoff, Breschine Cummins, and Steven B. Haase,
*Generalized Measures of Population Synchrony* (`arXiv:2406.15987v1`).

## Main declarations

- `Papers.arxiv_2406_15987.continuous_frechetVariance` and
  `Papers.arxiv_2406_15987.continuous_populationSynchrony`: weak$^*$ continuity of
  $\mathrm{Var}_{(M, d)}$ and $F_{(M, d)}$ on $\mathcal{P}(M)$ for compact $(M, d)$
  (Proposition 1, Appendix A).
- `Papers.arxiv_2406_15987.exists_maximizer_frechetVariance` and
  `Papers.arxiv_2406_15987.exists_populationSynchrony_eq_zero`: attainment of the
  maximal Fréchet variance $\nu_{(M, d)}^2$ and zero synchrony on compact Borel metric spaces.
- `Papers.arxiv_2406_15987.frechetVariance_eq_zero_iff` and
  `Papers.arxiv_2406_15987.populationSynchrony_eq_one_iff`: characterization of zero
  Fréchet variance and unit synchrony ($F_{(M, d)}(\pi) = 1 \iff \exists \alpha,
  \pi = \delta_\alpha$), together with
  `Papers.arxiv_2406_15987.populationSynchrony_mem_Icc` ($0 \le F \le 1$)
  (Proposition 2, Appendix B).
- `Papers.arxiv_2406_15987.RescaledMetric` and
  `Papers.arxiv_2406_15987.populationSynchrony_rescaledMetric`: invariance of $F_{(M, d)}$
  under positive metric rescaling $d_\lambda(x, y) = \lambda d(x, y)$ for $\lambda > 0$
  (Proposition 3, Appendix C).
- `Papers.arxiv_2406_15987.abs_sqrt_frechetVariance_sub_le`,
  `Papers.arxiv_2406_15987.abs_syncNormConst_sub_le`, and
  `Papers.arxiv_2406_15987.abs_populationSynchrony_sub_le`: quantization and
  state-approximation bound
  $|F_{(M, d)}(\pi) - F_{(X, d)}(g_* \pi)| \le 3\epsilon / \nu_{(M, d)}$
  (Proposition 4, Appendix D).

## Source correspondence

- Proposition 1 (`\label{prop:continuity}`, Appendix A `\label{app:proof_continuity}`):
  `continuous_frechetVariance`, `continuous_populationSynchrony`,
  `tendsto_populationSynchrony_of_tendsto`.
- Section 3.2 & Proposition 2 (`\label{prop:vardelta}`, Appendix B `\label{app:vardelta}`):
  `exists_maximizer_frechetVariance`, `exists_populationSynchrony_eq_zero`,
  `frechetVariance_dirac`, `frechetVariance_eq_zero_iff`, `populationSynchrony_mem_Icc`,
  `populationSynchrony_eq_one_iff`.
- Proposition 3 (`\label{prop:metric_rescale}`, Appendix C `\label{app:metric_rescale}`):
  `RescaledMetric`, `frechetVariance_rescaledMetric`, `syncNormConst_rescaledMetric`,
  `populationSynchrony_rescaledMetric`.
- Proposition 4 (`\label{prop:approximability}`, Appendix D `\label{app:approximability}`):
  `abs_sqrt_frechetVariance_sub_le`, `abs_syncNormConst_sub_le`,
  `abs_populationSynchrony_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_15987

section Continuity

variable {M : Type*} [PseudoMetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M]

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.inf' hs (f · x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have h_eq : (fun x ↦ (Finset.cons a s ha).inf' _ (f · x)) =
        fun x ↦ f a x ⊓ s.inf' hs (f · x) :=
      funext fun x ↦ Finset.inf'_cons hs (f · x)
    rw [h_eq]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma abs_integral_dist_sq_sub_le (μ : Measure M) [IsProbabilityMeasure μ] (α β : M) :
    |∫ x, dist x β ^ 2 ∂μ - ∫ x, dist x α ^ 2 ∂μ| ≤
      (2 * Metric.diam (Set.univ : Set M) + 1) * dist β α := by
  let D := Metric.diam (Set.univ : Set M)
  let C := 2 * D + 1
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hC : 0 < C := by positivity
  rw [← integral_sub (integrable_dist_sq μ β) (integrable_dist_sq μ α)]
  have hpt : ∀ x : M, |dist x β ^ 2 - dist x α ^ 2| ≤ C * dist β α := fun x ↦ by
    have h1 : |dist x β - dist x α| ≤ dist β α := by
      simpa [dist_comm] using abs_dist_sub_le β α x
    have h2 : dist x β + dist x α ≤ 2 * D := by
      have hb : dist x β ≤ D := Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
        (Set.mem_univ x) (Set.mem_univ β)
      have ha : dist x α ≤ D := Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
        (Set.mem_univ x) (Set.mem_univ α)
      linarith
    have hnn : 0 ≤ dist x β + dist x α := add_nonneg dist_nonneg dist_nonneg
    calc |dist x β ^ 2 - dist x α ^ 2|
        = (dist x β + dist x α) * |dist x β - dist x α| := by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg hnn]
      _ ≤ (2 * D) * dist β α := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ ≤ C * dist β α := by nlinarith [dist_nonneg (x := β) (y := α)]
  calc |∫ x, (dist x β ^ 2 - dist x α ^ 2) ∂μ|
      ≤ ∫ x, |dist x β ^ 2 - dist x α ^ 2| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, C * dist β α ∂μ :=
        integral_mono ((integrable_dist_sq μ β).sub (integrable_dist_sq μ α)).norm
          (integrable_const _) hpt
    _ = C * dist β α := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- On a compact pseudometric space, the Fréchet variance `π ↦ frechetVariance π` is continuous
with respect to the weak$^*$ topology on `ProbabilityMeasure M` (Appendix A). -/
theorem continuous_frechetVariance :
    Continuous fun π : ProbabilityMeasure M ↦ frechetVariance (π : Measure M) := by
  rcases isEmpty_or_nonempty M with hE | hNE
  · exact continuous_iff_continuousAt.2 fun π ↦
      False.elim (hE.false (nonempty_of_isProbabilityMeasure (π : Measure M)).some)
  · obtain ⟨x₀⟩ := hNE
    have : Nonempty M := ⟨x₀⟩
    refine continuous_iff_continuousAt.2 fun π₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let D := Metric.diam (Set.univ : Set M)
    let C := 2 * D + 1
    have hD : 0 ≤ D := Metric.diam_nonneg
    have hC : 0 < C := by positivity
    let δ := ε / (3 * C)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun α : M ↦ Metric.ball α δ)
      (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self hδ⟩)
    have hx₀ : x₀ ∈ ⋃ α ∈ s, Metric.ball α δ := hs_cov (Set.mem_univ x₀)
    rcases Set.mem_iUnion₂.1 hx₀ with ⟨α₀, hα₀s, _⟩
    have hs : s.Nonempty := ⟨α₀, hα₀s⟩
    let g : ProbabilityMeasure M → ℝ :=
      fun π ↦ s.inf' hs fun β ↦ ∫ x, dist x β ^ 2 ∂(π : Measure M)
    have hg_cont : Continuous g := by
      refine continuous_finset_inf' s hs _ fun β _ ↦ ?_
      exact ProbabilityMeasure.continuous_integral_continuousMap
        (⟨fun x : M ↦ dist x β ^ 2, (continuous_id.dist continuous_const).pow 2⟩ : C(M, ℝ))
    have happrox :
        ∀ π : ProbabilityMeasure M, |frechetVariance (π : Measure M) - g π| ≤ ε / 3 := by
      intro π
      rw [abs_le]
      constructor
      · have hle : g π - ε / 3 ≤ frechetVariance (π : Measure M) := by
          rw [frechetVariance_def]
          refine le_ciInf fun α ↦ ?_
          rcases Set.mem_iUnion₂.1 (hs_cov (Set.mem_univ α)) with ⟨β, hβs, hβα⟩
          have hdist : dist β α < δ := by simpa [dist_comm] using Metric.mem_ball.1 hβα
          have hlip := abs_integral_dist_sq_sub_le (π : Measure M) α β
          have hdiff : ∫ x, dist x β ^ 2 ∂(π : Measure M) -
              ∫ x, dist x α ^ 2 ∂(π : Measure M) ≤ C * dist β α :=
            (le_abs_self _).trans hlip
          have hCδ : C * dist β α ≤ ε / 3 := by
            calc C * dist β α
                ≤ C * δ := mul_le_mul_of_nonneg_left hdist.le hC.le
              _ = ε / 3 := by
                  dsimp [δ]
                  field_simp [hC.ne']
          have hginf : g π ≤ ∫ x, dist x β ^ 2 ∂(π : Measure M) :=
            Finset.inf'_le (f := fun β ↦ ∫ x, dist x β ^ 2 ∂(π : Measure M)) hβs
          linarith
        linarith
      · have hle : frechetVariance (π : Measure M) ≤ g π :=
          Finset.le_inf' hs _ fun β _ ↦ frechetVariance_le_integral (π : Measure M) β
        linarith
    filter_upwards [(hg_cont.tendsto π₀).eventually
      (Metric.ball_mem_nhds (g π₀) (by positivity : 0 < ε / 3))] with π hπ
    have hg_dist : |g π - g π₀| < ε / 3 := by simpa [Real.dist_eq] using hπ
    rw [Real.dist_eq]
    calc |frechetVariance (π : Measure M) - frechetVariance (π₀ : Measure M)|
        = |(frechetVariance (π : Measure M) - g π) + (g π - g π₀) +
            (g π₀ - frechetVariance (π₀ : Measure M))| := by ring_nf
      _ ≤ |frechetVariance (π : Measure M) - g π| + |g π - g π₀| +
            |g π₀ - frechetVariance (π₀ : Measure M)| := by
          calc |(frechetVariance (π : Measure M) - g π) + (g π - g π₀) +
                  (g π₀ - frechetVariance (π₀ : Measure M))|
              ≤ |(frechetVariance (π : Measure M) - g π) + (g π - g π₀)| +
                  |g π₀ - frechetVariance (π₀ : Measure M)| := abs_add_le _ _
            _ ≤ |frechetVariance (π : Measure M) - g π| + |g π - g π₀| +
                  |g π₀ - frechetVariance (π₀ : Measure M)| := by
                gcongr
                exact abs_add_le _ _
      _ ≤ ε / 3 + |g π - g π₀| + ε / 3 := by
          have h0 : |g π₀ - frechetVariance (π₀ : Measure M)| ≤ ε / 3 := by
            rw [abs_sub_comm]
            exact happrox π₀
          gcongr
          exact happrox π
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

/-- On a compact pseudometric space, population synchrony `π ↦ populationSynchrony π` is
continuous with respect to the weak$^*$ topology on `ProbabilityMeasure M`
(Proposition 1). -/
theorem continuous_populationSynchrony :
    Continuous fun π : ProbabilityMeasure M ↦ populationSynchrony (π : Measure M) := by
  have heq : (fun π : ProbabilityMeasure M ↦ populationSynchrony (π : Measure M)) =
      fun π : ProbabilityMeasure M ↦
        if syncNormConst M = 0 then (1 : ℝ)
        else 1 - Real.sqrt (frechetVariance (π : Measure M)) / syncNormConst M :=
    funext fun π ↦ populationSynchrony_def (π : Measure M)
  rw [heq]
  split_ifs
  · exact continuous_const
  · exact continuous_const.sub ((continuous_frechetVariance.sqrt).div_const _)

/-- Weak$^*$ convergence of probability measures on a compact pseudometric space implies
convergence of their population synchronies (Section 3.1, line 324). -/
theorem tendsto_populationSynchrony_of_tendsto {ι : Type*} {l : Filter ι}
    {πs : ι → ProbabilityMeasure M} {π : ProbabilityMeasure M}
    (h : Tendsto πs l (𝓝 π)) :
    Tendsto (fun i ↦ populationSynchrony (πs i : Measure M)) l
      (𝓝 (populationSynchrony (π : Measure M))) :=
  (continuous_populationSynchrony.tendsto π).comp h

end Continuity

section Interpretability

/-- On a nonempty compact Borel metric space, there exists a probability measure `π*` maximizing
the Fréchet variance and achieving `syncNormConst M` (Section 3.2, line 327). -/
theorem exists_maximizer_frechetVariance {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] [MeasurableSpace M] [BorelSpace M] :
    ∃ π_star : ProbabilityMeasure M,
      (∀ π : ProbabilityMeasure M, frechetVariance (π : Measure M) ≤
        frechetVariance (π_star : Measure M)) ∧
      Real.sqrt (frechetVariance (π_star : Measure M)) = syncNormConst M := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hneProb : Nonempty (ProbabilityMeasure M) := ⟨⟨Measure.dirac x₀, inferInstance⟩⟩
  have hne : (Set.univ : Set (ProbabilityMeasure M)).Nonempty :=
    ⟨⟨Measure.dirac x₀, inferInstance⟩, Set.mem_univ _⟩
  obtain ⟨π_star, -, hmax⟩ := isCompact_univ.exists_isMaxOn hne
    continuous_frechetVariance.continuousOn
  have hle : ∀ π : ProbabilityMeasure M,
      frechetVariance (π : Measure M) ≤ frechetVariance (π_star : Measure M) :=
    fun π ↦ hmax (Set.mem_univ π)
  refine ⟨π_star, hle, le_antisymm (sqrt_frechetVariance_le_syncNormConst π_star) ?_⟩
  rw [syncNormConst_def]
  exact ciSup_le fun π ↦ Real.sqrt_le_sqrt (hle π)

/-- On a compact Borel metric space with at least two points, there exists a maximally
asynchronous probability measure `π*` with `populationSynchrony π* = 0` (Section 2, line 238). -/
theorem exists_populationSynchrony_eq_zero {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nontrivial M] [MeasurableSpace M] [BorelSpace M] :
    ∃ π_star : ProbabilityMeasure M, populationSynchrony (π_star : Measure M) = 0 := by
  obtain ⟨π_star, _, hsqrt⟩ := exists_maximizer_frechetVariance (M := M)
  refine ⟨π_star, ?_⟩
  rw [populationSynchrony_eq_one_sub, hsqrt, div_self syncNormConst_ne_zero_of_nontrivial,
    sub_self]

/-- Every Dirac measure has zero Fréchet variance. -/
theorem frechetVariance_dirac {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (α : M) :
    frechetVariance (Measure.dirac α : Measure M) = 0 := by
  refine le_antisymm ?_ (frechetVariance_nonneg _)
  have hcont : Continuous fun x : M ↦ dist x α ^ 2 := by fun_prop
  have hmeas : Measurable fun x : M ↦ ENNReal.ofReal (dist x α ^ 2) :=
    hcont.measurable.ennreal_ofReal
  have hint : ∫ x, dist x α ^ 2 ∂(Measure.dirac α) = 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hcont.measurable.aestronglyMeasurable,
      lintegral_dirac' (f := fun x : M ↦ ENNReal.ofReal (dist x α ^ 2)) α hmeas]
    simp
  exact (frechetVariance_le_integral _ α).trans_eq hint

/-- On a compact metric space, a probability measure has zero Fréchet variance if and only if it
is a Dirac delta distribution (Proposition 2, Appendix B). -/
theorem frechetVariance_eq_zero_iff {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (π : ProbabilityMeasure M) :
    frechetVariance (π : Measure M) = 0 ↔ ∃ α : M, (π : Measure M) = Measure.dirac α := by
  constructor
  · intro hzero
    have hne : Nonempty M := nonempty_of_isProbabilityMeasure (π : Measure M)
    obtain ⟨α, hα⟩ := exists_frechetBarycenter (π : Measure M)
    rw [hzero] at hα
    have hae : (fun x : M ↦ dist x α ^ 2) =ᵐ[(π : Measure M)] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        (integrable_dist_sq (π : Measure M) α)).1 hα.symm
    have hcompl : (π : Measure M) ({α}ᶜ) = 0 := by
      have hset : ({α}ᶜ : Set M) = {x : M | dist x α ^ 2 ≠ 0} := by
        ext x
        simp [dist_eq_zero]
      rw [hset]
      exact hae
    refine ⟨α, Measure.ext fun s hs ↦ ?_⟩
    by_cases hαs : α ∈ s
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hαs, Pi.one_apply]
      have hsub : sᶜ ⊆ ({α}ᶜ : Set M) := Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hαs)
      have hsc : (π : Measure M) sᶜ = 0 := measure_mono_null hsub hcompl
      have hprob := measure_add_measure_compl (μ := (π : Measure M)) hs
      rw [hsc, add_zero, measure_univ] at hprob
      exact hprob
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hαs]
      have hsub : s ⊆ ({α}ᶜ : Set M) := Set.subset_compl_singleton_iff.2 hαs
      exact measure_mono_null hsub hcompl
  · rintro ⟨α, hα⟩
    rw [hα, frechetVariance_dirac]

/-- On a compact pseudometric space, population synchrony always lies in `[0, 1]`. -/
theorem populationSynchrony_mem_Icc {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (π : ProbabilityMeasure M) :
    populationSynchrony (π : Measure M) ∈ Set.Icc 0 1 := by
  rw [populationSynchrony_def]
  split_ifs with h0
  · exact ⟨zero_le_one, le_rfl⟩
  · have hpos : 0 < syncNormConst M := lt_of_le_of_ne syncNormConst_nonneg (Ne.symm h0)
    have hle : Real.sqrt (frechetVariance (π : Measure M)) ≤ syncNormConst M :=
      sqrt_frechetVariance_le_syncNormConst π
    refine ⟨?_, ?_⟩
    · have hdiv : Real.sqrt (frechetVariance (π : Measure M)) / syncNormConst M ≤ 1 :=
        (div_le_one hpos).2 hle
      linarith
    · have hdiv : 0 ≤ Real.sqrt (frechetVariance (π : Measure M)) / syncNormConst M :=
        div_nonneg (Real.sqrt_nonneg _) hpos.le
      linarith

/-- On a compact metric space, a probability measure has synchrony `1` if and only if it is a
Dirac delta distribution (Section 2, line 238; Section 3.2, line 327). -/
theorem populationSynchrony_eq_one_iff {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (π : ProbabilityMeasure M) :
    populationSynchrony (π : Measure M) = 1 ↔ ∃ α : M, (π : Measure M) = Measure.dirac α := by
  rw [populationSynchrony_def]
  split_ifs with h0
  · constructor
    · intro _
      have hne : Nonempty M := nonempty_of_isProbabilityMeasure (π : Measure M)
      obtain ⟨α⟩ := hne
      have hsub : Subsingleton M := by
        by_contra hnot
        rw [not_subsingleton_iff_nontrivial] at hnot
        exact syncNormConst_ne_zero_of_nontrivial h0
      refine ⟨α, Measure.ext fun s hs ↦ ?_⟩
      by_cases hαs : α ∈ s
      · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x α ▸ hαs
        rw [hs_univ, measure_univ, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_of_mem (Set.mem_univ α), Pi.one_apply]
      · have hs_empty : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
          hαs (Subsingleton.elim x α ▸ hx)
        rw [hs_empty, measure_empty, Measure.dirac_apply' _ MeasurableSet.empty,
          Set.indicator_of_notMem (Set.notMem_empty α)]
    · intro _
      rfl
  · constructor
    · intro h1
      have hdiv : Real.sqrt (frechetVariance (π : Measure M)) / syncNormConst M = 0 := by linarith
      rcases div_eq_zero_iff.1 hdiv with hsqrt | hnu
      · have hvar : frechetVariance (π : Measure M) = 0 := by
          have hsq : Real.sqrt (frechetVariance (π : Measure M)) ^ 2 = 0 := by simp [hsqrt]
          rwa [Real.sq_sqrt (frechetVariance_nonneg (π : Measure M))] at hsq
        exact (frechetVariance_eq_zero_iff π).1 hvar
      · exact False.elim (h0 hnu)
    · rintro ⟨α, hα⟩
      rw [hα, frechetVariance_dirac]
      simp

end Interpretability

section MetricRescaling

/-- Type wrapper equipping `M` with the rescaled metric `d_λ(x, y) = λ * d(x, y)`
(Proposition 3). -/
@[ext]
structure RescaledMetric (_lam : ℝ) (M : Type*) where
  /-- Underlying point in `M`. -/
  val : M

/-- Equivalence between `M` and `RescaledMetric lam M`. -/
def rescaledMetricEquiv (lam : ℝ) (M : Type*) : M ≃ RescaledMetric lam M where
  toFun := RescaledMetric.mk
  invFun := RescaledMetric.val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem rescaledMetricEquiv_apply (lam : ℝ) {M : Type*} (x : M) :
    rescaledMetricEquiv lam M x = RescaledMetric.mk x := by
  rfl

@[simp]
theorem rescaledMetricEquiv_symm_apply (lam : ℝ) {M : Type*} (x : RescaledMetric lam M) :
    (rescaledMetricEquiv lam M).symm x = x.val := by
  rfl

instance instMeasurableSpaceRescaledMetric (lam : ℝ) (M : Type*) [MeasurableSpace M] :
    MeasurableSpace (RescaledMetric lam M) :=
  MeasurableSpace.comap RescaledMetric.val ‹_›

/-- Measurable equivalence between `M` and `RescaledMetric lam M`. -/
def rescaledMetricMeasurableEquiv (lam : ℝ) (M : Type*) [MeasurableSpace M] :
    M ≃ᵐ RescaledMetric lam M where
  toEquiv := rescaledMetricEquiv lam M
  measurable_toFun := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    exact ht
  measurable_invFun := measurable_iff_comap_le.2 le_rfl

instance instPseudoMetricSpaceRescaledMetric {lam : ℝ} [Fact (0 < lam)] {M : Type*}
    [PseudoMetricSpace M] : PseudoMetricSpace (RescaledMetric lam M) where
  dist x y := lam * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z := by
    have hlam : 0 < lam := Fact.out
    calc lam * dist x.val z.val
        ≤ lam * (dist x.val y.val + dist y.val z.val) :=
          mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hlam.le
      _ = lam * dist x.val y.val + lam * dist y.val z.val := mul_add _ _ _
  edist x y := ENNReal.ofReal lam * edist x.val y.val
  edist_dist x y := by
    have hlam : 0 < lam := Fact.out
    simp [edist_dist, ENNReal.ofReal_mul hlam.le]

@[simp]
theorem dist_rescaledMetric {lam : ℝ} [Fact (0 < lam)] {M : Type*} [PseudoMetricSpace M]
    (x y : RescaledMetric lam M) :
    dist x y = lam * dist x.val y.val := by
  rfl

instance instMetricSpaceRescaledMetric {lam : ℝ} [Fact (0 < lam)] {M : Type*} [MetricSpace M] :
    MetricSpace (RescaledMetric lam M) where
  eq_of_dist_eq_zero {x y} h := by
    have hlam : 0 < lam := Fact.out
    change lam * dist x.val y.val = 0 at h
    rcases mul_eq_zero.1 h with h0 | hd
    · exact False.elim (hlam.ne' h0)
    · exact RescaledMetric.ext (eq_of_dist_eq_zero hd)

/-- Homeomorphism between `M` and `RescaledMetric lam M` when `0 < lam`. -/
def rescaledMetricHomeomorph {lam : ℝ} [Fact (0 < lam)] {M : Type*} [PseudoMetricSpace M] :
    M ≃ₜ RescaledMetric lam M where
  toEquiv := rescaledMetricEquiv lam M
  continuous_toFun := by
    have hlam : 0 < lam := Fact.out
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / lam, div_pos hε hlam, fun y hy ↦ ?_⟩
    rw [dist_rescaledMetric]
    exact (lt_div_iff₀' hlam).1 hy
  continuous_invFun := by
    have hlam : 0 < lam := Fact.out
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨lam * ε, mul_pos hlam hε, fun y hy ↦ ?_⟩
    rw [dist_rescaledMetric] at hy
    exact lt_of_mul_lt_mul_left hy hlam.le

instance instCompactSpaceRescaledMetric {lam : ℝ} [Fact (0 < lam)] {M : Type*}
    [PseudoMetricSpace M] [CompactSpace M] :
    CompactSpace (RescaledMetric lam M) :=
  rescaledMetricHomeomorph.compactSpace

instance instOpensMeasurableSpaceRescaledMetric {lam : ℝ} [Fact (0 < lam)] {M : Type*}
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] :
    OpensMeasurableSpace (RescaledMetric lam M) where
  borel_le := by
    rw [borel, MeasurableSpace.generateFrom_le_iff]
    intro s hs
    have hopen : IsOpen (rescaledMetricHomeomorph (lam := lam) ⁻¹' s) :=
      hs.preimage rescaledMetricHomeomorph.continuous
    refine ⟨rescaledMetricHomeomorph (lam := lam) ⁻¹' s, hopen.measurableSet, ?_⟩
    ext ⟨x⟩
    rfl

instance instBorelSpaceRescaledMetric {lam : ℝ} [Fact (0 < lam)] {M : Type*}
    [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M] :
    BorelSpace (RescaledMetric lam M) where
  measurable_eq := by
    refine le_antisymm ?_ OpensMeasurableSpace.borel_le
    change MeasurableSpace.comap RescaledMetric.val ‹MeasurableSpace M› ≤
      borel (RescaledMetric lam M)
    rw [‹BorelSpace M›.measurable_eq, borel, borel, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨U, hU, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      (hU.preimage (rescaledMetricHomeomorph (lam := lam)).symm.continuous)

/-- Rescaling the metric by `λ > 0` scales `frechetVariance` by `λ^2` (Appendix C). -/
theorem frechetVariance_rescaledMetric (lam : ℝ) [Fact (0 < lam)] {M : Type*}
    [PseudoMetricSpace M] [MeasurableSpace M] (μ : Measure M) :
    frechetVariance (μ.map (rescaledMetricMeasurableEquiv lam M)) =
      lam ^ 2 * frechetVariance μ := by
  have hlam : 0 < lam := Fact.out
  rw [frechetVariance_def, frechetVariance_def]
  rcases isEmpty_or_nonempty M with hE | hNE
  · have hER : IsEmpty (RescaledMetric lam M) := ⟨fun x ↦ hE.false x.val⟩
    simp
  · have hNER : Nonempty (RescaledMetric lam M) := ⟨⟨hNE.some⟩⟩
    have hint (α : M) :
        ∫ y, dist y (RescaledMetric.mk α) ^ 2 ∂(μ.map (rescaledMetricMeasurableEquiv lam M)) =
          lam ^ 2 * ∫ x, dist x α ^ 2 ∂μ := by
      rw [integral_map_equiv (rescaledMetricMeasurableEquiv lam M)
        (fun y : RescaledMetric lam M ↦ dist y ⟨α⟩ ^ 2)]
      change ∫ x, dist (RescaledMetric.mk x) (RescaledMetric.mk α) ^ 2 ∂μ = _
      simp_rw [dist_rescaledMetric, mul_pow]
      exact integral_const_mul (lam ^ 2) _
    rw [← (rescaledMetricEquiv lam M).iInf_comp]
    simp_rw [hint]
    exact (Real.mul_iInf_of_nonneg (sq_nonneg lam)
      (fun α : M ↦ ∫ x, dist x α ^ 2 ∂μ)).symm

/-- Rescaling the metric by `λ > 0` scales `syncNormConst` by `λ` (Appendix C). -/
theorem syncNormConst_rescaledMetric (lam : ℝ) [Fact (0 < lam)] {M : Type*}
    [PseudoMetricSpace M] [MeasurableSpace M] :
    syncNormConst (RescaledMetric lam M) = lam * syncNormConst M := by
  have hlam : 0 < lam := Fact.out
  let e := rescaledMetricMeasurableEquiv lam M
  let mapProb : ProbabilityMeasure M ≃ ProbabilityMeasure (RescaledMetric lam M) :=
    { toFun := fun π ↦
        ⟨(π : Measure M).map e, ⟨by
          rw [Measure.map_apply e.measurable MeasurableSet.univ]
          simp⟩⟩
      invFun := fun ρ ↦
        ⟨(ρ : Measure (RescaledMetric lam M)).map e.symm, ⟨by
          rw [Measure.map_apply e.symm.measurable MeasurableSet.univ]
          simp⟩⟩
      left_inv := fun π ↦ Subtype.ext <| by
        change ((π : Measure M).map e).map e.symm = (π : Measure M)
        rw [Measure.map_map e.symm.measurable e.measurable]
        simp
      right_inv := fun ρ ↦ Subtype.ext <| by
        change ((ρ : Measure (RescaledMetric lam M)).map e.symm).map e =
          (ρ : Measure (RescaledMetric lam M))
        rw [Measure.map_map e.measurable e.symm.measurable]
        simp }
  rw [syncNormConst_def, syncNormConst_def, ← mapProb.iSup_comp]
  have hterm : ∀ π : ProbabilityMeasure M,
      Real.sqrt (frechetVariance ((mapProb π : ProbabilityMeasure (RescaledMetric lam M)) :
        Measure (RescaledMetric lam M))) =
        lam * Real.sqrt (frechetVariance (π : Measure M)) := fun π ↦ by
    change Real.sqrt (frechetVariance ((π : Measure M).map e)) = _
    rw [frechetVariance_rescaledMetric lam (π : Measure M),
      Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  simp_rw [hterm]
  exact (Real.mul_iSup_of_nonneg hlam.le
    (fun π : ProbabilityMeasure M ↦ Real.sqrt (frechetVariance (π : Measure M)))).symm

/-- Population synchrony is invariant under positive metric rescaling `d_λ(x, y) = λ * d(x, y)`
for `λ > 0` (Proposition 3, Appendix C). -/
theorem populationSynchrony_rescaledMetric (lam : ℝ) [Fact (0 < lam)] {M : Type*}
    [PseudoMetricSpace M] [MeasurableSpace M] (μ : Measure M) :
    populationSynchrony (μ.map (rescaledMetricMeasurableEquiv lam M)) =
      populationSynchrony μ := by
  have hlam : 0 < lam := Fact.out
  rw [populationSynchrony_eq_one_sub, populationSynchrony_eq_one_sub,
    frechetVariance_rescaledMetric lam μ, syncNormConst_rescaledMetric lam,
    Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le,
    mul_div_mul_left _ _ hlam.ne']

end MetricRescaling

section Approximability

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M]

private lemma integrable_of_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hbdd : ∀ x, |f x| ≤ C) :
    Integrable f μ := by
  refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using hbdd x

private lemma sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {u v : Ω → ℝ}
    (hu2 : Integrable (fun x ↦ u x ^ 2) μ) (hv2 : Integrable (fun x ↦ v x ^ 2) μ)
    (huv : Integrable (fun x ↦ u x * v x) μ) :
    Real.sqrt (∫ x, (u x + v x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, u x ^ 2 ∂μ) + Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  set A := Real.sqrt (∫ x, u x ^ 2 ∂μ)
  set B := Real.sqrt (∫ x, v x ^ 2 ∂μ)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∫ x, u x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB2 : B ^ 2 = ∫ x, v x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hexp : ∫ x, (u x + v x) ^ 2 ∂μ =
      (∫ x, u x ^ 2 ∂μ) + 2 * (∫ x, u x * v x ∂μ) + (∫ x, v x ^ 2 ∂μ) := by
    have hfun : (fun x ↦ (u x + v x) ^ 2) =
        fun x ↦ (u x ^ 2 + 2 * (u x * v x)) + v x ^ 2 := by
      ext x
      ring
    have h12 : Integrable (fun x ↦ u x ^ 2 + 2 * (u x * v x)) μ :=
      hu2.add (huv.const_mul 2)
    rw [hfun, integral_add h12 hv2, integral_add hu2 (huv.const_mul 2), integral_const_mul]
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hu_zero : (fun x ↦ u x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hu2).1
        (by rw [← hA2, ← hA_eq]; norm_num)
    have huv_zero : (fun x ↦ u x * v x) =ᵐ[μ] 0 := by
      filter_upwards [hu_zero] with x hx
      have hux : u x = 0 := sq_eq_zero_iff.1 hx
      simp [hux]
    rw [hexp, integral_eq_zero_of_ae hu_zero, integral_eq_zero_of_ae huv_zero, ← hA_eq]
    simp [B]
  · rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
    · have hv_zero : (fun x ↦ v x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hv2).1
          (by rw [← hB2, ← hB_eq]; norm_num)
      have huv_zero : (fun x ↦ u x * v x) =ᵐ[μ] 0 := by
        filter_upwards [hv_zero] with x hx
        have hvx : v x = 0 := sq_eq_zero_iff.1 hx
        simp [hvx]
      rw [hexp, integral_eq_zero_of_ae hv_zero, integral_eq_zero_of_ae huv_zero, ← hB_eq]
      simp [A]
    · have hpt : ∀ x : Ω, 2 * A * B * (u x * v x) ≤ B ^ 2 * u x ^ 2 + A ^ 2 * v x ^ 2 :=
        fun x ↦ by nlinarith [sq_nonneg (B * u x - A * v x)]
      have hint_le : 2 * A * B * ∫ x, u x * v x ∂μ ≤ B ^ 2 * A ^ 2 + A ^ 2 * B ^ 2 := by
        calc 2 * A * B * ∫ x, u x * v x ∂μ
            = ∫ x, 2 * A * B * (u x * v x) ∂μ := (integral_const_mul _ _).symm
          _ ≤ ∫ x, (B ^ 2 * u x ^ 2 + A ^ 2 * v x ^ 2) ∂μ :=
              integral_mono (huv.const_mul _) ((hu2.const_mul _).add (hv2.const_mul _)) hpt
          _ = B ^ 2 * (∫ x, u x ^ 2 ∂μ) + A ^ 2 * (∫ x, v x ^ 2 ∂μ) := by
              rw [integral_add (hu2.const_mul _) (hv2.const_mul _),
                integral_const_mul, integral_const_mul]
          _ = B ^ 2 * A ^ 2 + A ^ 2 * B ^ 2 := by rw [hA2, hB2]
      have hprod : ∫ x, u x * v x ∂μ ≤ A * B := by
        have hAB : 0 < 2 * A * B := by positivity
        nlinarith
      have hsq_le : ∫ x, (u x + v x) ^ 2 ∂μ ≤ (A + B) ^ 2 := by
        rw [hexp, ← hA2, ← hB2]
        nlinarith
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (add_nonneg hA0 hB0))

private lemma sqrt_integral_le_of_le_add_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    {C : ℝ} (hf_bdd : ∀ x, 0 ≤ f x ∧ f x ≤ C)
    (hh_bdd : ∀ x, 0 ≤ h x ∧ h x ≤ C) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ x, f x ≤ h x + c) :
    Real.sqrt (∫ x, f x ^ 2 ∂μ) ≤ Real.sqrt (∫ x, h x ^ 2 ∂μ) + c := by
  have hf_int : Integrable f μ := integrable_of_bounded μ hf fun x ↦ by
    rw [abs_of_nonneg (hf_bdd x).1]
    exact (hf_bdd x).2
  have hh_int : Integrable h μ := integrable_of_bounded μ hh fun x ↦ by
    rw [abs_of_nonneg (hh_bdd x).1]
    exact (hh_bdd x).2
  have hf2 : Integrable (fun x ↦ f x ^ 2) μ := integrable_of_bounded μ (hf.pow_const 2) fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hf_bdd x).1 (hf_bdd x).2 2
  have hh2 : Integrable (fun x ↦ h x ^ 2) μ := integrable_of_bounded μ (hh.pow_const 2) fun x ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hh_bdd x).1 (hh_bdd x).2 2
  have hc2 : Integrable (fun _ : Ω ↦ c ^ 2) μ := integrable_const _
  have hhc : Integrable (fun x ↦ h x * c) μ := hh_int.mul_const c
  have hsum2 : Integrable (fun x ↦ (h x + c) ^ 2) μ :=
    integrable_of_bounded μ ((hh.add measurable_const).pow_const 2) (C := (C + c) ^ 2) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (add_nonneg (hh_bdd x).1 hc) (by linarith [(hh_bdd x).2]) 2
  have hmono : ∫ x, f x ^ 2 ∂μ ≤ ∫ x, (h x + c) ^ 2 ∂μ := by
    refine integral_mono hf2 hsum2 fun x ↦ ?_
    exact pow_le_pow_left₀ (hf_bdd x).1 (hle x) 2
  have hmink := sqrt_integral_add_sq_le μ hh2 hc2 hhc
  have hconst_sqrt : Real.sqrt (∫ _ : Ω, c ^ 2 ∂μ) = c := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.sqrt_sq hc]
  rw [hconst_sqrt] at hmink
  exact (Real.sqrt_le_sqrt hmono).trans hmink

/-- Quantitative bound on the difference of square-root Fréchet variances under a measurable
`ε`-approximation `g : M → X` (`|Var_{(M, d)}(π)^{1/2} - Var_{(X, d)}(g_* π)^{1/2}| ≤ 2ε`,
Appendix D, Eq. `(D.5)`). -/
theorem abs_sqrt_frechetVariance_sub_le {X : Set M} (hX : IsCompact X) {g : M → X}
    (hg : Measurable g) {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∀ x : M, dist x (g x : M) ≤ ε)
    (π : ProbabilityMeasure M) :
    |Real.sqrt (frechetVariance (π : Measure M)) -
      Real.sqrt (frechetVariance ((π : Measure M).map g))| ≤ 2 * ε := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let μX : Measure X := (π : Measure M).map g
  have hprobX : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ]; simp⟩
  have hneM : Nonempty M := nonempty_of_isProbabilityMeasure (π : Measure M)
  have hneX : Nonempty X := nonempty_of_isProbabilityMeasure μX
  let D := Metric.diam (Set.univ : Set M)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hdiamM : ∀ a b : M, 0 ≤ dist a b ∧ dist a b ≤ D := fun a b ↦
    ⟨dist_nonneg, Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
      (Set.mem_univ a) (Set.mem_univ b)⟩
  rw [abs_le]
  constructor
  · obtain ⟨α, hα⟩ := exists_frechetBarycenter (π : Measure M)
    have h1 : Real.sqrt (frechetVariance μX) ≤
        Real.sqrt (∫ y : X, dist y (g α) ^ 2 ∂μX) :=
      Real.sqrt_le_sqrt (frechetVariance_le_integral μX (g α))
    have hmap : ∫ y : X, dist y (g α) ^ 2 ∂μX =
        ∫ x : M, dist (g x : M) (g α : M) ^ 2 ∂(π : Measure M) := by
      have hm : Measurable fun y : X ↦ dist y (g α) ^ 2 := by
        have hcont : Continuous fun y : X ↦ dist y (g α) ^ 2 :=
          (continuous_id.dist continuous_const).pow 2
        exact hcont.measurable
      rw [integral_map (f := fun y : X ↦ dist y (g α) ^ 2) hg.aemeasurable
        hm.aestronglyMeasurable]
      rfl
    have h2 : Real.sqrt (∫ x : M, dist (g x : M) (g α : M) ^ 2 ∂(π : Measure M)) ≤
        Real.sqrt (∫ x : M, dist x α ^ 2 ∂(π : Measure M)) + 2 * ε := by
      refine sqrt_integral_le_of_le_add_const (π : Measure M)
        ((continuous_id.dist continuous_const).measurable.comp (measurable_subtype_coe.comp hg))
        (continuous_id.dist continuous_const).measurable
        (fun x ↦ hdiamM (g x : M) (g α : M)) (fun x ↦ hdiamM x α) (by positivity) fun x ↦ ?_
      calc dist (g x : M) (g α : M)
          ≤ dist (g x : M) x + dist x α + dist α (g α : M) := by
            calc dist (g x : M) (g α : M)
                ≤ dist (g x : M) α + dist α (g α : M) := dist_triangle _ _ _
              _ ≤ (dist (g x : M) x + dist x α) + dist α (g α : M) := by
                  gcongr
                  exact dist_triangle _ _ _
        _ ≤ ε + dist x α + ε := by
            have h1' : dist (g x : M) x ≤ ε := by simpa [dist_comm] using hdist x
            have h2' : dist α (g α : M) ≤ ε := hdist α
            linarith
        _ = dist x α + 2 * ε := by ring
    change -(2 * ε) ≤ Real.sqrt (frechetVariance (π : Measure M)) - Real.sqrt (frechetVariance μX)
    rw [hmap] at h1
    rw [← hα] at h2
    linarith
  · obtain ⟨y, hy⟩ := exists_frechetBarycenter μX
    have h1 : Real.sqrt (frechetVariance (π : Measure M)) ≤
        Real.sqrt (∫ x : M, dist x (y : M) ^ 2 ∂(π : Measure M)) :=
      Real.sqrt_le_sqrt (frechetVariance_le_integral (π : Measure M) (y : M))
    have hmap : ∫ z : X, dist z y ^ 2 ∂μX =
        ∫ x : M, dist (g x : M) (y : M) ^ 2 ∂(π : Measure M) := by
      have hm : Measurable fun z : X ↦ dist z y ^ 2 := by
        have hcont : Continuous fun z : X ↦ dist z y ^ 2 :=
          (continuous_id.dist continuous_const).pow 2
        exact hcont.measurable
      rw [integral_map (f := fun z : X ↦ dist z y ^ 2) hg.aemeasurable
        hm.aestronglyMeasurable]
      rfl
    have h2 : Real.sqrt (∫ x : M, dist x (y : M) ^ 2 ∂(π : Measure M)) ≤
        Real.sqrt (∫ x : M, dist (g x : M) (y : M) ^ 2 ∂(π : Measure M)) + ε := by
      refine sqrt_integral_le_of_le_add_const (π : Measure M)
        (continuous_id.dist continuous_const).measurable
        ((continuous_id.dist continuous_const).measurable.comp (measurable_subtype_coe.comp hg))
        (fun x ↦ hdiamM x (y : M)) (fun x ↦ hdiamM (g x : M) (y : M)) hε fun x ↦ ?_
      calc dist x (y : M)
          ≤ dist x (g x : M) + dist (g x : M) (y : M) := dist_triangle _ _ _
        _ ≤ ε + dist (g x : M) (y : M) := by gcongr; exact hdist x
        _ = dist (g x : M) (y : M) + ε := add_comm _ _
    change Real.sqrt (frechetVariance (π : Measure M)) - Real.sqrt (frechetVariance μX) ≤ 2 * ε
    rw [hy, hmap]
    linarith

/-- Quantitative bound on the difference of synchrony normalization constants under a measurable
`ε`-approximation `g : M → X` (`|ν_{(M, d)} - ν_{(X, d)}| ≤ ε`, Appendix D, Eq. `(D.8)`). -/
theorem abs_syncNormConst_sub_le {X : Set M} (hX : IsCompact X) {g : M → X}
    (hg : Measurable g) {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∀ x : M, dist x (g x : M) ≤ ε) :
    |syncNormConst M - syncNormConst X| ≤ ε := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let D := Metric.diam (Set.univ : Set M)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hdiamM : ∀ a b : M, 0 ≤ dist a b ∧ dist a b ≤ D := fun a b ↦
    ⟨dist_nonneg, Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
      (Set.mem_univ a) (Set.mem_univ b)⟩
  rcases isEmpty_or_nonempty M with hE | hNE
  · have hEX : IsEmpty X := ⟨fun y ↦ hE.false y.val⟩
    have hempM : IsEmpty (ProbabilityMeasure M) :=
      ⟨fun π ↦ hE.false (nonempty_of_isProbabilityMeasure (π : Measure M)).some⟩
    have hempX : IsEmpty (ProbabilityMeasure X) :=
      ⟨fun π ↦ hEX.false (nonempty_of_isProbabilityMeasure (π : Measure X)).some⟩
    rw [syncNormConst_def, syncNormConst_def, iSup_of_empty', iSup_of_empty']
    simpa
  · obtain ⟨x₀⟩ := hNE
    have : Nonempty M := ⟨x₀⟩
    have : Nonempty X := ⟨g x₀⟩
    have hneProbM : Nonempty (ProbabilityMeasure M) := ⟨⟨Measure.dirac x₀, inferInstance⟩⟩
    have hneProbX : Nonempty (ProbabilityMeasure X) := ⟨⟨Measure.dirac (g x₀), inferInstance⟩⟩
    rw [abs_le]
    constructor
    · have hle : syncNormConst X ≤ syncNormConst M + ε := by
        rw [syncNormConst_def]
        refine ciSup_le fun πX ↦ ?_
        let μM : Measure M := (πX : Measure X).map Subtype.val
        have hprobM : IsProbabilityMeasure μM :=
          ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]; simp⟩
        let πM : ProbabilityMeasure M := ⟨μM, hprobM⟩
        obtain ⟨α, hα⟩ := exists_frechetBarycenter μM
        have h1 : Real.sqrt (frechetVariance (πX : Measure X)) ≤
            Real.sqrt (∫ z : X, dist z (g α) ^ 2 ∂(πX : Measure X)) :=
          Real.sqrt_le_sqrt (frechetVariance_le_integral (πX : Measure X) (g α))
        have hmap : ∫ x : M, dist x α ^ 2 ∂μM =
            ∫ z : X, dist (z : M) α ^ 2 ∂(πX : Measure X) := by
          have hm : Measurable fun x : M ↦ dist x α ^ 2 := by
            have hcont : Continuous fun x : M ↦ dist x α ^ 2 :=
              (continuous_id.dist continuous_const).pow 2
            exact hcont.measurable
          rw [integral_map (f := fun x : M ↦ dist x α ^ 2)
            measurable_subtype_coe.aemeasurable hm.aestronglyMeasurable]
        have h2 : Real.sqrt (∫ z : X, dist z (g α) ^ 2 ∂(πX : Measure X)) ≤
            Real.sqrt (∫ z : X, dist (z : M) α ^ 2 ∂(πX : Measure X)) + ε := by
          refine sqrt_integral_le_of_le_add_const (πX : Measure X)
            ((continuous_id.dist continuous_const).measurable.comp measurable_subtype_coe)
            ((continuous_id.dist continuous_const).measurable.comp measurable_subtype_coe)
            (fun z ↦ hdiamM (z : M) (g α : M)) (fun z ↦ hdiamM (z : M) α) hε fun z ↦ ?_
          calc dist (z : M) (g α : M)
              ≤ dist (z : M) α + dist α (g α : M) := dist_triangle _ _ _
            _ ≤ dist (z : M) α + ε := by gcongr; exact hdist α
        have h3 : Real.sqrt (frechetVariance μM) ≤ syncNormConst M :=
          sqrt_frechetVariance_le_syncNormConst πM
        rw [hα, hmap] at h3
        linarith
      linarith
    · have hle : syncNormConst M ≤ syncNormConst X + ε := by
        rw [syncNormConst_def]
        refine ciSup_le fun π ↦ ?_
        let μX : Measure X := (π : Measure M).map g
        have hprobX : IsProbabilityMeasure μX :=
          ⟨by rw [Measure.map_apply hg MeasurableSet.univ]; simp⟩
        let πX : ProbabilityMeasure X := ⟨μX, hprobX⟩
        obtain ⟨y, hy⟩ := exists_frechetBarycenter μX
        have h1 : Real.sqrt (frechetVariance (π : Measure M)) ≤
            Real.sqrt (∫ x : M, dist x (y : M) ^ 2 ∂(π : Measure M)) :=
          Real.sqrt_le_sqrt (frechetVariance_le_integral (π : Measure M) (y : M))
        have hmap : ∫ z : X, dist z y ^ 2 ∂μX =
            ∫ x : M, dist (g x : M) (y : M) ^ 2 ∂(π : Measure M) := by
          have hm : Measurable fun z : X ↦ dist z y ^ 2 := by
            have hcont : Continuous fun z : X ↦ dist z y ^ 2 :=
              (continuous_id.dist continuous_const).pow 2
            exact hcont.measurable
          rw [integral_map (f := fun z : X ↦ dist z y ^ 2) hg.aemeasurable
            hm.aestronglyMeasurable]
          rfl
        have h2 : Real.sqrt (∫ x : M, dist x (y : M) ^ 2 ∂(π : Measure M)) ≤
            Real.sqrt (∫ x : M, dist (g x : M) (y : M) ^ 2 ∂(π : Measure M)) + ε := by
          refine sqrt_integral_le_of_le_add_const (π : Measure M)
            (continuous_id.dist continuous_const).measurable
            ((continuous_id.dist continuous_const).measurable.comp
              (measurable_subtype_coe.comp hg))
            (fun x ↦ hdiamM x (y : M)) (fun x ↦ hdiamM (g x : M) (y : M)) hε fun x ↦ ?_
          calc dist x (y : M)
              ≤ dist x (g x : M) + dist (g x : M) (y : M) := dist_triangle _ _ _
            _ ≤ ε + dist (g x : M) (y : M) := by gcongr; exact hdist x
            _ = dist (g x : M) (y : M) + ε := add_comm _ _
        have h3 : Real.sqrt (frechetVariance μX) ≤ syncNormConst X :=
          sqrt_frechetVariance_le_syncNormConst πX
        rw [hy, hmap] at h3
        linarith
      linarith

/-- Approximability and state-quantization error bound for population synchrony
(Proposition 4, Appendix D): if `(M, d)` is a compact metric
space with at least two points, `X ⊆ M` is compact, and `g : M → X` is measurable with
`d(x, g(x)) ≤ ε` for all `x ∈ M`, then
$$|F_{(M, d)}(\pi) - F_{(X, d)}(g_* \pi)| \le \frac{3\epsilon}{\nu_{(M, d)}}.$$ -/
theorem abs_populationSynchrony_sub_le [Nontrivial M] {X : Set M} (hX : IsCompact X)
    {g : M → X} (hg : Measurable g) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ∀ x : M, dist x (g x : M) ≤ ε) (π : ProbabilityMeasure M) :
    |populationSynchrony (π : Measure M) - populationSynchrony ((π : Measure M).map g)| ≤
      3 * ε / syncNormConst M := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let μX : Measure X := (π : Measure M).map g
  have hprobX : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ]; simp⟩
  let πX : ProbabilityMeasure X := ⟨μX, hprobX⟩
  have hnu : 0 < syncNormConst M := syncNormConst_pos_of_nontrivial
  let V := Real.sqrt (frechetVariance (π : Measure M))
  let VX := Real.sqrt (frechetVariance μX)
  have hV_nonneg : 0 ≤ V := Real.sqrt_nonneg _
  have hVX_nonneg : 0 ≤ VX := Real.sqrt_nonneg _
  have hV_le : V ≤ syncNormConst M := sqrt_frechetVariance_le_syncNormConst π
  have hVX_le : VX ≤ syncNormConst X := sqrt_frechetVariance_le_syncNormConst πX
  by_cases hntX : Nontrivial X
  · have hnuX : 0 < syncNormConst X := syncNormConst_pos_of_nontrivial
    have h1 : |V - VX| ≤ 2 * ε := abs_sqrt_frechetVariance_sub_le hX hg hε hdist π
    have h2 : |syncNormConst M - syncNormConst X| ≤ ε := abs_syncNormConst_sub_le hX hg hε hdist
    have hF : populationSynchrony (π : Measure M) - populationSynchrony μX =
        (VX * syncNormConst M - V * syncNormConst X) / (syncNormConst M * syncNormConst X) := by
      rw [populationSynchrony_eq_one_sub, populationSynchrony_eq_one_sub]
      change (1 - V / syncNormConst M) - (1 - VX / syncNormConst X) = _
      field_simp [hnu.ne', hnuX.ne']
      ring
    rw [hF, abs_div, abs_of_pos (mul_pos hnu hnuX)]
    have hnum : |VX * syncNormConst M - V * syncNormConst X| ≤
        3 * ε * syncNormConst X := by
      have hid : VX * syncNormConst M - V * syncNormConst X =
          VX * (syncNormConst M - syncNormConst X) + (VX - V) * syncNormConst X := by ring
      rw [hid]
      calc |VX * (syncNormConst M - syncNormConst X) + (VX - V) * syncNormConst X|
          ≤ |VX * (syncNormConst M - syncNormConst X)| + |(VX - V) * syncNormConst X| :=
            abs_add_le _ _
        _ = VX * |syncNormConst M - syncNormConst X| + |V - VX| * syncNormConst X := by
            rw [abs_mul, abs_mul, abs_of_nonneg hVX_nonneg, abs_of_pos hnuX, abs_sub_comm VX V]
        _ ≤ syncNormConst X * ε + (2 * ε) * syncNormConst X := by
            gcongr
        _ = 3 * ε * syncNormConst X := by ring
    calc |VX * syncNormConst M - V * syncNormConst X| / (syncNormConst M * syncNormConst X)
        ≤ (3 * ε * syncNormConst X) / (syncNormConst M * syncNormConst X) :=
          div_le_div_of_nonneg_right hnum (mul_pos hnu hnuX).le
      _ = 3 * ε / syncNormConst M := by
          field_simp [hnu.ne', hnuX.ne']
  · rw [not_nontrivial_iff_subsingleton] at hntX
    have hFX : populationSynchrony μX = 1 := populationSynchrony_eq_one_of_subsingleton μX
    have hF_abs : |populationSynchrony (π : Measure M) - populationSynchrony μX| ≤ 1 := by
      rw [hFX, populationSynchrony_eq_one_sub]
      change |(1 - V / syncNormConst M) - 1| ≤ 1
      have hsub : (1 - V / syncNormConst M) - 1 = -(V / syncNormConst M) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (div_nonneg hV_nonneg hnu.le), div_le_one hnu]
      exact hV_le
    obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure μX
    have hneProbM : Nonempty (ProbabilityMeasure M) :=
      ⟨⟨Measure.dirac (y₀ : M), inferInstance⟩⟩
    have hnu_le : syncNormConst M ≤ ε := by
      rw [syncNormConst_def]
      refine ciSup_le fun π' ↦ ?_
      have hneM : Nonempty M := nonempty_of_isProbabilityMeasure (π' : Measure M)
      have hvar_le : frechetVariance (π' : Measure M) ≤ ε ^ 2 := by
        calc frechetVariance (π' : Measure M)
            ≤ ∫ x : M, dist x (y₀ : M) ^ 2 ∂(π' : Measure M) :=
              frechetVariance_le_integral (π' : Measure M) (y₀ : M)
          _ ≤ ∫ _ : M, ε ^ 2 ∂(π' : Measure M) := by
              refine integral_mono (integrable_dist_sq (π' : Measure M) (y₀ : M))
                (integrable_const _) fun x ↦ ?_
              have hg_eq : g x = y₀ := Subsingleton.elim (g x) y₀
              have hd : dist x (y₀ : M) ≤ ε := hg_eq ▸ hdist x
              exact pow_le_pow_left₀ dist_nonneg hd 2
          _ = ε ^ 2 := by
              rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact (Real.sqrt_le_sqrt hvar_le).trans_eq (Real.sqrt_sq hε)
    have h1_le : 1 ≤ ε / syncNormConst M := (one_le_div hnu).2 hnu_le
    have hdiv_le : ε / syncNormConst M ≤ 3 * ε / syncNormConst M :=
      div_le_div_of_nonneg_right (by linarith) hnu.le
    exact hF_abs.trans (h1_le.trans hdiv_le)

end Approximability

end Papers.arxiv_2406_15987

end
