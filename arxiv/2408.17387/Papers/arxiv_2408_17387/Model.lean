module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Ivo Couckuyt, Juergen
   Branke, "Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems",
   arXiv:2408.17387 (v1), https://arxiv.org/abs/2408.17387. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.ContinuousMap.Compact
import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Two-Stage Stochastic Optimization Model and Sequential Observation Filtration

This module formalizes the deterministic two-stage objective, covariance, and bi-level
optimization functionals on compact nonempty metric spaces of fixed designs, adjustable variables,
and environmental parameters, together with measurable selection of optimal designs and control
policies via the Kuratowski–Ryll-Nardzewski theorem and the sequential observation filtration
with additive noise independence. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_17387

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology

/-! ### Private Topological and Measurable-Selection Helpers -/

section PrivateHelpers

private lemma real_iInf_eq_neg_iSup {ι : Sort*} (f : ι → ℝ) :
    (⨅ i : ι, f i) = -⨆ i : ι, -f i := by
  rw [iInf, iSup, Real.sInf_def]
  congr 2
  ext r
  simp only [Set.mem_neg, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by linarith⟩, fun ⟨i, hi⟩ ↦ ⟨i, by linarith⟩⟩

private lemma bddAbove_range_snd {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [CompactSpace W] {φ : Z × W → ℝ} (hφ : Continuous φ) (z : Z) :
    BddAbove (Set.range fun w : W ↦ φ (z, w)) := by
  have hcomp : IsCompact (Set.range fun w : W ↦ φ (z, w)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image (hφ.comp (continuous_const.prodMk continuous_id))
  exact hcomp.bddAbove

private lemma exists_eq_iSup_snd {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [CompactSpace W] [Nonempty W] {φ : Z × W → ℝ} (hφ : Continuous φ) (z : Z) :
    ∃ w : W, φ (z, w) = ⨆ w' : W, φ (z, w') := by
  have hcont : Continuous (fun w : W ↦ φ (z, w)) :=
    hφ.comp (continuous_const.prodMk continuous_id)
  obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  exact ⟨w, le_antisymm (le_ciSup (bddAbove_range_snd hφ z) w)
    (ciSup_le fun w' ↦ hw (Set.mem_univ w'))⟩

private lemma continuous_iSup_snd {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [CompactSpace W] [Nonempty W] {φ : Z × W → ℝ} (hφ : Continuous φ) :
    Continuous (fun z : Z ↦ ⨆ w : W, φ (z, w)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set M : Z → ℝ := fun z ↦ ⨆ w : W, φ (z, w)
  have hlt : IsOpen {z : Z | M z₀ - ε < M z} := by
    have heq : {z : Z | M z₀ - ε < M z} = Prod.fst '' {p : Z × W | M z₀ - ε < φ p} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]
      exact ⟨fun h ↦ let ⟨w, hw⟩ := exists_eq_iSup_snd hφ z; ⟨w, hw.symm ▸ h⟩,
        fun ⟨w, hw⟩ ↦ lt_of_lt_of_le hw (le_ciSup (bddAbove_range_snd hφ z) w)⟩
    rw [heq]
    exact isOpenMap_fst _ (isOpen_lt continuous_const hφ)
  have hgt : IsOpen {z : Z | M z < M z₀ + ε} := by
    have hcl : IsClosed {z : Z | M z₀ + ε ≤ M z} := by
      have heq : {z : Z | M z₀ + ε ≤ M z} = Prod.fst '' {p : Z × W | M z₀ + ε ≤ φ p} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]
        exact ⟨fun h ↦ let ⟨w, hw⟩ := exists_eq_iSup_snd hφ z; ⟨w, hw.symm ▸ h⟩,
          fun ⟨w, hw⟩ ↦ le_trans hw (le_ciSup (bddAbove_range_snd hφ z) w)⟩
      rw [heq]
      exact isClosedMap_fst_of_compactSpace _ (isClosed_le continuous_const hφ)
    have hcompl : {z : Z | M z < M z₀ + ε} = {z : Z | M z₀ + ε ≤ M z}ᶜ := by
      ext z; simp [not_le]
    rw [hcompl]
    exact hcl.isOpen_compl
  have hmem : {z : Z | M z₀ - ε < M z} ∩ {z : Z | M z < M z₀ + ε} ∈ 𝓝 z₀ :=
    (hlt.inter hgt).mem_nhds
      ⟨show M z₀ - ε < M z₀ by linarith, show M z₀ < M z₀ + ε by linarith⟩
  refine Filter.mem_of_superset hmem ?_
  intro z ⟨h1, h2⟩
  simp only [Set.mem_ofPred_eq] at h1 h2
  change dist (M z) (M z₀) < ε
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma isEffrosMeasurable_argmax {Z W : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [MetricSpace W] [CompactSpace W] [Nonempty W]
    {φ : Z × W → ℝ} (hφ : Continuous φ) :
    IsEffrosMeasurable (fun z : Z ↦ {w : W | φ (z, w) = ⨆ w' : W, φ (z, w')}) := by
  set M : Z → ℝ := fun z ↦ ⨆ w : W, φ (z, w)
  have hM : Continuous M := continuous_iSup_snd hφ
  set Φ : Z → Set W := fun z ↦ {w : W | φ (z, w) = M z}
  have hclosed_pre : ∀ K : Set W, IsClosed K → IsClosed (SetValuedMap.preimage Φ K) := by
    intro K hK
    have heq : SetValuedMap.preimage Φ K =
        Prod.fst '' {p : Z × W | p.2 ∈ K ∧ φ p = M p.1} := by
      ext z
      simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Φ]
      exact ⟨fun ⟨w, hw1, hw2⟩ ↦ ⟨w, hw2, hw1⟩, fun ⟨w, hw1, hw2⟩ ↦ ⟨w, hw2, hw1⟩⟩
    rw [heq]
    exact isClosedMap_fst_of_compactSpace _
      ((hK.preimage continuous_snd).inter (isClosed_eq hφ (hM.comp continuous_fst)))
  rw [isEffrosMeasurable_iff]
  intro V hV
  by_cases hVc : Vᶜ.Nonempty
  · set K : ℕ → Set W := fun n ↦ {w : W | (1 : ℝ) / (n + 1 : ℝ) ≤ Metric.infDist w Vᶜ}
    have hV_eq : V = ⋃ n : ℕ, K n := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, K]
      constructor
      · intro hw
        have hpos : 0 < Metric.infDist w Vᶜ := by
          rcases lt_or_eq_of_le (Metric.infDist_nonneg (x := w) (s := Vᶜ)) with hpos | heq
          · exact hpos
          · exfalso
            have hmem : w ∈ closure Vᶜ := (Metric.mem_closure_iff_infDist_zero hVc).mpr heq.symm
            rw [hV.isClosed_compl.closure_eq] at hmem
            exact hmem hw
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact ⟨n, le_of_lt hn⟩
      · rintro ⟨n, hn⟩
        by_contra hw
        have hzero : Metric.infDist w Vᶜ = 0 := Metric.infDist_zero_of_mem hw
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
    rw [hV_eq, SetValuedMap.preimage_iUnion]
    exact MeasurableSet.iUnion fun n ↦
      (hclosed_pre (K n) (isClosed_Ici.preimage (Metric.continuous_infDist_pt Vᶜ))).measurableSet
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hVc
    rw [hVc]
    exact (hclosed_pre Set.univ isClosed_univ).measurableSet

end PrivateHelpers

/-! ### Two-Stage Objective and Covariance Functionals -/

section ObjectiveAndCovariance

section BasicDefs

variable {X Y U : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]
  [MeasurableSpace U]

/-- The two-stage stochastic objective $\bar{h}(x, g) = \int_U h(x, g(u), u)\, d\nu(u)$
evaluated at a fixed design $x \in X$ and control policy $g : U \to Y$. -/
noncomputable def twoStageObj (ν : Measure U) (h : C(X × Y × U, ℝ)) (x : X) (g : U → Y) : ℝ :=
  ∫ u, h (x, g u, u) ∂ν

theorem twoStageObj_def (ν : Measure U) (h : C(X × Y × U, ℝ)) (x : X) (g : U → Y) :
    twoStageObj ν h x g = ∫ u, h (x, g u, u) ∂ν := by rfl

/-- The two-stage covariance functional
$\bar{K}(x, g; x', g') = \iint_{U \times U} K((x, g(u), u), (x', g'(u'), u'))\, d\nu(u')\, d\nu(u)$.
-/
noncomputable def twoStageCov (ν : Measure U) (K : C((X × Y × U) × (X × Y × U), ℝ))
    (x x' : X) (g g' : U → Y) : ℝ :=
  ∫ u, ∫ u', K ((x, g u, u), (x', g' u', u')) ∂ν ∂ν

theorem twoStageCov_def (ν : Measure U) (K : C((X × Y × U) × (X × Y × U), ℝ))
    (x x' : X) (g g' : U → Y) :
    twoStageCov ν K x x' g g' = ∫ u, ∫ u', K ((x, g u, u), (x', g' u', u')) ∂ν ∂ν := by rfl

@[simp]
theorem twoStageObj_zero (ν : Measure U) (x : X) (g : U → Y) :
    twoStageObj ν (0 : C(X × Y × U, ℝ)) x g = 0 := by simp [twoStageObj_def]

@[simp]
theorem twoStageObj_neg (ν : Measure U) (h : C(X × Y × U, ℝ)) (x : X) (g : U → Y) :
    twoStageObj ν (-h) x g = -twoStageObj ν h x g := by simp [twoStageObj_def, integral_neg]

theorem twoStageObj_smul (ν : Measure U) (c : ℝ) (h : C(X × Y × U, ℝ)) (x : X) (g : U → Y) :
    twoStageObj ν (c • h) x g = c * twoStageObj ν h x g := by
  simp [twoStageObj_def, integral_const_mul]

@[simp]
theorem twoStageCov_zero (ν : Measure U) (x x' : X) (g g' : U → Y) :
    twoStageCov ν (0 : C((X × Y × U) × (X × Y × U), ℝ)) x x' g g' = 0 := by
  simp [twoStageCov_def]

@[simp]
theorem twoStageCov_neg (ν : Measure U) (K : C((X × Y × U) × (X × Y × U), ℝ))
    (x x' : X) (g g' : U → Y) :
    twoStageCov ν (-K) x x' g g' = -twoStageCov ν K x x' g g' := by
  simp [twoStageCov_def, integral_neg]

theorem twoStageCov_smul (ν : Measure U) (c : ℝ) (K : C((X × Y × U) × (X × Y × U), ℝ))
    (x x' : X) (g g' : U → Y) :
    twoStageCov ν (c • K) x x' g g' = c * twoStageCov ν K x x' g g' := by
  simp [twoStageCov_def, integral_const_mul]

end BasicDefs

section NormBoundsObjCov

variable {X Y U : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace U] [CompactSpace U]
  [MeasurableSpace U]

/-- Uniform bound $|{\bar{h}(x, g)}| \le \|h\|_\infty$ under a probability measure, without
measurability assumptions on $g$. -/
theorem abs_twoStageObj_le_norm (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (x : X) (g : U → Y) :
    |twoStageObj ν h x g| ≤ ‖h‖ := by
  rw [twoStageObj_def]
  by_cases hi : Integrable (fun u ↦ h (x, g u, u)) ν
  · calc |∫ u, h (x, g u, u) ∂ν|
        = ‖∫ u, h (x, g u, u) ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u, ‖h (x, g u, u)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _u, ‖h‖ ∂ν :=
          integral_mono hi.norm (integrable_const ‖h‖) fun u ↦ h.norm_coe_le_norm (x, g u, u)
      _ = ‖h‖ := by simp
  · rw [integral_undef hi, abs_zero]; exact norm_nonneg h

/-- Uniform bound $|{\bar{K}(x, g; x', g')}| \le \|K\|_\infty$ under a probability measure,
without measurability assumptions on $g, g'$. -/
theorem abs_twoStageCov_le_norm (ν : Measure U) [IsProbabilityMeasure ν]
    (K : C((X × Y × U) × (X × Y × U), ℝ)) (x x' : X) (g g' : U → Y) :
    |twoStageCov ν K x x' g g'| ≤ ‖K‖ := by
  rw [twoStageCov_def]
  have hinner : ∀ u : U, ‖∫ u', K ((x, g u, u), (x', g' u', u')) ∂ν‖ ≤ ‖K‖ := by
    intro u
    by_cases hi : Integrable (fun u' ↦ K ((x, g u, u), (x', g' u', u'))) ν
    · calc ‖∫ u', K ((x, g u, u), (x', g' u', u')) ∂ν‖
          ≤ ∫ u', ‖K ((x, g u, u), (x', g' u', u'))‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _u', ‖K‖ ∂ν :=
            integral_mono hi.norm (integrable_const ‖K‖) fun u' ↦ K.norm_coe_le_norm _
        _ = ‖K‖ := by simp
    · rw [integral_undef hi, norm_zero]; exact norm_nonneg K
  by_cases hi : Integrable (fun u ↦ ∫ u', K ((x, g u, u), (x', g' u', u')) ∂ν) ν
  · calc |∫ u, ∫ u', K ((x, g u, u), (x', g' u', u')) ∂ν ∂ν|
        = ‖∫ u, ∫ u', K ((x, g u, u), (x', g' u', u')) ∂ν ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u, ‖∫ u', K ((x, g u, u), (x', g' u', u')) ∂ν‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _u, ‖K‖ ∂ν := integral_mono hi.norm (integrable_const ‖K‖) hinner
      _ = ‖K‖ := by simp
  · rw [integral_undef hi, abs_zero]; exact norm_nonneg K

end NormBoundsObjCov

section CompactMetricObjCov

variable {X Y U : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

theorem integrable_eval_policy (ν : Measure U) [IsFiniteMeasure ν]
    (h : C(X × Y × U, ℝ)) (x : X) {g : U → Y} (hg : Measurable g) :
    Integrable (fun u ↦ h (x, g u, u)) ν := by
  have hm : Measurable (fun u : U ↦ h (x, g u, u)) :=
    h.continuous.measurable.comp (measurable_const.prodMk (hg.prodMk measurable_id))
  exact Integrable.of_bound hm.aestronglyMeasurable ‖h‖
    (Filter.Eventually.of_forall fun u ↦ h.norm_coe_le_norm (x, g u, u))

theorem twoStageObj_add (ν : Measure U) [IsFiniteMeasure ν]
    (h₁ h₂ : C(X × Y × U, ℝ)) (x : X) {g : U → Y} (hg : Measurable g) :
    twoStageObj ν (h₁ + h₂) x g = twoStageObj ν h₁ x g + twoStageObj ν h₂ x g := by
  simpa [twoStageObj_def] using
    integral_add (integrable_eval_policy ν h₁ x hg) (integrable_eval_policy ν h₂ x hg)

theorem twoStageObj_sub (ν : Measure U) [IsFiniteMeasure ν]
    (h₁ h₂ : C(X × Y × U, ℝ)) (x : X) {g : U → Y} (hg : Measurable g) :
    twoStageObj ν (h₁ - h₂) x g = twoStageObj ν h₁ x g - twoStageObj ν h₂ x g := by
  simpa [twoStageObj_def] using
    integral_sub (integrable_eval_policy ν h₁ x hg) (integrable_eval_policy ν h₂ x hg)

theorem twoStageObj_add_const (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (c : ℝ) (x : X) {g : U → Y} (hg : Measurable g) :
    twoStageObj ν (h + ContinuousMap.const _ c) x g = twoStageObj ν h x g + c := by
  rw [twoStageObj_add ν h (ContinuousMap.const _ c) x hg]; simp [twoStageObj_def]

theorem twoStageObj_mono (ν : Measure U) [IsFiniteMeasure ν]
    {h₁ h₂ : C(X × Y × U, ℝ)} (hle : ∀ p, h₁ p ≤ h₂ p) (x : X) {g : U → Y}
    (hg : Measurable g) :
    twoStageObj ν h₁ x g ≤ twoStageObj ν h₂ x g := by
  rw [twoStageObj_def, twoStageObj_def]
  exact integral_mono (integrable_eval_policy ν h₁ x hg) (integrable_eval_policy ν h₂ x hg)
    fun u ↦ hle (x, g u, u)

theorem abs_twoStageObj_sub_le (ν : Measure U) [IsProbabilityMeasure ν]
    (h₁ h₂ : C(X × Y × U, ℝ)) (x : X) {g : U → Y} (hg : Measurable g) :
    |twoStageObj ν h₁ x g - twoStageObj ν h₂ x g| ≤ ‖h₁ - h₂‖ := by
  rw [← twoStageObj_sub ν h₁ h₂ x hg]
  exact abs_twoStageObj_le_norm ν (h₁ - h₂) x g

theorem integrable_eval_cov_prod (ν : Measure U) [IsFiniteMeasure ν]
    (K : C((X × Y × U) × (X × Y × U), ℝ)) (x x' : X)
    {g g' : U → Y} (hg : Measurable g) (hg' : Measurable g') :
    Integrable (fun p : U × U ↦ K ((x, g p.1, p.1), (x', g' p.2, p.2))) (ν.prod ν) := by
  have hm1 : Measurable (fun p : U × U ↦ (x, g p.1, p.1)) :=
    measurable_const.prodMk ((hg.comp measurable_fst).prodMk measurable_fst)
  have hm2 : Measurable (fun p : U × U ↦ (x', g' p.2, p.2)) :=
    measurable_const.prodMk ((hg'.comp measurable_snd).prodMk measurable_snd)
  have hm : Measurable (fun p : U × U ↦ K ((x, g p.1, p.1), (x', g' p.2, p.2))) :=
    K.continuous.measurable.comp (hm1.prodMk hm2)
  exact Integrable.of_bound hm.aestronglyMeasurable ‖K‖
    (Filter.Eventually.of_forall fun p ↦ K.norm_coe_le_norm _)

theorem integrable_eval_cov_outer (ν : Measure U) [IsFiniteMeasure ν]
    (K : C((X × Y × U) × (X × Y × U), ℝ)) (x x' : X)
    {g g' : U → Y} (hg : Measurable g) (hg' : Measurable g') :
    Integrable (fun u ↦ ∫ u', K ((x, g u, u), (x', g' u', u')) ∂ν) ν :=
  (integrable_eval_cov_prod ν K x x' hg hg').integral_prod_left

theorem twoStageCov_add (ν : Measure U) [IsFiniteMeasure ν]
    (K₁ K₂ : C((X × Y × U) × (X × Y × U), ℝ)) (x x' : X)
    {g g' : U → Y} (hg : Measurable g) (hg' : Measurable g') :
    twoStageCov ν (K₁ + K₂) x x' g g' =
      twoStageCov ν K₁ x x' g g' + twoStageCov ν K₂ x x' g g' := by
  have h1 := integrable_eval_cov_prod ν K₁ x x' hg hg'
  have h2 := integrable_eval_cov_prod ν K₂ x x' hg hg'
  have heq : ∀ u : U,
      (∫ u', (K₁ + K₂) ((x, g u, u), (x', g' u', u')) ∂ν) =
        (∫ u', K₁ ((x, g u, u), (x', g' u', u')) ∂ν) +
        (∫ u', K₂ ((x, g u, u), (x', g' u', u')) ∂ν) := by
    intro u
    have hi : ∀ K : C((X × Y × U) × (X × Y × U), ℝ),
        Integrable (fun u' ↦ K ((x, g u, u), (x', g' u', u'))) ν := by
      intro K
      have hm : Measurable (fun u' : U ↦ K ((x, g u, u), (x', g' u', u'))) :=
        K.continuous.measurable.comp
          (measurable_const.prodMk (measurable_const.prodMk (hg'.prodMk measurable_id)))
      exact Integrable.of_bound hm.aestronglyMeasurable ‖K‖
        (Filter.Eventually.of_forall fun _ ↦ K.norm_coe_le_norm _)
    simpa using integral_add (hi K₁) (hi K₂)
  rw [twoStageCov_def, twoStageCov_def, twoStageCov_def]
  simp_rw [heq]
  exact integral_add h1.integral_prod_left h2.integral_prod_left

theorem twoStageCov_sub (ν : Measure U) [IsFiniteMeasure ν]
    (K₁ K₂ : C((X × Y × U) × (X × Y × U), ℝ)) (x x' : X)
    {g g' : U → Y} (hg : Measurable g) (hg' : Measurable g') :
    twoStageCov ν (K₁ - K₂) x x' g g' =
      twoStageCov ν K₁ x x' g g' - twoStageCov ν K₂ x x' g g' := by
  rw [sub_eq_add_neg, twoStageCov_add ν K₁ (-K₂) x x' hg hg', twoStageCov_neg, sub_eq_add_neg]

theorem abs_twoStageCov_sub_le (ν : Measure U) [IsProbabilityMeasure ν]
    (K₁ K₂ : C((X × Y × U) × (X × Y × U), ℝ)) (x x' : X)
    {g g' : U → Y} (hg : Measurable g) (hg' : Measurable g') :
    |twoStageCov ν K₁ x x' g g' - twoStageCov ν K₂ x x' g g'| ≤ ‖K₁ - K₂‖ := by
  rw [← twoStageCov_sub ν K₁ K₂ x x' hg hg']
  exact abs_twoStageCov_le_norm ν (K₁ - K₂) x x' g g'

theorem twoStageCov_symm (ν : Measure U) [IsFiniteMeasure ν]
    (K : C((X × Y × U) × (X × Y × U), ℝ))
    (hK : ∀ p q, K (p, q) = K (q, p)) (x x' : X)
    {g g' : U → Y} (hg : Measurable g) (hg' : Measurable g') :
    twoStageCov ν K x x' g g' = twoStageCov ν K x' x g' g := by
  rw [twoStageCov_def, twoStageCov_def,
    integral_integral_swap (integrable_eval_cov_prod ν K x x' hg hg')]
  congr 1; ext u'; congr 1; ext u
  exact hK (x, g u, u) (x', g' u', u')

/-- The two-stage objective $h \mapsto \bar{h}(x, g)$ as a continuous linear functional of
operator norm at most $1$ on $C(X \times Y \times U, \mathbb{R})$. -/
noncomputable def twoStageObjCLM (ν : Measure U) [IsProbabilityMeasure ν]
    (x : X) (g : U → Y) (hg : Measurable g) : C(X × Y × U, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ twoStageObj ν h x g
      map_add' := fun h₁ h₂ ↦ twoStageObj_add ν h₁ h₂ x hg
      map_smul' := fun c h ↦ by simpa using twoStageObj_smul ν c h x g }
    1
    (fun h ↦ by rw [one_mul, Real.norm_eq_abs]; exact abs_twoStageObj_le_norm ν h x g)

@[simp]
theorem twoStageObjCLM_apply (ν : Measure U) [IsProbabilityMeasure ν]
    (x : X) (g : U → Y) (hg : Measurable g) (h : C(X × Y × U, ℝ)) :
    twoStageObjCLM ν x g hg h = twoStageObj ν h x g := by rfl

theorem norm_twoStageObjCLM_le_one (ν : Measure U) [IsProbabilityMeasure ν]
    (x : X) (g : U → Y) (hg : Measurable g) :
    ‖twoStageObjCLM ν x g hg‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The two-stage covariance $K \mapsto \bar{K}(x, g; x', g')$ as a continuous linear functional
of operator norm at most $1$ on $C((X \times Y \times U)^2, \mathbb{R})$. -/
noncomputable def twoStageCovCLM (ν : Measure U) [IsProbabilityMeasure ν]
    (x x' : X) (g g' : U → Y) (hg : Measurable g) (hg' : Measurable g') :
    C((X × Y × U) × (X × Y × U), ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun K ↦ twoStageCov ν K x x' g g'
      map_add' := fun K₁ K₂ ↦ twoStageCov_add ν K₁ K₂ x x' hg hg'
      map_smul' := fun c K ↦ by simpa using twoStageCov_smul ν c K x x' g g' }
    1
    (fun K ↦ by rw [one_mul, Real.norm_eq_abs]; exact abs_twoStageCov_le_norm ν K x x' g g')

@[simp]
theorem twoStageCovCLM_apply (ν : Measure U) [IsProbabilityMeasure ν]
    (x x' : X) (g g' : U → Y) (hg : Measurable g) (hg' : Measurable g')
    (K : C((X × Y × U) × (X × Y × U), ℝ)) :
    twoStageCovCLM ν x x' g g' hg hg' K = twoStageCov ν K x x' g g' := by rfl

theorem norm_twoStageCovCLM_le_one (ν : Measure U) [IsProbabilityMeasure ν]
    (x x' : X) (g g' : U → Y) (hg : Measurable g) (hg' : Measurable g') :
    ‖twoStageCovCLM ν x x' g g' hg hg'‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end CompactMetricObjCov

end ObjectiveAndCovariance

/-! ### Bi-Level Inner/Outer Functionals, Continuity, and Lipschitz Bounds -/

section BilevelFunctionals

section BilevelDefs

variable {X Y U : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]

/-- Inner supremum $h^*(x, u) = \sup_{y \in Y} h(x, y, u)$ in the bi-level formulation. -/
noncomputable def twoStageBilevelInner (h : C(X × Y × U, ℝ)) (x : X) (u : U) : ℝ :=
  ⨆ y : Y, h (x, y, u)

theorem twoStageBilevelInner_def (h : C(X × Y × U, ℝ)) (x : X) (u : U) :
    twoStageBilevelInner h x u = ⨆ y : Y, h (x, y, u) := by rfl

/-- Outer expectation $\mathbb{E}_u[h^*(x, u)]$ in the bi-level maximization formulation. -/
noncomputable def twoStageBilevelOuter [MeasurableSpace U] (ν : Measure U)
    (h : C(X × Y × U, ℝ)) (x : X) : ℝ :=
  ∫ u, twoStageBilevelInner h x u ∂ν

theorem twoStageBilevelOuter_def [MeasurableSpace U] (ν : Measure U)
    (h : C(X × Y × U, ℝ)) (x : X) :
    twoStageBilevelOuter ν h x = ∫ u, twoStageBilevelInner h x u ∂ν := by rfl

/-- Maximum two-stage value $\sup_{x \in X} \mathbb{E}_u[\sup_{y \in Y} h(x, y, u)]$. -/
noncomputable def twoStageMax [MeasurableSpace U] (ν : Measure U)
    (h : C(X × Y × U, ℝ)) : ℝ :=
  ⨆ x : X, twoStageBilevelOuter ν h x

theorem twoStageMax_def [MeasurableSpace U] (ν : Measure U) (h : C(X × Y × U, ℝ)) :
    twoStageMax ν h = ⨆ x : X, twoStageBilevelOuter ν h x := by rfl

/-- Inner infimum $\inf_{y \in Y} h(x, y, u)$ in the bi-level minimization formulation. -/
noncomputable def twoStageMinInner (h : C(X × Y × U, ℝ)) (x : X) (u : U) : ℝ :=
  ⨅ y : Y, h (x, y, u)

theorem twoStageMinInner_def (h : C(X × Y × U, ℝ)) (x : X) (u : U) :
    twoStageMinInner h x u = ⨅ y : Y, h (x, y, u) := by rfl

/-- Outer expectation $\mathbb{E}_u[\inf_{y \in Y} h(x, y, u)]$ in the bi-level minimization
formulation. -/
noncomputable def twoStageMinOuter [MeasurableSpace U] (ν : Measure U)
    (h : C(X × Y × U, ℝ)) (x : X) : ℝ :=
  ∫ u, twoStageMinInner h x u ∂ν

theorem twoStageMinOuter_def [MeasurableSpace U] (ν : Measure U)
    (h : C(X × Y × U, ℝ)) (x : X) :
    twoStageMinOuter ν h x = ∫ u, twoStageMinInner h x u ∂ν := by rfl

/-- Minimum two-stage value $\inf_{x \in X} \mathbb{E}_u[\inf_{y \in Y} h(x, y, u)]$. -/
noncomputable def twoStageMin [MeasurableSpace U] (ν : Measure U)
    (h : C(X × Y × U, ℝ)) : ℝ :=
  ⨅ x : X, twoStageMinOuter ν h x

theorem twoStageMin_def [MeasurableSpace U] (ν : Measure U) (h : C(X × Y × U, ℝ)) :
    twoStageMin ν h = ⨅ x : X, twoStageMinOuter ν h x := by rfl

theorem twoStageMinInner_eq_neg_bilevelInner_neg (h : C(X × Y × U, ℝ)) (x : X) (u : U) :
    twoStageMinInner h x u = -twoStageBilevelInner (-h) x u := by
  rw [twoStageMinInner_def, twoStageBilevelInner_def]
  simpa using real_iInf_eq_neg_iSup (fun y : Y ↦ h (x, y, u))

theorem twoStageMinOuter_eq_neg_bilevelOuter_neg [MeasurableSpace U] (ν : Measure U)
    (h : C(X × Y × U, ℝ)) (x : X) :
    twoStageMinOuter ν h x = -twoStageBilevelOuter ν (-h) x := by
  rw [twoStageMinOuter_def, twoStageBilevelOuter_def]
  simp_rw [twoStageMinInner_eq_neg_bilevelInner_neg]
  exact integral_neg _

theorem twoStageMin_eq_neg_twoStageMax_neg [MeasurableSpace U] (ν : Measure U)
    (h : C(X × Y × U, ℝ)) :
    twoStageMin ν h = -twoStageMax ν (-h) := by
  rw [twoStageMin_def, twoStageMax_def]
  simp_rw [twoStageMinOuter_eq_neg_bilevelOuter_neg]
  simpa using real_iInf_eq_neg_iSup (fun x : X ↦ -twoStageBilevelOuter ν (-h) x)

end BilevelDefs

section BilevelInnerProps

variable {X Y U : Type*}
  [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
  [MetricSpace U] [CompactSpace U]

private lemma continuous_eval_triple :
    Continuous (fun p : (C(X × Y × U, ℝ) × X × U) × Y ↦ p.1.1 (p.1.2.1, p.2, p.1.2.2)) :=
  continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst)))))

theorem le_twoStageBilevelInner (h : C(X × Y × U, ℝ)) (x : X) (y : Y) (u : U) :
    h (x, y, u) ≤ twoStageBilevelInner h x u := by
  rw [twoStageBilevelInner_def]
  exact le_ciSup (bddAbove_range_snd continuous_eval_triple (h, x, u)) y

theorem twoStageMinInner_le (h : C(X × Y × U, ℝ)) (x : X) (y : Y) (u : U) :
    twoStageMinInner h x u ≤ h (x, y, u) := by
  rw [twoStageMinInner_eq_neg_bilevelInner_neg]
  have := le_twoStageBilevelInner (-h) x y u
  simp only [ContinuousMap.neg_apply] at this
  linarith

variable [Nonempty Y]

theorem exists_eq_twoStageBilevelInner (h : C(X × Y × U, ℝ)) (x : X) (u : U) :
    ∃ y : Y, h (x, y, u) = twoStageBilevelInner h x u :=
  exists_eq_iSup_snd continuous_eval_triple (h, x, u)

theorem abs_twoStageBilevelInner_le_norm (h : C(X × Y × U, ℝ)) (x : X) (u : U) :
    |twoStageBilevelInner h x u| ≤ ‖h‖ := by
  obtain ⟨y, hy⟩ := exists_eq_twoStageBilevelInner h x u
  rw [← hy, ← Real.norm_eq_abs]
  exact h.norm_coe_le_norm (x, y, u)

theorem abs_twoStageBilevelInner_sub_le (h₁ h₂ : C(X × Y × U, ℝ)) (x : X) (u : U) :
    |twoStageBilevelInner h₁ x u - twoStageBilevelInner h₂ x u| ≤ ‖h₁ - h₂‖ := by
  have hle : ∀ a b : C(X × Y × U, ℝ),
      twoStageBilevelInner a x u - twoStageBilevelInner b x u ≤ ‖a - b‖ := by
    intro a b
    obtain ⟨y, hy⟩ := exists_eq_twoStageBilevelInner a x u
    have hby := le_twoStageBilevelInner b x y u
    have hdiff := (a - b).norm_coe_le_norm (x, y, u)
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at hdiff
    linarith [le_abs_self (a (x, y, u) - b (x, y, u))]
  rw [abs_le]
  refine ⟨?_, hle h₁ h₂⟩
  have := hle h₂ h₁
  rw [norm_sub_rev] at this
  linarith

theorem continuous_twoStageBilevelInner :
    Continuous (fun p : C(X × Y × U, ℝ) × X × U ↦ twoStageBilevelInner p.1 p.2.1 p.2.2) :=
  continuous_iSup_snd continuous_eval_triple

theorem exists_eq_twoStageMinInner (h : C(X × Y × U, ℝ)) (x : X) (u : U) :
    ∃ y : Y, h (x, y, u) = twoStageMinInner h x u := by
  obtain ⟨y, hy⟩ := exists_eq_twoStageBilevelInner (-h) x u
  exact ⟨y, by rw [twoStageMinInner_eq_neg_bilevelInner_neg, ← hy]; simp⟩

theorem abs_twoStageMinInner_le_norm (h : C(X × Y × U, ℝ)) (x : X) (u : U) :
    |twoStageMinInner h x u| ≤ ‖h‖ := by
  rw [twoStageMinInner_eq_neg_bilevelInner_neg, abs_neg]
  simpa [norm_neg] using abs_twoStageBilevelInner_le_norm (-h) x u

theorem abs_twoStageMinInner_sub_le (h₁ h₂ : C(X × Y × U, ℝ)) (x : X) (u : U) :
    |twoStageMinInner h₁ x u - twoStageMinInner h₂ x u| ≤ ‖h₁ - h₂‖ := by
  rw [twoStageMinInner_eq_neg_bilevelInner_neg, twoStageMinInner_eq_neg_bilevelInner_neg]
  have heq : -twoStageBilevelInner (-h₁) x u - -twoStageBilevelInner (-h₂) x u =
      -(twoStageBilevelInner (-h₁) x u - twoStageBilevelInner (-h₂) x u) := by ring
  have hnorm : ‖-h₁ - -h₂‖ = ‖h₁ - h₂‖ := by rw [neg_sub_neg, norm_sub_rev]
  rw [heq, abs_neg, ← hnorm]
  exact abs_twoStageBilevelInner_sub_le (-h₁) (-h₂) x u

theorem continuous_twoStageMinInner :
    Continuous (fun p : C(X × Y × U, ℝ) × X × U ↦ twoStageMinInner p.1 p.2.1 p.2.2) := by
  have heq : (fun p : C(X × Y × U, ℝ) × X × U ↦ twoStageMinInner p.1 p.2.1 p.2.2) =
      fun p ↦ -twoStageBilevelInner (-p.1) p.2.1 p.2.2 := by
    ext p; exact twoStageMinInner_eq_neg_bilevelInner_neg p.1 p.2.1 p.2.2
  rw [heq]
  exact (continuous_twoStageBilevelInner.comp
    ((continuous_neg.comp continuous_fst).prodMk continuous_snd)).neg

end BilevelInnerProps

section BilevelOuterAndExtremum

variable {X Y U : Type*}
  [MetricSpace X] [CompactSpace X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

theorem integrable_twoStageBilevelInner (ν : Measure U) [IsFiniteMeasure ν]
    (h : C(X × Y × U, ℝ)) (x : X) :
    Integrable (fun u ↦ twoStageBilevelInner h x u) ν := by
  have hcont : Continuous (fun u : U ↦ twoStageBilevelInner h x u) :=
    continuous_twoStageBilevelInner.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact Integrable.of_bound hcont.aestronglyMeasurable ‖h‖
    (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs]; exact abs_twoStageBilevelInner_le_norm h x u)

theorem integrable_twoStageMinInner (ν : Measure U) [IsFiniteMeasure ν]
    (h : C(X × Y × U, ℝ)) (x : X) :
    Integrable (fun u ↦ twoStageMinInner h x u) ν := by
  have heq : (fun u ↦ twoStageMinInner h x u) = fun u ↦ -twoStageBilevelInner (-h) x u := by
    ext u; exact twoStageMinInner_eq_neg_bilevelInner_neg h x u
  rw [heq]
  exact (integrable_twoStageBilevelInner ν (-h) x).neg

theorem abs_twoStageBilevelOuter_le_norm (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (x : X) :
    |twoStageBilevelOuter ν h x| ≤ ‖h‖ := by
  rw [twoStageBilevelOuter_def]
  calc |∫ u, twoStageBilevelInner h x u ∂ν|
      = ‖∫ u, twoStageBilevelInner h x u ∂ν‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, ‖twoStageBilevelInner h x u‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _u, ‖h‖ ∂ν :=
        integral_mono (integrable_twoStageBilevelInner ν h x).norm (integrable_const ‖h‖)
          fun u ↦ by rw [Real.norm_eq_abs]; exact abs_twoStageBilevelInner_le_norm h x u
    _ = ‖h‖ := by simp

theorem abs_twoStageBilevelOuter_sub_le (ν : Measure U) [IsProbabilityMeasure ν]
    (h₁ h₂ : C(X × Y × U, ℝ)) (x : X) :
    |twoStageBilevelOuter ν h₁ x - twoStageBilevelOuter ν h₂ x| ≤ ‖h₁ - h₂‖ := by
  rw [twoStageBilevelOuter_def, twoStageBilevelOuter_def,
    ← integral_sub (integrable_twoStageBilevelInner ν h₁ x)
      (integrable_twoStageBilevelInner ν h₂ x)]
  calc |∫ u, (twoStageBilevelInner h₁ x u - twoStageBilevelInner h₂ x u) ∂ν|
      = ‖∫ u, (twoStageBilevelInner h₁ x u - twoStageBilevelInner h₂ x u) ∂ν‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, ‖twoStageBilevelInner h₁ x u - twoStageBilevelInner h₂ x u‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _u, ‖h₁ - h₂‖ ∂ν :=
        integral_mono
          ((integrable_twoStageBilevelInner ν h₁ x).sub
            (integrable_twoStageBilevelInner ν h₂ x)).norm
          (integrable_const ‖h₁ - h₂‖)
          fun u ↦ by rw [Real.norm_eq_abs]; exact abs_twoStageBilevelInner_sub_le h₁ h₂ x u
    _ = ‖h₁ - h₂‖ := by simp

theorem continuous_twoStageBilevelOuter (ν : Measure U) [IsProbabilityMeasure ν] :
    Continuous (fun p : C(X × Y × U, ℝ) × X ↦ twoStageBilevelOuter ν p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hmeas : ∀ᶠ p : C(X × Y × U, ℝ) × X in 𝓝 p₀,
      AEStronglyMeasurable (fun u ↦ twoStageBilevelInner p.1 p.2 u) ν :=
    Filter.Eventually.of_forall fun p ↦ (integrable_twoStageBilevelInner ν p.1 p.2).1
  have hbound : ∀ᶠ p : C(X × Y × U, ℝ) × X in 𝓝 p₀,
      ∀ᵐ u ∂ν, ‖twoStageBilevelInner p.1 p.2 u‖ ≤ ‖p₀.1‖ + 1 := by
    have hball : ∀ᶠ p : C(X × Y × U, ℝ) × X in 𝓝 p₀, p ∈ Metric.ball p₀ 1 :=
      Metric.ball_mem_nhds p₀ zero_lt_one
    refine hball.mono fun p hp ↦ Filter.Eventually.of_forall fun u ↦ ?_
    have h1 : ‖p.1 - p₀.1‖ < 1 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm] at hp; exact hp.1
    rw [Real.norm_eq_abs]
    exact le_trans (abs_twoStageBilevelInner_le_norm p.1 p.2 u)
      (by linarith [norm_sub_norm_le p.1 p₀.1])
  have hcont : ∀ᵐ u ∂ν, ContinuousAt
      (fun p : C(X × Y × U, ℝ) × X ↦ twoStageBilevelInner p.1 p.2 u) p₀ :=
    Filter.Eventually.of_forall fun u ↦
      (continuous_twoStageBilevelInner.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousAt
  exact continuousAt_of_dominated hmeas hbound (integrable_const _) hcont

theorem continuous_twoStageMinOuter (ν : Measure U) [IsProbabilityMeasure ν] :
    Continuous (fun p : C(X × Y × U, ℝ) × X ↦ twoStageMinOuter ν p.1 p.2) := by
  have heq : (fun p : C(X × Y × U, ℝ) × X ↦ twoStageMinOuter ν p.1 p.2) =
      fun p ↦ -twoStageBilevelOuter ν (-p.1) p.2 := by
    ext p; exact twoStageMinOuter_eq_neg_bilevelOuter_neg ν p.1 p.2
  rw [heq]
  exact ((continuous_twoStageBilevelOuter ν).comp
    ((continuous_neg.comp continuous_fst).prodMk continuous_snd)).neg

theorem le_twoStageMax (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (x : X) :
    twoStageBilevelOuter ν h x ≤ twoStageMax ν h := by
  rw [twoStageMax_def]
  exact le_ciSup (bddAbove_range_snd (continuous_twoStageBilevelOuter ν) h) x

theorem twoStageMin_le (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (x : X) :
    twoStageMin ν h ≤ twoStageMinOuter ν h x := by
  rw [twoStageMin_eq_neg_twoStageMax_neg, twoStageMinOuter_eq_neg_bilevelOuter_neg]
  exact neg_le_neg (le_twoStageMax ν (-h) x)

variable [Nonempty X]

theorem exists_eq_twoStageMax (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    ∃ x : X, twoStageBilevelOuter ν h x = twoStageMax ν h :=
  exists_eq_iSup_snd (continuous_twoStageBilevelOuter ν) h

theorem abs_twoStageMax_le_norm (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    |twoStageMax ν h| ≤ ‖h‖ := by
  obtain ⟨x, hx⟩ := exists_eq_twoStageMax ν h
  rw [← hx]
  exact abs_twoStageBilevelOuter_le_norm ν h x

theorem abs_twoStageMax_sub_le (ν : Measure U) [IsProbabilityMeasure ν]
    (h₁ h₂ : C(X × Y × U, ℝ)) :
    |twoStageMax ν h₁ - twoStageMax ν h₂| ≤ ‖h₁ - h₂‖ := by
  have hle : ∀ a b : C(X × Y × U, ℝ), twoStageMax ν a - twoStageMax ν b ≤ ‖a - b‖ := by
    intro a b
    obtain ⟨x, hx⟩ := exists_eq_twoStageMax ν a
    have hbx := le_twoStageMax ν b x
    have hdiff := le_trans (le_abs_self _) (abs_twoStageBilevelOuter_sub_le ν a b x)
    linarith
  rw [abs_le]
  refine ⟨?_, hle h₁ h₂⟩
  have := hle h₂ h₁
  rw [norm_sub_rev] at this
  linarith

theorem continuous_twoStageMax (ν : Measure U) [IsProbabilityMeasure ν] :
    Continuous (twoStageMax ν : C(X × Y × U, ℝ) → ℝ) :=
  continuous_iSup_snd (continuous_twoStageBilevelOuter ν)

theorem twoStageMax_add_const (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (c : ℝ) :
    twoStageMax ν (h + ContinuousMap.const _ c) = twoStageMax ν h + c := by
  have hinner : ∀ x u, twoStageBilevelInner (h + ContinuousMap.const _ c) x u =
      twoStageBilevelInner h x u + c := by
    intro x u
    apply le_antisymm
    · obtain ⟨y, hy⟩ := exists_eq_twoStageBilevelInner (h + ContinuousMap.const _ c) x u
      have h1 := le_twoStageBilevelInner h x y u
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at hy
      linarith
    · obtain ⟨y, hy⟩ := exists_eq_twoStageBilevelInner h x u
      have h1 := le_twoStageBilevelInner (h + ContinuousMap.const _ c) x y u
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at h1
      linarith
  have houter : ∀ x, twoStageBilevelOuter ν (h + ContinuousMap.const _ c) x =
      twoStageBilevelOuter ν h x + c := by
    intro x
    rw [twoStageBilevelOuter_def, twoStageBilevelOuter_def]
    simp_rw [hinner]
    rw [integral_add (integrable_twoStageBilevelInner ν h x) (integrable_const c)]
    simp
  apply le_antisymm
  · obtain ⟨x, hx⟩ := exists_eq_twoStageMax ν (h + ContinuousMap.const _ c)
    have h1 := le_twoStageMax ν h x
    rw [houter] at hx; linarith
  · obtain ⟨x, hx⟩ := exists_eq_twoStageMax ν h
    have h1 := le_twoStageMax ν (h + ContinuousMap.const _ c) x
    rw [houter] at h1; linarith

theorem exists_eq_twoStageMin (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    ∃ x : X, twoStageMinOuter ν h x = twoStageMin ν h := by
  obtain ⟨x, hx⟩ := exists_eq_twoStageMax ν (-h)
  refine ⟨x, ?_⟩
  rw [twoStageMinOuter_eq_neg_bilevelOuter_neg, twoStageMin_eq_neg_twoStageMax_neg, hx]

theorem abs_twoStageMin_le_norm (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    |twoStageMin ν h| ≤ ‖h‖ := by
  rw [twoStageMin_eq_neg_twoStageMax_neg, abs_neg]
  simpa [norm_neg] using abs_twoStageMax_le_norm ν (-h)

theorem abs_twoStageMin_sub_le (ν : Measure U) [IsProbabilityMeasure ν]
    (h₁ h₂ : C(X × Y × U, ℝ)) :
    |twoStageMin ν h₁ - twoStageMin ν h₂| ≤ ‖h₁ - h₂‖ := by
  rw [twoStageMin_eq_neg_twoStageMax_neg, twoStageMin_eq_neg_twoStageMax_neg]
  have heq : -twoStageMax ν (-h₁) - -twoStageMax ν (-h₂) =
      -(twoStageMax ν (-h₁) - twoStageMax ν (-h₂)) := by ring
  have hnorm : ‖-h₁ - -h₂‖ = ‖h₁ - h₂‖ := by rw [neg_sub_neg, norm_sub_rev]
  rw [heq, abs_neg, ← hnorm]
  exact abs_twoStageMax_sub_le ν (-h₁) (-h₂)

theorem continuous_twoStageMin (ν : Measure U) [IsProbabilityMeasure ν] :
    Continuous (twoStageMin ν : C(X × Y × U, ℝ) → ℝ) := by
  have heq : (twoStageMin ν : C(X × Y × U, ℝ) → ℝ) = fun h ↦ -twoStageMax ν (-h) := by
    ext h; exact twoStageMin_eq_neg_twoStageMax_neg ν h
  rw [heq]
  exact ((continuous_twoStageMax ν).comp continuous_neg).neg

end BilevelOuterAndExtremum

end BilevelFunctionals

/-! ### Kuratowski–Ryll-Nardzewski Measurable Selection and Bi-Level Equivalence -/

section MeasurableSelection

section InnerSelection

variable {X Y U : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Jointly Borel-measurable inner maximizer $(h, x, u) \mapsto y^*(h, x, u) \in Y$ attaining
$\max_{y \in Y} h(x, y, u)$. -/
noncomputable def optInnerPolicy : C(X × Y × U, ℝ) × X × U → Y :=
  MeasureTheory.measurableSelection
    (Φ := fun p : C(X × Y × U, ℝ) × X × U ↦
      {y : Y | p.1 (p.2.1, y, p.2.2) = twoStageBilevelInner p.1 p.2.1 p.2.2})
    (fun p ↦ exists_eq_twoStageBilevelInner p.1 p.2.1 p.2.2)
    (fun p ↦ isClosed_eq
      (p.1.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      continuous_const)
    (by
      simpa only [twoStageBilevelInner_def] using
        isEffrosMeasurable_argmax (continuous_eval_triple (X := X) (Y := Y) (U := U)))

theorem measurable_optInnerPolicy :
    Measurable (optInnerPolicy : C(X × Y × U, ℝ) × X × U → Y) := by
  unfold optInnerPolicy
  exact MeasureTheory.measurable_measurableSelection _ _ _

theorem apply_optInnerPolicy (h : C(X × Y × U, ℝ)) (x : X) (u : U) :
    h (x, optInnerPolicy (h, x, u), u) = twoStageBilevelInner h x u := by
  unfold optInnerPolicy
  exact MeasureTheory.measurableSelection_mem
    (Φ := fun p : C(X × Y × U, ℝ) × X × U ↦
      {y : Y | p.1 (p.2.1, y, p.2.2) = twoStageBilevelInner p.1 p.2.1 p.2.2}) _ _ _ (h, x, u)

theorem twoStageObj_optInnerPolicy (ν : Measure U) (h : C(X × Y × U, ℝ)) (x : X) :
    twoStageObj ν h x (fun u ↦ optInnerPolicy (h, x, u)) = twoStageBilevelOuter ν h x := by
  rw [twoStageObj_def, twoStageBilevelOuter_def]
  congr 1; ext u
  exact apply_optInnerPolicy h x u

theorem twoStageObj_le_twoStageBilevelOuter (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (x : X) (g : U → Y) (hg : Measurable g) :
    twoStageObj ν h x g ≤ twoStageBilevelOuter ν h x := by
  rw [twoStageObj_def, twoStageBilevelOuter_def]
  exact integral_mono (integrable_eval_policy ν h x hg)
    (integrable_twoStageBilevelInner ν h x) fun u ↦ le_twoStageBilevelInner h x (g u) u

theorem twoStageMinOuter_le_twoStageObj (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (x : X) (g : U → Y) (hg : Measurable g) :
    twoStageMinOuter ν h x ≤ twoStageObj ν h x g := by
  rw [twoStageMinOuter_def, twoStageObj_def]
  exact integral_mono (integrable_twoStageMinInner ν h x)
    (integrable_eval_policy ν h x hg) fun u ↦ twoStageMinInner_le h x (g u) u

theorem twoStageObj_le_twoStageMax (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (x : X) (g : U → Y) (hg : Measurable g) :
    twoStageObj ν h x g ≤ twoStageMax ν h :=
  le_trans (twoStageObj_le_twoStageBilevelOuter ν h x g hg) (le_twoStageMax ν h x)

theorem twoStageMin_le_twoStageObj (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (x : X) (g : U → Y) (hg : Measurable g) :
    twoStageMin ν h ≤ twoStageObj ν h x g :=
  le_trans (twoStageMin_le ν h x) (twoStageMinOuter_le_twoStageObj ν h x g hg)

end InnerSelection

section OuterSelection

variable {X Y U : Type*}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Borel-measurable selector assigning to each continuous objective $h \in C(X \times Y \times U,
\mathbb{R})$ a maximizing fixed design $x^*(h) \in X$. -/
noncomputable def optDesign (ν : Measure U) [IsProbabilityMeasure ν] :
    C(X × Y × U, ℝ) → X :=
  MeasureTheory.measurableSelection
    (Φ := fun h : C(X × Y × U, ℝ) ↦ {x : X | twoStageBilevelOuter ν h x = twoStageMax ν h})
    (exists_eq_twoStageMax ν)
    (fun h ↦ isClosed_eq
      ((continuous_twoStageBilevelOuter ν).comp (continuous_const.prodMk continuous_id))
      continuous_const)
    (by
      simpa only [twoStageMax_def] using
        isEffrosMeasurable_argmax (continuous_twoStageBilevelOuter ν))

theorem measurable_optDesign (ν : Measure U) [IsProbabilityMeasure ν] :
    Measurable (optDesign ν : C(X × Y × U, ℝ) → X) := by
  unfold optDesign
  exact MeasureTheory.measurable_measurableSelection _ _ _

theorem twoStageBilevelOuter_optDesign (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    twoStageBilevelOuter ν h (optDesign ν h) = twoStageMax ν h := by
  unfold optDesign
  exact MeasureTheory.measurableSelection_mem
    (Φ := fun h : C(X × Y × U, ℝ) ↦ {x : X | twoStageBilevelOuter ν h x = twoStageMax ν h})
    _ _ _ h

/-- Borel-measurable selector assigning to each continuous objective $h$ a minimizing fixed design
$x_{\min}(h) \in X$. -/
noncomputable def optMinDesign (ν : Measure U) [IsProbabilityMeasure ν] :
    C(X × Y × U, ℝ) → X :=
  fun h ↦ optDesign ν (-h)

theorem optMinDesign_def (ν : Measure U) [IsProbabilityMeasure ν] (h : C(X × Y × U, ℝ)) :
    optMinDesign ν h = optDesign ν (-h) := by rfl

theorem measurable_optMinDesign (ν : Measure U) [IsProbabilityMeasure ν] :
    Measurable (optMinDesign ν : C(X × Y × U, ℝ) → X) := by
  exact (measurable_optDesign ν).comp continuous_neg.measurable

theorem twoStageMinOuter_optMinDesign (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    twoStageMinOuter ν h (optMinDesign ν h) = twoStageMin ν h := by
  rw [twoStageMinOuter_eq_neg_bilevelOuter_neg, twoStageMin_eq_neg_twoStageMax_neg,
    optMinDesign_def, twoStageBilevelOuter_optDesign]

end OuterSelection

section OuterAndJointSelection

variable {X Y U : Type*}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Jointly Borel-measurable optimal control policy $(h, u) \mapsto g^*_h(u) \in Y$ paired with
`optDesign ν h`. -/
noncomputable def optPolicy (ν : Measure U) [IsProbabilityMeasure ν] :
    C(X × Y × U, ℝ) × U → Y :=
  fun p ↦ optInnerPolicy (p.1, optDesign ν p.1, p.2)

theorem optPolicy_def (ν : Measure U) [IsProbabilityMeasure ν] (p : C(X × Y × U, ℝ) × U) :
    optPolicy ν p = optInnerPolicy (p.1, optDesign ν p.1, p.2) := by rfl

theorem measurable_optPolicy (ν : Measure U) [IsProbabilityMeasure ν] :
    Measurable (optPolicy ν : C(X × Y × U, ℝ) × U → Y) := by
  exact measurable_optInnerPolicy.comp
    (measurable_fst.prodMk (((measurable_optDesign ν).comp measurable_fst).prodMk measurable_snd))

theorem measurable_optPolicy_right (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    Measurable (fun u : U ↦ optPolicy ν (h, u)) :=
  (measurable_optPolicy ν).comp (measurable_const.prodMk measurable_id)

theorem apply_optPolicy (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (u : U) :
    h (optDesign ν h, optPolicy ν (h, u), u) = twoStageBilevelInner h (optDesign ν h) u := by
  rw [optPolicy_def]
  exact apply_optInnerPolicy h (optDesign ν h) u

theorem twoStageObj_optDesign_optPolicy (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    twoStageObj ν h (optDesign ν h) (fun u ↦ optPolicy ν (h, u)) = twoStageMax ν h := by
  simp only [optPolicy_def]
  rw [twoStageObj_optInnerPolicy, twoStageBilevelOuter_optDesign]

/-- Jointly Borel-measurable minimizing control policy $(h, u) \mapsto g_{\min, h}(u) \in Y$. -/
noncomputable def optMinPolicy (ν : Measure U) [IsProbabilityMeasure ν] :
    C(X × Y × U, ℝ) × U → Y :=
  fun p ↦ optPolicy ν (-p.1, p.2)

theorem optMinPolicy_def (ν : Measure U) [IsProbabilityMeasure ν] (p : C(X × Y × U, ℝ) × U) :
    optMinPolicy ν p = optPolicy ν (-p.1, p.2) := by rfl

theorem measurable_optMinPolicy (ν : Measure U) [IsProbabilityMeasure ν] :
    Measurable (optMinPolicy ν : C(X × Y × U, ℝ) × U → Y) := by
  exact (measurable_optPolicy ν).comp
    ((continuous_neg.measurable.comp measurable_fst).prodMk measurable_snd)

theorem measurable_optMinPolicy_right (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    Measurable (fun u : U ↦ optMinPolicy ν (h, u)) :=
  (measurable_optMinPolicy ν).comp (measurable_const.prodMk measurable_id)

theorem apply_optMinPolicy (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) (u : U) :
    h (optMinDesign ν h, optMinPolicy ν (h, u), u) =
      twoStageMinInner h (optMinDesign ν h) u := by
  have h1 := apply_optPolicy ν (-h) u
  simp only [ContinuousMap.neg_apply] at h1
  rw [twoStageMinInner_eq_neg_bilevelInner_neg, optMinDesign_def, optMinPolicy_def]
  linarith

theorem twoStageObj_optMinDesign_optMinPolicy (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    twoStageObj ν h (optMinDesign ν h) (fun u ↦ optMinPolicy ν (h, u)) = twoStageMin ν h := by
  have h1 := twoStageObj_optDesign_optPolicy ν (-h)
  rw [twoStageObj_neg] at h1
  rw [twoStageMin_eq_neg_twoStageMax_neg, optMinDesign_def]
  simp only [optMinPolicy_def]
  linarith

theorem twoStageMax_eq_iSup_twoStageObj (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    twoStageMax ν h =
      ⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, twoStageObj ν h x g.1 := by
  have : Nonempty {g : U → Y // Measurable g} :=
    ⟨⟨fun u ↦ optPolicy ν (h, u), measurable_optPolicy_right ν h⟩⟩
  have hbdd_g : ∀ x : X, BddAbove (Set.range fun g : {g : U → Y // Measurable g} ↦
      twoStageObj ν h x g.1) := fun x ↦
    ⟨twoStageMax ν h, by rintro _ ⟨g, rfl⟩; exact twoStageObj_le_twoStageMax ν h x g.1 g.2⟩
  have hbdd_x : BddAbove (Set.range fun x : X ↦
      ⨆ g : {g : U → Y // Measurable g}, twoStageObj ν h x g.1) :=
    ⟨twoStageMax ν h, by
      rintro _ ⟨x, rfl⟩
      exact ciSup_le fun g ↦ twoStageObj_le_twoStageMax ν h x g.1 g.2⟩
  apply le_antisymm
  · rw [← twoStageObj_optDesign_optPolicy ν h]
    exact le_trans
      (le_ciSup (hbdd_g (optDesign ν h))
        ⟨fun u ↦ optPolicy ν (h, u), measurable_optPolicy_right ν h⟩)
      (le_ciSup hbdd_x (optDesign ν h))
  · exact ciSup_le fun x ↦ ciSup_le fun g ↦ twoStageObj_le_twoStageMax ν h x g.1 g.2

theorem twoStageMin_eq_iInf_twoStageObj (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    twoStageMin ν h =
      ⨅ x : X, ⨅ g : {g : U → Y // Measurable g}, twoStageObj ν h x g.1 := by
  have : Nonempty {g : U → Y // Measurable g} :=
    ⟨⟨fun u ↦ optMinPolicy ν (h, u), measurable_optMinPolicy_right ν h⟩⟩
  have hbdd_g : ∀ x : X, BddBelow (Set.range fun g : {g : U → Y // Measurable g} ↦
      twoStageObj ν h x g.1) := fun x ↦
    ⟨twoStageMin ν h, by rintro _ ⟨g, rfl⟩; exact twoStageMin_le_twoStageObj ν h x g.1 g.2⟩
  have hbdd_x : BddBelow (Set.range fun x : X ↦
      ⨅ g : {g : U → Y // Measurable g}, twoStageObj ν h x g.1) :=
    ⟨twoStageMin ν h, by
      rintro _ ⟨x, rfl⟩
      exact le_ciInf fun g ↦ twoStageMin_le_twoStageObj ν h x g.1 g.2⟩
  apply le_antisymm
  · exact le_ciInf fun x ↦ le_ciInf fun g ↦ twoStageMin_le_twoStageObj ν h x g.1 g.2
  · rw [← twoStageObj_optMinDesign_optMinPolicy ν h]
    exact le_trans (ciInf_le hbdd_x (optMinDesign ν h))
      (ciInf_le (hbdd_g (optMinDesign ν h))
        ⟨fun u ↦ optMinPolicy ν (h, u), measurable_optMinPolicy_right ν h⟩)

theorem exists_measurable_maximizer_twoStageObj (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    ∃ x : X, ∃ g : U → Y, Measurable g ∧ twoStageObj ν h x g = twoStageMax ν h ∧
      ∀ x' : X, ∀ g' : U → Y, Measurable g' → twoStageObj ν h x' g' ≤ twoStageObj ν h x g :=
  ⟨optDesign ν h, fun u ↦ optPolicy ν (h, u), measurable_optPolicy_right ν h,
    twoStageObj_optDesign_optPolicy ν h, fun x' g' hg' ↦ by
      rw [twoStageObj_optDesign_optPolicy ν h]
      exact twoStageObj_le_twoStageMax ν h x' g' hg'⟩

theorem exists_measurable_minimizer_twoStageObj (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    ∃ x : X, ∃ g : U → Y, Measurable g ∧ twoStageObj ν h x g = twoStageMin ν h ∧
      ∀ x' : X, ∀ g' : U → Y, Measurable g' → twoStageObj ν h x g ≤ twoStageObj ν h x' g' :=
  ⟨optMinDesign ν h, fun u ↦ optMinPolicy ν (h, u), measurable_optMinPolicy_right ν h,
    twoStageObj_optMinDesign_optMinPolicy ν h, fun x' g' hg' ↦ by
      rw [twoStageObj_optMinDesign_optMinPolicy ν h]
      exact twoStageMin_le_twoStageObj ν h x' g' hg'⟩

end OuterAndJointSelection

end MeasurableSelection

/-! ### Sequential Observation Model, Filtration, and Noise Independence -/

section SequentialFiltration

section SeqDefs

variable {X Y U Ω : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]

/-- Sequential noisy observation $v_n(\omega) = f(\omega)(x_n(\omega)) + \varepsilon_n(\omega)$.
-/
def seqObs (f : Ω → C(X × Y × U, ℝ)) (xDesign : ℕ → Ω → X × Y × U)
    (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  f ω (xDesign n ω) + ε n ω

theorem seqObs_def (f : Ω → C(X × Y × U, ℝ)) (xDesign : ℕ → Ω → X × Y × U)
    (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    seqObs f xDesign ε n ω = f ω (xDesign n ω) + ε n ω := by rfl

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

/-- Recursive $\sigma$-algebra sequence generated by the initial $\sigma$-algebra $\mathcal{F}_0$
and the first $n$ design points and noisy observations. -/
@[instance_reducible]
def seqSigma (ℱ₀ : MeasurableSpace Ω) (f : Ω → C(X × Y × U, ℝ))
    (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ) : ℕ → MeasurableSpace Ω
  | 0 => ℱ₀
  | n + 1 =>
      seqSigma ℱ₀ f xDesign ε n ⊔
        MeasurableSpace.comap (xDesign n) inferInstance ⊔
        MeasurableSpace.comap (seqObs f xDesign ε n) inferInstance

@[simp]
theorem seqSigma_zero (ℱ₀ : MeasurableSpace Ω) (f : Ω → C(X × Y × U, ℝ))
    (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ) :
    seqSigma ℱ₀ f xDesign ε 0 = ℱ₀ := by rfl

@[simp]
theorem seqSigma_succ (ℱ₀ : MeasurableSpace Ω) (f : Ω → C(X × Y × U, ℝ))
    (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ) (n : ℕ) :
    seqSigma ℱ₀ f xDesign ε (n + 1) =
      seqSigma ℱ₀ f xDesign ε n ⊔
        MeasurableSpace.comap (xDesign n) inferInstance ⊔
        MeasurableSpace.comap (seqObs f xDesign ε n) inferInstance := by rfl

theorem seqSigma_mono (ℱ₀ : MeasurableSpace Ω) (f : Ω → C(X × Y × U, ℝ))
    (xDesign : ℕ → Ω → X × Y × U) (ε : ℕ → Ω → ℝ) :
    Monotone (seqSigma ℱ₀ f xDesign ε) :=
  monotone_nat_of_le_succ fun _n ↦ le_trans le_sup_left le_sup_left

end SeqDefs

/-- Joint independence of the $n$-th observation noise $\varepsilon_n$ from the latent function
$f$, the initial $\sigma$-algebra $\mathcal{F}_0$, and all past noises
$(\varepsilon_0, \dots, \varepsilon_{n-1})$. -/
theorem indep_noise_of_joint_indep
    {Ω α : Type*} [MeasurableSpace α] {ℱ₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hℱ₀ : ℱ₀ ≤ mΩ)
    {f : Ω → α} (hf : Measurable[mΩ] f)
    {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable[mΩ] (ε k))
    (h_init : Indep
      (MeasurableSpace.comap f inferInstance ⊔
        ⨆ k, MeasurableSpace.comap (ε k) inferInstance) ℱ₀ P)
    (h_fε : IndepFun f (fun ω k ↦ ε k ω) P)
    (h_ε : iIndepFun ε P) (n : ℕ) :
    Indep (MeasurableSpace.comap (ε n) inferInstance)
      (MeasurableSpace.comap f inferInstance ⊔ ℱ₀ ⊔
        ⨆ (k : Fin n), MeasurableSpace.comap (ε k) inferInstance) P := by
  set mF : MeasurableSpace Ω := MeasurableSpace.comap f inferInstance
  set mE : ℕ → MeasurableSpace Ω := fun k ↦ MeasurableSpace.comap (ε k) inferInstance
  set mE_all : MeasurableSpace Ω := ⨆ k : ℕ, mE k
  set mE_lt : MeasurableSpace Ω := ⨆ (k : Fin n), mE k
  have hmF_le : mF ≤ mΩ := hf.comap_le
  have hmE_le : ∀ k, mE k ≤ mΩ := fun k ↦ (hε k).comap_le
  have hmE_lt_le_all : mE_lt ≤ mE_all := iSup_le fun k ↦ le_iSup mE k.1
  have hmE_lt_le : mE_lt ≤ mΩ := iSup_le fun k ↦ hmE_le k.1
  have h_comap_pi : MeasurableSpace.comap (fun ω k ↦ ε k ω) inferInstance = mE_all := by
    change MeasurableSpace.comap (fun ω k ↦ ε k ω) MeasurableSpace.pi = mE_all
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    congr 1; ext k; rw [MeasurableSpace.comap_comp]
  have h_indep_F_Eall : Indep mF mE_all P := by
    rw [IndepFun_iff_Indep, h_comap_pi] at h_fε; exact h_fε
  have h_indep_En_Elt : Indep (mE n) mE_lt P := by
    have hi : iIndep mE P := (iIndepFun_iff_iIndep _ _ _).mp h_ε
    have h1 := indep_iSup_of_disjoint hmE_le hi
      (Set.disjoint_singleton_left.mpr (lt_irrefl n) : Disjoint ({n} : Set ℕ) {k : ℕ | k < n})
    exact indep_of_indep_of_le h1
      (le_iSup₂ (f := fun k (_ : k ∈ ({n} : Set ℕ)) ↦ mE k) n rfl)
      (iSup_le fun k ↦ le_iSup₂ (f := fun j (_ : j ∈ {k : ℕ | k < n}) ↦ mE j) k.1 k.2)
  set p₁ : Set (Set Ω) := {A : Set Ω | MeasurableSet[mE n] A}
  set p₂ : Set (Set Ω) :=
    {S : Set Ω | ∃ B C D : Set Ω,
      MeasurableSet[mF] B ∧ MeasurableSet[ℱ₀] C ∧ MeasurableSet[mE_lt] D ∧ S = B ∩ C ∩ D}
  have hp₁ : IsPiSystem p₁ := fun _ hA _ hB _ ↦ @MeasurableSet.inter _ (mE n) _ _ hA hB
  have hp₂ : IsPiSystem p₂ := by
    rintro _ ⟨B₁, C₁, D₁, hB₁, hC₁, hD₁, rfl⟩ _ ⟨B₂, C₂, D₂, hB₂, hC₂, hD₂, rfl⟩ _
    refine ⟨B₁ ∩ B₂, C₁ ∩ C₂, D₁ ∩ D₂,
      @MeasurableSet.inter _ mF _ _ hB₁ hB₂,
      @MeasurableSet.inter _ ℱ₀ _ _ hC₁ hC₂,
      @MeasurableSet.inter _ mE_lt _ _ hD₁ hD₂, ?_⟩
    ext ω; simp only [Set.mem_inter_iff]; tauto
  have hgen₁ : mE n = MeasurableSpace.generateFrom p₁ :=
    (@MeasurableSpace.generateFrom_measurableSet Ω (mE n)).symm
  have hgen₂ : mF ⊔ ℱ₀ ⊔ mE_lt = MeasurableSpace.generateFrom p₂ := by
    apply le_antisymm
    · refine sup_le (sup_le ?_ ?_) ?_
      · intro B hB; exact MeasurableSpace.measurableSet_generateFrom
          ⟨B, Set.univ, Set.univ, hB, MeasurableSet.univ, MeasurableSet.univ, by simp⟩
      · intro C hC; exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, C, Set.univ, MeasurableSet.univ, hC, MeasurableSet.univ, by simp⟩
      · intro D hD; exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, Set.univ, D, MeasurableSet.univ, MeasurableSet.univ, hD, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨B, C, D, hB, hC, hD, rfl⟩
      have hleB : mF ≤ mF ⊔ ℱ₀ ⊔ mE_lt := le_trans le_sup_left le_sup_left
      have hleC : ℱ₀ ≤ mF ⊔ ℱ₀ ⊔ mE_lt := le_trans le_sup_right le_sup_left
      have hleD : mE_lt ≤ mF ⊔ ℱ₀ ⊔ mE_lt := le_sup_right
      exact @MeasurableSet.inter _ (mF ⊔ ℱ₀ ⊔ mE_lt) _ _
        (@MeasurableSet.inter _ (mF ⊔ ℱ₀ ⊔ mE_lt) _ _ (hleB B hB) (hleC C hC)) (hleD D hD)
  have hindep_sets : IndepSets p₁ p₂ P := by
    rw [IndepSets_iff]
    rintro A _ hA ⟨B, C, D, hB, hC, hD, rfl⟩
    have hA_all : MeasurableSet[mE_all] A := (le_iSup mE n : mE n ≤ mE_all) A hA
    have hD_all : MeasurableSet[mE_all] D := hmE_lt_le_all D hD
    have hAD_all : MeasurableSet[mE_all] (A ∩ D) := @MeasurableSet.inter _ mE_all _ _ hA_all hD_all
    have hleF : mF ≤ mF ⊔ mE_all := le_sup_left
    have hleE : mE_all ≤ mF ⊔ mE_all := le_sup_right
    have hABD_FE : MeasurableSet[mF ⊔ mE_all] (B ∩ (A ∩ D)) :=
      @MeasurableSet.inter _ (mF ⊔ mE_all) _ _ (hleF B hB) (hleE (A ∩ D) hAD_all)
    have hBD_FE : MeasurableSet[mF ⊔ mE_all] (B ∩ D) :=
      @MeasurableSet.inter _ (mF ⊔ mE_all) _ _ (hleF B hB) (hleE D hD_all)
    have h1 : A ∩ (B ∩ C ∩ D) = (B ∩ (A ∩ D)) ∩ C := by ext ω; simp only [Set.mem_inter_iff]; tauto
    have h2 : B ∩ C ∩ D = (B ∩ D) ∩ C := by ext ω; simp only [Set.mem_inter_iff]; tauto
    have h_init_eq := (Indep_iff _ _ _).mp h_init
    have h_fε_eq := (Indep_iff _ _ _).mp h_indep_F_Eall
    have h_en_eq := (Indep_iff _ _ _).mp h_indep_En_Elt
    rw [h1, h_init_eq _ _ hABD_FE hC, h_fε_eq _ _ hB hAD_all, h_en_eq _ _ hA hD,
      h2, h_init_eq _ _ hBD_FE hC, h_fε_eq _ _ hB hD_all]
    ring
  exact hindep_sets.indep (hmE_le n) (sup_le (sup_le hmF_le hℱ₀) hmE_lt_le) hp₁ hp₂ hgen₁ hgen₂

section SeqFiltrationProps

variable {X Y U Ω : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

theorem measurable_eval_continuousMap :
    Measurable (fun p : C(X × Y × U, ℝ) × (X × Y × U) ↦ p.1 p.2) :=
  continuous_eval.measurable

theorem measurable_seqObs {m : MeasurableSpace Ω}
    {f : Ω → C(X × Y × U, ℝ)} (hf : Measurable[m] f)
    {xDesign : ℕ → Ω → X × Y × U} {n : ℕ} (hx : Measurable[m] (xDesign n))
    {ε : ℕ → Ω → ℝ} (hε : Measurable[m] (ε n)) :
    Measurable[m] (seqObs f xDesign ε n) :=
  ((measurable_eval_continuousMap (X := X) (Y := Y) (U := U)).comp (hf.prodMk hx)).add hε

theorem seqSigma_le (ℱ₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hℱ₀ : ℱ₀ ≤ mΩ)
    (f : Ω → C(X × Y × U, ℝ)) (hf : Measurable[mΩ] f)
    (xDesign : ℕ → Ω → X × Y × U) (hx : ∀ n, Measurable[mΩ] (xDesign n))
    (ε : ℕ → Ω → ℝ) (hε : ∀ n, Measurable[mΩ] (ε n)) :
    ∀ n, seqSigma ℱ₀ f xDesign ε n ≤ mΩ
  | 0 => hℱ₀
  | n + 1 => by
      rw [seqSigma_succ]
      exact sup_le
        (sup_le (seqSigma_le ℱ₀ hℱ₀ f hf xDesign hx ε hε n) (hx n).comap_le)
        (measurable_seqObs hf (hx n) (hε n)).comap_le

/-- The sequential observation filtration $(\mathcal{F}_n)_{n \in \mathbb{N}}$ generated by the
initial $\sigma$-algebra $\mathcal{F}_0$ and the design-observation history
$(\tilde{x}_0, v_0, \dots, \tilde{x}_{n-1}, v_{n-1})$. -/
def seqFiltration (ℱ₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hℱ₀ : ℱ₀ ≤ mΩ)
    (f : Ω → C(X × Y × U, ℝ)) (hf : Measurable[mΩ] f)
    (xDesign : ℕ → Ω → X × Y × U) (hx : ∀ n, Measurable[mΩ] (xDesign n))
    (ε : ℕ → Ω → ℝ) (hε : ∀ n, Measurable[mΩ] (ε n)) : Filtration ℕ mΩ where
  seq := seqSigma ℱ₀ f xDesign ε
  mono' := seqSigma_mono ℱ₀ f xDesign ε
  le' := seqSigma_le ℱ₀ hℱ₀ f hf xDesign hx ε hε

section SeqFiltrationAPI

variable (ℱ₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hℱ₀ : ℱ₀ ≤ mΩ)
  (f : Ω → C(X × Y × U, ℝ)) (hf : Measurable[mΩ] f)
  (xDesign : ℕ → Ω → X × Y × U) (hx : ∀ n, Measurable[mΩ] (xDesign n))
  (ε : ℕ → Ω → ℝ) (hε : ∀ n, Measurable[mΩ] (ε n))

@[simp]
theorem seqFiltration_zero : seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε 0 = ℱ₀ := by rfl

@[simp]
theorem seqFiltration_succ (n : ℕ) :
    seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε (n + 1) =
      seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε n ⊔
        MeasurableSpace.comap (xDesign n) inferInstance ⊔
        MeasurableSpace.comap (seqObs f xDesign ε n) inferInstance := by rfl

theorem seqFiltration_succ_of_adapted (n : ℕ)
    (hxn : Measurable[seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε n] (xDesign n)) :
    seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε (n + 1) =
      seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε n ⊔
        MeasurableSpace.comap (seqObs f xDesign ε n) inferInstance := by
  rw [seqFiltration_succ, sup_eq_left.mpr hxn.comap_le]

theorem measurable_xDesign_succ (n : ℕ) :
    Measurable[seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε (n + 1)] (xDesign n) := by
  rw [measurable_iff_comap_le, seqFiltration_succ]
  exact le_trans le_sup_right le_sup_left

theorem measurable_seqObs_succ (n : ℕ) :
    Measurable[seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε (n + 1)]
      (seqObs f xDesign ε n) := by
  rw [measurable_iff_comap_le, seqFiltration_succ]
  exact le_sup_right

theorem seqFiltration_le_init_sup_f_sup_noise :
    ∀ n : ℕ,
      (∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε k] (xDesign k)) →
      seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε n ≤
        ℱ₀ ⊔ MeasurableSpace.comap f inferInstance ⊔
          ⨆ (k : Fin n), MeasurableSpace.comap (ε k) inferInstance
  | 0, _ => le_trans le_sup_left le_sup_left
  | n + 1, hadapt => by
      have hprev := seqFiltration_le_init_sup_f_sup_noise n
        fun k hk ↦ hadapt k (Nat.lt_succ_of_lt hk)
      have hxn_adapt := hadapt n (Nat.lt_succ_self n)
      rw [seqFiltration_succ_of_adapted ℱ₀ hℱ₀ f hf xDesign hx ε hε n hxn_adapt]
      have hprevM :
          seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε n ≤
            ℱ₀ ⊔ MeasurableSpace.comap f inferInstance ⊔
              ⨆ (k : Fin (n + 1)), MeasurableSpace.comap (ε k) inferInstance := by
        refine le_trans hprev (sup_le (sup_le (le_trans le_sup_left le_sup_left)
          (le_trans le_sup_right le_sup_left)) (le_trans ?_ le_sup_right))
        exact iSup_le fun k ↦
          le_iSup (fun j : Fin (n + 1) ↦ MeasurableSpace.comap (ε j) inferInstance)
            ⟨k.1, Nat.lt_succ_of_lt k.2⟩
      have hf_M :
          Measurable[ℱ₀ ⊔ MeasurableSpace.comap f inferInstance ⊔
            ⨆ (k : Fin (n + 1)), MeasurableSpace.comap (ε k) inferInstance] f := by
        rw [measurable_iff_comap_le]; exact le_trans le_sup_right le_sup_left
      have hε_M :
          Measurable[ℱ₀ ⊔ MeasurableSpace.comap f inferInstance ⊔
            ⨆ (k : Fin (n + 1)), MeasurableSpace.comap (ε k) inferInstance] (ε n) := by
        rw [measurable_iff_comap_le]
        exact le_trans
          (le_iSup (fun j : Fin (n + 1) ↦ MeasurableSpace.comap (ε j) inferInstance)
            ⟨n, Nat.lt_succ_self n⟩)
          le_sup_right
      exact sup_le hprevM (measurable_seqObs hf_M (hxn_adapt.mono hprevM le_rfl) hε_M).comap_le

theorem seqFiltration_le_init_sup_f_sup_noise_lt (n : ℕ)
    (hadapt : ∀ k < n,
      Measurable[seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε k] (xDesign k)) :
    seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε n ≤
      ℱ₀ ⊔ MeasurableSpace.comap f inferInstance ⊔
        ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (ε k) inferInstance := by
  refine le_trans (seqFiltration_le_init_sup_f_sup_noise ℱ₀ hℱ₀ f hf xDesign hx ε hε n hadapt) ?_
  refine sup_le le_sup_left (le_trans ?_ le_sup_right)
  exact iSup_le fun k ↦
    le_iSup₂ (f := fun (j : ℕ) (_ : j < n) ↦ MeasurableSpace.comap (ε j) inferInstance) k.1 k.2

end SeqFiltrationAPI

theorem indep_noise_f_sup_seqFiltration
    {ℱ₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hℱ₀ : ℱ₀ ≤ mΩ)
    {f : Ω → C(X × Y × U, ℝ)} (hf : Measurable[mΩ] f)
    {xDesign : ℕ → Ω → X × Y × U} (hx : ∀ n, Measurable[mΩ] (xDesign n))
    {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable[mΩ] (ε k))
    (h_init : Indep
      (MeasurableSpace.comap f inferInstance ⊔
        ⨆ k, MeasurableSpace.comap (ε k) inferInstance) ℱ₀ P)
    (h_fε : IndepFun f (fun ω k ↦ ε k ω) P)
    (h_ε : iIndepFun ε P) (n : ℕ)
    (hadapt : ∀ k < n,
      Measurable[seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε k] (xDesign k)) :
    Indep (MeasurableSpace.comap (ε n) inferInstance)
      (MeasurableSpace.comap f inferInstance ⊔
        seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε n) P := by
  have hbase := indep_noise_of_joint_indep hℱ₀ hf hε h_init h_fε h_ε n
  have hle_fil := seqFiltration_le_init_sup_f_sup_noise ℱ₀ hℱ₀ f hf xDesign hx ε hε n hadapt
  refine indep_of_indep_of_le_right hbase ?_
  refine sup_le (le_trans le_sup_left le_sup_left) (le_trans hle_fil ?_)
  refine sup_le (sup_le (le_trans le_sup_right le_sup_left) (le_trans le_sup_left le_sup_left))
    le_sup_right

theorem indep_noise_seqFiltration
    {ℱ₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hℱ₀ : ℱ₀ ≤ mΩ)
    {f : Ω → C(X × Y × U, ℝ)} (hf : Measurable[mΩ] f)
    {xDesign : ℕ → Ω → X × Y × U} (hx : ∀ n, Measurable[mΩ] (xDesign n))
    {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable[mΩ] (ε k))
    (h_init : Indep
      (MeasurableSpace.comap f inferInstance ⊔
        ⨆ k, MeasurableSpace.comap (ε k) inferInstance) ℱ₀ P)
    (h_fε : IndepFun f (fun ω k ↦ ε k ω) P)
    (h_ε : iIndepFun ε P) (n : ℕ)
    (hadapt : ∀ k < n,
      Measurable[seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε k] (xDesign k)) :
    Indep (MeasurableSpace.comap (ε n) inferInstance)
      (seqFiltration ℱ₀ hℱ₀ f hf xDesign hx ε hε n) P :=
  indep_of_indep_of_le_right
    (indep_noise_f_sup_seqFiltration hℱ₀ hf hx hε h_init h_fε h_ε n hadapt) le_sup_right

end SeqFiltrationProps

end SequentialFiltration

end Papers.arxiv_2408_17387
