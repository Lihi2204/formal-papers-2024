module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Evans, Gun Ho Jang, "Relative
   belief inferences from decision theory", arXiv:2406.08732v1, https://arxiv.org/abs/2406.08732.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2406_08732.CredibleRegions

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.LiminfLimsup

/-!
# Continuous-Space Convergence of Relative Belief Credible Regions

Formalization of Theorems 10 and 11 and their Appendix proofs (lines 1024–1056 and 1233–1331 of
`arXiv:2406.08732v1`), together with a conjugate Gaussian location joint non-vacuity verification,
proved under standard Lean axioms: convergence in symmetric difference of undiscretized relative
belief credible regions (`Theorem 10`) and iterated limits of undiscretized lowest posterior loss
credible regions (`Theorem 11`) under a regular discretization.

## Main declarations

- **Continuous convergence (`Theorem 10`)**: `undiscretizedRBCredibleRegion`,
  `continuous_rbTailProb_iff_measure_eq_zero`,
  `tendsto_measureReal_symmDiff_cellRBRatio_superlevel`,
  `tendsto_measureReal_symmDiff_undiscretizedRBCredibleRegion`,
  `tendsto_measure_symmDiff_undiscretizedRBCredibleRegion`.
- **Iterated lowest-loss convergence (`Theorem 11`)**: `undiscretizedLowestLossRegion`,
  `measurableSet_liminf_undiscretizedLowestLossRegion`,
  `measurableSet_limsup_undiscretizedLowestLossRegion`,
  `undiscretizedRBCredibleRegion_subset_liminf_and_limsup_subset`,
  `tendsto_measureReal_symmDiff_liminf_undiscretizedLowestLossRegion`,
  `tendsto_measureReal_symmDiff_limsup_undiscretizedLowestLossRegion`,
  `tendsto_measureReal_symmDiff_liminf_undiscretizedLowestLossRegion_exact`,
  `tendsto_measureReal_symmDiff_limsup_undiscretizedLowestLossRegion_exact`.
- **Gaussian location joint non-vacuity benchmark**: `gaussianLocPrior`, `gaussianLocLik`,
  `gaussianLocPosterior`, `gaussianLocation_satisfies_continuous_rb_hypotheses`.

## Source correspondence

Corresponds to Section 5 (lines 1024–1056) and the Appendix (lines 1233–1331) of
`arXiv:2406.08732v1`:
- Lines 1024–1042, 1233–1298: Theorem 10 (`undiscretizedRBCredibleRegion`,
  `tendsto_measureReal_symmDiff_undiscretizedRBCredibleRegion`,
  `tendsto_measure_symmDiff_undiscretizedRBCredibleRegion`).
- Lines 1046–1056, 1300–1331: Theorem 11 (`undiscretizedLowestLossRegion`,
  `tendsto_measureReal_symmDiff_liminf_undiscretizedLowestLossRegion`,
  `tendsto_measureReal_symmDiff_limsup_undiscretizedLowestLossRegion`,
  `tendsto_measureReal_symmDiff_liminf_undiscretizedLowestLossRegion_exact`,
  `tendsto_measureReal_symmDiff_limsup_undiscretizedLowestLossRegion_exact`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology symmDiff

namespace Papers.arxiv_2406_08732

/-! ### Section 5, Theorem 10: Convergence of Undiscretized Credible Regions -/

section ContinuousTheorem10

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- Undiscretized relative belief $\gamma$-credible region
$C_{\Psi,\lambda,\gamma}(x) = \bigcup_{u \in C^*_{\Psi,\lambda,\gamma}(x)} B_\lambda(u)$. -/
noncomputable def undiscretizedRBCredibleRegion {νΨ : Measure E} {πΨ : E → ℝ}
    (D : RegularDiscretization νΨ πΨ) (πPost : E → ℝ) (lam γ : ℝ) : Set E :=
  D.undiscretize lam (rbCredibleRegion Measure.count (D.discretizedPrior lam)
    (D.discretizedPosterior πPost lam) γ)

/-- Definitional unfolding of `undiscretizedRBCredibleRegion`. -/
lemma undiscretizedRBCredibleRegion_def {νΨ : Measure E} {πΨ : E → ℝ}
    (D : RegularDiscretization νΨ πΨ) (πPost : E → ℝ) (lam γ : ℝ) :
    undiscretizedRBCredibleRegion D πPost lam γ =
      D.undiscretize lam (rbCredibleRegion Measure.count (D.discretizedPrior lam)
        (D.discretizedPosterior πPost lam) γ) := by rfl

/-- Measurability of `undiscretizedRBCredibleRegion` for $\lambda > 0$. -/
lemma measurableSet_undiscretizedRBCredibleRegion {νΨ : Measure E} {πΨ : E → ℝ}
    (D : RegularDiscretization νΨ πΨ) (πPost : E → ℝ) {lam : ℝ} (hlam : 0 < lam) (γ : ℝ) :
    MeasurableSet (undiscretizedRBCredibleRegion D πPost lam γ) :=
  D.measurableSet_undiscretize hlam _

/-- Characterization of `undiscretizedRBCredibleRegion` via cell relative belief ratios. -/
lemma undiscretizedRBCredibleRegion_eq {νΨ : Measure E} {πΨ : E → ℝ}
    (D : RegularDiscretization νΨ πΨ) (πPost : E → ℝ) {lam : ℝ} (hlam : 0 < lam) (γ : ℝ) :
    undiscretizedRBCredibleRegion D πPost lam γ =
      {ψ : E | rbCredibleThreshold Measure.count (D.discretizedPrior lam)
        (D.discretizedPosterior πPost lam) γ ≤ D.cellRBRatio πPost lam ψ} :=
  D.undiscretize_rbCredibleRegion_discretized hlam πPost γ

omit [PseudoMetricSpace E] in
private lemma measurable_relativeBeliefRatio_conv {πΨ πPost : E → ℝ}
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost) :
    Measurable (relativeBeliefRatio πΨ πPost) := by
  have heq : relativeBeliefRatio πΨ πPost = fun ψ ↦ πPost ψ / πΨ ψ := by
    ext ψ; rw [relativeBeliefRatio_apply]
  rw [heq]
  exact hπPost_meas.div hπΨ_meas

omit [PseudoMetricSpace E] in
private lemma measurableSet_rbCredibleRegion_conv {νΨ : Measure E} {πΨ πPost : E → ℝ} (γ : ℝ)
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost) :
    MeasurableSet (rbCredibleRegion νΨ πΨ πPost γ) := by
  have heq : rbCredibleRegion νΨ πΨ πPost γ =
      {ψ | rbCredibleThreshold νΨ πΨ πPost γ ≤ relativeBeliefRatio πΨ πPost ψ} := by
    ext ψ; rw [mem_rbCredibleRegion_iff]; rfl
  rw [heq]
  exact measurableSet_le measurable_const (measurable_relativeBeliefRatio_conv hπΨ_meas hπPost_meas)

omit [PseudoMetricSpace E] in
/-- Continuity of the posterior tail function
$c \mapsto \Pi_\Psi(RB_\Psi(\psi \mid x) \ge c \mid x)$ is equivalent to $RB_\Psi(\cdot \mid x)$
having no posterior point masses $\Pi_\Psi(\{\psi : RB_\Psi(\psi \mid x) = c\} \mid x) = 0$ for
every $c \in \mathbb{R}$. -/
theorem continuous_rbTailProb_iff_measure_eq_zero
    {νΨ : Measure E} {πΨ πPost : E → ℝ}
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    [IsFiniteMeasure (densityMeasure νΨ πPost)] :
    Continuous (fun c : ℝ ↦
      (densityMeasure νΨ πPost).real {ψ | c ≤ relativeBeliefRatio πΨ πPost ψ}) ↔
      ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0 := by
  set μPost := densityMeasure νΨ πPost
  set f := relativeBeliefRatio πΨ πPost
  have hf_meas : Measurable f := measurable_relativeBeliefRatio_conv hπΨ_meas hπPost_meas
  let F : ℝ → ℝ := fun c ↦ μPost.real {ψ | c ≤ f ψ}
  have hF_anti : Antitone F := fun a b hab ↦ measureReal_mono fun ψ hψ ↦ le_trans hab hψ
  have hF_left : ∀ c : ℝ, Tendsto F (𝓝[<] c) (𝓝 (F c)) := fun c ↦ by
    have h_tend_nat : Tendsto (fun n : ℕ ↦ F (c - 1 / ((n : ℝ) + 1))) atTop (𝓝 (F c)) := by
      let S : ℕ → Set E := fun n ↦ {ψ | c - 1 / ((n : ℝ) + 1) ≤ f ψ}
      have hS_meas : ∀ n, NullMeasurableSet (S n) μPost := fun n ↦
        (measurableSet_le measurable_const hf_meas).nullMeasurableSet
      have hS_anti : Antitone S := fun m n hmn ψ hψ ↦ by
        have hm' : c - 1 / ((n : ℝ) + 1) ≤ f ψ := hψ
        change c - 1 / ((m : ℝ) + 1) ≤ f ψ
        have hle_cast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
          linarith
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hle_cast
        linarith
      have hS_inter : (⋂ n, S n) = {ψ | c ≤ f ψ} := by
        ext ψ
        simp only [mem_iInter, mem_ofPred_eq, S]
        refine ⟨fun h ↦ ?_, fun h n ↦ by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith⟩
        have ht : Tendsto (fun n : ℕ ↦ c - 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
          have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.sub ht0
        exact le_of_tendsto ht (Eventually.of_forall h)
      have ht_enn := tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top μPost _⟩
      rw [hS_inter] at ht_enn
      simpa [Measure.real, Function.comp_def, F, S] using
        (ENNReal.tendsto_toReal (measure_ne_top μPost _)).comp ht_enn
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_tend_nat ε hε
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun x hx_lt hx_dist ↦ ?_⟩
    rw [Real.dist_eq] at hx_dist ⊢
    have hx_ge : c - 1 / ((N : ℝ) + 1) ≤ x := by
      have := (abs_lt.mp hx_dist).1; linarith
    have hF_mono : F c ≤ F x := hF_anti (le_of_lt hx_lt)
    have hF_ub : F x ≤ F (c - 1 / ((N : ℝ) + 1)) := hF_anti hx_ge
    have hN_spec := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hN_spec
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hF_right : ∀ c : ℝ, Tendsto F (𝓝[>] c) (𝓝 (μPost.real {ψ | c < f ψ})) := fun c ↦ by
    have h_tend_nat : Tendsto (fun n : ℕ ↦ F (c + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (μPost.real {ψ | c < f ψ})) := by
      let S : ℕ → Set E := fun n ↦ {ψ | c + 1 / ((n : ℝ) + 1) ≤ f ψ}
      have hS_mono : Monotone S := fun m n hmn ψ hψ ↦ by
        have hm' : c + 1 / ((m : ℝ) + 1) ≤ f ψ := hψ
        change c + 1 / ((n : ℝ) + 1) ≤ f ψ
        have hle_cast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
          linarith
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hle_cast
        linarith
      have hS_union : (⋃ n, S n) = {ψ | c < f ψ} := by
        ext ψ
        simp only [mem_iUnion, mem_ofPred_eq, S]
        constructor
        · rintro ⟨n, hn⟩
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        · intro hψ
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hψ)
          refine ⟨N, ?_⟩
          linarith
      have ht_enn := tendsto_measure_iUnion_atTop (μ := μPost) hS_mono
      rw [hS_union] at ht_enn
      simpa [Measure.real, Function.comp_def, F, S] using
        (ENNReal.tendsto_toReal (measure_ne_top μPost _)).comp ht_enn
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_tend_nat ε hε
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun x hx_gt hx_dist ↦ ?_⟩
    rw [Real.dist_eq] at hx_dist ⊢
    have hx_le : x ≤ c + 1 / ((N : ℝ) + 1) := by
      have := (abs_lt.mp hx_dist).2; linarith
    have hF_lb : F (c + 1 / ((N : ℝ) + 1)) ≤ F x := hF_anti hx_le
    have hF_ub : F x ≤ μPost.real {ψ | c < f ψ} :=
      measureReal_mono fun ψ hψ ↦ lt_of_lt_of_le hx_gt hψ
    have hN_spec := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hN_spec
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hsplit : ∀ c : ℝ, F c = μPost.real {ψ | c < f ψ} + μPost.real {ψ | f ψ = c} := fun c ↦ by
    have h_eq : {ψ | c ≤ f ψ} = {ψ | c < f ψ} ∪ {ψ | f ψ = c} := by
      ext ψ; simp only [mem_union, mem_ofPred_eq]
      exact le_iff_lt_or_eq.trans ⟨Or.imp_right Eq.symm, Or.imp_right Eq.symm⟩
    have h_disj : Disjoint {ψ | c < f ψ} {ψ | f ψ = c} :=
      Set.disjoint_left.mpr fun ψ h1 h2 ↦ (lt_irrefl c) (h2 ▸ h1)
    change μPost.real {ψ | c ≤ f ψ} = _
    rw [h_eq, measureReal_union h_disj (measurableSet_eq_fun hf_meas measurable_const)]
  constructor
  · intro hcont c
    have hcr : ContinuousWithinAt F (Set.Ioi c) c := (hcont.continuousAt).continuousWithinAt
    have heq : F c = μPost.real {ψ | c < f ψ} := tendsto_nhds_unique hcr (hF_right c)
    have hzero_real : μPost.real {ψ | f ψ = c} = 0 := by linarith [hsplit c]
    exact (measureReal_eq_zero_iff (measure_ne_top μPost _)).mp hzero_real
  · intro hzero
    refine continuous_iff_continuousAt.mpr fun c ↦ ?_
    have h_eq_rc : μPost.real {ψ | c < f ψ} = F c := by
      have h0 : μPost.real {ψ | f ψ = c} = 0 := by simp [Measure.real, hzero c]
      linarith [hsplit c]
    have hR : Tendsto F (𝓝[>] c) (𝓝 (F c)) := h_eq_rc ▸ hF_right c
    exact continuousAt_iff_continuous_left'_right'.mpr ⟨hF_left c, hR⟩

/-- On a continuous parameter space with a regular discretization, if $RB_\Psi(\cdot \mid x)$ has
no posterior point masses, then for every fixed $c \in \mathbb{R}$,
$\Pi_\Psi(\{RB_\Psi(B_\lambda(\psi) \mid x) \ge c\} \triangle \{RB_\Psi(\psi \mid x) \ge c\} \mid x)
\to 0$ as $\lambda \to 0^+$. -/
theorem tendsto_measureReal_symmDiff_cellRBRatio_superlevel [OpensMeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ}
    (D : RegularDiscretization νΨ πΨ) (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_meas : Measurable πΨ)
    (hπPost_cont : Continuous πPost) (hπPost_nn : ∀ ψ, 0 ≤ πPost ψ)
    [IsFiniteMeasure (densityMeasure νΨ πPost)]
    (hatomless : ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0)
    (c : ℝ) :
    Tendsto (fun lam ↦ (densityMeasure νΨ πPost).real
      (symmDiff {ψ : E | c ≤ relativeBeliefRatio πΨ πPost ψ}
        {ψ : E | c ≤ D.cellRBRatio πPost lam ψ})) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set μPost := densityMeasure νΨ πPost
  set Sc : Set E := {ψ | c ≤ relativeBeliefRatio πΨ πPost ψ}
  let Sl : ℝ → Set E := fun lam ↦ {ψ | c ≤ D.cellRBRatio πPost lam ψ}
  have hSc_meas : MeasurableSet Sc :=
    measurableSet_le measurable_const
      (measurable_relativeBeliefRatio_conv hπΨ_meas hπPost_cont.measurable)
  have hSl_meas : ∀ {lam : ℝ}, 0 < lam → MeasurableSet (Sl lam) := fun {lam} hlam ↦ by
    have heq : Sl lam =
        D.undiscretize lam {u : D.DiscretizedSpace lam | c ≤ D.discretizedRBRatio πPost lam u} :=
      (D.undiscretize_superlevel_discretizedRBRatio hlam πPost c).symm
    rw [heq]
    exact D.measurableSet_undiscretize hlam _
  let F : ℝ → E → ℝ := fun lam ψ ↦ |(Sl lam).indicator (fun _ ↦ (1 : ℝ)) ψ -
    Sc.indicator (fun _ ↦ (1 : ℝ)) ψ|
  have hF_meas : ∀ᶠ lam in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F lam) μPost := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact ((measurable_const (a := (1 : ℝ))).indicator (hSl_meas hlam) |>.sub
      ((measurable_const (a := (1 : ℝ))).indicator hSc_meas)).norm.aestronglyMeasurable
  have hF_bound : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ᵐ ψ ∂μPost, ‖F lam ψ‖ ≤ (1 : ℝ) := by
    filter_upwards with lam
    filter_upwards with ψ
    rw [Real.norm_eq_abs, abs_abs]
    by_cases h1 : ψ ∈ Sl lam <;> by_cases h2 : ψ ∈ Sc <;> simp [h1, h2]
  have hF_lim : ∀ᵐ ψ ∂μPost, Tendsto (fun lam ↦ F lam ψ) (𝓝[>] 0) (𝓝 0) := by
    have hneq_ae : ∀ᵐ ψ ∂μPost, relativeBeliefRatio πΨ πPost ψ ≠ c := by
      rw [ae_iff]; simpa [not_not] using hatomless c
    filter_upwards [hneq_ae] with ψ hneq
    have h_tend := D.tendsto_cellRBRatio hπPost_cont.continuousAt hπPost_nn (hπΨ_pos ψ)
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hnotin : ψ ∉ Sc := not_le.mpr hlt
      have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ψ ∉ Sl lam := by
        filter_upwards [h_tend.eventually (gt_mem_nhds hlt)] with lam hlam
        exact not_le.mpr hlam
      have h0 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), F lam ψ = 0 := by
        filter_upwards [hev] with lam hlam
        simp [F, hlam, hnotin]
      exact tendsto_const_nhds.congr' (h0.mono fun _ h ↦ h.symm)
    · have hin : ψ ∈ Sc := hgt.le
      have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ψ ∈ Sl lam := by
        filter_upwards [h_tend.eventually (lt_mem_nhds hgt)] with lam hlam
        exact hlam.le
      have h0 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), F lam ψ = 0 := by
        filter_upwards [hev] with lam hlam
        simp [F, hlam, hin]
      exact tendsto_const_nhds.congr' (h0.mono fun _ h ↦ h.symm)
  have ht_int := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hF_meas hF_bound (integrable_const (1 : ℝ)) hF_lim
  simp only [integral_zero] at ht_int
  refine ht_int.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hsymm_ind : ∀ ψ : E,
      F lam ψ = (symmDiff Sc (Sl lam)).indicator (fun _ ↦ (1 : ℝ)) ψ := fun ψ ↦ by
    by_cases h1 : ψ ∈ Sc <;> by_cases h2 : ψ ∈ Sl lam <;>
      simp [F, symmDiff_def, h1, h2]
  simp_rw [hsymm_ind]
  have hmeas_symm : MeasurableSet (symmDiff Sc (Sl lam)) := hSc_meas.symmDiff (hSl_meas hlam)
  rw [integral_indicator hmeas_symm, setIntegral_const, smul_eq_mul, mul_one]

omit [PseudoMetricSpace E] in
/-- Exact posterior content of `rbCredibleRegion` when `relativeBeliefRatio` has a continuous
posterior distribution (no atoms). -/
lemma measureReal_rbCredibleRegion_eq_of_atomless {νΨ : Measure E} {πΨ πPost : E → ℝ}
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hatomless : ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) = γ := by
  set μPost := densityMeasure νΨ πPost
  set f := relativeBeliefRatio πΨ πPost
  set cγ := rbCredibleThreshold νΨ πΨ πPost γ
  have hcov : γ ≤ μPost.real (rbCredibleRegion νΨ πΨ πPost γ) :=
    le_measureReal_rbCredibleRegion hπΨ_meas hπPost_meas hπΨ hπPost hγ
  refine le_antisymm ?_ hcov
  have hcont := (continuous_rbTailProb_iff_measure_eq_zero hπΨ_meas hπPost_meas).mpr hatomless
  let F : ℝ → ℝ := fun c ↦ μPost.real {ψ | c ≤ f ψ}
  have hFcγ : F cγ = μPost.real (rbCredibleRegion νΨ πΨ πPost γ) := by
    have heq : {ψ | cγ ≤ f ψ} = rbCredibleRegion νΨ πΨ πPost γ := by
      ext ψ; rw [mem_rbCredibleRegion_iff]; rfl
    change μPost.real {ψ | cγ ≤ f ψ} = _
    rw [heq]
  rw [← hFcγ] at hcov ⊢
  by_contra! hgt
  obtain ⟨c', hc'_gt, hc'_mem⟩ :=
    ((hcont.continuousAt (x := cγ)).eventually (lt_mem_nhds hgt)).exists_gt
  have hle_γ : F c' ≤ γ := by
    by_contra! hγ_lt
    have hc'_in : c' ∈ {c : ℝ | γ ≤ F c} := hγ_lt.le
    have hbdd := rbCredibleThresholdSet_bddAbove (νΨ := νΨ) (πΨ := πΨ) (πPost := πPost)
      hπΨ_meas hπPost_meas hγ.1
    have hle_sSup : c' ≤ rbCredibleThreshold νΨ πΨ πPost γ := by
      rw [rbCredibleThreshold_def]
      exact le_csSup hbdd hc'_in
    exact hle_sSup.not_gt hc'_gt
  linarith

/-- Symmetric-difference convergence of `undiscretizedRBCredibleRegion` for $\gamma \in (0, 1)$
under continuity and atomlessness of `relativeBeliefRatio`. -/
theorem tendsto_measureReal_symmDiff_undiscretizedRBCredibleRegion [OpensMeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_meas : Measurable πΨ)
    (hπPost_cont : Continuous πPost) (hπPost_nn : ∀ ψ, 0 ≤ πPost ψ)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hatomless : ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    Tendsto (fun lam ↦ (densityMeasure νΨ πPost).real
      (symmDiff (rbCredibleRegion νΨ πΨ πPost γ)
        (undiscretizedRBCredibleRegion D πPost lam γ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set μPost := densityMeasure νΨ πPost
  set f := relativeBeliefRatio πΨ πPost
  set Cγ := rbCredibleRegion νΨ πΨ πPost γ
  set cγ := rbCredibleThreshold νΨ πΨ πPost γ
  let S : ℝ → Set E := fun c ↦ {ψ | c ≤ f ψ}
  let Sl : ℝ → ℝ → Set E := fun lam c ↦ {ψ | c ≤ D.cellRBRatio πPost lam ψ}
  have hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ := fun ψ ↦ (hπΨ_pos ψ).le
  have hf_meas : Measurable f :=
    measurable_relativeBeliefRatio_conv hπΨ_meas hπPost_cont.measurable
  have hS_meas : ∀ c : ℝ, MeasurableSet (S c) := fun c ↦ measurableSet_le measurable_const hf_meas
  have hSl_meas : ∀ {lam : ℝ}, 0 < lam → ∀ c : ℝ, MeasurableSet (Sl lam c) :=
    fun {lam} hlam c ↦ by
      have heq : Sl lam c =
          D.undiscretize lam {u : D.DiscretizedSpace lam | c ≤ D.discretizedRBRatio πPost lam u} :=
        (D.undiscretize_superlevel_discretizedRBRatio hlam πPost c).symm
      rw [heq]
      exact D.measurableSet_undiscretize hlam _
  have hlim_symm : ∀ c : ℝ, Tendsto (fun lam ↦ μPost.real (symmDiff (S c) (Sl lam c)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := fun c ↦
    tendsto_measureReal_symmDiff_cellRBRatio_superlevel D hπΨ_pos hπΨ_meas hπPost_cont
      hπPost_nn hatomless c
  have hlim_prob : ∀ c : ℝ, Tendsto (fun lam ↦ μPost.real (Sl lam c))
      (𝓝[>] (0 : ℝ)) (𝓝 (μPost.real (S c))) := fun c ↦ by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [self_mem_nhdsWithin, (hlim_symm c) (Metric.ball_mem_nhds 0 hδ)] with
      lam hlam hdist
    have hdiff := abs_measureReal_sub_le_measureReal_symmDiff (μ := μPost)
      (hS_meas c).nullMeasurableSet (hSl_meas hlam c).nullMeasurableSet
    rw [Real.dist_eq, abs_sub_comm]
    change dist (μPost.real (symmDiff (S c) (Sl lam c))) 0 < δ at hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact lt_of_le_of_lt hdiff hdist
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min (ε / 4) (min (γ / 2) ((1 - γ) / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith [hγ.1]) (by linarith [hγ.2]))
  have hδ_le_mid : δ ≤ (1 - γ) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hδ_le_γ : δ ≤ γ / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hγ_plus_mem : γ + δ ∈ Set.Ioc 0 1 :=
    ⟨by linarith [hγ.1], by linarith [hγ.2, hδ_le_mid]⟩
  have hγ_minus_mem : γ - δ ∈ Set.Ioc 0 1 :=
    ⟨by linarith [hγ.1, hδ_le_γ], by linarith [hγ.2]⟩
  set c_plus := rbCredibleThreshold νΨ πΨ πPost (γ + δ)
  set c_minus := rbCredibleThreshold νΨ πΨ πPost (γ - δ)
  have hS_eq : ∀ g : ℝ, S (rbCredibleThreshold νΨ πΨ πPost g) = rbCredibleRegion νΨ πΨ πPost g :=
    fun g ↦ by ext ψ; rw [mem_rbCredibleRegion_iff]; rfl
  have hexact_plus : μPost.real (S c_plus) = γ + δ := by
    rw [hS_eq]
    exact measureReal_rbCredibleRegion_eq_of_atomless hπΨ_meas hπPost_cont.measurable hπΨ_nn
      hπPost_nn hatomless hγ_plus_mem
  have hexact_minus : μPost.real (S c_minus) = γ - δ := by
    rw [hS_eq]
    exact measureReal_rbCredibleRegion_eq_of_atomless hπΨ_meas hπPost_cont.measurable hπΨ_nn
      hπPost_nn hatomless hγ_minus_mem
  have hexact_γ : μPost.real (S cγ) = γ := by
    rw [hS_eq]
    exact measureReal_rbCredibleRegion_eq_of_atomless hπΨ_meas hπPost_cont.measurable hπΨ_nn
      hπPost_nn hatomless ⟨hγ.1, hγ.2.le⟩
  have hev_plus : ∀ᶠ lam in 𝓝[>] (0 : ℝ), γ < μPost.real (Sl lam c_plus) := by
    have hlt := hlim_prob c_plus
    rw [hexact_plus] at hlt
    exact hlt.eventually (lt_mem_nhds (by linarith))
  have hev_minus : ∀ᶠ lam in 𝓝[>] (0 : ℝ), μPost.real (Sl lam c_minus) < γ := by
    have hlt := hlim_prob c_minus
    rw [hexact_minus] at hlt
    exact hlt.eventually (gt_mem_nhds (by linarith))
  have hev_symm : ∀ᶠ lam in 𝓝[>] (0 : ℝ), μPost.real (symmDiff (S cγ) (Sl lam cγ)) < δ :=
    (hlim_symm cγ).eventually (gt_mem_nhds hδ_pos)
  have hev_prob_plus : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      |μPost.real (Sl lam c_plus) - μPost.real (Sl lam cγ)| < 2 * δ := by
    have hsub_tend : Tendsto (fun lam ↦ μPost.real (Sl lam c_plus) - μPost.real (Sl lam cγ))
        (𝓝[>] 0) (𝓝 ((γ + δ) - γ)) := by
      have h1 := hlim_prob c_plus; rw [hexact_plus] at h1
      have h2 := hlim_prob cγ; rw [hexact_γ] at h2
      exact h1.sub h2
    have h_eq : (γ + δ) - γ = δ := by ring
    rw [h_eq] at hsub_tend
    exact (Metric.tendsto_nhds.mp hsub_tend δ hδ_pos).mono fun lam hlam ↦ by
      rw [Real.dist_eq] at hlam
      have := abs_lt.mp hlam
      rw [abs_lt]; constructor <;> linarith
  have hev_prob_minus : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      |μPost.real (Sl lam c_minus) - μPost.real (Sl lam cγ)| < 2 * δ := by
    have hsub_tend : Tendsto (fun lam ↦ μPost.real (Sl lam c_minus) - μPost.real (Sl lam cγ))
        (𝓝[>] 0) (𝓝 ((γ - δ) - γ)) := by
      have h1 := hlim_prob c_minus; rw [hexact_minus] at h1
      have h2 := hlim_prob cγ; rw [hexact_γ] at h2
      exact h1.sub h2
    have h_eq : (γ - δ) - γ = -δ := by ring
    rw [h_eq] at hsub_tend
    exact (Metric.tendsto_nhds.mp hsub_tend δ hδ_pos).mono fun lam hlam ↦ by
      rw [Real.dist_eq] at hlam
      have := abs_lt.mp hlam
      rw [abs_lt]; constructor <;> linarith
  filter_upwards [self_mem_nhdsWithin, hev_plus, hev_minus, hev_symm,
    hev_prob_plus, hev_prob_minus] with lam hlam h_gt_plus h_lt_minus h_symm h_p_plus h_p_minus
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  rw [undiscretizedRBCredibleRegion_eq D πPost hlam γ]
  set clam := rbCredibleThreshold Measure.count (D.discretizedPrior lam)
    (D.discretizedPosterior πPost lam) γ
  have hthresh_eq : clam = sSup {c : ℝ | γ ≤ μPost.real (Sl lam c)} :=
    D.rbCredibleThreshold_discretized_eq hlam γ
  have hc_bdd : BddAbove {c : ℝ | γ ≤ μPost.real (Sl lam c)} := by
    refine upperThresholdSet_bddAbove (g := D.cellRBRatio πPost lam) ?_ hγ.1
    rw [show D.cellRBRatio πPost lam =
        fun ψ ↦ D.discretizedRBRatio πPost lam (D.toDiscretized lam ψ) from
      funext fun ψ ↦ D.cellRBRatio_eq_discretizedRBRatio hlam πPost ψ]
    exact Measurable.of_discrete.comp (D.measurable_toDiscretized hlam)
  have hc_plus_le : c_plus ≤ clam := by
    rw [hthresh_eq]
    exact le_csSup hc_bdd h_gt_plus.le
  have hc_le_minus : clam ≤ c_minus := by
    rw [hthresh_eq]
    have hne_c : {c : ℝ | γ ≤ μPost.real (Sl lam c)}.Nonempty := ⟨c_plus, h_gt_plus.le⟩
    refine csSup_le hne_c fun c hc ↦ ?_
    by_contra! hlt
    have hmono : μPost.real (Sl lam c) ≤ μPost.real (Sl lam c_minus) :=
      measureReal_mono fun ψ hψ ↦ le_trans hlt.le hψ
    linarith [show γ ≤ μPost.real (Sl lam c) from hc]
  have hsub_left : Sl lam c_minus ⊆ Sl lam clam := fun ψ hψ ↦ le_trans hc_le_minus hψ
  have hsub_right : Sl lam clam ⊆ Sl lam c_plus := fun ψ hψ ↦ le_trans hc_plus_le hψ
  have hsymm_bound : μPost.real (symmDiff (Sl lam cγ) (Sl lam clam)) < 2 * δ := by
    rcases le_total clam cγ with hle | hge
    · have hsub1 : Sl lam cγ ⊆ Sl lam clam := fun ψ hψ ↦ le_trans hle hψ
      have hsub_sdiff : symmDiff (Sl lam cγ) (Sl lam clam) = Sl lam clam \ Sl lam cγ := by
        rw [symmDiff_def, Set.sdiff_eq_empty.mpr hsub1, empty_union]
      rw [hsub_sdiff, measureReal_sdiff hsub1 (hSl_meas hlam cγ) (measure_ne_top _ _)]
      have h_m_le : μPost.real (Sl lam clam) ≤ μPost.real (Sl lam c_plus) :=
        measureReal_mono hsub_right
      have h_abs : μPost.real (Sl lam c_plus) - μPost.real (Sl lam cγ) < 2 * δ :=
        (abs_lt.mp h_p_plus).2
      linarith
    · have hsub1 : Sl lam clam ⊆ Sl lam cγ := fun ψ hψ ↦ le_trans hge hψ
      have hsub_sdiff : symmDiff (Sl lam cγ) (Sl lam clam) = Sl lam cγ \ Sl lam clam := by
        rw [symmDiff_def, Set.sdiff_eq_empty.mpr hsub1, union_empty]
      rw [hsub_sdiff, measureReal_sdiff hsub1 (hSl_meas hlam clam) (measure_ne_top _ _)]
      have h_m_ge : μPost.real (Sl lam c_minus) ≤ μPost.real (Sl lam clam) :=
        measureReal_mono hsub_left
      have h_abs : μPost.real (Sl lam cγ) - μPost.real (Sl lam c_minus) < 2 * δ := by
        linarith [(abs_lt.mp h_p_minus).1]
      linarith
  have htri := measureReal_symmDiff_le (μ := μPost) (s := Cγ) (t := Sl lam cγ) (Sl lam clam)
    (measure_ne_top _ _) (measure_ne_top _ _)
  have hCγ_eq : Cγ = S cγ := (hS_eq γ).symm
  rw [hCγ_eq] at htri
  have h3δ : δ + 2 * δ < ε := by
    have hle : δ ≤ ε / 4 := min_le_left _ _
    linarith
  have hgoal_le : μPost.real (symmDiff Cγ (Sl lam clam)) ≤
      μPost.real (symmDiff (S cγ) (Sl lam cγ)) +
        μPost.real (symmDiff (Sl lam cγ) (Sl lam clam)) := by
    simpa [← hCγ_eq] using htri
  linarith

/-- Extended-nonnegative posterior measure convergence of the symmetric difference between
`rbCredibleRegion` and `undiscretizedRBCredibleRegion` as $\lambda \to 0^+$. -/
theorem tendsto_measure_symmDiff_undiscretizedRBCredibleRegion [OpensMeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_meas : Measurable πΨ)
    (hπPost_cont : Continuous πPost) (hπPost_nn : ∀ ψ, 0 ≤ πPost ψ)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hatomless : ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    Tendsto (fun lam ↦ densityMeasure νΨ πPost
      (symmDiff (rbCredibleRegion νΨ πΨ πPost γ)
        (undiscretizedRBCredibleRegion D πPost lam γ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := tendsto_measureReal_symmDiff_undiscretizedRBCredibleRegion D hπΨ_pos hπΨ_meas
    hπPost_cont hπPost_nn hatomless hγ
  have ht_enn : Tendsto (fun lam ↦ ENNReal.ofReal ((densityMeasure νΨ πPost).real
      (symmDiff (rbCredibleRegion νΨ πΨ πPost γ)
        (undiscretizedRBCredibleRegion D πPost lam γ)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  refine ht_enn.congr' ?_
  filter_upwards with lam
  exact ofReal_measureReal

end ContinuousTheorem10

/-! ### Section 5, Theorem 11: Iterated Limits of Lowest Posterior Loss Regions -/

section ContinuousTheorem11

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- Undiscretized $\gamma$-lowest posterior loss region at truncation parameter $\eta > 0$ and
discretization scale $\lambda > 0$:
$D_{\eta,\lambda,\gamma}(x) = \bigcup_{u \in D^*_{\eta,\lambda,\gamma}(x)} B_\lambda(u)$. -/
noncomputable def undiscretizedLowestLossRegion {νΨ : Measure E} {πΨ : E → ℝ}
    (D : RegularDiscretization νΨ πΨ) (πPost : E → ℝ) (η lam γ : ℝ) : Set E :=
  D.undiscretize lam (lowestPosteriorLossRegion
    (densityMeasure Measure.count (D.discretizedPosterior πPost lam))
    (rbTruncLoss η id (D.discretizedPrior lam)) γ)

/-- Definitional unfolding of `undiscretizedLowestLossRegion`. -/
lemma undiscretizedLowestLossRegion_def {νΨ : Measure E} {πΨ : E → ℝ}
    (D : RegularDiscretization νΨ πΨ) (πPost : E → ℝ) (η lam γ : ℝ) :
    undiscretizedLowestLossRegion D πPost η lam γ =
      D.undiscretize lam (lowestPosteriorLossRegion
        (densityMeasure Measure.count (D.discretizedPosterior πPost lam))
        (rbTruncLoss η id (D.discretizedPrior lam)) γ) := by rfl

/-- Measurability of the $\eta \to 0^+$ limit inferior of `undiscretizedLowestLossRegion` for each
$\lambda > 0$. -/
lemma measurableSet_liminf_undiscretizedLowestLossRegion {νΨ : Measure E} {πΨ : E → ℝ}
    (D : RegularDiscretization νΨ πΨ) (πPost : E → ℝ) {lam : ℝ} (hlam : 0 < lam) (γ : ℝ) :
    MeasurableSet (Filter.liminf (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ)
      (𝓝[>] (0 : ℝ))) := by
  have heq : Filter.liminf (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ) (𝓝[>] (0 : ℝ)) =
      D.undiscretize lam (Filter.liminf (fun η ↦ lowestPosteriorLossRegion
        (densityMeasure Measure.count (D.discretizedPosterior πPost lam))
        (rbTruncLoss η id (D.discretizedPrior lam)) γ) (𝓝[>] (0 : ℝ))) :=
    (D.undiscretize_liminf hlam _ _).symm
  rw [heq]
  exact D.measurableSet_undiscretize hlam _

/-- Measurability of the $\eta \to 0^+$ limit superior of `undiscretizedLowestLossRegion` for each
$\lambda > 0$. -/
lemma measurableSet_limsup_undiscretizedLowestLossRegion {νΨ : Measure E} {πΨ : E → ℝ}
    (D : RegularDiscretization νΨ πΨ) (πPost : E → ℝ) {lam : ℝ} (hlam : 0 < lam) (γ : ℝ) :
    MeasurableSet (Filter.limsup (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ)
      (𝓝[>] (0 : ℝ))) := by
  have heq : Filter.limsup (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ) (𝓝[>] (0 : ℝ)) =
      D.undiscretize lam (Filter.limsup (fun η ↦ lowestPosteriorLossRegion
        (densityMeasure Measure.count (D.discretizedPosterior πPost lam))
        (rbTruncLoss η id (D.discretizedPrior lam)) γ) (𝓝[>] (0 : ℝ))) :=
    (D.undiscretize_limsup hlam _ _).symm
  rw [heq]
  exact D.measurableSet_undiscretize hlam _

/-- Sandwich inclusion at fixed $\lambda > 0$: for $\gamma \in (0, 1]$ and
$\gamma' \in (\gamma, 1]$,
$C_{\Psi,\lambda,\gamma}(x) \subseteq \liminf_{\eta \to 0^+} D_{\eta,\lambda,\gamma}(x)
\subseteq \limsup_{\eta \to 0^+} D_{\eta,\lambda,\gamma}(x) \subseteq
C_{\Psi,\lambda,\gamma'}(x)$. -/
theorem undiscretizedRBCredibleRegion_subset_liminf_and_limsup_subset
    {νΨ : Measure E} {πΨ : E → ℝ} (D : RegularDiscretization νΨ πΨ) (πPost : E → ℝ)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] {lam : ℝ} (hlam : 0 < lam)
    {γ γ' : ℝ} (hγ : γ ∈ Set.Ioc 0 1) (hγ' : γ' ∈ Set.Ioc γ 1) :
    undiscretizedRBCredibleRegion D πPost lam γ ⊆
      Filter.liminf (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ) (𝓝[>] (0 : ℝ)) ∧
    Filter.liminf (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ) (𝓝[>] (0 : ℝ)) ⊆
      Filter.limsup (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ) (𝓝[>] (0 : ℝ)) ∧
    Filter.limsup (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ) (𝓝[>] (0 : ℝ)) ⊆
      undiscretizedRBCredibleRegion D πPost lam γ' := by
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  have hprior_pos : ∀ u : D.DiscretizedSpace lam, 0 < D.discretizedPrior lam u :=
    fun u ↦ D.discretizedPrior_pos hlam u
  have hpost_nn : ∀ u : D.DiscretizedSpace lam, 0 ≤ D.discretizedPosterior πPost lam u :=
    fun u ↦ D.discretizedPosterior_nonneg πPost lam u
  have hpost_norm : ∑' u : D.DiscretizedSpace lam, D.discretizedPosterior πPost lam u = 1 :=
    D.tsum_discretizedPosterior_eq_one hlam
  have hsub1 := rbCredibleRegion_subset_liminf_lowestPosteriorLoss hprior_pos hpost_nn hpost_norm hγ
  have hsub2 :=
    limsup_lowestPosteriorLoss_subset_rbCredibleRegion hprior_pos hpost_nn hpost_norm hγ hγ'
  refine ⟨?_, ?_, ?_⟩
  · have heq : Filter.liminf (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ)
        (𝓝[>] (0 : ℝ)) = D.undiscretize lam (Filter.liminf (fun η ↦ lowestPosteriorLossRegion
          (densityMeasure Measure.count (D.discretizedPosterior πPost lam))
          (rbTruncLoss η id (D.discretizedPrior lam)) γ) (𝓝[>] (0 : ℝ))) :=
      (D.undiscretize_liminf hlam _ _).symm
    rw [undiscretizedRBCredibleRegion_def, heq]
    exact D.undiscretize_mono lam hsub1
  · exact Filter.liminf_le_limsup
  · have heq : Filter.limsup (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ)
        (𝓝[>] (0 : ℝ)) = D.undiscretize lam (Filter.limsup (fun η ↦ lowestPosteriorLossRegion
          (densityMeasure Measure.count (D.discretizedPosterior πPost lam))
          (rbTruncLoss η id (D.discretizedPrior lam)) γ) (𝓝[>] (0 : ℝ))) :=
      (D.undiscretize_limsup hlam _ _).symm
    rw [undiscretizedRBCredibleRegion_def, heq]
    exact D.undiscretize_mono lam hsub2

private lemma measureReal_symmDiff_le_of_sandwiched {E' : Type*} [MeasurableSpace E']
    {μ : Measure E'} [IsFiniteMeasure μ] {A B C D : Set E'}
    (hBC : B ⊆ C) (hCD : C ⊆ D) :
    μ.real (symmDiff A C) ≤ μ.real (symmDiff A B) + μ.real (symmDiff B D) := by
  have h1 : μ.real (symmDiff A C) ≤ μ.real (symmDiff A B) + μ.real (symmDiff B C) :=
    measureReal_symmDiff_le C (measure_ne_top μ _) (measure_ne_top μ _)
  have hBC_symm : symmDiff B C ⊆ symmDiff B D := by
    rw [symmDiff_def, symmDiff_def, Set.sdiff_eq_empty.mpr hBC,
      Set.sdiff_eq_empty.mpr (hBC.trans hCD), empty_union, empty_union]
    exact Set.sdiff_subset_sdiff hCD Subset.rfl
  have hle_m : μ.real (symmDiff B C) ≤ μ.real (symmDiff B D) :=
    measureReal_mono hBC_symm (measure_ne_top μ _)
  linarith

omit [PseudoMetricSpace E] in
/-- Continuity in the credibility level: under atomlessness of `relativeBeliefRatio`,
$\Pi_\Psi(C_{\Psi,\gamma}(x) \triangle C_{\Psi,\gamma + \delta}(x) \mid x) \to 0$ as
$\delta \to 0^+$. -/
lemma tendsto_measureReal_symmDiff_rbCredibleRegion_right {νΨ : Measure E} {πΨ πPost : E → ℝ}
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hatomless : ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    Tendsto (fun δ ↦ (densityMeasure νΨ πPost).real
      (symmDiff (rbCredibleRegion νΨ πΨ πPost γ) (rbCredibleRegion νΨ πΨ πPost (γ + δ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set μPost := densityMeasure νΨ πPost
  have hmeas_reg : ∀ g, MeasurableSet (rbCredibleRegion νΨ πΨ πPost g) := fun g ↦
    measurableSet_rbCredibleRegion_conv g hπΨ_meas hπPost_meas
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hγ.2) hε)] with δ ⟨hδ_pos, hδ_lt⟩
  have hδ_lt1 : δ < 1 - γ := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_ltε : δ < ε := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hγ_mem : γ ∈ Set.Ioc 0 1 := ⟨hγ.1, hγ.2.le⟩
  have hγδ_mem : γ + δ ∈ Set.Ioc 0 1 := ⟨by linarith [hγ.1], by linarith⟩
  have hsub : rbCredibleRegion νΨ πΨ πPost γ ⊆ rbCredibleRegion νΨ πΨ πPost (γ + δ) :=
    rbCredibleRegion_mono hπΨ_meas hπPost_meas hπΨ hπPost hγ_mem hγδ_mem (by linarith)
  rw [symmDiff_def, Set.sdiff_eq_empty.mpr hsub, empty_union,
    measureReal_sdiff hsub (hmeas_reg γ) (measure_ne_top μPost _),
    measureReal_rbCredibleRegion_eq_of_atomless hπΨ_meas hπPost_meas hπΨ hπPost hatomless hγ_mem,
    measureReal_rbCredibleRegion_eq_of_atomless hπΨ_meas hπPost_meas hπΨ hπPost hatomless hγδ_mem]
  linarith

private lemma tendsto_measureReal_symmDiff_sandwiched_aux [OpensMeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_meas : Measurable πΨ)
    (hπPost_cont : Continuous πPost) (hπPost_nn : ∀ ψ, 0 ≤ πPost ψ)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hatomless : ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (T : ℝ → ℝ → Set E)
    (hT_low : ∀ {lam : ℝ}, 0 < lam → undiscretizedRBCredibleRegion D πPost lam γ ⊆ T lam γ)
    (hT_high : ∀ {lam : ℝ} {δ : ℝ}, 0 < lam → δ ∈ Set.Ioo 0 (1 - γ) →
      T lam γ ⊆ undiscretizedRBCredibleRegion D πPost lam (γ + δ)) :
    Tendsto (fun lam ↦ (densityMeasure νΨ πPost).real
      (symmDiff (rbCredibleRegion νΨ πΨ πPost γ) (T lam γ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set μPost := densityMeasure νΨ πPost
  set Cγ := rbCredibleRegion νΨ πΨ πPost γ
  have hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ := fun ψ ↦ (hπΨ_pos ψ).le
  have hCγ_meas : MeasurableSet Cγ :=
    measurableSet_rbCredibleRegion_conv γ hπΨ_meas hπPost_cont.measurable
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min ((1 - γ) / 2) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith [hγ.2]) (by positivity)
  have hδ_mem : δ ∈ Set.Ioo 0 (1 - γ) :=
    ⟨hδ_pos, by linarith [min_le_left ((1 - γ) / 2) (ε / 4), hγ.2]⟩
  have hγ_mem : γ ∈ Set.Ioc 0 1 := ⟨hγ.1, hγ.2.le⟩
  have hγδ_mem : γ + δ ∈ Set.Ioo 0 1 := ⟨by linarith [hγ.1], by linarith [hδ_mem.2]⟩
  have hγδ_sub : μPost.real (symmDiff Cγ (rbCredibleRegion νΨ πΨ πPost (γ + δ))) = δ := by
    have hsub : Cγ ⊆ rbCredibleRegion νΨ πΨ πPost (γ + δ) :=
      rbCredibleRegion_mono hπΨ_meas hπPost_cont.measurable hπΨ_nn hπPost_nn hγ_mem
        ⟨hγδ_mem.1, hγδ_mem.2.le⟩ (by linarith)
    rw [symmDiff_def, Set.sdiff_eq_empty.mpr hsub, empty_union,
      measureReal_sdiff hsub hCγ_meas (measure_ne_top μPost _),
      measureReal_rbCredibleRegion_eq_of_atomless hπΨ_meas hπPost_cont.measurable hπΨ_nn
        hπPost_nn hatomless hγ_mem,
      measureReal_rbCredibleRegion_eq_of_atomless hπΨ_meas hπPost_cont.measurable hπΨ_nn
        hπPost_nn hatomless ⟨hγδ_mem.1, hγδ_mem.2.le⟩]
    ring
  have ht1 := tendsto_measureReal_symmDiff_undiscretizedRBCredibleRegion D hπΨ_pos hπΨ_meas
    hπPost_cont hπPost_nn hatomless hγ
  have ht2 := tendsto_measureReal_symmDiff_undiscretizedRBCredibleRegion D hπΨ_pos hπΨ_meas
    hπPost_cont hπPost_nn hatomless hγδ_mem
  filter_upwards [self_mem_nhdsWithin, ht1.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
    ht2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with lam hlam h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have htri_bd : μPost.real (symmDiff (undiscretizedRBCredibleRegion D πPost lam γ)
      (undiscretizedRBCredibleRegion D πPost lam (γ + δ))) < 3 * ε / 4 := by
    have tA := measureReal_symmDiff_le (μ := μPost)
      (s := undiscretizedRBCredibleRegion D πPost lam γ) (t := Cγ)
      (undiscretizedRBCredibleRegion D πPost lam (γ + δ)) (measure_ne_top _ _) (measure_ne_top _ _)
    have tB := measureReal_symmDiff_le (μ := μPost) (s := Cγ)
      (t := rbCredibleRegion νΨ πΨ πPost (γ + δ))
      (undiscretizedRBCredibleRegion D πPost lam (γ + δ)) (measure_ne_top _ _) (measure_ne_top _ _)
    rw [symmDiff_comm (undiscretizedRBCredibleRegion D πPost lam γ) Cγ] at tA
    have hδ_le : δ ≤ ε / 4 := min_le_right _ _
    have h1' : μPost.real (symmDiff Cγ (undiscretizedRBCredibleRegion D πPost lam γ)) < ε / 4 := h1
    have h2' : μPost.real (symmDiff (rbCredibleRegion νΨ πΨ πPost (γ + δ))
        (undiscretizedRBCredibleRegion D πPost lam (γ + δ))) < ε / 4 := h2
    linarith
  have hle_sandwich := measureReal_symmDiff_le_of_sandwiched (μ := μPost) (A := Cγ)
    (hT_low hlam) (hT_high hlam hδ_mem)
  have h1' : μPost.real (symmDiff Cγ (undiscretizedRBCredibleRegion D πPost lam γ)) < ε / 4 := h1
  linarith

/-- Iterated limit inferior convergence for undiscretized lowest posterior loss regions: for
$\gamma \in (0, 1)$,
$\Pi_\Psi(C_{\Psi,\gamma}(x) \triangle \liminf_{\eta \to 0^+} D_{\eta,\lambda,\gamma}(x) \mid x)
\to 0$ as $\lambda \to 0^+$. -/
theorem tendsto_measureReal_symmDiff_liminf_undiscretizedLowestLossRegion [OpensMeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_meas : Measurable πΨ)
    (hπPost_cont : Continuous πPost) (hπPost_nn : ∀ ψ, 0 ≤ πPost ψ)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hatomless : ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    Tendsto (fun lam ↦ (densityMeasure νΨ πPost).real
      (symmDiff (rbCredibleRegion νΨ πΨ πPost γ)
        (Filter.liminf (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ)
          (𝓝[>] (0 : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_measureReal_symmDiff_sandwiched_aux D hπΨ_pos hπΨ_meas hπPost_cont hπPost_nn hatomless hγ
    (fun lam g ↦ Filter.liminf (fun η ↦ undiscretizedLowestLossRegion D πPost η lam g) (𝓝[>] 0))
    (fun hlam ↦ (undiscretizedRBCredibleRegion_subset_liminf_and_limsup_subset D πPost hlam
      ⟨hγ.1, hγ.2.le⟩ ⟨by linarith [hγ.2], le_rfl⟩).1)
    (fun hlam hδ ↦
      have hs := undiscretizedRBCredibleRegion_subset_liminf_and_limsup_subset D πPost hlam
        ⟨hγ.1, hγ.2.le⟩ ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
      hs.2.1.trans hs.2.2)

/-- Iterated limit superior convergence for undiscretized lowest posterior loss regions: for
$\gamma \in (0, 1)$,
$\Pi_\Psi(C_{\Psi,\gamma}(x) \triangle \limsup_{\eta \to 0^+} D_{\eta,\lambda,\gamma}(x) \mid x)
\to 0$ as $\lambda \to 0^+$. -/
theorem tendsto_measureReal_symmDiff_limsup_undiscretizedLowestLossRegion [OpensMeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_meas : Measurable πΨ)
    (hπPost_cont : Continuous πPost) (hπPost_nn : ∀ ψ, 0 ≤ πPost ψ)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hatomless : ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    Tendsto (fun lam ↦ (densityMeasure νΨ πPost).real
      (symmDiff (rbCredibleRegion νΨ πΨ πPost γ)
        (Filter.limsup (fun η ↦ undiscretizedLowestLossRegion D πPost η lam γ)
          (𝓝[>] (0 : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_measureReal_symmDiff_sandwiched_aux D hπΨ_pos hπΨ_meas hπPost_cont hπPost_nn hatomless hγ
    (fun lam g ↦ Filter.limsup (fun η ↦ undiscretizedLowestLossRegion D πPost η lam g) (𝓝[>] 0))
    (fun hlam ↦
      have hs := undiscretizedRBCredibleRegion_subset_liminf_and_limsup_subset D πPost hlam
        ⟨hγ.1, hγ.2.le⟩ ⟨by linarith [hγ.2], le_rfl⟩
      hs.1.trans hs.2.1)
    (fun hlam hδ ↦
      (undiscretizedRBCredibleRegion_subset_liminf_and_limsup_subset D πPost hlam
        ⟨hγ.1, hγ.2.le⟩ ⟨by linarith [hδ.1], by linarith [hδ.2]⟩).2.2)

private lemma tendsto_measureReal_symmDiff_exact_aux [OpensMeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_meas : Measurable πΨ)
    (hπPost_cont : Continuous πPost) (hπPost_nn : ∀ ψ, 0 ≤ πPost ψ)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hatomless : ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (useLimsup : Bool) :
    let γ' : ℝ → ℝ := fun lam ↦
      (densityMeasure νΨ πPost).real (undiscretizedRBCredibleRegion D πPost lam γ)
    Tendsto (fun lam ↦ (densityMeasure νΨ πPost).real
      (symmDiff (rbCredibleRegion νΨ πΨ πPost γ)
        (if useLimsup then
          Filter.limsup (fun η ↦ undiscretizedLowestLossRegion D πPost η lam (γ' lam))
            (𝓝[>] (0 : ℝ))
        else
          Filter.liminf (fun η ↦ undiscretizedLowestLossRegion D πPost η lam (γ' lam))
            (𝓝[>] (0 : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro γ'
  set μPost := densityMeasure νΨ πPost
  set Cγ := rbCredibleRegion νΨ πΨ πPost γ
  have hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ := fun ψ ↦ (hπΨ_pos ψ).le
  have hCγ_meas : MeasurableSet Cγ :=
    measurableSet_rbCredibleRegion_conv γ hπΨ_meas hπPost_cont.measurable
  have ht_γ := tendsto_measureReal_symmDiff_undiscretizedRBCredibleRegion D hπΨ_pos hπΨ_meas
    hπPost_cont hπPost_nn hatomless hγ
  have hexact_γ : μPost.real Cγ = γ :=
    measureReal_rbCredibleRegion_eq_of_atomless hπΨ_meas hπPost_cont.measurable hπΨ_nn
      hπPost_nn hatomless ⟨hγ.1, hγ.2.le⟩
  have hγ'_tend : Tendsto γ' (𝓝[>] (0 : ℝ)) (𝓝 γ) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [self_mem_nhdsWithin, ht_γ.eventually (gt_mem_nhds hδ)] with lam hlam hdist
    have hdiff := abs_measureReal_sub_le_measureReal_symmDiff (μ := μPost)
      (measurableSet_undiscretizedRBCredibleRegion D πPost hlam γ).nullMeasurableSet
      hCγ_meas.nullMeasurableSet
    rw [symmDiff_comm, hexact_γ] at hdiff
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hdiff hdist
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min ((1 - γ) / 2) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith [hγ.2]) (by positivity)
  have hδ_le_mid : δ ≤ (1 - γ) / 2 := min_le_left _ _
  have hγ_mem : γ ∈ Set.Ioc 0 1 := ⟨hγ.1, hγ.2.le⟩
  have hγδ_mem : γ + δ ∈ Set.Ioo 0 1 :=
    ⟨by linarith [hγ.1], by linarith [hγ.2, hδ_le_mid]⟩
  have hγδ_sub : μPost.real (symmDiff Cγ (rbCredibleRegion νΨ πΨ πPost (γ + δ))) = δ := by
    have hsub : Cγ ⊆ rbCredibleRegion νΨ πΨ πPost (γ + δ) :=
      rbCredibleRegion_mono hπΨ_meas hπPost_cont.measurable hπΨ_nn hπPost_nn hγ_mem
        ⟨hγδ_mem.1, hγδ_mem.2.le⟩ (by linarith)
    rw [symmDiff_def, Set.sdiff_eq_empty.mpr hsub, empty_union,
      measureReal_sdiff hsub hCγ_meas (measure_ne_top μPost _), hexact_γ,
      measureReal_rbCredibleRegion_eq_of_atomless hπΨ_meas hπPost_cont.measurable hπΨ_nn
        hπPost_nn hatomless ⟨hγδ_mem.1, hγδ_mem.2.le⟩]
    ring
  have ht2 := tendsto_measureReal_symmDiff_undiscretizedRBCredibleRegion D hπΨ_pos hπΨ_meas
    hπPost_cont hπPost_nn hatomless hγδ_mem
  filter_upwards [self_mem_nhdsWithin, ht_γ.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
    ht2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
    hγ'_tend.eventually (gt_mem_nhds (by linarith : γ < γ + δ))] with lam hlam h1 h2 hlt_γ'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  have hprior_pos : ∀ u : D.DiscretizedSpace lam, 0 < D.discretizedPrior lam u :=
    fun u ↦ D.discretizedPrior_pos hlam u
  have hpost_nn : ∀ u : D.DiscretizedSpace lam, 0 ≤ D.discretizedPosterior πPost lam u :=
    fun u ↦ D.discretizedPosterior_nonneg πPost lam u
  have hpost_norm : ∑' u : D.DiscretizedSpace lam, D.discretizedPosterior πPost lam u = 1 :=
    D.tsum_discretizedPosterior_eq_one hlam
  have hγ'_ge : γ ≤ γ' lam := by
    change γ ≤ μPost.real (undiscretizedRBCredibleRegion D πPost lam γ)
    rw [undiscretizedRBCredibleRegion_def, D.measureReal_undiscretize_eq hlam]
    have _ : IsProbabilityMeasure
        (densityMeasure Measure.count (D.discretizedPosterior πPost lam)) :=
      isProbabilityMeasure_count_of_tsum_eq_one hpost_nn hpost_norm
    exact le_measureReal_rbCredibleRegion Measurable.of_discrete Measurable.of_discrete
      (fun u ↦ (hprior_pos u).le) hpost_nn hγ_mem
  have hγ'_mem : γ' lam ∈ Set.Ioc 0 1 :=
    ⟨lt_of_lt_of_le hγ.1 hγ'_ge, (lt_trans hlt_γ' hγδ_mem.2).le⟩
  have hC_eq_γ' : rbCredibleRegion Measure.count (D.discretizedPrior lam)
      (D.discretizedPosterior πPost lam) γ =
      rbCredibleRegion Measure.count (D.discretizedPrior lam)
        (D.discretizedPosterior πPost lam) (γ' lam) := by
    have _ : IsProbabilityMeasure
        (densityMeasure Measure.count (D.discretizedPosterior πPost lam)) :=
      isProbabilityMeasure_count_of_tsum_eq_one hpost_nn hpost_norm
    have hle1 := rbCredibleThreshold_anti (νΨ := Measure.count)
      (πΨ := D.discretizedPrior lam) (πPost := D.discretizedPosterior πPost lam)
      Measurable.of_discrete Measurable.of_discrete (fun u ↦ (hprior_pos u).le) hpost_nn
      hγ_mem hγ'_mem hγ'_ge
    have hle2 : rbCredibleThreshold Measure.count (D.discretizedPrior lam)
        (D.discretizedPosterior πPost lam) γ ≤
        rbCredibleThreshold Measure.count (D.discretizedPrior lam)
          (D.discretizedPosterior πPost lam) (γ' lam) := by
      rw [rbCredibleThreshold_def, rbCredibleThreshold_def]
      refine le_csSup (rbCredibleThresholdSet_bddAbove (νΨ := Measure.count)
        (πΨ := D.discretizedPrior lam) (πPost := D.discretizedPosterior πPost lam)
        Measurable.of_discrete Measurable.of_discrete hγ'_mem.1) ?_
      have hmem_c : rbCredibleThreshold Measure.count (D.discretizedPrior lam)
            (D.discretizedPosterior πPost lam) γ ∈
          {c | γ' lam ≤ (densityMeasure Measure.count (D.discretizedPosterior πPost lam)).real
            {ψ | c ≤ relativeBeliefRatio (D.discretizedPrior lam)
              (D.discretizedPosterior πPost lam) ψ}} := by
        simp only [Set.mem_ofPred_eq]
        rw [← rbCredibleRegion_def, ← D.measureReal_undiscretize_eq hlam]
        exact le_rfl
      rw [rbCredibleThreshold_def] at hmem_c
      exact hmem_c
    have heq_t := le_antisymm hle2 hle1
    ext u; rw [mem_rbCredibleRegion_iff, mem_rbCredibleRegion_iff, heq_t]
  have hs := undiscretizedRBCredibleRegion_subset_liminf_and_limsup_subset D πPost hlam
    hγ'_mem ⟨hlt_γ', hγδ_mem.2.le⟩
  have hC_un : undiscretizedRBCredibleRegion D πPost lam γ =
      undiscretizedRBCredibleRegion D πPost lam (γ' lam) := by
    rw [undiscretizedRBCredibleRegion_def, hC_eq_γ', ← undiscretizedRBCredibleRegion_def]
  have htri_bd : μPost.real (symmDiff (undiscretizedRBCredibleRegion D πPost lam γ)
      (undiscretizedRBCredibleRegion D πPost lam (γ + δ))) < 3 * ε / 4 := by
    have tA := measureReal_symmDiff_le (μ := μPost)
      (s := undiscretizedRBCredibleRegion D πPost lam γ) (t := Cγ)
      (undiscretizedRBCredibleRegion D πPost lam (γ + δ)) (measure_ne_top _ _) (measure_ne_top _ _)
    have tB := measureReal_symmDiff_le (μ := μPost) (s := Cγ)
      (t := rbCredibleRegion νΨ πΨ πPost (γ + δ))
      (undiscretizedRBCredibleRegion D πPost lam (γ + δ)) (measure_ne_top _ _) (measure_ne_top _ _)
    rw [symmDiff_comm (undiscretizedRBCredibleRegion D πPost lam γ) Cγ] at tA
    have hδ_le : δ ≤ ε / 4 := min_le_right _ _
    have h1' : μPost.real (symmDiff Cγ (undiscretizedRBCredibleRegion D πPost lam γ)) < ε / 4 := h1
    have h2' : μPost.real (symmDiff (rbCredibleRegion νΨ πΨ πPost (γ + δ))
        (undiscretizedRBCredibleRegion D πPost lam (γ + δ))) < ε / 4 := h2
    linarith
  have h1' : μPost.real (symmDiff Cγ (undiscretizedRBCredibleRegion D πPost lam γ)) < ε / 4 := h1
  cases useLimsup
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle := measureReal_symmDiff_le_of_sandwiched (μ := μPost) (A := Cγ)
      (hC_un ▸ hs.1) (hs.2.1.trans hs.2.2)
    linarith
  · simp only [↓reduceIte]
    have hle := measureReal_symmDiff_le_of_sandwiched (μ := μPost) (A := Cγ)
      (hC_un ▸ (hs.1.trans hs.2.1)) hs.2.2
    linarith

/-- Iterated limit inferior convergence under the exact-content schedule
$\gamma'(\lambda, \gamma) = \Pi_\Psi(C_{\Psi,\lambda,\gamma}(x) \mid x)$:
$\Pi_\Psi(C_{\Psi,\gamma}(x) \triangle \liminf_{\eta \to 0^+}
D_{\eta,\lambda,\gamma'(\lambda,\gamma)}(x) \mid x) \to 0$ as $\lambda \to 0^+$. -/
theorem tendsto_measureReal_symmDiff_liminf_undiscretizedLowestLossRegion_exact
    [OpensMeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_meas : Measurable πΨ)
    (hπPost_cont : Continuous πPost) (hπPost_nn : ∀ ψ, 0 ≤ πPost ψ)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hatomless : ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    let γ' : ℝ → ℝ := fun lam ↦
      (densityMeasure νΨ πPost).real (undiscretizedRBCredibleRegion D πPost lam γ)
    Tendsto (fun lam ↦ (densityMeasure νΨ πPost).real
      (symmDiff (rbCredibleRegion νΨ πΨ πPost γ)
        (Filter.liminf (fun η ↦ undiscretizedLowestLossRegion D πPost η lam (γ' lam))
          (𝓝[>] (0 : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa using tendsto_measureReal_symmDiff_exact_aux D hπΨ_pos hπΨ_meas hπPost_cont hπPost_nn
    hatomless hγ false

/-- Iterated limit superior convergence under the exact-content schedule
$\gamma'(\lambda, \gamma) = \Pi_\Psi(C_{\Psi,\lambda,\gamma}(x) \mid x)$:
$\Pi_\Psi(C_{\Psi,\gamma}(x) \triangle \limsup_{\eta \to 0^+}
D_{\eta,\lambda,\gamma'(\lambda,\gamma)}(x) \mid x) \to 0$ as $\lambda \to 0^+$. -/
theorem tendsto_measureReal_symmDiff_limsup_undiscretizedLowestLossRegion_exact
    [OpensMeasurableSpace E]
    {νΨ : Measure E} {πΨ πPost : E → ℝ} (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_meas : Measurable πΨ)
    (hπPost_cont : Continuous πPost) (hπPost_nn : ∀ ψ, 0 ≤ πPost ψ)
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hatomless : ∀ c : ℝ, densityMeasure νΨ πPost {ψ | relativeBeliefRatio πΨ πPost ψ = c} = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    let γ' : ℝ → ℝ := fun lam ↦
      (densityMeasure νΨ πPost).real (undiscretizedRBCredibleRegion D πPost lam γ)
    Tendsto (fun lam ↦ (densityMeasure νΨ πPost).real
      (symmDiff (rbCredibleRegion νΨ πΨ πPost γ)
        (Filter.limsup (fun η ↦ undiscretizedLowestLossRegion D πPost η lam (γ' lam))
          (𝓝[>] (0 : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa using tendsto_measureReal_symmDiff_exact_aux D hπΨ_pos hπΨ_meas hπPost_cont hπPost_nn
    hatomless hγ true

end ContinuousTheorem11

/-! ### Joint Non-Vacuity Verification: Non-Degenerate Gaussian Location Model -/

section GaussianLocationJointNonVacuity

/-- Standard normal prior density $\pi_\Psi(\psi) = \phi(\psi)$ on $\mathbb{R}$. -/
noncomputable def gaussianLocPrior (ψ : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 ψ

/-- Definitional unfolding of `gaussianLocPrior`. -/
lemma gaussianLocPrior_def : gaussianLocPrior = ProbabilityTheory.gaussianPDFReal 0 1 := by rfl

/-- Normal location sampling density $f(\psi, x) = \phi(x - \psi)$ on $\mathbb{R} \times
\mathbb{R}$. -/
noncomputable def gaussianLocLik (ψ x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal ψ 1 x

/-- Definitional unfolding of `gaussianLocLik`. -/
lemma gaussianLocLik_def :
    gaussianLocLik = fun ψ x ↦ ProbabilityTheory.gaussianPDFReal ψ 1 x := by rfl

/-- Exact conjugate Gaussian posterior density $\pi_{\mathrm{post}}(\psi \mid x) =
\phi_{x/2, 1/2}(\psi)$ on $\mathbb{R}$. -/
noncomputable def gaussianLocPosterior (x ψ : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (x / 2) ((1 : ℝ≥0) / 2) ψ

/-- Definitional unfolding of `gaussianLocPosterior`. -/
lemma gaussianLocPosterior_def (x : ℝ) :
    gaussianLocPosterior x = ProbabilityTheory.gaussianPDFReal (x / 2) ((1 : ℝ≥0) / 2) := by rfl

private lemma gaussianLocPosterior_eq_posteriorDensity (x ψ : ℝ) :
    gaussianLocPosterior x ψ =
      posteriorDensity volume gaussianLocPrior gaussianLocLik ψ x := by
  have hv_ne : ((1 : ℝ≥0) / 2) ≠ 0 := by norm_num
  have hc_pos : 0 < (√(4 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 4) := by positivity
  have h_prod : ∀ ζ : ℝ, gaussianLocPrior ζ * gaussianLocLik ζ x =
      ((√(4 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 4)) * gaussianLocPosterior x ζ := fun ζ ↦ by
    simp only [gaussianLocPrior, gaussianLocLik, gaussianLocPosterior,
      ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat,
      sub_zero, mul_one]
    have h_pi : 2 * Real.pi * ((1 : ℝ) / 2) = Real.pi := by ring
    have h_two : (2 : ℝ) * ((1 : ℝ) / 2) = 1 := by ring
    rw [h_pi, h_two, div_one]
    have h4pi : √(4 * Real.pi) = √2 * √(2 * Real.pi) := by
      rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring, Real.sqrt_mul (by norm_num)]
    have h2pi : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) _
    rw [h4pi, mul_inv, h2pi, mul_inv]
    have hexp : Real.exp (-ζ ^ 2 / 2) * Real.exp (-(x - ζ) ^ 2 / 2) =
        Real.exp (-x ^ 2 / 4) * Real.exp (-(ζ - x / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      (√2)⁻¹ * (√Real.pi)⁻¹ * Real.exp (-ζ ^ 2 / 2) *
          ((√2)⁻¹ * (√Real.pi)⁻¹ * Real.exp (-(x - ζ) ^ 2 / 2))
        = (√2)⁻¹ * (√Real.pi)⁻¹ * (√2)⁻¹ * (√Real.pi)⁻¹ *
            (Real.exp (-ζ ^ 2 / 2) * Real.exp (-(x - ζ) ^ 2 / 2)) := by ring
      _ = (√2)⁻¹ * (√Real.pi)⁻¹ * (√2)⁻¹ * (√Real.pi)⁻¹ *
            (Real.exp (-x ^ 2 / 4) * Real.exp (-(ζ - x / 2) ^ 2)) := by rw [hexp]
      _ = (√2)⁻¹ * ((√2)⁻¹ * (√Real.pi)⁻¹) * Real.exp (-x ^ 2 / 4) *
            ((√Real.pi)⁻¹ * Real.exp (-(ζ - x / 2) ^ 2)) := by ring
  have hm_eq : priorPredictiveDensity volume gaussianLocPrior gaussianLocLik x =
      (√(4 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 4) := by
    rw [priorPredictiveDensity_apply]
    simp_rw [h_prod]
    rw [integral_const_mul,
      show (∫ ζ : ℝ, gaussianLocPosterior x ζ) = 1 from
        ProbabilityTheory.integral_gaussianPDFReal_eq_one (x / 2) hv_ne,
      mul_one]
  rw [posteriorDensity_apply, h_prod ψ, hm_eq, mul_div_cancel_left₀ _ hc_pos.ne']

/-- Joint verification of all continuous relative belief estimation and credible-region convergence
hypotheses on the canonical conjugate normal location model on $\mathbb{R}$ with standard normal
prior, unit-variance normal likelihood, and `realGridDiscretization`:
for every observation $x \in \mathbb{R}$,
(1) $\pi_\Psi > 0$, $\pi_\Psi$ is continuous, and `densityMeasure volume πΨ` is a probability
measure;
(2) $\pi_{\mathrm{post}}(\cdot \mid x) > 0$, is continuous, and induces a probability measure;
(3) $\psi_{RB}(x) = x$ is the unique relative belief estimate with a strict outer-ball supremum gap
for every $\varepsilon > 0$;
(4) $RB_\Psi(\cdot \mid x)$ has no posterior point masses ($\Pi_\Psi(RB_\Psi = c \mid x) = 0$ for
all $c \in \mathbb{R}$). -/
theorem gaussianLocation_satisfies_continuous_rb_hypotheses (x : ℝ) :
    (∀ ψ : ℝ, 0 < gaussianLocPrior ψ) ∧
    Continuous gaussianLocPrior ∧
    IsProbabilityMeasure (densityMeasure volume gaussianLocPrior) ∧
    (∀ ψ : ℝ, 0 < gaussianLocPosterior x ψ) ∧
    Continuous (gaussianLocPosterior x) ∧
    IsProbabilityMeasure (densityMeasure volume (gaussianLocPosterior x)) ∧
    (∀ ψ : ℝ, gaussianLocPosterior x ψ =
      posteriorDensity volume gaussianLocPrior gaussianLocLik ψ x) ∧
    IsUniqueRelativeBeliefEstimate gaussianLocPrior (gaussianLocPosterior x) x ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, M < relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) x ∧
        ∀ ψ : ℝ, ε ≤ ‖ψ - x‖ →
          relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) ψ ≤ M) ∧
    (∀ c : ℝ, densityMeasure volume (gaussianLocPosterior x)
      {ψ | relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) ψ = c} = 0) := by
  have hπΨ_pos : ∀ ψ : ℝ, 0 < gaussianLocPrior ψ :=
    fun ψ ↦ ProbabilityTheory.gaussianPDFReal_pos 0 1 ψ one_ne_zero
  have hπΨ_cont : Continuous gaussianLocPrior := by
    rw [gaussianLocPrior_def]; unfold ProbabilityTheory.gaussianPDFReal; fun_prop
  have hπΨ_prob : IsProbabilityMeasure (densityMeasure volume gaussianLocPrior) :=
    isProbabilityMeasure_densityMeasure (ProbabilityTheory.gaussianPDFReal_nonneg 0 1)
      (ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero)
  have hv_ne : ((1 : ℝ≥0) / 2) ≠ 0 := by norm_num
  have hpost_pos : ∀ ψ : ℝ, 0 < gaussianLocPosterior x ψ :=
    fun ψ ↦ ProbabilityTheory.gaussianPDFReal_pos (x / 2) ((1 : ℝ≥0) / 2) ψ hv_ne
  have hpost_cont : Continuous (gaussianLocPosterior x) := by
    rw [gaussianLocPosterior_def]; unfold ProbabilityTheory.gaussianPDFReal; fun_prop
  have hpost_prob : IsProbabilityMeasure (densityMeasure volume (gaussianLocPosterior x)) :=
    isProbabilityMeasure_densityMeasure (ProbabilityTheory.gaussianPDFReal_nonneg (x / 2) _)
      (ProbabilityTheory.integral_gaussianPDFReal_eq_one (x / 2) hv_ne)
  have hRB_eq : ∀ ψ : ℝ, relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) ψ =
      √2 * Real.exp (x ^ 2 / 4 - (ψ - x) ^ 2 / 2) := fun ψ ↦ by
    rw [relativeBeliefRatio_apply]
    simp only [gaussianLocPrior, gaussianLocPosterior, ProbabilityTheory.gaussianPDFReal,
      NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat, mul_one, sub_zero]
    have h1 : 2 * Real.pi * ((1 : ℝ) / 2) = Real.pi := by ring
    have h2 : (2 : ℝ) * ((1 : ℝ) / 2) = 1 := by ring
    rw [h1, h2, div_one]
    have hsq : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) _
    rw [hsq, mul_inv]
    have hpi_ne : √Real.pi ≠ 0 := by positivity
    have h_pref : (√Real.pi)⁻¹ / ((√2)⁻¹ * (√Real.pi)⁻¹) = √2 := by
      field_simp [hpi_ne]
    have hexp_eq : -(ψ - x / 2) ^ 2 - (-ψ ^ 2 / 2) = x ^ 2 / 4 - (ψ - x) ^ 2 / 2 := by ring
    calc
      (√Real.pi)⁻¹ * Real.exp (-(ψ - x / 2) ^ 2) /
          ((√2)⁻¹ * (√Real.pi)⁻¹ * Real.exp (-ψ ^ 2 / 2))
        = ((√Real.pi)⁻¹ / ((√2)⁻¹ * (√Real.pi)⁻¹)) *
            (Real.exp (-(ψ - x / 2) ^ 2) / Real.exp (-ψ ^ 2 / 2)) := by ring
      _ = √2 * Real.exp (x ^ 2 / 4 - (ψ - x) ^ 2 / 2) := by
          rw [h_pref, ← Real.exp_sub, hexp_eq]
  have huniq : IsUniqueRelativeBeliefEstimate gaussianLocPrior (gaussianLocPosterior x) x := by
    rw [isUniqueRelativeBeliefEstimate_iff, isRelativeBeliefEstimate_iff]
    refine ⟨fun ψ ↦ ?_, fun ψ hne ↦ ?_⟩
    · rw [hRB_eq ψ, hRB_eq x, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg 2)
      nlinarith [sq_nonneg (ψ - x)]
    · rw [hRB_eq ψ, hRB_eq x, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hgap : ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, M < relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) x ∧
        ∀ ψ : ℝ, ε ≤ ‖ψ - x‖ →
          relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) ψ ≤ M :=
    fun ε hε ↦ by
      refine ⟨√2 * Real.exp (x ^ 2 / 4 - ε ^ 2 / 2), ?_, fun ψ hψ ↦ ?_⟩
      · rw [hRB_eq x, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
        nlinarith [sq_pos_of_ne_zero hε.ne']
      · rw [hRB_eq ψ]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg 2)
        have hsq : ε ^ 2 ≤ (ψ - x) ^ 2 := by
          rw [Real.norm_eq_abs] at hψ
          simpa [sq_abs] using pow_le_pow_left₀ hε.le hψ 2
        linarith
  have hatomless : ∀ c : ℝ, densityMeasure volume (gaussianLocPosterior x)
      {ψ | relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) ψ = c} = 0 := fun c ↦ by
    by_cases hc : c ≤ 0
    · have hemp :
          {ψ : ℝ | relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) ψ = c} = ∅ := by
        ext ψ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro heq
        have hpos : 0 < relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) ψ := by
          rw [hRB_eq ψ]; positivity
        linarith
      rw [hemp, measure_empty]
    · push Not at hc
      let k := x ^ 2 / 4 - Real.log (c / √2)
      by_cases hk : k < 0
      · have hemp :
            {ψ : ℝ | relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) ψ = c} = ∅ := by
          ext ψ
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro heq
          rw [hRB_eq ψ] at heq
          have hexp_eq : Real.exp (x ^ 2 / 4 - (ψ - x) ^ 2 / 2) = c / √2 :=
            (eq_div_iff (by positivity : √2 ≠ 0)).mpr (by linarith)
          have hlog : x ^ 2 / 4 - (ψ - x) ^ 2 / 2 = Real.log (c / √2) := by
            rw [← hexp_eq, Real.log_exp]
          have hsq : (ψ - x) ^ 2 / 2 = k := by simp only [k]; linarith
          linarith [sq_nonneg (ψ - x)]
        rw [hemp, measure_empty]
      · push Not at hk
        have hsub :
            {ψ : ℝ | relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) ψ = c} ⊆
              ({x + √(2 * k), x - √(2 * k)} : Set ℝ) := by
          intro ψ hψ
          rw [Set.mem_ofPred_eq, hRB_eq ψ] at hψ
          have hexp_eq : Real.exp (x ^ 2 / 4 - (ψ - x) ^ 2 / 2) = c / √2 :=
            (eq_div_iff (by positivity : √2 ≠ 0)).mpr (by linarith)
          have hlog : x ^ 2 / 4 - (ψ - x) ^ 2 / 2 = Real.log (c / √2) := by
            rw [← hexp_eq, Real.log_exp]
          have hsq : (ψ - x) ^ 2 = 2 * k := by simp only [k]; linarith
          have habs : |ψ - x| = √(2 * k) := by
            rw [← Real.sqrt_sq_eq_abs, hsq]
          rcases abs_eq (Real.sqrt_nonneg (2 * k)) |>.mp habs with h1 | h2
          · exact Set.mem_insert_iff.mpr (Or.inl (by linarith))
          · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (by linarith))
        have hfin_vol :
            volume {ψ : ℝ | relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) ψ = c} =
              0 :=
          measure_mono_null hsub (Set.Finite.measure_zero (Set.toFinite _) volume)
        have hrb_meas :
            Measurable (relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x)) := by
          have heq : relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) =
              fun ψ ↦ gaussianLocPosterior x ψ / gaussianLocPrior ψ := by
            ext ψ; rw [relativeBeliefRatio_apply]
          rw [heq]
          exact hpost_cont.measurable.div hπΨ_cont.measurable
        have hmeas_set :
            MeasurableSet
              {ψ : ℝ | relativeBeliefRatio gaussianLocPrior (gaussianLocPosterior x) ψ = c} :=
          measurableSet_eq_fun hrb_meas measurable_const
        rw [densityMeasure_apply volume (gaussianLocPosterior x) hmeas_set,
          Measure.restrict_eq_zero.mpr hfin_vol, lintegral_zero_measure]
  exact ⟨hπΨ_pos, hπΨ_cont, hπΨ_prob, hpost_pos, hpost_cont, hpost_prob,
    gaussianLocPosterior_eq_posteriorDensity x, huniq, hgap, hatomless⟩

end GaussianLocationJointNonVacuity

end Papers.arxiv_2406_08732
