module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2409_12102.OUProcessSolution

import PaperLib.Probability.StochasticCalculus.MultiIto
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Moments.Covariance
import TauCeti.Probability.Process.TimeMeasure

/-!
# Ornstein–Uhlenbeck Process Gaussianity (Theorem 3.3)

This module formalizes Chapter 3, Section 3.1, Theorem 3.3 (`\label{thm: OU Process is Gaussian}`)
of Vivek Kaushik, *Cyclicity Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`):

1. **Filtered multidimensional Brownian independence (`isIndepPreBrownian_of_filtered`)**:
   proves that any `IsFilteredIndepPreBrownian ℱ W P` family has jointly Gaussian space-time
   evaluations and zero cross-coordinate covariances, hence is an `IsIndepPreBrownian W P`
   family with mutually independent sample paths.
2. **Theorem 3.3 (`\label{thm: OU Process is Gaussian}`)**:
   decomposes `ouExplicitProcess` into its deterministic initial-condition part `ouDetPart` and
   its stochastic convolution part `ouStochPart`, proves both are Gaussian processes
   (`isGaussianProcess_ouDetPart`, `isGaussianProcess_ouStochPart`), proves their pathwise
   independence (`indepFun_ouDetPart_ouStochPart`) when `X₀` is independent of `W`, and deduces
   that the Ornstein–Uhlenbeck process is a Gaussian process (`isGaussianProcess_ouExplicitProcess`,
   `isGaussianProcess_ouExplicitProcess_of_hasLaw`).

## Main declarations

- **Filtered Brownian path independence**: `isIndepPreBrownian_of_filtered`.
- **Theorem 3.3**: `isGaussianProcess_ouDetPart`, `isGaussianProcess_ouStochPart`,
  `indepFun_ouDetPart_ouStochPart`, `isGaussianProcess_ouExplicitProcess`,
  `isGaussianProcess_ouExplicitProcess_of_hasLaw`.

## Source correspondence

Corresponds to `Chapter3/ch3-ouprocess.tex` (`arXiv:2409.12102v1`,
§3.1, Theorem 3.3 `\label{thm: OU Process is Gaussian}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open MeasureTheory ProbabilityTheory Filter Matrix TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology

/-! ### 1. Filtered Independent Pre-Brownian Motion Implies Pathwise Coordinate Independence -/

section FilteredIndepPaths

/-- Every finite-dimensional `IsFilteredIndepPreBrownian ℱ W P` family has jointly Gaussian
evaluations and zero cross-covariances, hence is an `IsIndepPreBrownian W P` family with
mutually independent coordinate sample paths `iIndepFun (fun m ω t ↦ W m t ω) P`. -/
theorem isIndepPreBrownian_of_filtered {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P) :
    IsIndepPreBrownian W P := by
  have := hW.isProbabilityMeasure
  let V : ℝ≥0 → Ω → (Fin M → ℝ) := fun t ω m ↦ W m t ω
  have hV_adp : Adapted ℱ V := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    exact measurable_pi_iff.mpr fun m ↦ hW.2.2.1 m t
  have hV_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (V t - V s) inferInstance) (ℱ s) P := by
    intro s t hst
    exact (hW.2.2.2 hst).2
  have hV_incr : HasIndepIncrements V P := hV_adp.hasIndepIncrements hV_indep
  have hV_zero : ∀ᵐ ω ∂P, V 0 ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun m ↦ (hW.2.1 m).eval_zero_ae_eq_zero] with ω hω
    ext m
    exact hω m
  have hV_law (t : ℝ≥0) : HasGaussianLaw (V t) P := by
    have hsub_ind : iIndepFun (fun m ω ↦ W m t ω - W m 0 ω) P :=
      (hW.2.2.2 (zero_le (a := t))).1
    have hsub_g (m : Fin M) : HasGaussianLaw (fun ω ↦ W m t ω - W m 0 ω) P :=
      ((hW.2.1 m).hasLaw_sub_of_le (zero_le (a := t))).hasGaussianLaw
    refine (hsub_ind.hasGaussianLaw hsub_g).congr ?_
    filter_upwards [ae_all_iff.mpr fun m ↦ (hW.2.1 m).eval_zero_ae_eq_zero] with ω hω
    ext m
    have hm0 : W m 0 ω = 0 := hω m
    dsimp [V]
    linarith
  have hV_gp : IsGaussianProcess V P := hV_incr.isGaussianProcess hV_law hV_zero
  have hsigma : IsGaussianProcess
      (fun (p : (_ : Fin M) × ℝ≥0) ω ↦ W p.1 p.2 ω) P := by
    refine hV_gp.of_isGaussianProcess fun p ↦ ?_
    let L : (({p.2} : Finset ℝ≥0) → Fin M → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℝ) p.1).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({p.2} : Finset ℝ≥0) ↦ Fin M → ℝ)
          ⟨p.2, Finset.mem_singleton_self p.2⟩)
    exact ⟨{p.2}, L, fun _ ↦ rfl⟩
  have hcov_ne {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) (s t : ℝ≥0) :
      cov[W m₁ s, W m₂ t; P] = 0 := by
    have hm1 (u : ℝ≥0) : MemLp (W m₁ u) 2 P :=
      ((hW.2.1 m₁).isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    have hm2 (u : ℝ≥0) : MemLp (W m₂ u) 2 P :=
      ((hW.2.1 m₂).isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    have heval0 (m : Fin M) (u : ℝ≥0) : ∫ ω, W m u ω ∂P = 0 := (hW.2.1 m).integral_eval u
    have hmart_prod (u : ℝ≥0) : ∫ ω, W m₁ u ω * W m₂ u ω ∂P = 0 := by
      have hm := hW.martingale_mul_of_ne hne
      have hce := integral_condExp (ℱ.le 0) (f := fun ω ↦ W m₁ u ω * W m₂ u ω) (μ := P)
      have h0_eq : ∫ ω, P[fun ω' ↦ W m₁ u ω' * W m₂ u ω' | ℱ 0] ω ∂P =
          ∫ ω, W m₁ 0 ω * W m₂ 0 ω ∂P :=
        integral_congr_ae (hm.2 0 u (zero_le (a := u)))
      rw [← hce, h0_eq]
      have hae0 : (fun ω ↦ W m₁ 0 ω * W m₂ 0 ω) =ᵐ[P] 0 := by
        filter_upwards [(hW.2.1 m₁).eval_zero_ae_eq_zero,
          (hW.2.1 m₂).eval_zero_ae_eq_zero] with ω h1 h2
        have h1' : W m₁ 0 ω = 0 := h1
        have h2' : W m₂ 0 ω = 0 := h2
        simp [h1', h2']
      rw [integral_congr_ae hae0, Pi.zero_def, integral_zero]
    wlog hst : s ≤ t generalizing m₁ m₂ s t
    · rw [covariance_comm]
      exact this hne.symm t s (hm2) (hm1) (fun u ↦ by
        simpa only [mul_comm] using hmart_prod u) (le_of_not_ge hst)
    have hdecomp : W m₂ t = (W m₂ s) + (W m₂ t - W m₂ s) := by
      ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hsub_lp : MemLp (W m₂ t - W m₂ s) 2 P := (hm2 t).sub (hm2 s)
    rw [hdecomp, covariance_add_right (hm1 s) (hm2 s) hsub_lp]
    have hcov_same : cov[W m₁ s, W m₂ s; P] = 0 := by
      rw [covariance_eq_sub (hm1 s) (hm2 s), heval0 m₁ s, heval0 m₂ s, mul_zero, sub_zero]
      exact hmart_prod s
    have hind_incr : IndepFun (W m₁ s) (W m₂ t - W m₂ s) P := by
      have hcomap : Indep (MeasurableSpace.comap (W m₂ t - W m₂ s) inferInstance)
          (MeasurableSpace.comap (W m₁ s) inferInstance) P :=
        indep_of_indep_of_le_right
          ((hW.coord_isFilteredPreBrownianReal m₂).indep_sub hst)
          (hW.2.2.1 m₁ s).comap_le
      exact ((IndepFun_iff_Indep (W m₂ t - W m₂ s) (W m₁ s) P).mpr hcomap).symm
    rw [hcov_same, hind_incr.covariance_eq_zero (hm1 s) hsub_lp, add_zero]
  have hiIndep : iIndepFun (fun m ω t ↦ W m t ω) P :=
    hsigma.iIndepFun_of_covariance_eq_zero
      (fun m t ↦ ((hW.2.2.1 m t).mono (ℱ.le t) le_rfl).aemeasurable)
      (fun m₁ m₂ hne s t ↦ hcov_ne hne s t)
  exact isIndepPreBrownian_iff.mpr ⟨this, hW.2.1, hiIndep⟩

end FilteredIndepPaths

/-! ### 2. Theorem 3.3: The Ornstein–Uhlenbeck Process is a Gaussian Process -/

section Theorem33

private lemma finset_sum_apply_of_closed {α β ι : Type*} [AddCommMonoid β]
    {Q : (α → β) → Prop} (h0 : Q fun _ ↦ 0)
    (hadd : ∀ f g, Q f → Q g → Q fun x ↦ f x + g x)
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Q (f i)) :
    Q fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h0
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact hadd _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_apply {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) :=
  finset_sum_apply_of_closed (Q := Continuous) continuous_const (fun _ _ ↦ Continuous.add) s hf

private lemma measurable_finset_sum_apply {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [AddCommMonoid β] [MeasurableAdd₂ β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ ∑ i ∈ s, f i a) :=
  finset_sum_apply_of_closed (Q := Measurable) measurable_const (fun _ _ ↦ Measurable.add) s hf

private lemma aemeasurable_finset_sum_apply {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [AddCommMonoid β] [MeasurableAdd₂ β] {μ : Measure α}
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    AEMeasurable (fun a ↦ ∑ i ∈ s, f i a) μ :=
  finset_sum_apply_of_closed (Q := fun g ↦ AEMeasurable g μ) aemeasurable_const
    (fun _ _ ↦ AEMeasurable.add) s hf

private lemma stronglyMeasurable_finset_sum_apply {α β ι : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun a ↦ ∑ i ∈ s, f i a) :=
  finset_sum_apply_of_closed (Q := StronglyMeasurable) stronglyMeasurable_const
    (fun _ _ ↦ StronglyMeasurable.add) s hf

private lemma memLp_finset_sum_apply {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {p : ℝ≥0∞} {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun a ↦ ∑ i ∈ s, f i a) p μ :=
  finset_sum_apply_of_closed (Q := fun g ↦ MemLp g p μ) MemLp.zero (fun _ _ ↦ MemLp.add) s hf

private lemma tendsto_finset_sum_apply {α β ι : Type*} [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_apply {α β ι : Type*} [TopologicalSpace β]
    [CommMonoid β] [ContinuousMul β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_ouGreen_comp {α : Type*} [TopologicalSpace α] {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ) {φ : α → ℝ}
    (hφ : Continuous φ) (i : Fin N) (m : Fin M) :
    Continuous (fun a : α ↦ (ouGreen B (φ a) * S) i m) := by
  have heq : (fun a : α ↦ (ouGreen B (φ a) * S) i m) =
      fun a ↦ ∑ k : Fin N, ouGreen B (φ a) i k * S k m :=
    funext fun _ ↦ Matrix.mul_apply
  rw [heq]
  refine continuous_finset_sum_apply Finset.univ fun k _ ↦ ?_
  exact (((continuous_apply k).comp ((continuous_apply i).comp (continuous_ouGreen B))).comp
    hφ).mul continuous_const

private lemma memLp_timeMeasure_of_continuous_ite_le {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (u R : ℝ≥0) :
    MemLp (fun s : ℝ≥0 ↦ if s ≤ u then f s else 0) 2 (timeMeasure R) := by
  obtain ⟨Bnd, hBnd⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  have hp : (fun s : ℝ≥0 ↦ if s ≤ u then f s else 0) = (Set.Iic u).indicator f := by
    ext s; by_cases hs : s ≤ u <;> simp [hs]
  have hsm : StronglyMeasurable (fun s : ℝ≥0 ↦ if s ≤ u then f s else 0) := by
    rw [hp]; exact hf.stronglyMeasurable.indicator measurableSet_Iic
  refine MemLp.of_bound hsm.aestronglyMeasurable (max 0 Bnd) ?_
  have hnull : (timeMeasure R) (Set.Ioc 0 R)ᶜ = 0 := by
    rw [timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs
  have hsR : s ∈ Set.Icc (0 : ℝ≥0) R :=
    ⟨zero_le (a := s), (by simpa using hs : s ∈ Set.Ioc 0 R).2⟩
  split_ifs
  · exact (hBnd s hsR).trans (le_max_right 0 Bnd)
  · simp [le_max_left 0 Bnd]

private lemma exists_seq_pathFunctional_ae_tendsto_wienerIntegralL2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    ∃ φ : ℕ → (ℝ≥0 → ℝ) → ℝ,
      (∀ n, Measurable (φ n)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ φ n (fun t ↦ B t ω)) atTop (𝓝 (hB.wienerIntegralL2 T f ω))) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let stepToLp : ((ℝ≥0 × ℝ≥0) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (timeMeasure T) :=
    Finsupp.linearCombination ℝ fun p : ℝ≥0 × ℝ≥0 ↦
      indicatorConstLp (μ := timeMeasure T) 2 (s := Set.Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) 1
  have hdense : DenseRange stepToLp := by
    change Dense (Set.range stepToLp)
    let S : Set (Set ℝ≥0) := insert {0} {s | ∃ a b : ℝ≥0, s = Set.Ioc a b}
    have hgen : NNReal.measurableSpace = MeasurableSpace.generateFrom S := by
      apply le_antisymm
      · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioc_le ℝ≥0]
        apply MeasurableSpace.generateFrom_le
        rintro s ⟨a, b, _, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, b, rfl⟩)
      · apply MeasurableSpace.generateFrom_le
        rintro s (rfl | ⟨a, b, rfl⟩)
        · exact measurableSet_singleton 0
        · exact measurableSet_Ioc
    have hpi : IsPiSystem S := by
      rintro u (rfl | ⟨a, b, rfl⟩) v (rfl | ⟨c, d, rfl⟩) hne
      · exact Or.inl (Set.inter_self {0})
      · obtain ⟨x, hx0, hx⟩ := hne; simp [Set.mem_singleton_iff.mp hx0] at hx
      · obtain ⟨x, hx, hx0⟩ := hne; simp [Set.mem_singleton_iff.mp hx0] at hx
      · exact Or.inr ⟨max a c, min b d, Set.Ioc_inter_Ioc⟩
    have hcover : IsCountablySpanning S := by
      refine ⟨fun n ↦ match n with | 0 => {0} | m + 1 => Set.Ioc 0 (m + 1), ?_, ?_⟩
      · rintro (_ | m)
        · exact Or.inl rfl
        · exact Or.inr ⟨0, m + 1, rfl⟩
      · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hx : x = 0
        · exact ⟨0, hx⟩
        · obtain ⟨m, hm⟩ := exists_nat_ge x
          exact ⟨m + 1, pos_iff_ne_zero.mpr hx, hm.trans (by exact_mod_cast Nat.le_succ m)⟩
    have hfin : ∀ s ∈ S, timeMeasure T s ≠ ∞ := fun _ _ ↦ measure_ne_top _ _
    have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
      hgen hpi hcover hfin
    have hset : Set.range (fun p : ℝ≥0 × ℝ≥0 ↦
        indicatorConstLp (μ := timeMeasure T) 2 (s := Set.Ioc p.1 p.2)
          measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) =
        {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
          g = indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1} := by
      ext g
      exact ⟨fun ⟨⟨a, b⟩, hg⟩ ↦ ⟨a, b, hg.symm⟩, fun ⟨a, b, hg⟩ ↦ ⟨(a, b), hg.symm⟩⟩
    have hrange : Set.range stepToLp =
        (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
          g = indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1} :
          Set (Lp ℝ 2 (timeMeasure T))) := by
      rw [← LinearMap.coe_range, Finsupp.range_linearCombination, hset]
    rw [hrange, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    have htop : (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
        g = indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc
          (measure_ne_top _ _) 1}).topologicalClosure = ⊤ := by
      apply top_unique
      rw [← hd]
      apply Submodule.topologicalClosure_mono
      apply Submodule.span_le.mpr
      rintro g ⟨s, hs, rfl⟩
      rcases hs with rfl | ⟨a, b, rfl⟩
      · have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := {0})
            (measurableSet_singleton 0) (hfin {0} (Or.inl rfl)) (1 : ℝ) = 0 :=
          norm_eq_zero.mp (by simp [norm_indicatorConstLp, measureReal_def])
        rw [hz]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨a, b, rfl⟩
    rw [htop, Submodule.top_coe]
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hdense f)
  choose v hv using hu_mem
  let stepPath (w : (ℝ≥0 × ℝ≥0) →₀ ℝ) (γ : ℝ≥0 → ℝ) : ℝ :=
    w.sum fun p c ↦ if p.1 ≤ p.2 then c * (γ (min p.2 T) - γ (min p.1 T)) else 0
  have hstep_meas (w : (ℝ≥0 × ℝ≥0) →₀ ℝ) : Measurable (stepPath w) := by
    classical
    dsimp only [stepPath, Finsupp.sum]
    refine measurable_finset_sum_apply w.support fun p _ ↦ ?_
    split_ifs
    · exact measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
    · exact measurable_const
  have hstep_ae (w : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
      (hB.wienerIntegralL2 T (stepToLp w) : Ω → ℝ) =ᵐ[P] fun ω ↦ stepPath w (fun t ↦ B t ω) := by
    have hmap : hB.wienerIntegralL2 T (stepToLp w) =
        ∑ p ∈ w.support,
          if p.1 ≤ p.2 then w p • (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)) else 0 := by
      dsimp only [stepToLp]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul]
      split_ifs with hp
      · rw [hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le T hp 1, one_smul]
      · have h_empty : Set.Ioc p.1 p.2 = ∅ := Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hp))
        have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := Set.Ioc p.1 p.2)
            measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) = 0 :=
          norm_eq_zero.mp (by simp [h_empty])
        rw [hz, map_zero, smul_zero]
    rw [hmap]
    have hcoe_sum := Lp.coeFn_finsetSum (s := w.support) fun p ↦
      if p.1 ≤ p.2 then w p • (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)) else (0 : Lp ℝ 2 P)
    have hterms : ∀ᵐ ω ∂P, ∀ p ∈ w.support,
        ((if p.1 ≤ p.2 then w p • (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T))
          else (0 : Lp ℝ 2 P)) : Lp ℝ 2 P) ω =
        if p.1 ≤ p.2 then w p * (B (min p.2 T) ω - B (min p.1 T) ω) else 0 := by
      refine (eventually_all_finset w.support).mpr fun p _ ↦ ?_
      split_ifs with hp
      · filter_upwards [Lp.coeFn_smul (w p) (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)),
          Lp.coeFn_sub (hB.toL2 (min p.2 T)) (hB.toL2 (min p.1 T)),
          hB.coeFn_toL2 (min p.2 T), hB.coeFn_toL2 (min p.1 T)] with ω h1 h2 h3 h4
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4]
      · exact Lp.coeFn_zero ℝ 2 P
    filter_upwards [hcoe_sum, hterms] with ω hs ht
    dsimp only [stepPath, Finsupp.sum]
    rw [hs, Finset.sum_apply, Finset.sum_congr rfl ht]
  let g : ℕ → Lp ℝ 2 P := fun n ↦ hB.wienerIntegralL2 T (stepToLp (v n))
  have hg_tend : Tendsto g atTop (𝓝 (hB.wienerIntegralL2 T f)) :=
    ((hB.wienerIntegralL2 T).continuous.tendsto f).comp (by simpa only [hv] using hu_tend)
  have hprob : TendstoInMeasure P (fun n ω ↦ stepPath (v n) (fun t ↦ B t ω)) atTop
      (hB.wienerIntegralL2 T f) :=
    (tendstoInMeasure_of_tendsto_Lp hg_tend).congr_left fun n ↦ hstep_ae (v n)
  obtain ⟨ns, -, hns_ae⟩ := hprob.exists_seq_tendsto_ae
  exact ⟨fun k ↦ stepPath (v (ns k)), fun k ↦ hstep_meas (v (ns k)), hns_ae⟩

private lemma iIndepFun_wienerIntegralL2_of_indepPreBrownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : ℕ}
    {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsIndepPreBrownian W P) (hW_meas : ∀ m t, Measurable (W m t))
    (T : ℝ≥0) (f : Fin M → Lp ℝ 2 (timeMeasure T)) :
    iIndepFun (fun m ω ↦ (hW.coord m).wienerIntegralL2 T (f m) ω) P := by
  have := hW.isProbabilityMeasure
  choose φ hφ_meas hφ_ae using fun m : Fin M ↦
    exists_seq_pathFunctional_ae_tendsto_wienerIntegralL2 (hW.coord m) T (f m)
  have hm_aemeas (m : Fin M) : AEMeasurable ((hW.coord m).wienerIntegralL2 T (f m)) P :=
    (Lp.stronglyMeasurable _).aemeasurable
  rw [iIndepFun_iff_charFun_pi hm_aemeas]
  intro ξ
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin M) :=
    fun k ω ↦ WithLp.toLp 2 fun m : Fin M ↦ φ m k (fun t ↦ W m t ω)
  let Z_lim : Ω → EuclideanSpace ℝ (Fin M) :=
    fun ω ↦ WithLp.toLp 2 fun m : Fin M ↦ (hW.coord m).wienerIntegralL2 T (f m) ω
  have hW_aemeas (m : Fin M) : AEMeasurable (fun ω t ↦ W m t ω) P :=
    (Measurable.of_eval (hW_meas m)).aemeasurable
  have hZ_indep (k : ℕ) : iIndepFun (fun m ω ↦ φ m k (fun t ↦ W m t ω)) P :=
    hW.iIndepFun.comp (fun m ↦ φ m k) (fun m ↦ hφ_meas m k)
  have hZk_aemeas (k : ℕ) (m : Fin M) : AEMeasurable (fun ω ↦ φ m k (fun t ↦ W m t ω)) P :=
    (hφ_meas m k).comp_aemeasurable (hW_aemeas m)
  have htoLp_meas : Measurable (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).symm :=
    (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable
  have hZk_vec_aemeas (k : ℕ) : AEMeasurable (Z k) P :=
    htoLp_meas.comp_aemeasurable (AEMeasurable.of_eval fun m ↦ hZk_aemeas k m)
  have hZlim_aemeas : AEMeasurable Z_lim P :=
    htoLp_meas.comp_aemeasurable (AEMeasurable.of_eval fun m ↦ hm_aemeas m)
  have hZ_ae_tend : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z k ω) atTop (𝓝 (Z_lim ω)) := by
    filter_upwards [ae_all_iff.mpr hφ_ae] with ω hω
    exact (WithLp.linearEquiv 2 ℝ (Fin M → ℝ)).symm.toContinuousLinearEquiv.continuous.tendsto _
      |>.comp (tendsto_pi_nhds.mpr fun m ↦ hω m)
  have hcf_vec := (tendstoInDistribution_of_ae_tendsto hZk_vec_aemeas hZlim_aemeas
    hZ_ae_tend).tendsto_charFun ξ
  have hcf_prod :
      Tendsto (fun k ↦ ∏ m : Fin M, charFun (P.map (fun ω ↦ φ m k (fun t ↦ W m t ω))) (ξ.ofLp m))
        atTop (𝓝 (∏ m : Fin M,
          charFun (P.map ((hW.coord m).wienerIntegralL2 T (f m))) (ξ.ofLp m))) :=
    tendsto_finset_prod_apply Finset.univ fun m _ ↦
      (tendstoInDistribution_of_ae_tendsto (fun k ↦ hZk_aemeas k m) (hm_aemeas m)
        (hφ_ae m)).tendsto_charFun (ξ.ofLp m)
  have hcf_eq (k : ℕ) :
      charFun (P.map (Z k)) ξ =
        ∏ m : Fin M, charFun (P.map (fun ω ↦ φ m k (fun t ↦ W m t ω))) (ξ.ofLp m) :=
    (iIndepFun_iff_charFun_pi (hZk_aemeas k)).mp (hZ_indep k) ξ
  simp_rw [hcf_eq] at hcf_vec
  exact tendsto_nhds_unique hcf_vec hcf_prod

private lemma memLp_ouStochPart_eval {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hWc : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (t : ℝ≥0) (i : Fin N) :
    MemLp (fun ω ↦ ouStochPart B S ℱ W P hWc t ω i) 2 P := by
  have heq : (fun ω ↦ ouStochPart B S ℱ W P hWc t ω i) = fun ω ↦
      ∑ j : Fin N, ouGreen B (t : ℝ) i j *
        ∑ m : Fin M, (hWc m).itoIntegral (fun s _ ↦ (ouGreen B (-(s : ℝ)) * S) j m) t ω :=
    funext fun ω ↦ ouStochPart_apply B S ℱ W P hWc t ω i
  rw [heq]
  refine memLp_finset_sum_apply Finset.univ fun j _ ↦ ?_
  refine (memLp_finset_sum_apply Finset.univ fun m _ ↦ ?_).const_mul _
  exact (hWc m).memLp_itoIntegral (hW_cont m)
    (brownianIntegrable_of_continuous_det (continuous_ouGreen_comp B S continuous_neg j m)) t

/-- **Theorem 3.3 (deterministic part)**: if `X₀` has a Gaussian law on `EuclideanSpace ℝ (Fin N)`,
then `ouDetPart B X₀` (`t ↦ G(t) X₀`) is a Gaussian process. -/
theorem isGaussianProcess_ouDetPart {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} {X₀ : Ω → Fin N → ℝ} {P : Measure Ω}
    (hX₀ : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) P) :
    IsGaussianProcess (ouDetPart B X₀) P where
  hasGaussianLaw I := by
    let L : EuclideanSpace ℝ (Fin N) →L[ℝ] (I → Fin N → ℝ) :=
      { toFun v t := ouGreen B (t.1 : ℝ) *ᵥ v.ofLp
        map_add' v₁ v₂ := by ext t i; simp [Matrix.mulVec_add]
        map_smul' c v := by ext t i; simp [Matrix.mulVec_smul]
        cont := continuous_pi fun t ↦ continuous_pi fun i ↦ by
          have heq : (fun v : EuclideanSpace ℝ (Fin N) ↦ (ouGreen B (t.1 : ℝ) *ᵥ v.ofLp) i) =
              fun v ↦ ∑ j : Fin N, ouGreen B (t.1 : ℝ) i j * v.ofLp j := by
            ext v; simp [Matrix.mulVec, dotProduct]
          rw [heq]
          exact continuous_finset_sum_apply Finset.univ fun j _ ↦ continuous_const.mul
            ((continuous_apply j).comp
              (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toContinuousLinearEquiv.continuous) }
    have heq : (fun ω ↦ I.restrict (ouDetPart B X₀ · ω)) = fun ω ↦ L (WithLp.toLp 2 (X₀ ω)) := by
      ext ω t i; simp [L, ouDetPart_apply]
    rw [heq]
    exact hX₀.map_fun L

/-- **Theorem 3.3 (stochastic convolution part)**: under `hW : IsFilteredIndepPreBrownian ℱ W P` and
almost-surely continuous Brownian coordinates, `ouStochPart` is a Gaussian process. -/
theorem isGaussianProcess_ouStochPart {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω)) :
    IsGaussianProcess
      (ouStochPart B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m)) P where
  hasGaussianLaw I := by
    have := hW.isProbabilityMeasure
    have hW_indep := isIndepPreBrownian_of_filtered hW
    let hWc := fun m : Fin M ↦ hW.coord_isFilteredPreBrownianReal m
    let Z := ouStochPart B S ℱ W P hWc
    have hvec_meas : AEMeasurable (fun ω ↦ I.restrict (Z · ω)) P :=
      AEMeasurable.of_eval fun t ↦ AEMeasurable.of_eval fun i ↦
        (memLp_ouStochPart_eval B S hWc hW_cont t.1 i).aemeasurable
    refine ⟨hvec_meas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    classical
    let T : ℝ≥0 := I.sup id
    let c : I → Fin N → ℝ := fun t i ↦ L (Pi.single t (Pi.single i 1))
    have hL_eq (y : I → Fin N → ℝ) : L y = ∑ t : I, ∑ i : Fin N, c t i * y t i := by
      have hy : y = ∑ t : I, ∑ i : Fin N, y t i • Pi.single t (Pi.single i (1 : ℝ)) := by
        ext u k
        rw [Finset.sum_apply, Finset.sum_apply,
          Finset.sum_eq_single u
            (fun t _ ht ↦ by rw [Finset.sum_apply]; simp [Pi.single_eq_of_ne ht.symm])
            (fun h ↦ absurd (Finset.mem_univ u) h),
          Finset.sum_apply]
        simp [Pi.single_apply]
      conv_lhs => rw [hy]
      simp [map_sum, map_smul, c, smul_eq_mul, mul_comm]
    have hc_ker (t : I) (i : Fin N) (m : Fin M) :
        Continuous (fun s : ℝ≥0 ↦ c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m) :=
      continuous_const.mul
        (continuous_ouGreen_comp B S (continuous_const.sub NNReal.continuous_coe) i m)
    let g (m : Fin M) (s : ℝ≥0) : ℝ :=
      ∑ t : I, ∑ i : Fin N,
        if s ≤ t.1 then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0
    have hg_meas (m : Fin M) : StronglyMeasurable (g m) := by
      refine stronglyMeasurable_finset_sum_apply Finset.univ fun t _ ↦
        stronglyMeasurable_finset_sum_apply Finset.univ fun i _ ↦ ?_
      have hp : (fun s : ℝ≥0 ↦
          if s ≤ t.1 then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0) =
          (Set.Iic t.1).indicator
            (fun s ↦ c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m) := by
        ext s; by_cases hs : s ≤ t.1 <;> simp [hs]
      rw [hp]
      exact (hc_ker t i m).stronglyMeasurable.indicator measurableSet_Iic
    have hg_lp (m : Fin M) (R : ℝ≥0) : MemLp (g m) 2 (timeMeasure R) :=
      memLp_finset_sum_apply Finset.univ fun t _ ↦
        memLp_finset_sum_apply Finset.univ fun i _ ↦
          memLp_timeMeasure_of_continuous_ite_le (hc_ker t i m) t.1 R
    let fLp (m : Fin M) : Lp ℝ 2 (timeMeasure T) := (hg_lp m T).toLp (g m)
    have hsum_ae : (L ∘ fun ω ↦ I.restrict (Z · ω)) =ᵐ[P]
        fun ω ↦ ∑ m : Fin M, (hW_indep.coord m).wienerIntegralL2 T (fLp m) ω := by
      have hconv_ae : ∀ᵐ ω ∂P, ∀ (t : I) (i : Fin N),
          Z t.1 ω i = ∑ m : Fin M,
            (hWc m).itoIntegral (fun s _ ↦ (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m) t.1 ω :=
        ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun i ↦
          ouStochPart_ae_eq_convolution hWc hW_cont t.1 i
      have hclip_ae : ∀ᵐ ω ∂P, ∀ (t : I) (i : Fin N) (m : Fin M),
          c t i * (hWc m).itoIntegral
            (fun s _ ↦ (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m) t.1 ω =
          (hWc m).itoIntegral
            (fun s _ ↦ if s ≤ t.1
              then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0) T ω := by
        refine ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun m ↦ ?_
        have htT : t.1 ≤ T := Finset.le_sup (f := id) t.2
        have hbi_ker : BrownianIntegrable ℱ P
            (fun s _ ↦ (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m) :=
          brownianIntegrable_of_continuous_det
            (continuous_ouGreen_comp B S (continuous_const.sub continuous_id) i m)
        have hind_clip := ((hWc m).itoIntegral_indicator_Iic_indist (hW_cont m)
          (hbi_ker.const_mul (c t i)) t.1).ae_eq_eval T
        have hcmul := ((hWc m).itoIntegral_const_mul_indist (hW_cont m) hbi_ker
          (c t i)).ae_eq_eval t.1
        filter_upwards [hind_clip, hcmul] with ω h1 h2
        have h1' : (hWc m).itoIntegral
            (fun s ω' ↦ if s ≤ t.1
              then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0) T ω =
          (hWc m).itoIntegral
            (fun s ω' ↦ c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m) (min T t.1) ω := h1
        have h2' : (hWc m).itoIntegral
            (fun s ω' ↦ c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m) t.1 ω =
          c t i * (hWc m).itoIntegral
            (fun s ω' ↦ (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m) t.1 ω := h2
        rw [min_eq_right htT] at h1'
        rw [h1', h2']
      have hm_bridge : ∀ᵐ ω ∂P, ∀ m : Fin M,
          ∑ t : I, ∑ i : Fin N, (hWc m).itoIntegral
            (fun s _ ↦ if s ≤ t.1
              then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0) T ω =
          (hW_indep.coord m).wienerIntegralL2 T (fLp m) ω := by
        refine ae_all_iff.mpr fun m ↦ ?_
        have hbi_ti (t : I) (i : Fin N) : BrownianIntegrable ℱ P
            (fun s _ ↦ if s ≤ t.1
              then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0) := by
          refine brownianIntegrable_of_memLp_det ?_
            (fun R ↦ memLp_timeMeasure_of_continuous_ite_le (hc_ker t i m) t.1 R)
          have hp : (fun s : ℝ≥0 ↦
              if s ≤ t.1 then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0) =
              (Set.Iic t.1).indicator
                (fun s ↦ c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m) := by
            ext s; by_cases hs : s ≤ t.1 <;> simp [hs]
          rw [hp]
          exact (hc_ker t i m).stronglyMeasurable.indicator measurableSet_Iic
        have hsum_outer := (itoIntegral_finset_sum_indist (hWc m) (hW_cont m) Finset.univ
          (H := fun (t : I) s _ ↦ ∑ i : Fin N,
            if s ≤ t.1 then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0)
          (fun t _ ↦ brownianIntegrable_finset_sum Finset.univ fun i _ ↦ hbi_ti t i)).ae_eq_eval T
        have hsum_inner : ∀ᵐ ω ∂P, ∀ t : I,
            (hWc m).itoIntegral (fun s _ ↦ ∑ i : Fin N,
              if s ≤ t.1 then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0) T ω =
            ∑ i : Fin N, (hWc m).itoIntegral (fun s _ ↦
              if s ≤ t.1 then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0) T ω :=
          ae_all_iff.mpr fun t ↦ (itoIntegral_finset_sum_indist (hWc m) (hW_cont m) Finset.univ
            (fun i _ ↦ hbi_ti t i)).ae_eq_eval T
        have hwiener := itoIntegral_det_ae_eq_wienerIntegralL2 (hWc m) (hW_cont m)
          (hg_meas m) (hg_lp m) T
        filter_upwards [hsum_outer, hsum_inner, hwiener] with ω ho hi hw
        have ho' : (hWc m).itoIntegral (fun s _ ↦ g m s) T ω =
            ∑ t : I, (hWc m).itoIntegral (fun s _ ↦ ∑ i : Fin N,
              if s ≤ t.1 then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0) T ω := ho
        have hw' : (hWc m).itoIntegral (fun s _ ↦ g m s) T ω =
            (hW_indep.coord m).wienerIntegralL2 T (fLp m) ω := hw
        rw [← hw', ho']
        exact (Finset.sum_congr rfl fun t _ ↦ hi t).symm
      filter_upwards [hconv_ae, hclip_ae, hm_bridge] with ω h1 h2 h3
      simp only [Function.comp_apply, Finset.restrict_def, hL_eq]
      calc ∑ t : I, ∑ i : Fin N, c t i * Z t.1 ω i
          = ∑ t : I, ∑ i : Fin N, c t i * ∑ m : Fin M,
              (hWc m).itoIntegral (fun s _ ↦ (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m) t.1 ω :=
            Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [h1 t i]
        _ = ∑ m : Fin M, ∑ t : I, ∑ i : Fin N,
              (hWc m).itoIntegral (fun s _ ↦
                if s ≤ t.1 then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0) T ω := by
            simp_rw [Finset.mul_sum, h2]
            trans ∑ t : I, ∑ m : Fin M, ∑ i : Fin N,
                (hWc m).itoIntegral (fun s _ ↦
                  if s ≤ t.1 then c t i * (ouGreen B ((t.1 : ℝ) - (s : ℝ)) * S) i m else 0) T ω
            · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ m : Fin M, (hW_indep.coord m).wienerIntegralL2 T (fLp m) ω :=
            Finset.sum_congr rfl fun m _ ↦ h3 m
    have hind_w := iIndepFun_wienerIntegralL2_of_indepPreBrownian hW_indep
      (fun m t ↦ (hW.2.2.1 m t).mono (ℱ.le t) le_rfl) T fLp
    have hg_sum : HasGaussianLaw
        (fun ω ↦ ∑ m : Fin M, (hW_indep.coord m).wienerIntegralL2 T (fLp m) ω) P :=
      hind_w.hasGaussianLaw_fun_sum fun m ↦ (hW_indep.coord m).hasGaussianLaw_wienerIntegralL2 T _
    have hg_L : HasGaussianLaw (L ∘ fun ω ↦ I.restrict (Z · ω)) P := hg_sum.congr hsum_ae.symm
    refine ⟨P[L ∘ fun ω ↦ I.restrict (Z · ω)], Var[L ∘ fun ω ↦ I.restrict (Z · ω); P].toNNReal, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hvec_meas,
      hg_L.map_eq_gaussianReal]

/-- Stochastic independence of `ouDetPart B X₀` and `ouStochPart` whenever `X₀` is independent of
the driving multidimensional Brownian motion `W`. -/
theorem indepFun_ouDetPart_ouStochPart {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    {X₀ : Ω → Fin N → ℝ} (hX₀_meas : AEMeasurable X₀ P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) :
    IndepFun (fun ω t ↦ ouDetPart B X₀ t ω)
      (fun ω t ↦ ouStochPart B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) t ω) P := by
  have := hW.isProbabilityMeasure
  let hWc := fun m : Fin M ↦ hW.coord_isFilteredPreBrownianReal m
  let Y := ouDetPart B X₀
  let Z := ouStochPart B S ℱ W P hWc
  have hY_meas (t : ℝ≥0) : AEMeasurable (Y t) P := by
    refine AEMeasurable.of_eval fun i ↦ ?_
    have heq : (fun ω ↦ Y t ω i) = fun ω ↦ ∑ j : Fin N, ouGreen B (t : ℝ) i j * X₀ ω j := by
      ext ω; simp [Y, ouDetPart_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact aemeasurable_finset_sum_apply Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp_aemeasurable hX₀_meas).const_mul _
  have hZ_meas (t : ℝ≥0) : AEMeasurable (Z t) P :=
    AEMeasurable.of_eval fun i ↦ (memLp_ouStochPart_eval B S hWc hW_cont t i).aemeasurable
  refine IndepFun.process_indepFun_process₀ hY_meas hZ_meas fun I J ↦ ?_
  have hW_aemeas : AEMeasurable (fun ω m t ↦ W m t ω) P :=
    (Measurable.of_eval fun m ↦ Measurable.of_eval fun t ↦
      (hW.2.2.1 m t).mono (ℱ.le t) le_rfl).aemeasurable
  have hdet_X₀ : IndepFun (fun ω (s : I) ↦ Y s.1 ω) (fun ω m t ↦ W m t ω) P := by
    let ψ : (Fin N → ℝ) → (I → Fin N → ℝ) := fun x s ↦ ouGreen B (s.1 : ℝ) *ᵥ x
    have hψ : Measurable ψ := by
      refine Measurable.of_eval fun s ↦ Measurable.of_eval fun i ↦ ?_
      have heq : (fun x : Fin N → ℝ ↦ (ouGreen B (s.1 : ℝ) *ᵥ x) i) =
          fun x ↦ ∑ j : Fin N, ouGreen B (s.1 : ℝ) i j * x j := by
        ext x; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      exact measurable_finset_sum_apply Finset.univ fun j _ ↦
        measurable_const.mul (measurable_pi_apply j)
    have hYeq : (fun ω (s : I) ↦ Y s.1 ω) = ψ ∘ X₀ := by
      ext ω s i; simp [Y, ψ, ouDetPart_apply]
    rw [hYeq]
    exact hind.comp₀ hX₀_meas hW_aemeas hψ.aemeasurable measurable_id.aemeasurable
  let g_neg (j : Fin N) (m : Fin M) (s : ℝ≥0) : ℝ := (ouGreen B (-(s : ℝ)) * S) j m
  have hg_neg_cont (j : Fin N) (m : Fin M) : Continuous (g_neg j m) :=
    continuous_ouGreen_comp B S NNReal.continuous_coe.neg j m
  have hg_neg_lp (j : Fin N) (m : Fin M) (R : ℝ≥0) : MemLp (g_neg j m) 2 (timeMeasure R) := by
    obtain ⟨Bnd, hBnd⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).exists_bound_of_continuousOn
      (hg_neg_cont j m).continuousOn
    refine MemLp.of_bound (hg_neg_cont j m).stronglyMeasurable.aestronglyMeasurable (max 0 Bnd) ?_
    have hnull : (timeMeasure R) (Set.Ioc 0 R)ᶜ = 0 := by
      rw [timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        Set.compl_inter_self, measure_empty]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs
    exact (hBnd s ⟨zero_le (a := s), (by simpa using hs : s ∈ Set.Ioc 0 R).2⟩).trans
      (le_max_right 0 Bnd)
  choose φ hφ_meas hφ_ae using fun (t : J) (j : Fin N) (m : Fin M) ↦
    exists_seq_pathFunctional_ae_tendsto_wienerIntegralL2 (hW.2.1 m) t.1
      ((hg_neg_lp j m t.1).toLp (g_neg j m))
  let Φ : ℕ → (Fin M → ℝ≥0 → ℝ) → (J → Fin N → ℝ) :=
    fun k γ t i ↦ ∑ j : Fin N, ouGreen B (t.1 : ℝ) i j * ∑ m : Fin M, φ t j m k (γ m)
  have hΦ_meas (k : ℕ) : Measurable (Φ k) :=
    Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦
      measurable_finset_sum_apply Finset.univ fun j _ ↦ measurable_const.mul
        (measurable_finset_sum_apply Finset.univ fun m _ ↦
          (hφ_meas t j m k).comp (measurable_pi_apply m))
  have hZ_ae_lim : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ Φ k (fun m t ↦ W m t ω)) atTop (𝓝 (fun (t : J) ↦ Z t.1 ω)) := by
    have hbridge : ∀ᵐ ω ∂P, ∀ (t : J) (j : Fin N) (m : Fin M),
        (hWc m).itoIntegral (fun s _ ↦ g_neg j m s) t.1 ω =
          (hW.2.1 m).wienerIntegralL2 t.1 ((hg_neg_lp j m t.1).toLp (g_neg j m)) ω :=
      ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun m ↦
        itoIntegral_det_ae_eq_wienerIntegralL2 (hWc m) (hW_cont m)
          (hg_neg_cont j m).stronglyMeasurable (hg_neg_lp j m) t.1
    have hφ_all : ∀ᵐ ω ∂P, ∀ (t : J) (j : Fin N) (m : Fin M),
        Tendsto (fun k ↦ φ t j m k (fun u ↦ W m u ω)) atTop
          (𝓝 ((hW.2.1 m).wienerIntegralL2 t.1 ((hg_neg_lp j m t.1).toLp (g_neg j m)) ω)) :=
      ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun m ↦ hφ_ae t j m
    filter_upwards [hbridge, hφ_all] with ω hb hlim
    refine tendsto_pi_nhds.mpr fun t ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
    have hZ_eq : Z t.1 ω i = ∑ j : Fin N, ouGreen B (t.1 : ℝ) i j *
        ∑ m : Fin M,
          (hW.2.1 m).wienerIntegralL2 t.1 ((hg_neg_lp j m t.1).toLp (g_neg j m)) ω := by
      dsimp only [Z]
      rw [ouStochPart_apply]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg (ouGreen B (t.1 : ℝ) i j * ·)
        (Finset.sum_congr rfl fun m _ ↦ hb t j m)
    rw [hZ_eq]
    exact tendsto_finset_sum_apply Finset.univ fun j _ ↦
      (tendsto_finset_sum_apply Finset.univ fun m _ ↦ hlim t j m).const_mul _
  let eI : (I → Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (I × Fin N) :=
    { toFun x := WithLp.toLp 2 fun q : I × Fin N ↦ x q.1 q.2
      invFun z s i := z.ofLp (s, i)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      continuous_toFun :=
        (WithLp.linearEquiv 2 ℝ (I × Fin N → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
          (continuous_pi fun q ↦ (continuous_apply q.2).comp (continuous_apply q.1))
      continuous_invFun := continuous_pi fun s ↦ continuous_pi fun i ↦
        (continuous_apply (s, i)).comp
          (WithLp.linearEquiv 2 ℝ (I × Fin N → ℝ)).toContinuousLinearEquiv.continuous }
  let eJ : (J → Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (J × Fin N) :=
    { toFun x := WithLp.toLp 2 fun q : J × Fin N ↦ x q.1 q.2
      invFun z t i := z.ofLp (t, i)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      continuous_toFun :=
        (WithLp.linearEquiv 2 ℝ (J × Fin N → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
          (continuous_pi fun q ↦ (continuous_apply q.2).comp (continuous_apply q.1))
      continuous_invFun := continuous_pi fun t ↦ continuous_pi fun i ↦
        (continuous_apply (t, i)).comp
          (WithLp.linearEquiv 2 ℝ (J × Fin N → ℝ)).toContinuousLinearEquiv.continuous }
  have hYI_meas : AEMeasurable (fun ω ↦ eI (fun (s : I) ↦ Y s.1 ω)) P :=
    eI.continuous.measurable.comp_aemeasurable (AEMeasurable.of_eval fun s ↦ hY_meas s.1)
  have hZJ_meas : AEMeasurable (fun ω ↦ eJ (fun (t : J) ↦ Z t.1 ω)) P :=
    eJ.continuous.measurable.comp_aemeasurable (AEMeasurable.of_eval fun t ↦ hZ_meas t.1)
  have hΦk_meas (k : ℕ) : AEMeasurable (fun ω ↦ eJ (Φ k (fun m t ↦ W m t ω))) P :=
    (eJ.continuous.measurable.comp (hΦ_meas k)).comp_aemeasurable hW_aemeas
  have hind_k (k : ℕ) :
      IndepFun (fun ω ↦ eI (fun (s : I) ↦ Y s.1 ω))
        (fun ω ↦ eJ (Φ k (fun m t ↦ W m t ω))) P :=
    hdet_X₀.comp₀ (AEMeasurable.of_eval fun s ↦ hY_meas s.1) hW_aemeas
      eI.continuous.measurable.aemeasurable
      (eJ.continuous.measurable.comp (hΦ_meas k)).aemeasurable
  have hind_euclid :
      IndepFun (fun ω ↦ eI (fun (s : I) ↦ Y s.1 ω)) (fun ω ↦ eJ (fun (t : J) ↦ Z t.1 ω)) P := by
    rw [indepFun_iff_charFun_prod hYI_meas hZJ_meas]
    intro ξ
    have hpair_ae : ∀ᵐ ω ∂P,
        Tendsto (fun k ↦ WithLp.toLp 2
          (eI (fun (s : I) ↦ Y s.1 ω), eJ (Φ k (fun m t ↦ W m t ω)))) atTop
          (𝓝 (WithLp.toLp 2 (eI (fun (s : I) ↦ Y s.1 ω), eJ (fun (t : J) ↦ Z t.1 ω)))) := by
      filter_upwards [hZ_ae_lim] with ω hω
      exact (WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearEquiv.continuous.tendsto _ |>.comp
        (tendsto_const_nhds.prodMk_nhds ((eJ.continuous.tendsto _).comp hω))
    have hpair_toLp_meas : Measurable (WithLp.linearEquiv 2 ℝ
        (EuclideanSpace ℝ (I × Fin N) × EuclideanSpace ℝ (J × Fin N))).symm :=
      (WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearEquiv.continuous.measurable
    have hpair_k_meas (k : ℕ) : AEMeasurable
        (fun ω ↦ WithLp.toLp 2 (eI (fun (s : I) ↦ Y s.1 ω), eJ (Φ k (fun m t ↦ W m t ω)))) P :=
      hpair_toLp_meas.comp_aemeasurable (hYI_meas.prodMk (hΦk_meas k))
    have hpair_lim_meas : AEMeasurable
        (fun ω ↦ WithLp.toLp 2 (eI (fun (s : I) ↦ Y s.1 ω), eJ (fun (t : J) ↦ Z t.1 ω))) P :=
      hpair_toLp_meas.comp_aemeasurable (hYI_meas.prodMk hZJ_meas)
    have hcf_pair := (tendstoInDistribution_of_ae_tendsto hpair_k_meas hpair_lim_meas
      hpair_ae).tendsto_charFun ξ
    have hcf_rhs : Tendsto
        (fun k ↦ charFun (P.map (fun ω ↦ eI (fun (s : I) ↦ Y s.1 ω))) ξ.ofLp.1 *
          charFun (P.map (fun ω ↦ eJ (Φ k (fun m t ↦ W m t ω)))) ξ.ofLp.2) atTop
        (𝓝 (charFun (P.map (fun ω ↦ eI (fun (s : I) ↦ Y s.1 ω))) ξ.ofLp.1 *
          charFun (P.map (fun ω ↦ eJ (fun (t : J) ↦ Z t.1 ω))) ξ.ofLp.2)) := by
      refine tendsto_const_nhds.mul ?_
      refine (tendstoInDistribution_of_ae_tendsto hΦk_meas hZJ_meas ?_).tendsto_charFun ξ.ofLp.2
      filter_upwards [hZ_ae_lim] with ω hω
      exact (eJ.continuous.tendsto _).comp hω
    have hcf_eq (k : ℕ) :
        charFun (P.map (fun ω ↦ WithLp.toLp 2
          (eI (fun (s : I) ↦ Y s.1 ω), eJ (Φ k (fun m t ↦ W m t ω))))) ξ =
        charFun (P.map (fun ω ↦ eI (fun (s : I) ↦ Y s.1 ω))) ξ.ofLp.1 *
          charFun (P.map (fun ω ↦ eJ (Φ k (fun m t ↦ W m t ω)))) ξ.ofLp.2 :=
      (indepFun_iff_charFun_prod hYI_meas (hΦk_meas k)).mp (hind_k k) ξ
    simp_rw [hcf_eq] at hcf_pair
    exact tendsto_nhds_unique hcf_pair hcf_rhs
  exact hind_euclid.comp eI.symm.continuous.measurable eJ.symm.continuous.measurable

/-- **Theorem 3.3 (OU Process is Gaussian)**: under `hW : IsFilteredIndepPreBrownian ℱ W P`,
almost-surely continuous Brownian coordinates, a Gaussian initial vector `X₀`, and independence of
`X₀` from `W`, `ouExplicitProcess` is a Gaussian process. -/
theorem isGaussianProcess_ouExplicitProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    {X₀ : Ω → Fin N → ℝ}
    (hX₀_gauss : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) :
    IsGaussianProcess
      (ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀) P where
  hasGaussianLaw I := by
    have := hW.isProbabilityMeasure
    let hWc := fun m : Fin M ↦ hW.coord_isFilteredPreBrownianReal m
    have hX₀_meas : AEMeasurable X₀ P :=
      (WithLp.linearEquiv 2 ℝ
        (Fin N → ℝ)).toContinuousLinearEquiv.continuous.measurable.comp_aemeasurable
        hX₀_gauss.aemeasurable
    have hdet_gp := isGaussianProcess_ouDetPart (B := B) hX₀_gauss
    have hstoch_gp := isGaussianProcess_ouStochPart B S hW hW_cont
    have hind_proc := indepFun_ouDetPart_ouStochPart B S hW hW_cont hX₀_meas hind
    let projI : (ℝ≥0 → Fin N → ℝ) → (I → Fin N → ℝ) := fun γ t ↦ γ t.1
    have hprojI : Measurable projI := Measurable.of_eval fun t ↦ measurable_pi_apply t.1
    have hind_I : IndepFun (fun ω ↦ I.restrict (ouDetPart B X₀ · ω))
        (fun ω ↦ I.restrict (ouStochPart B S ℱ W P hWc · ω)) P :=
      hind_proc.comp hprojI hprojI
    have heq : (fun ω ↦ I.restrict (ouExplicitProcess B S ℱ W P hWc X₀ · ω)) =
        fun ω ↦ I.restrict (ouDetPart B X₀ · ω) + I.restrict (ouStochPart B S ℱ W P hWc · ω) := by
      ext ω t i; simp [ouExplicitProcess_apply]
    rw [heq]
    exact ProbabilityTheory.iIndepFun.hasGaussianLaw_fun_add
      (hdet_gp.hasGaussianLaw I) (hstoch_gp.hasGaussianLaw I) hind_I

/-- Specialization of Theorem 3.3 when `X₀ ~ multivariateGaussian 0 S₀`. -/
theorem isGaussianProcess_ouExplicitProcess_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ)
    {S₀ : Matrix (Fin N) (Fin N) ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ m : Fin M, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    {X₀ : Ω → Fin N → ℝ}
    (hX₀_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X₀ ω)) (multivariateGaussian 0 S₀) P)
    (hind : IndepFun X₀ (fun ω m t ↦ W m t ω) P) :
    IsGaussianProcess
      (ouExplicitProcess B S ℱ W P (fun m ↦ hW.coord_isFilteredPreBrownianReal m) X₀) P :=
  isGaussianProcess_ouExplicitProcess B S hW hW_cont hX₀_law.hasGaussianLaw hind

end Theorem33

end Papers.arxiv_2409_12102

end
end
