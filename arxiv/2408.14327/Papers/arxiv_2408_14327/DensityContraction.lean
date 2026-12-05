module

public import Papers.arxiv_2408_14327.Defs
public import Papers.arxiv_2408_14327.Trees
public import Papers.arxiv_2408_14327.ModelMoments
public import Papers.arxiv_2408_14327.TopicHierarchies
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Statistics.Bayesian.FiniteContraction
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Dirichlet.Moments

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunrit Chakraborty, Rayleigh Lei, XuanLong
   Nguyen, "Learning Topic Hierarchies by Tree-Directed Latent Variable Models",
   arXiv:2408.14327v1, https://arxiv.org/abs/2408.14327v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# KL Divergence Upper Bounds and Corollary 1 Repairs

Formalizes Section 5.1 (`body.tex:409-437`) and Appendix B.3 (`appendix.tex:215-256`) of
`arXiv:2408.14327`:
1. Identical-`β` and permuted-`β` `W₁` Wasserstein coupling bounds for `componentMixingMeasure`.
2. **Lemma 5.1 (`klDiv_modelDocMeasure_le_wasserstein`)**: relative entropy upper bound for
   `modelDocMeasure` in terms of `W₁` distances between component mixing measures and leaf-weight
   differences (using `ConvexOn.map_sum_le`, `ConvexOn.map_integral_le`, and
   `TauCeti.mul_log_sub_mul_log_sub_le_sq_div` with exact constant `1 / c₀`).
3. **Corollary 1**: two counterexamples (`exists_cor1_fixed_delta_only_false` showing `C`
   must depend on minimum topic separation `r₁ > 0`, and `exists_cor1_missing_assumpA1_false`
   showing `AssumpA1` is required) and the sharp repair
   (`klDiv_modelDocMeasure_le_augTreeHausdorff`) under `T.HasUniformDepth J`, `AssumpA1`,
   `HasNonObtuseCorner δ`, and `MinTopicSep _ r₁`.

## Source correspondence
- `body.tex`: Section 5.1 (`lemma: kl_upper_W`, `def: non-obtuse corner`,
  `corollary: kl upper dH+`).
- `appendix.tex`: Section B.3 (Proofs of Lemma 5.1 and Corollary 1).

## Source notes
- `body.tex:431-437` (Corollary 1): omits `AssumpA1` (`exists_cor1_missing_assumpA1_false`),
  uniform path depth, and dependence of `C` on minimum topic separation `r₁ > 0`
  (`exists_cor1_fixed_delta_only_false`). Repaired sharply in
  `klDiv_modelDocMeasure_le_augTreeHausdorff`.
-/

public section

namespace Papers.arxiv_2408_14327

open MeasureTheory ProbabilityTheory Convexity TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Wasserstein Couplings of Component Mixing Measures -/

section ComponentCoupling

private noncomputable def permEuclidean {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (τ : ι ≃ ι') : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun β ↦ (EuclideanSpace.equiv ι' ℝ).symm (fun j ↦ β (τ.symm j))
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }

private lemma permEuclidean_apply {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (τ : ι ≃ ι') (β : EuclideanSpace ℝ ι) (j : ι') : permEuclidean τ β j = β (τ.symm j) := rfl

private lemma map_permEuclidean_dirichletMeasure {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [Nonempty ι] (τ : ι ≃ ι') {α₀ : ℝ} (hα₀ : 0 < α₀) :
    (dirichletMeasure (fun _ : ι ↦ α₀)).map (permEuclidean τ) =
      dirichletMeasure (fun _ : ι' ↦ α₀) := by
  have hne' : Nonempty ι' := ⟨τ (Classical.arbitrary ι)⟩
  have hprob : ∀ _ : ι, IsProbabilityMeasure (gammaMeasure α₀ 1) :=
    fun _ ↦ isProbabilityMeasure_gammaMeasure hα₀ one_pos
  rw [dirichletMeasure_of_pos (fun _ ↦ hα₀), dirichletMeasure_of_pos (fun _ ↦ hα₀),
    Measure.map_map (permEuclidean τ).continuous.measurable measurable_dirichletNormalize]
  have hcomm : permEuclidean τ ∘ dirichletNormalize =
      dirichletNormalize ∘ MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ := by
    ext x j; obtain ⟨k, rfl⟩ := τ.surjective j
    simp only [Function.comp_apply, permEuclidean_apply, dirichletNormalize_apply,
      τ.symm_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]; congr 1
    calc ∑ i : ι, x i = ∑ i : ι, MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ x (τ i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [MeasurableEquiv.piCongrLeft_apply_apply]
      _ = ∑ j' : ι', MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ x j' :=
          Equiv.sum_comp τ (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ x)
  have hmp := measurePreserving_piCongrLeft (fun _ : ι' ↦ gammaMeasure α₀ 1) τ
  rw [hcomm, ← Measure.map_map measurable_dirichletNormalize
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ).measurable, hmp.map_eq]

private lemma wassersteinEDist_componentMixingMeasure_le_of_perm {K V : ℕ} (T : DRT (Fin K))
    (ρ ρ' : TopicMap K V) (l l' : T.Leaf) (α ε : ℝ)
    (τ : Fin (T.pathLength l.1) ≃ Fin (T.pathLength l'.1))
    (hdist : ∀ j : Fin (T.pathLength l.1),
      ‖ρ (T.pathVertex l.1 j) - ρ' (T.pathVertex l'.1 (τ j))‖ ≤ ε) :
    wassersteinEDist 1 (componentMixingMeasure T ρ l α)
      (componentMixingMeasure T ρ' l' α) ≤ ENNReal.ofReal ε := by
  by_cases hα : 0 < α
  · have hne : Nonempty (Fin (T.pathLength l.1)) := Fin.pos_iff_nonempty.mp (T.pathLength_pos l.1)
    let μ := dirichletMeasure (fun _ : Fin (T.pathLength l.1) ↦ α)
    have hprobμ : IsProbabilityMeasure μ := isProbabilityMeasure_dirichletMeasure fun _ ↦ hα
    let f₁ := componentLinearMap T ρ l
    let f₂ := (componentLinearMap T ρ' l').comp (permEuclidean τ)
    let g : EuclideanSpace ℝ (Fin (T.pathLength l.1)) →
        EuclideanSpace ℝ (Fin V) × EuclideanSpace ℝ (Fin V) := fun β ↦ (f₁ β, f₂ β)
    let π := μ.map g; have hcont : Continuous g := f₁.continuous.prodMk f₂.continuous
    have hcoup : IsCoupling π (componentMixingMeasure T ρ l α)
        (componentMixingMeasure T ρ' l' α) := ⟨by
      rw [Measure.fst, Measure.map_map measurable_fst hcont.measurable, componentMixingMeasure_def]
      rfl, by
      rw [Measure.snd, Measure.map_map measurable_snd hcont.measurable,
        show Prod.snd ∘ g = componentLinearMap T ρ' l' ∘ permEuclidean τ from rfl,
        ← Measure.map_map (componentLinearMap T ρ' l').continuous.measurable
          (permEuclidean τ).continuous.measurable,
        map_permEuclidean_dirichletMeasure τ hα, componentMixingMeasure_def]⟩
    refine (wassersteinEDist_le hcoup 1).trans ?_
    have hed : Measurable fun z : EuclideanSpace ℝ (Fin V) × EuclideanSpace ℝ (Fin V) ↦
        ‖edist z.1 z.2‖ₑ := (continuous_fst.edist continuous_snd).measurable.eNorm
    rw [eLpNorm_one_eq_lintegral_eNorm
      (continuous_fst.edist continuous_snd).measurable.aestronglyMeasurable,
      lintegral_map hed hcont.measurable]
    calc ∫⁻ β, ‖edist (g β).1 (g β).2‖ₑ ∂μ
        = ∫⁻ β, edist (f₁ β) (f₂ β) ∂μ := lintegral_congr fun β ↦ by simp [g, eDist_eq_eNorm_sub]
      _ ≤ ∫⁻ _, ENNReal.ofReal ε ∂μ := lintegral_mono_ae (by
          filter_upwards [ae_mem_stdSimplex_dirichletMeasure
            (a := fun _ : Fin (T.pathLength l.1) ↦ α)] with β ⟨p, hp⟩
          have hβ_eq : ∀ j, β j = p.weights j := fun j ↦ (congrFun hp j).symm
          have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ (hβ_eq j) ▸ p.weights_nonneg j
          have hβ_sum : ∑ j, β j = 1 := by simp_rw [hβ_eq]; exact p.total_of_fintype
          have hdiff : f₁ β - f₂ β = ∑ j : Fin (T.pathLength l.1),
              β j • (ρ (T.pathVertex l.1 j) - ρ' (T.pathVertex l'.1 (τ j))) := by
            simp only [f₁, f₂, ContinuousLinearMap.coe_comp, Function.comp_apply,
              componentLinearMap_apply]
            have hsum_τ : ∑ k : Fin (T.pathLength l'.1),
                permEuclidean τ β k • ρ' (T.pathVertex l'.1 k) =
                ∑ j : Fin (T.pathLength l.1), β j • ρ' (T.pathVertex l'.1 (τ j)) := by
              rw [← Equiv.sum_comp τ]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [permEuclidean_apply, τ.symm_apply_apply]
            rw [hsum_τ, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
          have hnorm : ‖f₁ β - f₂ β‖ ≤ ε := by
            calc ‖f₁ β - f₂ β‖ = ‖∑ j : Fin (T.pathLength l.1),
                    β j • (ρ (T.pathVertex l.1 j) - ρ' (T.pathVertex l'.1 (τ j)))‖ :=
                  congrArg norm hdiff
              _ ≤ ∑ j : Fin (T.pathLength l.1),
                    ‖β j • (ρ (T.pathVertex l.1 j) - ρ' (T.pathVertex l'.1 (τ j)))‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ j : Fin (T.pathLength l.1), β j * ε := Finset.sum_le_sum fun j _ ↦ by
                  rw [norm_smul, Real.norm_of_nonneg (hβ_nn j)]
                  exact mul_le_mul_of_nonneg_left (hdist j) (hβ_nn j)
              _ = ε := by rw [← Finset.sum_mul, hβ_sum, one_mul]
          rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal hnorm)
      _ = ENNReal.ofReal ε := by simp
  · have hzero (ρ₀ : TopicMap K V) (l₀ : T.Leaf) : componentMixingMeasure T ρ₀ l₀ α = 0 := by
      rw [componentMixingMeasure_def, dirichletMeasure_eq_zero_of_invalid, Measure.map_zero]
      exact fun h ↦ hα (h.2 ⟨0, T.pathLength_pos l₀.1⟩)
    rw [hzero ρ l, hzero ρ' l', wassersteinEDist_self]; exact bot_le

/-- Identical-`β` Wasserstein coupling bound for `componentMixingMeasure`: if `‖ρ u - ρ' u‖ ≤ ε`
for all `u ∈ T.pathVertexList l.1`, then
`W₁(componentMixingMeasure T ρ l α, componentMixingMeasure T ρ' l α) ≤ ENNReal.ofReal ε`. -/
theorem wassersteinEDist_componentMixingMeasure_le {K V : ℕ} (T : DRT (Fin K))
    (ρ ρ' : TopicMap K V) (l : T.Leaf) (α ε : ℝ)
    (hdist : ∀ u ∈ T.pathVertexList l.1, ‖ρ u - ρ' u‖ ≤ ε) :
    wassersteinEDist 1 (componentMixingMeasure T ρ l α)
      (componentMixingMeasure T ρ' l α) ≤ ENNReal.ofReal ε :=
  wassersteinEDist_componentMixingMeasure_le_of_perm T ρ ρ' l l α ε (Equiv.refl _) fun j ↦
    hdist _ (T.pathVertex_mem l.1 j)

/-- Supremum form of the identical-`β` Wasserstein coupling bound for `componentMixingMeasure`. -/
theorem wassersteinEDist_componentMixingMeasure_le_iSup {K V : ℕ} (T : DRT (Fin K))
    (ρ ρ' : TopicMap K V) (l : T.Leaf) (α : ℝ) :
    wassersteinEDist 1 (componentMixingMeasure T ρ l α)
      (componentMixingMeasure T ρ' l α) ≤ ENNReal.ofReal (⨆ u : Fin K, ‖ρ u - ρ' u‖) :=
  wassersteinEDist_componentMixingMeasure_le T ρ ρ' l α _ fun u _ ↦
    le_ciSup (f := fun u : Fin K ↦ ‖ρ u - ρ' u‖) (Set.finite_range _).bddAbove u

end ComponentCoupling

/-! ### 2. Lemma 5.1: KL Divergence Bound via `W₁` -/

section Lemma51

private lemma assumpC1_componentPolytope {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V} {c₀ : ℝ}
    (hC1 : AssumpC1 c₀ ρ) (l : T.Leaf) {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ componentPolytope T ρ l) (v : Fin V) : c₀ ≤ η v := by
  rw [componentPolytope_def, mem_convexHull_iff_exists_fintype] at hη
  obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz, rfl⟩ := hη
  have hzv : ∀ i, c₀ ≤ (z i) v := fun i ↦ by
    obtain ⟨u, _, hu_eq⟩ := (mem_componentVertices_iff _ _ _).mp (hz i)
    rw [← hu_eq]; exact assumpC1_iff.mp hC1 u v
  calc c₀ = ∑ i : ι, w i * c₀ := by rw [← Finset.sum_mul, hw_sum, one_mul]
    _ ≤ ∑ i : ι, w i * (z i) v :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hzv i) (hw_nn i)
    _ = (∑ i : ι, w i • z i) v := by
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma docLikelihood_ge_pow_of_assumpC1 {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V}
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hC1 : AssumpC1 c₀ ρ) (l : T.Leaf)
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ componentPolytope T ρ l) (n : ℕ)
    (x : Fin n → Fin V) : c₀ ^ n ≤ docLikelihood n η x := by
  rw [docLikelihood_def]
  calc c₀ ^ n = ∏ _ : Fin n, c₀ := by simp
    _ ≤ ∏ j : Fin n, η (x j) := Finset.prod_le_prod₀ (fun _ _ ↦ hc₀.le)
        fun j _ ↦ assumpC1_componentPolytope hC1 l hη (x j)

private lemma continuous_docLikelihood {V : ℕ} (n : ℕ) (x : Fin n → Fin V) :
    Continuous fun η : EuclideanSpace ℝ (Fin V) ↦ docLikelihood n η x := by
  simp only [docLikelihood_def]
  exact continuous_finsetProd _ fun j _ ↦ (EuclideanSpace.proj (x j)).continuous

private lemma integrable_docLikelihood_comp {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) (α : ℝ) (n : ℕ) (x : Fin n → Fin V) :
    Integrable (fun η ↦ docLikelihood n η x) (componentMixingMeasure T ρ l α) := by
  have _ := isFiniteMeasure_componentMixingMeasure T ρ l α
  refine Integrable.of_bound (continuous_docLikelihood n x).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_componentPolytope_componentMixingMeasure T ρ l α] with η hη
  have hs := componentPolytope_subset_simplex T ρ l hη
  rw [Real.norm_of_nonneg (docLikelihood_nonneg n hs x)]; exact docLikelihood_le_one n hs x

/-- Under `(C1)` on `ρ` and positive `α`, `componentDocPMF n T ρ l α x ≥ c₀ ^ n`. -/
theorem componentDocPMF_ge_pow_of_assumpC1 {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V}
    {c₀ α : ℝ} (hc₀ : 0 < c₀) (hC1 : AssumpC1 c₀ ρ) (hα : 0 < α) (l : T.Leaf) (n : ℕ)
    (x : Fin n → Fin V) : c₀ ^ n ≤ componentDocPMF n T ρ l α x := by
  have _ := isProbabilityMeasure_componentMixingMeasure T ρ l hα
  rw [componentDocPMF_def]
  calc c₀ ^ n = ∫ _, c₀ ^ n ∂(componentMixingMeasure T ρ l α) := by simp
    _ ≤ ∫ η, docLikelihood n η x ∂(componentMixingMeasure T ρ l α) :=
        integral_mono_ae (integrable_const _) (integrable_docLikelihood_comp T ρ l α n x)
          ((ae_mem_componentPolytope_componentMixingMeasure T ρ l α).mono fun η hη ↦
            docLikelihood_ge_pow_of_assumpC1 hc₀ hC1 l hη n x)

/-- Non-negativity of `componentDocPMF`. -/
theorem componentDocPMF_nonneg {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) (α : ℝ) (n : ℕ) (x : Fin n → Fin V) : 0 ≤ componentDocPMF n T ρ l α x := by
  rw [componentDocPMF_def]
  exact integral_nonneg_of_ae ((ae_mem_componentPolytope_componentMixingMeasure T ρ l α).mono
    fun η hη ↦ docLikelihood_nonneg n (componentPolytope_subset_simplex T ρ l hη) x)

private lemma sum_componentDocPMF_eq_one {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∑ x : Fin n → Fin V, componentDocPMF n T ρ l α x = 1 := by
  have _ := isProbabilityMeasure_componentMixingMeasure T ρ l hα
  simp_rw [componentDocPMF_def]
  rw [← integral_finsetSum _ fun x _ ↦ integrable_docLikelihood_comp T ρ l α n x,
    integral_congr_ae ((ae_mem_componentPolytope_componentMixingMeasure T ρ l α).mono fun η hη ↦
      sum_docLikelihood_eq_one n (componentPolytope_subset_simplex T ρ l hη))]
  simp

private lemma simplex_kl_le_norm_div {V : ℕ} {η₁ η₂ : EuclideanSpace ℝ (Fin V)} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (h₁ : η₁ ∈ Metric.euclideanStdSimplex V)
    (h₂ : η₂ ∈ Metric.euclideanStdSimplex V) (hc : ∀ v : Fin V, c₀ ≤ η₂ v) :
    ∑ v : Fin V, η₁ v * Real.log (η₁ v / η₂ v) ≤ ‖η₁ - η₂‖ / c₀ := by
  rw [Metric.mem_euclideanStdSimplex_iff] at h₁ h₂
  by_cases hnorm : ‖η₁ - η₂‖ ≤ 1
  · have hpt (v : Fin V) :
        η₁ v * Real.log (η₁ v / η₂ v) - (η₁ v - η₂ v) ≤ (η₁ v - η₂ v) ^ 2 / c₀ := by
      have hη₂v : 0 < η₂ v := lt_of_lt_of_le hc₀ (hc v)
      have hgap := TauCeti.mul_log_sub_mul_log_sub_le_sq_div hη₂v (h₁.1 v)
      have hlhs : η₁ v * Real.log (η₁ v / η₂ v) - (η₁ v - η₂ v) =
          η₁ v * Real.log (η₁ v) - η₂ v * Real.log (η₂ v) -
            (η₁ v - η₂ v) * (Real.log (η₂ v) + 1) := by
        rcases (h₁.1 v).eq_or_lt with h0 | hpos
        · simp [← h0]; ring
        · rw [Real.log_div hpos.ne' hη₂v.ne']; ring
      linarith [div_le_div_of_nonneg_left (sq_nonneg (η₁ v - η₂ v)) hc₀ (hc v)]
    have hsub : ∑ v : Fin V, (η₁ v - η₂ v) = 0 := by
      rw [Finset.sum_sub_distrib, h₁.2, h₂.2, sub_self]
    have hsum : ∑ v : Fin V, η₁ v * Real.log (η₁ v / η₂ v) ≤
        (∑ v : Fin V, (η₁ v - η₂ v) ^ 2) / c₀ := by
      rw [Finset.sum_div, ← sub_zero (∑ v, η₁ v * Real.log (η₁ v / η₂ v)), ← hsub,
        ← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun v _ ↦ hpt v
    have hsq : ∑ v : Fin V, (η₁ v - η₂ v) ^ 2 = ‖η₁ - η₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    exact (hsq ▸ hsum).trans
      (div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (η₁ - η₂)]) hc₀.le)
  · push Not at hnorm
    have hpt (v : Fin V) : η₁ v * Real.log (η₁ v / η₂ v) ≤ η₁ v * Real.log (1 / c₀) := by
      rcases (h₁.1 v).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hη₁_le : η₁ v ≤ 1 :=
          (Finset.single_le_sum (fun u _ ↦ h₁.1 u) (Finset.mem_univ v)).trans_eq h₁.2
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hpos (lt_of_lt_of_le hc₀ (hc v)))
          (div_le_div₀ zero_le_one hη₁_le hc₀ (hc v))) (h₁.1 v)
    calc ∑ v : Fin V, η₁ v * Real.log (η₁ v / η₂ v)
        ≤ ∑ v : Fin V, η₁ v * Real.log (1 / c₀) := Finset.sum_le_sum fun v _ ↦ hpt v
      _ = Real.log (1 / c₀) := by rw [← Finset.sum_mul, h₁.2, one_mul]
      _ ≤ 1 / c₀ - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hc₀)
      _ ≤ ‖η₁ - η₂‖ / c₀ := by linarith [div_le_div_of_nonneg_right hnorm.le hc₀.le]

private lemma sum_docLikelihood_mul_log_div_le {V : ℕ} {η₁ η₂ : EuclideanSpace ℝ (Fin V)} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (h₁ : η₁ ∈ Metric.euclideanStdSimplex V)
    (h₂ : η₂ ∈ Metric.euclideanStdSimplex V) (hc : ∀ v : Fin V, c₀ ≤ η₂ v) (n : ℕ) :
    ∑ x : Fin n → Fin V, docLikelihood n η₁ x *
        Real.log (docLikelihood n η₁ x / docLikelihood n η₂ x) ≤ (n : ℝ) * (‖η₁ - η₂‖ / c₀) := by
  have h₁' := Metric.mem_euclideanStdSimplex_iff.mp h₁
  have hη₂_pos : ∀ v : Fin V, 0 < η₂ v := fun v ↦ lt_of_lt_of_le hc₀ (hc v)
  have hpt (x : Fin n → Fin V) :
      docLikelihood n η₁ x * Real.log (docLikelihood n η₁ x / docLikelihood n η₂ x) =
        ∑ j : Fin n, docLikelihood n η₁ x * Real.log (η₁ (x j) / η₂ (x j)) := by
    simp only [docLikelihood_def]
    by_cases hzero : ∃ j₀ : Fin n, η₁ (x j₀) = 0
    · obtain ⟨j₀, hj₀⟩ := hzero
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀, zero_div, Real.log_zero, zero_mul]
      exact (Finset.sum_eq_zero fun _ _ ↦ zero_mul _).symm
    · push Not at hzero
      have hpos (j : Fin n) : 0 < η₁ (x j) / η₂ (x j) :=
        div_pos (lt_of_le_of_ne (h₁'.1 _) (Ne.symm (hzero j))) (hη₂_pos (x j))
      rw [← Finset.prod_div_distrib, Real.log_prod fun j _ ↦ (hpos j).ne', Finset.mul_sum]
  simp_rw [hpt]; rw [Finset.sum_comm]
  cases n with
  | zero => simp
  | succ m =>
    have hcoord (j : Fin (m + 1)) :
        ∑ x : Fin (m + 1) → Fin V, docLikelihood (m + 1) η₁ x * Real.log (η₁ (x j) / η₂ (x j)) =
          ∑ v : Fin V, η₁ v * Real.log (η₁ v / η₂ v) := by
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin V) j).symm.toEquiv
      rw [← Equiv.sum_comp e]
      have hsplit (p : Fin V × (Fin m → Fin V)) :
          docLikelihood (m + 1) η₁ (e p) * Real.log (η₁ ((e p) j) / η₂ ((e p) j)) =
            (η₁ p.1 * Real.log (η₁ p.1 / η₂ p.1)) * (∏ k : Fin m, η₁ (p.2 k)) := by
        let x' : Fin (m + 1) → Fin V := Fin.insertNth j p.1 p.2
        change docLikelihood (m + 1) η₁ x' * Real.log (η₁ (x' j) / η₂ (x' j)) = _
        rw [docLikelihood_def, show x' j = p.1 by simp [x']]
        change (∏ k, (fun k ↦ η₁ (x' k)) k) * Real.log (η₁ p.1 / η₂ p.1) = _
        rw [Fin.prod_univ_succAbove (fun k ↦ η₁ (x' k)) j]
        simp only [x', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring
      simp_rw [hsplit]; rw [Fintype.sum_prod_type]; dsimp only
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      rw [show (∑ y : Fin m → Fin V, ∏ k : Fin m, η₁ (y k)) = 1 by
        rw [← Fintype.sum_pow (fun v : Fin V ↦ η₁ v) m, h₁'.2, one_pow], mul_one]
    simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (simplex_kl_le_norm_div hc₀ h₁ h₂ hc) (Nat.cast_nonneg _)

private lemma abs_mul_log_le_of_nonneg_le {u M : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) (hM : 1 ≤ M) :
    |u * Real.log u| ≤ max 1 (M * Real.log M) := by
  rcases hu0.eq_or_lt with rfl | hupos
  · simp
  · rcases le_total u 1 with hu1 | h1u
    · have hlog_le := Real.log_le_sub_one_of_pos (one_div_pos.mpr hupos)
      have hbound : -(u * Real.log u) ≤ 1 := by
        rw [show -(u * Real.log u) = u * Real.log (1 / u) by rw [one_div, Real.log_inv]; ring]
        have hm := mul_le_mul_of_nonneg_left hlog_le hu0
        rw [mul_sub, mul_one_div_cancel hupos.ne', mul_one] at hm; linarith
      exact (abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu0
        (Real.log_nonpos hu0 hu1))).symm ▸ hbound.trans (le_max_left _ _)
    · rw [abs_of_nonneg (mul_nonneg hu0 (Real.log_nonneg h1u))]
      exact (mul_le_mul huM (Real.log_le_log hupos huM) (Real.log_nonneg h1u)
        (by linarith)).trans (le_max_right _ _)

private lemma ae_mem_preimage_fst_of_isCoupling {X : Type*} [MeasurableSpace X]
    {π : Measure (X × X)} {μ ν : Measure X} (hπ : IsCoupling π μ ν) {s : Set X}
    (hs : MeasurableSet s) (hμ : ∀ᵐ x ∂μ, x ∈ s) : ∀ᵐ z ∂π, z.1 ∈ s := by
  rw [ae_iff] at hμ ⊢; change π (Prod.fst ⁻¹' sᶜ) = 0
  rw [← Measure.map_apply measurable_fst hs.compl]; change π.fst sᶜ = 0; rwa [hπ.fst_eq]

private lemma ae_mem_preimage_snd_of_isCoupling {X : Type*} [MeasurableSpace X]
    {π : Measure (X × X)} {μ ν : Measure X} (hπ : IsCoupling π μ ν) {s : Set X}
    (hs : MeasurableSet s) (hν : ∀ᵐ y ∂ν, y ∈ s) : ∀ᵐ z ∂π, z.2 ∈ s := by
  rw [ae_iff] at hν ⊢; change π (Prod.snd ⁻¹' sᶜ) = 0
  rw [← Measure.map_apply measurable_snd hs.compl]; change π.snd sᶜ = 0; rwa [hπ.snd_eq]

private lemma componentDocPMF_kl_le_wasserstein {K V : ℕ} (T : DRT (Fin K))
    {ρ ρ' : TopicMap K V} {c₀ α α' : ℝ} (hc₀ : 0 < c₀) (hC1' : AssumpC1 c₀ ρ')
    (hα : 0 < α) (hα' : 0 < α') (l l' : T.Leaf) (n : ℕ) :
    ∑ x : Fin n → Fin V, componentDocPMF n T ρ l α x *
        Real.log (componentDocPMF n T ρ l α x / componentDocPMF n T ρ' l' α' x) ≤
      ((n : ℝ) / c₀) * (wassersteinEDist 1 (componentMixingMeasure T ρ l α)
        (componentMixingMeasure T ρ' l' α')).toReal := by
  let G := componentMixingMeasure T ρ l α; let G' := componentMixingMeasure T ρ' l' α'
  have _ := isProbabilityMeasure_componentMixingMeasure T ρ l hα
  have _ := isProbabilityMeasure_componentMixingMeasure T ρ' l' hα'
  obtain ⟨γ, hγ, hγ_val⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top G G' ⟨_, isCoupling_prod G G'⟩
  have hprobγ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hae_poly : ∀ᵐ z ∂γ, z.1 ∈ componentPolytope T ρ l ∧ z.2 ∈ componentPolytope T ρ' l' :=
    (ae_mem_preimage_fst_of_isCoupling hγ (isCompact_componentPolytope T ρ l).measurableSet
      (ae_mem_componentPolytope_componentMixingMeasure T ρ l α)).and
      (ae_mem_preimage_snd_of_isCoupling hγ (isCompact_componentPolytope T ρ' l').measurableSet
        (ae_mem_componentPolytope_componentMixingMeasure T ρ' l' α'))
  have hae_simp : ∀ᵐ z ∂γ, z.1 ∈ Metric.euclideanStdSimplex V ∧
      z.2 ∈ Metric.euclideanStdSimplex V := hae_poly.mono fun _ hz ↦
    ⟨componentPolytope_subset_simplex T ρ l hz.1, componentPolytope_subset_simplex T ρ' l' hz.2⟩
  have hae_c₀ : ∀ᵐ z ∂γ, ∀ v : Fin V, c₀ ≤ z.2 v :=
    hae_poly.mono fun _ hz v ↦ assumpC1_componentPolytope hC1' l' hz.2 v
  have hc₀_pow_pos : 0 < c₀ ^ n := pow_pos hc₀ n
  let M : ℝ := max 1 (1 / c₀ ^ n); let Cbd : ℝ := max 1 (M * Real.log M)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hmeas_lik (x : Fin n → Fin V) :
      Measurable fun η : EuclideanSpace ℝ (Fin V) ↦ docLikelihood n η x :=
    (continuous_docLikelihood n x).measurable
  have hint2 (x : Fin n → Fin V) : Integrable (fun z ↦ docLikelihood n z.2 x) γ :=
    Integrable.of_bound ((continuous_docLikelihood n x).comp continuous_snd).aestronglyMeasurable 1
      (hae_simp.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (docLikelihood_nonneg n hz.2 x)]
        exact docLikelihood_le_one n hz.2 x)
  have hPx_eq (x) : componentDocPMF n T ρ l α x = ∫ z, docLikelihood n z.1 x ∂γ := by
    rw [componentDocPMF_def]; change ∫ η, docLikelihood n η x ∂G = _
    rw [← hγ.fst_eq, Measure.fst,
      integral_map measurable_fst.aemeasurable (continuous_docLikelihood n x).aestronglyMeasurable]
  have hQx_eq (x) : componentDocPMF n T ρ' l' α' x = ∫ z, docLikelihood n z.2 x ∂γ := by
    rw [componentDocPMF_def]; change ∫ η, docLikelihood n η x ∂G' = _
    rw [← hγ.snd_eq, Measure.snd,
      integral_map measurable_snd.aemeasurable (continuous_docLikelihood n x).aestronglyMeasurable]
  have hratio (x : Fin n → Fin V) : ∀ᵐ z ∂γ,
      0 ≤ docLikelihood n z.1 x / docLikelihood n z.2 x ∧
      docLikelihood n z.1 x / docLikelihood n z.2 x ≤ M ∧ 0 < docLikelihood n z.2 x ∧
      |docLikelihood n z.1 x * Real.log (docLikelihood n z.1 x / docLikelihood n z.2 x)| ≤ Cbd :=
    hae_poly.and hae_simp |>.mono fun z ⟨⟨_, hz2p⟩, hz1s, hz2s⟩ ↦ by
      have ha0 := docLikelihood_nonneg n hz1s x
      have hbc := docLikelihood_ge_pow_of_assumpC1 hc₀ hC1' l' hz2p n x
      have hbpos : 0 < docLikelihood n z.2 x := lt_of_lt_of_le hc₀_pow_pos hbc
      have hq_le : docLikelihood n z.1 x / docLikelihood n z.2 x ≤ M :=
        (div_le_div₀ zero_le_one (docLikelihood_le_one n hz1s x) hc₀_pow_pos hbc).trans
          (le_max_right _ _)
      refine ⟨div_nonneg ha0 hbpos.le, hq_le, hbpos, ?_⟩
      rw [show docLikelihood n z.1 x * Real.log (docLikelihood n z.1 x / docLikelihood n z.2 x) =
          docLikelihood n z.2 x * ((docLikelihood n z.1 x / docLikelihood n z.2 x) *
            Real.log (docLikelihood n z.1 x / docLikelihood n z.2 x)) by field_simp [hbpos.ne'],
        abs_mul, abs_of_nonneg hbpos.le]
      exact (mul_le_mul (docLikelihood_le_one n hz2s x) (abs_mul_log_le_of_nonneg_le
        (div_nonneg ha0 hbpos.le) hq_le hM1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hint_kl (x : Fin n → Fin V) : Integrable (fun z ↦ docLikelihood n z.1 x *
      Real.log (docLikelihood n z.1 x / docLikelihood n z.2 x)) γ :=
    Integrable.of_bound (((hmeas_lik x).comp measurable_fst).mul (Real.measurable_log.comp
      (((hmeas_lik x).comp measurable_fst).div ((hmeas_lik x).comp
        measurable_snd)))).aestronglyMeasurable Cbd ((hratio x).mono fun _ h ↦ h.2.2.2)
  have hjensen (x : Fin n → Fin V) : componentDocPMF n T ρ l α x *
      Real.log (componentDocPMF n T ρ l α x / componentDocPMF n T ρ' l' α' x) ≤
      ∫ z, docLikelihood n z.1 x * Real.log (docLikelihood n z.1 x / docLikelihood n z.2 x) ∂γ := by
    let Qx := componentDocPMF n T ρ' l' α' x
    have hQx_pos : 0 < Qx :=
      lt_of_lt_of_le hc₀_pow_pos (componentDocPMF_ge_pow_of_assumpC1 hc₀ hC1' hα' l' n x)
    let w : EuclideanSpace ℝ (Fin V) × EuclideanSpace ℝ (Fin V) → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal (docLikelihood n z.2 x / Qx)
    have hw_meas : Measurable w :=
      ENNReal.measurable_ofReal.comp (((hmeas_lik x).comp measurable_snd).div_const Qx)
    let ν := γ.withDensity w
    have hprobν : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal ((hint2 x).div_const Qx)
          (hae_simp.mono fun z hz ↦ div_nonneg (docLikelihood_nonneg n hz.2 x) hQx_pos.le),
        integral_div, ← hQx_eq x, div_self hQx_pos.ne', ENNReal.ofReal_one]⟩
    have hν_ac : ν ≪ γ := withDensity_absolutelyContinuous γ w
    let f : EuclideanSpace ℝ (Fin V) × EuclideanSpace ℝ (Fin V) → ℝ :=
      fun z ↦ docLikelihood n z.1 x / docLikelihood n z.2 x
    have hf_meas : Measurable f :=
      ((hmeas_lik x).comp measurable_fst).div ((hmeas_lik x).comp measurable_snd)
    have hconv := Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn
      isClosed_Ici (hν_ac.ae_le ((hratio x).mono fun _ h ↦ h.1))
      (Integrable.of_bound hf_meas.aestronglyMeasurable M (hν_ac.ae_le ((hratio x).mono fun _ h ↦
        by rw [Real.norm_of_nonneg h.1]; exact h.2.1)))
      (Integrable.of_bound (hf_meas.mul (Real.measurable_log.comp hf_meas)).aestronglyMeasurable
        Cbd (hν_ac.ae_le ((hratio x).mono fun _ h ↦ by
          rw [Real.norm_eq_abs]; exact abs_mul_log_le_of_nonneg_le h.1 h.2.1 hM1)))
    have hae_f : ∀ᵐ z ∂γ, (w z).toReal • f z = docLikelihood n z.1 x / Qx :=
      (hratio x).mono fun z ⟨_, _, hbpos, _⟩ ↦ by
        simp only [w, f, smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hbpos.le hQx_pos.le)]
        field_simp [hbpos.ne', hQx_pos.ne']
    have hae_gf : ∀ᵐ z ∂γ, (w z).toReal • (f z * Real.log (f z)) =
        (docLikelihood n z.1 x * Real.log (docLikelihood n z.1 x / docLikelihood n z.2 x)) / Qx :=
      (hratio x).mono fun z ⟨_, _, hbpos, _⟩ ↦ by
        simp only [w, f, smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hbpos.le hQx_pos.le)]
        field_simp [hbpos.ne', hQx_pos.ne']
    have hf_eq : ∫ z, f z ∂ν = componentDocPMF n T ρ l α x / Qx := by
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        integral_congr_ae hae_f, integral_div, ← hPx_eq x]
    have hgf_eq : ∫ z, f z * Real.log (f z) ∂ν = (∫ z, docLikelihood n z.1 x *
        Real.log (docLikelihood n z.1 x / docLikelihood n z.2 x) ∂γ) / Qx := by
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        integral_congr_ae hae_gf, integral_div]
    change (∫ z, f z ∂ν) * Real.log (∫ z, f z ∂ν) ≤ ∫ z, f z * Real.log (f z) ∂ν at hconv
    rw [hf_eq, hgf_eq] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hQx_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hQx_pos.ne', mul_div_cancel₀ _ hQx_pos.ne'] at hmul
  have hint_norm : Integrable (fun z : EuclideanSpace ℝ (Fin V) × EuclideanSpace ℝ (Fin V) ↦
      ‖z.1 - z.2‖) γ :=
    Integrable.of_bound (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable 2
      (hae_simp.mono fun z ⟨hz1, hz2⟩ ↦ by
        have hbd : ∀ η ∈ Metric.euclideanStdSimplex V, ‖η‖ ≤ 1 := fun η hη ↦
          (Metric.norm_le_sum_abs η).trans_eq (by
            have hm := Metric.mem_euclideanStdSimplex_iff.mp hη
            simp_rw [fun v ↦ abs_of_nonneg (hm.1 v)]; exact hm.2)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le z.1 z.2).trans (by linarith [hbd z.1 hz1, hbd z.2 hz2]))
  have hW_eq : ∫ z, ‖z.1 - z.2‖ ∂γ = (wassersteinEDist 1 G G').toReal := by
    have hof : ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ∂γ) = wassersteinEDist 1 G G' := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_norm (Filter.Eventually.of_forall fun _ ↦
          norm_nonneg _), ← hγ_val, eLpNorm_one_eq_lintegral_eNorm
          (continuous_fst.edist continuous_snd).measurable.aestronglyMeasurable]
      exact lintegral_congr fun z ↦ by rw [eDist_eq_eNorm_sub, ofReal_norm]; rfl
    rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ∑ x : Fin n → Fin V, componentDocPMF n T ρ l α x *
          Real.log (componentDocPMF n T ρ l α x / componentDocPMF n T ρ' l' α' x)
      ≤ ∑ x : Fin n → Fin V, ∫ z, docLikelihood n z.1 x *
          Real.log (docLikelihood n z.1 x / docLikelihood n z.2 x) ∂γ :=
        Finset.sum_le_sum fun x _ ↦ hjensen x
    _ = ∫ z, ∑ x : Fin n → Fin V, docLikelihood n z.1 x *
          Real.log (docLikelihood n z.1 x / docLikelihood n z.2 x) ∂γ :=
        (integral_finsetSum _ fun x _ ↦ hint_kl x).symm
    _ ≤ ∫ z, ((n : ℝ) / c₀) * ‖z.1 - z.2‖ ∂γ :=
        integral_mono_ae (integrable_finsetSum _ fun x _ ↦ hint_kl x) (hint_norm.const_mul _)
          ((hae_simp.and hae_c₀).mono fun z ⟨⟨hz1, hz2⟩, hc⟩ ↦ by
            dsimp only
            rw [show ((n : ℝ) / c₀) * ‖z.1 - z.2‖ = (n : ℝ) * (‖z.1 - z.2‖ / c₀) by ring]
            exact sum_docLikelihood_mul_log_div_le hc₀ hz1 hz2 hc n)
    _ = ((n : ℝ) / c₀) * (wassersteinEDist 1 G G').toReal := by rw [integral_const_mul, hW_eq]

/-- Under `(C1)` and `(C2)` on `ω` and positive concentrations `α`, `modelDocPMF n ω α x > 0` for
every document `x`. -/
theorem modelDocPMF_pos_of_assumpC1_C2 {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hC1 : AssumpC1 c₀ ω.topicMap) (hC2 : AssumpC2 c₁ ω.pathProb)
    {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) (n : ℕ) (x : Fin n → Fin V) :
    0 < modelDocPMF n ω α x := by
  classical
  have hleaf_univ : T.leafFinset = Finset.univ := by ext l; simp
  obtain ⟨l₀⟩ := T.leaf_nonempty
  have hcomp : 0 < ω.pathProb.weights l₀ * componentDocPMF n T ω.topicMap l₀ (α l₀) x :=
    mul_pos (lt_of_lt_of_le hc₁ (assumpC2_iff.mp hC2 l₀))
      (lt_of_lt_of_le (pow_pos hc₀ n) (componentDocPMF_ge_pow_of_assumpC1 hc₀ hC1 (hα l₀) l₀ n x))
  rw [modelDocPMF_eq_sum_componentDocPMF, hleaf_univ]
  exact lt_of_lt_of_le hcomp (Finset.single_le_sum (fun l _ ↦ mul_nonneg
    (ω.pathProb.weights_nonneg l) (componentDocPMF_nonneg T ω.topicMap l (α l) n x))
    (Finset.mem_univ l₀))

/-- Under `(C1)` and `(C2)` on `ω'` and positive concentrations `α, α'`,
`InformationTheory.klDiv (modelDocMeasure n ω α) (modelDocMeasure n ω' α') ≠ ∞`. -/
theorem klDiv_modelDocMeasure_ne_top {K V : ℕ} {T : DRT (Fin K)}
    (ω ω' : FixedTreeParam T V) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hC1' : AssumpC1 c₀ ω'.topicMap) (hC2' : AssumpC2 c₁ ω'.pathProb)
    {α α' : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) (hα' : ∀ l : T.Leaf, 0 < α' l)
    (n : ℕ) :
    InformationTheory.klDiv (modelDocMeasure n ω α) (modelDocMeasure n ω' α') ≠ ∞ := by
  have _ := isProbabilityMeasure_modelDocMeasure n ω hα
  refine (klDiv_ne_top_iff_of_finite _ _).mpr fun x _ ↦ ?_; rw [modelDocMeasure_singleton]
  exact (ENNReal.ofReal_pos.mpr
    (modelDocPMF_pos_of_assumpC1_C2 ω' hc₀ hc₁ hC1' hC2' hα' n x)).ne'

/-- **Lemma 5.1 (`lemma: kl_upper_W`, `body.tex:412`)**: relative entropy upper bound between
`modelDocMeasure n ω α` and `modelDocMeasure n ω' α'` in terms of `1`-Wasserstein distances
between component mixing measures and leaf path-weight differences, valid for every permutation
`σ : Equiv.Perm T.Leaf`. Note that mathematically only `(C1)` and `(C2)` on the second parameter
`ω'` are required. -/
theorem klDiv_modelDocMeasure_le_wasserstein {K V : ℕ} {T : DRT (Fin K)}
    (ω ω' : FixedTreeParam T V) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hC1' : AssumpC1 c₀ ω'.topicMap) (hC2' : AssumpC2 c₁ ω'.pathProb)
    {α α' : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) (hα' : ∀ l : T.Leaf, 0 < α' l)
    (n : ℕ) (σ : Equiv.Perm T.Leaf) :
    (InformationTheory.klDiv (modelDocMeasure n ω α) (modelDocMeasure n ω' α')).toReal ≤
      ((n : ℝ) / c₀) * ∑ l ∈ T.leafFinset, ω.pathProb.weights l *
        (wassersteinEDist 1 (componentMixingMeasure T ω.topicMap l (α l))
          (componentMixingMeasure T ω'.topicMap (σ l) (α' (σ l)))).toReal +
      (1 / c₁) * ∑ l ∈ T.leafFinset, ω.pathProb.weights l *
        |ω.pathProb.weights l - ω'.pathProb.weights (σ l)| := by
  classical
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  have _ := isProbabilityMeasure_modelDocMeasure n ω hα
  have _ := isProbabilityMeasure_modelDocMeasure n ω' hα'
  have hc₀_pow_pos : 0 < c₀ ^ n := pow_pos hc₀ n
  have hleaf_univ : T.leafFinset = Finset.univ := by ext l; simp
  have hb_pos (l : T.Leaf) (x : Fin n → Fin V) : 0 < ω'.pathProb.weights (σ l) *
      componentDocPMF n T ω'.topicMap (σ l) (α' (σ l)) x :=
    mul_pos (lt_of_lt_of_le hc₁ (assumpC2_iff.mp hC2' (σ l)))
      (lt_of_lt_of_le hc₀_pow_pos (componentDocPMF_ge_pow_of_assumpC1 hc₀ hC1' (hα' (σ l)) _ n x))
  have hq_pos := modelDocPMF_pos_of_assumpC1_C2 ω' hc₀ hc₁ hC1' hC2' hα' n
  rw [toReal_klDiv_eq_sum_singleton_of_finite
    (klDiv_modelDocMeasure_ne_top ω ω' hc₀ hc₁ hC1' hC2' hα hα' n)]
  have hreal (ω₀ : FixedTreeParam T V) (α₀ : T.Leaf → ℝ) (x : Fin n → Fin V) :
      (modelDocMeasure n ω₀ α₀).real {x} = modelDocPMF n ω₀ α₀ x := by
    rw [Measure.real, modelDocMeasure_singleton, ENNReal.toReal_ofReal (modelDocPMF_nonneg _ _ _ _)]
  simp_rw [hreal]
  let a (l : T.Leaf) (x : Fin n → Fin V) : ℝ :=
    ω.pathProb.weights l * componentDocPMF n T ω.topicMap l (α l) x
  let b (l : T.Leaf) (x : Fin n → Fin V) : ℝ :=
    ω'.pathProb.weights (σ l) * componentDocPMF n T ω'.topicMap (σ l) (α' (σ l)) x
  have hjensen (x : Fin n → Fin V) :
      modelDocPMF n ω α x * Real.log (modelDocPMF n ω α x / modelDocPMF n ω' α' x) ≤
        ∑ l ∈ T.leafFinset, a l x * Real.log (a l x / b l x) := by
    have ha_sum : ∑ l ∈ T.leafFinset, a l x = modelDocPMF n ω α x :=
      (modelDocPMF_eq_sum_componentDocPMF n ω α x).symm
    have hb_sum : ∑ l ∈ T.leafFinset, b l x = modelDocPMF n ω' α' x := by
      rw [modelDocPMF_eq_sum_componentDocPMF, hleaf_univ]
      exact Finset.sum_bijective σ (Equiv.bijective σ) (by simp) fun _ _ ↦ rfl
    have hqx := hq_pos x
    let w : T.Leaf → ℝ := fun l ↦ b l x / modelDocPMF n ω' α' x
    let p : T.Leaf → ℝ := fun l ↦ a l x / b l x
    have hconv := Real.convexOn_mul_log.map_sum_le
      (fun l _ ↦ div_nonneg (hb_pos l x).le hqx.le)
      (by change ∑ l ∈ T.leafFinset, b l x / modelDocPMF n ω' α' x = 1
          rw [← Finset.sum_div, hb_sum, div_self hqx.ne'])
      fun l _ ↦ div_nonneg (mul_nonneg (ω.pathProb.weights_nonneg l)
        (componentDocPMF_nonneg T ω.topicMap l (α l) n x)) (hb_pos l x).le
    have hw_p (l : T.Leaf) : w l • p l = a l x / modelDocPMF n ω' α' x := by
      simp only [smul_eq_mul, w, p]; have hbx : b l x ≠ 0 := (hb_pos l x).ne'
      field_simp [hbx, hqx.ne']
    have hw_plog (l : T.Leaf) : w l • (p l * Real.log (p l)) =
        a l x * Real.log (a l x / b l x) / modelDocPMF n ω' α' x := by
      simp only [smul_eq_mul, w, p]; have hbx : b l x ≠ 0 := (hb_pos l x).ne'
      field_simp [hbx, hqx.ne']
    change (∑ l ∈ T.leafFinset, w l • p l) * Real.log (∑ l ∈ T.leafFinset, w l • p l) ≤
      ∑ l ∈ T.leafFinset, w l • (p l * Real.log (p l)) at hconv
    simp_rw [hw_p, hw_plog, ← Finset.sum_div, ha_sum] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hqx.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hqx.ne', mul_div_cancel₀ _ hqx.ne'] at hmul
  have hsplit_term (l : T.Leaf) (x : Fin n → Fin V) : a l x * Real.log (a l x / b l x) =
      ω.pathProb.weights l * (componentDocPMF n T ω.topicMap l (α l) x *
        Real.log (ω.pathProb.weights l / ω'.pathProb.weights (σ l))) +
      ω.pathProb.weights l * (componentDocPMF n T ω.topicMap l (α l) x *
        Real.log (componentDocPMF n T ω.topicMap l (α l) x /
          componentDocPMF n T ω'.topicMap (σ l) (α' (σ l)) x)) := by
    rcases (ω.pathProb.weights_nonneg l).eq_or_lt with hπ0 | hπpos
    · simp [a, ← hπ0]
    · rcases (componentDocPMF_nonneg T ω.topicMap l (α l) n x).eq_or_lt with hP0 | hPpos
      · simp [a, ← hP0]
      · have hπ'pos : 0 < ω'.pathProb.weights (σ l) :=
          lt_of_lt_of_le hc₁ (assumpC2_iff.mp hC2' (σ l))
        have hQpos : 0 < componentDocPMF n T ω'.topicMap (σ l) (α' (σ l)) x :=
          lt_of_lt_of_le hc₀_pow_pos (componentDocPMF_ge_pow_of_assumpC1 hc₀ hC1' (hα' (σ l)) _ n x)
        have hq : a l x / b l x = (ω.pathProb.weights l / ω'.pathProb.weights (σ l)) *
            (componentDocPMF n T ω.topicMap l (α l) x /
              componentDocPMF n T ω'.topicMap (σ l) (α' (σ l)) x) := by dsimp [a, b]; ring
        rw [hq, Real.log_mul (div_pos hπpos hπ'pos).ne' (div_pos hPpos hQpos).ne']; dsimp [a]; ring
  have hleaf_wt (l : T.Leaf) :
      ω.pathProb.weights l * Real.log (ω.pathProb.weights l / ω'.pathProb.weights (σ l)) ≤
        (1 / c₁) * (ω.pathProb.weights l *
          |ω.pathProb.weights l - ω'.pathProb.weights (σ l)|) := by
    rcases (ω.pathProb.weights_nonneg l).eq_or_lt with hπ0 | hπpos
    · simp [← hπ0]
    · have hπ'pos : 0 < ω'.pathProb.weights (σ l) :=
        lt_of_lt_of_le hc₁ (assumpC2_iff.mp hC2' (σ l))
      have hlog : Real.log (ω.pathProb.weights l / ω'.pathProb.weights (σ l)) ≤
          |ω.pathProb.weights l - ω'.pathProb.weights (σ l)| / c₁ :=
        ((Real.log_le_sub_one_of_pos (div_pos hπpos hπ'pos)).trans_eq
          (div_sub_one hπ'pos.ne')).trans ((div_le_div_of_nonneg_right (le_abs_self _)
            hπ'pos.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hc₁
              (assumpC2_iff.mp hC2' (σ l))))
      exact (mul_le_mul_of_nonneg_left hlog hπpos.le).trans_eq (by ring)
  calc ∑ x : Fin n → Fin V, modelDocPMF n ω α x *
          Real.log (modelDocPMF n ω α x / modelDocPMF n ω' α' x)
      ≤ ∑ x : Fin n → Fin V, ∑ l ∈ T.leafFinset, a l x * Real.log (a l x / b l x) :=
        Finset.sum_le_sum fun x _ ↦ hjensen x
    _ = ∑ l ∈ T.leafFinset, ∑ x : Fin n → Fin V, a l x * Real.log (a l x / b l x) := Finset.sum_comm
    _ = (∑ l ∈ T.leafFinset, ω.pathProb.weights l * ∑ x : Fin n → Fin V,
          componentDocPMF n T ω.topicMap l (α l) x *
            Real.log (componentDocPMF n T ω.topicMap l (α l) x /
              componentDocPMF n T ω'.topicMap (σ l) (α' (σ l)) x)) +
        (∑ l ∈ T.leafFinset, ω.pathProb.weights l *
          Real.log (ω.pathProb.weights l / ω'.pathProb.weights (σ l))) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [add_comm]
        simp_rw [hsplit_term, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; rw [← Finset.sum_mul, sum_componentDocPMF_eq_one T ω.topicMap l (hα l) n, one_mul]
    _ ≤ ((n : ℝ) / c₀) * ∑ l ∈ T.leafFinset, ω.pathProb.weights l *
          (wassersteinEDist 1 (componentMixingMeasure T ω.topicMap l (α l))
            (componentMixingMeasure T ω'.topicMap (σ l) (α' (σ l)))).toReal +
        (1 / c₁) * ∑ l ∈ T.leafFinset, ω.pathProb.weights l *
          |ω.pathProb.weights l - ω'.pathProb.weights (σ l)| := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun l _ ↦ ?_) (Finset.sum_le_sum fun l _ ↦ hleaf_wt l)
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left
          (componentDocPMF_kl_le_wasserstein T hc₀ hC1' (hα l) (hα' (σ l)) l (σ l) n)
          (ω.pathProb.weights_nonneg l)

end Lemma51

/-! ### 3. Corollary 1: Sharp Repair and Case-1 Counterexamples -/

section Corollary1

private lemma norm_sub_le_sqrt_two_of_mem_simplex {V : ℕ} {η₁ η₂ : EuclideanSpace ℝ (Fin V)}
    (h₁ : η₁ ∈ Metric.euclideanStdSimplex V) (h₂ : η₂ ∈ Metric.euclideanStdSimplex V) :
    ‖η₁ - η₂‖ ≤ √2 := by
  rw [Metric.mem_euclideanStdSimplex_iff] at h₁ h₂
  refine Real.le_sqrt_of_sq_le ?_; rw [EuclideanSpace.norm_sq_eq]
  have hle {η : EuclideanSpace ℝ (Fin V)} (hnn : ∀ v, 0 ≤ η v) (hs : ∑ v, η v = 1) :
      ∑ v, η v ^ 2 ≤ ∑ v, η v := Finset.sum_le_sum fun v _ ↦ by
    have hv := (Finset.single_le_sum (fun u _ ↦ hnn u) (Finset.mem_univ v)).trans_eq hs
    nlinarith [hnn v]
  calc ∑ v : Fin V, ‖η₁ v - η₂ v‖ ^ 2
      = ∑ v : Fin V, (η₁ v - η₂ v) ^ 2 := Finset.sum_congr rfl fun v _ ↦ by simp [Real.norm_eq_abs]
    _ ≤ ∑ v : Fin V, (η₁ v ^ 2 + η₂ v ^ 2) := Finset.sum_le_sum fun v _ ↦ by
        nlinarith [h₁.1 v, h₂.1 v]
    _ ≤ 2 := by
        rw [Finset.sum_add_distrib]
        linarith [hle h₁.1 h₁.2, hle h₂.1 h₂.2, h₁.2, h₂.2]

private lemma wassersteinEDist_componentMixingMeasure_le_sqrt_two {K V : ℕ} (T : DRT (Fin K))
    (ρ ρ' : TopicMap K V) (l l' : T.Leaf) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    wassersteinEDist 1 (componentMixingMeasure T ρ l α₀)
      (componentMixingMeasure T ρ' l' α₀) ≤ ENNReal.ofReal (√2) := by
  let G := componentMixingMeasure T ρ l α₀; let G' := componentMixingMeasure T ρ' l' α₀
  have _ := isProbabilityMeasure_componentMixingMeasure T ρ l hα₀
  have _ := isProbabilityMeasure_componentMixingMeasure T ρ' l' hα₀
  let π := G.prod G'; have hcoup : IsCoupling π G G' := isCoupling_prod G G'
  refine (wassersteinEDist_le hcoup 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm
    (continuous_fst.edist continuous_snd).measurable.aestronglyMeasurable]
  have hae : ∀ᵐ z ∂π, z.1 ∈ Metric.euclideanStdSimplex V ∧ z.2 ∈ Metric.euclideanStdSimplex V :=
    (ae_mem_preimage_fst_of_isCoupling hcoup (Metric.isCompact_euclideanStdSimplex V).measurableSet
      ((ae_mem_componentPolytope_componentMixingMeasure T ρ l α₀).mono fun _ h ↦
        componentPolytope_subset_simplex T ρ l h)).and
      (ae_mem_preimage_snd_of_isCoupling hcoup
        (Metric.isCompact_euclideanStdSimplex V).measurableSet
        ((ae_mem_componentPolytope_componentMixingMeasure T ρ' l' α₀).mono fun _ h ↦
          componentPolytope_subset_simplex T ρ' l' h))
  calc ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂π
      ≤ ∫⁻ _, ENNReal.ofReal (√2) ∂π := lintegral_mono_ae (hae.mono fun z ⟨hz1, hz2⟩ ↦ by
        change edist z.1 z.2 ≤ ENNReal.ofReal (√2)
        rw [edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le_sqrt_two_of_mem_simplex hz1 hz2))
    _ = ENNReal.ofReal (√2) := by simp

private lemma wassersteinEDist_toReal_le_of_hausdorffDist_lt {K V J : ℕ} {T : DRT (Fin K)}
    (hJ : T.HasUniformDepth J) {ω ω' : FixedTreeParam T V} {δ r₁ : ℝ}
    (hδ₀ : 0 < δ) (hδle : δ ≤ Real.pi / 2) (hr₁ : 0 < r₁)
    (hA1 : AssumpA1 T ω.topicMap) (hsep : MinTopicSep ω.topicMap r₁)
    {l l' : T.Leaf} (hnoc : HasNonObtuseCorner δ (componentPolytope T ω.topicMap l))
    (hhd : Metric.hausdorffDist (componentPolytope T ω.topicMap l)
      (componentPolytope T ω'.topicMap l') < r₁ * Real.sin δ / 8) (α₀ : ℝ) :
    (wassersteinEDist 1 (componentMixingMeasure T ω.topicMap l α₀)
      (componentMixingMeasure T ω'.topicMap l' α₀)).toReal ≤
      (3 / Real.sin δ) * Metric.hausdorffDist (componentPolytope T ω.topicMap l)
        (componentPolytope T ω'.topicMap l') := by
  let S := componentPolytope T ω.topicMap l; let S' := componentPolytope T ω'.topicMap l'
  let d := Metric.hausdorffDist S S'
  let W := (wassersteinEDist 1 (componentMixingMeasure T ω.topicMap l α₀)
    (componentMixingMeasure T ω'.topicMap l' α₀)).toReal
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ₀ (hδle.trans_lt (by linarith [Real.pi_pos]))
  have hW_eps (ε : ℝ) (hdε : d < ε) (hε_ub : ε < r₁ * Real.sin δ / 7) :
      W ≤ (3 / Real.sin δ) * ε := by
    have hε_pos : 0 < ε := lt_of_le_of_lt Metric.hausdorffDist_nonneg hdε
    have hmatch (j : Fin J) : ∃ k : Fin J,
        ‖ω.topicMap (T.pathVertex l.1 (Fin.cast (hJ.eq l).symm j)) -
          ω'.topicMap (T.pathVertex l'.1 (Fin.cast (hJ.eq l').symm k))‖ <
          (3 / Real.sin δ) * ε := by
      let u := T.pathVertex l.1 (Fin.cast (hJ.eq l).symm j)
      obtain ⟨θ', hθ'E, hlt⟩ := exists_extremePoint_norm_sub_lt_of_hausdorffDist_lt
        (isPolytope_componentPolytope T ω.topicMap l) (componentPolytope_nonempty T ω.topicMap l)
        (isPolytope_componentPolytope T ω'.topicMap l')
        (componentPolytope_nonempty T ω'.topicMap l')
        hnoc hdε (ω.topicMap u) ((assumpA1_iff.mp hA1) l u (T.pathVertex_mem l.1 _))
      rw [componentPolytope_def] at hθ'E
      have hθ'V : θ' ∈ componentVertices T ω'.topicMap l' := extremePoints_convexHull_subset hθ'E
      rw [componentVertices_def, Set.mem_range] at hθ'V; obtain ⟨i', hi'⟩ := hθ'V
      exact ⟨Fin.cast (hJ.eq l') i', by simpa [hi'] using hlt⟩
    choose f hf using hmatch
    have hinj : Function.Injective f := fun j₁ j₂ heq ↦ by_contra fun hne ↦ by
      let u₁ := T.pathVertex l.1 (Fin.cast (hJ.eq l).symm j₁)
      let u₂ := T.pathVertex l.1 (Fin.cast (hJ.eq l).symm j₂)
      have hu_ne : u₁ ≠ u₂ := fun hueq ↦
        hne (Fin.ext (by simpa using Fin.ext_iff.mp (pathVertex_injective T l.1 hueq)))
      have htri : ‖ω.topicMap u₁ - ω.topicMap u₂‖ ≤
          ‖ω.topicMap u₁ - ω'.topicMap (T.pathVertex l'.1 (Fin.cast (hJ.eq l').symm (f j₁)))‖ +
          ‖ω.topicMap u₂ - ω'.topicMap (T.pathVertex l'.1 (Fin.cast (hJ.eq l').symm (f j₂)))‖ := by
        rw [heq]
        calc ‖ω.topicMap u₁ - ω.topicMap u₂‖
            = ‖(ω.topicMap u₁ - ω'.topicMap (T.pathVertex l'.1 (Fin.cast (hJ.eq l').symm (f j₂)))) -
                (ω.topicMap u₂ -
                  ω'.topicMap (T.pathVertex l'.1 (Fin.cast (hJ.eq l').symm (f j₂))))‖ := by
              congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      dsimp only [u₁, u₂] at htri
      have hsum_lt : ‖ω.topicMap u₁ - ω.topicMap u₂‖ < (6 / Real.sin δ) * ε :=
        lt_of_le_of_lt htri ((add_lt_add (hf j₁) (hf j₂)).trans_eq (by ring))
      have hlt1 : (6 / Real.sin δ) * ε < (6 / Real.sin δ) * (r₁ * Real.sin δ / 7) :=
        mul_lt_mul_of_pos_left hε_ub (div_pos (by norm_num) hsin_pos)
      have heq2 : (6 / Real.sin δ) * (r₁ * Real.sin δ / 7) = (6 / 7) * r₁ := by
        field_simp [hsin_pos.ne']
      exact absurd (minTopicSep_iff.mp hsep hu_ne) (not_le.mpr (hsum_lt.trans (by linarith)))
    let τJ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
    let τ : Fin (T.pathLength l.1) ≃ Fin (T.pathLength l'.1) :=
      (finCongr (hJ.eq l)).trans (τJ.trans (finCongr (hJ.eq l').symm))
    have hW_edist := wassersteinEDist_componentMixingMeasure_le_of_perm T ω.topicMap ω'.topicMap
      l l' α₀ ((3 / Real.sin δ) * ε) τ fun i ↦ by
        have hi : Fin.cast (hJ.eq l).symm (Fin.cast (hJ.eq l) i) = i := rfl
        simpa [τ, τJ, hi] using (hf (Fin.cast (hJ.eq l) i)).le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_edist).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (by norm_num) hsin_pos.le) hε_pos.le))
  by_contra hlt; push Not at hlt
  let t := min (r₁ * Real.sin δ / 112) ((W - (3 / Real.sin δ) * d) / (6 / Real.sin δ))
  have ht_pos : 0 < t := lt_min (div_pos (mul_pos hr₁ hsin_pos) (by norm_num))
    (div_pos (sub_pos.mpr hlt) (div_pos (by norm_num) hsin_pos))
  have hW_le := hW_eps (d + t) (lt_add_of_pos_right d ht_pos)
    (by linarith [show t ≤ r₁ * Real.sin δ / 112 from min_le_left _ _, hhd, mul_pos hr₁ hsin_pos])
  have h3t : (3 / Real.sin δ) * t ≤ (W - (3 / Real.sin δ) * d) / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [hsin_pos.ne']; ring)
  linarith

/-- **Corollary 1 (Sharp Repair of `corollary: kl upper dH+`, `body.tex:431-437`)**:
Under uniform path depth `T.HasUniformDepth J`, Assumption `(A1)`, uniform non-obtuse corners
`HasNonObtuseCorner δ` (`0 < δ ≤ π / 2`), and minimum topic separation `MinTopicSep ω.topicMap r₁`
(`r₁ > 0`), together with `(C1)` and `(C2)` on `ω'` and constant concentration `α₀ > 0`, there
exists `C > 0` depending only on `(δ, r₁)` such that
`KL(P_{n,ω,α₀} ‖ P_{n,ω',α₀}) ≤ max (n * C / c₀) (1 / c₁) * d_{ℍ+}(ω, ω')`.
Note that mathematically `(A1)`, `HasNonObtuseCorner δ`, and `MinTopicSep _ r₁` are required only
on `ω`, and `(C1)`, `(C2)` only on `ω'`. -/
theorem klDiv_modelDocMeasure_le_augTreeHausdorff {δ r₁ : ℝ}
    (hδ₀ : 0 < δ) (hδle : δ ≤ Real.pi / 2) (hr₁ : 0 < r₁) :
    ∃ C > 0, ∀ {K V J : ℕ} {T : DRT (Fin K)}, T.HasUniformDepth J →
      ∀ {ω ω' : FixedTreeParam T V} {c₀ c₁ : ℝ}, 0 < c₀ → 0 < c₁ →
        AssumpA1 T ω.topicMap →
        (∀ l : T.Leaf, HasNonObtuseCorner δ (componentPolytope T ω.topicMap l)) →
        MinTopicSep ω.topicMap r₁ →
        AssumpC1 c₀ ω'.topicMap → AssumpC2 c₁ ω'.pathProb →
        ∀ (n : ℕ) {α₀ : ℝ}, 0 < α₀ →
          (InformationTheory.klDiv (modelDocMeasure n ω (fun _ ↦ α₀))
            (modelDocMeasure n ω' (fun _ ↦ α₀))).toReal ≤
            max ((n : ℝ) * C / c₀) (1 / c₁) * augTreeHausdorff ω.toModelParam ω'.toModelParam := by
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ₀ (hδle.trans_lt (by linarith [Real.pi_pos]))
  let C := max (3 / Real.sin δ) (8 * √2 / (r₁ * Real.sin δ))
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos (by norm_num) hsin_pos) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {K V J} {T} hJ {ω ω'} {c₀ c₁} hc₀ hc₁ hA1 hnoc hsep hC1' hC2' n
      {α₀} hα₀ ↦ ?_⟩
  let mω : ModelParam T.digraph.leafCount V := ⟨K, T, rfl, ω.topicMap, ω.pathProb⟩
  let mω' : ModelParam T.digraph.leafCount V := ⟨K, T, rfl, ω'.topicMap, ω'.pathProb⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_augTreeHausdorff_eq mω mω'; let σ' : Equiv.Perm T.Leaf := σ
  have hlem := klDiv_modelDocMeasure_le_wasserstein ω ω' hc₀ hc₁ hC1' hC2'
    (fun _ ↦ hα₀) (fun _ ↦ hα₀) n σ'
  have hsum_term (l : T.Leaf) (_ : l ∈ T.leafFinset) :
      ((n : ℝ) / c₀) * (ω.pathProb.weights l *
        (wassersteinEDist 1 (componentMixingMeasure T ω.topicMap l α₀)
          (componentMixingMeasure T ω'.topicMap (σ' l) α₀)).toReal) +
      (1 / c₁) * (ω.pathProb.weights l * |ω.pathProb.weights l - ω'.pathProb.weights (σ' l)|) ≤
      max ((n : ℝ) * C / c₀) (1 / c₁) * (Metric.hausdorffDist (componentPolytope T ω.topicMap l)
        (componentPolytope T ω'.topicMap (σ' l)) +
        |ω.pathProb.weights l - ω'.pathProb.weights (σ' l)|) := by
    have hW_C : (wassersteinEDist 1 (componentMixingMeasure T ω.topicMap l α₀)
        (componentMixingMeasure T ω'.topicMap (σ' l) α₀)).toReal ≤
        C * Metric.hausdorffDist (componentPolytope T ω.topicMap l)
          (componentPolytope T ω'.topicMap (σ' l)) := by
      by_cases hhd_lt : Metric.hausdorffDist (componentPolytope T ω.topicMap l)
          (componentPolytope T ω'.topicMap (σ' l)) < r₁ * Real.sin δ / 8
      · exact (wassersteinEDist_toReal_le_of_hausdorffDist_lt hJ hδ₀ hδle hr₁ hA1 hsep
          (hnoc l) hhd_lt α₀).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) Metric.hausdorffDist_nonneg)
      · push Not at hhd_lt
        have hW_rt2 : (wassersteinEDist 1 (componentMixingMeasure T ω.topicMap l α₀)
            (componentMixingMeasure T ω'.topicMap (σ' l) α₀)).toReal ≤ √2 :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (wassersteinEDist_componentMixingMeasure_le_sqrt_two T ω.topicMap ω'.topicMap l
              (σ' l) hα₀)).trans_eq (ENNReal.toReal_ofReal (Real.sqrt_nonneg 2))
        calc _ ≤ √2 := hW_rt2
          _ = (8 * √2 / (r₁ * Real.sin δ)) * (r₁ * Real.sin δ / 8) := by
              field_simp [hr₁.ne', hsin_pos.ne']
          _ ≤ C * Metric.hausdorffDist (componentPolytope T ω.topicMap l)
                (componentPolytope T ω'.topicMap (σ' l)) :=
              mul_le_mul (le_max_right _ _) hhd_lt (by positivity) hC_pos.le
    have hle1 : ω.pathProb.weights l ≤ 1 := by
      have _ : Fintype T.Leaf := Fintype.ofFinite _; simp
    have h1 : ((n : ℝ) / c₀) * (ω.pathProb.weights l *
        (wassersteinEDist 1 (componentMixingMeasure T ω.topicMap l α₀)
          (componentMixingMeasure T ω'.topicMap (σ' l) α₀)).toReal) ≤
        ((n : ℝ) * C / c₀) * Metric.hausdorffDist (componentPolytope T ω.topicMap l)
          (componentPolytope T ω'.topicMap (σ' l)) :=
      (mul_le_mul_of_nonneg_left
        (((mul_le_mul_of_nonneg_right hle1 ENNReal.toReal_nonneg).trans_eq (one_mul _)).trans hW_C)
        (div_nonneg (Nat.cast_nonneg n) hc₀.le)).trans_eq (by ring)
    have h2 : (1 / c₁) * (ω.pathProb.weights l *
        |ω.pathProb.weights l - ω'.pathProb.weights (σ' l)|) ≤
        (1 / c₁) * |ω.pathProb.weights l - ω'.pathProb.weights (σ' l)| :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)).trans_eq (one_mul _)) (by positivity)
    rw [mul_add]
    exact add_le_add (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      Metric.hausdorffDist_nonneg)) (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (abs_nonneg _)))
  calc (InformationTheory.klDiv (modelDocMeasure n ω (fun _ ↦ α₀))
          (modelDocMeasure n ω' (fun _ ↦ α₀))).toReal
      ≤ ∑ l ∈ T.leafFinset, (((n : ℝ) / c₀) * (ω.pathProb.weights l *
            (wassersteinEDist 1 (componentMixingMeasure T ω.topicMap l α₀)
              (componentMixingMeasure T ω'.topicMap (σ' l) α₀)).toReal) +
          (1 / c₁) * (ω.pathProb.weights l *
            |ω.pathProb.weights l - ω'.pathProb.weights (σ' l)|)) := by
        refine hlem.trans_eq ?_; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ l ∈ T.leafFinset, max ((n : ℝ) * C / c₀) (1 / c₁) *
          (Metric.hausdorffDist (componentPolytope T ω.topicMap l)
            (componentPolytope T ω'.topicMap (σ' l)) +
           |ω.pathProb.weights l - ω'.pathProb.weights (σ' l)|) := Finset.sum_le_sum hsum_term
    _ = max ((n : ℝ) * C / c₀) (1 / c₁) * augTreeHausdorff ω.toModelParam ω'.toModelParam := by
        rw [← Finset.mul_sum, ω.toModelParam_def, ω'.toModelParam_def, ← hσ]

section Counterexamples

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> tauto

private def chain3Digraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
private lemma chain3Digraph_adj (u v : Fin 3) :
    chain3Digraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by rfl
private def chain3DRT : DRT (Fin 3) :=
  ⟨chain3Digraph, isDRT_fin_of_lt _ 0
    (by simp only [chain3Digraph_adj]; decide) (by simp only [chain3Digraph_adj]; decide)
    (by simp only [chain3Digraph_adj]; decide) (by simp only [chain3Digraph_adj]; decide)⟩
private lemma chain3DRT_isSink_iff (v : Fin 3) : chain3DRT.digraph.IsSink v ↔ v = 2 := by
  change (∀ w, ¬ ((v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 2))) ↔ v = 2; fin_cases v <;> decide
private lemma chain3DRT_leafCount : chain3DRT.digraph.leafCount = 1 := by
  rw [Digraph.leafCount_def, Digraph.leafSet_def,
    show {v : Fin 3 | chain3DRT.digraph.IsSink v} = {2} by ext v; simp [chain3DRT_isSink_iff],
    Set.ncard_singleton]
private lemma chain3DRT_leaf_eq (l : chain3DRT.Leaf) : l.1 = 2 :=
  (chain3DRT_isSink_iff l.1).mp l.2
private lemma chain3DRT_leafFinset_eq (l₀ : chain3DRT.Leaf) : chain3DRT.leafFinset = {l₀} := by
  ext l; simp [Subtype.ext ((chain3DRT_leaf_eq l).trans (chain3DRT_leaf_eq l₀).symm)]
private lemma chain3DRT_pvl_of_leaf (l : chain3DRT.Leaf) :
    chain3DRT.pathVertexList l.1 = [0, 1, 2] := by
  have hr : chain3DRT.root = 0 := (chain3DRT.eq_root_of_isSource
    (by simp [Digraph.isSource_iff, chain3DRT, chain3Digraph_adj])).symm
  have hp0 : chain3DRT.pathVertexList 0 = [0] := hr ▸ chain3DRT.pathVertexList_root
  have hp1 : chain3DRT.pathVertexList 1 = [0, 1] := by
    rw [chain3DRT.pathVertexList_of_adj (u := 0) (by simp [chain3DRT, chain3Digraph_adj]), hp0]
    rfl
  rw [chain3DRT_leaf_eq l,
    chain3DRT.pathVertexList_of_adj (u := 1) (by simp [chain3DRT, chain3Digraph_adj]), hp1]; rfl
private lemma chain3DRT_hasUniformDepth : chain3DRT.HasUniformDepth 3 :=
  DRT.hasUniformDepth_iff.mpr fun l ↦ by rw [DRT.pathLength_def, chain3DRT_pvl_of_leaf l]; decide
private noncomputable def chain3PathProb : Convexity.StdSimplex ℝ chain3DRT.Leaf where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  nonneg _ := zero_le_one
  total := by
    classical
    obtain ⟨l₀⟩ := chain3DRT.leaf_nonempty
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_eq_single l₀ fun l hl ↦
      absurd (Subtype.ext ((chain3DRT_leaf_eq l).trans (chain3DRT_leaf_eq l₀).symm)) hl]; rfl
private lemma chain3PathProb_assumpC2 : AssumpC2 1 chain3PathProb :=
  assumpC2_iff.mpr fun _ ↦ le_rfl
private noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]
private lemma vec3_mem {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) :
    vec3 a b c ∈ Metric.euclideanStdSimplex 3 :=
  Metric.mem_euclideanStdSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [vec3, ha, hb, hc],
    by simp [vec3, Fin.sum_univ_three]; linarith⟩
private lemma componentPolytope_chain3_eq (ρ : TopicMap 3 3) (l : chain3DRT.Leaf) :
    componentPolytope chain3DRT ρ l = convexHull ℝ (Set.range fun i : Fin 3 ↦ ρ i) := by
  rw [componentPolytope_def]; congr 1; ext θ
  simp only [mem_componentVertices_iff, chain3DRT_pvl_of_leaf l, List.mem_cons,
    List.not_mem_nil, or_false, Set.mem_range]
  exact ⟨fun ⟨u, _, h⟩ ↦ ⟨u, h⟩,
    fun ⟨i, h⟩ ↦ ⟨i, by rcases fin3_cases i with rfl | rfl | rfl <;> simp, h⟩⟩

private lemma mem_extremePoints_of_strict_max {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set E} {θ : E} (hθ : θ ∈ A) (f : E →ₗ[ℝ] ℝ)
    (hf : ∀ a ∈ A, a ≠ θ → f a < f θ) : θ ∈ (convexHull ℝ A).extremePoints ℝ := by
  classical
  have hmax (z : E) (hz : z ∈ convexHull ℝ A) : f z ≤ f θ ∧ (f z = f θ → z = θ) := by
    rw [mem_convexHull_iff_exists_fintype] at hz; obtain ⟨ι, _, c, z', hnn, hsum, hzA, rfl⟩ := hz
    have hle (i) : f (z' i) ≤ f θ := if h : z' i = θ then h ▸ le_rfl else (hf _ (hzA i) h).le
    have hfl : f (∑ i, c i • z' i) = ∑ i, c i * f (z' i) := by simp [map_sum, map_smul]
    refine ⟨hfl ▸ (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hnn i))
      |>.trans_eq (by rw [← Finset.sum_mul, hsum, one_mul]), fun heq ↦ ?_⟩
    have h0 : ∑ i : ι, c i * (f θ - f (z' i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, ← hfl, heq,
        sub_self]
    have ht := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hnn i) (sub_nonneg.mpr (hle i))).mp h0
    calc ∑ i : ι, c i • z' i = ∑ i : ι, c i • θ := Finset.sum_congr rfl fun i hi ↦ by
          rcases mul_eq_zero.mp (ht i hi) with hc0 | hf0
          · simp [hc0]
          · by_contra hne; linarith [hf (z' i) (hzA i) (fun h ↦ hne (by simp [h]))]
      _ = θ := by rw [← Finset.sum_smul, hsum, one_smul]
  refine mem_extremePoints.mpr ⟨subset_convexHull ℝ A hθ,
    fun x hx y hy ⟨a, b, ha, hb, hab, hxy⟩ ↦ ?_⟩
  have hc : a * f x + b * f y = f θ := by
    simpa [map_add, map_smul, smul_eq_mul] using congrArg f hxy
  have hdiff0 : a * (f θ - f x) + b * (f θ - f y) = 0 := by linear_combination f θ * hab - hc
  exact ⟨(hmax x hx).2 (le_antisymm (hmax x hx).1 (by_contra fun hlt ↦ by
      linarith [mul_pos ha (sub_pos.mpr (not_le.mp hlt)),
        mul_nonneg hb.le (sub_nonneg.mpr (hmax y hy).1)])),
    (hmax y hy).2 (le_antisymm (hmax y hy).1 (by_contra fun hlt ↦ by
      linarith [mul_pos hb (sub_pos.mpr (not_le.mp hlt)),
        mul_nonneg ha.le (sub_nonneg.mpr (hmax x hx).1)]))⟩

private lemma modelDocPMF_one_chain3 {V : ℕ} (ω : FixedTreeParam chain3DRT V)
    (hwt : ∀ l : chain3DRT.Leaf, ω.pathProb.weights l = 1) (v : Fin V) :
    modelDocPMF 1 ω (fun _ ↦ 1) (fun _ ↦ v) =
      (ω.topicMap 0 v + ω.topicMap 1 v + ω.topicMap 2 v) / 3 := by
  classical
  let _ : Fintype chain3DRT.Leaf := Fintype.ofFinite _; obtain ⟨l₀⟩ := chain3DRT.leaf_nonempty
  have hpvl := chain3DRT_pvl_of_leaf l₀; have hlen := chain3DRT_hasUniformDepth.eq l₀
  let μ := dirichletMeasure (fun _ : Fin (chain3DRT.pathLength l₀.1) ↦ (1 : ℝ))
  have _ : IsProbabilityMeasure μ :=
    have : Nonempty (Fin (chain3DRT.pathLength l₀.1)) :=
      Fin.pos_iff_nonempty.mp (chain3DRT.pathLength_pos l₀.1)
    isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one
  have hint (j : Fin (chain3DRT.pathLength l₀.1)) :
      Integrable (fun β : EuclideanSpace ℝ (Fin (chain3DRT.pathLength l₀.1)) ↦
        β j * ω.topicMap (chain3DRT.pathVertex l₀.1 j) v) μ :=
    Integrable.of_bound ((EuclideanSpace.proj j).continuous.mul
        continuous_const).aestronglyMeasurable |ω.topicMap (chain3DRT.pathVertex l₀.1 j) v|
      ((ae_mem_stdSimplex_dirichletMeasure (a := fun _ ↦ (1 : ℝ))).mono fun β ⟨p, hp⟩ ↦ by
        have hβ_eq (i) : β i = p.weights i := (congrFun hp i).symm
        have hβ_le1 : β j ≤ 1 := (Finset.single_le_sum (fun i _ ↦ (hβ_eq i ▸ p.weights_nonneg i))
          (Finset.mem_univ j)).trans_eq (by simp_rw [hβ_eq]; exact p.total_of_fintype)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ_eq j ▸ p.weights_nonneg j)]
        exact mul_le_of_le_one_left (abs_nonneg _) hβ_le1)
  have hmean (j : Fin (chain3DRT.pathLength l₀.1)) : ∫ β, β j ∂μ = 1 / 3 := by
    have h := integral_eval_dirichletMeasure (ι := Fin (chain3DRT.pathLength l₀.1))
      (fun _ ↦ zero_lt_one) j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact h.trans (by rw [show (chain3DRT.pathLength l₀.1 : ℝ) = 3 by exact_mod_cast hlen])
  rw [modelDocPMF_eq_sum_componentDocPMF, chain3DRT_leafFinset_eq l₀, Finset.sum_singleton,
    hwt l₀, one_mul, componentDocPMF_def, componentMixingMeasure_def,
    integral_map (componentLinearMap chain3DRT ω.topicMap l₀).continuous.aemeasurable
      (continuous_docLikelihood 1 _).aestronglyMeasurable,
    show (fun β : EuclideanSpace ℝ (Fin (chain3DRT.pathLength l₀.1)) ↦
      docLikelihood 1 (componentLinearMap chain3DRT ω.topicMap l₀ β) (fun _ ↦ v)) =
      fun β ↦ ∑ j : Fin (chain3DRT.pathLength l₀.1),
        β j * ω.topicMap (chain3DRT.pathVertex l₀.1 j) v by
      ext β; simp [docLikelihood_def, componentLinearMap_apply, Finset.sum_apply],
    integral_finsetSum _ fun j _ ↦ hint j]
  simp_rw [integral_mul_const, hmean, ← Finset.mul_sum, ← Equiv.sum_comp (finCongr hlen).symm,
    Fin.sum_univ_three]
  simp [DRT.pathVertex_def, hpvl]; ring

private lemma two_mul_sq_diff_le_klDiv_chain3 {ω ω' : FixedTreeParam chain3DRT 3} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hC1' : AssumpC1 c₀ ω'.topicMap) (hC2' : AssumpC2 1 ω'.pathProb)
    (x₀ : Fin 1 → Fin 3) :
    2 * (modelDocPMF 1 ω (fun _ ↦ 1) x₀ - modelDocPMF 1 ω' (fun _ ↦ 1) x₀) ^ 2 ≤
      (InformationTheory.klDiv (modelDocMeasure 1 ω (fun _ ↦ 1))
        (modelDocMeasure 1 ω' (fun _ ↦ 1))).toReal := by
  have _ := isProbabilityMeasure_modelDocMeasure 1 ω (fun _ ↦ one_pos)
  have _ := isProbabilityMeasure_modelDocMeasure 1 ω' (fun _ ↦ one_pos)
  have hpin := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := modelDocMeasure 1 ω (fun _ ↦ 1)) (ν := modelDocMeasure 1 ω' (fun _ ↦ 1))
    (measurableSet_singleton x₀)
  have hreal (ω₀ : FixedTreeParam chain3DRT 3) :
      (modelDocMeasure 1 ω₀ (fun _ ↦ 1)).real {x₀} = modelDocPMF 1 ω₀ (fun _ ↦ 1) x₀ := by
    rw [Measure.real, modelDocMeasure_singleton, ENNReal.toReal_ofReal (modelDocPMF_nonneg _ _ _ _)]
  rw [hreal ω, hreal ω'] at hpin
  exact (ENNReal.ofReal_le_iff_le_toReal (klDiv_modelDocMeasure_ne_top ω ω' hc₀ one_pos hC1'
    hC2' (fun _ ↦ one_pos) (fun _ ↦ one_pos) 1)).mp hpin

private lemma augTreeHausdorff_chain3 {V : ℕ} (ω ω' : FixedTreeParam chain3DRT V)
    (hwt : ∀ l, ω.pathProb.weights l = 1) (hwt' : ∀ l, ω'.pathProb.weights l = 1) :
    augTreeHausdorff ω.toModelParam ω'.toModelParam = ∑ l ∈ chain3DRT.leafFinset,
      Metric.hausdorffDist (componentPolytope chain3DRT ω.topicMap l)
        (componentPolytope chain3DRT ω'.topicMap l) := by
  let mω : ModelParam chain3DRT.digraph.leafCount V := ⟨3, chain3DRT, rfl, ω.topicMap, ω.pathProb⟩
  let mω' : ModelParam chain3DRT.digraph.leafCount V :=
    ⟨3, chain3DRT, rfl, ω'.topicMap, ω'.pathProb⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_augTreeHausdorff_eq mω mω'; obtain ⟨l₀⟩ := chain3DRT.leaf_nonempty
  have hσ_eq : σ l₀ = l₀ :=
    Subtype.ext ((chain3DRT_leaf_eq (σ l₀)).trans (chain3DRT_leaf_eq l₀).symm)
  rw [ω.toModelParam_def, ω'.toModelParam_def]; change augTreeHausdorff mω mω' = _
  rw [hσ, chain3DRT_leafFinset_eq l₀, Finset.sum_singleton, Finset.sum_singleton, hσ_eq, hwt l₀,
    hwt' l₀, sub_self, abs_zero, add_zero]

private lemma sin_pi_div_four_eq_inv_sqrt_two : Real.sin (Real.pi / 4) = 1 / √2 := by
  rw [Real.sin_pi_div_four]; have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; linarith

private lemma inner_convexHull_sub_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Set E} {u θ : E} (h : ∀ a ∈ A, inner ℝ u (a - θ) ≤ 0) {y : E} (hy : y ∈ convexHull ℝ A) :
    inner ℝ u (y - θ) ≤ 0 := by
  rw [mem_convexHull_iff_exists_fintype] at hy; obtain ⟨ι, _, c, z, hc_nn, hc_sum, hz, rfl⟩ := hy
  have hdiff : (∑ k : ι, c k • z k) - θ = ∑ k : ι, c k • (z k - θ) := by
    calc (∑ k, c k • z k) - θ = (∑ k, c k • z k) - (∑ k, c k) • θ := by rw [hc_sum, one_smul]
      _ = ∑ k, c k • (z k - θ) := by simp_rw [Finset.sum_smul, ← Finset.sum_sub_distrib, smul_sub]
  rw [hdiff, inner_sum]; exact Finset.sum_nonpos fun k _ ↦ by
    rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos (hc_nn k) (h _ (hz k))

private lemma triangle_a1_and_noc {f : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hinj : Function.Injective f) (ρ : TopicMap 3 3) (hρ : ∀ i : Fin 3, ρ i = f i)
    (hcone : ∀ i : Fin 3, ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧
      ∀ j : Fin 3, j ≠ i → inner ℝ u (f j - f i) ≤ -(1 / √2) * ‖f j - f i‖) :
    AssumpA1 chain3DRT ρ ∧
      ∀ l : chain3DRT.Leaf, HasNonObtuseCorner (Real.pi / 4) (componentPolytope chain3DRT ρ l) := by
  have hcomp_eq (l : chain3DRT.Leaf) :
      componentPolytope chain3DRT ρ l = convexHull ℝ (Set.range f) := by
    rw [componentPolytope_chain3_eq, show (fun i : Fin 3 ↦ ρ i) = f from funext hρ]
  have hext (i : Fin 3) : f i ∈ (convexHull ℝ (Set.range f)).extremePoints ℝ := by
    obtain ⟨u, _, hu_cone⟩ := hcone i
    refine mem_extremePoints_of_strict_max ⟨i, rfl⟩ (innerSL ℝ u).toLinearMap ?_
    rintro _ ⟨j, rfl⟩ hjne; have hne : j ≠ i := fun h ↦ hjne (congrArg f h)
    have hlt : inner ℝ u (f j - f i) < 0 := (hu_cone j hne).trans_lt (by
      rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos (div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two))
        (norm_sub_pos_iff.mpr fun h ↦ hne (hinj h))))
    change inner ℝ u (f j) < inner ℝ u (f i); rw [inner_sub_right] at hlt; exact sub_neg.mp hlt
  refine ⟨assumpA1_iff.mpr fun l u _ ↦ hcomp_eq l ▸ hρ u ▸ hext u, fun l ↦ ?_⟩
  rw [hcomp_eq l, hasNonObtuseCorner_iff]
  refine ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos], fun θ hθ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hθ; obtain ⟨u, hu_norm, hu_cone⟩ := hcone i
  refine ⟨u, hu_norm, fun y hy ↦ inner_convexHull_sub_nonpos (A := Set.range f) (by
    rintro _ ⟨j, hj⟩; rw [← hj]; rcases eq_or_ne j i with rfl | hji
    · rw [sub_self, inner_zero_right]
    · exact (hu_cone j hji).trans (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg zero_le_one (Real.sqrt_nonneg 2))) (norm_nonneg _))) hy,
    fun w hw hwne ↦ by
      obtain ⟨j, rfl⟩ := extremePoints_convexHull_subset hw
      rw [sin_pi_div_four_eq_inv_sqrt_two]; exact hu_cone j fun h ↦ hwne (congrArg f h)⟩

private noncomputable def ceM : EuclideanSpace ℝ (Fin 3) := vec3 (1 / 3) (1 / 3) (1 / 3)
private noncomputable def ceE1 : EuclideanSpace ℝ (Fin 3) := (1 / √6 : ℝ) • vec3 (-1) (-1) 2
private noncomputable def ceE2 : EuclideanSpace ℝ (Fin 3) := (1 / √2 : ℝ) • vec3 1 (-1) 0
private lemma ceE_vals : (ceE1 0 = -(1 / √6) ∧ ceE1 1 = -(1 / √6) ∧ ceE1 2 = 2 / √6) ∧
    (ceE2 0 = 1 / √2 ∧ ceE2 1 = -(1 / √2) ∧ ceE2 2 = 0) :=
  ⟨⟨by simp [ceE1, vec3], by simp [ceE1, vec3], by simp [ceE1, vec3]; ring⟩,
   ⟨by simp [ceE2, vec3], by simp [ceE2, vec3], by simp [ceE2, vec3]⟩⟩
private lemma ceE_ortho :
    inner ℝ ceE1 ceE1 = 1 ∧ inner ℝ ceE2 ceE2 = 1 ∧ inner ℝ ceE1 ceE2 = 0 := by
  have h6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    ceE_vals.1.1, ceE_vals.1.2.1, ceE_vals.1.2.2, ceE_vals.2.1, ceE_vals.2.2.1, ceE_vals.2.2.2]
  exact ⟨by field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']; nlinarith,
    by field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; nlinarith, by ring⟩
private lemma ceE_abs (v : Fin 3) : |ceE1 v| ≤ 1 ∧ |ceE2 v| ≤ 1 := by
  have hrt6 : (2 : ℝ) ≤ √6 := Real.le_sqrt_of_sq_le (by norm_num)
  have hrt2 : (1 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h6 : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  rcases fin3_cases v with rfl | rfl | rfl <;> simp only [ceE_vals.1.1, ceE_vals.1.2.1,
    ceE_vals.1.2.2, ceE_vals.2.1, ceE_vals.2.2.1, ceE_vals.2.2.2, abs_neg, abs_zero]
  · exact ⟨(abs_of_pos (one_div_pos.mpr h6)).symm ▸ div_le_one_of_le₀ (by linarith) h6.le,
      (abs_of_pos (one_div_pos.mpr h2)).symm ▸ div_le_one_of_le₀ hrt2 h2.le⟩
  · exact ⟨(abs_of_pos (one_div_pos.mpr h6)).symm ▸ div_le_one_of_le₀ (by linarith) h6.le,
      (abs_of_pos (one_div_pos.mpr h2)).symm ▸ div_le_one_of_le₀ hrt2 h2.le⟩
  · exact ⟨(abs_of_pos (div_pos zero_lt_two h6)).symm ▸ div_le_one_of_le₀ hrt6 h6.le, by norm_num⟩
private noncomputable def cePt (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ceM + q.1 • ceE1 + q.2 • ceE2
private lemma cePt_diff (q₁ q₂ : ℝ × ℝ) :
    cePt q₁ - cePt q₂ = (q₁.1 - q₂.1) • ceE1 + (q₁.2 - q₂.2) • ceE2 := by
  simp only [cePt, sub_smul]; abel
private lemma ce_inner_st (a b s t : ℝ) :
    inner ℝ (a • ceE1 + b • ceE2) (s • ceE1 + t • ceE2) = a * s + b * t := by
  have h21 : inner ℝ ceE2 ceE1 = 0 := by rw [real_inner_comm, ceE_ortho.2.2]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ceE_ortho.1, ceE_ortho.2.1, ceE_ortho.2.2, h21]; ring
private lemma ce_norm_st (s t : ℝ) : ‖s • ceE1 + t • ceE2‖ = √(s ^ 2 + t ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, ce_inner_st]; ring_nf
private lemma cePt_inj : Function.Injective cePt := fun q₁ q₂ hq ↦ by
  have hsq0 := congrArg (· ^ 2) (show √((q₁.1 - q₂.1) ^ 2 + (q₁.2 - q₂.2) ^ 2) = 0 by
    rw [← ce_norm_st, ← cePt_diff, sub_eq_zero.mpr hq, norm_zero])
  rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at hsq0
  ext <;> nlinarith [sq_nonneg (q₁.1 - q₂.1), sq_nonneg (q₁.2 - q₂.2)]
private lemma cePt_mem (q : ℝ × ℝ) (hq1 : |q.1| ≤ 1 / 12) (hq2 : |q.2| ≤ 1 / 24) :
    (∀ v : Fin 3, (1 / 6 : ℝ) ≤ cePt q v) ∧ cePt q ∈ Metric.euclideanStdSimplex 3 := by
  have hc1 (v : Fin 3) : (1 / 6 : ℝ) ≤ cePt q v := by
    have hm_v : ceM v = 1 / 3 := by fin_cases v <;> rfl
    have h1 : -(1 / 12 : ℝ) ≤ q.1 * ceE1 v := (abs_le.mp ((abs_mul _ _).trans_le (by
      nlinarith [(ceE_abs v).1, abs_nonneg q.1, abs_nonneg (ceE1 v)]))).1
    have h2 : -(1 / 24 : ℝ) ≤ q.2 * ceE2 v := (abs_le.mp ((abs_mul _ _).trans_le (by
      nlinarith [(ceE_abs v).2, abs_nonneg q.2, abs_nonneg (ceE2 v)]))).1
    simp only [cePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm_v]; linarith
  refine ⟨hc1, Metric.mem_euclideanStdSimplex_iff.mpr ⟨fun v ↦ by linarith [hc1 v], ?_⟩⟩
  rw [Fin.sum_univ_three]
  have hsum : cePt q 0 + cePt q 1 + cePt q 2 = (ceM 0 + ceM 1 + ceM 2) +
      q.1 * (ceE1 0 + ceE1 1 + ceE1 2) + q.2 * (ceE2 0 + ceE2 1 + ceE2 2) := by
    simp only [cePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsum, ceE_vals.1.1, ceE_vals.1.2.1, ceE_vals.1.2.2, ceE_vals.2.1, ceE_vals.2.2.1,
    ceE_vals.2.2.2, show ceM 0 + ceM 1 + ceM 2 = 1 by simp [ceM, vec3]; norm_num]; ring
private def ceTri1 (h r : ℝ) : Fin 3 → ℝ × ℝ | 0 => (h, 0) | 1 => (0, r) | 2 => (0, -r)
private def ceTri2 (h r : ℝ) : Fin 3 → ℝ × ℝ | 0 => (h, r) | 1 => (h, -r) | 2 => (0, 0)
private def ceDir1 (s : ℝ) : Fin 3 → ℝ × ℝ | 0 => (1, 0) | 1 => (-s, s) | 2 => (-s, -s)
private def ceDir2 (s : ℝ) : Fin 3 → ℝ × ℝ | 0 => (s, s) | 1 => (s, -s) | 2 => (-1, 0)

/-- **Counterexample 1 for Corollary 1 (`body.tex:431-437`)**:
Even on a single fixed uniform-depth DRT (`I = 1, J = 3, V = 3`) with `(A1)`, `(C1)` (`c₀ = 1/6`),
`(C2)` (`c₁ = 1`), and uniform `HasNonObtuseCorner (Real.pi / 4)` on all component polytopes of
both `ω` and `ω'`, no constant `C > 0` depending only on `δ = Real.pi / 4` can satisfy
`klDiv ≤ max (n * C / c₀) (1 / c₁) * augTreeHausdorff`. As the triangle base half-width `r → 0`,
`augTreeHausdorff ≤ r → 0` while flipping two vertices near the apex keeps `klDiv ≥ 1 / 972 > 0`.
-/
theorem exists_cor1_fixed_delta_only_false :
    ∃ (T : DRT (Fin 3)), T.HasUniformDepth 3 ∧ T.digraph.leafCount = 1 ∧
      ∀ C : ℝ, 0 < C → ∃ ω ω' : FixedTreeParam T 3,
        AssumpA1 T ω.topicMap ∧ AssumpA1 T ω'.topicMap ∧
        (∀ l : T.Leaf, HasNonObtuseCorner (Real.pi / 4) (componentPolytope T ω.topicMap l)) ∧
        (∀ l : T.Leaf, HasNonObtuseCorner (Real.pi / 4) (componentPolytope T ω'.topicMap l)) ∧
        AssumpC1 (1 / 6) ω.topicMap ∧ AssumpC1 (1 / 6) ω'.topicMap ∧
        AssumpC2 1 ω.pathProb ∧ AssumpC2 1 ω'.pathProb ∧
        max (1 * C / (1 / 6)) (1 / 1 : ℝ) * augTreeHausdorff ω.toModelParam ω'.toModelParam <
          (InformationTheory.klDiv (modelDocMeasure 1 ω (fun _ ↦ 1))
            (modelDocMeasure 1 ω' (fun _ ↦ 1))).toReal := by
  refine ⟨chain3DRT, chain3DRT_hasUniformDepth, chain3DRT_leafCount, fun C _ ↦ ?_⟩
  let h : ℝ := 1 / 12; let M_C : ℝ := max (1 * C / (1 / 6)) (1 / 1)
  let r : ℝ := min (1 / 24) (1 / (1944 * max M_C 1))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le : r ≤ 1 / 24 := min_le_left _ _
  have hr_MC : r ≤ 1 / (1944 * max M_C 1) := min_le_right _ _
  let q1 := ceTri1 h r; let q2 := ceTri2 h r
  have hq1_inj : Function.Injective q1 := fun i j hij ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [q1, ceTri1, Prod.mk.injEq, h] at hij <;> first | rfl | linarith [hij.1, hij.2]
  have hq2_inj : Function.Injective q2 := fun i j hij ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [q2, ceTri2, Prod.mk.injEq, h] at hij <;> first | rfl | linarith [hij.1, hij.2]
  have hq1_bd (i : Fin 3) : |(q1 i).1| ≤ 1 / 12 ∧ |(q1 i).2| ≤ 1 / 24 := by
    rcases fin3_cases i with rfl | rfl | rfl <;> exact ⟨by norm_num [q1, ceTri1, h],
      by simp only [q1, ceTri1, abs_zero, abs_neg, abs_of_pos hr_pos]; linarith⟩
  have hq2_bd (i : Fin 3) : |(q2 i).1| ≤ 1 / 12 ∧ |(q2 i).2| ≤ 1 / 24 := by
    rcases fin3_cases i with rfl | rfl | rfl <;> exact ⟨by norm_num [q2, ceTri2, h],
      by simp only [q2, ceTri2, abs_zero, abs_neg, abs_of_pos hr_pos]; linarith⟩
  let ρ1 : TopicMap 3 3 := ⟨fun i ↦ cePt (q1 i), cePt_inj.comp hq1_inj,
    fun i ↦ (cePt_mem _ (hq1_bd i).1 (hq1_bd i).2).2⟩
  let ρ2 : TopicMap 3 3 := ⟨fun i ↦ cePt (q2 i), cePt_inj.comp hq2_inj,
    fun i ↦ (cePt_mem _ (hq2_bd i).1 (hq2_bd i).2).2⟩
  let ω : FixedTreeParam chain3DRT 3 := ⟨ρ1, chain3PathProb⟩
  let ω' : FixedTreeParam chain3DRT 3 := ⟨ρ2, chain3PathProb⟩
  have hcone_step (q uab : Fin 3 → ℝ × ℝ) (huab : ∀ i, (uab i).1 ^ 2 + (uab i).2 ^ 2 = 1)
      (hineq : ∀ i j, j ≠ i → (uab i).1 * ((q j).1 - (q i).1) + (uab i).2 * ((q j).2 - (q i).2) ≤
        -(1 / √2) * √(((q j).1 - (q i).1) ^ 2 + ((q j).2 - (q i).2) ^ 2)) (i : Fin 3) :
      ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ∀ j : Fin 3, j ≠ i →
        inner ℝ u (cePt (q j) - cePt (q i)) ≤ -(1 / √2) * ‖cePt (q j) - cePt (q i)‖ :=
    ⟨(uab i).1 • ceE1 + (uab i).2 • ceE2, by rw [ce_norm_st, huab i, Real.sqrt_one], fun j hj ↦ by
      rw [cePt_diff, ce_inner_st, ce_norm_st]; exact hineq i j hj⟩
  let s2 : ℝ := 1 / √2; have hs2_pos : 0 < s2 := div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)
  have hs2_sq : s2 ^ 2 = 1 / 2 := by dsimp [s2]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have htri_a : -h ≤ -(1 / √2) * √(h ^ 2 + r ^ 2) := by
    have hrt : √(h ^ 2 + r ^ 2) ≤ √2 * h := Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      nlinarith [hr_le.trans (by norm_num [h] : 1 / 24 ≤ h)]⟩
    have hm := mul_le_mul_of_nonneg_left hrt hs2_pos.le
    have heq : (1 / √2) * (√2 * h) = h := by field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    dsimp [s2] at hm; linarith
  have htri_b : -(1 / √2) * h - (1 / √2) * r ≤ -(1 / √2) * √(h ^ 2 + r ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity,
      by norm_num [h]; nlinarith [hr_pos]⟩ : √(h ^ 2 + r ^ 2) ≤ h + r) hs2_pos.le
    dsimp [s2] at hm; linarith
  have h_abs1 : |-r - r| = 2 * r := by rw [abs_of_neg (by linarith)]; ring
  have h_abs2 : |r - -r| = 2 * r := by rw [abs_of_pos (by linarith)]; ring
  ring_nf at htri_a htri_b
  have hcone1 := hcone_step q1 (ceDir1 s2)
    (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp [ceDir1, hs2_sq] <;> norm_num)
    fun i j hne ↦ by
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [q1, ceTri1, ceDir1, sub_self, sub_zero, zero_sub, neg_sq, neg_neg,
          zero_pow two_ne_zero, zero_add, add_zero, zero_mul, mul_zero, one_mul, neg_mul]
      all_goals try exact absurd rfl hne
      all_goals (
        try dsimp [s2]
        try rw [Real.sqrt_sq_eq_abs]
        try rw [h_abs1]
        try rw [h_abs2]
        ring_nf; linarith [htri_a, htri_b])
  have hcone2 := hcone_step q2 (ceDir2 s2)
    (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> simp [ceDir2, hs2_sq] <;> norm_num)
    fun i j hne ↦ by
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [q2, ceTri2, ceDir2, sub_self, sub_zero, zero_sub, neg_sq, neg_neg,
          zero_pow two_ne_zero, zero_add, add_zero, zero_mul, mul_zero, one_mul, neg_mul]
      all_goals try exact absurd rfl hne
      all_goals (
        try dsimp [s2]
        try rw [Real.sqrt_sq_eq_abs]
        try rw [h_abs1]
        try rw [h_abs2]
        ring_nf; linarith [htri_a, htri_b])
  have ⟨hA1_1, hnoc1⟩ := triangle_a1_and_noc (cePt_inj.comp hq1_inj) ρ1 (fun _ ↦ rfl) hcone1
  have ⟨hA1_2, hnoc2⟩ := triangle_a1_and_noc (cePt_inj.comp hq2_inj) ρ2 (fun _ ↦ rfl) hcone2
  have hC1_1 : AssumpC1 (1 / 6) ρ1 :=
    assumpC1_iff.mpr fun u v ↦ (cePt_mem _ (hq1_bd u).1 (hq1_bd u).2).1 v
  have hC1_2 : AssumpC1 (1 / 6) ρ2 :=
    assumpC1_iff.mpr fun u v ↦ (cePt_mem _ (hq2_bd u).1 (hq2_bd u).2).1 v
  have hhd_le : augTreeHausdorff ω.toModelParam ω'.toModelParam ≤ r := by
    obtain ⟨l₀⟩ := chain3DRT.leaf_nonempty
    rw [augTreeHausdorff_chain3 ω ω' (fun _ ↦ rfl) (fun _ ↦ rfl), chain3DRT_leafFinset_eq l₀,
      Finset.sum_singleton, componentPolytope_chain3_eq, componentPolytope_chain3_eq]
    have hdr (a b : ℝ × ℝ) (hab : (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = r ^ 2) :
        dist (cePt a) (cePt b) ≤ r := by
      rw [dist_eq_norm, cePt_diff, ce_norm_st, hab, Real.sqrt_sq hr_pos.le]
    refine (Metric.hausdorffDist_convexHull_le_hausdorffDist (Set.range_nonempty _)
      (Set.range_nonempty _) (Set.finite_range _).isBounded
      (Set.finite_range _).isBounded).trans (Metric.hausdorffDist_le_of_mem_dist hr_pos.le
        (fun x ⟨i, hi⟩ ↦ hi ▸ by rcases fin3_cases i with rfl | rfl | rfl <;>
          [exact ⟨_, ⟨0, rfl⟩, hdr _ _ (by dsimp [q1, q2, ceTri1, ceTri2]; ring)⟩;
           exact ⟨_, ⟨2, rfl⟩, hdr _ _ (by dsimp [q1, q2, ceTri1, ceTri2]; ring)⟩;
           exact ⟨_, ⟨2, rfl⟩, hdr _ _ (by dsimp [q1, q2, ceTri1, ceTri2]; ring)⟩])
        (fun y ⟨j, hj⟩ ↦ hj ▸ by rcases fin3_cases j with rfl | rfl | rfl <;>
          [exact ⟨_, ⟨0, rfl⟩, hdr _ _ (by dsimp [q1, q2, ceTri1, ceTri2]; ring)⟩;
           exact ⟨_, ⟨0, rfl⟩, hdr _ _ (by dsimp [q1, q2, ceTri1, ceTri2]; ring)⟩;
           exact ⟨_, ⟨1, rfl⟩, hdr _ _ (by dsimp [q1, q2, ceTri1, ceTri2]; ring)⟩]))
  have hmc_pos : 0 < max M_C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlhs : M_C * augTreeHausdorff ω.toModelParam ω'.toModelParam ≤ 1 / 1944 := by
    have h3 : max M_C 1 * (1 / (1944 * max M_C 1)) = 1 / 1944 := by field_simp [hmc_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hhd_le (by positivity : 0 ≤ M_C),
      mul_le_mul (le_max_left M_C 1) hr_MC hr_pos.le (by positivity)]
  let x₀ : Fin 1 → Fin 3 := fun _ ↦ 2
  have hdiff_pmf : modelDocPMF 1 ω (fun _ ↦ 1) x₀ - modelDocPMF 1 ω' (fun _ ↦ 1) x₀ =
      -(h / 3) * (2 / √6) := by
    rw [modelDocPMF_one_chain3 ω (fun _ ↦ rfl) 2, modelDocPMF_one_chain3 ω' (fun _ ↦ rfl) 2]
    have hpt2 (q : ℝ × ℝ) : cePt q 2 = 1 / 3 + q.1 * (2 / √6) := by
      simp [cePt, ceM, vec3, ceE_vals.1.2.2, ceE_vals.2.2.2]
    dsimp [ω, ω', ρ1, ρ2, q1, q2, ceTri1, ceTri2]; simp only [hpt2]; ring
  have hkl_ge : 1 / 972 ≤ (InformationTheory.klDiv (modelDocMeasure 1 ω (fun _ ↦ 1))
      (modelDocMeasure 1 ω' (fun _ ↦ 1))).toReal := by
    have hpin := two_mul_sq_diff_le_klDiv_chain3 (ω := ω) (ω' := ω') (c₀ := 1 / 6) (by norm_num)
      hC1_2 chain3PathProb_assumpC2 x₀
    rw [hdiff_pmf] at hpin
    have h6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
    have hval : 2 * (-(h / 3) * (2 / √6)) ^ 2 = 1 / 972 := by
      dsimp [h]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']; nlinarith
    linarith
  refine ⟨ω, ω', hA1_1, hA1_2, hnoc1, hnoc2, hC1_1, hC1_2, chain3PathProb_assumpC2,
    chain3PathProb_assumpC2, ?_⟩
  change M_C * augTreeHausdorff ω.toModelParam ω'.toModelParam < _; linarith

private lemma segment_hasNonObtuseCorner {V : ℕ} {p q : EuclideanSpace ℝ (Fin V)}
    (hpq : p ≠ q) : HasNonObtuseCorner (Real.pi / 4)
      (convexHull ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin V)))) := by
  rw [hasNonObtuseCorner_iff]
  refine ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos], fun θ hθ ↦ ?_⟩
  have hunit (a b : EuclideanSpace ℝ (Fin V)) (hab : a ≠ b) :
      ∃ u : EuclideanSpace ℝ (Fin V), ‖u‖ = 1 ∧
        (∀ y ∈ convexHull ℝ ({a, b} : Set _), inner ℝ u (y - a) ≤ 0) ∧
        inner ℝ u (b - a) ≤ -Real.sin (Real.pi / 4) * ‖b - a‖ := by
    let u := (1 / ‖a - b‖) • (a - b); have hne0 : ‖a - b‖ ≠ 0 := (norm_sub_pos_iff.mpr hab).ne'
    have hdot : 1 / ‖a - b‖ * -(‖a - b‖ ^ 2) = -‖a - b‖ := by field_simp [hne0]
    have hba : inner ℝ u (b - a) = -‖a - b‖ := by
      dsimp [u]; rw [real_inner_smul_left, show b - a = -(a - b) by abel, inner_neg_right,
        real_inner_self_eq_norm_sq, hdot]
    refine ⟨u, by dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity),
        one_div_mul_cancel hne0], fun y hy ↦ inner_convexHull_sub_nonpos (A := ({a, b} : Set _))
      (by rintro y (hy | hy)
          · rw [hy, sub_self, inner_zero_right]
          · rw [hy, hba]; exact neg_nonpos.mpr (norm_nonneg _)) hy,
      by rw [hba, norm_sub_rev]; nlinarith [Real.sin_le_one (Real.pi / 4), norm_nonneg (b - a)]⟩
  rcases Set.mem_insert_iff.mp (extremePoints_convexHull_subset hθ) with hθp | hθq
  · rw [hθp]; obtain ⟨u, hu, hcy, hcq⟩ := hunit p q hpq
    exact ⟨u, hu, hcy, fun w hw hwne ↦ by
      rcases Set.mem_insert_iff.mp (extremePoints_convexHull_subset hw) with rfl | hwq
      · exact absurd rfl hwne
      · rw [Set.mem_singleton_iff.mp hwq]; exact hcq⟩
  · rw [Set.mem_singleton_iff.mp hθq]; obtain ⟨u, hu, hcy, hcp⟩ := hunit q p hpq.symm
    exact ⟨u, hu, fun y hy ↦ hcy y (Set.pair_comm p q ▸ hy), fun w hw hwne ↦ by
      rcases Set.mem_insert_iff.mp (extremePoints_convexHull_subset hw) with rfl | hwq
      · exact hcp
      · exact absurd (Set.mem_singleton_iff.mp hwq) hwne⟩

private def vec3Tri {E : Type*} (a b c : E) : Fin 3 → E | 0 => a | 1 => b | 2 => c

/-- **Counterexample 2 for Corollary 1 (`body.tex:431-437`)**:
Assumption `(A1)` cannot be dropped from Corollary 1: on `chain3DRT` (`I = 1, J = 3, V = 3`) with
uniform path depth `3`, `HasNonObtuseCorner (Real.pi / 4)` on all component polytopes of both
`ω, ω'`, `MinTopicSep`, `(C1)` (`c₀ = 1 / 4`), and `(C2)` (`c₁ = 1`), shifting the interior middle
topic along the segment `[p, q]` keeps `augTreeHausdorff ω ω' = 0` while yielding
`klDiv (modelDocMeasure 1 ω _) (modelDocMeasure 1 ω' _) ≥ 1 / 648 > 0`.
-/
theorem exists_cor1_missing_assumpA1_false :
    ∃ (T : DRT (Fin 3)) (r₁ : ℝ), T.HasUniformDepth 3 ∧ T.digraph.leafCount = 1 ∧ 0 < r₁ ∧
      ∃ ω ω' : FixedTreeParam T 3,
        (∀ l : T.Leaf, HasNonObtuseCorner (Real.pi / 4) (componentPolytope T ω.topicMap l)) ∧
        (∀ l : T.Leaf, HasNonObtuseCorner (Real.pi / 4) (componentPolytope T ω'.topicMap l)) ∧
        MinTopicSep ω.topicMap r₁ ∧ MinTopicSep ω'.topicMap r₁ ∧
        AssumpC1 (1 / 4) ω.topicMap ∧ AssumpC1 (1 / 4) ω'.topicMap ∧
        AssumpC2 1 ω.pathProb ∧ AssumpC2 1 ω'.pathProb ∧
        augTreeHausdorff ω.toModelParam ω'.toModelParam = 0 ∧
        0 < (InformationTheory.klDiv (modelDocMeasure 1 ω (fun _ ↦ 1))
          (modelDocMeasure 1 ω' (fun _ ↦ 1))).toReal := by
  let p : EuclideanSpace ℝ (Fin 3) := vec3 (1 / 2) (1 / 4) (1 / 4)
  let q : EuclideanSpace ℝ (Fin 3) := vec3 (1 / 4) (1 / 2) (1 / 4)
  let u₁ : EuclideanSpace ℝ (Fin 3) := (2 / 3 : ℝ) • p + (1 / 3 : ℝ) • q
  let u₂ : EuclideanSpace ℝ (Fin 3) := (1 / 3 : ℝ) • p + (2 / 3 : ℝ) • q
  have hp_mem : p ∈ Metric.euclideanStdSimplex 3 :=
    vec3_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hq_mem : q ∈ Metric.euclideanStdSimplex 3 :=
    vec3_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu₁_mem : u₁ ∈ Metric.euclideanStdSimplex 3 :=
    Metric.convex_euclideanStdSimplex 3 hp_mem hq_mem (by norm_num) (by norm_num) (by norm_num)
  have hu₂_mem : u₂ ∈ Metric.euclideanStdSimplex 3 :=
    Metric.convex_euclideanStdSimplex 3 hp_mem hq_mem (by norm_num) (by norm_num) (by norm_num)
  have hpq_ne : p ≠ q := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h; simp [p, q, vec3] at h0
  let r₁ : ℝ := ‖p - q‖ / 3
  have hr₁_pos : 0 < r₁ := div_pos (norm_sub_pos_iff.mpr hpq_ne) (by norm_num)
  let f₁ := vec3Tri p u₁ q; let f₂ := vec3Tri p u₂ q
  have hseg_sep (u : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) (ha : 1 / 3 ≤ a) (hb : 1 / 3 ≤ b)
      (hpu : p - u = a • (p - q)) (huq : u - q = b • (p - q)) (i j : Fin 3) (hne : i ≠ j) :
      r₁ ≤ ‖vec3Tri p u q i - vec3Tri p u q j‖ := by
    have hpu' : r₁ ≤ ‖p - u‖ := by
      rw [hpu, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (p - q), show r₁ = ‖p - q‖ / 3 from rfl]
    have huq' : r₁ ≤ ‖u - q‖ := by
      rw [huq, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (p - q), show r₁ = ‖p - q‖ / 3 from rfl]
    have hpq' : r₁ ≤ ‖p - q‖ := by dsimp [r₁]; linarith [norm_nonneg (p - q)]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact hpu' | exact hpq' | exact huq' |
        (rw [vec3Tri, norm_sub_rev]; first | exact hpu' | exact hpq' | exact huq')
  have hf₁_diff (i j : Fin 3) (hne : i ≠ j) := hseg_sep u₁ (1 / 3) (2 / 3) le_rfl (by norm_num)
    (by ext k; simp [u₁]; ring) (by ext k; simp [u₁]; ring) i j hne
  have hf₂_diff (i j : Fin 3) (hne : i ≠ j) := hseg_sep u₂ (2 / 3) (1 / 3) (by norm_num) le_rfl
    (by ext k; simp [u₂]; ring) (by ext k; simp [u₂]; ring) i j hne
  let ρ1 : TopicMap 3 3 := ⟨f₁, fun i j hij ↦ by_contra fun hne ↦ by
      linarith [hf₁_diff i j hne, show ‖f₁ i - f₁ j‖ = 0 by rw [hij, sub_self, norm_zero]],
    fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [f₁, vec3Tri, hp_mem, hu₁_mem, hq_mem]⟩
  let ρ2 : TopicMap 3 3 := ⟨f₂, fun i j hij ↦ by_contra fun hne ↦ by
      linarith [hf₂_diff i j hne, show ‖f₂ i - f₂ j‖ = 0 by rw [hij, sub_self, norm_zero]],
    fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [f₂, vec3Tri, hp_mem, hu₂_mem, hq_mem]⟩
  let ω : FixedTreeParam chain3DRT 3 := ⟨ρ1, chain3PathProb⟩
  let ω' : FixedTreeParam chain3DRT 3 := ⟨ρ2, chain3PathProb⟩
  have hpoly_eq (ρ : TopicMap 3 3) (u : EuclideanSpace ℝ (Fin 3)) (h0 : ρ 0 = p) (h1 : ρ 1 = u)
      (h2 : ρ 2 = q) (hu : u ∈ convexHull ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 3))))
      (l : chain3DRT.Leaf) : componentPolytope chain3DRT ρ l = convexHull ℝ ({p, q} : Set _) := by
    rw [componentPolytope_chain3_eq]; refine le_antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_mono ?_)
    · rintro _ ⟨i, rfl⟩; dsimp only; rcases fin3_cases i with rfl | rfl | rfl
      · rw [h0]; exact subset_convexHull ℝ _ (Set.mem_insert p {q})
      · rw [h1]; exact hu
      · rw [h2]; exact subset_convexHull ℝ _ (Set.mem_insert_of_mem p (Set.mem_singleton q))
    · rintro z (rfl | rfl); exacts [⟨0, h0⟩, ⟨2, h2⟩]
  have hseg_hull (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      a • p + b • q ∈ convexHull ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 3))) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_insert p {q}))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem p (Set.mem_singleton q))) ha hb hab
  have hu₁_hull := hseg_hull (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hu₂_hull := hseg_hull (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hseg_noc := segment_hasNonObtuseCorner hpq_ne
  have hp_c1 : ∀ v : Fin 3, (1 / 4 : ℝ) ≤ p v := fun v ↦ by fin_cases v <;> norm_num [p, vec3]
  have hq_c1 : ∀ v : Fin 3, (1 / 4 : ℝ) ≤ q v := fun v ↦ by fin_cases v <;> norm_num [q, vec3]
  have hC1_1 : AssumpC1 (1 / 4) ρ1 := assumpC1_iff.mpr fun i v ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      first | exact hp_c1 v | exact hq_c1 v |
        (simp [ρ1, f₁, vec3Tri, u₁]; linarith [hp_c1 v, hq_c1 v])
  have hC1_2 : AssumpC1 (1 / 4) ρ2 := assumpC1_iff.mpr fun i v ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      first | exact hp_c1 v | exact hq_c1 v |
        (simp [ρ2, f₂, vec3Tri, u₂]; linarith [hp_c1 v, hq_c1 v])
  have hhd0 : augTreeHausdorff ω.toModelParam ω'.toModelParam = 0 := by
    rw [augTreeHausdorff_chain3 ω ω' (fun _ ↦ rfl) (fun _ ↦ rfl)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hpoly_eq ρ1 u₁ rfl rfl rfl hu₁_hull l, hpoly_eq ρ2 u₂ rfl rfl rfl hu₂_hull l,
      Metric.hausdorffDist_self_zero]
  let x₀ : Fin 1 → Fin 3 := fun _ ↦ 0
  have hpmf1 : modelDocPMF 1 ω (fun _ ↦ 1) x₀ = 7 / 18 := by
    rw [modelDocPMF_one_chain3 ω (fun _ ↦ rfl) 0]
    simp [ω, ρ1, f₁, vec3Tri, p, q, u₁, vec3]; norm_num
  have hpmf2 : modelDocPMF 1 ω' (fun _ ↦ 1) x₀ = 13 / 36 := by
    rw [modelDocPMF_one_chain3 ω' (fun _ ↦ rfl) 0]
    simp [ω', ρ2, f₂, vec3Tri, p, q, u₂, vec3]; norm_num
  have hkl_pos : 0 < (InformationTheory.klDiv (modelDocMeasure 1 ω (fun _ ↦ 1))
      (modelDocMeasure 1 ω' (fun _ ↦ 1))).toReal := by
    have hpin := two_mul_sq_diff_le_klDiv_chain3 (ω := ω) (ω' := ω') (c₀ := 1 / 4) (by norm_num)
      hC1_2 chain3PathProb_assumpC2 x₀
    rw [hpmf1, hpmf2] at hpin; linarith
  exact ⟨chain3DRT, r₁, chain3DRT_hasUniformDepth, chain3DRT_leafCount, hr₁_pos, ω, ω',
    fun l ↦ (hpoly_eq ρ1 u₁ rfl rfl rfl hu₁_hull l).symm ▸ hseg_noc,
    fun l ↦ (hpoly_eq ρ2 u₂ rfl rfl rfl hu₂_hull l).symm ▸ hseg_noc,
    minTopicSep_iff.mpr fun i j hne ↦ hf₁_diff i j hne,
    minTopicSep_iff.mpr fun i j hne ↦ hf₂_diff i j hne,
    hC1_1, hC1_2, chain3PathProb_assumpC2, chain3PathProb_assumpC2, hhd0, hkl_pos⟩

end Counterexamples

end Corollary1

end Papers.arxiv_2408_14327
