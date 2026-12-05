module

public import Papers.arxiv_2408_14327.TopicHierarchies
public import Papers.arxiv_2408_14327.ModelMoments
public import PaperLib.MeasureTheory.OptimalTransport.TotalVariationBound
public import PaperLib.Probability.Distributions.DirichletSmallBall
public import PaperLib.MeasureTheory.Group.TranslationOverlap
public import TauCeti.Probability.Moments.Pi
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Dirichlet.Moments
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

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
# Identifiability of Tree-Directed Topic Models

Formalization of Section 4.3 (`body.tex`) and Sections B.3–B.5 (`appendix.tex`) of
`arXiv:2408.14327` under standard Lean axioms:
1. **Lemma 4.2 (`lemma: intersection affine space`)**: `inter_affineSubspace_empty_or_polytope`,
   `inter_affineSubspace_empty_or_affine`, `affineSubspace_inter_eq_dim`,
   `affineSubspace_inter_lt_dim`.
2. **Empirical mean convergence and OT data processing**:
   `wassersteinEDist_one_empiricalMean_mixingMeasure_le`,
   `wassersteinEDist_one_empiricalMean_le_statTV`, `mixingMeasure_eq_of_tendsto_statTV`,
   `statTV_modelDocMeasure_eq_zero_of_mixingMeasure_eq`,
   `augTreeHausdorff_eq_zero_imp_mixingMeasure_eq`.
3. **Affine-null and support polytope recovery**: `componentMixingMeasure_affineSubspace_eq_zero`,
   `componentPolytope_eq_of_componentMixingMeasure_eq`.
4. **Finite-mixture peeling, Theorems 1–2, sharp repairs, and `α` identifiability**:
   `peeling_b1_b2`, `peeling_fixed_I`, `thm1_a_imp_b`, `thm1_b_imp_c`, `thm2_a_imp_b`,
   `thm2_b_imp_c`, `thm1_repaired_tfae`, `thm2_repaired_tfae`,
   `alpha_eq_of_componentMixingMeasure_eq_of_assumpA1`,
   `identifiability_with_alpha_of_tendsto_statTV`.

## Formalization notes
- `body.tex:341-353`, `369-381`: `(c) ⇒ (a)` of Theorems 1 and 2 fail without matching `α` and
  `(A1)` (see `IdentifiabilityCounterexamples.lean`); repaired in `thm1_repaired_tfae` and
  `thm2_repaired_tfae`.
-/

public section

namespace Papers.arxiv_2408_14327

open MeasureTheory ProbabilityTheory Convexity TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Leaf-Count Cast Helper and Lemma 4.2 -/

section Lemma42

/-- Reindex a `ModelParam I V` along a leaf-count equality `I = I'`. -/
@[expose] def ModelParam.castLeafCount {I I' V : ℕ} (hI : I = I')
    (ω : ModelParam I V) : ModelParam I' V where
  numNodes := ω.numNodes; tree := ω.tree; leafCount_eq := ω.leafCount_eq.trans hI
  topicMap := ω.topicMap; pathProb := ω.pathProb

@[simp] theorem ModelParam.castLeafCount_toFixedTreeParam {I I' V : ℕ} (hI : I = I')
    (ω : ModelParam I V) : (ω.castLeafCount hI).toFixedTreeParam = ω.toFixedTreeParam :=
  FixedTreeParam.ext (by simp only [ModelParam.toFixedTreeParam_topicMap]; rfl)
    (by simp only [ModelParam.toFixedTreeParam_pathProb]; rfl)

@[simp] theorem ModelParam.castLeafCount_rfl {I V : ℕ} (ω : ModelParam I V) :
    ω.castLeafCount rfl = ω := by cases ω; rfl

/-- **Lemma 4.2 (`lemma: intersection affine space`), Part 1**: the intersection of a polytope
with an affine subspace is either empty or a polytope. -/
theorem inter_affineSubspace_empty_or_polytope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : Convex.IsPolytope S)
    (A : AffineSubspace ℝ E) : S ∩ (A : Set E) = ∅ ∨ Convex.IsPolytope (S ∩ (A : Set E)) :=
  (S ∩ (A : Set E)).eq_empty_or_nonempty.imp id fun hne ↦ hS.inter_affineSubspace A hne

/-- **Lemma 4.2 (`lemma: intersection affine space`), Part 2**: the intersection of two affine
subspaces is either empty or the nonempty affine subspace `A ⊓ A'`. -/
theorem inter_affineSubspace_empty_or_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A A' : AffineSubspace ℝ E) : (A : Set E) ∩ (A' : Set E) = ∅ ∨
      ((A ⊓ A' : AffineSubspace ℝ E) : Set E).Nonempty ∧
        (A : Set E) ∩ (A' : Set E) = (A ⊓ A' : AffineSubspace ℝ E) :=
  ((A : Set E) ∩ (A' : Set E)).eq_empty_or_nonempty.imp id fun hne ↦
    ⟨(AffineSubspace.coe_inf A A') ▸ hne, (AffineSubspace.coe_inf A A').symm⟩

/-- **Lemma 4.2 (`lemma: intersection affine space`), Part 3**: if `dim A = dim A'`, then
`A ∩ A'` is empty, has strictly smaller dimension, or `A = A'`. -/
theorem affineSubspace_inter_eq_dim {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {A A' : AffineSubspace ℝ E}
    (hdim : Module.finrank ℝ A.direction = Module.finrank ℝ A'.direction) :
    (A : Set E) ∩ (A' : Set E) = ∅ ∨
      Module.finrank ℝ (A ⊓ A').direction < Module.finrank ℝ A.direction ∨ A = A' :=
  Convex.affineSubspace_inf_finrank_lt_or_eq hdim

/-- **Lemma 4.2 (`lemma: intersection affine space`), Part 4**: if `dim A < dim A'`, then
`A ∩ A'` is empty, has dimension strictly less than `dim A`, or `A < A'`. -/
theorem affineSubspace_inter_lt_dim {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {A A' : AffineSubspace ℝ E}
    (hdim : Module.finrank ℝ A.direction < Module.finrank ℝ A'.direction) :
    (A : Set E) ∩ (A' : Set E) = ∅ ∨
      Module.finrank ℝ (A ⊓ A').direction < Module.finrank ℝ A.direction ∨ A < A' :=
  (Convex.affineSubspace_inf_finrank_lt_or_le A A').imp id fun h ↦
    h.imp id fun hle ↦ lt_of_le_of_ne hle fun heq ↦ lt_irrefl _ (heq ▸ hdim)

end Lemma42

/-! ### 2. Empirical Mean `W₁` Convergence and OT Data Processing -/

section EmpiricalMeanConvergence

private lemma measurable_edist_euclidean (V : ℕ) :
    Measurable fun z : EuclideanSpace ℝ (Fin V) × EuclideanSpace ℝ (Fin V) ↦ edist z.1 z.2 :=
  continuous_edist.measurable

private lemma continuous_docLikelihood (n V : ℕ) (x : Fin n → Fin V) :
    Continuous fun η : EuclideanSpace ℝ (Fin V) ↦ docLikelihood n η x := by
  simp_rw [docLikelihood_def]
  exact continuous_finsetProd _ fun j _ ↦ (EuclideanSpace.proj (x j)).continuous

private lemma statTV_nonneg {α : Type*} [MeasurableSpace α] (P Q : Measure α) :
    0 ≤ statTV P Q := by rw [statTV_def]; exact mul_nonneg (by norm_num) tvDist_nonneg

private lemma mem_euclideanStdSimplex_docEmpiricalMean {n V : ℕ} (hn : 1 ≤ n)
    (x : Fin n → Fin V) : docEmpiricalMean n V x ∈ Metric.euclideanStdSimplex V := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Metric.mem_euclideanStdSimplex_iff.mpr ⟨fun v ↦ ?_, ?_⟩
  · rw [docEmpiricalMean_apply]; exact div_nonneg (Nat.cast_nonneg _) hn_pos.le
  · simp_rw [docEmpiricalMean_apply, ← Finset.sum_div]
    rw [show (∑ v : Fin V, (docWordCounts n V x v : ℝ)) = n from
      by exact_mod_cast docWordCounts_sum x, div_self hn_pos.ne']

private lemma map_docEmpiricalMean_compl_eq_zero {n K V : ℕ} (hn : 1 ≤ n)
    {T : DRT (Fin K)} (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) :
    ((modelDocMeasure n ω α).map (docEmpiricalMean n V))
      (Metric.euclideanStdSimplex V)ᶜ = 0 := by
  rw [Measure.map_apply (measurable_of_countable _)
    (Metric.isCompact_euclideanStdSimplex V).isClosed.measurableSet.compl,
    show docEmpiricalMean n V ⁻¹' (Metric.euclideanStdSimplex V)ᶜ = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hx (mem_euclideanStdSimplex_docEmpiricalMean hn x), measure_empty]

private lemma catMeasure_singleton {V : ℕ} (η : EuclideanSpace ℝ (Fin V)) (w : Fin V) :
    catMeasure V η {w} = ENNReal.ofReal (η w) := by
  rw [catMeasure_def, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton w),
    Set.indicator_singleton]
  rw [Finset.sum_eq_single w (fun _ _ hvw ↦ by simp [hvw.symm]) (by simp)]; simp

private lemma isProbabilityMeasure_catMeasure_id {V : ℕ} {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ Metric.euclideanStdSimplex V) : IsProbabilityMeasure (catMeasure V η) := by
  have hη' := (Metric.mem_euclideanStdSimplex_iff).mp hη
  rw [isProbabilityMeasure_iff, catMeasure_def, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hη'.1 v, hη'.2, ENNReal.ofReal_one]

private lemma sum_norm_sq_docEmpiricalMean_sub_mul_docLikelihood {n V : ℕ} (hn : 1 ≤ n)
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ Metric.euclideanStdSimplex V) :
    ∑ x : Fin n → Fin V, ‖docEmpiricalMean n V x - η‖ ^ 2 * docLikelihood n η x ≤
      1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hη_mem := (Metric.mem_euclideanStdSimplex_iff).mp hη
  let μcat : Measure (Fin n → Fin V) := Measure.pi fun _ : Fin n ↦ catMeasure V η
  have _ : IsProbabilityMeasure (catMeasure V η) := isProbabilityMeasure_catMeasure_id hη
  have hμ_sing (x : Fin n → Fin V) : μcat {x} = ENNReal.ofReal (docLikelihood n η x) := by
    rw [Measure.pi_singleton]; simp_rw [catMeasure_singleton η, docLikelihood_def]
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hη_mem.1 (x j)]
  have hsum_eq_int (f : (Fin n → Fin V) → ℝ) :
      ∑ x : Fin n → Fin V, f x * docLikelihood n η x = ∫ x, f x ∂μcat := by
    rw [integral_fintype Integrable.of_finite]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.real_def, hμ_sing x, ENNReal.toReal_ofReal (docLikelihood_nonneg n hη x),
      smul_eq_mul, mul_comm]
  rw [hsum_eq_int]; simp_rw [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  let p := stdSimplexNNRealOfEuclidean hη
  have _ := isProbabilityMeasure_multinomialMeasure n p
  have hcoord (v : Fin V) :
      ∫ x, (docEmpiricalMean n V x v - η v) ^ 2 ∂μcat ≤ (1 / (n : ℝ)) * (η v - η v ^ 2) := by
    rw [show (fun x : Fin n → Fin V ↦ (docEmpiricalMean n V x v - η v) ^ 2) =
        fun x ↦ ((docWordCounts n V x v : ℝ) / n - η v) ^ 2 by ext x; simp [docEmpiricalMean_apply],
      ← integral_map (f := fun k : Fin V → ℕ ↦ ((k v : ℝ) / n - η v) ^ 2)
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      map_docWordCounts_pi_catMeasure n hη]
    have hmean : ∫ k : Fin V → ℕ, (k v : ℝ) ∂multinomialMeasure n p = (n : ℝ) * η v := by
      rw [integral_cast_apply_multinomialMeasure, stdSimplexNNRealOfEuclidean_weights]
    have hsq : (fun k : Fin V → ℕ ↦ ((k v : ℝ) / n - η v) ^ 2) = fun k ↦
        (n : ℝ)⁻¹ ^ 2 * ((k v : ℝ) - ∫ y, (y v : ℝ) ∂multinomialMeasure n p) ^ 2 := by
      ext k; rw [hmean]; field_simp
    rw [hsq, integral_const_mul, ← variance_eq_integral (measurable_of_countable _).aemeasurable,
      ← covariance_self (measurable_of_countable _).aemeasurable,
      covariance_cast_apply_multinomialMeasure, stdSimplexNNRealOfEuclidean_weights]
    simp only [↓reduceIte]; refine le_of_eq ?_; field_simp
  refine (Finset.sum_le_sum fun v _ ↦ hcoord v).trans ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hη_mem.2]
  have hsq0 : 0 ≤ ∑ v : Fin V, η v ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [div_nonneg one_pos.le hn_pos.le]

private lemma sum_norm_docEmpiricalMean_sub_mul_docLikelihood_le {n V : ℕ} (hn : 1 ≤ n)
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ Metric.euclideanStdSimplex V) :
    ∑ x : Fin n → Fin V, ‖docEmpiricalMean n V x - η‖ * docLikelihood n η x ≤
      Real.sqrt (1 / (n : ℝ)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Fin V))
    (fun x ↦ ‖docEmpiricalMean n V x - η‖ * Real.sqrt (docLikelihood n η x))
    (fun x ↦ Real.sqrt (docLikelihood n η x))
  simp_rw [mul_assoc, Real.mul_self_sqrt (docLikelihood_nonneg n hη _), mul_pow,
    Real.sq_sqrt (docLikelihood_nonneg n hη _), sum_docLikelihood_eq_one n hη, mul_one] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans (sum_norm_sq_docEmpiricalMean_sub_mul_docLikelihood hn hη))

/-- **Empirical mean `W₁` convergence**: for `1 ≤ n` and positive Dirichlet parameters,
the `1`-Wasserstein distance between the pushforward of `modelDocMeasure n ω α` under
`docEmpiricalMean` and `mixingMeasure ω α` is at most `√(1 / n)`. -/
theorem wassersteinEDist_one_empiricalMean_mixingMeasure_le {n K V : ℕ} (hn : 1 ≤ n)
    {T : DRT (Fin K)} (ω : FixedTreeParam T V) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) :
    TauCeti.wassersteinEDist 1 ((modelDocMeasure n ω α).map (docEmpiricalMean n V))
        (mixingMeasure ω α) ≤ ENNReal.ofReal (Real.sqrt (1 / (n : ℝ))) := by
  let ν := mixingMeasure ω α; have _ := isProbabilityMeasure_mixingMeasure ω hα
  let π : Measure (EuclideanSpace ℝ (Fin V) × EuclideanSpace ℝ (Fin V)) :=
    ∑ x : Fin n → Fin V, (ν.withDensity fun η ↦ ENNReal.ofReal (docLikelihood n η x)).map
      (fun η ↦ (docEmpiricalMean n V x, η))
  have hml (x : Fin n → Fin V) : Measurable fun η ↦ ENNReal.ofReal (docLikelihood n η x) :=
    (continuous_docLikelihood n V x).measurable.ennreal_ofReal
  have hmp (x : Fin n → Fin V) :
      Measurable fun η : EuclideanSpace ℝ (Fin V) ↦ (docEmpiricalMean n V x, η) :=
    measurable_const.prodMk measurable_id
  have hfst : π.fst = (modelDocMeasure n ω α).map (docEmpiricalMean n V) := by
    classical
    ext B hB
    rw [Measure.fst_apply hB, Measure.map_apply (measurable_of_countable _) hB,
      modelDocMeasure_def, _root_.sum_apply, _root_.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.map_apply (hmp x) (measurable_fst hB), smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurable_of_countable _ hB), withDensity_apply' _,
      show (fun η : EuclideanSpace ℝ (Fin V) ↦ (docEmpiricalMean n V x, η)) ⁻¹'
        (Prod.fst ⁻¹' B) = if docEmpiricalMean n V x ∈ B then Set.univ else ∅ by
        ext η; by_cases hx : docEmpiricalMean n V x ∈ B <;> simp [hx]]
    by_cases hx : docEmpiricalMean n V x ∈ B
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, setLIntegral_univ,
        Set.indicator_of_mem (Set.mem_preimage.mpr hx), Pi.one_apply, mul_one, modelDocPMF_def]
      refine (ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
        (continuous_docLikelihood n V x).aestronglyMeasurable 1
        ((ae_mem_simplex_mixingMeasure ω α).mono fun η hη ↦ by
          rw [Real.norm_of_nonneg (docLikelihood_nonneg n hη x)]
          exact docLikelihood_le_one n hη x))
        ((ae_mem_simplex_mixingMeasure ω α).mono fun η hη ↦ docLikelihood_nonneg n hη x)).symm
    · simp [hx]
  have hsnd : π.snd = ν := by
    ext B hB; rw [Measure.snd_apply hB]; dsimp only [π]; rw [_root_.sum_apply]
    have hterm (x : Fin n → Fin V) : ((ν.withDensity fun η ↦ ENNReal.ofReal
        (docLikelihood n η x)).map (fun η ↦ (docEmpiricalMean n V x, η))) (Prod.snd ⁻¹' B) =
        ∫⁻ η in B, ENNReal.ofReal (docLikelihood n η x) ∂ν := by
      rw [Measure.map_apply (hmp x) (measurable_snd hB)]
      exact withDensity_apply _ hB
    simp_rw [hterm]; rw [← lintegral_finsetSum _ fun x _ ↦ hml x]
    have hae : (fun η ↦ ∑ x : Fin n → Fin V, ENNReal.ofReal (docLikelihood n η x))
        =ᵐ[ν.restrict B] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [ae_restrict_of_ae (ae_mem_simplex_mixingMeasure ω α)] with η hη
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ docLikelihood_nonneg n hη x,
        sum_docLikelihood_eq_one n hη, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, setLIntegral_one]
  have hw := TauCeti.wassersteinEDist_rpow_le_lintegral (measurable_edist_euclidean V)
    one_ne_zero ENNReal.one_ne_top ⟨hfst, hsnd⟩
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hw
  refine hw.trans ?_; rw [lintegral_finsetSum_measure]
  have hterm (x : Fin n → Fin V) :
      ∫⁻ z, edist z.1 z.2 ∂((ν.withDensity fun η ↦ ENNReal.ofReal (docLikelihood n η x)).map
        (fun η ↦ (docEmpiricalMean n V x, η))) =
      ∫⁻ η, edist (docEmpiricalMean n V x) η * ENNReal.ofReal (docLikelihood n η x) ∂ν := by
    rw [lintegral_map (measurable_edist_euclidean V) (hmp x),
      lintegral_withDensity_eq_lintegral_mul _ (hml x)
        (g := fun a ↦ edist (docEmpiricalMean n V x) a)
        (continuous_const.edist continuous_id).measurable]
    simp only [Pi.mul_apply, mul_comm (ENNReal.ofReal _)]
  simp_rw [hterm]
  rw [← lintegral_finsetSum _ (f := fun x η ↦
      edist (docEmpiricalMean n V x) η * ENNReal.ofReal (docLikelihood n η x))
    fun x _ ↦ (continuous_const.edist continuous_id).measurable.mul (hml x)]
  refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (Real.sqrt (1 / (n : ℝ)))) ?_).trans
    (by simp)
  filter_upwards [ae_mem_simplex_mixingMeasure ω α] with η hη
  simp_rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (norm_nonneg _) (docLikelihood_nonneg n hη x)]
  exact ENNReal.ofReal_le_ofReal (sum_norm_docEmpiricalMean_sub_mul_docLikelihood_le hn hη)

/-- **OT data-processing bound**: the `1`-Wasserstein distance between the empirical-mean
pushforwards of two models is bounded by `√2 * statTV`. -/
theorem wassersteinEDist_one_empiricalMean_le_statTV (n : ℕ) {K₁ K₂ V : ℕ}
    {T₁ : DRT (Fin K₁)} {T₂ : DRT (Fin K₂)} (ω₁ : FixedTreeParam T₁ V)
    (ω₂ : FixedTreeParam T₂ V) {α₁ : T₁.Leaf → ℝ} {α₂ : T₂.Leaf → ℝ}
    (hα₁ : ∀ l, 0 < α₁ l) (hα₂ : ∀ l, 0 < α₂ l) :
    (TauCeti.wassersteinEDist 1 ((modelDocMeasure n ω₁ α₁).map (docEmpiricalMean n V))
        ((modelDocMeasure n ω₂ α₂).map (docEmpiricalMean n V))).toReal ≤
      Real.sqrt 2 * statTV (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂) := by
  have _ := isProbabilityMeasure_modelDocMeasure n ω₁ hα₁
  have _ := isProbabilityMeasure_modelDocMeasure n ω₂ hα₂
  by_cases hn : n = 0
  · subst hn
    rw [show (docEmpiricalMean 0 V : (Fin 0 → Fin V) → EuclideanSpace ℝ (Fin V)) = fun _ ↦ 0 by
      ext x v; simp [docEmpiricalMean_apply], Measure.map_const, Measure.map_const,
      measure_univ, measure_univ, one_smul, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]
    exact mul_nonneg (Real.sqrt_nonneg 2) (statTV_nonneg _ _)
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hvillani := MeasureTheory.wassersteinEDist_one_toReal_le_diam_mul_tvDist
      (measurable_edist_euclidean V) (by simp) (Metric.isCompact_euclideanStdSimplex V).isBounded
      (map_docEmpiricalMean_compl_eq_zero hn1 ω₁ α₁) (map_docEmpiricalMean_compl_eq_zero hn1 ω₂ α₂)
    have htv_dp : tvDist ((modelDocMeasure n ω₁ α₁).map (docEmpiricalMean n V))
        ((modelDocMeasure n ω₂ α₂).map (docEmpiricalMean n V)) / 2 ≤
        statTV (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂) := by
      rw [statTV_def]; linarith [MeasureTheory.tvDist_map_le
        (measurable_of_countable (docEmpiricalMean n V))
        (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂)]
    have hdiam : Metric.diam (Metric.euclideanStdSimplex V) ≤ Real.sqrt 2 :=
      Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) fun x hx y hy ↦ by
        have hx' := (Metric.mem_euclideanStdSimplex_iff).mp hx
        have hy' := (Metric.mem_euclideanStdSimplex_iff).mp hy
        have hle1 {z : EuclideanSpace ℝ (Fin V)} (hz' : (∀ v, 0 ≤ z v) ∧ ∑ v, z v = 1) :
            ∑ v : Fin V, z v ^ 2 ≤ 1 := by
          refine (Finset.sum_le_sum fun v _ ↦ ?_).trans_eq hz'.2
          have h1 : z v ≤ 1 :=
            (Finset.single_le_sum (fun w _ ↦ hz'.1 w) (Finset.mem_univ v)).trans_eq hz'.2
          nlinarith [hz'.1 v]
        rw [dist_eq_norm]; refine Real.le_sqrt_of_sq_le ?_
        rw [EuclideanSpace.norm_sq_eq]; simp_rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hle_sum : ∑ v : Fin V, (x v - y v) ^ 2 ≤ ∑ v : Fin V, (x v ^ 2 + y v ^ 2) :=
          Finset.sum_le_sum fun v _ ↦ by nlinarith [hx'.1 v, hy'.1 v]
        rw [Finset.sum_add_distrib] at hle_sum; linarith [hle1 hx', hle1 hy']
    exact hvillani.trans
      (mul_le_mul hdiam htv_dp (div_nonneg tvDist_nonneg (by norm_num)) (Real.sqrt_nonneg 2))

/-- **Mixing measure identifiability from vanishing asymptotic total variation**:
if `statTV (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂) → 0` as `n → ∞`, then
`mixingMeasure ω₁ α₁ = mixingMeasure ω₂ α₂`. -/
theorem mixingMeasure_eq_of_tendsto_statTV {K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)}
    {T₂ : DRT (Fin K₂)} (ω₁ : FixedTreeParam T₁ V) (ω₂ : FixedTreeParam T₂ V)
    {α₁ : T₁.Leaf → ℝ} {α₂ : T₂.Leaf → ℝ} (hα₁ : ∀ l, 0 < α₁ l) (hα₂ : ∀ l, 0 < α₂ l)
    (htend : Filter.Tendsto
      (fun n ↦ statTV (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂))
      Filter.atTop (nhds 0)) :
    mixingMeasure ω₁ α₁ = mixingMeasure ω₂ α₂ := by
  let ν₁ := mixingMeasure ω₁ α₁; let ν₂ := mixingMeasure ω₂ α₂
  have _ := isProbabilityMeasure_mixingMeasure ω₁ hα₁
  have _ := isProbabilityMeasure_mixingMeasure ω₂ hα₂
  have hS_bdd := (Metric.isCompact_euclideanStdSimplex V).isBounded
  have hbound (n : ℕ) (hn : 1 ≤ n) : TauCeti.wassersteinEDist 1 ν₁ ν₂ ≤ ENNReal.ofReal
      (Real.sqrt (1 / (n : ℝ)) +
        Real.sqrt 2 * statTV (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂) +
        Real.sqrt (1 / (n : ℝ))) := by
    let μ₁ := (modelDocMeasure n ω₁ α₁).map (docEmpiricalMean n V)
    let μ₂ := (modelDocMeasure n ω₂ α₂).map (docEmpiricalMean n V)
    have _ := isProbabilityMeasure_modelDocMeasure n ω₁ hα₁
    have _ := isProbabilityMeasure_modelDocMeasure n ω₂ hα₂
    have _ : IsFiniteMeasure μ₁ := inferInstance; have _ : IsFiniteMeasure μ₂ := inferInstance
    have htri1 := TauCeti.wassersteinEDist_triangle (measurable_edist_euclidean V) le_rfl ν₁ μ₁ ν₂
    have htri2 := TauCeti.wassersteinEDist_triangle (measurable_edist_euclidean V) le_rfl μ₁ μ₂ ν₂
    have h1 : TauCeti.wassersteinEDist 1 ν₁ μ₁ ≤ ENNReal.ofReal (Real.sqrt (1 / (n : ℝ))) := by
      rw [TauCeti.wassersteinEDist_comm (measurable_edist_euclidean V)]
      exact wassersteinEDist_one_empiricalMean_mixingMeasure_le hn ω₁ hα₁
    have hne_top_μ : TauCeti.wassersteinEDist 1 μ₁ μ₂ ≠ ⊤ :=
      MeasureTheory.wassersteinEDist_ne_top_of_isBounded (measurable_edist_euclidean V) 1
        (by simp) hS_bdd (map_docEmpiricalMean_compl_eq_zero hn ω₁ α₁)
        (map_docEmpiricalMean_compl_eq_zero hn ω₂ α₂)
    have h2 : TauCeti.wassersteinEDist 1 μ₁ μ₂ ≤ ENNReal.ofReal (Real.sqrt 2 *
        statTV (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂)) :=
      (ENNReal.ofReal_toReal hne_top_μ) ▸ ENNReal.ofReal_le_ofReal
        (wassersteinEDist_one_empiricalMean_le_statTV n ω₁ ω₂ hα₁ hα₂)
    have h3 := wassersteinEDist_one_empiricalMean_mixingMeasure_le hn ω₂ hα₂
    have hst := statTV_nonneg (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂)
    rw [ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _),
      ENNReal.ofReal_add (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hst)]
    exact htri1.trans ((add_le_add le_rfl htri2).trans
      ((add_assoc _ _ _).symm.trans_le (add_le_add (add_le_add h1 h2) h3)))
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).sqrt
  have hrhs0 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 / (n : ℝ)) + Real.sqrt 2 *
      statTV (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂) +
      Real.sqrt (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (hsqrt.add (tendsto_const_nhds.mul htend)).add hsqrt
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.sqrt (1 / (n : ℝ)) + Real.sqrt 2 *
      statTV (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂) +
      Real.sqrt (1 / (n : ℝ)))) Filter.atTop (nhds 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hrhs0
  exact TauCeti.eq_of_wassersteinEDist_eq_zero one_ne_zero ν₁ ν₂
    (le_antisymm (ge_of_tendsto hrhs (Filter.eventually_atTop.mpr ⟨1, hbound⟩)) bot_le)

/-- Equal mixing measures induce identical `modelDocMeasure n` (hence `statTV = 0`) for every
document length `n`. -/
theorem statTV_modelDocMeasure_eq_zero_of_mixingMeasure_eq {K₁ K₂ V : ℕ}
    {T₁ : DRT (Fin K₁)} {T₂ : DRT (Fin K₂)} (ω₁ : FixedTreeParam T₁ V)
    (ω₂ : FixedTreeParam T₂ V) {α₁ : T₁.Leaf → ℝ} {α₂ : T₂.Leaf → ℝ}
    (hmix : mixingMeasure ω₁ α₁ = mixingMeasure ω₂ α₂) (n : ℕ) :
    statTV (modelDocMeasure n ω₁ α₁) (modelDocMeasure n ω₂ α₂) = 0 := by
  rw [show modelDocMeasure n ω₁ α₁ = modelDocMeasure n ω₂ α₂ by
    simp only [modelDocMeasure_def, modelDocPMF_def, hmix], statTV_self]

private lemma componentMixingMeasure_eq_of_pathVertexFinset_eq {K₁ K₂ V : ℕ}
    {T₁ : DRT (Fin K₁)} {T₂ : DRT (Fin K₂)} (ρ₁ : TopicMap K₁ V) (ρ₂ : TopicMap K₂ V)
    (e : Fin K₁ ≃ Fin K₂) (he : ∀ v : Fin K₁, ρ₂ (e v) = ρ₁ v) (l₁ : T₁.Leaf) (l₂ : T₂.Leaf)
    (hpath : e '' (T₁.pathVertexFinset l₁.1 : Set (Fin K₁)) =
      (T₂.pathVertexFinset l₂.1 : Set (Fin K₂))) (a : ℝ) :
    componentMixingMeasure T₁ ρ₁ l₁ a = componentMixingMeasure T₂ ρ₂ l₂ a := by
  classical
  have hcard : T₁.pathLength l₁.1 = T₂.pathLength l₂.1 := by
    rw [← T₁.pathVertexFinset_card_eq_pathLength, ← T₂.pathVertexFinset_card_eq_pathLength]
    have himg : (T₁.pathVertexFinset l₁.1).image e = T₂.pathVertexFinset l₂.1 := by
      ext u'; have hmem := Set.ext_iff.mp hpath u'
      simp only [Set.mem_image, Finset.mem_coe, DRT.mem_pathVertexFinset_iff] at hmem
      simpa [Finset.mem_image, DRT.mem_pathVertexFinset_iff] using hmem
    rw [← himg, Finset.card_image_of_injective _ e.injective]
  have hmem (j : Fin (T₁.pathLength l₁.1)) :
      ∃ j' : Fin (T₂.pathLength l₂.1), T₂.pathVertex l₂.1 j' = e (T₁.pathVertex l₁.1 j) := by
    have hu : e (T₁.pathVertex l₁.1 j) ∈ T₂.pathVertexList l₂.1 := by
      rw [← T₂.mem_pathVertexFinset_iff, ← Finset.mem_coe, ← hpath]
      exact ⟨T₁.pathVertex l₁.1 j,
        Finset.mem_coe.mpr (T₁.mem_pathVertexFinset_iff.mpr (T₁.pathVertex_mem l₁.1 j)), rfl⟩
    exact (Set.ext_iff.mp (T₂.range_pathVertex l₂.1) _).mpr hu
  choose f hf using hmem
  let τ : Fin (T₁.pathLength l₁.1) ≃ Fin (T₂.pathLength l₂.1) := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun j₁ j₂ h ↦
      pathVertex_injective T₁ l₁.1 (e.injective ((hf j₁).symm.trans
        ((congrArg (T₂.pathVertex l₂.1) h).trans (hf j₂)))), by simp [hcard]⟩)
  by_cases ha : 0 < a
  · have _ : Nonempty (Fin (T₁.pathLength l₁.1)) := Fin.pos_iff_nonempty.mp (T₁.pathLength_pos l₁.1)
    have _ : Nonempty (Fin (T₂.pathLength l₂.1)) := Fin.pos_iff_nonempty.mp (T₂.pathLength_pos l₂.1)
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (T₂.pathLength l₂.1) ↦ gammaMeasure a 1) τ
    have hnorm_comm (x : Fin (T₁.pathLength l₁.1) → ℝ) :
        (componentLinearMap T₂ ρ₂ l₂)
          (dirichletNormalize (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ x)) =
        (componentLinearMap T₁ ρ₁ l₁) (dirichletNormalize x) := by
      let eqv := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ
      have hτ (j) : eqv x (τ j) = x j := Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) τ x j
      have hsum : ∑ j', eqv x j' = ∑ j, x j := by
        rw [← Equiv.sum_comp τ (fun j' ↦ eqv x j')]; exact Finset.sum_congr rfl fun j _ ↦ hτ j
      rw [componentLinearMap_apply, componentLinearMap_apply, ← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show dirichletNormalize (eqv x) (τ j) = dirichletNormalize x j by
        simp only [dirichletNormalize_apply, hsum, hτ j],
        show T₂.pathVertex l₂.1 (τ j) = T₂.pathVertex l₂.1 (f j) from rfl, hf j, he]
    rw [componentMixingMeasure_def, componentMixingMeasure_def,
      dirichletMeasure_of_pos (fun _ ↦ ha), dirichletMeasure_of_pos (fun _ ↦ ha),
      Measure.map_map (componentLinearMap T₁ ρ₁ l₁).continuous.measurable
        measurable_dirichletNormalize,
      Measure.map_map (componentLinearMap T₂ ρ₂ l₂).continuous.measurable
        measurable_dirichletNormalize, ← hmp.map_eq,
      Measure.map_map ((componentLinearMap T₂ ρ₂ l₂).continuous.measurable.comp
        measurable_dirichletNormalize) (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ).measurable]
    exact (Measure.map_congr (Filter.Eventually.of_forall hnorm_comm)).symm
  · rw [componentMixingMeasure_def, componentMixingMeasure_def,
      dirichletMeasure_eq_zero_of_invalid, dirichletMeasure_eq_zero_of_invalid,
      Measure.map_zero, Measure.map_zero]
    · rintro ⟨_, hpos⟩; exact ha (hpos ⟨0, T₂.pathLength_pos l₂.1⟩)
    · rintro ⟨_, hpos⟩; exact ha (hpos ⟨0, T₁.pathLength_pos l₁.1⟩)

/-- Under `(A1)` on both models and common `α₀`, `augTreeHausdorff ω ω' = 0` implies
`mixingMeasure ω (fun _ ↦ α₀) = mixingMeasure ω' (fun _ ↦ α₀)`. -/
theorem augTreeHausdorff_eq_zero_imp_mixingMeasure_eq {I V : ℕ} (ω ω' : ModelParam I V)
    (hA1 : AssumpA1 ω.tree ω.topicMap) (hA1' : AssumpA1 ω'.tree ω'.topicMap)
    (hzero : augTreeHausdorff ω ω' = 0) (α₀ : ℝ) :
    mixingMeasure ω.toFixedTreeParam (fun _ ↦ α₀) =
      mixingMeasure ω'.toFixedTreeParam (fun _ ↦ α₀) := by
  classical
  obtain ⟨_, e, he_eq, σ, hpath, hwt⟩ :=
    (augTreeHausdorff_eq_zero_iff_topicHierarchy ω ω' hA1 hA1').mp hzero
  simp only [mixingMeasure_def, ModelParam.toFixedTreeParam_topicMap,
    ModelParam.toFixedTreeParam_pathProb]
  refine Finset.sum_bijective σ (Equiv.bijective σ) (fun l ↦ by simp) fun l _ ↦ ?_
  rw [← hwt l, componentMixingMeasure_eq_of_pathVertexFinset_eq ω.topicMap ω'.topicMap e he_eq
    l (σ l) (hpath l) α₀]

end EmpiricalMeanConvergence

/-! ### 3. Affine-Null and Support Polytope Recovery -/

section SupportRecovery

private lemma componentMixingMeasure_affineSubspace_eq_zero_length_one {K V : ℕ}
    (T : DRT (Fin K)) (ρ : TopicMap K V) (l : T.Leaf) {α : ℝ} (hα : 0 < α)
    (hlen : T.pathLength l.1 = 1) {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin V))}
    (hnot : ¬ componentPolytope T ρ l ⊆ (A : Set (EuclideanSpace ℝ (Fin V)))) :
    componentMixingMeasure T ρ l α (A : Set (EuclideanSpace ℝ (Fin V))) = 0 := by
  have hcard : Fintype.card (Fin (T.pathLength l.1)) = 1 := by simp [hlen]
  let i₀ : Fin (T.pathLength l.1) := ⟨0, T.pathLength_pos l.1⟩
  have hnotA : ρ (T.pathVertex l.1 i₀) ∉ (A : Set (EuclideanSpace ℝ (Fin V))) := fun hmem ↦
    hnot <| componentPolytope_def T ρ l ▸ convexHull_min (fun θ hθ ↦ by
      rw [componentVertices_def] at hθ; obtain ⟨j, rfl⟩ := hθ
      exact (Fin.ext (by omega) : j = i₀) ▸ hmem) A.convex
  have hval : componentLinearMap T ρ l ((EuclideanSpace.equiv _ ℝ).symm fun _ ↦ (1 : ℝ)) =
      ρ (T.pathVertex l.1 i₀) := by
    rw [componentLinearMap_apply, Finset.sum_eq_single i₀
      (fun j _ hj ↦ absurd (Fin.ext (by omega) : j = i₀) hj) (by simp)]; simp
  rw [componentMixingMeasure_def,
    TauCeti.Probability.dirichletMeasure_eq_dirac_of_card_eq_one (fun _ ↦ hα) hcard,
    Measure.map_dirac' (componentLinearMap T ρ l).continuous.measurable, hval,
    Measure.dirac_apply' _ (Convex.isClosed_affineSubspace A).measurableSet]
  simp [hnotA]

/-- If `componentPolytope T ρ l` is not contained in an affine subspace `A`, then
`componentMixingMeasure T ρ l α` gives measure `0` to `A`. -/
theorem componentMixingMeasure_affineSubspace_eq_zero {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) {α : ℝ} (hα : 0 < α)
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin V))}
    (hnot : ¬ componentPolytope T ρ l ⊆ (A : Set (EuclideanSpace ℝ (Fin V)))) :
    componentMixingMeasure T ρ l α (A : Set (EuclideanSpace ℝ (Fin V))) = 0 := by
  classical
  rcases Nat.lt_or_ge (T.pathLength l.1) 2 with hlt | _
  · exact componentMixingMeasure_affineSubspace_eq_zero_length_one T ρ l hα
      (by have := T.pathLength_pos l.1; omega) hnot
  · let i₀ : Fin (T.pathLength l.1) := ⟨0, T.pathLength_pos l.1⟩
    let Φlin : ({i : Fin (T.pathLength l.1) // i ≠ i₀} → ℝ) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin V) :=
      { toFun := fun x ↦ ∑ j : {i // i ≠ i₀},
          x j • (ρ (T.pathVertex l.1 j.1) - ρ (T.pathVertex l.1 i₀))
        map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    let Φ : ({i : Fin (T.pathLength l.1) // i ≠ i₀} → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin V) :=
      { toFun := fun x ↦ ρ (T.pathVertex l.1 i₀) + Φlin x
        linear := Φlin, map_vadd' := fun p v ↦ by simp only [vadd_eq_add, map_add]; abel }
    have hΦ_eq (x) : Φ x = componentLinearMap T ρ l (dirichletChart i₀ x) := by
      rw [componentLinearMap_apply, Fintype.sum_eq_add_sum_subtype_ne
        (fun i ↦ dirichletChart i₀ x i • ρ (T.pathVertex l.1 i)) i₀]
      simp only [dirichletChart_apply_self, dirichletChart_apply_coe, Φ, Φlin,
        AffineMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, sub_smul, smul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_smul, one_smul]; abel
    have hcomap_ne_top : A.comap Φ ≠ ⊤ := fun htop ↦ hnot <|
      componentPolytope_def T ρ l ▸ convexHull_min (fun θ hθ ↦ by
        have hmem_all (x) : Φ x ∈ (A : Set (EuclideanSpace ℝ (Fin V))) := by
          change x ∈ A.comap Φ; rw [htop]; exact AffineSubspace.mem_top ℝ _ x
        rw [componentVertices_def] at hθ; obtain ⟨k, rfl⟩ := hθ
        by_cases hk : k = i₀
        · simpa [hk, Φ, Φlin] using hmem_all 0
        · let j : {i : Fin (T.pathLength l.1) // i ≠ i₀} := ⟨k, hk⟩
          have hval : Φ (Pi.single j 1) = ρ (T.pathVertex l.1 k) := by
            simp only [Φ, Φlin, AffineMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj']) (by simp)]; simp [j]
          dsimp only; rw [← hval]; exact hmem_all (Pi.single j 1)) A.convex
    have hvol_zero := Measure.addHaar_affineSubspace
      (volume : Measure ({i : Fin (T.pathLength l.1) // i ≠ i₀} → ℝ)) (A.comap Φ) hcomap_ne_top
    rw [componentMixingMeasure_def,
      dirichletMeasure_eq_map_withDensity_dirichletChartPDF (fun _ ↦ hα) i₀,
      Measure.map_map (componentLinearMap T ρ l).continuous.measurable measurable_dirichletChart,
      show (componentLinearMap T ρ l) ∘ (dirichletChart i₀) = Φ from
        funext fun x ↦ (hΦ_eq x).symm,
      Measure.map_apply Φ.continuous_of_finiteDimensional.measurable
        (Convex.isClosed_affineSubspace A).measurableSet]
    exact withDensity_absolutelyContinuous _ _ hvol_zero

/-- For any point `η ∈ componentPolytope T ρ l` and radius `ε > 0`, `componentMixingMeasure`
gives positive mass to `Metric.ball η ε`. -/
theorem componentMixingMeasure_ball_pos {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) {α : ℝ} (hα : 0 < α) {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ componentPolytope T ρ l) {ε : ℝ} (hε : 0 < ε) :
    0 < componentMixingMeasure T ρ l α (Metric.ball η ε) := by
  let J := T.pathLength l.1; have hJ : 1 ≤ J := T.pathLength_pos l.1
  let θ : Fin J → EuclideanSpace ℝ (Fin V) := fun j ↦ ρ (T.pathVertex l.1 j)
  have hθ_bd (j) : ‖θ j‖ ≤ 1 := by
    have hs := (Metric.mem_euclideanStdSimplex_iff).mp (ρ.mem_simplex (T.pathVertex l.1 j))
    exact (Metric.norm_le_sum_abs _).trans_eq <|
      (Finset.sum_congr rfl fun v _ ↦ abs_of_nonneg (hs.1 v)).trans hs.2
  have hη_hull : η ∈ convexHull ℝ (Set.range θ) := by
    rwa [componentPolytope_def, componentVertices_def] at hη
  let ε' := min ε (1 / (J : ℝ))
  have hε' : 0 < ε' := lt_min hε (div_pos zero_lt_one (Nat.cast_pos.mpr hJ))
  have hlb := ProbabilityTheory.map_dirichletLinearMap_ball_ge hJ θ zero_lt_one hθ_bd hα hη_hull
    hε' (min_le_right _ _)
  have hpos_c : 0 < dirichletSmallBallConst J (Convex.affineDim (convexHull ℝ (Set.range θ)))
      α 1 * ε' ^ dirichletBallExponent J (Convex.affineDim (convexHull ℝ (Set.range θ))) α :=
    mul_pos (dirichletSmallBallConst_pos hJ _ hα 1) (Real.rpow_pos_of_pos hε' _)
  have hmap_eq : componentMixingMeasure T ρ l α =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin J ↦ α)).map (dirichletLinearMap θ) :=
    componentMixingMeasure_def T ρ l α ▸ Measure.map_congr (Filter.Eventually.of_forall fun β ↦ by
      rw [componentLinearMap_apply, dirichletLinearMap_apply])
  rw [hmap_eq]; exact (ENNReal.ofReal_pos.mpr hpos_c).trans_le
    (hlb.trans (measure_mono (Metric.ball_subset_ball (min_le_left _ _))))

private lemma componentPolytope_subset_of_componentMixingMeasure_le {K₁ K₂ V : ℕ}
    {T₁ : DRT (Fin K₁)} {T₂ : DRT (Fin K₂)} (ρ₁ : TopicMap K₁ V) (ρ₂ : TopicMap K₂ V)
    (l₁ : T₁.Leaf) (l₂ : T₂.Leaf) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) {c₁ c₂ : ℝ≥0∞} (hc₁ : c₁ ≠ 0)
    (hle : c₁ • componentMixingMeasure T₁ ρ₁ l₁ α₁ ≤
      c₂ • componentMixingMeasure T₂ ρ₂ l₂ α₂) :
    componentPolytope T₁ ρ₁ l₁ ⊆ componentPolytope T₂ ρ₂ l₂ := by
  intro η hη
  rw [← (isCompact_componentPolytope T₂ ρ₂ l₂).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hpos1 : 0 < (c₁ • componentMixingMeasure T₁ ρ₁ l₁ α₁) (Metric.ball η ε) := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos hc₁ (componentMixingMeasure_ball_pos T₁ ρ₁ l₁ hα₁ hη hε).ne'
  have hpos2 : componentMixingMeasure T₂ ρ₂ l₂ α₂ (Metric.ball η ε) ≠ 0 := fun hz ↦
    absurd ((hle (Metric.ball η ε)).trans_eq (by simp [hz])) (not_le.mpr hpos1)
  have hnull := ae_iff.mp (ae_mem_componentPolytope_componentMixingMeasure T₂ ρ₂ l₂ α₂)
  by_contra hnot; push Not at hnot
  exact absurd (measure_mono_null (t := (componentPolytope T₂ ρ₂ l₂)ᶜ) (fun y hy hmem ↦ by
    linarith [Metric.mem_ball'.mp hy, hnot y hmem]) hnull) hpos2

/-- Equal component mixing measures with positive parameters have identical component
polytopes. -/
theorem componentPolytope_eq_of_componentMixingMeasure_eq {K₁ K₂ V : ℕ}
    {T₁ : DRT (Fin K₁)} {T₂ : DRT (Fin K₂)} (ρ₁ : TopicMap K₁ V) (ρ₂ : TopicMap K₂ V)
    (l₁ : T₁.Leaf) (l₂ : T₂.Leaf) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (heq : componentMixingMeasure T₁ ρ₁ l₁ α₁ = componentMixingMeasure T₂ ρ₂ l₂ α₂) :
    componentPolytope T₁ ρ₁ l₁ = componentPolytope T₂ ρ₂ l₂ :=
  le_antisymm (componentPolytope_subset_of_componentMixingMeasure_le ρ₁ ρ₂ l₁ l₂ hα₁ one_ne_zero
      (by rw [one_smul, one_smul, heq]))
    (componentPolytope_subset_of_componentMixingMeasure_le ρ₂ ρ₁ l₂ l₁ hα₂ one_ne_zero
      (by rw [one_smul, one_smul, heq]))

end SupportRecovery

/-! ### 4. Finite-Mixture Peeling, Theorems 1–2, and Sharp Repairs -/

section PeelingAndIdentifiability

private lemma restrict_finsetSum {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (B : Set α) : (∑ i ∈ s, μ i).restrict B = ∑ i ∈ s, (μ i).restrict B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Measure.restrict_add, ih, Finset.sum_insert hi]

private lemma measure_add_cancel_left_of_isFiniteMeasure {α : Type*} [MeasurableSpace α]
    {μ ν₁ ν₂ : Measure α} [IsFiniteMeasure μ] (h : μ + ν₁ = μ + ν₂) : ν₁ = ν₂ := by
  ext s hs; exact (ENNReal.add_right_inj (measure_ne_top μ s)).mp
    (by simpa [add_apply] using congrArg (fun m : Measure α ↦ m s) h)

private lemma not_subset_affineSpan_of_min_affineDim {K V : ℕ} {T : DRT (Fin K)}
    {ρ : TopicMap K V} (hB1 : AssumpB1 T ρ) {s : Finset T.Leaf} {l₀ l : T.Leaf}
    (hl : l ∈ s) (hle : ∀ x ∈ s,
      Convex.affineDim (componentPolytope T ρ l₀) ≤ Convex.affineDim (componentPolytope T ρ x))
    (hne : l ≠ l₀) : ¬ componentPolytope T ρ l ⊆
      (affineSpan ℝ (componentPolytope T ρ l₀) : Set (EuclideanSpace ℝ (Fin V))) := by
  intro hsub; have hspan_le := affineSpan_le.mpr hsub
  have hdir_le := AffineSubspace.direction_le hspan_le
  have hdim_eq : Convex.affineDim (componentPolytope T ρ l) =
      Convex.affineDim (componentPolytope T ρ l₀) := le_antisymm (by
    rw [Convex.affineDim_eq_finrank_direction_affineSpan,
      Convex.affineDim_eq_finrank_direction_affineSpan]; exact Submodule.finrank_mono hdir_le)
    (hle l hl)
  have hdir_eq := Submodule.eq_of_le_of_finrank_eq hdir_le (by
    rwa [← Convex.affineDim_eq_finrank_direction_affineSpan,
      ← Convex.affineDim_eq_finrank_direction_affineSpan])
  obtain ⟨η, hη⟩ := componentPolytope_nonempty T ρ l
  exact (assumpB1_iff.mp hB1) hne hdim_eq (AffineSubspace.ext_of_direction_eq hdir_eq
    ⟨η, subset_affineSpan ℝ _ hη, hspan_le (subset_affineSpan ℝ _ hη)⟩)

private lemma restrict_smul_componentMixingMeasure_eq_zero {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) {α : ℝ} (hα : 0 < α) (w : ℝ)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin V)))
    (h : w ≤ 0 ∨ ¬ componentPolytope T ρ l ⊆ (A : Set (EuclideanSpace ℝ (Fin V)))) :
    (ENNReal.ofReal w • componentMixingMeasure T ρ l α).restrict (A : Set _) = 0 := by
  rcases h with hw | hnot
  · rw [ENNReal.ofReal_of_nonpos hw, zero_smul, Measure.restrict_zero]
  · rw [Measure.restrict_smul, Measure.restrict_eq_zero.mpr
      (componentMixingMeasure_affineSubspace_eq_zero T ρ l hα hnot), smul_zero]

private lemma restrict_smul_componentMixingMeasure_eq_self {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) (α w : ℝ)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin V)))
    (hsub : componentPolytope T ρ l ⊆ (A : Set (EuclideanSpace ℝ (Fin V)))) :
    (ENNReal.ofReal w • componentMixingMeasure T ρ l α).restrict (A : Set _) =
      ENNReal.ofReal w • componentMixingMeasure T ρ l α := by
  rw [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem]
  exact (ae_mem_componentPolytope_componentMixingMeasure T ρ l α).mono fun _ h ↦ hsub h

private lemma peeling_step_data {K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)} {T₂ : DRT (Fin K₂)}
    (ρ₁ : TopicMap K₁ V) (ρ₂ : TopicMap K₂ V) (hB1 : AssumpB1 T₁ ρ₁)
    {α₁ : T₁.Leaf → ℝ} {α₂ : T₂.Leaf → ℝ} (hα₁ : ∀ l, 0 < α₁ l) (hα₂ : ∀ l, 0 < α₂ l)
    {w₁ : T₁.Leaf → ℝ} {w₂ : T₂.Leaf → ℝ} {s : Finset T₁.Leaf} {s' : Finset T₂.Leaf}
    (hs_ne : s.Nonempty) (hw₁ : ∀ l ∈ s, 0 < w₁ l)
    (hmix : ∑ l ∈ s, ENNReal.ofReal (w₁ l) • componentMixingMeasure T₁ ρ₁ l (α₁ l) =
      ∑ l' ∈ s', ENNReal.ofReal (w₂ l') • componentMixingMeasure T₂ ρ₂ l' (α₂ l')) :
    ∃ (l₀ : T₁.Leaf) (t' : Finset T₂.Leaf), l₀ ∈ s ∧ t' ⊆ s' ∧ t'.Nonempty ∧
      ENNReal.ofReal (w₁ l₀) • componentMixingMeasure T₁ ρ₁ l₀ (α₁ l₀) =
        ∑ l' ∈ t', ENNReal.ofReal (w₂ l') • componentMixingMeasure T₂ ρ₂ l' (α₂ l') ∧
      ∑ l ∈ s.erase l₀, ENNReal.ofReal (w₁ l) • componentMixingMeasure T₁ ρ₁ l (α₁ l) =
        ∑ l' ∈ s' \ t', ENNReal.ofReal (w₂ l') • componentMixingMeasure T₂ ρ₂ l' (α₂ l') := by
  classical
  obtain ⟨l₀, hl₀, hmin⟩ := s.exists_min_image
    (fun l ↦ Convex.affineDim (componentPolytope T₁ ρ₁ l)) hs_ne
  let A₀ := affineSpan ℝ (componentPolytope T₁ ρ₁ l₀)
  let p : T₂.Leaf → Prop := fun l' ↦
    0 < w₂ l' ∧ componentPolytope T₂ ρ₂ l' ⊆ (A₀ : Set (EuclideanSpace ℝ (Fin V)))
  let t' := s'.filter p
  have hLHS : (∑ l ∈ s, ENNReal.ofReal (w₁ l) • componentMixingMeasure T₁ ρ₁ l (α₁ l)).restrict
      (A₀ : Set _) = ENNReal.ofReal (w₁ l₀) • componentMixingMeasure T₁ ρ₁ l₀ (α₁ l₀) := by
    rw [restrict_finsetSum, Finset.sum_eq_single l₀]
    · exact restrict_smul_componentMixingMeasure_eq_self T₁ ρ₁ l₀ (α₁ l₀) (w₁ l₀) A₀
        (subset_affineSpan ℝ _)
    · exact fun l hl hne ↦ restrict_smul_componentMixingMeasure_eq_zero T₁ ρ₁ l (hα₁ l) (w₁ l) A₀
        (.inr (not_subset_affineSpan_of_min_affineDim hB1 hl hmin hne))
    · exact fun h ↦ absurd hl₀ h
  have hRHS : (∑ l' ∈ s', ENNReal.ofReal (w₂ l') • componentMixingMeasure T₂ ρ₂ l'
      (α₂ l')).restrict (A₀ : Set _) =
      ∑ l' ∈ t', ENNReal.ofReal (w₂ l') • componentMixingMeasure T₂ ρ₂ l' (α₂ l') := by
    rw [restrict_finsetSum, ← Finset.sum_filter_add_sum_filter_not s' p fun l' ↦
      (ENNReal.ofReal (w₂ l') • componentMixingMeasure T₂ ρ₂ l' (α₂ l')).restrict (A₀ : Set _)]
    rw [Finset.sum_congr rfl fun l' hl' ↦ restrict_smul_componentMixingMeasure_eq_self T₂ ρ₂ l'
        (α₂ l') (w₂ l') A₀ (Finset.mem_filter.mp hl').2.2,
      Finset.sum_eq_zero fun l' hl' ↦ restrict_smul_componentMixingMeasure_eq_zero T₂ ρ₂ l'
        (hα₂ l') (w₂ l') A₀ (not_and_or.mp (Finset.mem_filter.mp hl').2 |>.imp not_lt.mp id),
      add_zero]
  have hcomp_eq : ENNReal.ofReal (w₁ l₀) • componentMixingMeasure T₁ ρ₁ l₀ (α₁ l₀) =
      ∑ l' ∈ t', ENNReal.ofReal (w₂ l') • componentMixingMeasure T₂ ρ₂ l' (α₂ l') :=
    hLHS.symm.trans ((congrArg (Measure.restrict · (A₀ : Set _)) hmix).trans hRHS)
  have ht'_ne : t'.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h0_eq : (ENNReal.ofReal (w₁ l₀) • componentMixingMeasure T₁ ρ₁ l₀ (α₁ l₀))
        Set.univ = 0 := by rw [hcomp_eq, h0, Finset.sum_empty]; rfl
    have _ := isProbabilityMeasure_componentMixingMeasure T₁ ρ₁ l₀ (hα₁ l₀)
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.ofReal_eq_zero] at h0_eq
    linarith [hw₁ l₀ hl₀]
  have hrem_eq :
      ∑ l ∈ s.erase l₀, ENNReal.ofReal (w₁ l) • componentMixingMeasure T₁ ρ₁ l (α₁ l) =
        ∑ l' ∈ s' \ t', ENNReal.ofReal (w₂ l') • componentMixingMeasure T₂ ρ₂ l' (α₂ l') := by
    have _ := isFiniteMeasure_componentMixingMeasure T₁ ρ₁ l₀ (α₁ l₀)
    have _ : IsFiniteMeasure (ENNReal.ofReal (w₁ l₀) •
        componentMixingMeasure T₁ ρ₁ l₀ (α₁ l₀)) :=
      ⟨by simp [smul_apply, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)]⟩
    refine measure_add_cancel_left_of_isFiniteMeasure
      (μ := ENNReal.ofReal (w₁ l₀) • componentMixingMeasure T₁ ρ₁ l₀ (α₁ l₀)) ?_
    rw [Finset.add_sum_erase s
        (fun l ↦ ENNReal.ofReal (w₁ l) • componentMixingMeasure T₁ ρ₁ l (α₁ l)) hl₀,
      hmix, ← Finset.sum_sdiff (Finset.filter_subset p s'),
      add_comm (∑ l' ∈ s' \ t', _), hcomp_eq]
  exact ⟨l₀, t', hl₀, Finset.filter_subset p s', ht'_ne, hcomp_eq, hrem_eq⟩

private lemma peeling_card_le_aux {K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)} {T₂ : DRT (Fin K₂)}
    (ρ₁ : TopicMap K₁ V) (ρ₂ : TopicMap K₂ V) (hB1 : AssumpB1 T₁ ρ₁)
    {α₁ : T₁.Leaf → ℝ} {α₂ : T₂.Leaf → ℝ} (hα₁ : ∀ l, 0 < α₁ l) (hα₂ : ∀ l, 0 < α₂ l)
    {w₁ : T₁.Leaf → ℝ} {w₂ : T₂.Leaf → ℝ} :
    ∀ (n : ℕ) (s : Finset T₁.Leaf) (s' : Finset T₂.Leaf),
      s.card = n → (∀ l ∈ s, 0 < w₁ l) →
      (∑ l ∈ s, ENNReal.ofReal (w₁ l) • componentMixingMeasure T₁ ρ₁ l (α₁ l) =
        ∑ l' ∈ s', ENNReal.ofReal (w₂ l') • componentMixingMeasure T₂ ρ₂ l' (α₂ l')) →
      s.card ≤ s'.card
  | 0, s, _, hn, _, _ => by simp [hn]
  | n + 1, s, s', hn, hw₁, hmix => by
    obtain ⟨l₀, t', hl₀, ht'_sub, ht'_ne, _, hrem⟩ := peeling_step_data ρ₁ ρ₂ hB1 hα₁ hα₂
      (Finset.card_pos.mp (hn ▸ Nat.succ_pos n)) hw₁ hmix
    have hcard_erase : (s.erase l₀).card = n := by
      rw [Finset.card_erase_of_mem hl₀, hn, Nat.add_sub_cancel]
    have hih := peeling_card_le_aux ρ₁ ρ₂ hB1 hα₁ hα₂ n (s.erase l₀) (s' \ t') hcard_erase
      (fun l hl ↦ hw₁ l (Finset.erase_subset l₀ s hl)) hrem
    have hcard_sdiff := Finset.card_sdiff_of_subset ht'_sub
    have ht'_pos := ht'_ne.card_pos; have ht'_le := Finset.card_le_card ht'_sub
    rw [hcard_erase, hcard_sdiff] at hih; omega

private lemma peeling_fixed_card_aux {K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)} {T₂ : DRT (Fin K₂)}
    (ρ₁ : TopicMap K₁ V) (ρ₂ : TopicMap K₂ V) (hB1 : AssumpB1 T₁ ρ₁)
    {α₁ : T₁.Leaf → ℝ} {α₂ : T₂.Leaf → ℝ} (hα₁ : ∀ l, 0 < α₁ l) (hα₂ : ∀ l, 0 < α₂ l)
    {w₁ : T₁.Leaf → ℝ} {w₂ : T₂.Leaf → ℝ} :
    ∀ (n : ℕ) (s : Finset T₁.Leaf) (s' : Finset T₂.Leaf),
      s.card = n → s'.card ≤ s.card → (∀ l ∈ s, 0 < w₁ l) → (∀ l' ∈ s', 0 ≤ w₂ l') →
      (∑ l ∈ s, ENNReal.ofReal (w₁ l) • componentMixingMeasure T₁ ρ₁ l (α₁ l) =
        ∑ l' ∈ s', ENNReal.ofReal (w₂ l') • componentMixingMeasure T₂ ρ₂ l' (α₂ l')) →
      ∃ f : T₁.Leaf → T₂.Leaf, Set.BijOn f (s : Set T₁.Leaf) (s' : Set T₂.Leaf) ∧
        ∀ l ∈ s, componentMixingMeasure T₁ ρ₁ l (α₁ l) =
          componentMixingMeasure T₂ ρ₂ (f l) (α₂ (f l)) ∧
          componentPolytope T₁ ρ₁ l = componentPolytope T₂ ρ₂ (f l) ∧ w₁ l = w₂ (f l)
  | 0, s, s', hn, hle, _, _, _ => by
    have hs0 : s = ∅ := Finset.card_eq_zero.mp hn
    have hs'0 : s' = ∅ := Finset.card_eq_zero.mp (by omega)
    have _ := T₂.leaf_nonempty
    exact ⟨fun _ ↦ Classical.arbitrary T₂.Leaf, by simp [hs0, hs'0], fun l hl ↦ by simp [hs0] at hl⟩
  | n + 1, s, s', hn, hle, hw₁, hw₂, hmix => by
    classical
    obtain ⟨l₀, t', hl₀, ht'_sub, ht'_ne, hcomp_eq, hrem⟩ := peeling_step_data ρ₁ ρ₂ hB1 hα₁ hα₂
      (Finset.card_pos.mp (hn ▸ Nat.succ_pos n)) hw₁ hmix
    have hcard_erase : (s.erase l₀).card = n := by
      rw [Finset.card_erase_of_mem hl₀, hn, Nat.add_sub_cancel]
    have hle_rem := peeling_card_le_aux ρ₁ ρ₂ hB1 hα₁ hα₂ n (s.erase l₀) (s' \ t') hcard_erase
      (fun l hl ↦ hw₁ l (Finset.erase_subset l₀ s hl)) hrem
    have hcard_sdiff := Finset.card_sdiff_of_subset ht'_sub
    have ht'_pos := ht'_ne.card_pos; have ht'_le := Finset.card_le_card ht'_sub
    rw [hcard_erase, hcard_sdiff] at hle_rem; rw [hn] at hle
    obtain ⟨l'₀, ht'_sing⟩ := Finset.card_eq_one.mp (by omega : t'.card = 1)
    have hl'₀ : l'₀ ∈ s' := ht'_sub (ht'_sing ▸ Finset.mem_singleton_self l'₀)
    rw [ht'_sing, Finset.sum_singleton] at hcomp_eq
    rw [ht'_sing, Finset.sdiff_singleton_eq_erase] at hrem
    have hw_eq : w₁ l₀ = w₂ l'₀ := by
      have _ := isProbabilityMeasure_componentMixingMeasure T₁ ρ₁ l₀ (hα₁ l₀)
      have _ := isProbabilityMeasure_componentMixingMeasure T₂ ρ₂ l'₀ (hα₂ l'₀)
      have huniv := congrArg (· Set.univ) hcomp_eq
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one] at huniv
      exact (ENNReal.ofReal_eq_ofReal_iff (hw₁ l₀ hl₀).le (hw₂ l'₀ hl'₀)).mp huniv
    have hG_eq : componentMixingMeasure T₁ ρ₁ l₀ (α₁ l₀) =
        componentMixingMeasure T₂ ρ₂ l'₀ (α₂ l'₀) := by
      have hpos : ENNReal.ofReal (w₁ l₀) ≠ 0 := (ENNReal.ofReal_pos.mpr (hw₁ l₀ hl₀)).ne'
      ext B hB; have hB_eq := congrArg (· B) hcomp_eq
      simp only [smul_apply, smul_eq_mul, ← hw_eq] at hB_eq
      exact (ENNReal.mul_right_inj hpos ENNReal.ofReal_ne_top).mp hB_eq
    have hS_eq := componentPolytope_eq_of_componentMixingMeasure_eq ρ₁ ρ₂ l₀ l'₀
      (hα₁ l₀) (hα₂ l'₀) hG_eq
    have hcard_s'_erase : (s'.erase l'₀).card ≤ (s.erase l₀).card := by
      rw [Finset.card_erase_of_mem hl'₀, Finset.card_erase_of_mem hl₀]; omega
    obtain ⟨f, hbij, hprop⟩ := peeling_fixed_card_aux ρ₁ ρ₂ hB1 hα₁ hα₂ n (s.erase l₀)
      (s'.erase l'₀) hcard_erase hcard_s'_erase (fun l hl ↦ hw₁ l (Finset.erase_subset l₀ s hl))
      (fun l' hl' ↦ hw₂ l' (Finset.erase_subset l'₀ s' hl')) hrem
    refine ⟨fun l ↦ if l = l₀ then l'₀ else f l, ⟨fun l hl ↦ ?_, fun l₁ hl₁ l₂ hl₂ heq ↦ ?_,
      fun l' hl' ↦ ?_⟩, fun l hl ↦ ?_⟩
    · by_cases h : l = l₀ <;> [simp [h, hl'₀];
        simpa [h] using Finset.erase_subset l'₀ s' (hbij.mapsTo (Finset.mem_erase.mpr ⟨h, hl⟩))]
    · by_cases h₁ : l₁ = l₀ <;> by_cases h₂ : l₂ = l₀
      · exact h₁.trans h₂.symm
      · simp only [h₁, ↓reduceIte, h₂] at heq
        exact absurd heq.symm (Finset.mem_erase.mp (hbij.mapsTo (Finset.mem_erase.mpr ⟨h₂, hl₂⟩))).1
      · simp only [h₁, ↓reduceIte, h₂] at heq
        exact absurd heq (Finset.mem_erase.mp (hbij.mapsTo (Finset.mem_erase.mpr ⟨h₁, hl₁⟩))).1
      · simp only [h₁, ↓reduceIte, h₂] at heq
        exact hbij.injOn (Finset.mem_erase.mpr ⟨h₁, hl₁⟩) (Finset.mem_erase.mpr ⟨h₂, hl₂⟩) heq
    · by_cases h : l' = l'₀
      · exact ⟨l₀, hl₀, by simp [h]⟩
      · obtain ⟨l, hl, hfl⟩ := hbij.surjOn (Finset.mem_erase.mpr ⟨h, hl'⟩)
        exact ⟨l, Finset.erase_subset l₀ s hl, by simp [(Finset.mem_erase.mp hl).1, hfl]⟩
    · by_cases h : l = l₀ <;> [subst h; simpa [h] using hprop l (Finset.mem_erase.mpr ⟨h, hl⟩)]
      simp [hG_eq, hS_eq, hw_eq]

/-- **Finite-mixture peeling for fixed leaf count `I`**: if
`mixingMeasure ω α = mixingMeasure ω' α'` with `ω` satisfying `(B1)` and `(B2)`, then
`augTreeHausdorff ω ω' = 0` and a leaf bijection `σ` matches component mixing measures and path
probabilities. -/
theorem peeling_fixed_I {I V : ℕ} (ω ω' : ModelParam I V)
    (hB1 : AssumpB1 ω.tree ω.topicMap) (hB2 : AssumpB2 ω.pathProb)
    {α : ω.tree.Leaf → ℝ} {α' : ω'.tree.Leaf → ℝ}
    (hα : ∀ l, 0 < α l) (hα' : ∀ l', 0 < α' l')
    (hmix : mixingMeasure ω.toFixedTreeParam α = mixingMeasure ω'.toFixedTreeParam α') :
    augTreeHausdorff ω ω' = 0 ∧
      ∃ σ : ω.tree.Leaf ≃ ω'.tree.Leaf, ∀ l : ω.tree.Leaf,
        componentMixingMeasure ω.tree ω.topicMap l (α l) =
          componentMixingMeasure ω'.tree ω'.topicMap (σ l) (α' (σ l)) ∧
        ω.pathProb.weights l = ω'.pathProb.weights (σ l) := by
  classical
  have _ : Fintype ω.tree.Leaf := Fintype.ofFinite _
  have _ : Fintype ω'.tree.Leaf := Fintype.ofFinite _
  have hcard : ω.tree.leafFinset.card = ω'.tree.leafFinset.card := by
    rw [leafFinset_card_eq, leafFinset_card_eq, ω.leafCount_eq, ω'.leafCount_eq]
  simp only [mixingMeasure_def, ModelParam.toFixedTreeParam_topicMap,
    ModelParam.toFixedTreeParam_pathProb] at hmix
  obtain ⟨f, hbij, hprop⟩ := peeling_fixed_card_aux ω.topicMap ω'.topicMap hB1 hα hα'
    ω.tree.leafFinset.card ω.tree.leafFinset ω'.tree.leafFinset rfl hcard.ge
    (fun l _ ↦ assumpB2_iff.mp hB2 l) (fun l' _ ↦ ω'.pathProb.weights_nonneg l') hmix
  rw [show (ω.tree.leafFinset : Set ω.tree.Leaf) = Set.univ by ext l; simp,
    show (ω'.tree.leafFinset : Set ω'.tree.Leaf) = Set.univ by ext l; simp,
    Set.bijOn_univ] at hbij
  let σ := Equiv.ofBijective f hbij
  exact ⟨(augTreeHausdorff_eq_zero_iff ω ω').mpr ⟨σ, fun l ↦
    ⟨(hprop l (DRT.mem_leafFinset _ l)).2.1, (hprop l (DRT.mem_leafFinset _ l)).2.2⟩⟩,
    σ, fun l ↦ ⟨(hprop l (DRT.mem_leafFinset _ l)).1, (hprop l (DRT.mem_leafFinset _ l)).2.2⟩⟩

/-- **Finite-mixture peeling under `(B1)` and `(B2)` on both models**: if
`mixingMeasure ω α = mixingMeasure ω' α'`, then `I = I'`, `augTreeHausdorff = 0`, and a leaf
bijection matches component mixing measures and path probabilities. -/
theorem peeling_b1_b2 {I I' V : ℕ} (ω : ModelParam I V) (ω' : ModelParam I' V)
    (hB1 : AssumpB1 ω.tree ω.topicMap) (hB2 : AssumpB2 ω.pathProb)
    (hB1' : AssumpB1 ω'.tree ω'.topicMap) (hB2' : AssumpB2 ω'.pathProb)
    {α : ω.tree.Leaf → ℝ} {α' : ω'.tree.Leaf → ℝ}
    (hα : ∀ l, 0 < α l) (hα' : ∀ l', 0 < α' l')
    (hmix : mixingMeasure ω.toFixedTreeParam α = mixingMeasure ω'.toFixedTreeParam α') :
    ∃ hI : I = I', augTreeHausdorff (ω.castLeafCount hI) ω' = 0 ∧
      ∃ σ : ω.tree.Leaf ≃ ω'.tree.Leaf, ∀ l : ω.tree.Leaf,
        componentMixingMeasure ω.tree ω.topicMap l (α l) =
          componentMixingMeasure ω'.tree ω'.topicMap (σ l) (α' (σ l)) ∧
        ω.pathProb.weights l = ω'.pathProb.weights (σ l) := by
  have hmix' := hmix
  simp only [mixingMeasure_def, ModelParam.toFixedTreeParam_topicMap,
    ModelParam.toFixedTreeParam_pathProb] at hmix'
  have hle1 := peeling_card_le_aux ω.topicMap ω'.topicMap hB1 hα hα' ω.tree.leafFinset.card
    ω.tree.leafFinset ω'.tree.leafFinset rfl (fun l _ ↦ assumpB2_iff.mp hB2 l) hmix'
  have hle2 := peeling_card_le_aux ω'.topicMap ω.topicMap hB1' hα' hα ω'.tree.leafFinset.card
    ω'.tree.leafFinset ω.tree.leafFinset rfl (fun l' _ ↦ assumpB2_iff.mp hB2' l') hmix'.symm
  rw [leafFinset_card_eq, leafFinset_card_eq, ω.leafCount_eq, ω'.leafCount_eq] at hle1 hle2
  have hI : I = I' := le_antisymm hle1 hle2
  rw [← ModelParam.castLeafCount_toFixedTreeParam hI ω] at hmix
  obtain ⟨haug, σ, hprop⟩ := peeling_fixed_I (ω.castLeafCount hI) ω' hB1 hB2 hα hα' hmix
  exact ⟨hI, haug, σ, hprop⟩

/-- **Theorem 1 (`thm:identifiability1`), `(a) ⇒ (b)`**: zero total variation for all `n ≥ 1`
implies total variation converges to `0` as `n → ∞`. -/
theorem thm1_a_imp_b {I I' V : ℕ} (ω : ModelParam I V) (ω' : ModelParam I' V)
    (α : ω.tree.Leaf → ℝ) (α' : ω'.tree.Leaf → ℝ) (ha : ∀ n : ℕ, 1 ≤ n →
      statTV (modelDocMeasure n ω.toFixedTreeParam α)
        (modelDocMeasure n ω'.toFixedTreeParam α') = 0) :
    Filter.Tendsto (fun n ↦ statTV (modelDocMeasure n ω.toFixedTreeParam α)
      (modelDocMeasure n ω'.toFixedTreeParam α')) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (ha n hn).symm⟩)

/-- **Theorem 1 (`thm:identifiability1`), `(b) ⇒ (c)`**: under `(B1)` and `(B2)` on both models,
vanishing asymptotic total variation implies `I = I'` and `augTreeHausdorff ω ω' = 0`. -/
theorem thm1_b_imp_c {I I' V : ℕ} (ω : ModelParam I V) (ω' : ModelParam I' V)
    (hB1 : AssumpB1 ω.tree ω.topicMap) (hB2 : AssumpB2 ω.pathProb)
    (hB1' : AssumpB1 ω'.tree ω'.topicMap) (hB2' : AssumpB2 ω'.pathProb)
    {α : ω.tree.Leaf → ℝ} {α' : ω'.tree.Leaf → ℝ} (hα : ∀ l, 0 < α l) (hα' : ∀ l', 0 < α' l')
    (hb : Filter.Tendsto (fun n ↦ statTV (modelDocMeasure n ω.toFixedTreeParam α)
      (modelDocMeasure n ω'.toFixedTreeParam α')) Filter.atTop (nhds 0)) :
    ∃ hI : I = I', augTreeHausdorff (ω.castLeafCount hI) ω' = 0 :=
  let ⟨hI, haug, _⟩ := peeling_b1_b2 ω ω' hB1 hB2 hB1' hB2' hα hα'
    (mixingMeasure_eq_of_tendsto_statTV ω.toFixedTreeParam ω'.toFixedTreeParam hα hα' hb)
  ⟨hI, haug⟩

/-- **Theorem 2 (`thm:identifiability2`), `(a) ⇒ (b)`**: zero total variation for all `n ≥ 1`
implies total variation converges to `0` as `n → ∞`. -/
theorem thm2_a_imp_b {I V : ℕ} (ω ω' : ModelParam I V)
    (α : ω.tree.Leaf → ℝ) (α' : ω'.tree.Leaf → ℝ) (ha : ∀ n : ℕ, 1 ≤ n →
      statTV (modelDocMeasure n ω.toFixedTreeParam α)
        (modelDocMeasure n ω'.toFixedTreeParam α') = 0) :
    Filter.Tendsto (fun n ↦ statTV (modelDocMeasure n ω.toFixedTreeParam α)
      (modelDocMeasure n ω'.toFixedTreeParam α')) Filter.atTop (nhds 0) :=
  thm1_a_imp_b ω ω' α α' ha

/-- **Theorem 2 (`thm:identifiability2`), `(b) ⇒ (c)`**: for fixed leaf count `I`, under `(B1)`
and `(B2)` on `ω` alone, vanishing asymptotic total variation implies
`augTreeHausdorff ω ω' = 0`. -/
theorem thm2_b_imp_c {I V : ℕ} (ω ω' : ModelParam I V)
    (hB1 : AssumpB1 ω.tree ω.topicMap) (hB2 : AssumpB2 ω.pathProb)
    {α : ω.tree.Leaf → ℝ} {α' : ω'.tree.Leaf → ℝ} (hα : ∀ l, 0 < α l) (hα' : ∀ l', 0 < α' l')
    (hb : Filter.Tendsto (fun n ↦ statTV (modelDocMeasure n ω.toFixedTreeParam α)
      (modelDocMeasure n ω'.toFixedTreeParam α')) Filter.atTop (nhds 0)) :
    augTreeHausdorff ω ω' = 0 :=
  (peeling_fixed_I ω ω' hB1 hB2 hα hα'
    (mixingMeasure_eq_of_tendsto_statTV ω.toFixedTreeParam ω'.toFixedTreeParam hα hα' hb)).1

/-- **Sharp Repair of Theorem 1 (`thm:identifiability1`)**: when both `ω` and `ω'` satisfy
`(A1)`, `(B1)`, and `(B2)` with a common positive Dirichlet parameter `α₀`, conditions (a), (b),
and (c) are equivalent. -/
theorem thm1_repaired_tfae {I I' V : ℕ} (ω : ModelParam I V) (ω' : ModelParam I' V)
    (hA1 : AssumpA1 ω.tree ω.topicMap) (hA1' : AssumpA1 ω'.tree ω'.topicMap)
    (hB1 : AssumpB1 ω.tree ω.topicMap) (hB2 : AssumpB2 ω.pathProb)
    (hB1' : AssumpB1 ω'.tree ω'.topicMap) (hB2' : AssumpB2 ω'.pathProb)
    {α₀ : ℝ} (hα₀ : 0 < α₀) :
    List.TFAE [
      ∀ n : ℕ, 1 ≤ n → statTV (modelDocMeasure n ω.toFixedTreeParam (fun _ ↦ α₀))
        (modelDocMeasure n ω'.toFixedTreeParam (fun _ ↦ α₀)) = 0,
      Filter.Tendsto (fun n ↦ statTV (modelDocMeasure n ω.toFixedTreeParam (fun _ ↦ α₀))
        (modelDocMeasure n ω'.toFixedTreeParam (fun _ ↦ α₀))) Filter.atTop (nhds 0),
      ∃ hI : I = I', augTreeHausdorff (ω.castLeafCount hI) ω' = 0
    ] := by
  tfae_have 1 → 2 := thm1_a_imp_b ω ω' (fun _ ↦ α₀) (fun _ ↦ α₀)
  tfae_have 2 → 3 := thm1_b_imp_c ω ω' hB1 hB2 hB1' hB2' (fun _ ↦ hα₀) (fun _ ↦ hα₀)
  tfae_have 3 → 1 := fun ⟨hI, hzero⟩ n _ ↦ by
    have hmix := augTreeHausdorff_eq_zero_imp_mixingMeasure_eq (ω.castLeafCount hI) ω' hA1 hA1'
      hzero α₀
    rw [ModelParam.castLeafCount_toFixedTreeParam] at hmix
    exact statTV_modelDocMeasure_eq_zero_of_mixingMeasure_eq _ _ hmix n
  tfae_finish

/-- **Sharp Repair of Theorem 2 (`thm:identifiability2`)**: for fixed leaf count `I`, when `ω`
satisfies `(A1)`, `(B1)`, and `(B2)` and `ω'` satisfies `(A1)` with a common positive Dirichlet
parameter `α₀`, conditions (a), (b), and (c) are equivalent. -/
theorem thm2_repaired_tfae {I V : ℕ} (ω ω' : ModelParam I V)
    (hA1 : AssumpA1 ω.tree ω.topicMap) (hA1' : AssumpA1 ω'.tree ω'.topicMap)
    (hB1 : AssumpB1 ω.tree ω.topicMap) (hB2 : AssumpB2 ω.pathProb)
    {α₀ : ℝ} (hα₀ : 0 < α₀) :
    List.TFAE [
      ∀ n : ℕ, 1 ≤ n → statTV (modelDocMeasure n ω.toFixedTreeParam (fun _ ↦ α₀))
        (modelDocMeasure n ω'.toFixedTreeParam (fun _ ↦ α₀)) = 0,
      Filter.Tendsto (fun n ↦ statTV (modelDocMeasure n ω.toFixedTreeParam (fun _ ↦ α₀))
        (modelDocMeasure n ω'.toFixedTreeParam (fun _ ↦ α₀))) Filter.atTop (nhds 0),
      augTreeHausdorff ω ω' = 0
    ] := by
  tfae_have 1 → 2 := thm2_a_imp_b ω ω' (fun _ ↦ α₀) (fun _ ↦ α₀)
  tfae_have 2 → 3 := thm2_b_imp_c ω ω' hB1 hB2 (fun _ ↦ hα₀) (fun _ ↦ hα₀)
  tfae_have 3 → 1 := fun hzero n _ ↦ statTV_modelDocMeasure_eq_zero_of_mixingMeasure_eq _ _
    (augTreeHausdorff_eq_zero_imp_mixingMeasure_eq ω ω' hA1 hA1' hzero α₀) n
  tfae_finish

/-- Under `(A1)` on both `ω, ω'` and `(B1), (B2)` on `ω` (for `I = I'`), plus `HasGeTwoChildren`,
vanishing asymptotic total variation identifies `IdenticalTopicHierarchy` and path weights. -/
theorem identicalTopicHierarchy_of_tendsto_statTV {I V : ℕ} (ω ω' : ModelParam I V)
    (hA1 : AssumpA1 ω.tree ω.topicMap) (hA1' : AssumpA1 ω'.tree ω'.topicMap)
    (hB1 : AssumpB1 ω.tree ω.topicMap) (hB2 : AssumpB2 ω.pathProb)
    (hchild : HasGeTwoChildren ω.tree.digraph ∨ HasGeTwoChildren ω'.tree.digraph)
    {α : ω.tree.Leaf → ℝ} {α' : ω'.tree.Leaf → ℝ} (hα : ∀ l, 0 < α l) (hα' : ∀ l', 0 < α' l')
    (hb : Filter.Tendsto (fun n ↦ statTV (modelDocMeasure n ω.toFixedTreeParam α)
      (modelDocMeasure n ω'.toFixedTreeParam α')) Filter.atTop (nhds 0)) :
    IdenticalTopicHierarchy ω.tree ω.topicMap ω'.tree ω'.topicMap ∧
      ∃! φ : ω.tree.Iso ω'.tree,
        (∀ v : Fin ω.numNodes, ω'.topicMap (φ v) = ω.topicMap v) ∧
        ∀ l : ω.tree.Leaf, ω'.pathProb.weights (φ.leafEquiv l) = ω.pathProb.weights l :=
  (augTreeHausdorff_eq_zero_iff_identicalTopicHierarchy ω ω' hA1 hA1' hchild).mp
    (thm2_b_imp_c ω ω' hB1 hB2 hα hα' hb)

end PeelingAndIdentifiability

/-! ### 5. Symmetric Dirichlet Concentration Identifiability (Remark 3 / Section 4.3) -/

section AlphaIdentifiability

/-- Expected squared distance from the vertex barycenter `μ` under
`componentMixingMeasure T ρ l α` equals `(∑ j, ‖θ j - μ‖ ^ 2) / (J * (J * α + 1))`. -/
theorem integral_norm_sub_barycenter_sq_componentMixingMeasure {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) {α : ℝ} (hα : 0 < α) :
    let J := T.pathLength l.1
    let θ : Fin J → EuclideanSpace ℝ (Fin V) := fun j ↦ ρ (T.pathVertex l.1 j)
    let μ := ((J : ℝ)⁻¹) • ∑ j : Fin J, θ j
    ∫ η, ‖η - μ‖ ^ 2 ∂(componentMixingMeasure T ρ l α) =
      (∑ j : Fin J, ‖θ j - μ‖ ^ 2) / ((J : ℝ) * ((J : ℝ) * α + 1)) := by
  intro J θ μ
  have hJ : 0 < J := T.pathLength_pos l.1; have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have _ : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  let ν := TauCeti.Probability.dirichletMeasure (fun _ : Fin J ↦ α)
  have _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ : Fin J ↦ hα
  rw [componentMixingMeasure_def, integral_map (componentLinearMap T ρ l).continuous.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun η ↦ ‖η - μ‖ ^ 2))]
  have hae : (fun β : EuclideanSpace ℝ (Fin J) ↦ ‖componentLinearMap T ρ l β - μ‖ ^ 2) =ᵐ[ν]
      fun β ↦ ∑ j : Fin J, ∑ k : Fin J,
        (β j - (J : ℝ)⁻¹) * (β k - (J : ℝ)⁻¹) * ⟪θ j - μ, θ k - μ⟫ := by
    filter_upwards [TauCeti.Probability.ae_sum_eq_one_dirichletMeasure
      (a := fun _ : Fin J ↦ α)] with β hsum
    have hdiff : componentLinearMap T ρ l β - μ =
        ∑ j : Fin J, (β j - (J : ℝ)⁻¹) • (θ j - μ) := by
      rw [componentLinearMap_apply]
      simp_rw [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
      have hcard : (∑ _j : Fin J, (J : ℝ)⁻¹) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hJ_pos.ne']
      rw [hcard, one_smul]; dsimp [μ]; rw [Finset.smul_sum]; abel
    rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  let m (i : Fin J) :=
    TauCeti.Probability.memLp_eval_dirichletMeasure (a := fun _ : Fin J ↦ α) i 2
  have hint_jk (j k : Fin J) : Integrable (fun β : EuclideanSpace ℝ (Fin J) ↦
      (β j - (J : ℝ)⁻¹) * (β k - (J : ℝ)⁻¹) * ⟪θ j - μ, θ k - μ⟫) ν :=
    (((m j).sub (memLp_const _)).integrable_mul ((m k).sub (memLp_const _))).mul_const _
  rw [integral_congr_ae hae,
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
  simp_rw [integral_finsetSum _ fun k _ ↦ hint_jk _ k, integral_mul_const]
  have hcov (j k : Fin J) :
      ∫ β : EuclideanSpace ℝ (Fin J), (β j - (J : ℝ)⁻¹) * (β k - (J : ℝ)⁻¹) ∂ν =
        (if j = k then 1 / ((J : ℝ) * ((J : ℝ) * α + 1)) else 0) -
          1 / ((J : ℝ) ^ 2 * ((J : ℝ) * α + 1)) := by
    have hfrac : α / ((J : ℝ) * α) = (J : ℝ)⁻¹ := by field_simp [hJ_pos.ne', hα.ne']
    have hm (i : Fin J) : ∫ β : EuclideanSpace ℝ (Fin J), β i ∂ν = (J : ℝ)⁻¹ := by
      rw [TauCeti.Probability.integral_eval_dirichletMeasure (fun _ ↦ hα) i]
      simp [Finset.sum_const, nsmul_eq_mul, hfrac]
    have hcov_eq : ∫ β : EuclideanSpace ℝ (Fin J), (β j - (J : ℝ)⁻¹) * (β k - (J : ℝ)⁻¹) ∂ν =
        cov[fun β ↦ β j, fun β ↦ β k; ν] := by
      have h1 : Integrable (fun β ↦ (J : ℝ)⁻¹ * β j) ν :=
        ((m j).integrable one_le_two).const_mul _
      have h2 : Integrable (fun β ↦ (J : ℝ)⁻¹ * β k) ν :=
        ((m k).integrable one_le_two).const_mul _
      have h12 : Integrable (fun β ↦ β j * β k) ν := (m j).integrable_mul (m k)
      have hs1 : Integrable (fun β ↦ β j * β k - (J : ℝ)⁻¹ * β k) ν := h12.sub h2
      have hs2 : Integrable (fun β ↦ β j * β k - (J : ℝ)⁻¹ * β k - (J : ℝ)⁻¹ * β j) ν :=
        hs1.sub h1
      have hmul := TauCeti.Probability.integral_mul_eval_dirichletMeasure (fun _ ↦ hα) j k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hfrac] at hmul
      rw [show (fun β : EuclideanSpace ℝ (Fin J) ↦ (β j - (J : ℝ)⁻¹) * (β k - (J : ℝ)⁻¹)) =
          fun β ↦ β j * β k - (J : ℝ)⁻¹ * β k - (J : ℝ)⁻¹ * β j + ((J : ℝ)⁻¹) ^ 2 from
            by ext β; ring,
        integral_add hs2 (integrable_const _), integral_sub hs1 h1, integral_sub h12 h2,
        integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
        one_mul, hmul, hm j, hm k]; ring
    rw [hcov_eq]; have hden1 : (J : ℝ) * α + 1 ≠ 0 := by positivity
    by_cases hjk : j = k
    · subst hjk
      rw [covariance_self (X := fun β : EuclideanSpace ℝ (Fin J) ↦ β j)
          (EuclideanSpace.proj j).continuous.aemeasurable,
        TauCeti.Probability.variance_eval_dirichletMeasure (fun _ ↦ hα) j]
      simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hJ_pos.ne', hα.ne', hden1]
    · rw [TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne (fun _ ↦ hα) hjk]
      simp [hjk, Finset.sum_const, nsmul_eq_mul]; field_simp [hJ_pos.ne', hα.ne', hden1]
  simp_rw [hcov, sub_mul, Finset.sum_sub_distrib]
  have hpart1 : ∑ j : Fin J, ∑ k : Fin J,
      (if j = k then 1 / ((J : ℝ) * ((J : ℝ) * α + 1)) else 0) * ⟪θ j - μ, θ k - μ⟫ =
      (∑ j : Fin J, ‖θ j - μ‖ ^ 2) / ((J : ℝ) * ((J : ℝ) * α + 1)) := by
    simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq Finset.univ]
    simp only [Finset.mem_univ, ↓reduceIte, real_inner_self_eq_norm_sq]; rw [← Finset.mul_sum]; ring
  have hsum_zero : ∑ j : Fin J, (θ j - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp [μ]; rw [smul_smul, mul_inv_cancel₀ hJ_pos.ne', one_smul, sub_self]
  have hpart2 : ∑ j : Fin J, ∑ k : Fin J,
      1 / ((J : ℝ) ^ 2 * ((J : ℝ) * α + 1)) * ⟪θ j - μ, θ k - μ⟫ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [← Finset.mul_sum, ← inner_sum, hsum_zero, inner_zero_right, mul_zero]
  rw [hpart1, hpart2, sub_zero]

/-- **Symmetric Dirichlet concentration identifiability (per component)**: if two path components
with at least two vertices satisfy `(A1)` and yield equal `componentMixingMeasure`, then their
Dirichlet concentration parameters are equal. -/
theorem alpha_eq_of_componentMixingMeasure_eq_of_assumpA1 {K₁ K₂ V : ℕ}
    {T₁ : DRT (Fin K₁)} {T₂ : DRT (Fin K₂)} (ρ₁ : TopicMap K₁ V) (ρ₂ : TopicMap K₂ V)
    (l₁ : T₁.Leaf) (l₂ : T₂.Leaf) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hA1_1 : ∀ u ∈ T₁.pathVertexList l₁.1, ρ₁ u ∈ (componentPolytope T₁ ρ₁ l₁).extremePoints ℝ)
    (hA1_2 : ∀ u ∈ T₂.pathVertexList l₂.1, ρ₂ u ∈ (componentPolytope T₂ ρ₂ l₂).extremePoints ℝ)
    (hJ1 : 2 ≤ T₁.pathLength l₁.1)
    (heq : componentMixingMeasure T₁ ρ₁ l₁ α₁ = componentMixingMeasure T₂ ρ₂ l₂ α₂) :
    α₁ = α₂ := by
  classical
  have hS_eq := componentPolytope_eq_of_componentMixingMeasure_eq ρ₁ ρ₂ l₁ l₂ hα₁ hα₂ heq
  have hv_eq : componentVertices T₁ ρ₁ l₁ = componentVertices T₂ ρ₂ l₂ := by
    ext θ; constructor
    · intro hθ; obtain ⟨u, hu, rfl⟩ := (mem_componentVertices_iff T₁ ρ₁ l₁).mp hθ
      exact extremePoints_convexHull_subset (componentPolytope_def T₂ ρ₂ l₂ ▸ hS_eq ▸ hA1_1 u hu)
    · intro hθ; obtain ⟨u, hu, rfl⟩ := (mem_componentVertices_iff T₂ ρ₂ l₂).mp hθ
      exact extremePoints_convexHull_subset
        (componentPolytope_def T₁ ρ₁ l₁ ▸ hS_eq.symm ▸ hA1_2 u hu)
  let J₁ := T₁.pathLength l₁.1; let J₂ := T₂.pathLength l₂.1
  let θ₁ : Fin J₁ → EuclideanSpace ℝ (Fin V) := fun j ↦ ρ₁ (T₁.pathVertex l₁.1 j)
  let θ₂ : Fin J₂ → EuclideanSpace ℝ (Fin V) := fun j ↦ ρ₂ (T₂.pathVertex l₂.1 j)
  have hθ₁_inj : Function.Injective θ₁ := fun _ _ h ↦ pathVertex_injective _ _ (ρ₁.injective h)
  have hθ₂_inj : Function.Injective θ₂ := fun _ _ h ↦ pathVertex_injective _ _ (ρ₂.injective h)
  have hmem (j₁ : Fin J₁) : ∃ j₂ : Fin J₂, θ₂ j₂ = θ₁ j₁ := by
    have h1 : θ₁ j₁ ∈ componentVertices T₂ ρ₂ l₂ := by
      rw [← hv_eq, componentVertices_def]; exact ⟨j₁, rfl⟩
    rwa [componentVertices_def] at h1
  choose f hf using hmem
  have hf_bij : Function.Bijective f :=
    ⟨fun a b h ↦ hθ₁_inj ((hf a).symm.trans ((congrArg θ₂ h).trans (hf b))), fun j₂ ↦ by
      have h2 : θ₂ j₂ ∈ Set.range θ₁ :=
        componentVertices_def T₁ ρ₁ l₁ ▸ hv_eq ▸ componentVertices_def T₂ ρ₂ l₂ ▸ ⟨j₂, rfl⟩
      obtain ⟨j₁, hj₁⟩ := h2; exact ⟨j₁, hθ₂_inj ((hf j₁).trans hj₁)⟩⟩
  let τ := Equiv.ofBijective f hf_bij
  have hJ_eq : J₁ = J₂ := by simpa using Fintype.card_congr τ
  let μ := ((J₁ : ℝ)⁻¹) • ∑ j : Fin J₁, θ₁ j
  have hsum_eq : ∑ j : Fin J₂, θ₂ j = ∑ j : Fin J₁, θ₁ j := by
    rw [← Equiv.sum_comp τ θ₂]; exact Finset.sum_congr rfl fun j _ ↦ hf j
  have hμ_eq : ((J₂ : ℝ)⁻¹) • ∑ j : Fin J₂, θ₂ j = μ := by dsimp [μ]; rw [hsum_eq, ← hJ_eq]
  have hss_eq : ∑ j : Fin J₂, ‖θ₂ j - μ‖ ^ 2 = ∑ j : Fin J₁, ‖θ₁ j - μ‖ ^ 2 := by
    rw [← Equiv.sum_comp τ (fun j ↦ ‖θ₂ j - μ‖ ^ 2)]
    exact Finset.sum_congr rfl fun j _ ↦ by change ‖θ₂ (f j) - μ‖ ^ 2 = _; rw [hf j]
  have hss_pos : 0 < ∑ j : Fin J₁, ‖θ₁ j - μ‖ ^ 2 := by
    let i₀ : Fin J₁ := ⟨0, by omega⟩; let i₁ : Fin J₁ := ⟨1, by omega⟩
    have h01 : θ₁ i₀ ≠ θ₁ i₁ := fun h ↦ by have := hθ₁_inj h; simp [Fin.ext_iff, i₀, i₁] at this
    have hpt (k : Fin J₁) (hk : θ₁ k ≠ μ) : 0 < ∑ j : Fin J₁, ‖θ₁ j - μ‖ ^ 2 :=
      lt_of_lt_of_le (sq_pos_iff.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hk)))
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖θ₁ j - μ‖) (Finset.mem_univ k))
    by_cases h0 : θ₁ i₀ = μ <;> [exact hpt i₁ fun h1 ↦ h01 (h0.trans h1.symm); exact hpt i₀ h0]
  have hint1 := integral_norm_sub_barycenter_sq_componentMixingMeasure T₁ ρ₁ l₁ hα₁
  have hint2 := integral_norm_sub_barycenter_sq_componentMixingMeasure T₂ ρ₂ l₂ hα₂
  dsimp only at hint1 hint2
  rw [show ((T₂.pathLength l₂.1 : ℝ)⁻¹ • ∑ j, ρ₂ (T₂.pathVertex l₂.1 j)) = μ from hμ_eq,
    hss_eq, show T₂.pathLength l₂.1 = J₁ from hJ_eq.symm] at hint2
  have hdiv : (∑ j : Fin J₁, ‖θ₁ j - μ‖ ^ 2) / ((J₁ : ℝ) * ((J₁ : ℝ) * α₁ + 1)) =
      (∑ j : Fin J₁, ‖θ₁ j - μ‖ ^ 2) / ((J₁ : ℝ) * ((J₁ : ℝ) * α₂ + 1)) :=
    (hint1.symm.trans (congrArg (fun m ↦ ∫ η, ‖η - μ‖ ^ 2 ∂m) heq)).trans hint2
  have hJ1_pos : (0 : ℝ) < J₁ := Nat.cast_pos.mpr (by omega)
  have hden := (div_eq_div_iff (by positivity) (by positivity)).mp hdiv
  have hmul' := mul_left_cancel₀ hJ1_pos.ne' (mul_left_cancel₀ hss_pos.ne' hden)
  exact (mul_left_cancel₀ hJ1_pos.ne' (by linarith : (J₁ : ℝ) * α₂ = (J₁ : ℝ) * α₁)).symm

private lemma pathLength_ge_two_of_two_le_numNodes {K : ℕ} (hK : 2 ≤ K) (T : DRT (Fin K))
    (l : T.Leaf) : 2 ≤ T.pathLength l.1 := by
  obtain ⟨v, hv⟩ : ∃ v : Fin K, v ≠ T.root :=
    if h : (⟨0, by omega⟩ : Fin K) = T.root then
      ⟨⟨1, by omega⟩, fun heq ↦ by simp [← h, Fin.ext_iff] at heq⟩
    else ⟨⟨0, by omega⟩, h⟩
  have hne_root : l.1 ≠ T.root :=
    fun hr ↦ hv ((l.2.eq_of_reflTransGen (hr.symm ▸ T.root_reflTransGen v)).trans hr)
  have hsub : ({T.root, l.1} : Finset (Fin K)) ⊆ T.pathVertexFinset l.1 := fun u hu ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hu; rw [T.mem_pathVertexFinset_iff]
    rcases hu with rfl | rfl <;> simp [T.root_mem_pathVertexList, T.self_mem_pathVertexList]
  rw [← T.pathVertexFinset_card_eq_pathLength]
  exact (Finset.card_pair hne_root.symm).symm.trans_le (Finset.card_le_card hsub)

/-- **Full identifiability including symmetric Dirichlet parameters `α`** (Remark 3 of
Section 4.3): when `ω, ω'` have at least `2` nodes and satisfy `(A1), (B1), (B2)` with positive
path parameters `α, α'`, vanishing asymptotic total variation identifies `I = I'`, `d_{ℍ+} = 0`,
and `α l = α' (σ l)` for the matched leaf bijection `σ`. -/
theorem identifiability_with_alpha_of_tendsto_statTV {I I' V : ℕ} (ω : ModelParam I V)
    (ω' : ModelParam I' V) (hK : 2 ≤ ω.numNodes)
    (hA1 : AssumpA1 ω.tree ω.topicMap) (hA1' : AssumpA1 ω'.tree ω'.topicMap)
    (hB1 : AssumpB1 ω.tree ω.topicMap) (hB2 : AssumpB2 ω.pathProb)
    (hB1' : AssumpB1 ω'.tree ω'.topicMap) (hB2' : AssumpB2 ω'.pathProb)
    {α : ω.tree.Leaf → ℝ} {α' : ω'.tree.Leaf → ℝ}
    (hα : ∀ l, 0 < α l) (hα' : ∀ l', 0 < α' l')
    (hb : Filter.Tendsto (fun n ↦ statTV (modelDocMeasure n ω.toFixedTreeParam α)
      (modelDocMeasure n ω'.toFixedTreeParam α')) Filter.atTop (nhds 0)) :
    ∃ hI : I = I', augTreeHausdorff (ω.castLeafCount hI) ω' = 0 ∧
      ∃ σ : ω.tree.Leaf ≃ ω'.tree.Leaf, ∀ l : ω.tree.Leaf,
        componentPolytope ω.tree ω.topicMap l = componentPolytope ω'.tree ω'.topicMap (σ l) ∧
        ω.pathProb.weights l = ω'.pathProb.weights (σ l) ∧ α l = α' (σ l) := by
  obtain ⟨hI, haug, σ, hσ⟩ := peeling_b1_b2 ω ω' hB1 hB2 hB1' hB2' hα hα'
    (mixingMeasure_eq_of_tendsto_statTV ω.toFixedTreeParam ω'.toFixedTreeParam hα hα' hb)
  refine ⟨hI, haug, σ, fun l ↦ ?_⟩; obtain ⟨hG, hw⟩ := hσ l
  exact ⟨componentPolytope_eq_of_componentMixingMeasure_eq _ _ _ _ (hα l) (hα' (σ l)) hG, hw,
    alpha_eq_of_componentMixingMeasure_eq_of_assumpA1 ω.topicMap ω'.topicMap l (σ l)
      (hα l) (hα' (σ l)) (assumpA1_iff.mp hA1 l) (assumpA1_iff.mp hA1' (σ l))
      (pathLength_ge_two_of_two_le_numNodes hK ω.tree l) hG⟩

end AlphaIdentifiability

end Papers.arxiv_2408_14327
