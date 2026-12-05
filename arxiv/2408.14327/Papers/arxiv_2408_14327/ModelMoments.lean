module

public import Papers.arxiv_2408_14327.Defs
public import Papers.arxiv_2408_14327.Trees
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling
import Mathlib.MeasureTheory.Integral.Pi

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunrit Chakraborty, Rayleigh Lei, XuanLong
   Nguyen, "Learning Topic Hierarchies by Tree-Directed Latent Variable Models",
   arXiv:2408.14327v1, https://arxiv.org/abs/2408.14327v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-! # Model Density Equivalences and Sparse Dirichlet Moments
Formalizes Eq. (1)–(2) equivalences (`Sec 3.1–3.2`), `msdMeasure` moments (`Appendix B`),
and `Example 1` (`DRT1.pdf`). Section 6 collapsed Gibbs formulas are in `CollapsedGibbs.lean`. -/

public section

namespace Papers.arxiv_2408_14327

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped ENNReal NNReal Matrix Nat

/-! ### 1. Model Density Equivalences and Multinomial Representation -/
section DensityEquivalence
theorem docWordCounts_sum {n V : ℕ} (x : Fin n → Fin V) :
    ∑ v : Fin V, docWordCounts n V x v = n := by
  simpa [docWordCounts_def] using (card_eq_sum_card_fiberwise (f := x) (s := univ)
    (t := (univ : Finset (Fin V))) fun j _ ↦ mem_univ (x j)).symm
theorem docLikelihood_eq_prod_wordCounts (n : ℕ) {V : ℕ} (η : EuclideanSpace ℝ (Fin V))
    (x : Fin n → Fin V) : docLikelihood n η x = ∏ v : Fin V, (η v) ^ docWordCounts n V x v := by
  rw [docLikelihood_def, ← prod_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (Fin V)))
    (g := x) (fun j _ ↦ mem_univ _) (fun j ↦ η (x j))]
  refine prod_congr rfl fun v _ ↦ ?_; rw [docWordCounts_def, ← prod_const]
  exact prod_congr rfl fun j hj ↦ congrArg η (mem_filter.mp hj).2
theorem componentDocPMF_eq_dirichletIntegral (n : ℕ) {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) (α : ℝ) (x : Fin n → Fin V) :
    componentDocPMF n T ρ l α x =
      ∫ β, (∏ v : Fin V, (∑ j : Fin (T.pathLength l.1), β j * ρ (T.pathVertex l.1 j) v) ^
          docWordCounts n V x v) ∂(dirichletMeasure fun _ : Fin (T.pathLength l.1) ↦ α) := by
  have hc : Continuous fun η : EuclideanSpace ℝ (Fin V) ↦ docLikelihood n η x := by
    simp only [docLikelihood_def]
    exact continuous_finsetProd _ fun j _ ↦ (EuclideanSpace.proj (x j)).continuous
  rw [componentDocPMF_def, componentMixingMeasure_def, integral_map
    (componentLinearMap T ρ l).continuous.aemeasurable hc.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun β ↦ ?_)
  simp only [docLikelihood_eq_prod_wordCounts, componentLinearMap_apply, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
private lemma integrable_docLikelihood_component (n : ℕ) {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) (l : T.Leaf) (α : ℝ) (x : Fin n → Fin V) :
    Integrable (fun η ↦ docLikelihood n η x) (componentMixingMeasure T ρ l α) := by
  have := isFiniteMeasure_componentMixingMeasure T ρ l α
  have hc : Continuous fun η : EuclideanSpace ℝ (Fin V) ↦ docLikelihood n η x := by
    simp only [docLikelihood_def]
    exact continuous_finsetProd _ fun j _ ↦ (EuclideanSpace.proj (x j)).continuous
  refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_componentPolytope_componentMixingMeasure T ρ l α] with η hη
  have hs := componentPolytope_subset_simplex T ρ l hη
  rw [Real.norm_of_nonneg (docLikelihood_nonneg n hs x)]; exact docLikelihood_le_one n hs x
theorem modelDocPMF_eq_sum_componentDocPMF (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (x : Fin n → Fin V) : modelDocPMF n ω α x =
      ∑ l ∈ T.leafFinset, ω.pathProb.weights l * componentDocPMF n T ω.topicMap l (α l) x := by
  rw [modelDocPMF_def, mixingMeasure_def, integral_finsetSum_measure]
  · refine sum_congr rfl fun l _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (ω.pathProb.weights_nonneg l), smul_eq_mul,
      componentDocPMF_def]
  · exact fun l _ ↦ (integrable_docLikelihood_component n T ω.topicMap l (α l) x).smul_measure
      ENNReal.ofReal_lt_top.ne
theorem modelDocPMF_eq_sum_dirichletIntegral (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (x : Fin n → Fin V) :
    modelDocPMF n ω α x = ∑ l ∈ T.leafFinset, ω.pathProb.weights l *
      ∫ β, (∏ v : Fin V, (∑ j : Fin (T.pathLength l.1), β j * ω.topicMap (T.pathVertex l.1 j) v) ^
          docWordCounts n V x v) ∂(dirichletMeasure fun _ : Fin (T.pathLength l.1) ↦ α l) := by
  simp_rw [modelDocPMF_eq_sum_componentDocPMF, componentDocPMF_eq_dirichletIntegral]
/-- View an element `η ∈ Metric.euclideanStdSimplex V` as a `Convexity.StdSimplex ℝ≥0 (Fin V)`. -/
noncomputable def stdSimplexNNRealOfEuclidean {V : ℕ} {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ Metric.euclideanStdSimplex V) : Convexity.StdSimplex ℝ≥0 (Fin V) where
  weights := Finsupp.equivFunOnFinite.symm fun v ↦
    ⟨η v, (Metric.mem_euclideanStdSimplex_iff.mp hη).1 v⟩
  nonneg _ := bot_le
  total := NNReal.coe_injective (by
    rw [Finsupp.sum_fintype _ _ (by simp)]; push_cast
    exact (Metric.mem_euclideanStdSimplex_iff.mp hη).2)
@[simp] theorem stdSimplexNNRealOfEuclidean_weights {V : ℕ} {η : EuclideanSpace ℝ (Fin V)}
    (hη : η ∈ Metric.euclideanStdSimplex V) (v : Fin V) :
    ((stdSimplexNNRealOfEuclidean hη).weights v : ℝ) = η v := by rfl
theorem map_docWordCounts_pi_catMeasure (n : ℕ) {V : ℕ}
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ Metric.euclideanStdSimplex V) :
    (Measure.pi fun _ : Fin n ↦ catMeasure V η).map (docWordCounts n V) =
      multinomialMeasure n (stdSimplexNNRealOfEuclidean hη) := by
  have hcat : catMeasure V η = categoricalMeasure (stdSimplexNNRealOfEuclidean hη) := by
    rw [catMeasure_def, categoricalMeasure_def]
    refine sum_congr rfl fun v _ ↦ congrArg (· • Measure.dirac v) ?_
    rw [← ENNReal.ofReal_coe_nnreal, stdSimplexNNRealOfEuclidean_weights]
  rw [hcat, show docWordCounts n V = fun x v ↦ (univ.filter fun j : Fin n ↦ x j = v).card from
    funext fun x ↦ funext (docWordCounts_def n V x)]; simp
private lemma card_filter_docWordCounts_eq_multinomial (n V : ℕ) (k : Fin V → ℕ)
    (hk : ∑ v : Fin V, k v = n) :
    (univ.filter fun x : Fin n → Fin V ↦ docWordCounts n V x = k).card =
      Nat.multinomial univ k := by
  by_cases hV : V = 0
  · subst hV; obtain rfl : n = 0 := by simpa using hk.symm
    obtain rfl : k = 0 := funext fun v ↦ Fin.elim0 v
    rw [show univ.filter (fun x : Fin 0 → Fin 0 ↦ docWordCounts 0 0 x = 0) = univ from
      by ext x; simp [funext_iff]]; simp [Nat.multinomial]
  · let p : Convexity.StdSimplex ℝ≥0 (Fin V) :=
      ⟨Finsupp.equivFunOnFinite.symm fun _ ↦ (V : ℝ≥0)⁻¹, fun _ ↦ bot_le,
        by rw [Finsupp.sum_fintype _ _ (by simp)]; simp [hV]⟩
    have hw (v : Fin V) : (p.weights v : ℝ≥0∞) = (V : ℝ≥0∞)⁻¹ := by
      simp [p, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hV)]
    have hm := congrArg (· {k}) (map_card_filter_pi_categoricalMeasure (J := Fin n) p)
    have hpre : (fun (x : Fin n → Fin V) v ↦ (univ.filter fun j ↦ x j = v).card) ⁻¹' {k} =
        ↑(univ.filter fun x : Fin n → Fin V ↦ docWordCounts n V x = k) := by
      ext x; simp [docWordCounts_def, funext_iff]
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k), hpre,
      ← MeasureTheory.sum_measure_singleton, Fintype.card_fin, multinomialMeasure_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd hk h, multinomialWeight_def,
      show ∏ v : Fin V, (p.weights v : ℝ≥0∞) ^ k v = ((V : ℝ≥0∞)⁻¹) ^ n from
        by simp_rw [hw, prod_pow_eq_pow_sum, hk]] at hm
    simp_rw [Measure.pi_singleton, categoricalMeasure_singleton, hw, prod_const, card_univ,
      Fintype.card_fin, sum_const, nsmul_eq_mul] at hm
    exact_mod_cast (ENNReal.mul_left_inj (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr
      (ENNReal.natCast_ne_top V))) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr
      (by exact_mod_cast hV)))).mp hm
theorem sum_docLikelihood_filter_docWordCounts_eq_multinomialWeightReal (n : ℕ) {V : ℕ}
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ Metric.euclideanStdSimplex V)
    {k : Fin V → ℕ} (hk : ∑ v, k v = n) :
    ∑ x ∈ univ.filter (fun x : Fin n → Fin V ↦ docWordCounts n V x = k), docLikelihood n η x =
      multinomialWeightReal (stdSimplexNNRealOfEuclidean hη).weights k := by
  rw [multinomialWeightReal_def, sum_congr rfl fun x hx ↦
      by rw [docLikelihood_eq_prod_wordCounts, (mem_filter.mp hx).2],
    sum_const, nsmul_eq_mul, card_filter_docWordCounts_eq_multinomial n V k hk]
  simp [stdSimplexNNRealOfEuclidean_weights]
theorem integral_docWordCounts_pi_catMeasure (n : ℕ) {V : ℕ}
    {η : EuclideanSpace ℝ (Fin V)} (hη : η ∈ Metric.euclideanStdSimplex V) (v : Fin V) :
    ∫ x, (docWordCounts n V x v : ℝ) ∂(Measure.pi fun _ : Fin n ↦ catMeasure V η) = n * η v := by
  rw [← integral_map (f := fun k : Fin V → ℕ ↦ (k v : ℝ))
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    map_docWordCounts_pi_catMeasure n hη, integral_cast_apply_multinomialMeasure,
    stdSimplexNNRealOfEuclidean_weights]
/-- Document word-count PMF induced by the tree-directed topic model. -/
noncomputable def docMultinomialPMF (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (k : Fin V → ℕ) : ℝ :=
  if ∑ v, k v = n then
    (Nat.multinomial univ k : ℝ) * ∫ η, (∏ v : Fin V, (η v) ^ k v) ∂(mixingMeasure ω α) else 0
theorem docMultinomialPMF_def (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (k : Fin V → ℕ) : docMultinomialPMF n ω α k =
      if ∑ v, k v = n then (Nat.multinomial univ k : ℝ) *
        ∫ η, (∏ v : Fin V, (η v) ^ k v) ∂(mixingMeasure ω α) else 0 := by rfl
theorem docMultinomialPMF_eq_sum_modelDocPMF (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) {k : Fin V → ℕ} (hk : ∑ v, k v = n) :
    docMultinomialPMF n ω α k = ∑ x ∈ univ.filter (fun x : Fin n → Fin V ↦
      docWordCounts n V x = k), modelDocPMF n ω α x := by
  rw [docMultinomialPMF_def]; simp only [hk, ↓reduceIte]
  have hint (x : Fin n → Fin V) :
      Integrable (fun η ↦ docLikelihood n η x) (mixingMeasure ω α) := by
    rw [mixingMeasure_def]; exact integrable_finsetSum_measure.mpr fun l _ ↦
      (integrable_docLikelihood_component n T ω.topicMap l (α l) x).smul_measure
        ENNReal.ofReal_lt_top.ne
  simp_rw [modelDocPMF_def]; rw [← integral_finsetSum _ fun x _ ↦ hint x,
    show (fun η ↦ ∑ x ∈ univ.filter (fun x : Fin n → Fin V ↦ docWordCounts n V x = k),
      docLikelihood n η x) = fun η ↦ (Nat.multinomial univ k : ℝ) * ∏ v : Fin V, (η v) ^ k v from
      funext fun η ↦ by
        rw [sum_congr rfl fun x hx ↦ by
          rw [docLikelihood_eq_prod_wordCounts, (mem_filter.mp hx).2],
          sum_const, nsmul_eq_mul, card_filter_docWordCounts_eq_multinomial n V k hk],
    integral_const_mul]
theorem map_docWordCounts_modelDocMeasure_singleton (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (k : Fin V → ℕ) :
    ((modelDocMeasure n ω α).map (docWordCounts n V)) {k} =
      ENNReal.ofReal (docMultinomialPMF n ω α k) := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
    show (docWordCounts n V) ⁻¹' {k} =
      ↑(univ.filter fun x : Fin n → Fin V ↦ docWordCounts n V x = k) from by ext x; simp,
    ← MeasureTheory.sum_measure_singleton]
  simp_rw [modelDocMeasure_singleton,
    ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ modelDocPMF_nonneg n ω α x]
  by_cases hk : ∑ v, k v = n
  · rw [docMultinomialPMF_eq_sum_modelDocPMF n ω α hk]
  · rw [docMultinomialPMF_def]; simp only [hk, ↓reduceIte]
    rw [show (univ.filter fun x : Fin n → Fin V ↦ docWordCounts n V x = k) = ∅ from
        eq_empty_iff_forall_notMem.mpr fun x hx ↦ hk ((mem_filter.mp hx).2 ▸ docWordCounts_sum x),
      sum_empty, ENNReal.ofReal_zero]
end DensityEquivalence

/-! ### 2. Mixture of Sparse Dirichlets (`MSD`) and Moments -/
section MSDMoments
theorem pathVertex_injective {V : Type*} [Finite V] (T : DRT V) (v : V) :
    Function.Injective (T.pathVertex v) := fun _ _ h ↦
  Fin.ext ((T.pathVertexList_nodup v).getElem_inj_iff.mp (by simpa [DRT.pathVertex_def] using h))
/-- Sparse embedding placing `β` onto path `l` coordinates and `0` elsewhere. -/
noncomputable def sparseEmbedding {K : ℕ} (T : DRT (Fin K)) (l : T.Leaf) :
    EuclideanSpace ℝ (Fin (T.pathLength l.1)) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun β ↦ ∑ j : Fin (T.pathLength l.1),
        β j • EuclideanSpace.single (T.pathVertex l.1 j) (1 : ℝ)
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum, smul_smul] }
@[simp] theorem sparseEmbedding_apply {K : ℕ} (T : DRT (Fin K)) (l : T.Leaf)
    (β : EuclideanSpace ℝ (Fin (T.pathLength l.1))) : sparseEmbedding T l β =
      ∑ j : Fin (T.pathLength l.1), β j • EuclideanSpace.single (T.pathVertex l.1 j) (1 : ℝ) := by
  rfl
theorem sparseEmbedding_apply_coord {K : ℕ} (T : DRT (Fin K)) (l : T.Leaf)
    (β : EuclideanSpace ℝ (Fin (T.pathLength l.1))) (u : Fin K) : (sparseEmbedding T l β) u =
      ∑ j : Fin (T.pathLength l.1), if T.pathVertex l.1 j = u then β j else 0 := by
  simp only [sparseEmbedding_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, eq_comm]
  exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
theorem sparseEmbedding_apply_pathVertex {K : ℕ} (T : DRT (Fin K)) (l : T.Leaf)
    (β : EuclideanSpace ℝ (Fin (T.pathLength l.1))) (j : Fin (T.pathLength l.1)) :
    (sparseEmbedding T l β) (T.pathVertex l.1 j) = β j := by
  rw [sparseEmbedding_apply_coord, sum_eq_single j (fun j' _ hj' ↦ by
    simp only [ite_eq_right_iff]; exact fun h ↦ absurd (pathVertex_injective T l.1 h) hj')
    (fun h ↦ absurd (mem_univ j) h)]; simp
theorem sparseEmbedding_apply_notMem {K : ℕ} (T : DRT (Fin K)) (l : T.Leaf)
    (β : EuclideanSpace ℝ (Fin (T.pathLength l.1))) {u : Fin K} (hu : u ∉ T.pathVertexList l.1) :
    (sparseEmbedding T l β) u = 0 := by
  rw [sparseEmbedding_apply_coord]
  exact sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ T.pathVertex_mem l.1 j) hu
theorem sparseEmbedding_mem_simplex {K : ℕ} (T : DRT (Fin K)) (l : T.Leaf)
    {β : EuclideanSpace ℝ (Fin (T.pathLength l.1))}
    (hβ : β ∈ Metric.euclideanStdSimplex (T.pathLength l.1)) :
    sparseEmbedding T l β ∈ Metric.euclideanStdSimplex K := by
  rw [Metric.mem_euclideanStdSimplex_iff] at hβ ⊢; refine ⟨fun u ↦ ?_, ?_⟩
  · rw [sparseEmbedding_apply_coord]
    exact sum_nonneg fun j _ ↦ by split_ifs; exacts [hβ.1 j, le_rfl]
  · simp_rw [sparseEmbedding_apply_coord]; rw [sum_comm]; simpa [sum_ite_eq] using hβ.2
/-- Continuous linear map `h ↦ ∑ u, h u • ρ u` sending sparse topic weights to vocabulary. -/
noncomputable def topicLinearMap {K V : ℕ} (ρ : TopicMap K V) :
    EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ ∑ u : Fin K, h u • ρ u
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum, smul_smul] }
@[simp] theorem topicLinearMap_apply {K V : ℕ} (ρ : TopicMap K V) (h : EuclideanSpace ℝ (Fin K)) :
    topicLinearMap ρ h = ∑ u : Fin K, h u • ρ u := by rfl
theorem topicLinearMap_comp_sparseEmbedding {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V)
    (l : T.Leaf) (β : EuclideanSpace ℝ (Fin (T.pathLength l.1))) :
    topicLinearMap ρ (sparseEmbedding T l β) = componentLinearMap T ρ l β := by
  rw [topicLinearMap_apply, componentLinearMap_apply]
  simp_rw [sparseEmbedding_apply_coord, sum_smul]
  rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
  simp_rw [show ∀ u : Fin K, (if T.pathVertex l.1 j = u then β j else 0) • ρ u =
    if u = T.pathVertex l.1 j then β j • ρ (T.pathVertex l.1 j) else 0 from
      fun u ↦ by by_cases h : u = T.pathVertex l.1 j <;> simp [h, Ne.symm]]
  simp [sum_ite_eq']
/-- Mixture of Sparse Dirichlets (`MSD(π, α | T)`) on `EuclideanSpace ℝ (Fin K)`. -/
noncomputable def msdMeasure {K : ℕ} (T : DRT (Fin K)) (π : Convexity.StdSimplex ℝ T.Leaf)
    (α : T.Leaf → ℝ) : Measure (EuclideanSpace ℝ (Fin K)) :=
  ∑ l ∈ T.leafFinset, ENNReal.ofReal (π.weights l) •
    (dirichletMeasure (fun _ : Fin (T.pathLength l.1) ↦ α l)).map (sparseEmbedding T l)
theorem msdMeasure_def {K : ℕ} (T : DRT (Fin K)) (π : Convexity.StdSimplex ℝ T.Leaf)
    (α : T.Leaf → ℝ) : msdMeasure T π α = ∑ l ∈ T.leafFinset, ENNReal.ofReal (π.weights l) •
      (dirichletMeasure (fun _ : Fin (T.pathLength l.1) ↦ α l)).map (sparseEmbedding T l) := by rfl
private lemma isFiniteMeasure_dirichlet_component {K : ℕ} (T : DRT (Fin K)) (l : T.Leaf)
    (α : ℝ) : IsFiniteMeasure (dirichletMeasure (fun _ : Fin (T.pathLength l.1) ↦ α)) := by
  by_cases hα : 0 < α
  · have : Nonempty (Fin (T.pathLength l.1)) := Fin.pos_iff_nonempty.mp (T.pathLength_pos l.1)
    have := isProbabilityMeasure_dirichletMeasure (ι := Fin (T.pathLength l.1)) fun _ ↦ hα
    infer_instance
  · rw [dirichletMeasure_eq_zero_of_invalid]
    · infer_instance
    · rintro ⟨_, hpos⟩; exact hα (hpos ⟨0, T.pathLength_pos l.1⟩)
theorem isFiniteMeasure_msdMeasure {K : ℕ} (T : DRT (Fin K)) (π : Convexity.StdSimplex ℝ T.Leaf)
    (α : T.Leaf → ℝ) : IsFiniteMeasure (msdMeasure T π α) := by
  refine ⟨?_⟩; rw [msdMeasure_def, _root_.sum_apply]
  exact ENNReal.sum_lt_top.mpr fun l _ ↦ have := isFiniteMeasure_dirichlet_component T l (α l)
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ Set.univ)
theorem isProbabilityMeasure_msdMeasure {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) :
    IsProbabilityMeasure (msdMeasure T π α) := by
  classical
  have : Fintype T.Leaf := Fintype.ofFinite _
  rw [isProbabilityMeasure_iff, msdMeasure_def, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul]
  have hp (l : T.Leaf) : ((dirichletMeasure
      (fun _ : Fin (T.pathLength l.1) ↦ α l)).map (sparseEmbedding T l)) Set.univ = 1 :=
    have : Nonempty (Fin (T.pathLength l.1)) := Fin.pos_iff_nonempty.mp (T.pathLength_pos l.1)
    have := isProbabilityMeasure_dirichletMeasure (ι := Fin (T.pathLength l.1)) fun _ ↦ hα l
    measure_univ
  have hfin : T.leafFinset = univ := by ext l; simp
  simp_rw [hp, mul_one, ← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ π.weights_nonneg l,
    hfin, π.total_of_fintype, ENNReal.ofReal_one]
private lemma ae_mem_stdSimplex_msdComponent {K : ℕ} (T : DRT (Fin K)) (l : T.Leaf) (α : ℝ) :
    ∀ᵐ h ∂((dirichletMeasure (fun _ : Fin (T.pathLength l.1) ↦ α)).map (sparseEmbedding T l)),
      h ∈ Metric.euclideanStdSimplex K := by
  rw [ae_map_iff (sparseEmbedding T l).continuous.aemeasurable]
  · filter_upwards [ae_mem_stdSimplex_dirichletMeasure
      (a := fun _ : Fin (T.pathLength l.1) ↦ α)] with β ⟨p, hp⟩
    exact sparseEmbedding_mem_simplex T l
      (Metric.mem_euclideanStdSimplex_iff_exists_stdSimplex.mpr ⟨p, by ext i; exact congrFun hp i⟩)
  · exact (Metric.isCompact_euclideanStdSimplex K).measurableSet
theorem ae_mem_stdSimplex_msdMeasure {K : ℕ} (T : DRT (Fin K)) (π : Convexity.StdSimplex ℝ T.Leaf)
    (α : T.Leaf → ℝ) : ∀ᵐ h ∂(msdMeasure T π α), h ∈ Metric.euclideanStdSimplex K := by
  rw [msdMeasure_def, ae_iff, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul, sum_eq_zero_iff, mul_eq_zero, ENNReal.ofReal_eq_zero]
  exact fun l _ ↦ .inr (ae_iff.mp (ae_mem_stdSimplex_msdComponent T l (α l)))
private lemma integrable_of_continuous_ae_simplex {K : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin K))}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ h ∂μ, h ∈ Metric.euclideanStdSimplex K)
    {f : EuclideanSpace ℝ (Fin K) → ℝ} (hf : Continuous f) : Integrable f μ :=
  let ⟨C, hC⟩ :=
    (Metric.isCompact_euclideanStdSimplex K).exists_bound_of_continuousOn hf.continuousOn
  Integrable.of_bound hf.aestronglyMeasurable C (hμ.mono fun h hh ↦ hC h hh)
theorem mixingMeasure_eq_map_msdMeasure {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) : mixingMeasure ω α =
      (msdMeasure T ω.pathProb α).map (fun h ↦ ∑ u : Fin K, h u • ω.topicMap u) := by
  have hm : Measurable (topicLinearMap ω.topicMap) :=
    (topicLinearMap ω.topicMap).continuous.measurable
  change _ = (msdMeasure T ω.pathProb α).map (topicLinearMap ω.topicMap)
  rw [msdMeasure_def, mixingMeasure_def, Measure.map_finset_sum hm.aemeasurable]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Measure.map_smul _ hm.aemeasurable, componentMixingMeasure_def,
    Measure.map_map hm (sparseEmbedding T l).continuous.measurable,
    show (topicLinearMap ω.topicMap) ∘ (sparseEmbedding T l) = componentLinearMap T ω.topicMap l
      from funext (topicLinearMap_comp_sparseEmbedding T ω.topicMap l)]
private lemma integral_msdMeasure_of_continuous {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) (α : T.Leaf → ℝ) {f : EuclideanSpace ℝ (Fin K) → ℝ}
    (hf : Continuous f) : ∫ h, f h ∂(msdMeasure T π α) = ∑ l ∈ T.leafFinset, π.weights l *
      ∫ β, f (sparseEmbedding T l β) ∂(dirichletMeasure fun _ : Fin (T.pathLength l.1) ↦ α l) := by
  rw [msdMeasure_def, integral_finsetSum_measure]
  · refine sum_congr rfl fun l _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (π.weights_nonneg l), smul_eq_mul,
      integral_map (sparseEmbedding T l).continuous.aemeasurable hf.aestronglyMeasurable]
  · exact fun l _ ↦ have := isFiniteMeasure_dirichlet_component T l (α l)
      (integrable_of_continuous_ae_simplex (ae_mem_stdSimplex_msdComponent T l (α l))
        hf).smul_measure ENNReal.ofReal_lt_top.ne
theorem integral_prod_pow_msdMeasure {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l)
    (p : Fin K → ℕ) :
    ∫ h, (∏ u : Fin K, h u ^ p u) ∂(msdMeasure T π α) =
      ∑ l ∈ T.leafFinset.filter (fun l ↦ ∀ u : Fin K, p u ≠ 0 → u ∈ T.pathVertexList l.1),
        π.weights l * (Real.Gamma ((T.pathLength l.1 : ℝ) * α l) /
          Real.Gamma ((T.pathLength l.1 : ℝ) * α l + ∑ u : Fin K, (p u : ℝ)) *
          ∏ j : Fin (T.pathLength l.1),
            Real.Gamma (α l + (p (T.pathVertex l.1 j) : ℝ)) / Real.Gamma (α l)) := by
  classical
  rw [integral_msdMeasure_of_continuous T π α (f := fun h ↦ ∏ u : Fin K, h u ^ p u)
    (continuous_finsetProd _ fun u _ ↦ (EuclideanSpace.proj u).continuous.pow (p u)), sum_filter]
  refine sum_congr rfl fun l _ ↦ ?_; split_ifs with hsupp
  · congr 1
    have hzero : ∀ u ∉ T.pathVertexFinset l.1, p u = 0 := fun u hu ↦ by
      by_contra h; exact hu (T.mem_pathVertexFinset_iff.mpr (hsupp u h))
    have him : T.pathVertexFinset l.1 = univ.image (T.pathVertex l.1) := by
      ext u; simp only [DRT.mem_pathVertexFinset_iff, mem_image, mem_univ, true_and]
      exact ⟨fun hu ↦ Set.mem_range.mp (T.range_pathVertex l.1 ▸ hu),
        fun ⟨j, hj⟩ ↦ hj ▸ T.pathVertex_mem l.1 j⟩
    have hprod (β : EuclideanSpace ℝ (Fin (T.pathLength l.1))) :
        (∏ u : Fin K, (sparseEmbedding T l β) u ^ p u) =
          ∏ j : Fin (T.pathLength l.1), β j ^ p (T.pathVertex l.1 j) := by
      rw [← prod_subset (subset_univ (T.pathVertexFinset l.1)) fun u _ hu ↦ by simp [hzero u hu],
        him, prod_image fun _ _ _ _ h ↦ pathVertex_injective T l.1 h]
      exact prod_congr rfl fun j _ ↦ by rw [sparseEmbedding_apply_pathVertex]
    have : Nonempty (Fin (T.pathLength l.1)) := Fin.pos_iff_nonempty.mp (T.pathLength_pos l.1)
    simp_rw [hprod]; rw [integral_prod_pow_dirichletMeasure (fun _ ↦ hα l), show
      (∑ j : Fin (T.pathLength l.1), (p (T.pathVertex l.1 j) : ℝ)) = ∑ u : Fin K, (p u : ℝ) from
      by rw [← sum_image (f := fun u ↦ (p u : ℝ)) (fun _ _ _ _ h ↦ pathVertex_injective T l.1 h),
        ← him]; exact sum_subset (subset_univ _) fun u _ hu ↦ by simp [hzero u hu]]; simp
  · push Not at hsupp; obtain ⟨u, hpu, hu⟩ := hsupp
    simp_rw [show ∀ β : EuclideanSpace ℝ (Fin (T.pathLength l.1)),
        (∏ u' : Fin K, (sparseEmbedding T l β) u' ^ p u') = 0 from fun β ↦
      prod_eq_zero (mem_univ u) (by rw [sparseEmbedding_apply_notMem T l β hu, zero_pow hpu]),
      integral_zero, mul_zero]
theorem integral_prod_pow_msdMeasure_eq_zero_of_not_exists_path {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l)
    {p : Fin K → ℕ} (hno : ¬ ∃ l : T.Leaf, ∀ u : Fin K, p u ≠ 0 → u ∈ T.pathVertexList l.1) :
    ∫ h, (∏ u : Fin K, h u ^ p u) ∂(msdMeasure T π α) = 0 := by
  classical
  rw [integral_prod_pow_msdMeasure T π hα p]
  simp [eq_empty_iff_forall_notMem.mpr fun l hl ↦ hno ⟨l, (mem_filter.mp hl).2⟩]
theorem integral_eval_msdMeasure {K : ℕ} (T : DRT (Fin K)) (π : Convexity.StdSimplex ℝ T.Leaf)
    {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) (u : Fin K) :
    ∫ h, h u ∂(msdMeasure T π α) =
      ∑ l ∈ T.leafFinset.filter (fun l ↦ u ∈ T.pathVertexList l.1),
        π.weights l / T.pathLength l.1 := by
  classical
  rw [integral_msdMeasure_of_continuous T π α (f := fun h ↦ h u) (EuclideanSpace.proj u).continuous,
    sum_filter]; refine sum_congr rfl fun l _ ↦ ?_
  by_cases hu : u ∈ T.pathVertexList l.1
  · obtain ⟨j, hj⟩ := Set.mem_range.mp (by rw [T.range_pathVertex]; exact hu)
    simp_rw [show ∀ β, (sparseEmbedding T l β) u = β j from
      fun β ↦ hj ▸ sparseEmbedding_apply_pathVertex T l β j]
    rw [integral_eval_dirichletMeasure (fun _ ↦ hα l) j]
    have hJ : (T.pathLength l.1 : ℝ) ≠ 0 := (Nat.cast_pos.mpr (T.pathLength_pos l.1)).ne'
    have hαl : α l ≠ 0 := (hα l).ne'
    simp only [hu, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  · simp_rw [sparseEmbedding_apply_notMem T l _ hu, integral_zero, mul_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
theorem integral_eval_msdMeasure_leaf {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l)
    (l : T.Leaf) : ∫ h, h l.1 ∂(msdMeasure T π α) = π.weights l / T.pathLength l.1 := by
  classical
  rw [integral_eval_msdMeasure T π hα l.1,
    show T.leafFinset.filter (fun l' ↦ l.1 ∈ T.pathVertexList l'.1) = {l} from by
      ext l'; simp [DRT.mem_pathVertexList_leaf_unique, eq_comm], sum_singleton]
theorem integral_eval_msdMeasure_eq_sum_outNeighbors {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l)
    {u : Fin K} (hu : ¬ T.digraph.IsSink u) : ∫ h, h u ∂(msdMeasure T π α) =
      ∑ c ∈ (Set.toFinite (T.digraph.outNeighborSet u)).toFinset, ∫ h, h c ∂(msdMeasure T π α) := by
  classical
  simp_rw [integral_eval_msdMeasure T π hα]
  let N := (Set.toFinite (T.digraph.outNeighborSet u)).toFinset
  let F : Fin K → Finset T.Leaf := fun x ↦ T.leafFinset.filter fun l ↦ x ∈ T.pathVertexList l.1
  have hdisj : Set.PairwiseDisjoint (N : Set (Fin K)) F := fun c₁ hc₁ c₂ hc₂ hne ↦
    disjoint_left.mpr fun l hl₁ hl₂ ↦ hne <| by
      have h1 := T.mem_pathVertexList_iff_reflTransGen.mp (mem_filter.mp hl₁).2
      have h2 := T.mem_pathVertexList_iff_reflTransGen.mp (mem_filter.mp hl₂).2
      have ha := T.isOutForest.isAntichain_outNeighborSet u
      have hc1 := (Set.Finite.mem_toFinset _).mp (mem_coe.mp hc₁)
      have hc2 := (Set.Finite.mem_toFinset _).mp (mem_coe.mp hc₂)
      rcases T.isOutForest.comparable_of_reflTransGen_right h1 h2 with h | h
      · exact ha.eq_of_reflTransGen hc1 hc2 h
      · exact (ha.eq_of_reflTransGen hc2 hc1 h).symm
  have hunion : F u = N.biUnion F := by
    ext l; simp only [F, mem_filter, DRT.mem_leafFinset, true_and, mem_biUnion,
      T.mem_pathVertexList_iff_reflTransGen]
    refine ⟨fun hul ↦ ?_, fun ⟨c, hcN, hcl⟩ ↦ .head ((Set.Finite.mem_toFinset _).mp hcN) hcl⟩
    rcases Relation.ReflTransGen.cases_head hul with rfl | ⟨c, huc, hcl⟩
    · exact (hu l.2).elim
    · exact ⟨c, (Set.Finite.mem_toFinset _).mpr huc, hcl⟩
  change ∑ l ∈ F u, _ = ∑ c ∈ N, ∑ l ∈ F c, _; rw [hunion, sum_biUnion hdisj]
theorem integral_mul_eval_msdMeasure {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l)
    (u₁ u₂ : Fin K) : ∫ h, h u₁ * h u₂ ∂(msdMeasure T π α) =
      ∑ l ∈ T.leafFinset.filter (fun l ↦ u₁ ∈ T.pathVertexList l.1 ∧ u₂ ∈ T.pathVertexList l.1),
        π.weights l * ((if u₁ = u₂ then α l + 1 else α l) /
          (T.pathLength l.1 * (T.pathLength l.1 * α l + 1))) := by
  classical
  rw [integral_msdMeasure_of_continuous T π α (f := fun h ↦ h u₁ * h u₂)
    ((EuclideanSpace.proj u₁).continuous.mul (EuclideanSpace.proj u₂).continuous), sum_filter]
  refine sum_congr rfl fun l _ ↦ ?_
  by_cases h12 : u₁ ∈ T.pathVertexList l.1 ∧ u₂ ∈ T.pathVertexList l.1
  · obtain ⟨j₁, hj₁⟩ := Set.mem_range.mp (by rw [T.range_pathVertex]; exact h12.1)
    obtain ⟨j₂, hj₂⟩ := Set.mem_range.mp (by rw [T.range_pathVertex]; exact h12.2)
    have : Nonempty (Fin (T.pathLength l.1)) := Fin.pos_iff_nonempty.mp (T.pathLength_pos l.1)
    have hJ : (T.pathLength l.1 : ℝ) ≠ 0 := (Nat.cast_pos.mpr (T.pathLength_pos l.1)).ne'
    have hαl : 0 < α l := hα l; have hden : (T.pathLength l.1 : ℝ) * α l + 1 ≠ 0 := by positivity
    simp_rw [show ∀ β, (sparseEmbedding T l β) u₁ = β j₁ from
        fun β ↦ hj₁ ▸ sparseEmbedding_apply_pathVertex T l β j₁,
      show ∀ β, (sparseEmbedding T l β) u₂ = β j₂ from
        fun β ↦ hj₂ ▸ sparseEmbedding_apply_pathVertex T l β j₂]
    rw [integral_mul_eval_dirichletMeasure (fun _ ↦ hαl) j₁ j₂,
      ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
    by_cases heq : u₁ = u₂
    · obtain rfl : j₁ = j₂ := pathVertex_injective T l.1 (hj₁.trans (heq ▸ hj₂.symm))
      rw [covariance_self (X := fun x : EuclideanSpace ℝ (Fin (T.pathLength l.1)) ↦ x j₁)
        (EuclideanSpace.proj j₁).continuous.aemeasurable,
        variance_eval_dirichletMeasure (fun _ ↦ hαl) j₁]
      simp only [heq, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    · have hjne : j₁ ≠ j₂ := fun h ↦ heq (hj₁.symm.trans (h ▸ hj₂))
      rw [covariance_eval_dirichletMeasure_of_ne (fun _ ↦ hαl) hjne]
      simp only [heq, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12]; rcases not_and_or.mp h12 with h1 | h2
    · simp_rw [sparseEmbedding_apply_notMem T l _ h1, zero_mul, integral_zero, mul_zero]
    · simp_rw [sparseEmbedding_apply_notMem T l _ h2, mul_zero, integral_zero, mul_zero]
theorem integral_mul_self_eval_msdMeasure {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l)
    (u : Fin K) : ∫ h, h u * h u ∂(msdMeasure T π α) =
      ∑ l ∈ T.leafFinset.filter (fun l ↦ u ∈ T.pathVertexList l.1),
        π.weights l * ((α l + 1) / (T.pathLength l.1 * (T.pathLength l.1 * α l + 1))) := by
  simpa only [and_self, ↓reduceIte] using integral_mul_eval_msdMeasure T π hα u u
theorem integral_mul_eval_msdMeasure_of_ne {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l)
    {u₁ u₂ : Fin K} (hne : u₁ ≠ u₂) : ∫ h, h u₁ * h u₂ ∂(msdMeasure T π α) =
      ∑ l ∈ T.leafFinset.filter
          (fun l ↦ u₁ ∈ T.pathVertexList l.1 ∧ u₂ ∈ T.pathVertexList l.1),
        π.weights l * (α l / (T.pathLength l.1 * (T.pathLength l.1 * α l + 1))) := by
  simpa only [hne, ↓reduceIte] using integral_mul_eval_msdMeasure T π hα u₁ u₂
theorem integral_mul_eval_msdMeasure_eq_zero_of_not_cooccur {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l)
    {u₁ u₂ : Fin K}
    (hno : ∀ l : T.Leaf, ¬ (u₁ ∈ T.pathVertexList l.1 ∧ u₂ ∈ T.pathVertexList l.1)) :
    ∫ h, h u₁ * h u₂ ∂(msdMeasure T π α) = 0 := by
  classical
  rw [integral_mul_eval_msdMeasure T π hα u₁ u₂]
  simp [eq_empty_iff_forall_notMem.mpr fun l hl ↦ hno l (mem_filter.mp hl).2]
/-- `K × V` topic matrix `Θ` whose rows are the topic vectors `ρ u`. -/
noncomputable def topicMatrix {K V : ℕ} (ρ : TopicMap K V) : Matrix (Fin K) (Fin V) ℝ :=
  fun u v ↦ ρ u v
@[simp] theorem topicMatrix_apply {K V : ℕ} (ρ : TopicMap K V) (u : Fin K) (v : Fin V) :
    topicMatrix ρ u v = ρ u v := by rfl
/-- First-moment vector `M^(1)` of `msdMeasure`. -/
noncomputable def msdFirstMomentVec {K : ℕ} (T : DRT (Fin K)) (π : Convexity.StdSimplex ℝ T.Leaf)
    (α : T.Leaf → ℝ) : Fin K → ℝ := fun u ↦ ∫ h, h u ∂(msdMeasure T π α)
@[simp] theorem msdFirstMomentVec_apply {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) (α : T.Leaf → ℝ) (u : Fin K) :
    msdFirstMomentVec T π α u = ∫ h, h u ∂(msdMeasure T π α) := by rfl
/-- Second-moment matrix `M^(2)` of `msdMeasure`. -/
noncomputable def msdSecondMomentMatrix {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) (α : T.Leaf → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  fun u₁ u₂ ↦ ∫ h, h u₁ * h u₂ ∂(msdMeasure T π α)
@[simp] theorem msdSecondMomentMatrix_apply {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) (α : T.Leaf → ℝ) (u₁ u₂ : Fin K) :
    msdSecondMomentMatrix T π α u₁ u₂ = ∫ h, h u₁ * h u₂ ∂(msdMeasure T π α) := by rfl
private lemma integral_modelDocMeasure_eq_integral_mixing {n K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (f : (Fin n → Fin V) → ℝ) :
    ∫ x, f x ∂(modelDocMeasure n ω α) =
      ∫ η, (∑ x : Fin n → Fin V, f x * docLikelihood n η x) ∂(mixingMeasure ω α) := by
  rw [modelDocMeasure_def, integral_finsetSum_measure]
  · have hterm (x : Fin n → Fin V) :
        ∫ a, f a ∂(ENNReal.ofReal (modelDocPMF n ω α x) • Measure.dirac x) =
          ∫ η, f x * docLikelihood n η x ∂(mixingMeasure ω α) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (modelDocPMF_nonneg n ω α x),
        integral_dirac, smul_eq_mul, mul_comm, modelDocPMF_def, ← integral_const_mul]
    have hint (x : Fin n → Fin V) :
        Integrable (fun η ↦ f x * docLikelihood n η x) (mixingMeasure ω α) := by
      rw [mixingMeasure_def]; exact Integrable.const_mul (integrable_finsetSum_measure.mpr
        fun l _ ↦ (integrable_docLikelihood_component n T ω.topicMap l (α l) x).smul_measure
          ENNReal.ofReal_lt_top.ne) (f x)
    simp_rw [hterm]; rw [← integral_finsetSum _ fun x _ ↦ hint x]
  · exact fun x _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
theorem integral_wordIndicator_modelDocMeasure (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) (j : Fin n) (v : Fin V) :
    ∫ x, (if x j = v then (1 : ℝ) else 0) ∂(modelDocMeasure n ω α) =
      ((topicMatrix ω.topicMap)ᵀ *ᵥ msdFirstMomentVec T ω.pathProb α) v := by
  rw [integral_modelDocMeasure_eq_integral_mixing]
  have hc : (fun η : EuclideanSpace ℝ (Fin V) ↦ ∑ x : Fin n → Fin V,
      (if x j = v then (1 : ℝ) else 0) * docLikelihood n η x) =ᵐ[mixingMeasure ω α]
      fun η ↦ η v := by
    filter_upwards [ae_mem_simplex_mixingMeasure ω α] with η hη
    have hs := (Metric.mem_euclideanStdSimplex_iff.mp hη).2
    have hp (x : Fin n → Fin V) : (if x j = v then (1 : ℝ) else 0) * docLikelihood n η x =
        ∏ i : Fin n, if i = j then (if x i = v then η v else 0) else η (x i) := by
      rw [docLikelihood_def]; by_cases h : x j = v
      · simpa [h] using prod_congr rfl fun i _ ↦ by split_ifs <;> simp_all
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, zero_mul]
        exact (prod_eq_zero (mem_univ j) (by simp [h])).symm
    simp_rw [hp, ← Fintype.prod_sum (f := fun i w ↦
      if i = j then (if w = v then η v else 0) else η w)]
    rw [prod_eq_single j (fun i _ hij ↦ by simp [hij, hs]) (by simp)]; simp
  have := isFiniteMeasure_msdMeasure T ω.pathProb α
  have hint (u : Fin K) : Integrable (fun h : EuclideanSpace ℝ (Fin K) ↦ ω.topicMap u v * h u)
      (msdMeasure T ω.pathProb α) := (integrable_of_continuous_ae_simplex
    (ae_mem_stdSimplex_msdMeasure T ω.pathProb α) (EuclideanSpace.proj u).continuous).const_mul _
  rw [integral_congr_ae hc, mixingMeasure_eq_map_msdMeasure,
    show (fun h : EuclideanSpace ℝ (Fin K) ↦ ∑ u : Fin K, h u • ω.topicMap u) =
      topicLinearMap ω.topicMap from rfl,
    integral_map (f := fun η : EuclideanSpace ℝ (Fin V) ↦ η v)
      (topicLinearMap ω.topicMap).continuous.aemeasurable
      (EuclideanSpace.proj v).continuous.aestronglyMeasurable,
    show (fun h : EuclideanSpace ℝ (Fin K) ↦ (topicLinearMap ω.topicMap h) v) =
      fun h ↦ ∑ u : Fin K, ω.topicMap u v * h u from funext fun h ↦ by
        simp only [topicLinearMap_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _,
    integral_finsetSum _ fun u _ ↦ hint u]
  simp only [integral_const_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    topicMatrix_apply, msdFirstMomentVec_apply]
theorem integral_wordIndicator_mul_modelDocMeasure (n : ℕ) {K V : ℕ} {T : DRT (Fin K)}
    (ω : FixedTreeParam T V) (α : T.Leaf → ℝ) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) (v₁ v₂ : Fin V) :
    ∫ x, (if x j₁ = v₁ then (1 : ℝ) else 0) * (if x j₂ = v₂ then (1 : ℝ) else 0)
        ∂(modelDocMeasure n ω α) =
      ((topicMatrix ω.topicMap)ᵀ * msdSecondMomentMatrix T ω.pathProb α *
        topicMatrix ω.topicMap) v₁ v₂ := by
  rw [integral_modelDocMeasure_eq_integral_mixing]
  have hc : (fun η : EuclideanSpace ℝ (Fin V) ↦ ∑ x : Fin n → Fin V,
      (if x j₁ = v₁ then (1 : ℝ) else 0) * (if x j₂ = v₂ then (1 : ℝ) else 0) *
        docLikelihood n η x) =ᵐ[mixingMeasure ω α] fun η ↦ η v₁ * η v₂ := by
    filter_upwards [ae_mem_simplex_mixingMeasure ω α] with η hη
    have hs := (Metric.mem_euclideanStdSimplex_iff.mp hη).2
    have hp (x : Fin n → Fin V) : (if x j₁ = v₁ then (1 : ℝ) else 0) *
        (if x j₂ = v₂ then (1 : ℝ) else 0) * docLikelihood n η x = ∏ i : Fin n,
        if i = j₁ then (if x i = v₁ then η v₁ else 0)
        else if i = j₂ then (if x i = v₂ then η v₂ else 0) else η (x i) := by
      rw [docLikelihood_def]; by_cases h1 : x j₁ = v₁
      · by_cases h2 : x j₂ = v₂
        · simpa [h1, h2] using prod_congr rfl fun i _ ↦ by split_ifs <;> simp_all
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero, zero_mul]
          exact (prod_eq_zero (mem_univ j₂) (by simp [hj.symm, h2])).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul, zero_mul]
        exact (prod_eq_zero (mem_univ j₁) (by simp [h1])).symm
    simp_rw [hp, ← Fintype.prod_sum (f := fun i w ↦ if i = j₁ then (if w = v₁ then η v₁ else 0)
      else if i = j₂ then (if w = v₂ then η v₂ else 0) else η w)]
    rw [← prod_subset (subset_univ ({j₁, j₂} : Finset (Fin n))) fun i _ hi ↦ by
      simp [show i ≠ j₁ from fun h ↦ hi (by simp [h]),
        show i ≠ j₂ from fun h ↦ hi (by simp [h]), hs], prod_pair hj]; simp [hj.symm]
  have := isFiniteMeasure_msdMeasure T ω.pathProb α
  have hint (u₁ u₂ : Fin K) : Integrable (fun h : EuclideanSpace ℝ (Fin K) ↦
      (ω.topicMap u₁ v₁ * ω.topicMap u₂ v₂) * (h u₁ * h u₂)) (msdMeasure T ω.pathProb α) :=
    (integrable_of_continuous_ae_simplex (ae_mem_stdSimplex_msdMeasure T ω.pathProb α)
      ((EuclideanSpace.proj u₁).continuous.mul (EuclideanSpace.proj u₂).continuous)).const_mul _
  rw [integral_congr_ae hc, mixingMeasure_eq_map_msdMeasure,
    show (fun h : EuclideanSpace ℝ (Fin K) ↦ ∑ u : Fin K, h u • ω.topicMap u) =
      topicLinearMap ω.topicMap from rfl,
    integral_map (f := fun η : EuclideanSpace ℝ (Fin V) ↦ η v₁ * η v₂)
      (topicLinearMap ω.topicMap).continuous.aemeasurable
      ((EuclideanSpace.proj v₁).continuous.mul
        (EuclideanSpace.proj v₂).continuous).aestronglyMeasurable,
    show (fun h : EuclideanSpace ℝ (Fin K) ↦ (topicLinearMap ω.topicMap h) v₁ *
        (topicLinearMap ω.topicMap h) v₂) = fun h ↦ ∑ u₁ : Fin K, ∑ u₂ : Fin K,
        (ω.topicMap u₁ v₁ * ω.topicMap u₂ v₂) * (h u₁ * h u₂) from funext fun h ↦ by
        simp only [topicLinearMap_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, sum_mul_sum]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum _ fun u₁ _ ↦ integrable_finsetSum _ fun u₂ _ ↦ hint u₁ u₂]
  simp only [integral_finsetSum _ fun u₂ _ ↦ hint _ u₂, integral_const_mul, Matrix.mul_apply,
    Matrix.transpose_apply, topicMatrix_apply, msdSecondMomentMatrix_apply, sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
end MSDMoments

/-! ### 3. Concrete `K = 7` Example (`Example 1`, `DRT1.pdf`, `Appendix B`) -/
section ExampleSeven
/-- Left DRT on `Fin 7` from Example 1 (`DRT1.pdf`): balanced binary tree of depth `3`. -/
def binarySevenDigraph : Digraph (Fin 7) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (u = 2 ∧ (v = 5 ∨ v = 6))
@[simp] theorem binarySevenDigraph_adj (u v : Fin 7) : binarySevenDigraph.Adj u v ↔
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) ∨ (u = 2 ∧ (v = 5 ∨ v = 6)) := by rfl
/-- Construct a `DRT (Fin N)` from a strictly increasing parent order with unique source `r`. -/
theorem isDRT_fin_of_lt {N : ℕ} (D : Digraph (Fin N)) (r : Fin N)
    (hlt : ∀ u v : Fin N, D.Adj u v → u < v)
    (hun : ∀ u₁ u₂ v : Fin N, D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂)
    (hsrc : ∀ u : Fin N, ¬ D.Adj u r)
    (huniq : ∀ v : Fin N, (∀ u : Fin N, ¬ D.Adj u v) → v = r) : IsDRT D := by
  rw [isDRT_iff, Digraph.isOutForest_iff, Digraph.isAcyclic_iff_exists_equiv_fin]
  exact ⟨⟨⟨finCongr (Fintype.card_fin N).symm, fun _ _ h ↦ hlt _ _ h⟩,
    fun _ _ _ h1 h2 ↦ hun _ _ _ h1 h2⟩, r, Digraph.isSource_iff.mpr hsrc,
    fun v hv ↦ huniq v (Digraph.isSource_iff.mp hv)⟩
/-- Balanced binary DRT on `Fin 7` (`Example 1`). -/
def binarySevenDRT : DRT (Fin 7) where
  digraph := binarySevenDigraph
  isDRT := isDRT_fin_of_lt _ 0 (by simp only [binarySevenDigraph_adj]; decide)
    (by simp only [binarySevenDigraph_adj]; decide) (by simp only [binarySevenDigraph_adj]; decide)
    (by simp only [binarySevenDigraph_adj]; decide)
theorem binarySevenDRT_digraph : binarySevenDRT.digraph = binarySevenDigraph := by rfl
/-- Right DRT on `Fin 7` from Example 1 (`DRT1.pdf`): vertex `2` has 3 children `{4, 5, 6}`. -/
def asymmetricSevenDigraph : Digraph (Fin 7) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ (v = 4 ∨ v = 5 ∨ v = 6))
@[simp] theorem asymmetricSevenDigraph_adj (u v : Fin 7) : asymmetricSevenDigraph.Adj u v ↔
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ (v = 4 ∨ v = 5 ∨ v = 6)) := by rfl
/-- Asymmetric 4-leaf DRT on `Fin 7` (`Example 1`, right column of `DRT1.pdf`). -/
def asymmetricSevenDRT : DRT (Fin 7) where
  digraph := asymmetricSevenDigraph
  isDRT := isDRT_fin_of_lt _ 0 (by simp only [asymmetricSevenDigraph_adj]; decide)
    (by simp only [asymmetricSevenDigraph_adj]; decide)
    (by simp only [asymmetricSevenDigraph_adj]; decide)
    (by simp only [asymmetricSevenDigraph_adj]; decide)
theorem asymmetricSevenDRT_digraph : asymmetricSevenDRT.digraph = asymmetricSevenDigraph := by rfl
theorem binarySevenDRT_isSink_iff (v : Fin 7) :
    binarySevenDRT.digraph.IsSink v ↔ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
  simp only [Digraph.isSink_iff, binarySevenDRT_digraph, binarySevenDigraph_adj]
  fin_cases v <;> decide
theorem asymmetricSevenDRT_isSink_iff (v : Fin 7) :
    asymmetricSevenDRT.digraph.IsSink v ↔ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
  simp only [Digraph.isSink_iff, asymmetricSevenDRT_digraph, asymmetricSevenDigraph_adj]
  fin_cases v <;> decide
private lemma binarySevenDRT_pathVertexList (l : binarySevenDRT.Leaf) :
    binarySevenDRT.pathVertexList l.1 = if l.1 = 3 then [0, 1, 3] else if l.1 = 4 then [0, 1, 4]
      else if l.1 = 5 then [0, 2, 5] else [0, 2, 6] := by
  have h0 : binarySevenDRT.pathVertexList 0 = [0] := (binarySevenDRT.eq_root_of_isSource (r := 0)
    (by simp [Digraph.isSource_iff, binarySevenDRT_digraph])).symm ▸
    binarySevenDRT.pathVertexList_root
  have hadj {u v : Fin 7} (h : binarySevenDigraph.Adj u v) :
      binarySevenDRT.pathVertexList v = binarySevenDRT.pathVertexList u ++ [v] :=
    binarySevenDRT.pathVertexList_of_adj h
  rcases (binarySevenDRT_isSink_iff l.1).mp l.2 with h | h | h | h <;>
    simp [h, hadj (by simp : binarySevenDigraph.Adj 1 3),
      hadj (by simp : binarySevenDigraph.Adj 1 4), hadj (by simp : binarySevenDigraph.Adj 2 5),
      hadj (by simp : binarySevenDigraph.Adj 2 6), hadj (by simp : binarySevenDigraph.Adj 0 1),
      hadj (by simp : binarySevenDigraph.Adj 0 2), h0]
theorem binarySevenDRT_hasUniformDepth : binarySevenDRT.HasUniformDepth 3 := by
  rw [DRT.hasUniformDepth_iff]; intro l
  rw [DRT.pathLength_def, binarySevenDRT_pathVertexList]; split_ifs <;> rfl
theorem asymmetricSevenDRT_hasUniformDepth : asymmetricSevenDRT.HasUniformDepth 3 := by
  rw [DRT.hasUniformDepth_iff]; intro l
  have h0 : asymmetricSevenDRT.pathVertexList 0 = [0] := (asymmetricSevenDRT.eq_root_of_isSource
    (r := 0) (by simp [Digraph.isSource_iff, asymmetricSevenDRT_digraph])).symm ▸
    asymmetricSevenDRT.pathVertexList_root
  have hadj {u v : Fin 7} (h : asymmetricSevenDigraph.Adj u v) :
      asymmetricSevenDRT.pathVertexList v = asymmetricSevenDRT.pathVertexList u ++ [v] :=
    asymmetricSevenDRT.pathVertexList_of_adj h
  rw [DRT.pathLength_def]; rcases (asymmetricSevenDRT_isSink_iff l.1).mp l.2 with h | h | h | h <;>
    simp [h, hadj (by simp : asymmetricSevenDigraph.Adj 1 3),
      hadj (by simp : asymmetricSevenDigraph.Adj 2 4),
      hadj (by simp : asymmetricSevenDigraph.Adj 2 5),
      hadj (by simp : asymmetricSevenDigraph.Adj 2 6),
      hadj (by simp : asymmetricSevenDigraph.Adj 0 1),
      hadj (by simp : asymmetricSevenDigraph.Adj 0 2), h0]
theorem membership_asymmetricSevenDRT_two : membership asymmetricSevenDRT 2 = 3 := by
  rw [membership_eq_sum_outNeighbors asymmetricSevenDRT
    (fun h ↦ h 4 (by simp [asymmetricSevenDRT_digraph]))]
  have hout :
      (Set.toFinite (asymmetricSevenDRT.digraph.outNeighborSet 2)).toFinset = {4, 5, 6} := by
    ext v; rw [Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff, asymmetricSevenDRT_digraph,
      asymmetricSevenDigraph_adj]; fin_cases v <;> decide
  rw [hout, sum_congr rfl fun v hv ↦ membership_of_isSink asymmetricSevenDRT
    ((asymmetricSevenDRT_isSink_iff v).mpr
      (by rcases by simpa using hv with rfl | rfl | rfl <;> simp))]; decide
theorem not_isomorphic_binarySeven_asymmetricSeven :
    IsEmpty (binarySevenDRT.Iso asymmetricSevenDRT) := by
  refine ⟨fun ψ ↦ ?_⟩
  let _ : DecidableRel binarySevenDigraph.Adj :=
    fun u v ↦ decidable_of_iff _ (binarySevenDigraph_adj u v).symm
  let _ : DecidableRel asymmetricSevenDigraph.Adj :=
    fun u v ↦ decidable_of_iff _ (asymmetricSevenDigraph_adj u v).symm
  have hle : (univ.filter fun v ↦ binarySevenDigraph.Adj (ψ.symm 2) v).card ≤ 2 :=
    (by decide : ∀ k : Fin 7, (univ.filter fun v ↦ binarySevenDigraph.Adj k v).card ≤ 2) (ψ.symm 2)
  have h3 : (univ.filter fun v ↦ asymmetricSevenDigraph.Adj 2 v).card = 3 := by decide
  have heq : (univ.filter fun v ↦ binarySevenDigraph.Adj (ψ.symm 2) v).card =
      (univ.filter fun v ↦ asymmetricSevenDigraph.Adj 2 v).card :=
    Finset.card_bij (fun v _ ↦ ψ v)
      (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, by
        have h' := ψ.map_rel_iff.mpr ((mem_filter.mp hv).2 :
          binarySevenDRT.digraph.Adj (ψ.symm 2) v)
        rw [ψ.apply_symm_apply] at h'; exact h'⟩)
      (fun _ _ _ _ h ↦ ψ.injective h)
      (fun w hw ↦ ⟨ψ.symm w, mem_filter.mpr ⟨mem_univ _, by
        have h : asymmetricSevenDRT.digraph.Adj (ψ (ψ.symm 2)) (ψ (ψ.symm w)) := by
          rw [ψ.apply_symm_apply, ψ.apply_symm_apply]; exact (mem_filter.mp hw).2
        exact ψ.map_rel_iff.mp h⟩, ψ.apply_symm_apply w⟩)
  omega
theorem binarySevenDRT_msdFirstMomentVec (π : Convexity.StdSimplex ℝ binarySevenDRT.Leaf)
    {α : binarySevenDRT.Leaf → ℝ} (hα : ∀ l, 0 < α l) :
    let l₃ : binarySevenDRT.Leaf := ⟨3, (binarySevenDRT_isSink_iff 3).mpr (by decide)⟩
    let l₄ : binarySevenDRT.Leaf := ⟨4, (binarySevenDRT_isSink_iff 4).mpr (by decide)⟩
    let l₅ : binarySevenDRT.Leaf := ⟨5, (binarySevenDRT_isSink_iff 5).mpr (by decide)⟩
    let l₆ : binarySevenDRT.Leaf := ⟨6, (binarySevenDRT_isSink_iff 6).mpr (by decide)⟩
    msdFirstMomentVec binarySevenDRT π α 0 = 1 / 3 ∧
    msdFirstMomentVec binarySevenDRT π α 1 = (π.weights l₃ + π.weights l₄) / 3 ∧
    msdFirstMomentVec binarySevenDRT π α 2 = (π.weights l₅ + π.weights l₆) / 3 ∧
    msdFirstMomentVec binarySevenDRT π α 3 = π.weights l₃ / 3 ∧
    msdFirstMomentVec binarySevenDRT π α 4 = π.weights l₄ / 3 ∧
    msdFirstMomentVec binarySevenDRT π α 5 = π.weights l₅ / 3 ∧
    msdFirstMomentVec binarySevenDRT π α 6 = π.weights l₆ / 3 := by
  classical
  let l₃ : binarySevenDRT.Leaf := ⟨3, (binarySevenDRT_isSink_iff 3).mpr (by decide)⟩
  let l₄ : binarySevenDRT.Leaf := ⟨4, (binarySevenDRT_isSink_iff 4).mpr (by decide)⟩
  let l₅ : binarySevenDRT.Leaf := ⟨5, (binarySevenDRT_isSink_iff 5).mpr (by decide)⟩
  let l₆ : binarySevenDRT.Leaf := ⟨6, (binarySevenDRT_isSink_iff 6).mpr (by decide)⟩
  have hleaf : binarySevenDRT.leafFinset = {l₃, l₄, l₅, l₆} := by
    ext l; simpa [Subtype.ext_iff] using (binarySevenDRT_isSink_iff l.1).mp l.2
  have hsum4 (f : binarySevenDRT.Leaf → ℝ) :
      ∑ l ∈ binarySevenDRT.leafFinset, f l = f l₃ + f l₄ + f l₅ + f l₆ := by
    rw [hleaf, sum_insert (by simp [l₃, l₄, l₅, l₆, Subtype.ext_iff]),
      sum_insert (by simp [l₄, l₅, l₆, Subtype.ext_iff]),
      sum_insert (by simp [l₅, l₆, Subtype.ext_iff]), sum_singleton]; ring
  have htot : π.weights l₃ + π.weights l₄ + π.weights l₅ + π.weights l₆ = 1 := by
    have : Fintype binarySevenDRT.Leaf := Fintype.ofFinite _
    have ht := π.total_of_fintype; rw [show (univ : Finset binarySevenDRT.Leaf) =
      binarySevenDRT.leafFinset from by ext; simp, hsum4] at ht; exact ht
  have hlen : ∀ l : binarySevenDRT.Leaf, (binarySevenDRT.pathLength l.1 : ℝ) = 3 :=
    fun l ↦ by exact_mod_cast binarySevenDRT_hasUniformDepth.eq l
  simp only [msdFirstMomentVec_apply, integral_eval_msdMeasure binarySevenDRT π hα, hlen,
    sum_filter, hsum4, binarySevenDRT_pathVertexList]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [l₃, l₄, l₅, l₆] <;> linarith
theorem binarySevenDRT_msdSecondMoment_zero (π : Convexity.StdSimplex ℝ binarySevenDRT.Leaf)
    {α : binarySevenDRT.Leaf → ℝ} (hα : ∀ l, 0 < α l) :
    msdSecondMomentMatrix binarySevenDRT π α 1 2 = 0 ∧
    msdSecondMomentMatrix binarySevenDRT π α 3 4 = 0 ∧
    msdSecondMomentMatrix binarySevenDRT π α 3 5 = 0 ∧
    msdSecondMomentMatrix binarySevenDRT π α 5 6 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact integral_mul_eval_msdMeasure_eq_zero_of_not_cooccur binarySevenDRT π hα fun l ⟨h1, h2⟩ ↦
      by rw [binarySevenDRT_pathVertexList] at h1 h2; split_ifs at h1 h2 <;> simp_all
end ExampleSeven

end Papers.arxiv_2408_14327
