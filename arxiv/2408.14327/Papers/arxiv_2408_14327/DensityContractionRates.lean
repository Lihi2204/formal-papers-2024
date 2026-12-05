module

public import Papers.arxiv_2408_14327.DensityContraction
public import PaperLib.Statistics.Bayesian.FiniteContraction
public import Mathlib.Probability.Independence.Basic

import PaperLib.InformationTheory.KullbackLeibler.SecondMomentRatio
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Bases
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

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
# Prior Concentration, Model Entropy, and Posterior Density Contraction Rates

Formalization of Section 5.1 (`thm: density contraction rate`, `body.tex:443-482`) and
Appendix B.3 (`prop: KL property prior`, `prop: model entropy`, Proof of Theorem 3,
`appendix.tex:258-380`) of `arXiv:2408.14327` under standard Lean axioms:
1. Borel measurable structure on `FixedTreeParam T V`, continuity and measurability of
   `modelDocPMF`, and the Markov kernel `modelDocKernel`.
2. **Proposition 2 (`klBall_prior_mass_ge`)**: likelihood-ratio upper bound
   `modelDocPMF_div_le_of_assumpC1_C2` and uniform KL-ball prior concentration via Lemma 5.1 and
   `SecondMomentRatio` (`toReal_klDiv_le_of_ae_rnDeriv_le`, `variance_llr_le_of_ae_rnDeriv_le`).
3. **Proposition 3 (`exists_isHellingerCover_priorSupport`)**: Hellinger covering-number bound for
   `modelDocMeasure` over parameters satisfying `(C1)` and `(C2)` via `SimplexCovering` and
   Lemma 5.1 (avoiding Corollary 1, so `HasNonObtuseCorner` and uniform path depth are unneeded).
4. **Theorem 3(a), (b) (`density_contraction_fixed_n`, `density_contraction_increasing_n`)**:
   posterior density contraction rates `√(log m / m)` for fixed `n` and `√(log (m ∨ n) / m)` for
   `m, n → ∞` with `log n = o(m)` via `ProbabilityTheory.finiteBayesPosterior_tendsto_contraction`.

## Source correspondence
- `body.tex`: Section 5.1 (`thm: density contraction rate`).
- `appendix.tex`: Sections B.3.2–B.3.4 (`prop: KL property prior`, `prop: model entropy`,
  `app: proof of density rate`).

## Source notes
Theorem 3(a)–(b) and Propositions 2–3 hold without `HasNonObtuseCorner` or
uniform path depth because direct `L^∞ × L²` simplex covering on `priorSupport` pairs directly
with Lemma 5.1.
-/

public section

namespace Papers.arxiv_2408_14327

open Filter InformationTheory MeasureTheory ProbabilityTheory Convexity TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Topological and Borel Measurable Structure on `FixedTreeParam T V` -/

section ParameterMeasurability

/-- Embed `FixedTreeParam T V` into `(Fin K → EuclideanSpace ℝ (Fin V)) × (T.Leaf → ℝ)`. -/
@[expose] noncomputable def fixedTreeParamEmbed {K V : ℕ} (T : DRT (Fin K))
    (ω : FixedTreeParam T V) : (Fin K → EuclideanSpace ℝ (Fin V)) × (T.Leaf → ℝ) :=
  (fun u ↦ ω.topicMap u, fun l ↦ ω.pathProb.weights l)

theorem fixedTreeParamEmbed_def {K V : ℕ} (T : DRT (Fin K)) :
    fixedTreeParamEmbed (V := V) T =
      fun ω ↦ (fun u ↦ ω.topicMap u, fun l ↦ ω.pathProb.weights l) := rfl

@[simp] theorem fixedTreeParamEmbed_apply {K V : ℕ} (T : DRT (Fin K))
    (ω : FixedTreeParam T V) :
    fixedTreeParamEmbed T ω = (fun u ↦ ω.topicMap u, fun l ↦ ω.pathProb.weights l) := rfl

theorem fixedTreeParamEmbed_injective {K V : ℕ} (T : DRT (Fin K)) :
    Function.Injective (fixedTreeParamEmbed (V := V) T) := by
  intro ω₁ ω₂ h
  have h1 : (fun u ↦ ω₁.topicMap u) = (fun u ↦ ω₂.topicMap u) := congrArg Prod.fst h
  have h2 : (fun l ↦ ω₁.pathProb.weights l) = (fun l ↦ ω₂.pathProb.weights l) := congrArg Prod.snd h
  exact FixedTreeParam.ext (TopicMap.ext h1)
    (Convexity.StdSimplex.ext (Finsupp.ext (congrFun h2)))

/-- Product Euclidean topology induced on `FixedTreeParam T V`. -/
noncomputable instance instTopologicalSpaceFixedTreeParam {K V : ℕ}
    (T : DRT (Fin K)) : TopologicalSpace (FixedTreeParam T V) :=
  TopologicalSpace.induced (fixedTreeParamEmbed T) inferInstance

/-- Borel σ-algebra on `FixedTreeParam T V`. -/
noncomputable instance instMeasurableSpaceFixedTreeParam {K V : ℕ} (T : DRT (Fin K)) :
    MeasurableSpace (FixedTreeParam T V) :=
  borel (FixedTreeParam T V)

/-- `BorelSpace` instance on `FixedTreeParam T V`. -/
instance instBorelSpaceFixedTreeParam {K V : ℕ} (T : DRT (Fin K)) :
    BorelSpace (FixedTreeParam T V) :=
  ⟨rfl⟩

theorem continuous_topicMap_eval {K V : ℕ} (T : DRT (Fin K)) (u : Fin K) :
    Continuous fun ω : FixedTreeParam T V ↦ ω.topicMap u :=
  (continuous_apply u).comp
    (continuous_fst.comp (continuous_induced_dom (f := fixedTreeParamEmbed T)))

theorem continuous_pathProb_weights {K V : ℕ} (T : DRT (Fin K)) (l : T.Leaf) :
    Continuous fun ω : FixedTreeParam T V ↦ ω.pathProb.weights l :=
  (continuous_apply l).comp
    (continuous_snd.comp (continuous_induced_dom (f := fixedTreeParamEmbed T)))

private lemma isFiniteMeasure_dirichlet {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    IsFiniteMeasure (dirichletMeasure a) := by
  by_cases hvalid : Nonempty ι ∧ ∀ i, 0 < a i
  · have := hvalid.1
    have := isProbabilityMeasure_dirichletMeasure hvalid.2
    infer_instance
  · rw [dirichletMeasure_eq_zero_of_invalid hvalid]
    infer_instance

/-- Continuity of `modelDocPMF n · α x` on `FixedTreeParam T V`. -/
theorem continuous_modelDocPMF {K V : ℕ} {T : DRT (Fin K)} (n : ℕ) (α : T.Leaf → ℝ)
    (x : Fin n → Fin V) :
    Continuous fun ω : FixedTreeParam T V ↦ modelDocPMF n ω α x := by
  have _ : FirstCountableTopology (FixedTreeParam T V) :=
    Topology.IsInducing.firstCountableTopology ⟨rfl⟩
  simp_rw [modelDocPMF_eq_sum_dirichletIntegral]
  refine continuous_finsetSum _ fun l _ ↦ (continuous_pathProb_weights T l).mul ?_
  let μ := dirichletMeasure (fun _ : Fin (T.pathLength l.1) ↦ α l)
  have _ : IsFiniteMeasure μ := isFiniteMeasure_dirichlet _
  let F : FixedTreeParam T V → EuclideanSpace ℝ (Fin (T.pathLength l.1)) → ℝ := fun ω β ↦
    ∏ v : Fin V, (∑ j : Fin (T.pathLength l.1), β j * ω.topicMap (T.pathVertex l.1 j) v) ^
      docWordCounts n V x v
  refine MeasureTheory.continuous_of_dominated (F := F) (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · intro ω
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_finsetProd _ fun v _ ↦ (continuous_finsetSum _ fun j _ ↦
      (EuclideanSpace.proj j).continuous.mul continuous_const).pow _
  · intro ω
    filter_upwards [ae_mem_stdSimplex_dirichletMeasure
      (a := fun _ : Fin (T.pathLength l.1) ↦ α l)] with β ⟨p, hp⟩
    have hβ_mem : β ∈ Metric.euclideanStdSimplex (T.pathLength l.1) :=
      Metric.mem_euclideanStdSimplex_iff_exists_stdSimplex.mpr ⟨p, by ext j; exact congrFun hp j⟩
    have hη_mem : componentLinearMap T ω.topicMap l β ∈ Metric.euclideanStdSimplex V :=
      componentPolytope_subset_simplex T ω.topicMap l
        (componentLinearMap_mem_polytope_of_mem_simplex T ω.topicMap l hβ_mem)
    have hF_eq : F ω β = docLikelihood n (componentLinearMap T ω.topicMap l β) x := by
      rw [docLikelihood_eq_prod_wordCounts]
      refine Finset.prod_congr rfl fun v _ ↦ congrArg (· ^ docWordCounts n V x v) ?_
      simp [componentLinearMap_apply, Finset.sum_apply]
    rw [hF_eq, Real.norm_of_nonneg (docLikelihood_nonneg n hη_mem x)]
    exact docLikelihood_le_one n hη_mem x
  · refine Filter.Eventually.of_forall fun β ↦ ?_
    exact continuous_finsetProd _ fun v _ ↦ (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((EuclideanSpace.proj v).continuous.comp
        (continuous_topicMap_eval T (T.pathVertex l.1 j)))).pow _

/-- Borel measurability of `modelDocPMF n · α x` on `FixedTreeParam T V`. -/
theorem measurable_modelDocPMF {K V : ℕ} {T : DRT (Fin K)} (n : ℕ) (α : T.Leaf → ℝ)
    (x : Fin n → Fin V) :
    Measurable fun ω : FixedTreeParam T V ↦ modelDocPMF n ω α x :=
  (continuous_modelDocPMF n α x).measurable

/-- Markov kernel `ω ↦ P_{n, ω, α}` from `FixedTreeParam T V` to `Fin n → Fin V`. -/
@[expose] noncomputable def modelDocKernel {K V : ℕ} (T : DRT (Fin K)) (α : T.Leaf → ℝ) (n : ℕ) :
    Kernel (FixedTreeParam T V) (Fin n → Fin V) where
  toFun ω := modelDocMeasure n ω α
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun ω : FixedTreeParam T V ↦ modelDocMeasure n ω α s) =
        fun ω ↦ ∑ x : Fin n → Fin V, ENNReal.ofReal (modelDocPMF n ω α x) * s.indicator 1 x := by
      funext ω
      rw [modelDocMeasure_def, _root_.sum_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [Measure.dirac_apply' _ hs]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun x _ ↦
      (ENNReal.measurable_ofReal.comp (measurable_modelDocPMF n α x)).mul measurable_const

theorem modelDocKernel_def {K V : ℕ} (T : DRT (Fin K)) (α : T.Leaf → ℝ) (n : ℕ) :
    (modelDocKernel (V := V) T α n : FixedTreeParam T V → Measure (Fin n → Fin V)) =
      fun ω ↦ modelDocMeasure n ω α := rfl

@[simp] theorem modelDocKernel_apply {K V : ℕ} (T : DRT (Fin K)) (α : T.Leaf → ℝ) (n : ℕ)
    (ω : FixedTreeParam T V) :
    modelDocKernel T α n ω = modelDocMeasure n ω α := rfl

/-- `modelDocKernel T α n` is a Markov kernel whenever all `α l > 0`. -/
theorem isMarkovKernel_modelDocKernel {K V : ℕ} (T : DRT (Fin K)) {α : T.Leaf → ℝ}
    (hα : ∀ l : T.Leaf, 0 < α l) (n : ℕ) :
    IsMarkovKernel (modelDocKernel (V := V) T α n) :=
  ⟨fun ω ↦ isProbabilityMeasure_modelDocMeasure n ω hα⟩

end ParameterMeasurability

/-! ### 2. Proposition 2: Likelihood-Ratio Bound and KL-Ball Prior Mass -/

section PriorConcentration

/-- Upper bound `modelDocPMF n ω α x ≤ 1` when `α > 0`. -/
theorem modelDocPMF_le_one {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) (n : ℕ) (x : Fin n → Fin V) :
    modelDocPMF n ω α x ≤ 1 :=
  (Finset.single_le_sum (fun y _ ↦ modelDocPMF_nonneg n ω α y)
    (Finset.mem_univ x)).trans_eq (sum_modelDocPMF_eq_one n ω hα)

/-- Lower bound `c₀ ^ n ≤ modelDocPMF n ω α x` under `(C1)` and `α > 0`. -/
theorem modelDocPMF_ge_pow_of_assumpC1 {K V : ℕ} {T : DRT (Fin K)} (ω : FixedTreeParam T V)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hC1 : AssumpC1 c₀ ω.topicMap)
    {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) (n : ℕ) (x : Fin n → Fin V) :
    c₀ ^ n ≤ modelDocPMF n ω α x := by
  classical
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  have hleaf_univ : T.leafFinset = Finset.univ := by ext l; simp
  rw [modelDocPMF_eq_sum_componentDocPMF, hleaf_univ]
  calc c₀ ^ n = (∑ l : T.Leaf, ω.pathProb.weights l) * c₀ ^ n := by
        rw [ω.pathProb.total_of_fintype, one_mul]
    _ = ∑ l : T.Leaf, ω.pathProb.weights l * c₀ ^ n := Finset.sum_mul _ _ _
    _ ≤ ∑ l : T.Leaf, ω.pathProb.weights l * componentDocPMF n T ω.topicMap l (α l) x :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          (componentDocPMF_ge_pow_of_assumpC1 hc₀ hC1 (hα l) l n x) (ω.pathProb.weights_nonneg l)

/-- Pointwise likelihood-ratio bound `p_{n,ω*}(x) / p_{n,ω}(x) ≤ 1 / (c₁ * c₀ ^ n)` under
`(C1)` and `(C2)`. -/
theorem modelDocPMF_div_le_of_assumpC1_C2 {K V : ℕ} {T : DRT (Fin K)}
    (ωstar ω : FixedTreeParam T V) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hC1 : AssumpC1 c₀ ω.topicMap) (hC2 : AssumpC2 c₁ ω.pathProb)
    {α : T.Leaf → ℝ} (hα : ∀ l : T.Leaf, 0 < α l) (n : ℕ) (x : Fin n → Fin V) :
    modelDocPMF n ωstar α x / modelDocPMF n ω α x ≤ 1 / (c₁ * c₀ ^ n) := by
  classical
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  have hleaf_univ : T.leafFinset = Finset.univ := by ext l; simp
  obtain ⟨l₀⟩ := T.leaf_nonempty
  have hden : c₁ * c₀ ^ n ≤ modelDocPMF n ω α x := by
    have hcomp : c₁ * c₀ ^ n ≤ ω.pathProb.weights l₀ * componentDocPMF n T ω.topicMap l₀ (α l₀) x :=
      mul_le_mul (assumpC2_iff.mp hC2 l₀)
        (componentDocPMF_ge_pow_of_assumpC1 hc₀ hC1 (hα l₀) l₀ n x)
        (pow_nonneg hc₀.le n) (ω.pathProb.weights_nonneg l₀)
    rw [modelDocPMF_eq_sum_componentDocPMF, hleaf_univ]
    exact hcomp.trans (Finset.single_le_sum (fun l _ ↦ mul_nonneg (ω.pathProb.weights_nonneg l)
      (componentDocPMF_nonneg T ω.topicMap l (α l) n x)) (Finset.mem_univ l₀))
  exact div_le_div₀ zero_le_one (modelDocPMF_le_one ωstar hα n x)
    (mul_pos hc₁ (pow_pos hc₀ n)) hden

private lemma pathProb_weights_le_one {K : ℕ} (T : DRT (Fin K))
    (π : Convexity.StdSimplex ℝ T.Leaf) (l : T.Leaf) : π.weights l ≤ 1 := by
  classical
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  exact (Finset.single_le_sum (fun l' _ ↦ π.weights_nonneg l')
    (Finset.mem_univ l)).trans_eq π.total_of_fintype

private lemma assumpC1_le_one {K V : ℕ} (T : DRT (Fin K)) {ρ : TopicMap K V} {c₀ : ℝ}
    (hC1 : AssumpC1 c₀ ρ) : c₀ ≤ 1 := by
  obtain ⟨u₀⟩ := T.nonempty
  have hm := Metric.mem_euclideanStdSimplex_iff.mp (ρ.mem_simplex u₀)
  have hV : 0 < V := by
    by_contra h0
    have hV0 : V = 0 := by omega
    subst hV0
    have hs := hm.2
    simp at hs
  let v₀ : Fin V := ⟨0, hV⟩
  exact (assumpC1_iff.mp hC1 u₀ v₀).trans
    ((Finset.single_le_sum (fun v _ ↦ hm.1 v) (Finset.mem_univ v₀)).trans_eq hm.2)

private lemma assumpC2_le_one {K : ℕ} (T : DRT (Fin K)) {π : Convexity.StdSimplex ℝ T.Leaf}
    {c₁ : ℝ} (hC2 : AssumpC2 c₁ π) : c₁ ≤ 1 := by
  obtain ⟨l₀⟩ := T.leaf_nonempty
  exact (assumpC2_iff.mp hC2 l₀).trans (pathProb_weights_le_one T π l₀)

private lemma measurableSet_topicBall {K V : ℕ} (T : DRT (Fin K)) (ωstar : FixedTreeParam T V)
    (ε : ℝ) :
    MeasurableSet
      {ω : FixedTreeParam T V | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε} := by
  have heq : {ω : FixedTreeParam T V | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε} =
      ⋂ u : Fin K, {ω : FixedTreeParam T V | ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter fun u ↦
    ((continuous_topicMap_eval T u).sub continuous_const).norm.measurable measurableSet_Iic

private lemma measurableSet_pathProbBall {K V : ℕ} (T : DRT (Fin K)) (ωstar : FixedTreeParam T V)
    (ε : ℝ) :
    MeasurableSet {ω : FixedTreeParam T V |
      ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε} := by
  have heq : {ω : FixedTreeParam T V |
      ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε} =
      ⋂ l : T.Leaf, {ω : FixedTreeParam T V |
        |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter fun l ↦
    ((continuous_pathProb_weights T l).sub continuous_const).abs.measurable measurableSet_Iic

/-- **Proposition 2 (`prop: KL property prior`, `appendix.tex:265-297`)**:
Under `(C1)` and `(C2)` on the support `S` of `prior` (with `ω* ∈ S`) and independent small-ball
prior lower bounds around `ω*`, there exist constants `c > 0` and `δ₀ > 0` (uniform in `n ≥ 1`)
such that for every `n ≥ 1` and `0 < δ ≤ δ₀`,
`prior(p_{n,ω} ∈ klBall p_{n,ω*} δ) ≥ c * (δ² / (n * max(n, log(1/δ))²))^{K(V-1)+I-1}`.
Because the proof uses the identical-`β` Wasserstein coupling
(`wassersteinEDist_componentMixingMeasure_le`) and Lemma 5.1 directly, `HasNonObtuseCorner` and
uniform path depth are not needed. -/
theorem klBall_prior_mass_ge {K V : ℕ} {T : DRT (Fin K)}
    (prior : Measure (FixedTreeParam T V)) [IsProbabilityMeasure prior]
    {S : Set (FixedTreeParam T V)} (hS : prior Sᶜ = 0)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hC1 : ∀ ω ∈ S, AssumpC1 c₀ ω.topicMap) (hC2 : ∀ ω ∈ S, AssumpC2 c₁ ω.pathProb)
    (ωstar : FixedTreeParam T V) (hωstar : ωstar ∈ S)
    {c₂ c₃ ε₀ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hε₀ : 0 < ε₀)
    (hPrior_topic : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₂ * ε ^ (K * (V - 1)) ≤
        prior.real {ω | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε})
    (hPrior_prob : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₃ * ε ^ (T.digraph.leafCount - 1) ≤
        prior.real {ω | ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε})
    (hPrior_indep : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      IndepSet {ω : FixedTreeParam T V | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε}
        {ω : FixedTreeParam T V |
          ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε}
        prior)
    {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ∃ c > 0, ∃ δ₀ > 0, ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      c * (δ ^ 2 / ((n : ℝ) * (max (n : ℝ) (Real.log (1 / δ))) ^ 2)) ^
        (K * (V - 1) + T.digraph.leafCount - 1) ≤
      prior.real {ω | modelDocMeasure n ω (fun _ ↦ α₀) ∈
        klBall (modelDocMeasure n ωstar (fun _ ↦ α₀)) δ} := by
  classical
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  have hc₀_le1 : c₀ ≤ 1 := assumpC1_le_one T (hC1 ωstar hωstar)
  have hc₁_le1 : c₁ ≤ 1 := assumpC2_le_one T (hC2 ωstar hωstar)
  have hI_pos : 1 ≤ T.digraph.leafCount := by
    rw [← fintype_card_drt_leaf]
    exact Fintype.card_pos_iff.mpr T.leaf_nonempty
  have hexp_eq : K * (V - 1) + (T.digraph.leafCount - 1) =
      K * (V - 1) + T.digraph.leafCount - 1 := (Nat.add_sub_assoc hI_pos _).symm
  let B₀ : ℝ := max (Real.exp 2) (1 / (c₀ * c₁))
  have he2_lt : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hB₀_gt1 : 1 < B₀ := lt_of_lt_of_le he2_lt (le_max_left _ _)
  have hlogB₀_pos : 0 < Real.log B₀ := Real.log_pos hB₀_gt1
  let C₀ : ℝ := 4 * (1 / c₀ + 1 / c₁) * (Real.log B₀) ^ 2
  have hC₀_pos : 0 < C₀ := by positivity
  let δ₀ : ℝ := min 1 (√(C₀ * ε₀))
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (Real.sqrt_pos.mpr (mul_pos hC₀_pos hε₀))
  let d : ℕ := K * (V - 1) + T.digraph.leafCount - 1
  let c : ℝ := (c₂ * c₃) / C₀ ^ d
  refine ⟨c, by positivity, δ₀, hδ₀_pos, fun n hn δ hδ_pos hδ_le ↦ ?_⟩
  let ε : ℝ := δ ^ 2 / (C₀ * (n : ℝ) ^ 3)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ ε₀ := by
    have hδ_rt : δ ≤ √(C₀ * ε₀) := hδ_le.trans (min_le_right _ _)
    have hδ_sq : δ ^ 2 ≤ C₀ * ε₀ := by
      have := pow_le_pow_left₀ hδ_pos.le hδ_rt 2
      rwa [Real.sq_sqrt (mul_pos hC₀_pos hε₀).le] at this
    have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_ge1
    calc δ ^ 2 / (C₀ * (n : ℝ) ^ 3)
        ≤ (C₀ * ε₀) / (C₀ * 1) := div_le_div₀ (by positivity) hδ_sq (by positivity) (by nlinarith)
      _ = ε₀ := by field_simp [hC₀_pos.ne']
  let A₁ : Set (FixedTreeParam T V) :=
    {ω | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε}
  let A₂ : Set (FixedTreeParam T V) :=
    {ω | ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε}
  have hA₁_meas : MeasurableSet A₁ := measurableSet_topicBall T ωstar ε
  have hA₂_meas : MeasurableSet A₂ := measurableSet_pathProbBall T ωstar ε
  have hA_mass : c₂ * c₃ * ε ^ d ≤ prior.real (A₁ ∩ A₂) := by
    have hind := (indepSet_iff_measure_inter_eq_mul hA₁_meas hA₂_meas prior).mp
      (hPrior_indep ε hε_pos hε_le)
    rw [Measure.real, hind, ENNReal.toReal_mul]
    have h1 := hPrior_topic ε hε_pos hε_le
    have h2 := hPrior_prob ε hε_pos hε_le
    calc c₂ * c₃ * ε ^ d
        = (c₂ * ε ^ (K * (V - 1))) * (c₃ * ε ^ (T.digraph.leafCount - 1)) := by
          dsimp [d]; rw [← hexp_eq, pow_add]; ring
      _ ≤ prior.real A₁ * prior.real A₂ :=
          mul_le_mul h1 h2 (by positivity) measureReal_nonneg
  let P := modelDocMeasure n ωstar (fun _ ↦ α₀)
  let B : Set (FixedTreeParam T V) := {ω | modelDocMeasure n ω (fun _ ↦ α₀) ∈ klBall P δ}
  have hsub : A₁ ∩ A₂ ∩ S ⊆ B := by
    rintro ω ⟨⟨hω1, hω2⟩, hωS⟩
    let Q := modelDocMeasure n ω (fun _ ↦ α₀)
    have hC1ω := hC1 ω hωS
    have hC2ω := hC2 ω hωS
    have _ := isProbabilityMeasure_modelDocMeasure n ωstar (fun _ ↦ hα₀)
    have _ := isProbabilityMeasure_modelDocMeasure n ω (fun _ ↦ hα₀)
    have hQ_pos : ∀ x : Fin n → Fin V, Q {x} ≠ 0 := fun x ↦ by
      rw [modelDocMeasure_singleton]
      exact (ENNReal.ofReal_pos.mpr
        (modelDocPMF_pos_of_assumpC1_C2 ω hc₀ hc₁ hC1ω hC2ω (fun _ ↦ hα₀) n x)).ne'
    have hPQ_ac : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_pos
    let M : ℝ := 1 / (c₁ * c₀ ^ n)
    have hM_bound : ∀ᵐ x ∂Q, (P.rnDeriv Q x).toReal ≤ M := Filter.Eventually.of_forall fun x ↦ by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_pos x) (measure_ne_top Q _),
        ENNReal.toReal_div]
      change P.real {x} / Q.real {x} ≤ M
      have hrP : P.real {x} = modelDocPMF n ωstar (fun _ ↦ α₀) x := by
        rw [Measure.real, modelDocMeasure_singleton,
          ENNReal.toReal_ofReal (modelDocPMF_nonneg _ _ _ _)]
      have hrQ : Q.real {x} = modelDocPMF n ω (fun _ ↦ α₀) x := by
        rw [Measure.real, modelDocMeasure_singleton,
          ENNReal.toReal_ofReal (modelDocPMF_nonneg _ _ _ _)]
      rw [hrP, hrQ]
      exact modelDocPMF_div_le_of_assumpC1_C2 ωstar ω hc₀ hc₁ hC1ω hC2ω (fun _ ↦ hα₀) n x
    have hkl_raw := klDiv_modelDocMeasure_le_wasserstein ωstar ω hc₀ hc₁ hC1ω hC2ω
      (fun _ ↦ hα₀) (fun _ ↦ hα₀) n (Equiv.refl _)
    have hW_le (l : T.Leaf) :
        (wassersteinEDist 1 (componentMixingMeasure T ωstar.topicMap l α₀)
          (componentMixingMeasure T ω.topicMap l α₀)).toReal ≤ ε := by
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (wassersteinEDist_componentMixingMeasure_le T ωstar.topicMap ω.topicMap l α₀ ε
          fun u _ ↦ ?_)).trans_eq (ENNReal.toReal_ofReal hε_pos.le)
      rw [norm_sub_rev]; exact hω1 u
    have hleaf_univ : T.leafFinset = Finset.univ := by ext l; simp
    have hsum_w : ∑ l ∈ T.leafFinset, ωstar.pathProb.weights l = 1 := by
      rw [hleaf_univ, ωstar.pathProb.total_of_fintype]
    have hW_sum : ∑ l ∈ T.leafFinset, ωstar.pathProb.weights l *
        (wassersteinEDist 1 (componentMixingMeasure T ωstar.topicMap l α₀)
          (componentMixingMeasure T ω.topicMap l α₀)).toReal ≤ ε := by
      calc ∑ l ∈ T.leafFinset, ωstar.pathProb.weights l * _
          ≤ ∑ l ∈ T.leafFinset, ωstar.pathProb.weights l * ε :=
            Finset.sum_le_sum fun l _ ↦
              mul_le_mul_of_nonneg_left (hW_le l) (ωstar.pathProb.weights_nonneg l)
        _ = ε := by rw [← Finset.sum_mul, hsum_w, one_mul]
    have hπ_sum : ∑ l ∈ T.leafFinset, ωstar.pathProb.weights l *
        |ωstar.pathProb.weights l - ω.pathProb.weights l| ≤ ε := by
      calc ∑ l ∈ T.leafFinset, ωstar.pathProb.weights l * _
          ≤ ∑ l ∈ T.leafFinset, ωstar.pathProb.weights l * ε :=
            Finset.sum_le_sum fun l _ ↦ by
              rw [abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (hω2 l) (ωstar.pathProb.weights_nonneg l)
        _ = ε := by rw [← Finset.sum_mul, hsum_w, one_mul]
    have hkl_lin : (klDiv P Q).toReal ≤ (n : ℝ) * (1 / c₀ + 1 / c₁) * ε := by
      have h1 : ((n : ℝ) / c₀) * ∑ l ∈ T.leafFinset, ωstar.pathProb.weights l *
          (wassersteinEDist 1 (componentMixingMeasure T ωstar.topicMap l α₀)
            (componentMixingMeasure T ω.topicMap l α₀)).toReal ≤ ((n : ℝ) / c₀) * ε :=
        mul_le_mul_of_nonneg_left hW_sum (by positivity)
      have h2 : (1 / c₁) * ∑ l ∈ T.leafFinset, ωstar.pathProb.weights l *
          |ωstar.pathProb.weights l - ω.pathProb.weights l| ≤ (1 / c₁) * ε :=
        mul_le_mul_of_nonneg_left hπ_sum (by positivity)
      have h3 : (1 / c₁) * ε ≤ ((n : ℝ) / c₁) * ε :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hn_ge1 hc₁.le) hε_pos.le
      calc (klDiv P Q).toReal
          ≤ ((n : ℝ) / c₀) * ∑ l ∈ T.leafFinset, ωstar.pathProb.weights l *
              (wassersteinEDist 1 (componentMixingMeasure T ωstar.topicMap l α₀)
                (componentMixingMeasure T ω.topicMap l α₀)).toReal +
            (1 / c₁) * ∑ l ∈ T.leafFinset, ωstar.pathProb.weights l *
              |ωstar.pathProb.weights l - ω.pathProb.weights l| := by
            simpa only [Equiv.refl_apply] using hkl_raw
        _ ≤ ((n : ℝ) / c₀) * ε + (1 / c₁) * ε := add_le_add h1 h2
        _ ≤ ((n : ℝ) / c₀) * ε + ((n : ℝ) / c₁) * ε := add_le_add_right h3 _
        _ = (n : ℝ) * (1 / c₀ + 1 / c₁) * ε := by ring
    have hH_le : hellingerSq P Q ≤ (n : ℝ) * (1 / c₀ + 1 / c₁) * ε := by
      have hfin := klDiv_modelDocMeasure_ne_top ωstar ω hc₀ hc₁ hC1ω hC2ω
        (fun _ ↦ hα₀) (fun _ ↦ hα₀) n
      have h_le := ENNReal.toReal_mono hfin (ofReal_hellingerSq_le_klDiv P Q)
      rw [ENNReal.toReal_ofReal (hellingerSq_nonneg P Q)] at h_le
      exact h_le.trans hkl_lin
    have hMB : max (Real.exp 2) M ≤ B₀ ^ n := by
      have he2_pow : Real.exp 2 ≤ B₀ ^ n :=
        (le_self_pow₀ (le_of_lt he2_lt) (by omega)).trans
          (pow_le_pow_left₀ (by positivity) (le_max_left _ _) n)
      have hM_pow : M ≤ B₀ ^ n := by
        have hc1_inv : 1 ≤ 1 / c₁ := (one_le_div hc₁).mpr hc₁_le1
        have hM_le : M ≤ (1 / (c₀ * c₁)) ^ n := by
          rw [show M = (1 / c₁) * (1 / c₀) ^ n by dsimp [M]; rw [one_div_pow]; ring]
          calc (1 / c₁) * (1 / c₀) ^ n
              ≤ (1 / c₁) ^ n * (1 / c₀) ^ n :=
                mul_le_mul_of_nonneg_right (le_self_pow₀ hc1_inv (by omega)) (by positivity)
            _ = (1 / (c₀ * c₁)) ^ n := by rw [← mul_pow]; ring_nf
        exact hM_le.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n)
      exact max_le he2_pow hM_pow
    have hlogM_ge2 : 2 ≤ Real.log (max (Real.exp 2) M) := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (max (Real.exp 2) M) :=
          Real.log_le_log (Real.exp_pos 2) (le_max_left _ _)
    have hlogM_pos : 0 < Real.log (max (Real.exp 2) M) := by linarith
    have hlogM_le : Real.log (max (Real.exp 2) M) ≤ (n : ℝ) * Real.log B₀ := by
      calc Real.log (max (Real.exp 2) M)
          ≤ Real.log (B₀ ^ n) := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _))
            hMB
        _ = (n : ℝ) * Real.log B₀ := Real.log_pow B₀ n
    have hlogM_ge1 : 1 ≤ Real.log (max (Real.exp 2) M) := by linarith
    have hkl_ws : (klDiv P Q).toReal ≤ δ ^ 2 := by
      have h1 := toReal_klDiv_le_of_ae_rnDeriv_le hPQ_ac hM_bound
      have h2 : Real.log (max (Real.exp 2) M) ≤ (Real.log (max (Real.exp 2) M)) ^ 2 := by
        nlinarith
      have h3 : (Real.log (max (Real.exp 2) M)) ^ 2 ≤ ((n : ℝ) * Real.log B₀) ^ 2 :=
        pow_le_pow_left₀ hlogM_pos.le hlogM_le 2
      have h4 : 4 * hellingerSq P Q * Real.log (max (Real.exp 2) M) ≤ C₀ * (n : ℝ) ^ 3 * ε :=
        calc 4 * hellingerSq P Q * Real.log (max (Real.exp 2) M)
            ≤ 4 * ((n : ℝ) * (1 / c₀ + 1 / c₁) * ε) * ((n : ℝ) * Real.log B₀) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by norm_num)) (h2.trans h3)
                hlogM_pos.le (by positivity)
          _ = C₀ * (n : ℝ) ^ 3 * ε := by dsimp [C₀]; ring
      refine h1.trans (h4.trans_eq ?_)
      dsimp [ε]; field_simp [hC₀_pos.ne', hn_ge1]
    have hvar_ws : klVariation P Q ≤ δ ^ 2 := by
      have h1 := variance_llr_le_of_ae_rnDeriv_le hPQ_ac hM_bound
      have h3 : (Real.log (max (Real.exp 2) M)) ^ 2 ≤ ((n : ℝ) * Real.log B₀) ^ 2 :=
        pow_le_pow_left₀ hlogM_pos.le hlogM_le 2
      have h4 : 4 * hellingerSq P Q * (Real.log (max (Real.exp 2) M)) ^ 2 ≤
          C₀ * (n : ℝ) ^ 3 * ε :=
        calc 4 * hellingerSq P Q * (Real.log (max (Real.exp 2) M)) ^ 2
            ≤ 4 * ((n : ℝ) * (1 / c₀ + 1 / c₁) * ε) * ((n : ℝ) * Real.log B₀) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by norm_num)) h3
                (sq_nonneg _) (by positivity)
          _ = C₀ * (n : ℝ) ^ 3 * ε := by dsimp [C₀]; ring
      change variance (llr P Q) P ≤ δ ^ 2
      refine h1.trans (h4.trans_eq ?_)
      dsimp [ε]; field_simp [hC₀_pos.ne', hn_ge1]
    exact (mem_klBall_iff_of_finite δ).mpr ⟨inferInstance, fun x _ ↦ hQ_pos x, hkl_ws, hvar_ws⟩
  have hB_ge : prior.real (A₁ ∩ A₂) ≤ prior.real B := by
    have hle : prior (A₁ ∩ A₂) ≤ prior B := by
      calc prior (A₁ ∩ A₂) ≤ prior (B ∪ Sᶜ) := measure_mono fun ω hω ↦ by
            by_cases hωS : ω ∈ S
            · exact Or.inl (hsub ⟨hω, hωS⟩)
            · exact Or.inr hωS
        _ ≤ prior B + prior Sᶜ := measure_union_le B Sᶜ
        _ = prior B := by rw [hS, add_zero]
    exact ENNReal.toReal_mono (measure_ne_top prior B) hle
  have hfrac : δ ^ 2 / ((n : ℝ) * (max (n : ℝ) (Real.log (1 / δ))) ^ 2) ≤ δ ^ 2 / (n : ℝ) ^ 3 := by
    have hmax_ge : (n : ℝ) ≤ max (n : ℝ) (Real.log (1 / δ)) := le_max_left _ _
    have hden_le : (n : ℝ) ^ 3 ≤ (n : ℝ) * (max (n : ℝ) (Real.log (1 / δ))) ^ 2 := by
      calc (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 := by ring
        _ ≤ (n : ℝ) * (max (n : ℝ) (Real.log (1 / δ))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax_ge 2) (by positivity)
    exact div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hden_le
  calc c * (δ ^ 2 / ((n : ℝ) * (max (n : ℝ) (Real.log (1 / δ))) ^ 2)) ^ d
      ≤ c * (δ ^ 2 / (n : ℝ) ^ 3) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfrac d) (by positivity)
    _ = c₂ * c₃ * ε ^ d := by
        dsimp [c, ε]
        rw [div_eq_mul_inv, mul_assoc (c₂ * c₃), ← inv_pow, ← mul_pow, inv_mul_eq_div, div_div,
          mul_comm ((n : ℝ) ^ 3) C₀]
    _ ≤ prior.real (A₁ ∩ A₂) := hA_mass
    _ ≤ prior.real B := hB_ge

end PriorConcentration

/-! ### 3. Proposition 3: Hellinger Covering Number of the Model Class -/

section ModelEntropy

/-- **Proposition 3 (`prop: model entropy`, `appendix.tex:302-336`)**:
Explicit Hellinger covering-number bound for `{modelDocMeasure n ω (fun _ ↦ α₀) | ω ∈ S}` over
any parameter set `S` satisfying `(C1)` (`c₀ > 0`) and `(C2)` (`c₁ > 0`). Using an `L^∞ × L²`
simplex cover from `SimplexCovering` together with Lemma 5.1 avoids Corollary 1, so neither
`HasNonObtuseCorner` nor uniform path depth is required. -/
theorem exists_isHellingerCover_priorSupport {K V : ℕ} (T : DRT (Fin K)) :
    ∃ C_ent : ℝ, 0 < C_ent ∧
      ∀ (S : Set (FixedTreeParam T V)) {c₀ c₁ : ℝ}, 0 < c₀ → 0 < c₁ →
        (∀ ω ∈ S, AssumpC1 c₀ ω.topicMap) → (∀ ω ∈ S, AssumpC2 c₁ ω.pathProb) →
        ∀ (n : ℕ) {α₀ ε : ℝ}, 0 < α₀ → 0 < ε →
          ∃ C : Finset (Measure (Fin n → Fin V)),
            (∀ P ∈ C, IsProbabilityMeasure P) ∧
            IsHellingerCover ε {modelDocMeasure n ω (fun _ ↦ α₀) | ω ∈ S} C ∧
            (C.card : ℝ) ≤ (C_ent * max 1 (max ((n : ℝ) / (2 * c₀)) (1 / (2 * c₁)) / ε ^ 2)) ^
              (K * (V - 1) + T.digraph.leafCount - 1) := by
  classical
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  let I : ℕ := T.digraph.leafCount
  have hI_pos : 1 ≤ I := by
    dsimp [I]; rw [← fintype_card_drt_leaf]; exact Fintype.card_pos_iff.mpr T.leaf_nonempty
  have _ : NeZero I := ⟨by omega⟩
  let C_ent : ℝ := max 1 (max (12 * (V : ℝ)) (12 * (I : ℝ) * √(I : ℝ)))
  refine ⟨C_ent, lt_of_lt_of_le one_pos (le_max_left _ _),
    fun S {c₀ c₁} hc₀ hc₁ hC1 hC2 n {α₀ ε} hα₀ hε ↦ ?_⟩
  let C_n : ℝ := max ((n : ℝ) / (2 * c₀)) (1 / (2 * c₁))
  have hC_n_pos : 0 < C_n := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let d : ℕ := K * (V - 1) + I - 1
  by_cases hS : S.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hS
    obtain ⟨u₀⟩ := T.nonempty
    have hV : 0 < V := by
      by_contra h0
      have hV0 : V = 0 := by omega
      subst hV0
      have hs := (Metric.mem_euclideanStdSimplex_iff.mp (ω₀.topicMap.mem_simplex u₀)).2
      simp at hs
    have _ : NeZero V := ⟨by omega⟩
    let M : ℝ := max 1 (C_n / ε ^ 2)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hr₁_pos : (0 : ℝ) < 1 / (4 * M) := by positivity
    have hr₂_pos : (0 : ℝ) < 1 / (4 * √(I : ℝ) * M) := by
      have hI_sqrt : 0 < √(I : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hI_pos)
      positivity
    let r₁ : ℝ≥0 := ⟨1 / (4 * M), hr₁_pos.le⟩
    let r₂ : ℝ≥0 := ⟨1 / (4 * √(I : ℝ) * M), hr₂_pos.le⟩
    have hr₁_nn : 0 < r₁ := Subtype.mk_lt_mk.mpr hr₁_pos
    have hr₂_nn : 0 < r₂ := Subtype.mk_lt_mk.mpr hr₂_pos
    have hr₁_le1 : (r₁ : ℝ) ≤ 1 := by
      change 1 / (4 * M) ≤ 1; rw [div_le_one (by positivity)]; linarith
    have hr₂_le1 : (r₂ : ℝ) ≤ 1 := by
      have hI_ge1 : (1 : ℝ) ≤ √(I : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hI_pos)
      change 1 / (4 * √(I : ℝ) * M) ≤ 1
      rw [div_le_one (by positivity)]
      nlinarith
    obtain ⟨C₁_set, _, hC₁_fin, hC₁_cov, hC₁_enc⟩ := Metric.exists_set_encard_eq_coveringNumber
      (Metric.coveringNumber_euclideanStdSimplex_ne_top (d := V) hr₁_nn)
    obtain ⟨C₂_set, _, hC₂_fin, hC₂_cov, hC₂_enc⟩ := Metric.exists_set_encard_eq_coveringNumber
      (Metric.coveringNumber_euclideanStdSimplex_ne_top (d := I) hr₂_nn)
    let F₁ : Finset (EuclideanSpace ℝ (Fin V)) := hC₁_fin.toFinset
    let F₂ : Finset (EuclideanSpace ℝ (Fin I)) := hC₂_fin.toFinset
    have hF₁_card : (F₁.card : ℝ) ≤ (3 * (V : ℝ) / (r₁ : ℝ)) ^ (V - 1) := by
      have h_eq : F₁.card = (Metric.coveringNumber r₁ (Metric.euclideanStdSimplex V)).toNat := by
        have hcoe : (F₁.card : ℕ∞) = Metric.coveringNumber r₁ (Metric.euclideanStdSimplex V) := by
          rw [← Set.encard_coe_eq_coe_finsetCard, hC₁_fin.coe_toFinset, hC₁_enc]
        exact_mod_cast congrArg ENat.toNat hcoe
      rw [h_eq]
      exact Metric.toNat_coveringNumber_euclideanStdSimplex_le hr₁_nn hr₁_le1
    have hF₂_card : (F₂.card : ℝ) ≤ (3 * (I : ℝ) / (r₂ : ℝ)) ^ (I - 1) := by
      have h_eq : F₂.card = (Metric.coveringNumber r₂ (Metric.euclideanStdSimplex I)).toNat := by
        have hcoe : (F₂.card : ℕ∞) = Metric.coveringNumber r₂ (Metric.euclideanStdSimplex I) := by
          rw [← Set.encard_coe_eq_coe_finsetCard, hC₂_fin.coe_toFinset, hC₂_enc]
        exact_mod_cast congrArg ENat.toNat hcoe
      rw [h_eq]
      exact Metric.toNat_coveringNumber_euclideanStdSimplex_le hr₂_nn hr₂_le1
    let e : T.Leaf ≃ Fin I := Fintype.equivFinOfCardEq (fintype_card_drt_leaf T)
    let πVec (ω : FixedTreeParam T V) : EuclideanSpace ℝ (Fin I) :=
      (EuclideanSpace.equiv (Fin I) ℝ).symm fun i ↦ ω.pathProb.weights (e.symm i)
    have hπVec_mem (ω : FixedTreeParam T V) : πVec ω ∈ Metric.euclideanStdSimplex I := by
      refine Metric.mem_euclideanStdSimplex_iff.mpr ⟨fun i ↦ ω.pathProb.weights_nonneg _, ?_⟩
      simpa [πVec] using (Equiv.sum_comp e.symm (fun l : T.Leaf ↦ ω.pathProb.weights l)).trans
        ω.pathProb.total_of_fintype
    have hcover₁ := Metric.isCover_iff_subset_iUnion_closedBall.mp hC₁_cov
    have hcover₂ := Metric.isCover_iff_subset_iUnion_closedBall.mp hC₂_cov
    have hcell_topic (ω : FixedTreeParam T V) (u : Fin K) :
        ∃ y : {y // y ∈ F₁}, dist (ω.topicMap u) y.1 ≤ (r₁ : ℝ) := by
      obtain ⟨y, hyC, hy_dist⟩ := Set.mem_iUnion₂.mp (hcover₁ (ω.topicMap.mem_simplex u))
      exact ⟨⟨y, hC₁_fin.mem_toFinset.mpr hyC⟩, Metric.mem_closedBall.mp hy_dist⟩
    have hcell_prob (ω : FixedTreeParam T V) :
        ∃ z : {z // z ∈ F₂}, dist (πVec ω) z.1 ≤ (r₂ : ℝ) := by
      obtain ⟨z, hzC, hz_dist⟩ := Set.mem_iUnion₂.mp (hcover₂ (hπVec_mem ω))
      exact ⟨⟨z, hC₂_fin.mem_toFinset.mpr hzC⟩, Metric.mem_closedBall.mp hz_dist⟩
    let cell (ω : FixedTreeParam T V) : (Fin K → {y // y ∈ F₁}) × {z // z ∈ F₂} :=
      (fun u ↦ (hcell_topic ω u).choose, (hcell_prob ω).choose)
    let Used : Finset ((Fin K → {y // y ∈ F₁}) × {z // z ∈ F₂}) :=
      Finset.univ.filter fun c ↦ ∃ ω ∈ S, cell ω = c
    let rep (c : (Fin K → {y // y ∈ F₁}) × {z // z ∈ F₂}) : FixedTreeParam T V :=
      if hc : ∃ ω ∈ S, cell ω = c then hc.choose else ω₀
    let C : Finset (Measure (Fin n → Fin V)) :=
      Used.image fun c ↦ modelDocMeasure n (rep c) (fun _ ↦ α₀)
    refine ⟨C, ?_, ?_, ?_⟩
    · intro P hP
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hP
      exact isProbabilityMeasure_modelDocMeasure n (rep c) (fun _ ↦ hα₀)
    · rintro _ ⟨ω, hωS, rfl⟩
      let c := cell ω
      have hc : ∃ ω' ∈ S, cell ω' = c := ⟨ω, hωS, rfl⟩
      let ω' := rep c
      have hω'S : ω' ∈ S := by dsimp [ω', rep]; rw [dite_eq_left hc]; exact hc.choose_spec.1
      have hcell_eq : cell ω' = cell ω := by
        dsimp [ω', rep]; rw [dite_eq_left hc]; exact hc.choose_spec.2
      refine ⟨modelDocMeasure n ω' (fun _ ↦ α₀),
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩), ?_⟩
      let P := modelDocMeasure n ω (fun _ ↦ α₀)
      let Q := modelDocMeasure n ω' (fun _ ↦ α₀)
      have _ := isProbabilityMeasure_modelDocMeasure n ω (fun _ ↦ hα₀)
      have _ := isProbabilityMeasure_modelDocMeasure n ω' (fun _ ↦ hα₀)
      have htopic_dist (u : Fin K) : ‖ω.topicMap u - ω'.topicMap u‖ ≤ 2 * (r₁ : ℝ) := by
        have h1 : dist (ω.topicMap u) ((cell ω).1 u).1 ≤ (r₁ : ℝ) :=
          (hcell_topic ω u).choose_spec
        have h2 : dist (ω'.topicMap u) ((cell ω').1 u).1 ≤ (r₁ : ℝ) :=
          (hcell_topic ω' u).choose_spec
        rw [hcell_eq] at h2
        rw [← dist_eq_norm]
        exact (dist_triangle_right _ _ _).trans (by linarith)
      have hprob_norm : ‖πVec ω - πVec ω'‖ ≤ 2 * (r₂ : ℝ) := by
        have h1 : dist (πVec ω) (cell ω).2.1 ≤ (r₂ : ℝ) := (hcell_prob ω).choose_spec
        have h2 : dist (πVec ω') (cell ω').2.1 ≤ (r₂ : ℝ) := (hcell_prob ω').choose_spec
        rw [hcell_eq] at h2
        rw [← dist_eq_norm]
        exact (dist_triangle_right _ _ _).trans (by linarith)
      have hprob_l1 : ∑ l ∈ T.leafFinset, |ω.pathProb.weights l - ω'.pathProb.weights l| ≤
          2 * √(I : ℝ) * (r₂ : ℝ) := by
        have hleaf_univ : T.leafFinset = Finset.univ := by ext l; simp
        have hsum_eq : ∑ l ∈ T.leafFinset, |ω.pathProb.weights l - ω'.pathProb.weights l| =
            ∑ i : Fin I, |(πVec ω - πVec ω') i| := by
          rw [hleaf_univ, ← Equiv.sum_comp e.symm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [πVec]
        rw [hsum_eq]
        exact (Metric.sum_abs_le_sqrt_mul_norm (πVec ω - πVec ω')).trans
          (by nlinarith [Real.sqrt_nonneg (I : ℝ)])
      have hkl_le := klDiv_modelDocMeasure_le_wasserstein ω ω' hc₀ hc₁
        (hC1 ω' hω'S) (hC2 ω' hω'S) (fun _ ↦ hα₀) (fun _ ↦ hα₀) n (Equiv.refl _)
      have hsum_w : ∑ l ∈ T.leafFinset, ω.pathProb.weights l = 1 := by
        have hleaf_univ : T.leafFinset = Finset.univ := by ext l; simp
        rw [hleaf_univ, ω.pathProb.total_of_fintype]
      have hW_sum : ∑ l ∈ T.leafFinset, ω.pathProb.weights l *
          (wassersteinEDist 1 (componentMixingMeasure T ω.topicMap l α₀)
            (componentMixingMeasure T ω'.topicMap l α₀)).toReal ≤ 2 * (r₁ : ℝ) := by
        have hW_l (l : T.Leaf) :
            (wassersteinEDist 1 (componentMixingMeasure T ω.topicMap l α₀)
              (componentMixingMeasure T ω'.topicMap l α₀)).toReal ≤ 2 * (r₁ : ℝ) :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (wassersteinEDist_componentMixingMeasure_le T ω.topicMap ω'.topicMap l α₀
              (2 * (r₁ : ℝ)) fun u _ ↦ htopic_dist u)).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        calc ∑ l ∈ T.leafFinset, ω.pathProb.weights l * _
            ≤ ∑ l ∈ T.leafFinset, ω.pathProb.weights l * (2 * (r₁ : ℝ)) :=
              Finset.sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_left (hW_l l) (ω.pathProb.weights_nonneg l)
          _ = 2 * (r₁ : ℝ) := by rw [← Finset.sum_mul, hsum_w, one_mul]
      have hπ_sum : ∑ l ∈ T.leafFinset, ω.pathProb.weights l *
          |ω.pathProb.weights l - ω'.pathProb.weights l| ≤ 2 * √(I : ℝ) * (r₂ : ℝ) :=
        calc ∑ l ∈ T.leafFinset, ω.pathProb.weights l *
              |ω.pathProb.weights l - ω'.pathProb.weights l|
            ≤ ∑ l ∈ T.leafFinset, 1 * |ω.pathProb.weights l - ω'.pathProb.weights l| :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
                (pathProb_weights_le_one T ω.pathProb l) (abs_nonneg _)
          _ = ∑ l ∈ T.leafFinset, |ω.pathProb.weights l - ω'.pathProb.weights l| := by simp
          _ ≤ 2 * √(I : ℝ) * (r₂ : ℝ) := hprob_l1
      have hkl_fin := klDiv_modelDocMeasure_ne_top ω ω' hc₀ hc₁ (hC1 ω' hω'S) (hC2 ω' hω'S)
        (fun _ ↦ hα₀) (fun _ ↦ hα₀) n
      have hhell_sq : hellingerMetric P Q ^ 2 ≤ ε ^ 2 := by
        have h1 := hellingerMetric_sq_le_half_toReal_klDiv hkl_fin
        have h2 : (klDiv P Q).toReal ≤
            ((n : ℝ) / c₀) * (2 * (r₁ : ℝ)) + (1 / c₁) * (2 * √(I : ℝ) * (r₂ : ℝ)) :=
          hkl_le.trans (add_le_add (mul_le_mul_of_nonneg_left hW_sum (by positivity))
            (mul_le_mul_of_nonneg_left hπ_sum (by positivity)))
        have h3 : (klDiv P Q).toReal / 2 ≤
            C_n * (2 * (r₁ : ℝ) + 2 * √(I : ℝ) * (r₂ : ℝ)) := by
          have hCn1 : (n : ℝ) / (2 * c₀) ≤ C_n := le_max_left _ _
          have hCn2 : 1 / (2 * c₁) ≤ C_n := le_max_right _ _
          have hr1_nn : (0 : ℝ) ≤ 2 * (r₁ : ℝ) := by positivity
          have hr2_nn : (0 : ℝ) ≤ 2 * √(I : ℝ) * (r₂ : ℝ) := by positivity
          have hsplit : (((n : ℝ) / c₀) * (2 * (r₁ : ℝ)) +
              (1 / c₁) * (2 * √(I : ℝ) * (r₂ : ℝ))) / 2 =
              ((n : ℝ) / (2 * c₀)) * (2 * (r₁ : ℝ)) +
              (1 / (2 * c₁)) * (2 * √(I : ℝ) * (r₂ : ℝ)) := by ring
          calc (klDiv P Q).toReal / 2
              ≤ ((n : ℝ) / (2 * c₀)) * (2 * (r₁ : ℝ)) +
                  (1 / (2 * c₁)) * (2 * √(I : ℝ) * (r₂ : ℝ)) := by linarith
            _ ≤ C_n * (2 * (r₁ : ℝ)) + C_n * (2 * √(I : ℝ) * (r₂ : ℝ)) :=
                add_le_add (mul_le_mul_of_nonneg_right hCn1 hr1_nn)
                  (mul_le_mul_of_nonneg_right hCn2 hr2_nn)
            _ = C_n * (2 * (r₁ : ℝ) + 2 * √(I : ℝ) * (r₂ : ℝ)) := by ring
        have hsum_r : 2 * (r₁ : ℝ) + 2 * √(I : ℝ) * (r₂ : ℝ) = 1 / M := by
          have hI_sqrt_ne : √(I : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (by exact_mod_cast hI_pos)).ne'
          change 2 * (1 / (4 * M)) + 2 * √(I : ℝ) * (1 / (4 * √(I : ℝ) * M)) = 1 / M
          field_simp [hM1, hI_sqrt_ne]
          ring
        have hCnM : C_n * (1 / M) ≤ ε ^ 2 := by
          have hCM : C_n / ε ^ 2 ≤ M := le_max_right _ _
          calc C_n * (1 / M) = C_n / M := by ring
            _ ≤ ε ^ 2 := (div_le_iff₀ (lt_of_lt_of_le one_pos hM1)).mpr
                ((div_le_iff₀ (sq_pos_of_pos hε)).mp hCM |>.trans_eq (mul_comm _ _))
        exact h1.trans (h3.trans (by rw [hsum_r]; exact hCnM))
      exact le_of_pow_le_pow_left₀ two_ne_zero hε.le hhell_sq
    · have hcard_le : C.card ≤ F₁.card ^ K * F₂.card := by
        calc C.card ≤ Used.card := Finset.card_image_le
          _ ≤ Fintype.card ((Fin K → {y // y ∈ F₁}) × {z // z ∈ F₂}) := Finset.card_le_univ _
          _ = F₁.card ^ K * F₂.card := by simp [Fintype.card_coe]
      have h1 : (F₁.card : ℝ) ≤ (C_ent * M) ^ (V - 1) := by
        refine hF₁_card.trans (pow_le_pow_left₀ (by positivity) ?_ (V - 1))
        have h12 : 3 * (V : ℝ) / (r₁ : ℝ) = 12 * (V : ℝ) * M := by
          change 3 * (V : ℝ) / (1 / (4 * M)) = _; rw [div_div_eq_mul_div, div_one]; ring
        rw [h12]
        exact mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right (1 : ℝ) _)) (by positivity)
      have h2 : (F₂.card : ℝ) ≤ (C_ent * M) ^ (I - 1) := by
        refine hF₂_card.trans (pow_le_pow_left₀ (by positivity) ?_ (I - 1))
        have h12 : 3 * (I : ℝ) / (r₂ : ℝ) = 12 * (I : ℝ) * √(I : ℝ) * M := by
          change 3 * (I : ℝ) / (1 / (4 * √(I : ℝ) * M)) = _
          rw [div_div_eq_mul_div, div_one]; ring
        rw [h12]
        exact mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right (1 : ℝ) _)) (by positivity)
      have hexp : K * (V - 1) + (I - 1) = d := (Nat.add_sub_assoc hI_pos _).symm
      calc (C.card : ℝ) ≤ (F₁.card : ℝ) ^ K * (F₂.card : ℝ) := by exact_mod_cast hcard_le
        _ ≤ ((C_ent * M) ^ (V - 1)) ^ K * (C_ent * M) ^ (I - 1) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 K) h2 (Nat.cast_nonneg _)
              (by positivity)
        _ = (C_ent * M) ^ (K * (V - 1) + (I - 1)) := by
            rw [← pow_mul, mul_comm (V - 1) K, ← pow_add]
        _ = (C_ent * M) ^ d := by rw [hexp]
  · refine ⟨∅, by simp, ?_, ?_⟩
    · rintro _ ⟨ω, hω, rfl⟩; exact absurd ⟨ω, hω⟩ hS
    · simp only [Finset.card_empty, Nat.cast_zero]; positivity

end ModelEntropy

/-! ### 4. Theorem 3: Posterior Density Contraction Rates -/

section DensityContractionTheorem

private lemma real_exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
    simpa using this
  have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hle : Real.exp 1 ≤ 4 := by
    rw [hsq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hne : Real.exp 1 ≠ 4 := fun heq ↦ by
    have h2 : (Real.exp (1 / 2 : ℝ) - 2) * (Real.exp (1 / 2 : ℝ) + 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp h2 with h | h
    · have hpow : (Real.exp (-(1 / 2 : ℝ))) = 1 / 2 := by
        rw [Real.exp_neg, show Real.exp (1 / 2 : ℝ) = 2 by linarith]; norm_num
      have hstrict := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
      linarith
    · linarith [Real.exp_pos (1 / 2 : ℝ)]
  exact lt_of_le_of_ne hle hne

private lemma real_log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * √x := by
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx
  have hs_pos : 0 < √x := Real.sqrt_pos.mpr hx_pos
  have hsq : Real.log x = 2 * Real.log (√x) := by
    conv_lhs => rw [← Real.sq_sqrt hx_pos.le]
    rw [Real.log_pow]; push_cast; ring
  rw [hsq]
  linarith [Real.log_le_sub_one_of_pos hs_pos]

private lemma tendsto_log_div_self :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (nhds 0) := by
  have hsqrt_atTop : Tendsto (fun m : ℕ ↦ √(m : ℝ)) atTop atTop := by
    simpa [Function.comp_def, Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have h2div : Tendsto (fun m : ℕ ↦ 2 / √(m : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2div ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_nonneg (Real.log_nonneg hm1) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm0 : 0 < (m : ℝ) := by positivity
    have hs_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm0
    rw [div_le_div_iff₀ hm0 hs_pos]
    nlinarith [Real.mul_self_sqrt hm0.le, real_log_le_two_sqrt hm1]

private lemma measurableSet_assumpC1_C2 {K V : ℕ} (T : DRT (Fin K)) (c₀ c₁ : ℝ) :
    MeasurableSet {ω : FixedTreeParam T V | AssumpC1 c₀ ω.topicMap ∧ AssumpC2 c₁ ω.pathProb} := by
  have heq : {ω : FixedTreeParam T V | AssumpC1 c₀ ω.topicMap ∧ AssumpC2 c₁ ω.pathProb} =
      (⋂ u : Fin K, ⋂ v : Fin V, {ω : FixedTreeParam T V | c₀ ≤ ω.topicMap u v}) ∩
      (⋂ l : T.Leaf, {ω : FixedTreeParam T V | c₁ ≤ ω.pathProb.weights l}) := by
    ext ω; simp [assumpC1_iff, assumpC2_iff]
  rw [heq]
  refine (MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
    ((EuclideanSpace.proj v).continuous.comp (continuous_topicMap_eval T u)).measurable
      measurableSet_Ici).inter (MeasurableSet.iInter fun l ↦
    (continuous_pathProb_weights T l).measurable measurableSet_Ici)

private lemma klBall_lower_bound_step {m n d : ℕ} {c_kl ε N : ℝ}
    (hm_ge4 : 4 ≤ m) (hn1 : 1 ≤ n) (hN_ge4 : 4 ≤ N) (hlogN : 1 ≤ Real.log N)
    (hm_le_N : (m : ℝ) ≤ N) (hn_le_N : (n : ℝ) ≤ N)
    (hc_kl : 0 < c_kl) (hmck : 1 / c_kl ≤ (m : ℝ))
    (hεk : 0 < ε) (hεk_sq : (m : ℝ) * ε ^ 2 = Real.log N) :
    Real.exp (-((4 * d + 1 : ℕ) : ℝ) * ((m : ℝ) * ε ^ 2)) ≤
      c_kl * (ε ^ 2 / ((n : ℝ) * (max (n : ℝ) (Real.log (1 / ε))) ^ 2)) ^ d := by
  have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN_pos : 0 < N := by linarith
  have hε_sq_ge : 1 / N ≤ ε ^ 2 := by
    have h1 : 1 / (m : ℝ) ≤ Real.log N / (m : ℝ) :=
      div_le_div_of_nonneg_right hlogN hm_pos'.le
    have h2 : 1 / N ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_left zero_le_one hm_pos' hm_le_N
    have h3 : ε ^ 2 = Real.log N / (m : ℝ) := (eq_div_iff hm_pos'.ne').mpr (by linarith)
    rw [h3]
    exact h2.trans h1
  have hinv_ε_le : 1 / ε ≤ N := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hN_pos.le ?_
    rw [div_pow, one_pow]
    refine (div_le_iff₀ (sq_pos_of_pos hεk)).mpr ?_
    calc (1 : ℝ) = (1 / N) * N := by field_simp [hN_pos.ne']
      _ ≤ ε ^ 2 * N := mul_le_mul_of_nonneg_right hε_sq_ge hN_pos.le
      _ ≤ ε ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = N ^ 2 * ε ^ 2 := mul_comm _ _
  have hlog_inv_le : Real.log (1 / ε) ≤ N := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.mpr hεk)
    linarith
  have hmax_le_N : max (n : ℝ) (Real.log (1 / ε)) ≤ N := max_le hn_le_N hlog_inv_le
  have hden_le : (n : ℝ) * (max (n : ℝ) (Real.log (1 / ε))) ^ 2 ≤ N ^ 3 := by
    have hmax0 : 0 ≤ max (n : ℝ) (Real.log (1 / ε)) := le_trans hn_pos'.le (le_max_left _ _)
    calc (n : ℝ) * (max (n : ℝ) (Real.log (1 / ε))) ^ 2
        ≤ N * N ^ 2 := mul_le_mul hn_le_N (pow_le_pow_left₀ hmax0 hmax_le_N 2)
            (sq_nonneg _) hN_pos.le
      _ = N ^ 3 := by ring
  have hbase_ge : (N ^ 4)⁻¹ ≤ ε ^ 2 / ((n : ℝ) * (max (n : ℝ) (Real.log (1 / ε))) ^ 2) := by
    have hden_pos : 0 < (n : ℝ) * (max (n : ℝ) (Real.log (1 / ε))) ^ 2 :=
      mul_pos hn_pos' (sq_pos_of_pos (lt_of_lt_of_le hn_pos' (le_max_left _ _)))
    calc (N ^ 4)⁻¹ = (1 / N) / N ^ 3 := by field_simp [hN_pos.ne']
      _ ≤ ε ^ 2 / N ^ 3 := div_le_div_of_nonneg_right hε_sq_ge (by positivity)
      _ ≤ ε ^ 2 / ((n : ℝ) * (max (n : ℝ) (Real.log (1 / ε))) ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  have hc_ge : N⁻¹ ≤ c_kl := by
    calc N⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hm_pos' hm_le_N
      _ ≤ c_kl := (inv_le_comm₀ hm_pos' hc_kl).mpr (by simpa only [one_div] using hmck)
  have hexp_eq :
      Real.exp (-((4 * d + 1 : ℕ) : ℝ) * ((m : ℝ) * ε ^ 2)) = (N ^ (4 * d + 1))⁻¹ := by
    rw [hεk_sq, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN_pos]
  rw [hexp_eq]
  calc (N ^ (4 * d + 1))⁻¹ = (N * (N ^ 4) ^ d)⁻¹ := by rw [← pow_mul, ← pow_succ']
    _ = N⁻¹ * ((N ^ 4)⁻¹) ^ d := by rw [mul_inv, inv_pow]
    _ ≤ c_kl * (ε ^ 2 / ((n : ℝ) * (max (n : ℝ) (Real.log (1 / ε))) ^ 2)) ^ d :=
        mul_le_mul hc_ge (pow_le_pow_left₀ (by positivity) hbase_ge d) (by positivity) hc_kl.le

private lemma covering_card_upper_bound_step {m n d : ℕ}
    {C_ent c₀ c₁ M ε N : ℝ}
    (hC_ent : 0 < C_ent) (hc₀ : 0 < c₀)
    (hM33 : 33 ≤ M) (hN_ge4 : 4 ≤ N) (hlogN : 1 ≤ Real.log N)
    (hm_le_N : (m : ℝ) ≤ N) (hn_le_N : (n : ℝ) ≤ N) (hm_ge4 : 4 ≤ m)
    (hεk : 0 < ε) (hεk_sq : (m : ℝ) * ε ^ 2 = Real.log N)
    (hKd : (max 1 C_ent * max 1 (max (1 / (2 * c₀)) (1 / (2 * c₁)))) ^ d ≤ (m : ℝ)) :
    (C_ent * max 1 (max ((n : ℝ) / (2 * c₀)) (1 / (2 * c₁)) / ((M * ε) / 33) ^ 2)) ^ d ≤
      Real.exp (((2 * d + 1 : ℕ) : ℝ) * ((m : ℝ) * ε ^ 2)) := by
  let A_cov : ℝ := max (1 / (2 * c₀)) (1 / (2 * c₁))
  let K₀ : ℝ := max 1 C_ent * max 1 A_cov
  have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hN_pos : 0 < N := by linarith
  have hN_ge1 : 1 ≤ N := by linarith
  have hε_sq_ge : 1 / N ≤ ε ^ 2 := by
    have h1 : 1 / (m : ℝ) ≤ Real.log N / (m : ℝ) :=
      div_le_div_of_nonneg_right hlogN hm_pos'.le
    have h2 : 1 / N ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_left zero_le_one hm_pos' hm_le_N
    have h3 : ε ^ 2 = Real.log N / (m : ℝ) := (eq_div_iff hm_pos'.ne').mpr (by linarith)
    rw [h3]
    exact h2.trans h1
  have hr_sq_ge : 1 / N ≤ ((M * ε) / 33) ^ 2 := by
    have hM_div : 1 ≤ M / 33 := (one_le_div (by norm_num)).mpr hM33
    have hmul : ε ≤ (M * ε) / 33 := by
      calc ε = 1 * ε := (one_mul _).symm
        _ ≤ (M / 33) * ε := mul_le_mul_of_nonneg_right hM_div hεk.le
        _ = (M * ε) / 33 := by ring
    exact hε_sq_ge.trans (pow_le_pow_left₀ hεk.le hmul 2)
  have hCn_le : max ((n : ℝ) / (2 * c₀)) (1 / (2 * c₁)) ≤ A_cov * N := by
    refine max_le ?_ ?_
    · calc (n : ℝ) / (2 * c₀) = (1 / (2 * c₀)) * (n : ℝ) := by ring
        _ ≤ A_cov * N := mul_le_mul (le_max_left _ _) hn_le_N (Nat.cast_nonneg _)
            (by positivity)
    · calc 1 / (2 * c₁) = (1 / (2 * c₁)) * 1 := (mul_one _).symm
        _ ≤ A_cov * N := mul_le_mul (le_max_right _ _) hN_ge1 zero_le_one (by positivity)
  have hfrac_le : max ((n : ℝ) / (2 * c₀)) (1 / (2 * c₁)) / ((M * ε) / 33) ^ 2 ≤
      A_cov * N ^ 2 := by
    calc max ((n : ℝ) / (2 * c₀)) (1 / (2 * c₁)) / ((M * ε) / 33) ^ 2
        ≤ (A_cov * N) / (1 / N) :=
          div_le_div₀ (by positivity) hCn_le (by positivity) hr_sq_ge
      _ = A_cov * N ^ 2 := by field_simp [hN_pos.ne']
  have hbase_le : C_ent * max 1 (max ((n : ℝ) / (2 * c₀)) (1 / (2 * c₁)) /
      ((M * ε) / 33) ^ 2) ≤ K₀ * N ^ 2 := by
    have hmax_le : max 1 (max ((n : ℝ) / (2 * c₀)) (1 / (2 * c₁)) /
        ((M * ε) / 33) ^ 2) ≤ max 1 A_cov * N ^ 2 := by
      refine max_le ?_ ?_
      · calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ max 1 A_cov * N ^ 2 :=
              mul_le_mul (le_max_left _ _) (one_le_pow₀ hN_ge1) zero_le_one (by positivity)
      · exact hfrac_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    calc C_ent * max 1 (max ((n : ℝ) / (2 * c₀)) (1 / (2 * c₁)) / ((M * ε) / 33) ^ 2)
        ≤ max 1 C_ent * (max 1 A_cov * N ^ 2) :=
          mul_le_mul (le_max_right _ _) hmax_le (by positivity) (by positivity)
      _ = K₀ * N ^ 2 := by dsimp [K₀]; ring
  have hexp_eq : Real.exp (((2 * d + 1 : ℕ) : ℝ) * ((m : ℝ) * ε ^ 2)) = N ^ (2 * d + 1) := by
    rw [hεk_sq, Real.exp_nat_mul, Real.exp_log hN_pos]
  rw [hexp_eq]
  calc (C_ent * max 1 (max ((n : ℝ) / (2 * c₀)) (1 / (2 * c₁)) / ((M * ε) / 33) ^ 2)) ^ d
      ≤ (K₀ * N ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hbase_le d
    _ = K₀ ^ d * N ^ (2 * d) := by rw [mul_pow, ← pow_mul]
    _ ≤ N * N ^ (2 * d) := mul_le_mul_of_nonneg_right (hKd.trans hm_le_N) (by positivity)
    _ = N ^ (2 * d + 1) := by rw [← pow_succ']

private lemma density_contraction_seq {K V : ℕ} {T : DRT (Fin K)}
    (prior : Measure (FixedTreeParam T V)) [IsProbabilityMeasure prior]
    {S : Set (FixedTreeParam T V)} (hS : prior Sᶜ = 0)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hC1 : ∀ ω ∈ S, AssumpC1 c₀ ω.topicMap) (hC2 : ∀ ω ∈ S, AssumpC2 c₁ ω.pathProb)
    (ωstar : FixedTreeParam T V) (hωstar : ωstar ∈ S)
    {c₂ c₃ ε₀ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hε₀ : 0 < ε₀)
    (hPrior_topic : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₂ * ε ^ (K * (V - 1)) ≤
        prior.real {ω | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε})
    (hPrior_prob : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₃ * ε ^ (T.digraph.leafCount - 1) ≤
        prior.real {ω | ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε})
    (hPrior_indep : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      IndepSet {ω : FixedTreeParam T V | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε}
        {ω : FixedTreeParam T V |
          ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε}
        prior)
    {α₀ : ℝ} (hα₀ : 0 < α₀)
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn1 : ∀ᶠ k in atTop, 1 ≤ n k)
    (hlog : Tendsto (fun k ↦ Real.log (n k : ℝ) / (m k : ℝ)) atTop (nhds 0)) :
    ∃ C > 0, ∀ (η : ∀ k : ℕ, Kernel (Fin (m k) → Fin (n k) → Fin V) (FixedTreeParam T V)),
      [∀ k, IsMarkovKernel (η k)] →
      (∀ k, IsBayesPosterior prior
        (@iidProductKernel _ _ _ _ (m k) (modelDocKernel T (fun _ ↦ α₀) (n k))
          (isMarkovKernel_modelDocKernel T (fun _ ↦ hα₀) (n k)))
        (η k)) →
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun k ↦ (corpusMeasure (m k) (n k) ωstar (fun _ ↦ α₀)).real
          {x | δ ≤ (η k x).real {ω | C * √(Real.log (max (m k : ℝ) (n k : ℝ)) / (m k : ℝ)) ≤
            hellingerMetric (modelDocMeasure (n k) ωstar (fun _ ↦ α₀))
              (modelDocMeasure (n k) ω (fun _ ↦ α₀))}}) atTop (nhds 0) := by
  let d : ℕ := K * (V - 1) + T.digraph.leafCount - 1
  let c₁_fc : ℝ := (4 * d + 1 : ℕ)
  let c₂_fc : ℝ := (2 * d + 1 : ℕ)
  let M : ℝ := max 33 (4 * √(c₁_fc + c₂_fc + 4))
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hM33 : (33 : ℝ) ≤ M := le_max_left _ _
  have hM_sq : 16 * (c₁_fc + c₂_fc + 4) ≤ M ^ 2 := by
    have h4 : 4 * √(c₁_fc + c₂_fc + 4) ≤ M := le_max_right _ _
    have hsq := pow_le_pow_left₀ (by positivity) h4 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  obtain ⟨c_kl, hc_kl, δ₀, hδ₀, hkl_ball⟩ := klBall_prior_mass_ge prior hS hc₀ hc₁ hC1 hC2
    ωstar hωstar hc₂ hc₃ hε₀ hPrior_topic hPrior_prob hPrior_indep hα₀
  obtain ⟨C_ent, hC_ent, hent⟩ := exists_isHellingerCover_priorSupport T
  let sieve : Set (FixedTreeParam T V) := {ω | AssumpC1 c₀ ω.topicMap ∧ AssumpC2 c₁ ω.pathProb}
  have hsieve_meas : MeasurableSet sieve := measurableSet_assumpC1_C2 T c₀ c₁
  have hsieve_sub : S ⊆ sieve := fun ω hω ↦ ⟨hC1 ω hω, hC2 ω hω⟩
  have hsieve_null : prior sieveᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsieve_sub) hS
  have hsieve_real_zero : prior.real sieveᶜ = 0 := by simp [Measure.real, hsieve_null]
  let N : ℕ → ℝ := fun k ↦ max (m k : ℝ) (n k : ℝ)
  let ε : ℕ → ℝ := fun k ↦ √(Real.log (N k) / (m k : ℝ))
  have hm_ge4 : ∀ᶠ k in atTop, 4 ≤ m k := hm.eventually (eventually_ge_atTop 4)
  have hN_ge4 : ∀ᶠ k in atTop, (4 : ℝ) ≤ N k := hm_ge4.mono fun k hk ↦
    (show (4 : ℝ) ≤ (m k : ℝ) by exact_mod_cast hk).trans (le_max_left _ _)
  have hlogN_ge1 : ∀ᶠ k in atTop, 1 ≤ Real.log (N k) := hN_ge4.mono fun k hk ↦ by
    have hexp1 : Real.exp 1 ≤ N k := real_exp_one_lt_four.le.trans hk
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N k) := Real.log_le_log (Real.exp_pos 1) hexp1
  have hm_pos : ∀ᶠ k in atTop, (0 : ℝ) < (m k : ℝ) := hm_ge4.mono fun k hk ↦ by
    have : 1 ≤ m k := by omega
    exact_mod_cast this
  have hε_pos : ∀ᶠ k in atTop, 0 < ε k := (hm_pos.and hlogN_ge1).mono fun k ⟨hmk, hlk⟩ ↦
    Real.sqrt_pos.mpr (div_pos (by linarith) hmk)
  have hε_sq : ∀ᶠ k in atTop, (m k : ℝ) * ε k ^ 2 = Real.log (N k) :=
    (hm_pos.and hlogN_ge1).mono fun k ⟨hmk, hlk⟩ ↦ by
      rw [show ε k ^ 2 = Real.log (N k) / (m k : ℝ) from
        Real.sq_sqrt (div_pos (by linarith) hmk).le]
      field_simp [hmk.ne']
  have hN_atTop : Tendsto N atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ eventually_atTop.mp <|
      (hm.eventually (eventually_ge_atTop (Nat.ceil b))).mono fun k hk ↦
        (Nat.le_ceil b).trans ((by exact_mod_cast hk : (Nat.ceil b : ℝ) ≤ (m k : ℝ)).trans
          (le_max_left _ _))
  have hmε_atTop : Tendsto (fun k ↦ (m k : ℝ) * ε k ^ 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp hN_atTop).congr' (hε_sq.mono fun _ h ↦ h.symm)
  have hlog_m : Tendsto (fun k ↦ Real.log (m k : ℝ) / (m k : ℝ)) atTop (nhds 0) :=
    tendsto_log_div_self.comp hm
  have hlog_max_zero : Tendsto (fun k ↦ Real.log (N k) / (m k : ℝ)) atTop (nhds 0) := by
    have heq : ∀ᶠ k in atTop,
        Real.log (N k) / (m k : ℝ) =
          max (Real.log (m k : ℝ) / (m k : ℝ)) (Real.log (n k : ℝ) / (m k : ℝ)) := by
      filter_upwards [hm_ge4, hn1] with k hmk hnk
      have hm_pos' : (0 : ℝ) < (m k : ℝ) := by exact_mod_cast (by omega : 0 < m k)
      have hn_pos' : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast (by omega : 0 < n k)
      rw [show Real.log (N k) = max (Real.log (m k : ℝ)) (Real.log (n k : ℝ)) by
        dsimp [N]
        rcases le_total (m k : ℝ) (n k : ℝ) with hle | hle
        · rw [max_eq_right hle, max_eq_right (Real.log_le_log hm_pos' hle)]
        · rw [max_eq_left hle, max_eq_left (Real.log_le_log hn_pos' hle)]]
      exact (max_div_div_right hm_pos'.le (Real.log (m k : ℝ)) (Real.log (n k : ℝ))).symm
    simpa only [max_self] using (hlog_m.max hlog).congr' (heq.mono fun _ h ↦ h.symm)
  have hε_zero : Tendsto ε atTop (nhds 0) := by
    have := Real.continuous_sqrt.continuousAt.tendsto.comp hlog_max_zero
    simpa only [Function.comp_def, Real.sqrt_zero] using this
  have hε_le_min : ∀ᶠ k in atTop, ε k ≤ min δ₀ 1 :=
    hε_zero.eventually (eventually_le_nhds (lt_min hδ₀ one_pos))
  have hm_ge_inv_c : ∀ᶠ k in atTop, 1 / c_kl ≤ (m k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hm).eventually (eventually_ge_atTop (1 / c_kl))
  let K₀ : ℝ := max 1 C_ent * max 1 (max (1 / (2 * c₀)) (1 / (2 * c₁)))
  have hm_ge_Kd : ∀ᶠ k in atTop, K₀ ^ d ≤ (m k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hm).eventually (eventually_ge_atTop (K₀ ^ d))
  let r_cov : ℕ → ℝ := fun k ↦ if 0 < ε k then (M * ε k) / 33 else 1
  have hr_cov_pos : ∀ k, 0 < r_cov k := fun k ↦ by
    dsimp [r_cov]; split_ifs with hk <;> [positivity; exact one_pos]
  let C_cov_all := fun k ↦ hent sieve hc₀ hc₁ (fun _ hω ↦ hω.1) (fun _ hω ↦ hω.2)
    (n k) hα₀ (hr_cov_pos k)
  let C : ∀ k, Finset (Measure (Fin (n k) → Fin V)) := fun k ↦ (C_cov_all k).choose
  have hC_prob : ∀ᶠ k in atTop, ∀ P ∈ C k, IsProbabilityMeasure P :=
    Eventually.of_forall fun k ↦ (C_cov_all k).choose_spec.1
  have hC_cov : ∀ᶠ k in atTop, IsHellingerCover ((M * ε k) / 33)
      ((modelDocKernel T (fun _ ↦ α₀) (n k) '' sieve) ∩
        {P | M * ε k ≤ hellingerMetric (modelDocKernel T (fun _ ↦ α₀) (n k) ωstar) P})
      (C k) := hε_pos.mono fun k hk ↦ by
    have hr_eq : r_cov k = (M * ε k) / 33 := by simp [r_cov, hk]
    rintro P ⟨hP_im, _⟩
    obtain ⟨Q, hQ_mem, hQ_dist⟩ := (C_cov_all k).choose_spec.2.1 P hP_im
    exact ⟨Q, hQ_mem, hr_eq ▸ hQ_dist⟩
  have hB_mass : ∀ᶠ k in atTop,
      Real.exp (-c₁_fc * ((m k : ℝ) * ε k ^ 2)) ≤
        prior.real {ω | modelDocKernel T (fun _ ↦ α₀) (n k) ω ∈
          klBall (modelDocKernel T (fun _ ↦ α₀) (n k) ωstar) (ε k)} := by
    filter_upwards [hm_ge4, hn1, hlogN_ge1, hε_pos, hε_sq, hε_le_min, hm_ge_inv_c, hN_ge4]
      with k hmk hnk hlogN hεk hεk_sq hεk_min hmck hNk
    have hlow := klBall_lower_bound_step (d := d) hmk hnk hNk hlogN (le_max_left _ _)
      (le_max_right _ _) hc_kl hmck hεk hεk_sq
    have hkl := hkl_ball (n k) hnk (ε k) hεk (hεk_min.trans (min_le_left _ _))
    exact hlow.trans (by simpa only [c₁_fc, d, modelDocKernel_apply] using hkl)
  have hC_card : ∀ᶠ k in atTop,
      ((C k).card : ℝ) ≤ Real.exp (c₂_fc * ((m k : ℝ) * ε k ^ 2)) := by
    filter_upwards [hm_ge4, hn1, hlogN_ge1, hε_pos, hε_sq, hN_ge4, hm_ge_Kd] with
      k hmk hnk hlogN hεk hεk_sq hNk hKd
    have hcard : ((C k).card : ℝ) ≤
        (C_ent * max 1 (max ((n k : ℝ) / (2 * c₀)) (1 / (2 * c₁)) /
          ((M * ε k) / 33) ^ 2)) ^ d := by
      have hr_eq : r_cov k = (M * ε k) / 33 := by simp [r_cov, hεk]
      refine (C_cov_all k).choose_spec.2.2.trans_eq ?_
      rw [hr_eq]
    have hup := covering_card_upper_bound_step (d := d) hC_ent hc₀ hM33 hNk hlogN
      (le_max_left _ _) (le_max_right _ _) hmk hεk hεk_sq hKd
    exact hcard.trans (by simpa only [c₂_fc] using hup)
  have hsieve_res : ∀ᶠ k in atTop,
      prior.real sieveᶜ ≤ Real.exp (-(c₁_fc + 3) * ((m k : ℝ) * ε k ^ 2)) :=
    Eventually.of_forall fun k ↦ hsieve_real_zero.symm ▸ (Real.exp_pos _).le
  refine ⟨M, hM_pos, fun η _ hη δ hδ ↦ ?_⟩
  have hm_ge1 : ∀ᶠ k in atTop, 1 ≤ m k := hm_ge4.mono fun _ hk ↦ by omega
  have hc₂_nn : 0 ≤ c₂_fc := by positivity
  let _ : ∀ k, IsMarkovKernel (modelDocKernel (V := V) T (fun _ ↦ α₀) (n k)) :=
    fun k ↦ isMarkovKernel_modelDocKernel T (fun _ ↦ hα₀) (n k)
  have hconc := finiteBayesPosterior_tendsto_contraction hm_ge1
    (fun k ↦ modelDocKernel (V := V) T (fun _ ↦ α₀) (n k)) (Eventually.of_forall hη)
    (fun _ ↦ ωstar) hε_pos hmε_atTop (Eventually.of_forall fun _ ↦ hsieve_meas) hC_prob
    hM_pos.le hc₂_nn hM_sq hC_cov hB_mass hC_card hsieve_res hδ
  simpa only [ε, N, modelDocKernel_apply, corpusMeasure_def, iidProductMeasure_def] using hconc

/-- **Theorem 3(a) (`thm: density contraction rate`, `body.tex:459-462`)**:
Fixed document length `n`: for a prior `prior` supported on `S` satisfying `(C1)` and `(C2)` and
with small-ball mass lower bounds around `ω* ∈ S`, there exists `C > 0` depending only on
`(K, V, T)` such that the posterior contracts around `p_{n,ω*}` in Hellinger distance at rate
`C * √(log m / m)` as `m → ∞`. Note that `HasNonObtuseCorner` and uniform path depth are not
needed. -/
theorem density_contraction_fixed_n {K V : ℕ} {T : DRT (Fin K)}
    (prior : Measure (FixedTreeParam T V)) [IsProbabilityMeasure prior]
    {S : Set (FixedTreeParam T V)} (hS : prior Sᶜ = 0)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hC1 : ∀ ω ∈ S, AssumpC1 c₀ ω.topicMap) (hC2 : ∀ ω ∈ S, AssumpC2 c₁ ω.pathProb)
    (ωstar : FixedTreeParam T V) (hωstar : ωstar ∈ S)
    {c₂ c₃ ε₀ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hε₀ : 0 < ε₀)
    (hPrior_topic : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₂ * ε ^ (K * (V - 1)) ≤
        prior.real {ω | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε})
    (hPrior_prob : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₃ * ε ^ (T.digraph.leafCount - 1) ≤
        prior.real {ω | ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε})
    (hPrior_indep : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      IndepSet {ω : FixedTreeParam T V | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε}
        {ω : FixedTreeParam T V |
          ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε}
        prior)
    {α₀ : ℝ} (hα₀ : 0 < α₀) (n : ℕ) :
    ∃ C > 0, ∀ (η : ∀ m : ℕ, Kernel (Fin m → Fin n → Fin V) (FixedTreeParam T V)),
      [∀ m, IsMarkovKernel (η m)] →
      (∀ m, IsBayesPosterior prior
        (@iidProductKernel _ _ _ _ m (modelDocKernel T (fun _ ↦ α₀) n)
          (isMarkovKernel_modelDocKernel T (fun _ ↦ hα₀) n))
        (η m)) →
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun m : ℕ ↦ (corpusMeasure m n ωstar (fun _ ↦ α₀)).real
          {x | δ ≤ (η m x).real {ω | C * √(Real.log (m : ℝ) / (m : ℝ)) ≤
            hellingerMetric (modelDocMeasure n ωstar (fun _ ↦ α₀))
              (modelDocMeasure n ω (fun _ ↦ α₀))}}) atTop (nhds 0) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, one_pos, fun η _ _ δ hδ ↦ ?_⟩
    have hprob_eq (ω : FixedTreeParam T V) :
        modelDocMeasure 0 ω (fun _ ↦ α₀) = modelDocMeasure 0 ωstar (fun _ ↦ α₀) := by
      have _ := isProbabilityMeasure_modelDocMeasure 0 ω (fun _ ↦ hα₀)
      have _ := isProbabilityMeasure_modelDocMeasure 0 ωstar (fun _ ↦ hα₀)
      refine Measure.ext fun s _ ↦ ?_
      by_cases hs : isEmptyElim ∈ s
      · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun x ↦ by
          convert hs using 1
        rw [hs_univ, measure_univ, measure_univ]
      · have hs_emp : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
          hs (by convert hx using 1)
        rw [hs_emp, measure_empty, measure_empty]
    have hzero : ∀ᶠ m : ℕ in atTop,
        (corpusMeasure m 0 ωstar (fun _ ↦ α₀)).real
          {x | δ ≤ (η m x).real {ω | 1 * √(Real.log (m : ℝ) / (m : ℝ)) ≤
            hellingerMetric (modelDocMeasure 0 ωstar (fun _ ↦ α₀))
              (modelDocMeasure 0 ω (fun _ ↦ α₀))}} = 0 :=
      (eventually_ge_atTop 2).mono fun m hm ↦ by
        have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
        have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
        have hpos : 0 < 1 * √(Real.log (m : ℝ) / (m : ℝ)) :=
          by rw [one_mul]; exact Real.sqrt_pos.mpr (div_pos (Real.log_pos hm1) hm0)
        have hemp : {ω : FixedTreeParam T V | 1 * √(Real.log (m : ℝ) / (m : ℝ)) ≤
            hellingerMetric (modelDocMeasure 0 ωstar (fun _ ↦ α₀))
              (modelDocMeasure 0 ω (fun _ ↦ α₀))} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          rwa [hprob_eq ω, hellingerMetric_self]
        have hemp' : {x : Fin m → Fin 0 → Fin V | δ ≤ (η m x).real
            {ω | 1 * √(Real.log (m : ℝ) / (m : ℝ)) ≤
              hellingerMetric (modelDocMeasure 0 ωstar (fun _ ↦ α₀))
                (modelDocMeasure 0 ω (fun _ ↦ α₀))}} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          rw [hemp, measureReal_empty]
          exact hδ
        rw [hemp', measureReal_empty]
    exact tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  · obtain ⟨C, hC, hseq⟩ := density_contraction_seq prior hS hc₀ hc₁ hC1 hC2 ωstar hωstar
      hc₂ hc₃ hε₀ hPrior_topic hPrior_prob hPrior_indep hα₀ (m := id) (n := fun _ ↦ n) tendsto_id
      (Eventually.of_forall fun _ ↦ Nat.pos_of_ne_zero hn0)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine ⟨C, hC, fun η hη_mk hη_post δ hδ ↦ ?_⟩
    have hmax : ∀ᶠ m : ℕ in atTop, max (m : ℝ) (n : ℝ) = (m : ℝ) :=
      (eventually_ge_atTop n).mono fun m hm ↦ max_eq_left (by exact_mod_cast hm)
    exact (hseq η hη_post δ hδ).congr' (hmax.mono fun m hm ↦ by simp only [id, hm])

/-- **Theorem 3(b) (`thm: density contraction rate`, `body.tex:463-466`)**:
Increasing document length: when `m k → ∞`, `n k → ∞`, and `log (n k) / m k → 0`, there exists
`C > 0` depending only on `(K, V, T)` such that the posterior contracts around `p_{n_k,ω*}` in
Hellinger distance at rate `C * √(log (max (m k) (n k)) / m k)`. Note that `HasNonObtuseCorner`
and uniform path depth are not needed. -/
theorem density_contraction_increasing_n {K V : ℕ} {T : DRT (Fin K)}
    (prior : Measure (FixedTreeParam T V)) [IsProbabilityMeasure prior]
    {S : Set (FixedTreeParam T V)} (hS : prior Sᶜ = 0)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hC1 : ∀ ω ∈ S, AssumpC1 c₀ ω.topicMap) (hC2 : ∀ ω ∈ S, AssumpC2 c₁ ω.pathProb)
    (ωstar : FixedTreeParam T V) (hωstar : ωstar ∈ S)
    {c₂ c₃ ε₀ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hε₀ : 0 < ε₀)
    (hPrior_topic : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₂ * ε ^ (K * (V - 1)) ≤
        prior.real {ω | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε})
    (hPrior_prob : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c₃ * ε ^ (T.digraph.leafCount - 1) ≤
        prior.real {ω | ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε})
    (hPrior_indep : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      IndepSet {ω : FixedTreeParam T V | ∀ u : Fin K, ‖ω.topicMap u - ωstar.topicMap u‖ ≤ ε}
        {ω : FixedTreeParam T V |
          ∀ l : T.Leaf, |ω.pathProb.weights l - ωstar.pathProb.weights l| ≤ ε}
        prior)
    {α₀ : ℝ} (hα₀ : 0 < α₀)
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    (hlog : Tendsto (fun k ↦ Real.log (n k : ℝ) / (m k : ℝ)) atTop (nhds 0)) :
    ∃ C > 0, ∀ (η : ∀ k : ℕ, Kernel (Fin (m k) → Fin (n k) → Fin V) (FixedTreeParam T V)),
      [∀ k, IsMarkovKernel (η k)] →
      (∀ k, IsBayesPosterior prior
        (@iidProductKernel _ _ _ _ (m k) (modelDocKernel T (fun _ ↦ α₀) (n k))
          (isMarkovKernel_modelDocKernel T (fun _ ↦ hα₀) (n k)))
        (η k)) →
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun k ↦ (corpusMeasure (m k) (n k) ωstar (fun _ ↦ α₀)).real
          {x | δ ≤ (η k x).real {ω | C * √(Real.log (max (m k : ℝ) (n k : ℝ)) / (m k : ℝ)) ≤
            hellingerMetric (modelDocMeasure (n k) ωstar (fun _ ↦ α₀))
              (modelDocMeasure (n k) ω (fun _ ↦ α₀))}}) atTop (nhds 0) :=
  density_contraction_seq prior hS hc₀ hc₁ hC1 hC2 ωstar hωstar hc₂ hc₃ hε₀
    hPrior_topic hPrior_prob hPrior_indep hα₀ hm (hn.eventually (eventually_ge_atTop 1)) hlog

end DensityContractionTheorem

end Papers.arxiv_2408_14327
