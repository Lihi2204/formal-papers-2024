module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inkee Jung, Siu-Cheong Lau, "Logifold: A
   Geometrical Foundation of Ensemble Machine Learning", arXiv:2407.16177 (v2),
   https://arxiv.org/abs/2407.16177. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Papers.arxiv_2407_16177.UniversalApproximation

/-!
# Linear Logifolds

This module formalizes Definition II.5 and Remark II.6 in Section II-A of Inkee Jung and Siu-Cheong
Lau, *Logifold: A Geometrical Foundation of Ensemble Machine Learning* (`arXiv:2407.16177v2`).

We define the graph $\Gamma(g) = \{(x, g(x)) \in \mathbb{R}^n \times T : x \in D\}$ of a function
$g : D \to T$ over a measurable domain $D \subseteq \mathbb{R}^n$, the graph embedding and
projection, and the induced graph measure pushed forward from restricted Lebesgue measure on $D$
(Remark II.6(3)). We then define linear logifold charts (`LinearLogifoldChart`, requiring
positive-measure chart domains, finite discrete targets, and bidirectional measure-preserving
homeomorphisms onto graphs of linear logical functions) and linear logifolds (`LinearLogifold`,
Definition II.5). Using Theorem II.4 (`exists_countable_linearLogical_cover`), we prove that the
graph of any measurable function $f : D \to T$ on a finite positive-measure domain $D \subseteq
\mathbb{R}^n$ naturally carries a linear logifold structure (`linearLogifold_of_measurable_graph`),
and instantiate it on a concrete non-constant binary measurable function on $(0, 1] \subseteq
\mathbb{R}^1$ (`exampleLinearLogifold`, `exists_nonempty_linearLogifold`).

## Main declarations

* `Papers.arxiv_2407_16177.restrictSubtypeMeasure`: restriction of a measure to a subtype.
* `Papers.arxiv_2407_16177.functionGraph`, `Papers.arxiv_2407_16177.graphEmbed`,
  `Papers.arxiv_2407_16177.graphProj`, `Papers.arxiv_2407_16177.graphMeasurableEquiv`,
  `Papers.arxiv_2407_16177.graphMeasure`: graph of $g : D \to T$ and its induced measure
  (Remark II.6).
* `Papers.arxiv_2407_16177.LinearLogifoldChart`: local chart of a linear logifold with
  bidirectional measure-preserving homeomorphism (Definition II.5 and Remark II.6).
* `Papers.arxiv_2407_16177.LinearLogifold`: Definition II.5 (Linear Logifold).
* `Papers.arxiv_2407_16177.linearLogifold_of_measurable_graph`: canonical linear logifold
  structure on the graph of a measurable function $f : D \to T$.
* `Papers.arxiv_2407_16177.exampleLinearLogifold`,
  `Papers.arxiv_2407_16177.exists_nonempty_linearLogifold`: concrete non-vacuity witness on
  $(0, 1] \subseteq \mathbb{R}^1$.

## Source correspondence

* Definition II.5 (`submission.tex`, Section II-A): `LinearLogifoldChart`, `LinearLogifold`.
* Remark II.6 (`submission.tex`, Section II-A): `functionGraph`, `graphEmbed`, `graphMeasure`,
  `linearLogifold_of_measurable_graph`.
-/

public section

namespace Papers.arxiv_2407_16177

open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal

/-! ### Function graphs and induced graph measures (Remark II.6) -/

/-- The restriction of a measure `μ : Measure X` to a subset `U : Set X`, viewed as a measure on
the subtype `U` via `Measure.comap Subtype.val (μ.restrict U)`. -/
noncomputable def restrictSubtypeMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U : Set X) : Measure U :=
  Measure.comap Subtype.val (μ.restrict U)

@[simp]
lemma restrictSubtypeMeasure_eq_comap {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {U : Set X} (hU : MeasurableSet U) :
    restrictSubtypeMeasure μ U = Measure.comap Subtype.val μ := by
  unfold restrictSubtypeMeasure
  rw [(MeasurableEmbedding.subtype_coe hU).comap_restrict]
  have hpre : ((↑) : U → X) ⁻¹' U = Set.univ := by
    ext u
    simp
  rw [hpre, Measure.restrict_univ]

/-- The graph $\Gamma(g) = \{(x, g(x)) \in \mathbb{R}^n \times T : x \in D\}$ of a function
`g : D → T` over a domain `D : Set (Fin n → ℝ)`. -/
def functionGraph {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*} (g : D → T) :
    Set ((Fin n → ℝ) × T) :=
  {p | ∃ h : p.1 ∈ D, p.2 = g ⟨p.1, h⟩}

@[simp]
lemma mem_functionGraph_iff {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*}
    (g : D → T) (p : (Fin n → ℝ) × T) :
    p ∈ functionGraph D g ↔ ∃ h : p.1 ∈ D, p.2 = g ⟨p.1, h⟩ := by
  rfl

/-- The canonical graph map $x \mapsto (x, g(x))$ from `D` onto the graph `functionGraph D g`. -/
def graphEmbed {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*} (g : D → T)
    (x : D) : functionGraph D g :=
  ⟨(x.1, g x), ⟨x.2, rfl⟩⟩

@[simp]
lemma graphEmbed_coe_fst {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*}
    (g : D → T) (x : D) :
    (graphEmbed D g x : (Fin n → ℝ) × T).1 = x.1 := by
  rfl

@[simp]
lemma graphEmbed_coe_snd {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*}
    (g : D → T) (x : D) :
    (graphEmbed D g x : (Fin n → ℝ) × T).2 = g x := by
  rfl

/-- The first-coordinate projection from `functionGraph D g` back to `D`. -/
def graphProj {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*} (g : D → T)
    (p : functionGraph D g) : D :=
  ⟨p.1.1, p.2.1⟩

@[simp]
lemma graphProj_graphEmbed {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*}
    (g : D → T) (x : D) :
    graphProj D g (graphEmbed D g x) = x := by
  rfl

@[simp]
lemma graphEmbed_graphProj {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*}
    (g : D → T) (p : functionGraph D g) :
    graphEmbed D g (graphProj D g p) = p := by
  ext
  · rfl
  · exact p.2.2.symm

/-- Whenever `g : D → T` is measurable, `graphEmbed D g : D → functionGraph D g` is measurable. -/
lemma measurable_graphEmbed {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*} [MeasurableSpace T]
    {g : D → T} (hg : Measurable g) :
    Measurable (graphEmbed D g) :=
  (measurable_subtype_coe.prodMk hg).subtype_mk

/-- The projection `graphProj D g : functionGraph D g → D` is measurable. -/
lemma measurable_graphProj {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*} [MeasurableSpace T]
    (g : D → T) :
    Measurable (graphProj D g) :=
  (measurable_fst.comp measurable_subtype_coe).subtype_mk

/-- Whenever `g : D → T` is measurable, `graphEmbed D g` and `graphProj D g` form a measurable
equivalence `D ≃ᵐ functionGraph D g`. -/
def graphMeasurableEquiv {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*} [MeasurableSpace T]
    {g : D → T} (hg : Measurable g) :
    D ≃ᵐ functionGraph D g where
  toFun := graphEmbed D g
  invFun := graphProj D g
  left_inv := graphProj_graphEmbed D g
  right_inv := graphEmbed_graphProj D g
  measurable_toFun := measurable_graphEmbed D hg
  measurable_invFun := measurable_graphProj D g

/-- Remark II.6(3): The induced measure on `functionGraph D g`, obtained by pushing forward the
restricted Lebesgue measure on `D` along `graphEmbed D g`. -/
noncomputable def graphMeasure {n : ℕ} (D : Set (Fin n → ℝ)) {T : Type*} [MeasurableSpace T]
    (g : D → T) : Measure (functionGraph D g) :=
  Measure.map (graphEmbed D g) (restrictSubtypeMeasure volume D)

/-- Explicit formula for `graphMeasure D g` on any measurable subset `B ⊆ functionGraph D g` as the
Lebesgue measure of the first-coordinate projection of `B` in $\mathbb{R}^n$. -/
lemma graphMeasure_apply {n : ℕ} {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    {T : Type*} [MeasurableSpace T] {g : D → T} (hg : Measurable g)
    {B : Set (functionGraph D g)} (hB : MeasurableSet B) :
    graphMeasure D g B = volume ((fun p : functionGraph D g ↦ p.1.1) '' B) := by
  unfold graphMeasure
  rw [restrictSubtypeMeasure_eq_comap volume hD,
    Measure.map_apply (measurable_graphEmbed D hg) hB,
    comap_subtype_coe_apply hD volume]
  congr 1
  ext x
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨y, hyB, rfl⟩
    exact ⟨graphEmbed D g y, hyB, rfl⟩
  · rintro ⟨p, hpB, rfl⟩
    refine ⟨graphProj D g p, ?_, rfl⟩
    simpa using hpB

/-! ### Definition II.5: Linear logifold charts and linear logifolds -/

/-- Definition II.5 and Remark II.6: A local chart `(U_i, φ_i)` of a linear logifold on a
topological measure space `(X, μ)`, consisting of a measurable subset `U ⊆ X` with `0 < μ U`, a
measurable Euclidean domain `D ⊆ ℝ^dim`, a finite discrete target space `T`, a linear logical graph
`G : LinearLogicalGraph dim T`, and a homeomorphism `φ : U ≃ₜ functionGraph D (G.evalOnDomain D)`
that is measure-preserving in both directions between `restrictSubtypeMeasure μ U` and
`graphMeasure D (G.evalOnDomain D)`. -/
structure LinearLogifoldChart.{u, v} (X : Type u) [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  /-- The chart domain subset $U_i \subseteq X$. -/
  U : Set X
  /-- Measurability of the chart domain $U_i$. -/
  measurableSet_U : MeasurableSet U
  /-- Positive measure condition $\mu(U_i) > 0$ (Remark II.6(2)). -/
  measure_U_pos : 0 < μ U
  /-- Ambient Euclidean dimension $n_i$ of the chart domain $D_i \subseteq \mathbb{R}^{n_i}$. -/
  dim : ℕ
  /-- The Euclidean domain $D_i \subseteq \mathbb{R}^{n_i}$ of the local linear logical function. -/
  D : Set (Fin dim → ℝ)
  /-- Measurability of $D_i \subseteq \mathbb{R}^{n_i}$. -/
  measurableSet_D : MeasurableSet D
  /-- The finite discrete target label space $T_i$ of the local linear logical function. -/
  T : Type v
  /-- Finiteness of the target label space $T_i$. -/
  [instFiniteT : Finite T]
  /-- Topology on the target label space $T_i$. -/
  [instTopologicalSpaceT : TopologicalSpace T]
  /-- Discreteness of the topology on $T_i$. -/
  [instDiscreteTopologyT : DiscreteTopology T]
  /-- Measurable space on the target label space $T_i$. -/
  [instMeasurableSpaceT : MeasurableSpace T]
  /-- Discreteness of the measurable space on $T_i$. -/
  [instDiscreteMeasurableSpaceT : DiscreteMeasurableSpace T]
  /-- The linear logical graph $(G_i, L_i)$ defining $f_i = G_i.\mathrm{eval}|_{D_i} : D_i \to T_i$.
  -/
  G : LinearLogicalGraph dim T
  /-- The chart homeomorphism $\phi_i : U_i \simeq_{\mathrm{top}} \Gamma(f_i|_{D_i})$
  (Remark II.6(1)). -/
  φ : U ≃ₜ functionGraph D (G.evalOnDomain D)
  /-- Forward measure preservation of $\phi_i$ between the restricted measure on $U_i$ and the
  induced graph measure on $\Gamma(f_i|_{D_i})$ (Remark II.6(3)). -/
  measurePreserving_φ :
    MeasurePreserving φ (restrictSubtypeMeasure μ U) (graphMeasure D (G.evalOnDomain D))
  /-- Inverse measure preservation of $\phi_i^{-1}$ between the induced graph measure on
  $\Gamma(f_i|_{D_i})$ and the restricted measure on $U_i$. -/
  measurePreserving_φ_symm :
    MeasurePreserving φ.symm (graphMeasure D (G.evalOnDomain D)) (restrictSubtypeMeasure μ U)

attribute [local instance] LinearLogifoldChart.instFiniteT
  LinearLogifoldChart.instTopologicalSpaceT
  LinearLogifoldChart.instDiscreteTopologyT
  LinearLogifoldChart.instMeasurableSpaceT
  LinearLogifoldChart.instDiscreteMeasurableSpaceT

/-- Definition II.5: A linear logifold structure on a topological measure space `(X, μ)` consists
of an indexed family of linear logifold charts `(U_i, φ_i)` covering `X` up to a measure-zero set
($\mu(X \setminus \bigcup_i U_i) = 0$). -/
structure LinearLogifold.{u, v, w} (X : Type u) [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  /-- Index type of the family of charts $\mathcal{U} = \{(U_i, \phi_i)\}_{i \in \iota}$. -/
  ι : Type w
  /-- The indexed family of linear logifold charts on `(X, μ)`. -/
  chart : ι → LinearLogifoldChart.{u, v} X μ
  /-- The chart domains cover `X` up to a set of `μ`-measure zero:
  $\mu(X \setminus \bigcup_i U_i) = 0$. -/
  ae_covered : μ (Set.univ \ ⋃ i : ι, (chart i).U) = 0

/-! ### Canonical linear logifold of a measurable dataset graph -/

/-- For a subset `D' ⊆ D` and `f : D → T`, the chart subset
`{p : functionGraph D f | p.1.1 ∈ D'}` in `functionGraph D f`. -/
def graphSubchartSet {n : ℕ} (D D' : Set (Fin n → ℝ)) {T : Type*}
    (f : D → T) : Set (functionGraph D f) :=
  {p : functionGraph D f | p.1.1 ∈ D'}

@[simp]
lemma mem_graphSubchartSet_iff {n : ℕ} (D D' : Set (Fin n → ℝ)) {T : Type*}
    (f : D → T) (p : functionGraph D f) :
    p ∈ graphSubchartSet D D' f ↔ p.1.1 ∈ D' := by
  rfl

lemma measurableSet_graphSubchartSet {n : ℕ} (D : Set (Fin n → ℝ))
    {D' : Set (Fin n → ℝ)} (hD' : MeasurableSet D')
    {T : Type*} [MeasurableSpace T] (f : D → T) :
    MeasurableSet (graphSubchartSet D D' f) :=
  hD'.preimage (measurable_fst.comp measurable_subtype_coe)

private lemma graphMeasure_graphSubchartSet {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    {D' : Set (Fin n → ℝ)} (hD' : MeasurableSet D') (hsub : D' ⊆ D)
    {T : Type*} [MeasurableSpace T] {f : D → T} (hf : Measurable f) :
    graphMeasure D f (graphSubchartSet D D' f) = volume D' := by
  rw [graphMeasure_apply hD hf (measurableSet_graphSubchartSet D hD' f)]
  congr 1
  ext x
  simp only [mem_image, graphSubchartSet, mem_ofPred_eq]
  exact ⟨fun ⟨_, hp, hpx⟩ ↦ hpx ▸ hp,
    fun hx ↦ ⟨⟨(x, f ⟨x, hsub hx⟩), ⟨hsub hx, rfl⟩⟩, hx, rfl⟩⟩

/-- When `D' ⊆ D` and `g : D' → T` agrees with `f : D → T` on `D'`, the subspace
`graphSubchartSet D D' f` of `functionGraph D f` is homeomorphic to `functionGraph D' g` via the
identity on underlying pairs in `(Fin n → ℝ) × T`. -/
def graphSubchartHomeomorph {n : ℕ} {D D' : Set (Fin n → ℝ)} (hsub : D' ⊆ D)
    {T : Type*} [TopologicalSpace T] {f : D → T} {g : D' → T}
    (hfg : ∀ x : D', g x = f ⟨x.1, hsub x.2⟩) :
    graphSubchartSet D D' f ≃ₜ functionGraph D' g where
  toFun u := ⟨u.1.1, ⟨u.2, u.1.2.2.trans (hfg ⟨u.1.1.1, u.2⟩).symm⟩⟩
  invFun q := ⟨⟨q.1, ⟨hsub q.2.1, q.2.2.trans (hfg ⟨q.1.1, q.2.1⟩)⟩⟩, q.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma measurable_graphSubchartHomeomorph {n : ℕ} {D D' : Set (Fin n → ℝ)}
    (hsub : D' ⊆ D) {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    {f : D → T} {g : D' → T} (hfg : ∀ x : D', g x = f ⟨x.1, hsub x.2⟩) :
    Measurable (graphSubchartHomeomorph hsub hfg) :=
  (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk

private lemma measurable_graphSubchartHomeomorph_symm {n : ℕ} {D D' : Set (Fin n → ℝ)}
    (hsub : D' ⊆ D) {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    {f : D → T} {g : D' → T} (hfg : ∀ x : D', g x = f ⟨x.1, hsub x.2⟩) :
    Measurable (graphSubchartHomeomorph hsub hfg).symm :=
  (measurable_subtype_coe.subtype_mk).subtype_mk

/-- Forward measure preservation of `graphSubchartHomeomorph`. -/
lemma measurePreserving_graphSubchartHomeomorph {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    {D' : Set (Fin n → ℝ)} (hD' : MeasurableSet D') (hsub : D' ⊆ D)
    {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    {f : D → T} {g : D' → T} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ x : D', g x = f ⟨x.1, hsub x.2⟩) :
    MeasurePreserving (graphSubchartHomeomorph hsub hfg)
      (restrictSubtypeMeasure (graphMeasure D f) (graphSubchartSet D D' f))
      (graphMeasure D' g) := by
  have hU_meas : MeasurableSet (graphSubchartSet D D' f) :=
    measurableSet_graphSubchartSet D hD' f
  have hφ_meas : Measurable (graphSubchartHomeomorph hsub hfg) :=
    measurable_graphSubchartHomeomorph hsub hfg
  refine ⟨hφ_meas, Measure.ext (fun A hA ↦ ?_)⟩
  let φ := graphSubchartHomeomorph hsub hfg
  have hpre_eq : φ ⁻¹' A = φ.symm '' A := by
    ext u
    exact ⟨fun hu ↦ ⟨φ u, hu, φ.symm_apply_apply u⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  have himg_meas : MeasurableSet (((↑) : graphSubchartSet D D' f → functionGraph D f) ''
      (φ ⁻¹' A)) :=
    (MeasurableEmbedding.subtype_coe hU_meas).measurableSet_image.2 (hA.preimage hφ_meas)
  rw [Measure.map_apply hφ_meas hA,
    restrictSubtypeMeasure_eq_comap (graphMeasure D f) hU_meas,
    comap_subtype_coe_apply hU_meas (graphMeasure D f),
    graphMeasure_apply hD hf himg_meas,
    graphMeasure_apply hD' hg hA]
  congr 1
  rw [hpre_eq, ← image_comp, ← image_comp]
  rfl

/-- Inverse measure preservation of `(graphSubchartHomeomorph hsub hfg).symm`. -/
lemma measurePreserving_graphSubchartHomeomorph_symm {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    {D' : Set (Fin n → ℝ)} (hD' : MeasurableSet D') (hsub : D' ⊆ D)
    {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    {f : D → T} {g : D' → T} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ x : D', g x = f ⟨x.1, hsub x.2⟩) :
    MeasurePreserving (graphSubchartHomeomorph hsub hfg).symm
      (graphMeasure D' g)
      (restrictSubtypeMeasure (graphMeasure D f) (graphSubchartSet D D' f)) := by
  let φ := graphSubchartHomeomorph hsub hfg
  have hmp : MeasurePreserving φ
      (restrictSubtypeMeasure (graphMeasure D f) (graphSubchartSet D D' f))
      (graphMeasure D' g) :=
    measurePreserving_graphSubchartHomeomorph hD hD' hsub hf hg hfg
  have hφ_symm_meas : Measurable φ.symm :=
    measurable_graphSubchartHomeomorph_symm hsub hfg
  refine ⟨hφ_symm_meas, ?_⟩
  rw [← hmp.map_eq, Measure.map_map hφ_symm_meas hmp.measurable]
  have hid : (φ.symm ∘ φ) = id := funext φ.symm_apply_apply
  rw [hid, Measure.map_id]

/-- Canonical dataset logifold construction (Theorem II.4 and Definition II.5): For any
Lebesgue-measurable domain $D \subseteq \mathbb{R}^n$ with $0 < \mu(D) < \infty$, any finite
nonempty discrete target space $T$, and any measurable function $f : D \to T$, the dataset graph
$X = \Gamma(f)$ equipped with the induced graph measure $\mu = \mathrm{graphMeasure}(D, f)$ forms
a linear logifold with countably many charts. -/
noncomputable def linearLogifold_of_measurable_graph {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D) (hD_pos : 0 < volume D) (hD_fin : volume D < ⊤)
    {T : Type*} [Finite T] [Nonempty T] [TopologicalSpace T] [DiscreteTopology T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T]
    {f : D → T} (hf : Measurable f) :
    LinearLogifold (functionGraph D f) (graphMeasure D f) :=
  let cov := exists_countable_linearLogical_cover hD hD_fin hf
  let D_i : ℕ → Set (Fin n → ℝ) := Classical.choose cov
  let hcov₁ := Classical.choose_spec cov
  let G_i : ℕ → LinearLogicalGraph n T := Classical.choose hcov₁
  let hspec := Classical.choose_spec hcov₁
  have hagree : ∀ i : ℕ, ∀ x : D_i i,
      (G_i i).evalOnDomain (D_i i) x = f ⟨x.1, hspec.1 i x.2⟩ := fun i x ↦ by
    rw [LinearLogicalGraph.evalOnDomain_apply]
    exact hspec.2.2.1 i ⟨x.1, hspec.1 i x.2⟩ x.2
  { ι := ℕ
    chart := fun i ↦
      { U := graphSubchartSet D (D_i i) f
        measurableSet_U := measurableSet_graphSubchartSet D (hspec.2.1 i) f
        measure_U_pos := by
          rw [graphMeasure_graphSubchartSet hD (hspec.2.1 i) (hspec.1 i) hf]
          exact hspec.2.2.2.2 hD_pos i
        dim := n
        D := D_i i
        measurableSet_D := hspec.2.1 i
        T := T
        G := G_i i
        φ := graphSubchartHomeomorph (hspec.1 i) (hagree i)
        measurePreserving_φ :=
          measurePreserving_graphSubchartHomeomorph hD (hspec.2.1 i) (hspec.1 i)
            hf ((G_i i).measurable_evalOnDomain (D_i i)) (hagree i)
        measurePreserving_φ_symm :=
          measurePreserving_graphSubchartHomeomorph_symm hD (hspec.2.1 i) (hspec.1 i)
            hf ((G_i i).measurable_evalOnDomain (D_i i)) (hagree i) }
    ae_covered := by
      have hdiff_meas : MeasurableSet
          (Set.univ \ ⋃ i : ℕ, graphSubchartSet D (D_i i) f) :=
        MeasurableSet.univ.diff (MeasurableSet.iUnion (fun i ↦
          measurableSet_graphSubchartSet D (hspec.2.1 i) f))
      rw [graphMeasure_apply hD hf hdiff_meas]
      have himg : (fun p : functionGraph D f ↦ p.1.1) ''
          (Set.univ \ ⋃ i : ℕ, graphSubchartSet D (D_i i) f) =
          D \ ⋃ i : ℕ, D_i i := by
        ext x
        simp only [mem_image, mem_sdiff, mem_univ, true_and, mem_iUnion,
          graphSubchartSet, mem_ofPred_eq]
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨p.2.1, hp⟩
        · rintro ⟨hxD, hxU⟩
          exact ⟨⟨(x, f ⟨x, hxD⟩), ⟨hxD, rfl⟩⟩, hxU, rfl⟩
      rw [himg]
      exact hspec.2.2.2.1 }

/-! ### Concrete non-vacuity witness on $(0, 1] \subseteq \mathbb{R}^1$ -/

/-- The unit half-open interval $(0, 1]$ embedded in
$\mathbb{R}^1 = \mathrm{Fin}\,1 \to \mathbb{R}$. -/
def exampleUnitDomain : Set (Fin 1 → ℝ) :=
  Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) 1)

@[simp]
lemma mem_exampleUnitDomain_iff (x : Fin 1 → ℝ) :
    x ∈ exampleUnitDomain ↔ x 0 ∈ Set.Ioc (0 : ℝ) 1 := by
  unfold exampleUnitDomain
  constructor
  · intro h
    exact h 0 (Set.mem_univ 0)
  · intro h i _
    have hi : i = 0 := Subsingleton.elim i 0
    simpa [hi] using h

lemma measurableSet_exampleUnitDomain : MeasurableSet exampleUnitDomain :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc)

lemma volume_exampleUnitDomain : volume exampleUnitDomain = 1 := by
  unfold exampleUnitDomain
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ioc]

/-- Non-constant binary measurable indicator of $(1/2, 1]$ on $(0, 1] \subseteq \mathbb{R}^1$. -/
noncomputable def exampleBinaryFn (x : exampleUnitDomain) : Bool :=
  decide ((1 / 2 : ℝ) < x.1 0)

lemma measurable_exampleBinaryFn : Measurable exampleBinaryFn := by
  classical
  intro s _
  have hsplit : exampleBinaryFn ⁻¹' s =
      (if true ∈ s then exampleBinaryFn ⁻¹' {true} else ∅) ∪
      (if false ∈ s then exampleBinaryFn ⁻¹' {false} else ∅) := by
    ext x
    cases hfx : exampleBinaryFn x <;> simp [hfx]
  rw [hsplit]
  have hcoord : Measurable (fun x : exampleUnitDomain ↦ x.1 0) :=
    ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).measurable
  have htrue : MeasurableSet (exampleBinaryFn ⁻¹' {true}) := by
    have hset : exampleBinaryFn ⁻¹' {true} =
        (fun x : exampleUnitDomain ↦ x.1 0) ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
      ext x
      simp [exampleBinaryFn]
    rw [hset]
    exact measurableSet_Ioi.preimage hcoord
  have hfalse : MeasurableSet (exampleBinaryFn ⁻¹' {false}) := by
    have hset : exampleBinaryFn ⁻¹' {false} =
        (fun x : exampleUnitDomain ↦ x.1 0) ⁻¹' Set.Iic (1 / 2 : ℝ) := by
      ext x
      simp [exampleBinaryFn]
    rw [hset]
    exact measurableSet_Iic.preimage hcoord
  have h1 : MeasurableSet (if true ∈ s then exampleBinaryFn ⁻¹' {true} else ∅) := by
    split_ifs
    · exact htrue
    · exact MeasurableSet.empty
  have h2 : MeasurableSet (if false ∈ s then exampleBinaryFn ⁻¹' {false} else ∅) := by
    split_ifs
    · exact hfalse
    · exact MeasurableSet.empty
  exact h1.union h2

/-- `exampleBinaryFn` is non-constant on `exampleUnitDomain`. -/
lemma exampleBinaryFn_nonconstant :
    ∃ x y : exampleUnitDomain, exampleBinaryFn x ≠ exampleBinaryFn y := by
  have hx : (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) ∈ exampleUnitDomain := by
    intro _ _
    constructor <;> norm_num
  have hy : (fun _ : Fin 1 ↦ (3 / 4 : ℝ)) ∈ exampleUnitDomain := by
    intro _ _
    constructor <;> norm_num
  refine ⟨⟨fun _ ↦ 1 / 4, hx⟩, ⟨fun _ ↦ 3 / 4, hy⟩, ?_⟩
  have h1 : exampleBinaryFn ⟨fun _ ↦ 1 / 4, hx⟩ = false := by
    unfold exampleBinaryFn
    exact decide_eq_false (by norm_num)
  have h2 : exampleBinaryFn ⟨fun _ ↦ 3 / 4, hy⟩ = true := by
    unfold exampleBinaryFn
    exact decide_eq_true (by norm_num)
  rw [h1, h2]
  decide

/-- Concrete linear logifold structure on the graph of `exampleBinaryFn` over
$(0, 1] \subseteq \mathbb{R}^1$. -/
noncomputable def exampleLinearLogifold :
    LinearLogifold.{0, 0, 0} (functionGraph exampleUnitDomain exampleBinaryFn)
      (graphMeasure exampleUnitDomain exampleBinaryFn) :=
  linearLogifold_of_measurable_graph
    measurableSet_exampleUnitDomain
    (by rw [volume_exampleUnitDomain]; exact zero_lt_one)
    (by rw [volume_exampleUnitDomain]; exact ENNReal.one_lt_top)
    measurable_exampleBinaryFn

/-- Non-vacuity witness: there exists a non-constant binary measurable function on
$(0, 1] \subseteq \mathbb{R}^1$ whose graph carries a `LinearLogifold` structure with a nonempty
chart atlas. -/
theorem exists_nonempty_linearLogifold :
    ∃ (L : LinearLogifold.{0, 0, 0} (functionGraph exampleUnitDomain exampleBinaryFn)
        (graphMeasure exampleUnitDomain exampleBinaryFn)),
      Nonempty L.ι ∧ ∃ x y : exampleUnitDomain, exampleBinaryFn x ≠ exampleBinaryFn y :=
  ⟨exampleLinearLogifold, ⟨(0 : ℕ)⟩, exampleBinaryFn_nonconstant⟩

end Papers.arxiv_2407_16177
