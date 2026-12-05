module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.FiniteUniqueness
public import Papers.arxiv_2412_03080.ModelConvexity
public import Papers.arxiv_2412_03080.SubmanifoldVolume

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mass Center Systems for Submanifolds: Axioms, Existence, and Uniqueness

Axiomatic characterization, existence, isometry covariance, and uniqueness of mass center systems
$\mathcal{F}$ for bounded measurable $k$-dimensional subsets $M^k \subseteq \mathbb{X}^n$ equipped
with nonnegative integrable mass distributions $\rho$ across Euclidean, spherical, and hyperbolic
geometries $\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n \subseteq \mathbb{R}^{n+1}$, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.manifoldMassVec_toModelSpace_mem_geodesicConvexHull`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_biUnion_finset`,
  `Papers.arxiv_2412_03080.manifoldMassVec_biUnion_finset`,
  `Papers.arxiv_2412_03080.exists_continuousLinearEquiv_of_isometryEquiv`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_image_isometryEquiv`,
  `Papers.arxiv_2412_03080.manifoldMassVec_image_isometryEquiv`:
  geodesic convex-hull membership of `manifoldMassVec`, finite pairwise-disjoint partition
  additivity, ambient `ContinuousLinearEquiv` lifting of intrinsic space-form isometries, and
  isometry covariance of `manifoldTotalMass` and `manifoldMassVec`.
* `Papers.arxiv_2412_03080.ManifoldMassCenterSystem`,
  `Papers.arxiv_2412_03080.ManifoldMassCenterSystem.centeredMass`,
  `Papers.arxiv_2412_03080.ManifoldMassCenterSystem.massCenter`,
  `Papers.arxiv_2412_03080.ManifoldMassCenterSystem.eval_empty`,
  `Papers.arxiv_2412_03080.ManifoldMassCenterSystem.eval_biUnion_finset`,
  `Papers.arxiv_2412_03080.ManifoldMassCenterSystem.ofFiniteMassCenterSystem`:
  axiomatic mass center systems for bounded measurable $k$-dimensional subsets (partition,
  geodesic convex hull, and small-object ratio axioms), centered mass $m_{\mathrm{cen}}$, mass
  center $[\mathcal{F}(M^k)]$, finite partition additivity, and construction from any finite
  `MassCenterSystem` in dimension $n \ge 2$.
* `Papers.arxiv_2412_03080.manifoldMassVec_small_object`,
  `Papers.arxiv_2412_03080.integralManifoldMassCenterSystem`:
  small-ball centered-to-total mass ratio theorem in $\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n$
  and existence of the canonical integral mass center system $\int_{M^k} \rho \mathbf{r}\,
  \mathrm{d}V_k$.
* `Papers.arxiv_2412_03080.ManifoldMassCenterSystem.eval_eq_manifoldMassVec`,
  `Papers.arxiv_2412_03080.ManifoldMassCenterSystem.eq_integralManifoldMassCenterSystem`,
  `Papers.arxiv_2412_03080.uniqueManifoldMassCenterSystem`:
  uniqueness theorem proving $\mathcal{F}(M^k, \rho) = \int_{M^k} \rho \mathbf{r}\, \mathrm{d}V_k$
  for every `ManifoldMassCenterSystem`.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  4.1 (`\label{section:mass centers of manifolds}`, and Theorem
  `\label{manifold material vector}` with `\label{eqn:theorem2 0-th}`–`\label{eqn:theorem2 5-th}`,
  lines 1217–1375).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Convex-Hull Specialization, Finite Partition Additivity, and Isometry Covariance -/

/-- Whenever the submanifold integral material vector `manifoldMassVec G k M ρ hρ` is nonzero, its
bracket projection lies in `geodesicConvexHull M`. -/
theorem manifoldMassVec_toModelSpace_mem_geodesicConvexHull {G : GeometryKind} {n k : ℕ}
    {M : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ} (hρ : ∀ x ∈ M, 0 ≤ ρ x)
    (hm : manifoldMassVec G k M ρ hρ ≠ 0) :
    (manifoldMassVec G k M ρ hρ).toModelSpace hm ∈ geodesicConvexHull M := by
  have hv_ne : (∫ x in M, ρ x • x.val ∂(μHE[k] : Measure (ModelSpace G n))) ≠ 0 := by
    intro h0
    apply hm
    apply MaterialVec.ext
    rw [vec_manifoldMassVec, manifoldIntegralVec_def, h0, MaterialVec.vec_zero]
  let w : MaterialVec G n :=
    ⟨∫ x in M, ρ x • x.val ∂(μHE[k] : Measure (ModelSpace G n)),
      setIntegral_mem_materialCone (μHE[k] : Measure (ModelSpace G n)) M ρ hρ⟩
  have hw_eq : manifoldMassVec G k M ρ hρ = w :=
    MaterialVec.ext (by rw [vec_manifoldMassVec, manifoldIntegralVec_def])
  have hmem := setIntegral_toModelSpace_mem_geodesicConvexHull
    (μHE[k] : Measure (ModelSpace G n)) M ρ hρ (hv_ne := hv_ne)
  have heq : (manifoldMassVec G k M ρ hρ).toModelSpace hm =
      w.toModelSpace (by intro h; exact hv_ne (congrArg MaterialVec.vec h)) := by
    apply ModelSpace.ext
    rw [MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace, hw_eq]
  rwa [heq]

/-- Finite `Finset` union preservation of `IntegrableOn` under `μHE[k]`. -/
theorem integrableOn_biUnion_finset {G : GeometryKind} {n k : ℕ} {E : Type*}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) {A : ι → Set (ModelSpace G n)}
    {f : ModelSpace G n → E} (hf : ∀ i ∈ s, IntegrableOn f (A i) μHE[k]) :
    IntegrableOn f (⋃ i ∈ s, A i) μHE[k] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (hf a (Finset.mem_insert_self a s)).union
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite indexed union preservation of `IntegrableOn` under `μHE[k]`. -/
theorem integrableOn_iUnion_of_finite {G : GeometryKind} {n k : ℕ} {E : Type*}
    [NormedAddCommGroup E] {ι : Type*} [Finite ι] {A : ι → Set (ModelSpace G n)}
    {f : ModelSpace G n → E} (hf : ∀ i, IntegrableOn f (A i) μHE[k]) :
    IntegrableOn f (⋃ i, A i) μHE[k] := by
  cases nonempty_fintype ι
  simpa using integrableOn_biUnion_finset Finset.univ (A := A) fun i _ ↦ hf i

/-- Finite pairwise-disjoint additivity of `manifoldTotalMass` over a `Finset`. -/
theorem manifoldTotalMass_biUnion_finset {G : GeometryKind} {n k : ℕ} {ι : Type*}
    (s : Finset ι) {A : ι → Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ}
    (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hint : ∀ i ∈ s, IntegrableOn ρ (A i) μHE[k]) :
    manifoldTotalMass G k (⋃ i ∈ s, A i) ρ = ∑ i ∈ s, manifoldTotalMass G k (A i) ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hmeas_s : MeasurableSet (⋃ i ∈ s, A i) :=
        Finset.measurableSet_biUnion s fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
      have hdisj_as : Disjoint (A a) (⋃ i ∈ s, A i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
      have hint_a : IntegrableOn ρ (A a) μHE[k] := hint a (Finset.mem_insert_self a s)
      have hint_s : IntegrableOn ρ (⋃ i ∈ s, A i) μHE[k] :=
        integrableOn_biUnion_finset s fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
      rw [Finset.set_biUnion_insert,
        manifoldTotalMass_union hdisj_as.aedisjoint hmeas_s.nullMeasurableSet hint_a hint_s,
        Finset.sum_insert ha,
        ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
          (hdisj.subset (Finset.subset_insert a s))
          (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))]

/-- Finite pairwise-disjoint additivity of `manifoldIntegralVec` over a `Finset`. -/
theorem manifoldIntegralVec_biUnion_finset {G : GeometryKind} {n k : ℕ} {ι : Type*}
    (s : Finset ι) {A : ι → Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ}
    (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hint : ∀ i ∈ s, IntegrableOn (fun x ↦ ρ x • x.val) (A i) μHE[k]) :
    manifoldIntegralVec G k (⋃ i ∈ s, A i) ρ = ∑ i ∈ s, manifoldIntegralVec G k (A i) ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hmeas_s : MeasurableSet (⋃ i ∈ s, A i) :=
        Finset.measurableSet_biUnion s fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
      have hdisj_as : Disjoint (A a) (⋃ i ∈ s, A i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
      have hint_a : IntegrableOn (fun x ↦ ρ x • x.val) (A a) μHE[k] :=
        hint a (Finset.mem_insert_self a s)
      have hint_s : IntegrableOn (fun x ↦ ρ x • x.val) (⋃ i ∈ s, A i) μHE[k] :=
        integrableOn_biUnion_finset s fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
      rw [Finset.set_biUnion_insert,
        manifoldIntegralVec_union hdisj_as.aedisjoint hmeas_s.nullMeasurableSet hint_a hint_s,
        Finset.sum_insert ha,
        ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
          (hdisj.subset (Finset.subset_insert a s))
          (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))]

/-- Finite pairwise-disjoint additivity of `manifoldMassVec` over a `Finset`. -/
theorem manifoldMassVec_biUnion_finset {G : GeometryKind} {n k : ℕ} {ι : Type*}
    (s : Finset ι) {A : ι → Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ}
    (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hρ : ∀ x ∈ ⋃ i ∈ s, A i, 0 ≤ ρ x)
    (hint : ∀ i ∈ s, IntegrableOn (fun x ↦ ρ x • x.val) (A i) μHE[k]) :
    manifoldMassVec G k (⋃ i ∈ s, A i) ρ hρ =
      ∑ i ∈ s.attach, manifoldMassVec G k (A i.1) ρ
        (fun x hx ↦ hρ x (mem_biUnion i.2 hx)) := by
  apply MaterialVec.ext
  rw [vec_manifoldMassVec, MaterialVec.vec_sum,
    manifoldIntegralVec_biUnion_finset s hmeas hdisj hint, ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun i _ ↦ (vec_manifoldMassVec G k (A i.1) ρ _).symm

/-- Every intrinsic isometry $g : \mathbb{X}^n \simeq_i \mathbb{X}^n$ lifts to an ambient
continuous linear equivalence $e : \mathbb{R}^{n+1} \simeq_L \mathbb{R}^{n+1}$ agreeing with $g$
on `ModelSpace G n` and `MaterialVec.mapIsometry g` on `MaterialVec G n`. -/
theorem exists_continuousLinearEquiv_of_isometryEquiv {G : GeometryKind} {n : ℕ}
    (g : ModelSpace G n ≃ᵢ ModelSpace G n) :
    ∃ e : Ambient n ≃L[ℝ] Ambient n,
      (∀ p : ModelSpace G n, (g p).val = e p.val) ∧
      (∀ a : MaterialVec G n, (MaterialVec.mapIsometry g a).vec = e a.vec) := by
  obtain ⟨L, hLp, hLa⟩ := exists_linearMap_of_isometryEquiv g
  obtain ⟨L', hL'p, _⟩ := exists_linearMap_of_isometryEquiv g.symm
  have hcomp_left : L'.comp L = LinearMap.id := LinearMap.ext fun v ↦ by
    change L' (L v) = v
    have hv : v ∈ Submodule.span ℝ (modelSet G n) := by
      rw [span_modelSet_eq_top]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun _ _ _ hx ↦ by simp [hx]) hv
    intro x hx
    change L' (L (⟨x, hx⟩ : ModelSpace G n).val) = x
    rw [← hLp ⟨x, hx⟩, ← hL'p (g ⟨x, hx⟩), g.symm_apply_apply]
  have hcomp_right : L.comp L' = LinearMap.id := LinearMap.ext fun v ↦ by
    change L (L' v) = v
    have hv : v ∈ Submodule.span ℝ (modelSet G n) := by
      rw [span_modelSet_eq_top]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun _ _ _ hx ↦ by simp [hx]) hv
    intro x hx
    change L (L' (⟨x, hx⟩ : ModelSpace G n).val) = x
    rw [← hL'p ⟨x, hx⟩, ← hLp (g.symm ⟨x, hx⟩), g.apply_symm_apply]
  let leq : Ambient n ≃ₗ[ℝ] Ambient n :=
    LinearEquiv.ofLinearMap L L' hcomp_right hcomp_left
  exact ⟨leq.toContinuousLinearEquiv, hLp, hLa⟩

/-- Integrability of a scalar function on `g '' M` under `μHE[k]` is equivalent to integrability
of `σ ∘ g` on `M`. -/
theorem integrableOn_image_isometryEquiv_iff {G : GeometryKind} {n k : ℕ}
    (g : ModelSpace G n ≃ᵢ ModelSpace G n) (M : Set (ModelSpace G n))
    (σ : ModelSpace G n → ℝ) :
    IntegrableOn σ (g '' M) μHE[k] ↔ IntegrableOn (fun x ↦ σ (g x)) M μHE[k] := by
  have hmp : MeasurePreserving g
      (μHE[k] : Measure (ModelSpace G n)) (μHE[k] : Measure (ModelSpace G n)) :=
    g.measurePreserving_euclideanHausdorffMeasure k
  have hemb : MeasurableEmbedding g := g.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  exact ((hmp.restrict_image_emb hemb M).integrable_comp_emb hemb (g := σ)).symm

/-- Isometry covariance of `manifoldTotalMass`: for any `g : ModelSpace G n ≃ᵢ ModelSpace G n`,
$m_{\mathrm{tot}}(g(M), \sigma) = m_{\mathrm{tot}}(M, \sigma \circ g)$. -/
theorem manifoldTotalMass_image_isometryEquiv {G : GeometryKind} {n k : ℕ}
    (g : ModelSpace G n ≃ᵢ ModelSpace G n) (M : Set (ModelSpace G n))
    (σ : ModelSpace G n → ℝ) :
    manifoldTotalMass G k (g '' M) σ = manifoldTotalMass G k M (fun x ↦ σ (g x)) := by
  rw [manifoldTotalMass_def, manifoldTotalMass_def]
  exact (g.measurePreserving_euclideanHausdorffMeasure k).setIntegral_image_emb
    g.toHomeomorph.toMeasurableEquiv.measurableEmbedding σ M

/-- Pushforward-density form of isometry covariance for `manifoldTotalMass`:
$m_{\mathrm{tot}}(g(M), \rho \circ g^{-1}) = m_{\mathrm{tot}}(M, \rho)$. -/
theorem manifoldTotalMass_image_isometryEquiv_comp_symm {G : GeometryKind} {n k : ℕ}
    (g : ModelSpace G n ≃ᵢ ModelSpace G n) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) :
    manifoldTotalMass G k (g '' M) (ρ ∘ g.symm) = manifoldTotalMass G k M ρ := by
  rw [manifoldTotalMass_image_isometryEquiv]
  simp

/-- Isometry covariance of `manifoldMassVec`: for any `g : ModelSpace G n ≃ᵢ ModelSpace G n`,
$\int_{g(M)} \sigma \mathbf{r}\, \mathrm{d}V_k = g\left(\int_M (\sigma \circ g) \mathbf{r}\,
\mathrm{d}V_k\right)$. -/
theorem manifoldMassVec_image_isometryEquiv {G : GeometryKind} {n k : ℕ}
    (g : ModelSpace G n ≃ᵢ ModelSpace G n) (M : Set (ModelSpace G n))
    (σ : ModelSpace G n → ℝ) (hσ : ∀ y ∈ g '' M, 0 ≤ σ y) :
    manifoldMassVec G k (g '' M) σ hσ =
      MaterialVec.mapIsometry g (manifoldMassVec G k M (fun x ↦ σ (g x))
        (fun x hx ↦ hσ (g x) (mem_image_of_mem g hx))) := by
  obtain ⟨e, hep, hea⟩ := exists_continuousLinearEquiv_of_isometryEquiv g
  apply MaterialVec.ext
  rw [hea, vec_manifoldMassVec, vec_manifoldMassVec, manifoldIntegralVec_def,
    manifoldIntegralVec_def,
    (g.measurePreserving_euclideanHausdorffMeasure k).setIntegral_image_emb
      g.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y ↦ σ y • y.val) M,
    ← e.integral_comp_comm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hep x, map_smul]

/-- Pushforward-density form of isometry covariance for `manifoldMassVec`:
$\int_{g(M)} (\rho \circ g^{-1}) \mathbf{r}\, \mathrm{d}V_k =
g\left(\int_M \rho \mathbf{r}\, \mathrm{d}V_k\right)$. -/
theorem manifoldMassVec_image_isometryEquiv_comp_symm {G : GeometryKind} {n k : ℕ}
    (g : ModelSpace G n ≃ᵢ ModelSpace G n) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) (hρ : ∀ x ∈ M, 0 ≤ ρ x) :
    manifoldMassVec G k (g '' M) (ρ ∘ g.symm)
      (by rintro _ ⟨x, hx, rfl⟩; simpa using hρ x hx) =
      MaterialVec.mapIsometry g (manifoldMassVec G k M ρ hρ) := by
  rw [manifoldMassVec_image_isometryEquiv]
  congr 1
  apply MaterialVec.ext
  simp

/-- Isometry invariance of `manifoldCenteredMass`: $m_{\mathrm{cen}}(g(M), \sigma) =
m_{\mathrm{cen}}(M, \sigma \circ g)$. -/
theorem manifoldCenteredMass_image_isometryEquiv {G : GeometryKind} {n k : ℕ}
    (g : ModelSpace G n ≃ᵢ ModelSpace G n) (M : Set (ModelSpace G n))
    (σ : ModelSpace G n → ℝ) (hσ : ∀ y ∈ g '' M, 0 ≤ σ y) :
    manifoldCenteredMass G k (g '' M) σ hσ =
      manifoldCenteredMass G k M (fun x ↦ σ (g x))
        (fun x hx ↦ hσ (g x) (mem_image_of_mem g hx)) := by
  rw [manifoldCenteredMass_def, manifoldMassVec_image_isometryEquiv,
    MaterialVec.mass_mapIsometry, ← manifoldCenteredMass_def]

/-! ### 2. Axiomatic Mass Center Systems for Submanifolds (`ManifoldMassCenterSystem`) -/

/-- A mass center system $\mathcal{F}$ for bounded measurable $k$-dimensional subsets of
$\mathbb{X}^n$ with nonnegative integrable mass distributions $\rho$, satisfying the axioms of
partition, geodesic convex hull, and small object. -/
@[ext]
structure ManifoldMassCenterSystem (G : GeometryKind) (n k : ℕ) : Type where
  /-- Evaluation $\mathcal{F}(M^k, \rho) \in \mathbb{R}^+ \mathbb{X}^n$ on a bounded measurable
  subset `M` with nonnegative `μHE[k]`-integrable density `ρ`. -/
  eval : ∀ (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ),
    MeasurableSet M → IsBounded M → (∀ x ∈ M, 0 ≤ ρ x) → IntegrableOn ρ M μHE[k] →
      MaterialVec G n
  /-- Axiom of partition: for disjoint bounded measurable subsets $M_1, M_2$,
  $\mathcal{F}(M_1 \cup M_2, \rho) = \mathcal{F}(M_1, \rho) + \mathcal{F}(M_2, \rho)$. -/
  partition : ∀ {M₁ M₂ : Set (ModelSpace G n)} (ρ : ModelSpace G n → ℝ)
    (hM₁ : MeasurableSet M₁) (hM₂ : MeasurableSet M₂)
    (hb₁ : IsBounded M₁) (hb₂ : IsBounded M₂)
    (_hdisj : Disjoint M₁ M₂)
    (hρ : ∀ x ∈ M₁ ∪ M₂, 0 ≤ ρ x)
    (hint₁ : IntegrableOn ρ M₁ μHE[k]) (hint₂ : IntegrableOn ρ M₂ μHE[k]),
    eval (M₁ ∪ M₂) ρ (hM₁.union hM₂) (hb₁.union hb₂) hρ (hint₁.union hint₂) =
      eval M₁ ρ hM₁ hb₁ (fun x hx ↦ hρ x (Or.inl hx)) hint₁ +
        eval M₂ ρ hM₂ hb₂ (fun x hx ↦ hρ x (Or.inr hx)) hint₂
  /-- Axiom of convex hull: whenever $\mathcal{F}(M^k, \rho) \neq \mathbf{0}$, its bracket
  projection $[\mathcal{F}(M^k, \rho)]$ lies in `geodesicConvexHull M`. -/
  convex_hull : ∀ {M : Set (ModelSpace G n)} (ρ : ModelSpace G n → ℝ)
    (hM : MeasurableSet M) (hbdd : IsBounded M)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k])
    (hne : eval M ρ hM hbdd hρ hint ≠ 0),
    (eval M ρ hM hbdd hρ hint).toModelSpace hne ∈ geodesicConvexHull M
  /-- Axiom of small object: for every bounded measurable `M`, nonnegative integrable `ρ`,
  `ε > 0`, and `p ∈ closure M`, there exists `δ > 0` such that for every measurable
  `L ⊆ M ∩ ambientClosedBall p δ`, zero total mass implies zero centered mass and positive total
  mass implies $|m_{\mathrm{cen}}(L, \rho) / m_{\mathrm{tot}}(L, \rho) - 1| < \varepsilon$. -/
  small_object : ∀ {M : Set (ModelSpace G n)} (ρ : ModelSpace G n → ℝ)
    (_hM : MeasurableSet M) (hbdd : IsBounded M)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k])
    {ε : ℝ} (_hε : 0 < ε) {p : ModelSpace G n} (_hp : p ∈ closure M),
    ∃ δ > 0, ∀ {L : Set (ModelSpace G n)} (hL : MeasurableSet L)
      (hL_sub : L ⊆ M ∩ ambientClosedBall p δ),
      (manifoldTotalMass G k L ρ = 0 →
        (eval L ρ hL (hbdd.subset (hL_sub.trans inter_subset_left))
          (fun x hx ↦ hρ x (hL_sub hx).1)
          (hint.mono_set (hL_sub.trans inter_subset_left))).mass = 0) ∧
      (0 < manifoldTotalMass G k L ρ →
        |(eval L ρ hL (hbdd.subset (hL_sub.trans inter_subset_left))
          (fun x hx ↦ hρ x (hL_sub hx).1)
          (hint.mono_set (hL_sub.trans inter_subset_left))).mass /
            manifoldTotalMass G k L ρ - 1| < ε)

namespace ManifoldMassCenterSystem

variable {G : GeometryKind} {n k : ℕ}

/-- Centered mass $m_{\mathrm{cen}}(M^k, \rho)$ assigned by a `ManifoldMassCenterSystem`. -/
def centeredMass (F : ManifoldMassCenterSystem G n k) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) (hM : MeasurableSet M) (hbdd : IsBounded M)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k]) : ℝ :=
  (F.eval M ρ hM hbdd hρ hint).mass

theorem centeredMass_def (F : ManifoldMassCenterSystem G n k) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) (hM : MeasurableSet M) (hbdd : IsBounded M)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k]) :
    F.centeredMass M ρ hM hbdd hρ hint = (F.eval M ρ hM hbdd hρ hint).mass := by rfl

@[simp, grind =] theorem centeredMass_apply (F : ManifoldMassCenterSystem G n k)
    (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ) (hM : MeasurableSet M)
    (hbdd : IsBounded M) (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k]) :
    F.centeredMass M ρ hM hbdd hρ hint = (F.eval M ρ hM hbdd hρ hint).mass := by rfl

/-- Centered mass assigned by any `ManifoldMassCenterSystem` is nonnegative. -/
theorem centeredMass_nonneg (F : ManifoldMassCenterSystem G n k) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) (hM : MeasurableSet M) (hbdd : IsBounded M)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k]) :
    0 ≤ F.centeredMass M ρ hM hbdd hρ hint :=
  (F.eval M ρ hM hbdd hρ hint).mass_nonneg

/-- Mass center $[\mathcal{F}(M^k, \rho)] \in \mathbb{X}^n$ when $\mathcal{F}(M^k, \rho) \neq
\mathbf{0}$. -/
def massCenter (F : ManifoldMassCenterSystem G n k) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) (hM : MeasurableSet M) (hbdd : IsBounded M)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k])
    (hne : F.eval M ρ hM hbdd hρ hint ≠ 0) : ModelSpace G n :=
  (F.eval M ρ hM hbdd hρ hint).toModelSpace hne

theorem massCenter_def (F : ManifoldMassCenterSystem G n k) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) (hM : MeasurableSet M) (hbdd : IsBounded M)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k])
    (hne : F.eval M ρ hM hbdd hρ hint ≠ 0) :
    F.massCenter M ρ hM hbdd hρ hint hne = (F.eval M ρ hM hbdd hρ hint).toModelSpace hne := by
  rfl

@[simp, grind =] theorem val_massCenter (F : ManifoldMassCenterSystem G n k)
    (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ) (hM : MeasurableSet M)
    (hbdd : IsBounded M) (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k])
    (hne : F.eval M ρ hM hbdd hρ hint ≠ 0) :
    (F.massCenter M ρ hM hbdd hρ hint hne).val = (F.eval M ρ hM hbdd hρ hint).pointVec := by
  rw [massCenter_def, MaterialVec.val_toModelSpace]

/-- Decomposition identity $\mathcal{F}(M^k, \rho) = m_{\mathrm{cen}}(M^k, \rho)
[\mathcal{F}(M^k, \rho)]$ in `Ambient n`. -/
theorem vec_eval_eq_centeredMass_smul_massCenter (F : ManifoldMassCenterSystem G n k)
    (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ) (hM : MeasurableSet M)
    (hbdd : IsBounded M) (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k])
    (hne : F.eval M ρ hM hbdd hρ hint ≠ 0) :
    (F.eval M ρ hM hbdd hρ hint).vec =
      F.centeredMass M ρ hM hbdd hρ hint • (F.massCenter M ρ hM hbdd hρ hint hne).val := by
  rw [centeredMass_def, val_massCenter]
  exact (F.eval M ρ hM hbdd hρ hint).vec_eq_mass_smul_pointVec

/-- The mass center $[\mathcal{F}(M^k, \rho)]$ lies in `geodesicConvexHull M`. -/
theorem massCenter_mem_geodesicConvexHull (F : ManifoldMassCenterSystem G n k)
    (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ) (hM : MeasurableSet M)
    (hbdd : IsBounded M) (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k])
    (hne : F.eval M ρ hM hbdd hρ hint ≠ 0) :
    F.massCenter M ρ hM hbdd hρ hint hne ∈ geodesicConvexHull M :=
  F.convex_hull ρ hM hbdd hρ hint hne

/-- Every `ManifoldMassCenterSystem` assigns the zero material vector `0` to the empty set `∅`. -/
@[simp, grind =] theorem eval_empty (F : ManifoldMassCenterSystem G n k)
    (ρ : ModelSpace G n → ℝ)
    (hM : MeasurableSet (∅ : Set (ModelSpace G n)) := MeasurableSet.empty)
    (hbdd : IsBounded (∅ : Set (ModelSpace G n)) := isBounded_empty)
    (hρ : ∀ x ∈ (∅ : Set (ModelSpace G n)), 0 ≤ ρ x := by simp)
    (hint : IntegrableOn ρ (∅ : Set (ModelSpace G n)) μHE[k] := integrableOn_empty) :
    F.eval ∅ ρ hM hbdd hρ hint = 0 := by
  by_contra hne
  have hmem := F.convex_hull ρ hM hbdd hρ hint hne
  rw [geodesicConvexHull_empty] at hmem
  exact hmem

/-- Finite `Finset` pairwise-disjoint partition additivity for any `ManifoldMassCenterSystem`. -/
theorem eval_biUnion_finset (F : ManifoldMassCenterSystem G n k) {ι : Type*} (s : Finset ι)
    {A : ι → Set (ModelSpace G n)} (ρ : ModelSpace G n → ℝ)
    (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hbdd : ∀ i ∈ s, IsBounded (A i))
    (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hρ : ∀ x ∈ ⋃ i ∈ s, A i, 0 ≤ ρ x)
    (hint : ∀ i ∈ s, IntegrableOn ρ (A i) μHE[k]) :
    F.eval (⋃ i ∈ s, A i) ρ
      (Finset.measurableSet_biUnion s hmeas)
      ((isBounded_biUnion_finset s).mpr hbdd)
      hρ
      (integrableOn_biUnion_finset s hint) =
      ∑ i ∈ s.attach, F.eval (A i.1) ρ (hmeas i.1 i.2) (hbdd i.1 i.2)
        (fun x hx ↦ hρ x (mem_biUnion i.2 hx)) (hint i.1 i.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hlhs : F.eval (⋃ i ∈ (∅ : Finset ι), A i) ρ
          (Finset.measurableSet_biUnion ∅ hmeas)
          ((isBounded_biUnion_finset ∅).mpr hbdd) hρ
          (integrableOn_biUnion_finset ∅ hint) =
          F.eval ∅ ρ MeasurableSet.empty isBounded_empty (by simp) integrableOn_empty := by
        congr 1; simp
      rw [hlhs, F.eval_empty]; simp
  | insert a s ha ih =>
      have hmeas_a : MeasurableSet (A a) := hmeas a (Finset.mem_insert_self a s)
      have hmeas_s : MeasurableSet (⋃ i ∈ s, A i) :=
        Finset.measurableSet_biUnion s fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
      have hbdd_a : IsBounded (A a) := hbdd a (Finset.mem_insert_self a s)
      have hbdd_s : IsBounded (⋃ i ∈ s, A i) :=
        (isBounded_biUnion_finset s).mpr fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi)
      have hdisj_as : Disjoint (A a) (⋃ i ∈ s, A i) := by
        rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
      have hint_a : IntegrableOn ρ (A a) μHE[k] := hint a (Finset.mem_insert_self a s)
      have hint_s : IntegrableOn ρ (⋃ i ∈ s, A i) μHE[k] :=
        integrableOn_biUnion_finset s fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
      have hunion_eq : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i :=
        Finset.set_biUnion_insert a s A
      have hρ_union : ∀ x ∈ A a ∪ ⋃ i ∈ s, A i, 0 ≤ ρ x := fun x hx ↦ hρ x (hunion_eq ▸ hx)
      have hlhs : F.eval (⋃ i ∈ insert a s, A i) ρ
          (Finset.measurableSet_biUnion (insert a s) hmeas)
          ((isBounded_biUnion_finset (insert a s)).mpr hbdd) hρ
          (integrableOn_biUnion_finset (insert a s) hint) =
          F.eval (A a ∪ ⋃ i ∈ s, A i) ρ (hmeas_a.union hmeas_s) (hbdd_a.union hbdd_s)
            hρ_union (hint_a.union hint_s) := by
        congr 1
      have hinj : InjOn (fun x : {x // x ∈ s} ↦ (⟨x.1, Finset.mem_insert_of_mem x.2⟩ :
          {x // x ∈ insert a s})) s.attach :=
        fun x₁ _ x₂ _ h ↦ Subtype.ext (by simpa using h : x₁.1 = x₂.1)
      rw [hlhs, F.partition ρ hmeas_a hmeas_s hbdd_a hbdd_s hdisj_as hρ_union hint_a hint_s,
        ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi))
          (hdisj.subset (Finset.subset_insert a s))
          (fun x hx ↦ hρ_union x (Or.inr hx))
          (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)),
        Finset.attach_insert, Finset.sum_insert (by simp [ha]), Finset.sum_image hinj]

/-- Construct a `ManifoldMassCenterSystem G n k` in dimension $n \ge 2$ from an assignment whose
finite partition law is stated using the $\oplus$ operation of any finite `MassCenterSystem G n`. -/
def ofFiniteMassCenterSystem (hn : 2 ≤ n) (F_fin : MassCenterSystem G n)
    (eval : ∀ (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ),
      MeasurableSet M → IsBounded M → (∀ x ∈ M, 0 ≤ ρ x) → IntegrableOn ρ M μHE[k] →
        MaterialVec G n)
    (hpart : ∀ {N : ℕ} (hN : 1 ≤ N) (A : Fin N → Set (ModelSpace G n))
      (ρ : ModelSpace G n → ℝ) (hmeas : ∀ i, MeasurableSet (A i))
      (hbdd : ∀ i, IsBounded (A i)) (_hdisj : Pairwise (Disjoint on A))
      (hρ : ∀ x ∈ ⋃ i, A i, 0 ≤ ρ x) (hint : ∀ i, IntegrableOn ρ (A i) μHE[k]),
      eval (⋃ i, A i) ρ (MeasurableSet.iUnion hmeas)
        (isBounded_iUnion.mpr hbdd) hρ (integrableOn_iUnion_of_finite hint) =
        F_fin.eval hN fun i ↦ eval (A i) ρ (hmeas i) (hbdd i)
          (fun x hx ↦ hρ x (mem_iUnion.mpr ⟨i, hx⟩)) (hint i))
    (hconv : ∀ {M : Set (ModelSpace G n)} (ρ : ModelSpace G n → ℝ)
      (hM : MeasurableSet M) (hbdd : IsBounded M)
      (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k])
      (hne : eval M ρ hM hbdd hρ hint ≠ 0),
      (eval M ρ hM hbdd hρ hint).toModelSpace hne ∈ geodesicConvexHull M)
    (hsmall : ∀ {M : Set (ModelSpace G n)} (ρ : ModelSpace G n → ℝ)
      (_hM : MeasurableSet M) (hbdd : IsBounded M)
      (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k])
      {ε : ℝ} (_hε : 0 < ε) {p : ModelSpace G n} (_hp : p ∈ closure M),
      ∃ δ > 0, ∀ {L : Set (ModelSpace G n)} (hL : MeasurableSet L)
        (hL_sub : L ⊆ M ∩ ambientClosedBall p δ),
        (manifoldTotalMass G k L ρ = 0 →
          (eval L ρ hL (hbdd.subset (hL_sub.trans inter_subset_left))
            (fun x hx ↦ hρ x (hL_sub hx).1)
            (hint.mono_set (hL_sub.trans inter_subset_left))).mass = 0) ∧
        (0 < manifoldTotalMass G k L ρ →
          |(eval L ρ hL (hbdd.subset (hL_sub.trans inter_subset_left))
            (fun x hx ↦ hρ x (hL_sub hx).1)
            (hint.mono_set (hL_sub.trans inter_subset_left))).mass /
              manifoldTotalMass G k L ρ - 1| < ε)) :
    ManifoldMassCenterSystem G n k where
  eval := eval
  partition := fun {M₁ M₂} ρ hM₁ hM₂ hb₁ hb₂ hdisj hρ hint₁ hint₂ ↦ by
    let A : Fin 2 → Set (ModelSpace G n) := ![M₁, M₂]
    have hmeasA : ∀ i, MeasurableSet (A i) := fun i ↦ by fin_cases i <;> assumption
    have hbddA : ∀ i, IsBounded (A i) := fun i ↦ by fin_cases i <;> assumption
    have hdisjA : Pairwise (Disjoint on A) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact hdisj
      · exact hdisj.symm
      · exact False.elim (hij rfl)
    have hunionA : (⋃ i, A i) = M₁ ∪ M₂ := by
      ext x
      simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
      rfl
    have hρA : ∀ x ∈ ⋃ i, A i, 0 ≤ ρ x := fun x hx ↦ hρ x (hunionA ▸ hx)
    have hintA : ∀ i, IntegrableOn ρ (A i) μHE[k] := fun i ↦ by fin_cases i <;> assumption
    have h := hpart (by decide : 1 ≤ 2) A ρ hmeasA hbddA hdisjA hρA hintA
    rw [F_fin.eval_eq_sum hn, Fin.sum_univ_two] at h
    have hlhs : eval (M₁ ∪ M₂) ρ (hM₁.union hM₂) (hb₁.union hb₂) hρ (hint₁.union hint₂) =
        eval (⋃ i, A i) ρ (MeasurableSet.iUnion hmeasA)
          (isBounded_iUnion.mpr hbddA) hρA
          (integrableOn_iUnion_of_finite hintA) := by
      congr 1
      exact hunionA.symm
    exact hlhs.trans h
  convex_hull := hconv
  small_object := hsmall

end ManifoldMassCenterSystem

/-! ### 3. Small-Object Estimate and Existence of `integralManifoldMassCenterSystem` -/

private lemma abs_ambientBilin_le_mul_norm {G : GeometryKind} {n : ℕ} (x y : Ambient n) :
    |ambientBilin G n x y| ≤ ‖x‖ * ‖y‖ := by
  let y' : Ambient n :=
    WithLp.toLp 2 (Fin.snoc (fun i : Fin n ↦ y i.castSucc) (deltaSign G * y (Fin.last n)))
  have heq : ambientBilin G n x y = ⟪x, y'⟫ := by
    rw [ambientBilin_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [RCLike.inner_apply, conj_trivial, y', Fin.snoc_castSucc, Fin.snoc_last]
    have hsum : ∑ i : Fin n, x i.castSucc * y i.castSucc =
        ∑ i : Fin n, y i.castSucc * x i.castSucc :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum]; ring
  have hy'_norm : ‖y'‖ = ‖y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp only [y', Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, mul_pow,
      deltaSign_sq, one_mul]
  rw [heq, ← hy'_norm]
  exact abs_real_inner_le_norm x y'

private lemma abs_sqrt_sub_one_le {q : ℝ} (hq : 0 ≤ q) : |Real.sqrt q - 1| ≤ |q - 1| := by
  have h1 : 1 ≤ Real.sqrt q + 1 := by linarith [Real.sqrt_nonneg q]
  have hprod : (Real.sqrt q - 1) * (Real.sqrt q + 1) = q - 1 := by
    nlinarith [Real.sq_sqrt hq]
  calc |Real.sqrt q - 1|
      = |Real.sqrt q - 1| * 1 := (mul_one _).symm
    _ ≤ |Real.sqrt q - 1| * (Real.sqrt q + 1) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |(Real.sqrt q - 1) * (Real.sqrt q + 1)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt q + 1)]
    _ = |q - 1| := by rw [hprod]

private lemma ae_restrict_nonneg_of_forall {G : GeometryKind} {n k : ℕ}
    {L : Set (ModelSpace G n)} {φ : ModelSpace G n → ℝ}
    (hφ : AEMeasurable φ ((μHE[k] : Measure (ModelSpace G n)).restrict L))
    (h : ∀ x ∈ L, 0 ≤ φ x) :
    0 ≤ᵐ[(μHE[k] : Measure (ModelSpace G n)).restrict L] φ := by
  have hae := hφ.ae_eq_mk
  have h0 : (μHE[k] : Measure (ModelSpace G n)).restrict L {x | hφ.mk φ x < 0} = 0 := by
    change (μHE[k] : Measure (ModelSpace G n)).restrict L (hφ.mk φ ⁻¹' Iio 0) = 0
    rw [Measure.restrict_apply (hφ.measurable_mk measurableSet_Iio),
      ← Measure.restrict_eq_self _ inter_subset_right]
    exact measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ne_of_gt (lt_of_lt_of_le hx1 (h x hx2)))
      (ae_iff.mp hae)
  filter_upwards [hae, compl_mem_ae_iff.mpr h0] with x hxeq hxge using hxeq ▸ not_lt.mp hxge

/-- Ambient norm estimate on a small closed ball: if `L ⊆ ambientClosedBall p δ` is bounded with
nonnegative integrable density `ρ`, then
$\|\int_L \rho \mathbf{r}\, \mathrm{d}V_k - m_{\mathrm{tot}}(L, \rho) \mathbf{p}\| \le
\delta m_{\mathrm{tot}}(L, \rho)$. -/
theorem norm_manifoldIntegralVec_sub_totalMass_smul_le {G : GeometryKind} {n k : ℕ}
    {p : ModelSpace G n} {δ : ℝ} {L : Set (ModelSpace G n)}
    {ρ : ModelSpace G n → ℝ} (hbdd : IsBounded L) (hρ : ∀ x ∈ L, 0 ≤ ρ x)
    (hint : IntegrableOn ρ L μHE[k]) (hball : L ⊆ ambientClosedBall p δ) :
    ‖manifoldIntegralVec G k L ρ - manifoldTotalMass G k L ρ • p.val‖ ≤
      δ * manifoldTotalMass G k L ρ := by
  have hint_vec : IntegrableOn (fun x ↦ ρ x • x.val) L μHE[k] :=
    integrableOn_smul_val_of_isBounded hbdd hint
  have hint_const : IntegrableOn (fun x ↦ ρ x • p.val) L μHE[k] := hint.smul_const p.val
  have hsub_eq : manifoldIntegralVec G k L ρ - manifoldTotalMass G k L ρ • p.val =
      ∫ x in L, ρ x • (x.val - p.val) ∂μHE[k] := by
    rw [manifoldIntegralVec_def, manifoldTotalMass_def, ← integral_smul_const,
      ← integral_sub hint_vec hint_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (smul_sub (ρ x) x.val p.val).symm)
  rw [hsub_eq]
  have hint_diff : IntegrableOn (fun x ↦ ‖ρ x • (x.val - p.val)‖) L μHE[k] :=
    (hint_vec.sub hint_const).norm.congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; rw [← smul_sub])
  have hae_le : (fun x : ModelSpace G n ↦ ‖ρ x • (x.val - p.val)‖) ≤ᵐ[μHE[k].restrict L]
      fun x ↦ δ * ρ x := by
    have hdiff_aem : AEMeasurable
        (fun x : ModelSpace G n ↦ δ * ρ x - ‖ρ x • (x.val - p.val)‖) (μHE[k].restrict L) :=
      (hint.const_mul δ).aemeasurable.sub hint_diff.aemeasurable
    have hae0 := ae_restrict_nonneg_of_forall hdiff_aem fun x hxL ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hρ x hxL), mul_comm δ (ρ x)]
      exact sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left (mem_ambientClosedBall.mp (hball hxL)) (hρ x hxL))
    filter_upwards [hae0] with x hx using sub_nonneg.mp hx
  calc ‖∫ x in L, ρ x • (x.val - p.val) ∂μHE[k]‖
      ≤ ∫ x in L, ‖ρ x • (x.val - p.val)‖ ∂μHE[k] := norm_integral_le_integral_norm _
    _ ≤ ∫ x in L, δ * ρ x ∂μHE[k] :=
        integral_mono_ae hint_diff (hint.const_mul δ) hae_le
    _ = δ * manifoldTotalMass G k L ρ := by
        rw [manifoldTotalMass_def, integral_const_mul]

/-- If `manifoldTotalMass G k L ρ = 0` for a nonnegative integrable density `ρ` on `L`, then
`manifoldMassVec G k L ρ hρ = 0`. -/
theorem manifoldMassVec_eq_zero_of_manifoldTotalMass_eq_zero {G : GeometryKind} {n k : ℕ}
    {L : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ}
    (hρ : ∀ x ∈ L, 0 ≤ ρ x) (hint : IntegrableOn ρ L μHE[k])
    (h0 : manifoldTotalMass G k L ρ = 0) :
    manifoldMassVec G k L ρ hρ = 0 := by
  apply MaterialVec.ext
  rw [vec_manifoldMassVec, manifoldIntegralVec_def, MaterialVec.vec_zero]
  have hae_nonneg := ae_restrict_nonneg_of_forall hint.aemeasurable hρ
  have hae_zero : ρ =ᵐ[(μHE[k] : Measure (ModelSpace G n)).restrict L] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint).mp (manifoldTotalMass_def G k L ρ ▸ h0)
  exact integral_eq_zero_of_ae (hae_zero.mono fun x hx ↦ by
    change ρ x = 0 at hx; simp [hx])

/-- Small-object theorem for `manifoldMassVec`: for any geometry `G`, dimensions `n, k`, center
`p : ModelSpace G n`, and tolerance `ε > 0`, there exists `δ > 0` such that for every bounded
`L ⊆ ambientClosedBall p δ` with nonnegative integrable density `ρ`, zero total mass implies zero
centered mass and positive total mass implies
$|m_{\mathrm{cen}}(L, \rho) / m_{\mathrm{tot}}(L, \rho) - 1| < \varepsilon$. -/
theorem manifoldMassVec_small_object {G : GeometryKind} {n k : ℕ} (p : ModelSpace G n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {L : Set (ModelSpace G n)} (_hbdd : IsBounded L)
      {ρ : ModelSpace G n → ℝ} (hρ : ∀ x ∈ L, 0 ≤ ρ x) (_hint : IntegrableOn ρ L μHE[k])
      (_hball : L ⊆ ambientClosedBall p δ),
      (manifoldTotalMass G k L ρ = 0 → (manifoldMassVec G k L ρ hρ).mass = 0) ∧
      (0 < manifoldTotalMass G k L ρ →
        |(manifoldMassVec G k L ρ hρ).mass / manifoldTotalMass G k L ρ - 1| < ε) := by
  cases G
  · refine ⟨1, zero_lt_one, fun {L} hbdd {ρ} hρ hint _ ↦ ⟨fun h0 ↦ ?_, fun hpos ↦ ?_⟩⟩
    · rw [manifoldMassVec_eq_zero_of_manifoldTotalMass_eq_zero hρ hint h0, MaterialVec.mass_zero]
    · rw [← manifoldCenteredMass_def,
        ← manifoldTotalMass_euclidean_eq_manifoldCenteredMass hρ hbdd hint,
        div_self hpos.ne', sub_self, abs_zero]
      exact hε
  · refine ⟨ε / 2, half_pos hε, fun {L} hbdd {ρ} hρ hint hball ↦ ⟨fun h0 ↦ ?_, fun hpos ↦ ?_⟩⟩
    · rw [manifoldMassVec_eq_zero_of_manifoldTotalMass_eq_zero hρ hint h0, MaterialVec.mass_zero]
    · set m := manifoldTotalMass .spherical k L ρ
      set v := manifoldIntegralVec .spherical k L ρ
      have hnorm_sub : ‖v - m • p.val‖ ≤ (ε / 2) * m :=
        norm_manifoldIntegralVec_sub_totalMass_smul_le hbdd hρ hint hball
      have hu_sub : ‖m⁻¹ • v - p.val‖ ≤ ε / 2 := by
        have heq : m⁻¹ • v - p.val = m⁻¹ • (v - m • p.val) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        calc m⁻¹ * ‖v - m • p.val‖
            ≤ m⁻¹ * ((ε / 2) * m) :=
              mul_le_mul_of_nonneg_left hnorm_sub (inv_nonneg.mpr hpos.le)
          _ = ε / 2 := by field_simp [hpos.ne']
      have hdiv : (manifoldMassVec .spherical k L ρ hρ).mass / m = ‖m⁻¹ • v‖ := by
        rw [MaterialVec.mass_spherical, vec_manifoldMassVec, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), div_eq_inv_mul]
      rw [hdiv, ← p.norm_val_spherical]
      exact lt_of_le_of_lt ((abs_norm_sub_norm_le (m⁻¹ • v) p.val).trans hu_sub)
        (half_lt_self hε)
  · set δ : ℝ := min (1 / 2) (min ε 1 / (2 * (‖p.val‖ + 1)))
    have hdenom_pos : 0 < 2 * (‖p.val‖ + 1) := by positivity
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (lt_min hε zero_lt_one) hdenom_pos)
    refine ⟨δ, hδ_pos, fun {L} hbdd {ρ} hρ hint hball ↦ ⟨fun h0 ↦ ?_, fun hpos ↦ ?_⟩⟩
    · rw [manifoldMassVec_eq_zero_of_manifoldTotalMass_eq_zero hρ hint h0, MaterialVec.mass_zero]
    · set m := manifoldTotalMass .hyperbolic k L ρ
      set v := manifoldIntegralVec .hyperbolic k L ρ
      set u : Ambient n := m⁻¹ • v
      set w : Ambient n := u - p.val
      have hnorm_sub : ‖v - m • p.val‖ ≤ δ * m :=
        norm_manifoldIntegralVec_sub_totalMass_smul_le hbdd hρ hint hball
      have hw_norm : ‖w‖ ≤ δ := by
        have heq : w = m⁻¹ • (v - m • p.val) := by
          dsimp [w, u]
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        calc m⁻¹ * ‖v - m • p.val‖
            ≤ m⁻¹ * (δ * m) := mul_le_mul_of_nonneg_left hnorm_sub (inv_nonneg.mpr hpos.le)
          _ = δ := by field_simp [hpos.ne']
      set q : ℝ := -ambientBilin .hyperbolic n u u
      have hu_eq : u = p.val + w := by dsimp [w]; abel
      have hq_sub : q - 1 =
          -2 * ambientBilin .hyperbolic n p.val w - ambientBilin .hyperbolic n w w := by
        dsimp [q]
        rw [hu_eq]
        simp only [map_add, LinearMap.add_apply, p.ambientBilin_val_self_hyperbolic,
          ambientBilin_comm .hyperbolic w p.val]
        ring
      have hq_abs : |q - 1| ≤ δ * (2 * ‖p.val‖ + δ) := by
        rw [hq_sub, show -2 * ambientBilin .hyperbolic n p.val w -
            ambientBilin .hyperbolic n w w =
            -(2 * ambientBilin .hyperbolic n p.val w + ambientBilin .hyperbolic n w w) by ring,
          abs_neg]
        calc |2 * ambientBilin .hyperbolic n p.val w + ambientBilin .hyperbolic n w w|
            ≤ |2 * ambientBilin .hyperbolic n p.val w| + |ambientBilin .hyperbolic n w w| :=
              abs_add_le _ _
          _ = 2 * |ambientBilin .hyperbolic n p.val w| + |ambientBilin .hyperbolic n w w| := by
              rw [abs_mul, abs_of_nonneg zero_le_two]
          _ ≤ 2 * (‖p.val‖ * ‖w‖) + ‖w‖ * ‖w‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (abs_ambientBilin_le_mul_norm p.val w)
                zero_le_two) (abs_ambientBilin_le_mul_norm w w)
          _ ≤ 2 * (‖p.val‖ * δ) + δ * δ :=
              add_le_add (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)) zero_le_two)
                (mul_self_le_mul_self (norm_nonneg _) hw_norm)
          _ = δ * (2 * ‖p.val‖ + δ) := by ring
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_frac : δ ≤ min ε 1 / (2 * (‖p.val‖ + 1)) := min_le_right _ _
      have hprod_lt : δ * (2 * ‖p.val‖ + δ) < min ε 1 := by
        have hstrict : 2 * ‖p.val‖ + δ < 2 * (‖p.val‖ + 1) := by linarith
        calc δ * (2 * ‖p.val‖ + δ)
            < δ * (2 * (‖p.val‖ + 1)) := mul_lt_mul_of_pos_left hstrict hδ_pos
          _ ≤ (min ε 1 / (2 * (‖p.val‖ + 1))) * (2 * (‖p.val‖ + 1)) :=
              mul_le_mul_of_nonneg_right hδ_frac hdenom_pos.le
          _ = min ε 1 := div_mul_cancel₀ _ hdenom_pos.ne'
      have hq_lt_min : |q - 1| < min ε 1 := lt_of_le_of_lt hq_abs hprod_lt
      have hq_nonneg : 0 ≤ q := by
        have h1 : |q - 1| < 1 := lt_of_lt_of_le hq_lt_min (min_le_right _ _)
        linarith [(abs_lt.mp h1).1]
      have hdiv : (manifoldMassVec .hyperbolic k L ρ hρ).mass / m = Real.sqrt q := by
        have hv_eq : v = m • u := by
          dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [MaterialVec.mass_hyperbolic, vec_manifoldMassVec,
          show manifoldIntegralVec .hyperbolic k L ρ = v from rfl, hv_eq]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hmul : -(m * (m * ambientBilin .hyperbolic n u u)) = m ^ 2 * q := by
          dsimp [q]; ring
        rw [hmul, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hpos.le,
          mul_div_cancel_left₀ _ hpos.ne']
      rw [hdiv]
      exact lt_of_le_of_lt (abs_sqrt_sub_one_le hq_nonneg)
        (lt_of_lt_of_le hq_lt_min (min_le_left _ _))

/-- The canonical submanifold mass center system $\mathcal{F}(M^k, \rho) = \int_{M^k} \rho
\mathbf{r}\, \mathrm{d}V_k$. -/
def integralManifoldMassCenterSystem (G : GeometryKind) (n k : ℕ) :
    ManifoldMassCenterSystem G n k where
  eval M ρ _hM _hbdd hρ _hint := manifoldMassVec G k M ρ hρ
  partition {M₁ M₂} ρ _hM₁ hM₂ hb₁ hb₂ hdisj hρ hint₁ hint₂ :=
    manifoldMassVec_union hρ hdisj.aedisjoint hM₂.nullMeasurableSet
      (integrableOn_smul_val_of_isBounded hb₁ hint₁)
      (integrableOn_smul_val_of_isBounded hb₂ hint₂)
  convex_hull {_M} ρ _hM _hbdd hρ _hint hne :=
    manifoldMassVec_toModelSpace_mem_geodesicConvexHull hρ hne
  small_object {_M} ρ _hM hbdd hρ hint {ε} hε {p} _hp := by
    obtain ⟨δ, hδ_pos, hδ⟩ := manifoldMassVec_small_object (G := G) (k := k) p hε
    exact ⟨δ, hδ_pos, fun {L} _hL hL_sub ↦
      hδ (hbdd.subset (hL_sub.trans inter_subset_left))
        (fun x hx ↦ hρ x (hL_sub hx).1)
        (hint.mono_set (hL_sub.trans inter_subset_left))
        (hL_sub.trans inter_subset_right)⟩

@[simp, grind =] theorem integralManifoldMassCenterSystem_eval {G : GeometryKind} {n k : ℕ}
    (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ) (hM : MeasurableSet M)
    (hbdd : IsBounded M) (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k]) :
    (integralManifoldMassCenterSystem G n k).eval M ρ hM hbdd hρ hint =
      manifoldMassVec G k M ρ hρ := by rfl

/-- Centered mass of `integralManifoldMassCenterSystem` equals `manifoldCenteredMass`. -/
theorem integralManifoldMassCenterSystem_centeredMass {G : GeometryKind}
    {n k : ℕ} (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ) (hM : MeasurableSet M)
    (hbdd : IsBounded M) (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k]) :
    (integralManifoldMassCenterSystem G n k).centeredMass M ρ hM hbdd hρ hint =
      manifoldCenteredMass G k M ρ hρ := by
  rw [ManifoldMassCenterSystem.centeredMass_def, integralManifoldMassCenterSystem_eval,
    manifoldCenteredMass_def]

/-! ### 4. Uniqueness Theorem for Submanifold Mass Center Systems -/

private lemma exists_fin_partition_of_open_cover {G : GeometryKind} {n : ℕ}
    {M : Set (ModelSpace G n)} (hM : MeasurableSet M) {m : ℕ}
    (B : Fin m → Set (ModelSpace G n)) (hB_open : ∀ j, IsOpen (B j))
    (hcov : M ⊆ ⋃ j, B j) :
    ∃ (active : Finset (Finset (Fin m))) (atom : Finset (Fin m) → Set (ModelSpace G n)),
      (∀ S ∈ active, MeasurableSet (atom S)) ∧
      (∀ S ∈ active, (atom S).Nonempty) ∧
      (active : Set (Finset (Fin m))).PairwiseDisjoint atom ∧
      (⋃ S ∈ active, atom S) = M ∧
      (∀ S ∈ active, ∃ j ∈ S, atom S ⊆ M ∩ B j) := by
  classical
  let atom : Finset (Fin m) → Set (ModelSpace G n) := fun S ↦
    (⋂ j ∈ S, B j) ∩ (⋂ j ∈ Sᶜ, (B j)ᶜ) ∩ M
  let active : Finset (Finset (Fin m)) := Finset.univ.filter fun S ↦ (atom S).Nonempty
  have hatom_meas : ∀ S : Finset (Fin m), MeasurableSet (atom S) := fun S ↦
    ((Finset.measurableSet_biInter S fun j _ ↦ (hB_open j).measurableSet).inter
      (Finset.measurableSet_biInter Sᶜ fun j _ ↦ (hB_open j).measurableSet.compl)).inter hM
  have hatom_disj : (active : Set (Finset (Fin m))).PairwiseDisjoint atom := by
    intro S₁ _ S₂ _ hne
    change Disjoint (atom S₁) (atom S₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hex : ∃ j : Fin m, ¬ (j ∈ S₁ ↔ j ∈ S₂) := by
      by_contra hall
      push Not at hall
      exact hne (Finset.ext hall)
    rcases hex with ⟨j, hj⟩
    by_cases hj₁ : j ∈ S₁
    · have hj₂ : j ∈ S₂ᶜ := Finset.mem_compl.mpr fun h ↦ hj (iff_of_true hj₁ h)
      exact (mem_iInter₂.mp hx₂.1.2 j hj₂) (mem_iInter₂.mp hx₁.1.1 j hj₁)
    · have hj₂ : j ∈ S₂ := by_contra fun h ↦ hj (iff_of_false hj₁ h)
      have hj₁c : j ∈ S₁ᶜ := Finset.mem_compl.mpr hj₁
      exact (mem_iInter₂.mp hx₁.1.2 j hj₁c) (mem_iInter₂.mp hx₂.1.1 j hj₂)
  have hunion : (⋃ S ∈ active, atom S) = M := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun S _ ↦ inter_subset_right
    · intro x hxM
      let Sx : Finset (Fin m) := Finset.univ.filter fun j ↦ x ∈ B j
      have hx_atom : x ∈ atom Sx := by
        refine ⟨⟨mem_iInter₂.mpr fun j hj ↦ (Finset.mem_filter.mp hj).2,
          mem_iInter₂.mpr fun j hj ↦ ?_⟩, hxM⟩
        have hnot : j ∉ Sx := Finset.mem_compl.mp hj
        exact fun hxj ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)
      exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ Sx, ⟨x, hx_atom⟩⟩) hx_atom
  refine ⟨active, atom, fun S _ ↦ hatom_meas S, fun S hS ↦ (Finset.mem_filter.mp hS).2,
    hatom_disj, hunion, fun S hS ↦ ?_⟩
  rcases (Finset.mem_filter.mp hS).2 with ⟨x, hx⟩
  rcases mem_iUnion.mp (hcov hx.2) with ⟨j, hxj⟩
  have hjS : j ∈ S := by
    by_contra hj_not
    exact (mem_iInter₂.mp hx.1.2 j (Finset.mem_compl.mpr hj_not)) hxj
  exact ⟨j, hjS, fun y hy ↦ ⟨hy.2, mem_iInter₂.mp hy.1.1 j hjS⟩⟩

namespace ManifoldMassCenterSystem

variable {G : GeometryKind} {n k : ℕ}

/-- Uniqueness theorem for submanifold mass center systems: for every
`F : ManifoldMassCenterSystem G n k` and every bounded measurable `M ⊆ ModelSpace G n` with
nonnegative `μHE[k]`-integrable density `ρ`, $\mathcal{F}(M^k, \rho) = \int_{M^k} \rho \mathbf{r}\,
\mathrm{d}V_k$. -/
theorem eval_eq_manifoldMassVec (F : ManifoldMassCenterSystem G n k)
    (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ)
    (hM : MeasurableSet M) (hbdd : IsBounded M)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k]) :
    F.eval M ρ hM hbdd hρ hint = manifoldMassVec G k M ρ hρ := by
  classical
  apply MaterialVec.ext
  rw [vec_manifoldMassVec]
  obtain ⟨K, hK_pos, hK⟩ := exists_pos_norm_val_lt_of_isBounded hbdd
  set mM : ℝ := manifoldTotalMass G k M ρ
  have hmM_nonneg : 0 ≤ mM := manifoldTotalMass_nonneg hρ
  set C : ℝ := (K + 2) * mM + 1
  have hC_pos : 0 < C := by positivity
  suffices hbound : ∀ ε : ℝ, 0 < ε →
      ‖(F.eval M ρ hM hbdd hρ hint).vec - manifoldIntegralVec G k M ρ‖ < ε * C by
    by_contra hne
    have hpos : 0 < ‖(F.eval M ρ hM hbdd hρ hint).vec - manifoldIntegralVec G k M ρ‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    set ε₀ : ℝ := ‖(F.eval M ρ hM hbdd hρ hint).vec - manifoldIntegralVec G k M ρ‖ / (2 * C)
    have h := hbound ε₀ (div_pos hpos (by positivity))
    have hmul : ε₀ * C = ‖(F.eval M ρ hM hbdd hρ hint).vec - manifoldIntegralVec G k M ρ‖ / 2 := by
      dsimp [ε₀]; field_simp [hC_pos.ne']
    linarith
  intro ε hε
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hpoint : ∀ q : closure M, ∃ δ > 0,
      δ < ε' ∧ 2 * δ ≤ ε' / (mM + 1) ∧
      IsModelConvex (ambientClosedBall q.1 δ) ∧
      (∀ {L : Set (ModelSpace G n)} (hL : MeasurableSet L)
        (hL_sub : L ⊆ M ∩ ambientClosedBall q.1 δ),
        (manifoldTotalMass G k L ρ = 0 →
          (F.eval L ρ hL (hbdd.subset (hL_sub.trans inter_subset_left))
            (fun x hx ↦ hρ x (hL_sub hx).1)
            (hint.mono_set (hL_sub.trans inter_subset_left))).mass = 0) ∧
        (0 < manifoldTotalMass G k L ρ →
          |(F.eval L ρ hL (hbdd.subset (hL_sub.trans inter_subset_left))
            (fun x hx ↦ hρ x (hL_sub hx).1)
            (hint.mono_set (hL_sub.trans inter_subset_left))).mass /
              manifoldTotalMass G k L ρ - 1| < ε')) := by
    intro q
    obtain ⟨δ₁, hδ₁_pos, hδ₁_small⟩ := F.small_object ρ hM hbdd hρ hint hε'_pos q.2
    obtain ⟨δ₂, hδ₂_pos, hδ₂_conv⟩ := exists_pos_isModelConvex_ambientClosedBall q.1
    set δ : ℝ := min (min δ₁ δ₂) (min (ε' / 2) (ε' / (2 * (mM + 1))))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos)
      (lt_min (half_pos hε'_pos) (div_pos hε'_pos (by positivity)))
    have hδ_le₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_lt_ε' : δ < ε' :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε'_pos)
    have h2δ : 2 * δ ≤ ε' / (mM + 1) := by
      have hle : δ ≤ ε' / (2 * (mM + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      calc 2 * δ ≤ 2 * (ε' / (2 * (mM + 1))) := mul_le_mul_of_nonneg_left hle zero_le_two
        _ = ε' / (mM + 1) := by
            have hm1 : (mM + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hm1]
    refine ⟨δ, hδ_pos, hδ_lt_ε', h2δ, (hδ₂_conv δ hδ_pos hδ_le₂).1, fun {L} hL hL_sub ↦ ?_⟩
    exact hδ₁_small hL
      (hL_sub.trans (inter_subset_inter_right M (ambientClosedBall_mono q.1 hδ_le₁)))
  choose δ hδ_pos hδ_lt_ε' h2δ_le hδ_conv hδ_small using hpoint
  have hcov_cl : closure M ⊆ ⋃ q : closure M, ambientOpenBall q.1 (δ q) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, self_mem_ambientOpenBall x (hδ_pos ⟨x, hx⟩)⟩
  obtain ⟨t, ht_cov⟩ := hbdd.isCompact_closure.elim_finite_subcover
    (fun q : closure M ↦ ambientOpenBall q.1 (δ q)) (fun q ↦ isOpen_ambientOpenBall q.1 (δ q))
    hcov_cl
  let eqv : Fin t.card ≃ ↥t := t.equivFin.symm
  have hcov_M : M ⊆ ⋃ j : Fin t.card, ambientOpenBall (eqv j).1.1 (δ (eqv j).1) := fun x hxM ↦ by
    rcases mem_iUnion₂.mp (ht_cov (subset_closure hxM)) with ⟨q, hqt, hxq⟩
    exact mem_iUnion.mpr ⟨eqv.symm ⟨q, hqt⟩, by simpa using hxq⟩
  obtain ⟨active, atom, hatom_meas, hatom_ne, hatom_disj, hatom_union, hatom_ball⟩ :=
    exists_fin_partition_of_open_cover hM
      (fun j : Fin t.card ↦ ambientOpenBall (eqv j).1.1 (δ (eqv j).1))
      (fun j ↦ isOpen_ambientOpenBall (eqv j).1.1 (δ (eqv j).1)) hcov_M
  have hatom_sub_M : ∀ S ∈ active, atom S ⊆ M := fun S hS x hx ↦
    hatom_union ▸ mem_biUnion hS hx
  have hatom_bdd : ∀ S ∈ active, IsBounded (atom S) := fun S hS ↦
    hbdd.subset (hatom_sub_M S hS)
  have hatom_int : ∀ S ∈ active, IntegrableOn ρ (atom S) μHE[k] := fun S hS ↦
    hint.mono_set (hatom_sub_M S hS)
  have hatom_int_vec : ∀ S ∈ active, IntegrableOn (fun x ↦ ρ x • x.val) (atom S) μHE[k] :=
    fun S hS ↦ integrableOn_smul_val_of_isBounded (hatom_bdd S hS) (hatom_int S hS)
  let rPt : ∀ S ∈ active, ModelSpace G n := fun S hS ↦ (hatom_ne S hS).some
  have hrPt_mem : ∀ (S) (hS : S ∈ active), rPt S hS ∈ atom S :=
    fun S hS ↦ (hatom_ne S hS).some_mem
  let gVec : ∀ S ∈ active, MaterialVec G n := fun S hS ↦
    F.eval (atom S) ρ (hatom_meas S hS) (hatom_bdd S hS)
      (fun x hx ↦ hρ x (hatom_sub_M S hS hx)) (hatom_int S hS)
  have hF_sum : (F.eval M ρ hM hbdd hρ hint).vec =
      ∑ S ∈ active.attach, (gVec S.1 S.2).vec := by
    have heval_eq : F.eval M ρ hM hbdd hρ hint =
        F.eval (⋃ S ∈ active, atom S) ρ
          (Finset.measurableSet_biUnion active hatom_meas)
          ((isBounded_biUnion_finset active).mpr hatom_bdd)
          (fun x hx ↦ hρ x (hatom_union ▸ hx))
          (integrableOn_biUnion_finset active hatom_int) := by
      congr 1
      exact hatom_union.symm
    rw [heval_eq, F.eval_biUnion_finset active ρ hatom_meas hatom_bdd hatom_disj _ hatom_int,
      MaterialVec.vec_sum]
  have hmM_sum : ∑ S ∈ active.attach, manifoldTotalMass G k (atom S.1) ρ = mM := by
    rw [Finset.sum_attach active (fun S ↦ manifoldTotalMass G k (atom S) ρ),
      ← manifoldTotalMass_biUnion_finset active hatom_meas hatom_disj hatom_int, hatom_union]
  have hint_sum : ∑ S ∈ active.attach, manifoldIntegralVec G k (atom S.1) ρ =
      manifoldIntegralVec G k M ρ := by
    rw [Finset.sum_attach active (fun S ↦ manifoldIntegralVec G k (atom S) ρ),
      ← manifoldIntegralVec_biUnion_finset active hatom_meas hatom_disj hatom_int_vec,
      hatom_union]
  have hriem_piece : ∀ S : {S // S ∈ active},
      ‖manifoldTotalMass G k (atom S.1) ρ • (rPt S.1 S.2).val -
          manifoldIntegralVec G k (atom S.1) ρ‖ ≤
        (ε' / (mM + 1)) * manifoldTotalMass G k (atom S.1) ρ := by
    intro S
    obtain ⟨j, _, hj_sub⟩ := hatom_ball S.1 S.2
    have hclosed : atom S.1 ⊆ ambientClosedBall (eqv j).1.1 (δ (eqv j).1) := fun x hx ↦
      ambientOpenBall_subset_ambientClosedBall (eqv j).1.1 (δ (eqv j).1) (hj_sub hx).2
    have hr_closed : rPt S.1 S.2 ∈ ambientClosedBall (eqv j).1.1 (δ (eqv j).1) :=
      hclosed (hrPt_mem S.1 S.2)
    have hsub_r : atom S.1 ⊆ ambientClosedBall (rPt S.1 S.2) (2 * δ (eqv j).1) := fun x hx ↦
      mem_ambientClosedBall.mpr
        (norm_sub_le_two_mul_of_mem_ambientClosedBall (hclosed hx) hr_closed)
    rw [norm_sub_rev]
    exact (norm_manifoldIntegralVec_sub_totalMass_smul_le
      (hatom_bdd S.1 S.2) (fun x hx ↦ hρ x (hatom_sub_M S.1 S.2 hx))
      (hatom_int S.1 S.2) hsub_r).trans
      (mul_le_mul_of_nonneg_right (h2δ_le (eqv j).1)
        (manifoldTotalMass_nonneg fun x hx ↦ hρ x (hatom_sub_M S.1 S.2 hx)))
  have hriem_bound :
      ‖(∑ S ∈ active.attach, manifoldTotalMass G k (atom S.1) ρ • (rPt S.1 S.2).val) -
          manifoldIntegralVec G k M ρ‖ < ε' := by
    rw [← hint_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ S ∈ active.attach,
            (manifoldTotalMass G k (atom S.1) ρ • (rPt S.1 S.2).val -
              manifoldIntegralVec G k (atom S.1) ρ)‖
        ≤ ∑ S ∈ active.attach,
            ‖manifoldTotalMass G k (atom S.1) ρ • (rPt S.1 S.2).val -
              manifoldIntegralVec G k (atom S.1) ρ‖ := norm_sum_le _ _
      _ ≤ ∑ S ∈ active.attach, (ε' / (mM + 1)) * manifoldTotalMass G k (atom S.1) ρ :=
          Finset.sum_le_sum fun S _ ↦ hriem_piece S
      _ = (ε' / (mM + 1)) * mM := by rw [← Finset.mul_sum, hmM_sum]
      _ < ε' := by
          have hm1 : 0 < mM + 1 := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ hm1]
          linarith
  have hg_piece : ∀ S : {S // S ∈ active},
      ‖(gVec S.1 S.2).vec - manifoldTotalMass G k (atom S.1) ρ • (rPt S.1 S.2).val‖ ≤
        ε' * (K + 2) * manifoldTotalMass G k (atom S.1) ρ := by
    intro S
    obtain ⟨j, _, hj_sub⟩ := hatom_ball S.1 S.2
    have hsub_cl : atom S.1 ⊆ M ∩ ambientClosedBall (eqv j).1.1 (δ (eqv j).1) := fun x hx ↦
      ⟨(hj_sub hx).1,
        ambientOpenBall_subset_ambientClosedBall (eqv j).1.1 (δ (eqv j).1) (hj_sub hx).2⟩
    have hsm := hδ_small (eqv j).1 (hatom_meas S.1 S.2) hsub_cl
    set mS := manifoldTotalMass G k (atom S.1) ρ
    have hmS_nonneg : 0 ≤ mS :=
      manifoldTotalMass_nonneg fun x hx ↦ hρ x (hatom_sub_M S.1 S.2 hx)
    rcases eq_or_lt_of_le hmS_nonneg with hmS0 | hmS_pos
    · have hg0_mass : (gVec S.1 S.2).mass = 0 := hsm.1 hmS0.symm
      have hg0 : gVec S.1 S.2 = 0 := (MaterialVec.mass_eq_zero_iff _).mp hg0_mass
      simp [hg0, ← hmS0]
    · have hratio : |(gVec S.1 S.2).mass / mS - 1| < ε' := hsm.2 hmS_pos
      have hg_pos : 0 < (gVec S.1 S.2).mass := by
        have hgt : -(1 / 2 : ℝ) < (gVec S.1 S.2).mass / mS - 1 :=
          lt_of_le_of_lt (neg_le_neg hε'_le_half) (abs_lt.mp hratio).1
        have hdiv_pos : (0 : ℝ) < (gVec S.1 S.2).mass / mS := by linarith
        exact (div_pos_iff_of_pos_right hmS_pos).mp hdiv_pos
      have hg_ne : gVec S.1 S.2 ≠ 0 := (gVec S.1 S.2).mass_pos_iff.mp hg_pos
      have hmass_diff : |(gVec S.1 S.2).mass - mS| ≤ ε' * mS := by
        have heq : (gVec S.1 S.2).mass - mS = ((gVec S.1 S.2).mass / mS - 1) * mS := by
          field_simp [hmS_pos.ne']
        rw [heq, abs_mul, abs_of_pos hmS_pos]
        exact mul_le_mul_of_nonneg_right hratio.le hmS_pos.le
      set qPt : ModelSpace G n := (gVec S.1 S.2).toModelSpace hg_ne
      have hq_hull : qPt ∈ geodesicConvexHull (atom S.1) :=
        F.convex_hull ρ (hatom_meas S.1 S.2) (hatom_bdd S.1 S.2)
          (fun x hx ↦ hρ x (hatom_sub_M S.1 S.2 hx)) (hatom_int S.1 S.2) hg_ne
      have hq_M : qPt ∈ geodesicConvexHull M :=
        geodesicConvexHull_mono (hatom_sub_M S.1 S.2) hq_hull
      have hq_norm : ‖(gVec S.1 S.2).pointVec‖ ≤ K := by
        rw [← MaterialVec.val_toModelSpace hg_ne]
        exact (hK qPt hq_M).le
      have hq_ball : qPt ∈ ambientClosedBall (eqv j).1.1 (δ (eqv j).1) :=
        geodesicConvexHull_min (fun x hx ↦ (hsub_cl hx).2) (hδ_conv (eqv j).1) hq_hull
      have hr_ball : rPt S.1 S.2 ∈ ambientClosedBall (eqv j).1.1 (δ (eqv j).1) :=
        (hsub_cl (hrPt_mem S.1 S.2)).2
      have hqr_dist : ‖(gVec S.1 S.2).pointVec - (rPt S.1 S.2).val‖ ≤ 2 * ε' := by
        rw [← MaterialVec.val_toModelSpace hg_ne]
        exact (norm_sub_le_two_mul_of_mem_ambientClosedBall hq_ball hr_ball).trans
          (by linarith [hδ_lt_ε' (eqv j).1])
      have hvec_split :
          (gVec S.1 S.2).vec - mS • (rPt S.1 S.2).val =
            ((gVec S.1 S.2).mass - mS) • (gVec S.1 S.2).pointVec +
              mS • ((gVec S.1 S.2).pointVec - (rPt S.1 S.2).val) := by
        rw [(gVec S.1 S.2).vec_eq_mass_smul_pointVec]
        module
      calc ‖(gVec S.1 S.2).vec - mS • (rPt S.1 S.2).val‖
          = ‖((gVec S.1 S.2).mass - mS) • (gVec S.1 S.2).pointVec +
              mS • ((gVec S.1 S.2).pointVec - (rPt S.1 S.2).val)‖ := by rw [hvec_split]
        _ ≤ ‖((gVec S.1 S.2).mass - mS) • (gVec S.1 S.2).pointVec‖ +
              ‖mS • ((gVec S.1 S.2).pointVec - (rPt S.1 S.2).val)‖ := norm_add_le _ _
        _ = |(gVec S.1 S.2).mass - mS| * ‖(gVec S.1 S.2).pointVec‖ +
              mS * ‖(gVec S.1 S.2).pointVec - (rPt S.1 S.2).val‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hmS_pos.le]
        _ ≤ (ε' * mS) * K + mS * (2 * ε') :=
            add_le_add (mul_le_mul hmass_diff hq_norm (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left hqr_dist hmS_pos.le)
        _ = ε' * (K + 2) * mS := by ring
  rw [hF_sum]
  calc ‖(∑ S ∈ active.attach, (gVec S.1 S.2).vec) - manifoldIntegralVec G k M ρ‖
      = ‖((∑ S ∈ active.attach, (gVec S.1 S.2).vec) -
            ∑ S ∈ active.attach, manifoldTotalMass G k (atom S.1) ρ • (rPt S.1 S.2).val) +
          ((∑ S ∈ active.attach, manifoldTotalMass G k (atom S.1) ρ • (rPt S.1 S.2).val) -
            manifoldIntegralVec G k M ρ)‖ := by congr 1; abel
    _ ≤ ‖(∑ S ∈ active.attach, (gVec S.1 S.2).vec) -
            ∑ S ∈ active.attach, manifoldTotalMass G k (atom S.1) ρ • (rPt S.1 S.2).val‖ +
          ‖(∑ S ∈ active.attach, manifoldTotalMass G k (atom S.1) ρ • (rPt S.1 S.2).val) -
            manifoldIntegralVec G k M ρ‖ := norm_add_le _ _
    _ ≤ (∑ S ∈ active.attach,
            ‖(gVec S.1 S.2).vec - manifoldTotalMass G k (atom S.1) ρ • (rPt S.1 S.2).val‖) +
          ‖(∑ S ∈ active.attach, manifoldTotalMass G k (atom S.1) ρ • (rPt S.1 S.2).val) -
            manifoldIntegralVec G k M ρ‖ := by
        rw [← Finset.sum_sub_distrib]
        exact add_le_add_left (norm_sum_le _ _) _
    _ < (∑ S ∈ active.attach, ε' * (K + 2) * manifoldTotalMass G k (atom S.1) ρ) + ε' :=
        add_lt_add_of_le_of_lt (Finset.sum_le_sum fun S _ ↦ hg_piece S) hriem_bound
    _ = ε' * C := by rw [← Finset.mul_sum, hmM_sum]; dsimp [C]; ring
    _ ≤ ε * C := mul_le_mul_of_nonneg_right hε'_le_ε hC_pos.le

/-- Ambient integral form of the uniqueness theorem: for every `F : ManifoldMassCenterSystem G n k`,
`(F.eval M ρ hM hbdd hρ hint).vec = ∫ x in M, ρ x • x.val ∂μHE[k]`. -/
theorem vec_eval_eq_setIntegral (F : ManifoldMassCenterSystem G n k)
    (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ)
    (hM : MeasurableSet M) (hbdd : IsBounded M)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k]) :
    (F.eval M ρ hM hbdd hρ hint).vec = ∫ x in M, ρ x • x.val ∂μHE[k] := by
  rw [F.eval_eq_manifoldMassVec, vec_manifoldMassVec, manifoldIntegralVec_def]

/-- Centered mass of every `ManifoldMassCenterSystem` equals `manifoldCenteredMass`. -/
theorem centeredMass_eq_manifoldCenteredMass (F : ManifoldMassCenterSystem G n k)
    (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ)
    (hM : MeasurableSet M) (hbdd : IsBounded M)
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hint : IntegrableOn ρ M μHE[k]) :
    F.centeredMass M ρ hM hbdd hρ hint = manifoldCenteredMass G k M ρ hρ := by
  rw [centeredMass_def, F.eval_eq_manifoldMassVec, ← manifoldCenteredMass_def]

/-- Every `ManifoldMassCenterSystem` equals `integralManifoldMassCenterSystem`. -/
theorem eq_integralManifoldMassCenterSystem (F : ManifoldMassCenterSystem G n k) :
    F = integralManifoldMassCenterSystem G n k := by
  ext M ρ hM hbdd hρ hint
  rw [F.eval_eq_manifoldMassVec, integralManifoldMassCenterSystem_eval]

/-- Derived isometry covariance of every `ManifoldMassCenterSystem`: without assuming isometry
invariance among the submanifold axioms, every `F : ManifoldMassCenterSystem G n k` satisfies
$\mathcal{F}(g(M), \sigma) = g(\mathcal{F}(M, \sigma \circ g))$. -/
theorem eval_image_isometryEquiv (F : ManifoldMassCenterSystem G n k)
    (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    (M : Set (ModelSpace G n)) (σ : ModelSpace G n → ℝ)
    (hM : MeasurableSet M) (hbdd : IsBounded M)
    (hσ : ∀ y ∈ g '' M, 0 ≤ σ y) (hint : IntegrableOn σ (g '' M) μHE[k])
    (hMg : MeasurableSet (g '' M) :=
      g.isometry.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hM)
    (hbdd_g : IsBounded (g '' M) := by
      rcases Metric.isBounded_iff.mp hbdd with ⟨C, hC⟩
      refine Metric.isBounded_iff.mpr ⟨C, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [g.dist_eq]; exact hC hx hy) :
    F.eval (g '' M) σ hMg hbdd_g hσ hint =
      MaterialVec.mapIsometry g (F.eval M (fun x ↦ σ (g x)) hM hbdd
        (fun x hx ↦ hσ (g x) (mem_image_of_mem g hx))
        ((integrableOn_image_isometryEquiv_iff g M σ).mp hint)) := by
  rw [F.eval_eq_manifoldMassVec, F.eval_eq_manifoldMassVec, manifoldMassVec_image_isometryEquiv]

end ManifoldMassCenterSystem

/-- `ManifoldMassCenterSystem G n k` has a unique element, namely
`integralManifoldMassCenterSystem G n k`. -/
@[instance_reducible]
def uniqueManifoldMassCenterSystem (G : GeometryKind) (n k : ℕ) :
    Unique (ManifoldMassCenterSystem G n k) where
  default := integralManifoldMassCenterSystem G n k
  uniq F := F.eq_integralManifoldMassCenterSystem

/-- Any two submanifold mass center systems on `ModelSpace G n` are equal. -/
theorem subsingleton_manifoldMassCenterSystem (G : GeometryKind) (n k : ℕ) :
    Subsingleton (ManifoldMassCenterSystem G n k) :=
  (uniqueManifoldMassCenterSystem G n k).instSubsingleton

end Papers.arxiv_2412_03080
