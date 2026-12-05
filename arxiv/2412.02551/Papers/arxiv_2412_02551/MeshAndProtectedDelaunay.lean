module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Williams, Mathijs Wintraecken,
   "Quasi-optimal interpolation of gradients and vector-fields on protected Delaunay meshes in
   $\mathbb{R}^d$", arXiv:2412.02551, https://arxiv.org/abs/2412.02551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SimplexMetric
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Simplicial Pseudo-Manifold Meshes, Mesh Constants, and Protected Delaunay Thickness

This module formalizes under standard Lean axioms the simplicial mesh geometry, mesh
constants $C_1, C_2$, and protected and standard Delaunay triangulations in $\mathbb{R}^d$:

1. **Point nets and pseudo-manifold simplicial meshes**: $(\varepsilon, \overline{\eta})$-nets
   (`IsEpsEtaNet`, `normalizedSeparation`), simplex vertex and facet finsets (`simplexVertexSet`,
   `simplexFacetVertexSet`), dual facet-adjacency graphs (`meshDualGraph`), and conforming
   pseudo-manifold triangulations (`IsPseudoManifoldMesh`), together with domain convexity,
   compactness, measurability, almost-everywhere cell disjointness, set-integral decomposition, and
   hypervolume additivity.
2. **Componentwise absolute values, edges, altitudes, thickness, and mesh constants**:
   `vecAbs`, `simplexEdge`, `card_edgeIndexPairs`, `simplexDiam`, `oppositeFacetAffineSpan`,
   `vertexFacetDist` (identified with `FiniteElement.simplexAltitude`), `minVertexFacetDist`,
   `simplexThickness`, the sliver-detecting constant `sliverConst` ($C_1$), and the maximum
   normalized edge-length constant `coarseConst` ($C_2$).
3. **Protected and standard Delaunay meshes**: `IsProtectedFace`, `IsProtectedDelaunaySimplex`,
   `IsProtectedDelaunayMesh`, `IsStandardDelaunayMesh`, and unconditional proofs under standard
   Lean axioms of the Boissonnat–Chazal–Yvinec quadratic protection-to-thickness bound
   `simplexThickness_ge_of_isProtectedDelaunaySimplex` and
   `sliverConst_ge_of_isProtectedDelaunayMesh`.

## Main declarations

* `Papers.«arxiv-2412.02551».IsEpsEtaNet`, `Papers.«arxiv-2412.02551».normalizedSeparation`,
  `Papers.«arxiv-2412.02551».simplexVertexSet`, `Papers.«arxiv-2412.02551».simplexFacetVertexSet`,
  `Papers.«arxiv-2412.02551».meshDualGraph`, `Papers.«arxiv-2412.02551».IsPseudoManifoldMesh`,
  `Papers.«arxiv-2412.02551».IsPseudoManifoldMesh.volume_domain_eq_sum`,
  `Papers.«arxiv-2412.02551».IsPseudoManifoldMesh.setIntegral_domain_eq_sum`.
* `Papers.«arxiv-2412.02551».vecAbs`, `Papers.«arxiv-2412.02551».simplexEdge`,
  `Papers.«arxiv-2412.02551».card_edgeIndexPairs`, `Papers.«arxiv-2412.02551».simplexDiam`,
  `Papers.«arxiv-2412.02551».oppositeFacetAffineSpan`, `Papers.«arxiv-2412.02551».vertexFacetDist`,
  `Papers.«arxiv-2412.02551».vertexFacetDist_eq_simplexAltitude`,
  `Papers.«arxiv-2412.02551».minVertexFacetDist`, `Papers.«arxiv-2412.02551».simplexThickness`,
  `Papers.«arxiv-2412.02551».sliverConst`,
  `Papers.«arxiv-2412.02551».sliverConst_eq_sqrt_mul_min_thickness`,
  `Papers.«arxiv-2412.02551».coarseConst`.
* `Papers.«arxiv-2412.02551».IsProtectedFace`,
  `Papers.«arxiv-2412.02551».IsProtectedDelaunaySimplex`,
  `Papers.«arxiv-2412.02551».IsProtectedDelaunayMesh`,
  `Papers.«arxiv-2412.02551».IsStandardDelaunayMesh`,
  `Papers.«arxiv-2412.02551».simplexThickness_ge_of_isProtectedDelaunaySimplex`,
  `Papers.«arxiv-2412.02551».sliverConst_ge_of_isProtectedDelaunayMesh`.

## Source correspondence

* `lipics-v2021-sample-article.tex` (`arXiv:2412.02551v1`):
  * Section `\label{theory_section}`, Subsection 3.1: `\label{density_condition}`,
    `\label{separation_condition}`, pseudo-manifold mesh hypervolume additivity, componentwise
    $\mathrm{abs}$, and simplex edge vectors (`card_edgeIndexPairs`, `vecAbs`, `simplexEdge`).
  * Subsection `\label{isotropic_theory_section}`: `\label{sliver_constant}` (`sliverConst`),
    `\label{coarse_constant}` (`coarseConst`), `\label{sliver_constant_remark}` and
    `\label{sliver_constant_bound}` (`sliverConst_eq_sqrt_mul_min_thickness`),
    `\label{protected_delaunay_remark}` and `\label{thickness_bound}`
    (`simplexThickness_ge_of_isProtectedDelaunaySimplex`,
    `sliverConst_ge_of_isProtectedDelaunayMesh`).
-/

@[expose] public section

namespace Papers.arxiv_2412_02551

open Filter Function MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Point Nets and Pseudo-Manifold Simplicial Meshes -/

/-- An $(\varepsilon, \overline{\eta})$-net $S \subseteq \Omega$ in $\mathbb{R}^d$ with covering
radius $\varepsilon > 0$ and pairwise point separation $\eta > 0$. -/
structure IsEpsEtaNet {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε η : ℝ) : Prop where
  /-- Positive covering radius $\varepsilon > 0$. -/
  eps_pos : 0 < ε
  /-- Positive separation distance $\eta > 0$. -/
  eta_pos : 0 < η
  /-- Every point of $S$ lies in $\Omega$. -/
  subset_domain : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω
  /-- Covering condition: every $x \in \Omega$ lies within distance $\varepsilon$ of some
  $p \in S$. -/
  density : ∀ x ∈ Ω, ∃ p ∈ S, dist x p ≤ ε
  /-- Separation condition: distinct points of $S$ are at distance at least $\eta$. -/
  separation : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → η ≤ dist p q

/-- Normalized point-set separation ratio $\overline{\eta} = \eta / \varepsilon$. -/
noncomputable def normalizedSeparation (ε η : ℝ) : ℝ := η / ε

/-- Definitional unfolding of `normalizedSeparation`. -/
theorem normalizedSeparation_def (ε η : ℝ) : normalizedSeparation ε η = η / ε := rfl

/-- For any $(\varepsilon, \overline{\eta})$-net, $\overline{\eta} > 0$. -/
theorem IsEpsEtaNet.normalizedSeparation_pos {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε η : ℝ} (h : IsEpsEtaNet S Ω ε η) :
    0 < normalizedSeparation ε η := div_pos h.eta_pos h.eps_pos

/-- Finite vertex set $\{p_{K,0}, \dots, p_{K,d}\}$ of a $d$-simplex $K$ in $\mathbb{R}^d$. -/
noncomputable def simplexVertexSet {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : Finset (EuclideanSpace ℝ (Fin d)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  Finset.univ.image K.points

/-- Membership characterization for `simplexVertexSet`. -/
@[simp, grind =]
theorem mem_simplexVertexSet_iff {d : ℕ} {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ simplexVertexSet K ↔ ∃ i : Fin (d + 1), K.points i = v := by
  classical
  rw [simplexVertexSet]
  simp

/-- Every vertex $K.\mathrm{points}\,i$ belongs to `simplexVertexSet K`. -/
theorem point_mem_simplexVertexSet {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    K.points i ∈ simplexVertexSet K := mem_simplexVertexSet_iff.mpr ⟨i, rfl⟩

/-- Coercing `simplexVertexSet K` to `Set` recovers `Set.range K.points`. -/
@[simp] theorem coe_simplexVertexSet {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexVertexSet K : Set (EuclideanSpace ℝ (Fin d))) = Set.range K.points := by
  ext v; simp

/-- Every $d$-simplex in $\mathbb{R}^d$ has exactly $d + 1$ vertices. -/
@[simp] theorem card_simplexVertexSet {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexVertexSet K).card = d + 1 := by
  rw [simplexVertexSet]
  exact (@Finset.card_image_of_injective _ _ K.points (Classical.decEq _) Finset.univ
    K.independent.injective).trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- Finite vertex set of the $(d - 1)$-facet $\mathcal{F}_{K,s}$ opposite vertex $s$ of $K$. -/
noncomputable def simplexFacetVertexSet {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (s : Fin (d + 1)) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  (Finset.univ.erase s).image K.points

/-- Membership characterization for `simplexFacetVertexSet`. -/
@[simp, grind =]
theorem mem_simplexFacetVertexSet_iff {d : ℕ}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {s : Fin (d + 1)}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ simplexFacetVertexSet K s ↔ ∃ i : Fin (d + 1), i ≠ s ∧ K.points i = v := by
  classical
  rw [simplexFacetVertexSet]
  simp

/-- Every facet vertex set of $K$ is contained in `simplexVertexSet K`. -/
theorem simplexFacetVertexSet_subset {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (s : Fin (d + 1)) : simplexFacetVertexSet K s ⊆ simplexVertexSet K := fun _ hv ↦ by
  obtain ⟨i, -, rfl⟩ := mem_simplexFacetVertexSet_iff.mp hv
  exact point_mem_simplexVertexSet K i

/-- Vertex $K.\mathrm{points}\,s$ does not belong to its opposite facet vertex set. -/
theorem point_notMem_simplexFacetVertexSet {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (s : Fin (d + 1)) :
    K.points s ∉ simplexFacetVertexSet K s := by
  rintro hv
  obtain ⟨i, his, heq⟩ := mem_simplexFacetVertexSet_iff.mp hv
  exact his (K.independent.injective heq)

/-- Dual facet-adjacency graph on a finite set $T$ of $d$-simplices: distinct simplices $K_1, K_2$
are adjacent if and only if they share a $(d - 1)$-facet vertex set. -/
def meshDualGraph {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : SimpleGraph T where
  Adj K₁ K₂ := K₁ ≠ K₂ ∧
    ∃ s₁ s₂ : Fin (d + 1), simplexFacetVertexSet K₁.1 s₁ = simplexFacetVertexSet K₂.1 s₂
  symm := ⟨fun _ _ ⟨hne, s₁, s₂, h⟩ ↦ ⟨hne.symm, s₂, s₁, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `meshDualGraph`. -/
@[simp, grind =]
theorem meshDualGraph_adj_iff {d : ℕ}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {K₁ K₂ : T} :
    (meshDualGraph T).Adj K₁ K₂ ↔ K₁ ≠ K₂ ∧
      ∃ s₁ s₂ : Fin (d + 1), simplexFacetVertexSet K₁.1 s₁ = simplexFacetVertexSet K₂.1 s₂ :=
  Iff.rfl

/-- Conforming pseudo-manifold simplicial triangulation $T$ of $\Omega = \mathrm{conv}(S)$ in
$\mathbb{R}^d$ with vertex set $S$. -/
structure IsPseudoManifoldMesh {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : Prop where
  /-- The triangulation $T$ contains at least one $d$-simplex. -/
  nonempty : T.Nonempty
  /-- The domain $\Omega$ is the convex hull of the vertex set $S$. -/
  domain_eq_conv : Ω = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  /-- The union of all simplex vertex sets equals $S$. -/
  vertices_eq :
    (let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
     T.biUnion simplexVertexSet) = S
  /-- The closed simplices in $T$ cover $\Omega$. -/
  cover : (⋃ K ∈ T, K.closedInterior) = Ω
  /-- Distinct simplices in $T$ have disjoint topological interiors. -/
  pairwiseDisjoint_interior :
    (T : Set (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)).PairwiseDisjoint
      (fun K ↦ interior K.closedInterior)
  /-- Conforming intersection property: the intersection of any two simplices in $T$ is the
  convex hull of their shared vertices. -/
  conforming : ∀ K₁ ∈ T, ∀ K₂ ∈ T,
    K₁.closedInterior ∩ K₂.closedInterior =
      convexHull ℝ
        ((let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
          (simplexVertexSet K₁ ∩ simplexVertexSet K₂ : Finset (EuclideanSpace ℝ (Fin d)))) :
          Set (EuclideanSpace ℝ (Fin d)))
  /-- Pseudo-manifold facet incidence: every $(d - 1)$-facet belongs to $1$ or $2$ simplices. -/
  facet_incidence : ∀ K ∈ T, ∀ s : Fin (d + 1),
    (let _ := Classical.decPred (fun K' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d ↦
       simplexFacetVertexSet K s ⊆ simplexVertexSet K')
     (T.filter (fun K' ↦ simplexFacetVertexSet K s ⊆ simplexVertexSet K')).card) = 1 ∨
    (let _ := Classical.decPred (fun K' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d ↦
       simplexFacetVertexSet K s ⊆ simplexVertexSet K')
     (T.filter (fun K' ↦ simplexFacetVertexSet K s ⊆ simplexVertexSet K')).card) = 2
  /-- Dual $d$-connectivity: the facet-adjacency graph of $T$ is connected. -/
  dualConnected : (meshDualGraph T).Connected

private lemma setIntegral_biUnion_finset_ae {ι X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} (t : Finset ι) {s : ι → Set X}
    (hs : ∀ i ∈ t, MeasurableSet (s i)) (hd : Set.Pairwise (↑t) (AEDisjoint μ on s))
    {f : X → F} (hf : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    ∫ x in ⋃ i ∈ t, s i, f x ∂μ = ∑ i ∈ t, ∫ x in s i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hs hd hf ⊢
    have hdisj : AEDisjoint μ (s a) (⋃ i ∈ t, s i) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
        (hd.2 i hi fun h ↦ hat (h ▸ hi)).1
    rw [setIntegral_union₀ hdisj (Finset.measurableSet_biUnion t hs.2).nullMeasurableSet hf.1
      (integrableOn_finset_iUnion.mpr hf.2), Finset.sum_insert hat, ih hs.2 hd.1 hf.2]

namespace IsPseudoManifoldMesh

variable {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}

/-- The domain $\Omega$ of a pseudo-manifold mesh is convex. -/
theorem convex_domain (h : IsPseudoManifoldMesh S Ω T) : Convex ℝ Ω :=
  h.domain_eq_conv ▸ convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))

/-- The domain $\Omega$ of a pseudo-manifold mesh is compact. -/
theorem isCompact_domain (h : IsPseudoManifoldMesh S Ω T) : IsCompact Ω :=
  h.domain_eq_conv ▸ S.finite_toSet.isCompact_convexHull ℝ

/-- The domain $\Omega$ of a pseudo-manifold mesh is closed. -/
theorem isClosed_domain (h : IsPseudoManifoldMesh S Ω T) : IsClosed Ω :=
  h.isCompact_domain.isClosed

/-- The domain $\Omega$ of a pseudo-manifold mesh is bounded. -/
theorem isBounded_domain (h : IsPseudoManifoldMesh S Ω T) : Bornology.IsBounded Ω :=
  h.isCompact_domain.isBounded

/-- The domain $\Omega$ of a pseudo-manifold mesh is Borel measurable. -/
theorem measurableSet_domain (h : IsPseudoManifoldMesh S Ω T) : MeasurableSet Ω :=
  h.isClosed_domain.measurableSet

/-- Every simplex $K \in T$ has `K.closedInterior ⊆ Ω`. -/
theorem closedInterior_subset_domain (h : IsPseudoManifoldMesh S Ω T)
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K ∈ T) : K.closedInterior ⊆ Ω :=
  h.cover ▸ subset_biUnion_of_mem hK

/-- Every simplex $K \in T$ has vertex set contained in $S$. -/
theorem simplexVertexSet_subset (h : IsPseudoManifoldMesh S Ω T) :
    ∀ K ∈ T, simplexVertexSet K ⊆ S := by
  intro K hK v hv; classical
  have hbi : v ∈ T.biUnion simplexVertexSet := Finset.mem_biUnion.mpr ⟨K, hK, hv⟩
  have heq : T.biUnion simplexVertexSet = S := by convert h.vertices_eq
  exact heq ▸ hbi

/-- For $d \ge 1$, distinct simplices in a pseudo-manifold mesh are `volume`-a.e. disjoint. -/
theorem aeDisjoint_closedInterior [NeZero d] (h : IsPseudoManifoldMesh S Ω T) :
    Set.Pairwise (T : Set (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
      (AEDisjoint volume on fun K ↦ K.closedInterior) := by
  intro K₁ h₁ K₂ h₂ hne
  refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) (measure_union_null
    (FiniteElement.volume_frontier_closedInterior_eq_zero K₁)
    (FiniteElement.volume_frontier_closedInterior_eq_zero K₂))
  by_cases hi₁ : x ∈ interior K₁.closedInterior
  · exact Or.inr ((FiniteElement.isClosed_closedInterior K₂).frontier_eq ▸
      ⟨hx₂, Set.disjoint_left.mp (h.pairwiseDisjoint_interior h₁ h₂ hne) hi₁⟩)
  · exact Or.inl ((FiniteElement.isClosed_closedInterior K₁).frontier_eq ▸ ⟨hx₁, hi₁⟩)

/-- **Set-integral additivity** over a pseudo-manifold mesh ($d \ge 1$): for any integrable
Banach-valued function $g$ on $\Omega$, $\int_\Omega g = \sum_{K \in T} \int_K g$. -/
theorem setIntegral_domain_eq_sum [NeZero d] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsPseudoManifoldMesh S Ω T) {g : EuclideanSpace ℝ (Fin d) → F}
    (hg : IntegrableOn g Ω volume) :
    ∫ x in Ω, g x = ∑ K ∈ T, ∫ x in K.closedInterior, g x := by
  rw [← h.cover]
  exact setIntegral_biUnion_finset_ae T
    (fun K _ ↦ (FiniteElement.isClosed_closedInterior K).measurableSet)
    h.aeDisjoint_closedInterior (fun K hK ↦ hg.mono_set (h.closedInterior_subset_domain hK))

/-- **Hypervolume additivity** ($d \ge 1$): the Lebesgue hypervolume of $\Omega$ equals the sum of
the hypervolumes of the simplices in $T$. -/
theorem volume_domain_eq_sum [NeZero d] (h : IsPseudoManifoldMesh S Ω T) :
    volume.real Ω = ∑ K ∈ T, volume.real K.closedInterior := by
  have hint : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) Ω volume :=
    integrableOn_const h.isCompact_domain.measure_lt_top.ne
  simpa [setIntegral_const, smul_eq_mul] using h.setIntegral_domain_eq_sum hint

end IsPseudoManifoldMesh

/-! ### 2. Vectors, Edges, Diameter, Altitude, Thickness, $C_1$, and $C_2$ -/

/-- Componentwise absolute value $\mathrm{abs}(x) = (|x_1|, \dots, |x_d|)^T \in \mathbb{R}^d$. -/
def vecAbs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun m ↦ |x m|)

/-- Definitional unfolding of `vecAbs`. -/
theorem vecAbs_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecAbs x = WithLp.toLp 2 (fun m ↦ |x m|) := rfl

/-- Coordinate evaluation of `vecAbs`. -/
@[simp, grind =] theorem vecAbs_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    vecAbs x m = |x m| := rfl

/-- `vecAbs` preserves the Euclidean $L^2$ norm: $\|\mathrm{abs}(x)\| = \|x\|$. -/
@[simp] theorem norm_vecAbs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ‖vecAbs x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq]

/-- `vecAbs` is invariant under negation: $\mathrm{abs}(-x) = \mathrm{abs}(x)$. -/
@[simp] theorem vecAbs_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : vecAbs (-x) = vecAbs x := by
  ext m; simp

/-- Benchmark witness in $\mathbb{R}^2$ distinguishing `vecAbs` from identity and norm. -/
theorem vecAbs_planar_benchmark :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-3 : ℝ), 4]
    vecAbs (-x) = vecAbs x ∧ vecAbs x ≠ x ∧ ‖vecAbs x‖ = 5 ∧ vecAbs x 0 ≠ ‖x‖ := by
  intro x
  have hnorm : ‖x‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [x, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show |(-3 : ℝ)| ^ 2 + |4| ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨vecAbs_neg x, fun h ↦ ?_, (norm_vecAbs x).trans hnorm, ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x] at h0; norm_num at h0
  · rw [hnorm]; simp [x]

/-- Edge vector $p_{K,ij} = p_{K,j} - p_{K,i} \in \mathbb{R}^d$ between vertices $i$ and $j$ of
a $d$-simplex $K$. -/
def simplexEdge {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i j : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) := K.points j - K.points i

/-- Definitional unfolding of `simplexEdge`. -/
theorem simplexEdge_def {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i j : Fin (d + 1)) : simplexEdge K i j = K.points j - K.points i := rfl

/-- The Euclidean norm of `simplexEdge K i j` equals the distance between vertices $i$ and $j$. -/
@[simp] theorem norm_simplexEdge {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i j : Fin (d + 1)) : ‖simplexEdge K i j‖ = dist (K.points j) (K.points i) := by
  rw [simplexEdge_def, dist_eq_norm]

/-- Strictly lower-triangular vertex-pair count $|\{(i, j) \in \mathrm{Fin}(d+1)^2 \mid j < i\}| =
d(d+1)/2$. -/
theorem card_edgeIndexPairs (d : ℕ) :
    ((Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.2 < p.1)).card =
      d * (d + 1) / 2 := by
  let L := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.2 < p.1)
  let U := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.1 < p.2)
  let D := (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun p ↦ p.1 = p.2)
  have hLU : L.card = U.card := Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by simpa [L, U] using hp)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun p hp ↦ ⟨p.swap, by simpa [L, U] using hp, Prod.swap_swap p⟩)
  have hD : D.card = d + 1 := by
    have heq : D = Finset.univ.image (fun i : Fin (d + 1) ↦ (i, i)) := by
      ext ⟨a, b⟩; simp [D, eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ,
      Fintype.card_fin]
  have hpart : (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))) = (L ∪ U) ∪ D := by
    ext ⟨a, b⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, L, U, D]
    rcases lt_trichotomy b a with h | h | h
    · exact iff_of_true trivial (Or.inl (Or.inl h))
    · exact iff_of_true trivial (Or.inr h.symm)
    · exact iff_of_true trivial (Or.inl (Or.inr h))
  have hdLU : Disjoint L U := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have hp1 : p.2 < p.1 := (Finset.mem_filter.mp h1).2
    have hp2 : p.1 < p.2 := (Finset.mem_filter.mp h2).2
    exact lt_asymm hp1 hp2
  have hdD : Disjoint (L ∪ U) D := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, L, U, D] at h1 h2
    rcases h1 with h | h
    · exact absurd h2 (ne_of_gt h)
    · exact absurd h2 (ne_of_lt h)
  have hc := congrArg Finset.card hpart
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.card_union_of_disjoint hdD,
    Finset.card_union_of_disjoint hdLU, ← hLU, hD] at hc
  have h2L : L.card * 2 = d * (d + 1) := by linarith
  rw [← h2L, Nat.mul_div_cancel _ (by norm_num)]

/-- Diameter $\Delta(K)$ of a $d$-simplex $K$ in $\mathbb{R}^d$, defined as its longest edge
length. -/
noncomputable def simplexDiam {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  K.maxEdgeLength

/-- Definitional unfolding of `simplexDiam`. -/
theorem simplexDiam_def {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexDiam K = K.maxEdgeLength := rfl

/-- The longest edge length $\Delta(K)$ coincides with `Metric.diam K.closedInterior`. -/
theorem simplexDiam_eq_diam {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexDiam K = Metric.diam K.closedInterior := by
  rw [simplexDiam_def, ← K.diam_closedSimplex_eq_maxEdgeLength, K.closedSimplex_eq_closedInterior]

/-- For $d \ge 1$, every $d$-simplex $K$ has $\Delta(K) > 0$. -/
theorem simplexDiam_pos {d : ℕ} [NeZero d] (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < simplexDiam K := K.maxEdgeLength_pos

/-- Every edge of $K$ has length at most $\Delta(K)$. -/
theorem dist_points_le_simplexDiam {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i j : Fin (d + 1)) : dist (K.points i) (K.points j) ≤ simplexDiam K :=
  K.dist_points_le_maxEdgeLength i j

/-- If the vertices of a $d$-simplex $K$ ($d \ge 1$) lie in an $(\varepsilon, \overline{\eta})$-net
$S$, then $\eta \le \Delta(K)$. -/
theorem eta_le_simplexDiam {d : ℕ} [NeZero d] {S : Finset (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε η : ℝ}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hNet : IsEpsEtaNet S Ω ε η) (hK : simplexVertexSet K ⊆ S) :
    η ≤ simplexDiam K := by
  let i₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩
  have hne : K.points 0 ≠ K.points i₁ :=
    K.independent.injective.ne (by simp [i₁, Fin.ext_iff])
  exact (hNet.separation _ (hK (point_mem_simplexVertexSet K 0))
    _ (hK (point_mem_simplexVertexSet K i₁)) hne).trans (dist_points_le_simplexDiam K 0 i₁)

/-- Reciprocal squared diameter bound $1 / \Delta(K)^2 \le 1 / \eta^2$ on an
$(\varepsilon, \overline{\eta})$-net. -/
theorem inv_simplexDiam_sq_le_inv_eta_sq {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε η : ℝ}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hNet : IsEpsEtaNet S Ω ε η) (hK : simplexVertexSet K ⊆ S) :
    1 / (simplexDiam K) ^ 2 ≤ 1 / η ^ 2 :=
  one_div_le_one_div_of_le (pow_pos hNet.eta_pos 2)
    (pow_le_pow_left₀ hNet.eta_pos.le (eta_le_simplexDiam hNet hK) 2)

/-- Affine span $\mathrm{aff}(\mathcal{F}_{K,s})$ of the facet opposite vertex $s$ of $K$. -/
noncomputable def oppositeFacetAffineSpan {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (s : Fin (d + 1)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
  affineSpan ℝ (K.points '' {r : Fin (d + 1) | r ≠ s})

/-- Definitional unfolding of `oppositeFacetAffineSpan`. -/
theorem oppositeFacetAffineSpan_def {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (s : Fin (d + 1)) :
    oppositeFacetAffineSpan K s = affineSpan ℝ (K.points '' {r : Fin (d + 1) | r ≠ s}) := rfl

/-- Euclidean distance $\mathrm{dist}(p_{K,s}, \mathrm{aff}(\mathcal{F}_{K,s}))$. -/
noncomputable def vertexFacetDist {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (s : Fin (d + 1)) : ℝ :=
  Metric.infDist (K.points s) (oppositeFacetAffineSpan K s : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `vertexFacetDist`. -/
theorem vertexFacetDist_def {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (s : Fin (d + 1)) :
    vertexFacetDist K s =
      Metric.infDist (K.points s) (oppositeFacetAffineSpan K s : Set (EuclideanSpace ℝ (Fin d))) :=
  rfl

private def otherVertexIndex {d : ℕ} [NeZero d] (s : Fin (d + 1)) : Fin (d + 1) :=
  if s = 0 then ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩ else 0

private lemma otherVertexIndex_ne {d : ℕ} [NeZero d] (s : Fin (d + 1)) :
    otherVertexIndex s ≠ s := by
  by_cases hs : s = 0
  · subst hs; simp [otherVertexIndex, Fin.ext_iff]
  · simp [otherVertexIndex, hs, Ne.symm]

private lemma point_otherVertexIndex_mem_oppositeFacetAffineSpan {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (s : Fin (d + 1)) :
    K.points (otherVertexIndex s) ∈
      (oppositeFacetAffineSpan K s : Set (EuclideanSpace ℝ (Fin d))) :=
  subset_affineSpan ℝ _ ⟨otherVertexIndex s, otherVertexIndex_ne s, rfl⟩

private lemma inner_sub_eq_zero_of_mem_oppositeFacetAffineSpan {d : ℕ}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {s r₀ : Fin (d + 1)}
    {v : EuclideanSpace ℝ (Fin d)}
    (horth : ∀ r : Fin (d + 1), r ≠ s → ⟪K.points r - K.points r₀, v⟫ = 0)
    {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ (oppositeFacetAffineSpan K s : Set (EuclideanSpace ℝ (Fin d)))) :
    ⟪y - K.points r₀, v⟫ = 0 := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    AffineSubspace.mk' (K.points r₀) (ℝ ∙ v)ᗮ
  have hle : oppositeFacetAffineSpan K s ≤ H := by
    rw [oppositeFacetAffineSpan_def, affineSpan_le]
    rintro _ ⟨r, hrs, rfl⟩
    change K.points r -ᵥ K.points r₀ ∈ (ℝ ∙ v)ᗮ
    rw [vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact horth r hrs
  have hyH : y ∈ H := hle hy
  change y -ᵥ K.points r₀ ∈ (ℝ ∙ v)ᗮ at hyH
  rw [vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_left] at hyH
  exact hyH

private lemma mem_oppositeFacetAffineSpan_of_barycentricCoord_eq_zero {d : ℕ}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {s : Fin (d + 1)}
    {y : EuclideanSpace ℝ (Fin d)} (hy : FiniteElement.barycentricCoord K s y = 0) :
    y ∈ (oppositeFacetAffineSpan K s : Set (EuclideanSpace ℝ (Fin d))) := by
  have hy_comb : Finset.univ.affineCombination ℝ K.points
      (fun r ↦ FiniteElement.barycentricCoord K r y) = y := by
    simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_def] using
      (FiniteElement.simplexAffineBasis K).affineCombination_coord_eq_self y
  have hsum_all := FiniteElement.sum_barycentricCoord K y
  have hmem : Finset.univ.affineCombination ℝ K.points
      (fun r ↦ FiniteElement.barycentricCoord K r y) ∈
      affineSpan ℝ (K.points '' {r : Fin (d + 1) | r ≠ s}) := by
    refine affineCombination_mem_affineSpan_image hsum_all ?_ K.points
    intro i _ hi
    have his : i = s := by by_contra hne; exact hi hne
    rw [his, hy]
  rwa [hy_comb, ← oppositeFacetAffineSpan_def] at hmem

/-- **Exact altitude identity**: for $d \ge 1$, the Euclidean distance from vertex $p_{K,s}$ to the
opposite facet affine span equals `FiniteElement.simplexAltitude K s`. -/
theorem vertexFacetDist_eq_simplexAltitude {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (s : Fin (d + 1)) :
    vertexFacetDist K s = FiniteElement.simplexAltitude K s := by
  let g := FiniteElement.affineGrad (FiniteElement.barycentricCoord K s)
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero K s)
  let r₀ := otherVertexIndex s
  have hr₀ : r₀ ≠ s := otherVertexIndex_ne s
  have horth : ∀ r : Fin (d + 1), r ≠ s → ⟪K.points r - K.points r₀, g⟫ = 0 := fun r hrs ↦ by
    rw [real_inner_comm, FiniteElement.inner_affineGrad_sub,
      FiniteElement.barycentricCoord_apply_vertex, FiniteElement.barycentricCoord_apply_vertex,
      ite_eq_right hrs.symm, ite_eq_right hr₀.symm, sub_self]
  refine le_antisymm ?_ ?_
  · let y₀ : EuclideanSpace ℝ (Fin d) := K.points s - (‖g‖ ^ 2)⁻¹ • g
    have hy₀_zero : FiniteElement.barycentricCoord K s y₀ = 0 := by
      have hdiff := FiniteElement.inner_affineGrad_sub (FiniteElement.barycentricCoord K s)
        (K.points s) y₀
      rw [show y₀ - K.points s = -((‖g‖ ^ 2)⁻¹ • g) by simp [y₀], inner_neg_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq,
        inv_mul_cancel₀ (pow_ne_zero 2 hg_pos.ne'),
        FiniteElement.barycentricCoord_apply_vertex, ite_eq_left rfl] at hdiff
      linarith
    have hdist : dist (K.points s) y₀ = FiniteElement.simplexAltitude K s := by
      rw [dist_eq_norm, show K.points s - y₀ = (‖g‖ ^ 2)⁻¹ • g by simp [y₀], norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), FiniteElement.simplexAltitude_def]
      change (‖g‖ ^ 2)⁻¹ * ‖g‖ = ‖g‖⁻¹; field_simp [hg_pos.ne']
    rw [vertexFacetDist_def, ← hdist]
    exact Metric.infDist_le_dist_of_mem (mem_oppositeFacetAffineSpan_of_barycentricCoord_eq_zero
      hy₀_zero)
  · rw [vertexFacetDist_def, FiniteElement.simplexAltitude_def]
    refine (Metric.le_infDist ⟨K.points r₀, point_otherVertexIndex_mem_oppositeFacetAffineSpan K s⟩
      ).mpr fun y hy ↦ ?_
    have hy_orth := inner_sub_eq_zero_of_mem_oppositeFacetAffineSpan horth hy
    have hsr₀ : (1 : ℝ) = ⟪g, K.points s - K.points r₀⟫ := by
      rw [FiniteElement.inner_affineGrad_sub, FiniteElement.barycentricCoord_apply_vertex,
        FiniteElement.barycentricCoord_apply_vertex, ite_eq_left rfl, ite_eq_right hr₀.symm,
        sub_zero]
    have h1 : (1 : ℝ) = ⟪g, K.points s - y⟫ := by
      have hy_orth' : ⟪g, y - K.points r₀⟫ = 0 := by rwa [real_inner_comm]
      rw [hsr₀, show K.points s - K.points r₀ = (K.points s - y) + (y - K.points r₀) by abel,
        inner_add_right, hy_orth', add_zero]
    exact (inv_le_iff_one_le_mul₀ hg_pos).mpr <| by
      calc (1 : ℝ) = ⟪g, K.points s - y⟫ := h1
        _ ≤ ‖g‖ * ‖K.points s - y‖ := real_inner_le_norm _ _
        _ = dist (K.points s) y * ‖g‖ := by rw [dist_eq_norm, mul_comm]

/-- Every vertex-to-opposite-facet distance of a $d$-simplex ($d \ge 1$) is strictly positive. -/
theorem vertexFacetDist_pos {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (s : Fin (d + 1)) :
    0 < vertexFacetDist K s := by
  rw [vertexFacetDist_eq_simplexAltitude]; exact FiniteElement.simplexAltitude_pos K s

/-- Minimum altitude $\min_{s} \mathrm{dist}(p_{K,s}, \mathrm{aff}(\mathcal{F}_{K,s}))$ of $K$. -/
noncomputable def minVertexFacetDist {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty (vertexFacetDist K)

/-- Definitional unfolding of `minVertexFacetDist`. -/
theorem minVertexFacetDist_def {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    minVertexFacetDist K =
      (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty (vertexFacetDist K) := rfl

/-- For $d \ge 1$, `minVertexFacetDist K` is strictly positive. -/
theorem minVertexFacetDist_pos {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : 0 < minVertexFacetDist K := by
  rw [minVertexFacetDist_def, Finset.lt_inf'_iff]; exact fun s _ ↦ vertexFacetDist_pos K s

/-- Boissonnat thickness $\Xi(K)$ of a $d$-simplex $K$ ($1$ if $d = 0$, else
$\min_s \mathrm{dist}(p_{K,s}, \mathrm{aff}(\mathcal{F}_{K,s})) / (d\,\Delta(K))$). -/
noncomputable def simplexThickness {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  if d = 0 then 1
  else (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty
    (fun s ↦ vertexFacetDist K s / ((d : ℝ) * simplexDiam K))

/-- Definitional unfolding of `simplexThickness`. -/
theorem simplexThickness_def {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexThickness K =
      if d = 0 then 1
      else (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty
        (fun s ↦ vertexFacetDist K s / ((d : ℝ) * simplexDiam K)) := rfl

private lemma finset_inf'_mul_const_of_nonneg {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    A.inf' hA (fun i ↦ f i * c) = A.inf' hA f * c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hA f
    rw [heq]; exact Finset.inf'_le (fun i ↦ f i * c) hi₀
  · rw [Finset.le_inf'_iff]; exact fun i hi ↦ mul_le_mul_of_nonneg_right (Finset.inf'_le f hi) hc

/-- For $d \ge 1$, $\Xi(K) = \min_s \mathrm{dist}(p_{K,s}, \mathrm{aff}(\mathcal{F}_{K,s})) /
(d\,\Delta(K))$. -/
theorem simplexThickness_eq_minVertexFacetDist_div {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexThickness K = minVertexFacetDist K / ((d : ℝ) * simplexDiam K) := by
  have hden_nn : 0 ≤ ((d : ℝ) * simplexDiam K)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg d) (simplexDiam_pos K).le)
  rw [simplexThickness_def, ite_eq_right (NeZero.ne d)]
  simp_rw [div_eq_mul_inv]
  rw [finset_inf'_mul_const_of_nonneg Finset.univ_nonempty (vertexFacetDist K) hden_nn,
    minVertexFacetDist_def]

/-- For every $d$-simplex $K$, `0 < simplexThickness K`. -/
theorem simplexThickness_pos {d : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < simplexThickness K := by
  by_cases hd : d = 0
  · simp [simplexThickness_def, hd]
  · have : NeZero d := ⟨hd⟩
    rw [simplexThickness_eq_minVertexFacetDist_div]
    exact div_pos (minVertexFacetDist_pos K)
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (simplexDiam_pos K))

/-- Sliver-detecting mesh constant $C_1 = \sqrt{(d+1)/(2d)} \min_{K \in T}
(\mathrm{minVertexFacetDist}\,K / \Delta(K))$ (defaulting to $0$ when $T = \emptyset$). -/
noncomputable def sliverConst {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : ℝ :=
  if h : T.Nonempty then
    Real.sqrt (((d : ℝ) + 1) / (2 * (d : ℝ))) *
      T.inf' h (fun K ↦ minVertexFacetDist K / simplexDiam K)
  else 0

/-- Definitional unfolding of `sliverConst`. -/
theorem sliverConst_def {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    sliverConst T =
      if h : T.Nonempty then
        Real.sqrt (((d : ℝ) + 1) / (2 * (d : ℝ))) *
          T.inf' h (fun K ↦ minVertexFacetDist K / simplexDiam K)
      else 0 := rfl

/-- For any nonempty mesh $T$ in dimension $d \ge 1$, the sliver constant satisfies $C_1 > 0$. -/
theorem sliverConst_pos {d : ℕ} [NeZero d]
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} (hT : T.Nonempty) :
    0 < sliverConst T := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [sliverConst_def, dite_eq_left hT]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity))
    ((Finset.lt_inf'_iff _).mpr fun K _ ↦ div_pos (minVertexFacetDist_pos K) (simplexDiam_pos K))

private lemma sqrt_mul_div_two_mul_eq {d : ℝ} (hd : 0 < d) :
    Real.sqrt ((d * (d + 1)) / 2) = d * Real.sqrt ((d + 1) / (2 * d)) := by
  rw [show (d * (d + 1)) / 2 = d ^ 2 * ((d + 1) / (2 * d)) by field_simp [hd.ne'],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]

/-- Thickness representation of the sliver-detecting constant ($d \ge 1$, $T \ne \emptyset$):
$C_1 = \sqrt{d(d+1)/2} \min_{K \in T} \Xi(K)$. -/
theorem sliverConst_eq_sqrt_mul_min_thickness {d : ℕ} [NeZero d]
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} (hT : T.Nonempty) :
    sliverConst T = Real.sqrt (((d : ℝ) * ((d : ℝ) + 1)) / 2) * T.inf' hT simplexThickness := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hK_eq : ∀ K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      minVertexFacetDist K / simplexDiam K = simplexThickness K * (d : ℝ) := fun K ↦ by
    rw [simplexThickness_eq_minVertexFacetDist_div]
    field_simp [hd.ne', (simplexDiam_pos K).ne']
  rw [sliverConst_def, dite_eq_left hT]
  simp_rw [hK_eq]
  rw [finset_inf'_mul_const_of_nonneg hT simplexThickness hd.le, sqrt_mul_div_two_mul_eq hd]
  ring

/-- Maximum normalized root-sum-of-squared-edges constant
$C_2 = \max_{K \in T} \Delta(K)^{-1} \sqrt{\sum_{i} \sum_{j < i} p_{K,ij} \cdot p_{K,ij}}$
(defaulting to $0$ when $T = \emptyset$). -/
noncomputable def coarseConst {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : ℝ :=
  if h : T.Nonempty then
    T.sup' h (fun K ↦ (1 / simplexDiam K) *
      Real.sqrt (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
        ⟪simplexEdge K i j, simplexEdge K i j⟫))
  else 0

/-- Definitional unfolding of `coarseConst`. -/
theorem coarseConst_def {d : ℕ}
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) :
    coarseConst T =
      if h : T.Nonempty then
        T.sup' h (fun K ↦ (1 / simplexDiam K) *
          Real.sqrt (∑ i : Fin (d + 1), ∑ j ∈ Finset.univ.filter (· < i),
            ⟪simplexEdge K i j, simplexEdge K i j⟫))
      else 0 := rfl

/-! ### 3. Protected Delaunay Meshes and Unconditional Thickness Lower Bound -/

/-- A face vertex set $\sigma$ is $\delta$-protected with respect to $(S, \Omega)$ if there exists
a center $z \in \Omega$ and radius $R \ge 0$ such that every $v \in \sigma$ lies at distance $R$
from $z$, while every $q \in S \setminus \sigma$ lies at distance at least $R + \delta$ from $z$. -/
def IsProtectedFace {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (σ : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ z ∈ Ω, ∃ R ≥ 0, (∀ v ∈ σ, dist v z = R) ∧ (∀ q ∈ S, q ∉ σ → R + δ ≤ dist q z)

/-- Definitional equivalence for `IsProtectedFace`. -/
@[simp, grind =] theorem isProtectedFace_iff {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ} {σ : Finset (EuclideanSpace ℝ (Fin d))} :
    IsProtectedFace S Ω δ σ ↔
      ∃ z ∈ Ω, ∃ R ≥ 0, (∀ v ∈ σ, dist v z = R) ∧ (∀ q ∈ S, q ∉ σ → R + δ ≤ dist q z) :=
  Iff.rfl

/-- A $d$-simplex $K$ is $\delta$-protected with respect to $(S, \Omega)$ if both its full vertex
set and each of its $d + 1$ facets are $\delta$-protected. -/
def IsProtectedDelaunaySimplex {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : Prop :=
  IsProtectedFace S Ω δ (simplexVertexSet K) ∧
    ∀ s : Fin (d + 1), IsProtectedFace S Ω δ (simplexFacetVertexSet K s)

/-- Definitional equivalence for `IsProtectedDelaunaySimplex`. -/
@[simp, grind =] theorem isProtectedDelaunaySimplex_iff {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} :
    IsProtectedDelaunaySimplex S Ω δ K ↔
      IsProtectedFace S Ω δ (simplexVertexSet K) ∧
        ∀ s : Fin (d + 1), IsProtectedFace S Ω δ (simplexFacetVertexSet K s) :=
  Iff.rfl

/-- A mesh $T$ is a $\delta$-protected Delaunay mesh with respect to $(S, \Omega)$ if $\delta > 0$
and every $K \in T$ is a $\delta$-protected Delaunay simplex. -/
def IsProtectedDelaunayMesh {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ K ∈ T, IsProtectedDelaunaySimplex S Ω δ K

/-- Definitional equivalence for `IsProtectedDelaunayMesh`. -/
@[simp, grind =] theorem isProtectedDelaunayMesh_iff {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {δ : ℝ} :
    IsProtectedDelaunayMesh S Ω T δ ↔
      0 < δ ∧ ∀ K ∈ T, IsProtectedDelaunaySimplex S Ω δ K :=
  Iff.rfl

/-- Standard (empty-circumball) Delaunay mesh property on vertex set $S$ in $\mathbb{R}^d$. -/
def IsStandardDelaunayMesh {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)) : Prop :=
  ∀ K ∈ T, ∃ c : EuclideanSpace ℝ (Fin d), ∃ R ≥ 0,
    (∀ i : Fin (d + 1), dist (K.points i) c = R) ∧ (∀ q ∈ S, R ≤ dist q c)

/-- Definitional equivalence for `IsStandardDelaunayMesh`. -/
@[simp, grind =] theorem isStandardDelaunayMesh_iff {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} :
    IsStandardDelaunayMesh S T ↔
      ∀ K ∈ T, ∃ c : EuclideanSpace ℝ (Fin d), ∃ R ≥ 0,
        (∀ i : Fin (d + 1), dist (K.points i) c = R) ∧ (∀ q ∈ S, R ≤ dist q c) :=
  Iff.rfl

private lemma radius_le_eps_of_isProtectedFace {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε η δ : ℝ}
    {σ : Finset (EuclideanSpace ℝ (Fin d))} (hNet : IsEpsEtaNet S Ω ε η) (hδ : 0 ≤ δ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Ω) {R : ℝ}
    (hon : ∀ v ∈ σ, dist v z = R) (hout : ∀ q ∈ S, q ∉ σ → R + δ ≤ dist q z) : R ≤ ε := by
  classical
  obtain ⟨q, hqS, hzq⟩ := hNet.density z hz; rw [dist_comm] at hzq
  by_cases hqσ : q ∈ σ
  · linarith [hon q hqσ]
  · linarith [hout q hqS hqσ]

private lemma four_diff_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c₁ c₂ : E) :
    (‖a - c₂‖ ^ 2 - ‖a - c₁‖ ^ 2) - (‖b - c₂‖ ^ 2 - ‖b - c₁‖ ^ 2) = 2 * ⟪a - b, c₁ - c₂⟫ := by
  rw [show a - c₂ = (a - b) + (b - c₂) by abel, show a - c₁ = (a - b) + (b - c₁) by abel,
    norm_add_sq_real, norm_add_sq_real]
  have hdiff : ⟪a - b, b - c₂⟫ - ⟪a - b, b - c₁⟫ = ⟪a - b, c₁ - c₂⟫ := by
    rw [← inner_sub_right, show (b - c₂) - (b - c₁) = c₁ - c₂ by abel]
  linarith

/-- **Boissonnat–Chazal–Yvinec protected-simplex thickness lower bound**: if $S \subseteq \Omega$
is an $(\varepsilon, \overline{\eta})$-net in $\mathbb{R}^d$ ($d \ge 1$) and $K$ is a
$\delta$-protected Delaunay simplex ($\delta > 0$) with vertices in $S$, then
$\Xi(K) \ge \delta^2 / (8 d \varepsilon^2)$. -/
theorem simplexThickness_ge_of_isProtectedDelaunaySimplex {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε η δ : ℝ}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hNet : IsEpsEtaNet S Ω ε η) (hK_sub : simplexVertexSet K ⊆ S) (hδ : 0 < δ)
    (hProt : IsProtectedDelaunaySimplex S Ω δ K) :
    δ ^ 2 / (8 * (d : ℝ) * ε ^ 2) ≤ simplexThickness K := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hε : 0 < ε := hNet.eps_pos
  obtain ⟨zK, hzK, RK, -, honK, houtK⟩ := hProt.1
  have hRK_le : RK ≤ ε := radius_le_eps_of_isProtectedFace hNet hδ.le hzK honK houtK
  have hdiam_le : simplexDiam K ≤ 2 * ε := by
    rw [simplexDiam_def, Affine.Simplex.maxEdgeLength_def,
      Affine.Simplex.vertexMaxEdgeLength_le_iff]
    intro i j
    calc dist (K.points i) (K.points j) ≤ dist (K.points i) zK + dist zK (K.points j) :=
          dist_triangle _ _ _
      _ = RK + RK := by
          rw [honK _ (point_mem_simplexVertexSet K i), dist_comm zK,
            honK _ (point_mem_simplexVertexSet K j)]
      _ ≤ 2 * ε := by linarith
  have halt_ge : ∀ s : Fin (d + 1), δ ^ 2 / (4 * ε) ≤ vertexFacetDist K s := fun s ↦ by
    obtain ⟨zs, hzs, ρs, hρs0, hons, houts⟩ := hProt.2 s
    have hρs_le : ρs ≤ ε := radius_le_eps_of_isProtectedFace hNet hδ.le hzs hons houts
    let r₀ := otherVertexIndex s
    have hr₀ : r₀ ≠ s := otherVertexIndex_ne s
    have hr₀_mem : K.points r₀ ∈ simplexFacetVertexSet K s :=
      mem_simplexFacetVertexSet_iff.mpr ⟨r₀, hr₀, rfl⟩
    have hdist_zz : dist zK zs ≤ 2 * ε := by
      calc dist zK zs ≤ dist zK (K.points r₀) + dist (K.points r₀) zs := dist_triangle _ _ _
        _ = RK + ρs := by
            rw [dist_comm zK, honK _ (point_mem_simplexVertexSet K r₀), hons _ hr₀_mem]
        _ ≤ 2 * ε := by linarith
    have horth : ∀ r : Fin (d + 1), r ≠ s → ⟪K.points r - K.points r₀, zK - zs⟫ = 0 :=
      fun r hrs ↦ by
        have hr_mem : K.points r ∈ simplexFacetVertexSet K s :=
          mem_simplexFacetVertexSet_iff.mpr ⟨r, hrs, rfl⟩
        have hfour := four_diff_norm_sq (K.points r) (K.points r₀) zK zs
        simp only [← dist_eq_norm, honK _ (point_mem_simplexVertexSet K r),
          honK _ (point_mem_simplexVertexSet K r₀), hons _ hr₀_mem, hons _ hr_mem] at hfour
        linarith
    have hs_out := houts (K.points s) (hK_sub (point_mem_simplexVertexSet K s))
      (point_notMem_simplexFacetVertexSet K s)
    rw [vertexFacetDist_def]
    refine (Metric.le_infDist
      ⟨K.points r₀, point_otherVertexIndex_mem_oppositeFacetAffineSpan K s⟩).mpr fun y hy ↦ ?_
    have hy_orth := inner_sub_eq_zero_of_mem_oppositeFacetAffineSpan horth hy
    have hfour := four_diff_norm_sq (K.points s) (K.points r₀) zK zs
    simp only [← dist_eq_norm, honK _ (point_mem_simplexVertexSet K s),
      honK _ (point_mem_simplexVertexSet K r₀), hons _ hr₀_mem] at hfour
    have hinner_eq : ⟪K.points s - K.points r₀, zK - zs⟫ = ⟪K.points s - y, zK - zs⟫ := by
      rw [show K.points s - K.points r₀ = (K.points s - y) + (y - K.points r₀) by abel,
        inner_add_left, hy_orth, add_zero]
    have hsq_le : δ ^ 2 ≤ 4 * ε * dist (K.points s) y := by
      calc δ ^ 2 ≤ (ρs + δ) ^ 2 - ρs ^ 2 := by nlinarith
        _ ≤ dist (K.points s) zs ^ 2 - ρs ^ 2 := by
            nlinarith [hs_out, dist_nonneg (x := K.points s) (y := zs)]
        _ = 2 * ⟪K.points s - y, zK - zs⟫ := by linarith [hfour, hinner_eq]
        _ ≤ 2 * (‖K.points s - y‖ * ‖zK - zs‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)
        _ = 2 * (dist (K.points s) y * dist zK zs) := by simp [dist_eq_norm]
        _ ≤ 2 * (dist (K.points s) y * (2 * ε)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdist_zz dist_nonneg) (by norm_num)
        _ = 4 * ε * dist (K.points s) y := by ring
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [simplexThickness_def, ite_eq_right (NeZero.ne d), Finset.le_inf'_iff]
  intro s _
  have hden_pos : 0 < (d : ℝ) * simplexDiam K := mul_pos hd (simplexDiam_pos K)
  calc δ ^ 2 / (8 * (d : ℝ) * ε ^ 2)
      = (δ ^ 2 / (4 * ε)) / (2 * (d : ℝ) * ε) := by field_simp [hd.ne', hε.ne']; ring
    _ ≤ (δ ^ 2 / (4 * ε)) / ((d : ℝ) * simplexDiam K) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos (by nlinarith)
    _ ≤ vertexFacetDist K s / ((d : ℝ) * simplexDiam K) :=
        div_le_div_of_nonneg_right (halt_ge s) hden_pos.le

/-- **Sliver-constant lower bound on protected Delaunay meshes**: for a $\delta$-protected
pseudo-manifold mesh $T$ on an $(\varepsilon, \overline{\eta})$-net $S \subseteq \Omega$ in
$\mathbb{R}^d$ ($d \ge 1$), $C_1 \ge \sqrt{(d+1)/(2d)} (\delta^2 / (8 \varepsilon^2))$. -/
theorem sliverConst_ge_of_isProtectedDelaunayMesh {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {ε η δ : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hProt : IsProtectedDelaunayMesh S Ω T δ) :
    Real.sqrt (((d : ℝ) + 1) / (2 * (d : ℝ))) * (δ ^ 2 / (8 * ε ^ 2)) ≤ sliverConst T := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hε : 0 < ε := hNet.eps_pos
  have hmin : δ ^ 2 / (8 * (d : ℝ) * ε ^ 2) ≤ T.inf' hMesh.nonempty simplexThickness := by
    rw [Finset.le_inf'_iff]
    exact fun K hK ↦ simplexThickness_ge_of_isProtectedDelaunaySimplex hNet
      (hMesh.simplexVertexSet_subset K hK) hProt.1 (hProt.2 K hK)
  rw [sliverConst_eq_sqrt_mul_min_thickness hMesh.nonempty]
  calc Real.sqrt (((d : ℝ) + 1) / (2 * (d : ℝ))) * (δ ^ 2 / (8 * ε ^ 2))
      = Real.sqrt (((d : ℝ) * ((d : ℝ) + 1)) / 2) * (δ ^ 2 / (8 * (d : ℝ) * ε ^ 2)) := by
          rw [sqrt_mul_div_two_mul_eq hd]; field_simp [hd.ne', hε.ne']
    _ ≤ Real.sqrt (((d : ℝ) * ((d : ℝ) + 1)) / 2) * T.inf' hMesh.nonempty simplexThickness :=
        mul_le_mul_of_nonneg_left hmin (Real.sqrt_nonneg _)


end Papers.arxiv_2412_02551
