module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Hypercubes,
   $n$-groupoids, and mixtures", arXiv:2409.10730, https://arxiv.org/abs/2409.10730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10730.HypercubeFaces

/-!
# Hypercube Skeletons, Vertices, Coordinate Edge Classes, and Parallel Facets

This module formalizes the geometric and combinatorial skeleton of solid $n$-dimensional unit
hypercubes $Q_n \subset \mathbb{R}^n$—vertices, edges, coordinate edge classes, parallel
coordinate facets, and undirected vertex adjacency—from Marcelo Epstein, *Hypercubes,
$n$-groupoids, and mixtures* (`arXiv:2409.10730`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_10730.vertexPoint`, `Papers.arxiv_2409_10730.dist_vertexPoint_sq`,
  `Papers.arxiv_2409_10730.subcubeGeom_vertex`, `Papers.arxiv_2409_10730.ncard_zeroFaces`,
  `Papers.arxiv_2409_10730.ncard_oneFaces`, `Papers.arxiv_2409_10730.ncard_oneFaces_three`:
  Euclidean vertex points, Hamming distance realization, and $0$-face / $1$-face counts.
- `Papers.arxiv_2409_10730.IsCoordEdge`, `Papers.arxiv_2409_10730.coordEdges`,
  `Papers.arxiv_2409_10730.ncard_coordEdges`,
  `Papers.arxiv_2409_10730.pairwise_disjoint_coordEdges`,
  `Papers.arxiv_2409_10730.iUnion_coordEdges_eq_hFaces_one`: partition of the edges of $Q_n$
  into $n$ parallel $X_I$-edge classes of size $2^{n - 1}$.
- `Papers.arxiv_2409_10730.coordFacet`, `Papers.arxiv_2409_10730.ncard_facets`,
  `Papers.arxiv_2409_10730.hFaces_sub_one_eq_iUnion_coordFacet`,
  `Papers.arxiv_2409_10730.translate_coordFacet_false_eq_true`,
  `Papers.arxiv_2409_10730.exampleX2FacetFalse`,
  `Papers.arxiv_2409_10730.exampleX2FacetTrue`: the $2n$ facets of $Q_n$ in parallel
  $X_I$-facet pairs, plus the concrete $X_2$-facets of $Q_7$.
- `Papers.arxiv_2409_10730.VertexAdj`,
  `Papers.arxiv_2409_10730.vertexAdj_iff_existsUnique_ne`,
  `Papers.arxiv_2409_10730.vertexAdj_iff_dist_eq_one`,
  `Papers.arxiv_2409_10730.ncard_vertexAdj`, `Papers.arxiv_2409_10730.not_vertexAdj_self`,
  `Papers.arxiv_2409_10730.not_isTrans_vertexAdj`,
  `Papers.arxiv_2409_10730.exists_vertexAdj_pair_of_mem_hFaces_one`,
  `Papers.arxiv_2409_10730.mem_coordEdges_iff_coord_ne`: undirected vertex adjacency,
  degree $n$, non-reflexivity/non-transitivity, and edge-vertex incidence.

## Source correspondence

Anchored to `main.tex` (`arXiv:2409.10730`):
`vertexPoint`, `ncard_zeroFaces`, `ncard_oneFaces`, `ncard_oneFaces_three`, `IsCoordEdge`,
`coordEdges`, `ncard_coordEdges`, `ncard_coordEdges_three`, `pairwise_disjoint_coordEdges`,
`iUnion_coordEdges_eq_hFaces_one`, `ncard_facets`, `coordFacet`, `coordFacet_false_ne_true`,
`isHFace_coordFacet`, `coordFacetIsometryEquivUnitHypercube`,
`hFaces_sub_one_eq_iUnion_coordFacet`, `translate_coordFacet_false_eq_true`,
`exampleX2FacetFalse`, `exampleX2FacetTrue`, `VertexAdj`,
`vertexAdj_iff_existsUnique_ne`, `ncard_vertexAdj`, `not_vertexAdj_self`, `not_isTrans_vertexAdj`,
`exists_vertexAdj_pair_of_mem_hFaces_one`, `mem_coordEdges_iff_coord_ne`.

## Formalization Notes

None.
-/

public section

open Function

namespace Papers.arxiv_2409_10730

section VerticesEdgesFacets

/-- Euclidean realization in `EuclideanSpace ℝ (Fin n)` of a Boolean hypercube vertex
`v : Fin n → Bool`, sending `false` to `0` and `true` to `1`. -/
noncomputable def vertexPoint {n : ℕ} (v : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if v i then (1 : ℝ) else 0

/-- Definitional expansion of `vertexPoint`. -/
theorem vertexPoint_def {n : ℕ} (v : Fin n → Bool) :
    vertexPoint v = WithLp.toLp 2 fun i ↦ if v i then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem vertexPoint_apply {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    vertexPoint v i = if v i then 1 else 0 := by rfl

/-- Sending a Boolean vertex `v : Fin n → Bool` to `vertexPoint v` is injective. -/
theorem vertexPoint_injective (n : ℕ) : Function.Injective (@vertexPoint n) := by
  intro u v h; ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h
  rwa [vertexPoint_apply, vertexPoint_apply, ite_bool_real_inj] at hi

@[simp]
theorem vertexPoint_inj {n : ℕ} {u v : Fin n → Bool} :
    vertexPoint u = vertexPoint v ↔ u = v := (vertexPoint_injective n).eq_iff

/-- Every vertex point `vertexPoint v` belongs to `unitHypercube n`. -/
theorem vertexPoint_mem_unitHypercube {n : ℕ} (v : Fin n → Bool) :
    vertexPoint v ∈ unitHypercube n :=
  mem_unitHypercube_iff.mpr fun i ↦ (vertexPoint_apply v i).symm ▸ ite_bool_mem_unitSegment (v i)

/-- A Euclidean vertex `vertexPoint v` belongs to `subcubeGeom c` iff `v ∈ c.verts`. -/
theorem vertexPoint_mem_subcubeGeom_iff {n : ℕ} {v : Fin n → Bool} {c : Subcube (Fin n)} :
    vertexPoint v ∈ subcubeGeom c ↔ v ∈ c.verts := by
  rw [mem_subcubeGeom_iff, Subcube.mem_verts_iff]
  refine ⟨fun ⟨_, hx⟩ i b hci ↦ ?_, fun hv ↦ ⟨vertexPoint_mem_unitHypercube v, fun i b hci ↦ ?_⟩⟩
  · have hxi := hx i b hci; rwa [vertexPoint_apply, ite_bool_real_inj] at hxi
  · rw [vertexPoint_apply, hv i b hci]

/-- Squared Euclidean distance between `vertexPoint u` and `vertexPoint v` equals their Hamming
distance `hammingDist u v`. -/
theorem dist_vertexPoint_sq {n : ℕ} (u v : Fin n → Bool) :
    dist (vertexPoint u) (vertexPoint v) ^ 2 = (hammingDist u v : ℝ) := by
  rw [PiLp.dist_sq_eq_of_L2]
  have hterm : ∀ i : Fin n, dist (vertexPoint u i) (vertexPoint v i) ^ 2 =
      if u i ≠ v i then (1 : ℝ) else 0 := fun i ↦ by
    rw [vertexPoint_apply, vertexPoint_apply]; cases u i <;> cases v i <;> simp
  simp_rw [hterm]
  rw [Finset.sum_boole]
  congr 2

/-- The geometric realization of `Subcube.vertex v` is the singleton `{vertexPoint v}`. -/
@[simp]
theorem subcubeGeom_vertex {n : ℕ} (v : Fin n → Bool) :
    subcubeGeom (Subcube.vertex v) = {vertexPoint v} := by
  ext x
  simp only [mem_subcubeGeom_iff, Subcube.vertex_apply, Option.some.injEq, forall_eq',
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hx⟩ ↦ PiLp.ext fun i ↦ (hx i).trans (vertexPoint_apply v i).symm, ?_⟩
  rintro rfl; exact ⟨vertexPoint_mem_unitHypercube v, fun i ↦ vertexPoint_apply v i⟩

/-- A subset `F` is a $0$-face of $Q_n$ iff `F = {vertexPoint v}` for some `v : Fin n → Bool`. -/
theorem mem_hFaces_zero_iff {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} :
    F ∈ hFaces n 0 ↔ ∃ v : Fin n → Bool, F = {vertexPoint v} := by
  rw [mem_hFaces_iff, isHFace_iff_exists_subcube]
  refine ⟨fun ⟨c, hc, hF⟩ ↦ ?_, fun ⟨v, hF⟩ ↦
    ⟨Subcube.vertex v, Subcube.dim_vertex v, hF.trans (subcubeGeom_vertex v).symm⟩⟩
  obtain ⟨v, rfl⟩ := PaperLib.Subcube.dim_eq_zero_iff_exists_vertex.mp hc
  exact ⟨v, hF.trans (subcubeGeom_vertex v)⟩

/-- The number of $0$-faces (vertices) of the unit $n$-cube $Q_n$ is `2 ^ n`. -/
theorem ncard_zeroFaces (n : ℕ) : (hFaces n 0).ncard = 2 ^ n := by
  rw [ncard_hFaces (Nat.zero_le n), Nat.sub_zero, Nat.choose_zero_right, mul_one]

/-- For `1 ≤ n`, the number of $1$-faces (edges) of the unit $n$-cube $Q_n$ is
`2 ^ (n - 1) * n`. -/
theorem ncard_oneFaces {n : ℕ} (hn : 1 ≤ n) : (hFaces n 1).ncard = 2 ^ (n - 1) * n := by
  rw [ncard_hFaces hn, Nat.choose_one_right]

/-- The ordinary $3$-dimensional unit cube $Q_3$ has `12` edges. -/
theorem ncard_oneFaces_three : (hFaces 3 1).ncard = 12 := by
  rw [ncard_oneFaces (by decide)]; norm_num

/-- Predicate for an $X_I$-edge of $Q_n$: a $1$-face parallel to coordinate axis `I : Fin n`,
obtained by freeing coordinate `I` and fixing all remaining coordinates `j ≠ I` to `0` or `1`. -/
def IsCoordEdge (n : ℕ) (I : Fin n) (F : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ v : Fin n → Bool, F = subcubeGeom (Subcube.ofVertexSet v {I})

/-- Definitional expansion of `IsCoordEdge`. -/
theorem isCoordEdge_def (n : ℕ) (I : Fin n) (F : Set (EuclideanSpace ℝ (Fin n))) :
    IsCoordEdge n I F =
      ∃ v : Fin n → Bool, F = subcubeGeom (Subcube.ofVertexSet v {I}) := by rfl

@[simp, grind =]
theorem isCoordEdge_iff {n : ℕ} {I : Fin n} {F : Set (EuclideanSpace ℝ (Fin n))} :
    IsCoordEdge n I F ↔
      ∃ v : Fin n → Bool, F = subcubeGeom (Subcube.ofVertexSet v {I}) := Iff.rfl

/-- Characterization of `IsCoordEdge n I F` in terms of `c.freeSet = {I}`. -/
theorem isCoordEdge_iff_exists_freeSet_eq_singleton {n : ℕ} {I : Fin n}
    {F : Set (EuclideanSpace ℝ (Fin n))} :
    IsCoordEdge n I F ↔ ∃ c : Subcube (Fin n), c.freeSet = {I} ∧ F = subcubeGeom c :=
  ⟨fun ⟨v, hF⟩ ↦ ⟨Subcube.ofVertexSet v {I}, Subcube.freeSet_ofVertexSet v {I}, hF⟩,
    fun ⟨c, hfree, hF⟩ ↦ ⟨c.lowerVertex,
      hF.trans (by rw [← hfree, Subcube.ofVertexSet_lowerVertex_freeSet])⟩⟩

/-- Coordinatewise characterization of `IsCoordEdge n I F`: `F` consists of all points of
`unitHypercube n` whose coordinates `j ≠ I` agree with a fixed vertex `v`. -/
theorem isCoordEdge_iff_fixed_ne {n : ℕ} {I : Fin n} {F : Set (EuclideanSpace ℝ (Fin n))} :
    IsCoordEdge n I F ↔
      ∃ v : Fin n → Bool, F = {x ∈ unitHypercube n | ∀ j ≠ I, x j = if v j then 1 else 0} := by
  rw [isCoordEdge_iff]
  refine exists_congr fun v ↦ ?_
  have hset : subcubeGeom (Subcube.ofVertexSet v {I}) =
      {x ∈ unitHypercube n | ∀ j ≠ I, x j = if v j then 1 else 0} := by
    ext x
    simp only [mem_subcubeGeom_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, fun j hjI ↦ hx₂ j (v j)
      (Subcube.ofVertexSet_apply_of_notMem (Set.notMem_singleton_iff.mpr hjI))⟩,
      fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, fun j b hcj ↦ ?_⟩⟩
    by_cases hjI : j = I
    · rw [hjI, Subcube.ofVertexSet_apply_of_mem (Set.mem_singleton I)] at hcj; cases hcj
    · rw [Subcube.ofVertexSet_apply_of_notMem (Set.notMem_singleton_iff.mpr hjI),
        Option.some.injEq] at hcj
      exact hcj ▸ hx₂ j hjI
  rw [hset]

/-- The class of all $X_I$-edges of the unit $n$-cube $Q_n$ parallel to coordinate axis `I`. -/
def coordEdges (n : ℕ) (I : Fin n) : Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {F | IsCoordEdge n I F}

/-- Definitional expansion of `coordEdges`. -/
theorem coordEdges_def (n : ℕ) (I : Fin n) :
    coordEdges n I = {F | IsCoordEdge n I F} := by rfl

@[simp, grind =]
theorem mem_coordEdges_iff {n : ℕ} {I : Fin n} {F : Set (EuclideanSpace ℝ (Fin n))} :
    F ∈ coordEdges n I ↔ IsCoordEdge n I F := Iff.rfl

private def freeSetSingletonEquiv {n : ℕ} (I : Fin n) :
    {c : Subcube (Fin n) // c.freeSet = {I}} ≃ ({j : Fin n // j ≠ I} → Bool) where
  toFun c j := c.1.lowerVertex j.1
  invFun g :=
    ⟨⟨fun j ↦ if hj : j = I then none else some (g ⟨j, hj⟩)⟩, by
      ext j; by_cases hj : j = I <;> simp [hj]⟩
  left_inv c := Subtype.ext <| Subcube.ext fun j ↦ by
    simp only [Subcube.coe_mk]
    split_ifs with hj
    · rw [hj]; exact (Subcube.mem_freeSet_iff.mp (c.2.symm ▸ Set.mem_singleton I)).symm
    · have hni : j ∉ c.1.freeSet := by simp [c.2, hj]
      rw [Subcube.mem_freeSet_iff] at hni
      cases hcj : c.1 j with
      | none => exact absurd hcj hni
      | some b => simp [Subcube.lowerVertex_apply, hcj]
  right_inv g := funext fun ⟨j, hj⟩ ↦ by simp [hj]

/-- Each coordinate class `coordEdges n I` contains `2 ^ (n - 1)` parallel $X_I$-edges. -/
theorem ncard_coordEdges (n : ℕ) (I : Fin n) : (coordEdges n I).ncard = 2 ^ (n - 1) := by
  have himg : coordEdges n I = subcubeGeom '' {c : Subcube (Fin n) | c.freeSet = {I}} := by
    ext F
    simp only [mem_coordEdges_iff, isCoordEdge_iff_exists_freeSet_eq_singleton, Set.mem_image,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨c, hc, hF⟩ ↦ ⟨c, hc, hF.symm⟩, fun ⟨c, hc, hF⟩ ↦ ⟨c, hc, hF.symm⟩⟩
  rw [himg, Set.ncard_image_of_injective _ (subcubeGeom_injective n), Set.ncard_ofPred]
  change Nat.card {c : Subcube (Fin n) // c.freeSet = {I}} = 2 ^ (n - 1)
  rw [Nat.card_congr (freeSetSingletonEquiv I), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- In the $3$-dimensional cube $Q_3$, each coordinate class contains `4` parallel edges. -/
theorem ncard_coordEdges_three (I : Fin 3) : (coordEdges 3 I).ncard = 4 := by
  rw [ncard_coordEdges]; norm_num

/-- Distinct coordinate axes determine pairwise disjoint classes of edges of $Q_n$. -/
theorem pairwise_disjoint_coordEdges (n : ℕ) : Pairwise (Disjoint on coordEdges n) := by
  intro I J hIJ
  change Disjoint (coordEdges n I) (coordEdges n J)
  rw [Set.disjoint_left]
  intro F hFI hFJ
  rw [mem_coordEdges_iff, isCoordEdge_iff_exists_freeSet_eq_singleton] at hFI hFJ
  obtain ⟨c₁, hc₁, rfl⟩ := hFI
  obtain ⟨c₂, hc₂, heq⟩ := hFJ
  obtain rfl : c₁ = c₂ := subcubeGeom_injective n heq
  exact hIJ (Set.singleton_eq_singleton_iff.mp (hc₁.symm.trans hc₂))

/-- The `n` coordinate edge classes `coordEdges n I` cover `hFaces n 1`. -/
theorem iUnion_coordEdges_eq_hFaces_one (n : ℕ) :
    (⋃ I : Fin n, coordEdges n I) = hFaces n 1 := by
  ext F
  simp only [Set.mem_iUnion, mem_coordEdges_iff, isCoordEdge_iff_exists_freeSet_eq_singleton,
    mem_hFaces_iff, isHFace_iff_exists_subcube]
  refine ⟨fun ⟨I, c, hfree, hF⟩ ↦ ⟨c, by rw [Subcube.dim_def, hfree, Set.ncard_singleton], hF⟩,
    fun ⟨c, hdim, hF⟩ ↦ ?_⟩
  rw [Subcube.dim_def, Set.ncard_eq_one] at hdim
  obtain ⟨I, hfree⟩ := hdim
  exact ⟨I, c, hfree, hF⟩

/-- For `1 ≤ n`, the number of $(n - 1)$-faces (facets) of $Q_n$ is `2 * n`. -/
theorem ncard_facets {n : ℕ} (hn : 1 ≤ n) : (hFaces n (n - 1)).ncard = 2 * n := by
  rw [ncard_hFaces (Nat.sub_le n 1), Nat.sub_sub_self hn, pow_one,
    ← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn, Nat.choose_one_right]

/-- The $X_I$-facet of $Q_n$ obtained by fixing coordinate `I : Fin n` to `0` (`b = false`) or `1`
(`b = true`). -/
def coordFacet (n : ℕ) (I : Fin n) (b : Bool) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ unitHypercube n | x I = if b then 1 else 0}

/-- Definitional expansion of `coordFacet`. -/
theorem coordFacet_def (n : ℕ) (I : Fin n) (b : Bool) :
    coordFacet n I b = {x ∈ unitHypercube n | x I = if b then 1 else 0} := by rfl

@[simp, grind =]
theorem mem_coordFacet_iff {n : ℕ} {I : Fin n} {b : Bool} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordFacet n I b ↔ x ∈ unitHypercube n ∧ x I = if b then 1 else 0 := Iff.rfl

/-- `coordFacet n I b` equals `subcubeGeom ((⊤ : Subcube (Fin n)).facet I b)`. -/
theorem coordFacet_eq_subcubeGeom_facet (n : ℕ) (I : Fin n) (b : Bool) :
    coordFacet n I b = subcubeGeom ((⊤ : Subcube (Fin n)).facet I b) := by
  ext x
  rw [mem_coordFacet_iff, mem_subcubeGeom_iff]
  refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, fun j b' hfj ↦ ?_⟩,
    fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, hx₂ I b (Subcube.facet_apply_self ⊤ I b)⟩⟩
  by_cases hjI : j = I
  · subst hjI; rw [Subcube.facet_apply_self, Option.some.injEq] at hfj; exact hfj ▸ hx₂
  · rw [Subcube.facet_apply_of_ne hjI, Subcube.top_apply] at hfj; cases hfj

/-- The two parallel $X_I$-facets `coordFacet n I false` and `coordFacet n I true` are
distinct. -/
theorem coordFacet_false_ne_true (n : ℕ) (I : Fin n) :
    coordFacet n I false ≠ coordFacet n I true := by
  rw [coordFacet_eq_subcubeGeom_facet, coordFacet_eq_subcubeGeom_facet]
  intro h
  have hI := congrArg (fun c : Subcube (Fin n) ↦ c I) (subcubeGeom_injective n h)
  simp at hI

/-- Every coordinate facet `coordFacet n I b` is an $(n - 1)$-face of $Q_n$. -/
theorem isHFace_coordFacet (n : ℕ) (I : Fin n) (b : Bool) :
    IsHFace n (n - 1) (coordFacet n I b) :=
  isHFace_iff_exists_subcube.mpr
    ⟨(⊤ : Subcube (Fin n)).facet I b, PaperLib.Subcube.dim_facet_top I b,
      coordFacet_eq_subcubeGeom_facet n I b⟩

/-- Every coordinate facet `coordFacet n I b` is isometric to `unitHypercube (n - 1)`. -/
noncomputable def coordFacetIsometryEquivUnitHypercube (n : ℕ) (I : Fin n) (b : Bool) :
    coordFacet n I b ≃ᵢ unitHypercube (n - 1) :=
  IsHFace.isometryEquivUnitHypercube (isHFace_coordFacet n I b)

/-- For `1 ≤ n`, the $(n - 1)$-faces of $Q_n$ are precisely the `n` pairs of parallel coordinate
facets `{coordFacet n I false, coordFacet n I true}`. -/
theorem hFaces_sub_one_eq_iUnion_coordFacet {n : ℕ} (hn : 1 ≤ n) :
    hFaces n (n - 1) = ⋃ I : Fin n, {coordFacet n I false, coordFacet n I true} := by
  ext F
  simp only [mem_hFaces_iff, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hF
    obtain ⟨c, hdim, rfl⟩ := isHFace_iff_exists_subcube.mp hF
    have hc : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
    have hcompl_card : hc.freeFinsetᶜ.card = 1 := by
      have hsum : hc.freeFinsetᶜ.card + hc.freeFinset.card = n := by simp [Fintype.card_fin]
      rw [hc.card_freeFinset, hdim] at hsum; omega
    obtain ⟨I, hI⟩ := Finset.card_eq_one.mp hcompl_card
    have hI_not : I ∉ hc.freeFinset :=
      Finset.mem_compl.mp (hI ▸ Finset.mem_singleton_self I)
    rw [Subcube.mem_freeFinset_iff hc] at hI_not
    cases hcI : c I with
    | none => exact absurd hcI hI_not
    | some b =>
      have hc_eq : c = (⊤ : Subcube (Fin n)).facet I b := by
        ext j
        by_cases hjI : j = I
        · subst hjI; rw [hcI, Subcube.facet_apply_self]
        · have hj_free : j ∈ hc.freeFinset := Finset.notMem_compl.mp (by simp [hI, hjI])
          rw [(Subcube.mem_freeFinset_iff hc).mp hj_free, Subcube.facet_apply_of_ne hjI,
            Subcube.top_apply]
      rw [hc_eq, ← coordFacet_eq_subcubeGeom_facet]
      cases b
      · exact ⟨I, Or.inl rfl⟩
      · exact ⟨I, Or.inr rfl⟩
  · rintro ⟨I, rfl | rfl⟩
    · exact isHFace_coordFacet n I false
    · exact isHFace_coordFacet n I true

/-- Translating the lower $X_I$-facet `coordFacet n I false` by the unit basis vector
`EuclideanSpace.single I (1 : ℝ)` yields the parallel upper $X_I$-facet `coordFacet n I true`. -/
theorem translate_coordFacet_false_eq_true (n : ℕ) (I : Fin n) :
    (· + EuclideanSpace.single I (1 : ℝ)) '' coordFacet n I false = coordFacet n I true := by
  ext y
  simp only [Set.mem_image, mem_coordFacet_iff, mem_unitHypercube_iff]
  constructor
  · rintro ⟨x, ⟨hx_unit, hxI⟩, rfl⟩
    refine ⟨fun j ↦ ?_, by simp [hxI]⟩
    by_cases hjI : j = I
    · subst hjI; simp [hxI]
    · simp [hjI, hx_unit j]
  · rintro ⟨hy_unit, hyI⟩
    refine ⟨y - EuclideanSpace.single I (1 : ℝ), ⟨fun j ↦ ?_, by simp [hyI]⟩,
      sub_add_cancel _ _⟩
    by_cases hjI : j = I
    · subst hjI; simp [hyI]
    · simp [hjI, hy_unit j]

/-- The concrete lower $X_2$-facet $J \times \{0\} \times J \times J \times J \times J \times J$
of the unit $7$-cube $Q_7$. -/
def exampleX2FacetFalse : Set (EuclideanSpace ℝ (Fin 7)) :=
  {x | x 0 ∈ unitSegment ∧ x 1 = 0 ∧ x 2 ∈ unitSegment ∧ x 3 ∈ unitSegment ∧
    x 4 ∈ unitSegment ∧ x 5 ∈ unitSegment ∧ x 6 ∈ unitSegment}

/-- Definitional expansion of `exampleX2FacetFalse`. -/
theorem exampleX2FacetFalse_def :
    exampleX2FacetFalse =
      {x : EuclideanSpace ℝ (Fin 7) | x 0 ∈ unitSegment ∧ x 1 = 0 ∧ x 2 ∈ unitSegment ∧
        x 3 ∈ unitSegment ∧ x 4 ∈ unitSegment ∧ x 5 ∈ unitSegment ∧ x 6 ∈ unitSegment} := by
  rfl

@[simp, grind =]
theorem mem_exampleX2FacetFalse_iff {x : EuclideanSpace ℝ (Fin 7)} :
    x ∈ exampleX2FacetFalse ↔
      x 0 ∈ unitSegment ∧ x 1 = 0 ∧ x 2 ∈ unitSegment ∧ x 3 ∈ unitSegment ∧
        x 4 ∈ unitSegment ∧ x 5 ∈ unitSegment ∧ x 6 ∈ unitSegment := Iff.rfl

/-- The concrete upper $X_2$-facet $J \times \{1\} \times J \times J \times J \times J \times J$
of the unit $7$-cube $Q_7$. -/
def exampleX2FacetTrue : Set (EuclideanSpace ℝ (Fin 7)) :=
  {x | x 0 ∈ unitSegment ∧ x 1 = 1 ∧ x 2 ∈ unitSegment ∧ x 3 ∈ unitSegment ∧
    x 4 ∈ unitSegment ∧ x 5 ∈ unitSegment ∧ x 6 ∈ unitSegment}

/-- Definitional expansion of `exampleX2FacetTrue`. -/
theorem exampleX2FacetTrue_def :
    exampleX2FacetTrue =
      {x : EuclideanSpace ℝ (Fin 7) | x 0 ∈ unitSegment ∧ x 1 = 1 ∧ x 2 ∈ unitSegment ∧
        x 3 ∈ unitSegment ∧ x 4 ∈ unitSegment ∧ x 5 ∈ unitSegment ∧ x 6 ∈ unitSegment} := by
  rfl

@[simp, grind =]
theorem mem_exampleX2FacetTrue_iff {x : EuclideanSpace ℝ (Fin 7)} :
    x ∈ exampleX2FacetTrue ↔
      x 0 ∈ unitSegment ∧ x 1 = 1 ∧ x 2 ∈ unitSegment ∧ x 3 ∈ unitSegment ∧
        x 4 ∈ unitSegment ∧ x 5 ∈ unitSegment ∧ x 6 ∈ unitSegment := Iff.rfl

/-- The concrete facet `exampleX2FacetFalse` equals `coordFacet 7 1 false`. -/
theorem exampleX2FacetFalse_eq_coordFacet : exampleX2FacetFalse = coordFacet 7 1 false := by
  ext x
  simp only [mem_exampleX2FacetFalse_iff, mem_coordFacet_iff, mem_unitHypercube_iff,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6⟩ ↦ ⟨fun i ↦ ?_, hx1⟩,
    fun ⟨h, hx1⟩ ↦ ⟨h 0, hx1, h 2, h 3, h 4, h 5, h 6⟩⟩
  fin_cases i <;> first | exact hx1 ▸ zero_mem_unitSegment | assumption

/-- The concrete facet `exampleX2FacetTrue` equals `coordFacet 7 1 true`. -/
theorem exampleX2FacetTrue_eq_coordFacet : exampleX2FacetTrue = coordFacet 7 1 true := by
  ext x
  simp only [mem_exampleX2FacetTrue_iff, mem_coordFacet_iff, mem_unitHypercube_iff, ↓reduceIte]
  refine ⟨fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6⟩ ↦ ⟨fun i ↦ ?_, hx1⟩,
    fun ⟨h, hx1⟩ ↦ ⟨h 0, hx1, h 2, h 3, h 4, h 5, h 6⟩⟩
  fin_cases i <;> first | exact hx1 ▸ one_mem_unitSegment | assumption

/-- Verification that `J × {0} × J × J × J × J × J` is a $6$-face of $Q_7$. -/
theorem isHFace_exampleX2FacetFalse : IsHFace 7 6 exampleX2FacetFalse :=
  exampleX2FacetFalse_eq_coordFacet ▸ isHFace_coordFacet 7 1 false

/-- Verification that `J × {1} × J × J × J × J × J` is a $6$-face of $Q_7$. -/
theorem isHFace_exampleX2FacetTrue : IsHFace 7 6 exampleX2FacetTrue :=
  exampleX2FacetTrue_eq_coordFacet ▸ isHFace_coordFacet 7 1 true

/-- Translating `exampleX2FacetFalse` by `EuclideanSpace.single 1 (1 : ℝ)` gives
`exampleX2FacetTrue`. -/
theorem translate_exampleX2FacetFalse_eq_true :
    (· + EuclideanSpace.single 1 (1 : ℝ)) '' exampleX2FacetFalse = exampleX2FacetTrue := by
  rw [exampleX2FacetFalse_eq_coordFacet, exampleX2FacetTrue_eq_coordFacet,
    translate_coordFacet_false_eq_true]

end VerticesEdgesFacets

section VertexAdjacency

/-- Undirected adjacency of two Boolean vertices of $Q_n$, defined as adjacency in
`SimpleGraph.hypercubeGraph n` (differing at a single coordinate). -/
def VertexAdj {n : ℕ} (u v : Fin n → Bool) : Prop := (SimpleGraph.hypercubeGraph n).Adj u v

/-- Definitional expansion of `VertexAdj`. -/
theorem vertexAdj_def {n : ℕ} (u v : Fin n → Bool) :
    VertexAdj u v = (SimpleGraph.hypercubeGraph n).Adj u v := by rfl

@[simp, grind =]
theorem vertexAdj_iff {n : ℕ} {u v : Fin n → Bool} :
    VertexAdj u v ↔ (SimpleGraph.hypercubeGraph n).Adj u v := Iff.rfl

/-- `VertexAdj` is decidable. -/
instance instDecidableRelVertexAdj {n : ℕ} : DecidableRel (@VertexAdj n) :=
  inferInstanceAs (DecidableRel (SimpleGraph.hypercubeGraph n).Adj)

/-- Two vertices of $Q_n$ are adjacent if and only if they differ at a unique coordinate. -/
theorem vertexAdj_iff_existsUnique_ne {n : ℕ} {u v : Fin n → Bool} :
    VertexAdj u v ↔ ∃! I : Fin n, u I ≠ v I :=
  SimpleGraph.hypercubeGraph_adj_iff_existsUnique

/-- Vertex adjacency is symmetric. -/
theorem vertexAdj_symm {n : ℕ} {u v : Fin n → Bool} (h : VertexAdj u v) : VertexAdj v u := h.symm

/-- Two vertices of $Q_n$ are adjacent if and only if the Euclidean distance between their
realizations `vertexPoint u` and `vertexPoint v` equals `1`. -/
theorem vertexAdj_iff_dist_eq_one {n : ℕ} {u v : Fin n → Bool} :
    VertexAdj u v ↔ dist (vertexPoint u) (vertexPoint v) = 1 := by
  rw [vertexAdj_def, SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one,
    ← sq_eq_sq₀ dist_nonneg zero_le_one, one_pow, dist_vertexPoint_sq, Nat.cast_eq_one]

/-- Every vertex of $Q_n$ is adjacent to `n` other vertices in `SimpleGraph.hypercubeGraph n`. -/
theorem card_neighborFinset_hypercubeGraph {n : ℕ} (v : Fin n → Bool) :
    ((SimpleGraph.hypercubeGraph n).neighborFinset v).card = n := by
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_hypercubeGraph]

/-- Set-cardinality form of vertex degree: `{u : Fin n → Bool | VertexAdj v u}.ncard = n`. -/
theorem ncard_vertexAdj {n : ℕ} (v : Fin n → Bool) :
    {u : Fin n → Bool | VertexAdj v u}.ncard = n := by
  have hcoe : {u : Fin n → Bool | VertexAdj v u} =
      ((SimpleGraph.hypercubeGraph n).neighborFinset v : Set (Fin n → Bool)) := by
    ext u; simp [vertexAdj_iff]
  rw [hcoe, Set.ncard_coe_finset, card_neighborFinset_hypercubeGraph]

/-- Vertex adjacency is irreflexive. -/
theorem not_vertexAdj_self {n : ℕ} (v : Fin n → Bool) : ¬ VertexAdj v v :=
  (SimpleGraph.hypercubeGraph n).loopless.irrefl v

/-- For `1 ≤ n`, vertex adjacency is not a transitive relation (`¬ IsTrans`). -/
theorem not_isTrans_vertexAdj {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsTrans (Fin n → Bool) (@VertexAdj n) := by
  intro htrans
  let i₀ : Fin n := ⟨0, hn⟩
  let u : Fin n → Bool := fun _ ↦ false
  have hadj : VertexAdj u (Function.update u i₀ true) :=
    SimpleGraph.adj_hypercubeGraph_update u i₀ Bool.false_ne_true.symm
  exact not_vertexAdj_self u (htrans.trans _ _ _ hadj hadj.symm)

/-- Explicit non-transitivity witness for `VertexAdj` whenever `1 ≤ n`. -/
theorem exists_vertexAdj_not_trans {n : ℕ} (hn : 1 ≤ n) :
    ∃ u v w : Fin n → Bool, VertexAdj u v ∧ VertexAdj v w ∧ ¬ VertexAdj u w := by
  let i₀ : Fin n := ⟨0, hn⟩
  let u : Fin n → Bool := fun _ ↦ false
  have hadj : VertexAdj u (Function.update u i₀ true) :=
    SimpleGraph.adj_hypercubeGraph_update u i₀ Bool.false_ne_true.symm
  exact ⟨u, Function.update u i₀ true, u, hadj, hadj.symm, not_vertexAdj_self u⟩

/-- Vertex adjacency is never an equivalence relation on `Fin n → Bool`. -/
theorem not_equivalence_vertexAdj (n : ℕ) : ¬ Equivalence (@VertexAdj n) :=
  fun heq ↦ not_vertexAdj_self (fun _ ↦ false) (heq.refl _)

/-- Every $1$-face `F ∈ hFaces n 1` contains `vertexPoint w` for two adjacent vertices `u` and `v`
and no other vertices of $Q_n$. -/
theorem exists_vertexAdj_pair_of_mem_hFaces_one {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : F ∈ hFaces n 1) :
    ∃ u v : Fin n → Bool, VertexAdj u v ∧ {w : Fin n → Bool | vertexPoint w ∈ F} = {u, v} := by
  obtain ⟨c, hdim, rfl⟩ := isHFace_iff_exists_subcube.mp (mem_hFaces_iff.mp hF)
  have hedge := (PaperLib.Subcube.dimOneEquivEdgeFinset n ⟨c, hdim⟩).2
  rw [PaperLib.Subcube.coe_dimOneEquivEdgeFinset_apply, SimpleGraph.mem_edgeFinset] at hedge
  refine ⟨c.lowerVertex, c.upperVertex, vertexAdj_iff.mpr hedge, ?_⟩
  ext w
  rw [Set.mem_ofPred_eq, vertexPoint_mem_subcubeGeom_iff,
    PaperLib.Subcube.verts_eq_pair_of_dim_eq_one hdim]

/-- Every $1$-face `F ∈ hFaces n 1` contains `vertexPoint w` for `2` vertices
`w : Fin n → Bool`. -/
theorem ncard_incident_vertices_of_mem_hFaces_one {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : F ∈ hFaces n 1) :
    {w : Fin n → Bool | vertexPoint w ∈ F}.ncard = 2 := by
  obtain ⟨u, v, hadj, hset⟩ := exists_vertexAdj_pair_of_mem_hFaces_one hF
  rw [hset, Set.ncard_pair hadj.ne]

/-- Any two distinct vertices `u` and `v` incident to the same $1$-face `F ∈ hFaces n 1` are
adjacent (`VertexAdj u v`). -/
theorem vertexAdj_of_mem_hFaces_one {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : F ∈ hFaces n 1) {u v : Fin n → Bool} (huv : u ≠ v)
    (hu : vertexPoint u ∈ F) (hv : vertexPoint v ∈ F) :
    VertexAdj u v := by
  obtain ⟨u₀, v₀, hadj, hset⟩ := exists_vertexAdj_pair_of_mem_hFaces_one hF
  have hu' : u ∈ ({u₀, v₀} : Set (Fin n → Bool)) := hset ▸ hu
  have hv' : v ∈ ({u₀, v₀} : Set (Fin n → Bool)) := hset ▸ hv
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
  · exact absurd rfl huv
  · exact hadj
  · exact hadj.symm
  · exact absurd rfl huv

/-- For a $1$-face `F ∈ hFaces n 1` joining distinct incident vertices `u` and `v`, `F` belongs to
`coordEdges n I` if and only if `I` is the unique coordinate with `u I ≠ v I`. -/
theorem mem_coordEdges_iff_coord_ne {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : F ∈ hFaces n 1) {u v : Fin n → Bool} (huv : u ≠ v)
    (hu : vertexPoint u ∈ F) (hv : vertexPoint v ∈ F) (I : Fin n) :
    F ∈ coordEdges n I ↔ u I ≠ v I := by
  have hadj : VertexAdj u v := vertexAdj_of_mem_hFaces_one hF huv hu hv
  obtain ⟨c, hdim, rfl⟩ := isHFace_iff_exists_subcube.mp (mem_hFaces_iff.mp hF)
  rw [vertexPoint_mem_subcubeGeom_iff] at hu hv
  rw [mem_coordEdges_iff, isCoordEdge_iff_exists_freeSet_eq_singleton]
  constructor
  · rintro ⟨c', hfree, heq⟩
    obtain rfl : c = c' := subcubeGeom_injective n heq
    intro heqI
    obtain ⟨J, hJne, _⟩ := vertexAdj_iff_existsUnique_ne.mp hadj
    have hJI : J ≠ I := fun h ↦ hJne (h ▸ heqI)
    have hJnot : J ∉ c.freeSet := by simp [hfree, hJI]
    rw [Subcube.mem_freeSet_iff] at hJnot
    cases hcJ : c J with
    | none => exact absurd hcJ hJnot
    | some b =>
      exact hJne ((Subcube.mem_verts_iff.mp hu J b hcJ).trans
        (Subcube.mem_verts_iff.mp hv J b hcJ).symm)
  · intro hneI
    refine ⟨c, ?_, rfl⟩
    have hI_free : I ∈ c.freeSet := by
      rw [Subcube.mem_freeSet_iff]
      cases hcI : c I with
      | none => rfl
      | some b =>
        exact absurd ((Subcube.mem_verts_iff.mp hu I b hcI).trans
          (Subcube.mem_verts_iff.mp hv I b hcI).symm) hneI
    rw [Subcube.dim_def, Set.ncard_eq_one] at hdim
    obtain ⟨J, hJ⟩ := hdim
    exact (Set.mem_singleton_iff.mp (hJ ▸ hI_free)) ▸ hJ

end VertexAdjacency

end Papers.arxiv_2409_10730
