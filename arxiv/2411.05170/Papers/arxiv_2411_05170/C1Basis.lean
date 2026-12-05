module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grošelj, Hendrik Speleers, "Using
   Geometric Symmetries to Achieve Super-Smoothness for Cubic Powell-Sabin Splines",
   arXiv:2411.05170 (v1), https://arxiv.org/abs/2411.05170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2411_05170.C1Spline
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
/-!
# The $C^1$ Cubic Powell--Sabin B-Spline Basis and Dimension Formula
Formalizes Section 2.3 of Grošelj and Speleers (`arXiv:2411.05170v1`):
10-ordinate Bézier reconstruction (`reconstructC1Spline`), isomorphism `c1SplineEquivDual`,
dimension formula $\dim \mathbb{S}_3^1(\Delta_{\mathrm{PS}}) = 3|V| + 4|E|$
(`finrank_c1SplineSpace`), B-spline basis $\mathcal{S} = \{B_{i,r}^v, B_{i,j,k}^t, B_{i,j}^e\}$,
Theorem 2 (`th_c1_basis`), nonnegativity (`c1Basis_nonneg`), partition of unity
(`sum_c1Basis_eq_one`), and local support.
- **Main declarations**: `bezierOrd000`--`bezierOrd222`, `bezierTensor`,
  `piecePoly_blossom_eq_bezierTensor`, `reconstructC1Spline`, `c1SplineEquivDual`,
  `finrank_c1SplineSpace`, `c1BasisVertex`, `c1BasisSubTri`, `c1BasisBdryEdge`, `c1Basis`,
  `c1BasisModuleBasis`, `th_c1_basis`, `th_c1_basis_unique`, `c1Basis_nonneg`,
  `sum_c1Basis_eq_one`, `c1BasisVertex_eq_zero_of_notMem`, `c1BasisSubTri_eq_zero_of_notMem`,
  `c1BasisBdryEdge_eq_zero_of_notMem`.
- **Source correspondence**: `ps3_symmetries.tex`
  (`arXiv:2411.05170v1`), Section 2.3 (`\label{sec:c1_basis}`, lines 208, 239--327).
- **Source discrepancies**: None.
-/
public section
open Filter Set
open scoped Topology
namespace Papers.arxiv_2411_05170
/-- Abbreviation for the Euclidean plane $\mathbb{R}^2$. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)
private lemma vec3_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private lemma sum_fin3_vec {M : Type*} [AddCommMonoid M] (a b c : M) :
    ∑ m : Fin 3, ![a, b, c] m = a + b + c := by rw [Fin.sum_univ_three]; rfl
private lemma sum_fin3_smul {M V : Type*} [Semiring M] [AddCommMonoid V] [Module M V]
    (a b c : M) (u v w : V) :
    ∑ m : Fin 3, ![a, b, c] m • ![u, v, w] m = a • u + b • v + c • w := by
  rw [Fin.sum_univ_three]; rfl
private lemma sum_fin3_perm {M : Type*} [AddCommMonoid M] (f : Fin 3 → M)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ m : Fin 3, f m = f i + f j + f k := by
  have hk : Finset.erase (Finset.erase Finset.univ i) j = {k} := by
    ext m; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true]
    revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    hk, Finset.sum_singleton, add_assoc]
private lemma aff_third_step (a b : E2) :
    a + (3 : ℝ) • (((2 / 3 : ℝ) • a + (1 / 3 : ℝ) • b) - a) = b := by module
/-! ### 1. Subtriangle Permutations and 10-Ordinate Bézier Reconstruction -/
section BezierReconstruction
variable {ι : Type*} [Fintype ι] {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)
/-- Swap the oriented macro-edge `(i, j) ↦ (j, i)` of a subtriangle index. -/
@[expose] def subTriSwap (p : SubTriIdx) : SubTriIdx := ⟨(p.1.2, p.1.1), p.2.symm⟩
/-- Switch across the radial interior edge `(i, j) ↦ (i, k)` of a subtriangle index. -/
@[expose] def subTriAdj (p : SubTriIdx) : SubTriIdx :=
  ⟨(p.1.1, otherIdx p), (otherIdx_ne_fst p).symm⟩
/-- Canonical subtriangle index `(m, m + 1)` starting at vertex `m : Fin 3`. -/
@[expose] def subTriCanon (m : Fin 3) : SubTriIdx := ⟨(m, m + 1), by fin_cases m <;> decide⟩
@[simp] theorem subTriSwap_swap (p : SubTriIdx) : subTriSwap (subTriSwap p) = p := by ext1; rfl
@[simp] theorem subTriAdj_adj (p : SubTriIdx) : subTriAdj (subTriAdj p) = p := by
  rcases p with ⟨⟨i, j⟩, hij⟩; revert hij; fin_cases i <;> fin_cases j <;> decide
/-- First macro-triangle vertex of Powell--Sabin subtriangle `a`. -/
noncomputable abbrev psPt0 (F : ι → Affine.Triangle ℝ E2) (a : ι × SubTriIdx) : E2 :=
  (F a.1).points a.2.1.1
/-- Second macro-triangle vertex of Powell--Sabin subtriangle `a`. -/
noncomputable abbrev psPt1 (F : ι → Affine.Triangle ℝ E2) (a : ι × SubTriIdx) : E2 :=
  (F a.1).points a.2.1.2
/-- Macro-triangle edge associated with Powell--Sabin subtriangle `a`. -/
noncomputable abbrev psEdge (F : ι → Affine.Triangle ℝ E2) (a : ι × SubTriIdx) : Sym2 E2 :=
  s(psPt0 F a, psPt1 F a)
/-- Edge split point on the macro-triangle edge of Powell--Sabin subtriangle `a`. -/
noncomputable abbrev psMid (a : ι × SubTriIdx) : E2 := Δ.edgeSplit (psEdge F a)
/-- Oriented edge split ratio along `(v_i, v_j)` of subtriangle `(t, p)`. -/
noncomputable abbrev psLam (t : ι) (p : SubTriIdx) : ℝ :=
  Δ.edgeSplitRatio (psPt0 F (t, p)) (psPt1 F (t, p))
omit [Fintype ι] in
private lemma psEdge_mem_triEdgeSet (F : ι → Affine.Triangle ℝ E2) (a : ι × SubTriIdx) :
    psEdge F a ∈ SimplexSpline.triEdgeSet (F a.1) := SimplexSpline.edge_mem_triEdgeSet_of_ne _ a.2.2
private lemma psEdge_mem_triEdges (a : ι × SubTriIdx) : psEdge F a ∈ SimplexSpline.triEdges F :=
  (SimplexSpline.mem_triEdges_iff F).mpr ⟨a.1, psEdge_mem_triEdgeSet F a⟩
/-- First macro-triangle vertex of Powell--Sabin subtriangle `a`. -/
@[expose] noncomputable def psVert (a : ι × SubTriIdx) : SimplexSpline.triVertices F :=
  ⟨psPt0 F a, SimplexSpline.point_mem_triVertices F a.1 a.2.1.1⟩
private lemma otherIdx_subTriAdj (p : SubTriIdx) : otherIdx (subTriAdj p) = p.1.2 := by
  rcases p with ⟨⟨i, j⟩, hij⟩; revert hij; fin_cases i <;> fin_cases j <;> decide
private lemma subTriIdx_eq_canon_or_adj (p : SubTriIdx) :
    p = subTriCanon p.1.1 ∨ p = subTriAdj (subTriCanon p.1.1) := by
  rcases p with ⟨⟨i, j⟩, hij⟩; revert hij; fin_cases i <;> fin_cases j <;> decide
private lemma triVertexSet_eq_triple (T : Affine.Triangle ℝ E2) (p : SubTriIdx) :
    SimplexSpline.triVertexSet T = {T.points p.1.1, T.points p.1.2, T.points (otherIdx p)} := by
  ext z; simp only [SimplexSpline.mem_triVertexSet_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases h with rfl | rfl | rfl
    · rcases fin_three_eq_of_subTriIdx p 0 with h | h | h <;> simp [h]
    · rcases fin_three_eq_of_subTriIdx p 1 with h | h | h <;> simp [h]
    · rcases fin_three_eq_of_subTriIdx p 2 with h | h | h <;> simp [h]
  · rintro (rfl | rfl | rfl) <;>
      exact (SimplexSpline.mem_triVertexSet_iff T).mp (SimplexSpline.point_mem_triVertexSet T _)
private lemma inv_aff_comb {a b m : E2} {r : ℝ} (hr : r ≠ 0) (hm : m = (1 - r) • a + r • b) :
    b = (1 - 1 / r) • a + (1 / r) • m := by
  rw [hm]; ext c; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hr]; ring
private lemma triSplit_snd_vertex_comb (t : ι) (p : SubTriIdx) :
    let γ := Δ.triSplitBary t;
    (F t).points p.1.2 = (-γ p.1.1 / γ p.1.2) • (F t).points p.1.1 +
      (1 / γ p.1.2) • Δ.triSplit t + (-γ (otherIdx p) / γ p.1.2) • (F t).points (otherIdx p) := by
  dsimp only; have hγ := (Δ.triSplitBary_pos t p.1.2).ne'
  have hsplit := (Δ.sum_triSplitBary_smul t).symm
  rw [sum_fin3_perm _ p.2 (otherIdx_ne_fst p).symm (otherIdx_ne_snd p).symm] at hsplit; rw [hsplit]
  ext c; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hγ]; ring
private lemma triSplit_snd_weights_sum (t : ι) (p : SubTriIdx) :
    let γ := Δ.triSplitBary t;
    -γ p.1.1 / γ p.1.2 + 1 / γ p.1.2 + -γ (otherIdx p) / γ p.1.2 = 1 := by
  dsimp only; have hγ := (Δ.triSplitBary_pos t p.1.2).ne'; have hs := Δ.sum_triSplitBary t
  rw [sum_fin3_perm _ p.2 (otherIdx_ne_fst p).symm (otherIdx_ne_snd p).symm] at hs
  field_simp [hγ]; linarith
/-- Vertex-triangle barycentric combination $\sum_{r=0}^2 \lambda_r^v(x) d_{v,r}$. -/
@[expose] noncomputable def vertexOrd (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (v : SimplexSpline.triVertices F) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ r : Fin 3, triBary (q.tri v) x r * d (.vertex v r)
private lemma vertexOrd_nonneg (q : VertexTriangles Δ) {d : DualIdx F Δ → ℝ}
    (hd : ∀ idx, 0 ≤ d idx) (v : SimplexSpline.triVertices F) {x : E2}
    (hx : x ∈ (q.tri v).closedSimplex) : 0 ≤ vertexOrd Δ q d v x :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg ((mem_closedSimplex_iff_triBary (q.tri v)).mp hx r) (hd _)
private lemma vertexOrd_affine (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (v : SimplexSpline.triVertices F) {κ : Type*} (s : Finset κ) (w : κ → ℝ) (y : κ → E2)
    (hw : ∑ m ∈ s, w m = 1) :
    vertexOrd Δ q d v (∑ m ∈ s, w m • y m) = ∑ m ∈ s, w m * vertexOrd Δ q d v (y m) := by
  simp only [vertexOrd, ← triBaryMap_apply, affineMap_sum_smul _ s w y hw, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
private lemma cubicBlossom_vertex_eval (q : VertexTriangles Δ) (S : C1SplineSpace Δ) {t : ι}
    {p : SubTriIdx} (v : SimplexSpline.triVertices F) (hv : (F t).points p.1.1 = v.1) (x : E2) :
    cubicBlossom (piecePoly Δ S (t, p)) v.1 v.1 (v.1 + (3 : ℝ) • (x - v.1)) =
      vertexOrd Δ q (fun idx ↦ dualFunctional Δ q idx S) v x := by
  let w : Fin 3 → ℝ := fun r ↦ triBary (q.tri v) x r
  have hw1 : ∑ r : Fin 3, w r = 1 := sum_triBary (q.tri v) x
  have hpt : v.1 + (3 : ℝ) • (x - v.1) =
      ∑ r : Fin 3, w r • (v.1 + (3 : ℝ) • ((q.tri v).points r - v.1)) := by
    conv_lhs => rw [(sum_triBary_smul (q.tri v) x).symm, ← one_smul ℝ v.1, ← hw1]
    simp only [Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by module
  rw [hpt, cubicBlossom_sum_smul_thd Finset.univ w _ hw1]
  exact Finset.sum_congr rfl fun r _ ↦ by
    dsimp only; rw [dualFunctional_vertex, betaVertex_eq_of_subTri Δ q v r S hv]
private lemma edgeSplit_snd_comb (a : ι × SubTriIdx) :
    psPt1 F a = (1 - 1 / psLam Δ a.1 a.2) • psPt0 F a + (1 / psLam Δ a.1 a.2) • psMid Δ a :=
  inv_aff_comb (Δ.edgeSplitRatio_pos (psEdge_mem_triEdges a)).ne'
    (Δ.edgeSplit_eq_smul_add_smul (psEdge_mem_triEdges a))
private lemma existsUnique_other_tri {t : ι} {p : SubTriIdx}
    (hnot : s(psPt0 F (t, p), psMid Δ (t, p)) ∉ Δ.psBoundaryEdges) :
    ∃! t' : ι, t' ≠ t ∧ psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F t') := by
  classical
  have hte := psEdge_mem_triEdgeSet F (t, p); have he_tri := psEdge_mem_triEdges (F := F) (t, p)
  have hnb : psEdge F (t, p) ∉ boundaryEdges F := fun hb ↦ hnot
    ((Δ.mem_psBoundaryEdges_iff_of_mem_triEdges he_tri).mpr ⟨hb, Sym2.mem_mk_left _ _⟩)
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp ((mem_interiorEdges_iff_card_attachedTriangles
    Δ.conformal).mp (Finset.mem_sdiff.mpr ⟨he_tri, hnb⟩))
  have pick : ∀ {u w : ι}, u ≠ w → attachedTriangles F (psEdge F (t, p)) = {u, w} → t = u →
      ∃! t', t' ≠ t ∧ psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F t') := by
    rintro u w huw hpair rfl
    refine ⟨w, ⟨huw.symm, mem_attachedTriangles_iff.mp (hpair ▸ by simp)⟩, fun z ⟨hzne, hze⟩ ↦ ?_⟩
    have hzm : z ∈ ({t, w} : Finset ι) := hpair ▸ mem_attachedTriangles_iff.mpr hze
    exact (Finset.mem_insert.mp hzm).resolve_left hzne |> Finset.mem_singleton.mp
  rcases Finset.mem_insert.mp (hset ▸ mem_attachedTriangles_iff.mpr hte) with h | h
  · exact pick hab hset h
  · exact pick hab.symm (hset.trans (Finset.pair_comm a b)) (Finset.mem_singleton.mp h)
private noncomputable def otherTriOfEdge {t : ι} {p : SubTriIdx}
    (hnot : s(psPt0 F (t, p), psMid Δ (t, p)) ∉ Δ.psBoundaryEdges) : ι :=
  Classical.choose (existsUnique_other_tri Δ hnot)
private lemma otherTriOfEdge_spec {t : ι} {p : SubTriIdx}
    (hnot : s(psPt0 F (t, p), psMid Δ (t, p)) ∉ Δ.psBoundaryEdges) :
    otherTriOfEdge Δ hnot ≠ t ∧
      psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F (otherTriOfEdge Δ hnot)) :=
  (Classical.choose_spec (existsUnique_other_tri Δ hnot)).1
private noncomputable def otherSubTriOfEdge {t : ι} {p : SubTriIdx}
    (hnot : s(psPt0 F (t, p), psMid Δ (t, p)) ∉ Δ.psBoundaryEdges) : SubTriIdx :=
  Classical.choose
    (PowellSabinRefinement.existsUnique_subTriIdx_eq _ (otherTriOfEdge_spec Δ hnot).2)
private lemma otherSubTriOfEdge_spec {t : ι} {p : SubTriIdx}
    (hnot : s(psPt0 F (t, p), psMid Δ (t, p)) ∉ Δ.psBoundaryEdges) :
    (F (otherTriOfEdge Δ hnot)).points (otherSubTriOfEdge Δ hnot).1.1 = psPt0 F (t, p) ∧
      (F (otherTriOfEdge Δ hnot)).points (otherSubTriOfEdge Δ hnot).1.2 = psPt1 F (t, p) :=
  (Classical.choose_spec
    (PowellSabinRefinement.existsUnique_subTriIdx_eq _ (otherTriOfEdge_spec Δ hnot).2)).1
/-- Blossom value $\mathcal{B}[S|_{t_{i,j,k}}](v_i, v_j, v_{ij})$ across macro-edge `[v_i, v_j]`. -/
noncomputable def edgeMidBlossom (d : DualIdx F Δ → ℝ) (t : ι) (p : SubTriIdx) : ℝ := by
  classical
  let e' := s(psPt0 F (t, p), psMid Δ (t, p))
  exact if h : e' ∈ Δ.psBoundaryEdges then d (.bdryEdge ⟨e', h⟩)
  else let μ := Δ.triSplitEdgeRatio t (otherTriOfEdge Δ h) (psEdge F (t, p))
    (1 - μ) * d (.subTri (t, p)) + μ * d (.subTri (otherTriOfEdge Δ h, otherSubTriOfEdge Δ h))
private lemma edgeMidBlossom_eq_bdry (d : DualIdx F Δ → ℝ) (t : ι) (p : SubTriIdx)
    (h : s(psPt0 F (t, p), psMid Δ (t, p)) ∈ Δ.psBoundaryEdges) :
    edgeMidBlossom Δ d t p = d (.bdryEdge ⟨_, h⟩) := by classical simp [edgeMidBlossom, h]
private lemma edgeMidBlossom_eq_interior (d : DualIdx F Δ → ℝ) {t t' : ι} (hne : t' ≠ t)
    {p p' : SubTriIdx} (hp1 : (F t').points p'.1.1 = psPt0 F (t, p))
    (hp2 : (F t').points p'.1.2 = psPt1 F (t, p)) :
    edgeMidBlossom Δ d t p =
      (1 - Δ.triSplitEdgeRatio t t' (psEdge F (t, p))) * d (.subTri (t, p)) +
      Δ.triSplitEdgeRatio t t' (psEdge F (t, p)) * d (.subTri (t', p')) := by
  classical
  have hte' : psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F t') := by
    dsimp only [psEdge]; rw [← hp1, ← hp2]; exact psEdge_mem_triEdgeSet F (t', p')
  have hnot : s(psPt0 F (t, p), psMid Δ (t, p)) ∉ Δ.psBoundaryEdges := fun hb ↦ by
    have h1 := (mem_boundaryEdges_iff_card_attachedTriangles Δ.conformal
      (psEdge_mem_triEdges (F := F) (t, p))).mp
      (((Δ.mem_psBoundaryEdges_iff_of_mem_triEdges (psEdge_mem_triEdges (F := F) (t, p))).mp hb).1)
    have hle : ({t, t'} : Finset ι).card ≤ (attachedTriangles F (psEdge F (t, p))).card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨mem_attachedTriangles_iff.mpr
        (psEdge_mem_triEdgeSet F (t, p)), Finset.singleton_subset_iff.mpr
          (mem_attachedTriangles_iff.mpr hte')⟩); rw [Finset.card_pair hne.symm] at hle; omega
  have ht_eq : otherTriOfEdge Δ hnot = t' :=
    (existsUnique_other_tri Δ hnot).unique (otherTriOfEdge_spec Δ hnot) ⟨hne, hte'⟩
  have hp_eq : otherSubTriOfEdge Δ hnot = p' :=
    (PowellSabinRefinement.existsUnique_subTriIdx_eq _ (otherTriOfEdge_spec Δ hnot).2).unique
      (otherSubTriOfEdge_spec Δ hnot) (by subst ht_eq; exact ⟨hp1, hp2⟩)
  simp only [edgeMidBlossom, dite_eq_right hnot, ht_eq, hp_eq]
private lemma edgeMidBlossom_spline (q : VertexTriangles Δ) (S : C1SplineSpace Δ)
    (t : ι) (p : SubTriIdx) :
    cubicBlossom (piecePoly Δ S (t, p)) (psPt0 F (t, p)) (psPt1 F (t, p)) (psMid Δ (t, p)) =
      edgeMidBlossom Δ (fun idx ↦ dualFunctional Δ q idx S) t p := by
  classical
  have hte := psEdge_mem_triEdgeSet F (t, p)
  by_cases hbd : s(psPt0 F (t, p), psMid Δ (t, p)) ∈ Δ.psBoundaryEdges
  · rw [edgeMidBlossom_eq_bdry Δ _ t p hbd, dualFunctional_bdryEdge]
    have hbe := betaBdryEdge_eq_subTriPoly Δ S ⟨s(psPt0 F (t, p), psMid Δ (t, p)), hbd⟩ hte rfl
    rw [subTriPoly_eq_piecePoly Δ S t hte rfl rfl] at hbe; exact hbe.symm
  · let t' := otherTriOfEdge Δ hbd; let p' := otherSubTriOfEdge Δ hbd
    have hne := (otherTriOfEdge_spec Δ hbd).1; have hte' := (otherTriOfEdge_spec Δ hbd).2
    obtain ⟨hp1', hp2'⟩ := otherSubTriOfEdge_spec Δ hbd
    have hvj_aff : psPt1 F (t, p) ∈ affineSpan ℝ ({psPt0 F (t, p), psMid Δ (t, p)} : Set E2) := by
      rw [edgeSplit_snd_comb Δ (t, p), ← AffineMap.lineMap_apply_module]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have h1 : cubicBlossom (piecePoly Δ S (t, p)) (psPt0 F (t, p)) (psPt1 F (t, p))
        (Δ.triSplit t) = betaSubTri Δ (t, p) S := by
      rw [← subTriPoly_eq_piecePoly Δ S t hte rfl rfl, betaSubTri_eq_subTriPoly Δ S t hte rfl rfl]
    have h2 : cubicBlossom (piecePoly Δ S (t, p)) (psPt0 F (t, p)) (psPt1 F (t, p))
        (Δ.triSplit t') = betaSubTri Δ (t', p') S := by
      rw [← subTriPoly_eq_piecePoly Δ S t hte rfl rfl,
        subTriPoly_blossom_eq_other Δ S hne.symm hte hte'
          (left_mem_affineSpan_pair ℝ _ _) hvj_aff]
      have hb' := (betaSubTri_eq_subTriPoly Δ S t' hte' hp1' hp2').symm
      dsimp only [t', p'] at hb' ⊢; exact hb'
    dsimp only [edgeMidBlossom]; rw [dite_eq_right hbd]; simp only [dualFunctional_subTri, psMid]
    rw [Δ.edgeSplit_eq_triSplit_smul_add_smul hne.symm hte hte', cubicBlossom_affine_thd, h1, h2]
/-- Bézier ordinate $b_{000}$ at `(v_i, v_i, v_i)` on subtriangle `(t, p)`. -/
@[expose] noncomputable def bezierOrd000 (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι)
    (p : SubTriIdx) : ℝ := vertexOrd Δ q d (psVert (t, p)) (psPt0 F (t, p))
/-- Bézier ordinate $b_{001}$ at `(v_i, v_i, v_{ij})` on subtriangle `(t, p)`. -/
@[expose] noncomputable def bezierOrd001 (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι)
    (p : SubTriIdx) : ℝ :=
  vertexOrd Δ q d (psVert (t, p)) ((2 / 3 : ℝ) • psPt0 F (t, p) + (1 / 3 : ℝ) • psMid Δ (t, p))
/-- Bézier ordinate $b_{002}$ at `(v_i, v_i, v_{ijk})` on subtriangle `(t, p)`. -/
@[expose] noncomputable def bezierOrd002 (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι)
    (p : SubTriIdx) : ℝ :=
  vertexOrd Δ q d (psVert (t, p)) ((2 / 3 : ℝ) • psPt0 F (t, p) + (1 / 3 : ℝ) • Δ.triSplit t)
/-- Bézier ordinate $b_{011}$ at `(v_i, v_{ij}, v_{ij})` on subtriangle `(t, p)`. -/
@[expose] noncomputable def bezierOrd011 (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι)
    (p : SubTriIdx) : ℝ :=
  (1 - psLam Δ t p) * bezierOrd001 Δ q d t p + psLam Δ t p * edgeMidBlossom Δ d t p
/-- Bézier ordinate $b_{111}$ at `(v_{ij}, v_{ij}, v_{ij})` on subtriangle `(t, p)`. -/
@[expose] noncomputable def bezierOrd111 (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι)
    (p : SubTriIdx) : ℝ :=
  (1 - psLam Δ t p) * bezierOrd011 Δ q d t p + psLam Δ t p * bezierOrd011 Δ q d t (subTriSwap p)
/-- Bézier ordinate $b_{012}$ at `(v_i, v_{ij}, v_{ijk})` on subtriangle `(t, p)`. -/
@[expose] noncomputable def bezierOrd012 (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι)
    (p : SubTriIdx) : ℝ :=
  (1 - psLam Δ t p) * bezierOrd002 Δ q d t p + psLam Δ t p * d (.subTri (t, p))
/-- Bézier ordinate $b_{112}$ at `(v_{ij}, v_{ij}, v_{ijk})` on subtriangle `(t, p)`. -/
@[expose] noncomputable def bezierOrd112 (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι)
    (p : SubTriIdx) : ℝ :=
  (1 - psLam Δ t p) * bezierOrd012 Δ q d t p + psLam Δ t p * bezierOrd012 Δ q d t (subTriSwap p)
/-- Bézier ordinate $b_{022}$ at `(v_i, v_{ijk}, v_{ijk})` on subtriangle `(t, p)`. -/
@[expose] noncomputable def bezierOrd022 (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι)
    (p : SubTriIdx) : ℝ := let γ := Δ.triSplitBary t
  γ p.1.1 * bezierOrd002 Δ q d t p + γ p.1.2 * d (.subTri (t, p)) +
    γ (otherIdx p) * d (.subTri (t, subTriAdj p))
/-- Bézier ordinate $b_{122}$ at `(v_{ij}, v_{ijk}, v_{ijk})` on subtriangle `(t, p)`. -/
@[expose] noncomputable def bezierOrd122 (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι)
    (p : SubTriIdx) : ℝ :=
  (1 - psLam Δ t p) * bezierOrd022 Δ q d t p + psLam Δ t p * bezierOrd022 Δ q d t (subTriSwap p)
/-- Bézier ordinate $b_{222}$ at `(v_{ijk}, v_{ijk}, v_{ijk})` on macro-triangle `t`. -/
@[expose] noncomputable def bezierOrd222 (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι) :
    ℝ := ∑ m : Fin 3, Δ.triSplitBary t m * bezierOrd022 Δ q d t (subTriCanon m)
/-- Full symmetric 3-tensor of Bernstein--Bézier ordinates on `Δ.psTriangle a`. -/
@[expose] noncomputable def bezierTensor (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (a : ι × SubTriIdx) (x y z : Fin 3) : ℝ :=
  match x, y, z with
  | 0, 0, 0 => bezierOrd000 Δ q d a.1 a.2
  | 0, 0, 1 | 0, 1, 0 | 1, 0, 0 => bezierOrd001 Δ q d a.1 a.2
  | 0, 0, 2 | 0, 2, 0 | 2, 0, 0 => bezierOrd002 Δ q d a.1 a.2
  | 0, 1, 1 | 1, 0, 1 | 1, 1, 0 => bezierOrd011 Δ q d a.1 a.2
  | 1, 1, 1 => bezierOrd111 Δ q d a.1 a.2
  | 0, 1, 2 | 0, 2, 1 | 1, 0, 2 | 1, 2, 0 | 2, 0, 1 | 2, 1, 0 => bezierOrd012 Δ q d a.1 a.2
  | 1, 1, 2 | 1, 2, 1 | 2, 1, 1 => bezierOrd112 Δ q d a.1 a.2
  | 0, 2, 2 | 2, 0, 2 | 2, 2, 0 => bezierOrd022 Δ q d a.1 a.2
  | 1, 2, 2 | 2, 1, 2 | 2, 2, 1 => bezierOrd122 Δ q d a.1 a.2
  | 2, 2, 2 => bezierOrd222 Δ q d a.1
private lemma bezierTensor_symm (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (a : ι × SubTriIdx) (x y z : Fin 3) :
    bezierTensor Δ q d a x y z = bezierTensor Δ q d a y x z ∧
      bezierTensor Δ q d a x y z = bezierTensor Δ q d a x z y := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> exact ⟨rfl, rfl⟩
private lemma symm_tensor_eq_of_ten {f g : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hf : ∀ x y z, f x y z = f y x z ∧ f x y z = f x z y)
    (hg : ∀ x y z, g x y z = g y x z ∧ g x y z = g x z y)
    (h000 : f 0 0 0 = g 0 0 0) (h001 : f 0 0 1 = g 0 0 1) (h002 : f 0 0 2 = g 0 0 2)
    (h011 : f 0 1 1 = g 0 1 1) (h111 : f 1 1 1 = g 1 1 1) (h012 : f 0 1 2 = g 0 1 2)
    (h112 : f 1 1 2 = g 1 1 2) (h022 : f 0 2 2 = g 0 2 2) (h122 : f 1 2 2 = g 1 2 2)
    (h222 : f 2 2 2 = g 2 2 2) (x y z : Fin 3) : f x y z = g x y z := by
  have c12 : ∀ a b c, f a b c = f b a c := fun a b c ↦ (hf a b c).1
  have c23 : ∀ a b c, f a b c = f a c b := fun a b c ↦ (hf a b c).2
  have g12 : ∀ a b c, g a b c = g b a c := fun a b c ↦ (hg a b c).1
  have g23 : ∀ a b c, g a b c = g a c b := fun a b c ↦ (hg a b c).2
  fin_cases x <;> fin_cases y <;> fin_cases z <;> dsimp <;> first
    | exact h000 | exact h001 | exact h002 | exact h011 | exact h111 | exact h012 | exact h112
    | exact h022 | exact h122 | exact h222
    | (rw [c23, g23]; first | exact h001 | exact h002 | exact h012 | exact h112)
    | (rw [c12, g12]; first | exact h011 | exact h012 | exact h022 | exact h122)
    | (rw [c12, c23, g12, g23]; first | exact h001 | exact h002 | exact h012 | exact h112)
    | (rw [c23, c12, g23, g12]; first | exact h011 | exact h012 | exact h022 | exact h122)
    | (rw [c12, c23, c12, g12, g23, g12]; exact h012)
private lemma bezierOrd022_adj (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (t : ι) (p : SubTriIdx) : bezierOrd022 Δ q d t (subTriAdj p) = bezierOrd022 Δ q d t p := by
  have ho := otherIdx_subTriAdj p; dsimp only [bezierOrd022, bezierOrd002]
  simp only [subTriAdj_adj, ho]; dsimp only [subTriAdj, psVert, psPt0]; ring
private lemma bezierOrd022_canon (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι)
    (p : SubTriIdx) : bezierOrd022 Δ q d t p = bezierOrd022 Δ q d t (subTriCanon p.1.1) := by
  rcases subTriIdx_eq_canon_or_adj p with hp | hp <;> rw [hp]
  · rfl
  · exact bezierOrd022_adj Δ q d t _
private lemma piecePoly_blossom_022 (q : VertexTriangles Δ) (S : C1SplineSpace Δ)
    (t : ι) (p : SubTriIdx) :
    cubicBlossom (piecePoly Δ S (t, p)) (psPt0 F (t, p)) (Δ.triSplit t) (Δ.triSplit t) =
      bezierOrd022 Δ q (fun idx ↦ dualFunctional Δ q idx S) t p := by
  let vi := psPt0 F (t, p); let vj := psPt1 F (t, p); let vk := (F t).points (otherIdx p)
  let vijk := Δ.triSplit t; have hV := triVertexSet_eq_triple (F t) p
  have hte1 := psEdge_mem_triEdgeSet F (t, p); have hte2 := psEdge_mem_triEdgeSet F (t, subTriAdj p)
  have h002 : cubicBlossom (piecePoly Δ S (t, p)) vi vijk vi =
      vertexOrd Δ q (fun idx ↦ dualFunctional Δ q idx S) (psVert (t, p))
        ((2 / 3 : ℝ) • vi + (1 / 3 : ℝ) • vijk) := by
    have h := cubicBlossom_vertex_eval Δ q S (psVert (t, p)) rfl
      ((2 / 3 : ℝ) • vi + (1 / 3 : ℝ) • vijk)
    dsimp only [psVert, psPt0] at h; rw [aff_third_step, cubicBlossom_comm23] at h; exact h
  have hadj : cubicBlossom (piecePoly Δ S (t, p)) vi vijk vk =
      dualFunctional Δ q (.subTri (t, subTriAdj p)) S := by
    rw [dualFunctional_subTri, ← subTriPoly_eq_piecePoly Δ S t hte1 rfl rfl,
      subTriPoly_blossom_eq_adjacent Δ S t hV hte1 hte2 (left_mem_affineSpan_pair ℝ vi vijk)
        (right_mem_affineSpan_pair ℝ vi vijk), cubicBlossom_comm23]
    have hb := (betaSubTri_eq_subTriPoly Δ S t hte2 (p := subTriAdj p) rfl rfl).symm
    dsimp only [subTriAdj, psPt0, psPt1] at hb ⊢; exact hb
  have hsub : cubicBlossom (piecePoly Δ S (t, p)) vi vijk vj =
      dualFunctional Δ q (.subTri (t, p)) S := by
    rw [dualFunctional_subTri, cubicBlossom_comm23, ← subTriPoly_eq_piecePoly Δ S t hte1 rfl rfl,
      betaSubTri_eq_subTriPoly Δ S t hte1 rfl rfl]
  let w : Fin 3 → ℝ :=
    ![Δ.triSplitBary t p.1.1, Δ.triSplitBary t p.1.2, Δ.triSplitBary t (otherIdx p)]
  have hwsum : ∑ m : Fin 3, w m = 1 := by
    dsimp only [w]; rw [sum_fin3_vec, ← sum_fin3_perm (Δ.triSplitBary t) p.2
      (otherIdx_ne_fst p).symm (otherIdx_ne_snd p).symm]; exact Δ.sum_triSplitBary t
  have hsplit : vijk = ∑ m : Fin 3, w m • ![vi, vj, vk] m := by
    dsimp only [w]; rw [sum_fin3_smul, ← sum_fin3_perm (fun m ↦ Δ.triSplitBary t m • (F t).points m)
      p.2 (otherIdx_ne_fst p).symm (otherIdx_ne_snd p).symm]; exact (Δ.sum_triSplitBary_smul t).symm
  dsimp only [bezierOrd022, bezierOrd002]
  change cubicBlossom (piecePoly Δ S (t, p)) vi vijk vijk = _
  nth_rw 2 [hsplit]; rw [cubicBlossom_sum_smul_thd Finset.univ w _ hwsum, Fin.sum_univ_three]
  dsimp only [w]
  rw [vec3_zero, vec3_one, vec3_two, vec3_zero, vec3_one, vec3_two, h002, hadj, hsub]
private lemma piecePoly_fderiv_eq (S : C1SplineSpace Δ) {a₁ a₂ : ι × SubTriIdx} {w : E2}
    (hw1 : w ∈ (Δ.psTriangle a₁).closedSimplex) (hw2 : w ∈ (Δ.psTriangle a₂).closedSimplex) :
    fderiv ℝ (piecePoly Δ S a₁).1 w = fderiv ℝ (piecePoly Δ S a₂).1 w := by
  have hd_dom :=
    ((S.2.1.differentiableOn one_ne_zero) w (psTriangle_mem_triDomain Δ a₁ hw1)).hasFDerivWithinAt
  have mk_hd : ∀ a, w ∈ (Δ.psTriangle a).closedSimplex →
      HasFDerivWithinAt (extendDomain S.1) (fderiv ℝ (piecePoly Δ S a).1 w)
        (Δ.psTriangle a).closedSimplex w := fun a ha ↦
    (((SimplexSpline.contDiff_of_mem_polyFun2 (piecePoly Δ S a).2).differentiable
      (by simp) w).hasFDerivAt.hasFDerivWithinAt).congr
      (fun x hx ↦ (extendDomain_apply_mem S.1 (psTriangle_mem_triDomain Δ a hx)).trans
        (piecePoly_apply Δ S a hx).symm)
      ((extendDomain_apply_mem S.1 (psTriangle_mem_triDomain Δ a ha)).trans
        (piecePoly_apply Δ S a ha).symm)
  have mk_ud : ∀ a, UniqueDiffOn ℝ (Δ.psTriangle a).closedSimplex := fun a ↦ by
    simpa [Set.iUnion_const] using uniqueDiffOn_iUnion_closedSimplex (fun _ : Unit ↦ Δ.psTriangle a)
  exact ((mk_hd a₁ hw1).fderivWithin (mk_ud a₁ w hw1)).symm.trans
    (((hd_dom.mono fun x hx ↦ psTriangle_mem_triDomain Δ a₁ hx).fderivWithin (mk_ud a₁ w hw1)).trans
      (((hd_dom.mono fun x hx ↦ psTriangle_mem_triDomain Δ a₂ hx).fderivWithin
        (mk_ud a₂ w hw2)).symm.trans ((mk_hd a₂ hw2).fderivWithin (mk_ud a₂ w hw2))))
private lemma piecePoly_blossom_ordinates (q : VertexTriangles Δ) (S : C1SplineSpace Δ)
    (t : ι) (p : SubTriIdx) :
    let d : DualIdx F Δ → ℝ := fun idx ↦ dualFunctional Δ q idx S
    let P := piecePoly Δ S (t, p); let vi := psPt0 F (t, p)
    let vij := psMid Δ (t, p); let vijk := Δ.triSplit t
    cubicBlossom P vi vi vi = bezierOrd000 Δ q d t p ∧
      cubicBlossom P vi vi vij = bezierOrd001 Δ q d t p ∧
      cubicBlossom P vi vi vijk = bezierOrd002 Δ q d t p ∧
      cubicBlossom P vi vij vij = bezierOrd011 Δ q d t p ∧
      cubicBlossom P vij vij vij = bezierOrd111 Δ q d t p ∧
      cubicBlossom P vi vij vijk = bezierOrd012 Δ q d t p ∧
      cubicBlossom P vij vij vijk = bezierOrd112 Δ q d t p ∧
      cubicBlossom P vi vijk vijk = bezierOrd022 Δ q d t p ∧
      cubicBlossom P vij vijk vijk = bezierOrd122 Δ q d t p ∧
      cubicBlossom P vijk vijk vijk = bezierOrd222 Δ q d t := by
  dsimp only
  let d : DualIdx F Δ → ℝ := fun idx ↦ dualFunctional Δ q idx S
  let P := piecePoly Δ S (t, p); let vi := psPt0 F (t, p); let vj := psPt1 F (t, p)
  let vij := psMid Δ (t, p); let vijk := Δ.triSplit t
  have hte1 := psEdge_mem_triEdgeSet F (t, p)
  have hte2 := psEdge_mem_triEdgeSet F (t, subTriSwap p)
  have hvij_comb : vij = (1 - Δ.edgeSplitRatio vi vj) • vi + Δ.edgeSplitRatio vi vj • vj :=
    Δ.edgeSplit_eq_smul_add_smul (psEdge_mem_triEdges (t, p))
  have h00_y (y) : cubicBlossom P vi vi y =
      vertexOrd Δ q d (psVert (t, p)) ((2 / 3 : ℝ) • vi + (1 / 3 : ℝ) • y) := by
    have h := cubicBlossom_vertex_eval Δ q S (psVert (t, p)) rfl
      ((2 / 3 : ℝ) • vi + (1 / 3 : ℝ) • y)
    dsimp only [psVert, psPt0, vi] at h; rw [aff_third_step] at h; exact h
  have h000 : cubicBlossom P vi vi vi = bezierOrd000 Δ q d t p := by
    have h := cubicBlossom_vertex_eval Δ q S (psVert (t, p)) rfl vi
    have hv0 : (psVert (F := F) (t, p)).1 + (3 : ℝ) • (vi - (psVert (F := F) (t, p)).1) = vi := by
      dsimp only [psVert, psPt0, vi]; module
    rwa [hv0] at h
  have h012 : cubicBlossom P vi vij vijk = bezierOrd012 Δ q d t p := by
    dsimp only [bezierOrd012, psLam, d, P]; rw [dualFunctional_subTri, hvij_comb,
      cubicBlossom_affine_snd, h00_y vijk, ← subTriPoly_eq_piecePoly Δ S t hte1 rfl rfl,
      betaSubTri_eq_subTriPoly Δ S t hte1 rfl rfl]; rfl
  have h011 : cubicBlossom P vi vij vij = bezierOrd011 Δ q d t p := by
    dsimp only [bezierOrd011, psLam, P, d]; rw [cubicBlossom_comm12 _ vi vij vij]
    nth_rw 1 [hvij_comb]; rw [cubicBlossom_affine_fst, h00_y vij,
      cubicBlossom_comm12 _ vj vi vij, edgeMidBlossom_spline Δ q S t p]; rfl
  have hswap {b c} (hb : b ∈ affineSpan ℝ ({vij, vijk} : Set E2))
      (hc : c ∈ affineSpan ℝ ({vij, vijk} : Set E2)) :
      cubicBlossom P b c vj = cubicBlossom (piecePoly Δ S (t, subTriSwap p)) b c vj := by
    dsimp only [P]; rw [← subTriPoly_eq_piecePoly Δ S t hte1 rfl rfl,
      ← subTriPoly_eq_piecePoly Δ S t hte2 (p := subTriSwap p) rfl rfl]
    exact subTriPoly_blossom_eq_swap Δ S t hte1 hte2 hb hc vj
  have hvij_comb' : vij = (1 - Δ.edgeSplitRatio vj vi) • vj + Δ.edgeSplitRatio vj vi • vi := by
    have h := Δ.edgeSplit_eq_smul_add_smul (psEdge_mem_triEdges (t, subTriSwap p))
    dsimp only [psEdge, psPt0, psPt1, subTriSwap] at h; rw [Sym2.eq_swap] at h; exact h
  have h00_sw (y) : cubicBlossom (piecePoly Δ S (t, subTriSwap p)) vj vj y =
      vertexOrd Δ q d (psVert (t, subTriSwap p)) ((2 / 3 : ℝ) • vj + (1 / 3 : ℝ) • y) := by
    have h := cubicBlossom_vertex_eval Δ q S (psVert (t, subTriSwap p)) rfl
      ((2 / 3 : ℝ) • vj + (1 / 3 : ℝ) • y)
    dsimp only [psVert, psPt0, subTriSwap] at h; rw [aff_third_step] at h; exact h
  let hL := left_mem_affineSpan_pair ℝ vij vijk; let hR := right_mem_affineSpan_pair ℝ vij vijk
  have hswap_011 : cubicBlossom P vj vij vij = bezierOrd011 Δ q d t (subTriSwap p) := by
    rw [cubicBlossom_comm13, hswap hL hL, cubicBlossom_comm13]
    have hm' := edgeMidBlossom_spline Δ q S t (subTriSwap p)
    have hsp : psMid Δ (t, subTriSwap p) = vij := by
      dsimp only [vij, psMid, psEdge, psPt0, psPt1, subTriSwap]; rw [Sym2.eq_swap]
    have hlam' : psLam Δ t (subTriSwap p) = Δ.edgeSplitRatio vj vi := rfl
    have hpt0' : psPt0 F (t, subTriSwap p) = vj := rfl
    have hpt1' : psPt1 F (t, subTriSwap p) = vi := rfl
    rw [hsp, hpt0', hpt1'] at hm'
    dsimp only [bezierOrd011, bezierOrd001]; rw [hlam', hpt0', hsp]
    rw [cubicBlossom_comm12 _ vj vij vij]; nth_rw 1 [hvij_comb']
    rw [cubicBlossom_affine_fst, h00_sw vij, cubicBlossom_comm12 _ vi vj vij, hm']
  have hswap_012 : cubicBlossom P vj vij vijk = bezierOrd012 Δ q d t (subTriSwap p) := by
    rw [cubicBlossom_comm12 _ vj vij vijk, cubicBlossom_comm23 _ vij vj vijk, hswap hL hR,
      cubicBlossom_comm23 _ vij vijk vj]
    dsimp only [bezierOrd012, bezierOrd002, psLam, d]; nth_rw 1 [hvij_comb']
    have hlam' : Δ.edgeSplitRatio (psPt0 F (t, subTriSwap p)) (psPt1 F (t, subTriSwap p)) =
        Δ.edgeSplitRatio vj vi := rfl
    have hpt0' : psPt0 F (t, subTriSwap p) = vj := rfl
    have hb : dualFunctional Δ q (.subTri (t, subTriSwap p)) S =
        cubicBlossom (piecePoly Δ S (t, subTriSwap p)) vi vj vijk := by
      rw [dualFunctional_subTri, ← subTriPoly_eq_piecePoly Δ S t hte2 (p := subTriSwap p) rfl rfl,
        betaSubTri_eq_subTriPoly Δ S t hte2 (p := subTriSwap p) rfl rfl, cubicBlossom_comm12]
      rfl
    rw [cubicBlossom_affine_fst, h00_sw vijk, hb, hlam', hpt0']
  have hmid_aff (b c) : cubicBlossom P vij b c =
      (1 - Δ.edgeSplitRatio vi vj) * cubicBlossom P vi b c +
        Δ.edgeSplitRatio vi vj * cubicBlossom P vj b c := by
    nth_rw 1 [hvij_comb]; exact cubicBlossom_affine_fst _ _ _ _ _ _
  have h122 : cubicBlossom P vij vijk vijk = bezierOrd122 Δ q d t p := by
    rw [hmid_aff, piecePoly_blossom_022 Δ q S t p,
      cubicBlossom_comm13, hswap hR hR, cubicBlossom_comm13]
    have h022_sw := piecePoly_blossom_022 Δ q S t (subTriSwap p)
    dsimp only [subTriSwap, vj, vijk, d] at h022_sw ⊢; rw [h022_sw]; rfl
  have h222 : cubicBlossom P vijk vijk vijk = bezierOrd222 Δ q d t := by
    dsimp only [bezierOrd222, P, vijk, d]; nth_rw 1 [← Δ.sum_triSplitBary_smul t]
    rw [cubicBlossom_sum_smul_fst Finset.univ _ _ (Δ.sum_triSplitBary t)]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (Δ.triSplitBary t m * ·) ?_
    have hv_mem : Δ.triSplit t ∈ (Δ.psTriangle (t, p)).closedSimplex :=
      (Δ.psTriangle (t, p)).point_mem_closedSimplex 2
    have hv_mem' : Δ.triSplit t ∈ (Δ.psTriangle (t, subTriCanon m)).closedSimplex :=
      (Δ.psTriangle (t, subTriCanon m)).point_mem_closedSimplex 2
    have h022_m : cubicBlossom (piecePoly Δ S (t, subTriCanon m)) (Δ.triSplit t) (Δ.triSplit t)
        ((F t).points m) = bezierOrd022 Δ q (fun idx ↦ dualFunctional Δ q idx S) t
          (subTriCanon m) := by
      rw [cubicBlossom_comm13]; exact piecePoly_blossom_022 Δ q S t (subTriCanon m)
    rw [cubicBlossom_two_same_eq_fderiv] at h022_m
    rw [cubicBlossom_comm13 (piecePoly Δ S (t, p)), cubicBlossom_two_same_eq_fderiv,
      (piecePoly_apply Δ S (t, p) hv_mem).trans
        (piecePoly_apply Δ S (t, subTriCanon m) hv_mem').symm,
      piecePoly_fderiv_eq Δ S hv_mem hv_mem', h022_m]
  exact ⟨h000, h00_y vij, h00_y vijk, h011, by rw [hmid_aff, h011, hswap_011]; rfl,
    h012, by rw [hmid_aff, h012, hswap_012]; rfl, piecePoly_blossom_022 Δ q S t p, h122, h222⟩
private lemma psTri0 (a : ι × SubTriIdx) : (Δ.psTriangle a).points 0 = psPt0 F a := rfl
private lemma psTri1 (a : ι × SubTriIdx) : (Δ.psTriangle a).points 1 = psMid Δ a := rfl
private lemma psTri2 (a : ι × SubTriIdx) : (Δ.psTriangle a).points 2 = Δ.triSplit a.1 := rfl
/-- Every `S : C1SplineSpace Δ` has subtriangle blossom values equal to `bezierTensor` evaluated at
its dual functionals `fun idx ↦ dualFunctional Δ q idx S`. -/
theorem piecePoly_blossom_eq_bezierTensor (q : VertexTriangles Δ) (S : C1SplineSpace Δ)
    (a : ι × SubTriIdx) (x y z : Fin 3) :
    cubicBlossom (piecePoly Δ S a)
      ((Δ.psTriangle a).points x) ((Δ.psTriangle a).points y) ((Δ.psTriangle a).points z) =
    bezierTensor Δ q (fun idx ↦ dualFunctional Δ q idx S) a x y z := by
  obtain ⟨h000, h001, h002, h011, h111, h012, h112, h022, h122, h222⟩ :=
    piecePoly_blossom_ordinates Δ q S a.1 a.2
  exact symm_tensor_eq_of_ten
    (f := fun i j k ↦ cubicBlossom (piecePoly Δ S a)
      ((Δ.psTriangle a).points i) ((Δ.psTriangle a).points j) ((Δ.psTriangle a).points k))
    (g := bezierTensor Δ q (fun idx ↦ dualFunctional Δ q idx S) a)
    (fun _ _ _ ↦ ⟨cubicBlossom_comm12 _ _ _ _, cubicBlossom_comm23 _ _ _ _⟩)
    (bezierTensor_symm Δ q _ a) h000 h001 h002 h011 h111 h012 h112 h022 h122 h222 x y z
/-- Local cubic polynomial reconstructed on subtriangle `a` from dual coefficients `d`. -/
@[expose] noncomputable def reconstructPiecePoly (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (a : ι × SubTriIdx) : SimplexSpline.polyFun2 3 :=
  cubicOfBezier (Δ.psTriangle a) (bezierTensor Δ q d a)
private lemma cubicBlossom_reconstructPiecePoly (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (a : ι × SubTriIdx) (x y z : Fin 3) :
    cubicBlossom (reconstructPiecePoly Δ q d a)
      ((Δ.psTriangle a).points x) ((Δ.psTriangle a).points y) ((Δ.psTriangle a).points z) =
    bezierTensor Δ q d a x y z :=
  cubicBlossom_cubicOfBezier (Δ.psTriangle a)
    (bezierTensor Δ q d a) (bezierTensor_symm Δ q d a) x y z
private lemma reconstruct_vertexOrd_line (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (a : ι × SubTriIdx) (v : SimplexSpline.triVertices F) (hv : psPt0 F a = v.1) (x : E2) :
    cubicBlossom (reconstructPiecePoly Δ q d a) v.1 v.1 (v.1 + (3 : ℝ) • (x - v.1)) =
      vertexOrd Δ q d v x := by
  let α : Fin 3 → ℝ := fun m ↦ baryCoord (Δ.psTriangle a) m x
  let w0 := 3 * α 0 - 2; let w1 := 3 * α 1; let w2 := 3 * α 2
  let p0 := v.1; let p1 := (2 / 3 : ℝ) • v.1 + (1 / 3 : ℝ) • (Δ.psTriangle a).points 1
  let p2 := (2 / 3 : ℝ) • v.1 + (1 / 3 : ℝ) • (Δ.psTriangle a).points 2
  let w : Fin 3 → ℝ := ![w0, w1, w2]; let pts : Fin 3 → E2 := ![p0, p1, p2]
  have hα1 : α 0 + α 1 + α 2 = 1 := by simpa [Fin.sum_univ_three] using sum_baryCoord _ x
  have hαx : α 0 • v.1 + α 1 • (Δ.psTriangle a).points 1 + α 2 • (Δ.psTriangle a).points 2 = x := by
    have h := sum_baryCoord_smul (Δ.psTriangle a) x; rwa [Fin.sum_univ_three, psTri0, hv] at h
  have hwsum : ∑ m : Fin 3, w m = 1 := by
    dsimp only [w]; rw [sum_fin3_vec]; dsimp only [w0, w1, w2]; linarith
  have hcomb_y : ∑ m : Fin 3, w m • pts m = x := by
    dsimp only [w, pts]; rw [sum_fin3_smul]; dsimp only [w0, w1, w2, p0, p1, p2]
    have h1 : (3 * α 0 - 2) • v.1 +
        (3 * α 1) • ((2 / 3 : ℝ) • v.1 + (1 / 3 : ℝ) • (Δ.psTriangle a).points 1) +
        (3 * α 2) • ((2 / 3 : ℝ) • v.1 + (1 / 3 : ℝ) • (Δ.psTriangle a).points 2) =
        (3 * α 0 - 2 + 2 * α 1 + 2 * α 2) • v.1 +
          α 1 • (Δ.psTriangle a).points 1 + α 2 • (Δ.psTriangle a).points 2 := by module
    rw [h1, show 3 * α 0 - 2 + 2 * α 1 + 2 * α 2 = α 0 by linarith, hαx]
  have hpts_step : ∀ m : Fin 3, v.1 + (3 : ℝ) • (pts m - v.1) = (Δ.psTriangle a).points m := by
    intro m; fin_cases m
    · dsimp only [pts, p0]
      change v.1 + (3 : ℝ) • (v.1 - v.1) = (Δ.psTriangle a).points 0; rw [psTri0, hv]; module
    · simp only [pts, p1]; exact aff_third_step _ _
    · simp only [pts, p2]; exact aff_third_step _ _
  have hpt : v.1 + (3 : ℝ) • (x - v.1) = ∑ m : Fin 3, w m • (Δ.psTriangle a).points m := by
    calc v.1 + (3 : ℝ) • (x - v.1)
        = (∑ m : Fin 3, w m) • v.1 +
            (3 : ℝ) • ((∑ m : Fin 3, w m • pts m) - (∑ m : Fin 3, w m) • v.1) := by
          rw [hwsum, hcomb_y]; module
      _ = ∑ m : Fin 3, (w m • v.1 + (3 : ℝ) • (w m • pts m - w m • v.1)) := by
          simp only [Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.smul_sum,
            ← Finset.sum_add_distrib]
      _ = ∑ m : Fin 3, w m • (Δ.psTriangle a).points m :=
          Finset.sum_congr rfl fun m _ ↦ by rw [← hpts_step m]; module
  rw [hpt, cubicBlossom_sum_smul_thd Finset.univ w _ hwsum]
  have hv_eq : psVert a = v := Subtype.ext hv
  let cb := cubicBlossom_reconstructPiecePoly Δ q d a
  have h_pts : ∀ m : Fin 3, cubicBlossom (reconstructPiecePoly Δ q d a) v.1 v.1
      ((Δ.psTriangle a).points m) = vertexOrd Δ q d v (pts m) := by
    intro m; fin_cases m
    · simpa [psTri0, hv, bezierTensor, bezierOrd000, pts, p0, hv_eq] using cb 0 0 0
    · simpa [psTri0, psTri1, hv, bezierTensor, bezierOrd001, pts, p1, hv_eq] using cb 0 0 1
    · simpa [psTri0, psTri2, hv, bezierTensor, bezierOrd002, pts, p2, hv_eq] using cb 0 0 2
  simp_rw [h_pts]; simpa [hcomb_y] using (vertexOrd_affine Δ q d v Finset.univ w pts hwsum).symm
private lemma val_fderiv_eq_of_iteratedFDeriv {f g : E2 → ℝ} {w : E2}
    (h : ∀ n ≤ 1, iteratedFDeriv ℝ n f w = iteratedFDeriv ℝ n g w) :
    f w = g w ∧ fderiv ℝ f w = fderiv ℝ g w :=
  ⟨by simpa [iteratedFDeriv_zero_eq_comp] using congrArg (fun M ↦ M ![]) (h 0 (by decide)),
   by ext v; simpa [iteratedFDeriv_one_apply] using congrArg (fun M ↦ M ![v]) (h 1 le_rfl)⟩
private lemma fderiv_eq_of_cubicBlossom_two_same_triangle (T : Affine.Triangle ℝ E2) (w : E2)
    {P₁ P₂ : SimplexSpline.polyFun2 3} (hval : P₁.1 w = P₂.1 w)
    (hbl : ∀ m : Fin 3, cubicBlossom P₁ w w (T.points m) = cubicBlossom P₂ w w (T.points m)) :
    fderiv ℝ P₁.1 w = fderiv ℝ P₂.1 w := by
  have hdiff : ∀ m : Fin 3, fderiv ℝ P₁.1 w (T.points m - w) = fderiv ℝ P₂.1 w (T.points m - w) :=
    fun m ↦ by have hm := hbl m; rw [cubicBlossom_two_same_eq_fderiv,
      cubicBlossom_two_same_eq_fderiv, hval] at hm; linarith
  have : Nonempty {x : Fin 3 // x ≠ 0} := ⟨⟨1, by decide⟩⟩
  let S := Submodule.span ℝ (Set.range (fun i : {x : Fin 3 // x ≠ 0} ↦ T.points i -ᵥ T.points 0))
  have hspan : S = ⊤ := ((affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp
    T.independent).span_eq_top_of_card_eq_finrank (by simp)
  ext x; have hx : x ∈ S := by rw [hspan]; trivial
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hx
  rcases hy with ⟨i, rfl⟩; simp only [vsub_eq_sub]
  calc fderiv ℝ P₁.1 w (T.points i - T.points 0)
      = fderiv ℝ P₁.1 w ((T.points i - w) - (T.points 0 - w)) := by congr 1; abel
    _ = fderiv ℝ P₁.1 w (T.points i - w) - fderiv ℝ P₁.1 w (T.points 0 - w) := map_sub _ _ _
    _ = fderiv ℝ P₂.1 w (T.points i - w) - fderiv ℝ P₂.1 w (T.points 0 - w) := by
        rw [hdiff i, hdiff 0]
    _ = fderiv ℝ P₂.1 w (T.points i - T.points 0) := by rw [← map_sub]; congr 1; abel
private lemma reconstruct_match_vertex (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    {a₁ a₂ : ι × SubTriIdx} {v : E2} (hv₁ : psPt0 F a₁ = v) (hv₂ : psPt0 F a₂ = v) :
    (reconstructPiecePoly Δ q d a₁).1 v = (reconstructPiecePoly Δ q d a₂).1 v ∧
      fderiv ℝ (reconstructPiecePoly Δ q d a₁).1 v =
        fderiv ℝ (reconstructPiecePoly Δ q d a₂).1 v := by
  let v' : SimplexSpline.triVertices F := ⟨v, hv₁ ▸ SimplexSpline.point_mem_triVertices F _ _⟩
  have hval : (reconstructPiecePoly Δ q d a₁).1 v = (reconstructPiecePoly Δ q d a₂).1 v := by
    have e1 := reconstruct_vertexOrd_line Δ q d a₁ v' hv₁ v
    have e2 := reconstruct_vertexOrd_line Δ q d a₂ v' hv₂ v
    rw [show v + (3 : ℝ) • (v - v) = v by module, cubicBlossom_diag] at e1 e2
    exact e1.trans e2.symm
  refine ⟨hval, fderiv_eq_of_cubicBlossom_two_same_triangle (q.tri v') v hval fun r ↦ ?_⟩
  have e1 := reconstruct_vertexOrd_line Δ q d a₁ v' hv₁
    ((2 / 3 : ℝ) • v + (1 / 3 : ℝ) • (q.tri v').points r)
  have e2 := reconstruct_vertexOrd_line Δ q d a₂ v' hv₂
    ((2 / 3 : ℝ) • v + (1 / 3 : ℝ) • (q.tri v').points r)
  rw [aff_third_step] at e1 e2; exact e1.trans e2.symm
private lemma eq_on_segment_of_cubicBlossom_endpoints {P₁ P₂ : SimplexSpline.polyFun2 3}
    {u v : E2} (h000 : cubicBlossom P₁ u u u = cubicBlossom P₂ u u u)
    (h001 : cubicBlossom P₁ u u v = cubicBlossom P₂ u u v)
    (h011 : cubicBlossom P₁ u v v = cubicBlossom P₂ u v v)
    (h111 : cubicBlossom P₁ v v v = cubicBlossom P₂ v v v) :
    ∀ x ∈ segment ℝ u v, P₁.1 x = P₂.1 x := by
  rintro x hx; obtain ⟨t, _, rfl⟩ := (segment_eq_image ℝ u v ▸ hx); dsimp only
  rw [show (1 - t) • u + t • v = u + t • (v - u) by module, blossom_line_cubic, blossom_line_cubic]
  simp only [← cubicBlossom_diag, h000, h001, h011, h111]
private lemma iteratedFDeriv_eq_on_segment_of_c1_blossom {T₁ T₂ : Affine.Triangle ℝ E2} {u v : E2}
    (he₁ : s(u, v) ∈ SimplexSpline.triEdgeSet T₁) (he₂ : s(u, v) ∈ SimplexSpline.triEdgeSet T₂)
    (hinter : T₁.closedSimplex ∩ T₂.closedSimplex = segment ℝ u v)
    {P₁ P₂ : SimplexSpline.polyFun2 3} (h000 : cubicBlossom P₁ u u u = cubicBlossom P₂ u u u)
    (h001 : cubicBlossom P₁ u u v = cubicBlossom P₂ u u v)
    (h011 : cubicBlossom P₁ u v v = cubicBlossom P₂ u v v)
    (h111 : cubicBlossom P₁ v v v = cubicBlossom P₂ v v v)
    {p₁ p₂ : E2} (hp₁ : p₁ ∈ affineSpan ℝ ({u, v} : Set E2))
    (hp₂ : p₂ ∈ affineSpan ℝ ({u, v} : Set E2)) (hpne : p₁ ≠ p₂)
    {q : E2} (hq : q ∉ affineSpan ℝ ({u, v} : Set E2))
    (e11 : cubicBlossom P₁ p₁ p₁ q = cubicBlossom P₂ p₁ p₁ q)
    (e12 : cubicBlossom P₁ p₁ p₂ q = cubicBlossom P₂ p₁ p₂ q)
    (e22 : cubicBlossom P₁ p₂ p₂ q = cubicBlossom P₂ p₂ p₂ q) :
    ∀ n ≤ 1, ∀ x ∈ segment ℝ u v, iteratedFDeriv ℝ n P₁.1 x = iteratedFDeriv ℝ n P₂.1 x := by
  classical
  let S : E2 → ℝ := fun x ↦ if x ∈ T₁.closedSimplex then P₁.1 x else P₂.1 x
  have hS₁ : ∀ x ∈ T₁.closedSimplex, S x = P₁.1 x := fun _ hx ↦ ite_eq_left hx
  have hS₂ : ∀ x ∈ T₂.closedSimplex, S x = P₂.1 x := fun x hx ↦ by
    dsimp only [S]; split_ifs with hx1
    exacts [eq_on_segment_of_cubicBlossom_endpoints h000 h001 h011 h111 x (hinter ▸ ⟨hx1, hx⟩), rfl]
  exact (isSmoothAcrossEdge_iff_iteratedFDeriv_eq_on_segment he₁ he₂ hinter hS₁ hS₂).mp
    ((smoothness_edge_c1 he₁ he₂ hinter hS₁ hS₂ hp₁ hp₂ hpne hq).mpr ⟨e11, e12, e22⟩)
private lemma reconstruct_match_swap (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (t : ι) (p : SubTriIdx) :
    ∀ n ≤ 1, ∀ x ∈ segment ℝ (psMid Δ (t, p)) (Δ.triSplit t),
      iteratedFDeriv ℝ n (reconstructPiecePoly Δ q d (t, p)).1 x =
        iteratedFDeriv ℝ n (reconstructPiecePoly Δ q d (t, subTriSwap p)).1 x := by
  let RP := reconstructPiecePoly Δ q d; let vi := psPt0 F (t, p); let vj := psPt1 F (t, p)
  let vij := psMid Δ (t, p); let vijk := Δ.triSplit t; have hte1 := psEdge_mem_triEdgeSet F (t, p)
  have hte2 := psEdge_mem_triEdgeSet F (t, subTriSwap p)
  have he1 : s(vij, vijk) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle (t, p)) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; exact Or.inr (Or.inl rfl)
  have he2 : s(vij, vijk) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle (t, subTriSwap p)) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; congr 1
    dsimp only [vij, psMid, psEdge, psPt0, psPt1, subTriSwap]
    exact congrArg Δ.edgeSplit Sym2.eq_swap
  have hinter : (Δ.psTriangle (t, p)).closedSimplex ∩
      (Δ.psTriangle (t, subTriSwap p)).closedSimplex = segment ℝ vij vijk := by
    have h := Δ.subTriangle_closedSimplex_inter_swap t hte1 hte2
    have h2 := Δ.subTriangle_eq_psTriangle t hte2 (p := subTriSwap p) rfl rfl
    dsimp only [psPt0, psPt1, subTriSwap] at h2
    rw [Δ.subTriangle_eq_psTriangle t hte1 rfl rfl, h2] at h; exact h
  have he_tri := psEdge_mem_triEdges (F := F) (t, p)
  have hlam_sym := Δ.edgeSplitRatio_symm ((F t).independent.injective.ne p.2)
  have hlam1 : 1 - Δ.edgeSplitRatio vi vj ≠ 0 :=
    sub_ne_zero.mpr (Δ.edgeSplitRatio_lt_one he_tri).ne'
  have hvi_comb : vi = (1 - 1 / (1 - Δ.edgeSplitRatio vi vj)) • vj +
      (1 / (1 - Δ.edgeSplitRatio vi vj)) • vij :=
    inv_aff_comb hlam1 (by simpa [vij, vi, vj, add_comm] using Δ.edgeSplit_eq_smul_add_smul he_tri)
  have hvij_sw : psMid Δ (t, subTriSwap p) = vij := by
    dsimp only [vij, psMid, psEdge, psPt0, psPt1, subTriSwap]
    exact congrArg Δ.edgeSplit Sym2.eq_swap
  have cbp : ∀ i j k : Fin 3,
      cubicBlossom (RP (t, p)) (![vi, vij, vijk] i) (![vi, vij, vijk] j) (![vi, vij, vijk] k) =
        bezierTensor Δ q d (t, p) i j k := fun i j k ↦ by
    have h : ∀ m, ![vi, vij, vijk] m = (Δ.psTriangle (t, p)).points m := fun m ↦ by
      fin_cases m <;> rfl
    rw [h i, h j, h k]; exact cubicBlossom_reconstructPiecePoly Δ q d (t, p) i j k
  have cbsw : ∀ i j k : Fin 3, cubicBlossom (RP (t, subTriSwap p))
        (![vj, vij, vijk] i) (![vj, vij, vijk] j) (![vj, vij, vijk] k) =
      bezierTensor Δ q d (t, subTriSwap p) i j k := fun i j k ↦ by
    have h : ∀ m, ![vj, vij, vijk] m = (Δ.psTriangle (t, subTriSwap p)).points m := fun m ↦ by
      fin_cases m; exacts [rfl, hvij_sw.symm, rfl]
    rw [h i, h j, h k]; exact cubicBlossom_reconstructPiecePoly Δ q d (t, subTriSwap p) i j k
  have hexp_vi : ∀ a b, cubicBlossom (RP (t, subTriSwap p)) a b vi =
      (1 - 1 / (1 - Δ.edgeSplitRatio vi vj)) * cubicBlossom (RP (t, subTriSwap p)) a b vj +
        (1 / (1 - Δ.edgeSplitRatio vi vj)) * cubicBlossom (RP (t, subTriSwap p)) a b vij :=
    fun a b ↦ by nth_rw 1 [hvi_comb]; exact cubicBlossom_affine_thd _ _ _ _ _ _
  have e11 : cubicBlossom (RP (t, p)) vij vij vi =
      cubicBlossom (RP (t, subTriSwap p)) vij vij vi := by
    have b1 := cbp 0 1 1; have b2 := cbsw 0 1 1; have b3 := cbsw 1 1 1
    rw [vec3_zero, vec3_one] at b1 b2; rw [vec3_one] at b3
    rw [cubicBlossom_comm13, b1, hexp_vi, cubicBlossom_comm13, b2, b3]
    simp only [bezierTensor, bezierOrd111, psLam, subTriSwap, hlam_sym]; field_simp [hlam1]; ring
  have e12 : cubicBlossom (RP (t, p)) vij vijk vi =
      cubicBlossom (RP (t, subTriSwap p)) vij vijk vi := by
    have b1 := cbp 0 1 2; have b2 := cbsw 0 1 2; have b3 := cbsw 1 1 2
    rw [vec3_zero, vec3_one, vec3_two] at b1 b2; rw [vec3_one, vec3_two] at b3
    rw [cubicBlossom_comm13, cubicBlossom_comm23, b1, hexp_vi, cubicBlossom_comm13,
      cubicBlossom_comm23, b2, cubicBlossom_comm23 _ vij vijk vij, b3]
    simp only [bezierTensor, bezierOrd112, psLam, subTriSwap, hlam_sym]; field_simp [hlam1]; ring
  have e22 : cubicBlossom (RP (t, p)) vijk vijk vi =
      cubicBlossom (RP (t, subTriSwap p)) vijk vijk vi := by
    have b1 := cbp 0 2 2; have b2 := cbsw 0 2 2; have b3 := cbsw 1 2 2
    rw [vec3_zero, vec3_two] at b1 b2; rw [vec3_one, vec3_two] at b3
    rw [cubicBlossom_comm13, b1, hexp_vi, cubicBlossom_comm13, b2,
      cubicBlossom_comm13 _ vijk vijk vij, b3]
    simp only [bezierTensor, bezierOrd122, psLam, subTriSwap, hlam_sym]; field_simp [hlam1]; ring
  refine iteratedFDeriv_eq_on_segment_of_c1_blossom he1 he2 hinter
    (by have b1 := cbp 1 1 1; have b2 := cbsw 1 1 1; rw [vec3_one] at b1 b2
        rw [b1, b2]; simp only [bezierTensor, bezierOrd111, psLam, subTriSwap, hlam_sym]; ring)
    (by have b1 := cbp 1 1 2; have b2 := cbsw 1 1 2; rw [vec3_one, vec3_two] at b1 b2
        rw [b1, b2]; simp only [bezierTensor, bezierOrd112, psLam, subTriSwap, hlam_sym]; ring)
    (by have b1 := cbp 1 2 2; have b2 := cbsw 1 2 2; rw [vec3_one, vec3_two] at b1 b2
        rw [b1, b2]; simp only [bezierTensor, bezierOrd122, psLam, subTriSwap, hlam_sym]; ring)
    (by have b1 := cbp 2 2 2; have b2 := cbsw 2 2 2; rw [vec3_two] at b1 b2
        rw [b1, b2]; simp [bezierTensor])
    (left_mem_affineSpan_pair ℝ vij vijk) (right_mem_affineSpan_pair ℝ vij vijk)
    (Δ.triSplit_ne_edgeSplit he_tri).symm
    (Δ.vertex_notMem_affineSpan_edgeSplit_triSplit t hte1) e11 e12 e22
private lemma reconstruct_match_adj (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (t : ι)
    (p : SubTriIdx) : ∀ n ≤ 1, ∀ x ∈ segment ℝ (psPt0 F (t, p)) (Δ.triSplit t),
      iteratedFDeriv ℝ n (reconstructPiecePoly Δ q d (t, p)).1 x =
        iteratedFDeriv ℝ n (reconstructPiecePoly Δ q d (t, subTriAdj p)).1 x := by
  let RP := reconstructPiecePoly Δ q d; let cb := cubicBlossom_reconstructPiecePoly Δ q d
  let vi := psPt0 F (t, p); let vj := psPt1 F (t, p); let vk := (F t).points (otherIdx p)
  let vijk := Δ.triSplit t; have hV := triVertexSet_eq_triple (F t) p
  have hte1 := psEdge_mem_triEdgeSet F (t, p); have hte2 := psEdge_mem_triEdgeSet F (t, subTriAdj p)
  have he1 : s(vi, vijk) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle (t, p)) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; simp [Sym2.eq_swap, vi, vijk]
  have he2 : s(vi, vijk) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle (t, subTriAdj p)) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; simp [Sym2.eq_swap, subTriAdj, vi, vijk]
  have hinter : (Δ.psTriangle (t, p)).closedSimplex ∩
      (Δ.psTriangle (t, subTriAdj p)).closedSimplex = segment ℝ vi vijk := by
    have h := Δ.subTriangle_closedSimplex_inter_adjacent t hV hte1 hte2
    have h2 := Δ.subTriangle_eq_psTriangle t hte2 (p := subTriAdj p) rfl rfl
    dsimp only [psPt0, psPt1, subTriAdj] at h2
    rw [Δ.subTriangle_eq_psTriangle t hte1 rfl rfl, h2] at h; exact h
  have h12_of : ∀ (q' : SubTriIdx), q'.1.1 = p.1.1 →
      cubicBlossom (RP (t, q')) vi vijk ((F t).points q'.1.2) = d (.subTri (t, q')) := by
    intro q' hq'; have hl0 := (Δ.edgeSplitRatio_pos (psEdge_mem_triEdges (t, q'))).ne'
    have hq0 : psPt0 F (t, q') = vi := congrArg (F t).points hq'
    have b02 := cb (t, q') 0 0 2; have b12 := cb (t, q') 0 1 2
    simp only [psTri0, psTri1, psTri2, hq0] at b02 b12
    change cubicBlossom (reconstructPiecePoly Δ q d (t, q')) vi (Δ.triSplit t) (psPt1 F (t, q')) =
      d (.subTri (t, q'))
    rw [edgeSplit_snd_comb Δ (t, q'), cubicBlossom_affine_thd, hq0,
      cubicBlossom_comm23 _ vi (Δ.triSplit t) vi, cubicBlossom_comm23 _ vi (Δ.triSplit t) _,
      b02, b12]
    simp only [bezierTensor, bezierOrd012, psLam]; field_simp [hl0]; ring
  have h22_of : ∀ (q' : SubTriIdx), q'.1.1 = p.1.1 →
      cubicBlossom (RP (t, q')) vijk vijk ((F t).points q'.1.2) =
        bezierOrd022 Δ q d t (subTriSwap q') := by
    intro q' hq'; have hl0 := (Δ.edgeSplitRatio_pos (psEdge_mem_triEdges (t, q'))).ne'
    have hq0 : psPt0 F (t, q') = vi := congrArg (F t).points hq'
    have b02 := cb (t, q') 0 2 2; have b12 := cb (t, q') 1 2 2
    simp only [psTri0, psTri1, psTri2, hq0] at b02 b12
    change cubicBlossom (reconstructPiecePoly Δ q d (t, q')) (Δ.triSplit t) (Δ.triSplit t)
      (psPt1 F (t, q')) = bezierOrd022 Δ q d t (subTriSwap q')
    rw [edgeSplit_snd_comb Δ (t, q'), cubicBlossom_affine_thd, hq0,
      cubicBlossom_comm13 _ (Δ.triSplit t) (Δ.triSplit t) vi,
      cubicBlossom_comm13 _ (Δ.triSplit t) (Δ.triSplit t) _, b02, b12]
    simp only [bezierTensor, bezierOrd122, psLam]; field_simp [hl0]; ring
  have e11 : cubicBlossom (RP (t, p)) vi vi vj = cubicBlossom (RP (t, subTriAdj p)) vi vi vj := by
    have e1 := reconstruct_vertexOrd_line Δ q d (t, p) (psVert (t, p)) rfl
      ((2 / 3 : ℝ) • vi + (1 / 3 : ℝ) • vj)
    have e2 := reconstruct_vertexOrd_line Δ q d (t, subTriAdj p) (psVert (t, p)) rfl
      ((2 / 3 : ℝ) • vi + (1 / 3 : ℝ) • vj)
    dsimp only [psVert, psPt0, vi] at e1 e2; rw [aff_third_step] at e1 e2; exact e1.trans e2.symm
  let w0 := -Δ.triSplitBary t p.1.1 / Δ.triSplitBary t p.1.2
  let w1 := 1 / Δ.triSplitBary t p.1.2
  let w2 := -Δ.triSplitBary t (otherIdx p) / Δ.triSplitBary t p.1.2
  have hvj_tri : vj = ∑ m ∈ Finset.univ, ![w0, w1, w2] m • ![vi, vijk, vk] m := by
    rw [Fin.sum_univ_three]; exact triSplit_snd_vertex_comb Δ t p
  have hw1 : ∑ m : Fin 3, ![w0, w1, w2] m = 1 := by
    rw [Fin.sum_univ_three]; exact triSplit_snd_weights_sum Δ t p
  have hexp_vj : ∀ u v, cubicBlossom (RP (t, subTriAdj p)) u v vj =
      w0 * cubicBlossom (RP (t, subTriAdj p)) u v vi +
      w1 * cubicBlossom (RP (t, subTriAdj p)) u v vijk +
      w2 * cubicBlossom (RP (t, subTriAdj p)) u v vk := fun u v ↦ by
    rw [hvj_tri, cubicBlossom_sum_smul_thd _ _ _ hw1, Fin.sum_univ_three]; rfl
  have hγj := (Δ.triSplitBary_pos t p.1.2).ne'
  have e12 : cubicBlossom (RP (t, p)) vi vijk vj =
      cubicBlossom (RP (t, subTriAdj p)) vi vijk vj := by
    have hb002 := cb (t, subTriAdj p) 0 0 2; have hb022 := cb (t, subTriAdj p) 0 2 2
    simp only [psTri0, psTri2] at hb002 hb022
    have hpt_adj : psPt0 F (t, subTriAdj p) = vi := rfl
    have hvk_eq : cubicBlossom (RP (t, subTriAdj p)) vi vijk vk = d (.subTri (t, subTriAdj p)) :=
      h12_of (subTriAdj p) rfl
    have hv_adj : psVert (F := F) (t, subTriAdj p) = psVert (F := F) (t, p) := rfl
    rw [hpt_adj] at hb002 hb022
    rw [h12_of p rfl, hexp_vj, cubicBlossom_comm23 _ vi vijk vi, hb002, hb022, hvk_eq]
    dsimp only [bezierTensor, w0, w1, w2]; rw [bezierOrd022_adj]
    dsimp only [bezierOrd002, bezierOrd022]; rw [hv_adj, hpt_adj]
    dsimp only [subTriAdj]; field_simp [hγj]; ring
  have e22 : cubicBlossom (RP (t, p)) vijk vijk vj =
      cubicBlossom (RP (t, subTriAdj p)) vijk vijk vj := by
    have hb022 := cb (t, subTriAdj p) 0 2 2; have hb222 := cb (t, subTriAdj p) 2 2 2
    simp only [psTri0, psTri2] at hb022 hb222
    have hpt_adj : psPt0 F (t, subTriAdj p) = vi := rfl
    have hvk_eq : cubicBlossom (RP (t, subTriAdj p)) vijk vijk vk =
        bezierOrd022 Δ q d t (subTriSwap (subTriAdj p)) := h22_of (subTriAdj p) rfl
    rw [hpt_adj] at hb022
    rw [h22_of p rfl, hexp_vj, cubicBlossom_comm13 _ vijk vijk vi, hb022, hb222, hvk_eq]
    dsimp only [bezierTensor, w0, w1, w2]
    have hb222_exp : bezierOrd222 Δ q d t =
        Δ.triSplitBary t p.1.1 * bezierOrd022 Δ q d t (subTriAdj p) +
        Δ.triSplitBary t p.1.2 * bezierOrd022 Δ q d t (subTriSwap p) +
        Δ.triSplitBary t (otherIdx p) * bezierOrd022 Δ q d t (subTriSwap (subTriAdj p)) := by
      have hc1 : bezierOrd022 Δ q d t (subTriCanon p.1.1) = bezierOrd022 Δ q d t (subTriAdj p) :=
        by simpa [subTriAdj] using (bezierOrd022_canon Δ q d t (subTriAdj p)).symm
      have hc2 : bezierOrd022 Δ q d t (subTriCanon p.1.2) = bezierOrd022 Δ q d t (subTriSwap p) :=
        by simpa [subTriSwap] using (bezierOrd022_canon Δ q d t (subTriSwap p)).symm
      have hc3 : bezierOrd022 Δ q d t (subTriCanon (otherIdx p)) =
          bezierOrd022 Δ q d t (subTriSwap (subTriAdj p)) := by
        simpa [subTriSwap, subTriAdj] using
          (bezierOrd022_canon Δ q d t (subTriSwap (subTriAdj p))).symm
      dsimp only [bezierOrd222]
      rw [sum_fin3_perm _ p.2 (otherIdx_ne_fst p).symm (otherIdx_ne_snd p).symm, hc1, hc2, hc3]
    rw [hb222_exp]; field_simp [hγj]; ring
  have b_eq : ∀ i j k, bezierTensor Δ q d (t, p) i j k = bezierTensor Δ q d (t, subTriAdj p) i j k →
      cubicBlossom (RP (t, p)) ((Δ.psTriangle (t, p)).points i) ((Δ.psTriangle (t, p)).points j)
        ((Δ.psTriangle (t, p)).points k) =
      cubicBlossom (RP (t, subTriAdj p)) ((Δ.psTriangle (t, subTriAdj p)).points i)
        ((Δ.psTriangle (t, subTriAdj p)).points j) ((Δ.psTriangle (t, subTriAdj p)).points k) :=
    fun i j k hij ↦ by dsimp only [RP]; rw [cb (t, p) i j k, cb (t, subTriAdj p) i j k, hij]
  have hp0 : (Δ.psTriangle (t, p)).points 0 = vi := psTri0 Δ (t, p)
  have hp0' : (Δ.psTriangle (t, subTriAdj p)).points 0 = vi := psTri0 Δ (t, subTriAdj p)
  have hp2 : (Δ.psTriangle (t, p)).points 2 = vijk := psTri2 Δ (t, p)
  have hp2' : (Δ.psTriangle (t, subTriAdj p)).points 2 = vijk := psTri2 Δ (t, subTriAdj p)
  refine iteratedFDeriv_eq_on_segment_of_c1_blossom he1 he2 hinter
    (by simpa only [hp0, hp0'] using b_eq 0 0 0 rfl)
    (by simpa only [hp0, hp0', hp2, hp2'] using b_eq 0 0 2 rfl)
    (by simpa only [hp0, hp0', hp2, hp2'] using b_eq 0 2 2 (bezierOrd022_adj Δ q d t p).symm)
    (by simpa only [hp2, hp2'] using b_eq 2 2 2 rfl)
    (left_mem_affineSpan_pair ℝ vi vijk) (right_mem_affineSpan_pair ℝ vi vijk)
    (Δ.vertex_ne_triSplit (SimplexSpline.point_mem_triVertices F t p.1.1) t)
    (Δ.other_vertex_notMem_affineSpan_vertex_triSplit t hV) e11 e12 e22
private lemma triSplit_notMem_affineSpan_vertex_edgeSplit (t : ι) {u v : E2}
    (hte : s(u, v) ∈ SimplexSpline.triEdgeSet (F t)) :
    Δ.triSplit t ∉ affineSpan ℝ ({u, Δ.edgeSplit s(u, v)} : Set E2) := by
  intro hmem
  apply ((Δ.subTriangle t u v hte).independent).notMem_affineSpan_sdiff (2 : Fin 3) Set.univ
  have hset : (Δ.subTriangle t u v hte).points '' (Set.univ \ {(2 : Fin 3)} : Set (Fin 3)) =
      ({u, Δ.edgeSplit s(u, v)} : Set E2) := by
    ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and, Set.mem_insert_iff, PowellSabinRefinement.subTriangle_points]
    refine ⟨fun ⟨m, hm, hzm⟩ ↦ ?_, ?_⟩
    · fin_cases m
      · exact Or.inl (by simpa using hzm.symm)
      · exact Or.inr (by simpa using hzm.symm)
      · exact absurd rfl hm
    · rintro (rfl | rfl); exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩]
  rwa [hset]
private lemma reconstruct_match_other (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    {t t' : ι} (hne : t ≠ t') {p p' : SubTriIdx}
    (hp1 : psPt0 F (t', p') = psPt0 F (t, p)) (hp2 : psPt1 F (t', p') = psPt1 F (t, p)) :
    ∀ n ≤ 1, ∀ x ∈ segment ℝ (psPt0 F (t, p)) (psMid Δ (t, p)),
      iteratedFDeriv ℝ n (reconstructPiecePoly Δ q d (t, p)).1 x =
        iteratedFDeriv ℝ n (reconstructPiecePoly Δ q d (t', p')).1 x := by
  let RP := reconstructPiecePoly Δ q d
  let vi := psPt0 F (t, p); let vj := psPt1 F (t, p); let vij := psMid Δ (t, p)
  let vijk := Δ.triSplit t; let vijk' := Δ.triSplit t'; have hte := psEdge_mem_triEdgeSet F (t, p)
  have hte' : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t') := by
    have h := psEdge_mem_triEdgeSet F (t', p')
    dsimp only [psEdge, vi, vj] at h ⊢; rw [hp1, hp2] at h; exact h
  have he1 : s(vi, vij) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle (t, p)) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; exact Or.inl rfl
  have he2 : s(vi, vij) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle (t', p')) := by
    rw [SimplexSpline.mem_triEdgeSet_iff]; left; dsimp only [vi, vj, vij]; simp [hp1, hp2]
  have hinter : (Δ.psTriangle (t, p)).closedSimplex ∩
      (Δ.psTriangle (t', p')).closedSimplex = segment ℝ vi vij := by
    have hs1 := Δ.subTriangle_eq_psTriangle t hte rfl rfl
    have hs2 := Δ.subTriangle_eq_psTriangle t' hte' (p := p') hp1 hp2
    have hi := Δ.subTriangle_closedSimplex_inter_other hne hte hte'
    rw [hs1, hs2] at hi; exact hi
  have hmu0 := (Δ.triSplitEdgeRatio_pos hne hte hte').ne'
  have hmu_sym := Δ.triSplitEdgeRatio_symm hne s(vi, vj)
  let c1 := 1 - 1 / Δ.triSplitEdgeRatio t t' s(vi, vj)
  let c2 := 1 / Δ.triSplitEdgeRatio t t' s(vi, vj)
  have hvijk'_comb : vijk' = c1 • vijk + c2 • vij :=
    inv_aff_comb hmu0 (Δ.edgeSplit_eq_triSplit_smul_add_smul hne hte hte')
  have h002_step : ∀ {u : E2} (hu : u ∈ SimplexSpline.triVertices F),
      c1 * vertexOrd Δ q d ⟨u, hu⟩ ((2 / 3 : ℝ) • u + (1 / 3 : ℝ) • vijk) +
        c2 * vertexOrd Δ q d ⟨u, hu⟩ ((2 / 3 : ℝ) • u + (1 / 3 : ℝ) • vij) =
        vertexOrd Δ q d ⟨u, hu⟩ ((2 / 3 : ℝ) • u + (1 / 3 : ℝ) • vijk') := fun {u} hu ↦ by
    let w : Fin 2 → ℝ := ![c1, c2]
    let pts : Fin 2 → E2 :=
      ![(2 / 3 : ℝ) • u + (1 / 3 : ℝ) • vijk, (2 / 3 : ℝ) • u + (1 / 3 : ℝ) • vij]
    have hcomb : ∑ m : Fin 2, w m • pts m = (2 / 3 : ℝ) • u + (1 / 3 : ℝ) • vijk' := by
      rw [Fin.sum_univ_two]; dsimp only [w, pts]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hvijk'_comb]; module
    have haff := vertexOrd_affine Δ q d ⟨u, hu⟩ Finset.univ w pts
      (by simp only [w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, c1, c2]; ring)
    rw [hcomb, Fin.sum_univ_two] at haff; simpa [w, pts] using haff.symm
  have h_step : ∀ {q₁ q₂ : SubTriIdx}, psPt0 F (t', q₂) = psPt0 F (t, q₁) →
      psPt1 F (t', q₂) = psPt1 F (t, q₁) → psEdge F (t, q₁) = s(vi, vj) →
      c1 * bezierOrd012 Δ q d t q₁ + c2 * bezierOrd011 Δ q d t q₁ =
        bezierOrd012 Δ q d t' q₂ := fun {q₁ q₂} hq1 hq2 he_eq ↦ by
    have hpsv : psVert (t', q₂) = psVert (t, q₁) := Subtype.ext hq1
    have hmid_eq : psMid Δ (t, q₁) = vij := congrArg Δ.edgeSplit he_eq
    have h002_r : c1 * bezierOrd002 Δ q d t q₁ + c2 * bezierOrd001 Δ q d t q₁ =
        bezierOrd002 Δ q d t' q₂ := by
      dsimp only [bezierOrd002, bezierOrd001]; dsimp only [vijk, vij, vijk'] at h002_step
      rw [hpsv, hq1, hmid_eq]
      exact h002_step (u := psPt0 F (t, q₁)) (SimplexSpline.point_mem_triVertices F t q₁.1.1)
    have hmid := edgeMidBlossom_eq_interior Δ d hne.symm hq1 hq2; rw [he_eq] at hmid
    have hmu_ne : Δ.triSplitEdgeRatio t t' s(vi, vj) ≠ 0 := hmu0
    dsimp only [bezierOrd012, bezierOrd011, psLam, c1, c2] at hmid h002_r ⊢
    rw [hq1, hq2, hmid, ← h002_r]; field_simp [hmu_ne]; ring
  have h011_step : ∀ {q₁ q₂ : SubTriIdx}, psPt0 F (t', q₂) = psPt0 F (t, q₁) →
      psPt1 F (t', q₂) = psPt1 F (t, q₁) → psEdge F (t, q₁) = s(vi, vj) →
      bezierOrd011 Δ q d t q₁ = bezierOrd011 Δ q d t' q₂ := fun {q₁ q₂} hq1 hq2 he_eq ↦ by
    have hm1 := edgeMidBlossom_eq_interior Δ d hne.symm hq1 hq2
    have hm2 := edgeMidBlossom_eq_interior Δ d hne hq1.symm hq2.symm
    have hpsv : psVert (t', q₂) = psVert (t, q₁) := Subtype.ext hq1
    have hmid_q : psMid Δ (t', q₂) = psMid Δ (t, q₁) := by dsimp only [psMid, psEdge]; rw [hq1, hq2]
    have he_eq' : psEdge F (t', q₂) = s(vi, vj) := by
      dsimp only [psEdge]; rw [hq1, hq2]; exact he_eq
    rw [he_eq] at hm1; rw [he_eq'] at hm2
    dsimp only [bezierOrd011, bezierOrd001, psLam] at hm1 hm2 ⊢
    rw [hpsv, hmid_q, hq1, hq2, hm1, hm2, hmu_sym]; ring
  have h002_rel : c1 * bezierOrd002 Δ q d t p + c2 * bezierOrd001 Δ q d t p =
      bezierOrd002 Δ q d t' p' := by
    have hpsv : psVert (t', p') = psVert (t, p) := Subtype.ext hp1
    dsimp only [bezierOrd002, bezierOrd001]; rw [hpsv, hp1]
    exact h002_step (SimplexSpline.point_mem_triVertices F t p.1.1)
  have h012_rel := h_step hp1 hp2 rfl
  have h012_sw_rel := h_step (q₁ := subTriSwap p) (q₂ := subTriSwap p') hp2 hp1 Sym2.eq_swap
  have h011_eq := h011_step hp1 hp2 rfl
  have h011_sw_eq := h011_step (q₁ := subTriSwap p) (q₂ := subTriSwap p') hp2 hp1 Sym2.eq_swap
  have h111_eq : bezierOrd111 Δ q d t p = bezierOrd111 Δ q d t' p' := by
    dsimp only [bezierOrd111, psLam]; rw [hp1, hp2, h011_eq, h011_sw_eq]
  have h112_rel : c1 * bezierOrd112 Δ q d t p + c2 * bezierOrd111 Δ q d t p =
      bezierOrd112 Δ q d t' p' := by
    dsimp only [bezierOrd112, bezierOrd111, psLam]; rw [hp1, hp2]
    linear_combination
      (1 - Δ.edgeSplitRatio vi vj) * h012_rel + Δ.edgeSplitRatio vi vj * h012_sw_rel
  let cb := cubicBlossom_reconstructPiecePoly Δ q d
  have hmid' : (Δ.psTriangle (t', p')).points 1 = psMid Δ (t, p) := by
    dsimp only [psTri1, psMid, psEdge]; rw [hp1, hp2]
  have hexp_vijk' : ∀ a b, cubicBlossom (RP (t, p)) a b vijk' =
      c1 * cubicBlossom (RP (t, p)) a b vijk + c2 * cubicBlossom (RP (t, p)) a b vij :=
    fun a b ↦ by rw [hvijk'_comb]; exact cubicBlossom_affine_thd _ _ _ _ _ _
  have hpsv : psVert (t', p') = psVert (t, p) := Subtype.ext hp1
  refine iteratedFDeriv_eq_on_segment_of_c1_blossom he1 he2 hinter
    (by have e1 := cb (t, p) 0 0 0; have e2 := cb (t', p') 0 0 0; simp only [psTri0, hp1] at e1 e2
        rw [e1, e2]; simp [bezierTensor, bezierOrd000, hpsv, hp1])
    (by have e1 := cb (t, p) 0 0 1; have e2 := cb (t', p') 0 0 1
        simp only [psTri0, psTri1, hp1, hmid'] at e1 e2; rw [e1, e2]
        have hm' : psMid Δ (t', p') = psMid Δ (t, p) := hmid'
        simp [bezierTensor, bezierOrd001, hpsv, hp1, hm'])
    (by have e1 := cb (t, p) 0 1 1; have e2 := cb (t', p') 0 1 1
        simp only [psTri0, psTri1, hp1, hmid'] at e1 e2; rw [e1, e2]; simp [bezierTensor, h011_eq])
    (by have e1 := cb (t, p) 1 1 1; have e2 := cb (t', p') 1 1 1
        simp only [psTri1, hmid'] at e1 e2; rw [e1, e2]; simp [bezierTensor, h111_eq])
    (left_mem_affineSpan_pair ℝ vi vij) (right_mem_affineSpan_pair ℝ vi vij)
    (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ he1).2.2.1
    (triSplit_notMem_affineSpan_vertex_edgeSplit Δ t' hte') ?_ ?_ ?_
  · dsimp only [RP, vi, vij, vijk, vijk']; rw [hexp_vijk']
    have e1 := cb (t, p) 0 0 2; have e2 := cb (t, p) 0 0 1; have e3 := cb (t', p') 0 0 2
    simp only [psTri0, psTri1, psTri2, hp1] at e1 e2 e3; rw [e1, e2, e3]; simpa [bezierTensor]
  · dsimp only [RP, vi, vij, vijk, vijk']; rw [hexp_vijk']
    have e1 := cb (t, p) 0 1 2; have e2 := cb (t, p) 0 1 1; have e3 := cb (t', p') 0 1 2
    simp only [psTri0, psTri1, psTri2, hp1, hmid'] at e1 e2 e3
    rw [e1, e2, e3]; simpa [bezierTensor]
  · dsimp only [RP, vi, vij, vijk, vijk']; rw [hexp_vijk']
    have e1 := cb (t, p) 1 1 2; have e2 := cb (t, p) 1 1 1; have e3 := cb (t', p') 1 1 2
    simp only [psTri1, psTri2, hmid'] at e1 e2 e3; rw [e1, e2, e3]; simpa [bezierTensor]
private lemma psTri_pt0_ne_pt1 (a₁ a₂ : ι × SubTriIdx) : psPt0 F a₁ ≠ psMid Δ a₂ := fun h ↦ by
  have hm : psPt0 F a₁ ∈ SimplexSpline.triVertices F :=
    SimplexSpline.point_mem_triVertices F a₁.1 a₁.2.1.1
  rw [h] at hm; exact Δ.edgeSplit_notMem_triVertices (psEdge_mem_triEdges a₂) hm
private lemma psTri_pt0_ne_pt2 (a₁ a₂ : ι × SubTriIdx) : psPt0 F a₁ ≠ Δ.triSplit a₂.1 :=
  Δ.vertex_ne_triSplit (SimplexSpline.point_mem_triVertices F a₁.1 a₁.2.1.1) a₂.1
private lemma psTri_pt1_ne_pt2 (a₁ a₂ : ι × SubTriIdx) : psMid Δ a₁ ≠ Δ.triSplit a₂.1 :=
  (Δ.triSplit_ne_edgeSplit (psEdge_mem_triEdges a₁)).symm
private lemma psTri_edgeSplit_eq_imp {a₁ a₂ : ι × SubTriIdx} (heq : psMid Δ a₁ = psMid Δ a₂) :
    psEdge F a₁ = psEdge F a₂ :=
  Δ.edgeSplit_injOn_triEdges (psEdge_mem_triEdges a₁) (psEdge_mem_triEdges a₂) heq
private lemma reconstruct_match_edgeSplit_vertex (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    {a₁ a₂ : ι × SubTriIdx} {w : E2} (hw₁ : psMid Δ a₁ = w) (hw₂ : psMid Δ a₂ = w) :
    (reconstructPiecePoly Δ q d a₁).1 w = (reconstructPiecePoly Δ q d a₂).1 w ∧
      fderiv ℝ (reconstructPiecePoly Δ q d a₁).1 w =
        fderiv ℝ (reconstructPiecePoly Δ q d a₂).1 w := by
  subst hw₁; have hedge := psTri_edgeSplit_eq_imp Δ hw₂.symm
  refine val_fderiv_eq_of_iteratedFDeriv fun n hn ↦ ?_; rw [Sym2.eq_iff] at hedge
  by_cases ht : a₁.1 = a₂.1
  · rcases a₁ with ⟨t, p₁⟩; rcases a₂ with ⟨t₂, p₂⟩; dsimp only at ht hedge; subst ht
    rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(Subtype.ext (Prod.ext ((F t).independent.injective h1)
        ((F t).independent.injective h2)) : p₁ = p₂)]
    · exact (Subtype.ext (Prod.ext ((F t).independent.injective h2.symm)
        ((F t).independent.injective h1.symm)) : p₂ = subTriSwap p₁) ▸
          reconstruct_match_swap Δ q d t p₁ n hn (psMid Δ (t, p₁)) (left_mem_segment ℝ _ _)
  · rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact reconstruct_match_other Δ q d ht h1.symm h2.symm n hn
        (psMid Δ a₁) (right_mem_segment ℝ _ _)
    · exact (reconstruct_match_other Δ q d ht (p' := subTriSwap a₂.2) h1.symm h2.symm
        n hn (psMid Δ a₁) (right_mem_segment ℝ _ _)).trans
        (hw₂ ▸ (reconstruct_match_swap Δ q d a₂.1 a₂.2 n hn
          (psMid Δ a₂) (left_mem_segment ℝ _ _)).symm)
private lemma reconstruct_match_triSplit_vertex (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (t : ι) (p₁ p₂ : SubTriIdx) :
    let w := Δ.triSplit t
    (reconstructPiecePoly Δ q d (t, p₁)).1 w = (reconstructPiecePoly Δ q d (t, p₂)).1 w ∧
      fderiv ℝ (reconstructPiecePoly Δ q d (t, p₁)).1 w =
        fderiv ℝ (reconstructPiecePoly Δ q d (t, p₂)).1 w := by
  let RP := reconstructPiecePoly Δ q d; let cb := cubicBlossom_reconstructPiecePoly Δ q d
  dsimp only; set w := Δ.triSplit t
  have hval : (RP (t, p₁)).1 w = (RP (t, p₂)).1 w := by
    have b1 := cb (t, p₁) 2 2 2; have b2 := cb (t, p₂) 2 2 2; simp only [psTri2] at b1 b2
    dsimp only [w]; rw [← cubicBlossom_diag, ← cubicBlossom_diag, b1, b2]; rfl
  refine ⟨hval, fderiv_eq_of_cubicBlossom_two_same_triangle (F t) w hval fun m ↦ ?_⟩
  have htr : ∀ {p q' : SubTriIdx} {u : E2},
      (∀ n ≤ 1, iteratedFDeriv ℝ n (RP (t, p)).1 w = iteratedFDeriv ℝ n (RP (t, q')).1 w) →
      cubicBlossom (RP (t, p)) w w u = cubicBlossom (RP (t, q')) w w u := fun h ↦ by
    obtain ⟨hv0, hfd⟩ := val_fderiv_eq_of_iteratedFDeriv h
    rw [cubicBlossom_two_same_eq_fderiv, hv0, hfd, ← cubicBlossom_two_same_eq_fderiv]
  have hside : ∀ p : SubTriIdx,
      cubicBlossom (RP (t, p)) w w ((F t).points m) = bezierOrd022 Δ q d t (subTriCanon m) := by
    intro p; rcases fin_three_eq_of_subTriIdx p m with rfl | rfl | rfl
    · have e := cb (t, p) 0 2 2; simp only [psTri0, psTri2] at e
      rw [cubicBlossom_comm13, e, bezierTensor, bezierOrd022_canon]
    · rw [htr fun n hn ↦ reconstruct_match_swap Δ q d t p n hn w (right_mem_segment ℝ _ _),
        cubicBlossom_comm13]
      have e := cb (t, subTriSwap p) 0 2 2
      simp only [subTriSwap, bezierTensor, psTri0, psTri2, psPt0] at e
      dsimp only [RP, w, subTriSwap]; rw [e, bezierOrd022_canon]
    · rw [htr fun n hn ↦ reconstruct_match_adj Δ q d t p n hn w (right_mem_segment ℝ _ _),
        htr fun n hn ↦ reconstruct_match_swap Δ q d t (subTriAdj p) n hn w
          (right_mem_segment ℝ _ _), cubicBlossom_comm13]
      have e := cb (t, subTriSwap (subTriAdj p)) 0 2 2
      simp only [subTriSwap, subTriAdj, bezierTensor, psTri0, psTri2, psPt0] at e
      dsimp only [RP, w, subTriSwap, subTriAdj]; rw [e, bezierOrd022_canon]
  exact (hside p₁).trans (hside p₂).symm
private lemma reconstruct_pairwise_vertex_eq (q : VertexTriangles Δ)
    (d : DualIdx F Δ → ℝ) (a₁ a₂ : ι × SubTriIdx) {w : E2}
    (hw1 : w ∈ SimplexSpline.triVertexSet (Δ.psTriangle a₁))
    (hw2 : w ∈ SimplexSpline.triVertexSet (Δ.psTriangle a₂)) :
    (reconstructPiecePoly Δ q d a₁).1 w = (reconstructPiecePoly Δ q d a₂).1 w ∧
      fderiv ℝ (reconstructPiecePoly Δ q d a₁).1 w =
        fderiv ℝ (reconstructPiecePoly Δ q d a₂).1 w := by
  simp only [SimplexSpline.mem_triVertexSet_iff, psTri0, psTri1, psTri2] at hw1 hw2
  rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h2 | h2 | h2
  · exact reconstruct_match_vertex Δ q d rfl h2.symm
  · exact absurd h2 (psTri_pt0_ne_pt1 Δ a₁ a₂)
  · exact absurd h2 (psTri_pt0_ne_pt2 Δ a₁ a₂)
  · exact absurd h2.symm (psTri_pt0_ne_pt1 Δ a₂ a₁)
  · exact reconstruct_match_edgeSplit_vertex Δ q d rfl h2.symm
  · exact absurd h2 (psTri_pt1_ne_pt2 Δ a₁ a₂)
  · exact absurd h2.symm (psTri_pt0_ne_pt2 Δ a₂ a₁)
  · exact absurd h2.symm (psTri_pt1_ne_pt2 Δ a₂ a₁)
  · rcases a₁ with ⟨t₁, p₁⟩; rcases a₂ with ⟨t₂, p₂⟩; dsimp only at h2
    obtain ht : t₁ = t₂ := by by_contra hne; exact Δ.triSplit_ne_of_ne hne h2
    subst ht; exact reconstruct_match_triSplit_vertex Δ q d t₁ p₁ p₂
private lemma reconstruct_pairwise_edge_eq (q : VertexTriangles Δ)
    (d : DualIdx F Δ → ℝ) {a₁ a₂ : ι × SubTriIdx} (ha : a₁ ≠ a₂) {u v : E2}
    (huv1 : s(u, v) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle a₁))
    (huv2 : s(u, v) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle a₂))
    (n : ℕ) (hn : n ≤ 1) {x : E2} (hxseg : x ∈ segment ℝ u v) :
    iteratedFDeriv ℝ n (reconstructPiecePoly Δ q d a₁).1 x =
      iteratedFDeriv ℝ n (reconstructPiecePoly Δ q d a₂).1 x := by
  have ne_edge : ∀ b₁ b₂, s(psPt0 F b₁, psMid Δ b₁) = s(psMid Δ b₂, Δ.triSplit b₂.1) ∨
      s(psPt0 F b₁, psMid Δ b₁) = s(Δ.triSplit b₂.1, psPt0 F b₂) ∨
      s(psMid Δ b₁, Δ.triSplit b₁.1) = s(Δ.triSplit b₂.1, psPt0 F b₂) → False := by
    rintro b₁ b₂ (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
    exacts [psTri_pt0_ne_pt1 Δ b₁ b₂ h₁, psTri_pt0_ne_pt2 Δ b₁ b₂ h₁,
      psTri_pt0_ne_pt2 Δ b₁ b₂ h₁, psTri_pt1_ne_pt2 Δ b₁ b₂ h₂,
      psTri_pt1_ne_pt2 Δ b₁ b₂ h₁, psTri_pt0_ne_pt1 Δ b₂ b₁ h₁.symm]
  have seg_of : ∀ {u₀ v₀ q₁ q₂ : E2}, s(u₀, v₀) = s(q₁, q₂) → x ∈ segment ℝ u₀ v₀ →
      x ∈ segment ℝ q₁ q₂ := fun {u₀ v₀ _ _} h hx ↦ by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hx, segment_symm ℝ u₀ v₀ ▸ hx]
  have p_ext : ∀ {t : ι} {p q' : SubTriIdx}, (F t).points p.1.1 = (F t).points q'.1.1 →
      (F t).points p.1.2 = (F t).points q'.1.2 → p = q' := fun h1' h2' ↦
    Subtype.ext (Prod.ext ((F _).independent.injective h1') ((F _).independent.injective h2'))
  simp only [SimplexSpline.mem_triEdgeSet_iff, psTri0, psTri1, psTri2] at huv1 huv2
  rcases huv1 with h1 | h1 | h1 <;> rcases huv2 with h2 | h2 | h2
  all_goals try exact absurd (Or.inl (h1.symm.trans h2)) (ne_edge a₁ a₂)
  all_goals try exact absurd (Or.inr (Or.inl (h1.symm.trans h2))) (ne_edge a₁ a₂)
  all_goals try exact absurd (Or.inr (Or.inr (h1.symm.trans h2))) (ne_edge a₁ a₂)
  all_goals try exact absurd (Or.inl (h2.symm.trans h1)) (ne_edge a₂ a₁)
  all_goals try exact absurd (Or.inr (Or.inl (h2.symm.trans h1))) (ne_edge a₂ a₁)
  all_goals try exact absurd (Or.inr (Or.inr (h2.symm.trans h1))) (ne_edge a₂ a₁)
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨hv, hm⟩ | ⟨_, hm⟩
    · rcases Sym2.eq_iff.mp (psTri_edgeSplit_eq_imp Δ hm) with ⟨_, h⟩ | ⟨_, h⟩
      · have ht_ne : a₁.1 ≠ a₂.1 := fun ht ↦ by
          rcases a₁ with ⟨t₁, p₁⟩; rcases a₂ with ⟨t₂, p₂⟩; dsimp only at ht hv h ha; subst ht
          exact ha (Prod.ext rfl (p_ext hv h))
        exact reconstruct_match_other Δ q d ht_ne hv.symm h.symm n hn x (seg_of h1 hxseg)
      · exact absurd ((F a₁.1).independent.injective (hv.trans h.symm)) a₁.2.2
    · exact absurd hm.symm (psTri_pt0_ne_pt1 Δ a₂ a₁)
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨hm, ht⟩ | ⟨h, _⟩
    · obtain ht' : a₁.1 = a₂.1 := by by_contra hne; exact Δ.triSplit_ne_of_ne hne ht
      rcases a₁ with ⟨t₁, p₁⟩; rcases a₂ with ⟨t₂, p₂⟩; dsimp only at ht' hm ha; subst ht'
      rcases Sym2.eq_iff.mp (psTri_edgeSplit_eq_imp Δ hm) with ⟨h_a, h_b⟩ | ⟨h_a, h_b⟩
      · exact absurd (Prod.ext rfl (p_ext h_a h_b) : (t₁, p₁) = (t₁, p₂)) ha
      · exact (p_ext h_b.symm h_a.symm : p₂ = subTriSwap p₁) ▸
          reconstruct_match_swap Δ q d t₁ p₁ n hn x (seg_of h1 hxseg)
    · exact absurd h (psTri_pt1_ne_pt2 Δ a₁ a₂)
  · rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨ht, hv⟩ | ⟨h, _⟩
    · obtain ht' : a₁.1 = a₂.1 := by by_contra hne; exact Δ.triSplit_ne_of_ne hne ht
      rcases a₁ with ⟨t₁, p₁⟩; rcases a₂ with ⟨t₂, p₂⟩; dsimp only at ht' hv ha; subst ht'
      have hv' : p₁.1.1 = p₂.1.1 := (F t₁).independent.injective hv
      rcases fin_three_eq_of_subTriIdx p₁ p₂.1.2 with h_eq | h_eq | h_eq
      · exact absurd (h_eq.trans hv').symm p₂.2
      · exact absurd (Prod.ext rfl (Subtype.ext (Prod.ext hv' h_eq.symm)) : (t₁, p₁) = (t₁, p₂)) ha
      · exact (Subtype.ext (Prod.ext hv'.symm h_eq) : p₂ = subTriAdj p₁) ▸
          reconstruct_match_adj Δ q d t₁ p₁ n hn x
            (segment_symm ℝ (psPt0 F (t₁, p₁)) (Δ.triSplit t₁) ▸ seg_of h1 hxseg)
    · exact absurd h.symm (psTri_pt0_ne_pt2 Δ a₂ a₁)
private lemma reconstruct_pairwise_iteratedFDeriv_eq (q : VertexTriangles Δ)
    (d : DualIdx F Δ → ℝ) (a₁ a₂ : ι × SubTriIdx) (n : ℕ) (hn : n ≤ 1)
    {x : E2} (hx : x ∈ (Δ.psTriangle a₁).closedSimplex ∩ (Δ.psTriangle a₂).closedSimplex) :
    iteratedFDeriv ℝ n (reconstructPiecePoly Δ q d a₁).1 x =
      iteratedFDeriv ℝ n (reconstructPiecePoly Δ q d a₂).1 x := by
  by_cases ha : a₁ = a₂; · rw [ha]
  rcases Δ.isConformalTriangulation_psTriangle a₁ a₂ ha with
    hemp | ⟨w, hw1, hw2, hw⟩ | ⟨u, v, huv1, huv2, huv⟩
  · rw [hemp] at hx; exact hx.elim
  · obtain rfl : x = w := Set.mem_singleton_iff.mp (hw ▸ hx)
    obtain ⟨hv, hf⟩ := reconstruct_pairwise_vertex_eq Δ q d a₁ a₂ hw1 hw2
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
      ext m <;> simp [iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hv, hf]
  · exact reconstruct_pairwise_edge_eq Δ q d ha huv1 huv2 n hn (huv ▸ hx)
private noncomputable def rawReconstruct (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) (x : E2) :
    ℝ := by classical exact if h : ∃ a : ι × SubTriIdx, x ∈ (Δ.psTriangle a).closedSimplex then
  (reconstructPiecePoly Δ q d h.choose).1 x else 0
private lemma rawReconstruct_apply_of_mem (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (a : ι × SubTriIdx) {x : E2} (hx : x ∈ (Δ.psTriangle a).closedSimplex) :
    rawReconstruct Δ q d x = (reconstructPiecePoly Δ q d a).1 x := by
  classical have hex : ∃ b : ι × SubTriIdx, x ∈ (Δ.psTriangle b).closedSimplex := ⟨a, hx⟩
  simp only [rawReconstruct, dite_eq_left hex]; simpa [iteratedFDeriv_zero_eq_comp] using
    congrArg (fun M ↦ M ![]) (reconstruct_pairwise_iteratedFDeriv_eq Δ q d
      hex.choose a 0 (by decide) ⟨hex.choose_spec, hx⟩)
private lemma rawReconstruct_contDiffOn (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) :
    ContDiffOn ℝ 1 (rawReconstruct Δ q d) (SimplexSpline.triDomain F) := by
  rw [← Δ.triDomain_psTriangle]; exact (contDiffOn_iUnion_closedSimplex_iff Δ.psTriangle 1
    (fun a ↦ (SimplexSpline.contDiff_of_mem_polyFun2 (reconstructPiecePoly Δ q d a).2).of_le le_top)
    (fun _ _ hx ↦ rawReconstruct_apply_of_mem Δ q d _ hx)).mpr
    (fun a₁ a₂ n hn _ hx ↦ reconstruct_pairwise_iteratedFDeriv_eq Δ q d a₁ a₂ n hn hx)
/-- Reconstruct a global $C^1$ cubic Powell--Sabin spline in $\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$
from arbitrary dual coefficients `d : DualIdx F Δ → ℝ`. -/
noncomputable def reconstructC1Spline (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) :
    C1SplineSpace Δ := ⟨fun y ↦ rawReconstruct Δ q d y.1,
  ⟨(rawReconstruct_contDiffOn Δ q d).congr fun _ hx ↦
     extendDomain_apply_mem (fun y : SimplexSpline.triDomain F ↦ rawReconstruct Δ q d y.1) hx,
   fun a ↦ ⟨reconstructPiecePoly Δ q d a, fun _ hy ↦ rawReconstruct_apply_of_mem Δ q d a hy⟩⟩⟩
/-- On each subtriangle `a`, `piecePoly` of `reconstructC1Spline Δ q d` equals
`reconstructPiecePoly Δ q d a`. -/
theorem piecePoly_reconstructC1Spline (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (a : ι × SubTriIdx) :
    piecePoly Δ (reconstructC1Spline Δ q d) a = reconstructPiecePoly Δ q d a :=
  eq_piecePoly_of_eq_on_closedSimplex Δ _ a fun _ hx ↦ rawReconstruct_apply_of_mem Δ q d a hx
private lemma exists_subTri_of_psBoundaryEdge (e' : Δ.psBoundaryEdges) :
    ∃ (t : ι) (p : SubTriIdx), psEdge F (t, p) ∈ SimplexSpline.triEdgeSet (F t) ∧
      e'.1 = s(psPt0 F (t, p), psMid Δ (t, p)) := by
  obtain ⟨e, he, v, hve, heq⟩ := (Δ.mem_psBoundaryEdges_iff).mp e'.2
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp ((mem_boundaryEdges_iff_card_attachedTriangles
    Δ.conformal (boundaryEdges_subset_triEdges F he)).mp he)
  have hte : e ∈ SimplexSpline.triEdgeSet (F t) :=
    mem_attachedTriangles_iff.mp (ht ▸ Finset.mem_singleton_self _)
  induction e using Sym2.ind with
  | _ u₀ w₀ =>
    obtain ⟨w, hvw⟩ : ∃ w, s(u₀, w₀) = s(v, w) := (Sym2.mem_iff.mp hve).elim
      (fun h ↦ ⟨w₀, h ▸ rfl⟩) (fun h ↦ ⟨u₀, h ▸ Sym2.eq_swap⟩); rw [hvw] at hte heq
    obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := PowellSabinRefinement.existsUnique_subTriIdx_eq t hte
    exact ⟨t, p, by dsimp only [psEdge, psPt0, psPt1]; rw [hp1, hp2]; exact hte,
      by dsimp only [psMid, psEdge, psPt0, psPt1]; rw [hp1, hp2]; exact heq⟩
/-- Evaluating `dualFunctional Δ q idx` on `reconstructC1Spline Δ q d` recovers `d idx`. -/
theorem dualFunctional_reconstructC1Spline (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (idx : DualIdx F Δ) : dualFunctional Δ q idx (reconstructC1Spline Δ q d) = d idx := by
  cases idx with
  | vertex v r =>
    obtain ⟨t, ht⟩ := exists_incident_tri v
    obtain ⟨j, hj⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp ht
    rw [dualFunctional_vertex, betaVertex_eq_of_subTri Δ q v r _
      (p := ⟨(j, j + 1), by fin_cases j <;> decide⟩) hj, piecePoly_reconstructC1Spline,
      reconstruct_vertexOrd_line Δ q d _ v hj]
    dsimp only [vertexOrd]; simp [triBary_points]
  | subTri a =>
    have hte := psEdge_mem_triEdgeSet F a
    have hlam0 := (Δ.edgeSplitRatio_pos (psEdge_mem_triEdges a)).ne'
    have b002 := cubicBlossom_reconstructPiecePoly Δ q d a 0 0 2
    have b012 := cubicBlossom_reconstructPiecePoly Δ q d a 0 1 2
    simp only [psTri0, psTri1, psTri2] at b002 b012
    rw [dualFunctional_subTri, betaSubTri_eq_subTriPoly Δ _ a.1 hte rfl rfl,
      subTriPoly_eq_piecePoly Δ _ a.1 hte rfl rfl, piecePoly_reconstructC1Spline,
      edgeSplit_snd_comb Δ a, cubicBlossom_affine_snd, b002, b012]
    dsimp only [bezierTensor, bezierOrd012, psLam]; field_simp [hlam0]; ring
  | bdryEdge e' =>
    obtain ⟨t, p, hte', heq'⟩ := exists_subTri_of_psBoundaryEdge Δ e'
    have hlam0 := (Δ.edgeSplitRatio_pos ((SimplexSpline.mem_triEdges_iff F).mpr ⟨t, hte'⟩)).ne'
    have he_sub : (⟨s(psPt0 F (t, p), psMid Δ (t, p)), heq' ▸ e'.2⟩ : Δ.psBoundaryEdges) = e' :=
      Subtype.ext heq'.symm
    have b001 := cubicBlossom_reconstructPiecePoly Δ q d (t, p) 0 0 1
    have b011 := cubicBlossom_reconstructPiecePoly Δ q d (t, p) 0 1 1
    simp only [psTri0, psTri1] at b001 b011
    rw [dualFunctional_bdryEdge, betaBdryEdge_eq_subTriPoly Δ _ e' hte' heq',
      subTriPoly_eq_piecePoly Δ _ t hte' rfl rfl, piecePoly_reconstructC1Spline]
    conv_lhs => arg 4; rw [edgeSplit_snd_comb Δ (t, p)]
    rw [cubicBlossom_affine_snd, b001, b011]
    dsimp only [bezierTensor, bezierOrd011, bezierOrd001, psLam]
    rw [edgeMidBlossom_eq_bdry Δ d t p (heq' ▸ e'.2), he_sub]; field_simp [hlam0]; ring
/-! ### 2. Bundled Isomorphism and Dimension Formula -/
/-- Canonical linear isomorphism $\mathbb{S}_3^1(\Delta_{\mathrm{PS}}) \simeq_{\mathbb{R}}
(\mathcal{S}^* \to \mathbb{R})$ induced by `dualFunctional Δ q`. -/
@[expose] noncomputable def c1SplineEquivDual (q : VertexTriangles Δ) :
    C1SplineSpace Δ ≃ₗ[ℝ] (DualIdx F Δ → ℝ) where
  toFun S idx := dualFunctional Δ q idx S
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun := reconstructC1Spline Δ q
  left_inv S := by
    apply Subtype.ext; ext y
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (Eq.mp (congrArg (y.1 ∈ ·) Δ.triDomain_psTriangle.symm) y.2)
    let S' := reconstructC1Spline Δ q (fun idx ↦ dualFunctional Δ q idx S)
    have hpoly : piecePoly Δ S' a = piecePoly Δ S a := by
      rw [piecePoly_reconstructC1Spline, polyFun2_eq_iff_cubicBlossom_points (Δ.psTriangle a)]
      intro _ _ _; rw [cubicBlossom_reconstructPiecePoly, piecePoly_blossom_eq_bezierTensor]
    exact (hpoly ▸ piecePoly_apply Δ S' a ha).symm.trans (piecePoly_apply Δ S a ha)
  right_inv d := by ext idx; exact dualFunctional_reconstructC1Spline Δ q d idx
@[simp] theorem c1SplineEquivDual_apply (q : VertexTriangles Δ) (S : C1SplineSpace Δ)
    (idx : DualIdx F Δ) : c1SplineEquivDual Δ q S idx = dualFunctional Δ q idx S := rfl
@[simp] theorem c1SplineEquivDual_symm_apply (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ) :
    (c1SplineEquivDual Δ q).symm d = reconstructC1Spline Δ q d := rfl
/-- Finite dimensionality of `C1SplineSpace Δ` from an explicit choice `q : VertexTriangles Δ`. -/
theorem moduleFinite_c1SplineSpace_of_vertexTriangles (q : VertexTriangles Δ) :
    Module.Finite ℝ (C1SplineSpace Δ) := Module.Finite.equiv (c1SplineEquivDual Δ q).symm
instance instModuleFiniteC1SplineSpace : Module.Finite ℝ (C1SplineSpace Δ) :=
  let ⟨q⟩ := nonempty_vertexTriangles Δ; moduleFinite_c1SplineSpace_of_vertexTriangles Δ q
/-- **Dimension formula** (Section 2.3, line 208):
$\dim_{\mathbb{R}} \mathbb{S}_3^1(\Delta_{\mathrm{PS}}) = 3|V| + 4|E|$. -/
theorem finrank_c1SplineSpace : Module.finrank ℝ (C1SplineSpace Δ) =
    3 * (SimplexSpline.triVertices F).card + 4 * (SimplexSpline.triEdges F).card := by
  let ⟨q⟩ := nonempty_vertexTriangles Δ
  rw [(c1SplineEquivDual Δ q).finrank_eq, Module.finrank_pi_fintype ℝ]; simp [card_dualIdx]
/-! ### 3. B-Spline Basis $\mathcal{S}$ and Theorem 2 -/
/-- Unified B-spline basis family $\mathcal{S}$ indexed by `DualIdx F Δ`. -/
@[expose] noncomputable def c1Basis (q : VertexTriangles Δ) (d : DualIdx F Δ) : C1SplineSpace Δ :=
  by classical exact reconstructC1Spline Δ q (fun idx ↦ if idx = d then 1 else 0)
/-- Vertex B-spline basis function $B_{i,r}^v$ (`\eqref{eq:c1_basis_v}`). -/
@[expose] noncomputable def c1BasisVertex (q : VertexTriangles Δ) (v : SimplexSpline.triVertices F)
    (r : Fin 3) : C1SplineSpace Δ := c1Basis Δ q (.vertex v r)
/-- Subtriangle B-spline basis function $B_{i,j,k}^t$ (`\eqref{eq:c1_basis_t}`). -/
@[expose] noncomputable def c1BasisSubTri (q : VertexTriangles Δ) (a : ι × SubTriIdx) :
    C1SplineSpace Δ := c1Basis Δ q (.subTri a)
/-- Boundary-edge B-spline basis function $B_{i,j}^e$ (`\eqref{eq:c1_basis_e}`). -/
@[expose] noncomputable def c1BasisBdryEdge (q : VertexTriangles Δ) (e' : Δ.psBoundaryEdges) :
    C1SplineSpace Δ := c1Basis Δ q (.bdryEdge e')
theorem c1Basis_vertex (q : VertexTriangles Δ) (v : SimplexSpline.triVertices F) (r : Fin 3) :
    c1Basis Δ q (.vertex v r) = c1BasisVertex Δ q v r := rfl
theorem c1Basis_subTri (q : VertexTriangles Δ) (a : ι × SubTriIdx) :
    c1Basis Δ q (.subTri a) = c1BasisSubTri Δ q a := rfl
theorem c1Basis_bdryEdge (q : VertexTriangles Δ) (e' : Δ.psBoundaryEdges) :
    c1Basis Δ q (.bdryEdge e') = c1BasisBdryEdge Δ q e' := rfl
@[simp] theorem dualFunctional_c1Basis (q : VertexTriangles Δ) (d idx : DualIdx F Δ)
    [Decidable (idx = d)] : dualFunctional Δ q idx (c1Basis Δ q d) = if idx = d then 1 else 0 := by
  classical dsimp only [c1Basis]; rw [dualFunctional_reconstructC1Spline]; split_ifs <;> rfl
private lemma dualFunctional_c1Basis_of_ne (q : VertexTriangles Δ) {d idx : DualIdx F Δ}
    (h : idx ≠ d) : dualFunctional Δ q idx (c1Basis Δ q d) = 0 := by classical simp [h]
@[simp] theorem betaVertex_c1BasisVertex (q : VertexTriangles Δ)
    (v v' : SimplexSpline.triVertices F) (r r' : Fin 3) [Decidable (v = v' ∧ r = r')] :
    betaVertex Δ q v r (c1BasisVertex Δ q v' r') = if v = v' ∧ r = r' then 1 else 0 := by
  classical exact (dualFunctional_c1Basis Δ q (.vertex v' r') (.vertex v r)).trans (by simp)
@[simp] theorem betaSubTri_c1BasisSubTri (q : VertexTriangles Δ) (a a' : ι × SubTriIdx)
    [Decidable (a = a')] : betaSubTri Δ a (c1BasisSubTri Δ q a') = if a = a' then 1 else 0 := by
  classical exact (dualFunctional_c1Basis Δ q (.subTri a') (.subTri a)).trans (by simp)
@[simp] theorem betaBdryEdge_c1BasisBdryEdge (q : VertexTriangles Δ) (e e' : Δ.psBoundaryEdges)
    [Decidable (e = e')] : betaBdryEdge Δ e (c1BasisBdryEdge Δ q e') = if e = e' then 1 else 0 := by
  classical exact (dualFunctional_c1Basis Δ q (.bdryEdge e') (.bdryEdge e)).trans (by simp)
@[simp] theorem betaVertex_c1BasisSubTri (q : VertexTriangles Δ) (v : SimplexSpline.triVertices F)
    (r : Fin 3) (a : ι × SubTriIdx) : betaVertex Δ q v r (c1BasisSubTri Δ q a) = 0 := by
  rw [← dualFunctional_vertex]; exact dualFunctional_c1Basis_of_ne Δ q (by simp)
@[simp] theorem betaVertex_c1BasisBdryEdge (q : VertexTriangles Δ) (v : SimplexSpline.triVertices F)
    (r : Fin 3) (e' : Δ.psBoundaryEdges) : betaVertex Δ q v r (c1BasisBdryEdge Δ q e') = 0 := by
  rw [← dualFunctional_vertex]; exact dualFunctional_c1Basis_of_ne Δ q (by simp)
@[simp] theorem betaSubTri_c1BasisVertex (q : VertexTriangles Δ) (a : ι × SubTriIdx)
    (v : SimplexSpline.triVertices F) (r : Fin 3) : betaSubTri Δ a (c1BasisVertex Δ q v r) = 0 := by
  rw [← dualFunctional_subTri]; exact dualFunctional_c1Basis_of_ne Δ q (by simp)
@[simp] theorem betaSubTri_c1BasisBdryEdge (q : VertexTriangles Δ) (a : ι × SubTriIdx)
    (e' : Δ.psBoundaryEdges) : betaSubTri Δ a (c1BasisBdryEdge Δ q e') = 0 := by
  rw [← dualFunctional_subTri]; exact dualFunctional_c1Basis_of_ne Δ q (by simp)
@[simp] theorem betaBdryEdge_c1BasisVertex (q : VertexTriangles Δ) (e' : Δ.psBoundaryEdges)
    (v : SimplexSpline.triVertices F) (r : Fin 3) :
    betaBdryEdge Δ e' (c1BasisVertex Δ q v r) = 0 := by
  rw [← dualFunctional_bdryEdge]; exact dualFunctional_c1Basis_of_ne Δ q (by simp)
@[simp] theorem betaBdryEdge_c1BasisSubTri (q : VertexTriangles Δ) (e' : Δ.psBoundaryEdges)
    (a : ι × SubTriIdx) : betaBdryEdge Δ e' (c1BasisSubTri Δ q a) = 0 := by
  rw [← dualFunctional_bdryEdge]; exact dualFunctional_c1Basis_of_ne Δ q (by simp)
/-- Bundled `Module.Basis` for $\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ formed by $\mathcal{S}$. -/
@[expose] noncomputable def c1BasisModuleBasis (q : VertexTriangles Δ) :
    Module.Basis (DualIdx F Δ) ℝ (C1SplineSpace Δ) := .ofEquivFun (c1SplineEquivDual Δ q)
@[simp] theorem c1BasisModuleBasis_apply (q : VertexTriangles Δ) (d : DualIdx F Δ) :
    c1BasisModuleBasis Δ q d = c1Basis Δ q d := by
  classical exact congrArg (reconstructC1Spline Δ q) (funext fun i ↦ Pi.single_apply d (1 : ℝ) i)
@[simp] theorem c1BasisModuleBasis_repr (q : VertexTriangles Δ) (S : C1SplineSpace Δ)
    (d : DualIdx F Δ) : (c1BasisModuleBasis Δ q).repr S d = dualFunctional Δ q d S :=
  Module.Basis.ofEquivFun_repr_apply (c1SplineEquivDual Δ q) S d
private lemma sum_dualIdx {M : Type*} [AddCommMonoid M] (g : DualIdx F Δ → M) :
    ∑ d : DualIdx F Δ, g d =
      (∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3, g (.vertex v r)) +
        (∑ a : ι × SubTriIdx, g (.subTri a)) +
        (∑ e' : Δ.psBoundaryEdges, g (.bdryEdge e')) := by
  let f : (SimplexSpline.triVertices F × Fin 3) ⊕ (ι × SubTriIdx) ⊕ Δ.psBoundaryEdges →
      DualIdx F Δ := Sum.elim (fun p ↦ .vertex p.1 p.2) (Sum.elim .subTri .bdryEdge)
  rw [← Fintype.sum_bijective f
    ⟨by rintro (⟨_, _⟩ | a | e') (⟨_, _⟩ | b | f') h <;> cases h <;> rfl,
     by rintro (⟨v, r⟩ | a | e')
        exacts [⟨Sum.inl (v, r), rfl⟩, ⟨Sum.inr (Sum.inl a), rfl⟩,
          ⟨Sum.inr (Sum.inr e'), rfl⟩]⟩ _ g (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]; simp [f, add_assoc]
/-- **Theorem 2**: $\mathcal{S}$ is a basis of
$\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ with unique expansion in the dual functionals. -/
theorem th_c1_basis (q : VertexTriangles Δ) (S : C1SplineSpace Δ) :
    S = (∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3,
          betaVertex Δ q v r S • c1BasisVertex Δ q v r) +
        (∑ a : ι × SubTriIdx, betaSubTri Δ a S • c1BasisSubTri Δ q a) +
        (∑ e' : Δ.psBoundaryEdges, betaBdryEdge Δ e' S • c1BasisBdryEdge Δ q e') := by
  have hrepr := (c1BasisModuleBasis Δ q).sum_repr S
  simp only [c1BasisModuleBasis_repr, c1BasisModuleBasis_apply, sum_dualIdx] at hrepr
  simpa only [c1Basis_vertex, c1Basis_subTri, c1Basis_bdryEdge,
    dualFunctional_vertex, dualFunctional_subTri, dualFunctional_bdryEdge] using hrepr.symm
/-- Uniqueness of the B-spline expansion coefficients in Theorem 2. -/
theorem th_c1_basis_unique (q : VertexTriangles Δ) (S : C1SplineSpace Δ)
    (cV : SimplexSpline.triVertices F → Fin 3 → ℝ)
    (cT : ι × SubTriIdx → ℝ) (cE : Δ.psBoundaryEdges → ℝ)
    (hS : S = (∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3, cV v r • c1BasisVertex Δ q v r) +
        (∑ a : ι × SubTriIdx, cT a • c1BasisSubTri Δ q a) +
        (∑ e' : Δ.psBoundaryEdges, cE e' • c1BasisBdryEdge Δ q e')) :
    (∀ v r, cV v r = betaVertex Δ q v r S) ∧
      (∀ a, cT a = betaSubTri Δ a S) ∧ (∀ e', cE e' = betaBdryEdge Δ e' S) := by
  classical subst S; refine ⟨fun v r ↦ ?_, fun a ↦ ?_, fun e' ↦ ?_⟩ <;>
    simp [map_add, map_sum, map_smul, ite_and]
/-! ### 4. Nonnegativity, Partition of Unity, and Local Support -/
private lemma bezierTensor_nonneg (q : VertexTriangles Δ) {d : DualIdx F Δ → ℝ}
    (hd : ∀ idx, 0 ≤ d idx) (a : ι × SubTriIdx) (x y z : Fin 3) :
    0 ≤ bezierTensor Δ q d a x y z := by
  have hord (t : ι) (p : SubTriIdx) :
      0 ≤ bezierOrd000 Δ q d t p ∧ 0 ≤ bezierOrd001 Δ q d t p ∧ 0 ≤ bezierOrd002 Δ q d t p ∧
      0 ≤ bezierOrd011 Δ q d t p ∧ 0 ≤ bezierOrd012 Δ q d t p ∧ 0 ≤ bezierOrd022 Δ q d t p := by
    have he := psEdge_mem_triEdges (F := F) (t, p); have hlam0 := (Δ.edgeSplitRatio_pos he).le
    have hlam1 := sub_nonneg.mpr (Δ.edgeSplitRatio_lt_one he).le
    have b000 := vertexOrd_nonneg Δ q hd (psVert (t, p)) (q.mem_self _)
    have b001 := vertexOrd_nonneg Δ q hd (psVert (t, p))
      (q.mem_edgeSplit _ _ he (Sym2.mem_mk_left (psPt0 F (t, p)) (psPt1 F (t, p))))
    have b002 := vertexOrd_nonneg Δ q hd (psVert (t, p))
      (q.mem_triSplit _ t (SimplexSpline.point_mem_triVertexSet (F t) _))
    have hmid : 0 ≤ edgeMidBlossom Δ d t p := by
      classical dsimp only [edgeMidBlossom]; split_ifs with hbd
      · exact hd _
      · obtain ⟨hne, hte2⟩ := otherTriOfEdge_spec Δ hbd; have hte1 := psEdge_mem_triEdgeSet F (t, p)
        exact add_nonneg
          (mul_nonneg (sub_nonneg.mpr (Δ.triSplitEdgeRatio_lt_one hne.symm hte1 hte2).le) (hd _))
          (mul_nonneg (Δ.triSplitEdgeRatio_pos hne.symm hte1 hte2).le (hd _))
    exact ⟨b000, b001, b002, add_nonneg (mul_nonneg hlam1 b001) (mul_nonneg hlam0 hmid),
      add_nonneg (mul_nonneg hlam1 b002) (mul_nonneg hlam0 (hd _)), add_nonneg (add_nonneg
        (mul_nonneg (Δ.triSplitBary_pos t _).le b002) (mul_nonneg (Δ.triSplitBary_pos t _).le
          (hd _))) (mul_nonneg (Δ.triSplitBary_pos t _).le (hd _))⟩
  obtain ⟨b000, b001, b002, b011, b012, b022⟩ := hord a.1 a.2
  obtain ⟨_, _, _, b011_sw, b012_sw, b022_sw⟩ := hord a.1 (subTriSwap a.2)
  have he := psEdge_mem_triEdges (F := F) a
  have hconv : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → 0 ≤ (1 - psLam Δ a.1 a.2) * u + psLam Δ a.1 a.2 * v :=
    fun hu hv ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr (Δ.edgeSplitRatio_lt_one he).le) hu)
      (mul_nonneg (Δ.edgeSplitRatio_pos he).le hv)
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp only [bezierTensor] <;>
    first | exact b000 | exact b001 | exact b002 | exact b011 | exact hconv b011 b011_sw |
      exact b012 | exact hconv b012 b012_sw | exact b022 | exact hconv b022 b022_sw |
      exact Finset.sum_nonneg fun m _ ↦
        mul_nonneg (Δ.triSplitBary_pos a.1 m).le (hord a.1 (subTriCanon m)).2.2.2.2.2
/-- **Nonnegativity** (line 314): every B-spline basis function in $\mathcal{S}$ is pointwise
nonnegative on $\Omega$. -/
theorem c1Basis_nonneg (q : VertexTriangles Δ) (d : DualIdx F Δ) (x : SimplexSpline.triDomain F) :
    0 ≤ (c1Basis Δ q d).1 x := by
  classical
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (Eq.mp (congrArg (x.1 ∈ ·) Δ.triDomain_psTriangle.symm) x.2)
  rw [← piecePoly_apply Δ (c1Basis Δ q d) a ha]
  refine polyFun2_nonneg_on_closedSimplex_of_cubicBlossom_nonneg (Δ.psTriangle a)
    (fun i j k ↦ ?_) x.1 ha
  dsimp only [c1Basis]; rw [piecePoly_reconstructC1Spline, cubicBlossom_reconstructPiecePoly]
  exact bezierTensor_nonneg Δ q (fun idx ↦ by split_ifs <;> norm_num) a i j k
theorem c1BasisVertex_nonneg (q : VertexTriangles Δ) (v : SimplexSpline.triVertices F)
    (r : Fin 3) (x : SimplexSpline.triDomain F) : 0 ≤ (c1BasisVertex Δ q v r).1 x :=
  c1Basis_nonneg Δ q _ x
theorem c1BasisSubTri_nonneg (q : VertexTriangles Δ) (a : ι × SubTriIdx)
    (x : SimplexSpline.triDomain F) : 0 ≤ (c1BasisSubTri Δ q a).1 x := c1Basis_nonneg Δ q _ x
theorem c1BasisBdryEdge_nonneg (q : VertexTriangles Δ) (e' : Δ.psBoundaryEdges)
    (x : SimplexSpline.triDomain F) : 0 ≤ (c1BasisBdryEdge Δ q e').1 x := c1Basis_nonneg Δ q _ x
/-- **Partition of unity** (line 314): the B-spline basis functions sum to `1` on $\Omega$. -/
theorem sum_c1Basis_eq_one (q : VertexTriangles Δ) (x : SimplexSpline.triDomain F) :
    ∑ d : DualIdx F Δ, (c1Basis Δ q d).1 x = 1 := by
  let oneS : C1SplineSpace Δ := ⟨fun _ ↦ 1, ⟨(contDiffOn_const (c := (1 : ℝ))).congr fun _ hy ↦
    extendDomain_apply_mem (fun _ : SimplexSpline.triDomain F ↦ (1 : ℝ)) hy,
    fun _ ↦ ⟨constCubic 1, fun _ _ ↦ rfl⟩⟩⟩
  have hpiece (a) : piecePoly Δ oneS a = constCubic 1 :=
    eq_piecePoly_of_eq_on_closedSimplex Δ oneS a fun _ _ ↦ rfl
  have hdual : ∀ d : DualIdx F Δ, dualFunctional Δ q d oneS = 1 := by
    rintro (⟨v, r⟩ | a | e')
    · obtain ⟨t, ht⟩ := exists_incident_tri v
      obtain ⟨j, hj⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp ht
      rw [dualFunctional_vertex, betaVertex_eq_of_subTri Δ q v r oneS
        (p := ⟨(j, j + 1), by fin_cases j <;> decide⟩) hj, hpiece, cubicBlossom_constCubic]
    · have hte := psEdge_mem_triEdgeSet F a; rw [dualFunctional_subTri,
        betaSubTri_eq_subTriPoly Δ oneS a.1 hte rfl rfl,
        subTriPoly_eq_piecePoly Δ oneS a.1 hte rfl rfl, hpiece, cubicBlossom_constCubic]
    · obtain ⟨t, p, hte', heq'⟩ := exists_subTri_of_psBoundaryEdge Δ e'
      rw [dualFunctional_bdryEdge, betaBdryEdge_eq_subTriPoly Δ oneS e' hte' heq',
        subTriPoly_eq_piecePoly Δ oneS t hte' rfl rfl, hpiece, cubicBlossom_constCubic]
  have hrepr := (c1BasisModuleBasis Δ q).sum_repr oneS
  simp only [c1BasisModuleBasis_repr, hdual, one_smul, c1BasisModuleBasis_apply] at hrepr
  simpa [Submodule.coe_sum, Finset.sum_apply, oneS] using congrArg (fun S ↦ S.1 x) hrepr
/-- Expanded partition of unity across vertex, subtriangle, and boundary-edge B-splines. -/
theorem sum_c1Basis_eq_one_expanded (q : VertexTriangles Δ) (x : SimplexSpline.triDomain F) :
    (∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3, (c1BasisVertex Δ q v r).1 x) +
      (∑ a : ι × SubTriIdx, (c1BasisSubTri Δ q a).1 x) +
      (∑ e' : Δ.psBoundaryEdges, (c1BasisBdryEdge Δ q e').1 x) = 1 :=
  (sum_dualIdx Δ (fun d ↦ (c1Basis Δ q d).1 x)).symm.trans (sum_c1Basis_eq_one Δ q x)
private lemma reconstruct_zero_on_macro_of_vo_mid (q : VertexTriangles Δ) (d : DualIdx F Δ → ℝ)
    (s : ι) (hvo : ∀ (p' : SubTriIdx) (y : E2), vertexOrd Δ q d (psVert (s, p')) y = 0)
    (hmid : ∀ p', edgeMidBlossom Δ d s p' = 0) (hsub : ∀ p', d (.subTri (s, p')) = 0)
    {x : E2} (hx : x ∈ (F s).closedSimplex) :
    (reconstructC1Spline Δ q d).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0 := by
  rw [← Δ.iUnion_psTriangle_closedSimplex s] at hx; obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
  rw [← piecePoly_apply Δ (reconstructC1Spline Δ q d) (s, p) hp, piecePoly_reconstructC1Spline,
    reconstructPiecePoly, cubicOfBezier_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [bezierTensor, bezierOrd000, bezierOrd001,
    bezierOrd002, bezierOrd011, bezierOrd012, bezierOrd022, bezierOrd111, bezierOrd112,
    bezierOrd122, bezierOrd222, hvo, hmid, hsub]
/-- **Local support of $B_{i,r}^v$** (line 314): vanishes on triangles not incident to $v_i$. -/
theorem c1BasisVertex_eq_zero_of_notMem (q : VertexTriangles Δ) (v : SimplexSpline.triVertices F)
    (r : Fin 3) {s : ι} (hv : v.1 ∉ SimplexSpline.triVertexSet (F s))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (F s).closedSimplex) :
    (c1BasisVertex Δ q v r).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0 := by
  classical
  dsimp only [c1BasisVertex, c1Basis]
  refine reconstruct_zero_on_macro_of_vo_mid Δ q _ s (fun p' y ↦ Finset.sum_eq_zero fun m _ ↦ ?_)
    (fun p' ↦ by dsimp only [edgeMidBlossom]; split_ifs <;> simp_all) (fun _ ↦ by simp) hx
  simp [show (DualIdx.vertex (psVert (s, p')) m : DualIdx F Δ) ≠ .vertex v r from
    fun h ↦ hv (by cases h; exact SimplexSpline.point_mem_triVertexSet (F s) (s, p').2.1.1)]
/-- **Local support of $B_{i,j,k}^t$** (line 314): vanishes on triangles off the edge of `a`. -/
theorem c1BasisSubTri_eq_zero_of_notMem (q : VertexTriangles Δ) (a : ι × SubTriIdx) {s : ι}
    (hs : s((F a.1).points a.2.1.1, (F a.1).points a.2.1.2) ∉ SimplexSpline.triEdgeSet (F s))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (F s).closedSimplex) :
    (c1BasisSubTri Δ q a).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0 := by
  classical
  have hst : s ≠ a.1 := by rintro rfl; exact hs (psEdge_mem_triEdgeSet F a)
  refine reconstruct_zero_on_macro_of_vo_mid Δ q _ s (fun _ _ ↦ by simp [vertexOrd])
    (fun p' ↦ ?_) (fun _ ↦ by simp [Prod.ext_iff, hst]) hx
  dsimp only [edgeMidBlossom]
  by_cases hbd : s(psPt0 F (s, p'), psMid Δ (s, p')) ∈ Δ.psBoundaryEdges
  · rw [dite_eq_left hbd]; simp
  · rw [dite_eq_right hbd]; split_ifs
    · rename_i h _; cases h; exact absurd rfl hst
    · rename_i h _; cases h; exact absurd rfl hst
    · rename_i h; cases h; obtain ⟨hp1, hp2⟩ := otherSubTriOfEdge_spec Δ hbd
      dsimp only [psPt0, psPt1] at hp1 hp2; rw [hp1, hp2] at hs
      exact absurd (psEdge_mem_triEdgeSet F (s, p')) hs
    · ring
/-- **Local support of $B_{i,j}^e$** (line 314): vanishes on triangles not containing `e'`. -/
theorem c1BasisBdryEdge_eq_zero_of_notMem (q : VertexTriangles Δ) (e' : Δ.psBoundaryEdges)
    {s : ι} (hs : ∀ p : SubTriIdx,
      e'.1 ≠ s((F s).points p.1.1, Δ.edgeSplit s((F s).points p.1.1, (F s).points p.1.2)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (F s).closedSimplex) :
    (c1BasisBdryEdge Δ q e').1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0 := by
  classical
  dsimp only [c1BasisBdryEdge, c1Basis]
  refine reconstruct_zero_on_macro_of_vo_mid Δ q _ s (fun _ _ ↦ by simp [vertexOrd]) (fun p' ↦ ?_)
    (fun _ ↦ by simp) hx
  dsimp only [edgeMidBlossom]
  by_cases hbd : s(psPt0 F (s, p'), psMid Δ (s, p')) ∈ Δ.psBoundaryEdges
  · rw [dite_eq_left hbd]; simp [Subtype.ext_iff, (hs p').symm]
  · rw [dite_eq_right hbd]; simp
end BezierReconstruction
end Papers.arxiv_2411_05170
