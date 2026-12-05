module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleon Bach, Matthias Beck, Sophie Rehberg,
   "Acyclotopes and Tocyclotopes", arXiv:2409.15227, https://arxiv.org/abs/2409.15227. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15227.EulerFormula
public import Mathlib.Combinatorics.Matroid.Map

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Geometry.Convex.Homothetic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Steinitz Graphs and Triple Duality

Formalization of Section 3 (*Steinitz Graphs and Triple Duality*) of Eleon Bach, Matthias Beck,
and Sophie Rehberg, *Acyclotopes and Tocyclotopes* (`arXiv:2409.15227v1`, lines 561–633) under
standard Lean axioms.

For any $3$-dimensional convex polytope $P \subset \mathbb{R}^3$ containing the origin in its
interior and any orientation $o$ of its $1$-skeleton `polytopeGraph hP`, we establish:

1. **Cellular boundary maps $\partial_1$ and $\partial_2$**:
   `boundary₁` ($\partial_1 : \mathrm{Face}_0(P) \times \mathrm{Face}_1(P) \to \mathbb{Z}$) with
   `rank_boundary₁` ($\mathrm{rank}(\partial_1) = f_0 - 1$) and `finrank_ker_boundary₁`
   ($\dim \ker(\partial_1) = f_1 - f_0 + 1$), together with `boundary₂`
   ($\partial_2 : \mathrm{Face}_1(P) \times \mathrm{Face}_2(P) \to \mathbb{Z}$) defined via the
   $\mathbb{R}^3$ scalar triple product $\det[n_F \mid m_{F,e} \mid d_e]$, and the chain complex
   identity `boundary₁_mul_boundary₂` ($\partial_1 \partial_2 = 0$).
2. **Polar incidence and cographic–graphic matroid duality**:
   `isOrientation_dualBoundary` (showing $\partial_2^T = \partial_1^\triangle$ is an oriented
   vertex–edge incidence matrix of the polar polytope's $1$-skeleton `polytopeGraph hP_polar`),
   `ker_boundary₁_eq_range_boundary₂` ($\ker(\partial_1) = \mathrm{im}(\partial_2)$),
   `cycleMatroid_polytopeGraph_polar` (cographic–graphic matroid isomorphism
   `(polytopeGraph hP).bondMatroid.mapEquiv (dualEdgeEquiv hP h0) =
   (polytopeGraph hP_polar).cycleMatroid`), `ncard_polar_forest_of_card_eq_compl_spanning`
   (matching size-$k$ polar forests with size-$k$ spanning-set complements), and Lemma
   `\label{lem:compl}` (`linearIndependent_cols_dualBoundary_iff`, `rank_dualBoundary`).
3. **Flow-space isomorphism and non-vacuity witness**:
   `dualBoundary_bijOn_flowSpace` (mapping $\ker(\partial_1)$ bijectively onto the codimension-$1$
   subspace spanned by the columns of $\partial_2^T$), and the concrete regular tetrahedron witness
   `regularTetrahedron` verifying `IsPolytope`, `0 ∈ interior`, and applying the main theorems.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology Matrix
open scoped Pointwise RealInnerProductSpace Matrix Graph Matroid

namespace Papers.arxiv_2409_15227

/-! ### 1. Scalar triple products and cellular boundary matrices `∂₁`, `∂₂` -/

section BoundaryMaps

/-- Scalar triple product $\det[a \mid b \mid c]$ of three vectors in $\mathbb{R}^3$. -/
noncomputable def tripleDet (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 3 ↦ ![a, b, c] i j)

private lemma tripleDet_eq (a b c : EuclideanSpace ℝ (Fin 3)) :
    tripleDet a b c =
      a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
        a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 := by
  simp [tripleDet, Matrix.det_fin_three]

private lemma tripleDet_add_left (a₁ a₂ b c : EuclideanSpace ℝ (Fin 3)) :
    tripleDet (a₁ + a₂) b c = tripleDet a₁ b c + tripleDet a₂ b c := by
  simp only [tripleDet_eq, PiLp.add_apply]; ring

private lemma tripleDet_smul_left (r : ℝ) (a b c : EuclideanSpace ℝ (Fin 3)) :
    tripleDet (r • a) b c = r * tripleDet a b c := by
  simp only [tripleDet_eq, PiLp.smul_apply, smul_eq_mul]; ring

private lemma tripleDet_add_middle (n u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    tripleDet n (u₁ + u₂) v = tripleDet n u₁ v + tripleDet n u₂ v := by
  simp only [tripleDet_eq, PiLp.add_apply]; ring

private lemma tripleDet_smul_middle (n : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    tripleDet n (c • u) v = c * tripleDet n u v := by
  simp only [tripleDet_eq, PiLp.smul_apply, smul_eq_mul]; ring

private lemma tripleDet_smul_right (n u : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    tripleDet n u (c • v) = c * tripleDet n u v := by
  simp only [tripleDet_eq, PiLp.smul_apply, smul_eq_mul]; ring

private lemma tripleDet_self_right (n u : EuclideanSpace ℝ (Fin 3)) : tripleDet n u u = 0 := by
  simp only [tripleDet_eq]; ring

private lemma tripleDet_swap_right (n u v : EuclideanSpace ℝ (Fin 3)) :
    tripleDet n u v = -tripleDet n v u := by
  simp only [tripleDet_eq]; ring

private lemma orthonormal_gram_eq_one {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h11 : ⟪e₁, e₁⟫ = 1) (h22 : ⟪e₂, e₂⟫ = 1) (h33 : ⟪e₃, e₃⟫ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) :
    let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ![e₁, e₂, e₃] i j
    E * Eᵀ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    at h11 h22 h33 h12 h13 h23
  fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> linarith

private lemma tripleDet_ne_zero_of_orthonormal {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h11 : ⟪e₁, e₁⟫ = 1) (h22 : ⟪e₂, e₂⟫ = 1) (h33 : ⟪e₃, e₃⟫ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) :
    tripleDet e₁ e₂ e₃ ≠ 0 := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ![e₁, e₂, e₃] i j
  have hdet_sq : E.det * E.det = 1 := by
    calc E.det * E.det
        = E.det * Eᵀ.det := by rw [Matrix.det_transpose]
      _ = (E * Eᵀ).det := (Matrix.det_mul E Eᵀ).symm
      _ = 1 := by rw [orthonormal_gram_eq_one h11 h22 h33 h12 h13 h23, Matrix.det_one]
  intro h0
  have hE0 : E.det = 0 := h0
  rw [hE0, mul_zero] at hdet_sq
  norm_num at hdet_sq

private lemma eq_sum_inner_of_orthonormal {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h11 : ⟪e₁, e₁⟫ = 1) (h22 : ⟪e₂, e₂⟫ = 1) (h33 : ⟪e₃, e₃⟫ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x = ⟪x, e₁⟫ • e₁ + ⟪x, e₂⟫ • e₂ + ⟪x, e₃⟫ • e₃ := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ ![e₁, e₂, e₃] i j
  have hETE : Eᵀ * E = 1 :=
    mul_eq_one_comm.mp (orthonormal_gram_eq_one h11 h22 h33 h12 h13 h23)
  ext j
  have hj := congr_fun (by
    rw [Matrix.mulVec_mulVec, hETE, Matrix.one_mulVec] :
    Eᵀ *ᵥ (E *ᵥ (fun k ↦ x k)) = fun k ↦ x k) j
  simp only [E, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three] at hj
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  fin_cases j <;> simp at hj ⊢ <;> linarith

/-- Oriented vertex–edge incidence matrix $\partial_1 : \mathrm{Face}_0(P) \times \mathrm{Face}_1(P)
\to \mathbb{Z}$ of the $1$-skeleton `polytopeGraph hP` for an orientation `o`. -/
noncomputable def boundary₁ {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (o : (polytopeGraph hP).Orientation) :
    Matrix (Face₀ P) (Face₁ P) ℤ :=
  Matrix.of fun v e ↦ o.incidenceMatrix ℤ ⟨v, trivial⟩ ⟨e, trivial⟩

/-- Chosen tail vertex of an edge `e : Face₁ P` under an orientation `o` of `polytopeGraph hP`. -/
noncomputable def edgeTail {P : Set (EuclideanSpace ℝ (Fin 3))}
    {hP : Convex.IsPolytope P} (o : (polytopeGraph hP).Orientation) (e : Face₁ P) : Face₀ P :=
  (o.tail ⟨e, trivial⟩).1

/-- Chosen head vertex of an edge `e : Face₁ P` under an orientation `o` of `polytopeGraph hP`. -/
noncomputable def edgeHead {P : Set (EuclideanSpace ℝ (Fin 3))}
    {hP : Convex.IsPolytope P} (o : (polytopeGraph hP).Orientation) (e : Face₁ P) : Face₀ P :=
  (o.head ⟨e, trivial⟩).1

/-- Directed edge vector $d_e = w.\mathrm{pt} - u.\mathrm{pt}$ from tail $u$ to head $w$. -/
noncomputable def edgeDir {P : Set (EuclideanSpace ℝ (Fin 3))}
    {hP : Convex.IsPolytope P} (o : (polytopeGraph hP).Orientation) (e : Face₁ P) :
    EuclideanSpace ℝ (Fin 3) :=
  (edgeHead o e).pt - (edgeTail o e).pt

/-- Unique outward unit normal $n_F$ of a facet `F : Face₂ P`. -/
noncomputable def facetOutwardNormal {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (F : Face₂ P) : EuclideanSpace ℝ (Fin 3) :=
  (hP.existsUnique_unit_normal_of_isFacet ⟨0, h0⟩ F.2).choose

/-- Chosen intrinsic interior point $c_F \in \mathrm{intrinsicInterior}\,\mathbb{R}\,F.1$. -/
noncomputable def facetInteriorPt {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (F : Face₂ P) : EuclideanSpace ℝ (Fin 3) :=
  (F.2.nonempty.intrinsicInterior (F.2.isFace.convex hP.convex)).some

/-- Midpoint displacement $m_{F,e} = \frac{1}{2}(u.\mathrm{pt} + w.\mathrm{pt}) - c_F$ from $c_F$
to the midpoint of $e$. -/
noncomputable def edgeMidpointRel {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (o : (polytopeGraph hP).Orientation)
    (F : Face₂ P) (e : Face₁ P) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • ((edgeTail o e).pt + (edgeHead o e).pt) - facetInteriorPt hP F

/-- Geometric cellular boundary matrix $\partial_2 : \mathrm{Face}_1(P) \times \mathrm{Face}_2(P)
\to \mathbb{Z}$, assigning to $(e, F)$ the sign of the scalar triple product
$\det[n_F \mid m_{F,e} \mid d_e]$ when $e.1 \subseteq F.1$, and $0$ otherwise. -/
noncomputable def boundary₂ {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    Matrix (Face₁ P) (Face₂ P) ℤ :=
  Matrix.of fun e F ↦
    @ite ℤ (e.1 ⊆ F.1) (Classical.propDecidable _)
      (let d := tripleDet (facetOutwardNormal hP h0 F)
         (edgeMidpointRel hP o F e) (edgeDir o e)
       @ite ℤ (0 < d) (Classical.propDecidable _) 1
         (@ite ℤ (d < 0) (Classical.propDecidable _) (-1) 0))
      0

private lemma edgeTail_ne_edgeHead {P : Set (EuclideanSpace ℝ (Fin 3))}
    {hP : Convex.IsPolytope P} (o : (polytopeGraph hP).Orientation) (e : Face₁ P) :
    edgeTail o e ≠ edgeHead o e := (o.isLink ⟨e, trivial⟩).1

private lemma edgeTail_sub {P : Set (EuclideanSpace ℝ (Fin 3))}
    {hP : Convex.IsPolytope P} (o : (polytopeGraph hP).Orientation) (e : Face₁ P) :
    (edgeTail o e).1 ⊆ e.1 := (o.isLink ⟨e, trivial⟩).2.1

private lemma edgeHead_sub {P : Set (EuclideanSpace ℝ (Fin 3))}
    {hP : Convex.IsPolytope P} (o : (polytopeGraph hP).Orientation) (e : Face₁ P) :
    (edgeHead o e).1 ⊆ e.1 := (o.isLink ⟨e, trivial⟩).2.2

private lemma edge_endpoints_eq_tail_head {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (o : (polytopeGraph hP).Orientation)
    (e : Face₁ P) {v u : Face₀ P} (huv : u ≠ v) (hv : v.1 ⊆ e.1) (hu : u.1 ⊆ e.1) :
    (edgeTail o e = v ∧ edgeHead o e = u) ∨ (edgeTail o e = u ∧ edgeHead o e = v) := by
  obtain ⟨a, b, -, -, hend⟩ := e.exists_endpoints hP
  rcases (hend (edgeTail o e)).mp (edgeTail_sub o e) with ht | ht <;>
    rcases (hend (edgeHead o e)).mp (edgeHead_sub o e) with hh | hh
  · exact False.elim (edgeTail_ne_edgeHead o e (ht.trans hh.symm))
  · rcases (hend v).mp hv with hv' | hv' <;> rcases (hend u).mp hu with hu' | hu'
    · exact False.elim (huv (hu'.trans hv'.symm))
    · exact Or.inl ⟨ht.trans hv'.symm, hh.trans hu'.symm⟩
    · exact Or.inr ⟨ht.trans hu'.symm, hh.trans hv'.symm⟩
    · exact False.elim (huv (hu'.trans hv'.symm))
  · rcases (hend v).mp hv with hv' | hv' <;> rcases (hend u).mp hu with hu' | hu'
    · exact False.elim (huv (hu'.trans hv'.symm))
    · exact Or.inr ⟨ht.trans hu'.symm, hh.trans hv'.symm⟩
    · exact Or.inl ⟨ht.trans hv'.symm, hh.trans hu'.symm⟩
    · exact False.elim (huv (hu'.trans hv'.symm))
  · exact False.elim (edgeTail_ne_edgeHead o e (ht.trans hh.symm))

/-- Entrywise evaluation of `boundary₁`. -/
theorem boundary₁_apply {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (o : (polytopeGraph hP).Orientation)
    (v : Face₀ P) (e : Face₁ P) :
    boundary₁ hP o v e =
      (@ite ℤ (edgeTail o e = v) (Classical.propDecidable _) 1 0) -
        (@ite ℤ (edgeHead o e = v) (Classical.propDecidable _) 1 0) := by
  classical
  rw [boundary₁, Matrix.of_apply, o.incidenceMatrix_apply]
  have h1 : (o.tail ⟨e, trivial⟩ = ⟨v, trivial⟩) ↔ edgeTail o e = v :=
    ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  have h2 : (o.head ⟨e, trivial⟩ = ⟨v, trivial⟩) ↔ edgeHead o e = v :=
    ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  simp only [h1, h2]

private lemma boundary₁_eq_of_endpoints {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (o : (polytopeGraph hP).Orientation)
    (e : Face₁ P) {v u : Face₀ P} (huv : u ≠ v) (hv : v.1 ⊆ e.1) (hu : u.1 ⊆ e.1) :
    (edgeTail o e = v ∧ edgeHead o e = u ∧ boundary₁ hP o v e = 1) ∨
      (edgeTail o e = u ∧ edgeHead o e = v ∧ boundary₁ hP o v e = -1) := by
  classical
  rcases edge_endpoints_eq_tail_head hP o e huv hv hu with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · refine Or.inl ⟨ht, hh, ?_⟩
    rw [boundary₁_apply]; simp [ht, hh, huv]
  · refine Or.inr ⟨ht, hh, ?_⟩
    rw [boundary₁_apply]; simp [ht, hh, huv]

private lemma boundary₁_mul_edgeDir_of_endpoints {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (o : (polytopeGraph hP).Orientation)
    (e : Face₁ P) {v u : Face₀ P} (huv : u ≠ v) (hv : v.1 ⊆ e.1) (hu : u.1 ⊆ e.1) :
    ((boundary₁ hP o v e : ℤ) : ℝ) • edgeDir o e = u.pt - v.pt := by
  rcases boundary₁_eq_of_endpoints hP o e huv hv hu with ⟨ht, hh, hb⟩ | ⟨ht, hh, hb⟩
  · rw [hb, Int.cast_one, one_smul, edgeDir, ht, hh]
  · rw [hb, Int.cast_neg, Int.cast_one, neg_one_smul, edgeDir, ht, hh]; abel

private lemma edgeMidpointRel_eq_of_endpoints {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (o : (polytopeGraph hP).Orientation)
    (F : Face₂ P) (e : Face₁ P) {v u : Face₀ P} (huv : u ≠ v)
    (hv : v.1 ⊆ e.1) (hu : u.1 ⊆ e.1) :
    edgeMidpointRel hP o F e =
      (v.pt - facetInteriorPt hP F) + (1 / 2 : ℝ) • (u.pt - v.pt) := by
  rcases edge_endpoints_eq_tail_head hP o e huv hv hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · dsimp [edgeMidpointRel]; module

private lemma norm_facetOutwardNormal {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (F : Face₂ P) : ‖facetOutwardNormal hP h0 F‖ = 1 :=
  (hP.existsUnique_unit_normal_of_isFacet ⟨0, h0⟩ F.2).choose_spec.1.1

private lemma facetOutwardNormal_mem_normalCone {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (F : Face₂ P) : facetOutwardNormal hP h0 F ∈ Convex.normalCone P F.1 :=
  (hP.existsUnique_unit_normal_of_isFacet ⟨0, h0⟩ F.2).choose_spec.1.2

private lemma facet_eq_supportFaceSet_normal {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (F : Face₂ P) : F.1 = Convex.supportFaceSet P (facetOutwardNormal hP h0 F) :=
  (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet ⟨0, h0⟩ F.2
    (norm_facetOutwardNormal hP h0 F) (facetOutwardNormal_mem_normalCone hP h0 F)).1

private lemma facetInteriorPt_mem_intrinsicInterior {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (F : Face₂ P) :
    facetInteriorPt hP F ∈ intrinsicInterior ℝ F.1 :=
  (F.2.nonempty.intrinsicInterior (F.2.isFace.convex hP.convex)).some_mem

private lemma inner_facetOutwardNormal_eq_of_mem {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (F : Face₂ P) {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F.1) (hy : y ∈ F.1) :
    ⟪x, facetOutwardNormal hP h0 F⟫ = ⟪y, facetOutwardNormal hP h0 F⟫ :=
  let hnc := facetOutwardNormal_mem_normalCone hP h0 F
  le_antisymm ((hnc hy).2 x (F.2.isFace.subset hx)) ((hnc hx).2 y (F.2.isFace.subset hy))

private lemma edgeMidpoint_mem {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (o : (polytopeGraph hP).Orientation) (e : Face₁ P) :
    (1 / 2 : ℝ) • ((edgeTail o e).pt + (edgeHead o e).pt) ∈ e.1 := by
  rw [show (1 / 2 : ℝ) • ((edgeTail o e).pt + (edgeHead o e).pt) =
    (1 / 2 : ℝ) • (edgeTail o e).pt + (1 / 2 : ℝ) • (edgeHead o e).pt by module]
  exact (e.2.1.convex hP.convex) ((Face₀.singleton_sub_iff _).mp (edgeTail_sub o e))
    ((Face₀.singleton_sub_iff _).mp (edgeHead_sub o e))
    (by norm_num) (by norm_num) (by norm_num)

private lemma inner_facetOutwardNormal_lt_of_notMem {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (F : Face₂ P) {x y : EuclideanSpace ℝ (Fin 3)} (hxP : x ∈ P) (hxF : x ∉ F.1)
    (hyF : y ∈ F.1) :
    ⟪x, facetOutwardNormal hP h0 F⟫ < ⟪y, facetOutwardNormal hP h0 F⟫ := by
  refine lt_of_le_of_ne (((facetOutwardNormal_mem_normalCone hP h0 F) hyF).2 x hxP) fun heq ↦ hxF ?_
  rw [facet_eq_supportFaceSet_normal hP h0 F, Convex.mem_supportFaceSet_iff]
  exact ⟨hxP, fun z hz ↦ heq ▸ ((facetOutwardNormal_mem_normalCone hP h0 F) hyF).2 z hz⟩

private lemma facetInteriorPt_notMem_other_facet {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    {F₁ F₂ : Face₂ P} (hF12 : F₁ ≠ F₂) : facetInteriorPt hP F₁ ∉ F₂.1 := by
  intro hcF₂
  have hc_F₁ : facetInteriorPt hP F₁ ∈ F₁.1 :=
    intrinsicInterior_subset (facetInteriorPt_mem_intrinsicInterior hP F₁)
  have hG_face : Convex.IsFace F₁.1 (F₁.1 ∩ F₂.1) :=
    (F₁.2.isFace.inter F₂.2.isFace).mono F₁.2.isFace.subset inter_subset_left
  have hF₁_min : F₁.1 = Convex.minimalFace F₁.1 (facetInteriorPt hP F₁) :=
    (Convex.eq_minimalFace_iff_mem_intrinsicInterior (hP.of_isFace F₁.2.isFace)
      (Convex.isFace_self F₁.1) hc_F₁).mpr (facetInteriorPt_mem_intrinsicInterior hP F₁)
  have hmin_sub : Convex.minimalFace F₁.1 (facetInteriorPt hP F₁) ⊆ F₁.1 ∩ F₂.1 :=
    Convex.minimalFace_subset hG_face ⟨hc_F₁, hcF₂⟩
  have hF₁_sub_F₂ : F₁.1 ⊆ F₂.1 := by
    rw [hF₁_min]
    exact hmin_sub.trans inter_subset_right
  apply hF12; apply Subtype.ext; by_contra hne
  have hlt := Convex.affineDim_lt_of_isFace_ne (hP.of_isFace F₂.2.isFace).convex
    (F₁.2.isFace.mono F₂.2.isFace.subset hF₁_sub_F₂) F₁.2.nonempty hne
  rw [Convex.affineDim_def, Convex.affineDim_def, ((isFacet_iff_finrank_two h0).mp F₁.2).2.2,
    ((isFacet_iff_finrank_two h0).mp F₂.2).2.2] at hlt
  omega

/-- On the two unique facets $F_1 \neq F_2$ containing an edge $e$, the scalar triple products
$\det[n_{F_1} \mid m_{F_1,e} \mid d_e]$ and $\det[n_{F_2} \mid m_{F_2,e} \mid d_e]$ are nonzero and
have strictly opposite signs. -/
private lemma tripleDet_opposite_sign_of_two_facets {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) (e : Face₁ P) {F₁ F₂ : Face₂ P}
    (hF12 : F₁ ≠ F₂) (heF₁ : e.1 ⊆ F₁.1) (heF₂ : e.1 ⊆ F₂.1) :
    tripleDet (facetOutwardNormal hP h0 F₁) (edgeMidpointRel hP o F₁ e) (edgeDir o e) ≠ 0 ∧
      tripleDet (facetOutwardNormal hP h0 F₂) (edgeMidpointRel hP o F₂ e) (edgeDir o e) ≠ 0 ∧
      ((0 < tripleDet (facetOutwardNormal hP h0 F₁) (edgeMidpointRel hP o F₁ e) (edgeDir o e) ∧
          tripleDet (facetOutwardNormal hP h0 F₂) (edgeMidpointRel hP o F₂ e) (edgeDir o e) < 0) ∨
        (tripleDet (facetOutwardNormal hP h0 F₁) (edgeMidpointRel hP o F₁ e) (edgeDir o e) < 0 ∧
          0 < tripleDet (facetOutwardNormal hP h0 F₂)
            (edgeMidpointRel hP o F₂ e) (edgeDir o e))) := by
  let u := edgeTail o e; let w := edgeHead o e
  have huw : u ≠ w := edgeTail_ne_edgeHead o e
  let n₁ := facetOutwardNormal hP h0 F₁; let n₂ := facetOutwardNormal hP h0 F₂
  let c₁ := facetInteriorPt hP F₁; let c₂ := facetInteriorPt hP F₂
  let p_e := (1 / 2 : ℝ) • (u.pt + w.pt)
  let m₁ := edgeMidpointRel hP o F₁ e; let m₂ := edgeMidpointRel hP o F₂ e
  let d := edgeDir o e
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Face₀.pt_injective.ne huw).symm)
  have hp_e_mem : p_e ∈ e.1 := edgeMidpoint_mem hP o e
  have hu_F₁ : u.pt ∈ F₁.1 := heF₁ ((Face₀.singleton_sub_iff u).mp (edgeTail_sub o e))
  have hw_F₁ : w.pt ∈ F₁.1 := heF₁ ((Face₀.singleton_sub_iff w).mp (edgeHead_sub o e))
  have hp_F₁ : p_e ∈ F₁.1 := heF₁ hp_e_mem
  have hc₁_F₁ : c₁ ∈ F₁.1 := intrinsicInterior_subset (facetInteriorPt_mem_intrinsicInterior hP F₁)
  have hu_F₂ : u.pt ∈ F₂.1 := heF₂ ((Face₀.singleton_sub_iff u).mp (edgeTail_sub o e))
  have hw_F₂ : w.pt ∈ F₂.1 := heF₂ ((Face₀.singleton_sub_iff w).mp (edgeHead_sub o e))
  have hp_F₂ : p_e ∈ F₂.1 := heF₂ hp_e_mem
  have hc₂_F₂ : c₂ ∈ F₂.1 := intrinsicInterior_subset (facetInteriorPt_mem_intrinsicInterior hP F₂)
  have hn₁_self : ⟪n₁, n₁⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_facetOutwardNormal hP h0 F₁, one_pow]
  have hd_n₁ : ⟪d, n₁⟫ = 0 := by
    dsimp [d, edgeDir]
    rw [inner_sub_left, inner_facetOutwardNormal_eq_of_mem hP h0 F₁ hw_F₁ hu_F₁, sub_self]
  have hm₁_n₁ : ⟪m₁, n₁⟫ = 0 := by
    dsimp [m₁, edgeMidpointRel]
    rw [inner_sub_left, inner_facetOutwardNormal_eq_of_mem hP h0 F₁ hp_F₁ hc₁_F₁, sub_self]
  have hd_n₂ : ⟪d, n₂⟫ = 0 := by
    dsimp [d, edgeDir]
    rw [inner_sub_left, inner_facetOutwardNormal_eq_of_mem hP h0 F₂ hw_F₂ hu_F₂, sub_self]
  have hm₂_n₂ : ⟪m₂, n₂⟫ = 0 := by
    dsimp [m₂, edgeMidpointRel]
    rw [inner_sub_left, inner_facetOutwardNormal_eq_of_mem hP h0 F₂ hp_F₂ hc₂_F₂, sub_self]
  have hm₁_n₂_pos : 0 < ⟪m₁, n₂⟫ := by
    have hlt := inner_facetOutwardNormal_lt_of_notMem hP h0 F₂
      (F₁.2.isFace.subset hc₁_F₁) (facetInteriorPt_notMem_other_facet hP h0 hF12) hp_F₂
    dsimp [m₁, edgeMidpointRel]; rw [inner_sub_left]; linarith
  have hm₂_n₁_pos : 0 < ⟪m₂, n₁⟫ := by
    have hlt := inner_facetOutwardNormal_lt_of_notMem hP h0 F₁
      (F₂.2.isFace.subset hc₂_F₂) (facetInteriorPt_notMem_other_facet hP h0 hF12.symm) hp_F₁
    dsimp [m₂, edgeMidpointRel]; rw [inner_sub_left]; linarith
  let e₁ : EuclideanSpace ℝ (Fin 3) := n₁
  let e₃ : EuclideanSpace ℝ (Fin 3) := ‖d‖⁻¹ • d
  have he₃_self : ⟪e₃, e₃⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd_pos).le,
      inv_mul_cancel₀ hd_pos.ne', one_pow]
  have he₁_e₃ : ⟪e₁, e₃⟫ = 0 := by
    dsimp [e₁, e₃]; rw [real_inner_smul_right, real_inner_comm, hd_n₁, mul_zero]
  let m₁_perp : EuclideanSpace ℝ (Fin 3) := m₁ - ⟪m₁, e₃⟫ • e₃
  have hm₁_perp_ne : m₁_perp ≠ 0 := fun h0_perp ↦ by
    have hm₁_eq : m₁ = ⟪m₁, e₃⟫ • e₃ := sub_eq_zero.mp h0_perp
    have he₃_n₂ : ⟪e₃, n₂⟫ = 0 := by dsimp [e₃]; rw [real_inner_smul_left, hd_n₂, mul_zero]
    rw [hm₁_eq, real_inner_smul_left, he₃_n₂, mul_zero] at hm₁_n₂_pos
    exact lt_irrefl 0 hm₁_n₂_pos
  have hm₁_perp_pos : 0 < ‖m₁_perp‖ := norm_pos_iff.mpr hm₁_perp_ne
  let e₂ : EuclideanSpace ℝ (Fin 3) := ‖m₁_perp‖⁻¹ • m₁_perp
  have he₂_self : ⟪e₂, e₂⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hm₁_perp_pos).le,
      inv_mul_cancel₀ hm₁_perp_pos.ne', one_pow]
  have he₁_e₂ : ⟪e₁, e₂⟫ = 0 := by
    change ⟪n₁, ‖m₁_perp‖⁻¹ • (m₁ - ⟪m₁, e₃⟫ • e₃)⟫ = 0
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_comm m₁ n₁,
      hm₁_n₁, real_inner_comm e₃ n₁, real_inner_comm n₁ e₃, he₁_e₃, mul_zero, sub_zero, mul_zero]
  have he₂_e₃ : ⟪e₂, e₃⟫ = 0 := by
    dsimp [e₂, m₁_perp]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, he₃_self, mul_one,
      sub_self, mul_zero]
  have hdet_base_ne : tripleDet e₁ e₂ e₃ ≠ 0 :=
    tripleDet_ne_zero_of_orthonormal hn₁_self he₂_self he₃_self he₁_e₂ he₁_e₃ he₂_e₃
  have hm₁_expand : m₁ = ‖m₁_perp‖ • e₂ + ⟪m₁, e₃⟫ • e₃ := by
    have h1 : ‖m₁_perp‖ • e₂ = m₁_perp := by dsimp [e₂]; rw [smul_inv_smul₀ hm₁_perp_pos.ne']
    rw [h1]; dsimp [m₁_perp]; abel
  have hd_expand : d = ‖d‖ • e₃ := by dsimp [e₃]; rw [smul_inv_smul₀ hd_pos.ne']
  have hdet₁_eq : tripleDet n₁ m₁ d = ‖m₁_perp‖ * ‖d‖ * tripleDet e₁ e₂ e₃ := by
    calc tripleDet n₁ m₁ d
        = tripleDet e₁ (‖m₁_perp‖ • e₂ + ⟪m₁, e₃⟫ • e₃) (‖d‖ • e₃) := by
          rw [← hm₁_expand, ← hd_expand]
      _ = ‖d‖ * (‖m₁_perp‖ * tripleDet e₁ e₂ e₃ + ⟪m₁, e₃⟫ * tripleDet e₁ e₃ e₃) := by
          rw [tripleDet_smul_right, tripleDet_add_middle,
            tripleDet_smul_middle e₁ ‖m₁_perp‖ e₂ e₃,
            tripleDet_smul_middle e₁ ⟪m₁, e₃⟫ e₃ e₃]
      _ = ‖m₁_perp‖ * ‖d‖ * tripleDet e₁ e₂ e₃ := by
          rw [tripleDet_self_right, mul_zero, add_zero]; ring
  have hn₂_e₃ : ⟪n₂, e₃⟫ = 0 := by
    change ⟪n₂, ‖d‖⁻¹ • d⟫ = 0
    rw [real_inner_smul_right, real_inner_comm d n₂, hd_n₂, mul_zero]
  let α₁ := ⟪n₂, e₁⟫; let α₂ := ⟪n₂, e₂⟫
  let β₁ := ⟪m₂, e₁⟫; let β₂ := ⟪m₂, e₂⟫; let β₃ := ⟪m₂, e₃⟫
  have hn₂_expand : n₂ = α₁ • e₁ + α₂ • e₂ := by
    have h := eq_sum_inner_of_orthonormal hn₁_self he₂_self he₃_self he₁_e₂ he₁_e₃ he₂_e₃ n₂
    rwa [hn₂_e₃, zero_smul, add_zero] at h
  have hm₂_expand : m₂ = β₁ • e₁ + β₂ • e₂ + β₃ • e₃ :=
    eq_sum_inner_of_orthonormal hn₁_self he₂_self he₃_self he₁_e₂ he₁_e₃ he₂_e₃ m₂
  have hα₂_pos : 0 < α₂ := by
    change 0 < ⟪n₂, ‖m₁_perp‖⁻¹ • (m₁ - ⟪m₁, e₃⟫ • e₃)⟫
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hn₂_e₃, mul_zero, sub_zero,
      real_inner_comm m₁ n₂]
    exact mul_pos (inv_pos.mpr hm₁_perp_pos) hm₁_n₂_pos
  have horth_12 : α₁ * β₁ + α₂ * β₂ = 0 := by
    have he₂_e₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁_e₂]
    have h0' : ⟪α₁ • e₁ + α₂ • e₂, β₁ • e₁ + β₂ • e₂ + β₃ • e₃⟫ = 0 := by
      rw [← hn₂_expand, ← hm₂_expand, real_inner_comm, hm₂_n₂]
    have he₁_self' : ⟪e₁, e₁⟫ = 1 := hn₁_self
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he₁_self', he₂_self, he₁_e₂, he₂_e₁, he₁_e₃, he₂_e₃] at h0'
    linarith
  have hcross_neg : α₁ * β₂ - α₂ * β₁ < 0 := by
    have hmul : α₂ * (α₁ * β₂ - α₂ * β₁) = -(α₁ ^ 2 + α₂ ^ 2) * β₁ := by
      calc α₂ * (α₁ * β₂ - α₂ * β₁) = α₁ * (α₂ * β₂) - α₂ ^ 2 * β₁ := by ring
        _ = α₁ * (-(α₁ * β₁)) - α₂ ^ 2 * β₁ := by rw [show α₂ * β₂ = -(α₁ * β₁) by linarith]
        _ = -(α₁ ^ 2 + α₂ ^ 2) * β₁ := by ring
    have hpos_sq : 0 < (α₁ ^ 2 + α₂ ^ 2) * β₁ := by positivity [hm₂_n₁_pos]
    nlinarith
  have hdet₂_eq : tripleDet n₂ m₂ d = (α₁ * β₂ - α₂ * β₁) * ‖d‖ * tripleDet e₁ e₂ e₃ := by
    calc tripleDet n₂ m₂ d
        = tripleDet (α₁ • e₁ + α₂ • e₂) (β₁ • e₁ + β₂ • e₂ + β₃ • e₃) (‖d‖ • e₃) := by
          rw [← hn₂_expand, ← hm₂_expand, ← hd_expand]
      _ = ‖d‖ * (α₁ * (β₁ * tripleDet e₁ e₁ e₃ + β₂ * tripleDet e₁ e₂ e₃ +
              β₃ * tripleDet e₁ e₃ e₃) +
            α₂ * (β₁ * tripleDet e₂ e₁ e₃ + β₂ * tripleDet e₂ e₂ e₃ +
              β₃ * tripleDet e₂ e₃ e₃)) := by
          rw [tripleDet_smul_right, tripleDet_add_left, tripleDet_smul_left, tripleDet_smul_left,
            tripleDet_add_middle e₁, tripleDet_add_middle e₁,
            tripleDet_smul_middle e₁ β₁ e₁ e₃, tripleDet_smul_middle e₁ β₂ e₂ e₃,
            tripleDet_smul_middle e₁ β₃ e₃ e₃,
            tripleDet_add_middle e₂, tripleDet_add_middle e₂,
            tripleDet_smul_middle e₂ β₁ e₁ e₃, tripleDet_smul_middle e₂ β₂ e₂ e₃,
            tripleDet_smul_middle e₂ β₃ e₃ e₃]
      _ = (α₁ * β₂ - α₂ * β₁) * ‖d‖ * tripleDet e₁ e₂ e₃ := by
          have h113 : tripleDet e₁ e₁ e₃ = 0 := by simp only [tripleDet_eq]; ring
          have h223 : tripleDet e₂ e₂ e₃ = 0 := by simp only [tripleDet_eq]; ring
          have h213 : tripleDet e₂ e₁ e₃ = -tripleDet e₁ e₂ e₃ := by
            simp only [tripleDet_eq]; ring
          rw [h113, h223, h213, tripleDet_self_right, tripleDet_self_right]; ring
  have hdet₁_ne : tripleDet n₁ m₁ d ≠ 0 := by
    rw [hdet₁_eq]; exact mul_ne_zero (mul_ne_zero hm₁_perp_pos.ne' hd_pos.ne') hdet_base_ne
  have hdet₂_ne : tripleDet n₂ m₂ d ≠ 0 := by
    rw [hdet₂_eq]; exact mul_ne_zero (mul_ne_zero hcross_neg.ne hd_pos.ne') hdet_base_ne
  refine ⟨hdet₁_ne, hdet₂_ne, ?_⟩
  rcases lt_or_gt_of_ne hdet_base_ne with hbase_neg | hbase_pos
  · right; rw [hdet₁_eq, hdet₂_eq]
    exact ⟨mul_neg_of_pos_of_neg (mul_pos hm₁_perp_pos hd_pos) hbase_neg,
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hcross_neg hd_pos) hbase_neg⟩
  · left; rw [hdet₁_eq, hdet₂_eq]
    exact ⟨mul_pos (mul_pos hm₁_perp_pos hd_pos) hbase_pos,
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcross_neg hd_pos) hbase_pos⟩

private lemma tripleDet_ne_zero_of_subset {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) {e : Face₁ P} {F : Face₂ P} (heF : e.1 ⊆ F.1) :
    tripleDet (facetOutwardNormal hP h0 F) (edgeMidpointRel hP o F e) (edgeDir o e) ≠ 0 := by
  obtain ⟨F₁, F₂, hF12, huniq⟩ := e.exists_facets hP h0
  have h12 := tripleDet_opposite_sign_of_two_facets hP h0 o e hF12
    ((huniq F₁).mpr (Or.inl rfl)) ((huniq F₂).mpr (Or.inr rfl))
  rcases (huniq F).mp heF with rfl | rfl <;> [exact h12.1; exact h12.2.1]

/-- On a connected $3$-polytope $P$ with $0 \in \mathrm{interior}(P)$, the boundary matrix
$\partial_1$ has rank $f_0 - 1$. -/
theorem rank_boundary₁ {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    let _ := fintypeFace₀ hP
    let _ := fintypeFace₁ hP
    Matrix.rank ((boundary₁ hP o).map Int.cast : Matrix (Face₀ P) (Face₁ P) ℝ) =
      Fintype.card (Face₀ P) - 1 := by
  classical
  let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP
  let eV : V(polytopeGraph hP) ≃ Face₀ P :=
    ⟨fun v ↦ v.1, fun v ↦ ⟨v, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eE : E(polytopeGraph hP) ≃ Face₁ P :=
    ⟨fun e ↦ e.1, fun e ↦ ⟨e, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : ((boundary₁ hP o).map Int.cast : Matrix (Face₀ P) (Face₁ P) ℝ) =
      (o.incidenceMatrix ℝ).submatrix eV.symm eE.symm := by
    ext v e
    have hmap := congrFun (congrFun (o.map_incidenceMatrix (Int.castRingHom ℝ))
      (eV.symm v)) (eE.symm e)
    change ((o.incidenceMatrix ℤ (eV.symm v) (eE.symm e) : ℤ) : ℝ) =
      (o.incidenceMatrix ℝ) (eV.symm v) (eE.symm e)
    rw [Matrix.map_apply, Int.coe_castRingHom] at hmap
    exact hmap
  dsimp only
  rw [hsub, Matrix.rank_submatrix (o.incidenceMatrix ℝ) eV.symm eE.symm,
    rank_incidenceMatrix_of_connected (polytopeGraph hP) (connected_polytopeGraph hP h0) o,
    Fintype.card_congr eV]

/-- On a connected $3$-polytope $P$ with $0 \in \mathrm{interior}(P)$, the flow space
$\ker(\partial_1)$ has dimension $f_1 - f_0 + 1$. -/
theorem finrank_ker_boundary₁ {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    let _ := fintypeFace₀ hP
    let _ := fintypeFace₁ hP
    Module.finrank ℝ
      (LinearMap.ker ((boundary₁ hP o).map Int.cast : Matrix (Face₀ P) (Face₁ P) ℝ).mulVecLin) =
      Fintype.card (Face₁ P) + 1 - Fintype.card (Face₀ P) := by
  classical
  let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP
  let eV : V(polytopeGraph hP) ≃ Face₀ P :=
    ⟨fun v ↦ v.1, fun v ↦ ⟨v, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((boundary₁ hP o).map Int.cast : Matrix (Face₀ P) (Face₁ P) ℝ).mulVecLin
  have hrk : Module.finrank ℝ (LinearMap.range
      ((boundary₁ hP o).map Int.cast : Matrix (Face₀ P) (Face₁ P) ℝ).mulVecLin) =
      Fintype.card (Face₀ P) - 1 := rank_boundary₁ hP h0 o
  rw [hrk, Module.finrank_pi] at hrn
  have hpos : 0 < Fintype.card (Face₀ P) := by
    rw [← Fintype.card_congr eV]
    obtain ⟨v₀, hv₀⟩ := (connected_polytopeGraph hP h0).nonempty
    exact Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀⟩⟩
  omega

private lemma boundary₁_mul_tripleDet_eq {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (o : (polytopeGraph hP).Orientation)
    (F : Face₂ P) (e : Face₁ P) {v u : Face₀ P}
    (huv : u ≠ v) (hv : v.1 ⊆ e.1) (hu : u.1 ⊆ e.1)
    (n : EuclideanSpace ℝ (Fin 3)) :
    ((boundary₁ hP o v e : ℤ) : ℝ) *
        tripleDet n (edgeMidpointRel hP o F e) (edgeDir o e) =
      tripleDet n (v.pt - facetInteriorPt hP F) (u.pt - v.pt) := by
  let b : ℝ := ((boundary₁ hP o v e : ℤ) : ℝ)
  have hb_sq : b * b = 1 := by
    rcases boundary₁_eq_of_endpoints hP o e huv hv hu with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ <;>
      · dsimp [b]; rw [hb]; norm_num
  have hdir' : edgeDir o e = b • (u.pt - v.pt) := by
    calc edgeDir o e = (b * b) • edgeDir o e := by rw [hb_sq, one_smul]
      _ = b • (b • edgeDir o e) := mul_smul b b _
      _ = b • (u.pt - v.pt) := by rw [boundary₁_mul_edgeDir_of_endpoints hP o e huv hv hu]
  rw [edgeMidpointRel_eq_of_endpoints hP o F e huv hv hu, hdir', tripleDet_smul_right,
    tripleDet_add_middle, tripleDet_smul_middle, tripleDet_self_right, mul_zero, add_zero,
    ← mul_assoc, hb_sq, one_mul]

private lemma boundary₁_mul_boundary₂_eq_of_sign {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) {v u : Face₀ P} {e : Face₁ P} {F : Face₂ P}
    (huv : u ≠ v) (hv : v.1 ⊆ e.1) (hu : u.1 ⊆ e.1) (heF : e.1 ⊆ F.1) :
    (0 < ((boundary₁ hP o v e : ℤ) : ℝ) *
        tripleDet (facetOutwardNormal hP h0 F) (edgeMidpointRel hP o F e) (edgeDir o e) →
      boundary₁ hP o v e * boundary₂ hP h0 o e F = 1) ∧
    (((boundary₁ hP o v e : ℤ) : ℝ) *
        tripleDet (facetOutwardNormal hP h0 F) (edgeMidpointRel hP o F e) (edgeDir o e) < 0 →
      boundary₁ hP o v e * boundary₂ hP h0 o e F = -1) := by
  classical
  rcases boundary₁_eq_of_endpoints hP o e huv hv hu with ⟨_, _, hb1⟩ | ⟨_, _, hb1⟩
  · constructor <;> intro hs <;> rw [hb1, Int.cast_one, one_mul] at hs
    · have hb2 : boundary₂ hP h0 o e F = 1 := by simp [boundary₂, heF, hs]
      rw [hb1, hb2, mul_one]
    · have hb2 : boundary₂ hP h0 o e F = -1 := by simp [boundary₂, heF, hs, hs.not_gt]
      rw [hb1, hb2, one_mul]
  · constructor <;> intro hs <;> rw [hb1, Int.cast_neg, Int.cast_one] at hs
    · have hd : tripleDet (facetOutwardNormal hP h0 F)
          (edgeMidpointRel hP o F e) (edgeDir o e) < 0 := by linarith
      have hb2 : boundary₂ hP h0 o e F = -1 := by simp [boundary₂, heF, hd, hd.not_gt]
      rw [hb1, hb2]; norm_num
    · have hd : 0 < tripleDet (facetOutwardNormal hP h0 F)
          (edgeMidpointRel hP o F e) (edgeDir o e) := by linarith
      have hb2 : boundary₂ hP h0 o e F = 1 := by simp [boundary₂, heF, hd]
      rw [hb1, hb2, mul_one]

/-- Chain complex identity $\partial_1 \partial_2 = 0$ for the cellular boundary matrices of any
origin-interior $3$-polytope $P$. -/
theorem boundary₁_mul_boundary₂ {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    let _ := fintypeFace₁ hP
    boundary₁ hP o * boundary₂ hP h0 o = 0 := by
  classical
  let _ := fintypeFace₁ hP
  ext v F
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hnot_ve_zero : ∀ e : Face₁ P, ¬(v.1 ⊆ e.1 ∧ e.1 ⊆ F.1) →
      boundary₁ hP o v e * boundary₂ hP h0 o e F = 0 := by
    intro e hne
    by_cases heF : e.1 ⊆ F.1
    · have hnot_ve : ¬(v.1 ⊆ e.1) := fun hve ↦ hne ⟨hve, heF⟩
      have hnt : edgeTail o e ≠ v := fun h ↦ hnot_ve (h ▸ edgeTail_sub o e)
      have hnh : edgeHead o e ≠ v := fun h ↦ hnot_ve (h ▸ edgeHead_sub o e)
      have hb1 : boundary₁ hP o v e = 0 := by rw [boundary₁_apply]; simp [hnt, hnh]
      rw [hb1, zero_mul]
    · have hb2 : boundary₂ hP h0 o e F = 0 := by simp [boundary₂, heF]
      rw [hb2, mul_zero]
  by_cases hvF : v.1 ⊆ F.1
  · obtain ⟨e₁, e₂, he12, hve₁, he₁F, hve₂, he₂F, huniq, u₁, u₂, hu₁v, hu₂v,
      he₁_hull, he₂_hull, c₁, c₂, hc₁, hc₂, hcone⟩ :=
      F.exists_unique_two_edges_and_cone hP h0 v hvF (facetInteriorPt_mem_intrinsicInterior hP F)
    have hsum2 : (∑ e : Face₁ P, boundary₁ hP o v e * boundary₂ hP h0 o e F) =
        boundary₁ hP o v e₁ * boundary₂ hP h0 o e₁ F +
          boundary₁ hP o v e₂ * boundary₂ hP h0 o e₂ F := by
      rw [← Finset.sum_add_sum_compl ({e₁, e₂} : Finset (Face₁ P))]
      have hcompl : (∑ e ∈ ({e₁, e₂} : Finset (Face₁ P))ᶜ,
          boundary₁ hP o v e * boundary₂ hP h0 o e F) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at he
          exact hnot_ve_zero e fun ⟨hve, heF⟩ ↦ (huniq e hve heF).elim he.1 he.2
      rw [hcompl, add_zero, Finset.sum_pair he12]
    rw [hsum2]
    have hu₁_e₁ : u₁.1 ⊆ e₁.1 := (Face₀.singleton_sub_iff u₁).mpr
      (he₁_hull ▸ subset_convexHull ℝ _ (mem_insert_of_mem v.pt (mem_singleton u₁.pt)))
    have hu₂_e₂ : u₂.1 ⊆ e₂.1 := (Face₀.singleton_sub_iff u₂).mpr
      (he₂_hull ▸ subset_convexHull ℝ _ (mem_insert_of_mem v.pt (mem_singleton u₂.pt)))
    let n := facetOutwardNormal hP h0 F
    let D := tripleDet n (u₁.pt - v.pt) (u₂.pt - v.pt)
    have hvec : v.pt - facetInteriorPt hP F =
        (-c₁) • (u₁.pt - v.pt) + (-c₂) • (u₂.pt - v.pt) := by rw [hcone]; module
    have hp₁ : ((boundary₁ hP o v e₁ : ℤ) : ℝ) *
        tripleDet n (edgeMidpointRel hP o F e₁) (edgeDir o e₁) = c₂ * D := by
      rw [boundary₁_mul_tripleDet_eq hP o F e₁ hu₁v hve₁ hu₁_e₁ n, hvec,
        tripleDet_add_middle, tripleDet_smul_middle, tripleDet_smul_middle,
        tripleDet_self_right, mul_zero, zero_add,
        tripleDet_swap_right n (u₂.pt - v.pt) (u₁.pt - v.pt)]
      change (-c₂) * -D = c₂ * D; ring
    have hp₂ : ((boundary₁ hP o v e₂ : ℤ) : ℝ) *
        tripleDet n (edgeMidpointRel hP o F e₂) (edgeDir o e₂) = -c₁ * D := by
      rw [boundary₁_mul_tripleDet_eq hP o F e₂ hu₂v hve₂ hu₂_e₂ n, hvec,
        tripleDet_add_middle, tripleDet_smul_middle, tripleDet_smul_middle,
        tripleDet_self_right, mul_zero, add_zero]
    have hb₁_ne : ((boundary₁ hP o v e₁ : ℤ) : ℝ) ≠ 0 := by
      rcases boundary₁_eq_of_endpoints hP o e₁ hu₁v hve₁ hu₁_e₁ with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ <;>
        · rw [hb]; norm_num
    have hD_ne : D ≠ 0 := fun hD0 ↦ by
      rw [hD0, mul_zero] at hp₁
      exact mul_ne_zero hb₁_ne (tripleDet_ne_zero_of_subset hP h0 o he₁F) hp₁
    have hs₁ := boundary₁_mul_boundary₂_eq_of_sign hP h0 o hu₁v hve₁ hu₁_e₁ he₁F
    have hs₂ := boundary₁_mul_boundary₂_eq_of_sign hP h0 o hu₂v hve₂ hu₂_e₂ he₂F
    rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
    · rw [hs₁.2 (by rw [hp₁]; exact mul_neg_of_pos_of_neg hc₂ hD_neg),
        hs₂.1 (by rw [hp₂]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos hc₁) hD_neg)]
      norm_num
    · rw [hs₁.1 (by rw [hp₁]; exact mul_pos hc₂ hD_pos),
        hs₂.2 (by rw [hp₂]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc₁) hD_pos)]
      norm_num
  · exact Finset.sum_eq_zero fun e _ ↦ hnot_ve_zero e fun ⟨hve, heF⟩ ↦ hvF (hve.trans heF)

end BoundaryMaps

/-! ### 2. Polar orientation and incidence identification `∂₂ᵀ = ∂₁△` -/

section PolarOrientation

/-- Every edge $e$ of $P$ belongs to a unique tail facet $F_t$ with $(\partial_2)_{e, F_t} = 1$
and a unique head facet $F_h \neq F_t$ with $(\partial_2)_{e, F_h} = -1$. -/
theorem existsUnique_tailFacet_headFacet {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) (e : Face₁ P) :
    ∃ F_t F_h : Face₂ P,
      F_t ≠ F_h ∧ e.1 ⊆ F_t.1 ∧ e.1 ⊆ F_h.1 ∧
      boundary₂ hP h0 o e F_t = 1 ∧ boundary₂ hP h0 o e F_h = -1 ∧
      (∀ F : Face₂ P, e.1 ⊆ F.1 ↔ F = F_t ∨ F = F_h) := by
  classical
  obtain ⟨F₁, F₂, hF12, huniq⟩ := e.exists_facets hP h0
  have heF₁ : e.1 ⊆ F₁.1 := (huniq F₁).mpr (Or.inl rfl)
  have heF₂ : e.1 ⊆ F₂.1 := (huniq F₂).mpr (Or.inr rfl)
  obtain ⟨-, -, ⟨hpos₁, hneg₂⟩ | ⟨hneg₁, hpos₂⟩⟩ :=
    tripleDet_opposite_sign_of_two_facets hP h0 o e hF12 heF₁ heF₂
  · exact ⟨F₁, F₂, hF12, heF₁, heF₂, by simp [boundary₂, heF₁, hpos₁],
      by simp [boundary₂, heF₂, hneg₂, hneg₂.not_gt], huniq⟩
  · exact ⟨F₂, F₁, hF12.symm, heF₂, heF₁, by simp [boundary₂, heF₂, hpos₂],
      by simp [boundary₂, heF₁, hneg₁, hneg₁.not_gt], fun F ↦ (huniq F).trans or_comm⟩

/-- Orientation of the polar $1$-skeleton `polytopeGraph hP_polar` induced by $\partial_2^T =
\partial_1^\triangle$, orienting each dual edge $e^\circ$ from the facet $F_t$ with
$(\partial_2)_{e, F_t} = 1$ to the facet $F_h$ with $(\partial_2)_{e, F_h} = -1$. -/
noncomputable def dualOrientation {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    (polytopeGraph
      (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1).Orientation where
  tail e' :=
    let e := (dualEdgeEquiv hP h0).symm e'.1
    ⟨dualFacetVertexEquiv hP h0 (existsUnique_tailFacet_headFacet hP h0 o e).choose, trivial⟩
  head e' :=
    let e := (dualEdgeEquiv hP h0).symm e'.1
    ⟨dualFacetVertexEquiv hP h0
      (existsUnique_tailFacet_headFacet hP h0 o e).choose_spec.choose, trivial⟩
  isLink e' := by
    let e := (dualEdgeEquiv hP h0).symm e'.1
    let F_t := (existsUnique_tailFacet_headFacet hP h0 o e).choose
    have hspec := (existsUnique_tailFacet_headFacet hP h0 o e).choose_spec
    let F_h := hspec.choose
    have hspec2 := hspec.choose_spec
    have he'_eq : e'.1 = dualEdgeEquiv hP h0 e :=
      ((dualEdgeEquiv hP h0).apply_symm_apply e'.1).symm
    refine ⟨(dualFacetVertexEquiv hP h0).injective.ne hspec2.1, ?_, ?_⟩
    · have hsub := (edge_subset_facet_iff_dual hP h0 e F_t).mp hspec2.2.1
      rwa [← he'_eq] at hsub
    · have hsub := (edge_subset_facet_iff_dual hP h0 e F_h).mp hspec2.2.2.1
      rwa [← he'_eq] at hsub

/-- Entrywise identification of `(boundary₂ hP h0 o)ᵀ` with the oriented incidence matrix of
`dualOrientation hP h0 o` on `polytopeGraph hP_polar`. -/
theorem dualBoundary_eq_incidenceMatrix {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) (F : Face₂ P) (e : Face₁ P) :
    (boundary₂ hP h0 o)ᵀ F e =
      (dualOrientation hP h0 o).incidenceMatrix ℤ
        ⟨dualFacetVertexEquiv hP h0 F, trivial⟩ ⟨dualEdgeEquiv hP h0 e, trivial⟩ := by
  classical
  let e' : E(polytopeGraph
      (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1) :=
    ⟨dualEdgeEquiv hP h0 e, trivial⟩
  have he_symm : (dualEdgeEquiv hP h0).symm e'.1 = e :=
    (dualEdgeEquiv hP h0).symm_apply_apply e
  let e_s := (dualEdgeEquiv hP h0).symm e'.1
  let F_t := (existsUnique_tailFacet_headFacet hP h0 o e_s).choose
  let F_h := (existsUnique_tailFacet_headFacet hP h0 o e_s).choose_spec.choose
  have hspec := (existsUnique_tailFacet_headFacet hP h0 o e_s).choose_spec.choose_spec
  have hFt_Fh : F_t ≠ F_h := hspec.1
  have hb2_t : boundary₂ hP h0 o e_s F_t = 1 := hspec.2.2.2.1
  have hb2_h : boundary₂ hP h0 o e_s F_h = -1 := hspec.2.2.2.2.1
  have huniq : ∀ G : Face₂ P, e_s.1 ⊆ G.1 ↔ G = F_t ∨ G = F_h := hspec.2.2.2.2.2
  rw [Matrix.transpose_apply, (dualOrientation hP h0 o).incidenceMatrix_apply]
  have htail_eq : (dualOrientation hP h0 o).tail e' =
      ⟨dualFacetVertexEquiv hP h0 F_t, trivial⟩ := rfl
  have hhead_eq : (dualOrientation hP h0 o).head e' =
      ⟨dualFacetVertexEquiv hP h0 F_h, trivial⟩ := rfl
  change boundary₂ hP h0 o e F =
    (@ite ℤ ((dualOrientation hP h0 o).tail e' = ⟨dualFacetVertexEquiv hP h0 F, trivial⟩) _ 1 0) -
    (@ite ℤ ((dualOrientation hP h0 o).head e' = ⟨dualFacetVertexEquiv hP h0 F, trivial⟩) _ 1 0)
  have hb_eq : boundary₂ hP h0 o e F = boundary₂ hP h0 o e_s F := by
    dsimp only [e_s]; rw [he_symm]
  rw [hb_eq, htail_eq, hhead_eq]
  have h1 : (⟨dualFacetVertexEquiv hP h0 F_t, trivial⟩ :
      V(polytopeGraph (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1)) =
      ⟨dualFacetVertexEquiv hP h0 F, trivial⟩ ↔ F_t = F :=
    ⟨fun h ↦ (dualFacetVertexEquiv hP h0).injective (congrArg Subtype.val h),
      fun h ↦ Subtype.ext (congrArg (dualFacetVertexEquiv hP h0) h)⟩
  have h2 : (⟨dualFacetVertexEquiv hP h0 F_h, trivial⟩ :
      V(polytopeGraph (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1)) =
      ⟨dualFacetVertexEquiv hP h0 F, trivial⟩ ↔ F_h = F :=
    ⟨fun h ↦ (dualFacetVertexEquiv hP h0).injective (congrArg Subtype.val h),
      fun h ↦ Subtype.ext (congrArg (dualFacetVertexEquiv hP h0) h)⟩
  simp only [h1, h2]
  by_cases hFt : F_t = F
  · rw [← hFt, hb2_t]; simp [hFt_Fh.symm]
  · by_cases hFh : F_h = F
    · rw [← hFh, hb2_h]; simp [hFt_Fh]
    · have hnot : ¬ (e_s.1 ⊆ F.1) := fun h ↦ by
        rcases (huniq F).mp h with h_eq | h_eq
        · exact hFt h_eq.symm
        · exact hFh h_eq.symm
      simp [hFt, hFh, boundary₂, hnot]

/-- $\partial_2^T = \partial_1^\triangle$ is an oriented vertex–edge incidence matrix of the
polar polytope's $1$-skeleton `polytopeGraph hP_polar` under `dualFacetVertexEquiv` and
`dualEdgeEquiv`. -/
theorem isOrientation_dualBoundary {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    ∃ o_polar : (polytopeGraph
        (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1).Orientation,
      ∀ (F : Face₂ P) (e : Face₁ P),
        (boundary₂ hP h0 o)ᵀ F e =
          o_polar.incidenceMatrix ℤ
            ⟨dualFacetVertexEquiv hP h0 F, trivial⟩ ⟨dualEdgeEquiv hP h0 e, trivial⟩ :=
  ⟨dualOrientation hP h0 o, dualBoundary_eq_incidenceMatrix hP h0 o⟩

end PolarOrientation

/-! ### 3. Rank of `∂₂ᵀ`, exactness, Lemma `\label{lem:compl}`, and matroid duality -/

section CographicDuality

private lemma dualBoundary_submatrix_eq {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation)
    (eV' : V(polytopeGraph
      (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1) ≃ Face₂ P)
    (eE' : E(polytopeGraph
      (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1) ≃ Face₁ P)
    (heV : ∀ F : Face₂ P, eV'.symm F = ⟨dualFacetVertexEquiv hP h0 F, trivial⟩)
    (heE : ∀ e : Face₁ P, eE'.symm e = ⟨dualEdgeEquiv hP h0 e, trivial⟩) :
    (((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ)ᵀ) =
      ((dualOrientation hP h0 o).incidenceMatrix ℝ).submatrix eV'.symm eE'.symm := by
  ext F e
  have hid := congrArg (Int.cast : ℤ → ℝ) (dualBoundary_eq_incidenceMatrix hP h0 o F e)
  have hmap := congrFun (congrFun
    ((dualOrientation hP h0 o).map_incidenceMatrix (Int.castRingHom ℝ))
    (eV'.symm F)) (eE'.symm e)
  rw [heV F, heE e, Matrix.map_apply] at hmap
  have hmap' : ((dualOrientation hP h0 o).incidenceMatrix ℤ
        ⟨dualFacetVertexEquiv hP h0 F, trivial⟩ ⟨dualEdgeEquiv hP h0 e, trivial⟩ : ℝ) =
      (dualOrientation hP h0 o).incidenceMatrix ℝ (eV'.symm F) (eE'.symm e) := by
    rw [heV F, heE e]; exact hmap
  exact hid.trans hmap'

/-- The transposed boundary matrix $\partial_2^T = \partial_1^\triangle$ has $\mathbb{R}$-rank
$f_1 - f_0 + 1$. -/
theorem rank_dualBoundary {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    let _ := fintypeFace₀ hP
    let _ := fintypeFace₁ hP
    let _ := fintypeFace₂ hP
    Matrix.rank
        (((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ)ᵀ) =
      Fintype.card (Face₁ P) + 1 - Fintype.card (Face₀ P) := by
  classical
  let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
  let hpol := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  let _ := fintypeFace₀ hpol.1; let _ := fintypeFace₁ hpol.1
  let eV' : V(polytopeGraph hpol.1) ≃ Face₂ P :=
    ⟨fun v ↦ (dualFacetVertexEquiv hP h0).symm v.1, fun F ↦ ⟨dualFacetVertexEquiv hP h0 F, trivial⟩,
     fun v ↦ Subtype.ext ((dualFacetVertexEquiv hP h0).apply_symm_apply v.1),
     fun F ↦ (dualFacetVertexEquiv hP h0).symm_apply_apply F⟩
  let eE' : E(polytopeGraph hpol.1) ≃ Face₁ P :=
    ⟨fun e ↦ (dualEdgeEquiv hP h0).symm e.1, fun e ↦ ⟨dualEdgeEquiv hP h0 e, trivial⟩,
     fun e ↦ Subtype.ext ((dualEdgeEquiv hP h0).apply_symm_apply e.1),
     fun e ↦ (dualEdgeEquiv hP h0).symm_apply_apply e⟩
  have hsub := dualBoundary_submatrix_eq hP h0 o eV' eE' (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hrk := rank_incidenceMatrix_of_connected
    (polytopeGraph hpol.1) (connected_polytopeGraph hpol.1 hpol.2.1) (dualOrientation hP h0 o)
  have hrsub := Matrix.rank_submatrix
    ((dualOrientation hP h0 o).incidenceMatrix ℝ) eV'.symm eE'.symm
  dsimp only
  rw [hsub, hrsub, hrk, Fintype.card_congr eV']
  have heuler := card_face₂_eq hP h0
  have hpos0 : 0 < Fintype.card (Face₀ P) := by
    obtain ⟨v₀, _⟩ := (connected_polytopeGraph hP h0).nonempty
    exact Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

/-- The boundary matrix $\partial_2$ has $\mathbb{R}$-rank $f_1 - f_0 + 1$. -/
theorem rank_boundary₂ {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
    Matrix.rank ((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ) =
      Fintype.card (Face₁ P) + 1 - Fintype.card (Face₀ P) := by
  let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
  have h : Matrix.rank (((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ)ᵀ) =
      Fintype.card (Face₁ P) + 1 - Fintype.card (Face₀ P) := rank_dualBoundary hP h0 o
  dsimp only; rwa [Matrix.rank_transpose] at h

/-- Exactness $\ker(\partial_1) = \mathrm{im}(\partial_2)$ over $\mathbb{R}$ for the cellular
chain complex of an origin-interior $3$-polytope. -/
theorem ker_boundary₁_eq_range_boundary₂ {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
    LinearMap.ker
        ((boundary₁ hP o).map Int.cast : Matrix (Face₀ P) (Face₁ P) ℝ).mulVecLin =
      LinearMap.range
        ((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ).mulVecLin := by
  let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
  let B₁ : Matrix (Face₀ P) (Face₁ P) ℝ := (boundary₁ hP o).map Int.cast
  let B₂ : Matrix (Face₁ P) (Face₂ P) ℝ := (boundary₂ hP h0 o).map Int.cast
  have hle : LinearMap.range B₂.mulVecLin ≤ LinearMap.ker B₁.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have h0' : B₁ * B₂ = 0 := by
      ext i j
      have hmap := (Int.castRingHom ℝ).map_matrix_mul (boundary₁ hP o) (boundary₂ hP h0 o) i j
      rw [boundary₁_mul_boundary₂ hP h0 o] at hmap
      simpa [B₁, B₂] using hmap.symm
    rw [h0', Matrix.zero_mulVec]
  have hfin : Module.finrank ℝ (LinearMap.range B₂.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker B₁.mulVecLin) := by
    have hr2 : Module.finrank ℝ (LinearMap.range B₂.mulVecLin) = Matrix.rank B₂ := rfl
    rw [hr2, rank_boundary₂ hP h0 o, finrank_ker_boundary₁ hP h0 o]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

/-- The row space of $\partial_2^T = \partial_1^\triangle$ equals the flow space
$\ker(\partial_1)$. -/
theorem rowSpan_dualBoundary_eq_ker_boundary₁ {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
    Submodule.span ℝ
        (Set.range
          (((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ)ᵀ).row) =
      LinearMap.ker
        ((boundary₁ hP o).map Int.cast : Matrix (Face₀ P) (Face₁ P) ℝ).mulVecLin := by
  classical
  let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
  let B₂ : Matrix (Face₁ P) (Face₂ P) ℝ := (boundary₂ hP h0 o).map Int.cast
  have hspan : Submodule.span ℝ (Set.range B₂ᵀ.row) = LinearMap.range B₂.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨F, rfl⟩
      refine ⟨Pi.single F 1, ?_⟩
      ext e; simp [B₂, Matrix.mulVec, dotProduct, Pi.single_apply]
    · rintro _ ⟨y, rfl⟩
      have hsum : B₂ *ᵥ y = ∑ F : Face₂ P, y F • B₂ᵀ.row F := by
        ext e; simp [B₂, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [Matrix.mulVecLin_apply, hsum]
      exact Submodule.sum_mem _ fun F _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, rfl⟩)
  exact hspan.trans (ker_boundary₁_eq_range_boundary₂ hP h0 o).symm

private lemma finrank_ker_incidenceMatrix_eq
    {α β : Type*} (K : Graph α β) [Fintype V(K)] [Fintype E(K)]
    (hVne : V(K).Nonempty) (oK : K.Orientation) :
    Module.finrank ℝ (LinearMap.ker (oK.incidenceMatrix ℝ).mulVecLin) + Fintype.card V(K) =
      Fintype.card E(K) + K.componentCount := by
  have hrnT := LinearMap.finrank_range_add_finrank_ker (oK.incidenceMatrix ℝ)ᵀ.mulVecLin
  have hrkT : Module.finrank ℝ (LinearMap.range (oK.incidenceMatrix ℝ)ᵀ.mulVecLin) =
      Matrix.rank (oK.incidenceMatrix ℝ) := by rw [← Matrix.rank_transpose]; rfl
  rw [hrkT, Module.finrank_pi, finrank_ker_transpose_incidenceMatrix_eq_componentCount] at hrnT
  have hrn := LinearMap.finrank_range_add_finrank_ker (oK.incidenceMatrix ℝ).mulVecLin
  have hrk : Module.finrank ℝ (LinearMap.range (oK.incidenceMatrix ℝ).mulVecLin) =
      Matrix.rank (oK.incidenceMatrix ℝ) := rfl
  rw [hrk, Module.finrank_pi] at hrn
  have hcomp_pos : 1 ≤ K.componentCount := by
    by_contra h0'; have h0eq : K.componentCount = 0 := by omega
    rw [Graph.componentCount_eq_zero_iff] at h0eq
    exact hVne.ne_empty h0eq
  have hcomp_le : K.componentCount ≤ Fintype.card V(K) := by
    have h := K.componentCount_le_ncard_vertexSet
    have hcard : V(K).ncard = Fintype.card V(K) := Nat.card_eq_fintype_card
    omega
  omega

/-- A subset $S \subseteq \mathrm{Face}_1(P)$ is independent in `(polytopeGraph hP).bondMatroid`
if and only if $S$ is the complement of a spanning connected edge set on `polytopeGraph hP`. -/
theorem bondMatroid_polytopeGraph_indep_iff {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (S : Set (Face₁ P)) :
    (polytopeGraph hP).bondMatroid.Indep S ↔
      ∃ T : Set (Face₁ P), S = Tᶜ ∧ ((polytopeGraph hP).restrict T).Connected := by
  have hdel : (polytopeGraph hP).deleteEdges S = (polytopeGraph hP).restrict Sᶜ := by
    rw [← Graph.restrict_edgeSet_sdiff_eq_deleteEdges]; congr 1; ext e; simp
  have hconn_iff :
      ((polytopeGraph hP).restrict Sᶜ).Connected ↔ (polytopeGraph hP).bondMatroid.Indep S := by
    rw [Graph.bondMatroid_indep_iff, hdel]
    constructor
    · exact fun hconn ↦ ⟨Set.subset_univ S, fun x y ↦
        ⟨Graph.Reachable.mono Graph.restrict_le, fun _ ↦ hconn.reachable trivial trivial⟩⟩
    · rintro ⟨_, hreach⟩
      rw [Graph.connected_iff_forall_reachable]
      obtain ⟨v₀, hv₀⟩ := (connected_polytopeGraph hP h0).nonempty
      refine ⟨⟨v₀, hv₀⟩, fun x y _ _ ↦
        (@hreach x y).mpr ((connected_polytopeGraph hP h0).reachable trivial trivial)⟩
  refine hconn_iff.symm.trans ⟨fun h ↦ ⟨Sᶜ, (compl_compl S).symm, h⟩, ?_⟩
  rintro ⟨T, rfl, hT⟩; simpa using hT

/-- Bond-matroid form of Lemma `\label{lem:compl}`: a subset $S$ of columns of
$\partial_1^\triangle = \partial_2^T$ is $\mathbb{R}$-linearly independent if and only if $S$ is
independent in `(polytopeGraph hP).bondMatroid`. -/
theorem linearIndependent_cols_dualBoundary_iff_bondMatroid
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) (S : Set (Face₁ P)) :
    LinearIndepOn ℝ
        (((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ)ᵀ).col S ↔
      (polytopeGraph hP).bondMatroid.Indep S := by
  classical
  let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
  let B₁ : Matrix (Face₀ P) (Face₁ P) ℝ := (boundary₁ hP o).map Int.cast
  let B₂ : Matrix (Face₁ P) (Face₂ P) ℝ := (boundary₂ hP h0 o).map Int.cast
  let M_S : Matrix (Face₂ P) S ℝ := B₂ᵀ.submatrix id Subtype.val
  have hker_eq : LinearMap.ker B₁.mulVecLin = LinearMap.range B₂.mulVecLin :=
    ker_boundary₁_eq_range_boundary₂ hP h0 o
  have hrank_iff :
      LinearIndepOn ℝ B₂ᵀ.col S ↔
        Module.finrank ℝ (LinearMap.range M_Sᵀ.mulVecLin) = Fintype.card S := by
    have hli : LinearIndepOn ℝ B₂ᵀ.col S ↔ LinearIndependent ℝ M_S.col := Iff.rfl
    have hsp : (Set.range M_S.col).finrank ℝ =
        Module.finrank ℝ (Submodule.span ℝ (Set.range M_S.col)) := rfl
    rw [hli, linearIndependent_iff_card_eq_finrank_span, eq_comm, hsp,
      ← Matrix.rank_eq_finrank_span_cols M_S, ← Matrix.rank_transpose M_S]; rfl
  let Θ_S : LinearMap.ker B₁.mulVecLin →ₗ[ℝ] (S → ℝ) :=
    ⟨⟨fun x s ↦ x.1 s.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have h_range_eq : LinearMap.range M_Sᵀ.mulVecLin = LinearMap.range Θ_S := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      refine ⟨⟨B₂ *ᵥ y, hker_eq ▸ ⟨y, rfl⟩⟩, ?_⟩
      ext s; simp [Θ_S, M_S, Matrix.mulVec, dotProduct]
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      rw [hker_eq] at hx
      obtain ⟨y, rfl⟩ := hx
      refine ⟨y, ?_⟩
      ext s; simp [Θ_S, M_S, Matrix.mulVec, dotProduct]
  let H : Graph (Face₀ P) (Face₁ P) := (polytopeGraph hP).restrict Sᶜ
  have hH : H ≤ polytopeGraph hP := Graph.restrict_le
  have hVH_fin : Finite V(H) := by rw [Graph.vertexSet_restrict]; infer_instance
  have hEH_fin : Finite E(H) := by rw [Graph.edgeSet_restrict]; infer_instance
  let instVH := Fintype.ofFinite V(H); let instEH := Fintype.ofFinite E(H)
  let o_H : H.Orientation := o.restrict hH
  let eEquiv : {e : Face₁ P // e ∉ S} ≃ E(H) :=
    ⟨fun e ↦ ⟨e.1, trivial, e.2⟩, fun e' ↦ ⟨e'.1, e'.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h_entry_eq : ∀ (v : Face₀ P) (e : {e : Face₁ P // e ∉ S}),
      B₁ v e.1 = (o_H.incidenceMatrix ℝ) ⟨v, trivial⟩ (eEquiv e) := fun v e ↦ by
    have hres : (o.incidenceMatrix ℝ) ⟨v, trivial⟩ ⟨e.1, trivial⟩ =
        (o_H.incidenceMatrix ℝ) ⟨v, trivial⟩ (eEquiv e) :=
      (o.incidenceMatrix_restrict_apply (R := ℝ) hH ⟨v, trivial⟩ (eEquiv e)).symm
    have hmap := congrFun (congrFun (o.map_incidenceMatrix (Int.castRingHom ℝ))
      ⟨v, trivial⟩) ⟨e.1, trivial⟩
    change ((o.incidenceMatrix ℤ ⟨v, trivial⟩ ⟨e.1, trivial⟩ : ℤ) : ℝ) =
      (o_H.incidenceMatrix ℝ) ⟨v, trivial⟩ (eEquiv e)
    rw [Matrix.map_apply, Int.coe_castRingHom] at hmap
    exact hmap.trans hres
  let Φ : LinearMap.ker (o_H.incidenceMatrix ℝ).mulVecLin →ₗ[ℝ] LinearMap.ker Θ_S :=
    { toFun := fun z ↦ ⟨⟨fun e ↦ if he : e ∈ S then 0 else z.1 ⟨e, trivial, he⟩, by
        rw [LinearMap.mem_ker]; ext v
        have hz := congr_fun (LinearMap.mem_ker.mp z.2) ⟨v, trivial⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hz ⊢
        rw [← Fintype.sum_subtype_add_sum_subtype (fun e : Face₁ P ↦ e ∈ S)
          (fun e ↦ B₁ v e * if he : e ∈ S then (0 : ℝ) else z.1 ⟨e, trivial, he⟩)]
        have hS_zero : (∑ e : {e : Face₁ P // e ∈ S},
            B₁ v e.1 * (if he : e.1 ∈ S then (0 : ℝ) else z.1 ⟨e.1, trivial, he⟩)) = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by simp [e.2]
        have hSc_eq : (∑ e : {e : Face₁ P // e ∉ S},
            B₁ v e.1 * (if he : e.1 ∈ S then (0 : ℝ) else z.1 ⟨e.1, trivial, he⟩)) =
            ∑ e' : E(H), (o_H.incidenceMatrix ℝ) ⟨v, trivial⟩ e' * z.1 e' :=
          Fintype.sum_equiv eEquiv _ _ fun e ↦ by
            have hnot : ¬(e.1 ∈ S) := e.2
            simp only [dite_eq_right, hnot, not_false_eq_true, h_entry_eq v e]
            rfl
        change _ + _ = 0
        rw [hS_zero, zero_add, hSc_eq]
        exact hz⟩, by
        rw [LinearMap.mem_ker]; ext s; simp [Θ_S, s.2]⟩
      map_add' := fun _ _ ↦ by ext e; by_cases he : e ∈ S <;> simp [he]
      map_smul' := fun _ _ ↦ by ext e; by_cases he : e ∈ S <;> simp [he] }
  let Ψ : LinearMap.ker Θ_S →ₗ[ℝ] LinearMap.ker (o_H.incidenceMatrix ℝ).mulVecLin :=
    { toFun := fun x ↦ ⟨fun e' ↦ x.1.1 e'.1, by
        rw [LinearMap.mem_ker]; ext v
        have hx_ker := congr_fun (LinearMap.mem_ker.mp x.1.2) v.1
        have hx_Θ : ∀ e ∈ S, x.1.1 e = 0 := fun e he ↦
          congr_fun (LinearMap.mem_ker.mp x.2) ⟨e, he⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hx_ker ⊢
        rw [← Fintype.sum_subtype_add_sum_subtype (fun e : Face₁ P ↦ e ∈ S)
          (fun e ↦ B₁ v.1 e * x.1.1 e)] at hx_ker
        have hS_zero : (∑ e : {e : Face₁ P // e ∈ S}, B₁ v.1 e.1 * x.1.1 e.1) = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by rw [hx_Θ e.1 e.2, mul_zero]
        have hSc_eq : (∑ e : {e : Face₁ P // e ∉ S}, B₁ v.1 e.1 * x.1.1 e.1) =
            ∑ e' : E(H), (o_H.incidenceMatrix ℝ) v e' * x.1.1 e'.1 :=
          Fintype.sum_equiv eEquiv _ _ fun e ↦ by rw [h_entry_eq v.1 e]; rfl
        rwa [hS_zero, zero_add, hSc_eq] at hx_ker⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hΦ_equiv : LinearMap.ker (o_H.incidenceMatrix ℝ).mulVecLin ≃ₗ[ℝ] LinearMap.ker Θ_S :=
    ⟨Φ, Ψ, fun z ↦ by ext e'; have hnot : e'.1 ∉ S := e'.2.2; simp [Φ, Ψ, hnot],
      fun x ↦ by
        ext e; by_cases he : e ∈ S
        · change (if he' : e ∈ S then (0 : ℝ) else _) = x.1.1 e
          exact (dite_eq_left he).trans (congr_fun (LinearMap.mem_ker.mp x.2) ⟨e, he⟩).symm
        · simp [Φ, Ψ, he]⟩
  have hrnΘ := LinearMap.finrank_range_add_finrank_ker Θ_S
  rw [finrank_ker_boundary₁ hP h0 o, ← h_range_eq, ← hΦ_equiv.finrank_eq] at hrnΘ
  have hVneH : V(H).Nonempty := by
    obtain ⟨v₀, hv₀⟩ := (connected_polytopeGraph hP h0).nonempty; exact ⟨v₀, hv₀⟩
  have hkerH := finrank_ker_incidenceMatrix_eq H hVneH o_H
  have hcardVH : Fintype.card V(H) = Fintype.card (Face₀ P) :=
    Fintype.card_congr ⟨fun v ↦ v.1, fun v ↦ ⟨v, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcardEH : Fintype.card E(H) + Fintype.card S = Fintype.card (Face₁ P) := by
    have h1 : Fintype.card E(H) = Fintype.card {e : Face₁ P // e ∉ S} :=
      Fintype.card_congr eEquiv.symm
    have h2 := Fintype.card_subtype_compl (fun e : Face₁ P ↦ e ∈ S)
    have h3 : Fintype.card S = Fintype.card {e : Face₁ P // e ∈ S} := rfl
    have hle : Fintype.card S ≤ Fintype.card (Face₁ P) := Fintype.card_subtype_le _
    omega
  have hle01 : Fintype.card (Face₀ P) ≤ Fintype.card (Face₁ P) + 1 := by
    have hrnB₁ := LinearMap.finrank_range_add_finrank_ker B₁.mulVecLin
    have hrkB₁ : Module.finrank ℝ (LinearMap.range B₁.mulVecLin) = Fintype.card (Face₀ P) - 1 :=
      rank_boundary₁ hP h0 o
    rw [hrkB₁, Module.finrank_pi] at hrnB₁; omega
  have hcomp_one :
      Module.finrank ℝ (LinearMap.range M_Sᵀ.mulVecLin) = Fintype.card S ↔
        H.componentCount = 1 := by omega
  rw [hrank_iff, hcomp_one, Graph.componentCount_eq_one_iff]
  change H.Connected ↔ (polytopeGraph hP).bondMatroid.Indep S
  rw [bondMatroid_polytopeGraph_indep_iff hP h0]
  exact ⟨fun h ↦ ⟨Sᶜ, (compl_compl S).symm, h⟩, fun ⟨T, hST, hT⟩ ↦ by
    have hTc : T = Sᶜ := by rw [hST, compl_compl]
    simpa [H, hTc] using hT⟩

/-- **Lemma**: A subset $S \subseteq \mathrm{Face}_1(P)$ of columns of
$\partial_1^\triangle = \partial_2^T$ is $\mathbb{R}$-linearly independent if and only if $S$
induces a complement of a spanning set on `polytopeGraph hP`. -/
theorem linearIndependent_cols_dualBoundary_iff
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) (S : Set (Face₁ P)) :
    LinearIndepOn ℝ
        (((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ)ᵀ).col S ↔
      ∃ T : Set (Face₁ P), S = Tᶜ ∧ ((polytopeGraph hP).restrict T).Connected :=
  (linearIndependent_cols_dualBoundary_iff_bondMatroid hP h0 o S).trans
    (bondMatroid_polytopeGraph_indep_iff hP h0 S)

/-- **Cographic–graphic matroid duality**: the polar edge equivalence `dualEdgeEquiv hP h0`
induces a matroid isomorphism from the bond matroid `(polytopeGraph hP).bondMatroid` of $P$'s
$1$-skeleton to the cycle matroid `(polytopeGraph hP_polar).cycleMatroid` of $P^\circ$'s
$1$-skeleton. -/
theorem cycleMatroid_polytopeGraph_polar
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) :
    (polytopeGraph hP).bondMatroid.mapEquiv (dualEdgeEquiv hP h0) =
      (polytopeGraph
        (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1).cycleMatroid := by
  classical
  let hpol := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  let _ := fintypeFace₀ hpol.1; let _ := fintypeFace₁ hpol.1
  let o : (polytopeGraph hP).Orientation := Graph.Orientation.ofEdgeEnds (polytopeGraph hP)
  let B₂T : Matrix (Face₂ P) (Face₁ P) ℝ :=
    ((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ)ᵀ
  let eV' : V(polytopeGraph hpol.1) ≃ Face₂ P :=
    ⟨fun v ↦ (dualFacetVertexEquiv hP h0).symm v.1, fun F ↦ ⟨dualFacetVertexEquiv hP h0 F, trivial⟩,
     fun v ↦ Subtype.ext ((dualFacetVertexEquiv hP h0).apply_symm_apply v.1),
     fun F ↦ (dualFacetVertexEquiv hP h0).symm_apply_apply F⟩
  let eEdge' : E(polytopeGraph hpol.1) ≃ Face₁ P :=
    ⟨fun e ↦ (dualEdgeEquiv hP h0).symm e.1, fun e ↦ ⟨dualEdgeEquiv hP h0 e, trivial⟩,
     fun e ↦ Subtype.ext ((dualEdgeEquiv hP h0).apply_symm_apply e.1),
     fun e ↦ (dualEdgeEquiv hP h0).symm_apply_apply e⟩
  have hsub := dualBoundary_submatrix_eq hP h0 o eV' eEdge' (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine Matroid.ext_indep ?_ fun 𝒯 _ ↦ ?_
  · ext e'; simp [Graph.bondMatroid_ground, Graph.cycleMatroid_ground]
  · rw [Matroid.mapEquiv_indep_iff, ← linearIndependent_cols_dualBoundary_iff_bondMatroid hP h0 o _]
    let S' : Set E(polytopeGraph hpol.1) := eEdge'.symm '' ((dualEdgeEquiv hP h0).symm '' 𝒯)
    have hS'_sub : Subtype.val '' S' = 𝒯 := by
      ext e'; simp only [S', Set.mem_image, eEdge', Equiv.coe_fn_symm_mk]
      constructor
      · rintro ⟨_, ⟨_, ⟨e'', he'', rfl⟩, rfl⟩, rfl⟩; simpa using he''
      · intro he'
        refine ⟨⟨e', trivial⟩, ⟨(dualEdgeEquiv hP h0).symm e', ⟨e', he', rfl⟩, ?_⟩, rfl⟩
        exact Subtype.ext ((dualEdgeEquiv hP h0).apply_symm_apply e')
    have hlin_polar :
        LinearIndepOn ℝ B₂T.col ((dualEdgeEquiv hP h0).symm '' 𝒯) ↔
          LinearIndepOn ℝ ((dualOrientation hP h0 o).incidenceMatrix ℝ).col S' := by
      let eqS : ((dualEdgeEquiv hP h0).symm '' 𝒯) ≃ S' :=
        ⟨fun e ↦ ⟨eEdge'.symm e.1, ⟨e.1, e.2, rfl⟩⟩,
         fun e' ↦ ⟨eEdge' e'.1, by
           obtain ⟨e, he, hEq⟩ := e'.2; rw [← hEq, eEdge'.apply_symm_apply]; exact he⟩,
         fun e ↦ Subtype.ext (eEdge'.apply_symm_apply e.1),
         fun e' ↦ Subtype.ext (eEdge'.symm_apply_apply e'.1)⟩
      rw [LinearIndepOn, LinearIndepOn]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := (linearIndependent_equiv eqS.symm
          (f := fun e : ((dualEdgeEquiv hP h0).symm '' 𝒯) ↦ B₂T.col e.1)).mpr h
        have hcomp : ((fun e' : S' ↦ ((dualOrientation hP h0 o).incidenceMatrix ℝ).col e'.1) :
            S' → V(polytopeGraph hpol.1) → ℝ) =
            (LinearEquiv.funCongrLeft ℝ ℝ eV').toLinearMap ∘
              ((fun e : ((dualEdgeEquiv hP h0).symm '' 𝒯) ↦ B₂T.col e.1) ∘ eqS.symm) := by
          ext e' v'
          change ((dualOrientation hP h0 o).incidenceMatrix ℝ) v' e'.1 =
            B₂T (eV' v') (eqS.symm e').1
          have hsub_at := congrFun (congrFun hsub (eV' v')) (eqS.symm e').1
          change B₂T (eV' v') (eqS.symm e').1 =
            ((dualOrientation hP h0 o).incidenceMatrix ℝ) (eV'.symm (eV' v'))
              (eEdge'.symm (eqS.symm e').1) at hsub_at
          have heq_e' : eEdge'.symm (eqS.symm e').1 = e'.1 := eEdge'.symm_apply_apply e'.1
          rw [eV'.symm_apply_apply v', heq_e'] at hsub_at; exact hsub_at.symm
        rw [hcomp]
        exact h1.map' (LinearEquiv.funCongrLeft ℝ ℝ eV').toLinearMap
          (LinearEquiv.ker (LinearEquiv.funCongrLeft ℝ ℝ eV'))
      · have h1 := (linearIndependent_equiv eqS
          (f := fun e' : S' ↦ ((dualOrientation hP h0 o).incidenceMatrix ℝ).col e'.1)).mpr h
        have hcomp : ((fun e : ((dualEdgeEquiv hP h0).symm '' 𝒯) ↦ B₂T.col e.1) :
            ((dualEdgeEquiv hP h0).symm '' 𝒯) → Face₂ P → ℝ) =
            (LinearEquiv.funCongrLeft ℝ ℝ eV'.symm).toLinearMap ∘
              ((fun e' : S' ↦ ((dualOrientation hP h0 o).incidenceMatrix ℝ).col e'.1) ∘ eqS) := by
          ext e F
          change B₂T F e.1 = ((dualOrientation hP h0 o).incidenceMatrix ℝ) (eV'.symm F) (eqS e).1
          exact congrFun (congrFun hsub F) e.1
        rw [hcomp]
        exact h1.map' (LinearEquiv.funCongrLeft ℝ ℝ eV'.symm).toLinearMap
          (LinearEquiv.ker (LinearEquiv.funCongrLeft ℝ ℝ eV'.symm))
    rw [hlin_polar, linearIndependent_cols_incidenceMatrix_iff
      (polytopeGraph hpol.1) (dualOrientation hP h0 o) S', hS'_sub]; simp

/-- A subset $\mathcal{T}$ of edges of $P^\circ$ forms a forest in `polytopeGraph hP_polar` if and
only if the dual edges in $P$ form the complement of a spanning connected edge set in
`polytopeGraph hP`. -/
theorem isForest_polar_iff_compl_spanning
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (𝒯 : Set (Face₁ (InnerProductSpace.oneSidedPolar P))) :
    ((polytopeGraph
        (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1).restrict 𝒯).IsForest ↔
      ∃ T : Set (Face₁ P),
        (dualEdgeEquiv hP h0).symm '' 𝒯 = Tᶜ ∧ ((polytopeGraph hP).restrict T).Connected := by
  have hmat := congrArg (fun M ↦ M.Indep 𝒯) (cycleMatroid_polytopeGraph_polar hP h0)
  simp only [Matroid.mapEquiv_indep_iff, Graph.cycleMatroid_indep_iff, polytopeGraph_edgeSet,
    Set.subset_univ, true_and] at hmat
  exact (iff_of_eq hmat).symm.trans (bondMatroid_polytopeGraph_indep_iff hP h0 _)

/-- For any $3$-polytope $P \subset \mathbb{R}^3$ containing the origin in its interior and any
$k \in \mathbb{N}$, the number of size-$k$ edge subsets forming a forest in the polar $1$-skeleton
equals the number of size-$k$ edge subsets $J$ of $P$ whose complement $J^c$ is spanning. -/
theorem ncard_polar_forest_of_card_eq_compl_spanning
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) (k : ℕ) :
    {𝒯 : Set (Face₁ (InnerProductSpace.oneSidedPolar P)) |
        𝒯.ncard = k ∧
          ((polytopeGraph
            (Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0).1).restrict 𝒯).IsForest
      }.ncard =
      {J : Set (Face₁ P) |
        J.ncard = k ∧ ((polytopeGraph hP).restrict Jᶜ).Connected}.ncard := by
  let e := (dualEdgeEquiv hP h0).symm
  rw [← Set.ncard_image_of_injective _ (Set.image_injective.mpr e.injective)]
  congr 1; ext J; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨𝒯, ⟨hk, hf⟩, hJ⟩ ↦ ?_,
    fun ⟨hk, hc⟩ ↦ ⟨e.symm '' J, ⟨?_, ?_⟩, e.image_symm_image J⟩⟩
  · obtain ⟨T, hT, hc⟩ := (isForest_polar_iff_compl_spanning hP h0 𝒯).mp hf
    exact ⟨hJ ▸ (Set.ncard_image_of_injective 𝒯 e.injective).trans hk,
      by rwa [← hJ, hT, compl_compl]⟩
  · exact (Set.ncard_image_of_injective J e.symm.injective).trans hk
  · exact (isForest_polar_iff_compl_spanning hP h0 _).mpr
      ⟨Jᶜ, by rw [e.image_symm_image, compl_compl], hc⟩

end CographicDuality

/-! ### 4. Flow-space bijection and regular tetrahedron witness -/

section FlowSpaceAndWitness

/-- **Unlabelled Lemma (lines 608–614)**: The linear map $\partial_1^\triangle = \partial_2^T :
\mathbb{R}^{f_1} \to \mathbb{R}^{f_2}$ maps the flow space $\ker(\partial_1)$ bijectively onto
the subspace spanned by the columns of $\partial_2^T$. -/
theorem dualBoundary_bijOn_flowSpace {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
    let B₁ : Matrix (Face₀ P) (Face₁ P) ℝ := (boundary₁ hP o).map Int.cast
    let B₂T : Matrix (Face₂ P) (Face₁ P) ℝ :=
      ((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ)ᵀ
    Set.BijOn B₂T.mulVecLin (LinearMap.ker B₁.mulVecLin) (LinearMap.range B₂T.mulVecLin) := by
  let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
  let B₁ : Matrix (Face₀ P) (Face₁ P) ℝ := (boundary₁ hP o).map Int.cast
  let B₂ : Matrix (Face₁ P) (Face₂ P) ℝ := (boundary₂ hP h0 o).map Int.cast
  let B₂T : Matrix (Face₂ P) (Face₁ P) ℝ := B₂ᵀ
  have hker_eq : LinearMap.ker B₁.mulVecLin = LinearMap.range B₂.mulVecLin :=
    ker_boundary₁_eq_range_boundary₂ hP h0 o
  let T : LinearMap.ker B₁.mulVecLin →ₗ[ℝ] LinearMap.range B₂T.mulVecLin :=
    ⟨⟨fun x ↦ ⟨B₂T.mulVecLin x.1, LinearMap.mem_range_self _ x.1⟩,
      fun x₁ x₂ ↦ Subtype.ext (map_add B₂T.mulVecLin x₁.1 x₂.1)⟩,
     fun c x ↦ Subtype.ext (map_smul B₂T.mulVecLin c x.1)⟩
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; rintro ⟨x, hx⟩ hx0
    have hxB2 : B₂T *ᵥ x = 0 := congrArg Subtype.val hx0
    rw [hker_eq] at hx; obtain ⟨y, rfl⟩ := hx
    have hdot : dotProduct (B₂ *ᵥ y) (B₂ *ᵥ y) = 0 := by
      calc dotProduct (B₂ *ᵥ y) (B₂ *ᵥ y)
          = dotProduct ((B₂ *ᵥ y) ᵥ* B₂) y := by
            rw [Matrix.dotProduct_mulVec]
        _ = dotProduct (B₂T *ᵥ (B₂ *ᵥ y)) y := by
            rw [← Matrix.mulVec_transpose]
        _ = dotProduct (B₂T *ᵥ B₂.mulVecLin y) y := rfl
        _ = dotProduct 0 y := by rw [hxB2]
        _ = 0 := zero_dotProduct y
    have hzero : B₂ *ᵥ y = 0 := by
      ext e
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun e' _ ↦ mul_self_nonneg _)).mp hdot e (Finset.mem_univ e))
    exact Subtype.ext hzero
  have hfin_eq : Module.finrank ℝ (LinearMap.ker B₁.mulVecLin) =
      Module.finrank ℝ (LinearMap.range B₂T.mulVecLin) := by
    have hrk : Module.finrank ℝ (LinearMap.range B₂T.mulVecLin) = Matrix.rank B₂T := rfl
    rw [finrank_ker_boundary₁ hP h0 o, hrk, rank_dualBoundary hP h0 o]
  have hrk_T := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.ker_eq_bot.mpr hT_inj, finrank_bot, add_zero, hfin_eq] at hrk_T
  have hT_surj : Function.Surjective T :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrk_T)
  refine ⟨fun x _ ↦ LinearMap.mem_range_self _ x,
    fun x₁ hx₁ x₂ hx₂ h ↦ congrArg (Subtype.val : LinearMap.ker B₁.mulVecLin → _)
      (hT_inj (Subtype.ext h : T ⟨x₁, hx₁⟩ = T ⟨x₂, hx₂⟩)),
    fun z hz ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, hEq⟩ := hT_surj ⟨z, hz⟩
  exact ⟨x, hx, congrArg Subtype.val hEq⟩

/-- Explicit linear isomorphism between the flow space $\ker(\partial_1)$ and the image of
$\partial_1^\triangle = \partial_2^T$. -/
noncomputable def flowSpaceEquivDualBoundaryRange {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    let _ := fintypeFace₁ hP
    let _ := fintypeFace₂ hP
    LinearMap.ker
        ((boundary₁ hP o).map Int.cast : Matrix (Face₀ P) (Face₁ P) ℝ).mulVecLin ≃ₗ[ℝ]
      LinearMap.range
        (((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ)ᵀ).mulVecLin :=
  let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
  LinearEquiv.ofBijective
    ⟨⟨fun x ↦ ⟨_, LinearMap.mem_range_self _ x.1⟩,
      fun x₁ x₂ ↦ Subtype.ext (map_add _ x₁.1 x₂.1)⟩,
     fun c x ↦ Subtype.ext (map_smul _ c x.1)⟩
    ⟨fun x₁ x₂ h ↦ Subtype.ext ((dualBoundary_bijOn_flowSpace hP h0 o).injOn
        x₁.2 x₂.2 (congrArg Subtype.val h)),
      fun z ↦ by
        obtain ⟨x, hx, hEq⟩ := (dualBoundary_bijOn_flowSpace hP h0 o).surjOn z.2
        exact ⟨⟨x, hx⟩, Subtype.ext hEq⟩⟩

/-- The image of $\partial_1^\triangle = \partial_2^T$ has codimension $1$ in $\mathbb{R}^{f_2}$. -/
theorem finrank_quotient_range_dualBoundary {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : Convex.IsPolytope P) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (o : (polytopeGraph hP).Orientation) :
    let _ := fintypeFace₁ hP
    let _ := fintypeFace₂ hP
    Module.finrank ℝ ((Face₂ P → ℝ) ⧸ LinearMap.range
      (((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ)ᵀ).mulVecLin) = 1 := by
  dsimp only
  let _ := fintypeFace₀ hP; let _ := fintypeFace₁ hP; let _ := fintypeFace₂ hP
  let B₂T : Matrix (Face₂ P) (Face₁ P) ℝ :=
    ((boundary₂ hP h0 o).map Int.cast : Matrix (Face₁ P) (Face₂ P) ℝ)ᵀ
  have hq : Module.finrank ℝ ((Face₂ P → ℝ) ⧸ LinearMap.range B₂T.mulVecLin) +
      Module.finrank ℝ (LinearMap.range B₂T.mulVecLin) = Fintype.card (Face₂ P) := by
    rw [← Module.finrank_pi ℝ (ι := Face₂ P)]
    exact Submodule.finrank_quotient_add_finrank (LinearMap.range B₂T.mulVecLin)
  have hrk : Module.finrank ℝ (LinearMap.range B₂T.mulVecLin) =
      Fintype.card (Face₁ P) + 1 - Fintype.card (Face₀ P) := rank_dualBoundary hP h0 o
  have heuler : Fintype.card (Face₂ P) + Fintype.card (Face₀ P) =
      Fintype.card (Face₁ P) + 2 := card_face₂_eq hP h0
  have hpos0 : 0 < Fintype.card (Face₀ P) := by
    obtain ⟨v₀, _⟩ := (connected_polytopeGraph hP h0).nonempty
    exact Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hrn : Fintype.card (Face₀ P) - 1 ≤ Fintype.card (Face₁ P) := by
    have hr := LinearMap.finrank_range_add_finrank_ker
      ((boundary₁ hP o).map Int.cast : Matrix (Face₀ P) (Face₁ P) ℝ).mulVecLin
    have hrk1 : Module.finrank ℝ (LinearMap.range
        ((boundary₁ hP o).map Int.cast : Matrix (Face₀ P) (Face₁ P) ℝ).mulVecLin) =
        Fintype.card (Face₀ P) - 1 := rank_boundary₁ hP h0 o
    rw [hrk1, Module.finrank_pi] at hr; omega
  have hf2 : Fintype.card (Face₂ P) =
      1 + (Fintype.card (Face₁ P) + 1 - Fintype.card (Face₀ P)) := by omega
  rw [hrk, hf2] at hq
  exact Nat.add_right_cancel hq

/-- The four vertices $(1,1,1)$, $(1,-1,-1)$, $(-1,1,-1)$, $(-1,-1,1)$ of the regular
tetrahedron in $\mathbb{R}^3$. -/
noncomputable def regularTetrahedronVertices : Finset (EuclideanSpace ℝ (Fin 3)) :=
  {!₂[(1 : ℝ), 1, 1], !₂[(1 : ℝ), -1, -1], !₂[(-1 : ℝ), 1, -1], !₂[(-1 : ℝ), -1, 1]}

/-- The regular tetrahedron $\mathrm{conv}\{(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)\}
\subset \mathbb{R}^3$. -/
noncomputable def regularTetrahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (regularTetrahedronVertices : Set (EuclideanSpace ℝ (Fin 3)))

/-- `regularTetrahedron` is a convex polytope. -/
theorem isPolytope_regularTetrahedron : Convex.IsPolytope regularTetrahedron :=
  ⟨regularTetrahedronVertices, rfl⟩

/-- The origin $(0,0,0)$ lies in the interior of `regularTetrahedron`. -/
theorem zero_mem_interior_regularTetrahedron :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior regularTetrahedron := by
  let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[(1 : ℝ), 1, 1]
  let v₁ : EuclideanSpace ℝ (Fin 3) := !₂[(1 : ℝ), -1, -1]
  let v₂ : EuclideanSpace ℝ (Fin 3) := !₂[(-1 : ℝ), 1, -1]
  let v₃ : EuclideanSpace ℝ (Fin 3) := !₂[(-1 : ℝ), -1, 1]
  have hv01 : v₀ ≠ v₁ := fun h ↦ by have h1 := congrArg (· 1) h; simp [v₀, v₁] at h1; norm_num at h1
  have hv02 : v₀ ≠ v₂ := fun h ↦ by have h0 := congrArg (· 0) h; simp [v₀, v₂] at h0; norm_num at h0
  have hv03 : v₀ ≠ v₃ := fun h ↦ by have h0 := congrArg (· 0) h; simp [v₀, v₃] at h0; norm_num at h0
  have hv12 : v₁ ≠ v₂ := fun h ↦ by have h0 := congrArg (· 0) h; simp [v₁, v₂] at h0; norm_num at h0
  have hv13 : v₁ ≠ v₃ := fun h ↦ by have h0 := congrArg (· 0) h; simp [v₁, v₃] at h0; norm_num at h0
  have hv23 : v₂ ≠ v₃ := fun h ↦ by have h1 := congrArg (· 1) h; simp [v₂, v₃] at h1; norm_num at h1
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 4) ⊆ regularTetrahedron := by
    intro x hx
    have hx_norm : ‖x‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hxi : ∀ i : Fin 3, |x i| < 1 / 4 := fun i ↦
      (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans_lt hx_norm
    rcases abs_lt.mp (hxi 0) with ⟨_, _⟩; rcases abs_lt.mp (hxi 1) with ⟨_, _⟩
    rcases abs_lt.mp (hxi 2) with ⟨_, _⟩
    let w₀ := (1 + x 0 + x 1 + x 2) / 4; let w₁ := (1 + x 0 - x 1 - x 2) / 4
    let w₂ := (1 - x 0 + x 1 - x 2) / 4; let w₃ := (1 - x 0 - x 1 + x 2) / 4
    let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦
      if z = v₀ then w₀ else if z = v₁ then w₁ else if z = v₂ then w₂ else w₃
    have hV_eq : regularTetrahedronVertices = insert v₀ (insert v₁ (insert v₂ {v₃})) := rfl
    have hnot0 : v₀ ∉ insert v₁ (insert v₂ ({v₃} : Finset (EuclideanSpace ℝ (Fin 3)))) := by
      simp [hv01, hv02, hv03]
    have hnot1 : v₁ ∉ insert v₂ ({v₃} : Finset (EuclideanSpace ℝ (Fin 3))) := by simp [hv12, hv13]
    have hnot2 : v₂ ∉ ({v₃} : Finset (EuclideanSpace ℝ (Fin 3))) := by simp [hv23]
    have hc_nn : ∀ z ∈ regularTetrahedronVertices, 0 ≤ c z := fun z hz ↦ by
      rw [hV_eq] at hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · dsimp [c, w₀]; simp; linarith
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · dsimp [c, w₁]; simp [hv01.symm]; linarith
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · dsimp [c, w₂]; simp [hv02.symm, hv12.symm]; linarith
          · rw [Finset.mem_singleton] at hz; subst hz
            dsimp [c, w₃]; simp [hv03.symm, hv13.symm, hv23.symm]; linarith
    have hc_sum : ∑ z ∈ regularTetrahedronVertices, c z = 1 := by
      rw [hV_eq, Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
        Finset.sum_singleton]
      simp only [c, ↓reduceIte, hv01.symm, hv02.symm, hv12.symm, hv03.symm, hv13.symm, hv23.symm]
      dsimp [w₀, w₁, w₂, w₃]; ring
    have hc_eq : ∑ z ∈ regularTetrahedronVertices, c z • z = x := by
      rw [hV_eq, Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
        Finset.sum_singleton]
      simp only [c, ↓reduceIte, hv01.symm, hv02.symm, hv12.symm, hv03.symm, hv13.symm, hv23.symm]
      ext i; fin_cases i <;> simp [v₀, v₁, v₂, v₃, w₀, w₁, w₂, w₃] <;> ring
    exact Finset.mem_convexHull'.mpr ⟨c, hc_nn, hc_sum, hc_eq⟩
  exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1 / 4, by norm_num, hball⟩)

/-- Concrete non-vacuity witness on `regularTetrahedron` verifying Euler's formula,
$\partial_1 \partial_2 = 0$, $\mathrm{rank}(\partial_2^T) = f_1 - f_0 + 1$, and the flow-space
bijection of Section 3. -/
theorem regularTetrahedron_triple_duality_witness :
    let hP := isPolytope_regularTetrahedron
    let h0 := zero_mem_interior_regularTetrahedron
    let o := Graph.Orientation.ofEdgeEnds (polytopeGraph hP)
    let _ := fintypeFace₀ hP
    let _ := fintypeFace₁ hP
    let _ := fintypeFace₂ hP
    let B₁ : Matrix (Face₀ regularTetrahedron) (Face₁ regularTetrahedron) ℝ :=
      (boundary₁ hP o).map Int.cast
    let B₂T : Matrix (Face₂ regularTetrahedron) (Face₁ regularTetrahedron) ℝ :=
      ((boundary₂ hP h0 o).map Int.cast :
        Matrix (Face₁ regularTetrahedron) (Face₂ regularTetrahedron) ℝ)ᵀ
    Fintype.card (Face₂ regularTetrahedron) + Fintype.card (Face₀ regularTetrahedron) =
        Fintype.card (Face₁ regularTetrahedron) + 2 ∧
      boundary₁ hP o * boundary₂ hP h0 o = 0 ∧
      Matrix.rank B₂T =
        Fintype.card (Face₁ regularTetrahedron) + 1 - Fintype.card (Face₀ regularTetrahedron) ∧
      Set.BijOn B₂T.mulVecLin (LinearMap.ker B₁.mulVecLin) (LinearMap.range B₂T.mulVecLin) := by
  let hP := isPolytope_regularTetrahedron
  let h0 := zero_mem_interior_regularTetrahedron
  let o := Graph.Orientation.ofEdgeEnds (polytopeGraph hP)
  exact ⟨card_face₂_eq hP h0, boundary₁_mul_boundary₂ hP h0 o,
    rank_dualBoundary hP h0 o, dualBoundary_bijOn_flowSpace hP h0 o⟩

end FlowSpaceAndWitness

end Papers.arxiv_2409_15227
