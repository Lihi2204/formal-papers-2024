/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Luiz Velho, "A simple and
   complete discrete exterior calculus on general polygonal meshes", arXiv:2401.15436,
   https://arxiv.org/abs/2401.15436, DOI: https://doi.org/10.1016/j.cagd.2021.102002. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15436.HodgeStar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete $L^2$-Hodge Inner Products, Error Norms, and Non-Associativity Witnesses

Discrete $L^2$-Hodge inner products $(\alpha^k, \beta^k) := \sum_{f \in M.F} (\alpha \wedge
\star\beta)(f)$ for $k = 0, 1, 2$, matrix forms, planar exactness, single-face agreement with
`awM1Pairing`, multi-face asymmetry and indefiniteness witnesses, Section 3.1.1 error norms, and
wedge non-associativity witnesses on `unitSquareMesh`, inside
`namespace Papers.arxiv_2401_15436`.

## Main declarations

* `hodgeInner0`, `hodgeInner1`, `hodgeInner2`: discrete $L^2$-Hodge inner products on $0$-, $1$-,
  and $2$-forms, with matrix factorizations (`hodgeInner0_eq_fvMat_faceArea`,
  `hodgeInner2_eq_fvMat_vertexWeight`, `hodgeInner1_eq_halfEdgeAvg`) and single-face agreement
  (`hodgeInner1_eq_awM1Pairing_of_all_boundary`, `hodgeInner1_simplePolygonMesh_eq_awM1Pairing`).
* `hodgeInner0_const`, `hodgeInner2_faceArea`, `hodgeInner1_discretize1_planarCovector`,
  `hodgeStar2_discretize2_planarAreaForm`: planar constant exactness identities.
* `hodgeInner1_twoRectMesh_ne_awM1Pairing`, `hodgeInner1_twoRectMesh_not_symm`,
  `skewedTwoQuadMesh`, `hodgeInner1_skewedTwoQuadMesh_neg`: multi-face discrepancy, asymmetry
  ($1/32 \neq 1/16$), and strict indefiniteness ($-1/2 < 0$) witnesses.
* `l2SqError0`, `l2SqError1`, `l2SqError2`, `linftyError`, `wedge00_wedge01_unitSquareMesh_ne`,
  `wedge00_wedge02_unitSquareMesh_ne`, `wedge01_wedge11_unitSquareMesh_ne`: discrete error
  functionals and wedge non-associativity counterexamples.

## Source correspondence

* Sections `subsec:HodgeInnerProduct`, `subsub:NumericalEvaluationWedge`, `subsec:CupProduct`, and
  `subsec:HodgeStar` of Ptáčková--Velho, *A Simple and Complete Discrete Exterior Calculus on
  General Polygonal Meshes*, `arXiv:2401.15436v1` (`paper26_CAGD_revision3.tex`).
  See `README.md#formalization-notes` for formalization notes.
-/

public section

noncomputable section

open Matrix
open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2401_15436

private def finsumFace (M : PolygonalMesh) : Cochain2 M →ₗ[ℝ] ℝ where
  toFun ω := ∑ᶠ f : M.F, ω f
  map_add' ω₁ ω₂ := by
    classical
    have := Fintype.ofFinite M.F
    simp only [Pi.add_apply, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' c ω := by
    classical
    have := Fintype.ofFinite M.F
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, finsum_eq_sum_of_fintype,
      ← Finset.mul_sum]

private def finsumFaceBilin (M : PolygonalMesh) {A B C : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (F : A →ₗ[ℝ] B →ₗ[ℝ] Cochain2 M) (G : C →ₗ[ℝ] B) : A →ₗ[ℝ] C →ₗ[ℝ] ℝ :=
  LinearMap.compl₂ (LinearMap.compr₂ F (finsumFace M)) G

section HodgeInnerProducts

variable (M : PolygonalMesh)

/-- Discrete $L^2$-Hodge inner product `(α, β) = ∑ f, (α ∧ ★β)(f)` on `0`-forms. -/
def hodgeInner0 : Cochain0 M →ₗ[ℝ] Cochain0 M →ₗ[ℝ] ℝ :=
  finsumFaceBilin M (wedge02 M) (hodgeStar0 M)
theorem hodgeInner0_def (α : Cochain0 M) :
    (hodgeInner0 M α : Cochain0 M → ℝ) = fun β ↦ ∑ᶠ f : M.F, wedge02 M α (hodgeStar0 M β) f :=
  (rfl)
@[simp] theorem hodgeInner0_apply (α β : Cochain0 M) :
    hodgeInner0 M α β = ∑ᶠ f : M.F, wedge02 M α (hodgeStar0 M β) f := (rfl)

/-- Discrete $L^2$-Hodge inner product `(α, β) = ∑ f, (α ∧ ★β)(f)` on `1`-forms. -/
def hodgeInner1 : Cochain1 M →ₗ[ℝ] Cochain1 M →ₗ[ℝ] ℝ :=
  finsumFaceBilin M (wedge11 M) (hodgeStar1 M)
theorem hodgeInner1_def (α : Cochain1 M) :
    (hodgeInner1 M α : Cochain1 M → ℝ) = fun β ↦ ∑ᶠ f : M.F, wedge11 M α (hodgeStar1 M β) f :=
  (rfl)
@[simp] theorem hodgeInner1_apply (α β : Cochain1 M) :
    hodgeInner1 M α β = ∑ᶠ f : M.F, wedge11 M α (hodgeStar1 M β) f := (rfl)

/-- Discrete $L^2$-Hodge inner product `(α, β) = ∑ f, (α ∧ ★β)(f)` on `2`-forms. -/
def hodgeInner2 : Cochain2 M →ₗ[ℝ] Cochain2 M →ₗ[ℝ] ℝ :=
  finsumFaceBilin M (wedge20 M) (hodgeStar2 M)
theorem hodgeInner2_def (α : Cochain2 M) :
    (hodgeInner2 M α : Cochain2 M → ℝ) = fun β ↦ ∑ᶠ f : M.F, wedge20 M α (hodgeStar2 M β) f :=
  (rfl)
@[simp] theorem hodgeInner2_apply (α β : Cochain2 M) :
    hodgeInner2 M α β = ∑ᶠ f : M.F, wedge20 M α (hodgeStar2 M β) f := (rfl)

/-- Matrix form `M₀ = fvᵀ W_F fv` of `hodgeInner0`. -/
theorem hodgeInner0_eq_fvMat_faceArea (α β : Cochain0 M) :
    hodgeInner0 M α β = ∑ᶠ f : M.F,
      M.faceArea f * (∑ᶠ u : M.V, fvMat M f u * α u) * (∑ᶠ v : M.V, fvMat M f v * β v) :=
  finsum_congr fun _ ↦ by rw [wedge02_eq_fvMat, hodgeStar0_eq_fvMat]; ring

/-- Symmetry of the `0`-form Hodge inner product. -/
theorem hodgeInner0_symm (α β : Cochain0 M) : hodgeInner0 M α β = hodgeInner0 M β α := by
  rw [hodgeInner0_eq_fvMat_faceArea, hodgeInner0_eq_fvMat_faceArea]
  exact finsum_congr fun _ ↦ by ring

/-- Positive semidefiniteness of `hodgeInner0`. -/
theorem hodgeInner0_self_nonneg (α : Cochain0 M) : 0 ≤ hodgeInner0 M α α := by
  classical
  have := Fintype.ofFinite M.F
  rw [hodgeInner0_eq_fvMat_faceArea, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun f _ ↦ by
    rw [mul_assoc, ← sq]; exact mul_nonneg (M.faceArea_nonneg f) (sq_nonneg _)

/-- Matrix form `M₂ = fv W_V fvᵀ` of `hodgeInner2`. -/
theorem hodgeInner2_eq_fvMat_vertexWeight (α β : Cochain2 M) :
    hodgeInner2 M α β = ∑ᶠ v : M.V, (M.vertexWeight v)⁻¹ *
      (∑ᶠ f : M.F, fvMat M f v * α f) * (∑ᶠ g : M.F, fvMat M g v * β g) := by
  classical
  have := Fintype.ofFinite M.F; have := Fintype.ofFinite M.V
  rw [hodgeInner2_apply]
  simp_rw [← wedge02_eq_wedge20, wedge02_eq_fvMat, hodgeStar2_apply, finsum_eq_sum_of_fintype]
  have hterm : ∀ f : M.F,
      (∑ v : M.V, fvMat M f v * ((M.vertexWeight v)⁻¹ * ∑ g : M.F, fvMat M g v * β g)) * α f =
        ∑ v : M.V, (M.vertexWeight v)⁻¹ * (fvMat M f v * α f) *
          (∑ g : M.F, fvMat M g v * β g) := fun _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ by
    simp_rw [mul_assoc (M.vertexWeight v)⁻¹ _ _, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Symmetry of the `2`-form Hodge inner product. -/
theorem hodgeInner2_symm (α β : Cochain2 M) : hodgeInner2 M α β = hodgeInner2 M β α := by
  rw [hodgeInner2_eq_fvMat_vertexWeight, hodgeInner2_eq_fvMat_vertexWeight]
  exact finsum_congr fun _ ↦ by ring

/-- Positive semidefiniteness of `hodgeInner2` under positive dual vertex weights. -/
theorem hodgeInner2_self_nonneg (hw : M.NonzeroVertexWeights) (α : Cochain2 M) :
    0 ≤ hodgeInner2 M α α := by
  classical
  have := Fintype.ofFinite M.V
  rw [hodgeInner2_eq_fvMat_vertexWeight, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun v _ ↦ by
    rw [mul_assoc, ← sq]; exact mul_nonneg (inv_nonneg.2 (hw.pos v).le) (sq_nonneg _)

/-- Halfedge averaging entry `Ã[p, q]`: `1` if `p = q` on a boundary edge, `1/2` if `p = q` on
an interior edge, `-1/2` if `halfDart q = rev (halfDart p)`, and `0` otherwise. -/
def halfEdgeAvg (p q : Σ f : M.F, Fin (M.surface.sides f)) : ℝ := by
  classical
  exact if p = q then
    if M.isBoundaryEdge (M.surface.graph.toGeomEdge (M.halfDart p.1 p.2)) then 1 else (2 : ℝ)⁻¹
  else if M.halfDart q.1 q.2 = M.surface.graph.rev (M.halfDart p.1 p.2) then -(2 : ℝ)⁻¹ else 0

@[simp] theorem halfEdgeAvg_self_of_isBoundaryEdge {p : Σ f : M.F, Fin (M.surface.sides f)}
    (hb : M.isBoundaryEdge (M.surface.graph.toGeomEdge (M.halfDart p.1 p.2))) :
    halfEdgeAvg M p p = 1 := by
  classical
  simp [halfEdgeAvg, hb]

@[simp] theorem halfEdgeAvg_self_of_not_isBoundaryEdge {p : Σ f : M.F, Fin (M.surface.sides f)}
    (hnb : ¬M.isBoundaryEdge (M.surface.graph.toGeomEdge (M.halfDart p.1 p.2))) :
    halfEdgeAvg M p p = (2 : ℝ)⁻¹ := by
  classical
  simp [halfEdgeAvg, hnb]

private lemma halfEdgeAvg_of_rev {p q : Σ f : M.F, Fin (M.surface.sides f)}
    (hrev : M.halfDart q.1 q.2 = M.surface.graph.rev (M.halfDart p.1 p.2)) :
    halfEdgeAvg M p q = -(2 : ℝ)⁻¹ := by
  classical
  have hne : p ≠ q := fun h ↦ M.surface.graph.rev_ne _ (h ▸ hrev).symm
  simp [halfEdgeAvg, hne, hrev]

private lemma halfDart_eq_rev_of_ne_toGeomEdge (hM : M.ConsistentOrient)
    {p q : Σ f : M.F, Fin (M.surface.sides f)} (hne : p ≠ q)
    (heq : M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) =
      M.surface.graph.toGeomEdge (M.halfDart q.1 q.2)) :
    M.halfDart q.1 q.2 = M.surface.graph.rev (M.halfDart p.1 p.2) := by
  have hcne : M.orientedCorner p.1 p.2 ≠ M.orientedCorner q.1 q.2 := by
    intro hc; rw [PolygonalMesh.orientedCorner_def, PolygonalMesh.orientedCorner_def] at hc
    rcases p with ⟨f, i⟩; rcases q with ⟨g, j⟩
    have hf : f = g := (Sigma.ext_iff.1 hc).1; subst hf
    rw [← PolygonalMesh.orientedCorner_def, ← PolygonalMesh.orientedCorner_def] at hc
    exact hne (Sigma.ext rfl (heq_of_eq (M.orientedCorner_injOn f hc)))
  have hgeom : ∀ r : Σ f : M.F, Fin (M.surface.sides f),
      M.surface.graph.toGeomEdge (M.surface.outgoing (M.orientedCorner r.1 r.2)) =
        M.surface.graph.toGeomEdge (M.halfDart r.1 r.2) := fun r ↦ by
    cases hb : M.orient r.1
    · rw [PolygonalMesh.halfDart_def, PolygonalMesh.orientedCorner_of_false M hb,
        M.surface.orientedSide_of_eq_false (c := ⟨r.1, r.2.rev⟩) hb,
        M.surface.graph.toGeomEdge_rev]
    · rw [PolygonalMesh.halfDart_def, PolygonalMesh.orientedCorner_of_true M hb,
        M.surface.orientedSide_of_eq_true (c := ⟨r.1, r.2⟩) hb]
  have hrev := (M.consistentOrient_iff).1 hM (M.orientedCorner p.1 p.2) (M.orientedCorner q.1 q.2)
    hcne (by rw [hgeom p, hgeom q, heq])
  rwa [← PolygonalMesh.halfDart_def, ← PolygonalMesh.halfDart_def] at hrev

theorem halfEdgeAvg_of_ne_of_consistentOrient (hM : M.ConsistentOrient)
    {p q : Σ f : M.F, Fin (M.surface.sides f)} (hne : p ≠ q)
    (heq : M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) =
      M.surface.graph.toGeomEdge (M.halfDart q.1 q.2)) :
    halfEdgeAvg M p q = -(2 : ℝ)⁻¹ :=
  halfEdgeAvg_of_rev M (halfDart_eq_rev_of_ne_toGeomEdge M hM hne heq)

theorem halfEdgeAvg_of_toGeomEdge_ne {p q : Σ f : M.F, Fin (M.surface.sides f)}
    (hne_edge : M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) ≠
      M.surface.graph.toGeomEdge (M.halfDart q.1 q.2)) :
    halfEdgeAvg M p q = 0 := by
  classical
  have hne : p ≠ q := fun h ↦ hne_edge (h ▸ rfl)
  have hrev : M.halfDart q.1 q.2 ≠ M.surface.graph.rev (M.halfDart p.1 p.2) := fun hr ↦
    hne_edge (by rw [hr, M.surface.graph.toGeomEdge_rev])
  simp [halfEdgeAvg, hne, hrev]

private lemma faceProlong_hodgeStar1_eq_sum (hM : M.ConsistentOrient) (hE : M.HasEdgeOrientation)
    (β : Cochain1 M) (f : M.F) (i : Fin (M.surface.sides f)) :
    faceProlong M f (hodgeStar1 M β) i = ∑ᶠ g : M.F,
      ∑ j : Fin (M.surface.sides g), halfEdgeAvg M ⟨f, i⟩ ⟨g, j⟩ * halfStar1 M g β j := by
  classical
  have := Fintype.ofFinite M.F
  have hSigma : (∑ᶠ g : M.F, ∑ j : Fin (M.surface.sides g),
      halfEdgeAvg M ⟨f, i⟩ ⟨g, j⟩ * halfStar1 M g β j) =
      ∑ q : Σ g : M.F, Fin (M.surface.sides g),
        halfEdgeAvg M ⟨f, i⟩ q * halfStar1 M q.1 β q.2 := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  rw [hSigma, faceProlong_apply, halfEval_def]
  set p : Σ g : M.F, Fin (M.surface.sides g) := ⟨f, i⟩
  set e : M.E := M.surface.graph.toGeomEdge (M.halfDart f i)
  let S : Finset (Σ g : M.F, Fin (M.surface.sides g)) :=
    Finset.univ.filter (fun r ↦ M.surface.graph.toGeomEdge (M.halfDart r.1 r.2) = e)
  have hpS : p ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hcardS : S.card = Nat.card {r : Σ g : M.F, Fin (M.surface.sides g) //
      M.surface.graph.toGeomEdge (M.halfDart r.1 r.2) = e} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun r _ hr ↦ by
    rw [halfEdgeAvg_of_toGeomEdge_ne M (fun heq ↦
      hr (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq.symm⟩)), zero_mul])]
  by_cases hb : M.isBoundaryEdge e
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1
      (hcardS.trans (M.card_halfIndex_toGeomEdge_of_isBoundaryEdge hb))
    have hpx : p = x := Finset.mem_singleton.1 (hx ▸ hpS)
    have hS : S = {p} := hpx ▸ hx
    rw [hodgeStar1_apply_of_isBoundaryEdge_unique M hb rfl β, ← mul_assoc, M.dartSign_mul_self,
      one_mul, hS, Finset.sum_singleton, halfEdgeAvg_self_of_isBoundaryEdge M hb, one_mul]
  · have hcard2 : S.card = 2 :=
      hcardS.trans (M.card_halfIndex_toGeomEdge_of_not_isBoundaryEdge hb)
    obtain ⟨q, hqS, hqp⟩ := Finset.exists_mem_ne (s := S) (by omega) p
    have hpq : p ≠ q := Ne.symm hqp
    have hqe : M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) = e := (Finset.mem_filter.1 hqS).2
    have hrev := halfDart_eq_rev_of_ne_toGeomEdge M hM hpq hqe.symm
    have hS : S = {p, q} := (Finset.eq_of_subset_of_card_le
      (fun r hr ↦ by rcases Finset.mem_insert.1 hr with rfl | hr
                     · exact hpS
                     · exact Finset.mem_singleton.1 hr ▸ hqS)
      (by rw [Finset.card_pair hpq, hcard2])).symm
    rw [hodgeStar1_apply_of_interior M hpq rfl hqe β, hrev, M.dartSign_rev hE, hS,
      Finset.sum_pair hpq, halfEdgeAvg_self_of_not_isBoundaryEdge M hb, halfEdgeAvg_of_rev M hrev]
    have hsq := M.dartSign_mul_self (M.halfDart f i)
    calc _ = (2 : ℝ)⁻¹ * (M.dartSign (M.halfDart f i) * M.dartSign (M.halfDart f i)) *
            (halfStar1 M f β i - halfStar1 M q.1 β q.2) := by ring
      _ = _ := by rw [hsq]; ring

/-- Prolonged halfedge matrix form `M₁ = R A W₁ Rᵀ` of `hodgeInner1` on consistently oriented,
edge-oriented meshes. -/
theorem hodgeInner1_eq_halfEdgeAvg (hM : M.ConsistentOrient) (hE : M.HasEdgeOrientation)
    (α β : Cochain1 M) :
    hodgeInner1 M α β = ∑ᶠ f : M.F, ∑ᶠ g : M.F,
      ∑ i : Fin (M.surface.sides f), ∑ j : Fin (M.surface.sides g),
        ((rMatrix (M.surface.sides f))ᵀ *ᵥ (halfEval M α f)) i *
          halfEdgeAvg M ⟨f, i⟩ ⟨g, j⟩ *
          (w1Matrix M g *ᵥ ((rMatrix (M.surface.sides g))ᵀ *ᵥ (halfEval M β g))) j := by
  classical
  have := Fintype.ofFinite M.F
  rw [hodgeInner1_apply, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [wedge11_apply_eq_dotProduct,
    ← dotProduct_transpose_mulVec (A := rMatrix (M.surface.sides f)), dotProduct_comm, dotProduct,
    finsum_eq_sum_of_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [faceProlong_hodgeStar1_eq_sum M hM hE β f i, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hα : faceProlong M f α = halfEval M α f := funext fun _ ↦ faceProlong_apply M f α _
  have hβ : halfStar1 M g β =
      w1Matrix M g *ᵥ ((rMatrix (M.surface.sides g))ᵀ *ᵥ halfEval M β g) := by
    rw [halfStar1_apply]; congr 2; exact funext fun _ ↦ faceProlong_apply M g β _
  rw [hα, hβ, mul_assoc]

/-- When every edge of `M` is a boundary edge, `hodgeInner1` agrees with `awM1Pairing`. -/
theorem hodgeInner1_eq_awM1Pairing_of_all_boundary (hb : ∀ e : M.E, M.isBoundaryEdge e)
    (α β : Cochain1 M) : hodgeInner1 M α β = awM1Pairing M α β := by
  rw [hodgeInner1_apply, awM1Pairing_apply]
  refine finsum_congr fun f ↦ ?_
  have hprolong : faceProlong M f (hodgeStar1 M β) = halfStar1 M f β := by
    ext i; rw [faceProlong_apply, halfEval_def,
      hodgeStar1_apply_of_isBoundaryEdge_unique M (hb _) rfl β, ← mul_assoc,
      M.dartSign_mul_self, one_mul]
  rw [wedge11_apply_eq_dotProduct, hprolong, dotProduct_faceProlong_halfStar1]

/-- Symmetry of `hodgeInner1` when all edges are boundary edges. -/
theorem hodgeInner1_symm_of_all_boundary (hb : ∀ e : M.E, M.isBoundaryEdge e)
    (α β : Cochain1 M) : hodgeInner1 M α β = hodgeInner1 M β α := by
  rw [hodgeInner1_eq_awM1Pairing_of_all_boundary M hb α β,
    hodgeInner1_eq_awM1Pairing_of_all_boundary M hb β α, awM1Pairing_symm]

/-- Positive semidefiniteness of `hodgeInner1` when all edges are boundary edges. -/
theorem hodgeInner1_self_nonneg_of_all_boundary (hb : ∀ e : M.E, M.isBoundaryEdge e)
    (α : Cochain1 M) : 0 ≤ hodgeInner1 M α α := by
  rw [hodgeInner1_eq_awM1Pairing_of_all_boundary M hb α α]; exact awM1Pairing_self_nonneg M α

/-- Exactness of `hodgeInner0` on constant `0`-forms: `(c₁, c₂) = c₁ c₂ ∑_f |f|`. -/
theorem hodgeInner0_const (c₁ c₂ : ℝ) :
    hodgeInner0 M (fun _ ↦ c₁) (fun _ ↦ c₂) = (c₁ * c₂) * ∑ᶠ f : M.F, M.faceArea f := by
  classical
  have := Fintype.ofFinite M.F
  rw [hodgeInner0_apply, hodgeStar0_const, wedge02_const_left, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Exactness of `hodgeInner2` on constant multiples of the area `2`-form `μ`. -/
theorem hodgeInner2_faceArea (hw : M.NonzeroVertexWeights) (c₁ c₂ : ℝ) :
    hodgeInner2 M (c₁ • M.faceArea) (c₂ • M.faceArea) =
      (c₁ * c₂) * ∑ᶠ f : M.F, M.faceArea f := by
  classical
  have := Fintype.ofFinite M.F
  have hs : hodgeStar2 M (c₂ • M.faceArea) = fun _ ↦ c₂ := by
    rw [map_smul, hodgeStar2_faceArea M hw]; ext; simp
  rw [hodgeInner2_apply]; simp_rw [hs, ← wedge02_eq_wedge20]
  rw [wedge02_const_left, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Planar constant `1`-form exactness: `(u^♭, v^♭) = (∑_f |f|) ⟪u, v⟫`. -/
theorem hodgeInner1_discretize1_planarCovector (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    hodgeInner1 M (discretize1 M (fun _ ↦ planarCovector u))
        (discretize1 M (fun _ ↦ planarCovector v)) =
      (∑ᶠ f : M.F, M.faceArea f) * ⟪u, v⟫ := by
  classical
  have := Fintype.ofFinite M.F
  rw [hodgeInner1_apply, hodgeStar1_discretize1_planarCovector M hE pos2 hpos harea v,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [wedge11_discretize1_planarCovector M hE pos2 hpos u (rot90 v) f,
    M.faceArea_planar pos2 hpos f, abs_of_pos (harea f),
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply, rot90_apply_zero, rot90_apply_one,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

/-- Planar constant `2`-form exactness: `★₂(dx ∧ dy) = 1`. -/
theorem hodgeStar2_discretize2_planarAreaForm
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (hw : M.NonzeroVertexWeights) :
    hodgeStar2 M (discretize2 M (fun _ ↦ planarAreaForm)) = fun _ ↦ 1 := by
  have heq : discretize2 M (fun _ ↦ planarAreaForm) = M.faceArea := by
    ext f; rw [discretize2_planarAreaForm M pos2 hpos f, M.faceArea_planar pos2 hpos f,
      abs_of_pos (harea f)]
  rw [heq, hodgeStar2_faceArea M hw]

/-- Squared $L^2$ approximation error `(ξ - Ξ)ᵀ M₀ (ξ - Ξ)` on `0`-forms. -/
def l2SqError0 (ξ Ξ : Cochain0 M) : ℝ := awM0Pairing M (ξ - Ξ) (ξ - Ξ)
theorem l2SqError0_def : l2SqError0 M = fun ξ Ξ ↦ awM0Pairing M (ξ - Ξ) (ξ - Ξ) := (rfl)
@[simp] theorem l2SqError0_apply (ξ Ξ : Cochain0 M) :
    l2SqError0 M ξ Ξ = awM0Pairing M (ξ - Ξ) (ξ - Ξ) := (rfl)
theorem l2SqError0_nonneg (hA : M.NonzeroFaceAreas) (ξ Ξ : Cochain0 M) :
    0 ≤ l2SqError0 M ξ Ξ := awM0Pairing_self_nonneg M hA (ξ - Ξ)
theorem l2SqError0_eq_zero_iff (hA : M.NonzeroFaceAreas) (ξ Ξ : Cochain0 M) :
    l2SqError0 M ξ Ξ = 0 ↔ ξ = Ξ := by
  rw [l2SqError0_apply, awM0Pairing_eq_zero_iff M hA, sub_eq_zero]

/-- Squared $L^2$ approximation error `(ξ - Ξ)ᵀ M₁ (ξ - Ξ)` on `1`-forms. -/
def l2SqError1 (ξ Ξ : Cochain1 M) : ℝ := awM1Pairing M (ξ - Ξ) (ξ - Ξ)
theorem l2SqError1_def : l2SqError1 M = fun ξ Ξ ↦ awM1Pairing M (ξ - Ξ) (ξ - Ξ) := (rfl)
@[simp] theorem l2SqError1_apply (ξ Ξ : Cochain1 M) :
    l2SqError1 M ξ Ξ = awM1Pairing M (ξ - Ξ) (ξ - Ξ) := (rfl)
theorem l2SqError1_nonneg (ξ Ξ : Cochain1 M) : 0 ≤ l2SqError1 M ξ Ξ :=
  awM1Pairing_self_nonneg M (ξ - Ξ)

/-- Squared $L^2$ approximation error `(ξ - Ξ)ᵀ M₂ (ξ - Ξ)` on `2`-forms. -/
def l2SqError2 (ξ Ξ : Cochain2 M) : ℝ := awM2Pairing M (ξ - Ξ) (ξ - Ξ)
theorem l2SqError2_def : l2SqError2 M = fun ξ Ξ ↦ awM2Pairing M (ξ - Ξ) (ξ - Ξ) := (rfl)
@[simp] theorem l2SqError2_apply (ξ Ξ : Cochain2 M) :
    l2SqError2 M ξ Ξ = awM2Pairing M (ξ - Ξ) (ξ - Ξ) := (rfl)
theorem l2SqError2_nonneg (ξ Ξ : Cochain2 M) : 0 ≤ l2SqError2 M ξ Ξ :=
  awM2Pairing_self_nonneg M (ξ - Ξ)
theorem l2SqError2_eq_zero_iff (hA : M.NonzeroFaceAreas) (ξ Ξ : Cochain2 M) :
    l2SqError2 M ξ Ξ = 0 ↔ ξ = Ξ := by
  rw [l2SqError2_apply, awM2Pairing_eq_zero_iff M hA, sub_eq_zero]

end HodgeInnerProducts

/-- On every single-polygon mesh `simplePolygonMesh p hp pos2`, `hodgeInner1` agrees with
`awM1Pairing`. -/
theorem hodgeInner1_simplePolygonMesh_eq_awM1Pairing (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (α β : Cochain1 (simplePolygonMesh p hp pos2)) :
    hodgeInner1 (simplePolygonMesh p hp pos2) α β =
      awM1Pairing (simplePolygonMesh p hp pos2) α β :=
  hodgeInner1_eq_awM1Pairing_of_all_boundary _ (fun e ↦ by
    obtain ⟨k, rfl⟩ := (finGeomEdgeEquiv p p (simplePolygonEnds p)).symm.surjective e
    exact isBoundaryEdge_simplePolygonMesh p hp pos2 k) α β

/-- Vanishing of `hodgeInner0` on the nonzero alternating `0`-form on `unitSquareMesh`. -/
theorem hodgeInner0_unitSquareMesh_alternating :
    hodgeInner0 unitSquareMesh ![(1 : ℝ), -1, 1, -1] ![(1 : ℝ), -1, 1, -1] = 0 := by
  simp [hodgeStar0_unitSquareMesh_alternating_eq_zero.2]

/-- Vanishing of `hodgeInner2` on the nonzero alternating `2`-form on `unitCubeMesh`. -/
theorem hodgeInner2_unitCubeMesh_alternating :
    hodgeInner2 unitCubeMesh ![(1 : ℝ), 1, -1, -1, 0, 0] ![(1 : ℝ), 1, -1, -1, 0, 0] = 0 := by
  rw [hodgeInner2_eq_fvMat_vertexWeight]
  have hfv : ∀ (f : Fin 6) (v : Fin 8), fvMat unitCubeMesh f v = ∑ i : Fin 4, Set.indicator
      {j : Fin 4 | (finSerreGraph 8 12 cubeEnds).src (cubeSides f j) = v}
      (fun _ ↦ (4 : ℝ)⁻¹) i := fun f v ↦ by
    change unitCubeMesh.faceVertexWeight f v = _
    rw [PolygonalMesh.faceVertexWeight_def]; simp only [unitCubeMesh_halfDart]; rfl
  have hzero : ∀ v : Fin 8,
      ∑ᶠ f : unitCubeMesh.F, fvMat unitCubeMesh f v * ![(1 : ℝ), 1, -1, -1, 0, 0] f = 0 := by
    intro v; rw [finsum_eq_sum_of_fintype, Fin.sum_univ_six]
    simp only [hfv, Fin.sum_univ_four, Set.indicator_apply, Set.mem_ofPred_eq, cubeSides_def,
      cubeEnds_def]
    fin_cases v <;> simp [Fin.ext_iff]
  simp_rw [hzero, mul_zero, finsum_zero]

/-- 2D vertex coordinates of a convex skewed two-quad planar mesh sharing edge `1`. -/
def skewedTwoQuadPos2 : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[2, -5], !₂[2, -4]]
theorem skewedTwoQuadPos2_def : skewedTwoQuadPos2 =
    ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[2, -5], !₂[2, -4]] := (rfl)

/-- Convex skewed two-quad planar mesh whose two faces are unit-area parallelograms sharing
interior edge `1`. -/
abbrev skewedTwoQuadMesh : PolygonalMesh :=
  mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected twoRectHasSurfaceLink
    (fun v ↦ planarLift (skewedTwoQuadPos2 v))

private abbrev mkTwoRectMesh (pos2 : Fin 6 → EuclideanSpace ℝ (Fin 2)) : PolygonalMesh :=
  mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected twoRectHasSurfaceLink
    (fun v ↦ planarLift (pos2 v))

private lemma finRotate4_eq : ∀ i : Fin 4, finRotate 4 i = (![1, 2, 3, 0] : Fin 4 → Fin 4) i := by
  decide
private lemma finRotate4_symm_eq :
    ∀ i : Fin 4, (finRotate 4).symm i = (![3, 0, 1, 2] : Fin 4 → Fin 4) i := by decide
private lemma finRotate4_sq_eq :
    ∀ i : Fin 4, (finRotate 4 ^ 2) i = (![2, 3, 0, 1] : Fin 4 → Fin 4) i := by decide

private lemma mkTwoRectMesh_halfDart (pos2 : Fin 6 → EuclideanSpace ℝ (Fin 2))
    (f : Fin 2) (i : Fin 4) : (mkTwoRectMesh pos2).halfDart f i = twoRectSides f i := by
  rw [PolygonalMesh.halfDart_of_true _ rfl, TauCeti.PolygonalComplex.outgoing_def]

private lemma mkTwoRectMesh_dartSign (pos2 : Fin 6 → EuclideanSpace ℝ (Fin 2))
    (d : Fin 7 × Bool) : (mkTwoRectMesh pos2).dartSign d = if d.2 then 1 else -1 := by
  rcases d with ⟨k, _ | _⟩
  · exact PolygonalMesh.dartSign_of_notMem _ (fun h : false = true ↦ Bool.noConfusion h)
  · exact PolygonalMesh.dartSign_of_mem _ (rfl : (k, true) ∈ finEdgeOrient 7)

private lemma mkTwoRectMesh_toGeomEdge_eq_symm_iff (pos2 : Fin 6 → EuclideanSpace ℝ (Fin 2))
    (d : Fin 7 × Bool) (k : Fin 7) :
    (mkTwoRectMesh pos2).surface.graph.toGeomEdge d =
        (finGeomEdgeEquiv 6 7 twoRectEnds).symm k ↔ d.1 = k :=
  (Equiv.eq_symm_apply _).trans (Iff.of_eq (congrArg (· = k)
    (finGeomEdgeEquiv_toGeomEdge twoRectEnds d)))

private lemma mkTwoRectMesh_halfEval (pos2 : Fin 6 → EuclideanSpace ℝ (Fin 2))
    (γ : Cochain1 (mkTwoRectMesh pos2)) :
    let g := fun k : Fin 7 ↦ γ ((finGeomEdgeEquiv 6 7 twoRectEnds).symm k)
    (∀ i : Fin 4, halfEval (mkTwoRectMesh pos2) γ 0 i = ![g 0, g 1, g 2, g 3] i) ∧
    (∀ i : Fin 4, halfEval (mkTwoRectMesh pos2) γ 1 i = ![g 4, g 5, g 6, -g 1] i) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    · rw [halfEval_def, mkTwoRectMesh_halfDart, mkTwoRectMesh_dartSign,
        (mkTwoRectMesh_toGeomEdge_eq_symm_iff pos2 _ _).2 rfl]
      fin_cases i <;> simp [twoRectSides_def]

private lemma mkTwoRectMesh_halfStar1_eq (pos2 : Fin 6 → EuclideanSpace ℝ (Fin 2))
    (b : Fin 7 → ℝ) (f : Fin 2) (i : Fin 4) :
    let ef := ![![pos2 1 - pos2 0, pos2 2 - pos2 1, pos2 3 - pos2 2, pos2 0 - pos2 3],
      ![pos2 4 - pos2 1, pos2 5 - pos2 4, pos2 2 - pos2 5, pos2 1 - pos2 2]] f
    let gf := ![![b 0, b 1, b 2, b 3], ![b 4, b 5, b 6, -b 1]] f
    halfStar1 (mkTwoRectMesh pos2) f (b ∘ finGeomEdgeEquiv 6 7 twoRectEnds) i =
      (4 * (mkTwoRectMesh pos2).faceArea f)⁻¹ *
        ((⟪ef i, ef (finRotate 4 i)⟫ - ⟪ef i, ef ((finRotate 4).symm i)⟫) *
            (gf i - gf ((finRotate 4 ^ 2) i)) +
          (⟪ef i, ef i⟫ - ⟪ef i, ef ((finRotate 4 ^ 2) i)⟫) *
            (gf ((finRotate 4).symm i) - gf (finRotate 4 i))) := by
  have hv : ∀ (g : Fin 2) (j : Fin 4), (mkTwoRectMesh pos2).halfDartVec g j =
      planarLift (![![pos2 1 - pos2 0, pos2 2 - pos2 1, pos2 3 - pos2 2, pos2 0 - pos2 3],
        ![pos2 4 - pos2 1, pos2 5 - pos2 4, pos2 2 - pos2 5, pos2 1 - pos2 2]] g j) :=
    fun g j ↦ by
      rw [PolygonalMesh.halfDartVec_def, PolygonalMesh.halfDartTgt_def,
        PolygonalMesh.halfDartSrc_def, mkTwoRectMesh_halfDart]
      change planarLift (pos2 _) - planarLift (pos2 _) = _
      rw [← planarLift_sub]
      fin_cases g <;> fin_cases j <;> simp [twoRectSides_def, twoRectEnds_def]
  have hev := mkTwoRectMesh_halfEval pos2 (b ∘ finGeomEdgeEquiv 6 7 twoRectEnds)
  rw [halfStar1_apply_of_sides_eq_four_at (mkTwoRectMesh pos2) _ f rfl i]
  fin_cases f
  · simp only [Fin.zero_eta, hv, hev.1, inner_planarLift, Function.comp_apply,
      Equiv.apply_symm_apply]; rfl
  · simp only [Fin.mk_one, hv, hev.2, inner_planarLift, Function.comp_apply,
      Equiv.apply_symm_apply]; rfl

private lemma mkTwoRectMesh_hodgeStar1_at (pos2 : Fin 6 → EuclideanSpace ℝ (Fin 2))
    (β : Cochain1 (mkTwoRectMesh pos2)) (k : Fin 7) :
    hodgeStar1 (mkTwoRectMesh pos2) β ((finGeomEdgeEquiv 6 7 twoRectEnds).symm k) =
      (![halfStar1 (mkTwoRectMesh pos2) 0 β 0,
        (2 : ℝ)⁻¹ * (halfStar1 (mkTwoRectMesh pos2) 0 β 1 -
          halfStar1 (mkTwoRectMesh pos2) 1 β 3),
        halfStar1 (mkTwoRectMesh pos2) 0 β 2, halfStar1 (mkTwoRectMesh pos2) 0 β 3,
        halfStar1 (mkTwoRectMesh pos2) 1 β 0, halfStar1 (mkTwoRectMesh pos2) 1 β 1,
        halfStar1 (mkTwoRectMesh pos2) 1 β 2] : Fin 7 → ℝ) k := by
  have heO : (mkTwoRectMesh pos2).HasEdgeOrientation :=
    (PolygonalMesh.hasEdgeOrientation_iff _).2
      ((TauCeti.SerreGraph.isOrientation_iff _ _).1 (finEdgeOrient_isOrientation 6 7 twoRectEnds))
  have hbnd : ∀ f i k', twoRectSides f i = (k', true) → k' ≠ 1 →
      hodgeStar1 (mkTwoRectMesh pos2) β ((finGeomEdgeEquiv 6 7 twoRectEnds).symm k') =
        halfStar1 (mkTwoRectMesh pos2) f β i := fun f i k' hs hk' ↦ by
    let ek := (finGeomEdgeEquiv 6 7 twoRectEnds).symm k'
    have hb : (mkTwoRectMesh pos2).isBoundaryEdge ek := by
      have hiff : (mkTwoRectMesh pos2).isBoundaryEdge ek ↔ (twoRectMesh 0).isBoundaryEdge ek := by
        rw [PolygonalMesh.isBoundaryEdge_iff, PolygonalMesh.isBoundaryEdge_iff,
          ((mkTwoRectMesh pos2).eq_edgeDart_of_mem heO (rfl : (k', true) ∈ finEdgeOrient 7)
            ((mkTwoRectMesh_toGeomEdge_eq_symm_iff pos2 (k', true) k').2 rfl)).symm,
          twoRectMesh_edgeDart_symm 0 k']
      exact hiff.2 ((isBoundaryEdge_twoRectMesh_iff 0 k').2 hk')
    rw [hodgeStar1_apply_of_isBoundaryEdge_unique _ hb
      (by rw [mkTwoRectMesh_halfDart, hs, mkTwoRectMesh_toGeomEdge_eq_symm_iff]) β,
      mkTwoRectMesh_halfDart, hs, mkTwoRectMesh_dartSign]; simp
  fin_cases k
  · exact hbnd 0 0 0 (by simp [twoRectSides_def]) (by decide)
  · change hodgeStar1 (mkTwoRectMesh pos2) β ((finGeomEdgeEquiv 6 7 twoRectEnds).symm 1) =
      (2 : ℝ)⁻¹ * (halfStar1 (mkTwoRectMesh pos2) 0 β 1 - halfStar1 (mkTwoRectMesh pos2) 1 β 3)
    have he0 : (mkTwoRectMesh pos2).surface.graph.toGeomEdge
        ((mkTwoRectMesh pos2).halfDart 0 1) = (finGeomEdgeEquiv 6 7 twoRectEnds).symm 1 := by
      rw [mkTwoRectMesh_halfDart, mkTwoRectMesh_toGeomEdge_eq_symm_iff]; simp [twoRectSides_def]
    have he1 : (mkTwoRectMesh pos2).surface.graph.toGeomEdge
        ((mkTwoRectMesh pos2).halfDart 1 3) = (finGeomEdgeEquiv 6 7 twoRectEnds).symm 1 := by
      rw [mkTwoRectMesh_halfDart, mkTwoRectMesh_toGeomEdge_eq_symm_iff]; simp [twoRectSides_def]
    rw [hodgeStar1_apply_of_interior _ (by simp : (⟨0, 1⟩ : Σ f : (mkTwoRectMesh pos2).F,
        Fin ((mkTwoRectMesh pos2).surface.sides f)) ≠ ⟨1, 3⟩) he0 he1 β,
      mkTwoRectMesh_halfDart, mkTwoRectMesh_halfDart, mkTwoRectMesh_dartSign,
      mkTwoRectMesh_dartSign]
    simp [twoRectSides_def]; ring
  · exact hbnd 0 2 2 (by simp [twoRectSides_def]) (by decide)
  · exact hbnd 0 3 3 (by simp [twoRectSides_def]) (by decide)
  · exact hbnd 1 0 4 (by simp [twoRectSides_def]) (by decide)
  · exact hbnd 1 1 5 (by simp [twoRectSides_def]) (by decide)
  · exact hbnd 1 2 6 (by simp [twoRectSides_def]) (by decide)

private lemma mkTwoRectMesh_wedge11 (pos2 : Fin 6 → EuclideanSpace ℝ (Fin 2))
    (α β : Cochain1 (mkTwoRectMesh pos2)) (f : Fin 2) :
    let a := fun k : Fin 7 ↦ α ((finGeomEdgeEquiv 6 7 twoRectEnds).symm k)
    let b := fun k : Fin 7 ↦ β ((finGeomEdgeEquiv 6 7 twoRectEnds).symm k)
    wedge11 (mkTwoRectMesh pos2) α β f =
      ![(4 : ℝ)⁻¹ * ((a 0 - a 2) * (b 1 - b 3) - (a 1 - a 3) * (b 0 - b 2)),
        (4 : ℝ)⁻¹ * ((a 4 - a 6) * (b 5 + b 1) - (a 5 + a 1) * (b 4 - b 6))] f := by
  rw [wedge11_apply_of_sides_eq_four _ α β f rfl]
  have ha := mkTwoRectMesh_halfEval pos2 α; have hb := mkTwoRectMesh_halfEval pos2 β
  fin_cases f <;> simp [ha.1, ha.2, hb.1, hb.2]

private lemma twoRectMesh_two_halfStar1 (b : Fin 7 → ℝ) :
    (∀ i : Fin 4, halfStar1 (mkTwoRectMesh (twoRectPos2 2)) 0
        (b ∘ finGeomEdgeEquiv 6 7 twoRectEnds) i =
      ![(2 : ℝ)⁻¹ * (b 3 - b 1), (2 : ℝ)⁻¹ * (b 0 - b 2),
        (2 : ℝ)⁻¹ * (b 1 - b 3), (2 : ℝ)⁻¹ * (b 2 - b 0)] i) ∧
    (∀ i : Fin 4, halfStar1 (mkTwoRectMesh (twoRectPos2 2)) 1
        (b ∘ finGeomEdgeEquiv 6 7 twoRectEnds) i =
      ![-(b 1 + b 5), (4 : ℝ)⁻¹ * (b 4 - b 6), b 1 + b 5, -(4 : ℝ)⁻¹ * (b 4 - b 6)] i) := by
  have hA0 : (mkTwoRectMesh (twoRectPos2 2)).faceArea 0 = 1 := faceArea_twoRectMesh_zero 2
  have hA1 : (mkTwoRectMesh (twoRectPos2 2)).faceArea 1 = 2 := by simp [faceArea_twoRectMesh_one]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
    · rw [mkTwoRectMesh_halfStar1_eq]; simp only [finRotate4_eq, finRotate4_symm_eq,
        finRotate4_sq_eq, hA0, hA1]
      simp_rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, starRingEnd_apply,
        star_trivial]
      simp [twoRectPos2_def]; ring

private lemma twoRectMesh_two_hodgeInner1_basis (a b : Fin 7 → ℝ) :
    hodgeInner1 (twoRectMesh 2) (a ∘ finGeomEdgeEquiv 6 7 twoRectEnds)
        (b ∘ finGeomEdgeEquiv 6 7 twoRectEnds) =
      (4 : ℝ)⁻¹ * ((a 0 - a 2) * (((4 : ℝ)⁻¹ * (b 0 - b 2) + (8 : ℝ)⁻¹ * (b 4 - b 6)) -
          (2 : ℝ)⁻¹ * (b 2 - b 0)) -
        (a 1 - a 3) * ((2 : ℝ)⁻¹ * (b 3 - b 1) - (2 : ℝ)⁻¹ * (b 1 - b 3))) +
      (4 : ℝ)⁻¹ * ((a 4 - a 6) * ((4 : ℝ)⁻¹ * (b 4 - b 6) +
          ((4 : ℝ)⁻¹ * (b 0 - b 2) + (8 : ℝ)⁻¹ * (b 4 - b 6))) -
        (a 5 + a 1) * (-(b 1 + b 5) - (b 1 + b 5))) := by
  change hodgeInner1 (mkTwoRectMesh (twoRectPos2 2)) _ _ = _
  rw [hodgeInner1_apply, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  have hhs := twoRectMesh_two_halfStar1 b
  simp_rw [mkTwoRectMesh_wedge11, mkTwoRectMesh_hodgeStar1_at]; simp [hhs.1, hhs.2]; ring

/-- Multi-face discrepancy between `hodgeInner1` and `awM1Pairing` on `twoRectMesh 2`. -/
theorem hodgeInner1_twoRectMesh_ne_awM1Pairing :
    let α : Cochain1 (twoRectMesh 2) :=
      ![(1 : ℝ), 0, 0, 0, 0, 0, 0] ∘ finGeomEdgeEquiv 6 7 twoRectEnds
    hodgeInner1 (twoRectMesh 2) α α ≠ awM1Pairing (twoRectMesh 2) α α := by
  intro α heq
  have hL : hodgeInner1 (twoRectMesh 2) α α = 3 / 16 := by
    rw [twoRectMesh_two_hodgeInner1_basis]; norm_num
  have hR : awM1Pairing (twoRectMesh 2) α α = 1 / 4 := by
    change awM1Pairing (mkTwoRectMesh (twoRectPos2 2)) α α = 1 / 4
    rw [awM1Pairing_apply, finsum_eq_sum_of_fintype, Fin.sum_univ_two,
      ← dotProduct_faceProlong_halfStar1 (mkTwoRectMesh (twoRectPos2 2)) α α 0,
      ← dotProduct_faceProlong_halfStar1 (mkTwoRectMesh (twoRectPos2 2)) α α 1,
      dotProduct, dotProduct]
    have hev := mkTwoRectMesh_halfEval (twoRectPos2 2) α
    have hhs := twoRectMesh_two_halfStar1 ![(1 : ℝ), 0, 0, 0, 0, 0, 0]
    simp_rw [faceProlong_apply (mkTwoRectMesh (twoRectPos2 2))]
    simp [Fin.sum_univ_four, rMatrix_four_mulVec_apply, hev.1, hev.2, hhs.1, hhs.2, α]; norm_num
  rw [hL, hR] at heq; norm_num at heq

/-- Asymmetry of `hodgeInner1` on `twoRectMesh 2`: `(e₀, e₄) = 1/32` while `(e₄, e₀) = 1/16`. -/
theorem hodgeInner1_twoRectMesh_not_symm :
    let e₀ : Cochain1 (twoRectMesh 2) :=
      ![(1 : ℝ), 0, 0, 0, 0, 0, 0] ∘ finGeomEdgeEquiv 6 7 twoRectEnds
    let e₄ : Cochain1 (twoRectMesh 2) :=
      ![(0 : ℝ), 0, 0, 0, 1, 0, 0] ∘ finGeomEdgeEquiv 6 7 twoRectEnds
    hodgeInner1 (twoRectMesh 2) e₀ e₄ = 1 / 32 ∧
      hodgeInner1 (twoRectMesh 2) e₄ e₀ = 1 / 16 ∧
      hodgeInner1 (twoRectMesh 2) e₀ e₄ ≠ hodgeInner1 (twoRectMesh 2) e₄ e₀ := by
  intro e₀ e₄
  have h04 : hodgeInner1 (twoRectMesh 2) e₀ e₄ = 1 / 32 := by
    rw [twoRectMesh_two_hodgeInner1_basis]; norm_num
  have h40 : hodgeInner1 (twoRectMesh 2) e₄ e₀ = 1 / 16 := by
    rw [twoRectMesh_two_hodgeInner1_basis]; norm_num
  exact ⟨h04, h40, by rw [h04, h40]; norm_num⟩

/-- Both faces of `skewedTwoQuadMesh` have positive signed area `1` and hence `faceArea = 1`. -/
@[simp] theorem faceArea_skewedTwoQuadMesh (f : skewedTwoQuadMesh.F) :
    skewedTwoQuadMesh.faceArea f = 1 := by
  change (mkTwoRectMesh skewedTwoQuadPos2).faceArea f = 1
  refine ((mkTwoRectMesh skewedTwoQuadPos2).faceArea_planar skewedTwoQuadPos2 rfl f).trans ?_
  have hpoly : (mkTwoRectMesh skewedTwoQuadPos2).facePolygon2D skewedTwoQuadPos2 f =
      ⟨fun i : Fin 4 ↦ skewedTwoQuadPos2 ((mkTwoRectMesh skewedTwoQuadPos2).halfDartSrc f i)⟩ :=
    congrArg Polygon.mk (funext fun i ↦ PolygonalMesh.facePolygon2D_apply _ _ _ _)
  rw [hpoly, Polygon.signedArea_four_eq_diag]
  simp_rw [PolygonalMesh.halfDartSrc_def, mkTwoRectMesh_halfDart]
  fin_cases f <;>
    simp [twoRectSides_def, twoRectEnds_def, skewedTwoQuadPos2_def,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  all_goals norm_num

/-- Exact negative value `(α, α) = -1/2` of `hodgeInner1` on `skewedTwoQuadMesh`, proving strict
indefiniteness of the discrete $L^2$-Hodge inner product on `1`-forms. -/
theorem hodgeInner1_skewedTwoQuadMesh_neg :
    let α : Cochain1 skewedTwoQuadMesh :=
      ![(-1 : ℝ), -1, 1, -1, 6, -1, -6] ∘ finGeomEdgeEquiv 6 7 twoRectEnds
    hodgeInner1 skewedTwoQuadMesh α α = -1 / 2 ∧
      hodgeInner1 skewedTwoQuadMesh α α < 0 := by
  intro α
  have hval : hodgeInner1 skewedTwoQuadMesh α α = -1 / 2 := by
    change hodgeInner1 (mkTwoRectMesh skewedTwoQuadPos2) α α = -1 / 2
    rw [hodgeInner1_apply, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    have hA : ∀ f : Fin 2, (mkTwoRectMesh skewedTwoQuadPos2).faceArea f = 1 :=
      faceArea_skewedTwoQuadMesh
    have hs : ∀ (f : Fin 2) (i : Fin 4),
        halfStar1 (mkTwoRectMesh skewedTwoQuadPos2) f α i =
          ![![(0 : ℝ), -1, 0, 1], ![-4, 1, 4, -1]] f i := by
      intro f i; dsimp only [α]; rw [mkTwoRectMesh_halfStar1_eq]
      fin_cases f <;> fin_cases i <;>
        (simp only [finRotate4_eq, finRotate4_symm_eq, finRotate4_sq_eq, hA]
         simp_rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, starRingEnd_apply,
           star_trivial]
         simp [skewedTwoQuadPos2_def])
      all_goals norm_num
    simp_rw [mkTwoRectMesh_wedge11, mkTwoRectMesh_hodgeStar1_at, hs, α,
      Function.comp_apply, Equiv.apply_symm_apply]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Discrete $L^\infty$ approximation error `⨆ c, |ξ c - Ξ c|` over a cell type `ι`. -/
def linftyError {ι : Type*} (ξ Ξ : ι → ℝ) : ℝ := ⨆ c : ι, |ξ c - Ξ c|
theorem linftyError_def {ι : Type*} :
    (linftyError : (ι → ℝ) → (ι → ℝ) → ℝ) = fun ξ Ξ ↦ ⨆ c : ι, |ξ c - Ξ c| := (rfl)
theorem linftyError_apply {ι : Type*} (ξ Ξ : ι → ℝ) :
    linftyError ξ Ξ = ⨆ c : ι, |ξ c - Ξ c| := (rfl)
theorem abs_sub_le_linftyError {ι : Type*} [Finite ι] (ξ Ξ : ι → ℝ) (c : ι) :
    |ξ c - Ξ c| ≤ linftyError ξ Ξ :=
  le_ciSup (f := fun d ↦ |ξ d - Ξ d|) (Set.finite_range _).bddAbove c

private lemma linftyError_empty {ι : Type*} [IsEmpty ι] (ξ Ξ : ι → ℝ) :
    linftyError ξ Ξ = 0 := by rw [linftyError_apply, iSup_of_empty', Real.sSup_empty]
theorem linftyError_nonneg {ι : Type*} [Finite ι] (ξ Ξ : ι → ℝ) : 0 ≤ linftyError ξ Ξ := by
  by_cases hne : Nonempty ι
  · obtain ⟨c⟩ := hne; exact (abs_nonneg _).trans (abs_sub_le_linftyError ξ Ξ c)
  · have := not_nonempty_iff.1 hne; rw [linftyError_empty]
@[simp] theorem linftyError_self {ι : Type*} (ξ : ι → ℝ) : linftyError ξ ξ = 0 := by
  by_cases hne : Nonempty ι
  · rw [linftyError_apply]; simp only [sub_self, abs_zero, ciSup_const]
  · have := not_nonempty_iff.1 hne; exact linftyError_empty ξ ξ
theorem linftyError_symm {ι : Type*} (ξ Ξ : ι → ℝ) :
    linftyError ξ Ξ = linftyError Ξ ξ := by simp only [linftyError_apply, abs_sub_comm]
theorem linftyError_eq_zero_iff {ι : Type*} [Finite ι] (ξ Ξ : ι → ℝ) :
    linftyError ξ Ξ = 0 ↔ ξ = Ξ :=
  ⟨fun h ↦ funext fun c ↦ sub_eq_zero.1 (abs_nonpos_iff.1 (h ▸ abs_sub_le_linftyError ξ Ξ c)),
   fun h ↦ by subst h; exact linftyError_self ξ⟩
theorem linftyError_triangle {ι : Type*} [Finite ι] (ξ η ζ : ι → ℝ) :
    linftyError ξ ζ ≤ linftyError ξ η + linftyError η ζ := by
  by_cases hne : Nonempty ι
  · exact ciSup_le fun c ↦ (abs_sub_le (ξ c) (η c) (ζ c)).trans
      (add_le_add (abs_sub_le_linftyError ξ η c) (abs_sub_le_linftyError η ζ c))
  · have := not_nonempty_iff.1 hne; simp [linftyError_empty]

/-- Non-associativity of `(α⁰ ∧ β⁰) ∧ γ¹` vs `α⁰ ∧ (β⁰ ∧ γ¹)` on `unitSquareMesh`. -/
theorem wedge00_wedge01_unitSquareMesh_ne :
    ∃ (α β : Cochain0 unitSquareMesh) (γ : Cochain1 unitSquareMesh),
      wedge01 unitSquareMesh (wedge00 unitSquareMesh α β) γ ≠
        wedge01 unitSquareMesh α (wedge01 unitSquareMesh β γ) := by
  refine ⟨![(1 : ℝ), 0, 0, 0], ![(1 : ℝ), 0, 0, 0],
    ![(1 : ℝ), 0, 0, 0] ∘ finGeomEdgeEquiv 4 4 (simplePolygonEnds 4), fun h ↦ ?_⟩
  have he := congrFun h ((finGeomEdgeEquiv 4 4 (simplePolygonEnds 4)).symm 0)
  simp only [wedge01_apply, wedge00_apply, simplePolygonMesh_edgeDart_symm,
    Function.comp_apply, Equiv.apply_symm_apply, simplePolygonEnds_def] at he
  change (2 : ℝ)⁻¹ * (1 * 1 + 0 * 0) * 1 = (2 : ℝ)⁻¹ * (1 + 0) * ((2 : ℝ)⁻¹ * (1 + 0) * 1) at he
  norm_num at he

/-- Non-associativity of `(α⁰ ∧ β⁰) ∧ ω²` vs `α⁰ ∧ (β⁰ ∧ ω²)` on `unitSquareMesh`. -/
theorem wedge00_wedge02_unitSquareMesh_ne :
    ∃ (α β : Cochain0 unitSquareMesh) (ω : Cochain2 unitSquareMesh),
      wedge02 unitSquareMesh (wedge00 unitSquareMesh α β) ω ≠
        wedge02 unitSquareMesh α (wedge02 unitSquareMesh β ω) := by
  refine ⟨![(1 : ℝ), 0, 0, 0], ![(1 : ℝ), 0, 0, 0], fun _ ↦ 1, fun h ↦ ?_⟩
  have hf := congrFun h 0
  simp only [wedge02_apply, wedge00_apply, Fin.sum_univ_four, simplePolygonMesh_halfDartSrc] at hf
  change ((4 : ℝ)⁻¹ * (1 * 1 + 0 * 0 + 0 * 0 + 0 * 0)) * 1 =
      ((4 : ℝ)⁻¹ * (1 + 0 + 0 + 0)) * (((4 : ℝ)⁻¹ * (1 + 0 + 0 + 0)) * 1) at hf
  norm_num at hf

/-- Non-associativity of `(α⁰ ∧ β¹) ∧ γ¹` vs `α⁰ ∧ (β¹ ∧ γ¹)` on `unitSquareMesh`. -/
theorem wedge01_wedge11_unitSquareMesh_ne :
    ∃ (α : Cochain0 unitSquareMesh) (β γ : Cochain1 unitSquareMesh),
      wedge11 unitSquareMesh (wedge01 unitSquareMesh α β) γ ≠
        wedge02 unitSquareMesh α (wedge11 unitSquareMesh β γ) := by
  refine ⟨![(1 : ℝ), 0, 0, 0],
    ![(1 : ℝ), 0, 0, 0] ∘ finGeomEdgeEquiv 4 4 (simplePolygonEnds 4),
    ![(0 : ℝ), 1, 0, 0] ∘ finGeomEdgeEquiv 4 4 (simplePolygonEnds 4), fun h ↦ ?_⟩
  have hf := congrFun h 0
  rw [wedge11_apply_of_sides_eq_four unitSquareMesh _ _ 0 rfl, wedge02_apply,
    wedge11_apply_of_sides_eq_four unitSquareMesh _ _ 0 rfl] at hf
  have h0 : ∀ (δ : Cochain1 unitSquareMesh) (i : Fin 4),
      halfEval unitSquareMesh δ 0 i =
        δ ((finGeomEdgeEquiv 4 4 (simplePolygonEnds 4)).symm i) := fun δ i ↦ by
    rw [halfEval_def, simplePolygonMesh_halfDart, simplePolygonMesh_dartSign_true, one_mul,
      (simplePolygonMesh_toGeomEdge_eq_symm_iff 4 (by decide) _ (i, true) i).2 rfl]
  simp only [h0, wedge01_apply, simplePolygonMesh_edgeDart_symm, simplePolygonEnds_def,
    Function.comp_apply, Equiv.apply_symm_apply, Fin.sum_univ_four,
    simplePolygonMesh_halfDartSrc] at hf
  change (4 : ℝ)⁻¹ * (((2 : ℝ)⁻¹ * (1 + 0) * 1 - (2 : ℝ)⁻¹ * (0 + 0) * 0) * (1 - 0) -
        ((2 : ℝ)⁻¹ * (0 + 0) * 0 - (2 : ℝ)⁻¹ * (0 + 1) * 0) * (0 - 0)) =
      ((4 : ℝ)⁻¹ * (1 + 0 + 0 + 0)) * ((4 : ℝ)⁻¹ * ((1 - 0) * (1 - 0) - (0 - 0) * (0 - 0))) at hf
  norm_num at hf

end Papers.arxiv_2401_15436
