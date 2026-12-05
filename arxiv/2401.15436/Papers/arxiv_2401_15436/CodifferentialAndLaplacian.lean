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
# Discrete Codifferentials and Laplace--de Rham Operators on General Polygonal Meshes

Discrete codifferentials $\delta_1, \delta_2$, closed-surface discrete Stokes / integration by
parts, the Alexa--Wardetzky codifferential $\delta_1^{\mathrm{AW}} = M_0^{-1} d_0^\top M_1$
with exact $L^2$ adjointness, discrete Laplace--de Rham operators $\Delta_0, \Delta_1, \Delta_2$
and $\Delta_0^{\mathrm{AW}}$, linear precision of $\Delta_0$ on arbitrary planar polygonal meshes,
and concrete benchmark witnesses inside `namespace Papers.arxiv_2401_15436`.

## Main declarations

* `codiff1`, `codiff2`: $\delta_1 = -\star_2 d_1 \star_1$ and $\delta_2 = -\star_1 d_0 \star_2$
  with planar exactness (`codiff1_discretize1_planarCovector`) and `codiff2_const_faceArea`.
* `sum_d1_eq_zero_of_no_boundary`, `sum_wedge11_d0_eq_neg_sum_wedge02_d1`: closed-surface
  discrete Stokes identity and integration by parts for discrete wedge products.
* `d0Transpose`, `awM1Dual`, `awCodiff1`, `awM0Pairing_awCodiff1`: Alexa--Wardetzky
  $\delta_1^{\mathrm{AW}} = M_0^{-1} d_0^\top M_1$ and exact $L^2$ adjointness.
* `laplacian0`, `laplacian1`, `laplacian2`, `awLaplacian0`: discrete Laplace--de Rham operators
  and linear precision (`laplacian0_planarAffine`).
* `laplacian0_twoByTwoSquareMesh_quadratic_at_center`, `laplacian0_planarAffine_pentagonMesh`,
  `laplacian0_planarAffine_twoRectMesh`, `sum_d1_unitCubeMesh`: concrete benchmarks.

## Source correspondence

* Sections 3.6 (`subsec:Codifferential`) and 3.7 (`subsec:DiscreteLaplacian`) of Ptáčková--Velho,
  *A Simple and Complete Discrete Exterior Calculus on General Polygonal Meshes*,
  `arXiv:2401.15436v1` (`paper26_CAGD_revision3.tex`).
  See `README.md#formalization-notes` for formalization notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_15436

open Matrix
open scoped EuclideanGeometry RealInnerProductSpace

/-! ### Discrete codifferential operators (`subsec:Codifferential`) -/

section Codifferential

variable (M : PolygonalMesh)

/-- Discrete codifferential $\delta_1 = -\star_2 d_1 \star_1 : C^1(M) \to_{\mathbb{R}} C^0(M)$. -/
def codiff1 : Cochain1 M →ₗ[ℝ] Cochain0 M := -((hodgeStar2 M).comp ((d1 M).comp (hodgeStar1 M)))

theorem codiff1_def : codiff1 M = -((hodgeStar2 M).comp ((d1 M).comp (hodgeStar1 M))) := (rfl)

@[simp] theorem codiff1_apply (β : Cochain1 M) :
    codiff1 M β = -hodgeStar2 M (d1 M (hodgeStar1 M β)) := (rfl)

/-- Discrete codifferential $\delta_2 = -\star_1 d_0 \star_2 : C^2(M) \to_{\mathbb{R}} C^1(M)$. -/
def codiff2 : Cochain2 M →ₗ[ℝ] Cochain1 M := -((hodgeStar1 M).comp ((d0 M).comp (hodgeStar2 M)))

theorem codiff2_def : codiff2 M = -((hodgeStar1 M).comp ((d0 M).comp (hodgeStar2 M))) := (rfl)

@[simp] theorem codiff2_apply (ω : Cochain2 M) :
    codiff2 M ω = -hodgeStar1 M (d0 M (hodgeStar2 M ω)) := (rfl)

private lemma d0_const_aux (c : ℝ) : d0 M (fun _ ↦ c) = 0 := by ext e; simp [d0_apply]

/-- A constant ambient linear $1$-form on $\mathbb{R}^3$ is closed under $d_1$ on any
edge-oriented mesh. -/
theorem d1_discretize1_const (hE : M.HasEdgeOrientation)
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) : d1 M (discretize1 M (fun _ ↦ L)) = 0 := by
  ext f; rw [d1_apply_eq_sum_halfDart]
  have hterm : ∀ i : Fin (M.surface.sides f), M.dartSign (M.halfDart f i) *
      discretize1 M (fun _ ↦ L) (M.surface.graph.toGeomEdge (M.halfDart f i)) =
        L (M.halfDartVec f i) := fun i ↦ by
    rw [discretize1_const, M.halfDartVec_eq_dartSign_smul_edgeVec hE f i, map_smul, smul_eq_mul]
  simp_rw [hterm, ← map_sum, M.sum_halfDartVec f, map_zero, Pi.zero_apply]

/-- A constant planar covector $w^\flat$ is closed under $d_1$ on any edge-oriented mesh. -/
theorem d1_discretize1_planarCovector (hE : M.HasEdgeOrientation)
    (w : EuclideanSpace ℝ (Fin 2)) : d1 M (discretize1 M (fun _ ↦ planarCovector w)) = 0 := by
  ext f; rw [d1_apply_eq_sum_halfDart]
  have hterm : ∀ i : Fin (M.surface.sides f), M.dartSign (M.halfDart f i) *
      discretize1 M (fun _ ↦ planarCovector w) (M.surface.graph.toGeomEdge (M.halfDart f i)) =
        ⟪planarLift w, M.halfDartVec f i⟫ := fun i ↦ by
    rw [← halfEval_def, halfEval_discretize1_planarCovector M hE w f i]
  simp_rw [hterm, ← inner_sum, M.sum_halfDartVec f, inner_zero_right, Pi.zero_apply]

/-- On any edge-oriented planar mesh with positively oriented faces, $\delta_1(u^\flat) = 0$. -/
theorem codiff1_discretize1_planarCovector (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (u : EuclideanSpace ℝ (Fin 2)) :
    codiff1 M (discretize1 M (fun _ ↦ planarCovector u)) = 0 := by
  rw [codiff1_apply, hodgeStar1_discretize1_planarCovector M hE pos2 hpos harea u,
    d1_discretize1_planarCovector M hE (rot90 u), map_zero, neg_zero]

/-- On a mesh with positive vertex dual weights, $\delta_2(c \cdot \mu) = 0$. -/
theorem codiff2_const_faceArea (hw : M.NonzeroVertexWeights) (c : ℝ) :
    codiff2 M (c • M.faceArea) = 0 := by
  rw [codiff2_apply, map_smul, hodgeStar2_faceArea M hw]
  have hc : c • (fun _ : M.V ↦ (1 : ℝ)) = fun _ ↦ c := by ext v; simp
  rw [hc, d0_const_aux, map_zero, neg_zero]

end Codifferential

/-! ### Closed-surface discrete Stokes and integration by parts -/

section ClosedStokes

variable (M : PolygonalMesh)

private lemma halfDart_eq_rev_of_ne_of_toGeomEdge_eq {M : PolygonalMesh}
    (hM : M.ConsistentOrient) {f₁ f₂ : M.F}
    {i₁ : Fin (M.surface.sides f₁)} {i₂ : Fin (M.surface.sides f₂)}
    (hne : (⟨f₁, i₁⟩ : Σ f : M.F, Fin (M.surface.sides f)) ≠ ⟨f₂, i₂⟩)
    (h₁ : M.surface.graph.toGeomEdge (M.halfDart f₁ i₁) =
      M.surface.graph.toGeomEdge (M.halfDart f₂ i₂)) :
    M.halfDart f₂ i₂ = M.surface.graph.rev (M.halfDart f₁ i₁) := by
  have hcne : M.orientedCorner f₁ i₁ ≠ M.orientedCorner f₂ i₂ := fun hc ↦ by
    rw [PolygonalMesh.orientedCorner_def, PolygonalMesh.orientedCorner_def] at hc
    have hf : f₁ = f₂ := (Sigma.ext_iff.1 hc).1; subst hf
    rw [← PolygonalMesh.orientedCorner_def, ← PolygonalMesh.orientedCorner_def] at hc
    exact hne (Sigma.ext rfl (heq_of_eq (M.orientedCorner_injOn f₁ hc)))
  have hgeom : ∀ (f : M.F) (i : Fin (M.surface.sides f)),
      M.surface.graph.toGeomEdge (M.surface.outgoing (M.orientedCorner f i)) =
        M.surface.graph.toGeomEdge (M.halfDart f i) := fun f i ↦ by
    cases hb : M.orient f
    · rw [PolygonalMesh.halfDart_def, PolygonalMesh.orientedCorner_of_false M hb,
        M.surface.orientedSide_of_eq_false (c := ⟨f, i.rev⟩) hb, M.surface.graph.toGeomEdge_rev]
    · rw [PolygonalMesh.halfDart_def, PolygonalMesh.orientedCorner_of_true M hb,
        M.surface.orientedSide_of_eq_true (c := ⟨f, i⟩) hb]
  have hrev := (M.consistentOrient_iff).1 hM (M.orientedCorner f₁ i₁) (M.orientedCorner f₂ i₂)
    hcne (by rw [hgeom, hgeom, h₁])
  rwa [← PolygonalMesh.halfDart_def, ← PolygonalMesh.halfDart_def] at hrev

/-- **Closed-surface discrete Stokes identity**: on a consistently oriented, edge-oriented
boundaryless surface mesh, $\sum_{f} (d_1 \gamma)(f) = 0$ for every $1$-form $\gamma$. -/
theorem sum_d1_eq_zero_of_no_boundary (hM : M.ConsistentOrient) (hE : M.HasEdgeOrientation)
    (hnb : ∀ e : M.E, ¬M.isBoundaryEdge e) (γ : Cochain1 M) : ∑ᶠ f : M.F, d1 M γ f = 0 := by
  classical
  have hF := Fintype.ofFinite M.F; have hE_fin := Fintype.ofFinite M.E
  rw [finsum_eq_sum_of_fintype]; simp_rw [d1_apply_eq_sum_halfDart]
  rw [← Fintype.sum_sigma', ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ) (g := fun p : Σ f : M.F, Fin (M.surface.sides f) ↦
      M.surface.graph.toGeomEdge (M.halfDart p.1 p.2)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hcard := M.card_halfIndex_toGeomEdge_of_not_isBoundaryEdge (hnb e)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  obtain ⟨p₁, p₂, hpne, hS⟩ := Finset.card_eq_two.1 hcard; rw [hS, Finset.sum_pair hpne]
  have hmem : ∀ p ∈ ({p₁, p₂} : Finset _), M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e :=
    fun p hp ↦ by rw [← hS] at hp; exact (Finset.mem_filter.1 hp).2
  have hp₁ := hmem p₁ (by simp); have hp₂ := hmem p₂ (by simp)
  rcases p₁ with ⟨f₁, i₁⟩; rcases p₂ with ⟨f₂, i₂⟩; dsimp only at hp₁ hp₂
  rw [hp₁, hp₂, halfDart_eq_rev_of_ne_of_toGeomEdge_eq hM hpne (hp₁.trans hp₂.symm),
    M.dartSign_rev hE]; ring

/-- **Closed-surface integration by parts**: on a consistently oriented, edge-oriented
boundaryless surface mesh, $\sum_f (d_0 \alpha \wedge \gamma)(f) =
-\sum_f (\alpha \wedge d_1 \gamma)(f)$. -/
theorem sum_wedge11_d0_eq_neg_sum_wedge02_d1 (hM : M.ConsistentOrient)
    (hE : M.HasEdgeOrientation) (hnb : ∀ e : M.E, ¬M.isBoundaryEdge e)
    (α : Cochain0 M) (γ : Cochain1 M) :
    ∑ᶠ f : M.F, wedge11 M (d0 M α) γ f = -∑ᶠ f : M.F, wedge02 M α (d1 M γ) f := by
  classical
  have hF := Fintype.ofFinite M.F
  have hstokes := sum_d1_eq_zero_of_no_boundary M hM hE hnb (wedge01 M α γ)
  rw [d1_wedge01 M hE α γ] at hstokes
  simp only [Pi.add_apply, finsum_eq_sum_of_fintype, Finset.sum_add_distrib] at hstokes ⊢
  exact eq_neg_of_add_eq_zero_left hstokes

end ClosedStokes

/-! ### Alexa--Wardetzky codifferential (`subsec:Codifferential`, line 578) -/

section AlexaWardetzkyCodiff

variable (M : PolygonalMesh)

/-- Formal unweighted transpose $d_0^\top : C^1(M) \to_{\mathbb{R}} C^0(M)$ satisfying
$\langle d_0 \alpha, \eta \rangle = \langle \alpha, d_0^\top \eta \rangle$. -/
def d0Transpose : Cochain1 M →ₗ[ℝ] Cochain0 M where
  toFun η v :=
    (∑ᶠ e : M.E, Set.indicator {e | M.surface.graph.tgt (M.edgeDart e) = v} η e) -
      (∑ᶠ e : M.E, Set.indicator {e | M.surface.graph.src (M.edgeDart e) = v} η e)
  map_add' η₁ η₂ := by
    classical
    ext v; have hE := Fintype.ofFinite M.E
    have h : ∀ s : Set M.E, (∑ᶠ e : M.E, Set.indicator s (η₁ + η₂) e) =
        (∑ᶠ e : M.E, Set.indicator s η₁ e) + (∑ᶠ e : M.E, Set.indicator s η₂ e) := fun s ↦ by
      simp only [finsum_eq_sum_of_fintype]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Set.indicator_apply, Pi.add_apply]; split_ifs <;> ring
    simp only [Pi.add_apply, h]; ring
  map_smul' c η := by
    classical
    ext v; have hE := Fintype.ofFinite M.E
    have h : ∀ s : Set M.E, (∑ᶠ e : M.E, Set.indicator s (c • η) e) =
        c * ∑ᶠ e : M.E, Set.indicator s η e := fun s ↦ by
      simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Set.indicator_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h]; ring

theorem d0Transpose_def (η : Cochain1 M) (v : M.V) :
    d0Transpose M η v =
      (∑ᶠ e : M.E, Set.indicator {e | M.surface.graph.tgt (M.edgeDart e) = v} η e) -
        (∑ᶠ e : M.E, Set.indicator {e | M.surface.graph.src (M.edgeDart e) = v} η e) := (rfl)

@[simp] theorem d0Transpose_apply (η : Cochain1 M) (v : M.V) :
    d0Transpose M η v =
      (∑ᶠ e : M.E, Set.indicator {e | M.surface.graph.tgt (M.edgeDart e) = v} η e) -
        (∑ᶠ e : M.E, Set.indicator {e | M.surface.graph.src (M.edgeDart e) = v} η e) := (rfl)

/-- Unweighted Euclidean adjointness between `d0` and `d0Transpose`:
$\sum_e (d_0 \alpha)(e) \eta(e) = \sum_v \alpha(v) (d_0^\top \eta)(v)$. -/
theorem finsum_d0_mul_eq_finsum_mul_d0Transpose (α : Cochain0 M) (η : Cochain1 M) :
    ∑ᶠ e : M.E, d0 M α e * η e = ∑ᶠ v : M.V, α v * d0Transpose M η v := by
  classical
  have hE := Fintype.ofFinite M.E; have hV := Fintype.ofFinite M.V
  have hsum : ∀ φ : M.E → M.V,
      (∑ v : M.V, ∑ e : M.E, α v * Set.indicator {e' | φ e' = v} η e) =
        ∑ e : M.E, α (φ e) * η e := fun φ ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hterm : ∀ v : M.V, α v * Set.indicator {e' | φ e' = v} η e =
        if v = φ e then α (φ e) * η e else 0 := fun v ↦ by
      by_cases hv : v = φ e
      · subst hv; simp
      · have hne : φ e ≠ v := ne_comm.1 hv; simp [hv, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [finsum_eq_sum_of_fintype, d0_apply, d0Transpose_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]; rw [hsum, hsum]

/-- Alexa--Wardetzky $1$-form mass operator $M_1 : C^1(M) \to_{\mathbb{R}} C^1(M)$ assembling
per-face $M_f$ pairings onto geometric edges. -/
def awM1Dual : Cochain1 M →ₗ[ℝ] Cochain1 M where
  toFun β e :=
    ∑ᶠ p : Σ f : M.F, Fin (M.surface.sides f),
      Set.indicator {q | M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) = e}
        (fun q ↦ M.dartSign (M.halfDart q.1 q.2) *
          (awFaceMatrix M q.1 *ᵥ faceProlong M q.1 β) q.2) p
  map_add' β₁ β₂ := by
    classical
    ext e; have hP := Fintype.ofFinite (Σ f : M.F, Fin (M.surface.sides f))
    simp only [Pi.add_apply, map_add, mulVec_add, finsum_eq_sum_of_fintype]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> ring
  map_smul' c β := by
    classical
    ext e; have hP := Fintype.ofFinite (Σ f : M.F, Fin (M.surface.sides f))
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul, mulVec_smul,
      finsum_eq_sum_of_fintype, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> ring

@[simp] theorem awM1Dual_apply (β : Cochain1 M) (e : M.E) :
    awM1Dual M β e = ∑ᶠ p : Σ f : M.F, Fin (M.surface.sides f),
      Set.indicator {q | M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) = e}
        (fun q ↦ M.dartSign (M.halfDart q.1 q.2) *
          (awFaceMatrix M q.1 *ᵥ faceProlong M q.1 β) q.2) p := (rfl)

/-- Fundamental pairing identity for `awM1Dual`:
$\sum_e \alpha(e) (M_1 \beta)(e) = (\alpha, \beta)_{M_1}$. -/
theorem finsum_mul_awM1Dual (α β : Cochain1 M) :
    ∑ᶠ e : M.E, α e * awM1Dual M β e = awM1Pairing M α β := by
  classical
  have hE := Fintype.ofFinite M.E; have hF := Fintype.ofFinite M.F
  rw [finsum_eq_sum_of_fintype, awM1Pairing_apply, finsum_eq_sum_of_fintype]
  simp only [awM1Dual_apply, finsum_eq_sum_of_fintype, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ p : Σ f : M.F, Fin (M.surface.sides f),
      (∑ e : M.E, α e * Set.indicator
          {q | M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) = e}
          (fun q ↦ M.dartSign (M.halfDart q.1 q.2) *
            (awFaceMatrix M q.1 *ᵥ faceProlong M q.1 β) q.2) p) =
        faceProlong M p.1 α p.2 * (awFaceMatrix M p.1 *ᵥ faceProlong M p.1 β) p.2 := fun p ↦ by
    have hterm : ∀ e : M.E,
        α e * Set.indicator {q | M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) = e}
            (fun q ↦ M.dartSign (M.halfDart q.1 q.2) *
              (awFaceMatrix M q.1 *ᵥ faceProlong M q.1 β) q.2) p =
          if e = M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) then
            faceProlong M p.1 α p.2 * (awFaceMatrix M p.1 *ᵥ faceProlong M p.1 β) p.2
          else 0 := fun e ↦ by
      by_cases he : e = M.surface.graph.toGeomEdge (M.halfDart p.1 p.2)
      · subst he; simp [faceProlong_apply, halfEval_def]; ring
      · have hne : M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) ≠ e := ne_comm.1 he
        simp [he, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]; rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Alexa--Wardetzky discrete codifferential $\delta_1^{\mathrm{AW}} = M_0^{-1} d_0^\top M_1 :
C^1(M) \to_{\mathbb{R}} C^0(M)$. -/
def awCodiff1 : Cochain1 M →ₗ[ℝ] Cochain0 M where
  toFun β v := (M.vertexWeight v)⁻¹ * d0Transpose M (awM1Dual M β) v
  map_add' β₁ β₂ := by ext v; simp only [Pi.add_apply, map_add, mul_add]
  map_smul' c β := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]; ring

@[simp] theorem awCodiff1_apply (β : Cochain1 M) (v : M.V) :
    awCodiff1 M β v = (M.vertexWeight v)⁻¹ * d0Transpose M (awM1Dual M β) v := (rfl)

/-- **Exact $L^2$ adjointness** of the Alexa--Wardetzky codifferential:
$(\alpha, \delta_1^{\mathrm{AW}} \beta)_{M_0} = (d_0 \alpha, \beta)_{M_1}$. -/
theorem awM0Pairing_awCodiff1 (hw : M.NonzeroVertexWeights) (α : Cochain0 M) (β : Cochain1 M) :
    awM0Pairing M α (awCodiff1 M β) = awM1Pairing M (d0 M α) β := by
  rw [awM0Pairing_apply]
  have hcongr : ∀ v : M.V, M.vertexWeight v * α v * awCodiff1 M β v =
      α v * d0Transpose M (awM1Dual M β) v := fun v ↦ by
    rw [awCodiff1_apply]
    calc M.vertexWeight v * α v * ((M.vertexWeight v)⁻¹ * d0Transpose M (awM1Dual M β) v)
        = (M.vertexWeight v * (M.vertexWeight v)⁻¹) * (α v * d0Transpose M (awM1Dual M β) v) := by
            ring
      _ = α v * d0Transpose M (awM1Dual M β) v := by rw [mul_inv_cancel₀ (hw.pos v).ne', one_mul]
  rw [finsum_congr hcongr, ← finsum_d0_mul_eq_finsum_mul_d0Transpose, finsum_mul_awM1Dual]

end AlexaWardetzkyCodiff

/-! ### Discrete Laplace--de Rham operators (`subsec:DiscreteLaplacian`) -/

section DiscreteLaplacian

variable (M : PolygonalMesh)

/-- Discrete $0$-form Laplace--de Rham operator $\Delta_0 = \delta_1 d_0$. -/
def laplacian0 : Cochain0 M →ₗ[ℝ] Cochain0 M := (codiff1 M).comp (d0 M)

theorem laplacian0_def : laplacian0 M = (codiff1 M).comp (d0 M) := (rfl)

@[simp] theorem laplacian0_apply (α : Cochain0 M) : laplacian0 M α = codiff1 M (d0 M α) := (rfl)

/-- Discrete $1$-form Laplace--de Rham operator $\Delta_1 = d_0 \delta_1 + \delta_2 d_1$. -/
def laplacian1 : Cochain1 M →ₗ[ℝ] Cochain1 M :=
  (d0 M).comp (codiff1 M) + (codiff2 M).comp (d1 M)

theorem laplacian1_def :
    laplacian1 M = (d0 M).comp (codiff1 M) + (codiff2 M).comp (d1 M) := (rfl)

@[simp] theorem laplacian1_apply (β : Cochain1 M) :
    laplacian1 M β = d0 M (codiff1 M β) + codiff2 M (d1 M β) := (rfl)

/-- Discrete $2$-form Laplace--de Rham operator $\Delta_2 = d_1 \delta_2$. -/
def laplacian2 : Cochain2 M →ₗ[ℝ] Cochain2 M := (d1 M).comp (codiff2 M)

theorem laplacian2_def : laplacian2 M = (d1 M).comp (codiff2 M) := (rfl)

@[simp] theorem laplacian2_apply (ω : Cochain2 M) : laplacian2 M ω = d1 M (codiff2 M ω) := (rfl)

/-- Alexa--Wardetzky discrete $0$-form Laplacian
$\Delta_0^{\mathrm{AW}} = \delta_1^{\mathrm{AW}} d_0$. -/
def awLaplacian0 : Cochain0 M →ₗ[ℝ] Cochain0 M := (awCodiff1 M).comp (d0 M)

theorem awLaplacian0_def : awLaplacian0 M = (awCodiff1 M).comp (d0 M) := (rfl)

@[simp] theorem awLaplacian0_apply (α : Cochain0 M) :
    awLaplacian0 M α = awCodiff1 M (d0 M α) := (rfl)

/-- Constant $0$-forms lie in the kernel of `laplacian0`. -/
theorem laplacian0_const (c : ℝ) : laplacian0 M (fun _ ↦ c) = 0 := by
  rw [laplacian0_apply, d0_const_aux, map_zero]

/-- Constant $0$-forms lie in the kernel of `awLaplacian0`. -/
theorem awLaplacian0_const (c : ℝ) : awLaplacian0 M (fun _ ↦ c) = 0 := by
  rw [awLaplacian0_apply, d0_const_aux, map_zero]

/-- Variational characterization of `awLaplacian0`:
$(\alpha, \Delta_0^{\mathrm{AW}} \beta)_{M_0} = (d_0 \alpha, d_0 \beta)_{M_1}$. -/
theorem awM0Pairing_awLaplacian0 (hw : M.NonzeroVertexWeights) (α β : Cochain0 M) :
    awM0Pairing M α (awLaplacian0 M β) = awM1Pairing M (d0 M α) (d0 M β) := by
  rw [awLaplacian0_apply, awM0Pairing_awCodiff1 M hw]

/-- Symmetry of `awLaplacian0` with respect to `awM0Pairing`. -/
theorem awM0Pairing_awLaplacian0_symm (hw : M.NonzeroVertexWeights) (α β : Cochain0 M) :
    awM0Pairing M α (awLaplacian0 M β) = awM0Pairing M (awLaplacian0 M α) β := by
  rw [awM0Pairing_awLaplacian0 M hw α β, awM0Pairing_symm,
    awM0Pairing_awLaplacian0 M hw β α, awM1Pairing_symm]

/-- Positive semidefiniteness of `awLaplacian0` with respect to `awM0Pairing`. -/
theorem awM0Pairing_awLaplacian0_self_nonneg (hw : M.NonzeroVertexWeights) (α : Cochain0 M) :
    0 ≤ awM0Pairing M α (awLaplacian0 M α) := by
  rw [awM0Pairing_awLaplacian0 M hw]; exact awM1Pairing_self_nonneg M (d0 M α)

/-- On a planar mesh `pos = planarLift ∘ pos2`, the discrete differential of an affine function
$\alpha(v) = \langle u, \mathrm{pos}_2(v) \rangle + c$ equals $u^\flat$. -/
theorem d0_planarAffine (pos2 : M.V → EuclideanSpace ℝ (Fin 2))
    (hpos : M.pos = fun v ↦ planarLift (pos2 v)) (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    d0 M (fun v ↦ ⟪u, pos2 v⟫ + c) = discretize1 M (fun _ ↦ planarCovector u) := by
  ext e; rw [d0_apply, discretize1_const, planarCovector_apply, M.edgeVec_def, hpos,
    ← planarLift_sub, inner_planarLift, inner_sub_right]; ring

/-- **Linear Precision Theorem**: on ANY edge-oriented planar polygonal mesh with positively
oriented faces, the discrete $0$-form Laplacian vanishes on all planar affine functions
$\alpha(v) = \langle u, \mathrm{pos}_2(v) \rangle + c$. -/
theorem laplacian0_planarAffine (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    laplacian0 M (fun v ↦ ⟪u, pos2 v⟫ + c) = 0 := by
  rw [laplacian0_apply, d0_planarAffine M pos2 hpos u c,
    codiff1_discretize1_planarCovector M hE pos2 hpos harea u]

/-- Constant planar $1$-forms $u^\flat$ are discrete harmonic ($\Delta_1 u^\flat = 0$). -/
theorem laplacian1_discretize1_planarCovector (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (harea : ∀ f, 0 < (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation)
    (u : EuclideanSpace ℝ (Fin 2)) :
    laplacian1 M (discretize1 M (fun _ ↦ planarCovector u)) = 0 := by
  rw [laplacian1_apply, codiff1_discretize1_planarCovector M hE pos2 hpos harea u,
    d1_discretize1_planarCovector M hE u, map_zero, map_zero, add_zero]

/-- Constant scalar multiples of the face area $2$-form are discrete harmonic. -/
theorem laplacian2_const_faceArea (hw : M.NonzeroVertexWeights) (c : ℝ) :
    laplacian2 M (c • M.faceArea) = 0 := by
  rw [laplacian2_apply, codiff2_const_faceArea M hw c, map_zero]

end DiscreteLaplacian

/-! ### Concrete benchmark witnesses and non-triviality checks -/

section Benchmarks

private lemma pentagonMesh_signedArea_pos (f : pentagonMesh.F) :
    0 < (pentagonMesh.facePolygon2D
      ![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]] f).signedArea
      EuclideanGeometry.stdPlaneOrientation := by
  have hpoly : pentagonMesh.facePolygon2D
        ![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]] f =
      ⟨![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]]⟩ :=
    congrArg Polygon.mk (funext fun i ↦ by
      simp [PolygonalMesh.facePolygon2D_apply, simplePolygonMesh_halfDartSrc])
  rw [hpoly, Polygon.signedArea_stdPlaneOrientation_eq_sum_det, Fin.sum_univ_five]
  simp [finRotate_apply]; norm_num

/-- Linear precision of `laplacian0` on the non-triangular convex `pentagonMesh`. -/
theorem laplacian0_planarAffine_pentagonMesh (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    laplacian0 pentagonMesh
      (fun v ↦ ⟪u, (![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]] :
        Fin 5 → EuclideanSpace ℝ (Fin 2)) v⟫ + c) = 0 :=
  laplacian0_planarAffine pentagonMesh hasEdgeOrientation_pentagonMesh
    ![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]] rfl pentagonMesh_signedArea_pos u c

private lemma twoRectMesh_signedArea_pos {L : ℝ} (hL : 0 < L) (f : (twoRectMesh L).F) :
    0 < ((twoRectMesh L).facePolygon2D (twoRectPos2 L) f).signedArea
      EuclideanGeometry.stdPlaneOrientation := by
  have hpoly : (twoRectMesh L).facePolygon2D (twoRectPos2 L) f =
      ⟨fun i : Fin 4 ↦ twoRectPos2 L ((twoRectMesh L).halfDartSrc f i)⟩ :=
    congrArg Polygon.mk (funext fun i ↦ PolygonalMesh.facePolygon2D_apply _ _ _ _)
  rw [hpoly, Polygon.signedArea_four_eq_diag]
  fin_cases f <;> simp [twoRectSides_def, twoRectEnds_def, twoRectPos2_def,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  linarith

/-- Linear precision of `laplacian0` on the multi-face `twoRectMesh L` (`0 < L`). -/
theorem laplacian0_planarAffine_twoRectMesh {L : ℝ} (hL : 0 < L)
    (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    laplacian0 (twoRectMesh L) (fun v ↦ ⟪u, twoRectPos2 L v⟫ + c) = 0 :=
  laplacian0_planarAffine (twoRectMesh L) (hasEdgeOrientation_twoRectMesh L) (twoRectPos2 L) rfl
    (twoRectMesh_signedArea_pos hL) u c

/-- Closed-surface Stokes theorem applied to `unitCubeMesh`: $\sum_f (d_1 \gamma)(f) = 0$. -/
theorem sum_d1_unitCubeMesh (γ : Cochain1 unitCubeMesh) :
    ∑ᶠ f : unitCubeMesh.F, d1 unitCubeMesh γ f = 0 :=
  sum_d1_eq_zero_of_no_boundary unitCubeMesh consistentOrient_unitCubeMesh
    hasEdgeOrientation_unitCubeMesh not_isBoundaryEdge_unitCubeMesh γ

/-- Closed-surface integration by parts applied to `unitCubeMesh`. -/
theorem sum_wedge11_d0_unitCubeMesh (α : Cochain0 unitCubeMesh) (γ : Cochain1 unitCubeMesh) :
    ∑ᶠ f : unitCubeMesh.F, wedge11 unitCubeMesh (d0 unitCubeMesh α) γ f =
      -∑ᶠ f : unitCubeMesh.F, wedge02 unitCubeMesh α (d1 unitCubeMesh γ) f :=
  sum_wedge11_d0_eq_neg_sum_wedge02_d1 unitCubeMesh consistentOrient_unitCubeMesh
    hasEdgeOrientation_unitCubeMesh not_isBoundaryEdge_unitCubeMesh α γ

/-- Non-triviality witness: on `twoByTwoSquareMesh`, evaluating `laplacian0` on the quadratic
function $x^2$ at the interior vertex `4` gives `-1 ≠ 0`. -/
theorem laplacian0_twoByTwoSquareMesh_quadratic_at_center :
    laplacian0 twoByTwoSquareMesh (fun v ↦ (twoByTwoPos2 v 0) ^ 2) 4 = -1 := by
  let α : Cochain0 twoByTwoSquareMesh := fun v ↦ (twoByTwoPos2 v 0) ^ 2
  let eEquiv := finGeomEdgeEquiv 9 12 gridEnds
  let hsMat : Fin 4 → Fin 4 → ℝ :=
    ![![(0 : ℝ), 1, 0, -1], ![0, 3, 0, -3], ![0, 1, 0, -1], ![0, 3, 0, -3]]
  have hgeom : ∀ d : Fin 12 × Bool,
      twoByTwoSquareMesh.surface.graph.toGeomEdge d = eEquiv.symm d.1 := fun d ↦
    (twoByTwoSquareMesh_toGeomEdge_eq_symm_iff d d.1).2 rfl
  have hhe : ∀ f i : Fin 4, halfEval twoByTwoSquareMesh (d0 twoByTwoSquareMesh α) f i =
      (![![(1 : ℝ), 0, -1, 0], ![3, 0, -3, 0],
        ![1, 0, -1, 0], ![3, 0, -3, 0]] : Fin 4 → Fin 4 → ℝ) f i := fun f i ↦ by
    rw [halfEval_d0 twoByTwoSquareMesh hasEdgeOrientation_twoByTwoSquareMesh,
      ← PolygonalMesh.halfDartTgt_def, ← PolygonalMesh.halfDartSrc_def,
      twoByTwoSquareMesh_halfDartTgt, twoByTwoSquareMesh_halfDartSrc]
    (fin_cases f <;> fin_cases i <;>
      simp [α, gridSides_def, gridEnds_def, twoByTwoPos2_def]) <;> norm_num
  have hd : ∀ f j : Fin 4, twoByTwoSquareMesh.halfDartVec f j =
      planarLift (twoByTwoPos2 ((finSerreGraph 9 12 gridEnds).tgt (gridSides f j)) -
        twoByTwoPos2 ((finSerreGraph 9 12 gridEnds).src (gridSides f j))) := fun f j ↦ by
    rw [PolygonalMesh.halfDartVec_def, twoByTwoSquareMesh_halfDartTgt,
      twoByTwoSquareMesh_halfDartSrc, twoByTwoSquareMesh_pos, twoByTwoSquareMesh_pos,
      planarLift_sub]
  have hr2 : ∀ j : Fin 4, (finRotate 4 ^ 2) j = finRotate 4 (finRotate 4 j) := fun _ ↦ rfl
  have hinner2 : ∀ x y : EuclideanSpace ℝ (Fin 2), ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := fun x y ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, starRingEnd_apply,
      star_trivial]; ring
  have hhalfStar : ∀ f i : Fin 4,
      halfStar1 twoByTwoSquareMesh f (d0 twoByTwoSquareMesh α) i = hsMat f i := fun f i ↦ by
    have h4 := halfStar1_apply_of_sides_eq_four_at twoByTwoSquareMesh (d0 twoByTwoSquareMesh α)
      f (twoByTwoSquareMesh_sides f) i
    dsimp only at h4; rw [h4, faceArea_twoByTwoSquareMesh]
    simp_rw [hd, inner_planarLift, hinner2, hhe, hr2]
    (fin_cases f <;> fin_cases i <;>
      simp [hsMat, finRotate_apply, gridSides_def, gridEnds_def, twoByTwoPos2_def]) <;> norm_num
  have hbnd : ∀ k f i, k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 8 ∧ k ≠ 9 → (gridSides f i).1 = k →
      hodgeStar1 twoByTwoSquareMesh (d0 twoByTwoSquareMesh α) (eEquiv.symm k) =
        twoByTwoSquareMesh.dartSign (gridSides f i) * hsMat f i := fun k f i hk hs ↦ by
    rw [hodgeStar1_apply_of_isBoundaryEdge_unique _
        ((isBoundaryEdge_twoByTwoSquareMesh_iff k).2 hk)
        (by rw [twoByTwoSquareMesh_halfDart, hgeom, hs]),
      twoByTwoSquareMesh_halfDart, hhalfStar]
  have hint : ∀ k f₁ i₁ f₂ i₂,
      (⟨f₁, i₁⟩ : Σ f : twoByTwoSquareMesh.F, Fin (twoByTwoSquareMesh.surface.sides f)) ≠
        ⟨f₂, i₂⟩ →
      (gridSides f₁ i₁).1 = k → (gridSides f₂ i₂).1 = k →
      hodgeStar1 twoByTwoSquareMesh (d0 twoByTwoSquareMesh α) (eEquiv.symm k) =
        (2 : ℝ)⁻¹ * (twoByTwoSquareMesh.dartSign (gridSides f₁ i₁) * hsMat f₁ i₁ +
          twoByTwoSquareMesh.dartSign (gridSides f₂ i₂) * hsMat f₂ i₂) :=
    fun k f₁ i₁ f₂ i₂ hne h1 h2 ↦ by
      rw [hodgeStar1_apply_of_interior _ hne (by rw [twoByTwoSquareMesh_halfDart, hgeom, h1])
          (by rw [twoByTwoSquareMesh_halfDart, hgeom, h2]),
        twoByTwoSquareMesh_halfDart, twoByTwoSquareMesh_halfDart, hhalfStar, hhalfStar]
  have hstar1 : ∀ k : Fin 12,
      hodgeStar1 twoByTwoSquareMesh (d0 twoByTwoSquareMesh α) (eEquiv.symm k) =
        (![(0 : ℝ), 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3] : Fin 12 → ℝ) k := fun k ↦ by
    fin_cases k
    · rw [hbnd _ 0 0 (by dsimp; decide) (by dsimp; rfl)]; simp [gridSides_def, hsMat]
    · rw [hbnd _ 1 0 (by dsimp; decide) (by dsimp; rfl)]; simp [gridSides_def, hsMat]
    · rw [hint _ 2 0 0 2 (by decide) (by dsimp; rfl) (by dsimp; rfl)]; simp [gridSides_def, hsMat]
    · rw [hint _ 3 0 1 2 (by decide) (by dsimp; rfl) (by dsimp; rfl)]; simp [gridSides_def, hsMat]
    · rw [hbnd _ 2 2 (by dsimp; decide) (by dsimp; rfl)]; simp [gridSides_def, hsMat]
    · rw [hbnd _ 3 2 (by dsimp; decide) (by dsimp; rfl)]; simp [gridSides_def, hsMat]
    · rw [hbnd _ 0 3 (by dsimp; decide) (by dsimp; rfl)]; simp [gridSides_def, hsMat]
    · rw [hbnd _ 2 3 (by dsimp; decide) (by dsimp; rfl)]; simp [gridSides_def, hsMat]
    · rw [hint _ 0 1 1 3 (by decide) (by dsimp; rfl) (by dsimp; rfl)]
      simp [gridSides_def, hsMat]; norm_num
    · rw [hint _ 2 1 3 3 (by decide) (by dsimp; rfl) (by dsimp; rfl)]
      simp [gridSides_def, hsMat]; norm_num
    · rw [hbnd _ 1 1 (by dsimp; decide) (by dsimp; rfl)]; simp [gridSides_def, hsMat]
    · rw [hbnd _ 3 1 (by dsimp; decide) (by dsimp; rfl)]; simp [gridSides_def, hsMat]
  have hd1 : ∀ f : Fin 4,
      d1 twoByTwoSquareMesh (hodgeStar1 twoByTwoSquareMesh (d0 twoByTwoSquareMesh α)) f = 1 := by
    intro f; rw [d1_apply_eq_sum_halfDart]
    change ∑ i : Fin 4, twoByTwoSquareMesh.dartSign (twoByTwoSquareMesh.halfDart f i) *
        hodgeStar1 twoByTwoSquareMesh (d0 twoByTwoSquareMesh α)
          (twoByTwoSquareMesh.surface.graph.toGeomEdge (twoByTwoSquareMesh.halfDart f i)) = 1
    simp_rw [twoByTwoSquareMesh_halfDart, hgeom, hstar1]; rw [Fin.sum_univ_four]
    fin_cases f <;> · simp [gridSides_def]; norm_num
  have hfv4 : ∀ f : Fin 4, fvMat twoByTwoSquareMesh f 4 = (4 : ℝ)⁻¹ := fun f ↦ by
    change twoByTwoSquareMesh.faceVertexWeight f 4 = (4 : ℝ)⁻¹
    rw [PolygonalMesh.faceVertexWeight_def]
    simp only [twoByTwoSquareMesh_halfDart, Fin.sum_univ_four, Set.indicator_apply,
      Set.mem_ofPred_eq]
    fin_cases f <;> simp [gridSides_def, gridEnds_def, Fin.ext_iff]
  have hwt4 : twoByTwoSquareMesh.vertexWeight 4 = 1 := by
    rw [PolygonalMesh.vertexWeight_def, finsum_eq_sum_of_fintype]
    change ∑ f : Fin 4, twoByTwoSquareMesh.faceArea f * fvMat twoByTwoSquareMesh f 4 = 1
    rw [Fin.sum_univ_four]; simp only [faceArea_twoByTwoSquareMesh, hfv4, one_mul]; norm_num
  rw [laplacian0_apply, codiff1_apply, Pi.neg_apply, hodgeStar2_apply_eq_sum, hwt4, inv_one,
    one_mul]
  change -(∑ f : Fin 4, fvMat twoByTwoSquareMesh f 4 *
    d1 twoByTwoSquareMesh (hodgeStar1 twoByTwoSquareMesh (d0 twoByTwoSquareMesh α)) f) = -1
  simp only [hfv4, hd1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; norm_num

/-- Non-vanishing of `laplacian0` on the quadratic function $x^2$ at the interior vertex `4`
of `twoByTwoSquareMesh`. -/
theorem laplacian0_twoByTwoSquareMesh_quadratic_ne_zero :
    laplacian0 twoByTwoSquareMesh (fun v ↦ (twoByTwoPos2 v 0) ^ 2) ≠ 0 := by
  intro h; have h4 := congrFun h 4
  rw [laplacian0_twoByTwoSquareMesh_quadratic_at_center] at h4; norm_num at h4

end Benchmarks

end Papers.arxiv_2401_15436
