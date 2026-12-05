module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.Defs
public import Papers.arxiv_2408_02517.PolygonScheme

/-!
# Polyhedron Tangent Spaces, Triangle Rigidity, and Boundary Isotropy

This module formalizes the tangent space $T_q(\mathbb{E}^S/\mathcal{E})$ of a sample polyhedron
scheme, the differential boundary map $d\delta$, the infinitesimal rigidity of nondegenerate
Euclidean triangles, and the isotropy of the boundary map into the polygon moduli tangent space
from Sections 3 and 4 of Robert Miranda's *Cobordism of Domes Over Curves* (arXiv:2408.02517).
The combinatorial triangle collapse operation and restriction property (Lemma 3.2) are
formalized separately in
`Papers.arxiv_2408_02517.TriangleCollapse`.

## Main declarations

* Polyhedron tangent spaces and differential boundary map: `PolyhedronTangentSpace`,
  `mem_polyhedronTangentSpace_iff`, `PolyhedronTangentSpace.oneCycle_sum`,
  `mem_polyhedronTangentSpace_iff_exists_vertexMap`, `polyhedronBoundaryDeriv`, and
  `polyhedronBoundaryDeriv_apply`.
* Infinitesimal rigidity of nondegenerate triangles: `nondegenerate_triangle_cross3_ne_zero`,
  `nondegenerate_triangle_tangent_exists_cross3`, and
  `nondegenerate_triangle_symplectic_sum_zero`.
* Isotropy of the boundary map, descended moduli symplectic form, and rank bound:
  `polyhedronBoundaryDeriv_isotropic`, `multiPolygonModuliSymplecticForm`,
  `ker_multiPolygonModuliSymplecticForm_eq_bot`,
  `multiPolygonModuliSymplecticForm_boundaryDeriv_eq_zero`, and
  `finrank_quotient_polyhedronBoundaryDeriv_le`.
* Concrete $3$-boundary polyhedron witness (unit regular triangular prism): `unitPrismSurface`,
  `unitPrismPolyhedron`, `unitPrismPolyhedron_bdryPolygon`, `unitPrismScheme`,
  `unitPrismTangentVec`, and `unitPrismTangentVec_ne_zero`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 3 (`lines 222–242`): `PolyhedronTangentSpace`, `mem_polyhedronTangentSpace_iff`,
  `mem_polyhedronTangentSpace_iff_exists_vertexMap`, `polyhedronBoundaryDeriv`. (Lemma 3.2,
  `lines 245–252`, is in
  `Papers.arxiv_2408_02517.TriangleCollapse`.)
* Section 4 (`lines 291–304`): `polyhedronBoundaryDeriv_isotropic`,
  `multiPolygonModuliSymplecticForm`, `ker_multiPolygonModuliSymplecticForm_eq_bot`,
  `multiPolygonModuliSymplecticForm_boundaryDeriv_eq_zero`,
  `finrank_quotient_polyhedronBoundaryDeriv_le`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace

/-! ### 1. Polyhedron Tangent Spaces and Differential Boundary Map -/

section PolyhedronTangentSpaces

/-- The Zariski tangent space $T_q(\mathbb{E}^S/\mathcal{E})$ at $q \in \mathbb{E}^S/\mathcal{E}$,
consisting of edge variation maps $s : E \to \mathbb{E}$ orthogonal to each edge $q(e)$ and
satisfying orientation-reversal skew-symmetry, triangle closure, and $1$-cycle closure. -/
def PolyhedronTangentSpace {m : ℕ} (S : SamplePolyhedron m) (q : PolyhedronScheme S) :
    Submodule ℝ (Fin S.surface.numEdges → E3) where
  carrier :=
    {s | (∀ e, ⟪s e, q.1 e⟫_ℝ = 0) ∧
      (∀ e, s (S.surface.rev e) = -s e) ∧
      (∀ t, s (S.surface.tri t 0) + s (S.surface.tri t 1) + s (S.surface.tri t 2) = 0) ∧
      (∀ h : Fin S.surface.numEdges → ℤ, S.surface.IsOneCycle h → ∑ e, (h e : ℝ) • s e = 0)}
  add_mem' {a b} ha hb := by
    refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun t ↦ ?_, fun h hh ↦ ?_⟩
    · simp only [Pi.add_apply, inner_add_left, ha.1 e, hb.1 e, add_zero]
    · simp only [Pi.add_apply, ha.2.1 e, hb.2.1 e, neg_add]
    · simp only [Pi.add_apply]
      calc (a (S.surface.tri t 0) + b (S.surface.tri t 0)) +
            (a (S.surface.tri t 1) + b (S.surface.tri t 1)) +
            (a (S.surface.tri t 2) + b (S.surface.tri t 2))
          = (a (S.surface.tri t 0) + a (S.surface.tri t 1) + a (S.surface.tri t 2)) +
              (b (S.surface.tri t 0) + b (S.surface.tri t 1) + b (S.surface.tri t 2)) := by abel
        _ = 0 + 0 := by rw [ha.2.2.1 t, hb.2.2.1 t]
        _ = 0 := add_zero 0
    · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ha.2.2.2 h hh,
        hb.2.2.2 h hh, add_zero]
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  smul_mem' c {a} ha := by
    refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun t ↦ ?_, fun h hh ↦ ?_⟩
    · simp only [Pi.smul_apply, inner_smul_left, RCLike.conj_to_real, ha.1 e, mul_zero]
    · simp only [Pi.smul_apply, ha.2.1 e, smul_neg]
    · simp only [Pi.smul_apply, ← smul_add, ha.2.2.1 t, smul_zero]
    · simp only [Pi.smul_apply, smul_comm (h _ : ℝ) c, ← Finset.smul_sum, ha.2.2.2 h hh, smul_zero]

/-- Membership characterization for `PolyhedronTangentSpace S q`. -/
theorem mem_polyhedronTangentSpace_iff {m : ℕ} (S : SamplePolyhedron m) (q : PolyhedronScheme S)
    (s : Fin S.surface.numEdges → E3) :
    s ∈ PolyhedronTangentSpace S q ↔
      (∀ e, ⟪s e, q.1 e⟫_ℝ = 0) ∧
      (∀ e, s (S.surface.rev e) = -s e) ∧
      (∀ t, s (S.surface.tri t 0) + s (S.surface.tri t 1) + s (S.surface.tri t 2) = 0) ∧
      (∀ h : Fin S.surface.numEdges → ℤ, S.surface.IsOneCycle h → ∑ e, (h e : ℝ) • s e = 0) :=
  Iff.rfl

@[simp, grind =]
theorem PolyhedronTangentSpace.inner_apply {m : ℕ} (S : SamplePolyhedron m)
    (q : PolyhedronScheme S) (s : PolyhedronTangentSpace S q) (e : Fin S.surface.numEdges) :
    ⟪s.1 e, q.1 e⟫_ℝ = 0 := s.2.1 e

@[simp, grind =]
theorem PolyhedronTangentSpace.rev_apply {m : ℕ} (S : SamplePolyhedron m)
    (q : PolyhedronScheme S) (s : PolyhedronTangentSpace S q) (e : Fin S.surface.numEdges) :
    s.1 (S.surface.rev e) = -s.1 e := s.2.2.1 e

@[simp, grind =]
theorem PolyhedronTangentSpace.tri_sum {m : ℕ} (S : SamplePolyhedron m)
    (q : PolyhedronScheme S) (s : PolyhedronTangentSpace S q) (t : Fin S.surface.numTris) :
    s.1 (S.surface.tri t 0) + s.1 (S.surface.tri t 1) + s.1 (S.surface.tri t 2) = 0 :=
  s.2.2.2.1 t

/-- Every tangent vector in `PolyhedronTangentSpace S q` pairs to zero with every $1$-cycle. -/
theorem PolyhedronTangentSpace.oneCycle_sum {m : ℕ} (S : SamplePolyhedron m)
    (q : PolyhedronScheme S) (s : PolyhedronTangentSpace S q)
    {h : Fin S.surface.numEdges → ℤ} (hh : S.surface.IsOneCycle h) :
    ∑ e, (h e : ℝ) • s.1 e = 0 :=
  s.2.2.2.2 h hh

/-- An edge variation map `s` belongs to `PolyhedronTangentSpace S q` iff it is pointwise
orthogonal to `q` and arises as the coboundary of a vertex variation map
`w : Fin S.surface.numVerts → E3`. -/
theorem mem_polyhedronTangentSpace_iff_exists_vertexMap {m : ℕ} (S : SamplePolyhedron m)
    (q : PolyhedronScheme S) (s : Fin S.surface.numEdges → E3) :
    s ∈ PolyhedronTangentSpace S q ↔
      (∀ e, ⟪s e, q.1 e⟫_ℝ = 0) ∧
      ∃ w : Fin S.surface.numVerts → E3, ∀ e, s e = w (S.surface.dst e) - w (S.surface.src e) := by
  constructor
  · rintro ⟨horth, hrev, _, hcyc⟩
    exact ⟨horth, S.surface.exists_vertexMap_of_forall_isOneCycle hrev hcyc⟩
  · rintro ⟨horth, w, hw⟩
    refine ⟨horth, fun e ↦ ?_, fun t ↦ ?_, fun h hh ↦ ?_⟩
    · rw [hw (S.surface.rev e), hw e, S.surface.dst_rev, S.surface.src_rev, neg_sub]
    · have h01 : S.surface.dst (S.surface.tri t 0) = S.surface.src (S.surface.tri t 1) :=
        S.surface.tri_closed t 0
      have h12 : S.surface.dst (S.surface.tri t 1) = S.surface.src (S.surface.tri t 2) :=
        S.surface.tri_closed t 1
      have h20 : S.surface.dst (S.surface.tri t 2) = S.surface.src (S.surface.tri t 0) :=
        S.surface.tri_closed t 2
      rw [hw (S.surface.tri t 0), hw (S.surface.tri t 1), hw (S.surface.tri t 2), h01, h12, h20]
      abel
    · simp_rw [hw]
      exact S.surface.isOneCycle_coboundary_sum_zero w hh

/-- The differential boundary map
$d\delta : T_q(\mathbb{E}^S/\mathcal{E}) \to T_{\delta(q)}(\mathbb{E}^{\mathbf{P}}/\mathcal{E})$
restricting a polyhedron tangent vector to its boundary components. -/
def polyhedronBoundaryDeriv {m : ℕ} (S : SamplePolyhedron m) (q : PolyhedronScheme S) :
    PolyhedronTangentSpace S q →ₗ[ℝ]
      MultiPolygonTangentSpace S.bdryPolygon (polyhedronBoundaryMap S q) where
  toFun s :=
    ⟨fun i j ↦ s.1 ((S.surface.bdry i)[j]),
      fun i ↦ ⟨fun j ↦ s.2.1 ((S.surface.bdry i)[j]),
        S.surface.isOneCycle_bdry_sum_zero s.2.2.2.2 i⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[grind =]
theorem polyhedronBoundaryDeriv_apply {m : ℕ} (S : SamplePolyhedron m) (q : PolyhedronScheme S)
    (s : PolyhedronTangentSpace S q) (i : Fin m) (j : Fin (S.surface.bdry i).length) :
    (polyhedronBoundaryDeriv S q s).1 i j = s.1 ((S.surface.bdry i)[j]) := rfl

end PolyhedronTangentSpaces

/-! ### 2. Infinitesimal Rigidity of Nondegenerate Triangles and Theorem 4.1 -/

section TriangleRigidityAndIsotropy

/-- Two edges $q_1, q_2$ of a nondegenerate Euclidean triangle have nonzero cross product. -/
theorem nondegenerate_triangle_cross3_ne_zero {q₁ q₂ q₃ : E3}
    (hqsum : q₁ + q₂ + q₃ = 0) (hpos₁ : 0 < ‖q₁‖)
    (htri₁ : ‖q₁‖ < ‖q₂‖ + ‖q₃‖) (htri₂ : ‖q₂‖ < ‖q₃‖ + ‖q₁‖)
    (htri₃ : ‖q₃‖ < ‖q₁‖ + ‖q₂‖) :
    cross3 q₁ q₂ ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := exists_smul_eq_of_cross3_eq_zero (norm_ne_zero_iff.mp hpos₁.ne') h0
  have hq₃ : q₃ = (-(1 + c)) • q₁ := by
    rw [eq_neg_of_add_eq_zero_right hqsum, hc]; module
  have hn₂ : ‖q₂‖ = |c| * ‖q₁‖ := by rw [hc, norm_smul, Real.norm_eq_abs]
  have hn₃ : ‖q₃‖ = |1 + c| * ‖q₁‖ := by rw [hq₃, norm_smul, Real.norm_eq_abs, abs_neg]
  rw [hn₂, hn₃] at htri₁ htri₂ htri₃
  rcases le_or_gt 0 c with hc0 | hc0
  · rw [abs_of_nonneg hc0, abs_of_nonneg (by linarith)] at htri₃; nlinarith
  · rcases le_or_gt c (-1) with hcm1 | hcm1
    · rw [abs_of_neg hc0, abs_of_nonpos (by linarith)] at htri₂; nlinarith
    · rw [abs_of_neg hc0, abs_of_pos (by linarith)] at htri₁; nlinarith

private theorem eq_of_inner_span_triple_eq {q₁ q₂ x y : E3}
    (hn : cross3 q₁ q₂ ≠ 0)
    (hx₁ : ⟪x, q₁⟫_ℝ = ⟪y, q₁⟫_ℝ) (hx₂ : ⟪x, q₂⟫_ℝ = ⟪y, q₂⟫_ℝ)
    (hxn : ⟪x, cross3 q₁ q₂⟫_ℝ = ⟪y, cross3 q₁ q₂⟫_ℝ) :
    x = y := by
  have hd₁ : ⟪x - y, q₁⟫_ℝ = 0 := by rw [inner_sub_left, hx₁, sub_self]
  have hd₂ : ⟪x - y, q₂⟫_ℝ = 0 := by rw [inner_sub_left, hx₂, sub_self]
  have hdn : ⟪x - y, cross3 q₁ q₂⟫_ℝ = 0 := by rw [inner_sub_left, hxn, sub_self]
  have hcross : cross3 (cross3 q₁ q₂) (x - y) = 0 := by
    rw [cross3_anticomm, cross3_cross3, hd₂, hd₁, zero_smul, zero_smul, sub_zero, neg_zero]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_cross3_eq_zero hn hcross
  rw [hc, inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at hdn
  have hnn : ⟪cross3 q₁ q₂, cross3 q₁ q₂⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hsub : x - y = 0 := by rw [hc, hdn.resolve_right hnn, zero_smul]
  exact sub_eq_zero.mp hsub

/-- Any infinitesimal edge deformation $(s_1, s_2, s_3)$ of a nondegenerate Euclidean triangle
$(q_1, q_2, q_3)$ is an infinitesimal rotation $s_r = a \times q_r$. -/
theorem nondegenerate_triangle_tangent_exists_cross3 {q₁ q₂ q₃ s₁ s₂ s₃ : E3}
    (hqsum : q₁ + q₂ + q₃ = 0) (hpos₁ : 0 < ‖q₁‖)
    (htri₁ : ‖q₁‖ < ‖q₂‖ + ‖q₃‖) (htri₂ : ‖q₂‖ < ‖q₃‖ + ‖q₁‖)
    (htri₃ : ‖q₃‖ < ‖q₁‖ + ‖q₂‖)
    (hs₁ : ⟪s₁, q₁⟫_ℝ = 0) (hs₂ : ⟪s₂, q₂⟫_ℝ = 0) (hs₃ : ⟪s₃, q₃⟫_ℝ = 0)
    (hssum : s₁ + s₂ + s₃ = 0) :
    ∃ a : E3, s₁ = cross3 a q₁ ∧ s₂ = cross3 a q₂ ∧ s₃ = cross3 a q₃ := by
  let n := cross3 q₁ q₂
  have hn_ne : n ≠ 0 := nondegenerate_triangle_cross3_ne_zero hqsum hpos₁ htri₁ htri₂ htri₃
  have hnn : ⟪n, n⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn_ne)
  have hq₃ : q₃ = -(q₁ + q₂) := eq_neg_of_add_eq_zero_right hqsum
  have hs₃' : s₃ = -(s₁ + s₂) := eq_neg_of_add_eq_zero_right hssum
  have hskew12 : ⟪s₁, q₂⟫_ℝ = -⟪s₂, q₁⟫_ℝ := by
    have h0 := hs₃
    rw [hq₃, hs₃', inner_neg_left, inner_neg_right, neg_neg, inner_add_left, inner_add_right,
      inner_add_right, hs₁, hs₂, zero_add, add_zero] at h0
    linarith
  have hqn₁ : ⟪q₁, n⟫_ℝ = 0 := inner_cross3_left q₁ q₂
  have hqn₂ : ⟪q₂, n⟫_ℝ = 0 := inner_cross3_right q₁ q₂
  have hnq₁ : ⟪n, q₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hqn₁
  have hnq₂ : ⟪n, q₂⟫_ℝ = 0 := by rw [real_inner_comm]; exact hqn₂
  have hlag : ⟪n, n⟫_ℝ = ⟪q₁, q₁⟫_ℝ * ⟪q₂, q₂⟫_ℝ - ⟪q₁, q₂⟫_ℝ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact norm_cross3_sq q₁ q₂
  let a : E3 := (1 / ⟪n, n⟫_ℝ) • (-⟪s₁, n⟫_ℝ • q₂ + ⟪s₂, n⟫_ℝ • q₁ + ⟪s₁, q₂⟫_ℝ • n)
  have hs1eq : s₁ = cross3 a q₁ := by
    have hca1 : ⟪n, n⟫_ℝ • cross3 a q₁ =
        ⟪s₁, q₂⟫_ℝ • (⟪q₁, q₁⟫_ℝ • q₂ - ⟪q₁, q₂⟫_ℝ • q₁) + ⟪s₁, n⟫_ℝ • n := by
      dsimp only [a]
      rw [cross3_smul_left, smul_smul, mul_one_div_cancel hnn, one_smul]
      simp only [cross3_add_left, cross3_smul_left, cross3_self, smul_zero, add_zero]
      have hnq1 : cross3 n q₁ = ⟪q₁, q₁⟫_ℝ • q₂ - ⟪q₁, q₂⟫_ℝ • q₁ := by
        dsimp only [n]; rw [cross3_anticomm, cross3_cross3, neg_sub]
      rw [cross3_anticomm q₂ q₁, hnq1]; module
    have hsm1 : ⟪n, n⟫_ℝ • s₁ = ⟪n, n⟫_ℝ • cross3 a q₁ := by
      apply eq_of_inner_span_triple_eq hn_ne
      · rw [hca1, inner_smul_left, inner_add_left, inner_smul_left, inner_sub_left,
          inner_smul_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
          hs₁, hnq₁, real_inner_comm q₂ q₁]; ring
      · rw [hca1, inner_smul_left, inner_add_left, inner_smul_left, inner_sub_left,
          inner_smul_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
          hnq₂, hlag]; ring
      · rw [hca1, inner_smul_left, inner_add_left, inner_smul_left, inner_sub_left,
          inner_smul_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
          hqn₁, hqn₂]; ring
    exact smul_right_injective E3 hnn hsm1
  have hs2eq : s₂ = cross3 a q₂ := by
    have hca2 : ⟪n, n⟫_ℝ • cross3 a q₂ =
        ⟪s₂, q₁⟫_ℝ • (⟪q₂, q₂⟫_ℝ • q₁ - ⟪q₁, q₂⟫_ℝ • q₂) + ⟪s₂, n⟫_ℝ • n := by
      dsimp only [a]
      rw [cross3_smul_left, smul_smul, mul_one_div_cancel hnn, one_smul]
      simp only [cross3_add_left, cross3_smul_left, cross3_self, smul_zero, zero_add]
      have hnq2 : cross3 n q₂ = -(⟪q₂, q₂⟫_ℝ • q₁ - ⟪q₁, q₂⟫_ℝ • q₂) := by
        dsimp only [n]; rw [cross3_anticomm, cross3_cross3, real_inner_comm q₂ q₁]
      rw [hnq2, hskew12]; module
    have hsm2 : ⟪n, n⟫_ℝ • s₂ = ⟪n, n⟫_ℝ • cross3 a q₂ := by
      apply eq_of_inner_span_triple_eq hn_ne
      · rw [hca2, inner_smul_left, inner_add_left, inner_smul_left, inner_sub_left,
          inner_smul_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
          hnq₁, hlag, real_inner_comm q₂ q₁]; ring
      · rw [hca2, inner_smul_left, inner_add_left, inner_smul_left, inner_sub_left,
          inner_smul_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
          hs₂, hnq₂]; ring
      · rw [hca2, inner_smul_left, inner_add_left, inner_smul_left, inner_sub_left,
          inner_smul_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
          hqn₁, hqn₂]; ring
    exact smul_right_injective E3 hnn hsm2
  refine ⟨a, hs1eq, hs2eq, ?_⟩
  rw [hs₃', hq₃, hs1eq, hs2eq, ← cross3_add_right, ← neg_one_smul ℝ (q₁ + q₂),
    cross3_smul_right, neg_one_smul]

private theorem det3_cross3_div_norm_sq (a u v : E3) (hu : 0 < ‖u‖) (hv : ⟪v, u⟫_ℝ = 0) :
    det3 (cross3 a u) v u / (‖u‖ ^ 2) = ⟪a, v⟫_ℝ := by
  have huv : ⟪u, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv
  have hdet : det3 (cross3 a u) v u = ‖u‖ ^ 2 * ⟪a, v⟫_ℝ := by
    rw [det3_swap₂₃, det3_eq_inner_cross3, cross3_anticomm (cross3 a u) u, cross3_cross3,
      inner_neg_left, inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, huv, mul_zero, sub_zero, neg_neg, real_inner_self_eq_norm_sq]
  rw [hdet, mul_div_cancel_left₀ _ (pow_ne_zero 2 hu.ne')]

/-- The symplectic contribution of any two tangent deformations of a nondegenerate Euclidean
triangle vanishes identically. -/
theorem nondegenerate_triangle_symplectic_sum_zero {q₁ q₂ q₃ s₁ s₂ s₃ s'₁ s'₂ s'₃ : E3}
    (hqsum : q₁ + q₂ + q₃ = 0)
    (hpos₁ : 0 < ‖q₁‖) (hpos₂ : 0 < ‖q₂‖) (hpos₃ : 0 < ‖q₃‖)
    (htri₁ : ‖q₁‖ < ‖q₂‖ + ‖q₃‖) (htri₂ : ‖q₂‖ < ‖q₃‖ + ‖q₁‖)
    (htri₃ : ‖q₃‖ < ‖q₁‖ + ‖q₂‖)
    (hs₁ : ⟪s₁, q₁⟫_ℝ = 0) (hs₂ : ⟪s₂, q₂⟫_ℝ = 0) (hs₃ : ⟪s₃, q₃⟫_ℝ = 0)
    (hssum : s₁ + s₂ + s₃ = 0)
    (hs'₁ : ⟪s'₁, q₁⟫_ℝ = 0) (hs'₂ : ⟪s'₂, q₂⟫_ℝ = 0) (hs'₃ : ⟪s'₃, q₃⟫_ℝ = 0)
    (hs'sum : s'₁ + s'₂ + s'₃ = 0) :
    det3 s₁ s'₁ q₁ / (‖q₁‖ ^ 2) + det3 s₂ s'₂ q₂ / (‖q₂‖ ^ 2) +
      det3 s₃ s'₃ q₃ / (‖q₃‖ ^ 2) = 0 := by
  obtain ⟨a, ha₁, ha₂, ha₃⟩ :=
    nondegenerate_triangle_tangent_exists_cross3 hqsum hpos₁ htri₁ htri₂ htri₃
      hs₁ hs₂ hs₃ hssum
  rw [ha₁, ha₂, ha₃,
    det3_cross3_div_norm_sq a q₁ s'₁ hpos₁ hs'₁,
    det3_cross3_div_norm_sq a q₂ s'₂ hpos₂ hs'₂,
    det3_cross3_div_norm_sq a q₃ s'₃ hpos₃ hs'₃,
    ← inner_add_right, ← inner_add_right, hs'sum, inner_zero_right]

private theorem det3_neg_all (u v w : E3) : det3 (-u) (-v) (-w) = -det3 u v w := by
  have h1 : cross3 (-u) (-v) = cross3 u v := by ext i; simp [cross3_def]
  rw [det3_eq_inner_cross3, det3_eq_inner_cross3, h1, inner_neg_right]

private theorem list_count_mul_sum {n : ℕ} (L : List (Fin n)) (f : Fin n → ℝ) :
    (∑ e : Fin n, (L.count e : ℝ) * f e) = ∑ j : Fin L.length, f (L[j]) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih,
      List.length_cons, Fin.sum_univ_succ]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro e _ hex
      have hbeq : (x == e) = false := beq_eq_false_iff_ne.mpr hex.symm
      simp [hbeq]
    · intro h; exact (h (Finset.mem_univ x)).elim

/-- The differential boundary map
$d\delta : T_q(\mathbb{E}^S/\mathcal{E}) \to T_{\delta(q)}(\mathbb{E}^{\mathbf{P}}/\mathcal{E})$
is isotropic with respect to the canonical skew-symmetric $2$-form $\omega_{\delta(q)}$. -/
theorem polyhedronBoundaryDeriv_isotropic {m : ℕ} (S : SamplePolyhedron m)
    (q : PolyhedronScheme S) (s s' : PolyhedronTangentSpace S q) :
    multiPolygonSymplecticForm S.bdryPolygon (polyhedronBoundaryMap S q)
      (polyhedronBoundaryDeriv S q s) (polyhedronBoundaryDeriv S q s') = 0 := by
  let Φ : Fin S.surface.numEdges → ℝ := fun e ↦
    det3 (s.1 e) (s'.1 e) (q.1 e) / (S.len e ^ 2)
  have hΦ_rev : ∀ e : Fin S.surface.numEdges, Φ (S.surface.rev e) = -Φ e := fun e ↦ by
    dsimp only [Φ]
    rw [s.2.2.1 e, s'.2.2.1 e, q.2.2.1 e, S.len_rev e, det3_neg_all, neg_div]
  have hrev_bij : Function.Bijective S.surface.rev :=
    Function.bijective_iff_has_inverse.mpr ⟨S.surface.rev, S.surface.rev_rev, S.surface.rev_rev⟩
  have hsum_zero : ∑ e : Fin S.surface.numEdges, Φ e = 0 := by
    have h1 : (∑ e : Fin S.surface.numEdges, Φ e) =
        ∑ e : Fin S.surface.numEdges, Φ (S.surface.rev e) :=
      (Fintype.sum_bijective S.surface.rev hrev_bij _ _ fun _ ↦ rfl).symm
    simp_rw [hΦ_rev, Finset.sum_neg_distrib] at h1
    linarith
  have hcount : ∀ e : Fin S.surface.numEdges,
      Φ e = ((∑ t : Fin S.surface.numTris, ∑ k : Fin 3,
        if S.surface.tri t k = e then (1 : ℝ) else 0) +
        (∑ i : Fin m, (((S.surface.bdry i).map S.surface.rev).count e : ℝ))) * Φ e := fun e ↦ by
    have hc := S.surface.oriented_edge_count e
    have hcR : ((∑ t : Fin S.surface.numTris, ∑ k : Fin 3,
        if S.surface.tri t k = e then (1 : ℝ) else 0) +
        (∑ i : Fin m, (((S.surface.bdry i).map S.surface.rev).count e : ℝ))) = (1 : ℝ) := by
      exact_mod_cast hc
    rw [hcR, one_mul]
  have htri_sum :
      (∑ e : Fin S.surface.numEdges,
        (∑ t : Fin S.surface.numTris, ∑ k : Fin 3,
          if S.surface.tri t k = e then (1 : ℝ) else 0) * Φ e) = 0 := by
    have hswap :
        (∑ e : Fin S.surface.numEdges,
          (∑ t : Fin S.surface.numTris, ∑ k : Fin 3,
            if S.surface.tri t k = e then (1 : ℝ) else 0) * Φ e) =
        ∑ t : Fin S.surface.numTris,
          (Φ (S.surface.tri t 0) + Φ (S.surface.tri t 1) + Φ (S.surface.tri t 2)) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_comm]
      have h012 : ∀ k : Fin 3,
          (∑ e : Fin S.surface.numEdges, (if S.surface.tri t k = e then (1 : ℝ) else 0) * Φ e) =
            Φ (S.surface.tri t k) := fun k ↦ by
        rw [Finset.sum_eq_single (S.surface.tri t k)]
        · simp
        · intro e _ he; simp [he.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [h012]
      rw [Fin.sum_univ_three, add_assoc]
    rw [hswap]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hlen_eq : ∀ k : Fin 3, ‖q.1 (S.surface.tri t k)‖ = S.len (S.surface.tri t k) :=
      fun k ↦ q.norm_apply _
    have ht0 := S.tri_ineq t 0
    have ht1 := S.tri_ineq t 1
    have ht2 := S.tri_ineq t 2
    dsimp only [Φ]
    rw [← hlen_eq 0, ← hlen_eq 1, ← hlen_eq 2]
    refine nondegenerate_triangle_symplectic_sum_zero (q.2.2.2.1 t) ?_ ?_ ?_ ?_ ?_ ?_
      (s.2.1 _) (s.2.1 _) (s.2.1 _) (s.2.2.2.1 t)
      (s'.2.1 _) (s'.2.1 _) (s'.2.1 _) (s'.2.2.2.1 t)
    · rw [hlen_eq 0]; exact S.len_pos _
    · rw [hlen_eq 1]; exact S.len_pos _
    · rw [hlen_eq 2]; exact S.len_pos _
    · rw [hlen_eq 0, hlen_eq 1, hlen_eq 2]; exact ht0
    · rw [hlen_eq 0, hlen_eq 1, hlen_eq 2]; exact ht1
    · rw [hlen_eq 0, hlen_eq 1, hlen_eq 2]; exact ht2
  have hbdry_sum :
      (∑ e : Fin S.surface.numEdges,
        (∑ i : Fin m, (((S.surface.bdry i).map S.surface.rev).count e : ℝ)) * Φ e) =
      -multiPolygonSymplecticForm S.bdryPolygon (polyhedronBoundaryMap S q)
        (polyhedronBoundaryDeriv S q s) (polyhedronBoundaryDeriv S q s') := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, multiPolygonSymplecticForm_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [list_count_mul_sum ((S.surface.bdry i).map S.surface.rev) Φ, polygonSymplecticForm_apply,
      ← Finset.sum_neg_distrib]
    have hlen : ((S.surface.bdry i).map S.surface.rev).length = (S.surface.bdry i).length :=
      List.length_map _
    refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp only [Finset.mem_univ]) fun j _ ↦ ?_
    have hget : ((S.surface.bdry i).map S.surface.rev)[j.1]'j.2 =
        S.surface.rev ((S.surface.bdry i)[(finCongr hlen j).1]'(finCongr hlen j).2) :=
      List.getElem_map _
    change Φ (((S.surface.bdry i).map S.surface.rev)[j.1]'j.2) = _
    rw [hget, hΦ_rev]; rfl
  have hdecomp : (∑ e : Fin S.surface.numEdges, Φ e) =
      (∑ e : Fin S.surface.numEdges,
        (∑ t : Fin S.surface.numTris, ∑ k : Fin 3,
          if S.surface.tri t k = e then (1 : ℝ) else 0) * Φ e) +
      (∑ e : Fin S.surface.numEdges,
        (∑ i : Fin m, (((S.surface.bdry i).map S.surface.rev).count e : ℝ)) * Φ e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    conv_lhs => rw [hcount e]
    ring
  rw [hsum_zero, htri_sum, hbdry_sum, zero_add] at hdecomp; linarith

private theorem finrank_dual_space (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] : Module.finrank ℝ (V →ₗ[ℝ] ℝ) = Module.finrank ℝ V := by
  rw [Module.finrank_eq_card_basis (Module.finBasis ℝ V).dualBasis, Fintype.card_fin]

private def dualRestrictSubmodule {V : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) :
    (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (W →ₗ[ℝ] ℝ) where
  toFun f := f.comp W.subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dualRestrictSubmodule_surjective {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) : Function.Surjective (dualRestrictSubmodule W) := by
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  intro g; refine ⟨g.comp (W.projectionOnto W' hW'), ?_⟩
  ext w; simp [dualRestrictSubmodule, Submodule.projectionOnto_apply_left hW' w]

/-- The canonical skew-symmetric $2$-form $\omega_{\mathbf{p}}$ descended from
$T_{\mathbf{p}}(\mathbb{E}^{\mathbf{P}}/\mathcal{E})$ to the quotient moduli tangent space
$T_{\mathbf{p}}(\mathbb{E}^{\mathbf{P}}/\mathcal{E}) /
T_{\mathbf{p}}(\mathrm{SO}(3)^m \mathbf{p})$. -/
noncomputable def multiPolygonModuliSymplecticForm {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) :
    (MultiPolygonTangentSpace P p ⧸ multiSO3OrbitTangentSpace P p) →ₗ[ℝ]
      (MultiPolygonTangentSpace P p ⧸ multiSO3OrbitTangentSpace P p) →ₗ[ℝ] ℝ :=
  let T := MultiPolygonTangentSpace P p
  let K := multiSO3OrbitTangentSpace P p
  let Q := T ⧸ K
  let ω : T →ₗ[ℝ] T →ₗ[ℝ] ℝ := multiPolygonSymplecticForm P p
  have hkerω : LinearMap.ker ω = K := ker_multiPolygonSymplecticForm_eq_so3Orbit P p
  have hright_ker : ∀ x : T, K ≤ LinearMap.ker (ω x) := fun x k hk ↦ by
    rw [← hkerω, LinearMap.mem_ker] at hk
    rw [LinearMap.mem_ker]
    change ω x k = 0
    rw [multiPolygonSymplecticForm_skew, congrArg (fun f ↦ f x) hk, LinearMap.zero_apply, neg_zero]
  let ω₁ : T →ₗ[ℝ] (Q →ₗ[ℝ] ℝ) :=
    { toFun := fun x ↦ Submodule.liftQ K (ω x) (hright_ker x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun u ↦ Submodule.Quotient.induction_on K u fun y ↦ by
        change ω (x₁ + x₂) y = ω x₁ y + ω x₂ y; rw [map_add, LinearMap.add_apply]
      map_smul' := fun c x ↦ LinearMap.ext fun u ↦ Submodule.Quotient.induction_on K u fun y ↦ by
        change ω (c • x) y = c • ω x y; rw [map_smul, LinearMap.smul_apply] }
  have hleft_ker : K ≤ LinearMap.ker ω₁ := fun k hk ↦ by
    rw [← hkerω, LinearMap.mem_ker] at hk
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun u ↦ Submodule.Quotient.induction_on K u fun y ↦ ?_
    change ω k y = 0
    exact congrArg (fun f ↦ f y) hk
  Submodule.liftQ K ω₁ hleft_ker

/-- Evaluating `multiPolygonModuliSymplecticForm` on quotient representatives recovers
`multiPolygonSymplecticForm`. -/
@[simp, grind =]
theorem multiPolygonModuliSymplecticForm_mk {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) (t t' : MultiPolygonTangentSpace P p) :
    multiPolygonModuliSymplecticForm P p
      (Submodule.Quotient.mk t) (Submodule.Quotient.mk t') =
      multiPolygonSymplecticForm P p t t' := rfl

/-- The descended symplectic form `multiPolygonModuliSymplecticForm` is nondegenerate on the
quotient moduli tangent space. -/
theorem ker_multiPolygonModuliSymplecticForm_eq_bot {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) :
    LinearMap.ker (multiPolygonModuliSymplecticForm P p) = ⊥ := by
  let K := multiSO3OrbitTangentSpace P p
  have hkerω : LinearMap.ker (multiPolygonSymplecticForm P p) = K :=
    ker_multiPolygonSymplecticForm_eq_so3Orbit P p
  rw [Submodule.eq_bot_iff]
  intro u
  refine Submodule.Quotient.induction_on K u fun x hx ↦ (Submodule.Quotient.mk_eq_zero K).mpr ?_
  rw [LinearMap.mem_ker] at hx
  rw [← hkerω, LinearMap.mem_ker]
  ext y
  exact congrArg (fun f ↦ f (Submodule.mkQ K y)) hx

/-- The image of $d\delta$ in the quotient polygon moduli tangent space is isotropic for the
descended nondegenerate symplectic form `multiPolygonModuliSymplecticForm`. -/
theorem multiPolygonModuliSymplecticForm_boundaryDeriv_eq_zero {m : ℕ} (S : SamplePolyhedron m)
    (q : PolyhedronScheme S) (s s' : PolyhedronTangentSpace S q) :
    let K := multiSO3OrbitTangentSpace S.bdryPolygon (polyhedronBoundaryMap S q)
    multiPolygonModuliSymplecticForm S.bdryPolygon (polyhedronBoundaryMap S q)
      (Submodule.mkQ K (polyhedronBoundaryDeriv S q s))
      (Submodule.mkQ K (polyhedronBoundaryDeriv S q s')) = 0 :=
  polyhedronBoundaryDeriv_isotropic S q s s'

/-- On the quotient of the boundary polygon tangent space by the $\mathrm{SO}(3)^m$-orbit tangent
space, the image of $d\delta$ has dimension at most half the dimension of the quotient. -/
theorem finrank_quotient_polyhedronBoundaryDeriv_le {m : ℕ} (S : SamplePolyhedron m)
    (q : PolyhedronScheme S) :
    let T := MultiPolygonTangentSpace S.bdryPolygon (polyhedronBoundaryMap S q)
    let K := multiSO3OrbitTangentSpace S.bdryPolygon (polyhedronBoundaryMap S q)
    let Q := T ⧸ K
    let I := Submodule.map (Submodule.mkQ K) (LinearMap.range (polyhedronBoundaryDeriv S q))
    2 * Module.finrank ℝ I ≤ Module.finrank ℝ Q := by
  intro T K Q I
  let ωQ : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ :=
    multiPolygonModuliSymplecticForm S.bdryPolygon (polyhedronBoundaryMap S q)
  have hωQ_inj : LinearMap.ker ωQ = ⊥ :=
    ker_multiPolygonModuliSymplecticForm_eq_bot S.bdryPolygon (polyhedronBoundaryMap S q)
  let Ψ : I →ₗ[ℝ] (Q →ₗ[ℝ] ℝ) := ωQ.comp I.subtype
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    have hu0 : u.1 ∈ LinearMap.ker ωQ := hu; rw [hωQ_inj, Submodule.mem_bot] at hu0
    exact Subtype.ext hu0
  have hrange_le : LinearMap.range Ψ ≤ LinearMap.ker (dualRestrictSubmodule I) := by
    rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]; ext v
    rcases Submodule.mem_map.mp u.2 with ⟨tx, ⟨s, rfl⟩, hux⟩
    rcases Submodule.mem_map.mp v.2 with ⟨ty, ⟨s', rfl⟩, hvy⟩
    change ωQ u.1 v.1 = 0; rw [← hux, ← hvy]; exact polyhedronBoundaryDeriv_isotropic S q s s'
  have hrk := LinearMap.finrank_range_add_finrank_ker (dualRestrictSubmodule I)
  rw [LinearMap.range_eq_top.mpr (dualRestrictSubmodule_surjective I), finrank_top,
    finrank_dual_space I, finrank_dual_space Q] at hrk
  have hI_le_ker :
      Module.finrank ℝ I ≤ Module.finrank ℝ (LinearMap.ker (dualRestrictSubmodule I)) :=
    ((LinearEquiv.ofInjective Ψ hΨ_inj).finrank_eq).trans_le (Submodule.finrank_mono hrange_le)
  omega

end TriangleRigidityAndIsotropy

/-! ### 3. Concrete Non-Vacuity Witness: Unit Regular Triangular Prism -/

section Witnesses

/-- Oriented genus-$3$ graph surface of a regular triangular prism with its two triangular bases
retained and its three rectangular lateral faces removed as boundary components. -/
def unitPrismSurface : OrientedGraphSurface 3 where
  numVerts := 6
  numEdges := 18
  numTris := 2
  rev e := ⟨(e.1 + 9) % 18, Nat.mod_lt _ (by omega)⟩
  rev_rev e := by fin_cases e <;> decide
  rev_ne e := by fin_cases e <;> decide
  src e := ![0, 1, 2, 3, 5, 4, 0, 1, 2, 1, 2, 0, 5, 4, 3, 3, 4, 5] e
  dst e := ![1, 2, 0, 5, 4, 3, 3, 4, 5, 0, 1, 2, 3, 5, 4, 0, 1, 2] e
  src_rev e := by fin_cases e <;> decide
  tri t k := match t, k with
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩ => 2
    | ⟨1, _⟩, ⟨0, _⟩ => 3 | ⟨1, _⟩, ⟨1, _⟩ => 4 | ⟨1, _⟩, ⟨2, _⟩ => 5
  tri_closed t k := by fin_cases t <;> fin_cases k <;> decide
  bdry i := match i with
    | ⟨0, _⟩ => [0, 7, 5, 15]
    | ⟨1, _⟩ => [1, 8, 4, 16]
    | ⟨2, _⟩ => [2, 6, 3, 17]
  bdry_nonempty i := by fin_cases i <;> decide
  bdry_closed i j := by fin_cases i <;> fin_cases j <;> decide
  oriented_edge_count e := by fin_cases e <;> decide

/-- Unit-edge-length $3$-boundary sample polyhedron on `unitPrismSurface`. -/
def unitPrismPolyhedron : SamplePolyhedron 3 where
  surface := unitPrismSurface
  len _ := 1
  len_pos _ := zero_lt_one
  len_rev _ := rfl
  tri_ineq _ _ := by norm_num
  bdry_nondeg i _ := by
    have hlen : (unitPrismSurface.bdry i).length = 4 := by fin_cases i <;> decide
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen, nsmul_eq_mul, mul_one]
    norm_num

/-- Every boundary component of `unitPrismPolyhedron` is `rhombusSamplePolygon`. -/
theorem unitPrismPolyhedron_bdryPolygon (i : Fin 3) :
    unitPrismPolyhedron.bdryPolygon i = rhombusSamplePolygon := by
  have hlen : (unitPrismPolyhedron.surface.bdry i).length = 4 := by
    fin_cases i <;> decide
  ext
  · exact hlen
  · refine Function.hfunext (by simp [hlen]) fun _ _ _ ↦ ?_
    exact heq_of_eq rfl

/-- Standard $3\mathrm{D}$ vertex coordinates of the unit regular triangular prism in $\mathbb{E}$,
with bottom equilateral triangle in $\{z = 0\}$ and top equilateral triangle in $\{z = 1\}$. -/
noncomputable def unitPrismVertex (u : Fin 6) : E3 :=
  match u with
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![1 / 2, √3 / 2, 0]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, 0, 1]
  | ⟨4, _⟩ => WithLp.toLp 2 ![1, 0, 1]
  | ⟨5, _⟩ => WithLp.toLp 2 ![1 / 2, √3 / 2, 1]

/-- Every half-edge of `unitPrismSurface` has Euclidean length $1$ under `unitPrismVertex`. -/
theorem unitPrismVertex_dist (e : Fin 18) :
    dist (unitPrismVertex (unitPrismSurface.src e))
      (unitPrismVertex (unitPrismSurface.dst e)) = 1 := by
  have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq_goal : ∀ u v : Fin 6,
      ∑ i : Fin 3, dist ((unitPrismVertex u).ofLp i) ((unitPrismVertex v).ofLp i) ^ 2 = 1 →
      dist (unitPrismVertex u) (unitPrismVertex v) = 1 := fun u v h ↦ by
    rw [EuclideanSpace.dist_eq, h, Real.sqrt_one]
  have hpair : ∀ p ∈ ([(0, 1), (1, 2), (2, 0), (3, 5), (5, 4), (4, 3),
      (0, 3), (1, 4), (2, 5), (1, 0), (2, 1), (0, 2),
      (5, 3), (4, 5), (3, 4), (3, 0), (4, 1), (5, 2)] : List (Fin 6 × Fin 6)),
      dist (unitPrismVertex p.1) (unitPrismVertex p.2) = 1 := by
    rintro ⟨u, v⟩ hp
    apply hsq_goal
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Fin.sum_univ_three, unitPrismVertex, Real.dist_eq, sq_abs,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [hsq]
  refine hpair (unitPrismSurface.src e, unitPrismSurface.dst e) ?_
  fin_cases e <;> decide

/-- Three-dimensional Euclidean realization of `unitPrismPolyhedron` in
`PolyhedronScheme unitPrismPolyhedron`. -/
noncomputable def unitPrismScheme : PolyhedronScheme unitPrismPolyhedron :=
  ⟨fun e ↦ unitPrismVertex (unitPrismSurface.dst e) - unitPrismVertex (unitPrismSurface.src e),
    (polyhedronScheme_iff_exists_vertexMap unitPrismPolyhedron _).mpr
      ⟨unitPrismVertex, fun _ ↦ rfl, unitPrismVertex_dist⟩⟩

/-- Nonzero tangent vector in `PolyhedronTangentSpace unitPrismPolyhedron unitPrismScheme` induced
by an infinitesimal rotation around the vertical axis $(0, 0, 1)$. -/
noncomputable def unitPrismTangentVec :
    PolyhedronTangentSpace unitPrismPolyhedron unitPrismScheme :=
  let axis : E3 := WithLp.toLp 2 ![0, 0, 1]
  ⟨fun e ↦ cross3 axis (unitPrismScheme.1 e),
    ⟨fun e ↦ by rw [real_inner_comm]; exact inner_cross3_right axis _,
      fun e ↦ by
        dsimp only
        rw [unitPrismScheme.2.2.1 e, ← neg_one_smul ℝ (unitPrismScheme.1 e), cross3_smul_right,
          neg_one_smul],
      fun t ↦ by
        dsimp only
        rw [← cross3_add_right, ← cross3_add_right, unitPrismScheme.2.2.2.1 t, cross3_zero_right],
      fun h hh ↦ by
        dsimp only
        have hsum : (∑ e, (h e : ℝ) • cross3 axis (unitPrismScheme.1 e)) =
            cross3 axis (∑ e, (h e : ℝ) • unitPrismScheme.1 e) := by
          have hlin := map_sum (so3LieEquivE3.symm axis).1
            (fun e ↦ (h e : ℝ) • unitPrismScheme.1 e) Finset.univ
          simp only [map_smul, so3LieEquivE3_symm_apply] at hlin
          exact hlin.symm
        rw [hsum, unitPrismScheme.2.2.2.2 h hh, cross3_zero_right]⟩⟩

/-- `unitPrismTangentVec` is nonzero on boundary half-edge `5`. -/
theorem unitPrismTangentVec_edge5_ne_zero :
    unitPrismTangentVec.1 ⟨5, by decide⟩ ≠ 0 := by
  intro h0
  have he : (unitPrismTangentVec.1 ⟨5, by decide⟩).ofLp 1 = 0 := by rw [h0]; rfl
  have hs : unitPrismSurface.src ⟨5, by decide⟩ = ⟨4, by decide⟩ := rfl
  have hd : unitPrismSurface.dst ⟨5, by decide⟩ = ⟨3, by decide⟩ := rfl
  simp [unitPrismTangentVec, unitPrismScheme, unitPrismPolyhedron, hs, hd, unitPrismVertex,
    cross3_ofLp, crossProduct] at he

/-- `unitPrismTangentVec` is a nonzero tangent vector on `unitPrismScheme`. -/
theorem unitPrismTangentVec_ne_zero : unitPrismTangentVec ≠ 0 :=
  fun h0 ↦ unitPrismTangentVec_edge5_ne_zero (by rw [h0]; rfl)

end Witnesses
end Papers.arxiv_2408_02517
