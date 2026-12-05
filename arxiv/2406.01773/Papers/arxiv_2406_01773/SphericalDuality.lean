module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/abs/2406.01773. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01773.SphericalTriangles

/-!
# Spherical Polar Duality, Trihedral Cone Criteria, and Concrete Witnesses

Polar duality for spherical triangles, trihedral cone optimality criteria, and explicit nice,
skew, and boundary-locus witnesses from Section 4 (`ConcNormals.tex`, lines 626–755) of
Nasonov–Panina–Siersma, *Concurrent normals problem for convex polytopes and Euclidean distance
degree* (`arXiv:2406.01773`), formalized under standard Lean axioms:

- **Polar duality and self-duality of skewness** (lines 712–724, Proposition
  `\label{prop-skew-dual}`): `SphericalTriangle.polarDual`, orthogonality and inward-hemisphere
  lemmas, side-angle duality `SphericalTriangle.cos_sphericalDist_polarDual`, involutivity
  `SphericalTriangle.polarDual_polarDual`, equivariance under `swapAB` and `cycle`, and
  `SphericalTriangle.isSkew_polarDual_iff`.
- **Trihedral cone criteria** (lines 742–755, Lemma `\label{LemmaCriterionMaxMin Sadd}`):
  `SphericalTriangle.vertex_cone_mem_interior_iff_sphericalDist`,
  `SphericalTriangle.edge_cone_mem_interior_iff_spherical`, and
  `SphericalTriangle.facet_cone_mem_interior_iff_spherical`.
- **Concrete witnesses and boundary counterexample to strict condition (7)**: `mkS2`,
  `octantTriangle`, `octantTriangle_isNice`, `skewTriangle_isSkew`, and
  `skewTriangle_boundary_dist_AZ_eq_pi_div_two` (rational skew triangle with
  $\langle B, C \rangle = 4/5$, $\langle C, A \rangle = -7/10$, $\langle A, B \rangle = -13/56$
  where the unique orthogonal foot $Z \in AC$ has $|AZ| = \pi / 2$ and every vertex permutation
  fails the strict inequality $|A'Z| > \pi / 2$ written in Lemma `\label{LemmaNice}`(7)).
-/

public section

open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace Papers.arxiv_2406_01773

/-! ### 1. Polar duality and self-duality of skewness -/

private noncomputable def orientSign (T : SphericalTriangle) : ℝ :=
  if 0 < EuclideanSpace.tripleProd T.A.1 T.B.1 T.C.1 then 1 else -1

private lemma orientSign_sq (T : SphericalTriangle) : orientSign T ^ 2 = 1 := by
  dsimp [orientSign]; split_ifs <;> norm_num

private lemma orientSign_ne_zero (T : SphericalTriangle) : orientSign T ≠ 0 := by
  intro h0; have := orientSign_sq T; rw [h0] at this; norm_num at this

private lemma orientSign_mul_tripleProd_pos (T : SphericalTriangle) :
    0 < orientSign T * EuclideanSpace.tripleProd T.A.1 T.B.1 T.C.1 := by
  have hne := EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr T.linearIndependent
  dsimp [orientSign]; split_ifs with h
  · linarith
  · linarith [lt_of_le_of_ne (not_lt.mp h) hne]

private lemma cross_ne_zero (T : SphericalTriangle) :
    T.B.1.cross T.C.1 ≠ 0 ∧ T.C.1.cross T.A.1 ≠ 0 ∧ T.A.1.cross T.B.1 ≠ 0 := by
  have hδ := EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr T.linearIndependent
  refine ⟨fun h0 ↦ hδ ?_, fun h0 ↦ hδ ?_, fun h0 ↦ hδ ?_⟩
  · rw [EuclideanSpace.tripleProd_def, h0, inner_zero_right]
  · rw [EuclideanSpace.tripleProd_cyclic, EuclideanSpace.tripleProd_def, h0, inner_zero_right]
  · rw [EuclideanSpace.tripleProd_cyclic, EuclideanSpace.tripleProd_cyclic,
      EuclideanSpace.tripleProd_def, h0, inner_zero_right]

private lemma cross_cross_shared (X Y Z : EuclideanSpace ℝ (Fin 3)) :
    (Z.cross X).cross (X.cross Y) = EuclideanSpace.tripleProd X Y Z • X := by
  rw [EuclideanSpace.cross_anticomm (X.cross Y) (Z.cross X),
    EuclideanSpace.cross_cross_eq_tripleProd_smul Y Z X,
    ← EuclideanSpace.tripleProd_cyclic X Y Z, neg_smul, neg_neg]

private lemma orientSign_smul_cross_ne_zero (T : SphericalTriangle) :
    orientSign T • T.B.1.cross T.C.1 ≠ 0 ∧
    orientSign T • T.C.1.cross T.A.1 ≠ 0 ∧
    orientSign T • T.A.1.cross T.B.1 ≠ 0 :=
  ⟨smul_ne_zero (orientSign_ne_zero T) (cross_ne_zero T).1,
   smul_ne_zero (orientSign_ne_zero T) (cross_ne_zero T).2.1,
   smul_ne_zero (orientSign_ne_zero T) (cross_ne_zero T).2.2⟩

private lemma dual_tripleProd_eq (T : SphericalTriangle) :
    EuclideanSpace.tripleProd
      (orientSign T • T.B.1.cross T.C.1)
      (orientSign T • T.C.1.cross T.A.1)
      (orientSign T • T.A.1.cross T.B.1) =
      orientSign T * EuclideanSpace.tripleProd T.A.1 T.B.1 T.C.1 ^ 2 := by
  rw [EuclideanSpace.tripleProd_def, EuclideanSpace.cross_smul_left,
    EuclideanSpace.cross_smul_right, cross_cross_shared T.A.1 T.B.1 T.C.1,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm T.A.1 (T.B.1.cross T.C.1),
    ← EuclideanSpace.tripleProd_def]
  linear_combination
    orientSign T * EuclideanSpace.tripleProd T.A.1 T.B.1 T.C.1 ^ 2 * orientSign_sq T

/-- The **polar dual** $T^\circ$ of a spherical triangle $T$ on $S^2$, whose vertices are the
inward unit normals to the great-circle edges $BC$, $CA$, and $AB$. -/
noncomputable def SphericalTriangle.polarDual (T : SphericalTriangle) : SphericalTriangle where
  A := normalizeS2 (orientSign T • T.B.1.cross T.C.1) (orientSign_smul_cross_ne_zero T).1
  B := normalizeS2 (orientSign T • T.C.1.cross T.A.1) (orientSign_smul_cross_ne_zero T).2.1
  C := normalizeS2 (orientSign T • T.A.1.cross T.B.1) (orientSign_smul_cross_ne_zero T).2.2
  linearIndependent := by
    obtain ⟨hBC0, hCA0, hAB0⟩ := orientSign_smul_cross_ne_zero T
    refine EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp ?_
    rw [normalizeS2_val, normalizeS2_val, normalizeS2_val,
      EuclideanSpace.tripleProd_def, EuclideanSpace.cross_smul_left,
      EuclideanSpace.cross_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, ← EuclideanSpace.tripleProd_def, dual_tripleProd_eq]
    have hδ := EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr T.linearIndependent
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hBC0))
      (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hCA0))
        (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hAB0))
          (mul_ne_zero (orientSign_ne_zero T) (pow_ne_zero 2 hδ))))
  exists_openHemisphere := by
    obtain ⟨hBC0, hCA0, hAB0⟩ := orientSign_smul_cross_ne_zero T
    refine ⟨T.A.1 + T.B.1 + T.C.1, ?_, ?_, ?_⟩
    · rw [inner_normalizeS2_left]; refine div_pos ?_ (norm_pos_iff.mpr hBC0)
      rw [real_inner_smul_left, inner_add_right, inner_add_right,
        real_inner_comm T.A.1 (T.B.1.cross T.C.1), ← EuclideanSpace.tripleProd_def,
        real_inner_comm T.B.1 (T.B.1.cross T.C.1), EuclideanSpace.inner_self_cross,
        real_inner_comm T.C.1 (T.B.1.cross T.C.1), EuclideanSpace.inner_cross_self,
        add_zero, add_zero]
      exact orientSign_mul_tripleProd_pos T
    · rw [inner_normalizeS2_left]; refine div_pos ?_ (norm_pos_iff.mpr hCA0)
      rw [real_inner_smul_left, inner_add_right, inner_add_right,
        real_inner_comm T.A.1 (T.C.1.cross T.A.1), EuclideanSpace.inner_cross_self,
        real_inner_comm T.B.1 (T.C.1.cross T.A.1), ← EuclideanSpace.tripleProd_def,
        ← EuclideanSpace.tripleProd_cyclic T.A.1,
        real_inner_comm T.C.1 (T.C.1.cross T.A.1), EuclideanSpace.inner_self_cross,
        zero_add, add_zero]
      exact orientSign_mul_tripleProd_pos T
    · rw [inner_normalizeS2_left]; refine div_pos ?_ (norm_pos_iff.mpr hAB0)
      rw [real_inner_smul_left, inner_add_right, inner_add_right,
        real_inner_comm T.A.1 (T.A.1.cross T.B.1), EuclideanSpace.inner_self_cross,
        real_inner_comm T.B.1 (T.A.1.cross T.B.1), EuclideanSpace.inner_cross_self,
        real_inner_comm T.C.1 (T.A.1.cross T.B.1), ← EuclideanSpace.tripleProd_def,
        EuclideanSpace.tripleProd_cyclic T.C.1, zero_add, zero_add]
      exact orientSign_mul_tripleProd_pos T

/-- Orthogonality of $T^\circ.A$ to $T.B$. -/
@[simp, grind =] theorem SphericalTriangle.inner_polarDual_A_B (T : SphericalTriangle) :
    ⟪T.polarDual.A.1, T.B.1⟫ = 0 := by
  dsimp [SphericalTriangle.polarDual]; rw [inner_normalizeS2_left, real_inner_smul_left,
    real_inner_comm T.B.1 (T.B.1.cross T.C.1), EuclideanSpace.inner_self_cross, mul_zero,
    zero_div]

/-- Orthogonality of $T^\circ.A$ to $T.C$. -/
@[simp, grind =] theorem SphericalTriangle.inner_polarDual_A_C (T : SphericalTriangle) :
    ⟪T.polarDual.A.1, T.C.1⟫ = 0 := by
  dsimp [SphericalTriangle.polarDual]; rw [inner_normalizeS2_left, real_inner_smul_left,
    real_inner_comm T.C.1 (T.B.1.cross T.C.1), EuclideanSpace.inner_cross_self, mul_zero,
    zero_div]

/-- Orthogonality of $T^\circ.B$ to $T.C$. -/
@[simp, grind =] theorem SphericalTriangle.inner_polarDual_B_C (T : SphericalTriangle) :
    ⟪T.polarDual.B.1, T.C.1⟫ = 0 := by
  dsimp [SphericalTriangle.polarDual]; rw [inner_normalizeS2_left, real_inner_smul_left,
    real_inner_comm T.C.1 (T.C.1.cross T.A.1), EuclideanSpace.inner_self_cross, mul_zero,
    zero_div]

/-- Orthogonality of $T^\circ.B$ to $T.A$. -/
@[simp, grind =] theorem SphericalTriangle.inner_polarDual_B_A (T : SphericalTriangle) :
    ⟪T.polarDual.B.1, T.A.1⟫ = 0 := by
  dsimp [SphericalTriangle.polarDual]; rw [inner_normalizeS2_left, real_inner_smul_left,
    real_inner_comm T.A.1 (T.C.1.cross T.A.1), EuclideanSpace.inner_cross_self, mul_zero,
    zero_div]

/-- Orthogonality of $T^\circ.C$ to $T.A$. -/
@[simp, grind =] theorem SphericalTriangle.inner_polarDual_C_A (T : SphericalTriangle) :
    ⟪T.polarDual.C.1, T.A.1⟫ = 0 := by
  dsimp [SphericalTriangle.polarDual]; rw [inner_normalizeS2_left, real_inner_smul_left,
    real_inner_comm T.A.1 (T.A.1.cross T.B.1), EuclideanSpace.inner_self_cross, mul_zero,
    zero_div]

/-- Orthogonality of $T^\circ.C$ to $T.B$. -/
@[simp, grind =] theorem SphericalTriangle.inner_polarDual_C_B (T : SphericalTriangle) :
    ⟪T.polarDual.C.1, T.B.1⟫ = 0 := by
  dsimp [SphericalTriangle.polarDual]; rw [inner_normalizeS2_left, real_inner_smul_left,
    real_inner_comm T.B.1 (T.A.1.cross T.B.1), EuclideanSpace.inner_cross_self, mul_zero,
    zero_div]

/-- Inward orientation of $T^\circ.C$ toward $T.C$. -/
theorem SphericalTriangle.inner_polarDual_C_self_pos (T : SphericalTriangle) :
    0 < ⟪T.polarDual.C.1, T.C.1⟫ := by
  dsimp [SphericalTriangle.polarDual]; rw [inner_normalizeS2_left]
  refine div_pos ?_ (norm_pos_iff.mpr (orientSign_smul_cross_ne_zero T).2.2)
  rw [real_inner_smul_left, real_inner_comm T.C.1 (T.A.1.cross T.B.1),
    ← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic T.C.1]
  exact orientSign_mul_tripleProd_pos T

private lemma polarDual_inners (T : SphericalTriangle) :
    ⟪T.polarDual.B.1, T.polarDual.C.1⟫ =
      -(⟪T.B.1, T.C.1⟫ - ⟪T.C.1, T.A.1⟫ * ⟪T.A.1, T.B.1⟫) /
        (√(1 - ⟪T.C.1, T.A.1⟫ ^ 2) * √(1 - ⟪T.A.1, T.B.1⟫ ^ 2)) ∧
    ⟪T.polarDual.C.1, T.polarDual.A.1⟫ =
      -(⟪T.C.1, T.A.1⟫ - ⟪T.A.1, T.B.1⟫ * ⟪T.B.1, T.C.1⟫) /
        (√(1 - ⟪T.B.1, T.C.1⟫ ^ 2) * √(1 - ⟪T.A.1, T.B.1⟫ ^ 2)) ∧
    ⟪T.polarDual.A.1, T.polarDual.B.1⟫ =
      -(⟪T.A.1, T.B.1⟫ - ⟪T.B.1, T.C.1⟫ * ⟪T.C.1, T.A.1⟫) /
        (√(1 - ⟪T.B.1, T.C.1⟫ ^ 2) * √(1 - ⟪T.C.1, T.A.1⟫ ^ 2)) := by
  have hs2 := orientSign_sq T
  have hn_cross : ∀ X Y : S2, ‖orientSign T • X.1.cross Y.1‖ = √(1 - ⟪X.1, Y.1⟫ ^ 2) := by
    intro X Y; rw [norm_smul, Real.norm_eq_abs]
    have hs1 : |orientSign T| = 1 := by
      nlinarith [abs_nonneg (orientSign T), sq_abs (orientSign T)]
    rw [hs1, one_mul]
    have hsq : ‖X.1.cross Y.1‖ ^ 2 = 1 - ⟪X.1, Y.1⟫ ^ 2 := by
      rw [EuclideanSpace.norm_sq_cross, norm_s2 X, norm_s2 Y]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [SphericalTriangle.polarDual]
    rw [inner_normalizeS2_right, inner_normalizeS2_left, div_div, hn_cross, hn_cross,
      real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_cross_cross,
      real_inner_self_eq_norm_sq, norm_s2 T.A, real_inner_comm T.B.1 T.C.1]
    congr 1; linear_combination (⟪T.C.1, T.A.1⟫ * ⟪T.A.1, T.B.1⟫ - ⟪T.B.1, T.C.1⟫) * hs2
  · dsimp [SphericalTriangle.polarDual]
    rw [inner_normalizeS2_right, inner_normalizeS2_left, div_div, hn_cross, hn_cross,
      mul_comm √(1 - ⟪T.A.1, T.B.1⟫ ^ 2), real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_cross_cross, real_inner_self_eq_norm_sq, norm_s2 T.B,
      real_inner_comm T.C.1 T.A.1]
    congr 1; linear_combination (⟪T.A.1, T.B.1⟫ * ⟪T.B.1, T.C.1⟫ - ⟪T.C.1, T.A.1⟫) * hs2
  · dsimp [SphericalTriangle.polarDual]
    rw [inner_normalizeS2_right, inner_normalizeS2_left, div_div, hn_cross, hn_cross,
      real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_cross_cross,
      real_inner_self_eq_norm_sq, norm_s2 T.C, real_inner_comm T.A.1 T.B.1]
    congr 1; linear_combination (⟪T.B.1, T.C.1⟫ * ⟪T.C.1, T.A.1⟫ - ⟪T.A.1, T.B.1⟫) * hs2

/-- Spherical side-angle duality: the edge cosines of the polar dual $T^\circ$ are the negatives
of the vertex angle cosines of $T$ (edge lengths turn into $\pi$ minus the opposite angles). -/
theorem SphericalTriangle.cos_sphericalDist_polarDual (T : SphericalTriangle) :
    cos (sphericalDist T.polarDual.B T.polarDual.C) = -cos (sphericalAngle T.B T.A T.C) ∧
    cos (sphericalDist T.polarDual.C T.polarDual.A) = -cos (sphericalAngle T.C T.B T.A) ∧
    cos (sphericalDist T.polarDual.A T.polarDual.B) = -cos (sphericalAngle T.A T.C T.B) := by
  obtain ⟨h1, h2, h3⟩ := polarDual_inners T
  simp only [cos_sphericalDist, cos_sphericalAngle_eq, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · simp only [real_inner_comm T.A.1 T.B.1, real_inner_comm T.C.1 T.A.1]; ring
  · simp only [real_inner_comm T.B.1 T.C.1, real_inner_comm T.A.1 T.B.1]; ring
  · simp only [real_inner_comm T.C.1 T.A.1, real_inner_comm T.B.1 T.C.1]; ring

/-- Polar duality on spherical triangles is an involution: $(T^\circ)^\circ = T$. -/
@[simp, grind =]
theorem SphericalTriangle.polarDual_polarDual (T : SphericalTriangle) :
    T.polarDual.polarDual = T := by
  have hs2 := orientSign_sq T
  have hδ := EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr T.linearIndependent
  obtain ⟨hBC0, hCA0, hAB0⟩ := orientSign_smul_cross_ne_zero T
  have horient : orientSign T.polarDual = orientSign T := by
    have hf : ∀ f : ℝ, 0 < f →
        EuclideanSpace.tripleProd T.polarDual.A.1 T.polarDual.B.1 T.polarDual.C.1 =
          f * orientSign T → orientSign T.polarDual = orientSign T := by
      intro f hf htp
      change (if 0 < EuclideanSpace.tripleProd T.polarDual.A.1 T.polarDual.B.1 T.polarDual.C.1
        then (1 : ℝ) else -1) = orientSign T
      rw [htp]; dsimp [orientSign]; split_ifs <;> linarith
    refine hf (‖orientSign T • T.B.1.cross T.C.1‖⁻¹ * ‖orientSign T • T.C.1.cross T.A.1‖⁻¹ *
        ‖orientSign T • T.A.1.cross T.B.1‖⁻¹ * EuclideanSpace.tripleProd T.A.1 T.B.1 T.C.1 ^ 2)
      (mul_pos (mul_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hBC0))
        (inv_pos.mpr (norm_pos_iff.mpr hCA0))) (inv_pos.mpr (norm_pos_iff.mpr hAB0)))
        (sq_pos_of_ne_zero hδ)) ?_
    dsimp [SphericalTriangle.polarDual]
    rw [normalizeS2_val, normalizeS2_val, normalizeS2_val,
      EuclideanSpace.tripleProd_def, EuclideanSpace.cross_smul_left,
      EuclideanSpace.cross_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, ← EuclideanSpace.tripleProd_def, dual_tripleProd_eq]
    ring
  have hstep : ∀ (X Y Z : S2) (u v : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) (hv : v ≠ 0),
      u = orientSign T • (Z.1.cross X.1) → v = orientSign T • (X.1.cross Y.1) →
      EuclideanSpace.tripleProd X.1 Y.1 Z.1 = EuclideanSpace.tripleProd T.A.1 T.B.1 T.C.1 →
      ∀ hcr : orientSign T.polarDual • (normalizeS2 u hu).1.cross (normalizeS2 v hv).1 ≠ 0,
        normalizeS2 (orientSign T.polarDual • (normalizeS2 u hu).1.cross (normalizeS2 v hv).1)
          hcr = X := by
    intro X Y Z u v hu hv hu_eq hv_eq htp hcr
    set c := ‖u‖⁻¹ * ‖v‖⁻¹ * (orientSign T * EuclideanSpace.tripleProd T.A.1 T.B.1 T.C.1)
    have hc : 0 < c := mul_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu))
      (inv_pos.mpr (norm_pos_iff.mpr hv))) (orientSign_mul_tripleProd_pos T)
    have hvec : orientSign T.polarDual • (normalizeS2 u hu).1.cross (normalizeS2 v hv).1 =
        c • X.1 := by
      rw [normalizeS2_val, normalizeS2_val, horient,
        EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
        smul_smul, smul_smul, hu_eq, hv_eq, EuclideanSpace.cross_smul_left,
        EuclideanSpace.cross_smul_right, cross_cross_shared, htp,
        smul_smul, smul_smul, smul_smul]
      congr 1; dsimp [c]; rw [hu_eq, hv_eq]
      linear_combination ‖orientSign T • Z.1.cross X.1‖⁻¹ * ‖orientSign T • X.1.cross Y.1‖⁻¹ *
        orientSign T * EuclideanSpace.tripleProd T.A.1 T.B.1 T.C.1 * hs2
    exact normalizeS2_eq_of_smul hcr hc hvec
  ext1
  · exact hstep T.A T.B T.C _ _ _ _ rfl rfl rfl _
  · exact hstep T.B T.C T.A _ _ _ _ rfl rfl
      (EuclideanSpace.tripleProd_cyclic T.A.1 T.B.1 T.C.1).symm _
  · exact hstep T.C T.A T.B _ _ _ _ rfl rfl
      (EuclideanSpace.tripleProd_cyclic T.C.1 T.A.1 T.B.1) _

/-- Polar duality commutes with swapping the first two vertices. -/
theorem SphericalTriangle.polarDual_swapAB (T : SphericalTriangle) :
    T.swapAB.polarDual = T.polarDual.swapAB := by
  have hs : orientSign T.swapAB = -orientSign T := by
    dsimp [orientSign]; simp only [swapAB_A, swapAB_B, swapAB_C]
    rw [EuclideanSpace.tripleProd_cyclic T.B.1, EuclideanSpace.tripleProd_swap_last]
    rcases lt_or_gt_of_ne
        (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr T.linearIndependent) with
      hlt | hgt <;> (split_ifs <;> linarith)
  have h1 : orientSign T.swapAB • T.swapAB.B.1.cross T.swapAB.C.1 =
      orientSign T • T.C.1.cross T.A.1 := by
    simp only [swapAB_B, swapAB_C, hs]
    rw [EuclideanSpace.cross_anticomm T.C.1 T.A.1, neg_smul, smul_neg, neg_neg]
  have h2 : orientSign T.swapAB • T.swapAB.C.1.cross T.swapAB.A.1 =
      orientSign T • T.B.1.cross T.C.1 := by
    simp only [swapAB_C, swapAB_A, hs]
    rw [EuclideanSpace.cross_anticomm T.B.1 T.C.1, neg_smul, smul_neg, neg_neg]
  have h3 : orientSign T.swapAB • T.swapAB.A.1.cross T.swapAB.B.1 =
      orientSign T • T.A.1.cross T.B.1 := by
    simp only [swapAB_A, swapAB_B, hs]
    rw [EuclideanSpace.cross_anticomm T.A.1 T.B.1, neg_smul, smul_neg, neg_neg]
  ext1
  · rw [swapAB_A]; apply Subtype.ext
    dsimp [SphericalTriangle.polarDual]; rw [normalizeS2_val, normalizeS2_val, h1]
  · rw [swapAB_B]; apply Subtype.ext
    dsimp [SphericalTriangle.polarDual]; rw [normalizeS2_val, normalizeS2_val, h2]
  · rw [swapAB_C]; apply Subtype.ext
    dsimp [SphericalTriangle.polarDual]; rw [normalizeS2_val, normalizeS2_val, h3]

/-- Polar duality commutes with cyclic vertex rotation. -/
theorem SphericalTriangle.polarDual_cycle (T : SphericalTriangle) :
    T.cycle.polarDual = T.polarDual.cycle := by
  have hs : orientSign T.cycle = orientSign T := by
    dsimp [orientSign]; simp only [cycle_A, cycle_B, cycle_C, ← EuclideanSpace.tripleProd_cyclic]
  ext1
  · rw [cycle_A]; apply Subtype.ext
    dsimp [SphericalTriangle.polarDual]
    simp only [normalizeS2_val, cycle_B, cycle_C, hs]
  · rw [cycle_B]; apply Subtype.ext
    dsimp [SphericalTriangle.polarDual]
    simp only [normalizeS2_val, cycle_C, cycle_A, hs]
  · rw [cycle_C]; apply Subtype.ext
    dsimp [SphericalTriangle.polarDual]
    simp only [normalizeS2_val, cycle_A, cycle_B, hs]

private lemma isSkewOrdered_polarDual_swapAB (T : SphericalTriangle)
    (h : SphericalTriangle.IsSkewOrdered T.A T.B T.C) :
    SphericalTriangle.IsSkewOrdered T.polarDual.swapAB.A T.polarDual.swapAB.B
      T.polarDual.swapAB.C := by
  obtain ⟨hq, hp, hQ, hP, hR, hr, hZ⟩ := T.isSkewOrdered_iff_inner.mp h
  obtain ⟨hp2, hq2, hr2⟩ := T.inner_sq_lt_one
  have hΔ := T.gramDet_pos
  obtain ⟨hp', hq', hr'⟩ := polarDual_inners T
  set p := ⟪T.B.1, T.C.1⟫; set q := ⟪T.C.1, T.A.1⟫; set r := ⟪T.A.1, T.B.1⟫
  set sp := √(1 - p ^ 2); set sq := √(1 - q ^ 2); set sr := √(1 - r ^ 2)
  have hsp : 0 < sp := Real.sqrt_pos.mpr (by linarith)
  have hsq : 0 < sq := Real.sqrt_pos.mpr (by linarith)
  have hsr : 0 < sr := Real.sqrt_pos.mpr (by linarith)
  have hsp2 : sp ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by linarith)
  have hsq2 : sq ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
  have hsr2 : sr ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  rw [T.polarDual.swapAB.isSkewOrdered_iff_inner]
  simp only [SphericalTriangle.swapAB_A, SphericalTriangle.swapAB_B, SphericalTriangle.swapAB_C,
    real_inner_comm T.polarDual.B.1 T.polarDual.C.1,
    real_inner_comm T.polarDual.C.1 T.polarDual.A.1,
    real_inner_comm T.polarDual.A.1 T.polarDual.B.1, hp', hq', hr']
  refine ⟨div_neg_of_neg_of_pos (by linarith) (mul_pos hsq hsr),
    div_pos (by linarith) (mul_pos hsp hsr), ?_, ?_, ?_,
    div_neg_of_neg_of_pos (by linarith) (mul_pos hsp hsq), ?_⟩
  · rw [← mul_div_mul_comm, div_sub_div _ _ (mul_pos hsq hsr).ne'
      (mul_ne_zero (mul_pos hsp hsq).ne' (mul_pos hsp hsr).ne')]
    refine div_neg_of_neg_of_pos ?_ (mul_pos (mul_pos hsq hsr)
      (mul_pos (mul_pos hsp hsq) (mul_pos hsp hsr)))
    have hnum : -(p - q * r) * (sp * sq * (sp * sr)) -
        sq * sr * (-(r - p * q) * -(q - r * p)) =
        -(sp ^ 2 * (p - q * r) + (r - p * q) * (q - r * p)) * (sq * sr) := by ring
    rw [hnum, hsp2, show (1 - p ^ 2) * (p - q * r) + (r - p * q) * (q - r * p) =
      p * (1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) by ring]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hp hΔ)) (mul_pos hsq hsr)
  · rw [← mul_div_mul_comm, div_sub_div _ _ (mul_pos hsp hsr).ne'
      (mul_ne_zero (mul_pos hsp hsq).ne' (mul_pos hsq hsr).ne')]
    refine div_pos ?_ (mul_pos (mul_pos hsp hsr)
      (mul_pos (mul_pos hsp hsq) (mul_pos hsq hsr)))
    have hnum : -(q - r * p) * (sp * sq * (sq * sr)) -
        sp * sr * (-(r - p * q) * -(p - q * r)) =
        -(sq ^ 2 * (q - r * p) + (r - p * q) * (p - q * r)) * (sp * sr) := by ring
    rw [hnum, hsq2, show (1 - q ^ 2) * (q - r * p) + (r - p * q) * (p - q * r) =
      q * (1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) by ring]
    exact mul_pos (by nlinarith) (mul_pos hsp hsr)
  · rw [← mul_div_mul_comm, div_sub_div _ _ (mul_pos hsp hsq).ne'
      (mul_ne_zero (mul_pos hsp hsr).ne' (mul_pos hsq hsr).ne')]
    refine div_pos ?_ (mul_pos (mul_pos hsp hsq)
      (mul_pos (mul_pos hsp hsr) (mul_pos hsq hsr)))
    have hnum : -(r - p * q) * (sp * sr * (sq * sr)) -
        sp * sq * (-(q - r * p) * -(p - q * r)) =
        -(sr ^ 2 * (r - p * q) + (q - r * p) * (p - q * r)) * (sp * sq) := by ring
    rw [hnum, hsr2, show (1 - r ^ 2) * (r - p * q) + (q - r * p) * (p - q * r) =
      r * (1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) by ring]
    exact mul_pos (by nlinarith) (mul_pos hsp hsq)
  · have hden : 0 < sp ^ 2 * sq ^ 2 * sr ^ 2 := by positivity
    refine nonpos_of_mul_nonpos_left ?_ hden
    have hlhs : (1 - (-(q - r * p) / (sp * sr)) ^ 2 - (-(p - q * r) / (sq * sr)) ^ 2 +
        (-(q - r * p) / (sp * sr)) * (-(p - q * r) / (sq * sr)) *
          (-(r - p * q) / (sp * sq))) * (sp ^ 2 * sq ^ 2 * sr ^ 2) =
        sp ^ 2 * sq ^ 2 * sr ^ 2 - sq ^ 2 * (q - r * p) ^ 2 - sp ^ 2 * (p - q * r) ^ 2 -
          (p - q * r) * (q - r * p) * (r - p * q) := by
      have hsp_ne : sp ≠ 0 := hsp.ne'
      have hsq_ne : sq ≠ 0 := hsq.ne'
      have hsr_ne : sr ≠ 0 := hsr.ne'
      field_simp; ring
    rw [hlhs, hsp2, hsq2, hsr2,
      show (1 - p ^ 2) * (1 - q ^ 2) * (1 - r ^ 2) - (1 - q ^ 2) * (q - r * p) ^ 2 -
        (1 - p ^ 2) * (p - q * r) ^ 2 - (p - q * r) * (q - r * p) * (r - p * q) =
        (1 - p ^ 2 - q ^ 2 + p * q * r) * (1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hZ hΔ.le

/-- Self-duality of skewness: a spherical triangle $T$ is skew if and only if its polar dual
$T^\circ$ is skew. -/
theorem SphericalTriangle.isSkew_polarDual_iff (T : SphericalTriangle) :
    T.polarDual.IsSkew ↔ T.IsSkew := by
  have hfwd : ∀ S : SphericalTriangle, S.IsSkew → S.polarDual.IsSkew := by
    intro S hsk
    rw [S.isSkew_iff_seven_conditions, S.satisfiesSkewConditions_def] at hsk
    rw [S.polarDual.isSkew_iff_seven_conditions, S.polarDual.satisfiesSkewConditions_def]
    rcases hsk with h | h | h | h | h | h
    · have h1 := isSkewOrdered_polarDual_swapAB S h
      simp only [swapAB_A, swapAB_B, swapAB_C] at h1
      exact Or.inr (Or.inr (Or.inl h1))
    · have h0 : SphericalTriangle.IsSkewOrdered S.cycle.cycle.swapAB.A
          S.cycle.cycle.swapAB.B S.cycle.cycle.swapAB.C := by
        simpa only [swapAB_A, swapAB_B, swapAB_C, cycle_A, cycle_B, cycle_C] using h
      have h1 := isSkewOrdered_polarDual_swapAB S.cycle.cycle.swapAB h0
      rw [polarDual_swapAB, polarDual_cycle, polarDual_cycle] at h1
      simp only [swapAB_A, swapAB_B, swapAB_C, cycle_A, cycle_B, cycle_C] at h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · have h0 : SphericalTriangle.IsSkewOrdered S.swapAB.A S.swapAB.B S.swapAB.C := by
        simpa only [swapAB_A, swapAB_B, swapAB_C] using h
      have h1 := isSkewOrdered_polarDual_swapAB S.swapAB h0
      rw [polarDual_swapAB] at h1
      simp only [swapAB_A, swapAB_B, swapAB_C] at h1
      exact Or.inl h1
    · have h0 : SphericalTriangle.IsSkewOrdered S.cycle.A S.cycle.B S.cycle.C := by
        simpa only [cycle_A, cycle_B, cycle_C] using h
      have h1 := isSkewOrdered_polarDual_swapAB S.cycle h0
      rw [polarDual_cycle] at h1
      simp only [swapAB_A, swapAB_B, swapAB_C, cycle_A, cycle_B, cycle_C] at h1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
    · have h0 : SphericalTriangle.IsSkewOrdered S.cycle.cycle.A S.cycle.cycle.B
          S.cycle.cycle.C := by
        simpa only [cycle_A, cycle_B, cycle_C] using h
      have h1 := isSkewOrdered_polarDual_swapAB S.cycle.cycle h0
      rw [polarDual_cycle, polarDual_cycle] at h1
      simp only [swapAB_A, swapAB_B, swapAB_C, cycle_A, cycle_B, cycle_C] at h1
      exact Or.inr (Or.inl h1)
    · have h0 : SphericalTriangle.IsSkewOrdered S.cycle.swapAB.A S.cycle.swapAB.B
          S.cycle.swapAB.C := by
        simpa only [swapAB_A, swapAB_B, swapAB_C, cycle_A, cycle_B, cycle_C] using h
      have h1 := isSkewOrdered_polarDual_swapAB S.cycle.swapAB h0
      rw [polarDual_swapAB, polarDual_cycle] at h1
      simp only [swapAB_A, swapAB_B, swapAB_C, cycle_A, cycle_B, cycle_C] at h1
      exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  refine ⟨fun hd ↦ ?_, hfwd T⟩
  have h2 := hfwd T.polarDual hd; rwa [T.polarDual_polarDual] at h2

/-! ### 2. Trihedral cone criteria -/

/-- Vertex-cone criterion: a ray $Y \in S^2$ lies in the open inner normal cone at the apex of the
trihedral cone generated by $T$ if and only if $|AY| < \pi / 2$, $|BY| < \pi / 2$, and
$|CY| < \pi / 2$. -/
theorem SphericalTriangle.vertex_cone_mem_interior_iff_sphericalDist
    (T : SphericalTriangle) (Y : S2) :
    (0 < ⟪Y.1, T.A.1⟫ ∧ 0 < ⟪Y.1, T.B.1⟫ ∧ 0 < ⟪Y.1, T.C.1⟫) ↔
      sphericalDist Y T.A < π / 2 ∧ sphericalDist Y T.B < π / 2 ∧
        sphericalDist Y T.C < π / 2 := by
  simp only [sphericalDist_lt_pi_div_two_iff]

/-- Edge-cone criterion: a ray $Y \in S^2$ lies in the open active cone of the edge generated by
$T.A$ if and only if $|AY| < \pi / 2$ and the spherical distance from $Y$ strictly decreases
initially along both boundary edges emanating from $A$. -/
theorem SphericalTriangle.edge_cone_mem_interior_iff_spherical
    (T : SphericalTriangle) (Y : S2) :
    (0 < ⟪Y.1, T.A.1⟫ ∧
      0 < ⟪T.B.1 - ⟪T.B.1, T.A.1⟫ • T.A.1, Y.1⟫ ∧
      0 < ⟪T.C.1 - ⟪T.C.1, T.A.1⟫ • T.A.1, Y.1⟫) ↔
      sphericalDist Y T.A < π / 2 ∧
      0 < ⟪Y.1, T.B.1⟫ - ⟪Y.1, T.A.1⟫ * ⟪T.A.1, T.B.1⟫ ∧
      0 < ⟪Y.1, T.C.1⟫ - ⟪Y.1, T.A.1⟫ * ⟪T.A.1, T.C.1⟫ := by
  rw [sphericalDist_lt_pi_div_two_iff]
  simp only [inner_sub_left, real_inner_smul_left, real_inner_comm Y.1 T.B.1,
    real_inner_comm Y.1 T.C.1, real_inner_comm Y.1 T.A.1, real_inner_comm T.A.1 T.B.1,
    real_inner_comm T.A.1 T.C.1, mul_comm ⟪T.A.1, T.B.1⟫, mul_comm ⟪T.A.1, T.C.1⟫]

/-- Facet-cone criterion: a ray $Y \in S^2$ lies in the open active cone of the facet spanned by
$T.A$ and $T.B$ if and only if $Y$ lies on the inward side of the great circle $AB$ and projects
orthogonally onto the open geodesic edge $AB$. -/
theorem SphericalTriangle.facet_cone_mem_interior_iff_spherical
    (T : SphericalTriangle) (Y : S2) :
    (∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      Y.1 = a • T.A.1 + b • T.B.1 + c • T.polarDual.C.1) ↔
      SphericalProjectsTo Y T.A T.B ∧ 0 < ⟪Y.1, T.polarDual.C.1⟫ := by
  obtain ⟨_, _, hr2⟩ := T.inner_sq_lt_one
  set r := ⟪T.A.1, T.B.1⟫
  have h1r : 0 < 1 - r ^ 2 := by linarith
  have hCA_star := T.inner_polarDual_C_A
  have hCB_star := T.inner_polarDual_C_B
  have hCC_star : ⟪T.polarDual.C.1, T.polarDual.C.1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_s2]; norm_num
  rw [sphericalProjectsTo_def]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hY⟩
    have hYA : ⟪Y.1, T.A.1⟫ = a + b * r := by
      rw [hY, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_s2 T.A,
        real_inner_comm T.A.1 T.B.1, hCA_star]; ring
    have hYB : ⟪Y.1, T.B.1⟫ = a * r + b := by
      rw [hY, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, norm_s2 T.B, hCB_star]; ring
    have hYC : ⟪Y.1, T.polarDual.C.1⟫ = c := by
      rw [hY, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm T.polarDual.C.1 T.A.1, hCA_star,
        real_inner_comm T.polarDual.C.1 T.B.1, hCB_star, hCC_star]; ring
    refine ⟨⟨?_, ?_⟩, hYC.symm ▸ hc⟩
    · rw [hYA, hYB, show a + b * r - (a * r + b) * r = a * (1 - r ^ 2) by ring]
      exact mul_pos ha h1r
    · rw [hYB, hYA, show a * r + b - (a + b * r) * r = b * (1 - r ^ 2) by ring]
      exact mul_pos hb h1r
  · rintro ⟨⟨hpA, hpB⟩, hc⟩
    set a := (⟪Y.1, T.A.1⟫ - ⟪Y.1, T.B.1⟫ * r) / (1 - r ^ 2)
    set b := (⟪Y.1, T.B.1⟫ - ⟪Y.1, T.A.1⟫ * r) / (1 - r ^ 2)
    set c := ⟪Y.1, T.polarDual.C.1⟫
    refine ⟨a, b, c, div_pos hpA h1r, div_pos hpB h1r, hc, ?_⟩
    set w := Y.1 - (a • T.A.1 + b • T.B.1 + c • T.polarDual.C.1)
    have hwA : ⟪w, T.A.1⟫ = 0 := by
      dsimp [w, a, b]; rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_s2 T.A,
        real_inner_comm T.A.1 T.B.1, hCA_star]; field_simp; ring
    have hwB : ⟪w, T.B.1⟫ = 0 := by
      dsimp [w, a, b]; rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_s2 T.B,
        hCB_star]; field_simp; ring
    have hwC : ⟪w, T.polarDual.C.1⟫ = 0 := by
      dsimp [w, c]; rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_comm T.polarDual.C.1 T.A.1,
        hCA_star, real_inner_comm T.polarDual.C.1 T.B.1, hCB_star, hCC_star]; ring
    have hli_f : LinearIndependent ℝ ![T.A.1, T.B.1, T.polarDual.C.1] := by
      refine EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp ?_
      rw [EuclideanSpace.tripleProd_cyclic, EuclideanSpace.tripleProd_cyclic,
        EuclideanSpace.tripleProd_def]
      dsimp [SphericalTriangle.polarDual]; rw [inner_normalizeS2_left]
      refine div_ne_zero ?_ (norm_ne_zero_iff.mpr (orientSign_smul_cross_ne_zero T).2.2)
      rw [real_inner_smul_left]
      exact mul_ne_zero (orientSign_ne_zero T) (inner_self_ne_zero.mpr (cross_ne_zero T).2.2)
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
    let bas := basisOfLinearIndependentOfCardEqFinrank hli_f hcard
    have hww : ⟪w, w⟫ = 0 := by
      have hs := (bas.sum_repr w).symm; rw [Fin.sum_univ_three] at hs
      conv_lhs => rhs; rw [hs]
      simp only [bas, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, inner_add_right, real_inner_smul_right,
        hwA, hwB, hwC]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hww)

/-! ### 3. Concrete nice, skew, and boundary-locus witnesses -/

/-- Constructor for points on $S^2$ from coordinates $(x, y, z)$ with $x^2 + y^2 + z^2 = 1$. -/
noncomputable def mkS2 (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : S2 :=
  ⟨WithLp.toLp 2 ![x, y, z], mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ))])⟩

/-- Coercion of `mkS2` to $\mathbb{R}^3$. -/
@[simp, grind =]
theorem mkS2_val (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (mkS2 x y z h).1 = WithLp.toLp 2 ![x, y, z] := by rfl

/-- The standard octant spherical triangle $(e_0, e_1, e_2)$ on $S^2$. -/
noncomputable def octantTriangle : SphericalTriangle where
  A := mkS2 1 0 0 (by norm_num)
  B := mkS2 0 1 0 (by norm_num)
  C := mkS2 0 0 1 (by norm_num)
  linearIndependent := by
    refine EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp ?_
    rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp [mkS2_val]
  exists_openHemisphere := by
    refine ⟨WithLp.toLp 2 ![1, 1, 1], ?_, ?_, ?_⟩ <;>
    · rw [mkS2_val, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three]; norm_num

/-- Positive witness: `octantTriangle` is a nice spherical triangle. -/
theorem octantTriangle_isNice : octantTriangle.IsNice := by
  refine octantTriangle.isNice_of_inner_nonneg ?_ ?_ ?_ <;>
  · dsimp [octantTriangle]
    rw [mkS2_val, mkS2_val, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three]; norm_num

private lemma exists_sphericalTriangle_of_inner {p q r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hΔ : 0 < 1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) :
    ∃ T : SphericalTriangle,
      ⟪T.B.1, T.C.1⟫ = p ∧ ⟪T.C.1, T.A.1⟫ = q ∧ ⟪T.A.1, T.B.1⟫ = r := by
  obtain ⟨A, B, C, hA, hB, hC, hBC, hCA, hAB, htp, hli⟩ := exists_unit_vectors_inner_eq hr hΔ
  refine ⟨{
    A := ⟨A, mem_sphere_zero_iff_norm.mpr hA⟩
    B := ⟨B, mem_sphere_zero_iff_norm.mpr hB⟩
    C := ⟨C, mem_sphere_zero_iff_norm.mpr hC⟩
    linearIndependent := hli
    exists_openHemisphere := by
      refine ⟨B.cross C + C.cross A + A.cross B, ?_, ?_, ?_⟩
      · rw [inner_add_right, inner_add_right, ← EuclideanSpace.tripleProd_def,
          EuclideanSpace.inner_cross_self, EuclideanSpace.inner_self_cross, add_zero, add_zero]
        exact htp
      · rw [inner_add_right, inner_add_right, EuclideanSpace.inner_self_cross,
          ← EuclideanSpace.tripleProd_def, ← EuclideanSpace.tripleProd_cyclic A B C,
          EuclideanSpace.inner_cross_self, zero_add, add_zero]; exact htp
      · rw [inner_add_right, inner_add_right, EuclideanSpace.inner_cross_self,
          EuclideanSpace.inner_self_cross, ← EuclideanSpace.tripleProd_def,
          EuclideanSpace.tripleProd_cyclic C A B, zero_add, zero_add]; exact htp
  }, hBC, hCA, hAB⟩

/-- Negative witness: explicit skew spherical triangle on $S^2$ with rational pairwise inner
products $\langle B, C \rangle = 4/5$, $\langle C, A \rangle = -5/6$, and
$\langle A, B \rangle = -1/2$ (strictly inside $|AZ| > \pi / 2$). -/
theorem skewTriangle_isSkew :
    ∃ T : SphericalTriangle,
      ⟪T.B.1, T.C.1⟫ = 4 / 5 ∧
      ⟪T.C.1, T.A.1⟫ = -(5 / 6) ∧
      ⟪T.A.1, T.B.1⟫ = -(1 / 2) ∧
      T.IsSkew := by
  obtain ⟨T, hBC, hCA, hAB⟩ := exists_sphericalTriangle_of_inner
    (p := 4 / 5) (q := -(5 / 6)) (r := -(1 / 2)) (by constructor <;> norm_num) (by norm_num)
  refine ⟨T, hBC, hCA, hAB, ?_⟩
  rw [T.isSkew_iff_seven_conditions, T.satisfiesSkewConditions_def]
  refine Or.inl (T.isSkewOrdered_iff_inner.mpr ?_)
  rw [hBC, hCA, hAB]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

private lemma perm_two_cases {α : Type*} {x y a b : α} (h : [x, y].Perm [a, b]) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hx : x ∈ [a, b] := h.subset (by simp)
  rcases List.mem_cons.mp hx with rfl | hx
  · rw [List.perm_cons, List.perm_singleton, List.cons.injEq] at h; exact Or.inl ⟨rfl, h.1⟩
  · rw [List.mem_singleton] at hx; subst hx
    have h' : [x, y].Perm [x, a] := h.trans (List.Perm.swap x a [])
    rw [List.perm_cons, List.perm_singleton, List.cons.injEq] at h'; exact Or.inr ⟨rfl, h'.1⟩

private lemma perm_three_cases {α : Type*} {x y z a b c : α} (h : [x, y, z].Perm [a, b, c]) :
    (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨ (x = b ∧ y = a ∧ z = c) ∨
    (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a) := by
  have hx : x ∈ [a, b, c] := h.subset (by simp)
  rcases List.mem_cons.mp hx with rfl | hx
  · rw [List.perm_cons] at h
    rcases perm_two_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · rcases List.mem_cons.mp hx with rfl | hx
    · have h' : [x, y, z].Perm [x, a, c] := h.trans (List.Perm.swap x a [c])
      rw [List.perm_cons] at h'
      rcases perm_two_cases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · rw [List.mem_singleton] at hx; subst hx
      have h' : [x, y, z].Perm [x, a, b] :=
        (h.trans (List.Perm.cons a (List.Perm.swap x b []))).trans (List.Perm.swap x a [b])
      rw [List.perm_cons] at h'
      rcases perm_two_cases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))

/-- Rational boundary witness on $1 - \langle B, C \rangle^2 - \langle C, A \rangle^2 +
\langle B, C \rangle \langle C, A \rangle \langle A, B \rangle = 0$
($\langle B, C \rangle = 4/5$, $\langle C, A \rangle = -7/10$, $\langle A, B \rangle = -13/56$):
$T$ is skew, the unique point $Z$ on the open edge $AC$ with $ZB \perp BC$ satisfies
$|AZ| = \pi / 2$, and for every permutation $(A', B', C')$ of $(T.A, T.B, T.C)$ the strict
seven-condition conjunction with $|A'Z| > \pi / 2$ fails. -/
theorem skewTriangle_boundary_dist_AZ_eq_pi_div_two :
    ∃ T : SphericalTriangle,
      ⟪T.B.1, T.C.1⟫ = 4 / 5 ∧
      ⟪T.C.1, T.A.1⟫ = -(7 / 10) ∧
      ⟪T.A.1, T.B.1⟫ = -(13 / 56) ∧
      T.IsSkew ∧
      (∃! Z : S2,
        (∃ u v : ℝ, 0 < u ∧ 0 < v ∧ Z.1 = u • T.A.1 + v • T.C.1) ∧
        ⟪Z.1, T.B.1⟫ * ⟪T.B.1, T.C.1⟫ = ⟪Z.1, T.C.1⟫) ∧
      (∀ Z : S2,
        (∃ u v : ℝ, 0 < u ∧ 0 < v ∧ Z.1 = u • T.A.1 + v • T.C.1) →
        ⟪Z.1, T.B.1⟫ * ⟪T.B.1, T.C.1⟫ = ⟪Z.1, T.C.1⟫ →
        sphericalDist T.A Z = π / 2) ∧
      (∀ A' B' C' : S2, [A', B', C'].Perm [T.A, T.B, T.C] →
        ¬ (π / 2 < sphericalDist C' A' ∧ sphericalDist B' C' < π / 2 ∧
          π / 2 < sphericalAngle A' B' C' ∧ sphericalAngle B' A' C' < π / 2 ∧
          sphericalAngle B' C' A' < π / 2 ∧ π / 2 < sphericalDist B' A' ∧
          ∃ Z : S2, (∃ u v : ℝ, 0 < u ∧ 0 < v ∧ Z.1 = u • A'.1 + v • C'.1) ∧
            ⟪Z.1, B'.1⟫ * ⟪B'.1, C'.1⟫ = ⟪Z.1, C'.1⟫ ∧ π / 2 < sphericalDist A' Z)) := by
  obtain ⟨T, hBC, hCA, hAB⟩ := exists_sphericalTriangle_of_inner
    (p := 4 / 5) (q := -(7 / 10)) (r := -(13 / 56)) (by constructor <;> norm_num) (by norm_num)
  have hAC : ⟪T.A.1, T.C.1⟫ = -(7 / 10) := by rw [real_inner_comm, hCA]
  have hBA : ⟪T.B.1, T.A.1⟫ = -(13 / 56) := by rw [real_inner_comm, hAB]
  have hCB : ⟪T.C.1, T.B.1⟫ = 4 / 5 := by rw [real_inner_comm, hBC]
  have hsk : T.IsSkew := by
    rw [T.isSkew_iff_seven_conditions, T.satisfiesSkewConditions_def]
    refine Or.inl (T.isSkewOrdered_iff_inner.mpr ?_)
    rw [hBC, hCA, hAB]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
  have horth_rel : ∀ {Z : S2} {u v : ℝ}, Z.1 = u • T.A.1 + v • T.C.1 →
      ⟪Z.1, T.B.1⟫ * ⟪T.B.1, T.C.1⟫ = ⟪Z.1, T.C.1⟫ → 10 * u = 7 * v := by
    intro Z u v hZ horth
    rw [hZ, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_s2 T.C,
      hAB, hCB, hBC, hAC] at horth
    linarith
  have hAZ_right : ∀ Z : S2,
      (∃ u v : ℝ, 0 < u ∧ 0 < v ∧ Z.1 = u • T.A.1 + v • T.C.1) →
      ⟪Z.1, T.B.1⟫ * ⟪T.B.1, T.C.1⟫ = ⟪Z.1, T.C.1⟫ →
      sphericalDist T.A Z = π / 2 := by
    rintro Z ⟨u, v, -, -, hZ⟩ horth
    have huv := horth_rel hZ horth
    rw [sphericalDist_eq_pi_div_two_iff, hZ, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_s2 T.A, hAC]
    linarith
  obtain ⟨w, hwA, _, hwC⟩ := T.exists_openHemisphere
  have hw_ne : (7 : ℝ) • T.A.1 + (10 : ℝ) • T.C.1 ≠ 0 := by
    intro h0; have h1 : ⟪(7 : ℝ) • T.A.1 + (10 : ℝ) • T.C.1, w⟫ = 0 := by
      rw [h0, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1; linarith
  let Z₀ := normalizeS2 ((7 : ℝ) • T.A.1 + (10 : ℝ) • T.C.1) hw_ne
  have hexistsZ : ∃! Z : S2,
      (∃ u v : ℝ, 0 < u ∧ 0 < v ∧ Z.1 = u • T.A.1 + v • T.C.1) ∧
      ⟪Z.1, T.B.1⟫ * ⟪T.B.1, T.C.1⟫ = ⟪Z.1, T.C.1⟫ := by
    refine ⟨Z₀, ⟨⟨7 / ‖(7 : ℝ) • T.A.1 + (10 : ℝ) • T.C.1‖,
      10 / ‖(7 : ℝ) • T.A.1 + (10 : ℝ) • T.C.1‖,
      div_pos (by norm_num) (norm_pos_iff.mpr hw_ne),
      div_pos (by norm_num) (norm_pos_iff.mpr hw_ne), ?_⟩, ?_⟩, ?_⟩
    · rw [normalizeS2_val, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    · simp only [Z₀, inner_normalizeS2_left]
      have hne : ‖(7 : ℝ) • T.A.1 + (10 : ℝ) • T.C.1‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
      rw [div_mul_eq_mul_div, div_eq_div_iff hne hne]; congr 1
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_s2 T.C,
        hAB, hCB, hBC, hAC]; norm_num
    · rintro Z ⟨⟨u, v, _, hv, hZ⟩, horth⟩
      have huv := horth_rel hZ horth
      have hsmul : (7 : ℝ) • T.A.1 + (10 : ℝ) • T.C.1 = (10 / v) • Z.1 := by
        rw [hZ, smul_add, smul_smul, smul_smul, div_mul_cancel₀ 10 hv.ne']
        congr 2; field_simp; linarith
      exact (normalizeS2_eq_of_smul hw_ne (div_pos (by norm_num) hv) hsmul).symm
  refine ⟨T, hBC, hCA, hAB, hsk, hexistsZ, hAZ_right, ?_⟩
  intro A' B' C' hperm hstrict
  rcases perm_three_cases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, -, -, -, -, -, Z, hZuv, horth, hlt⟩ := hstrict
    linarith [hAZ_right Z hZuv horth]
  · have h3 := (pi_div_two_lt_sphericalAngle_iff (by rw [hAC]; norm_num)
      (by rw [hCB]; norm_num)).mp hstrict.2.2.1
    rw [hAB, hAC, hCB] at h3; norm_num at h3
  · have h2 := sphericalDist_lt_pi_div_two_iff.mp hstrict.2.1; linarith [hAC]
  · have h2 := sphericalDist_lt_pi_div_two_iff.mp hstrict.2.1; linarith [hCA]
  · have h2 := sphericalDist_lt_pi_div_two_iff.mp hstrict.2.1; linarith [hAB]
  · have h2 := sphericalDist_lt_pi_div_two_iff.mp hstrict.2.1; linarith [hBA]

end Papers.arxiv_2406_01773
