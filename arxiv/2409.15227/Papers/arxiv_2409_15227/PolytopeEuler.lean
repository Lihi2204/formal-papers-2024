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

public import Papers.arxiv_2409_15227.PolytopeSkeleton

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Vertex 2-Regularity, Positive Cone Decomposition, and Euler's Formula for 3-Polytopes

Local vertex-edge-facet structure and Euler's polyhedral relation $n - m + f = 2$ for
origin-interior $3$-polytopes, supporting Section 3 (*Steinitz Graphs and Triple Duality*) of
Eleon Bach, Matthias Beck, and Sophie Rehberg, *Acyclotopes and Tocyclotopes*
(`arXiv:2409.15227v2`, lines 561–633) in Lean 4 with standard axioms.

## Main declarations

- `Papers.arxiv_2409_15227.exists_unique_two_edges_and_cone_of_dim_two`: every vertex of a
  $2$-dimensional convex polytope in $\mathbb{R}^3$ lies in exact two edges, spanning a
  positive cone containing every intrinsic interior point.
- `Papers.arxiv_2409_15227.Face₂.exists_unique_two_edges_and_cone`: facet specialization
  producing the two edges of a facet $F \in \mathrm{Face}_2(P)$ containing a vertex $v \subseteq F$.
- `Papers.arxiv_2409_15227.card_face₂_eq`: Euler's formula $|F(P)| + |V(P)| = |E(P)| + 2$.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology Polynomial
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2409_15227

/-! ### 1. Vertex 2-regularity and interior positive cone in a 2-polytope -/

section TwoPolytopeVertexCone

private lemma mem_intrinsicInterior_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {x y : E} (hx : x ∈ K) (hy : y ∈ intrinsicInterior ℝ K)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - s) • x + s • y ∈ intrinsicInterior ℝ K := by
  obtain ⟨hy_aff, hev⟩ := (TauCeti.mem_intrinsicInterior_iff_eventually (𝕜 := ℝ)).mp hy
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev
  rw [TauCeti.mem_intrinsicInterior_iff_eventually (𝕜 := ℝ)]
  have hz_aff : (1 - s) • x + s • y ∈ affineSpan ℝ K := by
    simpa [AffineMap.lineMap_apply_module] using
      AffineMap.lineMap_mem s (subset_affineSpan ℝ K hx) hy_aff
  refine ⟨hz_aff, Metric.mem_nhds_iff.mpr ⟨s * δ, mul_pos hs0 hδ_pos, fun z hz_ball hz_aff' ↦ ?_⟩⟩
  let y' : E := y + s⁻¹ • (z - ((1 - s) • x + s • y))
  have hy'_ball : y' ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hs0).le]
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    calc s⁻¹ * ‖z - ((1 - s) • x + s • y)‖
        < s⁻¹ * (s * δ) := mul_lt_mul_of_pos_left hz_ball (inv_pos.mpr hs0)
      _ = δ := inv_mul_cancel_left₀ hs0.ne' δ
  have hy'_aff : y' ∈ affineSpan ℝ K := by
    have hsub : z - ((1 - s) • x + s • y) ∈ vectorSpan ℝ K :=
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hz_aff' hz_aff
    have hsm : s⁻¹ • (z - ((1 - s) • x + s • y)) ∈ (affineSpan ℝ K).direction := by
      rw [direction_affineSpan]
      exact (vectorSpan ℝ K).smul_mem s⁻¹ hsub
    simpa [y', vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hsm hy_aff
  have hy'_K : y' ∈ K := hδ_ball hy'_ball hy'_aff
  have hz_eq : z = (1 - s) • x + s • y' := by
    dsimp [y']
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    abel
  rw [hz_eq]
  exact hK hx hy'_K (sub_nonneg.mpr hs1) hs0.le (sub_add_cancel 1 s)

private lemma exists_orth_unit_of_finrank_two
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (hW : Module.finrank ℝ W = 2)
    (u : W) (hu : u ≠ 0) :
    ∃ ξ : W, ‖(ξ : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧
      ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫ = 0 ∧
      ∀ x : W, ⟪(x : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫ = 0 →
        ∃ t : ℝ, x = t • ξ := by
  let L : Submodule ℝ W := Submodule.span ℝ {u}
  have horth := Submodule.finrank_add_finrank_orthogonal L
  rw [finrank_span_singleton hu, hW] at horth
  have hL_pos : 0 < Module.finrank ℝ Lᗮ := by omega
  have hnt : Nontrivial Lᗮ := Module.finrank_pos_iff.mp hL_pos
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : Lᗮ)
  have hξ₀_W : (ξ₀ : W) ≠ 0 := Subtype.coe_ne_coe.mpr hξ₀
  let ξ : W := ‖(ξ₀ : W)‖⁻¹ • (ξ₀ : W)
  have hξ_norm : ‖(ξ : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    change ‖ξ‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ₀_W)]
  have hξ_mem : ξ ∈ Lᗮ := Lᗮ.smul_mem _ ξ₀.2
  have hξ_orth : ⟪(ξ : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left (u := u)).mp hξ_mem
  have hξ_sub_ne : (⟨ξ, hξ_mem⟩ : Lᗮ) ≠ 0 := fun h ↦ by
    have h0 : ξ = 0 := congrArg Subtype.val h
    rw [h0, ZeroMemClass.coe_zero, norm_zero] at hξ_norm
    exact zero_ne_one hξ_norm
  have hL_eq : Submodule.span ℝ {(⟨ξ, hξ_mem⟩ : Lᗮ)} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hξ_sub_ne]
    omega
  refine ⟨ξ, hξ_norm, hξ_orth, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ Lᗮ := (Submodule.mem_orthogonal_singleton_iff_inner_left (u := u)).mpr hx
  have hx_top : (⟨x, hx_mem⟩ : Lᗮ) ∈ Submodule.span ℝ {(⟨ξ, hξ_mem⟩ : Lᗮ)} :=
    hL_eq ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx_top
  exact ⟨t, congrArg Subtype.val ht.symm⟩

/-- Every extreme point of a convex polytope of positive affine dimension admits a unit outward
supporting vector exposing it as a singleton support face. -/
theorem exists_supporting_unit_of_extremePoint
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Convex.IsPolytope Q)
    (hdim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ Q))
    {v₀ : EuclideanSpace ℝ (Fin 3)} (hv₀ : v₀ ∈ Q.extremePoints ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ Convex.supportFaceSet Q u = {v₀} := by
  have hface : Convex.IsFace Q {v₀} :=
    (hQ.isFace_iff_isExtreme (convex_singleton v₀)).mpr (isExtreme_singleton.mpr hv₀)
  obtain ⟨u₀, hu₀⟩ :=
    (Convex.isFace_iff_exists_supportFaceSet (K := Q) (singleton_nonempty v₀)).mp hface
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [h0] at hu₀
    have hQ_sing : Q = {v₀} := by
      rw [hu₀]
      ext x
      simp
    rw [hQ_sing, vectorSpan_singleton, finrank_bot] at hdim
    omega
  refine ⟨‖u₀‖⁻¹ • u₀,
    by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)], ?_⟩
  have hinv_pos : 0 < ‖u₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hu₀_ne)
  ext x
  have hmem : x ∈ Convex.supportFaceSet Q u₀ ↔ x ∈ ({v₀} : Set _) := by rw [← hu₀]
  rw [Convex.mem_supportFaceSet_iff] at hmem
  simpa only [Convex.mem_supportFaceSet_iff, real_inner_smul_right,
    mul_le_mul_iff_right₀ hinv_pos] using hmem

private lemma vectorSpan_constVAdd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E) (S : Set E) :
    vectorSpan ℝ ((AffineEquiv.constVAdd ℝ E q) '' S) = vectorSpan ℝ S := by
  rw [vectorSpan_def, vectorSpan_def]
  congr 1
  ext z
  simp only [Set.mem_vsub, Set.mem_image, AffineEquiv.constVAdd_apply, vadd_eq_add, vsub_eq_sub]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨x, hx, y, hy, by rw [← h]; abel⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨q + x, ⟨x, hx, rfl⟩, q + y, ⟨y, hy, rfl⟩, by rw [← h]; abel⟩⟩

private lemma unshift_mem_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E) {Q : Set E} {u : E}
    (hu : u ∈ ((AffineEquiv.constVAdd ℝ E (-q)) '' Q).extremePoints ℝ) :
    q + u ∈ Q.extremePoints ℝ := by
  have h1 := mem_extremePoints_constVAdd q hu
  have himg : (AffineEquiv.constVAdd ℝ E q) '' ((AffineEquiv.constVAdd ℝ E (-q)) '' Q) = Q := by
    ext z
    simp only [Set.mem_image, AffineEquiv.constVAdd_apply, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ by simpa [← h] using hx,
      fun hz ↦ ⟨-q + z, ⟨z, hz, rfl⟩, by abel⟩⟩
  exact (congrArg (fun S : Set E ↦ q + u ∈ S.extremePoints ℝ) himg).mp h1

/-- Every vertex of a `2`-dimensional convex polytope `Q ⊆ EuclideanSpace ℝ (Fin 3)` lies in
exact two `1`-faces of `Q`, whose other endpoints span a positive cone containing `v.pt - c`
for every `c ∈ intrinsicInterior ℝ Q`. -/
theorem exists_unique_two_edges_and_cone_of_dim_two
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Convex.IsPolytope Q)
    (hdim : Module.finrank ℝ (vectorSpan ℝ Q) = 2) (v : Face₀ Q)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : c ∈ intrinsicInterior ℝ Q) :
    ∃ s₁ s₂ : Face₁ Q, s₁ ≠ s₂ ∧ v.1 ⊆ s₁.1 ∧ v.1 ⊆ s₂.1 ∧
      (∀ s : Face₁ Q, v.1 ⊆ s.1 → s = s₁ ∨ s = s₂) ∧
      ∃ u₁ u₂ : Face₀ Q, u₁ ≠ v ∧ u₂ ≠ v ∧
        s₁.1 = convexHull ℝ {v.pt, u₁.pt} ∧ s₂.1 = convexHull ℝ {v.pt, u₂.pt} ∧
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
          v.pt - c = c₁ • (v.pt - u₁.pt) + c₂ • (v.pt - u₂.pt) := by
  classical
  let T : AffineEquiv ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-v.pt)
  let F₀ : Set (EuclideanSpace ℝ (Fin 3)) := T '' Q
  have hF₀_poly : Convex.IsPolytope F₀ := hQ.image_affineEquiv T
  have h0F₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ F₀ :=
    ⟨v.pt, v.pt_mem_polytope, by simp [T, vadd_eq_add]⟩
  have h0F₀_ext : (0 : EuclideanSpace ℝ (Fin 3)) ∈ F₀.extremePoints ℝ := by
    have h := mem_extremePoints_constVAdd (-v.pt) (v.pt_mem_extremePoints hQ)
    convert h using 2
    simp
  let c₀ : EuclideanSpace ℝ (Fin 3) := -v.pt + c
  have hc₀ : c₀ ∈ intrinsicInterior ℝ F₀ := by
    rw [T.intrinsicInterior_image Q]
    exact ⟨c, hc, rfl⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := vectorSpan ℝ F₀
  have hW_dim : Module.finrank ℝ W = 2 := by
    change Module.finrank ℝ (vectorSpan ℝ F₀) = 2
    rw [show vectorSpan ℝ F₀ = vectorSpan ℝ Q from vectorSpan_constVAdd (-v.pt) Q, hdim]
  have hF₀_sub_W : ∀ x ∈ F₀, x ∈ W := fun x hx ↦ by
    simpa using vsub_mem_vectorSpan ℝ hx h0F₀
  have haff_eq : affineSpan ℝ F₀ = (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := by
    apply le_antisymm
    · rw [affineSpan_le]
      exact hF₀_sub_W
    · intro x hx
      have hx' : x ∈ (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := hx
      rw [Submodule.mem_toAffineSubspace] at hx'
      simpa using AffineSubspace.vadd_mem_of_mem_direction
        (direction_affineSpan ℝ F₀ ▸ hx') (subset_affineSpan ℝ F₀ h0F₀)
  have h0_face : Convex.IsFace F₀ {0} :=
    (hF₀_poly.isFace_iff_isExtreme (convex_singleton 0)).mpr (isExtreme_singleton.mpr h0F₀_ext)
  obtain ⟨u_raw, hu_raw⟩ :=
    (Convex.isFace_iff_exists_supportFaceSet (K := F₀) (singleton_nonempty 0)).mp h0_face
  let u₀ : W := ⟨W.starProjection u_raw, Submodule.starProjection_apply_mem W u_raw⟩
  have hinner_eq : ∀ x ∈ F₀, ⟪x, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ = ⟪x, u_raw⟫ := fun x hx ↦ by
    have hzero := sub_eq_zero.mp (by
      have h := Submodule.starProjection_inner_eq_zero u_raw x (hF₀_sub_W x hx)
      rwa [inner_sub_left] at h)
    calc ⟪x, (u₀ : EuclideanSpace ℝ (Fin 3))⟫
        = ⟪(u₀ : EuclideanSpace ℝ (Fin 3)), x⟫ := real_inner_comm _ _
      _ = ⟪u_raw, x⟫ := hzero.symm
      _ = ⟪x, u_raw⟫ := real_inner_comm _ _
  have hsupp_u₀ : Convex.supportFaceSet F₀ (u₀ : EuclideanSpace ℝ (Fin 3)) = {0} := by
    rw [hu_raw]
    ext x
    simp only [Convex.mem_supportFaceSet_iff]
    exact and_congr_right fun hx ↦ ⟨fun h y hy ↦ by
      rw [← hinner_eq x hx, ← hinner_eq y hy]; exact h y hy,
      fun h y hy ↦ by rw [hinner_eq x hx, hinner_eq y hy]; exact h y hy⟩
  have hu₀_ne : u₀ ≠ 0 := by
    intro hu0
    rw [hu0] at hsupp_u₀
    have hF₀_sing : F₀ = {0} := by
      rw [← hsupp_u₀]
      ext x
      simp
    have hW0 : Module.finrank ℝ (vectorSpan ℝ F₀) = 0 := by
      rw [hF₀_sing, vectorSpan_singleton, finrank_bot]
    have hW2 : Module.finrank ℝ (vectorSpan ℝ F₀) = 2 := hW_dim
    omega
  have hu₀_coe_ne : (u₀ : EuclideanSpace ℝ (Fin 3)) ≠ 0 := Subtype.coe_ne_coe.mpr hu₀_ne
  have hu₀_nonpos : ∀ x ∈ F₀, ⟪x, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ ≤ 0 := fun x hx ↦ by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈
        Convex.supportFaceSet F₀ (u₀ : EuclideanSpace ℝ (Fin 3)) :=
      hsupp_u₀ ▸ mem_singleton 0
    have hle := (Convex.mem_supportFaceSet_iff.mp h0_mem).2 x hx
    simpa using hle
  have hu₀_lt_zero : ∀ x ∈ F₀, x ≠ 0 → ⟪x, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ < 0 := by
    intro x hx hx0
    refine lt_of_le_of_ne (hu₀_nonpos x hx) fun heq ↦ hx0 ?_
    have hx_supp : x ∈ Convex.supportFaceSet F₀ (u₀ : EuclideanSpace ℝ (Fin 3)) := by
      rw [Convex.mem_supportFaceSet_iff]
      refine ⟨hx, fun y hy ↦ ?_⟩
      rw [heq]
      exact hu₀_nonpos y hy
    rw [hsupp_u₀, mem_singleton_iff] at hx_supp
    exact hx_supp
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc0
    rw [hc0] at hc₀
    obtain ⟨-, hev⟩ := (TauCeti.mem_intrinsicInterior_iff_eventually (𝕜 := ℝ)).mp hc₀
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev
    let α : ℝ := (min (δ / 2) 1) / ‖(u₀ : EuclideanSpace ℝ (Fin 3))‖
    have hα_pos : 0 < α :=
      div_pos (lt_min (half_pos hδ_pos) zero_lt_one) (norm_pos_iff.mpr hu₀_coe_ne)
    have hy_ball : α • (u₀ : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hα_pos.le]
      dsimp [α]
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu₀_coe_ne)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hy_aff : α • (u₀ : EuclideanSpace ℝ (Fin 3)) ∈ affineSpan ℝ F₀ := by
      rw [haff_eq]
      exact W.smul_mem α u₀.2
    have hle := hu₀_nonpos _ (hδ_ball hy_ball hy_aff)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < α * ‖(u₀ : EuclideanSpace ℝ (Fin 3))‖ ^ 2 :=
      mul_pos hα_pos (sq_pos_of_pos (norm_pos_iff.mpr hu₀_coe_ne))
    linarith
  have hc₀_neg : ⟪c₀, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ < 0 :=
    hu₀_lt_zero c₀ (intrinsicInterior_subset hc₀) hc₀_ne
  let S_ext : Finset (EuclideanSpace ℝ (Fin 3)) := hF₀_poly.extremePoints_finite.toFinset.erase 0
  have hS_ne : S_ext.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : F₀.extremePoints ℝ ⊆ {0} := fun x hx ↦ by
      by_contra hx0
      have hmem : x ∈ S_ext :=
        Finset.mem_erase.mpr ⟨hx0, hF₀_poly.extremePoints_finite.mem_toFinset.mpr hx⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty x hmem
    have hF₀_sub : F₀ ⊆ {0} := by
      rw [hF₀_poly.convexHull_extremePoints]
      exact (convexHull_mono hsub).trans (by simp)
    have hF₀_eq : F₀ = {0} := Subset.antisymm hF₀_sub (singleton_subset_iff.mpr h0F₀)
    have hW0 : Module.finrank ℝ (vectorSpan ℝ F₀) = 0 := by
      rw [hF₀_eq, vectorSpan_singleton, finrank_bot]
    have hW2 : Module.finrank ℝ (vectorSpan ℝ F₀) = 2 := hW_dim
    omega
  let m_ext : ℝ := S_ext.inf' hS_ne (fun w ↦ -⟪w, (u₀ : EuclideanSpace ℝ (Fin 3))⟫)
  have hm_pos : 0 < m_ext := by
    rw [Finset.lt_inf'_iff]
    intro w hw
    obtain ⟨hw0, hw_fin⟩ := Finset.mem_erase.mp hw
    have hw_ext : w ∈ F₀.extremePoints ℝ := hF₀_poly.extremePoints_finite.mem_toFinset.mp hw_fin
    linarith [hu₀_lt_zero w (extremePoints_subset hw_ext) hw0]
  let r : ℝ := (1 / 2) * min (-⟪c₀, (u₀ : EuclideanSpace ℝ (Fin 3))⟫) m_ext
  have hr_pos : 0 < r :=
    mul_pos (by norm_num) (lt_min (neg_pos.mpr hc₀_neg) hm_pos)
  have hr_c₀ : 2 * r ≤ -⟪c₀, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ := by
    dsimp [r]
    linarith [min_le_left (-⟪c₀, (u₀ : EuclideanSpace ℝ (Fin 3))⟫) m_ext]
  have hr_ext : ∀ w ∈ F₀.extremePoints ℝ, w ≠ 0 →
      2 * r ≤ -⟪w, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ := by
    intro w hw hw0
    have hwS : w ∈ S_ext :=
      Finset.mem_erase.mpr ⟨hw0, hF₀_poly.extremePoints_finite.mem_toFinset.mpr hw⟩
    have hle : m_ext ≤ -⟪w, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ := Finset.inf'_le _ hwS
    dsimp [r]
    linarith [min_le_right (-⟪c₀, (u₀ : EuclideanSpace ℝ (Fin 3))⟫) m_ext]
  let t₀ : ℝ := r / (-⟪c₀, (u₀ : EuclideanSpace ℝ (Fin 3))⟫)
  have ht₀_pos : 0 < t₀ := div_pos hr_pos (neg_pos.mpr hc₀_neg)
  have ht₀_le : t₀ ≤ 1 / 2 := (div_le_iff₀ (neg_pos.mpr hc₀_neg)).mpr (by linarith)
  have ht₀_le1 : t₀ ≤ 1 := by linarith
  let p_L : EuclideanSpace ℝ (Fin 3) := t₀ • c₀
  have hp_L_eq : (1 - t₀) • (0 : EuclideanSpace ℝ (Fin 3)) + t₀ • c₀ = p_L := by simp [p_L]
  have hp_L_int : p_L ∈ intrinsicInterior ℝ F₀ :=
    hp_L_eq ▸ mem_intrinsicInterior_combo hF₀_poly.convex h0F₀ hc₀ ht₀_pos ht₀_le1
  have hp_L_F₀ : p_L ∈ F₀ := intrinsicInterior_subset hp_L_int
  have hp_L_inner : ⟪p_L, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ = -r := by
    dsimp [p_L, t₀]
    rw [real_inner_smul_left]
    have hne : ⟪c₀, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ ≠ 0 := hc₀_neg.ne
    field_simp
  obtain ⟨ξ, hξ_norm, hξ_orth, hξ_span⟩ := exists_orth_unit_of_finrank_two W hW_dim u₀ hu₀_ne
  let J : Set ℝ := {t : ℝ | p_L + t • (ξ : EuclideanSpace ℝ (Fin 3)) ∈ F₀}
  have hF₀_comp : IsCompact F₀ := by
    obtain ⟨S_fin, hF₀_eq⟩ := hF₀_poly
    exact hF₀_eq ▸ S_fin.finite_toSet.isCompact_convexHull ℝ
  have hJ_cl : IsClosed J :=
    hF₀_comp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hJ_bdd : Bornology.IsBounded J := by
    obtain ⟨R, hR⟩ := hF₀_comp.isBounded.subset_closedBall 0
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R + ‖p_L‖, fun t ht ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmem : p_L + t • (ξ : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := hR ht
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hnorm : ‖t‖ = ‖t • (ξ : EuclideanSpace ℝ (Fin 3))‖ := by
      rw [norm_smul, hξ_norm, mul_one]
    calc ‖t‖
        = ‖(p_L + t • (ξ : EuclideanSpace ℝ (Fin 3))) - p_L‖ := by rw [hnorm]; abel_nf
      _ ≤ ‖p_L + t • (ξ : EuclideanSpace ℝ (Fin 3))‖ + ‖p_L‖ := norm_sub_le _ _
      _ ≤ R + ‖p_L‖ := by linarith
  have hJ_comp : IsCompact J := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hJ_cl, hJ_bdd⟩
  have h0J : (0 : ℝ) ∈ J := by simpa [J] using hp_L_F₀
  obtain ⟨-, hev_p⟩ := (TauCeti.mem_intrinsicInterior_iff_eventually (𝕜 := ℝ)).mp hp_L_int
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hev_p
  have h_neg_eps : -(ε / 2) ∈ J := by
    refine hε_ball ?_ ?_
    · rw [Metric.mem_ball, dist_self_add_left, norm_smul, hξ_norm, mul_one,
        Real.norm_of_nonpos (neg_nonpos.mpr (half_pos hε_pos).le), neg_neg]
      exact half_lt_self hε_pos
    · rw [haff_eq]
      exact W.add_mem (hF₀_sub_W p_L hp_L_F₀) (W.smul_mem (-(ε / 2)) ξ.2)
  have h_pos_eps : ε / 2 ∈ J := by
    refine hε_ball ?_ ?_
    · rw [Metric.mem_ball, dist_self_add_left, norm_smul, hξ_norm, mul_one,
        Real.norm_of_nonneg (half_pos hε_pos).le]
      exact half_lt_self hε_pos
    · rw [haff_eq]
      exact W.add_mem (hF₀_sub_W p_L hp_L_F₀) (W.smul_mem (ε / 2) ξ.2)
  let t_min : ℝ := sInf J
  let t_max : ℝ := sSup J
  have ht_min_mem : t_min ∈ J := hJ_comp.sInf_mem ⟨0, h0J⟩
  have ht_max_mem : t_max ∈ J := hJ_comp.sSup_mem ⟨0, h0J⟩
  have ht_min_neg : t_min < 0 :=
    lt_of_le_of_lt (csInf_le hJ_comp.bddBelow h_neg_eps) (by linarith)
  have ht_max_pos : 0 < t_max :=
    lt_of_lt_of_le (half_pos hε_pos) (le_csSup hJ_comp.bddAbove h_pos_eps)
  let a : EuclideanSpace ℝ (Fin 3) := p_L + t_min • (ξ : EuclideanSpace ℝ (Fin 3))
  let b : EuclideanSpace ℝ (Fin 3) := p_L + t_max • (ξ : EuclideanSpace ℝ (Fin 3))
  have haF₀ : a ∈ F₀ := ht_min_mem
  have hbF₀ : b ∈ F₀ := ht_max_mem
  have ha_inner : ⟪a, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ = -r := by
    dsimp [a]
    rw [inner_add_left, hp_L_inner, real_inner_smul_left, hξ_orth, mul_zero, add_zero]
  have hb_inner : ⟪b, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ = -r := by
    dsimp [b]
    rw [inner_add_left, hp_L_inner, real_inner_smul_left, hξ_orth, mul_zero, add_zero]
  have ha_not_int : a ∉ intrinsicInterior ℝ F₀ := by
    intro ha_int
    obtain ⟨-, hev_a⟩ := (TauCeti.mem_intrinsicInterior_iff_eventually (𝕜 := ℝ)).mp ha_int
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev_a
    have hmem : a + (-(δ / 2)) • (ξ : EuclideanSpace ℝ (Fin 3)) ∈ F₀ := by
      refine hδ_ball ?_ ?_
      · rw [Metric.mem_ball, dist_self_add_left, norm_smul, hξ_norm, mul_one,
          Real.norm_of_nonpos (neg_nonpos.mpr (half_pos hδ_pos).le), neg_neg]
        exact half_lt_self hδ_pos
      · rw [haff_eq]
        exact W.add_mem (hF₀_sub_W a haF₀) (W.smul_mem (-(δ / 2)) ξ.2)
    have hJmem : t_min - δ / 2 ∈ J := by
      dsimp [J]
      have heq : p_L + (t_min - δ / 2) • (ξ : EuclideanSpace ℝ (Fin 3)) =
          a + (-(δ / 2)) • (ξ : EuclideanSpace ℝ (Fin 3)) := by
        dsimp [a]; module
      rwa [heq]
    have hle := csInf_le hJ_comp.bddBelow hJmem
    linarith
  have hb_not_int : b ∉ intrinsicInterior ℝ F₀ := by
    intro hb_int
    obtain ⟨-, hev_b⟩ := (TauCeti.mem_intrinsicInterior_iff_eventually (𝕜 := ℝ)).mp hb_int
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev_b
    have hmem : b + (δ / 2) • (ξ : EuclideanSpace ℝ (Fin 3)) ∈ F₀ := by
      refine hδ_ball ?_ ?_
      · rw [Metric.mem_ball, dist_self_add_left, norm_smul, hξ_norm, mul_one,
          Real.norm_of_nonneg (half_pos hδ_pos).le]
        exact half_lt_self hδ_pos
      · rw [haff_eq]
        exact W.add_mem (hF₀_sub_W b hbF₀) (W.smul_mem (δ / 2) ξ.2)
    have hJmem : t_max + δ / 2 ∈ J := by
      dsimp [J]
      have heq : p_L + (t_max + δ / 2) • (ξ : EuclideanSpace ℝ (Fin 3)) =
          b + (δ / 2) • (ξ : EuclideanSpace ℝ (Fin 3)) := by
        dsimp [b]; module
      rwa [heq]
    have hle := le_csSup hJ_comp.bddAbove hJmem
    linarith
  have h_open_int : ∀ t : ℝ, t_min < t → t < t_max →
      p_L + t • (ξ : EuclideanSpace ℝ (Fin 3)) ∈ intrinsicInterior ℝ F₀ := by
    intro t ht_gt ht_lt
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · let s : ℝ := 1 - t / t_min
      have hs0 : 0 < s := by
        have hdiv : t / t_min < 1 := (div_lt_one_of_neg ht_min_neg).mpr ht_gt
        linarith
      have hs1 : s ≤ 1 := by
        have hdiv : 0 < t / t_min := div_pos_of_neg_of_neg ht_neg ht_min_neg
        linarith
      have hcomb : (1 - s) • a + s • p_L = p_L + t • (ξ : EuclideanSpace ℝ (Fin 3)) := by
        dsimp [a, s]
        have hmul : (1 - (1 - t / t_min)) * t_min = t := by
          have : t_min ≠ 0 := ht_min_neg.ne
          field_simp
          ring
        calc (1 - (1 - t / t_min)) • (p_L + t_min • (ξ : EuclideanSpace ℝ (Fin 3))) +
              (1 - t / t_min) • p_L
            = ((1 - (1 - t / t_min)) + (1 - t / t_min)) • p_L +
                ((1 - (1 - t / t_min)) * t_min) • (ξ : EuclideanSpace ℝ (Fin 3)) := by module
          _ = p_L + t • (ξ : EuclideanSpace ℝ (Fin 3)) := by rw [hmul]; simp
      exact hcomb ▸ mem_intrinsicInterior_combo hF₀_poly.convex haF₀ hp_L_int hs0 hs1
    · simpa using hp_L_int
    · let s : ℝ := 1 - t / t_max
      have hs0 : 0 < s := by
        have hdiv : t / t_max < 1 := (div_lt_one ht_max_pos).mpr ht_lt
        linarith
      have hs1 : s ≤ 1 := by
        have hdiv : 0 < t / t_max := div_pos ht_pos ht_max_pos
        linarith
      have hcomb : (1 - s) • b + s • p_L = p_L + t • (ξ : EuclideanSpace ℝ (Fin 3)) := by
        dsimp [b, s]
        have hmul : (1 - (1 - t / t_max)) * t_max = t := by
          have : t_max ≠ 0 := ht_max_pos.ne'
          field_simp
          ring
        calc (1 - (1 - t / t_max)) • (p_L + t_max • (ξ : EuclideanSpace ℝ (Fin 3))) +
              (1 - t / t_max) • p_L
            = ((1 - (1 - t / t_max)) + (1 - t / t_max)) • p_L +
                ((1 - (1 - t / t_max)) * t_max) • (ξ : EuclideanSpace ℝ (Fin 3)) := by module
          _ = p_L + t • (ξ : EuclideanSpace ℝ (Fin 3)) := by rw [hmul]; simp
      exact hcomb ▸ mem_intrinsicInterior_combo hF₀_poly.convex hbF₀ hp_L_int hs0 hs1
  have h_slice_not_int : ∀ x ∈ F₀, ⟪x, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ = -r →
      x ∉ intrinsicInterior ℝ F₀ → x = a ∨ x = b := by
    intro x hx hx_inner hx_not_int
    let xW : W := ⟨x - p_L, W.sub_mem (hF₀_sub_W x hx) (hF₀_sub_W p_L hp_L_F₀)⟩
    have hxW_orth : ⟪(xW : EuclideanSpace ℝ (Fin 3)), (u₀ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
      dsimp [xW]
      rw [inner_sub_left, hx_inner, hp_L_inner, sub_self]
    obtain ⟨t, ht⟩ := hξ_span xW hxW_orth
    have hx_eq : x = p_L + t • (ξ : EuclideanSpace ℝ (Fin 3)) := by
      have ht' : x - p_L = t • (ξ : EuclideanSpace ℝ (Fin 3)) := congrArg Subtype.val ht
      exact eq_add_of_sub_eq' ht'
    have htJ : t ∈ J := by dsimp [J]; rwa [← hx_eq]
    have hle1 : t_min ≤ t := csInf_le hJ_comp.bddBelow htJ
    have hle2 : t ≤ t_max := le_csSup hJ_comp.bddAbove htJ
    rcases eq_or_lt_of_le hle1 with rfl | hlt1
    · exact Or.inl hx_eq
    · rcases eq_or_lt_of_le hle2 with rfl | hlt2
      · exact Or.inr hx_eq
      · exact False.elim (hx_not_int (hx_eq ▸ h_open_int t hlt1 hlt2))
  have h_edge_of_slice : ∀ y ∈ F₀, ⟪y, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ = -r →
      y ∉ intrinsicInterior ℝ F₀ →
      ∃ u ∈ F₀.extremePoints ℝ, u ≠ 0 ∧ Convex.minimalFace F₀ y = convexHull ℝ {0, u} ∧
        ∃ s : ℝ, 0 < s ∧ s < 1 ∧ y = s • u := by
    intro y hy hy_inner hy_not_int
    let M : Set (EuclideanSpace ℝ (Fin 3)) := Convex.minimalFace F₀ y
    have hM_face : Convex.IsFace F₀ M := Convex.isFace_minimalFace hF₀_poly hy
    have hyM : y ∈ M := Convex.mem_minimalFace F₀ y
    have hM_ne_F₀ : M ≠ F₀ := by
      intro hMF
      have hy_int :=
        (Convex.eq_minimalFace_iff_mem_intrinsicInterior hF₀_poly (Convex.isFace_self F₀) hy).mp
          hMF.symm
      exact hy_not_int hy_int
    have hy_not_ext : y ∉ F₀.extremePoints ℝ := by
      intro hy_ext
      by_cases hy0 : y = 0
      · rw [hy0, inner_zero_left] at hy_inner
        linarith
      · have hle := hr_ext y hy_ext hy0
        linarith
    have hM_ne_sing : M ≠ {y} :=
      (Convex.minimalFace_eq_singleton_iff hF₀_poly hy).not.mpr hy_not_ext
    have hM_lt : Module.finrank ℝ (vectorSpan ℝ M) < 2 := by
      have hlt := Convex.affineDim_lt_of_isFace_ne hF₀_poly.convex hM_face ⟨y, hyM⟩ hM_ne_F₀
      rw [Convex.affineDim_def, Convex.affineDim_def] at hlt
      have hF₀_dim : Module.finrank ℝ (vectorSpan ℝ F₀) = 2 := hW_dim
      rw [hF₀_dim] at hlt
      exact hlt
    have hM_ge : 1 ≤ Module.finrank ℝ (vectorSpan ℝ M) := by
      by_contra h0m
      have hsub : M.Subsingleton :=
        (Convex.affineDim_eq_zero_iff_subsingleton (P := M)).mp
          (by rw [Convex.affineDim_def]; omega)
      exact hM_ne_sing (Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr (hsub hz hyM))
        (singleton_subset_iff.mpr hyM))
    have hM_dim1 : Module.finrank ℝ (vectorSpan ℝ M) = 1 := by omega
    obtain ⟨w₁, w₂, hw12, hw₁, hw₂, hM_ext⟩ :=
      exists_ne_extremePoints_of_finrank_eq_one (hF₀_poly.of_isFace hM_face) ⟨y, hyM⟩ hM_dim1
    have hw₁_F₀ : w₁ ∈ F₀.extremePoints ℝ := (hM_face.extremePoints_eq ▸ hw₁).1
    have hw₂_F₀ : w₂ ∈ F₀.extremePoints ℝ := (hM_face.extremePoints_eq ▸ hw₂).1
    have hM_hull : M = convexHull ℝ {w₁, w₂} := by
      rw [← hM_ext]
      exact (hF₀_poly.of_isFace hM_face).convexHull_extremePoints
    have hpair : ({w₁, w₂} : Set (EuclideanSpace ℝ (Fin 3))) =
        ↑({w₁, w₂} : Finset (EuclideanSpace ℝ (Fin 3))) := by simp
    have hy_mem : y ∈ convexHull ℝ (({w₁, w₂} : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) :=
      hpair ▸ hM_hull ▸ hyM
    obtain ⟨w_fn, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hy_mem
    rw [Finset.sum_pair hw12] at hw_sum hw_eq
    have hα : 0 ≤ w_fn w₁ := hw_nn w₁ (Finset.mem_insert_self w₁ {w₂})
    have hβ : 0 ≤ w_fn w₂ := hw_nn w₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
    have hzero_or : w₁ = 0 ∨ w₂ = 0 := by
      by_contra hboth
      push Not at hboth
      have h1 := hr_ext w₁ hw₁_F₀ hboth.1
      have h2 := hr_ext w₂ hw₂_F₀ hboth.2
      have hcalc : ⟪y, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ ≤ -2 * r := by
        rw [← hw_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        nlinarith
      linarith
    have h_case : ∀ {u : EuclideanSpace ℝ (Fin 3)}, u ∈ F₀.extremePoints ℝ → u ≠ 0 →
        ∀ a₀ b₀ : ℝ, 0 ≤ a₀ → 0 ≤ b₀ → a₀ + b₀ = 1 →
        a₀ • (0 : EuclideanSpace ℝ (Fin 3)) + b₀ • u = y →
        Convex.minimalFace F₀ y = convexHull ℝ {0, u} →
        ∃ s : ℝ, 0 < s ∧ s < 1 ∧ y = s • u := by
      intro u hu hu0 a₀ s ha₀ hs hcs hys _
      rw [smul_zero, zero_add] at hys
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hys
        rw [← hys, inner_zero_left] at hy_inner
        linarith
      have hs_pos : 0 < s := lt_of_le_of_ne hs hs0.symm
      have hs_lt : s < 1 := by
        have hle := hr_ext u hu hu0
        have hinner_u : -r = s * ⟪u, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ := by
          rw [← hy_inner, ← hys, real_inner_smul_left]
        nlinarith
      exact ⟨s, hs_pos, hs_lt, hys.symm⟩
    rcases hzero_or with hw1_0 | hw2_0
    · have hw12' : w₂ ≠ 0 := fun h ↦ hw12 (hw1_0.trans h.symm)
      have hw₂_F₀' : w₂ ∈ F₀.extremePoints ℝ := hw₂_F₀
      have hM_eq : Convex.minimalFace F₀ y = convexHull ℝ {0, w₂} := by
        change M = convexHull ℝ {0, w₂}
        rw [hM_hull, hw1_0]
      obtain ⟨s, hs0, hs1, hys⟩ :=
        h_case hw₂_F₀' hw12' (w_fn w₁) (w_fn w₂) hα hβ hw_sum (by simpa [hw1_0] using hw_eq) hM_eq
      exact ⟨w₂, hw₂_F₀', hw12', hM_eq, s, hs0, hs1, hys⟩
    · have hw12' : w₁ ≠ 0 := fun h ↦ hw12 (h.trans hw2_0.symm)
      have hw₁_F₀' : w₁ ∈ F₀.extremePoints ℝ := hw₁_F₀
      have hM_eq : Convex.minimalFace F₀ y = convexHull ℝ {0, w₁} := by
        change M = convexHull ℝ {0, w₁}
        rw [hM_hull, hw2_0, Set.pair_comm]
      obtain ⟨s, hs0, hs1, hys⟩ :=
        h_case hw₁_F₀' hw12' (w_fn w₂) (w_fn w₁) hβ hα (add_comm (w_fn w₁) (w_fn w₂) ▸ hw_sum)
          (by simpa [hw2_0, add_comm] using hw_eq) hM_eq
      exact ⟨w₁, hw₁_F₀', hw12', hM_eq, s, hs0, hs1, hys⟩
  obtain ⟨u₁₀, hu₁₀_ext, hu₁₀_ne, hMa_eq, t_a, ht_a_pos, ht_a_lt, ha_eq_t_a⟩ :=
    h_edge_of_slice a haF₀ ha_inner ha_not_int
  obtain ⟨u₂₀, hu₂₀_ext, hu₂₀_ne, hMb_eq, t_b, ht_b_pos, ht_b_lt, hb_eq_t_b⟩ :=
    h_edge_of_slice b hbF₀ hb_inner hb_not_int
  let Ma : Set (EuclideanSpace ℝ (Fin 3)) := Convex.minimalFace F₀ a
  let Mb : Set (EuclideanSpace ℝ (Fin 3)) := Convex.minimalFace F₀ b
  have hMa_face : Convex.IsFace F₀ Ma := Convex.isFace_minimalFace hF₀_poly haF₀
  have hMb_face : Convex.IsFace F₀ Mb := Convex.isFace_minimalFace hF₀_poly hbF₀
  have hMa_ne_Mb : Ma ≠ Mb := by
    intro h_eq
    have ha_Ma : a ∈ Ma := Convex.mem_minimalFace F₀ a
    have hb_Ma : b ∈ Ma := h_eq ▸ Convex.mem_minimalFace F₀ b
    let θ : ℝ := (-t_min) / (t_max - t_min)
    have hdenom : 0 < t_max - t_min := by linarith
    have hθ_pos : 0 < θ := div_pos (neg_pos.mpr ht_min_neg) hdenom
    have hθ_lt : θ < 1 := (div_lt_one hdenom).mpr (by linarith)
    have h_aff_comb : ∀ x y : EuclideanSpace ℝ (Fin 3), ∀ α β r₁ r₂ : ℝ,
        α • (x + r₁ • y) + β • (x + r₂ • y) = (α + β) • x + (α * r₁ + β * r₂) • y :=
      fun _ _ _ _ _ _ ↦ by module
    have hp_comb : (1 - θ) • a + θ • b = p_L := by
      have hmul : (1 - θ) * t_min + θ * t_max = 0 := by
        dsimp [θ]
        have : t_max - t_min ≠ 0 := hdenom.ne'
        field_simp
        ring
      dsimp [a, b]
      rw [h_aff_comb, hmul, zero_smul, add_zero, sub_add_cancel, one_smul]
    have hp_Ma : p_L ∈ Ma :=
      hp_comb ▸ (hMa_face.convex hF₀_poly.convex) ha_Ma hb_Ma (sub_pos.mpr hθ_lt).le hθ_pos.le
        (sub_add_cancel 1 θ)
    have hF₀_min : F₀ = Convex.minimalFace F₀ p_L :=
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hF₀_poly (Convex.isFace_self F₀) hp_L_F₀).mpr
        hp_L_int
    have hF₀_sub_Ma : F₀ ⊆ Ma := hF₀_min ▸ Convex.minimalFace_subset hMa_face hp_Ma
    have hMa_F₀ : Ma = F₀ := Subset.antisymm hMa_face.subset hF₀_sub_Ma
    have ha_int :=
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hF₀_poly (Convex.isFace_self F₀) haF₀).mp
        hMa_F₀.symm
    exact ha_not_int ha_int
  have hMa_dim1 : Module.finrank ℝ (vectorSpan ℝ Ma) = 1 := by
    have hlt : Module.finrank ℝ (vectorSpan ℝ Ma) < Module.finrank ℝ (vectorSpan ℝ F₀) :=
      Convex.affineDim_lt_of_isFace_ne hF₀_poly.convex hMa_face
        ⟨a, Convex.mem_minimalFace F₀ a⟩ (fun h ↦ ha_not_int
          ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hF₀_poly
            (Convex.isFace_self F₀) haF₀).mp h.symm))
    have hW2 : Module.finrank ℝ (vectorSpan ℝ F₀) = 2 := hW_dim
    have hsub1 : u₁₀ - 0 ∈ vectorSpan ℝ Ma := by
      dsimp [Ma]
      rw [hMa_eq]
      exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (mem_insert_of_mem 0 (mem_singleton u₁₀)))
        (subset_convexHull ℝ _ (mem_insert 0 {u₁₀}))
    have hpos1 : 0 < Module.finrank ℝ (vectorSpan ℝ Ma) :=
      Module.finrank_pos_iff.mpr ⟨⟨⟨u₁₀ - 0, hsub1⟩, 0, Subtype.coe_ne_coe.mp (by simpa)⟩⟩
    omega
  have hMb_dim1 : Module.finrank ℝ (vectorSpan ℝ Mb) = 1 := by
    have hlt : Module.finrank ℝ (vectorSpan ℝ Mb) < Module.finrank ℝ (vectorSpan ℝ F₀) :=
      Convex.affineDim_lt_of_isFace_ne hF₀_poly.convex hMb_face
        ⟨b, Convex.mem_minimalFace F₀ b⟩ (fun h ↦ hb_not_int
          ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hF₀_poly
            (Convex.isFace_self F₀) hbF₀).mp h.symm))
    have hW2 : Module.finrank ℝ (vectorSpan ℝ F₀) = 2 := hW_dim
    have hsub2 : u₂₀ - 0 ∈ vectorSpan ℝ Mb := by
      dsimp [Mb]
      rw [hMb_eq]
      exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (mem_insert_of_mem 0 (mem_singleton u₂₀)))
        (subset_convexHull ℝ _ (mem_insert 0 {u₂₀}))
    have hpos2 : 0 < Module.finrank ℝ (vectorSpan ℝ Mb) :=
      Module.finrank_pos_iff.mpr ⟨⟨⟨u₂₀ - 0, hsub2⟩, 0, Subtype.coe_ne_coe.mp (by simpa)⟩⟩
    omega
  have h_only_two : ∀ E₀ : Set (EuclideanSpace ℝ (Fin 3)),
      Convex.IsFace F₀ E₀ → E₀.Nonempty → Module.finrank ℝ (vectorSpan ℝ E₀) = 1 →
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ E₀ → E₀ = Ma ∨ E₀ = Mb := by
    intro E₀ hE₀ hE₀_ne hE₀_dim h0E₀
    obtain ⟨w₁, w₂, hw12, hw₁, hw₂, hE₀_ext⟩ :=
      exists_ne_extremePoints_of_finrank_eq_one (hF₀_poly.of_isFace hE₀) hE₀_ne hE₀_dim
    have h0E₀_ext : (0 : EuclideanSpace ℝ (Fin 3)) ∈ E₀.extremePoints ℝ :=
      hE₀.extremePoints_eq ▸ ⟨h0F₀_ext, h0E₀⟩
    rw [hE₀_ext] at h0E₀_ext
    have hE₀_hull : E₀ = convexHull ℝ {w₁, w₂} := by
      rw [← hE₀_ext]
      exact (hF₀_poly.of_isFace hE₀).convexHull_extremePoints
    have h_check : ∀ w : EuclideanSpace ℝ (Fin 3), w ∈ F₀.extremePoints ℝ → w ≠ 0 →
        E₀ = convexHull ℝ {0, w} → E₀ = Ma ∨ E₀ = Mb := by
      intro w hw_ext hw0 hEw
      let s : ℝ := r / (-⟪w, (u₀ : EuclideanSpace ℝ (Fin 3))⟫)
      have hle_w := hr_ext w hw_ext hw0
      have hs_pos : 0 < s := div_pos hr_pos (by linarith)
      have hs_le : s ≤ 1 / 2 :=
        (div_le_iff₀ (by linarith : 0 < -⟪w, (u₀ : EuclideanSpace ℝ (Fin 3))⟫)).mpr (by linarith)
      let z : EuclideanSpace ℝ (Fin 3) := s • w
      have hzE₀ : z ∈ E₀ := by
        have hz_eq : (1 - s) • (0 : EuclideanSpace ℝ (Fin 3)) + s • w = z := by simp [z]
        rw [hEw, ← hz_eq]
        exact (convex_convexHull ℝ ({0, w} : Set (EuclideanSpace ℝ (Fin 3))))
          (subset_convexHull ℝ _ (mem_insert 0 {w}))
          (subset_convexHull ℝ _ (mem_insert_of_mem 0 (mem_singleton w)))
          (by linarith) hs_pos.le (sub_add_cancel 1 s)
      have hzF₀ : z ∈ F₀ := hE₀.subset hzE₀
      have hz_inner : ⟪z, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ = -r := by
        dsimp [z, s]
        rw [real_inner_smul_left]
        have hne : ⟪w, (u₀ : EuclideanSpace ℝ (Fin 3))⟫ ≠ 0 := by linarith
        field_simp
      have hz_not_int : z ∉ intrinsicInterior ℝ F₀ := by
        intro hz_int
        have hF₀_min : F₀ = Convex.minimalFace F₀ z :=
          (Convex.eq_minimalFace_iff_mem_intrinsicInterior hF₀_poly
            (Convex.isFace_self F₀) hzF₀).mpr hz_int
        have hEF₀ : E₀ = F₀ :=
          Subset.antisymm hE₀.subset (hF₀_min ▸ Convex.minimalFace_subset hE₀ hzE₀)
        have hW2 : Module.finrank ℝ (vectorSpan ℝ F₀) = 2 := hW_dim
        rw [hEF₀, hW2] at hE₀_dim
        omega
      have h_same : ∀ {u' : EuclideanSpace ℝ (Fin 3)} {s' : ℝ},
          u' ∈ F₀.extremePoints ℝ → u' ≠ 0 → 0 < s' → s' < 1 → s • w = s' • u' → w = u' := by
        intro u' s' hu' hu'0 hs'0 hs'1 hsw
        let c' : ℝ := s⁻¹ * s'
        have hc'_pos : 0 < c' := mul_pos (inv_pos.mpr hs_pos) hs'0
        have hw_eq : w = c' • u' := by
          dsimp [c']
          rw [mul_smul, ← hsw, inv_smul_smul₀ hs_pos.ne']
        rcases lt_trichotomy c' 1 with hc'_lt | hc'_eq1 | hc'_gt
        · exfalso
          exact hw0 (hw_ext.2 h0F₀ (extremePoints_subset hu')
            ⟨1 - c', c', sub_pos.mpr hc'_lt, hc'_pos, sub_add_cancel 1 c', by simp [hw_eq]⟩).symm
        · rw [hc'_eq1, one_smul] at hw_eq
          exact hw_eq
        · exfalso
          have hc'_inv_pos : 0 < c'⁻¹ := inv_pos.mpr hc'_pos
          have hc'_inv_lt : c'⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc'_gt
          have hu'_eq : u' = c'⁻¹ • w := by
            rw [hw_eq, inv_smul_smul₀ hc'_pos.ne']
          exact hu'0 (hu'.2 h0F₀ (extremePoints_subset hw_ext)
            ⟨1 - c'⁻¹, c'⁻¹, sub_pos.mpr hc'_inv_lt, hc'_inv_pos, sub_add_cancel 1 c'⁻¹,
              by simp [hu'_eq]⟩).symm
      rcases h_slice_not_int z hzF₀ hz_inner hz_not_int with hza | hzb
      · left
        have hwu : w = u₁₀ := h_same hu₁₀_ext hu₁₀_ne ht_a_pos ht_a_lt (hza.trans ha_eq_t_a)
        rw [hEw, hwu, ← hMa_eq]
      · right
        have hwu : w = u₂₀ := h_same hu₂₀_ext hu₂₀_ne ht_b_pos ht_b_lt (hzb.trans hb_eq_t_b)
        rw [hEw, hwu, ← hMb_eq]
    rcases h0E₀_ext with h01 | h02
    · have hw₂_F₀ : w₂ ∈ F₀.extremePoints ℝ := (hE₀.extremePoints_eq ▸ hw₂).1
      have hw₂_ne : w₂ ≠ 0 := fun h ↦ hw12 (h01.symm.trans h.symm)
      exact h_check w₂ hw₂_F₀ hw₂_ne (by rw [hE₀_hull, ← h01])
    · have hw₁_F₀ : w₁ ∈ F₀.extremePoints ℝ := (hE₀.extremePoints_eq ▸ hw₁).1
      have h02' : w₂ = 0 := (mem_singleton_iff.mp h02).symm
      have hw₁_ne : w₁ ≠ 0 := fun h ↦ hw12 (h.trans h02'.symm)
      exact h_check w₁ hw₁_F₀ hw₁_ne (by rw [hE₀_hull, h02', Set.pair_comm])
  have himg_unshift : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) v.pt) '' S = T.symm '' S := fun S ↦ by
    ext z
    simp [T, vadd_eq_add]
  have himgQ : T.symm '' F₀ = Q := by
    rw [← himg_unshift]
    ext z
    simp only [F₀, T, Set.mem_image, AffineEquiv.constVAdd_apply, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ by simpa [← h] using hx,
      fun hz ↦ ⟨-v.pt + z, ⟨z, hz, rfl⟩, by abel⟩⟩
  let s₁ : Face₁ Q := ⟨T.symm '' Ma,
    himgQ ▸ hMa_face.image_affineEquiv T.symm,
    ⟨T.symm a, a, Convex.mem_minimalFace F₀ a, rfl⟩,
    by rw [← himg_unshift Ma, vectorSpan_constVAdd, hMa_dim1]⟩
  let s₂ : Face₁ Q := ⟨T.symm '' Mb,
    himgQ ▸ hMb_face.image_affineEquiv T.symm,
    ⟨T.symm b, b, Convex.mem_minimalFace F₀ b, rfl⟩,
    by rw [← himg_unshift Mb, vectorSpan_constVAdd, hMb_dim1]⟩
  have hs12 : s₁ ≠ s₂ := fun h ↦
    hMa_ne_Mb (T.symm.injective.image_injective (congrArg (fun E : Face₁ Q ↦ E.1) h))
  have h0_Ma : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ma := by
    dsimp [Ma]
    rw [hMa_eq]
    exact subset_convexHull ℝ _ (mem_insert 0 {u₁₀})
  have h0_Mb : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Mb := by
    dsimp [Mb]
    rw [hMb_eq]
    exact subset_convexHull ℝ _ (mem_insert 0 {u₂₀})
  have hvs₁ : v.1 ⊆ s₁.1 := by
    rw [Face₀.singleton_sub_iff]
    exact ⟨0, h0_Ma, by simp [T, vadd_eq_add]⟩
  have hvs₂ : v.1 ⊆ s₂.1 := by
    rw [Face₀.singleton_sub_iff]
    exact ⟨0, h0_Mb, by simp [T, vadd_eq_add]⟩
  have hu₁_ext : v.pt + u₁₀ ∈ Q.extremePoints ℝ := unshift_mem_extremePoints v.pt hu₁₀_ext
  have hu₂_ext : v.pt + u₂₀ ∈ Q.extremePoints ℝ := unshift_mem_extremePoints v.pt hu₂₀_ext
  let u₁ : Face₀ Q := (face₀EquivExtremePoints hQ).symm ⟨v.pt + u₁₀, hu₁_ext⟩
  let u₂ : Face₀ Q := (face₀EquivExtremePoints hQ).symm ⟨v.pt + u₂₀, hu₂_ext⟩
  have hu₁_pt : u₁.pt = v.pt + u₁₀ :=
    congrArg Subtype.val ((face₀EquivExtremePoints hQ).apply_symm_apply ⟨v.pt + u₁₀, hu₁_ext⟩)
  have hu₂_pt : u₂.pt = v.pt + u₂₀ :=
    congrArg Subtype.val ((face₀EquivExtremePoints hQ).apply_symm_apply ⟨v.pt + u₂₀, hu₂_ext⟩)
  have hu₁_ne : u₁ ≠ v := fun h ↦ hu₁₀_ne <| by
    have heq := congrArg Face₀.pt h
    rw [hu₁_pt] at heq
    simpa using sub_eq_zero.mpr heq
  have hu₂_ne : u₂ ≠ v := fun h ↦ hu₂₀_ne <| by
    have heq := congrArg Face₀.pt h
    rw [hu₂_pt] at heq
    simpa using sub_eq_zero.mpr heq
  have hs₁_hull : s₁.1 = convexHull ℝ {v.pt, u₁.pt} := by
    change T.symm '' Ma = convexHull ℝ {v.pt, u₁.pt}
    dsimp [Ma]
    rw [hMa_eq, ← himg_unshift]
    have himg_hull := ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) v.pt :
      EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)).image_convexHull {0, u₁₀})
    change (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) v.pt) '' (convexHull ℝ {0, u₁₀}) =
      convexHull ℝ ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) v.pt) '' {0, u₁₀})
      at himg_hull
    rw [himg_hull]
    congr 1
    ext z
    simp [hu₁_pt]
  have hs₂_hull : s₂.1 = convexHull ℝ {v.pt, u₂.pt} := by
    change T.symm '' Mb = convexHull ℝ {v.pt, u₂.pt}
    dsimp [Mb]
    rw [hMb_eq, ← himg_unshift]
    have himg_hull := ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) v.pt :
      EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)).image_convexHull {0, u₂₀})
    change (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) v.pt) '' (convexHull ℝ {0, u₂₀}) =
      convexHull ℝ ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) v.pt) '' {0, u₂₀})
      at himg_hull
    rw [himg_hull]
    congr 1
    ext z
    simp [hu₂_pt]
  refine ⟨s₁, s₂, hs12, hvs₁, hvs₂, fun s hvs ↦ ?_, u₁, u₂, hu₁_ne, hu₂_ne, hs₁_hull, hs₂_hull, ?_⟩
  · let E₀ : Set (EuclideanSpace ℝ (Fin 3)) := T '' s.1
    have hE₀_face : Convex.IsFace F₀ E₀ := s.2.1.image_affineEquiv T
    have hE₀_ne : E₀.Nonempty := ⟨T v.pt, v.pt, (Face₀.singleton_sub_iff v).mp hvs, rfl⟩
    have hE₀_dim : Module.finrank ℝ (vectorSpan ℝ E₀) = 1 := by
      change Module.finrank ℝ (vectorSpan ℝ ((AffineEquiv.constVAdd ℝ _ (-v.pt)) '' s.1)) = 1
      rw [vectorSpan_constVAdd, s.2.2.2]
    have h0E₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ E₀ :=
      ⟨v.pt, (Face₀.singleton_sub_iff v).mp hvs, by simp [T, vadd_eq_add]⟩
    rcases h_only_two E₀ hE₀_face hE₀_ne hE₀_dim h0E₀ with hMa | hMb
    · left
      apply Subtype.ext
      change s.1 = T.symm '' Ma
      rw [← hMa]
      ext z
      simp [E₀]
    · right
      apply Subtype.ext
      change s.1 = T.symm '' Mb
      rw [← hMb]
      ext z
      simp [E₀]
  · let θ : ℝ := (-t_min) / (t_max - t_min)
    have hdenom : 0 < t_max - t_min := by linarith
    have hθ_pos : 0 < θ := div_pos (neg_pos.mpr ht_min_neg) hdenom
    have hθ_lt : θ < 1 := (div_lt_one hdenom).mpr (by linarith)
    have h_aff_comb : ∀ x y : EuclideanSpace ℝ (Fin 3), ∀ α β r₁ r₂ : ℝ,
        α • (x + r₁ • y) + β • (x + r₂ • y) = (α + β) • x + (α * r₁ + β * r₂) • y :=
      fun _ _ _ _ _ _ ↦ by module
    have hp_comb : (1 - θ) • a + θ • b = p_L := by
      have hmul : (1 - θ) * t_min + θ * t_max = 0 := by
        dsimp [θ]
        have : t_max - t_min ≠ 0 := hdenom.ne'
        field_simp
        ring
      dsimp [a, b]
      rw [h_aff_comb, hmul, zero_smul, add_zero]
      have h1 : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
      rw [h1, one_smul]
    let c₁ : ℝ := ((1 - θ) * t_a) / t₀
    let c₂ : ℝ := (θ * t_b) / t₀
    have hc₁_pos : 0 < c₁ := div_pos (mul_pos (sub_pos.mpr hθ_lt) ht_a_pos) ht₀_pos
    have hc₂_pos : 0 < c₂ := div_pos (mul_pos hθ_pos ht_b_pos) ht₀_pos
    refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, ?_⟩
    have hc₀_eq : c₀ = t₀⁻¹ • p_L := by
      dsimp [p_L]
      rw [inv_smul_smul₀ ht₀_pos.ne']
    have hu₁_sub : v.pt - u₁.pt = -u₁₀ := by rw [hu₁_pt]; abel
    have hu₂_sub : v.pt - u₂.pt = -u₂₀ := by rw [hu₂_pt]; abel
    have hvc₀ : v.pt - c = -c₀ := by dsimp [c₀]; abel
    rw [hvc₀, hc₀_eq, ← hp_comb, ha_eq_t_a, hb_eq_t_b, hu₁_sub, hu₂_sub]
    simp only [smul_add, smul_neg, neg_add, smul_smul, ← mul_assoc]
    have hk₁ : t₀⁻¹ * (1 - θ) * t_a = c₁ := by
      dsimp [c₁]
      ring
    have hk₂ : t₀⁻¹ * θ * t_b = c₂ := by
      dsimp [c₂]
      ring
    rw [hk₁, hk₂]

/-- Every vertex `v` of a facet `F : Face₂ P` of an origin-interior `3`-polytope `P` lies in
exact two edges of `P` contained in `F`, whose other endpoints span a positive cone containing
`v.pt - c` for every `c ∈ intrinsicInterior ℝ F.1`. -/
theorem Face₂.exists_unique_two_edges_and_cone
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) (F : Face₂ P) (v : Face₀ P)
    (hvF : v.1 ⊆ F.1) {c : EuclideanSpace ℝ (Fin 3)} (hc : c ∈ intrinsicInterior ℝ F.1) :
    ∃ e₁ e₂ : Face₁ P, e₁ ≠ e₂ ∧ v.1 ⊆ e₁.1 ∧ e₁.1 ⊆ F.1 ∧ v.1 ⊆ e₂.1 ∧ e₂.1 ⊆ F.1 ∧
      (∀ e : Face₁ P, v.1 ⊆ e.1 → e.1 ⊆ F.1 → e = e₁ ∨ e = e₂) ∧
      ∃ u₁ u₂ : Face₀ P, u₁ ≠ v ∧ u₂ ≠ v ∧
        e₁.1 = convexHull ℝ {v.pt, u₁.pt} ∧ e₂.1 = convexHull ℝ {v.pt, u₂.pt} ∧
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
          v.pt - c = c₁ • (v.pt - u₁.pt) + c₂ • (v.pt - u₂.pt) := by
  have hF_poly : Convex.IsPolytope F.1 := hP.of_isFace F.2.isFace
  have hF_dim : Module.finrank ℝ (vectorSpan ℝ F.1) = 2 :=
    ((isFacet_iff_finrank_two h0).mp F.2).2.2
  let vF : Face₀ F.1 := ⟨v.1, v.2.1.mono F.2.isFace.subset hvF, v.2.2⟩
  have hvF_pt : vF.pt = v.pt := rfl
  obtain ⟨s₁, s₂, hs12, hvs₁, hvs₂, huniq, u₁F, u₂F, hu₁_ne, hu₂_ne, hs₁_hull, hs₂_hull,
    c₁, c₂, hc₁, hc₂, hcone⟩ :=
    exists_unique_two_edges_and_cone_of_dim_two hF_poly hF_dim vF hc
  let e₁ : Face₁ P := ⟨s₁.1, F.2.isFace.trans hP s₁.2.1, s₁.2.2⟩
  let e₂ : Face₁ P := ⟨s₂.1, F.2.isFace.trans hP s₂.2.1, s₂.2.2⟩
  have he12 : e₁ ≠ e₂ := fun h ↦ hs12 (Subtype.ext (congrArg (fun x : Face₁ P ↦ x.1) h))
  have hu₁P : u₁F.pt ∈ P.extremePoints ℝ :=
    (F.2.isFace.extremePoints_eq ▸ u₁F.pt_mem_extremePoints hF_poly).1
  have hu₂P : u₂F.pt ∈ P.extremePoints ℝ :=
    (F.2.isFace.extremePoints_eq ▸ u₂F.pt_mem_extremePoints hF_poly).1
  let u₁ : Face₀ P := (face₀EquivExtremePoints hP).symm ⟨u₁F.pt, hu₁P⟩
  let u₂ : Face₀ P := (face₀EquivExtremePoints hP).symm ⟨u₂F.pt, hu₂P⟩
  have hu₁_pt : u₁.pt = u₁F.pt :=
    congrArg Subtype.val ((face₀EquivExtremePoints hP).apply_symm_apply ⟨u₁F.pt, hu₁P⟩)
  have hu₂_pt : u₂.pt = u₂F.pt :=
    congrArg Subtype.val ((face₀EquivExtremePoints hP).apply_symm_apply ⟨u₂F.pt, hu₂P⟩)
  refine ⟨e₁, e₂, he12, hvs₁, s₁.2.1.subset, hvs₂, s₂.2.1.subset, fun e hve heF ↦ ?_,
    u₁, u₂, fun h ↦ hu₁_ne (Face₀.pt_injective (hu₁_pt.symm.trans (congrArg Face₀.pt h))),
    fun h ↦ hu₂_ne (Face₀.pt_injective (hu₂_pt.symm.trans (congrArg Face₀.pt h))),
    by rw [hu₁_pt]; exact hs₁_hull, by rw [hu₂_pt]; exact hs₂_hull,
    c₁, c₂, hc₁, hc₂, by rw [hu₁_pt, hu₂_pt]; exact hcone⟩
  let s : Face₁ F.1 := ⟨e.1, e.2.1.mono F.2.isFace.subset heF, e.2.2⟩
  rcases huniq s hve with hs | hs
  · exact Or.inl (Subtype.ext (congrArg (fun x : Face₁ F.1 ↦ x.1) hs))
  · exact Or.inr (Subtype.ext (congrArg (fun x : Face₁ F.1 ↦ x.1) hs))

/-- The `1`-skeleton multigraph of any `2`-dimensional convex polytope in `ℝ³` is connected. -/
theorem connected_polytopeGraph_of_dim_two
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Convex.IsPolytope Q)
    (hdim : Module.finrank ℝ (vectorSpan ℝ Q) = 2) :
    (polytopeGraph hQ).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  have hQne : Q.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, vectorSpan_empty, finrank_bot] at hdim
    omega
  obtain ⟨v₀, hv₀⟩ : (Q.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hQne.ne_empty (by rw [hQ.convexHull_extremePoints, hemp, convexHull_empty])
  refine ⟨⟨(face₀EquivExtremePoints hQ).symm ⟨v₀, hv₀⟩, trivial⟩, fun u v _ _ ↦ ?_⟩
  by_contra hnot
  let A : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x ∈ Q.extremePoints ℝ | ∃ w : Face₀ Q, w.pt = x ∧ (polytopeGraph hQ).Reachable u w}
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Q.extremePoints ℝ \ A
  have huA : u.pt ∈ A := ⟨u.pt_mem_extremePoints hQ, u, rfl, Graph.Reachable.refl trivial⟩
  have hvB : v.pt ∈ B := ⟨v.pt_mem_extremePoints hQ, fun ⟨_, w, hwx, hr⟩ ↦
    hnot ((Face₀.pt_injective hwx) ▸ hr)⟩
  obtain ⟨G, hGQ, hGne, hGQ_ne, ⟨a, haG, haA⟩, ⟨b, hbG, hbB⟩⟩ :=
    exists_proper_supportFaceSet_mem_both hQ hdim.ge
      (fun x hx ↦ by by_cases hxA : x ∈ A <;> [exact Or.inl hxA; exact Or.inr ⟨hx, hxA⟩])
      ⟨u.pt, u.pt_mem_extremePoints hQ, huA⟩ ⟨v.pt, v.pt_mem_extremePoints hQ, hvB⟩
  have hab : a ≠ b := fun h ↦ hbB.2 (h ▸ haA)
  have hdim_lt : Module.finrank ℝ (vectorSpan ℝ G) < 2 := by
    have hlt := Convex.affineDim_lt_of_isFace_ne hQ.convex hGQ hGne hGQ_ne
    rw [Convex.affineDim_def, Convex.affineDim_def] at hlt
    rw [hdim] at hlt
    exact hlt
  have hdim_ge : 1 ≤ Module.finrank ℝ (vectorSpan ℝ G) := by
    by_contra h0dim
    have hsub : G.Subsingleton :=
      (Convex.affineDim_eq_zero_iff_subsingleton (P := G)).mp
        (by rw [Convex.affineDim_def]; omega)
    exact hab (hsub (extremePoints_subset haG) (extremePoints_subset hbG))
  have hdim_eq : Module.finrank ℝ (vectorSpan ℝ G) = 1 := by omega
  let e : Face₁ Q := ⟨G, hGQ, hGne, hdim_eq⟩
  obtain ⟨_, wA, hwA_pt, hrA⟩ := haA
  have hbQ : b ∈ Q.extremePoints ℝ := (hGQ.extremePoints_eq ▸ hbG).1
  let wB : Face₀ Q := (face₀EquivExtremePoints hQ).symm ⟨b, hbQ⟩
  have hwB_pt : wB.pt = b :=
    congrArg Subtype.val ((face₀EquivExtremePoints hQ).apply_symm_apply ⟨b, hbQ⟩)
  have hlink : (polytopeGraph hQ).IsLink e wA wB :=
    ⟨fun h ↦ hab (hwA_pt ▸ hwB_pt ▸ congrArg Face₀.pt h),
      (Face₀.singleton_sub_iff wA).mpr (hwA_pt ▸ extremePoints_subset haG),
      (Face₀.singleton_sub_iff wB).mpr (hwB_pt ▸ extremePoints_subset hbG)⟩
  exact hbB.2 ⟨hbQ, wB, hwB_pt, hrA.trans hlink.reachable⟩

/-- Given a convex polytope `P ⊆ EuclideanSpace ℝ (Fin 3)`, there exists a vector `ℓ` such that
`v ↦ ⟪v.pt, ℓ⟫` is injective on `Face₀ P`. -/
theorem exists_linear_injective_on_face₀
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P) :
    ∃ ℓ : EuclideanSpace ℝ (Fin 3), Function.Injective (fun v : Face₀ P ↦ ⟪v.pt, ℓ⟫) := by
  classical
  let _ := fintypeFace₀ hP
  let γ (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[1, t, t ^ 2]
  let diffPoly (u v : Face₀ P) : ℝ[X] :=
    C ((u.pt - v.pt) 0) + C ((u.pt - v.pt) 1) * X + C ((u.pt - v.pt) 2) * X ^ 2
  have h_eval : ∀ (u v : Face₀ P) (t : ℝ), (diffPoly u v).eval t = ⟪u.pt - v.pt, γ t⟫ := by
    intro u v t
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [diffPoly, γ]
    ring
  have h_ne_zero : ∀ {u v : Face₀ P}, u ≠ v → diffPoly u v ≠ 0 := by
    intro u v huv h0
    have hsub_ne : u.pt - v.pt ≠ 0 := sub_ne_zero.mpr (Face₀.pt_injective.ne huv)
    let d0 : ℝ := (u.pt - v.pt) 0
    let d1 : ℝ := (u.pt - v.pt) 1
    let d2 : ℝ := (u.pt - v.pt) 2
    have h0' : C d0 + C d1 * X + C d2 * X ^ 2 = 0 := h0
    have hc0 : d0 = 0 := by simpa using congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0'
    have hc1 : d1 = 0 := by simpa using congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0'
    have hc2 : d2 = 0 := by simpa using congrArg (fun p : ℝ[X] ↦ p.coeff 2) h0'
    apply hsub_ne
    ext i
    fin_cases i <;> simp [d0, d1, d2, hc0, hc1, hc2]
  have h_deg : ∀ u v : Face₀ P, (diffPoly u v).roots.toFinset.card ≤ 2 := by
    intro u v
    calc (diffPoly u v).roots.toFinset.card
        ≤ (diffPoly u v).roots.card := Multiset.toFinset_card_le _
      _ ≤ (diffPoly u v).natDegree := Polynomial.card_roots' _
      _ ≤ 2 := by
        dsimp [diffPoly]
        refine (natDegree_add_le _ _).trans
          (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
        · simp
        · exact (natDegree_C_mul_le _ _).trans (by norm_num)
        · exact (natDegree_C_mul_le _ _).trans (by simp)
  let pairs : Finset (Face₀ P × Face₀ P) :=
    (Finset.univ : Finset (Face₀ P × Face₀ P)).filter (fun q ↦ q.1 ≠ q.2)
  let bad : Finset ℝ := pairs.biUnion (fun q ↦ (diffPoly q.1 q.2).roots.toFinset)
  have hbad_card : bad.card ≤ 2 * pairs.card := by
    calc bad.card
        ≤ ∑ q ∈ pairs, (diffPoly q.1 q.2).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ pairs, 2 := Finset.sum_le_sum fun q _ ↦ h_deg q.1 q.2
      _ = 2 * pairs.card := by simp [mul_comm]
  let cand : Finset ℝ := (Finset.range (2 * pairs.card + 1)).image (Nat.cast : ℕ → ℝ)
  have hcand_card : cand.card = 2 * pairs.card + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨t, ht_cand, ht_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (by omega : bad.card < cand.card)
  refine ⟨γ t, fun u v heq ↦ ?_⟩
  by_contra huv
  have hp_mem : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have ht_not_mem : t ∉ (diffPoly u v).roots.toFinset :=
    fun hmem ↦ ht_not_bad (Finset.mem_biUnion.mpr ⟨(u, v), hp_mem, hmem⟩)
  have ht_not_root : t ∉ (diffPoly u v).roots := fun hmem ↦
    ht_not_mem (Multiset.mem_toFinset.mpr hmem)
  have heval_ne : (diffPoly u v).eval t ≠ 0 := by
    intro hev0
    exact ht_not_root ((Polynomial.mem_roots (h_ne_zero huv)).mpr hev0)
  apply heval_ne
  have heq' : ⟪u.pt, γ t⟫ = ⟪v.pt, γ t⟫ := heq
  rw [h_eval, inner_sub_left, heq', sub_self]

/-- Intersecting a face `G` of `P` with any set `H` yields a face of `P ∩ H`. -/
theorem isFace_inter_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P G H : Set E} (hG : Convex.IsFace P G) : Convex.IsFace (P ∩ H) (G ∩ H) := by
  rintro ⟨x₀, hx₀G, hx₀H⟩
  obtain ⟨l, hl⟩ := hG ⟨x₀, hx₀G⟩
  refine ⟨l, Subset.antisymm (fun x ⟨hxG, hxH⟩ ↦ ?_) (fun x ⟨⟨hxP, hxH⟩, hmax⟩ ↦ ?_)⟩
  · have hx' : x ∈ {y ∈ P | ∀ z ∈ P, l z ≤ l y} := hl ▸ hxG
    exact ⟨⟨hx'.1, hxH⟩, fun y ⟨hyP, _⟩ ↦ hx'.2 y hyP⟩
  · have hx₀' : x₀ ∈ {y ∈ P | ∀ z ∈ P, l z ≤ l y} := hl ▸ hx₀G
    refine ⟨?_, hxH⟩
    rw [hl]
    exact ⟨hxP, fun y hyP ↦ (hx₀'.2 y hyP).trans (hmax x₀ ⟨hx₀'.1, hx₀H⟩)⟩

/-- Any three real numbers can be ordered by three distinct indices `a, b, c : Fin 3`. -/
theorem exists_middle_of_three_reals (x₁ x₂ x₃ : ℝ) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ![x₁, x₂, x₃] a ≤ ![x₁, x₂, x₃] b ∧ ![x₁, x₂, x₃] b ≤ ![x₁, x₂, x₃] c := by
  rcases le_total x₁ x₂ with h12 | h21
  · rcases le_total x₂ x₃ with h23 | h32
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, h23⟩
    · rcases le_total x₁ x₃ with h13 | h31
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h13, h32⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h31, h12⟩
  · rcases le_total x₁ x₃ with h13 | h31
    · exact ⟨1, 0, 2, by decide, by decide, by decide, h21, h13⟩
    · rcases le_total x₂ x₃ with h23 | h32
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h23, h31⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, h32, h21⟩

/-- A `1`-face containing two distinct vertices `q₁ ≠ q₂` equals `convexHull ℝ {q₁.pt, q₂.pt}`. -/
theorem face₁_eq_convexHull_of_two
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Convex.IsPolytope Q)
    (s : Face₁ Q) {q₁ q₂ : Face₀ Q} (hq12 : q₁ ≠ q₂)
    (hq₁ : q₁.1 ⊆ s.1) (hq₂ : q₂.1 ⊆ s.1) :
    s.1 = convexHull ℝ {q₁.pt, q₂.pt} := by
  obtain ⟨a, b, hab, hs_hull, h_only⟩ := s.exists_endpoints hQ
  rcases (h_only q₁).mp hq₁ with rfl | rfl <;> rcases (h_only q₂).mp hq₂ with rfl | rfl
  · exact False.elim (hq12 rfl)
  · exact hs_hull
  · rw [hs_hull, Set.pair_comm]
  · exact False.elim (hq12 rfl)

/-- Strict positivity of `⟪· - v₀, n⟫` on extreme points of a polytope `Q` extends to all of `Q`. -/
theorem inner_pos_of_mem_convexHull
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Convex.IsPolytope Q)
    {v₀ y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ Q) (n : EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ z ∈ Q.extremePoints ℝ, 0 < ⟪z - v₀, n⟫) :
    0 < ⟪y - v₀, n⟫ := by
  classical
  let V_Q : Finset (EuclideanSpace ℝ (Fin 3)) := hQ.extremePoints_finite.toFinset
  have hy_hull : y ∈ convexHull ℝ (V_Q : Set (EuclideanSpace ℝ (Fin 3))) := by
    simpa [V_Q] using hQ.convexHull_extremePoints ▸ hy
  obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ := Finset.mem_convexHull'.mp hy_hull
  have h_all : ∀ z ∈ V_Q, 0 < ⟪z - v₀, n⟫ := fun z hz ↦
    hpos z (hQ.extremePoints_finite.mem_toFinset.mp hz)
  have h_sum_pos : 0 < ∑ z ∈ V_Q, c z * ⟪z - v₀, n⟫ := by
    by_contra hle0
    have h_nn : ∀ z ∈ V_Q, 0 ≤ c z * ⟪z - v₀, n⟫ := fun z hz ↦
      mul_nonneg (hc_nn z hz) (h_all z hz).le
    have h_each0 := (Finset.sum_eq_zero_iff_of_nonneg h_nn).mp
      (le_antisymm (not_lt.mp hle0) (Finset.sum_nonneg h_nn))
    have hc0 : ∀ z ∈ V_Q, c z = 0 := fun z hz ↦
      (mul_eq_zero.mp (h_each0 z hz)).resolve_right (h_all z hz).ne'
    linarith [Finset.sum_eq_zero hc0]
  have hvec : y - v₀ = ∑ z ∈ V_Q, c z • (z - v₀) := by
    calc y - v₀
        = (∑ z ∈ V_Q, c z • z) - (∑ z ∈ V_Q, c z) • v₀ := by rw [hc_eq, hc_sum, one_smul]
      _ = ∑ z ∈ V_Q, (c z • z - c z • v₀) := by rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      _ = ∑ z ∈ V_Q, c z • (z - v₀) := Finset.sum_congr rfl fun z _ ↦ (smul_sub (c z) z v₀).symm
  have heq : ⟪y - v₀, n⟫ = ∑ z ∈ V_Q, c z * ⟪z - v₀, n⟫ := by
    rw [hvec, sum_inner]
    exact Finset.sum_congr rfl fun z _ ↦ real_inner_smul_left (z - v₀) n (c z)
  exact heq ▸ h_sum_pos

/-- Cardinality transfer for filtered subtypes across an equivalence. -/
theorem card_filter_subtype_eq
    {α β : Type*} [Fintype α] [Fintype β]
    (p : α → Prop) [DecidablePred p]
    (q : {x : α // p x} → Prop) [∀ x, Decidable (q x)]
    (e : {x : α // p x} ≃ β) (r : β → Prop) [DecidablePred r]
    (hqr : ∀ x : {x : α // p x}, q x ↔ r (e x)) :
    (Finset.univ.filter (fun x : α ↦ ∃ hx : p x, q ⟨x, hx⟩)).card =
      (Finset.univ.filter r).card := by
  refine Finset.card_bij (fun x hx ↦ e ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
    (fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hqr _).mp (Finset.mem_filter.mp hx).2.2⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ congrArg Subtype.val (e.injective heq))
    (fun b hb ↦ ⟨(e.symm b).1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (e.symm b).2,
        (hqr (e.symm b)).mpr (by simpa using (Finset.mem_filter.mp hb).2)⟩,
      by simp⟩)

/-- An extreme point cannot be the midpoint of `x + η` and `x - η` for `η ≠ 0`. -/
theorem false_of_mem_extremePoints_midpoint
    {Q : Set (EuclideanSpace ℝ (Fin 3))} {x η : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Q.extremePoints ℝ) (hp : x + η ∈ Q) (hm : x - η ∈ Q) (hη : η ≠ 0) : False := by
  have h := hx.2 hp hm ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  exact hη (add_left_cancel (h.trans (add_zero x).symm))

/-- For any `2`-polytope `Q ⊆ EuclideanSpace ℝ (Fin 3)` with nonempty intrinsic interior and any
functional `g x = ⟪x - v₀, ℓ⟫` that never vanishes on `Face₀ Q`, if both `{q | g q.pt < 0}`
and its complement are nonempty, then the cut of `1`-faces of `Q` where `g` changes sign has
cardinality between `1` and `2`. -/
theorem cut_card_bounds
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : Convex.IsPolytope Q)
    (hQ_dim : Module.finrank ℝ (vectorSpan ℝ Q) = 2)
    (v₀ ℓ : EuclideanSpace ℝ (Fin 3))
    (hg_ne : ∀ q : Face₀ Q, ⟪q.pt - v₀, ℓ⟫ ≠ 0)
    (V_neg : Finset (Face₀ Q)) (E_cut : Finset (Face₁ Q))
    (hV_mem : ∀ q : Face₀ Q, q ∈ V_neg ↔ ⟪q.pt - v₀, ℓ⟫ < 0)
    (hE_mem : ∀ s : Face₁ Q, s ∈ E_cut ↔
      (∃ q₁ : Face₀ Q, q₁.1 ⊆ s.1 ∧ ⟪q₁.pt - v₀, ℓ⟫ < 0) ∧
        (∃ q₂ : Face₀ Q, q₂.1 ⊆ s.1 ∧ 0 < ⟪q₂.pt - v₀, ℓ⟫))
    (hV_ne : V_neg.Nonempty) (hV_not_univ : ∃ q_p : Face₀ Q, q_p ∉ V_neg) :
    1 ≤ E_cut.card ∧ E_cut.card ≤ 2 := by
  obtain ⟨q_n, hqn⟩ := hV_ne
  obtain ⟨q_p, hqp⟩ := hV_not_univ
  have hcut_ne : E_cut.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hstep : ∀ {x y : Face₀ Q},
        (polytopeGraph hQ).Adj x y → x ∈ V_neg → y ∈ V_neg := by
      intro x y hadj hx
      by_contra hy
      obtain ⟨s, hs_link⟩ := hadj
      have hxs : x.1 ⊆ s.1 := hs_link.2.1
      have hys : y.1 ⊆ s.1 := hs_link.2.2
      have hx_neg : ⟪x.pt - v₀, ℓ⟫ < 0 := (hV_mem x).mp hx
      have hy_not_neg : ¬ (⟪y.pt - v₀, ℓ⟫ < 0) := fun h ↦ hy ((hV_mem y).mpr h)
      have hy_pos : 0 < ⟪y.pt - v₀, ℓ⟫ := lt_of_le_of_ne (not_lt.mp hy_not_neg) (hg_ne y).symm
      have hs_cut : s ∈ E_cut := (hE_mem s).mpr ⟨⟨x, hxs, hx_neg⟩, ⟨y, hys, hy_pos⟩⟩
      rw [hemp] at hs_cut
      exact Finset.notMem_empty s hs_cut
    have hconn := connected_polytopeGraph_of_dim_two hQ hQ_dim
    have hreach : (polytopeGraph hQ).Reachable q_n q_p := hconn.reachable trivial trivial
    have hqp_neg : q_p ∈ V_neg :=
      hreach.elim fun w ↦
        w.rec (motive := fun x y _ ↦ (x ∈ V_neg → y ∈ V_neg)) (fun hx ↦ hx)
          (fun {_ _ _} _ hbc _ ih hx ↦ ih (hstep hbc.adj hx)) hqn
    exact hqp hqp_neg
  have hcut_le : E_cut.card ≤ 2 := by
    classical
    by_contra hgt
    have hgt2 : 2 < E_cut.card := Nat.lt_of_not_le hgt
    obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by omega : 0 < E_cut.card)
    have hcard1 : 1 < (E_cut.erase s₁).card := by rw [Finset.card_erase_of_mem hs₁]; omega
    obtain ⟨s₂, hs₂'⟩ := Finset.card_pos.mp (by omega : 0 < (E_cut.erase s₁).card)
    obtain ⟨hs12, hs₂⟩ := Finset.mem_erase.mp hs₂'
    have hcard2 : 0 < ((E_cut.erase s₁).erase s₂).card := by
      rw [Finset.card_erase_of_mem hs₂']; omega
    obtain ⟨s₃, hs₃''⟩ := Finset.card_pos.mp hcard2
    obtain ⟨hs23, hs₃'⟩ := Finset.mem_erase.mp hs₃''
    obtain ⟨hs13, hs₃⟩ := Finset.mem_erase.mp hs₃'
    have h_cut_pt : ∀ s ∈ E_cut, ∃ p : EuclideanSpace ℝ (Fin 3),
        p ∈ s.1 ∧ ⟪p - v₀, ℓ⟫ = 0 ∧
        ∀ s' : Face₁ Q, p ∈ s'.1 → s = s' := by
      intro s hs
      obtain ⟨⟨q₁, hq₁s, hq₁n⟩, ⟨q₂, hq₂s, hq₂p⟩⟩ := (hE_mem s).mp hs
      have hq12 : q₁ ≠ q₂ := fun h ↦ by subst h; linarith
      have hs_hull_q : s.1 = convexHull ℝ {q₁.pt, q₂.pt} :=
        face₁_eq_convexHull_of_two hQ s hq12 hq₁s hq₂s
      let t : ℝ := (-⟪q₁.pt - v₀, ℓ⟫) / (⟪q₂.pt - v₀, ℓ⟫ - ⟪q₁.pt - v₀, ℓ⟫)
      have hdenom : 0 < ⟪q₂.pt - v₀, ℓ⟫ - ⟪q₁.pt - v₀, ℓ⟫ := by linarith
      have ht_pos : 0 < t := div_pos (neg_pos.mpr hq₁n) hdenom
      have ht_lt : t < 1 := (div_lt_one hdenom).mpr (by linarith)
      let p : EuclideanSpace ℝ (Fin 3) := (1 - t) • q₁.pt + t • q₂.pt
      have hp_s : p ∈ s.1 :=
        (s.2.1.convex hQ.convex) ((Face₀.singleton_sub_iff q₁).mp hq₁s)
          ((Face₀.singleton_sub_iff q₂).mp hq₂s)
          (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
      have hp_inner : ⟪p - v₀, ℓ⟫ = 0 := by
        have hvec : p - v₀ = (1 - t) • (q₁.pt - v₀) + t • (q₂.pt - v₀) := by
          dsimp [p]; module
        rw [hvec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        dsimp [t]
        have : ⟪q₂.pt - v₀, ℓ⟫ - ⟪q₁.pt - v₀, ℓ⟫ ≠ 0 := hdenom.ne'
        field_simp
        ring
      refine ⟨p, hp_s, hp_inner, fun s' hp_s' ↦ ?_⟩
      let M : Set (EuclideanSpace ℝ (Fin 3)) := Convex.minimalFace Q p
      have hM_face : Convex.IsFace Q M := Convex.isFace_minimalFace hQ (s.2.1.subset hp_s)
      have hq₁M : q₁.pt ∈ M :=
        hM_face.mem_left_of_open_combo q₁.pt_mem_polytope q₂.pt_mem_polytope
          ⟨ht_pos, ht_lt⟩ (Convex.mem_minimalFace Q p)
      have hq₂M : q₂.pt ∈ M :=
        hM_face.mem_right_of_open_combo q₁.pt_mem_polytope q₂.pt_mem_polytope
          ⟨ht_pos, ht_lt⟩ (Convex.mem_minimalFace Q p)
      have hsM : s.1 ⊆ M := by
        rw [hs_hull_q]
        exact convexHull_min (by rintro z (rfl | rfl) <;> assumption) (hM_face.convex hQ.convex)
      have hss' : s.1 ⊆ s'.1 := hsM.trans (Convex.minimalFace_subset s'.2.1 hp_s')
      apply Subtype.ext
      by_contra hne
      have hlt := Convex.affineDim_lt_of_isFace_ne (hQ.of_isFace s'.2.1).convex
        (s.2.1.mono s'.2.1.subset hss') s.2.2.1 hne
      rw [Convex.affineDim_def, Convex.affineDim_def] at hlt
      rw [s.2.2.2, s'.2.2.2] at hlt
      omega
    obtain ⟨p₁, hp₁_s, hp₁_inner, hp₁_uniq⟩ := h_cut_pt s₁ hs₁
    obtain ⟨p₂, hp₂_s, hp₂_inner, hp₂_uniq⟩ := h_cut_pt s₂ hs₂
    obtain ⟨p₃, hp₃_s, hp₃_inner, hp₃_uniq⟩ := h_cut_pt s₃ hs₃
    let W_Q : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := vectorSpan ℝ Q
    let φ : W_Q →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin 3)), ℓ⟫
        map_add' := fun x y ↦ inner_add_left _ _ _
        map_smul' := fun c x ↦ real_inner_smul_left _ _ _ }
    have h_range_pos : 0 < Module.finrank ℝ (LinearMap.range φ) := by
      obtain ⟨⟨q_a, -, hqa_n⟩, ⟨q_b, -, hqb_p⟩⟩ := (hE_mem s₁).mp hs₁
      have hsub_mem : q_b.pt - q_a.pt ∈ W_Q :=
        vsub_mem_vectorSpan ℝ q_b.pt_mem_polytope q_a.pt_mem_polytope
      have hne0 : φ ⟨q_b.pt - q_a.pt, hsub_mem⟩ ≠ 0 := by
        dsimp [φ]
        rw [show q_b.pt - q_a.pt = (q_b.pt - v₀) - (q_a.pt - v₀) by abel, inner_sub_left]
        linarith
      exact Module.finrank_pos_iff (R := ℝ).mpr ⟨⟨⟨_, ⟨_, rfl⟩⟩, 0, Subtype.coe_ne_coe.mp hne0⟩⟩
    have h_range_le : Module.finrank ℝ (LinearMap.range φ) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ)
    have h_range_dim : Module.finrank ℝ (LinearMap.range φ) = 1 := by omega
    have h_dim_sum := LinearMap.finrank_range_add_finrank_ker φ
    have hW_Q_dim : Module.finrank ℝ W_Q = 2 := hQ_dim
    rw [h_range_dim, hW_Q_dim] at h_dim_sum
    have h_ker_dim : Module.finrank ℝ (LinearMap.ker φ) = 1 := by omega
    have hnt : Nontrivial (LinearMap.ker φ) := Module.finrank_pos_iff (R := ℝ).mp (by omega)
    obtain ⟨ξ_I, hξ_I_ne⟩ := exists_ne (0 : LinearMap.ker φ)
    have h_ker_span : Submodule.span ℝ {ξ_I} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hξ_I_ne, h_ker_dim])
    have h_line_coord : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ Q → ⟪p - v₀, ℓ⟫ = 0 →
        ∃ τ : ℝ, p = p₁ + τ • ((ξ_I : W_Q) : EuclideanSpace ℝ (Fin 3)) := by
      intro p hpQ hp_in
      have hsub_WQ : p - p₁ ∈ W_Q := vsub_mem_vectorSpan ℝ hpQ (s₁.2.1.subset hp₁_s)
      have hsub_ker : (⟨p - p₁, hsub_WQ⟩ : W_Q) ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker]
        dsimp [φ]
        rw [show p - p₁ = (p - v₀) - (p₁ - v₀) by abel, inner_sub_left, hp_in, hp₁_inner,
          sub_zero]
      obtain ⟨τ, hτ⟩ := Submodule.mem_span_singleton.mp
        (h_ker_span ▸ Submodule.mem_top :
          (⟨⟨p - p₁, hsub_WQ⟩, hsub_ker⟩ : LinearMap.ker φ) ∈ Submodule.span ℝ {ξ_I})
      have hval := congrArg (fun z : LinearMap.ker φ ↦ ((z : W_Q) : EuclideanSpace ℝ (Fin 3))) hτ
      change τ • ((ξ_I : W_Q) : EuclideanSpace ℝ (Fin 3)) = p - p₁ at hval
      exact ⟨τ, by rw [hval]; abel⟩
    obtain ⟨τ₁, hτ₁⟩ := h_line_coord p₁ (s₁.2.1.subset hp₁_s) hp₁_inner
    obtain ⟨τ₂, hτ₂⟩ := h_line_coord p₂ (s₂.2.1.subset hp₂_s) hp₂_inner
    obtain ⟨τ₃, hτ₃⟩ := h_line_coord p₃ (s₃.2.1.subset hp₃_s) hp₃_inner
    let pts : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![p₁, p₂, p₃]
    let edges : Fin 3 → Face₁ Q := ![s₁, s₂, s₃]
    let τs : Fin 3 → ℝ := ![τ₁, τ₂, τ₃]
    have h_pts_mem : ∀ i : Fin 3, pts i ∈ (edges i).1 := fun i ↦ by
      fin_cases i <;> assumption
    have h_pts_uniq : ∀ i : Fin 3, ∀ s' : Face₁ Q, pts i ∈ s'.1 → edges i = s' := fun i ↦ by
      fin_cases i <;> assumption
    have h_pts_eq : ∀ i : Fin 3,
        pts i = p₁ + τs i • ((ξ_I : W_Q) : EuclideanSpace ℝ (Fin 3)) := fun i ↦ by
      fin_cases i <;> assumption
    have h_edges_inj : Function.Injective edges := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact False.elim (hs12 hij) | exact False.elim (hs12 hij.symm)
        | exact False.elim (hs13 hij) | exact False.elim (hs13 hij.symm)
        | exact False.elim (hs23 hij) | exact False.elim (hs23 hij.symm)
    have h_τ_inj : Function.Injective τs := fun i j hij ↦
      h_edges_inj (h_pts_uniq i (edges j)
        ((by rw [h_pts_eq i, h_pts_eq j, hij] : pts i = pts j) ▸ h_pts_mem j))
    obtain ⟨i_a, i_b, i_c, hab, hac, hbc, hle_ab, hle_bc⟩ :=
      exists_middle_of_three_reals τ₁ τ₂ τ₃
    have hlt_ab : τs i_a < τs i_b := lt_of_le_of_ne hle_ab (h_τ_inj.ne hab)
    have hlt_bc : τs i_b < τs i_c := lt_of_le_of_ne hle_bc (h_τ_inj.ne hbc)
    let μ : ℝ := (τs i_b - τs i_a) / (τs i_c - τs i_a)
    have hdenom : 0 < τs i_c - τs i_a := by linarith
    have hμ_pos : 0 < μ := div_pos (sub_pos.mpr hlt_ab) hdenom
    have hμ_lt : μ < 1 := (div_lt_one hdenom).mpr (by linarith)
    have h_comb_pts : (1 - μ) • pts i_a + μ • pts i_c = pts i_b := by
      rw [h_pts_eq i_a, h_pts_eq i_b, h_pts_eq i_c]
      have hcoef : (1 - μ) * τs i_a + μ * τs i_c = τs i_b := by
        dsimp [μ]; have : τs i_c - τs i_a ≠ 0 := hdenom.ne'; field_simp; ring
      calc (1 - μ) • (p₁ + τs i_a • ((ξ_I : W_Q) : EuclideanSpace ℝ (Fin 3))) +
            μ • (p₁ + τs i_c • ((ξ_I : W_Q) : EuclideanSpace ℝ (Fin 3)))
          = ((1 - μ) + μ) • p₁ +
              ((1 - μ) * τs i_a + μ * τs i_c) • ((ξ_I : W_Q) : EuclideanSpace ℝ (Fin 3)) := by
            module
        _ = p₁ + τs i_b • ((ξ_I : W_Q) : EuclideanSpace ℝ (Fin 3)) := by
            rw [sub_add_cancel, one_smul, hcoef]
    exact hab (h_edges_inj (h_pts_uniq i_a (edges i_b)
      ((edges i_b).2.1.mem_left_of_open_combo ((edges i_a).2.1.subset (h_pts_mem i_a))
        ((edges i_c).2.1.subset (h_pts_mem i_c)) ⟨hμ_pos, hμ_lt⟩
        (h_comb_pts ▸ h_pts_mem i_b))))
  exact ⟨Finset.card_pos.mpr hcut_ne, hcut_le⟩

end TwoPolytopeVertexCone

end Papers.arxiv_2409_15227

