module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Arnal,
   "The distance function to a finite set is a topological Morse function",
   arXiv:2407.15578 (v1), https://arxiv.org/abs/2407.15578. Original paper
   copyright (c) 2024 Charles Arnal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Optimization.Conic.ProperCone

/-!
# Conic Separation and Directional Margins for Point Clouds

This module formalizes the Hilbert-space and Euclidean conic separation lemmas and compact-sphere
directional margin bounds underlying the topological Morse classification of distance functions to
finite sets (`arXiv:2407.15578v1`):

1. **Interior–dual cone intersection**: if a convex cone `C` in a complete real inner product space
   has nonempty topological interior and nontrivial inner dual `ProperCone.innerDual C ≠ {0}`, then
   `0 ∉ interior C` and `interior C ∩ ProperCone.innerDual C` is nonempty (with every intersection
   vector automatically nonzero).
2. **Directional separation for affinely spanning sets**: if `X ⊆ ℝ^m` affinely spans `ℝ^m` and lies
   in a closed homogeneous half-space `{x | 0 ≤ ⟪v₀, x⟫_ℝ}` (`v₀ ≠ 0`), then its inner dual cone
   `K = ProperCone.innerDual X` is salient, its bidual `K* = ProperCone.innerDual K` has nonempty
   interior, and any `v = -u` with `u ∈ interior K* ∩ K` satisfies `v ≠ 0`, `⟪v, x⟫_ℝ ≤ 0` on `X`,
   and `∃ x ∈ X, 0 < ⟪x, w⟫_ℝ` (attaining a strictly positive maximum when `X` is compact or
   finite) whenever `w ≠ 0` and `⟪v, w⟫_ℝ ≤ 0`.
3. **Quantitative unit-sphere and half-sphere margins**: uniform linear inner-product lower bounds
   `lam * ‖w‖ ≤ ⟪w, x⟫_ℝ` on `{w | ⟪u, w⟫_ℝ ≤ 0}` when a nonpositive direction exists, and
   `lam * ‖w‖ ≤ 2 * ⟪w, x⟫_ℝ` on all of `ℝ^m` (`0 < m`) when no nonpositive direction exists, plus
   the cardinality lower bound `2 ≤ X.ncard` for finite affinely spanning subsets of `ℝ^m` (`0 < m`)
   and concrete planar witnesses in `ℝ²`.

## Main declarations

- `Papers.arxiv_2407_15578.TopologicalMorse.zero_notMem_interior_of_innerDual_ne_zero`,
  `Papers.arxiv_2407_15578.TopologicalMorse.ne_zero_of_mem_interior_of_innerDual_ne_zero`,
  `Papers.arxiv_2407_15578.TopologicalMorse.interior_inter_innerDual_nonempty`,
  `Papers.arxiv_2407_15578.TopologicalMorse.interior_inter_innerDual_nonempty_euclidean`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_mem_interior_inter_innerDual_ne_zero`: conic
  interior–dual intersection and nonvanishing of interior–dual witnesses.
- `Papers.arxiv_2407_15578.TopologicalMorse.isSalient_innerDual_of_affineSpan_eq_top`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_vec_inner_nonpos_and_exists_inner_pos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_vec_inner_nonpos_and_isGreatest_inner_pos`,
  `TopologicalMorse.exists_vec_inner_nonpos_and_isGreatest_inner_pos_of_finite`:
  directional separation vector `v ≠ 0` for affinely spanning sets in a closed half-space.
- `Papers.arxiv_2407_15578.TopologicalMorse.exists_unit_vec_and_pos_margin_of_exists_inner_nonpos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_pos_margin_of_not_exists_inner_nonpos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.two_le_ncard_of_affineSpan_eq_top`: quantitative
  compactness margins and finite point-cloud cardinality bound.
- `Papers.arxiv_2407_15578.TopologicalMorse.planarThreePointCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.planarSimplexCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.nonnegOrthant_two_interior_inter_innerDual_nonempty`,
  `Papers.arxiv_2407_15578.TopologicalMorse.mem_interior_inter_innerDual_nonnegOrthant_two`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isSalient_innerDual_planarThreePointCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.not_isSalient_bidual_planarThreePointCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_unit_vec_and_pos_margin_planarThreePointCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_pos_margin_planarSimplexCloud`: concrete `ℝ²`
  witnesses.

## Source correspondence

- Lemma 2.4 (`main.tex`, lines 349–378):
  `Papers.arxiv_2407_15578.TopologicalMorse.zero_notMem_interior_of_innerDual_ne_zero`,
  `Papers.arxiv_2407_15578.TopologicalMorse.ne_zero_of_mem_interior_of_innerDual_ne_zero`,
  `Papers.arxiv_2407_15578.TopologicalMorse.interior_inter_innerDual_nonempty`,
  `Papers.arxiv_2407_15578.TopologicalMorse.interior_inter_innerDual_nonempty_euclidean`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_mem_interior_inter_innerDual_ne_zero`.
- Lemma 2.3 (`main.tex`, lines 322–346):
  `Papers.arxiv_2407_15578.TopologicalMorse.isSalient_innerDual_of_affineSpan_eq_top`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_vec_inner_nonpos_and_exists_inner_pos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_vec_inner_nonpos_and_isGreatest_inner_pos`,
  `TopologicalMorse.exists_vec_inner_nonpos_and_isGreatest_inner_pos_of_finite`.
- Proposition 2.1 and Proposition 2.2 (Inequality (3), `main.tex`, lines 187–203 and 239–251):
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_pos_margin_of_not_exists_inner_nonpos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_unit_vec_and_pos_margin_of_exists_inner_nonpos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.two_le_ncard_of_affineSpan_eq_top`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2407_15578.TopologicalMorse

/-! ### Hilbert-space and Euclidean conic separation -/

section ConicSeparation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma exists_mem_innerDual_ne_zero {s : Set E}
    (hs_dual : (ProperCone.innerDual s : Set E) ≠ {0}) :
    ∃ w₀ ∈ ProperCone.innerDual s, w₀ ≠ 0 := by
  by_contra! hall
  apply hs_dual
  ext w
  simp only [SetLike.mem_coe, Set.mem_singleton_iff]
  exact ⟨fun hw ↦ hall w hw, fun hw ↦ hw ▸ (ProperCone.innerDual s).zero_mem⟩

/-- If the inner dual cone `ProperCone.innerDual s` is not `{0}`, then `0` cannot belong to the
topological interior of `s`. -/
theorem zero_notMem_interior_of_innerDual_ne_zero {s : Set E}
    (hs_dual : (ProperCone.innerDual s : Set E) ≠ {0}) :
    (0 : E) ∉ interior s := by
  intro h0
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := exists_mem_innerDual_ne_zero hs_dual
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hnorm : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let t : ℝ := r / (2 * ‖w₀‖)
  have ht : 0 < t := by positivity
  have hmem : -(t • w₀) ∈ s := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
    have htw : t * ‖w₀‖ = r / 2 := by dsimp [t]; field_simp
    linarith)
  have hnonneg : 0 ≤ ⟪-(t • w₀), w₀⟫_ℝ := hw₀_mem hmem
  rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hnonneg
  linarith [show 0 < t * ‖w₀‖ ^ 2 by positivity]

/-- Every interior point `u ∈ interior s` is nonzero whenever `ProperCone.innerDual s ≠ {0}`. -/
theorem ne_zero_of_mem_interior_of_innerDual_ne_zero {s : Set E} {u : E}
    (hu : u ∈ interior s) (hs_dual : (ProperCone.innerDual s : Set E) ≠ {0}) :
    u ≠ 0 := by
  rintro rfl
  exact zero_notMem_interior_of_innerDual_ne_zero hs_dual hu

/-- In a complete real inner product space, if a convex cone `C` has nonempty interior and
nontrivial inner dual `ProperCone.innerDual C ≠ {0}`, then `interior C` meets
`ProperCone.innerDual C`. -/
theorem interior_inter_innerDual_nonempty (C : ConvexCone ℝ E)
    (hC_int : (interior (C : Set E)).Nonempty)
    (hC_dual : (ProperCone.innerDual (C : Set E) : Set E) ≠ {0}) :
    (interior (C : Set E) ∩ (ProperCone.innerDual (C : Set E) : Set E)).Nonempty := by
  by_contra h_not_ne
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h_not_ne
  obtain ⟨w₀, hw₀_mem, _⟩ := exists_mem_innerDual_ne_zero hC_dual
  have ⟨u₀, hu₀_mem⟩ := hC_int
  obtain ⟨f, α, hf_lt, hf_le⟩ := geometric_hahn_banach_open
    C.convex.interior isOpen_interior (ProperCone.innerDual (C : Set E)).convex h_not_ne
  let v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hv_apply (x : E) : f x = ⟪v, x⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hf0 : f = 0 := by
      ext x
      rw [hv_apply, hv0, inner_zero_left, zero_apply]
    have hlt0 : (0 : ℝ) < α := by simpa [hf0] using hf_lt u₀ hu₀_mem
    have hle0 : α ≤ 0 := by simpa [hf0] using hf_le w₀ hw₀_mem
    linarith
  have hα_nonpos : α ≤ 0 := by
    have h0 := hf_le 0 (ProperCone.innerDual (C : Set E)).zero_mem
    rwa [map_zero] at h0
  have hv_dual_nonneg : ∀ w ∈ ProperCone.innerDual (C : Set E), 0 ≤ ⟪v, w⟫_ℝ := by
    intro w hw
    by_contra! hw_neg
    let t : ℝ := α / ⟪v, w⟫_ℝ + 1
    have ht_nonneg : 0 ≤ t := add_nonneg (div_nonneg_of_nonpos hα_nonpos hw_neg.le) zero_le_one
    have htw_mem : t • w ∈ ProperCone.innerDual (C : Set E) :=
      (ProperCone.innerDual (C : Set E)).smul_mem hw ht_nonneg
    have hle_tw : α ≤ f (t • w) := hf_le (t • w) htw_mem
    rw [map_smul, smul_eq_mul, hv_apply] at hle_tw
    have hmul : t * ⟪v, w⟫_ℝ = α + ⟪v, w⟫_ℝ := by
      dsimp [t]
      rw [add_mul, div_mul_cancel₀ α hw_neg.ne, one_mul]
    linarith
  have h_int_nonpos : (interior (C : Set E)) ⊆ {x : E | f x ≤ 0} :=
    fun x hx ↦ ((hf_lt x hx).trans_le hα_nonpos).le
  have h_clos_nonpos : closure (C : Set E) ⊆ {x : E | f x ≤ 0} := by
    rw [← C.convex.closure_interior_eq_closure_of_nonempty_interior hC_int]
    exact closure_minimal h_int_nonpos (isClosed_le f.continuous continuous_const)
  have hneg_v_mem : -v ∈ ProperCone.innerDual (C : Set E) := by
    rw [ProperCone.mem_innerDual]
    intro u hu
    have hfu : f u ≤ 0 := h_clos_nonpos (subset_closure hu)
    rw [hv_apply] at hfu
    rw [inner_neg_right, real_inner_comm, Left.nonneg_neg_iff]
    exact hfu
  have hv_self_nonpos : 0 ≤ ⟪v, -v⟫_ℝ := hv_dual_nonneg (-v) hneg_v_mem
  rw [inner_neg_right, Left.nonneg_neg_iff] at hv_self_nonpos
  exact hv_ne (real_inner_self_nonpos.mp hv_self_nonpos)

/-- Combining `interior_inter_innerDual_nonempty` and
`ne_zero_of_mem_interior_of_innerDual_ne_zero` produces a nonzero vector in
`interior C ∩ ProperCone.innerDual C`. -/
theorem exists_mem_interior_inter_innerDual_ne_zero (C : ConvexCone ℝ E)
    (hC_int : (interior (C : Set E)).Nonempty)
    (hC_dual : (ProperCone.innerDual (C : Set E) : Set E) ≠ {0}) :
    ∃ u, u ∈ interior (C : Set E) ∩ (ProperCone.innerDual (C : Set E) : Set E) ∧ u ≠ 0 := by
  obtain ⟨u, hu⟩ := interior_inter_innerDual_nonempty C hC_int hC_dual
  exact ⟨u, hu, ne_zero_of_mem_interior_of_innerDual_ne_zero hu.1 hC_dual⟩

end ConicSeparation

/-- Euclidean `ℝ^m` specialization of `interior_inter_innerDual_nonempty`: if a convex cone `C` in
`EuclideanSpace ℝ (Fin m)` has nonempty interior and `ProperCone.innerDual C ≠ {0}`, then
`interior C ∩ ProperCone.innerDual C` is nonempty. -/
theorem interior_inter_innerDual_nonempty_euclidean {m : ℕ}
    (C : ConvexCone ℝ (EuclideanSpace ℝ (Fin m)))
    (hC_int : (interior (C : Set (EuclideanSpace ℝ (Fin m)))).Nonempty)
    (hC_dual :
      (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin m))) :
        Set (EuclideanSpace ℝ (Fin m))) ≠ {0}) :
    (interior (C : Set (EuclideanSpace ℝ (Fin m))) ∩
      (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin m))) :
        Set (EuclideanSpace ℝ (Fin m)))).Nonempty :=
  interior_inter_innerDual_nonempty C hC_int hC_dual

/-! ### Directional separation for affinely spanning point clouds in a half-space -/

/-- If `X` affinely spans a complete real inner product space `E`, then its inner dual cone
`ProperCone.innerDual X` is salient. -/
theorem isSalient_innerDual_of_affineSpan_eq_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} (haff : affineSpan ℝ X = ⊤) :
    (ProperCone.innerDual X).IsSalient := by
  rw [ProperCone.isSalient_iff]
  intro w hw hnw
  let H : Submodule ℝ E := LinearMap.ker (innerₗ E w)
  have hXH : X ⊆ (H.toAffineSubspace : Set E) := by
    intro x hx
    change ⟪w, x⟫_ℝ = 0
    have h₁ : 0 ≤ ⟪x, w⟫_ℝ := hw hx
    have h₂ : 0 ≤ ⟪x, -w⟫_ℝ := hnw hx
    rw [inner_neg_right] at h₂
    rw [real_inner_comm]
    linarith
  have htop : (⊤ : AffineSubspace ℝ E) ≤ H.toAffineSubspace := haff ▸ affineSpan_le.mpr hXH
  have hwH : w ∈ H := htop (AffineSubspace.mem_top ℝ E w)
  exact inner_self_eq_zero.mp hwH

/-- If `X ⊆ EuclideanSpace ℝ (Fin m)` affinely spans `ℝ^m` and admits a nonzero vector `v₀` with
`0 ≤ ⟪v₀, x⟫_ℝ` for all `x ∈ X`, then there exists `v ≠ 0` such that `⟪v, x⟫_ℝ ≤ 0` for all `x ∈ X`
and every `w ≠ 0` with `⟪v, w⟫_ℝ ≤ 0` satisfies `0 < ⟪x, w⟫_ℝ` for some `x ∈ X`. -/
theorem exists_vec_inner_nonpos_and_exists_inner_pos {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (haff : affineSpan ℝ X = ⊤)
    (hv₀ : ∃ v₀ : EuclideanSpace ℝ (Fin m), v₀ ≠ 0 ∧ ∀ x ∈ X, 0 ≤ ⟪v₀, x⟫_ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ (∀ x ∈ X, ⟪v, x⟫_ℝ ≤ 0) ∧
      ∀ w : EuclideanSpace ℝ (Fin m), w ≠ 0 → ⟪v, w⟫_ℝ ≤ 0 → ∃ x ∈ X, 0 < ⟪x, w⟫_ℝ := by
  let K : ProperCone ℝ (EuclideanSpace ℝ (Fin m)) := ProperCone.innerDual X
  let Kstar : ProperCone ℝ (EuclideanSpace ℝ (Fin m)) :=
    ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin m)))
  let C : ConvexCone ℝ (EuclideanSpace ℝ (Fin m)) := Kstar
  have hK_sal : K.IsSalient := isSalient_innerDual_of_affineSpan_eq_top haff
  have hC_int : (interior (C : Set (EuclideanSpace ℝ (Fin m)))).Nonempty :=
    (ProperCone.isSolid_innerDual_iff_isSalient.mpr hK_sal).interior_nonempty
  obtain ⟨v₀, hv₀_ne, hv₀_nonneg⟩ := hv₀
  have hv₀_K : v₀ ∈ K := by
    rw [ProperCone.mem_innerDual]
    intro x hx
    rw [real_inner_comm]
    exact hv₀_nonneg x hx
  have hK_ne_zero : (K : Set (EuclideanSpace ℝ (Fin m))) ≠ {0} := by
    intro h0
    have hv₀_zero : v₀ ∈ ({0} : Set (EuclideanSpace ℝ (Fin m))) := h0 ▸ hv₀_K
    exact hv₀_ne (Set.mem_singleton_iff.mp hv₀_zero)
  have h_bidual :
      ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin m))) = K :=
    K.innerDual_innerDual
  have hC_dual :
      (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin m))) :
        Set (EuclideanSpace ℝ (Fin m))) ≠ {0} := by
    rwa [h_bidual]
  obtain ⟨u, hu_mem⟩ := interior_inter_innerDual_nonempty_euclidean C hC_int hC_dual
  have hu_ne : u ≠ 0 := ne_zero_of_mem_interior_of_innerDual_ne_zero hu_mem.1 hC_dual
  have hu_int : u ∈ interior (Kstar : Set (EuclideanSpace ℝ (Fin m))) := hu_mem.1
  have hu_K : u ∈ K := by
    have hu_dual : u ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin m))) := hu_mem.2
    rwa [h_bidual] at hu_dual
  refine ⟨-u, neg_ne_zero.mpr hu_ne, ?_, ?_⟩
  · intro x hx
    have hxu : 0 ≤ ⟪x, u⟫_ℝ := hu_K hx
    rw [inner_neg_left, real_inner_comm, Left.neg_nonpos_iff]
    exact hxu
  · intro w hw_ne hvw
    by_contra! hw_nonpos
    have hnw_K : -w ∈ ProperCone.innerDual (Kstar : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [K.innerDual_innerDual, ProperCone.mem_innerDual]
      intro x hx
      rw [inner_neg_right, Left.nonneg_neg_iff]
      exact hw_nonpos x hx
    have hpos : 0 < ⟪u, -w⟫_ℝ :=
      ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hu_int hnw_K (neg_ne_zero.mpr hw_ne)
    rw [inner_neg_right, ← inner_neg_left] at hpos
    linarith

/-- Compact-set version of `exists_vec_inner_nonpos_and_exists_inner_pos`: when `X` is compact, the
positive inner product `⟪x, w⟫_ℝ` is attained as a strict maximum `IsGreatest` over `X`. -/
theorem exists_vec_inner_nonpos_and_isGreatest_inner_pos {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : IsCompact X) (haff : affineSpan ℝ X = ⊤)
    (hv₀ : ∃ v₀ : EuclideanSpace ℝ (Fin m), v₀ ≠ 0 ∧ ∀ x ∈ X, 0 ≤ ⟪v₀, x⟫_ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ (∀ x ∈ X, ⟪v, x⟫_ℝ ≤ 0) ∧
      ∀ w : EuclideanSpace ℝ (Fin m), w ≠ 0 → ⟪v, w⟫_ℝ ≤ 0 →
        ∃ xmax ∈ X, IsGreatest ((fun x ↦ ⟪x, w⟫_ℝ) '' X) ⟪xmax, w⟫_ℝ ∧ 0 < ⟪xmax, w⟫_ℝ := by
  obtain ⟨v, hv_ne, hv_nonpos, hv_pos⟩ := exists_vec_inner_nonpos_and_exists_inner_pos haff hv₀
  refine ⟨v, hv_ne, hv_nonpos, fun w hw_ne hvw ↦ ?_⟩
  obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ := hv_pos w hw_ne hvw
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪x, w⟫_ℝ) X :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := hX.exists_isMaxOn ⟨x₀, hx₀_mem⟩ hcont
  refine ⟨xmax, hxmax_mem, ⟨Set.mem_image_of_mem _ hxmax_mem, ?_⟩,
    hx₀_pos.trans_le (isMaxOn_iff.mp hxmax_max x₀ hx₀_mem)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact isMaxOn_iff.mp hxmax_max x hx

/-- Finite-set specialization of `exists_vec_inner_nonpos_and_isGreatest_inner_pos`: for a finite
affinely spanning set `X ⊆ ℝ^m` contained in a closed homogeneous half-space, `max_{x ∈ X} ⟪x, w⟫_ℝ`
is attained and strictly positive whenever `w ≠ 0` and `⟪v, w⟫_ℝ ≤ 0`. -/
theorem exists_vec_inner_nonpos_and_isGreatest_inner_pos_of_finite {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : X.Finite) (haff : affineSpan ℝ X = ⊤)
    (hv₀ : ∃ v₀ : EuclideanSpace ℝ (Fin m), v₀ ≠ 0 ∧ ∀ x ∈ X, 0 ≤ ⟪v₀, x⟫_ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ (∀ x ∈ X, ⟪v, x⟫_ℝ ≤ 0) ∧
      ∀ w : EuclideanSpace ℝ (Fin m), w ≠ 0 → ⟪v, w⟫_ℝ ≤ 0 →
        ∃ xmax ∈ X, IsGreatest ((fun x ↦ ⟪x, w⟫_ℝ) '' X) ⟪xmax, w⟫_ℝ ∧ 0 < ⟪xmax, w⟫_ℝ :=
  exists_vec_inner_nonpos_and_isGreatest_inner_pos hX.isCompact haff hv₀

/-! ### Quantitative compactness margins and finite cardinality bound -/

private lemma exists_pos_margin_on_cone {m : ℕ} {X C : Set (EuclideanSpace ℝ (Fin m))}
    (hX : X.Finite) (hC_closed : IsClosed C)
    (hC_smul : ∀ {c : ℝ} {w : EuclideanSpace ℝ (Fin m)}, 0 ≤ c → w ∈ C → c • w ∈ C)
    (hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ∩ C).Nonempty)
    (hpos : ∀ w ∈ C, w ≠ 0 → ∃ x ∈ X, 0 < ⟪w, x⟫_ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ C, ∃ x ∈ X, δ * ‖w‖ ≤ ⟪w, x⟫_ℝ := by
  have ⟨w₁, hw₁_sph, hw₁_C⟩ := hS_ne
  have hw₁_ne : w₁ ≠ 0 := by
    rintro rfl
    simp at hw₁_sph
  obtain ⟨x₁, hx₁_X, _⟩ := hpos w₁ hw₁_C hw₁_ne
  let F : Finset (EuclideanSpace ℝ (Fin m)) := hX.toFinset
  have hF_ne : F.Nonempty := ⟨x₁, hX.mem_toFinset.mpr hx₁_X⟩
  let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1 ∩ C
  have hS_comp : IsCompact S := (isCompact_sphere 0 1).inter_right hC_closed
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ F.sup' hF_ne (fun x ↦ ⟪w, x⟫_ℝ)
  have hg_cont : Continuous g :=
    Continuous.finset_sup'_apply hF_ne fun x _ ↦ continuous_id.inner continuous_const
  obtain ⟨w₀, hw₀_S, hw₀_min⟩ := hS_comp.exists_isMinOn hS_ne hg_cont.continuousOn
  have hw₀_ne : w₀ ≠ 0 := by
    rintro rfl
    have h0 := hw₀_S.1
    simp at h0
  obtain ⟨x₀, hx₀_X, hx₀_pos⟩ := hpos w₀ hw₀_S.2 hw₀_ne
  have hδ_pos : 0 < g w₀ :=
    hx₀_pos.trans_le (Finset.le_sup' (f := fun x ↦ ⟪w₀, x⟫_ℝ) (hX.mem_toFinset.mpr hx₀_X))
  refine ⟨g w₀, hδ_pos, fun w hw_C ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw_ne
  · exact ⟨x₁, hx₁_X, by simp⟩
  · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let w' : EuclideanSpace ℝ (Fin m) := ‖w‖⁻¹ • w
    have hw'_S : w' ∈ S := by
      refine ⟨?_, hC_smul (inv_nonneg.mpr hn.le) hw_C⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']
    have hmin_le : g w₀ ≤ g w' := isMinOn_iff.mp hw₀_min w' hw'_S
    obtain ⟨x, hx_F, hgx⟩ := Finset.exists_mem_eq_sup' hF_ne (fun x ↦ ⟪w', x⟫_ℝ)
    refine ⟨x, hX.mem_toFinset.mp hx_F, ?_⟩
    dsimp only [g] at hmin_le
    rw [hgx] at hmin_le
    dsimp [w'] at hmin_le
    rw [inner_smul_left, RCLike.conj_to_real, le_inv_mul_iff₀' hn] at hmin_le
    exact hmin_le

/-- Quantitative half-sphere margin: if a finite affinely spanning set `X ⊆ ℝ^m` admits a nonzero
vector with nonpositive inner product on `X`, then there exist a unit vector `u` (`‖u‖ = 1`) and
`lam > 0` such that `⟪u, x⟫_ℝ ≤ 0` for all `x ∈ X` and every `w` with `⟪u, w⟫_ℝ ≤ 0` satisfies
`lam * ‖w‖ ≤ ⟪w, x⟫_ℝ` for some `x ∈ X`. -/
theorem exists_unit_vec_and_pos_margin_of_exists_inner_nonpos {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : X.Finite) (haff : affineSpan ℝ X = ⊤)
    (hv : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ x ∈ X, ⟪v, x⟫_ℝ ≤ 0) :
    ∃ (u : EuclideanSpace ℝ (Fin m)) (lam : ℝ),
      ‖u‖ = 1 ∧ 0 < lam ∧ (∀ x ∈ X, ⟪u, x⟫_ℝ ≤ 0) ∧
        ∀ w : EuclideanSpace ℝ (Fin m), ⟪u, w⟫_ℝ ≤ 0 → ∃ x ∈ X, lam * ‖w‖ ≤ ⟪w, x⟫_ℝ := by
  obtain ⟨v₀, hv₀_ne, hv₀_nonpos⟩ := hv
  have hv₀' : ∃ w₀ : EuclideanSpace ℝ (Fin m), w₀ ≠ 0 ∧ ∀ x ∈ X, 0 ≤ ⟪w₀, x⟫_ℝ := by
    refine ⟨-v₀, neg_ne_zero.mpr hv₀_ne, fun x hx ↦ ?_⟩
    rw [inner_neg_left, Left.nonneg_neg_iff]
    exact hv₀_nonpos x hx
  obtain ⟨v, hv_ne, hv_nonpos, hv_pos⟩ := exists_vec_inner_nonpos_and_exists_inner_pos haff hv₀'
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : EuclideanSpace ℝ (Fin m) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hu_nonpos : ∀ x ∈ X, ⟪u, x⟫_ℝ ≤ 0 := by
    intro x hx
    dsimp [u]
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn.le) (hv_nonpos x hx)
  let C : Set (EuclideanSpace ℝ (Fin m)) := {w | ⟪u, w⟫_ℝ ≤ 0}
  have hC_closed : IsClosed C := isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hC_smul : ∀ {c : ℝ} {w : EuclideanSpace ℝ (Fin m)}, 0 ≤ c → w ∈ C → c • w ∈ C := by
    intro c w hc hw
    change ⟪u, c • w⟫_ℝ ≤ 0
    rw [inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hc hw
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ∩ C).Nonempty := by
    refine ⟨-u, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_neg, hu_norm]
    · change ⟪u, -u⟫_ℝ ≤ 0
      rw [inner_neg_right, real_inner_self_eq_norm_sq, hu_norm]
      norm_num
  have hpos : ∀ w ∈ C, w ≠ 0 → ∃ x ∈ X, 0 < ⟪w, x⟫_ℝ := by
    intro w hw_C hw_ne
    have hvw : ⟪v, w⟫_ℝ ≤ 0 := by
      have huw : ‖v‖⁻¹ * ⟪v, w⟫_ℝ ≤ 0 := by
        have hw_C' : ⟪u, w⟫_ℝ ≤ 0 := hw_C
        dsimp [u] at hw_C'
        rwa [inner_smul_left, RCLike.conj_to_real] at hw_C'
      exact nonpos_of_mul_nonpos_right huw (inv_pos.mpr hn)
    obtain ⟨x, hx_X, hx_pos⟩ := hv_pos w hw_ne hvw
    exact ⟨x, hx_X, by rwa [real_inner_comm]⟩
  obtain ⟨lam, hlam_pos, hlam_margin⟩ :=
    exists_pos_margin_on_cone hX hC_closed hC_smul hS_ne hpos
  exact ⟨u, lam, hu_norm, hlam_pos, hu_nonpos, fun w hw ↦ hlam_margin w hw⟩

/-- Quantitative full-sphere margin: in positive dimension `0 < m`, if a finite set `X ⊆ ℝ^m`
admits no nonzero vector `v` with `⟪v, x⟫_ℝ ≤ 0` for all `x ∈ X`, then there exists `lam > 0` such
that for every `w ∈ ℝ^m` some `x ∈ X` satisfies `lam * ‖w‖ ≤ 2 * ⟪w, x⟫_ℝ`. -/
theorem exists_pos_margin_of_not_exists_inner_nonpos {m : ℕ} (hm : 0 < m)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : X.Finite)
    (hno : ¬ ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ x ∈ X, ⟪v, x⟫_ℝ ≤ 0) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ w : EuclideanSpace ℝ (Fin m), ∃ x ∈ X, lam * ‖w‖ ≤ 2 * ⟪w, x⟫_ℝ := by
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ∩ Set.univ).Nonempty := by
    refine ⟨e₀, ?_, trivial⟩
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin m)).1 ⟨0, hm⟩
  have hpos : ∀ w ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin m))), w ≠ 0 → ∃ x ∈ X, 0 < ⟪w, x⟫_ℝ := by
    intro w _ hw_ne
    by_contra! hw_nonpos
    exact hno ⟨w, hw_ne, hw_nonpos⟩
  obtain ⟨δ, hδ_pos, hδ_margin⟩ :=
    exists_pos_margin_on_cone hX isClosed_univ (fun _ _ ↦ trivial) hS_ne hpos
  refine ⟨2 * δ, by positivity, fun w ↦ ?_⟩
  obtain ⟨x, hx_X, hx_le⟩ := hδ_margin w trivial
  exact ⟨x, hx_X, by linarith⟩

/-- Any finite subset `X ⊆ EuclideanSpace ℝ (Fin m)` in positive dimension `0 < m` whose affine span
is the whole space has cardinality at least `2`. -/
theorem two_le_ncard_of_affineSpan_eq_top {m : ℕ} (hm : 0 < m)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : X.Finite) (haff : affineSpan ℝ X = ⊤) :
    2 ≤ X.ncard := by
  by_contra! hlt
  have hle : X.ncard ≤ 1 := Nat.le_of_lt_succ hlt
  obtain ⟨x₀, hx₀⟩ := (Set.ncard_le_one_iff_subset_singleton hX).mp hle
  have htop : (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin m))) ≤ affineSpan ℝ ({x₀} : Set _) :=
    haff ▸ affineSpan_mono ℝ hx₀
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have hmem : x₀ + e₀ ∈ affineSpan ℝ ({x₀} : Set (EuclideanSpace ℝ (Fin m))) :=
    htop (AffineSubspace.mem_top ℝ _ (x₀ + e₀))
  rw [AffineSubspace.mem_affineSpan_singleton] at hmem
  have he₀ : e₀ = 0 := by simpa using hmem
  have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⟨0, hm⟩) he₀
  simp [e₀] at hcoord

/-! ### Concrete planar intended-domain witnesses in `ℝ²` -/

section PlanarWitnesses

/-- The point `!(1, 1)` belongs to both the topological interior and the inner dual of the
nonnegative quadrant `ProperCone.nonnegOrthant (Fin 2)` in `ℝ²`. -/
theorem mem_interior_inter_innerDual_nonnegOrthant_two :
    (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
      interior (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (ProperCone.innerDual
          (ProperCone.nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨?_, ?_⟩
  · rw [ProperCone.mem_interior_nonnegOrthant_iff]
    intro i
    fin_cases i <;> simp
  · rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
      SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff]
    intro i
    fin_cases i <;> simp

/-- Direct instantiation of `interior_inter_innerDual_nonempty_euclidean` on the nonnegative
quadrant `(ProperCone.nonnegOrthant (Fin 2) : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2)))` in `ℝ²`. -/
theorem nonnegOrthant_two_interior_inter_innerDual_nonempty :
    (interior
        ((ProperCone.nonnegOrthant (Fin 2) : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) ∩
      (ProperCone.innerDual
        ((ProperCone.nonnegOrthant (Fin 2) : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  refine interior_inter_innerDual_nonempty_euclidean
    (ProperCone.nonnegOrthant (Fin 2) : ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))) ?_ ?_
  · exact (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSolid.interior_nonempty
  · intro h0
    have hmem : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ ({0} : Set _) :=
      h0 ▸ mem_interior_inter_innerDual_nonnegOrthant_two.2
    have hc :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) (Set.mem_singleton_iff.mp hmem)
    norm_num at hc

/-- The three-point unit-circle configuration `{(-1, 0), (1, 0), (0, 1)} ⊆ ℝ²`, which affinely spans
`ℝ²`, contains the origin in its convex hull, and lies in the upper half-plane `{x | 0 ≤ x₁}`. -/
def planarThreePointCloud : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[-1, 0], !₂[1, 0], !₂[0, 1]}

/-- Definitional expansion of `planarThreePointCloud`. -/
lemma planarThreePointCloud_def :
    planarThreePointCloud =
      ({!₂[-1, 0], !₂[1, 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- Membership characterization for `planarThreePointCloud`. -/
@[simp, grind =] lemma mem_planarThreePointCloud_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarThreePointCloud ↔ x = !₂[-1, 0] ∨ x = !₂[1, 0] ∨ x = !₂[0, 1] := by
  simp [planarThreePointCloud_def]

/-- `planarThreePointCloud` is finite. -/
theorem finite_planarThreePointCloud : planarThreePointCloud.Finite := by
  rw [planarThreePointCloud_def]
  exact ((Set.finite_singleton _).insert _).insert _

/-- `planarThreePointCloud` affinely spans `ℝ²`. -/
theorem affineSpan_planarThreePointCloud : affineSpan ℝ planarThreePointCloud = ⊤ := by
  rw [eq_top_iff]
  intro p _
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hx₀ : x₀ ∈ affineSpan ℝ planarThreePointCloud :=
    subset_affineSpan ℝ _ (by simp [x₀])
  have hx₁ : x₁ ∈ affineSpan ℝ planarThreePointCloud :=
    subset_affineSpan ℝ _ (by simp [x₁])
  have hx₂ : x₂ ∈ affineSpan ℝ planarThreePointCloud :=
    subset_affineSpan ℝ _ (by simp [x₂])
  have hv₁ : x₁ -ᵥ x₀ ∈ (affineSpan ℝ planarThreePointCloud).direction :=
    AffineSubspace.vsub_mem_direction hx₁ hx₀
  have hv₂ : x₂ -ᵥ x₀ ∈ (affineSpan ℝ planarThreePointCloud).direction :=
    AffineSubspace.vsub_mem_direction hx₂ hx₀
  have he₀ : !₂[(1 : ℝ), 0] ∈ (affineSpan ℝ planarThreePointCloud).direction := by
    have hsmul := (affineSpan ℝ planarThreePointCloud).direction.smul_mem (2⁻¹ : ℝ) hv₁
    convert hsmul using 1
    ext i
    fin_cases i <;> norm_num [x₀, x₁, vsub_eq_sub]
  have he₁ : !₂[(0 : ℝ), 1] ∈ (affineSpan ℝ planarThreePointCloud).direction := by
    have hsub := (affineSpan ℝ planarThreePointCloud).direction.sub_mem hv₂ he₀
    convert hsub using 1
    ext i
    fin_cases i <;> norm_num [x₀, x₂, vsub_eq_sub]
  have hp_dir : p -ᵥ x₀ ∈ (affineSpan ℝ planarThreePointCloud).direction := by
    have hlin := (affineSpan ℝ planarThreePointCloud).direction.add_mem
      ((affineSpan ℝ planarThreePointCloud).direction.smul_mem (p.ofLp 0 + 1) he₀)
      ((affineSpan ℝ planarThreePointCloud).direction.smul_mem (p.ofLp 1) he₁)
    convert hlin using 1
    ext i
    fin_cases i <;> simp [x₀, vsub_eq_sub]
  simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hp_dir hx₀

/-- The inner dual cone `K = ProperCone.innerDual planarThreePointCloud` is salient. -/
theorem isSalient_innerDual_planarThreePointCloud :
    (ProperCone.innerDual planarThreePointCloud).IsSalient :=
  isSalient_innerDual_of_affineSpan_eq_top affineSpan_planarThreePointCloud

/-- By contrast, the dual cone `K* = ProperCone.innerDual (ProperCone.innerDual X)` of
`X = planarThreePointCloud` contains both `(-1, 0)` and `(1, 0)` and is therefore not salient. -/
theorem not_isSalient_bidual_planarThreePointCloud :
    ¬ (ProperCone.innerDual
      (ProperCone.innerDual planarThreePointCloud : Set (EuclideanSpace ℝ (Fin 2)))).IsSalient := by
  rw [ProperCone.isSalient_iff]
  intro hsal
  have hpos : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      ProperCone.innerDual
        (ProperCone.innerDual planarThreePointCloud : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ProperCone.mem_innerDual]
    intro y hy
    rw [real_inner_comm]
    exact hy (by simp)
  have hneg : -(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      ProperCone.innerDual
        (ProperCone.innerDual planarThreePointCloud : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ProperCone.mem_innerDual]
    intro y hy
    have hmem : -(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = !₂[-1, 0] := by
      ext i
      fin_cases i <;> norm_num
    rw [hmem, real_inner_comm]
    exact hy (by simp)
  have hzero := hsal hpos hneg
  have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hzero
  norm_num at hc

/-- Intended-domain instantiation of `exists_unit_vec_and_pos_margin_of_exists_inner_nonpos` on
`planarThreePointCloud = {(-1, 0), (1, 0), (0, 1)} ⊆ ℝ²`. -/
theorem exists_unit_vec_and_pos_margin_planarThreePointCloud :
    ∃ (u : EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      ‖u‖ = 1 ∧ 0 < lam ∧ (∀ x ∈ planarThreePointCloud, ⟪u, x⟫_ℝ ≤ 0) ∧
        ∀ w : EuclideanSpace ℝ (Fin 2), ⟪u, w⟫_ℝ ≤ 0 →
          ∃ x ∈ planarThreePointCloud, lam * ‖w‖ ≤ ⟪w, x⟫_ℝ := by
  refine exists_unit_vec_and_pos_margin_of_exists_inner_nonpos
    finite_planarThreePointCloud affineSpan_planarThreePointCloud ⟨!₂[0, -1], ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h0
    norm_num at hc
  · rintro x (rfl | rfl | rfl) <;>
      simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- The three-point simplex configuration `{(-1, -1), (1, -1), (0, 1)} ⊆ ℝ²`, which positively spans
`ℝ²` and admits no nonzero vector with nonpositive inner product on all three vertices. -/
def planarSimplexCloud : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[-1, -1], !₂[1, -1], !₂[0, 1]}

/-- Definitional expansion of `planarSimplexCloud`. -/
lemma planarSimplexCloud_def :
    planarSimplexCloud =
      ({!₂[-1, -1], !₂[1, -1], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- Membership characterization for `planarSimplexCloud`. -/
@[simp, grind =] lemma mem_planarSimplexCloud_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarSimplexCloud ↔ x = !₂[-1, -1] ∨ x = !₂[1, -1] ∨ x = !₂[0, 1] := by
  simp [planarSimplexCloud_def]

/-- `planarSimplexCloud` is finite. -/
theorem finite_planarSimplexCloud : planarSimplexCloud.Finite := by
  rw [planarSimplexCloud_def]
  exact ((Set.finite_singleton _).insert _).insert _

/-- Intended-domain instantiation of `exists_pos_margin_of_not_exists_inner_nonpos` on
`planarSimplexCloud = {(-1, -1), (1, -1), (0, 1)} ⊆ ℝ²`. -/
theorem exists_pos_margin_planarSimplexCloud :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), ∃ x ∈ planarSimplexCloud, lam * ‖w‖ ≤ 2 * ⟪w, x⟫_ℝ := by
  refine exists_pos_margin_of_not_exists_inner_nonpos (by decide) finite_planarSimplexCloud ?_
  rintro ⟨v, hv_ne, hv_le⟩
  have h₁ := hv_le !₂[-1, -1] (by simp)
  have h₂ := hv_le !₂[1, -1] (by simp)
  have h₃ := hv_le !₂[0, 1] (by simp)
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, RCLike.conj_to_real] at h₁ h₂ h₃
  apply hv_ne
  ext i
  fin_cases i <;> simp <;> linarith

end PlanarWitnesses

end Papers.arxiv_2407_15578.TopologicalMorse

end
