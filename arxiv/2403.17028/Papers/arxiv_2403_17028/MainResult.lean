module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Matczak, A. Mućka, A. B. Romanowska,
   "Finitely generated dyadic convex sets", arXiv:2403.17028, https://arxiv.org/abs/2403.17028v1,
   DOI: https://doi.org/10.1142/S0218196723500273. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17028.Semipolytope

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Main Characterization Theorem, Inner-Polytope Generation, and Unit Disc Counterexample

This file formalizes Section 5 of K. Matczak, A. Mućka, and A. B. Romanowska,
*Finitely generated dyadic convex sets* (`arXiv:2403.17028v1`), under standard Lean axioms:

1. **Walls of $\mathrm{conv}_A(C)$ (`L:fingenalg` (e))**:
   `isDyadicPolytopeIn_wall_of_finset_dyadicClosure`.
2. **Generating semipolytopes (`R:genspol`)**:
   `dyadicClosure_eq_semipolytope_of_walls_and_subpolytope`,
   `IsDyadicSemipolytope.exists_generators_from_facets_and_innerPolytope`, and counterexample
   `tetrahedron_innerPolytope_dim_lt`.
3. **Main characterization (`T:main`)**:
   `DyadicGroupoidEquiv.dyadicDim_eq`, `isFinitelyGenerated_iff_equiv_semipolytope`,
   `nonvacuity_isFinitelyGenerated_iff_equiv_semipolytope`, and `bot_not_equiv_semipolytope`.
4. **Dyadic unit disc (`E:cex`)**:
   `dyadicUnitDisc`, `isGeometricDyadic_dyadicUnitDisc`, `dyadicUnitDisc_circle_points`,
   `dyadicUnitDisc_extremePoints`, `dyadicClosure_dyadicUnitDisc_verts_eq_square`,
   `dyadicClosure_dyadicUnitDisc_verts_ssubset`, and `not_finitelyGenerated_dyadicUnitDisc`.

## Main declarations

- `isDyadicPolytopeIn_wall_of_finset_dyadicClosure` (`L:fingenalg` (e))
- `dyadicClosure_eq_semipolytope_of_walls_and_subpolytope`,
  `IsDyadicSemipolytope.exists_generators_from_facets_and_innerPolytope` (`R:genspol`),
  `tetrahedron_innerPolytope_dim_lt`
- `DyadicGroupoidEquiv.dyadicDim_eq`, `isFinitelyGenerated_iff_equiv_semipolytope` (`T:main`),
  `nonvacuity_isFinitelyGenerated_iff_equiv_semipolytope`, `bot_not_equiv_semipolytope`
- `dyadicUnitDisc`, `isGeometricDyadic_dyadicUnitDisc`, `dyadicUnitDisc_circle_points`,
  `dyadicUnitDisc_extremePoints`, `dyadicClosure_dyadicUnitDisc_verts_eq_square`,
  `dyadicClosure_dyadicUnitDisc_verts_ssubset`, `not_finitelyGenerated_dyadicUnitDisc` (`E:cex`)

## Source correspondence

Formalizes the second clause of Lemma 4.9 (`L:fingenalg` (e), `main.tex:794`) and Section 5
(`T:main`, `R:genspol`, `E:cex`) of `arXiv:2403.17028v1`.

## Formalization Notes

- **Section 4 and Section 5, inner-polytope dimension claim (`main.tex:847–849`, `908`,
  `P:spolfing`, and Section 5 `R:genspol`, `main.tex:953–956`)**: the arbitrary-anchor
  inner-polytope dimension claim appears in **Section 4** (`main.tex:847–849`, `908`,
  `P:spolfing`) and **Section 5** (`R:genspol`, `main.tex:953–956`), not solely Section 5
  (`p. 17`). While true in dimensions $1$ and $2$, choosing arbitrary facet-interior anchors fails
  in dimension $\ge 3$: for the regular dyadic tetrahedron (`tetrahedron_innerPolytope_dim_lt`),
  the valid facet interior anchors $(\pm 1/2, \pm 1/2, 0)$ lie in $\{z = 0\}$ and span dimension
  $2 < 3$. A greedy choice restores a full-dimensional inner polytope, preserving `P:spolfing` and
  `R:genspol` (`IsDyadicSemipolytope.exists_generators_from_facets_and_innerPolytope`).
-/

@[expose] public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

/-! ### Walls of $\mathrm{conv}_A(C)$ (`L:fingenalg` (e)) -/

/-- For any nonempty finitely generated subgroupoid $C \le \mathbb{D}^p$ with affine
$\mathbb{D}$-hull $A = \mathrm{aff}_{\mathbb{D}}(C)$, every nonempty wall of $\mathrm{conv}_A(C)$
is an $A$-polytope (second clause of `L:fingenalg` (e)). -/
theorem isDyadicPolytopeIn_wall_of_finset_dyadicClosure {p : ℕ}
    (S : Finset (Fin p → DyadicRat)) (hSne : S.Nonempty)
    {W : Set (Fin p → DyadicRat)}
    (hW : IsDyadicWall
      (subspaceConvHullGroupoid (dyadicAffineHull (S : Set (Fin p → DyadicRat)))
        (dyadicClosure (S : Set (Fin p → DyadicRat)) : Set (Fin p → DyadicRat))) W)
    (hWne : W.Nonempty) :
    IsDyadicPolytopeIn (dyadicAffineHull (S : Set (Fin p → DyadicRat))) W := by
  have hC_aff : dyadicAffineHull (dyadicClosure (S : Set (Fin p → DyadicRat)) :
      Set (Fin p → DyadicRat)) = dyadicAffineHull (S : Set (Fin p → DyadicRat)) :=
    le_antisymm (affineSpan_le.mpr (dyadicClosure_subset_dyadicAffineHull _))
      (affineSpan_mono DyadicRat (subset_dyadicClosure _))
  have hP := isDyadicPolytopeIn_subspaceConvHull_of_finset_dyadicClosure S hSne
  dsimp only at hP; rw [hC_aff] at hP
  exact hP.isDyadicPolytopeIn_wall
    (by rwa [show hP.toDyadicGroupoid = subspaceConvHullGroupoid _ _ from
      SetLike.coe_injective rfl]) hWne

/-! ### Generating semipolytopes from facets and inner polytopes (`R:genspol`) -/

private lemma dyadicAffineHull_eq_top_of_isGeometric_dyadicDim {n : ℕ} (hn : 0 < n)
    {K : Set (Fin n → DyadicRat)} (hKne : K.Nonempty) (hKgeom : IsGeometricDyadic K)
    (hKdim : dyadicDim K = n) : dyadicAffineHull K = ⊤ := by
  obtain ⟨a, k, hsub⟩ := exists_subsimplex_of_isGeometric_dyadicDim hn hKne hKgeom hKdim
  let verts : Fin (n + 1) → Fin n → DyadicRat :=
    fun j ↦ a + dyadicHalf ^ k • stdDyadicSimplexVerts n j
  have hvK : ∀ j : Fin (n + 1), verts j ∈ K := fun j ↦ hsub (subset_dyadicClosure _ ⟨j, rfl⟩)
  rw [eq_top_iff]
  intro w _
  have hdir_ej : ∀ j : Fin n,
      Pi.single j (1 : DyadicRat) ∈ (dyadicAffineHull K).direction := fun j ↦ by
    have hsubv : verts j.succ -ᵥ verts 0 ∈ (dyadicAffineHull K).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan DyadicRat K (hvK j.succ))
        (subset_affineSpan DyadicRat K (hvK 0))
    have heq : verts j.succ -ᵥ verts 0 = dyadicHalf ^ k • Pi.single j (1 : DyadicRat) := by
      rw [vsub_eq_sub]; simp [verts, stdDyadicSimplexVerts_zero, stdDyadicSimplexVerts_succ]
    have hmul := Submodule.smul_mem _ ((2 : DyadicRat) ^ k) (heq ▸ hsubv)
    have hinv : (2 : DyadicRat) ^ k * dyadicHalf ^ k = 1 := by
      rw [← mul_pow, two_mul_dyadicHalf, one_pow]
    rwa [smul_smul, hinv, one_smul] at hmul
  have hw_sum : w -ᵥ verts 0 = ∑ j : Fin n, (w j - (verts 0) j) •
      Pi.single j (1 : DyadicRat) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  have hw_dir : w -ᵥ verts 0 ∈ (dyadicAffineHull K).direction := by
    rw [hw_sum]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hdir_ej j)
  simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hw_dir
    (subset_affineSpan DyadicRat K (hvK 0))

private lemma affineSpan_realConvHull_eq_top_of_dyadicDim {n : ℕ}
    {K : Set (Fin n → DyadicRat)} (hKne : K.Nonempty) (hKdim : dyadicDim K = n) :
    affineSpan ℝ (realConvHull K) = ⊤ := by
  obtain ⟨k₀, hk₀⟩ := hKne
  have hrc_ne : (realConvHull K).Nonempty := ⟨_, subset_convexHull ℝ _ ⟨k₀, hk₀, rfl⟩⟩
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin n → ℝ)
    (Fin n → ℝ) hrc_ne, ← direction_affineSpan, realConvHull_def,
    affineSpan_convexHull, direction_affineSpan]
  exact Submodule.eq_top_of_finrank_eq (by rw [← dyadicDim_def, hKdim, Module.finrank_fin_fun])

/-- If $n > 0$, $S \subseteq \mathbb{D}^n$ is an $n$-dimensional semipolytope, $K \subseteq S$ is
an $n$-dimensional dyadic polytope, and $G \subseteq S$ generates $K$ as well as every maximal
proper wall $S \cap (\mathrm{dyadicToRealVec}\ n)^{-1}(F)$ induced by a facet $F$ of
$\mathrm{conv}_{\mathbb{R}}(S)$, then $G$ generates $S$. -/
theorem dyadicClosure_eq_semipolytope_of_walls_and_subpolytope {n : ℕ} (hn : 0 < n)
    {S K G : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) (hSdim : dyadicDim S = n)
    (hK : IsDyadicPolytope K) (hKdim : dyadicDim K = n) (hKS : K ⊆ S)
    (hGS : G ⊆ S) (hKG : K ⊆ (dyadicClosure G : Set (Fin n → DyadicRat)))
    (hW : ∀ F : Set (Fin n → ℝ), Convex.IsFacet (realConvHull S) F →
      S ∩ (dyadicToRealVec n) ⁻¹' F ⊆ (dyadicClosure G : Set (Fin n → DyadicRat))) :
    (dyadicClosure G : Set (Fin n → DyadicRat)) = S := by
  classical
  apply Set.Subset.antisymm (dyadicClosure_le (G := hS.toDyadicGroupoid).mpr hGS)
  intro x hxS
  by_cases hxint : x ∈ dyadicInterior S
  · obtain ⟨F, hFS, B, hBW, C, hCint, hseg⟩ :=
      exists_mem_wall_and_interior_between hn hS hSdim hK hKdim hKS hxint
    have hKspan := affineSpan_realConvHull_eq_top_of_dyadicDim hK.1 hKdim
    obtain ⟨D, hDK, hx_cl⟩ := dyadicClosure_collinear_mem_of_unit_step hK.2.1 hseg hCint hKspan
    refine (dyadicClosure_le (G := dyadicClosure G)).mpr ?_ hx_cl
    rintro y (rfl | rfl | rfl)
    · exact hW F hFS hBW
    · exact hKG hDK
    · exact hKG (dyadicInterior_subset_of_isGeometric hK.2.1 hCint)
  · let P := dyadicConvHull S
    have hP := hS.isDyadicPolytope_convHull
    have hP_aff : dyadicAffineHull P = ⊤ := by
      have hKaff := dyadicAffineHull_eq_top_of_isGeometric_dyadicDim hn hK.1 hK.2.1 hKdim
      exact eq_top_iff.mpr fun w _ ↦ affineSpan_mono DyadicRat (hKS.trans hS.subset_convHull)
        (by change w ∈ dyadicAffineHull K; rw [hKaff]; exact AffineSubspace.mem_top _ _ _)
    have hxP : x ∈ P := hS.subset_convHull hxS
    have hnot_intR : dyadicToRealVec n x ∉ intrinsicInterior ℝ (realConvHull P) := fun hm ↦
      hxint (hS.dyadicInterior_eq ▸ (mem_dyadicInterior_iff).mpr
        ⟨hP_aff ▸ AffineSubspace.mem_top _ _ _, hm⟩)
    have hrxP : dyadicToRealVec n x ∈ realConvHull P := subset_convexHull ℝ _ ⟨x, hxP, rfl⟩
    have hM_ne : Convex.minimalFace (realConvHull P) (dyadicToRealVec n x) ≠
        realConvHull P := fun heq ↦ hnot_intR (heq ▸
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hP.isPolytope_realConvHull
        (Convex.isFace_minimalFace hP.isPolytope_realConvHull hrxP) hrxP).mp rfl)
    obtain ⟨F, hFP_fac, hMF⟩ := Convex.exists_isFacet_superset hP.isPolytope_realConvHull
      (Convex.isFace_minimalFace hP.isPolytope_realConvHull hrxP)
      (Convex.minimalFace_nonempty (realConvHull P) (dyadicToRealVec n x)) hM_ne
    exact hW F (realConvHull_dyadicConvHull S ▸ hFP_fac)
      ⟨hxS, hMF (Convex.mem_minimalFace (realConvHull P) (dyadicToRealVec n x))⟩

private lemma affineDim_lt_of_isFace_ssubset {n : ℕ} {P Q : Set (Fin n → ℝ)}
    (hPne : P.Nonempty) (hPQ_face : Convex.IsFace Q P) (hPQ_ss : P ⊂ Q) :
    Convex.affineDim P < Convex.affineDim Q := by
  obtain ⟨y₀, hy₀⟩ := hPne
  obtain ⟨l, hl⟩ := hPQ_face ⟨y₀, hy₀⟩
  obtain ⟨q, hqQ, hqP⟩ := Set.exists_of_ssubset hPQ_ss
  have hq_lt : l q < l y₀ := lt_of_le_of_ne ((hl ▸ hy₀).2 q hqQ) fun heq ↦
    hqP (hl.symm ▸ ⟨hqQ, fun r hr ↦ heq ▸ (hl ▸ hy₀).2 r hr⟩)
  have hker : vectorSpan ℝ P ≤ LinearMap.ker l.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    change l (a -ᵥ b) = 0
    have ha' := hl ▸ ha; have hb' := hl ▸ hb
    rw [vsub_eq_sub, map_sub, le_antisymm (hb'.2 a ha'.1) (ha'.2 b hb'.1), sub_self]
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (vectorSpan_mono ℝ hPQ_ss.subset)
    fun heq ↦ ?_)
  have h0 := LinearMap.mem_ker.mp (hker (heq ▸ vsub_mem_vectorSpan ℝ hqQ (hl ▸ hy₀).1))
  rw [vsub_eq_sub, map_sub] at h0; change l q - l y₀ = 0 at h0; linarith

private lemma eq_of_isFacet_subset_isFace {n : ℕ} {Q F G : Set (Fin n → ℝ)}
    (hF : Convex.IsFacet Q F) (hG : Convex.IsFace Q G) (hGne : G ≠ Q) (hFG : F ⊆ G) :
    F = G := by
  by_contra hne
  have h1 := affineDim_lt_of_isFace_ssubset hF.2.1 (hF.1.mono hG.subset hFG)
    (hFG.ssubset_of_ne hne)
  have h2 := affineDim_lt_of_isFace_ssubset (hF.2.1.mono hFG) hG (hG.subset.ssubset_of_ne hGne)
  have := hF.2.2.2; omega

private lemma notMem_facet_of_mem_intrinsicInterior_ne {n : ℕ} {Q F G : Set (Fin n → ℝ)}
    (hF : Convex.IsFacet Q F) (hG : Convex.IsFacet Q G) (hFG : F ≠ G) {y : Fin n → ℝ}
    (hy : y ∈ intrinsicInterior ℝ F) : y ∉ G := by
  intro hyG
  have h_inter := (hG.1.inter_of_subset hF.1.subset).eq_of_mem_intrinsicInterior
    ⟨hyG, intrinsicInterior_subset hy⟩ hy
  have hsub : F ⊆ G := fun p hp ↦ (h_inter.symm ▸ hp : p ∈ G ∩ F).1
  exact hFG (eq_of_isFacet_subset_isFace hF hG.1 hG.2.2.1 hsub)

private lemma isExposed_mem_of_convex_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q F : Set E} (hF : Convex.IsFace Q F) {ι : Type*} {s : Finset ι} {w : ι → ℝ} {y : ι → E}
    (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1) (hyQ : ∀ i ∈ s, y i ∈ Q)
    (hsumF : ∑ i ∈ s, w i • y i ∈ F) : ∀ i ∈ s, y i ∈ F := by
  obtain ⟨l, hl⟩ := hF ⟨_, hsumF⟩
  have hM := hl ▸ hsumF
  have hle : ∀ i ∈ s, l (y i) ≤ l (∑ j ∈ s, w j • y j) := fun i hi ↦ hM.2 (y i) (hyQ i hi)
  have hsum_eq : ∑ i ∈ s, w i * (l (∑ j ∈ s, w j • y j) - l (y i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, map_sum]
    have hl_smul : ∑ i ∈ s, l (w i • y i) = ∑ i ∈ s, w i * l (y i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
    mul_nonneg (hw_pos i hi).le (sub_nonneg.mpr (hle i hi))).mp hsum_eq
  intro i hi
  have hli : l (y i) = l (∑ j ∈ s, w j • y j) := by
    linarith [(mul_eq_zero.mp (hzero i hi)).resolve_left (hw_pos i hi).ne']
  rw [hl]; exact ⟨hyQ i hi, fun q hq ↦ hli ▸ hM.2 q hq⟩

private lemma exists_anchor_in_facet_wall_avoiding {n : ℕ} (hn : 0 < n)
    {S : Set (Fin n → DyadicRat)} (hS : IsDyadicSemipolytope S)
    {F : Set (Fin n → ℝ)} (hF : Convex.IsFacet (realConvHull S) F)
    {A : AffineSubspace ℝ (Fin n → ℝ)}
    (hnot : ¬ intrinsicInterior ℝ F ⊆ (A : Set (Fin n → ℝ))) :
    ∃ y ∈ S, dyadicToRealVec n y ∈ intrinsicInterior ℝ F ∧ dyadicToRealVec n y ∉ A := by
  classical
  have hP := hS.isDyadicPolytope_convHull
  have hF_poly := ((realConvHull_dyadicConvHull S ▸ hP.isPolytope_realConvHull)).of_isFace hF.1
  let W_grp : DyadicGroupoid (Fin n → DyadicRat) :=
    (isMaximalProperWall_inter_facet hn hS hF).1.toDyadicGroupoid
  have hrcW : realConvHull (W_grp : Set (Fin n → DyadicRat)) = F := by
    refine Set.Subset.antisymm (convexHull_min (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
      hF_poly.convex) ?_
    conv_lhs => rw [hF_poly.convexHull_extremePoints]
    refine convexHull_mono fun y hy ↦ ?_
    rw [hF.1.extremePoints_eq] at hy
    obtain ⟨z, hzS, rfl⟩ := hS.extremePoints_subset hy.1
    exact ⟨z, ⟨hzS, hy.2⟩, rfl⟩
  rw [Set.not_subset] at hnot
  obtain ⟨p₀, hp₀int, hp₀A⟩ := hnot
  obtain ⟨z, hz_int, hzp₀⟩ := mem_intrinsicInterior.mp hp₀int
  have hA_closed : IsClosed (A : Set (Fin n → ℝ)) := by
    by_cases hAne : (A : Set (Fin n → ℝ)).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hAne
      have hpre : (A : Set (Fin n → ℝ)) = (fun x ↦ x - a₀) ⁻¹' (A.direction : Set (Fin n → ℝ)) := by
        ext x; simp only [SetLike.mem_coe, Set.mem_preimage]
        exact ⟨fun hx ↦ AffineSubspace.vsub_mem_direction hx ha₀, fun hdir ↦ by
          simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir ha₀⟩
      rw [hpre]
      exact (A.direction.isClosed_of_finiteDimensional).preimage (continuous_id.sub
        continuous_const)
    · rw [Set.not_nonempty_iff_eq_empty.mp hAne]; exact isClosed_empty
  have hU_open : IsOpen ((Subtype.val : affineSpan ℝ F → Fin n → ℝ) ⁻¹' (A : Set (Fin n → ℝ))ᶜ) :=
    hA_closed.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter hU_open) z
    ⟨hz_int, by simpa [hzp₀] using hp₀A⟩
  obtain ⟨y, hyW, hy_dist⟩ := exists_mem_dyadicGroupoid_near_convexHull
    (W := W_grp) (hrcW ▸ intrinsicInterior_subset hp₀int) hδpos
  have hy_sub : (⟨dyadicToRealVec n y, subset_affineSpan ℝ F hyW.2⟩ : affineSpan ℝ F) ∈
      Metric.ball z δ := by
    rw [Metric.mem_ball]; simpa [Subtype.dist_eq, hzp₀] using hy_dist
  exact ⟨y, hyW.1, mem_intrinsicInterior.mpr ⟨_, (hδball hy_sub).1, rfl⟩, (hδball hy_sub).2⟩

private lemma not_intrinsicInterior_facet_subset_span_of_other_anchors {n : ℕ}
    {S : Set (Fin n → DyadicRat)} (hS : IsDyadicSemipolytope S) (hSdim : dyadicDim S = n)
    {F : Set (Fin n → ℝ)} (hF : Convex.IsFacet (realConvHull S) F)
    {Y : Set (Fin n → ℝ)} (hYS : Y ⊆ realConvHull S) (hYnotF : ∀ y ∈ Y, y ∉ F)
    (hYlt : affineSpan ℝ Y < ⊤) :
    ¬ intrinsicInterior ℝ F ⊆ (affineSpan ℝ Y : Set (Fin n → ℝ)) := by
  intro hsub
  have hF_poly := ((realConvHull_dyadicConvHull S ▸
    hS.isDyadicPolytope_convHull.isPolytope_realConvHull)).of_isFace hF.1
  obtain ⟨p₀, hp₀int⟩ := hF.2.1.intrinsicInterior hF_poly.convex
  by_cases hYne : Y.Nonempty
  · have hp₀Y : p₀ ∈ affineSpan ℝ Y := hsub hp₀int
    have hdir_le : (affineSpan ℝ F).direction ≤ (affineSpan ℝ Y).direction := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, haF, b, hbF, rfl⟩
      have hmem_span : ∀ v ∈ (affineSpan ℝ F).direction, v ∈ (affineSpan ℝ Y).direction :=
          fun v hv ↦ by
        obtain ⟨z, hz_int, hzp₀⟩ := mem_intrinsicInterior.mp hp₀int
        obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
        let t : ℝ := δ / (2 * (‖v‖ + 1))
        have ht_pos : 0 < t := div_pos hδpos (by positivity)
        have ht_int : p₀ + t • v ∈ intrinsicInterior ℝ F := mem_intrinsicInterior.mpr
          ⟨⟨p₀ + t • v, by
            rw [add_comm, ← vadd_eq_add]
            exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hv)
              (subset_affineSpan ℝ F (intrinsicInterior_subset hp₀int))⟩, hδball (by
            rw [Metric.mem_ball, Subtype.dist_eq, hzp₀, dist_eq_norm, add_sub_cancel_left,
              norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
            dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [hδpos, norm_nonneg v]), rfl⟩
        have hsubv : (p₀ + t • v) -ᵥ p₀ ∈ (affineSpan ℝ Y).direction :=
          AffineSubspace.vsub_mem_direction (hsub ht_int) hp₀Y
        rw [vsub_eq_sub, add_sub_cancel_left] at hsubv
        simpa [inv_smul_smul₀ ht_pos.ne'] using (affineSpan ℝ Y).direction.smul_mem t⁻¹ hsubv
      change (a -ᵥ b) ∈ (affineSpan ℝ Y).direction
      rw [show a -ᵥ b = (a - p₀) - (b - p₀) by rw [vsub_eq_sub]; abel]
      exact Submodule.sub_mem _
        (hmem_span _ (direction_affineSpan ℝ F ▸
          vsub_mem_vectorSpan ℝ haF (intrinsicInterior_subset hp₀int)))
        (hmem_span _ (direction_affineSpan ℝ F ▸
          vsub_mem_vectorSpan ℝ hbF (intrinsicInterior_subset hp₀int)))
    have hdir_lt : (affineSpan ℝ Y).direction < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hYlt.ne <|
      eq_top_iff.mpr fun x _ ↦ let ⟨y₀, hy₀⟩ := hYne; by
        simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction
          (htop ▸ trivial : x -ᵥ y₀ ∈ (affineSpan ℝ Y).direction) (subset_affineSpan ℝ Y hy₀)
    have hY_lt_n : Module.finrank ℝ (affineSpan ℝ Y).direction < n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_lt_finrank_of_lt hdir_lt
    have hS_affdim : Convex.affineDim (realConvHull S) = n := by
      rw [Convex.affineDim_def, ← direction_affineSpan, realConvHull_def,
        affineSpan_convexHull, direction_affineSpan, ← dyadicDim_def]; exact hSdim
    have hF_dim : Module.finrank ℝ (affineSpan ℝ F).direction = n - 1 := by
      have := hF.2.2.2; rw [hS_affdim, Convex.affineDim_def, ← direction_affineSpan] at this; omega
    have haff_eq : affineSpan ℝ F = affineSpan ℝ Y :=
      AffineSubspace.ext_of_direction_eq
        (Submodule.eq_of_le_of_finrank_eq hdir_le
          (le_antisymm (Submodule.finrank_mono hdir_le) (by rw [hF_dim]; omega)))
        ⟨p₀, subset_affineSpan ℝ F (intrinsicInterior_subset hp₀int), hp₀Y⟩
    obtain ⟨y₀, hy₀F⟩ := hF.2.1; obtain ⟨l, hl⟩ := hF.1 ⟨y₀, hy₀F⟩
    have hl_const : F.EqOn l.toAffineMap (AffineMap.const ℝ (Fin n → ℝ) (l y₀)) := fun x hx ↦
      le_antisymm ((hl ▸ hy₀F).2 x (hl ▸ hx).1) ((hl ▸ hx).2 y₀ (hl ▸ hy₀F).1)
    obtain ⟨y, hyY⟩ := hYne
    have hly : l y = l y₀ :=
      AffineMap.eqOn_affineSpan hl_const (haff_eq ▸ subset_affineSpan ℝ Y hyY)
    exact hYnotF y hyY (hl.symm ▸ ⟨hYS hyY, fun q hq ↦ by rw [hly]; exact (hl ▸ hy₀F).2 q hq⟩)
  · have hmem : p₀ ∈ (affineSpan ℝ Y : Set (Fin n → ℝ)) := hsub hp₀int
    rw [Set.not_nonempty_iff_eq_empty.mp hYne] at hmem; simp at hmem

private lemma facets_card_ge_succ_dim {n : ℕ} (hn : 0 < n) {Q : Set (Fin n → ℝ)}
    (hQpoly : Convex.IsPolytope Q) (hQdim : Convex.affineDim Q = n)
    {Facets : Finset (Set (Fin n → ℝ))} (hFacets : ∀ F, F ∈ Facets ↔ Convex.IsFacet Q F) :
    n + 1 ≤ Facets.card := by
  classical
  by_contra hle; push Not at hle
  have hQne : Q.Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty.mp hem, Convex.affineDim_empty] at hQdim; omega
  have hQspan : affineSpan ℝ Q = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hQne]
    exact Submodule.eq_top_of_finrank_eq (by rw [← Convex.affineDim_def, hQdim,
      Module.finrank_fin_fun])
  have hfac_ex : ∀ F : Facets, ∃ (l : StrongDual ℝ (Fin n → ℝ)) (M : ℝ), l ≠ 0 ∧
      (∀ x ∈ Q, l x ≤ M) ∧ (F : Set (Fin n → ℝ)) = {x ∈ Q | l x = M} := fun F ↦ by
    have hF := (hFacets F.1).mp F.2
    obtain ⟨y₀, hy₀F⟩ := hF.2.1; obtain ⟨l, hl⟩ := hF.1 ⟨y₀, hy₀F⟩
    refine ⟨l, l y₀, fun h ↦ hF.2.2.1 (by rw [hl, h]; ext x; simp), fun x hxQ ↦ (hl ▸ hy₀F).2 x hxQ,
      by rw [hl]; ext x; exact and_congr_right fun hxQ ↦ ⟨fun hmax ↦
        le_antisymm ((hl ▸ hy₀F).2 x hxQ) (hmax y₀ (hl ▸ hy₀F).1),
        fun heq y hy ↦ heq ▸ (hl ▸ hy₀F).2 y hy⟩⟩
  choose l_fn M_fn hl_ne hl_le hl_eq using hfac_ex
  let Φ : (Fin n → ℝ) →ₗ[ℝ] (Facets → ℝ) :=
    { toFun := fun v F ↦ l_fn F v
      map_add' := fun u v ↦ funext fun F ↦ map_add (l_fn F) u v
      map_smul' := fun r v ↦ funext fun F ↦ map_smul (l_fn F) r v }
  have hex_v : ∃ v : Fin n → ℝ, v ≠ 0 ∧ ∀ F : Facets, l_fn F v ≤ 0 := by
    by_cases hker : LinearMap.ker Φ = ⊥
    · have hΦ_inj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hker
      have hfin_le := LinearMap.finrank_le_finrank_of_injective hΦ_inj
      simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at hfin_le
      obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        simp [show Facets.card = n by omega] :
        Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (Facets → ℝ))).mp hΦ_inj (fun _ ↦ -1)
      obtain ⟨F₀, hF₀⟩ := Finset.card_pos.mp (by omega : 0 < Facets.card)
      exact ⟨v, fun hv0 ↦ by
        have := congrFun hv ⟨F₀, hF₀⟩; rw [hv0, map_zero] at this; norm_num at this,
        fun F ↦ by have := congrFun hv F; change l_fn F v = -1 at this; linarith⟩
    · obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      exact ⟨v, hv0, fun F ↦ by
        have h0 := congrFun (LinearMap.mem_ker.mp hv_ker) F; change l_fn F v = 0 at h0; linarith⟩
  obtain ⟨v, hv0, hv_le⟩ := hex_v
  obtain ⟨p₀, hp₀int⟩ := hQne.intrinsicInterior hQpoly.convex
  have hp₀_int := (mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hQspan).mp hp₀int
  have hlt_M : ∀ F : Facets, l_fn F p₀ < M_fn F := fun F ↦ lt_of_le_of_ne
    (hl_le F p₀ (interior_subset hp₀_int)) fun heq ↦ by
      obtain ⟨w, hw⟩ : ∃ w, l_fn F w ≠ 0 := by
        by_contra hall; push Not at hall; exact hl_ne F (ContinuousLinearMap.ext hall)
      let w' := if 0 < l_fn F w then w else -w
      have hw'_pos : 0 < l_fn F w' := by
        dsimp [w']; split_ifs with h
        · exact h
        · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hw)
      have hcont : ContinuousAt (fun t : ℝ ↦ p₀ + t • w') 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp
        (hcont.tendsto.eventually (isOpen_interior.mem_nhds (by simpa using hp₀_int)))
      have hle := hl_le F (p₀ + (δ / 2) • w') (interior_subset (hδball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)))
      rw [map_add, map_smul, smul_eq_mul, heq] at hle; nlinarith
  let T_set : Set ℝ := {t : ℝ | 0 ≤ t ∧ p₀ + t • v ∈ Q}
  have hT_closed : IsClosed T_set := isClosed_Ici.inter
    (hQpoly.isCompact.isClosed.preimage
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hT_bdd : Bornology.IsBounded T_set := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → ℝ)).mp
      hQpoly.isCompact.isBounded
    rw [Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))]
    refine ⟨(max R 0 + ‖p₀‖) / ‖v‖, fun t ⟨ht0, htQ⟩ ↦ ?_⟩
    have h1 : ‖t • v‖ ≤ ‖p₀ + t • v‖ + ‖p₀‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (p₀ + t • v) p₀
    rw [norm_smul, Real.norm_of_nonneg ht0] at h1
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht0,
      le_div_iff₀ (norm_pos_iff.mpr hv0)]
    linarith [le_max_left R 0, show ‖p₀ + t • v‖ ≤ R by simpa [dist_zero_right] using hR htQ]
  obtain ⟨T_max, hT_mem, hT_great⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hT_closed hT_bdd).exists_isGreatest
      ⟨0, le_rfl, by simpa using interior_subset hp₀_int⟩
  let q := p₀ + T_max • v
  have hq_not_int : q ∉ interior Q := fun hqint ↦ by
    obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp isOpen_interior q hqint
    let δ : ℝ := ε / (2 * (‖v‖ + 1))
    have hδpos : 0 < δ := by positivity
    have hq_mem : p₀ + (T_max + δ) • v ∈ Q := interior_subset (hεball (by
      rw [Metric.mem_ball, dist_eq_norm, show (p₀ + (T_max + δ) • v) - q = δ • v by
        dsimp [q]; rw [add_smul]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
      dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [hεpos, norm_nonneg v]))
    linarith [hT_great ⟨by linarith [hT_mem.1, hδpos], hq_mem⟩, hδpos]
  have hM_ne : Convex.minimalFace Q q ≠ Q := fun heq ↦ hq_not_int
    ((mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hQspan).mp (heq ▸
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hQpoly
        (Convex.isFace_minimalFace hQpoly hT_mem.2) hT_mem.2).mp rfl))
  obtain ⟨F, hF, hMF⟩ := Convex.exists_isFacet_superset hQpoly
    (Convex.isFace_minimalFace hQpoly hT_mem.2) (Convex.minimalFace_nonempty Q q) hM_ne
  have hqF : q ∈ {x ∈ Q | l_fn ⟨F, (hFacets F).mpr hF⟩ x = M_fn ⟨F, (hFacets F).mpr hF⟩} :=
    (hl_eq ⟨F, (hFacets F).mpr hF⟩) ▸ hMF (Convex.mem_minimalFace Q q)
  have hlq := hqF.2
  dsimp [q] at hlq; rw [map_add, map_smul, smul_eq_mul] at hlq
  nlinarith [hT_mem.1, hv_le ⟨F, (hFacets F).mpr hF⟩, sub_pos.mpr (hlt_M ⟨F, (hFacets F).mpr hF⟩)]

private lemma greedy_anchors_along_list {n : ℕ} (hn : 0 < n)
    {S : Set (Fin n → DyadicRat)} (hS : IsDyadicSemipolytope S) (hSdim : dyadicDim S = n)
    (L : List (Set (Fin n → ℝ))) (hL_nodup : L.Nodup)
    (hL_fac : ∀ F ∈ L, Convex.IsFacet (realConvHull S) F) :
    ∃ anchor : Set (Fin n → ℝ) → Fin n → DyadicRat,
      (∀ F ∈ L, anchor F ∈ S ∧ dyadicToRealVec n (anchor F) ∈ intrinsicInterior ℝ F) ∧
      (affineSpan ℝ ((fun F ↦ dyadicToRealVec n (anchor F)) '' {F | F ∈ L}) = ⊤ ∨
        AffineIndepOn ℝ (fun F ↦ dyadicToRealVec n (anchor F)) {F | F ∈ L}) := by
  classical
  induction L with
  | nil => exact ⟨fun _ ↦ 0, by simp, Or.inr (by simp)⟩
  | cons F L' ih =>
    simp only [List.nodup_cons] at hL_nodup
    obtain ⟨anchor', hanch', hdim'⟩ :=
      ih hL_nodup.2 (fun G hG ↦ hL_fac G (List.mem_cons_of_mem F hG))
    have hF_fac := hL_fac F List.mem_cons_self
    let Y' : Set (Fin n → ℝ) := (fun G ↦ dyadicToRealVec n (anchor' G)) '' {G | G ∈ L'}
    have hY'_S : Y' ⊆ realConvHull S := fun _ ⟨G, hG, hz⟩ ↦
      hz ▸ subset_convexHull ℝ _ ⟨anchor' G, (hanch' G hG).1, rfl⟩
    have hY'_notF : ∀ y ∈ Y', y ∉ F := fun _ ⟨G, hG, hz⟩ ↦
      hz ▸ notMem_facet_of_mem_intrinsicInterior_ne (hL_fac G (List.mem_cons_of_mem F hG)) hF_fac
        (fun h ↦ hL_nodup.1 (h ▸ hG)) (hanch' G hG).2
    have hanch_F : ∃ y ∈ S, dyadicToRealVec n y ∈ intrinsicInterior ℝ F ∧
        (affineSpan ℝ Y' < ⊤ → dyadicToRealVec n y ∉ affineSpan ℝ Y') := by
      by_cases hlt : affineSpan ℝ Y' < ⊤
      · obtain ⟨y, hyS, hyint, hyA⟩ := exists_anchor_in_facet_wall_avoiding hn hS hF_fac
          (not_intrinsicInterior_facet_subset_span_of_other_anchors hS hSdim hF_fac hY'_S
            hY'_notF hlt)
        exact ⟨y, hyS, hyint, fun _ ↦ hyA⟩
      · obtain ⟨y, hyS, hyint, _⟩ := exists_anchor_in_facet_wall_avoiding hn hS hF_fac
          (A := ⊥) (fun hsub ↦ by
            obtain ⟨q, hq⟩ := hF_fac.2.1.intrinsicInterior ((realConvHull_dyadicConvHull S ▸
              hS.isDyadicPolytope_convHull.isPolytope_realConvHull).of_isFace hF_fac.1).convex
            simpa using hsub hq)
        exact ⟨y, hyS, hyint, fun h ↦ absurd h hlt⟩
    obtain ⟨y, hyS, hyint, hy_avoid⟩ := hanch_F
    let anchor : Set (Fin n → ℝ) → Fin n → DyadicRat := fun G ↦ if G = F then y else anchor' G
    refine ⟨anchor, fun G hG ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hG with rfl | hG'
      · simp [anchor, hyS, hyint]
      · simp [anchor, show G ≠ F from fun h ↦ hL_nodup.1 (h ▸ hG'), hanch' G hG']
    · have himg : (fun G ↦ dyadicToRealVec n (anchor G)) '' {G | G ∈ F :: L'} =
          insert (dyadicToRealVec n y) Y' := by
        ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff, Y']
        refine ⟨?_, ?_⟩
        · rintro ⟨G, rfl | hG', rfl⟩
          · exact Or.inl (by simp [anchor])
          · exact Or.inr ⟨G, hG', by simp [anchor, show G ≠ F from fun h ↦ hL_nodup.1 (h ▸ hG')]⟩
        · rintro (rfl | ⟨G, hG', rfl⟩)
          · exact ⟨F, Or.inl rfl, by simp [anchor]⟩
          · exact ⟨G, Or.inr hG', by simp [anchor, show G ≠ F from fun h ↦ hL_nodup.1 (h ▸ hG')]⟩
      by_cases htop : affineSpan ℝ Y' = ⊤
      · left; rw [himg, eq_top_iff]; intro z _
        exact affineSpan_mono ℝ (Set.subset_insert _ _) (htop ▸ AffineSubspace.mem_top _ _ _)
      · rcases hdim' with htop' | hind'
        · exact absurd htop' htop
        · right
          have heq_on : Set.EqOn (fun G ↦ dyadicToRealVec n (anchor' G))
              (fun G ↦ dyadicToRealVec n (anchor G)) {G | G ∈ L'} := fun G hG ↦ by
            simp [anchor, show G ≠ F from fun h ↦ hL_nodup.1 (h ▸ hG)]
          have himg_eq : (fun G ↦ dyadicToRealVec n (anchor G)) '' {G | G ∈ L'} = Y' := by
            ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Y']
            exact ⟨fun ⟨G, hG, hz⟩ ↦ ⟨G, hG, (heq_on hG).trans hz⟩,
              fun ⟨G, hG, hz⟩ ↦ ⟨G, hG, (heq_on hG).symm.trans hz⟩⟩
          rw [show {G | G ∈ F :: L'} = insert F {G | G ∈ L'} by ext; simp [List.mem_cons]]
          exact (hind'.congr heq_on).insert (by
            rw [himg_eq]; simp only [anchor, ↓reduceIte]
            exact hy_avoid (lt_top_iff_ne_top.mpr htop))

/-- For any $n$-dimensional semipolytope $S \subseteq \mathbb{D}^n$ ($0 < n$), choosing one
interior anchor in each maximal proper wall determines a full-dimensional inner dyadic polytope
$P \subseteq S$. The union of any finite generating set of $P$ with finite generating sets of all
maximal proper walls generates $S$. -/
theorem IsDyadicSemipolytope.exists_generators_from_facets_and_innerPolytope
    {n : ℕ} (hn : 0 < n) {S : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) (hSdim : dyadicDim S = n) :
    ∃ (Facets : Finset (Set (Fin n → ℝ)))
      (anchor : Set (Fin n → ℝ) → Fin n → DyadicRat)
      (genWall : Set (Fin n → ℝ) → Finset (Fin n → DyadicRat))
      (P : Set (Fin n → DyadicRat)) (X_P : Finset (Fin n → DyadicRat)),
      (∀ F : Set (Fin n → ℝ), F ∈ Facets ↔ Convex.IsFacet (realConvHull S) F) ∧
      (∀ F ∈ Facets, anchor F ∈ S ∧ dyadicToRealVec n (anchor F) ∈ intrinsicInterior ℝ F) ∧
      P = dyadicConvHull (anchor '' (Facets : Set (Set (Fin n → ℝ)))) ∧ P ⊆ S ∧
      IsDyadicPolytope P ∧ dyadicDim P = n ∧
      (dyadicClosure (X_P : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) = P ∧
      (∀ F ∈ Facets,
        (dyadicClosure (genWall F : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) =
          S ∩ (dyadicToRealVec n) ⁻¹' F) ∧
      (dyadicClosure ((X_P ∪ Facets.biUnion genWall : Finset _) :
          Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) = S := by
  classical
  have hPoly_conv := hS.isDyadicPolytope_convHull
  have hPolyS : Convex.IsPolytope (realConvHull S) :=
    realConvHull_dyadicConvHull S ▸ hPoly_conv.isPolytope_realConvHull
  let Facets : Finset (Set (Fin n → ℝ)) :=
    hPolyS.finite_faces.toFinset.filter (fun F ↦ Convex.IsFacet (realConvHull S) F)
  have hFacets_iff : ∀ F : Set (Fin n → ℝ), F ∈ Facets ↔ Convex.IsFacet (realConvHull S) F :=
    fun F ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2,
      fun h ↦ Finset.mem_filter.mpr ⟨hPolyS.finite_faces.mem_toFinset.mpr h.1, h⟩⟩
  have hS_affdim : Convex.affineDim (realConvHull S) = n := by
    rw [Convex.affineDim_def, ← direction_affineSpan, realConvHull_def,
      affineSpan_convexHull, direction_affineSpan, ← dyadicDim_def]; exact hSdim
  have hFacets_card : n + 1 ≤ Facets.card :=
    facets_card_ge_succ_dim hn hPolyS hS_affdim hFacets_iff
  obtain ⟨anchor, hanch_in, hanch_span⟩ := greedy_anchors_along_list hn hS hSdim
    Facets.toList (Finset.nodup_toList Facets)
    (fun F hF ↦ (hFacets_iff F).mp (Finset.mem_toList.mp hF))
  have hanchor : ∀ F ∈ Facets,
      anchor F ∈ S ∧ dyadicToRealVec n (anchor F) ∈ intrinsicInterior ℝ F :=
    fun F hF ↦ hanch_in F (Finset.mem_toList.mpr hF)
  let Y : Finset (Fin n → DyadicRat) := Facets.image anchor
  let P : Set (Fin n → DyadicRat) := dyadicConvHull (Y : Set (Fin n → DyadicRat))
  have hY_sub : (Y : Set (Fin n → DyadicRat)) ⊆ S := by
    rintro _ hy; rw [Finset.coe_image, Set.mem_image] at hy
    obtain ⟨F, hF, rfl⟩ := hy; exact (hanchor F hF).1
  have hS_aff_top : dyadicAffineHull S = ⊤ := by
    obtain ⟨verts, _, _, hK_aff, _, _, _, hK_intP, _⟩ :=
      exists_dyadicInterior_simplex hn hPoly_conv (hS.dyadicDim_eq.symm.trans hSdim)
    have hK_sub : (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)) ⊆ S := fun y hy ↦
      hS.dyadicInterior_subset (hS.dyadicInterior_eq ▸ hK_intP hy)
    exact eq_top_iff.mpr fun w _ ↦ affineSpan_mono DyadicRat hK_sub
      (by change w ∈ dyadicAffineHull (dyadicClosure (Set.range verts) : Set _); rw [hK_aff]
          exact AffineSubspace.mem_top _ _ _)
  have hP_sub : P ⊆ S := by
    intro z hzP
    have hz_rc : dyadicToRealVec n z ∈ realConvHull S := convexHull_mono (Set.image_mono hY_sub) hzP
    by_cases hz_int : dyadicToRealVec n z ∈ intrinsicInterior ℝ (realConvHull S)
    · exact hS.dyadicInterior_subset ((mem_dyadicInterior_iff).mpr
        ⟨hS_aff_top ▸ AffineSubspace.mem_top _ _ _, hz_int⟩)
    · have hM_ne : Convex.minimalFace (realConvHull S) (dyadicToRealVec n z) ≠
          realConvHull S := fun heq ↦ hz_int (heq ▸
        (Convex.eq_minimalFace_iff_mem_intrinsicInterior hPolyS
          (Convex.isFace_minimalFace hPolyS hz_rc) hz_rc).mp rfl)
      obtain ⟨F₀, hF₀, hMF₀⟩ := Convex.exists_isFacet_superset hPolyS
        (Convex.isFace_minimalFace hPolyS hz_rc)
        (Convex.minimalFace_nonempty (realConvHull S) (dyadicToRealVec n z)) hM_ne
      have hzF₀ : dyadicToRealVec n z ∈ F₀ :=
        hMF₀ (Convex.mem_minimalFace (realConvHull S) (dyadicToRealVec n z))
      let U_R := Facets.image (fun F ↦ dyadicToRealVec n (anchor F))
      have hz_conv : dyadicToRealVec n z ∈ convexHull ℝ (U_R : Set (Fin n → ℝ)) := by
        change dyadicToRealVec n z ∈ convexHull ℝ (dyadicToRealVec n '' (Y : Set _)) at hzP
        simpa [U_R, Y, Finset.coe_image, Set.image_image] using hzP
      obtain ⟨w, hw0, hw1, hsum⟩ := Finset.mem_convexHull'.mp hz_conv
      let T : Finset (Fin n → ℝ) := U_R.filter (fun y ↦ 0 < w y)
      have hwT : ∀ y ∈ T, 0 < w y := fun y hy ↦ (Finset.mem_filter.mp hy).2
      have hzero_f : ∀ y ∈ U_R.filter (fun y ↦ ¬ 0 < w y), w y = 0 := fun y hy ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hy).2) (hw0 y (Finset.mem_filter.mp hy).1)
      have hsum_wT : ∑ y ∈ T, w y = 1 := by
        rw [← hw1, ← Finset.sum_filter_add_sum_filter_not U_R (fun y ↦ 0 < w y),
          Finset.sum_eq_zero hzero_f, add_zero]
      have hzero_v : ∑ y ∈ U_R.filter (fun y ↦ ¬ 0 < w y), w y • y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by rw [hzero_f y hy, zero_smul]
      have hsum_vT : ∑ y ∈ T, w y • y = dyadicToRealVec n z := by
        rw [← hsum, ← Finset.sum_filter_add_sum_filter_not U_R (fun y ↦ 0 < w y),
          hzero_v, add_zero]
      have hallF₀ := isExposed_mem_of_convex_combo hF₀.1 hwT hsum_wT (fun y hy ↦ by
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
        exact subset_convexHull ℝ _ ⟨anchor F, (hanchor F hF).1, rfl⟩) (hsum_vT ▸ hzF₀)
      have hvec_eq : dyadicToRealVec n z = dyadicToRealVec n (anchor F₀) := by
        rw [← hsum_vT]
        calc ∑ y ∈ T, w y • y = ∑ y ∈ T, w y • dyadicToRealVec n (anchor F₀) :=
              Finset.sum_congr rfl fun y hy ↦ by
                obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
                have hFF₀ : F = F₀ := by
                  by_contra hne
                  exact notMem_facet_of_mem_intrinsicInterior_ne ((hFacets_iff F).mp hF) hF₀ hne
                    (hanchor F hF).2 (hallF₀ _ hy)
                rw [hFF₀]
          _ = (∑ y ∈ T, w y) • dyadicToRealVec n (anchor F₀) := by rw [Finset.sum_smul]
          _ = dyadicToRealVec n (anchor F₀) := by rw [hsum_wT, one_smul]
      rw [dyadicToRealVec_injective n hvec_eq]; exact (hanchor F₀ ((hFacets_iff F₀).mpr hF₀)).1
  have hP_ne : P.Nonempty := by
    obtain ⟨F₀, hF₀⟩ := Finset.card_pos.mp (by omega : 0 < Facets.card)
    exact ⟨anchor F₀, subset_convexHull ℝ _ ⟨anchor F₀,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hF₀), rfl⟩⟩
  have hP_dp : IsDyadicPolytope P := ⟨hP_ne, isGeometricDyadic_dyadicConvHull _, Y,
    fun y hy ↦ subset_convexHull ℝ _ ⟨y, hy, rfl⟩, realConvHull_dyadicConvHull _⟩
  have hP_dim : dyadicDim P = n := by
    refine le_antisymm (dyadicDim_le P) ?_
    have himg_eq : (fun F ↦ dyadicToRealVec n (anchor F)) '' {F | F ∈ Facets.toList} =
        dyadicToRealVec n '' (Y : Set (Fin n → DyadicRat)) := by ext z; simp [Y, Finset.coe_image]
    rcases hanch_span with htop | hind
    · rw [himg_eq] at htop
      have hYP : (Y : Set (Fin n → DyadicRat)) ⊆ P := fun y hy ↦
        subset_convexHull ℝ (dyadicToRealVec n '' (Y : Set (Fin n → DyadicRat))) ⟨y, hy, rfl⟩
      have hle_P : vectorSpan ℝ (dyadicToRealVec n '' (Y : Set (Fin n → DyadicRat))) ≤
          vectorSpan ℝ (dyadicToRealVec n '' P) := vectorSpan_mono ℝ (Set.image_mono hYP)
      rw [show vectorSpan ℝ (dyadicToRealVec n '' (Y : Set (Fin n → DyadicRat))) = ⊤ from by
        rw [← direction_affineSpan, htop]; simp] at hle_P
      rw [dyadicDim_def, top_le_iff.mp hle_P, finrank_top, Module.finrank_fin_fun]
    · let e_list : {F // F ∈ Facets.toList} ≃ Facets :=
        Equiv.subtypeEquivRight fun _ ↦ Finset.mem_toList
      let _ : Fintype {F // F ∈ Facets.toList} := Fintype.ofEquiv Facets e_list.symm
      have hfr := hind.affineIndependent.finrank_vectorSpan (by
        rw [Nat.sub_add_cancel (by omega), Fintype.card_congr e_list, Fintype.card_coe] :
        Fintype.card {F // F ∈ Facets.toList} = (Facets.card - 1) + 1)
      have hle_fr : Facets.card - 1 ≤ dyadicDim P := by
        rw [dyadicDim_def, ← hfr]; refine Submodule.finrank_mono (vectorSpan_mono ℝ fun _ hx ↦ ?_)
        rcases hx with ⟨⟨F, hF⟩, rfl⟩
        exact ⟨anchor F, subset_convexHull ℝ _ ⟨anchor F, Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_toList.mp hF)), rfl⟩, rfl⟩
      omega
  obtain ⟨X_P, hX_P⟩ := hP_dp.finite_generating
  have hwall_gen_ex : ∀ F : Set (Fin n → ℝ),
      ∃ G_F : Finset (Fin n → DyadicRat), Convex.IsFacet (realConvHull S) F →
        (dyadicClosure (G_F : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) =
          S ∩ (dyadicToRealVec n) ⁻¹' F := fun F ↦ by
    by_cases hF : Convex.IsFacet (realConvHull S) F
    · obtain ⟨hW_wall, _, _⟩ := isMaximalProperWall_inter_facet hn hS hF
      have hanchF := hanchor F ((hFacets_iff F).mpr hF)
      obtain ⟨G_F, hGF⟩ := (hW_wall.isDyadicSemipolytopeIn hS ⟨anchor F, hanchF.1,
        Set.mem_preimage.mpr (intrinsicInterior_subset hanchF.2)⟩).finite_generating
      exact ⟨G_F, fun _ ↦ hGF⟩
    · exact ⟨∅, fun h ↦ absurd h hF⟩
  choose genWall hgenWall using hwall_gen_ex
  refine ⟨Facets, anchor, genWall, P, X_P, hFacets_iff, hanchor,
    by simp [P, Y, Finset.coe_image], hP_sub, hP_dp, hP_dim, hX_P,
    fun F hF ↦ hgenWall F ((hFacets_iff F).mp hF), ?_⟩
  refine dyadicClosure_eq_semipolytope_of_walls_and_subpolytope hn hS hSdim hP_dp hP_dim hP_sub
    (fun x hx ↦ ?_) (by rw [← hX_P]; exact dyadicClosure_mono (Finset.coe_subset.mpr
      Finset.subset_union_left)) fun F hFS ↦ ?_
  · rw [Finset.coe_union, Set.mem_union] at hx
    rcases hx with hxP | hxW
    · exact hP_sub (hX_P ▸ subset_dyadicClosure _ hxP)
    · obtain ⟨F, hF, hxWF⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hxW)
      exact ((hgenWall F ((hFacets_iff F).mp hF)).symm ▸ subset_dyadicClosure _ hxWF).1
  · rw [← hgenWall F hFS]
    exact dyadicClosure_mono (Finset.coe_subset.mpr
      ((Finset.subset_biUnion_of_mem genWall ((hFacets_iff F).mpr hFS)).trans
        Finset.subset_union_right))

/-- For the regular dyadic tetrahedron
$C = \mathrm{conv}_{\mathbb{D}}\{(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)\} \subseteq \mathbb{D}^3$
of dimension $3$, there exists a choice of one interior anchor per facet whose inner polytope lies
in $\{z = 0\}$ and therefore has dimension $2 < 3$. -/
theorem tetrahedron_innerPolytope_dim_lt :
    ∃ (C : Set (Fin 3 → DyadicRat)) (anchor : Set (Fin 3 → ℝ) → Fin 3 → DyadicRat),
      IsDyadicPolytope C ∧ dyadicDim C = 3 ∧
      (∀ F : Set (Fin 3 → ℝ), Convex.IsFacet (realConvHull C) F →
        anchor F ∈ C ∧ dyadicToRealVec 3 (anchor F) ∈ intrinsicInterior ℝ F) ∧
      dyadicDim (dyadicConvHull
        (anchor '' {F : Set (Fin 3 → ℝ) | Convex.IsFacet (realConvHull C) F})) < 3 := by
  classical
  let v : Fin 4 → Fin 3 → DyadicRat :=
    ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
  let V : Finset (Fin 3 → DyadicRat) := Finset.univ.image v
  let C : Set (Fin 3 → DyadicRat) := dyadicConvHull (V : Set (Fin 3 → DyadicRat))
  have hC_dp : IsDyadicPolytope C :=
    ⟨⟨v 0, subset_convexHull ℝ _ ⟨v 0, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_univ 0)), rfl⟩⟩, isGeometricDyadic_dyadicConvHull _, V,
      fun y hy ↦ subset_convexHull ℝ _ ⟨y, hy, rfl⟩, realConvHull_dyadicConvHull _⟩
  let K_tet : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ |
    -x 0 - x 1 - x 2 ≤ 1 ∧ -x 0 + x 1 + x 2 ≤ 1 ∧ x 0 - x 1 + x 2 ≤ 1 ∧ x 0 + x 1 - x 2 ≤ 1}
  have hrcC_eq : realConvHull C = K_tet := by
    rw [realConvHull_dyadicConvHull, realConvHull_def]
    refine Set.Subset.antisymm (convexHull_min ?_ fun x hx y hy a b _ _ _ ↦
      ⟨by dsimp; nlinarith [hx.1, hy.1], by dsimp; nlinarith [hx.2.1, hy.2.1],
       by dsimp; nlinarith [hx.2.2.1, hy.2.2.1], by dsimp; nlinarith [hx.2.2.2, hy.2.2.2]⟩)
      fun x hx ↦ ?_
    · rintro _ ⟨u, hu, rfl⟩; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
      fin_cases j <;> simp [K_tet, v] <;> norm_num
    · let w : Fin 4 → ℝ := ![(1 + x 0 + x 1 + x 2) / 4, (1 + x 0 - x 1 - x 2) / 4,
        (1 - x 0 + x 1 - x 2) / 4, (1 - x 0 - x 1 + x 2) / 4]
      rw [show x = ∑ j : Fin 4, w j • dyadicToRealVec 3 (v j) by
        ext k; fin_cases k <;> (simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_four, w, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          dyadicToRealVec_apply]; norm_num; ring)]
      exact (convex_convexHull ℝ _).sum_mem
        (fun j _ ↦ by fin_cases j <;> dsimp [w] <;> linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2])
        (by rw [Fin.sum_univ_four]; dsimp [w]; ring) fun j _ ↦
          subset_convexHull ℝ _ ⟨v j, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
            (Finset.mem_univ j)), rfl⟩
  have hC_dim : dyadicDim C = 3 := by
    refine le_antisymm (dyadicDim_le C) ?_
    have htop : vectorSpan ℝ (dyadicToRealVec 3 '' C) = ⊤ := by
      rw [← direction_affineSpan, ← affineSpan_convexHull, direction_affineSpan, ← realConvHull_def,
        hrcC_eq, eq_top_iff]
      intro u _; rw [show u = ∑ i : Fin 3, u i • Pi.single i (1 : ℝ) by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (by
        have hv := (vectorSpan ℝ K_tet).smul_mem (2 : ℝ) (vsub_mem_vectorSpan ℝ
          (by fin_cases i <;> simp [K_tet] <;> norm_num : Pi.single i (1 / 2 : ℝ) ∈ K_tet)
          (by simp [K_tet] : (0 : Fin 3 → ℝ) ∈ K_tet))
        rw [vsub_eq_sub, sub_zero] at hv
        convert hv using 1; ext j; by_cases hj : j = i <;> simp [hj])
    rw [dyadicDim_def, htop, finrank_top, Module.finrank_fin_fun]
  let e0 : StrongDual ℝ (Fin 3 → ℝ) := ContinuousLinearMap.proj 0
  let e1 : StrongDual ℝ (Fin 3 → ℝ) := ContinuousLinearMap.proj 1
  let e2 : StrongDual ℝ (Fin 3 → ℝ) := ContinuousLinearMap.proj 2
  let tetL : Fin 4 → StrongDual ℝ (Fin 3 → ℝ) :=
    ![-e0 - e1 - e2, -e0 + e1 + e2, e0 - e1 + e2, e0 + e1 - e2]
  let tetF : Fin 4 → Set (Fin 3 → ℝ) := fun i ↦ {x ∈ K_tet | tetL i x = 1}
  let tetY : Fin 4 → Fin 3 → DyadicRat :=
    ![![-dyadicHalf, -dyadicHalf, 0], ![-dyadicHalf, dyadicHalf, 0],
      ![dyadicHalf, -dyadicHalf, 0], ![dyadicHalf, dyadicHalf, 0]]
  have htetL_le : ∀ (i : Fin 4) {x : Fin 3 → ℝ}, x ∈ K_tet → tetL i x ≤ 1 := fun i x hx ↦ by
    fin_cases i <;> [exact hx.1; exact hx.2.1; exact hx.2.2.1; exact hx.2.2.2]
  have htet_anch : ∀ i : Fin 4,
      tetY i ∈ C ∧ dyadicToRealVec 3 (tetY i) ∈ intrinsicInterior ℝ (tetF i) := fun i ↦ by
    have hyF : dyadicToRealVec 3 (tetY i) ∈ tetF i := by
      fin_cases i <;>
        (dsimp [tetF, tetL, tetY, K_tet, e0, e1, e2]; norm_num [dyadicToReal_dyadicHalf])
    refine ⟨mem_dyadicConvHull_iff.mpr (by
      rw [← realConvHull_dyadicConvHull (V : Set (Fin 3 → DyadicRat))]
      change dyadicToRealVec 3 (tetY i) ∈ realConvHull C; rw [hrcC_eq]; exact hyF.1), ?_⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ (tetF i) hyF, ?_⟩
    have hev : ∀ᶠ z in nhds (dyadicToRealVec 3 (tetY i)),
        ∀ j ∈ Finset.univ.erase i, tetL j z < 1 :=
      (Filter.eventually_all_finset (Finset.univ.erase i)).mpr fun j hj ↦
        (tetL j).continuous.continuousAt.eventually_lt continuousAt_const (by
          have hji := (Finset.mem_erase.mp hj).1
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hji |
            (dsimp [tetL, tetY, e0, e1, e2]; norm_num [dyadicToReal_dyadicHalf]))
    filter_upwards [hev] with z hz hzA
    have hconst : (tetF i).EqOn (tetL i).toAffineMap (AffineMap.const ℝ (Fin 3 → ℝ) 1) :=
      fun _ hx ↦ hx.2
    have hzi : tetL i z = 1 := AffineMap.eqOn_affineSpan hconst hzA
    have hall : ∀ j : Fin 4, tetL j z ≤ 1 := fun j ↦
      if hj : j = i then (hj ▸ hzi).le
      else (hz j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).le
    exact ⟨⟨by simpa [tetL, e0, e1, e2] using hall 0, by simpa [tetL, e0, e1, e2] using hall 1,
      by simpa [tetL, e0, e1, e2] using hall 2, by simpa [tetL, e0, e1, e2] using hall 3⟩, hzi⟩
  have hF_fac_case : ∀ F : Set (Fin 3 → ℝ), Convex.IsFacet (realConvHull C) F →
      ∃ i : Fin 4, F = tetF i := fun F hF ↦ by
    have hPolyC : Convex.IsPolytope K_tet := hrcC_eq ▸ hC_dp.isPolytope_realConvHull
    obtain ⟨p₀, hp₀int⟩ := hF.2.1.intrinsicInterior (hPolyC.of_isFace (hrcC_eq ▸ hF.1)).convex
    have hp₀F : p₀ ∈ F := intrinsicInterior_subset hp₀int
    have hp₀K : p₀ ∈ K_tet := hrcC_eq ▸ hF.1.subset hp₀F
    have hex_eq : ∃ i : Fin 4, tetL i p₀ = 1 := by
      by_contra hnone; push Not at hnone
      exact (fun hpi ↦ hF.2.2.1 (hF.1.eq_of_mem_intrinsicInterior hp₀F
        (hrcC_eq ▸ interior_subset_intrinsicInterior hpi)))
        (interior_maximal (fun x hx ↦ by
          simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx
          exact ⟨by simpa [tetL, e0, e1, e2] using (hx 0).le,
            by simpa [tetL, e0, e1, e2] using (hx 1).le,
            by simpa [tetL, e0, e1, e2] using (hx 2).le,
            by simpa [tetL, e0, e1, e2] using (hx 3).le⟩)
          (isOpen_iInter_of_finite fun i ↦ isOpen_lt (tetL i).continuous continuous_const)
          (Set.mem_iInter.mpr fun i ↦ lt_of_le_of_ne (htetL_le i hp₀K) (hnone i)))
    obtain ⟨i, hi⟩ := hex_eq
    have hG_face : Convex.IsFace K_tet (tetF i) := fun _ ↦
      ⟨tetL i, by ext x; exact and_congr_right fun hxK ↦
        ⟨fun h y hy ↦ h ▸ htetL_le i hy,
          fun hmax ↦ le_antisymm (htetL_le i hxK) (hi ▸ hmax p₀ hp₀K)⟩⟩
    have h_inter := (hG_face.inter_of_subset (hrcC_eq ▸ hF.1.subset)).eq_of_mem_intrinsicInterior
      ⟨⟨hp₀K, hi⟩, hp₀F⟩ hp₀int
    have hGne : tetF i ≠ K_tet := fun heq ↦ by
      have h0eq : tetL i 0 = 1 := (heq.symm ▸ (by simp [K_tet] : (0 : Fin 3 → ℝ) ∈ K_tet)).2
      simp at h0eq
    exact ⟨i, eq_of_isFacet_subset_isFace (hrcC_eq ▸ hF) hG_face hGne fun q hq ↦ (h_inter ▸ hq).1⟩
  let anchor : Set (Fin 3 → ℝ) → Fin 3 → DyadicRat := fun F ↦
    if h : ∃ i : Fin 4, F = tetF i then tetY (Classical.choose h) else tetY 0
  refine ⟨C, anchor, hC_dp, hC_dim, fun F hF ↦ ?_, ?_⟩
  · have hex := hF_fac_case F hF
    have h1 := htet_anch (Classical.choose hex)
    rw [← Classical.choose_spec hex] at h1
    rwa [show anchor F = tetY (Classical.choose hex) by simp [anchor, hex]]
  · let Y_img := anchor '' {F : Set (Fin 3 → ℝ) | Convex.IsFacet (realConvHull C) F}
    have htetY2 : ∀ j : Fin 4, tetY j 2 = 0 := fun j ↦ by fin_cases j <;> rfl
    have hz0 : ∀ y ∈ dyadicConvHull Y_img, (dyadicToRealVec 3 y) 2 = 0 := fun y hy ↦
      convexHull_min (by
        rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩; change dyadicToReal (anchor F 2) = 0
        rw [show anchor F = tetY (Classical.choose (hF_fac_case F hF)) by
          simp [anchor, hF_fac_case F hF], htetY2, map_zero])
        (Submodule.convex (LinearMap.ker (LinearMap.proj (R := ℝ) (ι := Fin 3)
          (φ := fun _ ↦ ℝ) 2))) hy
    have hle_ker : vectorSpan ℝ (dyadicToRealVec 3 '' dyadicConvHull Y_img) ≤
        LinearMap.ker (LinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2) := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      change (dyadicToRealVec 3 a - dyadicToRealVec 3 b) 2 = 0; simp [hz0 a ha, hz0 b hb]
    have hker_dim := Module.Dual.finrank_ker_add_one_of_ne_zero (fun h ↦ by
      have := LinearMap.congr_fun h (Pi.single 2 (1 : ℝ)); simp at this :
      (LinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2) ≠ 0)
    rw [Module.finrank_fin_fun] at hker_dim
    have hfr := Submodule.finrank_mono hle_ker; rw [← dyadicDim_def] at hfr
    change dyadicDim (dyadicConvHull Y_img) < 3; omega

/-! ### Main characterization theorem (`T:main`) -/

private lemma nat_split_finset_weights {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    ∀ T : ℕ, T ≤ ∑ i ∈ s, k i →
      ∃ a b : ι → ℕ, (∀ i ∈ s, a i + b i = k i) ∧ ∑ i ∈ s, a i = T := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; exact ⟨0, 0, by simp, by simp only [Finset.sum_empty] at hT ⊢; omega⟩
  | @insert x s hxs ih =>
    intro T hT; rw [Finset.sum_insert hxs] at hT
    by_cases hkx : k x ≤ T
    · obtain ⟨a', b', hab', hsum'⟩ := ih (T - k x) (by omega)
      refine ⟨fun i ↦ if i = x then k x else a' i, fun i ↦ if i = x then 0 else b' i,
        fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · simp
        · simp [show i ≠ x from fun h ↦ hxs (h ▸ hi'), hab' i hi']
      · rw [Finset.sum_insert hxs, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hs : ∑ i ∈ s, (if i = x then k x else a' i) = ∑ i ∈ s, a' i :=
          Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) hxs
        rw [hs, hsum']; omega
    · refine ⟨fun i ↦ if i = x then T else 0, fun i ↦ if i = x then k x - T else k i,
        fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · simp; omega
        · simp [show i ≠ x from fun h ↦ hxs (h ▸ hi')]
      · rw [Finset.sum_insert hxs, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hs : ∑ i ∈ s, (if i = x then T else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) hxs
        rw [hs, add_zero]

private lemma sum_div_two_pow_step {ι V : Type*} [AddCommGroup V] [Module DyadicRat V]
    (s : Finset ι) (m : ℕ) (k a b : ι → ℕ) (hab : ∀ i ∈ s, a i + b i = k i) (u : ι → V) :
    ∑ i ∈ s, ((k i : DyadicRat) * dyadicHalf ^ (m + 1)) • u i = dyadicHalf •
      ((∑ i ∈ s, ((a i : DyadicRat) * dyadicHalf ^ m) • u i) +
       (∑ i ∈ s, ((b i : DyadicRat) * dyadicHalf ^ m) • u i)) := by
  rw [smul_add, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [smul_smul, smul_smul, ← add_smul]; congr 1
  have hkab : (k i : DyadicRat) = (a i : DyadicRat) + (b i : DyadicRat) := by
    exact_mod_cast (hab i hi).symm
  rw [hkab, pow_succ]; ring

private lemma dyadicGroupoidEquiv_sum_div_two_pow
    {E F : Type*} [AddCommGroup E] [Module DyadicRat E] [AddCommGroup F] [Module DyadicRat F]
    {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F} (e : DyadicGroupoidEquiv G₁ G₂) :
    ∀ (m : ℕ) {ι : Type*} (s : Finset ι) (z : ι → G₁) (k : ι → ℕ)
      (hk : ∑ i ∈ s, k i = 2 ^ m),
      (e ⟨∑ i ∈ s, ((k i : DyadicRat) * dyadicHalf ^ m) • (z i : E),
        G₁.sum_div_two_pow_mem s m k (fun i ↦ (z i : E)) hk (fun i _ ↦ (z i).2)⟩ : F) =
      ∑ i ∈ s, ((k i : DyadicRat) * dyadicHalf ^ m) • (e (z i) : F) := by
  classical
  intro m; induction m with
  | zero =>
    intro ι s z k hk; simp only [pow_zero] at hk
    obtain ⟨i₀, hi₀, hi₀_pos⟩ : ∃ i₀ ∈ s, 0 < k i₀ := by
      by_contra hnone; push Not at hnone
      have : ∑ i ∈ s, k i = 0 := Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hnone i hi)
      omega
    have hk1 : k i₀ = 1 := le_antisymm
      (hk ▸ Finset.single_le_sum (fun i _ ↦ Nat.zero_le (k i)) hi₀) hi₀_pos
    have hk0 : ∀ j ∈ s, j ≠ i₀ → k j = 0 := fun j hj hne ↦ by
      have := Finset.add_sum_erase s k hi₀
      have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (k i)) (Finset.mem_erase.mpr ⟨hne, hj⟩)
      omega
    have hL : (⟨∑ i ∈ s, ((k i : DyadicRat) * dyadicHalf ^ 0) • (z i : E),
        G₁.sum_div_two_pow_mem s 0 k (fun i ↦ (z i : E)) (by simpa using hk)
          (fun i _ ↦ (z i).2)⟩ : G₁) = z i₀ := by
      apply Subtype.ext; change ∑ i ∈ s, ((k i : DyadicRat) * dyadicHalf ^ 0) • (z i : E) = _
      rw [Finset.sum_eq_single i₀ (fun j hj hne ↦ by simp [hk0 j hj hne]) (fun h ↦ absurd hi₀ h)]
      simp [hk1]
    rw [congrArg (fun g : G₁ ↦ (e g : F)) hL,
      Finset.sum_eq_single i₀ (fun j hj hne ↦ by simp [hk0 j hj hne]) (fun h ↦ absurd hi₀ h)]
    simp [hk1]
  | succ m ih =>
    intro ι s z k hk
    obtain ⟨a, b, hab, hsum_a⟩ :=
      nat_split_finset_weights s k (2 ^ m) (by rw [hk, pow_succ']; omega)
    have hsum_b : ∑ i ∈ s, b i = 2 ^ m := by
      have := Finset.sum_add_distrib (s := s) (f := a) (g := b)
      rw [Finset.sum_congr rfl hab] at this; rw [hk, hsum_a, pow_succ'] at this; omega
    let zA : G₁ := ⟨∑ i ∈ s, ((a i : DyadicRat) * dyadicHalf ^ m) • (z i : E),
      G₁.sum_div_two_pow_mem s m a (fun i ↦ (z i : E)) hsum_a (fun i _ ↦ (z i).2)⟩
    let zB : G₁ := ⟨∑ i ∈ s, ((b i : DyadicRat) * dyadicHalf ^ m) • (z i : E),
      G₁.sum_div_two_pow_mem s m b (fun i ↦ (z i : E)) hsum_b (fun i _ ↦ (z i).2)⟩
    have hmid : (⟨∑ i ∈ s, ((k i : DyadicRat) * dyadicHalf ^ (m + 1)) • (z i : E),
        G₁.sum_div_two_pow_mem s (m + 1) k (fun i ↦ (z i : E)) hk (fun i _ ↦ (z i).2)⟩ : G₁) =
        ⟨dyadicMid zA.1 zB.1, G₁.mid_mem zA.2 zB.2⟩ := by
      apply Subtype.ext; change ∑ i ∈ s, ((k i : DyadicRat) * dyadicHalf ^ (m + 1)) • (z i : E) =
        dyadicHalf • ((zA : E) + (zB : E))
      exact sum_div_two_pow_step s m k a b hab (fun i ↦ (z i : E))
    rw [hmid, e.map_mid, dyadicMid_def, ih s z a hsum_a, ih s z b hsum_b,
      ← sum_div_two_pow_step s m k a b hab (fun i ↦ (e (z i) : F))]

private lemma dyadic_exists_int_relation {q k : ℕ} {y : Fin (k + 1) → Fin q → DyadicRat}
    (hnot : ¬ AffineIndependent ℝ (fun j ↦ dyadicToRealVec q (y j))) :
    ∃ d : Fin (k + 1) → ℤ, (∑ j, d j = 0) ∧ (∃ j, d j ≠ 0) ∧
      (∑ j, (d j : DyadicRat) • y j = 0) := by
  classical
  let yQ : Fin (k + 1) → Fin q → ℚ := fun j i ↦ ((y j i : ℚ))
  have hnotQ : ¬ AffineIndependent ℚ yQ := fun hQ ↦ hnot (by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
    rw [affineIndependent_iff_linearIndependent_vsub ℚ yQ 0] at hQ
    have hcomp : (fun i : {i : Fin (k + 1) // i ≠ 0} ↦
        dyadicToRealVec q (y i.1) -ᵥ dyadicToRealVec q (y 0)) =
        (fun i ↦ algebraMap ℚ ℝ ∘ (yQ i.1 -ᵥ yQ 0)) := by
      ext i j; simp [yQ, dyadicToRealVec_apply, dyadicToReal_apply]
    rw [hcomp]; exact linearIndependent_algebraMap_comp_iff.mpr hQ)
  rw [affineIndependent_iff_linearIndependent_vsub ℚ yQ 0, Fintype.not_linearIndependent_iff]
    at hnotQ
  obtain ⟨g, hg_sum, j₀, hj₀_ne⟩ := hnotQ
  let e0 : Fin k ≃ {i : Fin (k + 1) // i ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, invFun := fun i ↦ i.1.pred i.2,
      left_inv := fun i ↦ Fin.pred_succ i,
      right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2) }
  let c : Fin (k + 1) → ℚ := fun j ↦
    if h : j = 0 then -(∑ i : {i : Fin (k + 1) // i ≠ 0}, g i) else g ⟨j, h⟩
  have hc_sum : ∑ j, c j = 0 := by
    rw [Fin.sum_univ_succ, show c 0 = -(∑ i : {i : Fin (k + 1) // i ≠ 0}, g i) from by simp [c],
      Fintype.sum_equiv e0 _ g (fun i ↦ by simp [c, e0, Fin.succ_ne_zero])]; ring
  have hc_yQ : ∑ j, c j • yQ j = 0 := by
    have h1 : ∑ j, c j • yQ j = ∑ j, c j • (yQ j - yQ 0) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc_sum, zero_smul, sub_zero]
    rw [h1, Fin.sum_univ_succ, sub_self, smul_zero, zero_add,
      Fintype.sum_equiv e0 _ (fun i ↦ g i • (yQ i.1 - yQ 0)) (fun i ↦ by
        simp [c, e0, Fin.succ_ne_zero])]
    simpa [vsub_eq_sub] using hg_sum
  let D : ℤ := ∏ j : Fin (k + 1), (c j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ by positivity [(c j).pos]
  let d : Fin (k + 1) → ℤ := fun j ↦ (c j).num * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℤ)
  have hd_eq : ∀ j, (d j : ℚ) = (D : ℚ) * c j := fun j ↦ by
    have hprod : (D : ℚ) = (c j).den * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℚ) := by
      dsimp [D]; push_cast
      exact (Finset.mul_prod_erase Finset.univ (fun i ↦ ((c i).den : ℚ)) (Finset.mem_univ j)).symm
    rw [hprod]; dsimp [d]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  refine ⟨d, by exact_mod_cast (by push_cast; simp only [hd_eq, ← Finset.mul_sum, hc_sum,
    mul_zero] : ((∑ j, d j : ℤ) : ℚ) = 0), ⟨j₀.1, fun h0 ↦ hj₀_ne (by
      have hq : (D : ℚ) * c j₀.1 = 0 := by rw [← hd_eq j₀.1, h0, Int.cast_zero]
      simpa [c, j₀.2] using (mul_eq_zero.mp hq).resolve_left (by exact_mod_cast hD_pos.ne'))⟩, ?_⟩
  ext i
  have hq : (((∑ j, (d j : DyadicRat) • y j : Fin q → DyadicRat) i : DyadicRat) : ℚ) = 0 := by
    rw [Finset.sum_apply]; change ((Rat.subringInvPrime 2).subtype _) = 0; rw [map_sum]
    have h0 := congrFun hc_yQ i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    calc ∑ j, ((Rat.subringInvPrime 2).subtype ((d j : DyadicRat) * y j i))
        = ∑ j, (d j : ℚ) * yQ j i := Finset.sum_congr rfl fun j _ ↦ by simp [yQ]
      _ = (D : ℚ) * ∑ j, c j * yQ j i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hd_eq]; ring
      _ = 0 := by rw [h0, mul_zero]
  exact_mod_cast hq

private lemma dyadicDim_le_of_equiv {p q : ℕ}
    {G₁ : DyadicGroupoid (Fin p → DyadicRat)} {G₂ : DyadicGroupoid (Fin q → DyadicRat)}
    (e : DyadicGroupoidEquiv G₁ G₂) :
    dyadicDim (G₁ : Set (Fin p → DyadicRat)) ≤ dyadicDim (G₂ : Set (Fin q → DyadicRat)) := by
  classical
  let k := dyadicDim (G₁ : Set (Fin p → DyadicRat))
  by_cases hk0 : k = 0
  · change k ≤ dyadicDim _; rw [hk0]; exact Nat.zero_le _
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ :=
    exists_affineIndependent ℝ (Fin p → ℝ) (dyadicToRealVec p '' (G₁ : Set (Fin p → DyadicRat)))
  have hs_ne : s.Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty.mp hem] at hs_span
    have hsp0 : vectorSpan ℝ (dyadicToRealVec p '' (G₁ : Set (Fin p → DyadicRat))) = ⊥ := by
      rw [← direction_affineSpan, ← hs_span, direction_affineSpan]; simp
    exact hk0 (by simp [k, dyadicDim_def, hsp0])
  obtain ⟨p₀, hp₀⟩ := hs_ne
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ (Subtype.val : s → Fin p → ℝ)
    ⟨p₀, hp₀⟩).mp hs_ind
  let e_opt : s ≃ Option {u : s // u ≠ ⟨p₀, hp₀⟩} :=
    { toFun := fun u ↦ if h : u = ⟨p₀, hp₀⟩ then none else some ⟨u, h⟩
      invFun := fun o ↦ match o with | none => ⟨p₀, hp₀⟩ | some u => u.1
      left_inv := fun u ↦ by dsimp; split_ifs with h <;> simp [h]
      right_inv := fun o ↦ by
        rcases o with _ | u
        · simp
        · dsimp; split_ifs with h
          · exact absurd h u.2
          · exact congrArg some (Subtype.ext rfl) }
  have hs_fin : Finite s := let _ := hlin.finite; Finite.of_equiv _ e_opt.symm
  let _ : Fintype s := Fintype.ofFinite s
  have hcard_s : Fintype.card s = k + 1 := by
    have hpos : 0 < Fintype.card s := Fintype.card_pos_iff.mpr ⟨⟨p₀, hp₀⟩⟩
    have hfr := hs_ind.finrank_vectorSpan (Nat.sub_add_cancel hpos).symm
    rw [Subtype.range_coe, ← direction_affineSpan, hs_span, direction_affineSpan,
      ← dyadicDim_def] at hfr
    have hfr' : dyadicDim (G₁ : Set (Fin p → DyadicRat)) = Fintype.card s - 1 := hfr
    dsimp [k]; omega
  let e_fin : Fin (k + 1) ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hx_mem : ∀ j : Fin (k + 1), ∃ x : G₁, dyadicToRealVec p x.1 = (e_fin j).1 := fun j ↦
    let ⟨w, hwG, hweq⟩ := hs_sub (e_fin j).2; ⟨⟨w, hwG⟩, hweq⟩
  choose x hx_eq using hx_mem
  let y : Fin (k + 1) → Fin q → DyadicRat := fun j ↦ (e (x j)).1
  have hy_ind : AffineIndependent ℝ (fun j : Fin (k + 1) ↦ dyadicToRealVec q (y j)) := by
    by_contra hnot
    obtain ⟨d, hd_sum, ⟨j₁, hj₁_ne⟩, hd_y⟩ := dyadic_exists_int_relation hnot
    let m : ℕ := 1 + Finset.univ.sup (fun j : Fin (k + 1) ↦ (d j).natAbs)
    let w : ℕ := 2 ^ m
    have hdj_le : ∀ j, (d j).natAbs < w := fun j ↦ lt_of_le_of_lt
      (Finset.le_sup (f := fun j : Fin (k + 1) ↦ (d j).natAbs) (Finset.mem_univ j))
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) (by dsimp [m]; omega)))
    let a : Fin (k + 1) → ℕ := fun j ↦ (w + d j).toNat
    let b : Fin (k + 1) → ℕ := fun j ↦ (w - d j).toNat
    have ha_coe : ∀ j, (a j : ℤ) = w + d j := fun j ↦ by have := hdj_le j; dsimp [a]; omega
    have hb_coe : ∀ j, (b j : ℤ) = w - d j := fun j ↦ by have := hdj_le j; dsimp [b]; omega
    let N : ℕ := (k + 1) * w
    obtain ⟨M, hN_le⟩ : ∃ M : ℕ, N ≤ 2 ^ M := ⟨N, Nat.lt_two_pow_self.le⟩
    let a' : Fin (k + 1) → ℕ := fun j ↦ if j = 0 then a 0 + (2 ^ M - N) else a j
    let b' : Fin (k + 1) → ℕ := fun j ↦ if j = 0 then b 0 + (2 ^ M - N) else b j
    have hsum_shift : ∀ (f : Fin (k + 1) → ℕ), ∑ j, f j = N →
        ∑ j, (if j = 0 then f 0 + (2 ^ M - N) else f j) = 2 ^ M := fun f hf ↦ by
      have h0 : (if (0 : Fin (k + 1)) = 0 then f 0 + (2 ^ M - N) else f 0) =
          f 0 + (2 ^ M - N) := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hs : ∀ i : Fin k, (if i.succ = 0 then f 0 + (2 ^ M - N) else f i.succ) = f i.succ :=
        fun i ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i)
      rw [Fin.sum_univ_succ, h0, Finset.sum_congr rfl fun i _ ↦ hs i]
      have := Fin.sum_univ_succ f; omega
    have hsum_a' : ∑ j, a' j = 2 ^ M := hsum_shift a (by
      exact_mod_cast (by push_cast; simp only [ha_coe, Finset.sum_add_distrib, hd_sum, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, N]; push_cast; ring :
        ((∑ j, a j : ℕ) : ℤ) = N))
    have hsum_b' : ∑ j, b' j = 2 ^ M := hsum_shift b (by
      exact_mod_cast (by push_cast; simp only [hb_coe, Finset.sum_sub_distrib, hd_sum, sub_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, N]; push_cast; ring :
        ((∑ j, b j : ℕ) : ℤ) = N))
    have hdiff_ab : ∀ j : Fin (k + 1),
        ((a' j : DyadicRat) * dyadicHalf ^ M) - ((b' j : DyadicRat) * dyadicHalf ^ M) =
        ((2 : DyadicRat) * dyadicHalf ^ M) * (d j : DyadicRat) := fun j ↦ by
      have hZ : (a' j : ℤ) - (b' j : ℤ) = 2 * d j := by
        by_cases hj : j = 0
        · subst hj; simp only [a', b', ↓reduceIte]; push_cast; rw [ha_coe, hb_coe]; ring
        · simp only [a', b', hj, ↓reduceIte]; rw [ha_coe, hb_coe]; ring
      rw [← sub_mul, (by exact_mod_cast hZ : (a' j : DyadicRat) - (b' j : DyadicRat) =
        2 * (d j : DyadicRat))]; ring
    have heq_AB : (⟨∑ j, ((a' j : DyadicRat) * dyadicHalf ^ M) • y j,
        G₂.sum_div_two_pow_mem Finset.univ M a' y hsum_a' fun j _ ↦ (e (x j)).2⟩ : G₂) =
        ⟨∑ j, ((b' j : DyadicRat) * dyadicHalf ^ M) • y j,
        G₂.sum_div_two_pow_mem Finset.univ M b' y hsum_b' fun j _ ↦ (e (x j)).2⟩ := by
      apply Subtype.ext
      change ∑ j, ((a' j : DyadicRat) * dyadicHalf ^ M) • y j =
        ∑ j, ((b' j : DyadicRat) * dyadicHalf ^ M) • y j
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, hdiff_ab, mul_smul],
        ← Finset.smul_sum, hd_y, smul_zero]
    have hpre_eq := congrArg (fun g : G₂ ↦ (e.symm g : Fin p → DyadicRat)) heq_AB
    dsimp [y] at hpre_eq
    rw [dyadicGroupoidEquiv_sum_div_two_pow e.symm M Finset.univ (fun j ↦ e (x j)) a' hsum_a',
      dyadicGroupoidEquiv_sum_div_two_pow e.symm M Finset.univ (fun j ↦ e (x j)) b' hsum_b']
      at hpre_eq
    simp only [show ∀ j, (e.symm (e (x j)) : Fin p → DyadicRat) = (x j : Fin p → DyadicRat) from
      fun j ↦ congrArg Subtype.val (e.left_inv_apply (x j))] at hpre_eq
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, hdiff_ab, mul_smul],
      ← Finset.smul_sum] at hpre_eq
    have hhalf_ne : dyadicHalf ≠ 0 := fun h ↦ by
      have := two_mul_dyadicHalf; rw [h, mul_zero] at this; exact one_ne_zero this.symm
    have hsum_dx : ∑ j : Fin (k + 1), (d j : DyadicRat) • (x j : Fin p → DyadicRat) = 0 :=
      (smul_eq_zero.mp hpre_eq).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero M hhalf_ne))
    have hreal_rel : ∑ j : Fin (k + 1), (d j : ℝ) • dyadicToRealVec p (x j).1 = 0 := by
      ext i; simpa [Finset.sum_apply, Pi.smul_apply, dyadicToRealVec_apply] using
        congrArg dyadicToReal (congrFun hsum_dx i)
    have hreal_sum0 : ∑ j : Fin (k + 1), (d j : ℝ) = 0 := by exact_mod_cast hd_sum
    have hreal_ind : AffineIndependent ℝ (fun j : Fin (k + 1) ↦ dyadicToRealVec p (x j).1) := by
      simpa [Function.comp_def, hx_eq] using hs_ind.comp_embedding e_fin.toEmbedding
    have hzero := (affineIndependent_iff_of_fintype ℝ _).mp hreal_ind
      (fun j ↦ (d j : ℝ)) hreal_sum0 (by
        simp only [Finset.weightedVSub_apply, vsub_eq_sub, smul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_smul, hreal_sum0, zero_smul, sub_zero]
        exact hreal_rel) j₁
    exact hj₁_ne (by exact_mod_cast hzero)
  have hle_fr := Submodule.finrank_mono (vectorSpan_mono ℝ (show
      Set.range (fun j : Fin (k + 1) ↦ dyadicToRealVec q (y j)) ⊆
        dyadicToRealVec q '' (G₂ : Set _) by rintro _ ⟨j, rfl⟩; exact ⟨y j, (e (x j)).2, rfl⟩))
  rw [hy_ind.finrank_vectorSpan (Fintype.card_fin (k + 1)), ← dyadicDim_def] at hle_fr
  exact hle_fr

/-- Any two isomorphic `DyadicGroupoid`s in $\mathbb{D}^p$ and $\mathbb{D}^q$ have the same
dyadic dimension. -/
theorem DyadicGroupoidEquiv.dyadicDim_eq {p q : ℕ}
    {G₁ : DyadicGroupoid (Fin p → DyadicRat)} {G₂ : DyadicGroupoid (Fin q → DyadicRat)}
    (e : DyadicGroupoidEquiv G₁ G₂) :
    dyadicDim (G₁ : Set (Fin p → DyadicRat)) = dyadicDim (G₂ : Set (Fin q → DyadicRat)) :=
  le_antisymm (dyadicDim_le_of_equiv e) (dyadicDim_le_of_equiv e.symm)

/-- A nonempty subgroupoid $(D, \circ)$ of $(\mathbb{D}^n, \circ)$ is finitely generated if and
only if it is isomorphic (as a dyadic groupoid) to a semipolytope in $\mathbb{D}^d$ (with
$d = \mathrm{dim}(D)$). -/
theorem isFinitelyGenerated_iff_equiv_semipolytope {n : ℕ} (D : DyadicGroupoid (Fin n → DyadicRat))
    (hDne : (D : Set (Fin n → DyadicRat)).Nonempty) :
    (∃ X : Finset (Fin n → DyadicRat),
      (dyadicClosure (X : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) = D) ↔
    ∃ (d : ℕ) (S : Set (Fin d → DyadicRat)) (hS : IsDyadicSemipolytope S),
      d = dyadicDim (D : Set (Fin n → DyadicRat)) ∧
      Nonempty (DyadicGroupoidEquiv D hS.toDyadicGroupoid) := by
  constructor
  · rintro ⟨X, hX⟩
    have hXne : X.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.coe_empty] at hX
      obtain ⟨x, hx⟩ := hDne; rw [← hX] at hx
      exact (dyadicClosure_le (G := (⊥ : DyadicGroupoid _))).mpr (Set.empty_subset _) hx
    obtain ⟨d, S, hSsemi, hdim, ⟨e0⟩⟩ :=
      exists_semipolytope_equiv_of_finset_dyadicClosure X hXne
    have hD_eq : dyadicClosure (X : Set (Fin n → DyadicRat)) = D := SetLike.coe_injective hX
    exact ⟨d, S, hSsemi, hdim.trans (by rw [hX]), ⟨hD_eq ▸ e0⟩⟩
  · rintro ⟨d, S, hS, _, ⟨e⟩⟩
    obtain ⟨X, hX⟩ := hS.finite_generating
    obtain ⟨T, _, hT⟩ := e.symm.exists_finset_dyadicClosure_of_equiv hX
    exact ⟨T, hT⟩

/-- Non-vacuity witness for `isFinitelyGenerated_iff_equiv_semipolytope` on
`stdDyadicSimplex 2`. -/
theorem nonvacuity_isFinitelyGenerated_iff_equiv_semipolytope :
    (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat)).Nonempty ∧
      dyadicDim (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat)) = 2 ∧
      (∃ X : Finset (Fin 2 → DyadicRat),
        (dyadicClosure (X : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) =
          (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat))) ∧
      (∃ (d : ℕ) (S : Set (Fin d → DyadicRat)) (hS : IsDyadicSemipolytope S),
        d = dyadicDim (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat)) ∧
        Nonempty (DyadicGroupoidEquiv (stdDyadicSimplex 2) hS.toDyadicGroupoid)) := by
  have hne : (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat)).Nonempty :=
    ⟨0, subset_dyadicClosure _ ⟨0, rfl⟩⟩
  have hdim : dyadicDim (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat)) = 2 := by
    rw [stdDyadicSimplex_def, dyadicDim_dyadicClosure, dyadicDim_def, ← Set.range_comp]
    exact ((affineIndependent_dyadicToRealVec_iff _).mpr
      (affineIndependent_stdDyadicSimplexVerts 2)).finrank_vectorSpan (Fintype.card_fin 3)
  have hfg : ∃ X : Finset (Fin 2 → DyadicRat),
      (dyadicClosure (X : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) =
        (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat)) :=
    ⟨Finset.univ.image (stdDyadicSimplexVerts 2), by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← stdDyadicSimplex_def]⟩
  exact ⟨hne, hdim, hfg,
    (isFinitelyGenerated_iff_equiv_semipolytope (stdDyadicSimplex 2) hne).mp hfg⟩

/-- The empty subgroupoid `⊥` of $(\mathbb{D}^n, \circ)$ is finitely generated (by `∅`),
whereas no semipolytope is empty. -/
theorem bot_not_equiv_semipolytope (n : ℕ) :
    (∃ X : Finset (Fin n → DyadicRat),
      (dyadicClosure (X : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) =
        ((⊥ : DyadicGroupoid (Fin n → DyadicRat)) : Set (Fin n → DyadicRat))) ∧
    ∀ (d : ℕ) (S : Set (Fin d → DyadicRat)) (hS : IsDyadicSemipolytope S),
      IsEmpty (DyadicGroupoidEquiv (⊥ : DyadicGroupoid (Fin n → DyadicRat))
        hS.toDyadicGroupoid) :=
  ⟨⟨∅, Set.Subset.antisymm (dyadicClosure_le.mpr (by simp)) (by simp)⟩,
    fun _ _ hS ↦ ⟨fun e ↦ let ⟨s₀, hs₀⟩ := hS.nonempty; (e.symm ⟨s₀, hs₀⟩).2⟩⟩

/-! ### Non-finitely-generated geometric dyadic convex set (`E:cex`) -/

/-- The dyadic unit disc $\{(x, y) \in \mathbb{D}^2 \mid x^2 + y^2 \le 1\}$. -/
def dyadicUnitDisc : DyadicGroupoid (Fin 2 → DyadicRat) where
  carrier := {p : Fin 2 → DyadicRat | p 0 ^ 2 + p 1 ^ 2 ≤ 1}
  mid_mem' {a b} ha hb := by
    have hq : ((dyadicMid a b 0 ^ 2 + dyadicMid a b 1 ^ 2 : DyadicRat) : ℚ) ≤ 1 := by
      simp only [dyadicMid_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Subring.coe_add,
        Subring.coe_pow, Subring.coe_mul, coe_dyadicHalf]
      nlinarith [show ((a 0 : ℚ) ^ 2 + (a 1 : ℚ) ^ 2) ≤ 1 by exact_mod_cast ha,
        show ((b 0 : ℚ) ^ 2 + (b 1 : ℚ) ^ 2) ≤ 1 by exact_mod_cast hb,
        sq_nonneg ((a 0 : ℚ) - (b 0 : ℚ)), sq_nonneg ((a 1 : ℚ) - (b 1 : ℚ))]
    exact_mod_cast hq

@[simp, grind =]
theorem mem_dyadicUnitDisc {p : Fin 2 → DyadicRat} :
    p ∈ dyadicUnitDisc ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 := Iff.rfl

private lemma convex_realUnitDisc : Convex ℝ {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  intro x hx y hy a b ha hb hab
  change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 ≤ 1
  have hid : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 +
      a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) =
      a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) := by
    rw [show b = 1 - a by linarith]; ring
  linarith [mul_le_of_le_one_right ha (hx : x 0 ^ 2 + x 1 ^ 2 ≤ 1),
    mul_le_of_le_one_right hb (hy : y 0 ^ 2 + y 1 ^ 2 ≤ 1),
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x 0 - y 0)) (sq_nonneg (x 1 - y 1)))]

/-- The dyadic unit disc is a geometric dyadic convex set. -/
theorem isGeometricDyadic_dyadicUnitDisc :
    IsGeometricDyadic (dyadicUnitDisc : Set (Fin 2 → DyadicRat)) := by
  refine isGeometricDyadic_iff_exists_convex.mpr
    ⟨{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1}, convex_realUnitDisc, ?_⟩
  ext p; change p 0 ^ 2 + p 1 ^ 2 ≤ 1 ↔ dyadicToRealVec 2 p 0 ^ 2 + dyadicToRealVec 2 p 1 ^ 2 ≤ 1
  rw [← dyadicToReal_le_iff]; simp only [map_add, map_pow, map_one, dyadicToRealVec_apply]

private lemma int_sq_add_sq_ne_pow_two : ∀ (r : ℕ) (a b : ℤ),
    a ≠ 0 → b ≠ 0 → a ^ 2 + b ^ 2 ≠ 2 ^ (2 * r) := by
  intro r
  have hsq_mod : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := fun z ↦ by
    rcases Int.emod_two_eq_zero_or_one z with h | h
    · left; rw [show z = 2 * (z / 2) by omega, show (2 * (z / 2)) ^ 2 = 4 * (z / 2) ^ 2 by ring]
      omega
    · right; rw [show z = 2 * (z / 2) + 1 by omega]; ring_nf; omega
  have heven : ∀ z : ℤ, z ^ 2 % 4 = 0 → z % 2 = 0 := fun z hz ↦ by
    rcases Int.emod_two_eq_zero_or_one z with h | h
    · exact h
    · rw [show z = 2 * (z / 2) + 1 by omega] at hz; ring_nf at hz; omega
  induction r with
  | zero =>
    intro a b ha hb heq
    have ha1 : 1 ≤ a ^ 2 := by rcases (show a ≤ -1 ∨ 1 ≤ a by omega) with h | h <;> nlinarith
    have hb1 : 1 ≤ b ^ 2 := by rcases (show b ≤ -1 ∨ 1 ≤ b by omega) with h | h <;> nlinarith
    simp only [mul_zero, pow_zero] at heq; omega
  | succ r ih =>
    intro a b ha hb heq
    have hpow4 : (2 ^ (2 * (r + 1)) : ℤ) % 4 = 0 := by
      rw [show 2 * (r + 1) = 2 + 2 * r by omega, pow_add]; omega
    have hsum4 : (a ^ 2 + b ^ 2) % 4 = 0 := by rw [heq, hpow4]
    have ha_ev : a % 2 = 0 := heven a <| by
      rcases hsq_mod a with h | h <;> rcases hsq_mod b with h' | h' <;> omega
    have hb_ev : b % 2 = 0 := heven b <| by
      rcases hsq_mod a with h | h <;> rcases hsq_mod b with h' | h' <;> omega
    obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
    refine ih a' b' (by omega) (by omega) ?_
    have : 4 * (a' ^ 2 + b' ^ 2) = 4 * 2 ^ (2 * r) := by
      rw [show 4 * (2 : ℤ) ^ (2 * r) = 2 ^ (2 * (r + 1)) by
        rw [show 2 * (r + 1) = 2 + 2 * r by omega, pow_add]; norm_num, ← heq]; ring
    linarith

private lemma dyadic_circle_no_nonzero_pair {u v : DyadicRat} (hu : u ≠ 0) (hv : v ≠ 0) :
    u ^ 2 + v ^ 2 ≠ 1 := by
  intro hsum
  obtain ⟨a₁, r₁, ha₁⟩ := exists_int_div_two_pow u
  obtain ⟨b₁, r₂, hb₁⟩ := exists_int_div_two_pow v
  let r := max r₁ r₂; let a : ℤ := a₁ * 2 ^ (r - r₁); let b : ℤ := b₁ * 2 ^ (r - r₂)
  have hrep : ∀ (x : DyadicRat) (c : ℤ) (s : ℕ), s ≤ r → (x : ℚ) = c / (2 : ℚ) ^ s →
      (x : ℚ) = (c * 2 ^ (r - s) : ℤ) / (2 : ℚ) ^ r := fun x c s hs hcs ↦ by
    have hpow : (2 : ℚ) ^ r = (2 : ℚ) ^ (r - s) * (2 : ℚ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    rw [hcs, hpow, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_comm ((c : ℚ)) _,
      mul_div_mul_left _ _ (pow_ne_zero (r - s) (by norm_num))]
  have huQ : (u : ℚ) = (a : ℚ) / (2 : ℚ) ^ r := hrep u a₁ r₁ (le_max_left _ _) ha₁
  have hvQ : (v : ℚ) = (b : ℚ) / (2 : ℚ) ^ r := hrep v b₁ r₂ (le_max_right _ _) hb₁
  have ha0 : a ≠ 0 := fun h ↦ hu (Subtype.ext (by simp [huQ, h]))
  have hb0 : b ≠ 0 := fun h ↦ hv (Subtype.ext (by simp [hvQ, h]))
  have hsumQ : (u : ℚ) ^ 2 + (v : ℚ) ^ 2 = 1 := by exact_mod_cast hsum
  rw [huQ, hvQ] at hsumQ
  have hQ : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 = (2 : ℚ) ^ (2 * r) := by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (by positivity))] at hsumQ
    rw [hsumQ, ← pow_mul, mul_comm r 2]
  exact int_sq_add_sq_ne_pow_two r a b ha0 hb0 (by exact_mod_cast hQ)

/-- The only points of `dyadicUnitDisc` on the unit circle $x^2 + y^2 = 1$ are
$(1,0), (-1,0), (0,1), (0,-1)$. -/
theorem dyadicUnitDisc_circle_points {v : Fin 2 → DyadicRat} (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    v = ![1, 0] ∨ v = ![-1, 0] ∨ v = ![0, 1] ∨ v = ![0, -1] := by
  by_cases hv0 : v 0 = 0
  · rcases sq_eq_one_iff.mp (by simpa [hv0] using hv : v 1 ^ 2 = 1) with h1 | h1 <;>
      [(right; right; left); (right; right; right)] <;> (ext i; fin_cases i <;> simp [hv0, h1])
  · by_cases hv1 : v 1 = 0
    · rcases sq_eq_one_iff.mp (by simpa [hv1] using hv : v 0 ^ 2 = 1) with h0 | h0 <;>
        [left; (right; left)] <;> (ext i; fin_cases i <;> simp [hv1, h0])
    · exact absurd hv (dyadic_circle_no_nonzero_pair hv0 hv1)

/-- The dyadic unit disc `dyadicUnitDisc` is not finitely generated as a dyadic groupoid. -/
theorem not_finitelyGenerated_dyadicUnitDisc :
    ∀ X : Finset (Fin 2 → DyadicRat),
      (dyadicClosure (X : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) ≠
        (dyadicUnitDisc : Set (Fin 2 → DyadicRat)) := by
  intro X hX
  have hX_ne : X.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.coe_empty] at hX
    have h0 : (0 : Fin 2 → DyadicRat) ∈
        (dyadicClosure (∅ : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) := by
      rw [hX]; simp [mem_dyadicUnitDisc]
    exact (dyadicClosure_le (G := (⊥ : DyadicGroupoid _))).mpr (Set.empty_subset _) h0
  have hX_sub : (X : Set (Fin 2 → DyadicRat)) ⊆ (dyadicUnitDisc : Set (Fin 2 → DyadicRat)) :=
    hX ▸ subset_dyadicClosure _
  let f : (Fin 2 → DyadicRat) → ℝ := fun p ↦ dyadicToReal (p 0) + dyadicToReal (p 1)
  have hlt_sqrt2 : ∀ p ∈ X, f p < Real.sqrt 2 := fun p hpX ↦ by
    by_cases heq1 : p 0 ^ 2 + p 1 ^ 2 = 1
    · rcases dyadicUnitDisc_circle_points heq1 with rfl | rfl | rfl | rfl <;>
        (dsimp [f]; simp; linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)])
    · have hlt1R : dyadicToReal (p 0) ^ 2 + dyadicToReal (p 1) ^ 2 < 1 := by
        rw [← map_pow, ← map_pow, ← map_add, ← map_one (f := dyadicToReal), dyadicToReal_lt_iff]
        exact lt_of_le_of_ne (hX_sub hpX) heq1
      exact Real.lt_sqrt_of_sq_lt <| by
        change (dyadicToReal (p 0) + dyadicToReal (p 1)) ^ 2 < 2
        nlinarith [sq_nonneg (dyadicToReal (p 0) - dyadicToReal (p 1))]
  let M : ℝ := X.sup' hX_ne f
  have hM_lt : M < Real.sqrt 2 := by
    obtain ⟨p₀, hp₀, heq⟩ := X.exists_mem_eq_sup' hX_ne f
    change X.sup' hX_ne f < _; rw [heq]; exact hlt_sqrt2 p₀ hp₀
  obtain ⟨r, hr1, hr2⟩ := exists_dyadicRat_between (max_lt (Real.sqrt_pos.mpr (by norm_num)) hM_lt)
  let q : Fin 2 → DyadicRat := ![dyadicHalf * r, dyadicHalf * r]
  have hr_pos : 0 < dyadicToReal r := lt_of_le_of_lt (le_max_left 0 M) hr1
  have hq_sq : q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
    rw [← dyadicToReal_le_iff, map_add, map_pow, map_pow, map_one]
    have hsq_r : dyadicToReal r ^ 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, dyadicToReal_dyadicHalf]
    linarith
  have hq_not_cl : q ∉ (dyadicClosure (X : Set (Fin 2 → DyadicRat)) :
      Set (Fin 2 → DyadicRat)) := fun hq_cl ↦ by
    have hq_rc : dyadicToRealVec 2 q ∈ realConvHull (X : Set (Fin 2 → DyadicRat)) := by
      rw [← realConvHull_dyadicClosure]; exact subset_convexHull ℝ _ ⟨q, hq_cl, rfl⟩
    have hmem_half : dyadicToRealVec 2 q ∈ {x : Fin 2 → ℝ | x 0 + x 1 ≤ M} :=
      convexHull_min (by rintro _ ⟨p, hpX, rfl⟩; exact X.le_sup' f hpX)
        (fun x hx y hy a b ha hb hab ↦ by
          change a * x 0 + b * y 0 + (a * x 1 + b * y 1) ≤ M
          nlinarith [mul_nonneg ha (sub_nonneg.mpr (hx : x 0 + x 1 ≤ M)),
            mul_nonneg hb (sub_nonneg.mpr (hy : y 0 + y 1 ≤ M))]) hq_rc
    have hqr : dyadicToReal (q 0) + dyadicToReal (q 1) = dyadicToReal r := by simp [q]; ring
    linarith [le_max_right 0 M, show dyadicToReal (q 0) + dyadicToReal (q 1) ≤ M from hmem_half]
  exact hq_not_cl (hX.symm ▸ hq_sq)

/-- The extreme points of `realConvHull dyadicUnitDisc` are the four axial circle points
$(\pm 1, 0), (0, \pm 1)$. -/
theorem dyadicUnitDisc_extremePoints :
    (realConvHull (dyadicUnitDisc : Set (Fin 2 → DyadicRat))).extremePoints ℝ =
      dyadicToRealVec 2 '' {![1, 0], ![-1, 0], ![0, 1], ![0, -1]} := by
  have hrc_le : ∀ y ∈ realConvHull (dyadicUnitDisc : Set (Fin 2 → DyadicRat)),
      y 0 ^ 2 + y 1 ^ 2 ≤ 1 := fun y hy ↦ convexHull_min (by
    rintro _ ⟨p, hp, rfl⟩; change dyadicToReal (p 0) ^ 2 + dyadicToReal (p 1) ^ 2 ≤ 1
    rw [← map_pow, ← map_pow, ← map_add, ← map_one (f := dyadicToReal), dyadicToReal_le_iff]
    exact hp) convex_realUnitDisc hy
  ext x; constructor
  · intro hx
    obtain ⟨p, hpU, rfl⟩ := extremePoints_convexHull_subset hx
    by_cases hp1 : p 0 ^ 2 + p 1 ^ 2 = 1
    · refine ⟨p, ?_, rfl⟩
      rcases dyadicUnitDisc_circle_points hp1 with rfl | rfl | rfl | rfl <;> simp
    · have hlt : dyadicToReal (p 0) ^ 2 + dyadicToReal (p 1) ^ 2 < 1 := by
        rw [← map_pow, ← map_pow, ← map_add, ← map_one (f := dyadicToReal), dyadicToReal_lt_iff]
        exact lt_of_le_of_ne hpU hp1
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_dyadicRat_between (show (0 : ℝ) < min 1
        ((1 - (dyadicToReal (p 0) ^ 2 + dyadicToReal (p 1) ^ 2)) /
          (2 * |dyadicToReal (p 0)| + 1)) by have := sub_pos.mpr hlt; positivity)
      have hδ1 : dyadicToReal δ ≤ 1 := (hδ_lt.trans_le (min_le_left _ _)).le
      have hδ_r : (2 * |dyadicToReal (p 0)| + 1) * dyadicToReal δ <
          1 - (dyadicToReal (p 0) ^ 2 + dyadicToReal (p 1) ^ 2) := by
        rw [mul_comm, ← lt_div_iff₀ (by positivity)]; exact hδ_lt.trans_le (min_le_right _ _)
      have hmem_pm : ∀ d : DyadicRat, (d = δ ∨ d = -δ) →
          ![p 0 + d, p 1] ∈ (dyadicUnitDisc : Set (Fin 2 → DyadicRat)) := fun d hd ↦ by
        rw [SetLike.mem_coe, mem_dyadicUnitDisc, ← dyadicToReal_le_iff, map_add, map_pow,
          map_pow, map_one]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add]
        have hd_abs : |dyadicToReal d| = dyadicToReal δ := by
          rcases hd with rfl | rfl <;> [skip; rw [map_neg, abs_neg]] <;> exact abs_of_pos hδ_pos
        have hc : dyadicToReal (p 0) * dyadicToReal d ≤ |dyadicToReal (p 0)| * dyadicToReal δ :=
          by rw [← hd_abs, ← abs_mul]; exact le_abs_self _
        have hsq : dyadicToReal d ^ 2 ≤ dyadicToReal δ := by rw [← sq_abs, hd_abs]; nlinarith
        linarith [show (dyadicToReal (p 0) + dyadicToReal d) ^ 2 = dyadicToReal (p 0) ^ 2 +
          2 * (dyadicToReal (p 0) * dyadicToReal d) + dyadicToReal d ^ 2 by ring]
      have hseg : dyadicToRealVec 2 p ∈ openSegment ℝ (dyadicToRealVec 2 ![p 0 + δ, p 1])
          (dyadicToRealVec 2 ![p 0 + (-δ), p 1]) := by
        rw [mem_openSegment_iff_div]; refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
        ext i; fin_cases i <;> (simp [dyadicToRealVec_apply]; ring)
      have hp_eq := dyadicToRealVec_injective 2 ((mem_extremePoints.mp hx).2
        _ (subset_convexHull ℝ _ ⟨_, hmem_pm δ (Or.inl rfl), rfl⟩)
        _ (subset_convexHull ℝ _ ⟨_, hmem_pm (-δ) (Or.inr rfl), rfl⟩) hseg).1
      have h0 := congrArg dyadicToReal (congrFun hp_eq 0)
      simp only [Matrix.cons_val_zero, map_add] at h0; linarith
  · rintro ⟨v, hv, rfl⟩; rw [mem_extremePoints]
    refine ⟨subset_convexHull ℝ _ ⟨v, by
      rcases hv with rfl | rfl | rfl | rfl <;> simp [mem_dyadicUnitDisc], rfl⟩,
      fun y₁ hy₁ y₂ hy₂ hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hcomb⟩ := mem_openSegment_iff_div.mp hseg
    let c₁ := a / (a + b); let c₂ := b / (a + b)
    have hc₁ : 0 < c₁ := div_pos ha (add_pos ha hb)
    have hc₂ : 0 < c₂ := div_pos hb (add_pos ha hb)
    have hc12 : c₁ + c₂ = 1 := by dsimp [c₁, c₂]; rw [← add_div, div_self (add_pos ha hb).ne']
    have hv_sq : dyadicToReal (v 0) ^ 2 + dyadicToReal (v 1) ^ 2 = 1 := by
      rcases hv with rfl | rfl | rfl | rfl <;> simp
    have hx0 : dyadicToReal (v 0) = c₁ * y₁ 0 + c₂ * y₂ 0 := by
      simpa [c₁, c₂, dyadicToRealVec_apply] using (congrFun hcomb 0).symm
    have hx1 : dyadicToReal (v 1) = c₁ * y₁ 1 + c₂ * y₂ 1 := by
      simpa [c₁, c₂, dyadicToRealVec_apply] using (congrFun hcomb 1).symm
    have hsq : (y₁ 0 - y₂ 0) ^ 2 + (y₁ 1 - y₂ 1) ^ 2 ≤ 0 := by
      have hid : c₁ * c₂ * ((y₁ 0 - y₂ 0) ^ 2 + (y₁ 1 - y₂ 1) ^ 2) =
          c₁ * (y₁ 0 ^ 2 + y₁ 1 ^ 2) + c₂ * (y₂ 0 ^ 2 + y₂ 1 ^ 2) -
          ((c₁ * y₁ 0 + c₂ * y₂ 0) ^ 2 + (c₁ * y₁ 1 + c₂ * y₂ 1) ^ 2) := by
        rw [show c₂ = 1 - c₁ by linarith]; ring
      rw [← hx0, ← hx1, hv_sq] at hid
      nlinarith [mul_pos hc₁ hc₂, hc₁, hc₂, hrc_le y₁ hy₁, hrc_le y₂ hy₂, hc12]
    have hy_eq : y₁ = y₂ := by
      ext i; fin_cases i <;>
        (dsimp; nlinarith [sq_nonneg (y₁ 0 - y₂ 0), sq_nonneg (y₁ 1 - y₂ 1), hsq])
    have hy₁_x : y₁ = dyadicToRealVec 2 v := by
      ext i; fin_cases i
      · change y₁ 0 = dyadicToReal (v 0); rw [hx0, ← congrFun hy_eq 0, ← add_mul, hc12, one_mul]
      · change y₁ 1 = dyadicToReal (v 1); rw [hx1, ← congrFun hy_eq 1, ← add_mul, hc12, one_mul]
    exact ⟨hy₁_x, hy_eq.symm.trans hy₁_x⟩

/-- The four axial unit-circle points generate the dyadic square
$\{(x, y) \in \mathbb{D}^2 \mid |x| + |y| \le 1\}$. -/
theorem dyadicClosure_dyadicUnitDisc_verts_eq_square :
    (dyadicClosure ({![1, 0], ![-1, 0], ![0, 1], ![0, -1]} : Set (Fin 2 → DyadicRat)) :
      Set (Fin 2 → DyadicRat)) = {p : Fin 2 → DyadicRat | |p 0| + |p 1| ≤ 1} := by
  let V : Set (Fin 2 → DyadicRat) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
  have hhalf0 : (0 : DyadicRat) ≤ dyadicHalf := by
    rw [← dyadicToReal_le_iff, map_zero, dyadicToReal_dyadicHalf]; norm_num
  apply Set.Subset.antisymm
  · intro x hx
    refine dyadicClosure_induction (S := V) (p := fun p : Fin 2 → DyadicRat ↦ |p 0| + |p 1| ≤ 1)
      (fun p hp ↦ by dsimp [V] at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp)
      (fun a b ha hb ↦ ?_) hx
    have hm : ∀ i : Fin 2, |dyadicMid a b i| ≤ dyadicHalf * (|a i| + |b i|) := fun i ↦ by
      rw [dyadicMid_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul, abs_of_nonneg hhalf0]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hhalf0
    calc |dyadicMid a b 0| + |dyadicMid a b 1|
        ≤ dyadicHalf * (|a 0| + |b 0|) + dyadicHalf * (|a 1| + |b 1|) := add_le_add (hm 0) (hm 1)
      _ = dyadicHalf * (|a 0| + |a 1|) + dyadicHalf * (|b 0| + |b 1|) := by ring
      _ ≤ dyadicHalf * 1 + dyadicHalf * 1 := by gcongr
      _ = 1 := by rw [mul_one, dyadicHalf_add_dyadicHalf]
  · intro p hp
    have hsplit : ∀ d : DyadicRat, max d 0 - max (-d) 0 = d ∧ max d 0 + max (-d) 0 = |d| :=
      fun d ↦ by rcases le_total 0 d with hd | hd <;> simp [abs_of_nonneg, abs_of_nonpos, hd]
    let s : DyadicRat := 1 - (|p 0| + |p 1|); have hs0 : 0 ≤ s := sub_nonneg.mpr hp
    let w : Fin 4 → DyadicRat :=
      ![max (p 0) 0 + dyadicHalf * s, max (-p 0) 0 + dyadicHalf * s, max (p 1) 0, max (-p 1) 0]
    let z : Fin 4 → Fin 2 → DyadicRat := ![ ![1, 0], ![-1, 0], ![0, 1], ![0, -1] ]
    have hw0 : ∀ i ∈ Finset.univ, 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> first | exact le_max_right _ _ |
        exact add_nonneg (le_max_right _ _) (mul_nonneg hhalf0 hs0)
    have hw1 : ∑ i : Fin 4, w i = 1 := by
      rw [Fin.sum_univ_four]; dsimp [w, s]
      linear_combination (hsplit (p 0)).2 + (hsplit (p 1)).2 + s * dyadicHalf_add_dyadicHalf
    have hz : ∀ i ∈ Finset.univ, z i ∈ dyadicClosure V := fun i _ ↦ by
      fin_cases i <;> exact subset_dyadicClosure V (by simp [V, z])
    have hsum : ∑ i : Fin 4, w i • z i = p := by
      have h01 : ∀ k : Fin 2, (∑ i : Fin 4, w i • z i) k =
          if k = 0 then w 0 - w 1 else w 2 - w 3 := fun k ↦ by
        fin_cases k <;> simp [Fin.sum_univ_four, z] <;> ring
      funext k; fin_cases k
      · change (∑ i : Fin 4, w i • z i) 0 = p 0
        rw [h01 0]; dsimp [w]; rw [add_sub_add_right_eq_sub, (hsplit (p 0)).1]
      · change (∑ i : Fin 4, w i • z i) 1 = p 1
        rw [h01 1]; dsimp [w]; exact (hsplit (p 1)).1
    exact hsum ▸ (dyadicClosure V).sum_mem hw0 hw1 hz

/-- The dyadic square generated by $\{(\pm 1, 0), (0, \pm 1)\}$ is strictly contained in
`dyadicUnitDisc`. -/
theorem dyadicClosure_dyadicUnitDisc_verts_ssubset :
    (dyadicClosure ({![1, 0], ![-1, 0], ![0, 1], ![0, -1]} : Set (Fin 2 → DyadicRat)) :
      Set (Fin 2 → DyadicRat)) ⊂ (dyadicUnitDisc : Set (Fin 2 → DyadicRat)) := by
  refine ⟨dyadicClosure_le.mpr (fun v hv ↦ by
    rcases hv with rfl | rfl | rfl | rfl <;> simp [mem_dyadicUnitDisc]), fun hsup ↦ ?_⟩
  let q : Fin 2 → DyadicRat := ![dyadicHalf + dyadicHalf ^ 2, dyadicHalf]
  have hqU : q ∈ (dyadicUnitDisc : Set (Fin 2 → DyadicRat)) := by
    rw [SetLike.mem_coe, mem_dyadicUnitDisc, ← dyadicToReal_le_iff, map_add, map_pow, map_pow,
      map_one]; simp [q]; norm_num
  have hq_cl := hsup hqU; rw [dyadicClosure_dyadicUnitDisc_verts_eq_square] at hq_cl
  have hq_sum : dyadicToReal (q 0 + q 1) ≤ 1 := by
    rw [← map_one (f := dyadicToReal), dyadicToReal_le_iff]
    exact (add_le_add (le_abs_self (q 0)) (le_abs_self (q 1))).trans hq_cl
  simp [q] at hq_sum; norm_num at hq_sum

end Papers.arxiv_2403_17028
