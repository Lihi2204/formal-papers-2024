module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "The Dyn–Farkhi conjecture and
   the convex hull of a sumset in two dimensions", arXiv:2407.07033,
   https://arxiv.org/abs/2407.07033, DOI: https://doi.org/10.1090/proc/17313. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_2407_07033.Defs

import PaperLib.Geometry.Polygon.OrientedArea
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Planar Sumset Convex Hull Decomposition (Section 3)

This module formalizes the geometric decomposition of the convex hull of a Minkowski sumset of
two full-dimensional compact sets in $\mathbb{R}^2$ from Mark Meyer's paper
*"The Dyn–Farkhi conjecture and the convex hull of a sumset in two dimensions"*
(`arXiv:2407.07033`):

- The boundary-sumset decomposition
  $\mathrm{conv}(A + B) = \mathrm{conv}(A) \cup (\partial \mathrm{conv}(A) + \mathrm{conv}(B))$
  for compact $A$ and arbitrary $B$ with $0 \in B$ (`convexHull_add_eq_union_frontier_add`).
- The planar supporting-line boundary segment lemma: any point of
  $\partial \mathrm{conv}(A) \setminus A$ for a compact full-dimensional planar set $A$ lies on a
  nondegenerate closed segment between two distinct points of $A$
  (`exists_segment_mem_frontier_diff`).
- The opposite-halfspace minimum-distance estimate for compact planar sets
  (`exists_min_dist_opposite_halfspaces`) and its reusable segment-bridge lemma
  (`exists_segment_bridge_add`).
- The planar sumset convex-hull parallelogram lemma (`sumset_convexhull_two_dimension`).

## Main declarations

- `Papers.arxiv_2407_07033.convexHull_add_eq_union_frontier_add`
- `Papers.arxiv_2407_07033.exists_segment_mem_frontier_diff`
- `Papers.arxiv_2407_07033.exists_min_dist_opposite_halfspaces`
- `Papers.arxiv_2407_07033.exists_segment_bridge_add`
- `Papers.arxiv_2407_07033.sumset_convexhull_two_dimension`

## Source correspondence

- Section 3 (`main.tex:403–405`, Eq. `\label{convex_sumset_bdry_included}`):
  `convexHull_add_eq_union_frontier_add`.
- Section 3 (`main.tex:414`): `exists_segment_mem_frontier_diff`.
- Section 3 (`main.tex:415–427`, Claim 3.1): `exists_min_dist_opposite_halfspaces`.
- Section 3 (`main.tex:414–432`): `exists_segment_bridge_add`.
- Section 3 (`main.tex:393–399`, Lemma 3.6 `\label{sumset_convexhull_two_dimension}`):
  `sumset_convexhull_two_dimension`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_07033

open Filter Metric Set
open scoped Pointwise RealInnerProductSpace

/-! ### Boundary Decomposition of Sumset Convex Hulls -/

/-- If `A` is a compact subset of a finite-dimensional real normed space and `0 ∈ B`, then
`convexHull ℝ (A + B) = convexHull ℝ A ∪ (frontier (convexHull ℝ A) + convexHull ℝ B)`. -/
theorem convexHull_add_eq_union_frontier_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A B : Set E} (hA : IsCompact A) (hB0 : (0 : E) ∈ B) :
    convexHull ℝ (A + B) = convexHull ℝ A ∪ (frontier (convexHull ℝ A) + convexHull ℝ B) := by
  have hK_closed : IsClosed (convexHull ℝ A) := (hA.convexHull (𝕜 := ℝ)).isClosed
  have hB_conv : Convex ℝ (convexHull ℝ B) := convex_convexHull ℝ B
  have h0_convB : (0 : E) ∈ convexHull ℝ B := subset_convexHull ℝ B hB0
  rw [convexHull_add]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨a, ha, b, hb, rfl⟩
    by_cases hx : a + b ∈ convexHull ℝ A
    · exact Or.inl hx
    · refine Or.inr ?_
      let γ : ℝ → E := fun t ↦ a + t • b
      have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      let S : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' convexHull ℝ A
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ, ha]⟩
      have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
      have hS_closed : IsClosed S := isClosed_Icc.inter (hK_closed.preimage hγ_cont)
      let t₀ : ℝ := sSup S
      have ht₀ : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀.1.2 fun h1 ↦ by
        have hmem : γ t₀ ∈ convexHull ℝ A := ht₀.2
        dsimp only [γ] at hmem
        rw [h1, one_smul] at hmem
        exact hx hmem
      have hz_fr : γ t₀ ∈ frontier (convexHull ℝ A) := by
        rw [hK_closed.frontier_eq]
        refine ⟨ht₀.2, fun hint ↦ ?_⟩
        have hnhds : γ ⁻¹' interior (convexHull ℝ A) ∈ nhds t₀ :=
          hγ_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        let t' : ℝ := min 1 (t₀ + ε / 2)
        have ht'_gt : t₀ < t' := lt_min ht₀_lt (lt_add_of_pos_right t₀ (half_pos hε))
        have ht'_Icc : t' ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.1.trans ht'_gt.le, min_le_left _ _⟩
        have ht'_dist : dist t' t₀ < ε := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
          have : t' ≤ t₀ + ε / 2 := min_le_right _ _
          linarith
        have ht'_mem : t' ∈ S := ⟨ht'_Icc, interior_subset (s := convexHull ℝ A) (hball ht'_dist)⟩
        exact absurd (le_csSup hS_bdd ht'_mem) (not_le_of_gt ht'_gt)
      have h1sub : 1 - t₀ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht₀.1.2, sub_le_self 1 ht₀.1.1⟩
      have hb' : (1 - t₀) • b ∈ convexHull ℝ B := hB_conv.smul_mem_of_zero_mem h0_convB hb h1sub
      refine ⟨γ t₀, hz_fr, (1 - t₀) • b, hb', ?_⟩
      dsimp [γ]
      rw [add_assoc, ← add_smul, add_sub_cancel, one_smul]
  · rintro x (hx | ⟨z, hz, b, hb, rfl⟩)
    · exact ⟨x, hx, 0, h0_convB, add_zero x⟩
    · exact ⟨z, (frontier_subset_iff_isClosed.mpr hK_closed) hz, b, hb, rfl⟩

/-! ### Supporting-Line Segment Lemma in the Plane -/

private lemma nonempty_interior_convexHull_of_affineDim_two
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hdim : Convex.affineDim A = 2) :
    (interior (convexHull ℝ A)).Nonempty := by
  classical
  rw [Convex.affineDim_def] at hdim
  have hAne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, vectorSpan_empty] at hdim
    simp at hdim
  have hvec : vectorSpan ℝ A = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hdim, finrank_euclideanSpace_fin])
  have haff : affineSpan ℝ A = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) hAne).mpr hvec
  obtain ⟨t, htA, _, htind, htcard⟩ :=
    exists_affineIndependent_of_finiteDimensional ℝ (EuclideanSpace ℝ (Fin 2)) A
  have haff_ne : affineSpan ℝ A ≠ ⊥ := by
    rw [haff]
    exact top_ne_bot
  have hfinDim : (affineSpan ℝ A).finDim = (2 : ℕ) := by
    rw [AffineSubspace.finDim_eq_finrank haff_ne, haff, AffineSubspace.direction_top,
      finrank_top, finrank_euclideanSpace_fin]
  rw [hfinDim] at htcard
  change t.ncard = 3 at htcard
  have htfin : t.Finite := Set.finite_of_ncard_pos (by omega)
  have : Fintype t := htfin.fintype
  have htcard' : Fintype.card t = 3 := by
    rw [← Set.Finite.card_toFinset htfin, ← Set.ncard_eq_toFinset_card t htfin, htcard]
  let e : Fin 3 ≃ t := (Fintype.equivFinOfCardEq htcard').symm
  have hpind : AffineIndependent ℝ (fun i : Fin 3 ↦ (e i : EuclideanSpace ℝ (Fin 2))) :=
    htind.comp_embedding e.toEmbedding
  let tri : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun i ↦ (e i : EuclideanSpace ℝ (Fin 2)), hpind⟩
  obtain ⟨x, hx⟩ := tri.nonempty_interior_convexHull
  have hrange : Set.range tri.points ⊆ A := by
    rintro _ ⟨i, rfl⟩
    exact htA (e i).2
  exact ⟨x, interior_mono (convexHull_mono hrange) hx⟩

private lemma exists_line_dir_of_strongDual_ne_zero
    {l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))} (hl : l ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ l v = 0 ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), l w = 0 → ∃ t : ℝ, t • v = w := by
  let fl : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := l.toLinearMap
  have hfl : fl ≠ 0 := fun h ↦
    hl (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h x)
  have hker_dim : Module.finrank ℝ (LinearMap.ker fl) = 1 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hfl
    rw [finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨v₀, hv₀_ne, hv₀_span⟩ := finrank_eq_one_iff'.mp hker_dim
  refine ⟨v₀, fun h ↦ hv₀_ne (Subtype.ext h), v₀.2, fun w hw ↦ ?_⟩
  obtain ⟨t, ht⟩ := hv₀_span ⟨w, hw⟩
  exact ⟨t, congrArg Subtype.val ht⟩

/-- If `A` is a compact full-dimensional subset of `ℝ²` and `a ∈ frontier (convexHull ℝ A) \ A`,
then `a` lies on the closed segment between two distinct points of `A`. -/
theorem exists_segment_mem_frontier_diff {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompact A) (hdim : Convex.affineDim A = 2)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ frontier (convexHull ℝ A) \ A) :
    ∃ γ₁ ∈ A, ∃ γ₂ ∈ A, γ₁ ≠ γ₂ ∧ a ∈ segment ℝ γ₁ γ₂ := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ A
  have hK_comp : IsCompact K := hA.convexHull (𝕜 := ℝ)
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hK_conv : Convex ℝ K := convex_convexHull ℝ A
  have hK_int_ne : (interior K).Nonempty := nonempty_interior_convexHull_of_affineDim_two hdim
  have ha_fr : a ∈ K \ interior K := by
    have h1 := ha.1
    rwa [hK_closed.frontier_eq] at h1
  have haK : a ∈ K := ha_fr.1
  have ha_not_int : a ∉ interior K := ha_fr.2
  obtain ⟨l, hl⟩ := geometric_hahn_banach_open_point hK_conv.interior isOpen_interior ha_not_int
  have hl_ne : l ≠ 0 := by
    rintro rfl
    obtain ⟨y₀, hy₀⟩ := hK_int_ne
    exact lt_irrefl (0 : ℝ) (hl y₀ hy₀)
  have hl_le : ∀ y ∈ K, l y ≤ l a := by
    have hclos : closure (interior K) = K := by
      rw [hK_conv.closure_interior_eq_closure_of_nonempty_interior hK_int_ne,
        hK_closed.closure_eq]
    have hsub : interior K ⊆ {y | l y ≤ l a} := fun y hy ↦ (hl y hy).le
    have hcl : IsClosed {y | l y ≤ l a} := isClosed_le l.continuous continuous_const
    intro y hy
    rw [← hclos] at hy
    exact closure_minimal hsub hcl hy
  let F : Set (EuclideanSpace ℝ (Fin 2)) := l.toExposed K
  have hF_exp : IsExposed ℝ K F := ContinuousLinearMap.toExposed.isExposed
  have hF_ext : IsExtreme ℝ K F := hF_exp.isExtreme
  have hF_comp : IsCompact F := hF_exp.isCompact hK_comp
  have hF_conv : Convex ℝ F := hF_exp.convex hK_conv
  have hF_mem_iff : ∀ x, x ∈ F ↔ x ∈ K ∧ l x = l a := by
    intro x
    constructor
    · intro hx
      exact ⟨hx.1, le_antisymm (hl_le x hx.1) (hx.2 a haK)⟩
    · rintro ⟨hxK, hxeq⟩
      exact ⟨hxK, fun y hy ↦ hxeq.symm ▸ hl_le y hy⟩
  have haF : a ∈ F := (hF_mem_iff a).mpr ⟨haK, rfl⟩
  obtain ⟨v, hv_ne, hlv, hker⟩ := exists_line_dir_of_strongDual_ne_zero hl_ne
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ a + t • v
  have hφ_cont : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
  have hφ_inj : Function.Injective φ := by
    intro s t hst
    have h0 : (s - t) • v = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (add_left_cancel hst)
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv_ne)
  let T : Set ℝ := φ ⁻¹' F
  have hF_eq_img : F = φ '' T := by
    ext y
    constructor
    · intro hy
      have hy_ker : l (y - a) = 0 := by
        rw [map_sub, ((hF_mem_iff y).mp hy).2, sub_self]
      obtain ⟨t, ht⟩ := hker (y - a) hy_ker
      refine ⟨t, ?_, ?_⟩
      · simpa [T, φ, ht] using hy
      · dsimp [φ]
        rw [ht, add_sub_cancel]
    · rintro ⟨t, ht, rfl⟩
      exact ht
  have hT_ne : T.Nonempty := ⟨0, by simpa [T, φ] using haF⟩
  have hT_closed : IsClosed T := hF_comp.isClosed.preimage hφ_cont
  have hT_conv : Convex ℝ T := by
    intro s hs t ht c d hc hd hcd
    have hmem : c • φ s + d • φ t ∈ F := hF_conv hs ht hc hd hcd
    have heq : c • φ s + d • φ t = φ (c * s + d * t) := by
      dsimp [φ]
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hcd, one_smul, smul_smul, smul_smul,
        ← add_smul]
    change φ (c • s + d • t) ∈ F
    simpa [smul_eq_mul, ← heq] using hmem
  obtain ⟨R, hR⟩ := hF_comp.isBounded.subset_closedBall a
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hT_bdd_abs : ∀ t ∈ T, |t| ≤ R / ‖v‖ := by
    intro t ht
    have hdist : dist (φ t) a ≤ R := Metric.mem_closedBall.mp (hR ht)
    rw [dist_eq_norm] at hdist
    have hnorm : ‖φ t - a‖ = |t| * ‖v‖ := by
      dsimp [φ]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [hnorm] at hdist
    exact (le_div_iff₀ hv_norm_pos).mpr hdist
  have hT_bddBelow : BddBelow T := ⟨-(R / ‖v‖), fun t ht ↦ neg_le_of_abs_le (hT_bdd_abs t ht)⟩
  have hT_bddAbove : BddAbove T := ⟨R / ‖v‖, fun t ht ↦ (le_abs_self t).trans (hT_bdd_abs t ht)⟩
  let t₁ : ℝ := sInf T
  let t₂ : ℝ := sSup T
  have ht₁ : t₁ ∈ T := hT_closed.csInf_mem hT_ne hT_bddBelow
  have ht₂ : t₂ ∈ T := hT_closed.csSup_mem hT_ne hT_bddAbove
  have ht₁_le0 : t₁ ≤ 0 := csInf_le hT_bddBelow (by simpa [T, φ] using haF)
  have h0_let₂ : 0 ≤ t₂ := le_csSup hT_bddAbove (by simpa [T, φ] using haF)
  have hT_eq_Icc : T = Icc t₁ t₂ := by
    refine Set.Subset.antisymm (fun t ht ↦ ⟨csInf_le hT_bddBelow ht, le_csSup hT_bddAbove ht⟩) ?_
    exact IsConnected.Icc_subset ⟨hT_ne, Real.convex_iff_isPreconnected.mp hT_conv⟩ ht₁ ht₂
  let γ₁ : EuclideanSpace ℝ (Fin 2) := φ t₁
  let γ₂ : EuclideanSpace ℝ (Fin 2) := φ t₂
  have hγ₁_ext : γ₁ ∈ F.extremePoints ℝ := by
    refine mem_extremePoints.mpr ⟨ht₁, fun x₁ hx₁ x₂ hx₂ hopen ↦ ?_⟩
    rw [hF_eq_img] at hx₁ hx₂
    rcases hx₁ with ⟨s₁, hs₁, rfl⟩
    rcases hx₂ with ⟨s₂, hs₂, rfl⟩
    rcases hopen with ⟨α, β, hα, hβ, hαβ, hseg⟩
    have hcomb : (α * s₁ + β * s₂) • v = t₁ • v := by
      have h1 : α • φ s₁ + β • φ s₂ = a + (α * s₁ + β * s₂) • v := by
        dsimp [φ]
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hαβ, one_smul, smul_smul, smul_smul,
          ← add_smul]
      rw [h1] at hseg
      exact add_left_cancel hseg
    have ht_eq : α * s₁ + β * s₂ = t₁ := by
      have h0 : (α * s₁ + β * s₂ - t₁) • v = 0 := by rw [sub_smul, hcomb, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv_ne)
    have hs₁_ge : t₁ ≤ s₁ := (hT_eq_Icc ▸ hs₁).1
    have hs₂_ge : t₁ ≤ s₂ := (hT_eq_Icc ▸ hs₂).1
    have hsum0 : α * (s₁ - t₁) + β * (s₂ - t₁) = 0 := by
      calc α * (s₁ - t₁) + β * (s₂ - t₁)
          = (α * s₁ + β * s₂) - (α + β) * t₁ := by ring
        _ = t₁ - 1 * t₁ := by rw [ht_eq, hαβ]
        _ = 0 := by ring
    have ha0 : α * (s₁ - t₁) = 0 := by
      nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hs₁_ge),
        mul_nonneg hβ.le (sub_nonneg.mpr hs₂_ge)]
    have hb0 : β * (s₂ - t₁) = 0 := by linarith
    have hs₁_eq : s₁ = t₁ := by
      rcases mul_eq_zero.mp ha0 with h | h
      · exact absurd h hα.ne'
      · exact sub_eq_zero.mp h
    have hs₂_eq : s₂ = t₁ := by
      rcases mul_eq_zero.mp hb0 with h | h
      · exact absurd h hβ.ne'
      · exact sub_eq_zero.mp h
    exact ⟨by simp [γ₁, hs₁_eq], by simp [γ₁, hs₂_eq]⟩
  have hγ₂_ext : γ₂ ∈ F.extremePoints ℝ := by
    refine mem_extremePoints.mpr ⟨ht₂, fun x₁ hx₁ x₂ hx₂ hopen ↦ ?_⟩
    rw [hF_eq_img] at hx₁ hx₂
    rcases hx₁ with ⟨s₁, hs₁, rfl⟩
    rcases hx₂ with ⟨s₂, hs₂, rfl⟩
    rcases hopen with ⟨α, β, hα, hβ, hαβ, hseg⟩
    have hcomb : (α * s₁ + β * s₂) • v = t₂ • v := by
      have h1 : α • φ s₁ + β • φ s₂ = a + (α * s₁ + β * s₂) • v := by
        dsimp [φ]
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hαβ, one_smul, smul_smul, smul_smul,
          ← add_smul]
      rw [h1] at hseg
      exact add_left_cancel hseg
    have ht_eq : α * s₁ + β * s₂ = t₂ := by
      have h0 : (α * s₁ + β * s₂ - t₂) • v = 0 := by rw [sub_smul, hcomb, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv_ne)
    have hs₁_le : s₁ ≤ t₂ := (hT_eq_Icc ▸ hs₁).2
    have hs₂_le : s₂ ≤ t₂ := (hT_eq_Icc ▸ hs₂).2
    have hsum0 : α * (t₂ - s₁) + β * (t₂ - s₂) = 0 := by
      calc α * (t₂ - s₁) + β * (t₂ - s₂)
          = (α + β) * t₂ - (α * s₁ + β * s₂) := by ring
        _ = 1 * t₂ - t₂ := by rw [hαβ, ht_eq]
        _ = 0 := by ring
    have ha0 : α * (t₂ - s₁) = 0 := by
      nlinarith [mul_nonneg hα.le (sub_nonneg.mpr hs₁_le),
        mul_nonneg hβ.le (sub_nonneg.mpr hs₂_le)]
    have hb0 : β * (t₂ - s₂) = 0 := by linarith
    have hs₁_eq : s₁ = t₂ := by
      rcases mul_eq_zero.mp ha0 with h | h
      · exact absurd h hα.ne'
      · exact (sub_eq_zero.mp h).symm
    have hs₂_eq : s₂ = t₂ := by
      rcases mul_eq_zero.mp hb0 with h | h
      · exact absurd h hβ.ne'
      · exact (sub_eq_zero.mp h).symm
    exact ⟨by simp [γ₂, hs₁_eq], by simp [γ₂, hs₂_eq]⟩
  have hγ₁_A : γ₁ ∈ A :=
    extremePoints_convexHull_subset (hF_ext.extremePoints_subset_extremePoints hγ₁_ext)
  have hγ₂_A : γ₂ ∈ A :=
    extremePoints_convexHull_subset (hF_ext.extremePoints_subset_extremePoints hγ₂_ext)
  have hγ_ne : γ₁ ≠ γ₂ := by
    intro h
    have ht12 : t₁ = t₂ := hφ_inj h
    have ht0 : t₁ = 0 := le_antisymm ht₁_le0 (ht12 ▸ h0_let₂)
    have hγa : γ₁ = a := by simp [γ₁, φ, ht0]
    exact ha.2 (hγa ▸ hγ₁_A)
  have ht_lt : t₁ < t₂ := lt_of_le_of_ne (ht₁_le0.trans h0_let₂) fun h ↦ hγ_ne (congrArg φ h)
  have hden : 0 < t₂ - t₁ := sub_pos.mpr ht_lt
  refine ⟨γ₁, hγ₁_A, γ₂, hγ₂_A, hγ_ne, ?_⟩
  refine ⟨t₂ / (t₂ - t₁), (-t₁) / (t₂ - t₁), div_nonneg h0_let₂ hden.le,
    div_nonneg (neg_nonneg.mpr ht₁_le0) hden.le, ?_, ?_⟩
  · field_simp
    ring
  · have hcoef : t₂ / (t₂ - t₁) * t₁ + (-t₁) / (t₂ - t₁) * t₂ = 0 := by
      field_simp
      ring
    have hsum1 : t₂ / (t₂ - t₁) + (-t₁) / (t₂ - t₁) = 1 := by
      field_simp
      ring
    dsimp [γ₁, γ₂, φ]
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hsum1, one_smul, smul_smul, smul_smul,
      ← add_smul, hcoef, zero_smul, add_zero]

/-! ### Opposite-Halfspace Minimum Distance and Segment Bridge -/

/-- For a compact set `S` in `ℝ²`, a vector `n`, and a point `b ∈ convexHull ℝ S` with
`inner ℝ n (b - p₀) = 0`, the intersections of `S` with the two closed halfspaces
`{s ∈ S | 0 ≤ inner ℝ n (s - p₀)}` and `{s ∈ S | inner ℝ n (s - p₀) ≤ 0}` admit a pair `(s₁, s₂)`
minimizing `dist`, and this minimum satisfies `dist s₁ s₂ ≤ 2 * hullHausdorffDist S`. -/
theorem exists_min_dist_opposite_halfspaces {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) (n p₀ : EuclideanSpace ℝ (Fin 2))
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ convexHull ℝ S) (hnb : inner ℝ n (b - p₀) = 0) :
    ∃ s₁ ∈ {s ∈ S | 0 ≤ inner ℝ n (s - p₀)},
      ∃ s₂ ∈ {s ∈ S | inner ℝ n (s - p₀) ≤ 0},
        (∀ s₁' ∈ {s ∈ S | 0 ≤ inner ℝ n (s - p₀)},
          ∀ s₂' ∈ {s ∈ S | inner ℝ n (s - p₀) ≤ 0}, dist s₁ s₂ ≤ dist s₁' s₂') ∧
          dist s₁ s₂ ≤ 2 * hullHausdorffDist S := by
  let Rpos : Set (EuclideanSpace ℝ (Fin 2)) := {s ∈ S | 0 ≤ inner ℝ n (s - p₀)}
  let Rneg : Set (EuclideanSpace ℝ (Fin 2)) := {s ∈ S | inner ℝ n (s - p₀) ≤ 0}
  have hinner_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ n (y - p₀)) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have hRpos_ne : Rpos.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hS_lt : S ⊆ {y : EuclideanSpace ℝ (Fin 2) | inner ℝ n (y - p₀) < 0} := by
      intro s hs
      by_contra hge
      exact absurd (Set.mem_empty_iff_false s |>.mp (hemp ▸ ⟨hs, not_lt.mp hge⟩)) id
    have hconv_lt : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | inner ℝ n (y - p₀) < 0} := by
      intro x hx y hy a b ha hb hab
      have hlin : inner ℝ n ((a • x + b • y) - p₀) =
          a * inner ℝ n (x - p₀) + b * inner ℝ n (y - p₀) := by
        have hsub : (a • x + b • y) - p₀ = a • (x - p₀) + b • (y - p₀) := by
          calc (a • x + b • y) - p₀
              = (a • x + b • y) - (a + b) • p₀ := by rw [hab, one_smul]
            _ = a • (x - p₀) + b • (y - p₀) := by
              rw [add_smul, smul_sub, smul_sub]; abel
        rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [Set.mem_ofPred_eq, hlin]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]
        exact hy
      · have h1 : a * inner ℝ n (x - p₀) < 0 := mul_neg_of_pos_of_neg ha_pos hx
        have h2 : b * inner ℝ n (y - p₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy)
        linarith
    have hb_lt : inner ℝ n (b - p₀) < 0 := convexHull_min hS_lt hconv_lt hb
    linarith
  have hRneg_ne : Rneg.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hS_gt : S ⊆ {y : EuclideanSpace ℝ (Fin 2) | 0 < inner ℝ n (y - p₀)} := by
      intro s hs
      by_contra hle
      exact absurd (Set.mem_empty_iff_false s |>.mp (hemp ▸ ⟨hs, not_lt.mp hle⟩)) id
    have hconv_gt : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | 0 < inner ℝ n (y - p₀)} := by
      intro x hx y hy a b ha hb hab
      have hlin : inner ℝ n ((a • x + b • y) - p₀) =
          a * inner ℝ n (x - p₀) + b * inner ℝ n (y - p₀) := by
        have hsub : (a • x + b • y) - p₀ = a • (x - p₀) + b • (y - p₀) := by
          calc (a • x + b • y) - p₀
              = (a • x + b • y) - (a + b) • p₀ := by rw [hab, one_smul]
            _ = a • (x - p₀) + b • (y - p₀) := by
              rw [add_smul, smul_sub, smul_sub]; abel
        rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [Set.mem_ofPred_eq, hlin]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]
        exact hy
      · have h1 : 0 < a * inner ℝ n (x - p₀) := mul_pos ha_pos hx
        have h2 : 0 ≤ b * inner ℝ n (y - p₀) := mul_nonneg hb (le_of_lt hy)
        linarith
    have hb_gt : 0 < inner ℝ n (b - p₀) := convexHull_min hS_gt hconv_gt hb
    linarith
  have hRpos_comp : IsCompact Rpos :=
    hS.inter_right (isClosed_le continuous_const hinner_cont)
  have hRneg_comp : IsCompact Rneg :=
    hS.inter_right (isClosed_le hinner_cont continuous_const)
  have hprod_comp : IsCompact (Rpos ×ˢ Rneg) := hRpos_comp.prod hRneg_comp
  have hprod_ne : (Rpos ×ˢ Rneg).Nonempty := hRpos_ne.prod hRneg_ne
  obtain ⟨⟨s₁, s₂⟩, hs_mem, hs_min⟩ :=
    hprod_comp.exists_isMinOn hprod_ne continuous_dist.continuousOn
  have hs₁_pos : s₁ ∈ Rpos := hs_mem.1
  have hs₂_neg : s₂ ∈ Rneg := hs_mem.2
  have hmin : ∀ s₁' ∈ Rpos, ∀ s₂' ∈ Rneg, dist s₁ s₂ ≤ dist s₁' s₂' := by
    intro s₁' hs₁' s₂' hs₂'
    have h := hs_min (Set.mk_mem_prod hs₁' hs₂')
    exact h
  refine ⟨s₁, hs₁_pos, s₂, hs₂_neg, hmin, ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  let sstar : EuclideanSpace ℝ (Fin 2) := midpoint ℝ s₁ s₂
  have hsstar_conv : sstar ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).midpoint_mem
      (subset_convexHull ℝ S hs₁_pos.1) (subset_convexHull ℝ S hs₂_neg.1)
  have hinf_le : Metric.infDist sstar S ≤ hullHausdorffDist S :=
    infDist_le_hullHausdorffDist hS.isBounded hsstar_conv
  obtain ⟨s₃, hs₃S, hdist_eq⟩ :=
    hS.exists_infDist_eq_dist ⟨s₁, hs₁_pos.1⟩ sstar
  have hs₃_lt : dist sstar s₃ < dist s₁ s₂ / 2 := by
    rw [← hdist_eq]
    linarith
  have hd_left : dist sstar s₁ = dist s₁ s₂ / 2 := by
    dsimp [sstar]
    rw [dist_midpoint_left, dist_comm, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  have hd_right : dist sstar s₂ = dist s₁ s₂ / 2 := by
    dsimp [sstar]
    rw [dist_midpoint_right, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  rcases le_total 0 (inner ℝ n (s₃ - p₀)) with h3 | h3
  · have hle : dist s₁ s₂ ≤ dist s₃ s₂ := hmin s₃ ⟨hs₃S, h3⟩ s₂ hs₂_neg
    have htri : dist s₃ s₂ ≤ dist sstar s₃ + dist sstar s₂ := by
      rw [dist_comm sstar s₃]
      exact dist_triangle s₃ sstar s₂
    linarith
  · have hle : dist s₁ s₂ ≤ dist s₁ s₃ := hmin s₁ hs₁_pos s₃ ⟨hs₃S, h3⟩
    have htri : dist s₁ s₃ ≤ dist sstar s₁ + dist sstar s₃ := by
      rw [dist_comm sstar s₁]
      exact dist_triangle s₁ sstar s₃
    linarith

/-- Reusable segment-bridge lemma in `ℝ²`: if `S` is compact, `u₁ ≠ u₂`,
`x ∈ segment ℝ u₁ u₂ + convexHull ℝ S`, and `x` lies in neither `(u₁ + ·) '' convexHull ℝ S` nor
`(u₂ + ·) '' convexHull ℝ S`, then there exist `s₁, s₂ ∈ S` with
`dist s₁ s₂ ≤ 2 * hullHausdorffDist S` and `x ∈ segment ℝ u₁ u₂ + segment ℝ s₁ s₂`. -/
theorem exists_segment_bridge_add {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S)
    {u₁ u₂ x : EuclideanSpace ℝ (Fin 2)} (hu : u₁ ≠ u₂)
    (hx : x ∈ segment ℝ u₁ u₂ + convexHull ℝ S)
    (hx₁ : x ∉ (u₁ + ·) '' convexHull ℝ S)
    (hx₂ : x ∉ (u₂ + ·) '' convexHull ℝ S) :
    ∃ s₁ ∈ S, ∃ s₂ ∈ S, dist s₁ s₂ ≤ 2 * hullHausdorffDist S ∧
      x ∈ segment ℝ u₁ u₂ + segment ℝ s₁ s₂ := by
  rcases hx with ⟨a, ha, b, hb, haxb⟩
  rw [segment_eq_image_lineMap] at ha
  rcases ha with ⟨lam, hlam, rfl⟩
  let u : EuclideanSpace ℝ (Fin 2) := u₂ - u₁
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hu.symm
  let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u 1, u 0]
  have hn_u : inner ℝ n u = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [n]
    ring
  have hker_n : ∀ w : EuclideanSpace ℝ (Fin 2), inner ℝ n w = 0 → ∃ t : ℝ, w = t • u := by
    intro w hw
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hw
    simp only [Fin.isValue, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial, mul_neg,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, n] at hw
    have hw_rel : u 0 * w 1 = u 1 * w 0 := by linarith
    have hcomp : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hu_ne
      ext i
      fin_cases i <;> simp [h.1, h.2]
    rcases hcomp with hu0 | hu1
    · refine ⟨w 0 / u 0, ?_⟩
      ext i
      fin_cases i
      · change w 0 = (w 0 / u 0) * u 0
        rw [div_mul_cancel₀ _ hu0]
      · change w 1 = (w 0 / u 0) * u 1
        field_simp
        linarith
    · refine ⟨w 1 / u 1, ?_⟩
      ext i
      fin_cases i
      · change w 0 = (w 1 / u 1) * u 0
        field_simp
        linarith
      · change w 1 = (w 1 / u 1) * u 1
        rw [div_mul_cancel₀ _ hu1]
  let p₀ : EuclideanSpace ℝ (Fin 2) := x - u₁
  have ha_eq : AffineMap.lineMap u₁ u₂ lam = u₁ + lam • u := by
    rw [AffineMap.lineMap_apply_module']
    dsimp [u]
    exact add_comm _ u₁
  have hbp₀ : b - p₀ = (-lam) • u := by
    dsimp [p₀]
    rw [← haxb, ha_eq]
    module
  have hnb : inner ℝ n (b - p₀) = 0 := by
    rw [hbp₀, real_inner_smul_right, hn_u, mul_zero]
  obtain ⟨s₁, hs₁, s₂, hs₂, _, hdist⟩ := exists_min_dist_opposite_halfspaces hS n p₀ hb hnb
  let d₁ : ℝ := inner ℝ n (s₁ - p₀)
  let d₂ : ℝ := -inner ℝ n (s₂ - p₀)
  have hd₁ : 0 ≤ d₁ := hs₁.2
  have hd₂ : 0 ≤ d₂ := neg_nonneg.mpr hs₂.2
  have hy_exists : ∃ y ∈ segment ℝ s₁ s₂, inner ℝ n (y - p₀) = 0 := by
    by_cases hsum : d₁ + d₂ = 0
    · have hd₁0 : d₁ = 0 := by linarith
      exact ⟨s₁, left_mem_segment ℝ s₁ s₂, hd₁0⟩
    · have hsum_pos : 0 < d₁ + d₂ := lt_of_le_of_ne (add_nonneg hd₁ hd₂) (Ne.symm hsum)
      let θ : ℝ := d₁ / (d₁ + d₂)
      have hθ0 : 0 ≤ θ := div_nonneg hd₁ hsum_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
      let y : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap s₁ s₂ θ
      have hy_seg : y ∈ segment ℝ s₁ s₂ := by
        rw [segment_eq_image_lineMap]
        exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hy_sub : y - p₀ = (1 - θ) • (s₁ - p₀) + θ • (s₂ - p₀) := by
        dsimp [y]
        rw [AffineMap.lineMap_apply_module']
        module
      have hy_inner : inner ℝ n (y - p₀) = 0 := by
        rw [hy_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have h1θ : 1 - θ = d₂ / (d₁ + d₂) := by
          dsimp [θ]
          field_simp
          ring
        have hd1' : inner ℝ n (s₁ - p₀) = d₁ := rfl
        have hd2' : inner ℝ n (s₂ - p₀) = -d₂ := by dsimp [d₂]; ring
        rw [hd1', hd2', h1θ]
        dsimp [θ]
        field_simp
        ring
      exact ⟨y, hy_seg, hy_inner⟩
  obtain ⟨y, hy_seg, hy_inner⟩ := hy_exists
  have hy_conv : y ∈ convexHull ℝ S := segment_subset_convexHull hs₁.1 hs₂.1 hy_seg
  obtain ⟨t, ht⟩ := hker_n (y - p₀) hy_inner
  have hline_conv : ∀ α ∈ Icc (0 : ℝ) 1,
      p₀ + ((1 - α) * t + α * (-lam)) • u ∈ convexHull ℝ S := by
    intro α hα
    have hmem : AffineMap.lineMap y b α ∈ convexHull ℝ S :=
      (convex_convexHull ℝ S).lineMap_mem hy_conv hb hα
    have heq : AffineMap.lineMap y b α = p₀ + ((1 - α) * t + α * (-lam)) • u := by
      have hy' : y = p₀ + t • u := by rw [← ht]; abel
      have hb' : b = p₀ + (-lam) • u := by rw [← hbp₀]; abel
      rw [AffineMap.lineMap_apply_module', hy', hb']
      module
    rwa [← heq]
  have ht_lt0 : t < 0 := by
    by_contra hge
    rw [not_lt] at hge
    have hp₀_conv : p₀ ∈ convexHull ℝ S := by
      by_cases htl : t + lam = 0
      · have ht0 : t = 0 := by linarith [hlam.1]
        have hcoef : (1 - (0 : ℝ)) * t + 0 * (-lam) = 0 := by simp [ht0]
        have hpt := hline_conv 0 ⟨le_rfl, zero_le_one⟩
        rwa [hcoef, zero_smul, add_zero] at hpt
      · have hpos : 0 < t + lam := lt_of_le_of_ne (add_nonneg hge hlam.1) (Ne.symm htl)
        let α : ℝ := t / (t + lam)
        have hα : α ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hge hpos.le, (div_le_one hpos).mpr (by linarith [hlam.1])⟩
        have hcoef : (1 - α) * t + α * (-lam) = 0 := by
          dsimp [α]
          field_simp
          ring
        have hpt := hline_conv α hα
        rwa [hcoef, zero_smul, add_zero] at hpt
    exact hx₁ ⟨p₀, hp₀_conv, add_sub_cancel u₁ x⟩
  have hneg1_lt : -1 < t := by
    by_contra hle
    rw [not_lt] at hle
    have hpu₂_conv : x - u₂ ∈ convexHull ℝ S := by
      have hpu₂_eq : x - u₂ = p₀ + (-1 : ℝ) • u := by
        dsimp [p₀, u]
        module
      rw [hpu₂_eq]
      by_cases htl : -lam - t = 0
      · have ht_neg1 : t = -1 := by linarith [hlam.2]
        have hcoef : (1 - (0 : ℝ)) * t + 0 * (-lam) = -1 := by linarith
        have hpt := hline_conv 0 ⟨le_rfl, zero_le_one⟩
        rwa [hcoef] at hpt
      · have hpos : 0 < -lam - t := lt_of_le_of_ne (by linarith [hlam.2]) (Ne.symm htl)
        let α : ℝ := (-1 - t) / (-lam - t)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) hpos.le
        have hα1 : α ≤ 1 := (div_le_one hpos).mpr (by linarith [hlam.2])
        have hcoef : (1 - α) * t + α * (-lam) = -1 := by
          dsimp [α]
          field_simp
          ring
        have hpt := hline_conv α ⟨hα0, hα1⟩
        rwa [hcoef] at hpt
    exact hx₂ ⟨x - u₂, hpu₂_conv, add_sub_cancel u₂ x⟩
  refine ⟨s₁, hs₁.1, s₂, hs₂.1, hdist, ?_⟩
  have hneg_t_Icc : -t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨AffineMap.lineMap u₁ u₂ (-t), ?_, y, hy_seg, ?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨-t, hneg_t_Icc, rfl⟩
  · have hy' : y = (x - u₁) + t • (u₂ - u₁) := by
      rw [← ht]
      dsimp [p₀, u]
      abel
    rw [AffineMap.lineMap_apply_module', hy']
    module

/-! ### Planar Sumset Convex Hull Characterization -/

/-- For compact sets `A, B ⊆ ℝ²` with `0 ∈ B` and `Convex.affineDim A = 2`, any point
`x ∈ (convexHull ℝ (A + B) \ (A + convexHull ℝ B)) \ (convexHull ℝ A + B)` belongs to a
parallelogram `segment ℝ a₁ a₂ + segment ℝ b₁ b₂` with `a₁, a₂ ∈ A`, `b₁, b₂ ∈ B`,
`dist a₁ a₂ ≤ 2 * hullHausdorffDist A`, and `dist b₁ b₂ ≤ 2 * hullHausdorffDist B`. -/
theorem sumset_convexhull_two_dimension
    {A B : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompact A) (hB : IsCompact B)
    (hB0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B) (hAdim : Convex.affineDim A = 2)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (convexHull ℝ (A + B) \ (A + convexHull ℝ B)) \ (convexHull ℝ A + B)) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B,
      dist a₁ a₂ ≤ 2 * hullHausdorffDist A ∧ dist b₁ b₂ ≤ 2 * hullHausdorffDist B ∧
        x ∈ segment ℝ a₁ a₂ + segment ℝ b₁ b₂ := by
  have hx_conv : x ∈ convexHull ℝ (A + B) := hx.1.1
  have hx_not_AB : x ∉ A + convexHull ℝ B := hx.1.2
  have hx_not_convAB : x ∉ convexHull ℝ A + B := hx.2
  rw [convexHull_add_eq_union_frontier_add hA hB0] at hx_conv
  have hx_not_convA : x ∉ convexHull ℝ A := by
    intro hxA
    exact hx_not_convAB ⟨x, hxA, 0, hB0, add_zero x⟩
  have hx_fr : x ∈ frontier (convexHull ℝ A) + convexHull ℝ B :=
    hx_conv.resolve_left hx_not_convA
  rcases hx_fr with ⟨a, ha_fr, b, hb_conv, rfl⟩
  have ha_notA : a ∉ A := by
    intro haA
    exact hx_not_AB ⟨a, haA, b, hb_conv, rfl⟩
  obtain ⟨γ₁, hγ₁A, γ₂, hγ₂A, hγ_ne, ha_seg⟩ :=
    exists_segment_mem_frontier_diff hA hAdim ⟨ha_fr, ha_notA⟩
  have hxb_mem : a + b ∈ segment ℝ γ₁ γ₂ + convexHull ℝ B :=
    ⟨a, ha_seg, b, hb_conv, rfl⟩
  have hxb₁ : a + b ∉ (γ₁ + ·) '' convexHull ℝ B := by
    rintro ⟨b', hb', hEq⟩
    exact hx_not_AB ⟨γ₁, hγ₁A, b', hb', hEq⟩
  have hxb₂ : a + b ∉ (γ₂ + ·) '' convexHull ℝ B := by
    rintro ⟨b', hb', hEq⟩
    exact hx_not_AB ⟨γ₂, hγ₂A, b', hb', hEq⟩
  obtain ⟨b₁, hb₁B, b₂, hb₂B, hdistB, hx_segB⟩ :=
    exists_segment_bridge_add hB hγ_ne hxb_mem hxb₁ hxb₂
  have hb₁₂_ne : b₁ ≠ b₂ := by
    rintro rfl
    rw [segment_same] at hx_segB
    rcases hx_segB with ⟨a', ha', b', hb', hEq⟩
    rw [Set.mem_singleton_iff] at hb'
    subst hb'
    exact hx_not_convAB ⟨a', segment_subset_convexHull hγ₁A hγ₂A ha', b', hb₁B, hEq⟩
  have hx_segA_in : a + b ∈ segment ℝ b₁ b₂ + convexHull ℝ A := by
    rcases hx_segB with ⟨a', ha', b', hb', hEq⟩
    dsimp only at hEq
    exact ⟨b', hb', a', segment_subset_convexHull hγ₁A hγ₂A ha',
      by dsimp only; rw [add_comm b' a', hEq]⟩
  have hxa₁ : a + b ∉ (b₁ + ·) '' convexHull ℝ A := by
    rintro ⟨a', ha', hEq⟩
    dsimp only at hEq
    exact hx_not_convAB ⟨a', ha', b₁, hb₁B, by dsimp only; rw [add_comm a' b₁, hEq]⟩
  have hxa₂ : a + b ∉ (b₂ + ·) '' convexHull ℝ A := by
    rintro ⟨a', ha', hEq⟩
    dsimp only at hEq
    exact hx_not_convAB ⟨a', ha', b₂, hb₂B, by dsimp only; rw [add_comm a' b₂, hEq]⟩
  obtain ⟨a₁, ha₁A, a₂, ha₂A, hdistA, hx_segA⟩ :=
    exists_segment_bridge_add hA hb₁₂_ne hx_segA_in hxa₁ hxa₂
  refine ⟨a₁, ha₁A, a₂, ha₂A, b₁, hb₁B, b₂, hb₂B, hdistA, hdistB, ?_⟩
  rw [add_comm (segment ℝ b₁ b₂) (segment ℝ a₁ a₂)] at hx_segA
  exact hx_segA

end Papers.arxiv_2407_07033
