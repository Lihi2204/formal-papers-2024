module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01475.FlippedXRay
public import Papers.arxiv_2412_01475.ParallelSubdivision

/-!
# Cone Convexity, Planar Reflection Symmetry, and Parallel-Side Cone Unions

This module formalizes the first half of Section `\label{sec_cones}` of J. Haddad,
*Planar radial mean bodies are convex* (`arXiv:2412.01475`):

- **Local-to-global convexity for functions (`convexOn_of_locally_convexOn`,
  `convexOn_closure_of_continuousOn`)**: any continuous locally convex real function on a convex
  subset of a real normed space is globally convex, and convexity extends to the closure.
- **Interior-cone convexity (`prop_convexinsomecone`)**: on every open convex region $U$ disjoint
  from all vertex-chord lines $\langle L(q_i - q_j), x \rangle = 0$ of a polygon $K$ with no
  opposite parallel sides, $\|\cdot\|_{R_p K}$ is $C^\infty$ and convex on $U$ (and convex on
  $\overline{U}$).
- **Planar reflection symmetry (`reflAlong`, `negReflAlong`, `radialMeanNorm_negReflAlong`)**:
  orthogonal reflection across the line $\mathbb{R} u_0$ and its negation exchange the two
  half-planes bounded by $\mathbb{R} u_0$ while preserving `radialMeanNorm`, polygonal boundaries,
  and the pairwise non-parallel chord property.
- **Parallel-side cone union (`prop_cone_union_vertex_of_pairwiseNonParallelChords`)**: when $K$
  has pairwise non-parallel chords and $x_0 \ne 0$ is parallel to a side of $K$, $\|\cdot\|_{R_p K}$
  equals the pointwise maximum of two smooth convex functions $f_{Z_1}^{-1/p}$ and
  $f_{Z_2}(S \cdot)^{-1/p}$ on a ball around $x_0$, and is therefore locally convex at $x_0$.

## Main declarations

- `Papers.arxiv_2412_01475.convexOn_of_locally_convexOn`,
  `Papers.arxiv_2412_01475.convexOn_closure_of_continuousOn`.
- `Papers.arxiv_2412_01475.prop_convexinsomecone`.
- `Papers.arxiv_2412_01475.reflAlong`, `Papers.arxiv_2412_01475.negReflAlong`,
  `Papers.arxiv_2412_01475.radialMeanNorm_negReflAlong`,
  `Papers.arxiv_2412_01475.IsPolygonBoundary.image_linearIsometryEquiv`,
  `Papers.arxiv_2412_01475.HasPairwiseNonParallelChords.image_negReflAlong`.
- `Papers.arxiv_2412_01475.prop_cone_union_vertex_of_pairwiseNonParallelChords`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_cones}`, Proposition `\label{prop_convexinsomecone}`:
  `Papers.arxiv_2412_01475.prop_convexinsomecone`.
- Section `\label{sec_cones}`, Proposition `\label{prop_cone_union_vertex}` (under pairwise
  non-parallel chords, as used in the proof of Theorem `\label{thm_main}`):
  `Papers.arxiv_2412_01475.prop_cone_union_vertex_of_pairwiseNonParallelChords`.

## Formalization Notes

In `paper.tex`, the proof of Proposition `\label{prop_cone_union_vertex}` invokes that no other
chord $p_i - p_j$ is parallel to $x_0$, which is not implied by `HasNoOppositeParallelSides` alone
(see the convex pentagon witness in `Papers.arxiv_2412_01475.Main`). Here
`prop_cone_union_vertex_of_pairwiseNonParallelChords` proves the local convexity argument under
`HasPairwiseNonParallelChords` (the exact hypothesis active in Theorem `\label{thm_main}`), and
`Papers.arxiv_2412_01475.Main` deduces the literal statement of Proposition
`\label{prop_cone_union_vertex}` for all convex polygons from Theorem `\label{thm_main}`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

/-! ### Local-to-global convexity for continuous functions -/

section LocalConvexFun

/-- A continuous function on a convex subset of a real normed space that is convex on a small ball
around every point of the set is globally convex on the set. -/
theorem convexOn_of_locally_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} (hf_cont : ContinuousOn f s)
    (hloc : ∀ x ∈ s, ∃ ε > 0, ConvexOn ℝ (ball x ε ∩ s) f) :
    ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq]
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦
    hs hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_cont : Continuous γ := by unfold γ; fun_prop
  let h : ℝ → ℝ := fun t ↦ f (γ t) - ((1 - t) * f x + t * f y)
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    (hf_cont.comp hγ_cont.continuousOn hγ_mem).sub (by fun_prop)
  have hh0 : h 0 = 0 := by simp [h, γ]
  have hh1 : h 1 = 0 := by simp [h, γ]
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  change f (γ b) ≤ (1 - b) * f x + b * f y
  by_contra hlt
  push Not at hlt
  have hhb_pos : 0 < h b := sub_pos.mpr hlt
  obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hh_cont
  set M : ℝ := h t_max
  have hM_pos : 0 < M := lt_of_lt_of_le hhb_pos (ht_max hb_mem)
  set S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | h t = M}
  have hS_ne : S.Nonempty := ⟨t_max, ht_max_mem, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S :=
    hh_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  set t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
    have := ht₀_mem.2; rw [← h0, hh0] at this; linarith
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ by
    have := ht₀_mem.2; rw [h1, hh1] at this; linarith
  obtain ⟨ε, hε_pos, hconv_loc⟩ := hloc (γ t₀) (hγ_mem t₀ ht₀_mem.1)
  set δ : ℝ := min (min t₀ (1 - t₀)) (ε / (2 * (‖y - x‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min ht₀_pos (sub_pos.mpr ht₀_lt1)) (by positivity)
  have hδ_le_t0 : δ ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_1mt0 : δ ≤ 1 - t₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_eps : δ ≤ ε / (2 * (‖y - x‖ + 1)) := min_le_right _ _
  set t₁ : ℝ := t₀ - δ
  set t₂ : ℝ := t₀ + δ
  have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht₂_Icc : t₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hdist_lt : ∀ t : ℝ, |t - t₀| = δ → γ t ∈ ball (γ t₀) ε := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm]
    have hdiff : γ t - γ t₀ = (t - t₀) • (y - x) := by dsimp only [γ]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, ht]
    have hden_pos : 0 < ‖y - x‖ + 1 := by positivity
    calc δ * ‖y - x‖
        ≤ (ε / (2 * (‖y - x‖ + 1))) * (‖y - x‖ + 1) :=
          mul_le_mul hδ_le_eps (by linarith) (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hden_pos.ne']
      _ < ε := half_lt_self hε_pos
  have hγ₁ : γ t₁ ∈ ball (γ t₀) ε ∩ s :=
    ⟨hdist_lt t₁ (by simp [t₁, abs_of_pos hδ_pos]), hγ_mem t₁ ht₁_Icc⟩
  have hγ₂ : γ t₂ ∈ ball (γ t₀) ε ∩ s :=
    ⟨hdist_lt t₂ (by simp [t₂, abs_of_pos hδ_pos]), hγ_mem t₂ ht₂_Icc⟩
  have hmid_γ : (1 / 2 : ℝ) • γ t₁ + (1 / 2 : ℝ) • γ t₂ = γ t₀ := by
    dsimp only [γ, t₁, t₂]; module
  have hf_mid := hconv_loc.2 hγ₁ hγ₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid_γ, smul_eq_mul, smul_eq_mul] at hf_mid
  have hh_mid : h t₀ ≤ (1 / 2 : ℝ) * h t₁ + (1 / 2 : ℝ) * h t₂ := by
    dsimp only [h, t₁, t₂] at hf_mid ⊢; linarith
  have ht₁_lt_M : h t₁ < M := lt_of_le_of_ne (ht_max ht₁_Icc) fun heq ↦ by
    have hle : t₀ ≤ t₁ := csInf_le hS_bdd ⟨ht₁_Icc, heq⟩
    linarith [hδ_pos]
  have ht₂_le_M : h t₂ ≤ M := ht_max ht₂_Icc
  linarith [ht₀_mem.2]

/-- If $f$ is convex on $U$ and continuous on $\overline{U}$, then $f$ is convex on
$\overline{U}$. -/
theorem convexOn_closure_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → ℝ} (hconv : ConvexOn ℝ U f) (hf_cont : ContinuousOn f (closure U)) :
    ConvexOn ℝ (closure U) f := by
  refine ⟨hconv.1.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp hy
  have hw_mem : ∀ n, a • u n + b • v n ∈ U := fun n ↦ hconv.1 (hu_mem n) (hv_mem n) ha hb hab
  have hw_tend : Tendsto (fun n ↦ a • u n + b • v n) atTop (𝓝 (a • x + b • y)) :=
    (hu_tend.const_smul a).add (hv_tend.const_smul b)
  have hcl_mem : a • x + b • y ∈ closure U := hconv.1.closure hx hy ha hb hab
  have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) :=
    (hf_cont x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (.of_forall fun n ↦ subset_closure (hu_mem n)))
  have hfv : Tendsto (fun n ↦ f (v n)) atTop (𝓝 (f y)) :=
    (hf_cont y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tend
        (.of_forall fun n ↦ subset_closure (hv_mem n)))
  have hfw : Tendsto (fun n ↦ f (a • u n + b • v n)) atTop (𝓝 (f (a • x + b • y))) :=
    (hf_cont (a • x + b • y) hcl_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_tend
        (.of_forall fun n ↦ subset_closure (hw_mem n)))
  exact le_of_tendsto_of_tendsto hfw
    ((hfu.const_mul a).add (hfv.const_mul b))
    (.of_forall fun n ↦ by simpa only [smul_eq_mul] using hconv.2 (hu_mem n) (hv_mem n) ha hb hab)

end LocalConvexFun

/-! ### Convexity in open cones avoiding vertex chords (`prop_convexinsomecone`) -/

section PropConvexInSomeCone

/-- **Proposition `prop_convexinsomecone`**: let $K \subseteq \mathbb{R}^2$ be a convex polygon
with boundary vertices $q \colon \mathrm{Fin}\,k \to \mathbb{R}^2$ and no opposite parallel sides,
and let $p \in (-1, 0)$. On any open convex set $U \subseteq \mathbb{R}^2$ disjoint from every
chord line $\{x \mid \langle L(q_i - q_j), x \rangle = 0\}$ ($i \ne j$), the radial mean
functional $\|\cdot\|_{R_p K}$ is $C^\infty$ and convex on $U$, and convex on $\overline{U}$. -/
theorem prop_convexinsomecone {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q)
    (hnop : HasNoOppositeParallelSides K) {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_conv : Convex ℝ U)
    (hU_avoid : ∀ x ∈ U, ∀ i j : Fin k, i ≠ j → ⟪rotLeft (q i - q j), x⟫ ≠ 0) :
    ContDiffOn ℝ ⊤ (radialMeanNorm K p) U ∧
    ConvexOn ℝ U (radialMeanNorm K p) ∧
    ConvexOn ℝ (closure U) (radialMeanNorm K p) := by
  have hk3 : 3 ≤ k := hpoly.three_le
  have hlocal : ∀ x ∈ U, ContDiffAt ℝ ⊤ (radialMeanNorm K p) x ∧
      ∃ ε > 0, ConvexOn ℝ (ball x ε ∩ U) (radialMeanNorm K p) := by
    intro x hxU
    have hx_ne : x ≠ 0 := by
      intro hx0; subst hx0
      exact hU_avoid 0 hxU ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) (inner_zero_right _)
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    set u₀ : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have hgen_dir : ∀ i j : Fin k, i ≠ j → ⟪rotLeft (q i - q j), u₀⟫ ≠ 0 := by
      intro i j hij
      dsimp only [u₀]
      rw [real_inner_smul_right]
      exact mul_ne_zero (inv_ne_zero hnx.ne') (hU_avoid x hxU i j hij)
    obtain ⟨a, m, z, hgenDir⟩ := exists_altGenerators_for_dir hpoly hu₀_norm hgen_dir
    have hgen : IsGeneratedBy (a +ᵥ K) z := ⟨u₀, hgenDir⟩
    have hnop' : HasNoOppositeParallelSides (a +ᵥ K) := hnop.vadd a
    obtain ⟨v₁, v₂, hcone_sub, hopen_sub, hf_pos, hconv_cone⟩ :=
      exists_openCone_convexOn_altFunF_rpow hgen hnop' hp1 hp0
    let W : Set (EuclideanSpace ℝ (Fin 2)) :=
      openCone v₁ v₂ ∩ ⋂ j : Fin m, {y : EuclideanSpace ℝ (Fin 2) | 0 < ⟪z j, rotRight y⟫}
    have hW_open : IsOpen W := (isOpen_openCone v₁ v₂).inter
      (isOpen_iInter_of_finite fun j ↦
        isOpen_lt continuous_const (continuous_const.inner rotRight.continuous))
    have hx_or : ∀ j : Fin m, 0 < ⟪z j, rotRight x⟫ := fun j ↦ by
      have hx_eq : x = ‖x‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hnx.ne']
      rw [hx_eq, map_smul, real_inner_smul_right]
      exact mul_pos hnx (hgenDir.2.2.1 j)
    have hmem_cone_of_or : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 →
        (∀ j : Fin m, 0 < ⟪z j, rotRight y⟫) → y ∈ altCone z := fun y hy hor ↦ by
      refine ⟨hy, fun j ↦ ?_⟩
      rw [← inner_rotRight_left, real_inner_comm]
      exact (hor j).le
    have hx_mem_W : x ∈ W := ⟨hcone_sub (hmem_cone_of_or x hx_ne hx_or),
      mem_iInter.mpr hx_or⟩
    have hW_eq : ∀ y ∈ W, radialMeanNorm K p y = (altFunF (a +ᵥ K) z p y) ^ (-p⁻¹) := by
      intro y hyW
      have hy_ne : y ≠ 0 := (openCone_subset_closedConeOutsideOrigin v₁ v₂ hyW.1).1
      have hy_cone : y ∈ altCone z := hmem_cone_of_or y hy_ne (mem_iInter.mp hyW.2)
      rw [← radialMeanNorm_vadd K a p y]
      exact radialMeanNorm_eq_altFunF hgen hnop' hp1 hp0.ne hy_cone
    have hcd_W : ContDiffOn ℝ ⊤ (fun y ↦ (altFunF (a +ᵥ K) z p y) ^ (-p⁻¹)) (openCone v₁ v₂) :=
      ((contDiffOn_altFunF (a +ᵥ K) z p).mono hopen_sub).rpow_const_of_ne
        fun y hy ↦ (hf_pos y hy).ne'
    have hcd_x : ContDiffAt ℝ ⊤ (radialMeanNorm K p) x := by
      have hcd_f : ContDiffAt ℝ ⊤ (fun y ↦ (altFunF (a +ᵥ K) z p y) ^ (-p⁻¹)) x :=
        hcd_W.contDiffAt ((isOpen_openCone v₁ v₂).mem_nhds hx_mem_W.1)
      exact hcd_f.congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hW_open.mem_nhds hx_mem_W, hW_eq⟩)
    obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hW_open x hx_mem_W
    have hconv_ball : ConvexOn ℝ (ball x ε ∩ U) (radialMeanNorm K p) := by
      refine (hconv_cone.subset (fun y (hy : y ∈ ball x ε ∩ U) ↦ (hball_sub hy.1).1)
        ((convex_ball x ε).inter hU_conv)).congr fun y hy ↦ (hW_eq y (hball_sub hy.1)).symm
    exact ⟨hcd_x, ε, hε_pos, hconv_ball⟩
  have hcd_U : ContDiffOn ℝ ⊤ (radialMeanNorm K p) U :=
    fun x hx ↦ (hlocal x hx).1.contDiffWithinAt
  have hconv_U : ConvexOn ℝ U (radialMeanNorm K p) :=
    convexOn_of_locally_convexOn hU_conv
      ((continuous_radialMeanNorm hpoly.isConvexBody hp1).continuousOn)
      (fun x hx ↦ (hlocal x hx).2)
  have hconv_cl : ConvexOn ℝ (closure U) (radialMeanNorm K p) :=
    convexOn_closure_of_continuousOn hconv_U
      ((continuous_radialMeanNorm hpoly.isConvexBody hp1).continuousOn)
  exact ⟨hcd_U, hconv_U, hconv_cl⟩

end PropConvexInSomeCone

/-! ### Planar reflection symmetry across a unit direction -/

section ReflectionSymmetry

/-- Orthogonal decomposition of any planar vector in the orthonormal basis $\{u_0, R u_0\}$. -/
theorem planar_ortho_decomp {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x = ⟪x, u₀⟫ • u₀ + ⟪x, rotRight u₀⟫ • rotRight u₀ := by
  have hnorm : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu₀
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hxu : ⟪x, u₀⟫ = x 0 * u₀ 0 + x 1 * u₀ 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  have hxr : ⟪x, rotRight u₀⟫ = x 0 * u₀ 1 - x 1 * u₀ 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [rotRight_apply_zero, rotRight_apply_one]; ring
  ext idx; fin_cases idx
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rotRight_apply_zero, hxu, hxr]
    linear_combination -x 0 * hnorm
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rotRight_apply_one, hxu, hxr]
    linear_combination -x 1 * hnorm

/-- Orthogonal reflection of $\mathbb{R}^2$ across the line spanned by a unit vector $u_0$:
$S(v) = 2 \langle v, u_0 \rangle u_0 - v$. -/
noncomputable def reflAlong (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toLinearEquiv := LinearEquiv.ofInvolutive
      { toFun := fun v ↦ (2 * ⟪v, u₀⟫) • u₀ - v
        map_add' := fun v w ↦ by rw [inner_add_left]; module
        map_smul' := fun c v ↦ by simp [real_inner_smul_left]; module }
      (fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
        module)
    norm_map' := fun v ↦ by
      change ‖(2 * ⟪v, u₀⟫) • u₀ - v‖ = ‖v‖
      have hsq : ‖(2 * ⟪v, u₀⟫) • u₀ - v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu₀, mul_one, sq_abs,
          real_inner_smul_left, real_inner_comm u₀ v]
        ring
      nlinarith [norm_nonneg ((2 * ⟪v, u₀⟫) • u₀ - v), norm_nonneg v] }

/-- Evaluation formula for `reflAlong`. -/
theorem reflAlong_apply (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    reflAlong u₀ hu₀ v = (2 * ⟪v, u₀⟫) • u₀ - v := rfl

/-- `reflAlong u₀` fixes $u_0$. -/
@[simp]
theorem reflAlong_self (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1) :
    reflAlong u₀ hu₀ u₀ = u₀ := by
  rw [reflAlong_apply, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]; module

/-- `reflAlong u₀` negates $R u_0$. -/
@[simp]
theorem reflAlong_rotRight (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1) :
    reflAlong u₀ hu₀ (rotRight u₀) = -rotRight u₀ := by
  rw [reflAlong_apply, inner_rotRight_self, mul_zero, zero_smul, zero_sub]

/-- `reflAlong u₀` is an involution. -/
@[simp]
theorem reflAlong_reflAlong (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    reflAlong u₀ hu₀ (reflAlong u₀ hu₀ v) = v := by
  simp only [reflAlong_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hu₀, one_pow, mul_one]
  module

/-- `reflAlong u₀` reverses the sign of $\langle \cdot, R u_0 \rangle$. -/
theorem inner_reflAlong_rotRight (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪reflAlong u₀ hu₀ x, rotRight u₀⟫ = -⟪x, rotRight u₀⟫ := by
  have h0 : ⟪u₀, rotRight u₀⟫ = 0 := by rw [real_inner_comm, inner_rotRight_self]
  rw [reflAlong_apply, inner_sub_left, real_inner_smul_left, h0, mul_zero, zero_sub]

/-- Negated reflection $T(v) = -S(v) = v - 2 \langle v, u_0 \rangle u_0$, which reflects across
the line $\mathbb{R} (R u_0)$ (fixing $R u_0$ and negating $u_0$). -/
noncomputable def negReflAlong (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toLinearEquiv := LinearEquiv.ofInvolutive
      { toFun := fun v ↦ v - (2 * ⟪v, u₀⟫) • u₀
        map_add' := fun v w ↦ by rw [inner_add_left]; module
        map_smul' := fun c v ↦ by simp [real_inner_smul_left]; module }
      (fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
        module)
    norm_map' := fun v ↦ by
      change ‖v - (2 * ⟪v, u₀⟫) • u₀‖ = ‖v‖
      have hsq : ‖v - (2 * ⟪v, u₀⟫) • u₀‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu₀, mul_one, sq_abs,
          real_inner_smul_right]
        ring
      nlinarith [norm_nonneg (v - (2 * ⟪v, u₀⟫) • u₀), norm_nonneg v] }

/-- Evaluation formula for `negReflAlong`. -/
theorem negReflAlong_apply (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    negReflAlong u₀ hu₀ v = v - (2 * ⟪v, u₀⟫) • u₀ := rfl

/-- `negReflAlong` is the negation of `reflAlong`. -/
theorem negReflAlong_eq_neg_reflAlong (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    negReflAlong u₀ hu₀ v = -reflAlong u₀ hu₀ v := by
  rw [negReflAlong_apply, reflAlong_apply, neg_sub]

/-- `negReflAlong u₀` negates $u_0$. -/
@[simp]
theorem negReflAlong_self (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1) :
    negReflAlong u₀ hu₀ u₀ = -u₀ := by
  rw [negReflAlong_eq_neg_reflAlong, reflAlong_self]

/-- `negReflAlong u₀` fixes $R u_0$. -/
@[simp]
theorem negReflAlong_rotRight (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1) :
    negReflAlong u₀ hu₀ (rotRight u₀) = rotRight u₀ := by
  rw [negReflAlong_eq_neg_reflAlong, reflAlong_rotRight, neg_neg]

/-- Reflection invariance of `radialMeanNorm`:
$\|S x\|_{R_p(T K)} = \|x\|_{R_p K}$ for $S = \mathrm{reflAlong}\,u_0$ and
$T = \mathrm{negReflAlong}\,u_0$. -/
theorem radialMeanNorm_negReflAlong {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K)
    {p : ℝ} (hp : -1 < p) (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radialMeanNorm (negReflAlong u₀ hu₀ '' K) p (reflAlong u₀ hu₀ x) =
      radialMeanNorm K p x := by
  have hT_body : IsConvexBody (negReflAlong u₀ hu₀ '' K) := by
    refine ⟨hK.convex.linear_image (negReflAlong u₀ hu₀).toLinearMap,
      hK.isCompact.image (negReflAlong u₀ hu₀).continuous, ?_⟩
    obtain ⟨y, hy⟩ := hK.nonempty_interior
    exact ⟨negReflAlong u₀ hu₀ y,
      (negReflAlong u₀ hu₀).toHomeomorph.image_interior K ▸ ⟨y, hy, rfl⟩⟩
  rw [show reflAlong u₀ hu₀ x = -(negReflAlong u₀ hu₀ x) by
    rw [negReflAlong_eq_neg_reflAlong, neg_neg],
    radialMeanNorm_neg hT_body hp,
    radialMeanNorm_image_linearIsometryEquiv]

/-- Linear isometric equivalences preserve polygonal boundary representations. -/
theorem IsPolygonBoundary.image_linearIsometryEquiv {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q)
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsPolygonBoundary (e '' K) (fun i ↦ e (q i)) := by
  have hbody : IsConvexBody (e '' K) := by
    refine ⟨hpoly.isConvexBody.convex.linear_image e.toLinearMap,
      hpoly.isConvexBody.isCompact.image e.continuous, ?_⟩
    obtain ⟨y, hy⟩ := hpoly.isConvexBody.nonempty_interior
    exact ⟨e y, e.toHomeomorph.image_interior K ▸ ⟨y, hy, rfl⟩⟩
  refine ⟨hpoly.three_le, hbody, ?_, fun i h ↦ hpoly.ne_next i (e.injective h), ?_, ?_⟩
  · change e.toLinearMap '' K = _
    rw [hpoly.eq_convexHull, e.toLinearMap.image_convexHull, ← range_comp]; rfl
  · change frontier (e.toHomeomorph '' K) = _
    rw [← e.toHomeomorph.image_frontier K, hpoly.frontier_eq, image_iUnion]
    refine iUnion_congr fun i ↦ ?_
    change e.toLinearMap.toAffineMap '' segment ℝ (q i) (q (nextFin hpoly.pos_k i)) = _
    rw [image_segment]; rfl
  · intro i j hij
    have hd := disjoint_image_of_injective e.injective (hpoly.pairwise_disjoint_openSegment hij)
    change Disjoint (e.toLinearMap.toAffineMap '' _) (e.toLinearMap.toAffineMap '' _) at hd
    rwa [image_openSegment, image_openSegment] at hd

/-- `negReflAlong` reverses the signed area pairing $\langle L v, w \rangle$. -/
theorem inner_rotLeft_negReflAlong (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotLeft (negReflAlong u₀ hu₀ v), negReflAlong u₀ hu₀ w⟫ = -⟪rotLeft v, w⟫ := by
  have hnorm : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu₀
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hvu : ⟪v, u₀⟫ = v 0 * u₀ 0 + v 1 * u₀ 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  have hwu : ⟪w, u₀⟫ = w 0 * u₀ 0 + w 1 * u₀ 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  rw [inner_rotLeft_eq_det, inner_rotLeft_eq_det]
  simp only [negReflAlong_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hvu, hwu]
  linear_combination -2 * (v 0 * w 1 - v 1 * w 0) * hnorm

/-- `negReflAlong` preserves the pairwise non-parallel chords property. -/
theorem HasPairwiseNonParallelChords.image_negReflAlong {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hchords : HasPairwiseNonParallelChords q)
    (u₀ : EuclideanSpace ℝ (Fin 2)) (hu₀ : ‖u₀‖ = 1) :
    HasPairwiseNonParallelChords (fun i ↦ negReflAlong u₀ hu₀ (q i)) := by
  intro i j a b hij hab hne
  rw [← map_sub, ← map_sub, inner_rotLeft_negReflAlong]
  exact neg_ne_zero.mpr (hchords hij hab hne)

end ReflectionSymmetry

/-! ### Parallel-side cone union (`prop_cone_union_vertex_of_pairwiseNonParallelChords`) -/

section PropConeUnionVertex

/-- Every side of a convex polygon lies on a supporting line, so the entire polygon lies in one
of the two closed half-planes bounded by that side. -/
private lemma polygon_side_halfplane {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q) (i : Fin k) :
    let u := rotRight (q (nextFin hpoly.pos_k i) - q i)
    (∀ j : Fin k, 0 ≤ ⟪q j - q i, u⟫) ∨ (∀ j : Fin k, ⟪q j - q i, u⟫ ≤ 0) := by
  intro u
  set i' : Fin k := nextFin hpoly.pos_k i
  set d : EuclideanSpace ℝ (Fin 2) := q i' - q i
  have hd : d ≠ 0 := sub_ne_zero.mpr (hpoly.ne_next i).symm
  set m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • q i + (1 / 2 : ℝ) • q i'
  have hm_front : m ∈ frontier K := by
    rw [hpoly.frontier_eq]
    exact mem_iUnion.mpr ⟨i, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point
    hpoly.isConvexBody.convex.interior isOpen_interior hm_front.2
  set w : EuclideanSpace ℝ (Fin 2) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
  have hfw : ∀ y, f y = ⟪y, w⟫ := fun y ↦ by
    rw [real_inner_comm]
    exact ((InnerProductSpace.toDual ℝ _).apply_symm_apply f ▸ rfl :
      f y = InnerProductSpace.toDual ℝ _ w y)
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    obtain ⟨y₀, hy₀⟩ := hpoly.isConvexBody.nonempty_interior
    have hlt := hf y₀ hy₀
    rw [hfw y₀, hfw m, hw0, inner_zero_right, inner_zero_right] at hlt
    exact lt_irrefl 0 hlt
  have hle_K : ∀ y ∈ K, ⟪y, w⟫ ≤ ⟪m, w⟫ := by
    have hcl : closure (interior K) = K := by
      rw [hpoly.isConvexBody.convex.closure_interior_eq_closure_of_nonempty_interior
        hpoly.isConvexBody.nonempty_interior, hpoly.isConvexBody.isClosed.closure_eq]
    intro y hy
    rw [← hcl] at hy
    exact closure_minimal
      (fun z hz ↦ by have hlt := hf z hz; rw [hfw z, hfw m] at hlt; exact hlt.le)
      (isClosed_le (continuous_id.inner continuous_const) continuous_const) hy
  have hqi_mem : q i ∈ K :=
    hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q) ⟨i, rfl⟩
  have hqi'_mem : q i' ∈ K :=
    hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q) ⟨i', rfl⟩
  have hqi_le := hle_K (q i) hqi_mem
  have hqi'_le := hle_K (q i') hqi'_mem
  have hm_eq : ⟪m, w⟫ = (1 / 2 : ℝ) * ⟪q i, w⟫ + (1 / 2 : ℝ) * ⟪q i', w⟫ := by
    simp only [m, inner_add_left, real_inner_smul_left]
  have horth : ⟪d, w⟫ = 0 := by rw [inner_sub_left]; linarith
  have hqi_w : ⟪q i, w⟫ = ⟪m, w⟫ := by linarith
  -- Since w ⊥ d and u = R d ⊥ d with d ≠ 0 in ℝ², w = c • u for some c ≠ 0.
  have hsq_ne : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hd).ne'
  have hnorm_sq : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hdw : d 0 * w 0 + d 1 * w 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at horth
    simpa [mul_comm] using horth
  set c : ℝ := ⟪u, w⟫ / ‖d‖ ^ 2
  have hw_eq : w = c • u := by
    have huw : ⟪u, w⟫ = d 1 * w 0 - d 0 * w 1 := by
      rw [show u = rotRight d from rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp [rotRight_apply_zero, rotRight_apply_one]; ring
    ext idx; fin_cases idx
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, u,
        rotRight_apply_zero, c, huw]
      apply mul_right_cancel₀ hsq_ne
      rw [show (d 1 * w 0 - d 0 * w 1) / ‖d‖ ^ 2 * d 1 * ‖d‖ ^ 2 =
          (d 1 * w 0 - d 0 * w 1) * d 1 by field_simp [hsq_ne], hnorm_sq]
      linear_combination d 0 * hdw
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, u,
        rotRight_apply_one, c, huw]
      apply mul_right_cancel₀ hsq_ne
      rw [show (d 1 * w 0 - d 0 * w 1) / ‖d‖ ^ 2 * (-d 0) * ‖d‖ ^ 2 =
          (d 1 * w 0 - d 0 * w 1) * (-d 0) by field_simp [hsq_ne], hnorm_sq]
      linear_combination d 1 * hdw
  have hc_ne : c ≠ 0 := fun hc0 ↦ hw_ne (by simpa [hc0] using hw_eq)
  have hle_c : ∀ j : Fin k, c * ⟪q j - q i, u⟫ ≤ 0 := fun j ↦ by
    have hj := hle_K (q j) (hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q) ⟨j, rfl⟩)
    have h1 : ⟪q j - q i, w⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    rwa [hw_eq, real_inner_smul_right] at h1
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · exact Or.inl fun j ↦ nonneg_of_mul_nonpos_right (hle_c j) hc_neg
  · exact Or.inr fun j ↦ nonpos_of_mul_nonpos_right (hle_c j) hc_pos

/-- Rescaling and sign-invariance helper: local convexity of `radialMeanNorm K p` at a unit vector
$u_0$ yields local convexity at $\pm \|x_0\| u_0$ for any $x_0 \ne 0$. -/
theorem convexOn_ball_radialMeanNorm_of_unit {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexBody K) {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {u₀ x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hx₀_eq : x₀ = (sgn * ‖x₀‖) • u₀) {δ : ℝ} (hδ : 0 < δ)
    (hconv : ConvexOn ℝ (ball u₀ δ) (radialMeanNorm K p)) :
    ∃ ε > 0, ConvexOn ℝ (ball x₀ ε) (radialMeanNorm K p) := by
  have hnx : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  refine ⟨‖x₀‖ * δ, mul_pos hnx hδ, convex_ball x₀ (‖x₀‖ * δ), fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hmap : ∀ z ∈ ball x₀ (‖x₀‖ * δ), (sgn * ‖x₀‖⁻¹) • z ∈ ball u₀ δ := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hc : sgn * ‖x₀‖⁻¹ * (sgn * ‖x₀‖) = 1 := by
      have hs : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      calc sgn * ‖x₀‖⁻¹ * (sgn * ‖x₀‖) = (sgn * sgn) * (‖x₀‖⁻¹ * ‖x₀‖) := by ring
        _ = 1 * 1 := by rw [hs, inv_mul_cancel₀ hnx.ne']
        _ = 1 := one_mul 1
    have hsub : (sgn * ‖x₀‖⁻¹) • z - u₀ = (sgn * ‖x₀‖⁻¹) • (z - x₀) := by
      rw [smul_sub]
      congr 1
      conv_rhs => arg 2; rw [hx₀_eq]
      rw [smul_smul, hc, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul,
      show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_inv,
      abs_of_pos hnx, inv_mul_lt_iff₀ hnx]
    exact hz
  have hval : ∀ z : EuclideanSpace ℝ (Fin 2),
      radialMeanNorm K p ((sgn * ‖x₀‖⁻¹) • z) = ‖x₀‖⁻¹ * radialMeanNorm K p z := fun z ↦ by
    rcases hsgn with rfl | rfl
    · rw [one_mul, radialMeanNorm_smul_pos K hp0.ne (inv_pos.mpr hnx) z]
    · rw [neg_one_mul, neg_smul, radialMeanNorm_neg hK hp1,
        radialMeanNorm_smul_pos K hp0.ne (inv_pos.mpr hnx) z]
  have hle := hconv.2 (hmap x hx) (hmap y hy) ha hb hab
  rw [show a • ((sgn * ‖x₀‖⁻¹) • x) + b • ((sgn * ‖x₀‖⁻¹) • y) =
      (sgn * ‖x₀‖⁻¹) • (a • x + b • y) by module,
    hval, hval, hval, smul_eq_mul, smul_eq_mul] at hle
  have hle' : ‖x₀‖⁻¹ * radialMeanNorm K p (a • x + b • y) ≤
      ‖x₀‖⁻¹ * (a * radialMeanNorm K p x + b * radialMeanNorm K p y) := by linarith
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hnx)).mp hle'

/-- Core parallel-side local convexity at a positively oriented unit direction $u_0$ along a side
$q_{i_b} - q_{i_a} = \lambda u_0$ ($\lambda > 0$) with $K$ in the half-plane
$\langle y - q_{i_a}, R u_0 \rangle \ge 0$. -/
private lemma prop_cone_union_vertex_unit {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q)
    (hchords : HasPairwiseNonParallelChords q)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    {i_a i_b : Fin k} (hab : i_a ≠ i_b) {lam : ℝ} (hlam : 0 < lam)
    (hside : q i_b - q i_a = lam • u₀)
    (hge0 : ∀ i : Fin k, 0 ≤ ⟪q i - q i_a, rotRight u₀⟫) :
    ∃ δ > 0, ConvexOn ℝ (ball u₀ δ) (radialMeanNorm K p) := by
  have hnop : HasNoOppositeParallelSides K := hchords.hasNoOppositeParallelSides hpoly
  -- Side 1: K itself
  obtain ⟨a₁, m₁, z₁, -, hgen₁, ⟨hm₁0, hz₁0⟩, hu₀_cone₁, ε₁, hε₁, hball₁⟩ :=
    exists_altGenerators_for_parallel_side hpoly hchords hu₀ hab hlam hside hge0
  obtain ⟨v₁, v₂, hcone₁, hopen₁, hf₁_pos, hconv₁⟩ :=
    exists_openCone_convexOn_altFunF_rpow hgen₁ (hnop.vadd a₁) hp1 hp0
  -- Side 2: reflected polygon T '' K
  let S := reflAlong u₀ hu₀
  let T := negReflAlong u₀ hu₀
  let K₂ : Set (EuclideanSpace ℝ (Fin 2)) := T '' K
  let q₂ : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ T (q i)
  have hpoly₂ : IsPolygonBoundary K₂ q₂ := hpoly.image_linearIsometryEquiv T
  have hchords₂ : HasPairwiseNonParallelChords q₂ := hchords.image_negReflAlong u₀ hu₀
  have hnop₂ : HasNoOppositeParallelSides K₂ := hchords₂.hasNoOppositeParallelSides hpoly₂
  have hside₂ : q₂ i_a - q₂ i_b = lam • u₀ := by
    dsimp only [q₂, T]
    rw [← map_sub, ← neg_sub, hside, map_neg, map_smul, negReflAlong_self, smul_neg, neg_neg]
  have hge0₂ : ∀ i : Fin k, 0 ≤ ⟪q₂ i - q₂ i_b, rotRight u₀⟫ := fun i ↦ by
    dsimp only [q₂, T]
    rw [← map_sub, ← negReflAlong_rotRight u₀ hu₀, LinearIsometryEquiv.inner_map_map]
    have hdiff : q i - q i_b = (q i - q i_a) - lam • u₀ := by rw [← hside]; abel
    have h0 : ⟪u₀, rotRight u₀⟫ = 0 := by rw [real_inner_comm, inner_rotRight_self]
    rw [hdiff, inner_sub_left, real_inner_smul_left, h0, mul_zero, sub_zero]
    exact hge0 i
  obtain ⟨a₂, m₂, z₂, -, hgen₂, ⟨hm₂0, hz₂0⟩, hu₀_cone₂, ε₂, hε₂, hball₂⟩ :=
    exists_altGenerators_for_parallel_side hpoly₂ hchords₂ hu₀ hab.symm hlam hside₂ hge0₂
  obtain ⟨w₁, w₂, hcone₂, hopen₂, hf₂_pos, hconv₂⟩ :=
    exists_openCone_convexOn_altFunF_rpow hgen₂ (hnop₂.vadd a₂) hp1 hp0
  -- Common open ball around u₀ inside both open cones and both subdivision balls
  set W : Set (EuclideanSpace ℝ (Fin 2)) :=
    (ball u₀ ε₁ ∩ ball u₀ ε₂) ∩ (openCone v₁ v₂ ∩ S ⁻¹' openCone w₁ w₂)
  have hW_open : IsOpen W :=
    (isOpen_ball.inter isOpen_ball).inter
      ((isOpen_openCone v₁ v₂).inter ((isOpen_openCone w₁ w₂).preimage S.continuous))
  have hu₀_W : u₀ ∈ W :=
    ⟨⟨mem_ball_self hε₁, mem_ball_self hε₂⟩,
      ⟨hcone₁ hu₀_cone₁, by
        change S u₀ ∈ openCone w₁ w₂; rw [reflAlong_self]; exact hcone₂ hu₀_cone₂⟩⟩
  obtain ⟨δ, hδ_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open u₀ hu₀_W
  -- Two convex functions g₁ and g₂ on ball u₀ δ
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (altFunF (a₁ +ᵥ K) z₁ p x) ^ (-p⁻¹)
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (altFunF (a₂ +ᵥ K₂) z₂ p (S x)) ^ (-p⁻¹)
  have hg₁_conv : ConvexOn ℝ (ball u₀ δ) g₁ :=
    hconv₁.subset (fun x hx ↦ (hball_W hx).2.1) (convex_ball u₀ δ)
  have hg₂_conv : ConvexOn ℝ (ball u₀ δ) g₂ := by
    have hcomp : ConvexOn ℝ (S ⁻¹' openCone w₁ w₂) g₂ :=
      hconv₂.comp_linearMap S.toLinearMap
    exact hcomp.subset (fun x hx ↦ (hball_W hx).2.2) (convex_ball u₀ δ)
  have hrot_anti : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪u₀, rotRight x⟫ = -⟪x, rotRight u₀⟫ := fun x ↦ by
    have hrl : rotLeft u₀ = -rotRight u₀ := by rw [rotRight_eq_neg_rotLeft, neg_neg]
    rw [real_inner_comm, inner_rotRight_left, hrl, inner_neg_right]
  have hS_ball : ∀ x ∈ ball u₀ δ, S x ∈ ball u₀ ε₂ := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm]
    have h1 : S x - u₀ = S (x - u₀) := by rw [map_sub, reflAlong_self]
    rw [h1, S.norm_map]
    exact (mem_ball.mp (hball_W hx).1.2)
  have heq_sup : ∀ x ∈ ball u₀ δ, radialMeanNorm K p x = (g₁ ⊔ g₂) x := by
    intro x hx
    have hxW := hball_W hx
    have hSx_ball := hS_ball x hx
    have hx_ne : x ≠ 0 := (openCone_subset_closedConeOutsideOrigin v₁ v₂ hxW.2.1).1
    have hSx_ne : S x ≠ 0 := (openCone_subset_closedConeOutsideOrigin w₁ w₂ hxW.2.2).1
    have hnorm₂ : radialMeanNorm (a₂ +ᵥ K₂) p (S x) = radialMeanNorm K p x := by
      rw [radialMeanNorm_vadd, radialMeanNorm_negReflAlong hpoly.isConvexBody hp1]
    rcases lt_trichotomy ⟪x, rotRight u₀⟫ 0 with hlt | heq | hgt
    · -- x in D_-: g₁ x = norm, g₂ x ≤ norm
      have hx_cone₁ : x ∈ altCone z₁ := by
        refine ⟨hx_ne, fun j ↦ ?_⟩
        rw [← inner_rotRight_left, real_inner_comm]
        exact ((hball₁ x hxW.1.1).1 hlt j).le
      have hg₁_eq : g₁ x = radialMeanNorm K p x := by
        rw [← radialMeanNorm_vadd K a₁ p x]
        exact (radialMeanNorm_eq_altFunF hgen₁ (hnop.vadd a₁) hp1 hp0.ne hx_cone₁).symm
      have hSx_rot_pos : 0 < ⟪S x, rotRight u₀⟫ := by
        rw [inner_reflAlong_rotRight]; linarith
      have hz₂0_neg : ⟪z₂ ⟨0, by have := hgen₂.two_le; omega⟩, rotRight (S x)⟫ < 0 := by
        have heq0 : (⟨0, by have := hgen₂.two_le; omega⟩ : Fin m₂) = ⟨0, hm₂0⟩ := rfl
        rw [heq0, hz₂0, real_inner_smul_left, hrot_anti]
        nlinarith [mul_pos hlam hSx_rot_pos]
      have hg₂_le : g₂ x ≤ radialMeanNorm K p x := by
        rw [← hnorm₂]
        exact altFunF_rpow_le_radialMeanNorm_of_flipped_zero hgen₂ (hnop₂.vadd a₂) hp1 hp0
          (hopen₂ hxW.2.2) (hf₂_pos (S x) hxW.2.2).le hz₂0_neg (hball₂ (S x) hSx_ball).2
      change radialMeanNorm K p x = g₁ x ⊔ g₂ x
      rw [sup_eq_left.mpr (hg₁_eq.symm ▸ hg₂_le), hg₁_eq]
    · -- x on boundary line: both g₁ and g₂ equal norm
      have hx_cone₁ : x ∈ altCone z₁ := by
        refine ⟨hx_ne, fun j ↦ ?_⟩
        rw [← inner_rotRight_left, real_inner_comm]
        by_cases hj0 : j.1 = 0
        · have hj_eq : j = ⟨0, hm₁0⟩ := Fin.ext hj0
          rw [hj_eq, hz₁0, real_inner_smul_left, hrot_anti, heq]; norm_num
        · exact ((hball₁ x hxW.1.1).2 j hj0).le
      have hSx_cone₂ : S x ∈ altCone z₂ := by
        refine ⟨hSx_ne, fun j ↦ ?_⟩
        rw [← inner_rotRight_left, real_inner_comm]
        by_cases hj0 : j.1 = 0
        · have hj_eq : j = ⟨0, hm₂0⟩ := Fin.ext hj0
          rw [hj_eq, hz₂0, real_inner_smul_left, hrot_anti, inner_reflAlong_rotRight, heq]
          norm_num
        · exact ((hball₂ (S x) hSx_ball).2 j hj0).le
      have hg₁_eq : g₁ x = radialMeanNorm K p x := by
        rw [← radialMeanNorm_vadd K a₁ p x]
        exact (radialMeanNorm_eq_altFunF hgen₁ (hnop.vadd a₁) hp1 hp0.ne hx_cone₁).symm
      have hg₂_eq : g₂ x = radialMeanNorm K p x := by
        rw [← hnorm₂]
        exact (radialMeanNorm_eq_altFunF hgen₂ (hnop₂.vadd a₂) hp1 hp0.ne hSx_cone₂).symm
      change radialMeanNorm K p x = g₁ x ⊔ g₂ x
      rw [hg₁_eq, hg₂_eq, sup_idem]
    · -- x in D_+: g₂ x = norm, g₁ x ≤ norm
      have hSx_rot_neg : ⟪S x, rotRight u₀⟫ < 0 := by
        rw [inner_reflAlong_rotRight]; linarith
      have hSx_cone₂ : S x ∈ altCone z₂ := by
        refine ⟨hSx_ne, fun j ↦ ?_⟩
        rw [← inner_rotRight_left, real_inner_comm]
        exact ((hball₂ (S x) hSx_ball).1 hSx_rot_neg j).le
      have hg₂_eq : g₂ x = radialMeanNorm K p x := by
        rw [← hnorm₂]
        exact (radialMeanNorm_eq_altFunF hgen₂ (hnop₂.vadd a₂) hp1 hp0.ne hSx_cone₂).symm
      have hz₁0_neg : ⟪z₁ ⟨0, by have := hgen₁.two_le; omega⟩, rotRight x⟫ < 0 := by
        have heq0 : (⟨0, by have := hgen₁.two_le; omega⟩ : Fin m₁) = ⟨0, hm₁0⟩ := rfl
        rw [heq0, hz₁0, real_inner_smul_left, hrot_anti]
        nlinarith [mul_pos hlam hgt]
      have hg₁_le : g₁ x ≤ radialMeanNorm K p x := by
        rw [← radialMeanNorm_vadd K a₁ p x]
        exact altFunF_rpow_le_radialMeanNorm_of_flipped_zero hgen₁ (hnop.vadd a₁) hp1 hp0
          (hopen₁ hxW.2.1) (hf₁_pos x hxW.2.1).le hz₁0_neg (hball₁ x hxW.1.1).2
      change radialMeanNorm K p x = g₁ x ⊔ g₂ x
      rw [sup_eq_right.mpr (hg₂_eq.symm ▸ hg₁_le), hg₂_eq]
  exact ⟨δ, hδ_pos, (hg₁_conv.sup hg₂_conv).congr fun x hx ↦ (heq_sup x hx).symm⟩

/-- **Proposition `prop_cone_union_vertex` under pairwise non-parallel chords**: if $K$ is a
convex polygon with boundary vertices $q$ having pairwise non-parallel chords, $p \in (-1, 0)$,
and $x_0 \ne 0$ is parallel to a side of $K$, then $\|\cdot\|_{R_p K}$ is convex on a ball
around $x_0$. -/
theorem prop_cone_union_vertex_of_pairwiseNonParallelChords
    {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} {q : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hpoly : IsPolygonBoundary K q) (hchords : HasPairwiseNonParallelChords q)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0)
    {i : Fin k} (hpar : ⟪rotLeft (q (nextFin hpoly.pos_k i) - q i), x₀⟫ = 0) :
    ∃ ε > 0, ConvexOn ℝ (ball x₀ ε) (radialMeanNorm K p) := by
  set i' : Fin k := nextFin hpoly.pos_k i
  set d : EuclideanSpace ℝ (Fin 2) := q i' - q i
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (hpoly.ne_next i).symm
  have hnd : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  set u₁ : EuclideanSpace ℝ (Fin 2) := ‖d‖⁻¹ • d
  have hu₁ : ‖u₁‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnd.ne']
  have hd_eq : d = ‖d‖ • u₁ := by simp [u₁, smul_smul, mul_inv_cancel₀ hnd.ne']
  -- Since ⟪rotLeft d, x₀⟫ = 0, x₀ is parallel to u₁, so x₀ = ±‖x₀‖ • u₁.
  have hx₀_par : x₀ = (‖x₀‖ • u₁) ∨ x₀ = -(‖x₀‖ • u₁) := by
    have horth : ⟪x₀, rotRight u₁⟫ = 0 := by
      rw [rotRight_eq_neg_rotLeft, inner_neg_right, real_inner_comm,
        show rotLeft u₁ = ‖d‖⁻¹ • rotLeft d by simp [u₁], real_inner_smul_left, hpar, mul_zero,
        neg_zero]
    have hdecomp := planar_ortho_decomp hu₁ x₀
    rw [horth, zero_smul, add_zero] at hdecomp
    have hsq : ⟪x₀, u₁⟫ ^ 2 = ‖x₀‖ ^ 2 := by
      have h1 := congrArg (fun v ↦ ‖v‖ ^ 2) hdecomp
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu₁, one_pow, mul_one] at h1
      exact h1.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact Or.inl (hdecomp.trans (by rw [hpos]))
    · exact Or.inr (hdecomp.trans (by rw [hneg, neg_smul]))
  have hhi_ne : i ≠ i' := fun heq ↦ hpoly.ne_next i (congrArg q heq)
  rcases polygon_side_halfplane hpoly i with hge | hle
  · -- K lies on the +rotRight u₁ side of [q i, q i']
    have hge' : ∀ j : Fin k, 0 ≤ ⟪q j - q i, rotRight u₁⟫ := fun j ↦ by
      have hj : 0 ≤ ⟪q j - q i, rotRight d⟫ := hge j
      rw [hd_eq, map_smul, real_inner_smul_right] at hj
      exact nonneg_of_mul_nonneg_right hj hnd
    obtain ⟨δ, hδ, hconv⟩ := prop_cone_union_vertex_unit hpoly hchords hp1 hp0 hu₁ hhi_ne hnd
      hd_eq hge'
    rcases hx₀_par with hx | hx
    · exact convexOn_ball_radialMeanNorm_of_unit hpoly.isConvexBody hp1 hp0 hx₀ (Or.inl rfl)
        (by simpa using hx) hδ hconv
    · exact convexOn_ball_radialMeanNorm_of_unit hpoly.isConvexBody hp1 hp0 hx₀ (Or.inr rfl)
        (by simpa [neg_smul] using hx) hδ hconv
  · -- K lies on the -rotRight u₁ = +rotRight (-u₁) side of [q i', q i]
    set u₂ : EuclideanSpace ℝ (Fin 2) := -u₁
    have hu₂ : ‖u₂‖ = 1 := by simp [u₂, hu₁]
    have hside₂ : q i - q i' = ‖d‖ • u₂ := by
      rw [← neg_sub, show q i' - q i = d from rfl, smul_neg]
      exact congrArg Neg.neg hd_eq
    have hge₂ : ∀ j : Fin k, 0 ≤ ⟪q j - q i', rotRight u₂⟫ := fun j ↦ by
      have hj : ⟪q j - q i, rotRight d⟫ ≤ 0 := hle j
      rw [hd_eq, map_smul, real_inner_smul_right] at hj
      have hj' : ⟪q j - q i, rotRight u₁⟫ ≤ 0 := nonpos_of_mul_nonpos_right hj hnd
      have hdiff : q j - q i' = (q j - q i) - ‖d‖ • u₁ := by rw [← hd_eq]; dsimp only [d]; abel
      have h0 : ⟪u₁, rotRight u₁⟫ = 0 := by rw [real_inner_comm, inner_rotRight_self]
      rw [hdiff, show rotRight u₂ = -rotRight u₁ by simp [u₂], inner_neg_right, inner_sub_left,
        real_inner_smul_left, h0, mul_zero, sub_zero]
      linarith
    obtain ⟨δ, hδ, hconv⟩ := prop_cone_union_vertex_unit hpoly hchords hp1 hp0 hu₂ hhi_ne.symm hnd
      hside₂ hge₂
    rcases hx₀_par with hx | hx
    · exact convexOn_ball_radialMeanNorm_of_unit hpoly.isConvexBody hp1 hp0 hx₀ (Or.inr rfl)
        (by simpa [u₂, smul_neg, neg_smul] using hx) hδ hconv
    · exact convexOn_ball_radialMeanNorm_of_unit hpoly.isConvexBody hp1 hp0 hx₀ (Or.inl rfl)
        (by simpa [u₂, smul_neg] using hx) hδ hconv

end PropConeUnionVertex

end Papers.arxiv_2412_01475
