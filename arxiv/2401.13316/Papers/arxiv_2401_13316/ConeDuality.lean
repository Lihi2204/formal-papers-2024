module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-wen Zhou, Ling-ling Liu, Chao Min,
   Yao-jia Zhang, Nan-Jing Huang, "On the supporting quasi-hyperplane and separation theorem of
   geodesic convex sets with applications on Riemannian manifolds", arXiv:2401.13316,
   https://arxiv.org/abs/2401.13316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2401_13316.Separation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Tangent and Normal Cone Duality on Riemannian Manifolds

This module formalizes Section 4.1 (and the normal-cone interior criterion from Remark 2.3) of
Zhou, Liu, Min, Zhang, and Huang (`arXiv:2401.13316v1`):

1. **Antitonicity of normal cones** (Lemma 4.1, `\label{l4.1}`):
   `tangentCone_mono` and `normalCone_anti`.
2. **Sequential radial-limit characterization of the closed tangent cone** (Lemma 4.2,
   `\label{l4.2}`): `exists_tendsto_of_mem_radialInteriorDirections`,
   `exists_tendsto_of_mem_closure_tangentCone`, `mem_closure_tangentCone_of_tendsto`, and
   `mem_closure_tangentCone_iff_exists_tendsto`.
3. **Bipolarity of tangent and normal cones** (Theorem 4.1, `\label{th4.1}`):
   `tangentConeProperCone` and `polarCone_normalCone_eq_closure_tangentCone`.
4. **Normal-cone interior criterion and epigraph counterexample** (Remark 2.3, Lemma 4.2, and
   Theorem 4.1): `mem_interior_iff_normalCone_eq_singleton_zero` and
   `counterexample_l4_2_th4_1_epigraph`.

## Main declarations

* `Papers.«arxiv-2401.13316».tangentCone_mono`, `Papers.«arxiv-2401.13316».normalCone_anti`
* `Papers.«arxiv-2401.13316».mem_closure_tangentCone_iff_exists_tendsto`
* `Papers.«arxiv-2401.13316».tangentConeProperCone`,
  `Papers.«arxiv-2401.13316».polarCone_normalCone_eq_closure_tangentCone`
* `Papers.«arxiv-2401.13316».mem_interior_iff_normalCone_eq_singleton_zero`
* `Papers.«arxiv-2401.13316».counterexample_l4_2_th4_1_epigraph`

## Source correspondence

* `main.tex` (`arXiv:2401.13316v1`), Section 4.1:
  * Lemma 4.1 (`\label{l4.1}`): `normalCone_anti`
  * Lemma 4.2 (`\label{l4.2}`): `mem_closure_tangentCone_iff_exists_tendsto`
  * Theorem 4.1 (`\label{th4.1}`): `polarCone_normalCone_eq_closure_tangentCone`
  * Remark 2.3 (normal-cone interior criterion): `mem_interior_iff_normalCone_eq_singleton_zero`.
-/

@[expose] public section

open Bundle Filter Function GeodesicConvex Manifold Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2401_13316

/-! ### Section 4.1: Normal-Cone Antitonicity, Sequential Limits, and Bipolarity -/

section ConeDuality

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Monotonicity of tangent cones for locally geodesically convex subsets `C ⊆ D` at `p ∈ C`. -/
theorem tangentCone_mono {C D : Set M} (hCD : C ⊆ D)
    (hD_loc : IsLocallyGeodesicConvex I D) {p : M} (hp : p ∈ C) :
    tangentCone I C p ⊆ tangentCone I D p := by
  rintro v (hv | rfl)
  · obtain ⟨ε₁, hε₁, hε₁_rad, hconv₁, t₁, ht₁_pos, ht₁_lt, hmem₁⟩ := hv
    obtain ⟨ε₂, hε₂, hε₂_rad, hconv₂⟩ := hD_loc p (subset_closure (hCD hp))
    let ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hε_le₁ : ε ≤ ε₁ := min_le_left _ _
    have hε_le₂ : ε ≤ ε₂ := min_le_right _ _
    have hε_rad : ENNReal.ofReal ε < convexityRadius I M p :=
      (ENNReal.ofReal_le_ofReal hε_le₁).trans_lt hε₁_rad
    have hconv_D : IsStronglyGeodesicConvex I (D ∩ Metric.ball p ε) := by
      have heq : D ∩ Metric.ball p ε = (D ∩ Metric.ball p ε₂) ∩ Metric.ball p ε := by
        ext x
        simp only [mem_inter_iff, Metric.mem_ball]
        exact ⟨fun ⟨hxD, hlt⟩ ↦ ⟨⟨hxD, hlt.trans_le hε_le₂⟩, hlt⟩,
          fun ⟨⟨hxD, _⟩, hlt⟩ ↦ ⟨hxD, hlt⟩⟩
      rw [heq]
      exact hconv₂.inter (isStronglyGeodesicConvex_ball_of_lt_convexityRadius hε hε_rad)
    let t := min t₁ (ε / 2)
    have ht_pos : 0 < t := lt_min ht₁_pos (half_pos hε)
    have ht_lt_ε : t < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have ht_le_t₁ : t ≤ t₁ := min_le_left _ _
    by_cases hv0 : v = 0
    · subst hv0
      have hp_int : p ∈ interior C := by simpa using hmem₁
      have hp_int_D : p ∈ interior D := interior_mono hCD hp_int
      exact Or.inl ⟨ε, hε, hε_rad, hconv_D, t, ht_pos, ht_lt_ε, by simpa using hp_int_D⟩
    · have hN₁ := isNormalDomain_of_lt_convexityRadius hε₁ hε₁_rad
      let w₁ : TangentSpace I p := (t₁ / ‖v‖) • v
      let z₁ : M := riemannianExp I M p w₁
      have hw₁_norm : ‖w₁‖ = t₁ := by
        dsimp [w₁]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht₁_pos.le (norm_nonneg v)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv0)]
      have hw₁_ball : w₁ ∈ Metric.ball (0 : TangentSpace I p) ε₁ := by
        rw [mem_ball_zero_iff, hw₁_norm]; exact ht₁_lt
      have hz₁_ball : z₁ ∈ Metric.ball p ε₁ := by
        have hsub := hN₁.image_riemannianExp_ball Subset.rfl
        have hmem : z₁ ∈ Metric.eball p (ENNReal.ofReal ε₁) := by
          rw [← hsub]; exact ⟨w₁, hw₁_ball, rfl⟩
        rw [Metric.mem_eball', edist_dist] at hmem
        exact Metric.mem_ball'.mpr ((ENNReal.ofReal_lt_ofReal_iff hε₁).mp hmem)
      let s : ℝ := t / t₁
      have hs0 : 0 < s := div_pos ht_pos ht₁_pos
      have hs1 : s ≤ 1 := (div_le_one ht₁_pos).mpr ht_le_t₁
      have hseg := riemannianExp_smul_mem_interior_of_mem_interior hp hε₁ hε₁_rad hconv₁
        hmem₁ hz₁_ball hs0 hs1
      rw [hN₁.riemannianLog_riemannianExp hw₁_ball] at hseg
      have hdir : s • w₁ = (t / ‖v‖) • v := by
        dsimp [s, w₁]
        rw [smul_smul]
        congr 1
        field_simp [ht₁_pos.ne']
      rw [hdir] at hseg
      exact Or.inl ⟨ε, hε, hε_rad, hconv_D, t, ht_pos, ht_lt_ε, interior_mono hCD hseg⟩
  · exact Or.inr rfl

/-- **Antitonicity of normal cones**: for locally geodesically convex subsets `C ⊆ D` and `p ∈ C`,
the normal cones satisfy `N_D(p) ⊆ N_C(p)`. -/
theorem normalCone_anti {C D : Set M} (hCD : C ⊆ D)
    (hD_loc : IsLocallyGeodesicConvex I D) {p : M} (hp : p ∈ C) :
    normalCone I D p ⊆ normalCone I C p :=
  polarCone_anti (tangentCone_mono hCD hD_loc hp)

/-- Forward radial-limit construction for radial interior directions `y ∈ V(p)` at `p ∈ C`. -/
theorem exists_tendsto_of_mem_radialInteriorDirections {C : Set M} {p : M} (hp : p ∈ C)
    {y : TangentSpace I p} (hy : y ∈ radialInteriorDirections I C p) :
    ∃ (x : ℕ → M) (α : ℕ → ℝ),
      (∀ k, x k ∈ interior C) ∧
      Tendsto x atTop (𝓝 p) ∧
      (∀ k, 0 ≤ α k) ∧
      Tendsto (fun k ↦ α k • bundleLogVec I M p (x k)) atTop (𝓝 y) := by
  by_cases hy0 : y = 0
  · subst hy0
    obtain ⟨_, _, _, _, _, _, _, hmem⟩ := hy
    have hp_int : p ∈ interior C := by simpa using hmem
    refine ⟨fun _ ↦ p, fun _ ↦ 0, fun _ ↦ hp_int, tendsto_const_nhds, fun _ ↦ le_rfl, ?_⟩
    simp
  · obtain ⟨ε₁, hε₁, hε₁_rad, hconv₁, t₁, ht₁_pos, ht₁_lt, hmem₁⟩ := hy
    let ε := min ε₁ (geodesicNormalRadius I M p / 2)
    have hε : 0 < ε := lt_min hε₁ (half_pos (geodesicNormalRadius_pos p))
    have hε_le₁ : ε ≤ ε₁ := min_le_left _ _
    have hε_rad : ENNReal.ofReal ε < convexityRadius I M p :=
      (ENNReal.ofReal_le_ofReal hε_le₁).trans_lt hε₁_rad
    have hε_lt_ρ : ε < geodesicNormalRadius I M p :=
      (min_le_right _ _).trans_lt (half_lt_self (geodesicNormalRadius_pos p))
    have hconv : IsStronglyGeodesicConvex I (C ∩ Metric.ball p ε) := by
      have heq : C ∩ Metric.ball p ε = (C ∩ Metric.ball p ε₁) ∩ Metric.ball p ε := by
        ext x
        simp only [mem_inter_iff, Metric.mem_ball]
        exact ⟨fun ⟨hxC, hlt⟩ ↦ ⟨⟨hxC, hlt.trans_le hε_le₁⟩, hlt⟩,
          fun ⟨⟨hxC, _⟩, hlt⟩ ↦ ⟨hxC, hlt⟩⟩
      rw [heq]
      exact hconv₁.inter (isStronglyGeodesicConvex_ball_of_lt_convexityRadius hε hε_rad)
    let t := min t₁ (ε / 2)
    have ht_pos : 0 < t := lt_min ht₁_pos (half_pos hε)
    have ht_lt_ε : t < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have ht_le_t₁ : t ≤ t₁ := min_le_left _ _
    have hN₁ := isNormalDomain_of_lt_convexityRadius hε₁ hε₁_rad
    let w₁ : TangentSpace I p := (t₁ / ‖y‖) • y
    have hw₁_norm : ‖w₁‖ = t₁ := by
      dsimp [w₁]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht₁_pos.le (norm_nonneg y)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy0)]
    have hw₁_ball : w₁ ∈ Metric.ball (0 : TangentSpace I p) ε₁ := by
      rw [mem_ball_zero_iff, hw₁_norm]; exact ht₁_lt
    have hz₁_ball : riemannianExp I M p w₁ ∈ Metric.ball p ε₁ := by
      have hsub := hN₁.image_riemannianExp_ball Subset.rfl
      have hmem : riemannianExp I M p w₁ ∈ Metric.eball p (ENNReal.ofReal ε₁) := by
        rw [← hsub]; exact ⟨w₁, hw₁_ball, rfl⟩
      rw [Metric.mem_eball', edist_dist] at hmem
      exact Metric.mem_ball'.mpr ((ENNReal.ofReal_lt_ofReal_iff hε₁).mp hmem)
    have hmem_t : riemannianExp I M p ((t / ‖y‖) • y) ∈ interior C := by
      have hseg := riemannianExp_smul_mem_interior_of_mem_interior hp hε₁ hε₁_rad hconv₁
        hmem₁ hz₁_ball (div_pos ht_pos ht₁_pos) ((div_le_one ht₁_pos).mpr ht_le_t₁)
      rw [hN₁.riemannianLog_riemannianExp hw₁_ball] at hseg
      have hdir : (t / t₁) • w₁ = (t / ‖y‖) • y := by
        dsimp [w₁]; rw [smul_smul]; congr 1; field_simp [ht₁_pos.ne']
      rwa [hdir] at hseg
    have hN := isNormalDomain_of_lt_convexityRadius hε hε_rad
    let w : TangentSpace I p := (t / ‖y‖) • y
    have hw_norm : ‖w‖ = t := by
      dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht_pos.le (norm_nonneg y)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy0)]
    have hw_ball : w ∈ Metric.ball (0 : TangentSpace I p) ε := by
      rw [mem_ball_zero_iff, hw_norm]; exact ht_lt_ε
    have hz_ball : riemannianExp I M p w ∈ Metric.ball p ε := by
      have hsub := hN.image_riemannianExp_ball Subset.rfl
      have hmem : riemannianExp I M p w ∈ Metric.eball p (ENNReal.ofReal ε) := by
        rw [← hsub]; exact ⟨w, hw_ball, rfl⟩
      rw [Metric.mem_eball', edist_dist] at hmem
      exact Metric.mem_ball'.mpr ((ENNReal.ofReal_lt_ofReal_iff hε).mp hmem)
    let s : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let x : ℕ → M := fun k ↦ riemannianExp I M p (s k • w)
    let α : ℕ → ℝ := fun k ↦ ‖y‖ / (s k * t)
    have hs_pos : ∀ k, 0 < s k := fun k ↦ by dsimp [s]; positivity
    have hs_le_one : ∀ k, s k ≤ 1 := fun k ↦ by
      dsimp [s]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨x, α, ?_, ?_, ?_, ?_⟩
    · intro k
      have hseg := riemannianExp_smul_mem_interior_of_mem_interior hp hε hε_rad hconv
        hmem_t hz_ball (hs_pos k) (hs_le_one k)
      rwa [hN.riemannianLog_riemannianExp hw_ball] at hseg
    · have hs_lim : Tendsto s atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hv_lim : Tendsto (fun k ↦ s k • w) atTop (𝓝 (0 : TangentSpace I p)) := by
        simpa using hs_lim.smul_const w
      have hexp_cont : ContinuousAt (riemannianExp I M p) 0 :=
        (contMDiffOn_riemannianExp (I := I) (M := M) (p := p)).continuousOn.continuousAt
          (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
            (mem_ball_zero_iff.mpr (by rw [norm_zero]; exact geodesicNormalRadius_pos p)))
            (isNormalDomain_ball_geodesicNormalRadius (I := I) p).subset_expDomain)
      have hlim := hexp_cont.tendsto.comp hv_lim
      rwa [riemannianExp_zero] at hlim
    · intro k; dsimp [α]; positivity
    · have heq : ∀ k, α k • bundleLogVec I M p (x k) = y := by
        intro k
        have hsw_norm : ‖s k • w‖ < geodesicNormalRadius I M p := by
          rw [norm_smul, Real.norm_of_nonneg (hs_pos k).le, hw_norm]
          exact (mul_le_of_le_one_left ht_pos.le (hs_le_one k)).trans_lt (ht_lt_ε.trans hε_lt_ρ)
        dsimp [x, α, w]
        rw [bundleLogVec_riemannianExp hsw_norm, smul_smul, smul_smul]
        have hcoeff : ‖y‖ / (s k * t) * s k * (t / ‖y‖) = 1 := by
          field_simp [(hs_pos k).ne', ht_pos.ne', (norm_ne_zero_iff.mpr hy0)]
        rw [hcoeff, one_smul]
      simp_rw [heq]
      exact tendsto_const_nhds

/-- Forward radial-limit characterization on `closure (tangentCone I C p)` when
`p ∈ closure (interior C)`. -/
theorem exists_tendsto_of_mem_closure_tangentCone {C : Set M} {p : M} (hp : p ∈ C)
    (hp_cl_int : p ∈ closure (interior C)) {y : TangentSpace I p}
    (hy : y ∈ closure (tangentCone I C p)) :
    ∃ (x : ℕ → M) (α : ℕ → ℝ),
      (∀ k, x k ∈ interior C) ∧
      Tendsto x atTop (𝓝 p) ∧
      (∀ k, 0 ≤ α k) ∧
      Tendsto (fun k ↦ α k • bundleLogVec I M p (x k)) atTop (𝓝 y) := by
  have hstep : ∀ k : ℕ, ∃ (xk : M) (αk : ℝ),
      xk ∈ interior C ∧ dist xk p < 1 / ((k : ℝ) + 1) ∧ 0 ≤ αk ∧
      dist (αk • bundleLogVec I M p xk) y < 2 / ((k : ℝ) + 1) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨vk, hvk_mem, hvk_dist⟩ := Metric.mem_closure_iff.mp hy (1 / ((k : ℝ) + 1)) hk_pos
    rcases hvk_mem with hvk_rad | rfl
    · obtain ⟨xs, αs, hxs_int, hxs_lim, hαs, hlim_s⟩ :=
        exists_tendsto_of_mem_radialInteriorDirections hp hvk_rad
      have hev₁ : ∀ᶠ n in atTop, dist (xs n) p < 1 / ((k : ℝ) + 1) :=
        (tendsto_iff_dist_tendsto_zero.mp hxs_lim).eventually (gt_mem_nhds hk_pos)
      have hev₂ : ∀ᶠ n in atTop,
          dist (αs n • bundleLogVec I M p (xs n)) vk < 1 / ((k : ℝ) + 1) :=
        (tendsto_iff_dist_tendsto_zero.mp hlim_s).eventually (gt_mem_nhds hk_pos)
      obtain ⟨n, hn₁, hn₂⟩ := (hev₁.and hev₂).exists
      refine ⟨xs n, αs n, hxs_int n, hn₁, hαs n, ?_⟩
      calc dist (αs n • bundleLogVec I M p (xs n)) y
        _ ≤ dist (αs n • bundleLogVec I M p (xs n)) vk + dist vk y := dist_triangle _ _ _
        _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) :=
          add_lt_add hn₂ (dist_comm vk y ▸ hvk_dist)
        _ = 2 / ((k : ℝ) + 1) := by ring
    · obtain ⟨xk, hxk_int, hxk_dist⟩ := Metric.mem_closure_iff.mp hp_cl_int
        (1 / ((k : ℝ) + 1)) hk_pos
      refine ⟨xk, 0, hxk_int, dist_comm xk p ▸ hxk_dist, le_rfl, ?_⟩
      rw [zero_smul, dist_comm]
      exact hvk_dist.trans (div_lt_div_of_pos_right one_lt_two (by positivity))
  choose x α hx_int hx_dist hα hα_dist using hstep
  have hdiv1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdiv2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨x, α, hx_int, ?_, hα, ?_⟩
  · refine tendsto_iff_dist_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hx_dist k).le) hdiv1
  · refine tendsto_iff_dist_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hα_dist k).le) hdiv2

/-- Sequential radial-limit membership in `closure (tangentCone I C p)`: any limit of
nonnegative multiples of `bundleLogVec I M p (x k)` with `x k ∈ interior C` and `x k → p` lies in
`closure (tangentCone I C p)`. -/
theorem mem_closure_tangentCone_of_tendsto {C : Set M}
    (hC_loc : IsLocallyGeodesicConvex I C) {p : M} (hp : p ∈ C)
    {x : ℕ → M} (hx_int : ∀ k, x k ∈ interior C) (hx_lim : Tendsto x atTop (𝓝 p))
    {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) {y : TangentSpace I p}
    (hlim : Tendsto (fun k ↦ α k • bundleLogVec I M p (x k)) atTop (𝓝 y)) :
    y ∈ closure (tangentCone I C p) := by
  obtain ⟨ε₀, hε₀, hε₀_rad, hconv₀⟩ := hC_loc p (subset_closure hp)
  let ε := min ε₀ (geodesicNormalRadius I M p / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos (geodesicNormalRadius_pos p))
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_rad : ENNReal.ofReal ε < convexityRadius I M p :=
    (ENNReal.ofReal_le_ofReal hε_le_ε₀).trans_lt hε₀_rad
  have hε_lt_ρ : ε < geodesicNormalRadius I M p :=
    (min_le_right _ _).trans_lt (half_lt_self (geodesicNormalRadius_pos p))
  have hN := isNormalDomain_ball_geodesicNormalRadius (I := I) p
  have hev_ball : ∀ᶠ k in atTop, x k ∈ Metric.ball p ε :=
    hx_lim.eventually (Metric.ball_mem_nhds p hε)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hev_ball] with k hk_ball
  refine smul_mem_tangentCone ?_ (hα k)
  by_cases hxp : x k = p
  · rw [hxp, bundleLogVec_self]; exact Or.inr rfl
  · have hxk_ρ : x k ∈ Metric.ball p (geodesicNormalRadius I M p) :=
      Metric.ball_subset_ball hε_lt_ρ.le hk_ball
    have hpair : (p, x k) ∈ geodesicLogDomainPair I M := by
      obtain ⟨w, hw, hweq⟩ := mem_image_riemannianExp_ball_of_mem_ball hN hxk_ρ
      rw [← hweq]; exact mem_geodesicLogDomainPair_riemannianExp (mem_ball_zero_iff.mp hw)
    let v := bundleLogVec I M p (x k)
    have hv_ne : v ≠ 0 := fun hv0 ↦ hxp ((bundleLogVec_eq_zero_iff hpair).mp hv0).symm
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_norm_lt : ‖v‖ < ε₀ := by
      rw [norm_bundleLogVec_eq_dist hpair, dist_comm]
      exact (Metric.mem_ball.mp hk_ball).trans_le hε_le_ε₀
    refine Or.inl ⟨ε₀, hε₀, hε₀_rad, hconv₀, ‖v‖, hv_norm_pos, hv_norm_lt, ?_⟩
    rw [div_self hv_norm_pos.ne', one_smul, riemannianExp_bundleLogVec hpair]
    exact hx_int k

/-- **Sequential radial-limit characterization of the closed tangent cone**: for a locally
geodesically convex subset `C ⊆ M` and `p ∈ C ∩ closure (interior C)`,
`y ∈ closure (tangentCone I C p)` if and only if `y` is a limit of
`α k • bundleLogVec I M p (x k)` with `x k ∈ interior C`, `x k → p`, and `0 ≤ α k`. -/
theorem mem_closure_tangentCone_iff_exists_tendsto {C : Set M}
    (hC_loc : IsLocallyGeodesicConvex I C) {p : M} (hp : p ∈ C)
    (hp_cl_int : p ∈ closure (interior C)) {y : TangentSpace I p} :
    y ∈ closure (tangentCone I C p) ↔
      ∃ (x : ℕ → M) (α : ℕ → ℝ),
        (∀ k, x k ∈ interior C) ∧
        Tendsto x atTop (𝓝 p) ∧
        (∀ k, 0 ≤ α k) ∧
        Tendsto (fun k ↦ α k • bundleLogVec I M p (x k)) atTop (𝓝 y) :=
  ⟨exists_tendsto_of_mem_closure_tangentCone hp hp_cl_int,
    fun ⟨_, _, hx_int, hx_lim, hα, hlim⟩ ↦
      mem_closure_tangentCone_of_tendsto hC_loc hp hx_int hx_lim hα hlim⟩

/-- Geodesic midpoints of interior points of a strongly geodesically convex set `K` remain in
`interior K` inside a normal ball. -/
private theorem midpoint_mem_interior_of_isStronglyGeodesicConvex {K : Set M}
    (hK : IsStronglyGeodesicConvex I K) {z₁ z₂ : M}
    (hz₁ : z₁ ∈ interior K) (hz₂ : z₂ ∈ interior K)
    (hdist : dist z₁ z₂ < geodesicNormalRadius I M z₁) :
    riemannianExp I M z₁ ((1 / 2 : ℝ) • bundleLogVec I M z₁ z₂) ∈ interior K := by
  let ρ := geodesicNormalRadius I M z₁
  have hρ_pos : 0 < ρ := geodesicNormalRadius_pos z₁
  have hN := isNormalDomain_ball_geodesicNormalRadius (I := I) z₁
  have hpair : (z₁, z₂) ∈ geodesicLogDomainPair I M := by
    obtain ⟨w, hw, hweq⟩ := mem_image_riemannianExp_ball_of_mem_ball hN (Metric.mem_ball'.mpr hdist)
    rw [← hweq]; exact mem_geodesicLogDomainPair_riemannianExp (mem_ball_zero_iff.mp hw)
  let v₀ := bundleLogVec I M z₁ z₂
  have hv₀_norm : ‖v₀‖ < ρ := by rw [norm_bundleLogVec_eq_dist hpair]; exact hdist
  let m := riemannianExp I M z₁ ((1 / 2 : ℝ) • v₀)
  let φ : M → M := fun y ↦ riemannianExp I M z₁ ((2 : ℝ) • bundleLogVec I M z₁ y)
  have hm_half_norm : ‖(1 / 2 : ℝ) • v₀‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [norm_nonneg v₀]
  have hlog_m : bundleLogVec I M z₁ m = (1 / 2 : ℝ) • v₀ :=
    bundleLogVec_riemannianExp hm_half_norm
  have hφ_m : φ m = z₂ := by
    dsimp [φ]
    rw [hlog_m, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
      riemannianExp_bundleLogVec hpair]
  have hdist_m : dist z₁ m < ρ / 2 := by
    have hm_pair : (z₁, m) ∈ geodesicLogDomainPair I M :=
      mem_geodesicLogDomainPair_riemannianExp hm_half_norm
    rw [← norm_bundleLogVec_eq_dist hm_pair, hlog_m, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    linarith [norm_nonneg v₀]
  have hφ_cont : ContinuousAt φ m := by
    have hlog_cont : ContinuousAt (bundleLogVec I M z₁) m :=
      tendsto_bundleLogVec_at_point
        (mem_geodesicLogDomainPair_riemannianExp hm_half_norm) tendsto_id
    have hsmul_cont : ContinuousAt (fun u : TangentSpace I z₁ ↦ (2 : ℝ) • u)
        (bundleLogVec I M z₁ m) :=
      (continuous_const.smul continuous_id).continuousAt
    have hexp_cont : ContinuousAt (riemannianExp I M z₁) ((2 : ℝ) • bundleLogVec I M z₁ m) := by
      have hmem_exp : (2 : ℝ) • bundleLogVec I M z₁ m ∈ Metric.ball (0 : TangentSpace I z₁) ρ := by
        rw [mem_ball_zero_iff, hlog_m, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
        exact hv₀_norm
      exact (contMDiffOn_riemannianExp (I := I) (M := M) (p := z₁)).continuousOn.continuousAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem_exp) hN.subset_expDomain)
    exact (hexp_cont.comp hsmul_cont).comp hlog_cont
  let V : Set M := φ ⁻¹' interior K ∩ Metric.ball z₁ (ρ / 2)
  have hV_nhds : V ∈ 𝓝 m :=
    Filter.inter_mem (hφ_cont.preimage_mem_nhds (isOpen_interior.mem_nhds (hφ_m.symm ▸ hz₂)))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.mpr hdist_m))
  have hV_sub : V ⊆ K := by
    intro y hy
    have hy_ball_ρ : y ∈ Metric.ball z₁ ρ :=
      Metric.ball_subset_ball (by linarith) hy.2
    have hzy_pair : (z₁, y) ∈ geodesicLogDomainPair I M := by
      obtain ⟨w, hw, hweq⟩ := mem_image_riemannianExp_ball_of_mem_ball hN
        (Metric.mem_ball'.mpr (Metric.mem_ball'.mp hy_ball_ρ))
      rw [← hweq]; exact mem_geodesicLogDomainPair_riemannianExp (mem_ball_zero_iff.mp hw)
    have h2vy_norm : ‖(2 : ℝ) • bundleLogVec I M z₁ y‖ < ρ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_bundleLogVec_eq_dist hzy_pair]
      have hd : dist z₁ y < ρ / 2 := Metric.mem_ball'.mp hy.2
      linarith
    have hzw_pair : (z₁, φ y) ∈ geodesicLogDomainPair I M :=
      mem_geodesicLogDomainPair_riemannianExp h2vy_norm
    have hlog_φy : bundleLogVec I M z₁ (φ y) = (2 : ℝ) • bundleLogVec I M z₁ y :=
      bundleLogVec_riemannianExp h2vy_norm
    let u := bundleLogVec I M z₁ (φ y)
    have hu_ball : u ∈ Metric.ball (0 : TangentSpace I z₁) ρ :=
      mem_ball_zero_iff.mpr (by dsimp [u]; rw [hlog_φy]; exact h2vy_norm)
    have hgeo : IsMinimalGeodesicFromTo I (fun t : ℝ ↦ riemannianExp I M z₁ (t • u)) z₁ (φ y) := by
      refine ⟨?_, by simp, ?_, ?_⟩
      · have hmax := (isGeodesicCurveOnFrom_maximalGeodesic z₁ u).isGeodesicCurveOn
        have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M z₁ u := fun t ht ↦
          hN.mem_geodesicInterval hu_ball ht.1 ht.2
        exact (hmax.mono (uniqueDiffOn_Icc zero_lt_one) hsub).congr fun t _ ↦
          riemannianExp_smul z₁ u t
      · simp [u, riemannianExp_bundleLogVec hzw_pair]
      · rw [hN.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl hu_ball]
        simp [u, riemannianExp_bundleLogVec hzw_pair]
    have hmid_mem := (hK.mapsTo_of_isMinimalGeodesicFromTo (interior_subset hz₁)
      (interior_subset hy.1) hgeo) (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
    have hmid_eq : riemannianExp I M z₁ ((1 / 2 : ℝ) • u) = y := by
      dsimp [u]
      rw [hlog_φy, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
        riemannianExp_bundleLogVec hzy_pair]
    dsimp only at hmid_mem
    rwa [hmid_eq] at hmid_mem
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hV_nhds hV_sub)

/-- Closure of `tangentCone I C p` is closed under vector addition when `C` is locally
geodesically convex and `p ∈ C`. -/
theorem add_mem_closure_tangentCone {C : Set M}
    (hC_loc : IsLocallyGeodesicConvex I C) {p : M} (hp : p ∈ C)
    {u₁ u₂ : TangentSpace I p}
    (hu₁ : u₁ ∈ closure (tangentCone I C p)) (hu₂ : u₂ ∈ closure (tangentCone I C p)) :
    u₁ + u₂ ∈ closure (tangentCone I C p) := by
  by_cases hp_int : p ∈ interior C
  · rw [(mem_interior_iff_tangentCone_eq_univ hC_loc hp).mp hp_int, closure_univ]
    exact mem_univ _
  · suffices hbase : ∀ v₁ ∈ tangentCone I C p, ∀ v₂ ∈ tangentCone I C p,
        v₁ + v₂ ∈ closure (tangentCone I C p) by
      have h1 : ∀ v₁ ∈ tangentCone I C p, v₁ + u₂ ∈ closure (tangentCone I C p) := fun v₁ hv₁ ↦ by
        have hcont : Continuous (fun w : TangentSpace I p ↦ v₁ + w) :=
          continuous_const.add continuous_id
        exact closure_minimal (by rintro _ ⟨w, hw, rfl⟩; exact hbase v₁ hv₁ w hw)
          isClosed_closure (image_closure_subset_closure_image hcont ⟨u₂, hu₂, rfl⟩)
      have h2 : Continuous (fun w : TangentSpace I p ↦ w + u₂) := continuous_id.add continuous_const
      have hsub : (fun w ↦ w + u₂) '' closure (tangentCone I C p) ⊆
          closure ((fun w ↦ w + u₂) '' tangentCone I C p) :=
        image_closure_subset_closure_image h2
      have hsub2 : closure ((fun w ↦ w + u₂) '' tangentCone I C p) ⊆
          closure (tangentCone I C p) :=
        closure_minimal (by rintro _ ⟨v₁, hv₁, rfl⟩; exact h1 v₁ hv₁) isClosed_closure
      exact hsub2 (hsub ⟨u₁, hu₁, rfl⟩)
    intro v₁ hv₁ v₂ hv₂
    rcases hv₁ with hv₁_rad | rfl
    · rcases hv₂ with hv₂_rad | rfl
      · have hv₁_ne : v₁ ≠ 0 := by
          rintro rfl; obtain ⟨_, _, _, _, _, _, _, hmem⟩ := hv₁_rad
          exact hp_int (by simpa using hmem)
        have hv₂_ne : v₂ ≠ 0 := by
          rintro rfl; obtain ⟨_, _, _, _, _, _, _, hmem⟩ := hv₂_rad
          exact hp_int (by simpa using hmem)
        obtain ⟨ε₁, hε₁, hε₁_rad, hconv₁, t₁, ht₁_pos, ht₁_lt, hmem₁⟩ := hv₁_rad
        obtain ⟨ε₂, hε₂, hε₂_rad, hconv₂, t₂, ht₂_pos, ht₂_lt, hmem₂⟩ := hv₂_rad
        let ε := min (min ε₁ ε₂) (geodesicNormalRadius I M p / 2)
        have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (half_pos (geodesicNormalRadius_pos p))
        have hε_le₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
        have hε_le₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
        have hε_rad : ENNReal.ofReal ε < convexityRadius I M p :=
          (ENNReal.ofReal_le_ofReal hε_le₁).trans_lt hε₁_rad
        have hε_lt_ρ : ε < geodesicNormalRadius I M p :=
          (min_le_right _ _).trans_lt (half_lt_self (geodesicNormalRadius_pos p))
        have hconv : IsStronglyGeodesicConvex I (C ∩ Metric.ball p ε) := by
          have heq : C ∩ Metric.ball p ε = (C ∩ Metric.ball p ε₁) ∩ Metric.ball p ε := by
            ext x; simp only [mem_inter_iff, Metric.mem_ball]
            exact ⟨fun ⟨hxC, hlt⟩ ↦ ⟨⟨hxC, hlt.trans_le hε_le₁⟩, hlt⟩,
              fun ⟨⟨hxC, _⟩, hlt⟩ ↦ ⟨hxC, hlt⟩⟩
          rw [heq]
          exact hconv₁.inter (isStronglyGeodesicConvex_ball_of_lt_convexityRadius hε hε_rad)
        have hN₁ := isNormalDomain_of_lt_convexityRadius hε₁ hε₁_rad
        have hN₂ := isNormalDomain_of_lt_convexityRadius hε₂ hε₂_rad
        let w₁ : TangentSpace I p := (t₁ / ‖v₁‖) • v₁
        let w₂ : TangentSpace I p := (t₂ / ‖v₂‖) • v₂
        have hw₁_norm : ‖w₁‖ = t₁ := by
          dsimp [w₁]; rw [norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₁_ne)]
        have hw₂_norm : ‖w₂‖ = t₂ := by
          dsimp [w₂]; rw [norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₂_ne)]
        have hw₁_ball : w₁ ∈ Metric.ball (0 : TangentSpace I p) ε₁ := by
          rw [mem_ball_zero_iff, hw₁_norm]; exact ht₁_lt
        have hw₂_ball : w₂ ∈ Metric.ball (0 : TangentSpace I p) ε₂ := by
          rw [mem_ball_zero_iff, hw₂_norm]; exact ht₂_lt
        have hz₁_ball : riemannianExp I M p w₁ ∈ Metric.ball p ε₁ := by
          have hmem : riemannianExp I M p w₁ ∈ Metric.eball p (ENNReal.ofReal ε₁) := by
            rw [← hN₁.image_riemannianExp_ball Subset.rfl]; exact ⟨w₁, hw₁_ball, rfl⟩
          rw [Metric.mem_eball', edist_dist, dist_comm] at hmem
          exact (ENNReal.ofReal_lt_ofReal_iff hε₁).mp hmem
        have hz₂_ball : riemannianExp I M p w₂ ∈ Metric.ball p ε₂ := by
          have hmem : riemannianExp I M p w₂ ∈ Metric.eball p (ENNReal.ofReal ε₂) := by
            rw [← hN₂.image_riemannianExp_ball Subset.rfl]; exact ⟨w₂, hw₂_ball, rfl⟩
          rw [Metric.mem_eball', edist_dist, dist_comm] at hmem
          exact (ENNReal.ofReal_lt_ofReal_iff hε₂).mp hmem
        let s₀ := min (t₁ / ‖v₁‖) (t₂ / ‖v₂‖)
        have hs₀_pos : 0 < s₀ := lt_min (div_pos ht₁_pos (norm_pos_iff.mpr hv₁_ne))
          (div_pos ht₂_pos (norm_pos_iff.mpr hv₂_ne))
        have hq₁_int : ∀ s : ℝ, 0 < s → s ≤ s₀ →
            riemannianExp I M p (s • v₁) ∈ interior C := by
          intro s hs_pos hs_le
          have hseg := riemannianExp_smul_mem_interior_of_mem_interior hp hε₁ hε₁_rad hconv₁
            hmem₁ hz₁_ball (div_pos hs_pos (div_pos ht₁_pos (norm_pos_iff.mpr hv₁_ne)))
            ((div_le_one (div_pos ht₁_pos (norm_pos_iff.mpr hv₁_ne))).mpr
              (hs_le.trans (min_le_left _ _)))
          rw [hN₁.riemannianLog_riemannianExp hw₁_ball] at hseg
          have hdir : (s / (t₁ / ‖v₁‖)) • w₁ = s • v₁ := by
            dsimp [w₁]; rw [smul_smul]; congr 1
            field_simp [ht₁_pos.ne', (norm_ne_zero_iff.mpr hv₁_ne)]
          rwa [hdir] at hseg
        have hq₂_int : ∀ s : ℝ, 0 < s → s ≤ s₀ →
            riemannianExp I M p (s • v₂) ∈ interior C := by
          intro s hs_pos hs_le
          have hseg := riemannianExp_smul_mem_interior_of_mem_interior hp hε₂ hε₂_rad hconv₂
            hmem₂ hz₂_ball (div_pos hs_pos (div_pos ht₂_pos (norm_pos_iff.mpr hv₂_ne)))
            ((div_le_one (div_pos ht₂_pos (norm_pos_iff.mpr hv₂_ne))).mpr
              (hs_le.trans (min_le_right _ _)))
          rw [hN₂.riemannianLog_riemannianExp hw₂_ball] at hseg
          have hdir : (s / (t₂ / ‖v₂‖)) • w₂ = s • v₂ := by
            dsimp [w₂]; rw [smul_smul]; congr 1
            field_simp [ht₂_pos.ne', (norm_ne_zero_iff.mpr hv₂_ne)]
          rwa [hdir] at hseg
        let expP := riemannianExp I M p
        let F : TangentSpace I p × TangentSpace I p → TangentSpace I p := fun w ↦
          bundleLogVec I M p
            (riemannianExp I M (expP w.1)
              ((1 / 2 : ℝ) • bundleLogVec I M (expP w.1) (expP w.2)))
        have hexpP_cont : ContinuousAt expP 0 :=
          (contMDiffOn_riemannianExp (I := I) (M := M) (p := p)).continuousOn.continuousAt
            (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
              (mem_ball_zero_iff.mpr (by rw [norm_zero]; exact geodesicNormalRadius_pos p)))
              (isNormalDomain_ball_geodesicNormalRadius (I := I) p).subset_expDomain)
        have hexpP_0 : expP 0 = p := riemannianExp_zero p
        let U_log := geodesicLogDomainPair I M
        have hU_log_open : IsOpen (U_log : Set (M × M)) := (geodesicLogDomainPair I M).isOpen
        have hpp_mem : (p, p) ∈ U_log := by
          have h0_lt : ‖(0 : TangentSpace I p)‖ < geodesicNormalRadius I M p := by
            rw [norm_zero]; exact geodesicNormalRadius_pos p
          simpa [U_log] using mem_geodesicLogDomainPair_riemannianExp h0_lt
        have hF_mdiff : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p)
            𝓘(ℝ, TangentSpace I p) 2 F (0, 0) := by
          have hexp0_nhds : expDomain (I := I) (p := p) ∈ 𝓝 (0 : TangentSpace I p) :=
            Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
              (mem_ball_zero_iff.mpr (by rw [norm_zero]; exact geodesicNormalRadius_pos p)))
              (isNormalDomain_ball_geodesicNormalRadius (I := I) p).subset_expDomain
          have hfst_md : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p)
              𝓘(ℝ, TangentSpace I p) 2
              (fun w : TangentSpace I p × TangentSpace I p ↦ w.1) (0, 0) :=
            (ContinuousLinearMap.fst ℝ (TangentSpace I p)
              (TangentSpace I p)).contDiff.contMDiff.contMDiffAt
          have hsnd_md : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p)
              𝓘(ℝ, TangentSpace I p) 2
              (fun w : TangentSpace I p × TangentSpace I p ↦ w.2) (0, 0) :=
            (ContinuousLinearMap.snd ℝ (TangentSpace I p)
              (TangentSpace I p)).contDiff.contMDiff.contMDiffAt
          have hexp_at2 : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I 2 (riemannianExp I M p) 0 :=
            ((contMDiffOn_riemannianExp (I := I) (M := M) (p := p)).contMDiffAt hexp0_nhds).of_le
              (by simp)
          have hexp1 : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p) I 2
              (fun w : TangentSpace I p × TangentSpace I p ↦ expP w.1) (0, 0) :=
            hexp_at2.comp (0, 0) hfst_md
          have hexp2 : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p) I 2
              (fun w : TangentSpace I p × TangentSpace I p ↦ expP w.2) (0, 0) :=
            hexp_at2.comp (0, 0) hsnd_md
          have hpair_md : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p)
              (I.prod I) 2
              (fun w : TangentSpace I p × TangentSpace I p ↦ (expP w.1, expP w.2)) (0, 0) :=
            hexp1.prodMk hexp2
          have hblog_at : ContMDiffAt (I.prod I) I.tangent 2 (bundleLog I M) (p, p) :=
            ((contMDiffOn_bundleLog (I := I) (M := M)).contMDiffAt
              (hU_log_open.mem_nhds hpp_mem)).of_le (WithTop.coe_le_coe.mpr le_top)
          have hblog_comp : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p) I.tangent 2
              (fun w : TangentSpace I p × TangentSpace I p ↦
                bundleLog I M (expP w.1, expP w.2)) (0, 0) := by
            have h0_pair : (expP (0 : TangentSpace I p), expP (0 : TangentSpace I p)) = (p, p) := by
              simp [expP]
            exact (h0_pair ▸ hblog_at).comp (0, 0) hpair_md
          let triv := trivializationAt E (TangentSpace I) p
          have hp_base : p ∈ triv.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
          have h0_src : TotalSpace.mk' E p (0 : TangentSpace I p) ∈ triv.source :=
            triv.mem_source.mpr hp_base
          have hblog0 : bundleLog I M (expP (0 : TangentSpace I p), expP (0 : TangentSpace I p)) =
              TotalSpace.mk' E p 0 := by
            dsimp [expP]
            rw [riemannianExp_zero, ← totalSpace_mk_bundleLogVec hpp_mem, bundleLogVec_self]
          have htriv_at : ContMDiffAt I.tangent (I.prod 𝓘(ℝ, E)) 2 triv
              (TotalSpace.mk' E p 0) :=
            (triv.contMDiffOn.contMDiffAt (triv.open_source.mem_nhds h0_src)).of_le
              (WithTop.coe_le_coe.mpr le_top)
          have htriv_blog : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p)
              (I.prod 𝓘(ℝ, E)) 2
              (fun w : TangentSpace I p × TangentSpace I p ↦
                triv (bundleLog I M (expP w.1, expP w.2))) (0, 0) :=
            (hblog0 ▸ htriv_at).comp (0, 0) hblog_comp
          have htriv_half : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p)
              (I.prod 𝓘(ℝ, E)) 2
              (fun w : TangentSpace I p × TangentSpace I p ↦
                ((triv (bundleLog I M (expP w.1, expP w.2))).1,
                  (1 / 2 : ℝ) • (triv (bundleLog I M (expP w.1, expP w.2))).2)) (0, 0) :=
            ((contMDiffAt_fst (n := 2)).comp (0, 0) htriv_blog).prodMk
              ((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E).contDiff.contMDiff.contMDiffAt).comp
                (0, 0) ((contMDiffAt_snd (n := 2)).comp (0, 0) htriv_blog))
          have h0_tgt : ((triv (TotalSpace.mk' E p 0)).1,
              (1 / 2 : ℝ) • (triv (TotalSpace.mk' E p 0)).2) ∈ triv.target := by
            rw [triv.mem_target, triv.coe_fst h0_src]
            exact hp_base
          have htriv_symm_at : ContMDiffAt (I.prod 𝓘(ℝ, E)) I.tangent 2
              triv.toOpenPartialHomeomorph.symm
              ((triv (TotalSpace.mk' E p 0)).1,
                (1 / 2 : ℝ) • (triv (TotalSpace.mk' E p 0)).2) :=
            (triv.contMDiffOn_symm (n := 2)).contMDiffAt (triv.open_target.mem_nhds h0_tgt)
          let midTB : TangentSpace I p × TangentSpace I p → TangentBundle I M := fun w ↦
            TotalSpace.mk' E (expP w.1)
              ((1 / 2 : ℝ) • bundleLogVec I M (expP w.1) (expP w.2))
          have hmidTB_md : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p)
              I.tangent 2 midTB (0, 0) := by
            have hcomp := (hblog0 ▸ htriv_symm_at).comp (0, 0) htriv_half
            have hev_pair : ∀ᶠ w in 𝓝 ((0 : TangentSpace I p), (0 : TangentSpace I p)),
                (expP w.1, expP w.2) ∈ geodesicLogDomainPair I M := by
              have hcont_p : ContinuousAt
                  (fun w : TangentSpace I p × TangentSpace I p ↦ (expP w.1, expP w.2)) (0, 0) :=
                hpair_md.continuousAt
              have h0_p : (expP (0 : TangentSpace I p), expP (0 : TangentSpace I p)) ∈
                  geodesicLogDomainPair I M := by
                rw [hexpP_0]
                exact hpp_mem
              exact hcont_p.preimage_mem_nhds (hU_log_open.mem_nhds h0_p)
            have hev_base : ∀ᶠ w in 𝓝 ((0 : TangentSpace I p), (0 : TangentSpace I p)),
                expP w.1 ∈ triv.baseSet :=
              hexp1.continuousAt.preimage_mem_nhds
                (triv.open_baseSet.mem_nhds (by rwa [hexpP_0]))
            refine hcomp.congr_of_eventuallyEq ?_
            filter_upwards [hev_pair, hev_base] with w hw_pair hw_base
            dsimp only [Function.comp_apply, midTB]
            set u := bundleLog I M (expP w.1, expP w.2)
            have hu_proj : u.proj = expP w.1 := bundleLog_proj hw_pair
            have hu_src : u ∈ triv.source := triv.mem_source.mpr (hu_proj.symm ▸ hw_base)
            have hu_fst : (triv u).1 = expP w.1 := (triv.coe_fst hu_src).trans hu_proj
            have hu_vec : u = TotalSpace.mk' E (expP w.1)
                (bundleLogVec I M (expP w.1) (expP w.2)) :=
              (totalSpace_mk_bundleLogVec hw_pair).symm
            have hu_snd : (triv u).2 = triv.continuousLinearEquivAt ℝ (expP w.1) hw_base
                (bundleLogVec I M (expP w.1) (expP w.2)) := by
              rw [hu_vec]
              exact (congr_fun (triv.continuousLinearEquivAt_apply ℝ (expP w.1) hw_base)
                (bundleLogVec I M (expP w.1) (expP w.2))).symm
            have hz_src : TotalSpace.mk' E (expP w.1)
                ((1 / 2 : ℝ) • bundleLogVec I M (expP w.1) (expP w.2)) ∈ triv.source :=
              triv.mem_source.mpr hw_base
            rw [hu_fst, hu_snd, ← map_smul]
            refine (triv.symm_apply_apply hz_src).symm.trans ?_
            congr 1
          have hmidTB0 : midTB (0, 0) = TotalSpace.mk' E p 0 := by
            dsimp [midTB]
            rw [hexpP_0, bundleLogVec_self, smul_zero]
          have hmem_flow0 : (TotalSpace.mk' E p (0 : TangentSpace I p), (1 : ℝ)) ∈
              geodesicFlowDomain I M := by
            rw [mem_geodesicFlowDomain_iff, one_smul]
            exact zeroSection_mem_geodesicExpDomainBundle p
          have hflow_at : ContMDiffAt I.tangent I 2
              (fun z : TangentBundle I M ↦ (geodesicFlow I M (z, 1)).proj)
              (TotalSpace.mk' E p 0) := by
            have hfl := (WithTop.coe_ofNat (n := 2) (α := ℕ∞)) ▸
              (((contMDiffOn_geodesicFlow (I := I) (M := M)).contMDiffAt
                ((geodesicFlowDomain I M).isOpen.mem_nhds hmem_flow0)).of_le
                (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
            have hfl1 : ContMDiffAt I.tangent I.tangent 2
                (fun z : TangentBundle I M ↦ geodesicFlow I M (z, 1)) (TotalSpace.mk' E p 0) :=
              hfl.comp (TotalSpace.mk' E p 0) (contMDiffAt_id.prodMk contMDiffAt_const)
            have hproj : ContMDiffAt I.tangent I 2
                (Bundle.TotalSpace.proj : TangentBundle I M → M)
                (geodesicFlow I M (TotalSpace.mk' E p 0, 1)) :=
              (contMDiff_proj (IB := I) (F := E)
                (E := fun x : M ↦ TangentSpace I x)).contMDiffAt
            exact hproj.comp (TotalSpace.mk' E p 0) hfl1
          have hmidM_md : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p) I 2
              (fun w ↦ riemannianExp I M (expP w.1)
                ((1 / 2 : ℝ) • bundleLogVec I M (expP w.1) (expP w.2))) (0, 0) := by
            have hcomp := (hmidTB0 ▸ hflow_at).comp (0, 0) hmidTB_md
            have hev_dom : ∀ᶠ w in 𝓝 ((0 : TangentSpace I p), (0 : TangentSpace I p)),
                (midTB w, (1 : ℝ)) ∈ geodesicFlowDomain I M := by
              have hcont_pair : ContinuousAt
                  (fun w : TangentSpace I p × TangentSpace I p ↦ (midTB w, (1 : ℝ))) (0, 0) :=
                hmidTB_md.continuousAt.prodMk continuousAt_const
              have h0_mem : (midTB (0, 0), (1 : ℝ)) ∈ geodesicFlowDomain I M := by
                rwa [hmidTB0]
              exact hcont_pair.preimage_mem_nhds ((geodesicFlowDomain I M).isOpen.mem_nhds h0_mem)
            refine hcomp.congr_of_eventuallyEq ?_
            filter_upwards [hev_dom] with w hw
            dsimp only [Function.comp_apply]
            rw [geodesicFlow_proj hw]
            dsimp [midTB]
            rw [one_smul]
          have houter_pair : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p) (I.prod I) 2
              (fun w ↦ (p, riemannianExp I M (expP w.1)
                ((1 / 2 : ℝ) • bundleLogVec I M (expP w.1) (expP w.2)))) (0, 0) :=
            contMDiffAt_const.prodMk hmidM_md
          have h0_outer : (p, riemannianExp I M (expP (0 : TangentSpace I p))
              ((1 / 2 : ℝ) • bundleLogVec I M (expP (0 : TangentSpace I p))
                (expP (0 : TangentSpace I p)))) = (p, p) := by
            rw [bundleLogVec_self, smul_zero, riemannianExp_zero, hexpP_0]
          have houter_blog : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p) I.tangent 2
              (fun w ↦ bundleLog I M (p, riemannianExp I M (expP w.1)
                ((1 / 2 : ℝ) • bundleLogVec I M (expP w.1) (expP w.2)))) (0, 0) :=
            (h0_outer ▸ hblog_at).comp (0, 0) houter_pair
          have htriv_outer : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p)
              (I.prod 𝓘(ℝ, E)) 2
              (fun w ↦ triv (bundleLog I M (p, riemannianExp I M (expP w.1)
                ((1 / 2 : ℝ) • bundleLogVec I M (expP w.1) (expP w.2))))) (0, 0) := by
            have h0 : bundleLog I M (p, riemannianExp I M (expP (0 : TangentSpace I p))
                ((1 / 2 : ℝ) • bundleLogVec I M (expP (0 : TangentSpace I p))
                  (expP (0 : TangentSpace I p)))) = TotalSpace.mk' E p 0 := by
              rw [(Prod.mk.inj h0_outer).2]
              simpa [hexpP_0] using hblog0
            exact (h0 ▸ htriv_at).comp (0, 0) houter_blog
          let e : TangentSpace I p ≃L[ℝ] E :=
            (triv.continuousLinearEquivAt ℝ p hp_base).toContinuousLinearEquiv
          have hfrom_lin : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p) 2 e.symm
              ((triv (bundleLog I M (p, riemannianExp I M (expP (0 : TangentSpace I p))
                ((1 / 2 : ℝ) • bundleLogVec I M (expP (0 : TangentSpace I p))
                  (expP (0 : TangentSpace I p)))))).2) :=
            e.symm.contDiff.contMDiff.contMDiffAt
          have hcomp_F := hfrom_lin.comp (0, 0)
            ((contMDiffAt_snd (n := 2)).comp (0, 0) htriv_outer)
          have hev_outer : ∀ᶠ w in 𝓝 ((0 : TangentSpace I p), (0 : TangentSpace I p)),
              (p, riemannianExp I M (expP w.1)
                ((1 / 2 : ℝ) • bundleLogVec I M (expP w.1) (expP w.2))) ∈
                geodesicLogDomainPair I M := by
            have h0 : (p, riemannianExp I M (expP (0 : TangentSpace I p))
                ((1 / 2 : ℝ) • bundleLogVec I M (expP (0 : TangentSpace I p))
                  (expP (0 : TangentSpace I p)))) ∈ geodesicLogDomainPair I M := by
              rw [(Prod.mk.inj h0_outer).2]
              exact hpp_mem
            exact houter_pair.continuousAt.preimage_mem_nhds (hU_log_open.mem_nhds h0)
          refine hcomp_F.congr_of_eventuallyEq ?_
          filter_upwards [hev_outer] with w hw
          dsimp only [Function.comp_apply, F]
          set q := riemannianExp I M (expP w.1)
            ((1 / 2 : ℝ) • bundleLogVec I M (expP w.1) (expP w.2))
          have hbl_eq : bundleLog I M (p, q) =
              TotalSpace.mk' E p (bundleLogVec I M p q) :=
            (totalSpace_mk_bundleLogVec hw).symm
          have hsnd_eq : (triv (bundleLog I M (p, q))).2 = e (bundleLogVec I M p q) := by
            rw [hbl_eq]
            exact (congr_fun (triv.continuousLinearEquivAt_apply ℝ p hp_base)
              (bundleLogVec I M p q)).symm
          rw [hsnd_eq, e.symm_apply_apply]
        have hex_fderiv : ∃ DF0 : (TangentSpace I p × TangentSpace I p) →L[ℝ] TangentSpace I p,
            HasFDerivAt F DF0 (0, 0) := by
          let b := stdOrthonormalBasis ℝ (TangentSpace I p)
          let e : TangentSpace I p ≃L[ℝ]
              EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) :=
            b.repr.toContinuousLinearEquiv
          let eProd := e.prodCongr e
          let FV : EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) ×
              EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) →
              EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) :=
            fun z ↦ e (F (eProd.symm z))
          have hFV_md : ContMDiffAt
              𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) ×
                EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))))
              𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p)))) 2 FV (0, 0) := by
            have he_md : ContMDiffAt 𝓘(ℝ, TangentSpace I p)
                𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p)))) 2 e
                (F (eProd.symm (0, 0))) :=
              e.contDiff.contMDiff.contMDiffAt
            have heProd_md : ContMDiffAt
                𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) ×
                  EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))))
                𝓘(ℝ, TangentSpace I p × TangentSpace I p) 2 eProd.symm (0, 0) :=
              eProd.symm.contDiff.contMDiff.contMDiffAt
            have hF_mdiff' : ContMDiffAt 𝓘(ℝ, TangentSpace I p × TangentSpace I p)
                𝓘(ℝ, TangentSpace I p) 2 F (eProd.symm (0, 0)) :=
              (map_zero eProd.symm).symm ▸ hF_mdiff
            exact he_md.comp (0, 0) (hF_mdiff'.comp (0, 0) heProd_md)
          have hFV_fd : HasFDerivAt FV
              (mfderiv
                𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) ×
                  EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))))
                𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))))
                FV (0, 0)) (0, 0) :=
            hasMFDerivAt_iff_hasFDerivAt.mp (hFV_md.mdifferentiableAt two_ne_zero).hasMFDerivAt
          let DFV : (EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) ×
              EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p)))) →L[ℝ]
              EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) :=
            mfderiv
              𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) ×
                EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))))
              𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))))
              FV (0, 0)
          let DF0 : (TangentSpace I p × TangentSpace I p) →L[ℝ] TangentSpace I p :=
            e.symm.toContinuousLinearMap.comp (DFV.comp eProd.toContinuousLinearMap)
          refine ⟨DF0, hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
          have ho1 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hFV_fd).comp_tendsto
            ((eProd.continuous.tendsto (0, 0)).trans (by simp))
          have ho2 := e.symm.toContinuousLinearMap.isBigO_comp
            (fun w ↦ FV ((0, 0) + eProd w) - FV (0, 0) - DFV (eProd w))
            (𝓝 ((0 : TangentSpace I p), (0 : TangentSpace I p)))
          have ho3 := ho2.trans_isLittleO
            (ho1.trans_isBigO (eProd.toContinuousLinearMap.isBigO_id _))
          refine ho3.congr' (Eventually.of_forall fun w ↦ ?_) EventuallyEq.rfl
          dsimp [FV, DF0, eProd]
          simp only [zero_add, ContinuousLinearEquiv.symm_apply_apply, map_zero, map_sub]
          rw [show ((0 : TangentSpace I p), (0 : TangentSpace I p)) + w = w from
            Prod.ext (zero_add w.1) (zero_add w.2)]
          rfl
        obtain ⟨DF0, hF_fderiv⟩ := hex_fderiv
        have hρ_cont : ContinuousAt (geodesicNormalRadius I M) p :=
          (continuous_geodesicNormalRadius (I := I) (M := M)).continuousAt
        have hρ_p : 0 < geodesicNormalRadius I M p := geodesicNormalRadius_pos p
        have hF_axis1 : ∀ᶠ v in 𝓝 (0 : TangentSpace I p), F (v, 0) = (1 / 2 : ℝ) • v := by
          have hnorm0 : Tendsto (fun v : TangentSpace I p ↦ ‖v‖) (𝓝 0) (𝓝 0) := by
            have h := continuous_norm.tendsto (0 : TangentSpace I p)
            rwa [norm_zero] at h
          have hρ_exp_cont : ContinuousAt
              (fun v : TangentSpace I p ↦ geodesicNormalRadius I M (expP v)) 0 := by
            have h1 : ContinuousAt (geodesicNormalRadius I M) (expP 0) := by
              rwa [hexpP_0]
            exact h1.comp hexpP_cont
          have hρ_exp0 : Tendsto (fun v : TangentSpace I p ↦ geodesicNormalRadius I M (expP v))
              (𝓝 0) (𝓝 (geodesicNormalRadius I M p)) := by
            have h := hρ_exp_cont.tendsto
            rwa [hexpP_0] at h
          have hev_norm : ∀ᶠ v in 𝓝 (0 : TangentSpace I p),
              ‖v‖ < geodesicNormalRadius I M p / 2 ∧
              geodesicNormalRadius I M p / 2 < geodesicNormalRadius I M (expP v) :=
            (hnorm0.eventually (gt_mem_nhds (half_pos hρ_p))).and
              (hρ_exp0.eventually (lt_mem_nhds (half_lt_self hρ_p)))
          filter_upwards [hev_norm] with v ⟨hv_lt, hρ_v⟩
          have hv_lt_ρ : ‖v‖ < geodesicNormalRadius I M p :=
            hv_lt.trans (half_lt_self hρ_p)
          have hpair_vp : (expP v, p) ∈ geodesicLogDomainPair I M := by
            have hN_expv := isNormalDomain_ball_geodesicNormalRadius (I := I) (expP v)
            have hdist_vp : dist (expP v) p < geodesicNormalRadius I M (expP v) := by
              rw [dist_comm]
              have hpair_pv := mem_geodesicLogDomainPair_riemannianExp hv_lt_ρ
              rw [← norm_bundleLogVec_eq_dist hpair_pv, bundleLogVec_riemannianExp hv_lt_ρ]
              exact hv_lt.trans hρ_v
            obtain ⟨w, hw, hweq⟩ := mem_image_riemannianExp_ball_of_mem_ball hN_expv
              (Metric.mem_ball'.mpr hdist_vp)
            rw [← hweq]
            exact mem_geodesicLogDomainPair_riemannianExp (mem_ball_zero_iff.mp hw)
          let z_vp := TotalSpace.mk' E (expP v) (bundleLogVec I M (expP v) p)
          have hz_vp_mem : z_vp ∈ geodesicExpDomainBundle I M :=
            mem_geodesicExpDomainBundle_iff.mpr (norm_bundleLogVec_lt_geodesicNormalRadius hpair_vp)
          let rev : ℝ → M := fun t ↦ expP ((1 - t) • v)
          have hN_p := isNormalDomain_ball_geodesicNormalRadius (I := I) p
          have h0_int : (0 : ℝ) ∈ geodesicInterval I M p v :=
            hN_p.mem_geodesicInterval (mem_ball_zero_iff.mpr hv_lt_ρ) le_rfl zero_le_one
          have h1_int : (1 : ℝ) ∈ geodesicInterval I M p v :=
            hN_p.mem_geodesicInterval (mem_ball_zero_iff.mpr hv_lt_ρ) zero_le_one le_rfl
          have hrev_geo : IsGeodesicCurveOn I rev (Icc 0 1) := by
            obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
              Metric.mem_nhds_iff.mp (isOpen_geodesicInterval.mem_nhds h0_int)
            obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
              Metric.mem_nhds_iff.mp (isOpen_geodesicInterval.mem_nhds h1_int)
            let δ := min δ₀ δ₁
            have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
            have hmax := (isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn
            have hmax_oo : IsGeodesicCurveOn I (maximalGeodesic I M p v) (Ioo (-δ) (1 + δ)) := by
              refine hmax.mono (uniqueDiffOn_Ioo _ _) fun s hs ↦ ?_
              by_cases hs0 : s < 0
              · exact hδ₀_sub (Metric.mem_ball.mpr (by
                  rw [Real.dist_eq, sub_zero, abs_of_neg hs0]; linarith [hs.1, min_le_left δ₀ δ₁]))
              · push Not at hs0
                by_cases hs1 : s ≤ 1
                · exact hN_p.mem_geodesicInterval (mem_ball_zero_iff.mpr hv_lt_ρ) hs0 hs1
                · push Not at hs1
                  exact hδ₁_sub (Metric.mem_ball.mpr (by
                    rw [Real.dist_eq, abs_of_pos (by linarith)]
                    linarith [hs.2, min_le_right δ₀ δ₁]))
            have hshift := hmax_oo.isGeodesicCurveOnFrom_comp_add_const
              (by constructor <;> linarith : (1 : ℝ) ∈ Ioo (-δ) (1 + δ))
            have hneg := hshift.comp_mul_left (-1) (uniqueDiffOn_Icc zero_lt_one)
              (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩) ⟨le_rfl, zero_le_one⟩
            exact hneg.isGeodesicCurveOn.congr fun t _ ↦ by
              dsimp [rev, expP]; rw [← riemannianExp_smul]; ring_nf
          have hrev_len : pathELength I rev 0 1 = edist (expP v) p := by
            have h1 := hN_p.pathELength_riemannianExp_smul_eq_edist_of_mem_ball
              (Subset.rfl : Metric.ball (0 : TangentSpace I p) (geodesicNormalRadius I M p) ⊆ _)
              (mem_ball_zero_iff.mpr hv_lt_ρ)
            have hcongr_rev : EqOn (fun t : ℝ ↦ rev (1 - t))
                (fun t : ℝ ↦ expP (t • v)) (Icc 0 1) := fun t _ ↦ by
              dsimp [rev]; rw [sub_sub_cancel]
            have hflip : pathELength I (fun t : ℝ ↦ rev (1 - t)) 0 1 = pathELength I rev 0 1 := by
              have := Manifold.pathELength_comp_of_antitoneOn (I := I) (γ := rev)
                (f := fun t : ℝ ↦ 1 - t) (a := 0) (b := 1) zero_le_one
                (fun a _ b _ hab ↦ by linarith) (by fun_prop)
                (by simpa using hrev_geo.mdifferentiableOn)
              change pathELength I (rev ∘ fun t : ℝ ↦ 1 - t) 0 1 = pathELength I rev 0 1
              simpa using this
            rw [← hflip, pathELength_congr hcongr_rev, h1, edist_comm]
          have hmid_eq := eqOn_riemannianExp_smul_of_mem_geodesicExpDomainBundle hz_vp_mem
            hrev_geo (by dsimp [rev]; rw [sub_zero, one_smul])
            ((by dsimp [rev, expP]; rw [sub_self, zero_smul, riemannianExp_zero] : rev 1 = p).trans
              (riemannianExp_bundleLogVec hpair_vp).symm)
            (hrev_len.trans (by rw [riemannianExp_bundleLogVec hpair_vp]))
            (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
          dsimp only at hmid_eq
          dsimp [F]
          rw [hexpP_0, ← hmid_eq]
          dsimp [rev]
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          exact bundleLogVec_riemannianExp (by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [norm_nonneg v])
        have hF_axis2 : ∀ᶠ v in 𝓝 (0 : TangentSpace I p), F (0, v) = (1 / 2 : ℝ) • v := by
          have hnorm0 : Tendsto (fun v : TangentSpace I p ↦ ‖v‖) (𝓝 0) (𝓝 0) := by
            have h := continuous_norm.tendsto (0 : TangentSpace I p)
            rwa [norm_zero] at h
          have hev_norm : ∀ᶠ v in 𝓝 (0 : TangentSpace I p), ‖v‖ < geodesicNormalRadius I M p :=
            hnorm0.eventually (gt_mem_nhds hρ_p)
          filter_upwards [hev_norm] with v hv_lt
          dsimp [F]
          rw [hexpP_0, bundleLogVec_riemannianExp hv_lt]
          exact bundleLogVec_riemannianExp (by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [norm_nonneg v])
        have hderiv1 : DF0 (v₁, 0) = (1 / 2 : ℝ) • v₁ := by
          have hlin1 : HasFDerivAt (fun t : ℝ ↦ (t • v₁, (0 : TangentSpace I p)))
              (((ContinuousLinearMap.id ℝ ℝ).smulRight v₁).prod
                (0 : ℝ →L[ℝ] TangentSpace I p)) 0 :=
            ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v₁).prodMk
              (hasFDerivAt_const (0 : TangentSpace I p) (0 : ℝ))
          have hF_fderiv1 :
              HasFDerivAt F DF0 ((0 : ℝ) • v₁, (0 : TangentSpace I p)) := by
            simpa using hF_fderiv
          have hcomp1 : HasDerivAt (fun t : ℝ ↦ F (t • v₁, 0))
              (DF0 (v₁, 0)) 0 := by
            have h := (hF_fderiv1.comp (0 : ℝ) hlin1).hasDerivAt
            dsimp at h
            rw [one_smul, zero_apply] at h
            exact h
          have hcomp2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) • (t • v₁))
              ((1 / 2 : ℝ) • v₁) 0 := by
            have h := (hasDerivAt_id (0 : ℝ)).smul_const ((1 / 2 : ℝ) • v₁)
            rw [one_smul] at h
            refine h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
            dsimp
            rw [smul_smul, mul_comm, ← smul_smul]
          have hev_eq : (fun t : ℝ ↦ F (t • v₁, 0)) =ᶠ[𝓝 0]
              (fun t : ℝ ↦ (1 / 2 : ℝ) • (t • v₁)) := by
            have hlim0 : Tendsto (fun t : ℝ ↦ t • v₁) (𝓝 0) (𝓝 0) := by
              have h := (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v₁
              rwa [zero_smul] at h
            filter_upwards [hlim0.eventually hF_axis1] with t ht
            exact ht
          exact (hcomp1.congr_of_eventuallyEq hev_eq.symm).unique hcomp2
        have hderiv2 : DF0 (0, v₂) = (1 / 2 : ℝ) • v₂ := by
          have hlin2 : HasFDerivAt (fun t : ℝ ↦ ((0 : TangentSpace I p), t • v₂))
              ((0 : ℝ →L[ℝ] TangentSpace I p).prod
                ((ContinuousLinearMap.id ℝ ℝ).smulRight v₂)) 0 :=
            (hasFDerivAt_const (0 : TangentSpace I p) (0 : ℝ)).prodMk
              ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v₂)
          have hF_fderiv2 :
              HasFDerivAt F DF0 ((0 : TangentSpace I p), (0 : ℝ) • v₂) := by
            simpa using hF_fderiv
          have hcomp1 : HasDerivAt (fun t : ℝ ↦ F (0, t • v₂))
              (DF0 (0, v₂)) 0 := by
            have h := (hF_fderiv2.comp (0 : ℝ) hlin2).hasDerivAt
            dsimp at h
            rw [zero_apply, one_smul] at h
            exact h
          have hcomp2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) • (t • v₂))
              ((1 / 2 : ℝ) • v₂) 0 := by
            have h := (hasDerivAt_id (0 : ℝ)).smul_const ((1 / 2 : ℝ) • v₂)
            rw [one_smul] at h
            refine h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
            dsimp
            rw [smul_smul, mul_comm, ← smul_smul]
          have hev_eq : (fun t : ℝ ↦ F (0, t • v₂)) =ᶠ[𝓝 0]
              (fun t : ℝ ↦ (1 / 2 : ℝ) • (t • v₂)) := by
            have hlim0 : Tendsto (fun t : ℝ ↦ t • v₂) (𝓝 0) (𝓝 0) := by
              have h := (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v₂
              rwa [zero_smul] at h
            filter_upwards [hlim0.eventually hF_axis2] with t ht
            exact ht
          exact (hcomp1.congr_of_eventuallyEq hev_eq.symm).unique hcomp2
        have hderiv_sum : DF0 (v₁, v₂) = (1 / 2 : ℝ) • (v₁ + v₂) := by
          have hsplit : (v₁, v₂) = (v₁, (0 : TangentSpace I p)) + ((0 : TangentSpace I p), v₂) := by
            simp
          rw [hsplit, map_add, hderiv1, hderiv2, smul_add]
        have hF0 : F (0, 0) = 0 := by
          dsimp [F]
          rw [hexpP_0, bundleLogVec_self, smul_zero, riemannianExp_zero, bundleLogVec_self]
        have hslope : Tendsto (fun s : ℝ ↦ (2 / s) • F (s • v₁, s • v₂))
            (𝓝[>] 0) (𝓝 (v₁ + v₂)) := by
          have hlin_diag : HasFDerivAt (fun s : ℝ ↦ (s • v₁, s • v₂))
              (((ContinuousLinearMap.id ℝ ℝ).smulRight v₁).prod
                ((ContinuousLinearMap.id ℝ ℝ).smulRight v₂)) 0 :=
            ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v₁).prodMk
              ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v₂)
          have hF_fderiv' :
              HasFDerivAt F DF0 ((0 : ℝ) • v₁, (0 : ℝ) • v₂) := by
            simpa using hF_fderiv
          have hcomp : HasDerivAt (fun s : ℝ ↦ F (s • v₁, s • v₂))
              ((1 / 2 : ℝ) • (v₁ + v₂)) 0 := by
            rw [← hderiv_sum]
            have h := (hF_fderiv'.comp (0 : ℝ) hlin_diag).hasDerivAt
            dsimp at h
            rw [one_smul, one_smul] at h
            exact h
          have hsl := hcomp.tendsto_slope_zero
          simp only [zero_smul, hF0, sub_zero, zero_add] at hsl
          have h2sl : Tendsto (fun s : ℝ ↦ (2 : ℝ) • (s⁻¹ • F (s • v₁, s • v₂)))
              (𝓝[≠] 0) (𝓝 ((2 : ℝ) • ((1 / 2 : ℝ) • (v₁ + v₂)))) :=
            hsl.const_smul (2 : ℝ)
          rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2sl
          refine (h2sl.mono_left (nhdsWithin_mono (0 : ℝ)
            (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ (hx : 0 < _) ↦ ne_of_gt hx))).congr
            fun s ↦ ?_
          rw [smul_smul, div_eq_mul_inv]
        let s : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
        have hs_pos : ∀ k, 0 < s k := fun k ↦ by dsimp [s]; positivity
        have hs_zero : Tendsto s atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hs_nhds : Tendsto s atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hs_zero (Eventually.of_forall fun k ↦ hs_pos k)
        have hseq_lim : Tendsto (fun k ↦ (2 / s k) • F (s k • v₁, s k • v₂))
            atTop (𝓝 (v₁ + v₂)) :=
          hslope.comp hs_nhds
        have hev_s₀ : ∀ᶠ k in atTop, s k ≤ s₀ :=
          hs_zero.eventually (ge_mem_nhds hs₀_pos)
        have hq₁_lim : Tendsto (fun k ↦ expP (s k • v₁)) atTop (𝓝 p) := by
          have h0 : Tendsto (fun k ↦ s k • v₁) atTop (𝓝 0) := by
            simpa using hs_zero.smul_const v₁
          have h1 : Tendsto (fun k ↦ expP (s k • v₁)) atTop (𝓝 (expP 0)) :=
            hexpP_cont.tendsto.comp h0
          rwa [hexpP_0] at h1
        have hq₂_lim : Tendsto (fun k ↦ expP (s k • v₂)) atTop (𝓝 p) := by
          have h0 : Tendsto (fun k ↦ s k • v₂) atTop (𝓝 0) := by
            simpa using hs_zero.smul_const v₂
          have h1 : Tendsto (fun k ↦ expP (s k • v₂)) atTop (𝓝 (expP 0)) :=
            hexpP_cont.tendsto.comp h0
          rwa [hexpP_0] at h1
        have hev_ball₁ : ∀ᶠ k in atTop, expP (s k • v₁) ∈ Metric.ball p ε :=
          hq₁_lim.eventually (Metric.ball_mem_nhds p hε)
        have hev_ball₂ : ∀ᶠ k in atTop, expP (s k • v₂) ∈ Metric.ball p ε :=
          hq₂_lim.eventually (Metric.ball_mem_nhds p hε)
        have hev_dist12 : ∀ᶠ k in atTop,
            dist (expP (s k • v₁)) (expP (s k • v₂)) <
              geodesicNormalRadius I M (expP (s k • v₁)) := by
          have hlim_sub : Tendsto (fun k ↦
              geodesicNormalRadius I M (expP (s k • v₁)) -
                dist (expP (s k • v₁)) (expP (s k • v₂)))
              atTop (𝓝 (geodesicNormalRadius I M p - dist p p)) :=
            (hρ_cont.tendsto.comp hq₁_lim).sub (hq₁_lim.dist hq₂_lim)
          rw [dist_self, sub_zero] at hlim_sub
          filter_upwards [hlim_sub.eventually (lt_mem_nhds hρ_p)] with k hk
          linarith
        refine mem_closure_of_tendsto hseq_lim ?_
        filter_upwards [hev_s₀, hev_ball₁, hev_ball₂, hev_dist12] with k hk_s₀ hk_b₁ hk_b₂ hk_d12
        have hq₁_mem_int : expP (s k • v₁) ∈ interior (C ∩ Metric.ball p ε) := by
          rw [interior_inter, Metric.isOpen_ball.interior_eq]
          exact ⟨hq₁_int (s k) (hs_pos k) hk_s₀, hk_b₁⟩
        have hq₂_mem_int : expP (s k • v₂) ∈ interior (C ∩ Metric.ball p ε) := by
          rw [interior_inter, Metric.isOpen_ball.interior_eq]
          exact ⟨hq₂_int (s k) (hs_pos k) hk_s₀, hk_b₂⟩
        have hmid_int := midpoint_mem_interior_of_isStronglyGeodesicConvex hconv
          hq₁_mem_int hq₂_mem_int hk_d12
        rw [interior_inter, Metric.isOpen_ball.interior_eq] at hmid_int
        let m_k := riemannianExp I M (expP (s k • v₁))
          ((1 / 2 : ℝ) • bundleLogVec I M (expP (s k • v₁)) (expP (s k • v₂)))
        refine smul_mem_tangentCone ?_ (by positivity)
        by_cases hmp : m_k = p
        · dsimp [F]
          change bundleLogVec I M p m_k ∈ tangentCone I C p
          rw [hmp, bundleLogVec_self]
          exact zero_mem_tangentCone C p
        · have hN_p := isNormalDomain_ball_geodesicNormalRadius (I := I) p
          have hm_ρ : m_k ∈ Metric.ball p (geodesicNormalRadius I M p) :=
            Metric.ball_subset_ball hε_lt_ρ.le hmid_int.2
          have hpair_m : (p, m_k) ∈ geodesicLogDomainPair I M := by
            obtain ⟨w, hw, hweq⟩ := mem_image_riemannianExp_ball_of_mem_ball hN_p hm_ρ
            rw [← hweq]; exact mem_geodesicLogDomainPair_riemannianExp (mem_ball_zero_iff.mp hw)
          let vm := bundleLogVec I M p m_k
          have hvm_ne : vm ≠ 0 := fun h0 ↦ hmp ((bundleLogVec_eq_zero_iff hpair_m).mp h0).symm
          have hvm_pos : 0 < ‖vm‖ := norm_pos_iff.mpr hvm_ne
          have hvm_lt : ‖vm‖ < ε := by
            rw [norm_bundleLogVec_eq_dist hpair_m, dist_comm]
            exact Metric.mem_ball.mp hmid_int.2
          refine Or.inl ⟨ε, hε, hε_rad, hconv, ‖vm‖, hvm_pos, hvm_lt, ?_⟩
          dsimp [vm]
          rw [div_self hvm_pos.ne', one_smul, riemannianExp_bundleLogVec hpair_m]
          exact hmid_int.1
      · rw [add_zero]; exact subset_closure (Or.inl hv₁_rad)
    · rw [zero_add]; exact subset_closure hv₂

/-- Package `closure (tangentCone I C p)` as a `ProperCone ℝ (TangentSpace I p)`. -/
def tangentConeProperCone {C : Set M}
    (hC_loc : IsLocallyGeodesicConvex I C) {p : M} (hp : p ∈ C) :
    ProperCone ℝ (TangentSpace I p) where
  toSubmodule :=
    { carrier := closure (tangentCone I C p)
      add_mem' := fun hu hv ↦ add_mem_closure_tangentCone hC_loc hp hu hv
      zero_mem' := subset_closure (zero_mem_tangentCone C p)
      smul_mem' := fun c _ hv ↦ by
        have hcont : Continuous (fun w : TangentSpace I p ↦ (c : ℝ) • w) :=
          continuous_const.smul continuous_id
        have hsub : ((fun w : TangentSpace I p ↦ (c : ℝ) • w) '' tangentCone I C p) ⊆
            closure (tangentCone I C p) := by
          rintro _ ⟨w, hw, rfl⟩
          exact subset_closure (smul_mem_tangentCone hw c.2)
        exact (closure_minimal hsub isClosed_closure)
          (image_closure_subset_closure_image hcont ⟨_, hv, rfl⟩) }
  isClosed' := isClosed_closure

/-- **Bipolarity of tangent and normal cones**: for any locally geodesically convex
subset `C ⊆ M` and `p ∈ C`, the polar of the normal cone equals the closure of the tangent cone:
`(N_C(p))^* = \mathrm{cl}(T_C(p))`. -/
theorem polarCone_normalCone_eq_closure_tangentCone {C : Set M}
    (hC_loc : IsLocallyGeodesicConvex I C) {p : M} (hp : p ∈ C) :
    polarCone (normalCone I C p) = closure (tangentCone I C p) := by
  let K : ProperCone ℝ (TangentSpace I p) := tangentConeProperCone hC_loc hp
  have hnorm_eq :
      normalCone I C p =
        {u : TangentSpace I p |
          -u ∈ (ProperCone.innerDual (K : Set (TangentSpace I p)) : Set (TangentSpace I p))} := by
    ext u
    simp only [normalCone, mem_polarCone_iff, Set.mem_ofPred_eq, SetLike.mem_coe,
      ProperCone.mem_innerDual, K, tangentConeProperCone]
    constructor
    · intro hu v hv
      have hle : ⟪u, v⟫_ℝ ≤ 0 := by
        have hclosed : IsClosed {w : TangentSpace I p | ⟪u, w⟫_ℝ ≤ 0} :=
          isClosed_le (continuous_const.inner continuous_id) continuous_const
        exact closure_minimal (fun w hw ↦ hu w hw) hclosed hv
      rw [inner_neg_right, neg_nonneg, real_inner_comm]
      exact hle
    · intro hu v hv
      have h0 : 0 ≤ ⟪v, -u⟫_ℝ := hu (subset_closure hv)
      rw [inner_neg_right, neg_nonneg, real_inner_comm] at h0
      exact h0
  ext w
  rw [hnorm_eq, mem_polarCone_iff]
  have hbipolar : w ∈ (K : Set (TangentSpace I p)) ↔
      w ∈ (ProperCone.innerDual
        (ProperCone.innerDual (K : Set (TangentSpace I p)) : Set (TangentSpace I p)) :
        Set (TangentSpace I p)) := by
    rw [ProperCone.innerDual_innerDual]
  rw [show w ∈ closure (tangentCone I C p) ↔ w ∈ (K : Set (TangentSpace I p)) from Iff.rfl,
    hbipolar, SetLike.mem_coe, ProperCone.mem_innerDual]
  have h_iff :
      (∀ u ∈ {u : TangentSpace I p |
          -u ∈ (ProperCone.innerDual (K : Set (TangentSpace I p)) : Set (TangentSpace I p))},
          ⟪w, u⟫_ℝ ≤ 0) ↔
        ∀ y ∈ (ProperCone.innerDual (K : Set (TangentSpace I p)) : Set (TangentSpace I p)),
          0 ≤ ⟪y, w⟫_ℝ := by
    constructor
    · intro hw y hy
      have hle : ⟪w, -y⟫_ℝ ≤ 0 := hw (-y) (by simpa using hy)
      rw [inner_neg_right, neg_nonpos, real_inner_comm] at hle
      exact hle
    · intro hw u hu
      have hu' : -u ∈ (ProperCone.innerDual (K : Set (TangentSpace I p)) : Set _) := hu
      have hle : 0 ≤ ⟪-u, w⟫_ℝ := hw (-u) hu'
      rw [inner_neg_left, neg_nonneg, real_inner_comm] at hle
      exact hle
  simpa using h_iff

/-- **Normal-cone characterization of interior points**: for a closed locally
geodesically convex subset `C ⊆ M` and `p ∈ C`, `p ∈ interior C ↔ N_C(p) = {0}`. -/
theorem mem_interior_iff_normalCone_eq_singleton_zero {C : Set M}
    (hC_closed : IsClosed C) (hC_loc : IsLocallyGeodesicConvex I C) {p : M} (hp : p ∈ C) :
    p ∈ interior C ↔ normalCone I C p = {0} := by
  constructor
  · intro hp_int
    rw [normalCone, (mem_interior_iff_tangentCone_eq_univ hC_loc hp).mp hp_int]
    ext u
    simp only [mem_polarCone_iff, mem_univ, forall_true_left, mem_singleton_iff]
    exact ⟨fun hu ↦ by
      have h1 := hu u
      have h2 := hu (-u)
      rw [inner_neg_right] at h2
      have h0 : ⟪u, u⟫_ℝ = 0 := le_antisymm h1 (by linarith)
      exact inner_self_eq_zero.mp h0,
      fun h0 _ ↦ by simp [h0]⟩
  · intro hN_zero
    by_contra hp_not_int
    have hp_bd : p ∈ manifoldBoundary (closure C) := by
      rw [hC_closed.closure_eq]; exact ⟨hp, hp_not_int⟩
    obtain ⟨y_star, hystar_diff, hpystar_proj, _, _, hpos, _, _, _, _, _⟩ :=
      exists_supporting_quasiHyperplane_local hC_loc hp_bd
    have hpystar_proj' : metricProj I C y_star = p := by
      simpa [hC_closed.closure_eq] using hpystar_proj
    have hC_ne : C.Nonempty := ⟨p, hp⟩
    have hlog_mem : bundleLogVec I M p y_star ∈ normalCone I C p := by
      have h1 := bundleLogVec_mem_normalCone_of_mem_diff hC_closed hC_loc hC_ne
        (by simpa [hC_closed.closure_eq] using hystar_diff)
      rwa [hpystar_proj'] at h1
    rw [hN_zero, mem_singleton_iff] at hlog_mem
    simp [hlog_mem] at hpos

end ConeDuality

/-! ### Counterexample to Closedness of `T_C(p)` and `T_C(p) = (N_C(p))^*` -/

section EpigraphCounterexample

private def epigraphSet : Set Plane :=
  {x : Plane | x 0 ^ 2 ≤ x 1}

private theorem epigraphSet_convex : Convex ℝ epigraphSet := by
  intro x hx y hy a b ha hb hab
  simp only [epigraphSet, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    at hx hy ⊢
  have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    have hnonneg : 0 ≤ a * b * (x 0 - y 0) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 =
        (1 - (a + b)) * (a * x 0 ^ 2 + b * y 0 ^ 2) + a * b * (x 0 - y 0) ^ 2 := by ring
    rw [hab, sub_self, zero_mul, zero_add] at hid
    linarith
  nlinarith

private theorem epigraphSet_isStronglyGeodesicConvex :
    IsStronglyGeodesicConvex planeModel epigraphSet := by
  refine ⟨fun x hx y hy ↦ ?_, fun x _ y _ γ₁ γ₂ hγ₁ hγ₂ ↦ ?_⟩
  · let γ : ℝ → Plane := fun t ↦ x + t • (y - x)
    have hγ_geo : IsGeodesicCurveOn planeModel γ (Icc 0 1) :=
      (isGeodesicCurveOnFrom_add_smul x (y - x)).isGeodesicCurveOn.mono
        (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
    have hspd_0 : ‖curveVelocityWithin planeModel γ (Icc 0 1) 0‖ = ‖y - x‖ := by
      have h0 := (isGeodesicCurveOnFrom_add_smul x (y - x)).initial_eq
      have hvel_univ : curveVelocityWithin planeModel γ univ 0 = y - x :=
        eq_of_heq (TotalSpace.mk.inj h0).2
      have hmd0 : MDifferentiableAt 𝓘(ℝ, ℝ) planeModel γ 0 :=
        ((isGeodesicCurveOnFrom_add_smul x (y - x)).isGeodesicCurveOn.contMDiffOn.contMDiffAt
          (isOpen_univ.mem_nhds (mem_univ 0))).mdifferentiableAt two_ne_zero
      let w : TangentSpace planeModel (γ 0) := y - x
      calc ‖curveVelocityWithin planeModel γ (Icc 0 1) 0‖
        _ = ‖curveVelocityWithin planeModel γ univ 0‖ := by
              rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt
                (hasMFDerivAt_curveVelocity hmd0).hasMFDerivWithinAt
                (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩),
                ← curveVelocityWithin_univ]
        _ = ‖w‖ := congrArg norm hvel_univ
        _ = √⟪w, w⟫_ℝ := by
              rw [← Real.sqrt_sq (norm_nonneg w), ← real_inner_self_eq_norm_sq]
        _ = √⟪(y - x : Plane), (y - x : Plane)⟫_ℝ := rfl
        _ = ‖y - x‖ := by
              rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    refine ⟨γ, ⟨hγ_geo, by simp [γ], by simp [γ], ?_⟩, fun t ht ↦ ?_⟩
    · rw [hγ_geo.pathELength_eq isPreconnected_Icc ⟨le_rfl, zero_le_one⟩
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩, ← ofReal_norm, hspd_0, sub_zero,
        ENNReal.ofReal_one, mul_one, edist_dist, dist_eq_norm, norm_sub_rev]
    · have hcomb : γ t = (1 - t) • x + t • y := by dsimp [γ]; module
      rw [hcomb]
      exact epigraphSet_convex hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  · obtain ⟨p₁, v₁, hpv₁⟩ :=
      (isGeodesicCurveOn_iff_exists_eqOn_add_smul (uniqueDiffOn_Icc zero_lt_one)
        isPreconnected_Icc).mp hγ₁.1
    obtain ⟨p₂, v₂, hpv₂⟩ :=
      (isGeodesicCurveOn_iff_exists_eqOn_add_smul (uniqueDiffOn_Icc zero_lt_one)
        isPreconnected_Icc).mp hγ₂.1
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hp₁_eq : p₁ = x := by
      have h := hpv₁ h0; simp only [zero_smul, add_zero] at h; exact h.symm.trans hγ₁.2.1
    have hp₂_eq : p₂ = x := by
      have h := hpv₂ h0; simp only [zero_smul, add_zero] at h; exact h.symm.trans hγ₂.2.1
    have hv₁_eq : v₁ = y - x := by
      have h := hpv₁ h1; simp only [one_smul, hp₁_eq] at h
      exact eq_sub_of_add_eq' (h.symm.trans hγ₁.2.2.1)
    have hv₂_eq : v₂ = y - x := by
      have h := hpv₂ h1; simp only [one_smul, hp₂_eq] at h
      exact eq_sub_of_add_eq' (h.symm.trans hγ₂.2.2.1)
    intro t ht
    rw [hpv₁ ht, hpv₂ ht, hp₁_eq, hp₂_eq, hv₁_eq, hv₂_eq]

private theorem mem_interior_epigraphSet_iff {x : Plane} :
    x ∈ interior epigraphSet ↔ x 0 ^ 2 < x 1 := by
  let f : Plane → ℝ := fun z ↦ z 0 ^ 2 - z 1
  have hf_cont : Continuous f := by
    have h0 : Continuous (fun z : Plane ↦ z 0) := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun z : Plane ↦ z 1) := PiLp.continuous_apply 2 _ 1
    exact (h0.pow 2).sub h1
  constructor
  · intro hx_int
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    let y : Plane := x - EuclideanSpace.single 1 (r / 2)
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : y - x = EuclideanSpace.single 1 (-(r / 2)) := by
        ext i; fin_cases i <;> simp [y]
      have h0 : (EuclideanSpace.single (1 : Fin 2) (-(r / 2)) : Plane) 0 = 0 := by simp
      have h1 : (EuclideanSpace.single (1 : Fin 2) (-(r / 2)) : Plane) 1 = -(r / 2) := by simp
      rw [this, EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr_pos)]
      rw [Real.sqrt_sq (half_pos hr_pos).le]
      linarith
    have hy_epi : y ∈ epigraphSet := interior_subset (hr_sub hy_ball)
    simp only [epigraphSet, Set.mem_ofPred_eq, y, PiLp.sub_apply, PiLp.single_apply, Fin.isValue]
      at hy_epi
    norm_num at hy_epi
    linarith
  · intro hlt
    have hopen : IsOpen {z : Plane | f z < 0} := isOpen_lt hf_cont continuous_const
    have hsub : {z : Plane | f z < 0} ⊆ epigraphSet := fun z hz ↦ by
      simp only [f, Set.mem_ofPred_eq, sub_neg] at hz
      exact hz.le
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (hopen.mem_nhds (sub_neg.mpr hlt)) hsub)

/-- **Planar epigraph counterexample to closedness of `T_C(p)` and `T_C(p) = (N_C(p))^*`**: on the
strongly geodesically convex planar epigraph `C = {(x₁, x₂) ∈ ℝ² | x₂ ≥ x₁²}` at `p = (0, 0)`,
the tangent cone `T_C(p)` is NOT closed (`(1, 0) ∈ closure (T_C(p)) \ T_C(p)`) and strictly
smaller than `(N_C(p))^*` (`(1, 0) ∈ polarCone (N_C(p)) \ T_C(p)`). -/
theorem counterexample_l4_2_th4_1_epigraph :
    let C : Set Plane := {x : Plane | x 0 ^ 2 ≤ x 1}
    let p : Plane := 0
    let e₁ : TangentSpace planeModel p := (NormedSpace.fromTangentSpace p).symm
      (EuclideanSpace.single 0 1)
    IsStronglyGeodesicConvex planeModel C ∧
      p ∈ C ∧
      ¬ IsClosed (tangentCone planeModel C p) ∧
      e₁ ∈ closure (tangentCone planeModel C p) \ tangentCone planeModel C p ∧
      e₁ ∈ polarCone (normalCone planeModel C p) \ tangentCone planeModel C p := by
  intro C p e₁
  have hC_strong : IsStronglyGeodesicConvex planeModel C := epigraphSet_isStronglyGeodesicConvex
  have hC_loc : IsLocallyGeodesicConvex planeModel C := hC_strong.isLocallyGeodesicConvex
  have hp_C : p ∈ C := by simp [C, p]
  have he₁_not_tan : e₁ ∉ tangentCone planeModel C p := by
    rintro (he₁_rad | he₁_zero)
    · obtain ⟨_, _, _, _, t, _, _, hmem⟩ := he₁_rad
      have hexp : riemannianExp planeModel Plane p ((t / ‖e₁‖) • e₁) =
          EuclideanSpace.single 0 (t / ‖e₁‖) := by
        rw [riemannianExp_model_space]
        ext i; fin_cases i <;> simp [p, e₁]
      change riemannianExp planeModel Plane p ((t / ‖e₁‖) • e₁) ∈ interior epigraphSet at hmem
      rw [hexp, mem_interior_epigraphSet_iff] at hmem
      simp only [Fin.isValue, PiLp.single_apply, ↓reduceIte, one_ne_zero] at hmem
      nlinarith [sq_nonneg (t / ‖e₁‖)]
    · have h0 : (EuclideanSpace.single 0 (1 : ℝ) : Plane) = 0 := by
        simpa [e₁] using congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) p) he₁_zero
      have h00 := congrArg (fun z : Plane ↦ z 0) h0
      simp at h00
  have he₁_cl : e₁ ∈ closure (tangentCone planeModel C p) := by
    let v : ℕ → TangentSpace planeModel p := fun k ↦
      (NormedSpace.fromTangentSpace p).symm
        (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 (1 / ((k : ℝ) + 1)))
    have hv_mem : ∀ k, v k ∈ tangentCone planeModel C p := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hvk_ne : v k ≠ 0 := by
        intro h0
        have heq := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) p) h0
        have h00 := congrArg (fun z : Plane ↦ z 0) heq
        simp [v] at h00
      have hvk_norm_pos : 0 < ‖v k‖ := norm_pos_iff.mpr hvk_ne
      obtain ⟨δ, hδ_btwn⟩ :=
        ENNReal.lt_iff_exists_real_btwn.mp (convexityRadius_pos (I := planeModel) p)
      have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mp hδ_btwn.2.1
      have hδ_rad : ENNReal.ofReal δ < convexityRadius planeModel Plane p := hδ_btwn.2.2
      let t := min (δ / 2) ((1 / (2 * ((k : ℝ) + 1))) * ‖v k‖)
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (mul_pos (by positivity) hvk_norm_pos)
      have ht_lt : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      have ht_le_k : t ≤ (1 / (2 * ((k : ℝ) + 1))) * ‖v k‖ := min_le_right _ _
      refine Or.inl ⟨δ, hδ_pos, hδ_rad,
        hC_strong.inter (isStronglyGeodesicConvex_ball_of_lt_convexityRadius hδ_pos hδ_rad),
        t, ht_pos, ht_lt, ?_⟩
      change riemannianExp planeModel Plane p ((t / ‖v k‖) • v k) ∈ interior epigraphSet
      rw [mem_interior_epigraphSet_iff, riemannianExp_model_space]
      set s := t / ‖v k‖
      have hs_pos : 0 < s := div_pos ht_pos hvk_norm_pos
      have hs_le : s ≤ 1 / (2 * ((k : ℝ) + 1)) :=
        (div_le_iff₀ hvk_norm_pos).mpr ht_le_k
      have hcoord0 : (p + (NormedSpace.fromTangentSpace p) (s • v k)) 0 = s := by
        simp [p, v]
      have hcoord1 : (p + (NormedSpace.fromTangentSpace p) (s • v k)) 1 =
          s * (1 / ((k : ℝ) + 1)) := by
        simp [p, v]
      rw [hcoord0, hcoord1]
      have hs_lt : s < 1 / ((k : ℝ) + 1) := lt_of_le_of_lt hs_le
        (one_div_lt_one_div_of_lt (by positivity) (by linarith : (k : ℝ) + 1 < 2 * ((k : ℝ) + 1)))
      nlinarith
    have hv_lim : Tendsto v atTop (𝓝 e₁) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hplane : Tendsto
          (fun k : ℕ ↦ (EuclideanSpace.single 0 (1 : ℝ) : Plane) +
            EuclideanSpace.single 1 (1 / ((k : ℝ) + 1)))
          atTop (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) := by
        have hnorm_eq : ∀ k : ℕ,
            ‖(EuclideanSpace.single 1 (1 / ((k : ℝ) + 1)) : Plane)‖ =
              (1 : ℝ) / ((k : ℝ) + 1) := by
          intro k
          have hc0 : (EuclideanSpace.single 1 (1 / ((k : ℝ) + 1)) : Plane) 0 = 0 := by simp
          have hc1 : (EuclideanSpace.single 1 (1 / ((k : ℝ) + 1)) : Plane) 1 =
              (1 : ℝ) / ((k : ℝ) + 1) := by simp
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hc0, hc1]
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_add, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
          exact Real.sqrt_sq (by positivity)
        have h1 : Tendsto (fun k : ℕ ↦ (EuclideanSpace.single 1 (1 / ((k : ℝ) + 1)) : Plane))
            atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          simp only [hnorm_eq]
          exact hdiv
        simpa using tendsto_const_nhds.add h1
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.continuous.continuousAt.tendsto.comp
        hplane
    exact mem_closure_of_tendsto hv_lim (Eventually.of_forall hv_mem)
  have hnot_closed : ¬ IsClosed (tangentCone planeModel C p) := fun hcl ↦
    he₁_not_tan (hcl.closure_eq ▸ he₁_cl)
  have he₁_bipolar : e₁ ∈ polarCone (normalCone planeModel C p) := by
    rw [polarCone_normalCone_eq_closure_tangentCone hC_loc hp_C]
    exact he₁_cl
  exact ⟨hC_strong, hp_C, hnot_closed, ⟨he₁_cl, he₁_not_tan⟩, ⟨he₁_bipolar, he₁_not_tan⟩⟩

end EpigraphCounterexample

end Papers.arxiv_2401_13316
