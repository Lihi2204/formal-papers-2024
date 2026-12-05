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

public import «Papers».arxiv_2401_13316.VariationalInequality

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Quasi-Hyperplanes, Separation, and Supporting Quasi-Hyperplanes

This module formalizes Section 3 of Zhou, Liu, Min, Zhang, and Huang (`arXiv:2401.13316v1`):

1. **Quasi-hyperplanes** (Definition 3.1): `quasiHyperplane I U p q α`.
2. **Separation theorem for locally geodesically convex sets** (Theorem 3.1, `\label{th3.1}`):
   * `exists_separating_quasiHyperplane_local`: for any nonempty locally geodesically convex
     `C ⊆ M` and `y ∈ metricProjDomain I (closure C) \ closure C`, setting
     `p = metricProj I (closure C) y` and `u = bundleLogVec I M p y`, the quasi-hyperplane
     `quasiHyperplane I (metricProjDomain I (closure C)) p y 0` contains `p` and satisfies
     `⟪u, bundleLogVec I M p z⟫_ℝ ≤ 0 < ⟪u, bundleLogVec I M p y⟫_ℝ` for all
     `z ∈ interior (closure C) ∩ Metric.ball p ε` inside a local convexity ball.
   * `exists_separating_quasiHyperplane_global`: when `closure C` is strongly geodesically convex
     inside `Metric.ball p (geodesicNormalRadius I M p)`, the separation inequality holds globally
     for every `z ∈ interior (closure C)`.
   * `counterexample_th3_1_global_locallyConvex`: explicit planar counterexample (`M = ℝ²`,
     union of two disjoint closed disks) showing that global separation for all
     `z ∈ interior (closure C)` can fail when `C` is merely locally geodesically convex.
3. **Tangent-space hyperplane separation** (Corollary 3.1, `\label{c3.1}`):
   `tangent_hyperplane_separates_of_quasiHyperplane`.
4. **Supporting quasi-hyperplane at boundary points** (Theorem 3.2, `\label{th3.2}`):
   `exists_supporting_quasiHyperplane_local` and `exists_supporting_quasiHyperplane_global`.

## Main declarations

* `Papers.«arxiv-2401.13316».quasiHyperplane`
* `Papers.«arxiv-2401.13316».exists_separating_quasiHyperplane_local`,
  `Papers.«arxiv-2401.13316».exists_separating_quasiHyperplane_global`
* `Papers.«arxiv-2401.13316».tangent_hyperplane_separates_of_quasiHyperplane`
* `Papers.«arxiv-2401.13316».exists_supporting_quasiHyperplane_local`,
  `Papers.«arxiv-2401.13316».exists_supporting_quasiHyperplane_global`
* `Papers.«arxiv-2401.13316».counterexample_th3_1_global_locallyConvex`

## Source correspondence

* `main.tex` (`arXiv:2401.13316v1`), Section 3:
  * Definition 3.1: `quasiHyperplane`
  * Theorem 3.1 (`\label{th3.1}`): `exists_separating_quasiHyperplane_local`,
    `exists_separating_quasiHyperplane_global`, `counterexample_th3_1_global_locallyConvex`
  * Corollary 3.1 (`\label{c3.1}`): `tangent_hyperplane_separates_of_quasiHyperplane`
  * Theorem 3.2 (`\label{th3.2}`): `exists_supporting_quasiHyperplane_local`,
    `exists_supporting_quasiHyperplane_global`.
-/

@[expose] public section

open Bundle Filter Function GeodesicConvex Manifold Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2401_13316

section QuasiHyperplane

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

variable (I) in
/-- The **quasi-hyperplane**
$$H(p, q, \alpha) = \{a \in U \mid \langle \exp_p^{-1} q, \exp_p^{-1} a \rangle_{T_p M} = \alpha\}$$
of an open neighborhood `U ⊆ M` with respect to the minimal geodesic from `p` to `q`. -/
def quasiHyperplane (U : Set M) (p q : M) (α : ℝ) : Set M :=
  {a ∈ U | ⟪bundleLogVec I M p q, bundleLogVec I M p a⟫_ℝ = α}

omit [IsRiemannianManifold I M] in
@[simp]
theorem mem_quasiHyperplane_iff {U : Set M} {p q a : M} {α : ℝ} :
    a ∈ quasiHyperplane I U p q α ↔
      a ∈ U ∧ ⟪bundleLogVec I M p q, bundleLogVec I M p a⟫_ℝ = α :=
  Iff.rfl

omit [IsRiemannianManifold I M] in
/-- The base point `p ∈ U` always lies on the zero-level quasi-hyperplane `H(p, q, 0)`. -/
theorem mem_quasiHyperplane_zero_self {U : Set M} {p q : M} (hp : p ∈ U) :
    p ∈ quasiHyperplane I U p q 0 := by
  simp [hp]

end QuasiHyperplane

section SeparationAndSupport

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Local quasi-hyperplane separation**: for a nonempty locally geodesically convex
subset `C ⊆ M` and any `y ∈ metricProjDomain I (closure C) \ closure C`, let
`p = metricProj I (closure C) y` and `u = bundleLogVec I M p y`. Then `p ∈ closure C`,
`p ∈ quasiHyperplane I (metricProjDomain I (closure C)) p y 0`, and there exists `ε > 0` below
`convexityRadius I M p` and `geodesicNormalRadius I M p` such that
`⟪u, bundleLogVec I M p z⟫_ℝ ≤ 0 < ⟪u, bundleLogVec I M p y⟫_ℝ` for all
`z ∈ interior (closure C) ∩ Metric.ball p ε`. -/
theorem exists_separating_quasiHyperplane_local {C : Set M}
    (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty)
    {y : M} (hy : y ∈ metricProjDomain I (closure C) \ closure C) :
    let U := metricProjDomain I (closure C)
    let p := metricProj I (closure C) y
    let u := bundleLogVec I M p y
    p ∈ closure C ∧
      (p, y) ∈ geodesicLogDomainPair I M ∧
      p ∈ quasiHyperplane I U p y 0 ∧
      ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < convexityRadius I M p ∧
        ε < geodesicNormalRadius I M p ∧
        ∀ z ∈ interior (closure C) ∩ Metric.ball p ε,
          (p, z) ∈ geodesicLogDomainPair I M ∧
          ⟪u, bundleLogVec I M p z⟫_ℝ ≤ 0 ∧
          0 < ⟪u, bundleLogVec I M p y⟫_ℝ := by
  intro U p u
  have hK_closed : IsClosed (closure C) := isClosed_closure
  have hK_loc : IsLocallyGeodesicConvex I (closure C) := hC_loc.closure
  have hK_ne : (closure C).Nonempty := hC_ne.mono subset_closure
  have hsp := metricProj_spec hK_closed hK_loc hK_ne hy.1
  have hp : p ∈ closure C := hsp.1
  have hpy_pair : (p, y) ∈ geodesicLogDomainPair I M := hsp.2.2.2.1
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hpy_eq : p = y := (bundleLogVec_eq_zero_iff hpy_pair).mp hu0
    exact hy.2 (hpy_eq ▸ hp)
  have hu_inner_pos : 0 < ⟪u, bundleLogVec I M p y⟫_ℝ := by
    change 0 < ⟪u, u⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hu_norm : u ∈ normalCone I (closure C) p :=
    bundleLogVec_mem_normalCone_of_mem_diff hK_closed hK_loc hK_ne hy
  obtain ⟨ε₀, hε₀, hε₀_rad, hconv₀⟩ := hK_loc p (subset_closure hp)
  let ε : ℝ := min ε₀ (geodesicNormalRadius I M p / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos (geodesicNormalRadius_pos p))
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_rad : ENNReal.ofReal ε < convexityRadius I M p :=
    (ENNReal.ofReal_le_ofReal hε_le_ε₀).trans_lt hε₀_rad
  have hε_lt_ρ : ε < geodesicNormalRadius I M p :=
    (min_le_right _ _).trans_lt (half_lt_self (geodesicNormalRadius_pos p))
  have hN_full := isNormalDomain_ball_geodesicNormalRadius (I := I) p
  refine ⟨hp, hpy_pair, mem_quasiHyperplane_zero_self (subset_metricProjDomain hp),
    ε, hε, hε_rad, hε_lt_ρ, fun z hz ↦ ?_⟩
  have hz_ball_ρ : z ∈ Metric.ball p (geodesicNormalRadius I M p) :=
    Metric.ball_subset_ball hε_lt_ρ.le hz.2
  have hpz_pair : (p, z) ∈ geodesicLogDomainPair I M := by
    obtain ⟨w, hw, hweq⟩ := mem_image_riemannianExp_ball_of_mem_ball hN_full hz_ball_ρ
    rw [← hweq]
    exact mem_geodesicLogDomainPair_riemannianExp (mem_ball_zero_iff.mp hw)
  refine ⟨hpz_pair, ?_, hu_inner_pos⟩
  by_cases hpz : p = z
  · subst hpz; simp
  · let v : TangentSpace I p := bundleLogVec I M p z
    have hv_ne : v ≠ 0 := fun hv0 ↦ hpz ((bundleLogVec_eq_zero_iff hpz_pair).mp hv0)
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_norm_lt : ‖v‖ < ε := by
      rw [norm_bundleLogVec_eq_dist hpz_pair, dist_comm]
      exact Metric.mem_ball.mp hz.2
    have hv_tan : v ∈ tangentCone I (closure C) p := by
      refine Or.inl ⟨ε₀, hε₀, hε₀_rad, hconv₀, ‖v‖, hv_norm_pos, hv_norm_lt.trans_le hε_le_ε₀, ?_⟩
      rw [div_self hv_norm_pos.ne', one_smul, riemannianExp_bundleLogVec hpz_pair]
      exact hz.1
    exact hu_norm v hv_tan

/-- **Global quasi-hyperplane separation**: when `closure C` is strongly geodesically
convex and contained in `Metric.ball (metricProj I (closure C) y) (geodesicNormalRadius I M p)`,
the separation inequality `⟪u, bundleLogVec I M p z⟫_ℝ ≤ 0 < ⟪u, bundleLogVec I M p y⟫_ℝ`
holds globally for every `z ∈ interior (closure C)`. -/
theorem exists_separating_quasiHyperplane_global {C : Set M}
    (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty)
    {y : M} (hy : y ∈ metricProjDomain I (closure C) \ closure C)
    (hK_strong : IsStronglyGeodesicConvex I (closure C))
    (hK_sub_ball : closure C ⊆
      Metric.ball (metricProj I (closure C) y)
        (geodesicNormalRadius I M (metricProj I (closure C) y))) :
    let U := metricProjDomain I (closure C)
    let p := metricProj I (closure C) y
    let u := bundleLogVec I M p y
    p ∈ closure C ∧
      (p, y) ∈ geodesicLogDomainPair I M ∧
      p ∈ quasiHyperplane I U p y 0 ∧
      ∀ z ∈ interior (closure C),
        (p, z) ∈ geodesicLogDomainPair I M ∧
        ⟪u, bundleLogVec I M p z⟫_ℝ ≤ 0 ∧
        0 < ⟪u, bundleLogVec I M p y⟫_ℝ := by
  intro U p u
  obtain ⟨hp, hpy_pair, hp_hyp, ε, hε, hε_rad, hε_lt_ρ, hloc⟩ :=
    exists_separating_quasiHyperplane_local hC_loc hC_ne hy
  refine ⟨hp, hpy_pair, hp_hyp, fun z hz ↦ ?_⟩
  have hz_ball_ρ : z ∈ Metric.ball p (geodesicNormalRadius I M p) :=
    hK_sub_ball (interior_subset hz)
  have hN_full := isNormalDomain_ball_geodesicNormalRadius (I := I) p
  have hpz_pair : (p, z) ∈ geodesicLogDomainPair I M := by
    obtain ⟨w, hw, hweq⟩ := mem_image_riemannianExp_ball_of_mem_ball hN_full hz_ball_ρ
    rw [← hweq]
    exact mem_geodesicLogDomainPair_riemannianExp (mem_ball_zero_iff.mp hw)
  by_cases hpz : p = z
  · subst hpz
    have hu_ne : u ≠ 0 := fun hu0 ↦ hy.2 ((bundleLogVec_eq_zero_iff hpy_pair).mp hu0 ▸ hp)
    refine ⟨hpz_pair, by simp, ?_⟩
    change 0 < ⟪u, u⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  · let v : TangentSpace I p := bundleLogVec I M p z
    have hv_ne : v ≠ 0 := fun hv0 ↦ hpz ((bundleLogVec_eq_zero_iff hpz_pair).mp hv0)
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_norm_lt : ‖v‖ < geodesicNormalRadius I M p :=
      norm_bundleLogVec_lt_geodesicNormalRadius hpz_pair
    let s : ℝ := min 1 (ε / (2 * ‖v‖))
    have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hε (by positivity))
    have hs_le1 : s ≤ 1 := min_le_left _ _
    have hs_le_div : s ≤ ε / (2 * ‖v‖) := min_le_right _ _
    have hs_norm_le : s * ‖v‖ ≤ ε / 2 := by
      calc s * ‖v‖ ≤ (ε / (2 * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hs_le_div (norm_nonneg v)
        _ = ε / 2 := by field_simp [hv_norm_pos.ne']
    let z_s : M := riemannianExp I M p (s • v)
    have hsv_norm : ‖s • v‖ = s * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    have hsv_ball_ε : s • v ∈ Metric.ball (0 : TangentSpace I p) ε := by
      rw [mem_ball_zero_iff, hsv_norm]
      exact hs_norm_le.trans_lt (half_lt_self hε)
    have hsv_ball_ρ : s • v ∈ Metric.ball (0 : TangentSpace I p) (geodesicNormalRadius I M p) :=
      Metric.ball_subset_ball hε_lt_ρ.le hsv_ball_ε
    have hzs_ball_ε : z_s ∈ Metric.ball p ε := by
      dsimp [z_s]
      rw [Metric.mem_ball, dist_comm,
        hN_full.dist_riemannianExp_eq_of_mem_ball Subset.rfl hsv_ball_ρ, hsv_norm]
      exact hs_norm_le.trans_lt (half_lt_self hε)
    have hzs_int : z_s ∈ interior (closure C) := by
      have hpzs_pair : (p, z_s) ∈ geodesicLogDomainPair I M :=
        mem_geodesicLogDomainPair_riemannianExp (mem_ball_zero_iff.mp hsv_ball_ρ)
      have hlog_at : ContMDiffAt (I.prod I) I.tangent ∞ (bundleLog I M) (p, z_s) :=
        contMDiffOn_bundleLog.contMDiffAt
          ((geodesicLogDomainPair I M).isOpen.mem_nhds hpzs_pair)
      have hslice : ContMDiffAt I (I.prod I) ∞ (fun x ↦ (p, x)) z_s :=
        contMDiffAt_const.prodMk contMDiffAt_id
      let ψ : M → M := fun x ↦ riemannianExp I M p (s⁻¹ • bundleLogVec I M p x)
      have hψ_zs : ψ z_s = z := by
        dsimp [ψ, z_s]
        rw [bundleLogVec_riemannianExp (mem_ball_zero_iff.mp hsv_ball_ρ), inv_smul_smul₀ hs_pos.ne',
          riemannianExp_bundleLogVec hpz_pair]
      have hflow_pt : (bundleLog I M (p, z_s), s⁻¹) ∈ geodesicFlowDomain I M := by
        rw [mem_geodesicFlowDomain_iff, mem_geodesicExpDomainBundle_iff,
          ← totalSpace_mk_bundleLogVec hpzs_pair,
          bundleLogVec_riemannianExp (mem_ball_zero_iff.mp hsv_ball_ρ)]
        dsimp only
        rw [inv_smul_smul₀ hs_pos.ne']
        exact hv_norm_lt
      have hflow_at : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (geodesicFlow I M)
          (bundleLog I M (p, z_s), s⁻¹) :=
        contMDiffOn_geodesicFlow.contMDiffAt
          ((geodesicFlowDomain I M).isOpen.mem_nhds hflow_pt)
      have hpair_at : ContMDiffAt I (I.tangent.prod 𝓘(ℝ, ℝ)) ∞
          (fun x ↦ (bundleLog I M (p, x), s⁻¹)) z_s :=
        (hlog_at.comp z_s hslice).prodMk contMDiffAt_const
      have hcomp_flow : ContMDiffAt I I.tangent ∞
          (fun x ↦ geodesicFlow I M (bundleLog I M (p, x), s⁻¹)) z_s :=
        hflow_at.comp z_s hpair_at
      have hproj_cont : ContinuousAt
          (fun x ↦ (geodesicFlow I M (bundleLog I M (p, x), s⁻¹)).proj) z_s :=
        (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp hcomp_flow.continuousAt
      have hψ_eq : ψ =ᶠ[𝓝 z_s]
          fun x ↦ (geodesicFlow I M (bundleLog I M (p, x), s⁻¹)).proj := by
        filter_upwards
          [((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            ((geodesicLogDomainPair I M).isOpen.mem_nhds hpzs_pair)),
            hpair_at.continuousAt.preimage_mem_nhds
              ((geodesicFlowDomain I M).isOpen.mem_nhds hflow_pt)] with x hx_pair hx_flow
        rw [geodesicFlow_proj hx_flow]
        dsimp [ψ]
        have hproj_x : (bundleLog I M (p, x)).proj = p := bundleLog_proj hx_pair
        have hv_eq : bundleLogVec I M p x = hproj_x ▸ (bundleLog I M (p, x)).2 := by
          dsimp [bundleLogVec]
          exact dite_eq_left_of_eq_true (eq_true hx_pair)
        have hsmul_cast : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (w : TangentSpace I q₂),
            (TotalSpace.mk' E q₁ (s⁻¹ • (hq ▸ w : TangentSpace I q₁)) : TangentBundle I M) =
              TotalSpace.mk' E q₂ (s⁻¹ • w) := by
          rintro _ _ rfl _; rfl
        have hmk : (TotalSpace.mk' E p (s⁻¹ • bundleLogVec I M p x) : TangentBundle I M) =
            TotalSpace.mk' E (bundleLog I M (p, x)).proj (s⁻¹ • (bundleLog I M (p, x)).2) := by
          rw [hv_eq]
          exact hsmul_cast hproj_x.symm (bundleLog I M (p, x)).2
        exact congrArg (fun w : TangentBundle I M ↦ riemannianExp I M w.proj w.2) hmk
      have hψ_cont : ContinuousAt ψ z_s := hproj_cont.congr_of_eventuallyEq hψ_eq
      let r_inv : ℝ := geodesicNormalRadius I M p / s⁻¹
      have hr_inv : 0 < r_inv := div_pos (geodesicNormalRadius_pos p) (inv_pos.mpr hs_pos)
      let W : Set M :=
        Metric.ball p r_inv ∩
          (fun x ↦ (p, x)) ⁻¹' (geodesicLogDomainPair I M : Set (M × M)) ∩
          ψ ⁻¹' interior (closure C)
      have hW_nhds : W ∈ 𝓝 z_s := by
        have h1 : Metric.ball p r_inv ∈ 𝓝 z_s :=
          Metric.isOpen_ball.mem_nhds (by
            rw [Metric.mem_ball, dist_comm]
            dsimp [z_s]
            rw [hN_full.dist_riemannianExp_eq_of_mem_ball Subset.rfl hsv_ball_ρ, hsv_norm,
              lt_div_iff₀ (inv_pos.mpr hs_pos), mul_right_comm, mul_inv_cancel₀ hs_pos.ne', one_mul]
            exact hv_norm_lt)
        have h2 : (fun x ↦ (p, x)) ⁻¹' (geodesicLogDomainPair I M : Set (M × M)) ∈ 𝓝 z_s :=
          (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            ((geodesicLogDomainPair I M).isOpen.mem_nhds hpzs_pair)
        have h3 : ψ ⁻¹' interior (closure C) ∈ 𝓝 z_s :=
          hψ_cont.preimage_mem_nhds (isOpen_interior.mem_nhds (hψ_zs.symm ▸ hz))
        exact Filter.inter_mem (Filter.inter_mem h1 h2) h3
      have hW_sub : W ⊆ closure C := by
        rintro x ⟨⟨hx_ball, hx_pair⟩, hx_ψ⟩
        let vx : TangentSpace I p := s⁻¹ • bundleLogVec I M p x
        have hvx_norm : ‖vx‖ < geodesicNormalRadius I M p := by
          dsimp [vx]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
            norm_bundleLogVec_eq_dist hx_pair]
          have hd_px : dist p x < r_inv := by rw [dist_comm]; exact Metric.mem_ball.mp hx_ball
          have hmul : s⁻¹ * r_inv = geodesicNormalRadius I M p := by
            dsimp [r_inv]; field_simp [hs_pos.ne']
          rw [← hmul]
          exact mul_lt_mul_of_pos_left hd_px (inv_pos.mpr hs_pos)
        have hvx_ball : vx ∈ Metric.ball (0 : TangentSpace I p) (geodesicNormalRadius I M p) :=
          mem_ball_zero_iff.mpr hvx_norm
        let γx : ℝ → M := fun t ↦ riemannianExp I M p (t • vx)
        have hγx_min : IsMinimalGeodesicFromTo I γx p (ψ x) := by
          refine ⟨?_, by simp [γx], ?_, ?_⟩
          · have hmax := (isGeodesicCurveOnFrom_maximalGeodesic p vx).isGeodesicCurveOn
            have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M p vx := fun t ht ↦
              hN_full.mem_geodesicInterval hvx_ball ht.1 ht.2
            exact (hmax.mono (uniqueDiffOn_Icc zero_lt_one) hsub).congr fun t _ ↦
              riemannianExp_smul p vx t
          · dsimp [γx, ψ, vx]; rw [one_smul]
          · exact hN_full.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl hvx_ball
        have hmem_s := hK_strong.mapsTo_of_isMinimalGeodesicFromTo hp (interior_subset hx_ψ)
          hγx_min ⟨hs_pos.le, hs_le1⟩
        dsimp [γx, vx] at hmem_s
        rwa [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul,
          riemannianExp_bundleLogVec hx_pair] at hmem_s
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hW_nhds hW_sub)
    obtain ⟨_, hzs_le, hy_pos⟩ := hloc z_s ⟨hzs_int, hzs_ball_ε⟩
    have hlog_zs : bundleLogVec I M p z_s = s • v :=
      bundleLogVec_riemannianExp (mem_ball_zero_iff.mp hsv_ball_ρ)
    rw [hlog_zs, inner_smul_right] at hzs_le
    exact ⟨hpz_pair, nonpos_of_mul_nonpos_right hzs_le hs_pos, hy_pos⟩

/-- **Tangent-space hyperplane separation**: for a nonempty locally geodesically convex
subset `C ⊆ M` and `y ∈ metricProjDomain I (closure C) \ closure C`, the inverse
exponential image `bundleLogVec I M p '' quasiHyperplane I (metricProjDomain I (closure C)) p y 0`
lies in the linear hyperplane `{w : TangentSpace I p | ⟪bundleLogVec I M p y, w⟫_ℝ = 0}`, which
separates `bundleLogVec I M p y` from `tangentCone I (closure C) p`. -/
theorem tangent_hyperplane_separates_of_quasiHyperplane {C : Set M}
    (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty)
    {y : M} (hy : y ∈ metricProjDomain I (closure C) \ closure C) :
    let U := metricProjDomain I (closure C)
    let p := metricProj I (closure C) y
    let u := bundleLogVec I M p y
    bundleLogVec I M p '' quasiHyperplane I U p y 0 ⊆ {w : TangentSpace I p | ⟪u, w⟫_ℝ = 0} ∧
      (∀ v ∈ tangentCone I (closure C) p, ⟪u, v⟫_ℝ ≤ 0) ∧
      0 < ⟪u, bundleLogVec I M p y⟫_ℝ := by
  intro U p u
  have hK_closed : IsClosed (closure C) := isClosed_closure
  have hK_loc : IsLocallyGeodesicConvex I (closure C) := hC_loc.closure
  have hK_ne : (closure C).Nonempty := hC_ne.mono subset_closure
  have hsp := metricProj_spec hK_closed hK_loc hK_ne hy.1
  have hu_ne : u ≠ 0 := fun hu0 ↦
    hy.2 ((bundleLogVec_eq_zero_iff hsp.2.2.2.1).mp hu0 ▸ hsp.1)
  refine ⟨?_, bundleLogVec_mem_normalCone_of_mem_diff hK_closed hK_loc hK_ne hy, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ha.2
  · change 0 < ⟪u, u⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M] in
private lemma isContinuousRiemannianBundle_of_contMDiff :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := by
  obtain ⟨g, hg_smooth, hg⟩ :=
    ‹IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)›.exists_contMDiff
  exact ⟨g, hg_smooth.continuous, hg⟩

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Sequential compactness of unit tangent vectors along a convergent sequence of base points
`x n → p` in `TangentBundle I M`. -/
private theorem exists_subseq_unit_tangentBundle {p : M} {x : ℕ → M}
    (hx : Tendsto x atTop (𝓝 p)) (v : ∀ n, TangentSpace I (x n))
    (hv_norm : ∀ n, ‖v n‖ = 1) :
    ∃ (u₀ : TangentSpace I p) (φ : ℕ → ℕ), StrictMono φ ∧
      ‖u₀‖ = 1 ∧
      Tendsto (fun k ↦ (TotalSpace.mk' E (x (φ k)) (v (φ k)) : TangentBundle I M))
        atTop (𝓝 (TotalSpace.mk' E p u₀)) := by
  let e := trivializationAt E (TangentSpace I) p
  have hv0_ne : v 0 ≠ 0 := fun h0 ↦ by have h := hv_norm 0; simp [h0] at h
  have hnt_x0 : Nontrivial (TangentSpace I (x 0)) := ⟨⟨v 0, 0, hv0_ne⟩⟩
  let e₀ := trivializationAt E (TangentSpace I) (x 0)
  have hnt_E : Nontrivial E :=
    (e₀.linearEquivAt ℝ (x 0)
      (mem_baseSet_trivializationAt E (TangentSpace I) (x 0))).symm.nontrivial
  have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    refine ⟨‖w‖⁻¹ • w, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    isContinuousRiemannianBundle_of_contMDiff (I := I) (E := E) (M := M)
  let symmMap : M × E → TangentBundle I M := fun q ↦ TotalSpace.mk' E q.1 (e.symm q.1 q.2)
  let g : M × E → ℝ := fun q ↦ inner ℝ (symmMap q).2 (symmMap q).2
  have hg_cont : ContinuousOn g (e.baseSet ×ˢ univ) := by
    let diag := fun u : TangentBundle I M ↦
      (⟨(u, u), rfl⟩ : {q : TangentBundle I M × TangentBundle I M // q.1.proj = q.2.proj})
    have hdiag_cont : Continuous diag :=
      Continuous.subtype_mk (continuous_id.prodMk continuous_id) _
    have hinner_cont : Continuous (fun u : TangentBundle I M ↦ inner ℝ u.2 u.2) :=
      (continuous_inner_tangentBundlePair.comp hdiag_cont).congr
        (by rintro ⟨x, v⟩; dsimp)
    rw [← e.target_eq]
    exact hinner_cont.comp_continuousOn e.continuousOn_symm
  have hg_pos : ∀ w ∈ Metric.sphere (0 : E) 1, 0 < g (p, w) := by
    intro w hw
    have hw_ne : w ≠ 0 := by
      rw [mem_sphere_zero_iff_norm] at hw
      exact norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
    have hsymm_ne : (symmMap (p, w)).2 ≠ 0 :=
      (e.linearEquivAt ℝ p
        (mem_baseSet_trivializationAt E (TangentSpace I) p)).symm.map_ne_zero_iff.mpr hw_ne
    dsimp [g]
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hsymm_ne)
  have hg_sphere_cont : ContinuousOn (fun w : E ↦ g (p, w)) (Metric.sphere (0 : E) 1) :=
    hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun w _ ↦ ⟨mem_baseSet_trivializationAt E (TangentSpace I) p, mem_univ w⟩
  obtain ⟨w_min, hw_min_mem, hw_min⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn hsphere_ne hg_sphere_cont
  let m₀ : ℝ := g (p, w_min)
  have hm₀ : 0 < m₀ := hg_pos w_min hw_min_mem
  have hcover : ∀ w : E, ∃ U_w : Set M, IsOpen U_w ∧ p ∈ U_w ∧ U_w ⊆ e.baseSet ∧
      ∃ V_w : Set E, IsOpen V_w ∧ (w ∈ Metric.sphere (0 : E) 1 → w ∈ V_w) ∧
        ∀ q ∈ U_w ×ˢ V_w, m₀ / 2 < g q := by
    intro w
    by_cases hw : w ∈ Metric.sphere (0 : E) 1
    · have hg_at : ContinuousAt g (p, w) :=
        hg_cont.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds
          ⟨mem_baseSet_trivializationAt E (TangentSpace I) p, mem_univ w⟩)
      have hnhds : g ⁻¹' Ioi (m₀ / 2) ∈ 𝓝 (p, w) :=
        hg_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds ((half_lt_self hm₀).trans_le (hw_min hw)))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      obtain ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩ := hnhds
      refine ⟨interior U₁ ∩ e.baseSet, isOpen_interior.inter e.open_baseSet,
        ⟨mem_interior_iff_mem_nhds.mpr hU₁, mem_baseSet_trivializationAt E (TangentSpace I) p⟩,
        inter_subset_right, interior V₁, isOpen_interior,
        fun _ ↦ mem_interior_iff_mem_nhds.mpr hV₁, fun q hq ↦ ?_⟩
      exact hUV₁ ⟨interior_subset hq.1.1, interior_subset hq.2⟩
    · exact ⟨e.baseSet, e.open_baseSet, mem_baseSet_trivializationAt E (TangentSpace I) p,
        Subset.rfl, ∅, isOpen_empty, fun h ↦ (hw h).elim, fun _ hq ↦ hq.2.elim⟩
  choose U_w hU_open hp_U hU_base V_w hV_open hw_V hUV_gt using hcover
  obtain ⟨s, hs_cov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover V_w hV_open
    fun w hw ↦ mem_iUnion.mpr ⟨w, hw_V w hw⟩
  let W₀ : Set M := e.baseSet ∩ ⋂ w ∈ s, U_w w
  have hW₀_open : IsOpen W₀ :=
    e.open_baseSet.inter (isOpen_biInter_finset fun w _ ↦ hU_open w)
  have hp_W₀ : p ∈ W₀ :=
    ⟨mem_baseSet_trivializationAt E (TangentSpace I) p, mem_iInter₂.mpr fun w _ ↦ hp_U w⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hx.eventually (hW₀_open.mem_nhds hp_W₀))
  let z : ℕ → E := fun n ↦ (e (TotalSpace.mk' E (x n) (v n))).2
  have hz_bound : ∀ n ≥ N₀, ‖z n‖ ≤ Real.sqrt (2 / m₀) := by
    intro n hn
    have hxn_W₀ : x n ∈ W₀ := hN₀ n hn
    have hxn_base : x n ∈ e.baseSet := hxn_W₀.1
    have hsymm_eq : e.symm (x n) (z n) = v n :=
      e.symm_apply_apply_mk hxn_base (v n)
    have hzn_ne : z n ≠ 0 := by
      intro hz0
      have h0 : e.symm (x n) (z n) = 0 := by
        rw [hz0]
        exact (e.linearEquivAt ℝ (x n) hxn_base).symm.map_zero
      rw [hsymm_eq] at h0
      have := hv_norm n
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    let wn : E := ‖z n‖⁻¹ • z n
    have hwn_sphere : wn ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzn_ne)]
    obtain ⟨w_i, hw_i_s, hwn_Vi⟩ := mem_iUnion₂.mp (hs_cov hwn_sphere)
    have hgt : m₀ / 2 < g (x n, wn) :=
      hUV_gt w_i (x n, wn) ⟨mem_iInter₂.mp hxn_W₀.2 w_i hw_i_s, hwn_Vi⟩
    have hsymm_wn : (symmMap (x n, wn)).2 = ‖z n‖⁻¹ • v n := by
      have hsmul : e.symm (x n) wn = ‖z n‖⁻¹ • e.symm (x n) (z n) :=
        (e.linearEquivAt ℝ (x n) hxn_base).symm.map_smul ‖z n‖⁻¹ (z n)
      change e.symm (x n) wn = ‖z n‖⁻¹ • v n
      rwa [hsymm_eq] at hsmul
    have hg_wn : g (x n, wn) = (‖z n‖ ^ 2)⁻¹ := by
      dsimp [g]
      rw [hsymm_wn, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, ← sq, inv_pow]
    rw [hg_wn] at hgt
    have hzn_sq : ‖z n‖ ^ 2 < 2 / m₀ := by
      have h1 : (m₀ / 2) * ‖z n‖ ^ 2 < 1 := by
        have hpos_sq : 0 < ‖z n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzn_ne)
        have hmul := mul_lt_mul_of_pos_right hgt hpos_sq
        rwa [inv_mul_cancel₀ hpos_sq.ne'] at hmul
      rw [lt_div_iff₀ hm₀]
      linarith
    exact Real.le_sqrt_of_sq_le hzn_sq.le
  obtain ⟨z₀, _, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall (0 : E) (Real.sqrt (2 / m₀))).tendsto_subseq
      fun k ↦ Metric.mem_closedBall.mpr (by simpa using hz_bound (N₀ + k) (Nat.le_add_right N₀ k))
  let φ : ℕ → ℕ := fun k ↦ N₀ + ψ k
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_left (hψ_mono hab) N₀
  have hφ_ge : ∀ k, N₀ ≤ φ k := fun k ↦ Nat.le_add_right N₀ (ψ k)
  let u₀ : TangentSpace I p := e.symm p z₀
  have hlim_tot : Tendsto (fun k ↦ (TotalSpace.mk' E (x (φ k)) (v (φ k)) : TangentBundle I M))
      atTop (𝓝 (TotalSpace.mk' E p u₀)) := by
    have heq_sub : (fun k ↦ (TotalSpace.mk' E (x (φ k)) (v (φ k)) : TangentBundle I M)) =
        fun k ↦ symmMap (x (φ k), z (φ k)) := by
      funext k
      exact congrArg (TotalSpace.mk' E (x (φ k)))
        (e.symm_apply_apply_mk (hN₀ (φ k) (hφ_ge k)).1 (v (φ k))).symm
    have hlim_symm : Tendsto (fun k ↦ symmMap (x (φ k), z (φ k))) atTop (𝓝 (symmMap (p, z₀))) :=
      (e.continuousOn_symm.continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds
          ⟨mem_baseSet_trivializationAt E (TangentSpace I) p, mem_univ z₀⟩)).tendsto.comp
        ((hx.comp hφ_mono.tendsto_atTop).prodMk_nhds hψ_lim)
    rwa [heq_sub]
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hinner_lim : Tendsto
        (fun k ↦ inner ℝ (TotalSpace.mk' E (x (φ k)) (v (φ k))).2
          (TotalSpace.mk' E (x (φ k)) (v (φ k))).2)
        atTop (𝓝 (inner ℝ (TotalSpace.mk' E p u₀).2 (TotalSpace.mk' E p u₀).2)) :=
      tendsto_inner_of_tendsto_totalSpace (E := E) hlim_tot hlim_tot
    have hconst1 : (fun k ↦ inner ℝ (TotalSpace.mk' E (x (φ k)) (v (φ k))).2
        (TotalSpace.mk' E (x (φ k)) (v (φ k))).2) = fun _ ↦ (1 : ℝ) := by
      ext k; dsimp only; rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
    rw [hconst1, tendsto_const_nhds_iff] at hinner_lim
    dsimp only at hinner_lim
    rw [real_inner_self_eq_norm_sq] at hinner_lim
    nlinarith [norm_nonneg u₀]
  exact ⟨u₀, φ, hφ_mono, hu₀_norm, hlim_tot⟩

/-- **Local supporting quasi-hyperplane**: for a nonempty locally geodesically convex
subset `C ⊆ M` and any boundary point `p ∈ manifoldBoundary (closure C)`, there exist
`y_star ∈ metricProjDomain I (closure C) \ closure C` and `ε > 0` below `convexityRadius I M p`
and `geodesicNormalRadius I M p` such that `metricProj I (closure C) y_star = p`,
`p ∈ quasiHyperplane I (metricProjDomain I (closure C)) p y_star 0`,
`0 < ⟪bundleLogVec I M p y_star, bundleLogVec I M p y_star⟫_ℝ`, and
`⟪bundleLogVec I M p y_star, bundleLogVec I M p z⟫_ℝ ≤ 0` for all
`z ∈ interior (closure C) ∩ Metric.ball p ε`. -/
theorem exists_supporting_quasiHyperplane_local {C : Set M}
    (hC_loc : IsLocallyGeodesicConvex I C)
    {p : M} (hp : p ∈ manifoldBoundary (closure C)) :
    let U := metricProjDomain I (closure C)
    ∃ y_star ∈ U \ closure C,
      metricProj I (closure C) y_star = p ∧
      (p, y_star) ∈ geodesicLogDomainPair I M ∧
      p ∈ quasiHyperplane I U p y_star 0 ∧
      0 < ⟪bundleLogVec I M p y_star, bundleLogVec I M p y_star⟫_ℝ ∧
      ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < convexityRadius I M p ∧
        ε < geodesicNormalRadius I M p ∧
        ∀ z ∈ interior (closure C) ∩ Metric.ball p ε,
          (p, z) ∈ geodesicLogDomainPair I M ∧
          ⟪bundleLogVec I M p y_star, bundleLogVec I M p z⟫_ℝ ≤ 0 := by
  intro U
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    isContinuousRiemannianBundle_of_contMDiff (I := I) (E := E) (M := M)
  have hK_closed : IsClosed (closure C) := isClosed_closure
  have hK_loc : IsLocallyGeodesicConvex I (closure C) := hC_loc.closure
  have hpK : p ∈ closure C := hp.1
  have hp_not_int : p ∉ interior (closure C) := hp.2
  have hK_ne : (closure C).Nonempty := ⟨p, hpK⟩
  have hU_nhds : U ∈ 𝓝 p :=
    (isOpen_metricProjDomain (closure C)).mem_nhds (subset_metricProjDomain hpK)
  obtain ⟨δ_U, hδ_U, hball_U⟩ := Metric.nhds_basis_ball.mem_iff.mp hU_nhds
  have hex_seq : ∀ n : ℕ, ∃ yn : M, yn ∈ U \ closure C ∧
      dist yn p < min δ_U (1 / (n + 1 : ℝ)) := by
    intro n
    let r_n : ℝ := min δ_U (1 / (n + 1 : ℝ))
    have hr_n : 0 < r_n := lt_min hδ_U (by positivity)
    have hnot_sub : ¬Metric.ball p r_n ⊆ closure C := fun hsub ↦
      hp_not_int (mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (Metric.ball_mem_nhds p hr_n) hsub))
    obtain ⟨yn, hyn_ball, hyn_notK⟩ := Set.not_subset.mp hnot_sub
    refine ⟨yn, ⟨hball_U (Metric.ball_subset_ball (min_le_left _ _) hyn_ball), hyn_notK⟩,
      Metric.mem_ball.mp hyn_ball⟩
  choose y hy_mem hy_dist using hex_seq
  have hy_lim : Tendsto y atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hy_dist n).le.trans (min_le_right _ _)) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let p_seq : ℕ → M := fun n ↦ metricProj I (closure C) (y n)
  have hp_seq_lim : Tendsto p_seq atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa using (hy_lim.dist (tendsto_const_nhds (x := p))).const_mul 2)
    have hsp := metricProj_spec hK_closed hK_loc hK_ne (hy_mem n).1
    have hd1 : dist (y n) (p_seq n) ≤ dist (y n) p := by
      dsimp [p_seq]; rw [hsp.2.1]; exact Metric.infDist_le_dist_of_mem hpK
    calc dist (p_seq n) p ≤ dist (p_seq n) (y n) + dist (y n) p := dist_triangle _ _ _
      _ = dist (y n) (p_seq n) + dist (y n) p := by rw [dist_comm]
      _ ≤ 2 * dist (y n) p := by linarith
  let v_seq : ∀ n, TangentSpace I (p_seq n) := fun n ↦
    ‖bundleLogVec I M (p_seq n) (y n)‖⁻¹ • bundleLogVec I M (p_seq n) (y n)
  have hv_seq_norm : ∀ n, ‖v_seq n‖ = 1 := by
    intro n
    have hsp := metricProj_spec hK_closed hK_loc hK_ne (hy_mem n).1
    have hpy_pair : (p_seq n, y n) ∈ geodesicLogDomainPair I M := hsp.2.2.2.1
    have hlog_ne : bundleLogVec I M (p_seq n) (y n) ≠ 0 := fun h0 ↦
      (hy_mem n).2 ((bundleLogVec_eq_zero_iff hpy_pair).mp h0 ▸ hsp.1)
    dsimp [v_seq]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hlog_ne)]
  obtain ⟨u₀, φ, hφ_mono, hu₀_norm, hu₀_lim⟩ :=
    exists_subseq_unit_tangentBundle hp_seq_lim v_seq hv_seq_norm
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  obtain ⟨ε₀, hε₀, hε₀_rad, hconv₀⟩ := hK_loc p (subset_closure hpK)
  let ε : ℝ := min (ε₀ / 2) (geodesicNormalRadius I M p / 2)
  have hε : 0 < ε := lt_min (half_pos hε₀) (half_pos (geodesicNormalRadius_pos p))
  have hε_le_ε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (half_le_self hε₀.le)
  have hε_rad : ENNReal.ofReal ε < convexityRadius I M p :=
    (ENNReal.ofReal_le_ofReal hε_le_ε₀).trans_lt hε₀_rad
  have hε_lt_ρ : ε < geodesicNormalRadius I M p :=
    (min_le_right _ _).trans_lt (half_lt_self (geodesicNormalRadius_pos p))
  have hN_full := isNormalDomain_ball_geodesicNormalRadius (I := I) p
  have hu₀_cone : ∀ z ∈ closure C ∩ Metric.ball p ε, ⟪u₀, bundleLogVec I M p z⟫_ℝ ≤ 0 := by
    intro z hz
    have hz_ball_ρ : z ∈ Metric.ball p (geodesicNormalRadius I M p) :=
      Metric.ball_subset_ball hε_lt_ρ.le hz.2
    have hpz_pair : (p, z) ∈ geodesicLogDomainPair I M := by
      obtain ⟨w, hw, hweq⟩ := mem_image_riemannianExp_ball_of_mem_ball hN_full hz_ball_ρ
      rw [← hweq]
      exact mem_geodesicLogDomainPair_riemannianExp (mem_ball_zero_iff.mp hw)
    have hV_nhds : (geodesicLogDomainPair I M : Set (M × M)) ∈ 𝓝 (p, z) :=
      (geodesicLogDomainPair I M).isOpen.mem_nhds hpz_pair
    have hlog_lim : Tendsto
        (fun k ↦ (TotalSpace.mk' E (p_seq (φ k)) (bundleLogVec I M (p_seq (φ k)) z) :
          TangentBundle I M))
        atTop (𝓝 (TotalSpace.mk' E p (bundleLogVec I M p z))) := by
      have h1 : Tendsto (fun k ↦ bundleLog I M (p_seq (φ k), z)) atTop
          (𝓝 (bundleLog I M (p, z))) :=
        tendsto_bundleLog_of_mem_geodesicLogDomainPair hpz_pair
          (hp_seq_lim.comp hφ_mono.tendsto_atTop) tendsto_const_nhds
      have hev : ∀ᶠ k in atTop,
          (TotalSpace.mk' E (p_seq (φ k)) (bundleLogVec I M (p_seq (φ k)) z) :
            TangentBundle I M) = bundleLog I M (p_seq (φ k), z) := by
        filter_upwards
          [(((hp_seq_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds tendsto_const_nhds).eventually
            hV_nhds)] with k hk
        exact totalSpace_mk_bundleLogVec hk
      rw [totalSpace_mk_bundleLogVec hpz_pair]
      exact h1.congr' (hev.mono fun _ h ↦ h.symm)
    have hinner_lim : Tendsto
        (fun k ↦ inner ℝ (TotalSpace.mk' E (p_seq (φ k)) (v_seq (φ k))).2
          (TotalSpace.mk' E (p_seq (φ k)) (bundleLogVec I M (p_seq (φ k)) z)).2)
        atTop
        (𝓝 (inner ℝ (TotalSpace.mk' E p u₀).2
          (TotalSpace.mk' E p (bundleLogVec I M p z)).2)) :=
      tendsto_inner_of_tendsto_totalSpace (E := E) hu₀_lim hlog_lim
    refine le_of_tendsto hinner_lim ?_
    filter_upwards
      [(hp_seq_lim.comp hφ_mono.tendsto_atTop).eventually (Metric.ball_mem_nhds p hε₀),
        (((hp_seq_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds tendsto_const_nhds).eventually
          hV_nhds)] with k hpk_ball hpkz_pair
    dsimp only [v_seq]
    rw [inner_smul_left, RCLike.conj_to_real]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) ?_
    let pk : M := p_seq (φ k)
    let yk : M := y (φ k)
    let wk : TangentSpace I pk := bundleLogVec I M pk z
    have hsp := metricProj_spec hK_closed hK_loc hK_ne (hy_mem (φ k)).1
    have hpk_C : pk ∈ closure C := hsp.1
    have hwk_norm : ‖wk‖ < geodesicNormalRadius I M pk :=
      norm_bundleLogVec_lt_geodesicNormalRadius hpkz_pair
    have hexp_wk : riemannianExp I M pk wk = z := riemannianExp_bundleLogVec hpkz_pair
    have hN_pk := isNormalDomain_ball_geodesicNormalRadius (I := I) pk
    have hseg_C : ∀ s ∈ Icc (0 : ℝ) 1, riemannianExp I M pk (s • wk) ∈ closure C := by
      intro s hs
      have hgeo : IsMinimalGeodesicFromTo I
          (fun t : ℝ ↦ riemannianExp I M pk (t • wk)) pk z := by
        refine ⟨?_, by simp, by simpa using hexp_wk, ?_⟩
        · have hmax := (isGeodesicCurveOnFrom_maximalGeodesic pk wk).isGeodesicCurveOn
          have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M pk wk := fun t ht ↦
            hN_pk.mem_geodesicInterval (mem_ball_zero_iff.mpr hwk_norm) ht.1 ht.2
          exact (hmax.mono (uniqueDiffOn_Icc zero_lt_one) hsub).congr fun t _ ↦
            riemannianExp_smul pk wk t
        · rw [hN_pk.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl
            (mem_ball_zero_iff.mpr hwk_norm), hexp_wk]
      exact (hconv₀.mapsTo_of_isMinimalGeodesicFromTo ⟨hpk_C, hpk_ball⟩
        ⟨hz.1, Metric.ball_subset_ball hε_le_ε₀ hz.2⟩ hgeo hs).1
    have hd_min : ∀ s ∈ Icc (0 : ℝ) 1,
        dist yk pk ^ 2 ≤ dist yk (riemannianExp I M pk (s • wk)) ^ 2 := by
      intro s hs
      have hle : dist yk pk ≤ dist yk (riemannianExp I M pk (s • wk)) := by
        rw [hsp.2.1]; exact Metric.infDist_le_dist_of_mem (hseg_C s hs)
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg])
    have hd := hasDerivAt_dist_sq_riemannianExp_zero hsp.2.2.2.2.1 hsp.2.2.2.1 wk
    have hderiv_nonneg : 0 ≤ -2 * ⟪bundleLogVec I M pk yk, wk⟫_ℝ := by
      refine ge_of_tendsto hd.tendsto_slope_zero_right
        (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦ ?_)
      simp only [zero_add, zero_smul, riemannianExp_zero, smul_eq_mul, inv_mul_eq_div]
      exact div_nonneg (sub_nonneg.mpr (hd_min s ⟨hs.1.le, hs.2.le⟩)) hs.1.le
    linarith
  obtain ⟨t₁, ht₁, hexp_U, hgeo_min, hproj_eq⟩ :=
    exists_pos_metricProj_riemannianExp_eq hK_closed hK_loc hpK hε hε_rad hu₀_ne hu₀_cone
  let y_star : M := riemannianExp I M p (t₁ • u₀)
  have ht₁_mem : t₁ ∈ Icc (0 : ℝ) t₁ := ⟨ht₁.le, le_rfl⟩
  have hystar_diff : y_star ∈ U \ closure C :=
    riemannianExp_smul_mem_diff_of_metricProj_eq hu₀_ne hexp_U hgeo_min hproj_eq t₁ ⟨ht₁, le_rfl⟩
  have hpystar_proj : metricProj I (closure C) y_star = p := hproj_eq t₁ ht₁_mem
  have hpystar_pair : (p, y_star) ∈ geodesicLogDomainPair I M :=
    (metricProj_spec hK_closed hK_loc hK_ne hystar_diff.1).2.2.2.1 |> fun h ↦
      hpystar_proj ▸ h
  have hystar_ne_p : p ≠ y_star := fun h ↦ hystar_diff.2 (h ▸ hpK)
  have hlog_ystar_ne : bundleLogVec I M p y_star ≠ 0 := fun h0 ↦
    hystar_ne_p ((bundleLogVec_eq_zero_iff hpystar_pair).mp h0)
  have hinner_ystar_pos : 0 < ⟪bundleLogVec I M p y_star, bundleLogVec I M p y_star⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hlog_ystar_ne)
  refine ⟨y_star, hystar_diff, hpystar_proj, hpystar_pair,
    mem_quasiHyperplane_zero_self (subset_metricProjDomain hpK), hinner_ystar_pos,
    ε, hε, hε_rad, hε_lt_ρ, fun z hz ↦ ?_⟩
  have hz_ball_ρ : z ∈ Metric.ball p (geodesicNormalRadius I M p) :=
    Metric.ball_subset_ball hε_lt_ρ.le hz.2
  have hpz_pair : (p, z) ∈ geodesicLogDomainPair I M := by
    obtain ⟨w, hw, hweq⟩ := mem_image_riemannianExp_ball_of_mem_ball hN_full hz_ball_ρ
    rw [← hweq]
    exact mem_geodesicLogDomainPair_riemannianExp (mem_ball_zero_iff.mp hw)
  have hsep := exists_separating_quasiHyperplane_local hC_loc
    (by
      by_contra hC_emp
      rw [Set.not_nonempty_iff_eq_empty] at hC_emp
      simp [hC_emp] at hpK)
    hystar_diff
  dsimp only at hsep
  rw [hpystar_proj] at hsep
  refine ⟨hpz_pair, ?_⟩
  have hlog_ystar_cone : bundleLogVec I M p y_star ∈ normalCone I (closure C) p := by
    have h1 := bundleLogVec_mem_normalCone_of_mem_diff hK_closed hK_loc hK_ne hystar_diff
    rwa [hpystar_proj] at h1
  by_cases hpz : p = z
  · subst hpz; simp
  · let v : TangentSpace I p := bundleLogVec I M p z
    have hv_ne : v ≠ 0 := fun hv0 ↦ hpz ((bundleLogVec_eq_zero_iff hpz_pair).mp hv0)
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_norm_lt : ‖v‖ < ε := by
      rw [norm_bundleLogVec_eq_dist hpz_pair, dist_comm]
      exact Metric.mem_ball.mp hz.2
    have hv_tan : v ∈ tangentCone I (closure C) p := by
      refine Or.inl ⟨ε₀, hε₀, hε₀_rad, hconv₀, ‖v‖, hv_norm_pos, hv_norm_lt.trans_le hε_le_ε₀, ?_⟩
      rw [div_self hv_norm_pos.ne', one_smul, riemannianExp_bundleLogVec hpz_pair]
      exact hz.1
    exact hlog_ystar_cone v hv_tan

/-- **Global supporting quasi-hyperplane**: when `closure C` is strongly geodesically
convex inside `Metric.ball p (geodesicNormalRadius I M p)`, the supporting quasi-hyperplane
inequality `⟪bundleLogVec I M p y_star, bundleLogVec I M p z⟫_ℝ ≤ 0` holds globally for every
`z ∈ interior (closure C)`. -/
theorem exists_supporting_quasiHyperplane_global {C : Set M}
    (hC_loc : IsLocallyGeodesicConvex I C)
    {p : M} (hp : p ∈ manifoldBoundary (closure C))
    (hK_strong : IsStronglyGeodesicConvex I (closure C))
    (hK_sub_ball : closure C ⊆ Metric.ball p (geodesicNormalRadius I M p)) :
    let U := metricProjDomain I (closure C)
    ∃ y_star ∈ U \ closure C,
      metricProj I (closure C) y_star = p ∧
      (p, y_star) ∈ geodesicLogDomainPair I M ∧
      p ∈ quasiHyperplane I U p y_star 0 ∧
      0 < ⟪bundleLogVec I M p y_star, bundleLogVec I M p y_star⟫_ℝ ∧
      ∀ z ∈ interior (closure C),
        (p, z) ∈ geodesicLogDomainPair I M ∧
        ⟪bundleLogVec I M p y_star, bundleLogVec I M p z⟫_ℝ ≤ 0 := by
  intro U
  obtain ⟨y_star, hystar_diff, hpystar_proj, hpystar_pair, hp_hyp, hpos, _, _, _, _, _⟩ :=
    exists_supporting_quasiHyperplane_local hC_loc hp
  have hC_ne : C.Nonempty := by
    by_contra hC_emp
    rw [Set.not_nonempty_iff_eq_empty] at hC_emp
    have : p ∈ (∅ : Set M) := by simpa [hC_emp] using hp.1
    exact this
  have hglob := exists_separating_quasiHyperplane_global hC_loc hC_ne hystar_diff hK_strong
    (by rwa [hpystar_proj])
  dsimp only at hglob
  rw [hpystar_proj] at hglob
  refine ⟨y_star, hystar_diff, hpystar_proj, hpystar_pair, hp_hyp, hpos, fun z hz ↦ ?_⟩
  obtain ⟨hpz_pair, hle, _⟩ := hglob.2.2.2 z hz
  exact ⟨hpz_pair, hle⟩

end SeparationAndSupport

/-! ### Counterexample to Global Separation for Merely Locally Geodesically Convex Sets -/

section Counterexample

/-- The Euclidean plane `ℝ²` used for counterexamples to global separation. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The canonical model with corners on `Plane`. -/
abbrev planeModel := 𝓘(ℝ, Plane)

private theorem plane_bundleLogVec_eq {p q : Plane}
    (h : dist p q < geodesicNormalRadius planeModel Plane p) :
    bundleLogVec planeModel Plane p q = (NormedSpace.fromTangentSpace p).symm (q - p) := by
  let v : TangentSpace planeModel p := (NormedSpace.fromTangentSpace p).symm (q - p)
  have hv_norm : ‖v‖ < geodesicNormalRadius planeModel Plane p := by
    dsimp [v]
    rw [norm_tangentSpace_vectorSpace]
    rwa [dist_eq_norm, norm_sub_rev] at h
  have hexp : riemannianExp planeModel Plane p v = q := by
    rw [riemannianExp_model_space]
    dsimp [v]
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  have h1 := bundleLogVec_riemannianExp (I := planeModel) (M := Plane) hv_norm
  rwa [hexp] at h1

private theorem plane_isStronglyGeodesicConvex_closedBall (c : Plane) (r : ℝ) :
    IsStronglyGeodesicConvex planeModel (Metric.closedBall c r) := by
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
      exact (convex_closedBall c r) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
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

private theorem plane_norm_single (i : Fin 2) (c : ℝ) :
    ‖(EuclideanSpace.single i c : Plane)‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [Real.sqrt_sq_eq_abs]

/-- **Counterexample to global quasi-hyperplane separation on locally geodesically convex sets**:
in `M = ℝ²`, let `C` be the union of two disjoint closed disks of radius `d / 4` centered at
`z₁ = (0, 0)` and `z₂ = (d, 0)` (with `d > 0` well inside the geodesic normal radius). Then `C` is
closed and locally geodesically convex, and a point `y = (d / 4 + η, 0)` just outside the first
disk lies in `metricProjDomain C \ cl(C)`. However, there is **no** `p ∈ cl(C)` and `α : ℝ`
separating `y` from all `z ∈ int(cl(C))` via
`⟪bundleLogVec p y, bundleLogVec p z⟫ ≤ α < ⟪bundleLogVec p y, bundleLogVec p y⟫`, because both
`z₁` and `z₂` lie in `int(cl(C))` and every `p ∈ C` satisfies either
`⟪y - p, z₂ - p⟫ > ⟪y - p, y - p⟫` or `⟪y - p, z₁ - p⟫ > ⟪y - p, y - p⟫`. -/
theorem counterexample_th3_1_global_locallyConvex :
    ∃ (C : Set Plane) (y : Plane),
      IsClosed C ∧
      IsLocallyGeodesicConvex planeModel C ∧
      y ∈ metricProjDomain planeModel (closure C) \ closure C ∧
      ¬∃ (p : Plane) (α : ℝ),
        p ∈ closure C ∧
        ∀ z ∈ interior (closure C),
          ⟪bundleLogVec planeModel Plane p y, bundleLogVec planeModel Plane p z⟫_ℝ ≤ α ∧
            α < ⟪bundleLogVec planeModel Plane p y, bundleLogVec planeModel Plane p y⟫_ℝ := by
  obtain ⟨p_min, _, hp_min⟩ :=
    (isCompact_closedBall (0 : Plane) 2).exists_isMinOn
      (Metric.nonempty_closedBall.mpr (by norm_num))
      (continuous_geodesicNormalRadius (I := planeModel) (M := Plane)).continuousOn
  let ρ_min : ℝ := geodesicNormalRadius planeModel Plane p_min
  have hρ_min : 0 < ρ_min := geodesicNormalRadius_pos p_min
  have hρ_min_le : ∀ x ∈ Metric.closedBall (0 : Plane) 2,
      ρ_min ≤ geodesicNormalRadius planeModel Plane x := fun _ hx ↦ hp_min hx
  let d : ℝ := min (1 / 2) (ρ_min / 4)
  have hd_pos : 0 < d := lt_min (by norm_num) (by positivity)
  have hd_le_half : d ≤ 1 / 2 := min_le_left _ _
  have hd_le_ρ4 : d ≤ ρ_min / 4 := min_le_right _ _
  let z₁ : Plane := 0
  let z₂ : Plane := EuclideanSpace.single 0 d
  let C : Set Plane := Metric.closedBall z₁ (d / 4) ∪ Metric.closedBall z₂ (d / 4)
  have hC_closed : IsClosed C := isClosed_closedBall.union isClosed_closedBall
  have h12 : dist z₁ z₂ = d := by
    dsimp [z₁, z₂]
    rw [dist_zero_left, plane_norm_single, abs_of_nonneg hd_pos.le]
  have hC_loc : IsLocallyGeodesicConvex planeModel C := by
    intro p hp
    rw [hC_closed.closure_eq] at hp
    obtain ⟨r₀, hr₀⟩ :=
      ENNReal.lt_iff_exists_real_btwn.mp (convexityRadius_pos (I := planeModel) (M := Plane) p)
    have hr₀_real : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀.2.1
    let ε : ℝ := min (d / 4) (r₀ / 2)
    have hε : 0 < ε := lt_min (by positivity) (half_pos hr₀_real)
    have hε_le_d4 : ε ≤ d / 4 := min_le_left _ _
    have hε_lt_r₀ : ε < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀_real)
    have hε_rad : ENNReal.ofReal ε < convexityRadius planeModel Plane p :=
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).mpr hε_lt_r₀).trans hr₀.2.2
    refine ⟨ε, hε, hε_rad, ?_⟩
    rcases hp with hp1 | hp2
    · have heq : C ∩ Metric.ball p ε = Metric.closedBall z₁ (d / 4) ∩ Metric.ball p ε := by
        ext x
        refine ⟨fun ⟨hxC, hxp⟩ ↦ ⟨?_, hxp⟩, fun ⟨hx1, hxp⟩ ↦ ⟨Or.inl hx1, hxp⟩⟩
        rcases hxC with hx1 | hx2
        · exact hx1
        · exfalso
          have h1 : dist p z₁ ≤ d / 4 := Metric.mem_closedBall.mp hp1
          have h2 : dist x z₂ ≤ d / 4 := Metric.mem_closedBall.mp hx2
          have h3 : dist x p < d / 4 := (Metric.mem_ball.mp hxp).trans_le hε_le_d4
          have htr1 := dist_triangle z₁ p x
          have htr2 := dist_triangle z₁ x z₂
          rw [dist_comm z₁ p, dist_comm p x] at htr1
          linarith [hd_pos]
      rw [heq]
      exact (plane_isStronglyGeodesicConvex_closedBall z₁ (d / 4)).inter
        (isStronglyGeodesicConvex_ball_of_lt_convexityRadius hε hε_rad)
    · have heq : C ∩ Metric.ball p ε = Metric.closedBall z₂ (d / 4) ∩ Metric.ball p ε := by
        ext x
        refine ⟨fun ⟨hxC, hxp⟩ ↦ ⟨?_, hxp⟩, fun ⟨hx2, hxp⟩ ↦ ⟨Or.inr hx2, hxp⟩⟩
        rcases hxC with hx1 | hx2
        · exfalso
          have h1 : dist p z₂ ≤ d / 4 := Metric.mem_closedBall.mp hp2
          have h2 : dist x z₁ ≤ d / 4 := Metric.mem_closedBall.mp hx1
          have h3 : dist x p < d / 4 := (Metric.mem_ball.mp hxp).trans_le hε_le_d4
          have htr1 := dist_triangle z₁ x p
          have htr2 := dist_triangle z₁ p z₂
          rw [dist_comm z₁ x] at htr1
          linarith [hd_pos]
        · exact hx2
      rw [heq]
      exact (plane_isStronglyGeodesicConvex_closedBall z₂ (d / 4)).inter
        (isStronglyGeodesicConvex_ball_of_lt_convexityRadius hε hε_rad)
  let p₀ : Plane := EuclideanSpace.single 0 (d / 4)
  have hp₀_C : p₀ ∈ closure C := by
    rw [hC_closed.closure_eq]
    refine Or.inl (Metric.mem_closedBall.mpr ?_)
    dsimp [p₀, z₁]
    rw [dist_zero_right, plane_norm_single, abs_of_nonneg (by positivity)]
  have hU_nhds : metricProjDomain planeModel (closure C) ∈ 𝓝 p₀ :=
    (isOpen_metricProjDomain (closure C)).mem_nhds (subset_metricProjDomain hp₀_C)
  obtain ⟨δ_U, hδ_U, hball_U⟩ := Metric.nhds_basis_ball.mem_iff.mp hU_nhds
  let η : ℝ := min (d / 8) (δ_U / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (half_pos hδ_U)
  have hη_le_d8 : η ≤ d / 8 := min_le_left _ _
  have hη_lt_δU : η < δ_U := (min_le_right _ _).trans_lt (half_lt_self hδ_U)
  let y : Plane := EuclideanSpace.single 0 (d / 4 + η)
  refine ⟨C, y, hC_closed, hC_loc, ⟨?_, ?_⟩, ?_⟩
  · refine hball_U (Metric.mem_ball.mpr ?_)
    dsimp [y, p₀]
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonneg hη_pos.le, hη_lt_δU]
  · rw [hC_closed.closure_eq]
    rintro (hy1 | hy2)
    · have h1 := Metric.mem_closedBall.mp hy1
      dsimp [y, z₁] at h1
      rw [dist_zero_right, plane_norm_single, abs_of_nonneg (by positivity)] at h1
      linarith
    · have h2 := Metric.mem_closedBall.mp hy2
      have hyz₂ : y - z₂ = EuclideanSpace.single 0 (d / 4 + η - d) := by
        ext i; fin_cases i <;> simp [y, z₂]
      rw [dist_eq_norm, hyz₂, plane_norm_single, abs_of_neg (by linarith : d / 4 + η - d < 0)] at h2
      linarith
  · rintro ⟨p, α, hp_cl, hsep⟩
    rw [hC_closed.closure_eq] at hp_cl
    have hz₁_int : z₁ ∈ interior (closure C) := by
      rw [hC_closed.closure_eq]
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        (Metric.ball_mem_nhds z₁ (by positivity : (0 : ℝ) < d / 4))
        (Metric.ball_subset_closedBall.trans subset_union_left))
    have hz₂_int : z₂ ∈ interior (closure C) := by
      rw [hC_closed.closure_eq]
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        (Metric.ball_mem_nhds z₂ (by positivity : (0 : ℝ) < d / 4))
        (Metric.ball_subset_closedBall.trans subset_union_right))
    have hp_norm_small : ‖p‖ ≤ 5 * d / 4 := by
      rcases hp_cl with hp1 | hp2
      · have h1 : dist p z₁ ≤ d / 4 := Metric.mem_closedBall.mp hp1
        dsimp [z₁] at h1; rw [dist_zero_right] at h1; linarith
      · have h2 : dist p z₂ ≤ d / 4 := Metric.mem_closedBall.mp hp2
        have htr := dist_triangle p z₂ z₁
        rw [dist_comm z₂ z₁, h12, dist_zero_right] at htr
        linarith
    have hp_norm_le : ‖p‖ ≤ 2 := by linarith
    have hρ_p : 4 * d ≤ geodesicNormalRadius planeModel Plane p := by
      have hle := hρ_min_le p (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
      linarith
    have hpy_lt : dist p y < geodesicNormalRadius planeModel Plane p := by
      have hy_norm : ‖y‖ = d / 4 + η := by
        dsimp [y]; rw [plane_norm_single, abs_of_nonneg (by positivity)]
      have htr : dist p y ≤ ‖p‖ + ‖y‖ := by
        simpa [dist_zero_right] using dist_triangle p (0 : Plane) y
      linarith
    have hpz₁_lt : dist p z₁ < geodesicNormalRadius planeModel Plane p := by
      dsimp [z₁]; rw [dist_zero_right]; linarith
    have hpz₂_lt : dist p z₂ < geodesicNormalRadius planeModel Plane p := by
      have hz₂_norm : ‖z₂‖ = d := by
        dsimp [z₂]; rw [plane_norm_single, abs_of_nonneg hd_pos.le]
      have htr : dist p z₂ ≤ ‖p‖ + ‖z₂‖ := by
        simpa [dist_zero_right] using dist_triangle p (0 : Plane) z₂
      linarith
    rw [plane_bundleLogVec_eq hpy_lt] at hsep
    have hinner_eq : ∀ a b : Plane,
        ⟪(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm a,
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm b⟫_ℝ = ⟪a, b⟫_ℝ := fun _ _ ↦ rfl
    rcases hp_cl with hp1 | hp2
    · obtain ⟨hz₂_le, hy_gt⟩ := hsep z₂ hz₂_int
      rw [plane_bundleLogVec_eq hpz₂_lt, hinner_eq] at hz₂_le
      rw [hinner_eq] at hy_gt
      have hp0_le : p 0 ≤ d / 4 := by
        have h1 : ‖p‖ ≤ d / 4 := by simpa [z₁, dist_zero_right] using Metric.mem_closedBall.mp hp1
        exact (le_abs_self (p 0)).trans ((PiLp.norm_apply_le p 0).trans h1)
      have hdiff : inner ℝ (y - p) (z₂ - p) - inner ℝ (y - p) (y - p) =
          inner ℝ (y - p) (z₂ - y) := by
        rw [← inner_sub_right]; congr 1; abel
      have hcoord : inner ℝ (y - p) (z₂ - y) = (y 0 - p 0) * (z₂ 0 - y 0) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [y, z₂, mul_comm]
      have hy0 : y 0 = d / 4 + η := by simp [y]
      have hz₂0 : z₂ 0 = d := by simp [z₂]
      have hpos_prod : 0 < (y 0 - p 0) * (z₂ 0 - y 0) :=
        mul_pos (by linarith) (by linarith)
      linarith
    · obtain ⟨hz₁_le, hy_gt⟩ := hsep z₁ hz₁_int
      rw [plane_bundleLogVec_eq hpz₁_lt, hinner_eq] at hz₁_le
      rw [hinner_eq] at hy_gt
      have hp0_ge : 3 * d / 4 ≤ p 0 := by
        have h2 : dist p z₂ ≤ d / 4 := Metric.mem_closedBall.mp hp2
        have hcoord_le : |p 0 - z₂ 0| ≤ d / 4 := by
          have := PiLp.norm_apply_le (p - z₂) 0
          rw [← dist_eq_norm] at this
          simpa using this.trans h2
        have hz₂0 : z₂ 0 = d := by simp [z₂]
        have := (neg_abs_le (p 0 - z₂ 0))
        linarith
      have hdiff : inner ℝ (y - p) (z₁ - p) - inner ℝ (y - p) (y - p) =
          inner ℝ (y - p) (z₁ - y) := by
        rw [← inner_sub_right]; congr 1; abel
      have hcoord : inner ℝ (y - p) (z₁ - y) = (y 0 - p 0) * (z₁ 0 - y 0) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [y, z₁, mul_comm]
      have hy0 : y 0 = d / 4 + η := by simp [y]
      have hz₁0 : z₁ 0 = 0 := by simp [z₁]
      have hpos_prod : 0 < (y 0 - p 0) * (z₁ 0 - y 0) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith

end Counterexample

end Papers.arxiv_2401_13316
