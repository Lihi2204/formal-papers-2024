module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixin Zhang, "Local convergence of
   simultaneous min-max algorithms to differential equilibrium on Riemannian manifold",
   arXiv:2405.13392 (v3), https://arxiv.org/abs/2405.13392v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import PaperLib.Geometry.Riemannian.HessianComparison
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Whitehead Geodesically Convex Normal Balls and Local Bi-Lipschitz Equivalence

Formalizes the two local Riemannian-geometry ingredients used in the manifold Ostrowski theorem
(Section 3.1, lines 501–505, and Appendix G, lines 1875–1936, of `arXiv:2405.13392v3`):

* `riemannianDist`: the real-valued Riemannian distance `(Manifold.riemannianEDist I x y).toReal`,
  along with guarded triangle and zero-separation properties.
* `IsGeodesicallyConvex` and `exists_geodesicallyConvex_normalBall`: Whitehead's local geodesic
  convexity theorem on an arbitrary smooth boundaryless finite-dimensional Riemannian manifold
  (without completeness or curvature assumptions), producing an open geodesically convex normal
  ball `S' ⊆ U` around `p` that is homeomorphic to open Euclidean balls of the same dimension.
* `exists_nhds_riemannianDist_bilipschitz` and variants (`_of_equiv_norm`, `_cle`, `_linearEquiv`):
  local bi-Lipschitz equivalence between `riemannianDist I p q` and the chart coordinate
  displacement `extChartAt I p q - extChartAt I p p` (Appendix G, eq. (1931)).
* Product-manifold specializations on `M₁ × M₂` under `open scoped TauCeti`, without requiring
  `[MetricSpace Mᵢ]` or `[PreconnectedSpace Mᵢ]`.

## Source correspondence

* Section 3.1 (Definition `Locally convergent`, lines 498–506; `thm:localcvg`).
* Appendix G (construction of `S'_δ`, lines 1875–1882; bi-Lipschitz equivalence eq. (1931)).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2405_13392

/-! ### 1. Real-Valued Riemannian Distance -/

section RiemannianDist

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The real-valued Riemannian distance `(Manifold.riemannianEDist I x y).toReal`. Meaningful on
pairs at finite extended distance (`Manifold.riemannianEDist I x y < ⊤`), in particular on a
neighborhood of any point. -/
def riemannianDist (x y : M) : ℝ :=
  (Manifold.riemannianEDist I x y).toReal

theorem riemannianDist_def (x y : M) :
    riemannianDist I x y = (Manifold.riemannianEDist I x y).toReal := rfl

@[simp]
theorem riemannianDist_self (x : M) : riemannianDist I x x = 0 := by
  simp [riemannianDist, Manifold.riemannianEDist_self]

/-- Symmetry of the real-valued Riemannian distance. -/
theorem riemannianDist_comm (x y : M) :
    riemannianDist I x y = riemannianDist I y x := by
  simp [riemannianDist, Manifold.riemannianEDist_comm]

/-- Nonnegativity of the real-valued Riemannian distance. -/
theorem riemannianDist_nonneg (x y : M) : 0 ≤ riemannianDist I x y :=
  ENNReal.toReal_nonneg

/-- Guarded triangle inequality for `riemannianDist` when both leg extended distances are finite. -/
theorem riemannianDist_triangle_of_lt_top {x y z : M}
    (hxy : Manifold.riemannianEDist I x y < ⊤)
    (hyz : Manifold.riemannianEDist I y z < ⊤) :
    riemannianDist I x z ≤ riemannianDist I x y + riemannianDist I y z := by
  rw [riemannianDist, riemannianDist, riemannianDist, ← ENNReal.toReal_add hxy.ne hyz.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy.ne, hyz.ne⟩)
    Manifold.riemannianEDist_triangle

/-- Zero-separation characterization for `riemannianDist` at finite extended distance on a `T₃`
manifold with continuous Riemannian metric. -/
theorem riemannianDist_eq_zero_iff_of_lt_top [T3Space M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {x y : M} (hxy : Manifold.riemannianEDist I x y < ⊤) :
    riemannianDist I x y = 0 ↔ x = y := by
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have heq : edist x y = Manifold.riemannianEDist I x y := rfl
  rw [riemannianDist, ENNReal.toReal_eq_zero_iff]
  constructor
  · rintro (h0 | htop)
    · exact edist_eq_zero.mp (heq.trans h0)
    · exact absurd (htop ▸ hxy) (lt_irrefl ⊤)
  · rintro rfl
    exact Or.inl Manifold.riemannianEDist_self

end RiemannianDist

/-! ### 2. Geodesically Convex Open Normal Balls (Whitehead) -/

section GeodesicConvexity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (M) in
/-- A subset `S ⊆ M` is **geodesically convex** if every two points `q₁, q₂ ∈ S` are joined by a
minimizing geodesic `γ : ℝ → M` on `[0, 1]` staying inside `S`, and any geodesic on `[0, 1]` from
`q₁` to `q₂` staying in `S` of length at most `riemannianEDist I q₁ q₂` coincides with `γ` on
`[0, 1]`. -/
def IsGeodesicallyConvex (S : Set M) : Prop :=
  ∀ q₁ ∈ S, ∀ q₂ ∈ S,
    ∃ γ : ℝ → M,
      IsGeodesicCurveOn I γ (Icc 0 1) ∧
      MapsTo γ (Icc 0 1) S ∧
      γ 0 = q₁ ∧ γ 1 = q₂ ∧
      Manifold.pathELength I γ 0 1 = Manifold.riemannianEDist I q₁ q₂ ∧
      ∀ η : ℝ → M,
        IsGeodesicCurveOn I η (Icc 0 1) →
        MapsTo η (Icc 0 1) S →
        η 0 = q₁ → η 1 = q₂ →
        Manifold.pathELength I η 0 1 ≤ Manifold.riemannianEDist I q₁ q₂ →
        EqOn η γ (Icc 0 1)

theorem isGeodesicallyConvex_def (S : Set M) :
    IsGeodesicallyConvex I M S ↔
      ∀ q₁ ∈ S, ∀ q₂ ∈ S,
        ∃ γ : ℝ → M,
          IsGeodesicCurveOn I γ (Icc 0 1) ∧
          MapsTo γ (Icc 0 1) S ∧
          γ 0 = q₁ ∧ γ 1 = q₂ ∧
          Manifold.pathELength I γ 0 1 = Manifold.riemannianEDist I q₁ q₂ ∧
          ∀ η : ℝ → M,
            IsGeodesicCurveOn I η (Icc 0 1) →
            MapsTo η (Icc 0 1) S →
            η 0 = q₁ → η 1 = q₂ →
            Manifold.pathELength I η 0 1 ≤ Manifold.riemannianEDist I q₁ q₂ →
            EqOn η γ (Icc 0 1) :=
  Iff.rfl

end GeodesicConvexity

section Whitehead

private def radialScale {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V ≃L[ℝ] W) (v : V) : W :=
  (‖v‖ / ‖L v‖) • L v

private lemma norm_radialScale {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V ≃L[ℝ] W) (v : V) :
    ‖radialScale L v‖ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [radialScale, hv]
  · have hLv : ‖L v‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero_iff L L.injective).mpr hv)
    rw [radialScale, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), div_mul_cancel₀ _ hLv]

private lemma continuous_radialScale {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V ≃L[ℝ] W) :
    Continuous (radialScale L) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    have ht : Filter.Tendsto (fun x : V ↦ ‖radialScale L x‖) (𝓝 0) (𝓝 0) := by
      simp_rw [norm_radialScale]
      simpa using (continuous_norm.tendsto (0 : V))
    have ht' : Filter.Tendsto (radialScale L) (𝓝 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr ht
    rw [ContinuousAt, show radialScale L 0 = 0 by simp [radialScale]]
    exact ht'
  · have hLv : ‖L v‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero_iff L L.injective).mpr hv)
    exact ((continuous_norm.continuousAt.div
      (continuous_norm.continuousAt.comp L.continuous.continuousAt) hLv).smul
      L.continuous.continuousAt)

private lemma radialScale_symm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V ≃L[ℝ] W) (v : V) :
    radialScale L.symm (radialScale L v) = v := by
  by_cases hv : v = 0
  · simp [radialScale, hv]
  · have hLv : ‖L v‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero_iff L L.injective).mpr hv)
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have h1 : radialScale L v = (‖v‖ / ‖L v‖) • L v := rfl
    rw [radialScale, norm_radialScale, h1, map_smul, L.symm_apply_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), smul_smul]
    have hfac : ‖v‖ / (‖v‖ / ‖L v‖ * ‖v‖) * (‖v‖ / ‖L v‖) = 1 := by field_simp
    rw [hfac, one_smul]

private def radialBallHomeomorph {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V ≃L[ℝ] W) (r : ℝ) :
    Metric.ball (0 : V) r ≃ₜ Metric.ball (0 : W) r where
  toFun x :=
    ⟨radialScale L x.1, by
      rw [Metric.mem_ball, dist_zero_right, norm_radialScale]
      exact mem_ball_zero_iff.mp x.2⟩
  invFun y :=
    ⟨radialScale L.symm y.1, by
      rw [Metric.mem_ball, dist_zero_right, norm_radialScale]
      exact mem_ball_zero_iff.mp y.2⟩
  left_inv x := Subtype.ext (radialScale_symm L x.1)
  right_inv y := Subtype.ext (radialScale_symm L.symm y.1)
  continuous_toFun := ((continuous_radialScale L).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_radialScale L.symm).comp continuous_subtype_val).subtype_mk _

private lemma hessian_smul_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (q : M) (a : ℝ) (v w : TangentSpace I q) :
    hessian I f q (a • v) (a • w) = a ^ 2 * hessian I f q v w := by
  rw [hessian_def, hessian_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma exists_nhds_hessian_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) {R₀ : ℝ} (hU₀ : IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R₀))
    {U W : Set M} (hU : U ∈ 𝓝 p) (hW_nhds : W ∈ 𝓝 p) :
    ∃ N₀ : Set M,
      N₀ ⊆ (riemannianExp I M p '' Metric.ball 0 R₀) ∩ W ∩ U ∧
      IsOpen N₀ ∧ p ∈ N₀ ∧
      ∀ q ∈ N₀, ∀ w : TangentSpace I q,
        ‖w‖ ^ 2 ≤ hessian I (fun q ↦ ‖riemannianLog I M p (Metric.ball 0 R₀) q‖ ^ 2) q w w := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let V : Set M := riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R₀
  have hV_open : IsOpen V := hU₀.isOpen_image
  have hpV : p ∈ V := hU₀.self_mem_image
  let g : M → ℝ := fun q ↦ ‖riemannianLog I M p (Metric.ball 0 R₀) q‖ ^ 2
  have hg_smooth : ContMDiffOn I 𝓘(ℝ) ∞ g V :=
    (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hU₀.contMDiffOn_riemannianLog
  have hg_hess_p : ∀ v : TangentSpace I p, hessian I g p v v = 2 * ‖v‖ ^ 2 := by
    intro v
    have hlog_mdiff : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) 2
        (riemannianLog I M p (Metric.ball 0 R₀)) p :=
      (hU₀.contMDiffOn_riemannianLog.contMDiffAt (hV_open.mem_nhds hpV)).of_le (by simp)
    have hmvf : mvfderiv I (riemannianLog I M p (Metric.ball 0 R₀)) p v = v := by
      have h0 : mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 R₀))
          (riemannianExp I M p 0)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v) = v :=
        DFunLike.congr_fun
          (hU₀.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hU₀.zero_mem) v
      have h1 : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v = v :=
        mfderiv_riemannianExp_apply_zero p v
      have h2 := congrArg (fun x : M ↦
        mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 R₀)) x v)
        (riemannianExp_zero (I := I) p)
      have h3 := congrArg (mfderiv I 𝓘(ℝ, TangentSpace I p)
        (riemannianLog I M p (Metric.ball 0 R₀)) (riemannianExp I M p 0)) h1
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact h2.symm.trans (h3.symm.trans h0)
    rw [hessian_norm_sq_comp_of_eq_zero hlog_mdiff hU₀.riemannianLog_self v v, hmvf,
      real_inner_self_eq_norm_sq]
  let e := trivializationAt E (TangentSpace I) p
  have hp_base : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let F_quad : M × E → ℝ := fun z ↦
    hessian I g z.1 (e.symmL ℝ z.1 z.2) (e.symmL ℝ z.1 z.2) - ‖e.symmL ℝ z.1 z.2‖ ^ 2
  have hF_sphere : ∀ u₀ ∈ Metric.sphere (0 : E) 1, ∀ᶠ z : M × E in 𝓝 (p, u₀), 0 < F_quad z := by
    intro u₀ hu₀
    let P : M × E → TangentBundle I M := fun z ↦ TotalSpace.mk' E z.1 (e.symmL ℝ z.1 z.2)
    have hP_contMDiff : ContMDiffAt (I.prod 𝓘(ℝ, E)) I.tangent 0 P (p, u₀) := by
      have hsymm : ContMDiffAt (I.prod 𝓘(ℝ, E)) I.tangent 0 e.toOpenPartialHomeomorph.symm
          (p, u₀) :=
        e.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.mem_target.2 hp_base))
      refine hsymm.congr_of_eventuallyEq ?_
      filter_upwards [(e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hp_base, mem_univ u₀⟩] with z hz
      change TotalSpace.mk z.1 (e.symmL ℝ z.1 z.2) = e.toOpenPartialHomeomorph.symm z
      rw [e.symmL_apply hz.1, e.mk_symm hz.1 z.2]
    have hhess_cont : ContinuousAt
        (fun z : M × E ↦ hessian I g z.1 (e.symmL ℝ z.1 z.2) (e.symmL ℝ z.1 z.2)) (p, u₀) :=
      (contMDiffAt_hessian_pair (n := (0 : ℕ∞ω)) (m := ∞) (k := ∞) (by simp) (by simp)
        hV_open (hg_smooth.of_le (by simp)) (γ := Prod.fst) hpV hP_contMDiff hP_contMDiff
        : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) 0 _ (p, u₀)).continuousAt
    have hnorm_cont : ContinuousAt (fun z : M × E ↦ ‖e.symmL ℝ z.1 z.2‖ ^ 2) (p, u₀) :=
      ((TauCeti.continuous_norm_bundle E (TangentSpace I)).continuousAt.comp
        hP_contMDiff.continuousAt).pow 2
    have hF_cont : ContinuousAt F_quad (p, u₀) := hhess_cont.sub hnorm_cont
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu₀
      norm_num at hu₀
    have heu₀_ne : e.symmL ℝ p u₀ ≠ 0 := by
      intro h0
      apply hu₀_ne
      have h1 := congrArg (e.continuousLinearMapAt ℝ p) h0
      rwa [e.continuousLinearMapAt_symmL hp_base, map_zero] at h1
    have hF_pos : 0 < F_quad (p, u₀) := by
      dsimp only [F_quad]
      rw [hg_hess_p]
      nlinarith [norm_pos_iff.mpr heu₀_ne]
    exact hF_cont.eventually (lt_mem_nhds hF_pos)
  have hF_nhds : ∀ᶠ q in 𝓝 p, ∀ u ∈ Metric.sphere (0 : E) 1, 0 < F_quad (q, u) :=
    (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually hF_sphere
  have hN₀_mem : (V ∩ W ∩ U ∩ e.baseSet) ∩
      {q | ∀ u ∈ Metric.sphere (0 : E) 1, 0 < F_quad (q, u)} ∈ 𝓝 p :=
    inter_mem
      (inter_mem (inter_mem (inter_mem (hV_open.mem_nhds hpV) hW_nhds) hU)
        (e.open_baseSet.mem_nhds hp_base))
      hF_nhds
  obtain ⟨N₀, hN₀_sub, hN₀_open, hpN₀⟩ := mem_nhds_iff.mp hN₀_mem
  refine ⟨N₀, fun q hq ↦ (hN₀_sub hq).1.1, hN₀_open, hpN₀, fun q hq w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw
    simp
  · have hq_base : q ∈ e.baseSet := (hN₀_sub hq).1.2
    let u₀ : E := e.continuousLinearMapAt ℝ q w
    have hu₀_symm : e.symmL ℝ q u₀ = w := e.symmL_continuousLinearMapAt hq_base w
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      apply hw
      rw [← hu₀_symm, h0, map_zero]
    let c : ℝ := ‖u₀‖
    have hc_pos : 0 < c := norm_pos_iff.mpr hu₀_ne
    let u : E := c⁻¹ • u₀
    have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
    have hpos := (hN₀_sub hq).2 u hu_mem
    have heu : e.symmL ℝ q u = c⁻¹ • w := by
      dsimp only [u]
      rw [map_smul, hu₀_symm]
    dsimp only [F_quad] at hpos
    rw [heu, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc_pos.le), mul_pow,
      hessian_smul_smul] at hpos
    have hc2_pos : 0 < (c⁻¹) ^ 2 := pow_pos (inv_pos.mpr hc_pos) 2
    exact le_of_mul_le_mul_left (by linarith) hc2_pos

private lemma convexOn_norm_sq_log_comp_geodesic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M} {R₀ a : ℝ} (hU₀ : IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R₀))
    (ha_pos : 0 < a) {N₀ : Set M}
    (hN₀_V : N₀ ⊆ riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R₀)
    (hN₀_hess : ∀ q ∈ N₀, ∀ w : TangentSpace I q,
      ‖w‖ ^ 2 ≤ hessian I (fun q ↦ ‖riemannianLog I M p (Metric.ball 0 R₀) q‖ ^ 2) q w w)
    {γ : ℝ → M} (hγ_open : IsGeodesicCurveOn I γ (Ioo (-a) (1 + a)))
    (hγ_N₀ : MapsTo γ (Icc 0 1) N₀) :
    ConvexOn ℝ (Icc (0 : ℝ) 1)
      ((fun q ↦ ‖riemannianLog I M p (Metric.ball 0 R₀) q‖ ^ 2) ∘ γ) := by
  let V : Set M := riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R₀
  have hV_open : IsOpen V := hU₀.isOpen_image
  let g : M → ℝ := fun q ↦ ‖riemannianLog I M p (Metric.ball 0 R₀) q‖ ^ 2
  have hg_smooth : ContMDiffOn I 𝓘(ℝ) ∞ g V :=
    (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hU₀.contMDiffOn_riemannianLog
  have hIcc_sub_Ioo : Icc (0 : ℝ) 1 ⊆ Ioo (-a) (1 + a) := fun t ht ↦
    ⟨by linarith [ht.1, ha_pos], by linarith [ht.2, ha_pos]⟩
  have hγ_Icc : IsGeodesicCurveOn I γ (Icc 0 1) :=
    hγ_open.mono (uniqueDiffOn_Icc zero_lt_one) hIcc_sub_Ioo
  have hg_at_of_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, ContMDiffAt I 𝓘(ℝ) 2 g (γ t) := fun t ht ↦
    (hg_smooth.contMDiffAt (hV_open.mem_nhds
      (hN₀_V (hγ_N₀ (Ioo_subset_Icc_self ht))))).of_le (by simp)
  have hdd_t : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∃ v_t : TangentSpace I (γ t),
        HasDerivAt (deriv (g ∘ γ)) (hessian I g (γ t) v_t v_t) t := by
    intro t ht
    have ht_open : t ∈ Ioo (-a) (1 + a) := hIcc_sub_Ioo (Ioo_subset_Icc_self ht)
    let η : ℝ → M := γ ∘ fun u : ℝ ↦ u + t
    have hη_from := hγ_open.isGeodesicCurveOnFrom_comp_add_const ht_open
    have hη0 : η 0 = γ t := by simp [η]
    have hd0 := TauCeti.Manifold.hasDerivAt_deriv_comp_geodesicOn_eq_hessian
      (hg_at_of_Ioo t ht) (isOpen_Ioo.mem_nhds hη_from.zero_mem) hη_from.isGeodesicCurveOn hη0
    have hshift : deriv (g ∘ η) = fun s ↦ deriv (g ∘ γ) (s + t) := by
      funext s
      exact deriv_comp_add_const (g ∘ γ) t s
    refine ⟨hη0 ▸ curveVelocity I η 0, ?_⟩
    have hsub : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := (hasDerivAt_id t).sub_const t
    have hc := HasDerivAt.comp t (by simpa using hd0) hsub
    refine hc.congr_of_eventuallyEq ?_ |> fun h ↦ by simpa using h
    filter_upwards with u
    change deriv (g ∘ γ) u = deriv (g ∘ η) (u - t)
    rw [hshift]
    dsimp only
    rw [sub_add_cancel]
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) ?_ ?_ ?_ ?_
  · exact hg_smooth.continuousOn.comp hγ_Icc.continuousOn (fun t ht ↦ hN₀_V (hγ_N₀ ht))
  · intro t ht
    rw [interior_Icc] at ht
    have ht_open : t ∈ Ioo (-a) (1 + a) := hIcc_sub_Ioo (Ioo_subset_Icc_self ht)
    have hγ_at : ContMDiffAt 𝓘(ℝ) I 2 γ t :=
      hγ_open.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht_open)
    exact ((hg_at_of_Ioo t ht).comp t hγ_at).mdifferentiableAt
      (by norm_num) |>.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨_, hd_t⟩ := hdd_t t ht
    exact hd_t.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v_t, hd_t⟩ := hdd_t t ht
    change 0 ≤ deriv (deriv (g ∘ γ)) t
    rw [hd_t.deriv]
    exact le_trans (sq_nonneg _) (hN₀_hess (γ t) (hγ_N₀ (Ioo_subset_Icc_self ht)) v_t)

/-- **Whitehead's local geodesic convexity theorem**: around any point `p` of a smooth
boundaryless finite-dimensional Riemannian manifold and any neighborhood `U ∈ 𝓝 p`, there exists
`r > 0` such that the open Riemannian ball `S' = {q | riemannianEDist I p q < r}` satisfies
`S' ⊆ U`, is a normal neighborhood of `p`, is geodesically convex (with unique minimizing
geodesics inside `S'`), and is homeomorphic to open Euclidean balls of radius `r`. -/
theorem exists_geodesicallyConvex_normalBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ r > (0 : ℝ), ∃ S' : Set M,
      IsOpen S' ∧ p ∈ S' ∧ S' ⊆ U ∧
      S' = {q | Manifold.riemannianEDist I p q < ENNReal.ofReal r} ∧
      IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) r) ∧
      S' = riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) r ∧
      IsGeodesicallyConvex I M S' ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : TangentSpace I p) r) ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r) ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : E) r) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : IsRiemannianManifold I M := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨R₀, hR₀_pos, W, hW_nhds, hW⟩ :=
    TauCeti.Manifold.exists_mem_nhds_forall_isNormalDomain_ball (I := I) (M := M) p
  have hpW : p ∈ W := mem_of_mem_nhds hW_nhds
  have hU₀ : IsNormalDomain I M p (Metric.ball 0 R₀) := (hW p hpW).1
  let V : Set M := riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) R₀
  let g : M → ℝ := fun q ↦ ‖riemannianLog I M p (Metric.ball 0 R₀) q‖ ^ 2
  obtain ⟨N₀, hN₀_sub, hN₀_open, hpN₀, hN₀_hess⟩ :=
    exists_nhds_hessian_norm_sq_le I p hU₀ hU hW_nhds
  obtain ⟨ε, hε_pos, hε_sub⟩ := EMetric.mem_nhds_iff.mp (hN₀_open.mem_nhds hpN₀)
  let δ : ℝ≥0∞ := min ε (ENNReal.ofReal R₀)
  have hδ_pos : 0 < δ := lt_min hε_pos (ENNReal.ofReal_pos.mpr hR₀_pos)
  obtain ⟨ρ, -, hρ_pos, hρ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ_pos
  have hρ_real_pos : 0 < ρ := ENNReal.ofReal_pos.mp hρ_pos
  let r : ℝ := ρ / 3
  have hr_pos : 0 < r := by positivity
  have h3r_eq : 3 * r = ρ := by dsimp only [r]; ring
  have h3r_lt_R₀ : 3 * r < R₀ := by
    rw [h3r_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).mp (hρ_lt.trans_le (min_le_right _ _))
  have h3r_ball_sub : Metric.eball p (ENNReal.ofReal (3 * r)) ⊆ N₀ := by
    intro q hq
    apply hε_sub
    rw [Metric.mem_eball'] at hq ⊢
    exact hq.trans (h3r_eq ▸ hρ_lt.trans_le (min_le_left _ _))
  let S' : Set M := {q | Manifold.riemannianEDist I p q < ENNReal.ofReal r}
  have hS'_eq_eball : S' = Metric.eball p (ENNReal.ofReal r) := by
    ext q
    rw [mem_ofPred_eq, Metric.mem_eball', IsRiemannianManifold.out (I := I),
      Manifold.riemannianEDist_comm]
  have hS'_sub_3r : S' ⊆ Metric.eball p (ENNReal.ofReal (3 * r)) := by
    intro q hq
    rw [hS'_eq_eball, Metric.mem_eball'] at hq
    rw [Metric.mem_eball']
    exact hq.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hS'_sub_N₀ : S' ⊆ N₀ := hS'_sub_3r.trans h3r_ball_sub
  have hS'_open : IsOpen S' := hS'_eq_eball ▸ Metric.isOpen_eball
  have hpS' : p ∈ S' := by
    rw [hS'_eq_eball]
    exact Metric.mem_eball_self (ENNReal.ofReal_pos.mpr hr_pos)
  have hS'_sub_U : S' ⊆ U := fun q hq ↦ (hN₀_sub (hS'_sub_N₀ hq)).2
  have hUr : IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) r) :=
    hU₀.ball (Metric.ball_subset_ball (by linarith)) hr_pos
  have hS'_img : S' = riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) r := by
    rw [hUr.image_riemannianExp_ball Subset.rfl, hS'_eq_eball]
  have hS'_conv : IsGeodesicallyConvex I M S' := by
    intro q₁ hq₁ q₂ hq₂
    have hq₁W : q₁ ∈ W := (hN₀_sub (hS'_sub_N₀ hq₁)).1.2
    have hq₂W : q₂ ∈ W := (hN₀_sub (hS'_sub_N₀ hq₂)).1.2
    have hq₁_norm : IsNormalDomain I M q₁ (Metric.ball (0 : TangentSpace I q₁) R₀) :=
      (hW q₁ hq₁W).1
    have hW_img : W ⊆ riemannianExp I M q₁ '' Metric.ball (0 : TangentSpace I q₁) R₀ :=
      (hW q₁ hq₁W).2
    have hq₂_img : q₂ ∈ riemannianExp I M q₁ '' Metric.ball (0 : TangentSpace I q₁) R₀ :=
      hW_img hq₂W
    let v : TangentSpace I q₁ := riemannianLog I M q₁ (Metric.ball 0 R₀) q₂
    have hv_ball : v ∈ Metric.ball (0 : TangentSpace I q₁) R₀ := riemannianLog_mem hq₂_img
    have hv_exp : riemannianExp I M q₁ v = q₂ := riemannianExp_riemannianLog hq₂_img
    have hv_enorm : ‖v‖ₑ = edist q₁ q₂ :=
      (hq₁_norm.edist_eq_enorm_riemannianLog_of_mem_ball Subset.rfl hq₂_img).symm
    have hdist_12 : edist q₁ q₂ < ENNReal.ofReal (2 * r) := by
      have h1 : edist q₁ p < ENNReal.ofReal r := by
        rw [edist_comm]
        exact Metric.mem_eball'.mp (hS'_eq_eball ▸ hq₁)
      have h2 : edist p q₂ < ENNReal.ofReal r := Metric.mem_eball'.mp (hS'_eq_eball ▸ hq₂)
      calc edist q₁ q₂ ≤ edist q₁ p + edist p q₂ := edist_triangle _ _ _
        _ < ENNReal.ofReal r + ENNReal.ofReal r := ENNReal.add_lt_add h1 h2
        _ = ENNReal.ofReal (2 * r) := by
          rw [← ENNReal.ofReal_add hr_pos.le hr_pos.le, two_mul]
    have hv_norm_lt : ‖v‖ < 2 * r := by
      have hlt : ‖v‖ₑ < ENNReal.ofReal (2 * r) := hv_enorm ▸ hdist_12
      rw [← ofReal_norm] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    let γ : ℝ → M := fun t ↦ riemannianExp I M q₁ (t • v)
    have hγ0 : γ 0 = q₁ := by simp [γ]
    have hγ1 : γ 1 = q₂ := by simp [γ, hv_exp]
    have hγ_len : Manifold.pathELength I γ 0 1 = Manifold.riemannianEDist I q₁ q₂ := by
      rw [← IsRiemannianManifold.out (I := I) q₁ q₂]
      simpa [γ, hv_exp] using
        hq₁_norm.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl hv_ball
    let a : ℝ := (R₀ / (2 * r) - 1) / 2
    have ha_pos : 0 < a := by
      have h1 : 1 < R₀ / (2 * r) := (one_lt_div (by positivity)).mpr (by linarith)
      dsimp only [a]; linarith
    have ha_mul : (1 + a) * (2 * r) < R₀ := by
      have h1 : 1 + a < R₀ / (2 * r) := by
        have h1' : 1 < R₀ / (2 * r) := (one_lt_div (by positivity)).mpr (by linarith)
        dsimp only [a]; linarith
      exact (lt_div_iff₀ (by positivity)).mp h1
    have hsmul_ball : ∀ t ∈ Ioo (-a) (1 + a), t • v ∈ Metric.ball (0 : TangentSpace I q₁) R₀ := by
      intro t ht
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      have habs : |t| < 1 + a := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
      calc |t| * ‖v‖ ≤ (1 + a) * (2 * r) :=
            mul_le_mul habs.le hv_norm_lt.le (norm_nonneg _) (by linarith)
        _ < R₀ := ha_mul
    have hγ_open : IsGeodesicCurveOn I γ (Ioo (-a) (1 + a)) := by
      have hsub : Ioo (-a) (1 + a) ⊆ geodesicInterval I M q₁ v := fun t ht ↦
        mem_geodesicInterval_iff_smul_mem_expDomain.mpr
          (hq₁_norm.subset_expDomain (hsmul_ball t ht))
      have hmax : IsGeodesicCurveOn I (maximalGeodesic I M q₁ v) (Ioo (-a) (1 + a)) :=
        (isGeodesicCurveOnFrom_maximalGeodesic q₁ v).isGeodesicCurveOn.mono
          (uniqueDiffOn_Ioo _ _) hsub
      exact hmax.congr fun t _ ↦ riemannianExp_smul q₁ v t
    have hIcc_sub_Ioo : Icc (0 : ℝ) 1 ⊆ Ioo (-a) (1 + a) := fun t ht ↦
      ⟨by linarith [ht.1, ha_pos], by linarith [ht.2, ha_pos]⟩
    have hγ_Icc : IsGeodesicCurveOn I γ (Icc 0 1) :=
      hγ_open.mono (uniqueDiffOn_Icc zero_lt_one) hIcc_sub_Ioo
    have hγ_N₀ : MapsTo γ (Icc 0 1) N₀ := by
      intro t ht
      apply h3r_ball_sub
      rw [Metric.mem_eball']
      have htv_ball : t • v ∈ Metric.ball (0 : TangentSpace I q₁) R₀ :=
        hsmul_ball t (hIcc_sub_Ioo ht)
      have hed1 : edist q₁ (γ t) = ‖t • v‖ₑ :=
        hq₁_norm.edist_riemannianExp_eq_of_mem_ball Subset.rfl htv_ball
      have hnorm_tv : ‖t • v‖ < 2 * r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ < 2 * r := by simpa using hv_norm_lt
      have hed2 : edist q₁ (γ t) < ENNReal.ofReal (2 * r) := by
        rw [hed1, ← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnorm_tv
      have hed0 : edist p q₁ < ENNReal.ofReal r := Metric.mem_eball'.mp (hS'_eq_eball ▸ hq₁)
      calc edist p (γ t) ≤ edist p q₁ + edist q₁ (γ t) := edist_triangle _ _ _
        _ < ENNReal.ofReal r + ENNReal.ofReal (2 * r) := ENNReal.add_lt_add hed0 hed2
        _ = ENNReal.ofReal (3 * r) := by
          rw [← ENNReal.ofReal_add hr_pos.le (by positivity)]
          congr 1; ring
    have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (g ∘ γ) :=
      convexOn_norm_sq_log_comp_geodesic hU₀ ha_pos
        (fun q hq ↦ (hN₀_sub hq).1.1) hN₀_hess hγ_open hγ_N₀
    have hg_lt_sq : ∀ q ∈ S', g q < r ^ 2 := by
      intro q hq
      have hqV : q ∈ V := (hN₀_sub (hS'_sub_N₀ hq)).1.1
      have hed : ‖riemannianLog I M p (Metric.ball 0 R₀) q‖ₑ = edist p q :=
        (hU₀.edist_eq_enorm_riemannianLog_of_mem_ball Subset.rfl hqV).symm
      have hq_lt : edist p q < ENNReal.ofReal r := Metric.mem_eball'.mp (hS'_eq_eball ▸ hq)
      have hlog_lt : ‖riemannianLog I M p (Metric.ball 0 R₀) q‖ < r := by
        rw [← hed, ← ofReal_norm] at hq_lt
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hq_lt
      have hlog_nn : 0 ≤ ‖riemannianLog I M p (Metric.ball 0 R₀) q‖ := norm_nonneg _
      nlinarith
    have hγ_S' : MapsTo γ (Icc 0 1) S' := by
      intro t ht
      have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
      have h1_mem : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
      have hle_end := hconv.2 h0_mem h1_mem (sub_nonneg.mpr ht.2) ht.1 (by linarith)
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one] at hle_end
      change g (γ t) ≤ (1 - t) * g (γ 0) + t * g (γ 1) at hle_end
      rw [hγ0, hγ1] at hle_end
      have hg_max : (1 - t) * g q₁ + t * g q₂ < r ^ 2 := by
        have hm : (1 - t) * g q₁ + t * g q₂ ≤ (1 - t) * max (g q₁) (g q₂) + t * max (g q₁) (g q₂) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
        have hlt_max : max (g q₁) (g q₂) < r ^ 2 := max_lt (hg_lt_sq q₁ hq₁) (hg_lt_sq q₂ hq₂)
        linarith
      have hgt_lt : g (γ t) < r ^ 2 := hle_end.trans_lt hg_max
      have hγt_V : γ t ∈ V := (hN₀_sub (hγ_N₀ ht)).1.1
      have hnorm_lt : ‖riemannianLog I M p (Metric.ball 0 R₀) (γ t)‖ < r := by
        by_contra hge
        rw [not_lt] at hge
        have : r ^ 2 ≤ g (γ t) := by
          dsimp only [g]
          exact pow_le_pow_left₀ hr_pos.le hge 2
        linarith
      rw [hS'_eq_eball, Metric.mem_eball',
        hU₀.edist_eq_enorm_riemannianLog_of_mem_ball Subset.rfl hγt_V, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hnorm_lt
    refine ⟨γ, hγ_Icc, hγ_S', hγ0, hγ1, hγ_len, fun η hη hηS hη0 hη1 hηlen ↦ ?_⟩
    have hη_maps : MapsTo η (Icc 0 1) (riemannianExp I M q₁ '' Metric.ball 0 R₀) :=
      fun t ht ↦ hW_img (hN₀_sub (hS'_sub_N₀ (hηS ht))).1.2
    exact hq₁_norm.eqOn_riemannianExp_smul_of_geodesic_pathELength_le hv_ball hη hη_maps hη0
      (hη1.trans hv_exp.symm) (hηlen.trans_eq hγ_len.symm)
  let hHomeoTangent : S' ≃ₜ Metric.ball (0 : TangentSpace I p) r :=
    ((hUr.toPartialDiffeomorph.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource
      (by simp) (by simp [hS'_img])).symm)
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p) :=
    stdOrthonormalBasis ℝ (TangentSpace I p)
  have hto : ∀ x : Metric.ball (0 : TangentSpace I p) r,
      b.repr x.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r := fun x ↦ by
    rw [Metric.mem_ball, dist_zero_right, b.repr.norm_map]
    exact mem_ball_zero_iff.mp x.2
  have hinv : ∀ y : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r,
      b.repr.symm y.1 ∈ Metric.ball (0 : TangentSpace I p) r := fun y ↦ by
    rw [Metric.mem_ball, dist_zero_right, b.repr.symm.norm_map]
    exact mem_ball_zero_iff.mp y.2
  let hHomeoEuclid : Metric.ball (0 : TangentSpace I p) r ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r :=
    { toFun := fun x ↦ ⟨b.repr x.1, hto x⟩
      invFun := fun y ↦ ⟨b.repr.symm y.1, hinv y⟩
      left_inv := fun x ↦ Subtype.ext (b.repr.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (b.repr.apply_symm_apply y.1)
      continuous_toFun := (b.repr.continuous.comp continuous_subtype_val).subtype_mk hto
      continuous_invFun := (b.repr.symm.continuous.comp continuous_subtype_val).subtype_mk hinv }
  let e := trivializationAt E (TangentSpace I) p
  let hHomeoModel : Metric.ball (0 : TangentSpace I p) r ≃ₜ Metric.ball (0 : E) r :=
    radialBallHomeomorph
      (e.continuousLinearEquivAt ℝ p (FiberBundle.mem_baseSet_trivializationAt' p)) r
  exact ⟨r, hr_pos, S', hS'_open, hpS', hS'_sub_U, rfl, hUr, hS'_img, hS'_conv,
    ⟨hHomeoTangent⟩, ⟨hHomeoTangent.trans hHomeoEuclid⟩, ⟨hHomeoTangent.trans hHomeoModel⟩⟩

end Whitehead

/-! ### 3. Local Bi-Lipschitz Equivalence with Chart Coordinates -/

section BiLipschitz

/-- **Local bi-Lipschitz chart-to-Riemannian distance equivalence**: around any point `p` of a
regular `C¹` Riemannian manifold, `riemannianDist I p q` is finite and bi-Lipschitz equivalent to
the model-space coordinate displacement `‖extChartAt I p q - extChartAt I p p‖` on a neighborhood
`W ⊆ (extChartAt I p).source`. -/
theorem exists_nhds_riemannianDist_bilipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [RegularSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) :
    ∃ W ∈ 𝓝 p, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ W ⊆ (extChartAt I p).source ∧
      ∀ q ∈ W,
        Manifold.riemannianEDist I p q < ⊤ ∧
        A * ‖extChartAt I p q - extChartAt I p p‖ ≤ riemannianDist I p q ∧
        riemannianDist I p q ≤ B * ‖extChartAt I p q - extChartAt I p p‖ ∧
        (riemannianDist I p q = 0 ↔ q = p) := by
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let _ : IsRiemannianManifold I M := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨C, hC_pos, hC_ev⟩ := eventually_riemannianEDist_le_edist_extChartAt (I := I) p
  have hlow_ev := TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le
    (I := I) (F := E) p (r := 2) one_lt_two
  let ℓ : TangentSpace I p →L[ℝ] E :=
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p
  let K : ℝ := max ‖ℓ‖ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let A : ℝ := (2 * K)⁻¹
  have hA_pos : 0 < A := inv_pos.mpr (by positivity)
  let B : ℝ := max A (C : ℝ)
  have hAB : A ≤ B := le_max_left _ _
  have hB_pos : 0 < B := hA_pos.trans_le hAB
  have hW_mem : {q | Manifold.riemannianEDist I p q ≤
        C * edist (extChartAt I p p) (extChartAt I p q)} ∩
      {q | ‖ℓ (extChartAt I p q - extChartAt I p p)‖ₑ ≤
        ENNReal.ofReal 2 * ‖ℓ‖ₑ * edist p q} ∩
      (extChartAt I p).source ∈ 𝓝 p :=
    inter_mem
      (inter_mem hC_ev (hlow_ev.mono fun q hq ↦ hq ℓ))
      (extChartAt_source_mem_nhds (I := I) p)
  obtain ⟨W, hW_sub, hW_open, hpW⟩ := mem_nhds_iff.mp hW_mem
  refine ⟨W, hW_open.mem_nhds hpW, A, B, hA_pos, hAB, fun q hq ↦ (hW_sub hq).2, fun q hq ↦ ?_⟩
  have hq_up := (hW_sub hq).1.1
  have hq_low := (hW_sub hq).1.2
  have hq_src : q ∈ (extChartAt I p).source := (hW_sub hq).2
  have hed_eq : edist (extChartAt I p p) (extChartAt I p q) =
      ‖extChartAt I p q - extChartAt I p p‖ₑ := by
    rw [edist_comm, eDist_eq_eNorm_sub]
  have hfin : Manifold.riemannianEDist I p q < ⊤ := by
    refine lt_of_le_of_lt hq_up ?_
    rw [hed_eq]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top
  have hℓ_apply : ℓ (extChartAt I p q - extChartAt I p p) =
      extChartAt I p q - extChartAt I p p :=
    TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self p _
  have hℓ_enorm : ‖ℓ‖ₑ ≤ ENNReal.ofReal K := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hlow_enorm : ‖extChartAt I p q - extChartAt I p p‖ₑ ≤
      ENNReal.ofReal (2 * K) * Manifold.riemannianEDist I p q := by
    rw [← hℓ_apply]
    refine hq_low.trans ?_
    change ENNReal.ofReal 2 * ‖ℓ‖ₑ * Manifold.riemannianEDist I p q ≤ _
    calc ENNReal.ofReal 2 * ‖ℓ‖ₑ * Manifold.riemannianEDist I p q
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal K * Manifold.riemannianEDist I p q := by gcongr
      _ = ENNReal.ofReal (2 * K) * Manifold.riemannianEDist I p q := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
  have hlow_real : ‖extChartAt I p q - extChartAt I p p‖ ≤ (2 * K) * riemannianDist I p q := by
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hlow_enorm
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  have hlow : A * ‖extChartAt I p q - extChartAt I p p‖ ≤ riemannianDist I p q := by
    dsimp only [A]
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hlow_real
  have hup_enorm : Manifold.riemannianEDist I p q ≤
      ENNReal.ofReal B * ‖extChartAt I p q - extChartAt I p p‖ₑ := by
    refine hq_up.trans ?_
    rw [hed_eq]
    gcongr
    have hCB : (C : ℝ) ≤ B := le_max_right _ _
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hCB
  have hup : riemannianDist I p q ≤ B * ‖extChartAt I p q - extChartAt I p p‖ := by
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hup_enorm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_pos.le, toReal_eNorm] at hto
    exact hto
  have hzero : riemannianDist I p q = 0 ↔ q = p := by
    constructor
    · intro h0
      have hnorm0 : ‖extChartAt I p q - extChartAt I p p‖ = 0 := by
        have hle : A * ‖extChartAt I p q - extChartAt I p p‖ ≤ 0 := h0 ▸ hlow
        have hge : 0 ≤ A * ‖extChartAt I p q - extChartAt I p p‖ :=
          mul_nonneg hA_pos.le (norm_nonneg _)
        have hmul0 : A * ‖extChartAt I p q - extChartAt I p p‖ = 0 := le_antisymm hle hge
        exact (mul_eq_zero.mp hmul0).resolve_left hA_pos.ne'
      have hsub0 : extChartAt I p q = extChartAt I p p := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      exact (extChartAt I p).injOn hq_src (mem_extChartAt_source p) hsub0
    · rintro rfl
      exact riemannianDist_self I q
  exact ⟨hfin, hlow, hup, hzero⟩

/-- Variant of `exists_nhds_riemannianDist_bilipschitz` assuming an `IsContMDiffRiemannianBundle`
instance of smoothness `k`. -/
theorem exists_nhds_riemannianDist_bilipschitz_of_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (k : ℕ∞ω)
    {M : Type*} [TopologicalSpace M] [RegularSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (p : M) :
    ∃ W ∈ 𝓝 p, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ W ⊆ (extChartAt I p).source ∧
      ∀ q ∈ W,
        Manifold.riemannianEDist I p q < ⊤ ∧
        A * ‖extChartAt I p q - extChartAt I p p‖ ≤ riemannianDist I p q ∧
        riemannianDist I p q ≤ B * ‖extChartAt I p q - extChartAt I p p‖ ∧
        (riemannianDist I p q = 0 ↔ q = p) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := k)
  exact exists_nhds_riemannianDist_bilipschitz I p

/-- Local bi-Lipschitz equivalence between `riemannianDist I p q` and an arbitrary norm-equivalent
gauge `n` on chart displacements `extChartAt I p q - extChartAt I p p`. -/
theorem exists_nhds_riemannianDist_bilipschitz_of_equiv_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [RegularSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) (n : E → ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : ∀ u : E, c₁ * ‖u‖ ≤ n u ∧ n u ≤ c₂ * ‖u‖) :
    ∃ W ∈ 𝓝 p, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ W ⊆ (extChartAt I p).source ∧
      ∀ q ∈ W,
        Manifold.riemannianEDist I p q < ⊤ ∧
        A * n (extChartAt I p q - extChartAt I p p) ≤ riemannianDist I p q ∧
        riemannianDist I p q ≤ B * n (extChartAt I p q - extChartAt I p p) ∧
        (riemannianDist I p q = 0 ↔ q = p) := by
  obtain ⟨W, hW, A₀, B₀, hA₀, hAB₀, hsrc, hbound⟩ :=
    exists_nhds_riemannianDist_bilipschitz I p
  refine ⟨W, hW, A₀ / c₂, max (A₀ / c₂) (B₀ / c₁), by positivity, le_max_left _ _, hsrc,
    fun q hq ↦ ?_⟩
  obtain ⟨hfin, hlow, hup, hzero⟩ := hbound q hq
  obtain ⟨hn_low, hn_up⟩ := hn (extChartAt I p q - extChartAt I p p)
  have hB₀ : 0 ≤ B₀ := (hA₀.trans_le hAB₀).le
  refine ⟨hfin, ?_, ?_, hzero⟩
  · calc (A₀ / c₂) * n (extChartAt I p q - extChartAt I p p)
        ≤ (A₀ / c₂) * (c₂ * ‖extChartAt I p q - extChartAt I p p‖) :=
          mul_le_mul_of_nonneg_left hn_up (by positivity)
      _ = A₀ * ‖extChartAt I p q - extChartAt I p p‖ := by field_simp
      _ ≤ riemannianDist I p q := hlow
  · calc riemannianDist I p q ≤ B₀ * ‖extChartAt I p q - extChartAt I p p‖ := hup
      _ = (B₀ / c₁) * (c₁ * ‖extChartAt I p q - extChartAt I p p‖) := by field_simp
      _ ≤ (B₀ / c₁) * n (extChartAt I p q - extChartAt I p p) :=
        mul_le_mul_of_nonneg_left hn_low (by positivity)
      _ ≤ max (A₀ / c₂) (B₀ / c₁) * n (extChartAt I p q - extChartAt I p p) := by
        refine mul_le_mul_of_nonneg_right (le_max_right _ _) ?_
        exact (mul_nonneg hc₁.le (norm_nonneg _)).trans hn_low

/-- Variant of `exists_nhds_riemannianDist_bilipschitz_of_equiv_norm` assuming
`IsContMDiffRiemannianBundle I k`. -/
theorem exists_nhds_riemannianDist_bilipschitz_of_equiv_norm_of_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (k : ℕ∞ω)
    {M : Type*} [TopologicalSpace M] [RegularSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (p : M) (n : E → ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : ∀ u : E, c₁ * ‖u‖ ≤ n u ∧ n u ≤ c₂ * ‖u‖) :
    ∃ W ∈ 𝓝 p, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ W ⊆ (extChartAt I p).source ∧
      ∀ q ∈ W,
        Manifold.riemannianEDist I p q < ⊤ ∧
        A * n (extChartAt I p q - extChartAt I p p) ≤ riemannianDist I p q ∧
        riemannianDist I p q ≤ B * n (extChartAt I p q - extChartAt I p p) ∧
        (riemannianDist I p q = 0 ↔ q = p) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := k)
  exact exists_nhds_riemannianDist_bilipschitz_of_equiv_norm I p n hc₁ hc₂ hn

/-- Local bi-Lipschitz distance equivalence with respect to a norm pulled back along a continuous
linear equivalence `L : E ≃L[ℝ] E'`. -/
theorem exists_nhds_riemannianDist_bilipschitz_cle
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [RegularSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) (L : E ≃L[ℝ] E') :
    ∃ W ∈ 𝓝 p, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ W ⊆ (extChartAt I p).source ∧
      ∀ q ∈ W,
        Manifold.riemannianEDist I p q < ⊤ ∧
        A * ‖L (extChartAt I p q - extChartAt I p p)‖ ≤ riemannianDist I p q ∧
        riemannianDist I p q ≤ B * ‖L (extChartAt I p q - extChartAt I p p)‖ ∧
        (riemannianDist I p q = 0 ↔ q = p) := by
  let K₁ : ℝ := max ‖(L.symm : E' →L[ℝ] E)‖ 1
  let K₂ : ℝ := max ‖(L : E →L[ℝ] E')‖ 1
  have hK₁ : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK₂ : 0 < K₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine exists_nhds_riemannianDist_bilipschitz_of_equiv_norm I p (fun u ↦ ‖L u‖)
    (inv_pos.mpr hK₁) hK₂ fun u ↦ ⟨?_, ?_⟩
  · have hu : ‖u‖ ≤ K₁ * ‖L u‖ := by
      calc ‖u‖ = ‖L.symm (L u)‖ := by simp
        _ ≤ ‖(L.symm : E' →L[ℝ] E)‖ * ‖L u‖ := (L.symm : E' →L[ℝ] E).le_opNorm _
        _ ≤ K₁ * ‖L u‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact (inv_mul_le_iff₀ hK₁).mpr hu
  · calc ‖L u‖ ≤ ‖(L : E →L[ℝ] E')‖ * ‖u‖ := (L : E →L[ℝ] E').le_opNorm _
      _ ≤ K₂ * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- Variant of `exists_nhds_riemannianDist_bilipschitz_cle` assuming
`IsContMDiffRiemannianBundle I k`. -/
theorem exists_nhds_riemannianDist_bilipschitz_cle_of_contMDiff
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (k : ℕ∞ω)
    {M : Type*} [TopologicalSpace M] [RegularSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (p : M) (L : E ≃L[ℝ] E') :
    ∃ W ∈ 𝓝 p, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ W ⊆ (extChartAt I p).source ∧
      ∀ q ∈ W,
        Manifold.riemannianEDist I p q < ⊤ ∧
        A * ‖L (extChartAt I p q - extChartAt I p p)‖ ≤ riemannianDist I p q ∧
        riemannianDist I p q ≤ B * ‖L (extChartAt I p q - extChartAt I p p)‖ ∧
        (riemannianDist I p q = 0 ↔ q = p) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := k)
  exact exists_nhds_riemannianDist_bilipschitz_cle I p L

/-- Local bi-Lipschitz distance equivalence with respect to a norm pulled back along a linear
equivalence `L : E ≃ₗ[ℝ] E'` when `E` is finite-dimensional. -/
theorem exists_nhds_riemannianDist_bilipschitz_linearEquiv
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [RegularSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) (L : E ≃ₗ[ℝ] E') :
    ∃ W ∈ 𝓝 p, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ W ⊆ (extChartAt I p).source ∧
      ∀ q ∈ W,
        Manifold.riemannianEDist I p q < ⊤ ∧
        A * ‖L (extChartAt I p q - extChartAt I p p)‖ ≤ riemannianDist I p q ∧
        riemannianDist I p q ≤ B * ‖L (extChartAt I p q - extChartAt I p p)‖ ∧
        (riemannianDist I p q = 0 ↔ q = p) :=
  exists_nhds_riemannianDist_bilipschitz_cle I p L.toContinuousLinearEquiv

/-- Variant of `exists_nhds_riemannianDist_bilipschitz_linearEquiv` assuming
`IsContMDiffRiemannianBundle I k`. -/
theorem exists_nhds_riemannianDist_bilipschitz_linearEquiv_of_contMDiff
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (k : ℕ∞ω)
    {M : Type*} [TopologicalSpace M] [RegularSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (p : M) (L : E ≃ₗ[ℝ] E') :
    ∃ W ∈ 𝓝 p, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ W ⊆ (extChartAt I p).source ∧
      ∀ q ∈ W,
        Manifold.riemannianEDist I p q < ⊤ ∧
        A * ‖L (extChartAt I p q - extChartAt I p p)‖ ≤ riemannianDist I p q ∧
        riemannianDist I p q ≤ B * ‖L (extChartAt I p q - extChartAt I p p)‖ ∧
        (riemannianDist I p q = 0 ↔ q = p) :=
  exists_nhds_riemannianDist_bilipschitz_cle_of_contMDiff I k p L.toContinuousLinearEquiv

/-- Combined Whitehead convex normal ball and local bi-Lipschitz distance equivalence on `S'`. -/
theorem exists_geodesicallyConvex_normalBall_bilipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p : M) {U : Set M} (hU : U ∈ 𝓝 p) (n : E → ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : ∀ u : E, c₁ * ‖u‖ ≤ n u ∧ n u ≤ c₂ * ‖u‖) :
    ∃ r > (0 : ℝ), ∃ S' : Set M, ∃ A B : ℝ,
      IsOpen S' ∧ p ∈ S' ∧ S' ⊆ U ∧ S' ⊆ (extChartAt I p).source ∧
      S' = {q | Manifold.riemannianEDist I p q < ENNReal.ofReal r} ∧
      IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) r) ∧
      S' = riemannianExp I M p '' Metric.ball (0 : TangentSpace I p) r ∧
      IsGeodesicallyConvex I M S' ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : TangentSpace I p) r) ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r) ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : E) r) ∧
      0 < A ∧ A ≤ B ∧
      ∀ q ∈ S',
        Manifold.riemannianEDist I p q < ⊤ ∧
        A * n (extChartAt I p q - extChartAt I p p) ≤ riemannianDist I p q ∧
        riemannianDist I p q ≤ B * n (extChartAt I p q - extChartAt I p p) ∧
        (riemannianDist I p q = 0 ↔ q = p) := by
  obtain ⟨W, hW, A, B, hA, hAB, hsrc, hbilip⟩ :=
    exists_nhds_riemannianDist_bilipschitz_of_equiv_norm_of_contMDiff I ∞ p n hc₁ hc₂ hn
  obtain ⟨r, hr, S', hS'_open, hpS', hS'_sub, hS'_ball, hUr, hS'_img, hconv, hH1, hH2, hH3⟩ :=
    exists_geodesicallyConvex_normalBall I p (inter_mem hU hW)
  refine ⟨r, hr, S', A, B, hS'_open, hpS', hS'_sub.trans inter_subset_left,
    (hS'_sub.trans inter_subset_right).trans hsrc, hS'_ball, hUr, hS'_img, hconv,
    hH1, hH2, hH3, hA, hAB, fun q hq ↦ hbilip q (hS'_sub hq).2⟩

end BiLipschitz

/-! ### 4. Product-Manifold Specializations -/

section Prod

open scoped TauCeti

/-- Whitehead's local geodesic convexity theorem specialized to a Riemannian product manifold
`M₁ × M₂`, without requiring `[MetricSpace Mᵢ]` or `[PreconnectedSpace Mᵢ]`. -/
theorem exists_geodesicallyConvex_normalBall_prod
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [T3Space M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [T3Space M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (z₀ : M₁ × M₂) {U : Set (M₁ × M₂)} (hU : U ∈ 𝓝 z₀) :
    ∃ r > (0 : ℝ), ∃ S' : Set (M₁ × M₂),
      IsOpen S' ∧ z₀ ∈ S' ∧ S' ⊆ U ∧
      S' = {z | Manifold.riemannianEDist (I₁.prod I₂) z₀ z < ENNReal.ofReal r} ∧
      IsNormalDomain (I₁.prod I₂) (M₁ × M₂) z₀ (Metric.ball (0 : TangentSpace (I₁.prod I₂) z₀) r) ∧
      S' = riemannianExp (I₁.prod I₂) (M₁ × M₂) z₀ ''
        Metric.ball (0 : TangentSpace (I₁.prod I₂) z₀) r ∧
      IsGeodesicallyConvex (I₁.prod I₂) (M₁ × M₂) S' ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : TangentSpace (I₁.prod I₂) z₀) r) ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (E₁ × E₂)))) r) ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : E₁ × E₂) r) :=
  exists_geodesicallyConvex_normalBall (I₁.prod I₂) z₀ hU

/-- Product-manifold specialization of `exists_nhds_riemannianDist_bilipschitz`. -/
theorem exists_nhds_riemannianDist_bilipschitz_prod
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    {M₁ : Type*} [TopologicalSpace M₁] [RegularSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContinuousRiemannianBundle E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    {M₂ : Type*} [TopologicalSpace M₂] [RegularSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContinuousRiemannianBundle E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (z₀ : M₁ × M₂) :
    ∃ W ∈ 𝓝 z₀, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ W ⊆ (extChartAt (I₁.prod I₂) z₀).source ∧
      ∀ z ∈ W,
        Manifold.riemannianEDist (I₁.prod I₂) z₀ z < ⊤ ∧
        A * ‖extChartAt (I₁.prod I₂) z₀ z - extChartAt (I₁.prod I₂) z₀ z₀‖ ≤
          riemannianDist (I₁.prod I₂) z₀ z ∧
        riemannianDist (I₁.prod I₂) z₀ z ≤
          B * ‖extChartAt (I₁.prod I₂) z₀ z - extChartAt (I₁.prod I₂) z₀ z₀‖ ∧
        (riemannianDist (I₁.prod I₂) z₀ z = 0 ↔ z = z₀) :=
  exists_nhds_riemannianDist_bilipschitz (I₁.prod I₂) z₀

/-- Product-manifold specialization of `exists_nhds_riemannianDist_bilipschitz_of_equiv_norm`. -/
theorem exists_nhds_riemannianDist_bilipschitz_of_equiv_norm_prod
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    {M₁ : Type*} [TopologicalSpace M₁] [RegularSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContinuousRiemannianBundle E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    {M₂ : Type*} [TopologicalSpace M₂] [RegularSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContinuousRiemannianBundle E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (z₀ : M₁ × M₂) (n : E₁ × E₂ → ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : ∀ u : E₁ × E₂, c₁ * ‖u‖ ≤ n u ∧ n u ≤ c₂ * ‖u‖) :
    ∃ W ∈ 𝓝 z₀, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ W ⊆ (extChartAt (I₁.prod I₂) z₀).source ∧
      ∀ z ∈ W,
        Manifold.riemannianEDist (I₁.prod I₂) z₀ z < ⊤ ∧
        A * n (extChartAt (I₁.prod I₂) z₀ z - extChartAt (I₁.prod I₂) z₀ z₀) ≤
          riemannianDist (I₁.prod I₂) z₀ z ∧
        riemannianDist (I₁.prod I₂) z₀ z ≤
          B * n (extChartAt (I₁.prod I₂) z₀ z - extChartAt (I₁.prod I₂) z₀ z₀) ∧
        (riemannianDist (I₁.prod I₂) z₀ z = 0 ↔ z = z₀) :=
  exists_nhds_riemannianDist_bilipschitz_of_equiv_norm (I₁.prod I₂) z₀ n hc₁ hc₂ hn

/-- Variant of `exists_nhds_riemannianDist_bilipschitz_of_equiv_norm_prod` assuming
`IsContMDiffRiemannianBundle` on both factors. -/
theorem exists_nhds_riemannianDist_bilipschitz_of_equiv_norm_prod_of_contMDiff
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) (k₁ : ℕ∞ω)
    {M₁ : Type*} [TopologicalSpace M₁] [RegularSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ k₁ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) (k₂ : ℕ∞ω)
    {M₂ : Type*} [TopologicalSpace M₂] [RegularSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ k₂ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (z₀ : M₁ × M₂) (n : E₁ × E₂ → ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : ∀ u : E₁ × E₂, c₁ * ‖u‖ ≤ n u ∧ n u ≤ c₂ * ‖u‖) :
    ∃ W ∈ 𝓝 z₀, ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ W ⊆ (extChartAt (I₁.prod I₂) z₀).source ∧
      ∀ z ∈ W,
        Manifold.riemannianEDist (I₁.prod I₂) z₀ z < ⊤ ∧
        A * n (extChartAt (I₁.prod I₂) z₀ z - extChartAt (I₁.prod I₂) z₀ z₀) ≤
          riemannianDist (I₁.prod I₂) z₀ z ∧
        riemannianDist (I₁.prod I₂) z₀ z ≤
          B * n (extChartAt (I₁.prod I₂) z₀ z - extChartAt (I₁.prod I₂) z₀ z₀) ∧
        (riemannianDist (I₁.prod I₂) z₀ z = 0 ↔ z = z₀) := by
  let _ : IsContinuousRiemannianBundle E₁ (fun x : M₁ ↦ TangentSpace I₁ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₁) (n := k₁)
  let _ : IsContinuousRiemannianBundle E₂ (fun y : M₂ ↦ TangentSpace I₂ y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₂) (n := k₂)
  exact exists_nhds_riemannianDist_bilipschitz_of_equiv_norm (I₁.prod I₂) z₀ n hc₁ hc₂ hn

/-- Combined Whitehead convex normal ball and local bi-Lipschitz distance equivalence on a product
manifold `M₁ × M₂` without requiring `[MetricSpace Mᵢ]` or `[PreconnectedSpace Mᵢ]`. -/
theorem exists_geodesicallyConvex_normalBall_bilipschitz_prod
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [T3Space M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [T3Space M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (z₀ : M₁ × M₂) {U : Set (M₁ × M₂)} (hU : U ∈ 𝓝 z₀)
    (n : E₁ × E₂ → ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : ∀ u : E₁ × E₂, c₁ * ‖u‖ ≤ n u ∧ n u ≤ c₂ * ‖u‖) :
    ∃ r > (0 : ℝ), ∃ S' : Set (M₁ × M₂), ∃ A B : ℝ,
      IsOpen S' ∧ z₀ ∈ S' ∧ S' ⊆ U ∧ S' ⊆ (extChartAt (I₁.prod I₂) z₀).source ∧
      S' = {z | Manifold.riemannianEDist (I₁.prod I₂) z₀ z < ENNReal.ofReal r} ∧
      IsNormalDomain (I₁.prod I₂) (M₁ × M₂) z₀ (Metric.ball (0 : TangentSpace (I₁.prod I₂) z₀) r) ∧
      S' = riemannianExp (I₁.prod I₂) (M₁ × M₂) z₀ ''
        Metric.ball (0 : TangentSpace (I₁.prod I₂) z₀) r ∧
      IsGeodesicallyConvex (I₁.prod I₂) (M₁ × M₂) S' ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : TangentSpace (I₁.prod I₂) z₀) r) ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (E₁ × E₂)))) r) ∧
      Nonempty (S' ≃ₜ Metric.ball (0 : E₁ × E₂) r) ∧
      0 < A ∧ A ≤ B ∧
      ∀ z ∈ S',
        Manifold.riemannianEDist (I₁.prod I₂) z₀ z < ⊤ ∧
        A * n (extChartAt (I₁.prod I₂) z₀ z - extChartAt (I₁.prod I₂) z₀ z₀) ≤
          riemannianDist (I₁.prod I₂) z₀ z ∧
        riemannianDist (I₁.prod I₂) z₀ z ≤
          B * n (extChartAt (I₁.prod I₂) z₀ z - extChartAt (I₁.prod I₂) z₀ z₀) ∧
        (riemannianDist (I₁.prod I₂) z₀ z = 0 ↔ z = z₀) :=
  exists_geodesicallyConvex_normalBall_bilipschitz (I₁.prod I₂) z₀ hU n hc₁ hc₂ hn

end Prod

end Papers.arxiv_2405_13392
