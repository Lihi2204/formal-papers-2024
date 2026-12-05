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

public import «Papers».arxiv_2401_13316.Preliminaries

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# Walter's Variational Inequality and Tangent-Cone Interior Characterization

This module formalizes the first-variation distance formulas, Walter's metric-projection
variational inequality (Lemma 2.4, `\label{roth2}`), the outward normal projection lemma, the
interior-point tangent-cone characterization (Remark 2.3), and the normal-cone reformulation
(Lemma 2.5, `\label{roth3}`) from Section 2 of Zhou, Liu, Min, Zhang, and Huang
(`arXiv:2401.13316v1`).

## Main declarations

* `Papers.«arxiv-2401.13316».cast_mfderiv_riemannianExp_bundleLogVec_eq_neg`,
  `Papers.«arxiv-2401.13316».hasDerivAt_dist_sq_riemannianExp_zero`
* `Papers.«arxiv-2401.13316».inner_bundleLogVec_le_zero_of_mem_ball_convex`,
  `Papers.«arxiv-2401.13316».inner_bundleLogVec_le_zero_of_mem_radialInteriorDirections`,
  `Papers.«arxiv-2401.13316».riemannianExp_smul_mem_diff_of_metricProj_eq`,
  `Papers.«arxiv-2401.13316».exists_pos_metricProj_riemannianExp_eq`
* `Papers.«arxiv-2401.13316».mem_interior_iff_tangentCone_eq_univ`,
  `Papers.«arxiv-2401.13316».bundleLogVec_mem_normalCone_of_mem_diff`

## Source correspondence

* `main.tex` (`arXiv:2401.13316v1`), Section 2:
  * Lemma 2.4 (`\label{roth2}`): `inner_bundleLogVec_le_zero_of_mem_radialInteriorDirections`,
    `riemannianExp_smul_mem_diff_of_metricProj_eq`
  * Remark 2.3: `mem_interior_iff_tangentCone_eq_univ`
  * Lemma 2.5 (`\label{roth3}`): `bundleLogVec_mem_normalCone_of_mem_diff`.
-/

@[expose] public section

open Bundle Filter Function GeodesicConvex Manifold Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2401_13316

section Helpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem mk_eq_cast_eq {x y : M} (h : x = y) (v : TangentSpace I x) :
    (TotalSpace.mk' E x v : TangentBundle I M) = TotalSpace.mk' E y (h ▸ v) := by
  subst h; rfl

private theorem eq_cast_of_heq {a b : M} (hab : a = b)
    (u : TangentSpace I a) (v : TangentSpace I b) (h : HEq u v) :
    u = hab.symm ▸ v := by
  subst hab; exact eq_of_heq h

private theorem cast_neg_eq {x y : M} (h : x = y) (v : TangentSpace I x) (w : TangentSpace I y) :
    (h ▸ (-v) : TangentSpace I y) = w ↔ (h ▸ v : TangentSpace I y) = -w := by
  subst h; exact neg_eq_iff_eq_neg

private theorem cast_smul {x y : M} (h : x = y) (c : ℝ) (v : TangentSpace I x) :
    (h ▸ (c • v) : TangentSpace I y) = c • (h ▸ v) := by
  subst h; rfl

end Helpers

section VariationalInequality

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem inner_mgradient_eq_of_mk_eq {f : M → ℝ} {x y : M} {v : TangentSpace I x}
    {w : TangentSpace I y}
    (h : (TotalSpace.mk' E x v : TangentBundle I M) = TotalSpace.mk' E y w) :
    ⟪mgradient I f x, v⟫_ℝ = ⟪mgradient I f y, w⟫_ℝ := by
  obtain ⟨hx, hv⟩ := TotalSpace.ext_iff.mp h
  have hxy : x = y := hx
  have hv' : v = hxy.symm ▸ w := eq_cast_of_heq hxy v w hv
  subst hv'
  subst hxy
  rfl

omit [I.Boundaryless] in
private theorem cast_mfderiv_congr {x : M} {v₁ v₂ : TangentSpace I x}
    (w₁ w₂ : TangentSpace I x) (hv : v₁ = v₂) (hw : w₁ = w₂)
    {y : M} (h₁ : riemannianExp I M x v₁ = y) (h₂ : riemannianExp I M x v₂ = y) :
    (h₁ ▸ (mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) v₁) w₁ : TangentSpace I y) =
      (h₂ ▸ (mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) v₂) w₂) := by
  subst hv; subst hw; rfl

omit [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mgradient_comp_hasDerivAt_eq {f : M → ℝ} {g : ℝ → ℝ} {x : M} {c : ℝ}
    (hg : HasDerivAt g c (f x)) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    mgradient I (g ∘ f) x = c • mgradient I f x := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_mgradient, inner_smul_left, RCLike.conj_to_real, inner_mgradient]
  have hg_mfd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (f x)
      (ContinuousLinearMap.toSpanSingleton ℝ c) :=
    HasFDerivAt.hasMFDerivAt hg
  have hcomp : HasMFDerivAt I 𝓘(ℝ, ℝ) (g ∘ f) x
      ((ContinuousLinearMap.toSpanSingleton ℝ c).comp (mfderiv I 𝓘(ℝ, ℝ) f x)) :=
    hg_mfd.comp x hf.hasMFDerivAt
  rw [show mvfderiv I (g ∘ f) x = mfderiv I 𝓘(ℝ, ℝ) (g ∘ f) x from rfl, hcomp.mfderiv]
  exact mul_comm _ _

variable [IsRiemannianManifold I M]

/-- Velocity comparison between a minimal geodesic `t ↦ exp_{q*} (t • u)` at `t = 0` and its
reversal `t ↦ exp_q ((1 - t) • log_q q*)` at `t = 0`:
`(hexp_vq ▸ mfderiv ... (riemannianExp I M q) vq vq) = - bundleLogVec I M q* q`. -/
theorem cast_mfderiv_riemannianExp_bundleLogVec_eq_neg {q q_star : M}
    (hqqs : (q, q_star) ∈ geodesicLogDomainPair I M)
    (hqsq : (q_star, q) ∈ geodesicLogDomainPair I M) :
    (riemannianExp_bundleLogVec hqqs ▸
      mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q)
        (bundleLogVec I M q q_star) (bundleLogVec I M q q_star) :
      TangentSpace I q_star) = -bundleLogVec I M q_star q := by
  let u : TangentSpace I q_star := bundleLogVec I M q_star q
  let vq : TangentSpace I q := bundleLogVec I M q q_star
  have hu_norm : ‖u‖ < geodesicNormalRadius I M q_star :=
    norm_bundleLogVec_lt_geodesicNormalRadius hqsq
  have hvq_norm : ‖vq‖ < geodesicNormalRadius I M q :=
    norm_bundleLogVec_lt_geodesicNormalRadius hqqs
  have hexp_vq : riemannianExp I M q vq = q_star := riemannianExp_bundleLogVec hqqs
  have hexp_u : riemannianExp I M q_star u = q := riemannianExp_bundleLogVec hqsq
  have hN_q := isNormalDomain_ball_geodesicNormalRadius (I := I) q
  have hN_qs := isNormalDomain_ball_geodesicNormalRadius (I := I) q_star
  let rev : ℝ → M := fun t ↦ riemannianExp I M q ((1 - t) • vq)
  let fwd : ℝ → M := fun t ↦ riemannianExp I M q_star (t • u)
  have h0_int : (0 : ℝ) ∈ geodesicInterval I M q vq :=
    hN_q.mem_geodesicInterval (mem_ball_zero_iff.mpr hvq_norm) le_rfl zero_le_one
  have h1_int : (1 : ℝ) ∈ geodesicInterval I M q vq :=
    hN_q.mem_geodesicInterval (mem_ball_zero_iff.mpr hvq_norm) zero_le_one le_rfl
  have hrev_geo : IsGeodesicCurveOn I rev (Icc 0 1) := by
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
      Metric.mem_nhds_iff.mp (isOpen_geodesicInterval.mem_nhds h0_int)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
      Metric.mem_nhds_iff.mp (isOpen_geodesicInterval.mem_nhds h1_int)
    let δ := min δ₀ δ₁
    have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
    have hmax := (isGeodesicCurveOnFrom_maximalGeodesic q vq).isGeodesicCurveOn
    have hmax_oo : IsGeodesicCurveOn I (maximalGeodesic I M q vq) (Ioo (-δ) (1 + δ)) := by
      refine hmax.mono (uniqueDiffOn_Ioo _ _) fun s hs ↦ ?_
      by_cases hs0 : s < 0
      · exact hδ₀_sub (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, sub_zero, abs_of_neg hs0]; linarith [hs.1, min_le_left δ₀ δ₁]))
      · push Not at hs0
        by_cases hs1 : s ≤ 1
        · exact hN_q.mem_geodesicInterval (mem_ball_zero_iff.mpr hvq_norm) hs0 hs1
        · push Not at hs1
          exact hδ₁_sub (Metric.mem_ball.mpr (by
            rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2, min_le_right δ₀ δ₁]))
    have hshift := hmax_oo.isGeodesicCurveOnFrom_comp_add_const
      (by constructor <;> linarith : (1 : ℝ) ∈ Ioo (-δ) (1 + δ))
    have hneg := hshift.comp_mul_left (-1) (uniqueDiffOn_Icc zero_lt_one)
      (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      ⟨le_rfl, zero_le_one⟩
    exact hneg.isGeodesicCurveOn.congr fun t _ ↦ by
      dsimp [rev]
      rw [← riemannianExp_smul]
      ring_nf
  have hrev0 : rev 0 = q_star := by dsimp [rev]; rw [sub_zero, one_smul, hexp_vq]
  have hrev1 : rev 1 = q := by dsimp [rev]; rw [sub_self, zero_smul, riemannianExp_zero]
  have hfwd0 : fwd 0 = q_star := by dsimp [fwd]; rw [zero_smul, riemannianExp_zero]
  have hrev_len : pathELength I rev 0 1 = edist q_star q := by
    have h1 := hN_q.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl
      (mem_ball_zero_iff.mpr hvq_norm)
    have hcongr_rev : EqOn (fun t : ℝ ↦ rev (1 - t))
        (fun t : ℝ ↦ riemannianExp I M q (t • vq)) (Icc 0 1) := fun t _ ↦ by
      dsimp [rev]; rw [sub_sub_cancel]
    have hflip : pathELength I (fun t : ℝ ↦ rev (1 - t)) 0 1 = pathELength I rev 0 1 := by
      have := Manifold.pathELength_comp_of_antitoneOn (I := I) (γ := rev)
        (f := fun t : ℝ ↦ 1 - t) (a := 0) (b := 1) zero_le_one
        (fun a _ b _ hab ↦ by linarith) (by fun_prop) (by simpa using hrev_geo.mdifferentiableOn)
      change pathELength I (rev ∘ fun t : ℝ ↦ 1 - t) 0 1 = pathELength I rev 0 1
      simpa using this
    rw [← hflip, pathELength_congr hcongr_rev, h1, hexp_vq, edist_comm]
  have hrev_eq_fwd : EqOn rev fwd (Icc 0 1) := by
    let z_qsu : TangentBundle I M := TotalSpace.mk' E q_star u
    have hz_mem : z_qsu ∈ geodesicExpDomainBundle I M :=
      mem_geodesicExpDomainBundle_iff.mpr hu_norm
    exact fun t ht ↦ eqOn_riemannianExp_smul_of_mem_geodesicExpDomainBundle
      hz_mem hrev_geo hrev0 (hrev1.trans hexp_u.symm) (hrev_len.trans (by rw [hexp_u])) ht
  have hrev_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I rev 0 := by
    have hmax := (isGeodesicCurveOnFrom_maximalGeodesic q vq).isGeodesicCurveOn.contMDiffOn
    have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (maximalGeodesic I M q vq) (1 - 0) := by
      rw [sub_zero]
      exact (hmax.contMDiffAt (isOpen_geodesicInterval.mem_nhds h1_int)).mdifferentiableAt
        two_ne_zero
    have heq_rev : rev = maximalGeodesic I M q vq ∘ fun t : ℝ ↦ 1 - t := by
      ext t; exact riemannianExp_smul q vq (1 - t)
    rw [heq_rev]
    exact hmd1.comp 0 (differentiableAt_const 1 |>.sub differentiableAt_id).mdifferentiableAt
  have hfwd_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I fwd 0 := by
    have hmax := (isGeodesicCurveOnFrom_maximalGeodesic q_star u).isGeodesicCurveOn.contMDiffOn
    have h0_qs : (0 : ℝ) ∈ geodesicInterval I M q_star u :=
      hN_qs.mem_geodesicInterval (mem_ball_zero_iff.mpr hu_norm) le_rfl zero_le_one
    have heq_fwd : fwd = maximalGeodesic I M q_star u := funext (riemannianExp_smul q_star u)
    rw [heq_fwd]
    exact (hmax.contMDiffAt (isOpen_geodesicInterval.mem_nhds h0_qs)).mdifferentiableAt two_ne_zero
  have hl_eq : curveVelocityLiftWithin I rev (Icc 0 1) 0 =
      curveVelocityLiftWithin I fwd (Icc 0 1) 0 :=
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hrev_eq_fwd).curveVelocityLiftWithin_eq
      (hrev0.trans hfwd0.symm)
  have hrev_vel_w : curveVelocityWithin I rev (Icc 0 1) 0 = curveVelocity I rev 0 :=
    curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hasMFDerivAt_curveVelocity hrev_mdiff).hasMFDerivWithinAt
      (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
  have hfwd_vel_w : curveVelocityWithin I fwd (Icc 0 1) 0 = curveVelocity I fwd 0 :=
    curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hasMFDerivAt_curveVelocity hfwd_mdiff).hasMFDerivWithinAt
      (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
  have hvel_eq : (hrev0 ▸ curveVelocity I rev 0 : TangentSpace I q_star) =
      (hfwd0 ▸ curveVelocity I fwd 0 : TangentSpace I q_star) := by
    refine (TotalSpace.mk_inj (F := E)).mp ?_
    rw [← mk_eq_cast_eq hrev0, ← mk_eq_cast_eq hfwd0, ← hrev_vel_w, ← curveVelocityLiftWithin_apply,
      hl_eq, curveVelocityLiftWithin_apply, hfwd_vel_w]
  have hfwd_vel0 : (hfwd0 ▸ curveVelocity I fwd 0 : TangentSpace I q_star) = u := by
    have hmax_init := (isGeodesicCurveOnFrom_maximalGeodesic q_star u).initial_eq
    have heq_fwd : fwd = maximalGeodesic I M q_star u := funext (riemannianExp_smul q_star u)
    refine (TotalSpace.mk_inj (F := E)).mp ?_
    rw [← mk_eq_cast_eq hfwd0]
    convert hmax_init using 1
    rw [heq_fwd, curveVelocityWithin_of_mem_nhds
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)]
  have hrev_vel0 : curveVelocity I rev 0 =
      -(mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) vq vq) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) • vq) (-vq) 0 := by
      simpa using ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).smul_const vq
    have hlin_mfd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I q)
        (fun t : ℝ ↦ (1 - t) • vq) 0 (ContinuousLinearMap.toSpanSingleton ℝ (-vq)) :=
      HasFDerivAt.hasMFDerivAt hlin
    have hexp_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q)
        ((1 - 0 : ℝ) • vq) :=
      (((contMDiffOn_riemannianExp (E := E) (I := I) (M := M) (p := q)).mono
        hN_q.subset_expDomain).contMDiffAt
        (Metric.isOpen_ball.mem_nhds
          (by simpa using mem_ball_zero_iff.mpr hvq_norm))).mdifferentiableAt
        (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) I rev 0
        ((mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) ((1 - 0 : ℝ) • vq)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (-vq))) :=
      hexp_md.hasMFDerivAt.comp 0 hlin_mfd
    rw [curveVelocity_apply, hcomp.mfderiv]
    set w0 := ((1 - 0 : ℝ) • vq)
    have hw0 : w0 = vq := by dsimp [w0]; rw [sub_zero, one_smul]
    clear_value w0
    subst hw0
    change (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) vq) ((1 : ℝ) • (-vq)) = _
    rw [one_smul]
    exact map_neg (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) vq) vq
  have h1 : (hrev0 ▸ curveVelocity I rev 0 : TangentSpace I q_star) = u := hvel_eq.trans hfwd_vel0
  rw [hrev_vel0] at h1
  have h1_pos : (hrev0 ▸ mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) vq vq :
      TangentSpace I q_star) = -u :=
    (cast_neg_eq hrev0 (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) vq vq) u).mp h1
  have hv10 : ((1 - 0 : ℝ) • vq) = vq := by rw [sub_zero, one_smul]
  have hcast_eq : (riemannianExp_bundleLogVec hqqs ▸
      mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) vq vq : TangentSpace I q_star) =
      (hrev0 ▸ mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) vq vq :
        TangentSpace I q_star) := by
    have hc := cast_mfderiv_congr vq vq hv10 rfl hrev0 (riemannianExp_bundleLogVec hqqs)
    have hm : mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) ((1 - 0 : ℝ) • vq) vq =
        mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) vq vq :=
      congrArg (fun z ↦ mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) z vq) hv10
    rw [hm] at hc
    exact hc.symm
  exact hcast_eq.trans h1_pos

/-- First-variation derivative of squared distance `s ↦ dist q (exp_{q*} (s • w)) ^ 2` at
`s = 0` when `(q, q*) ∈ geodesicLogDomainPair I M` and `(q*, q) ∈ geodesicLogDomainPair I M`:
its derivative at `0` equals `-2 * ⟪bundleLogVec I M q* q, w⟫_ℝ`. -/
theorem hasDerivAt_dist_sq_riemannianExp_zero {q q_star : M}
    (hqqs : (q, q_star) ∈ geodesicLogDomainPair I M)
    (hqsq : (q_star, q) ∈ geodesicLogDomainPair I M)
    (w : TangentSpace I q_star) :
    HasDerivAt (fun s : ℝ ↦ dist q (riemannianExp I M q_star (s • w)) ^ 2)
      (-2 * ⟪bundleLogVec I M q_star q, w⟫_ℝ) 0 := by
  let u : TangentSpace I q_star := bundleLogVec I M q_star q
  let vq : TangentSpace I q := bundleLogVec I M q q_star
  have hvq_norm : ‖vq‖ < geodesicNormalRadius I M q :=
    norm_bundleLogVec_lt_geodesicNormalRadius hqqs
  have hexp_vq : riemannianExp I M q vq = q_star := riemannianExp_bundleLogVec hqqs
  have hN_q := isNormalDomain_ball_geodesicNormalRadius (I := I) q
  have hN_qs := isNormalDomain_ball_geodesicNormalRadius (I := I) q_star
  let Fq : M → ℝ := fun y ↦ ‖(bundleLog I M (q, y)).2‖ ^ 2
  let openBallQ : Set M := Metric.ball q (geodesicNormalRadius I M q)
  have hqs_ballQ : q_star ∈ openBallQ := by
    rw [Metric.mem_ball, dist_comm, ← norm_bundleLogVec_eq_dist hqqs]
    exact hvq_norm
  have hFq_sm : ContMDiffOn I 𝓘(ℝ) ∞ Fq {y : M | (q, y) ∈ geodesicLogDomainPair I M} := by
    have hslice : ContMDiffOn I (I.prod I) ∞ (fun y : M ↦ (q, y)) univ :=
      (contMDiff_const.prodMk (contMDiff_id (I := I))).contMDiffOn
    exact contMDiffOn_norm_sq_bundleLog.comp (hslice.mono (subset_univ _)) fun _ hy ↦ hy
  have hVslice_open : IsOpen {y : M | (q, y) ∈ geodesicLogDomainPair I M} :=
    (continuous_const.prodMk continuous_id).isOpen_preimage _ (geodesicLogDomainPair I M).isOpen
  let U0 : Set M := {y : M | (q, y) ∈ geodesicLogDomainPair I M} ∩ openBallQ
  have hU0_open : IsOpen U0 := hVslice_open.inter Metric.isOpen_ball
  have hqs_U0 : q_star ∈ U0 := ⟨hqqs, hqs_ballQ⟩
  have hFq_eq : ∀ y ∈ U0, Fq y = dist q y ^ 2 := fun y hy ↦ by
    dsimp [Fq]; rw [norm_bundleLog_eq_dist hy.1]
  have hgrad_Fq : mgradient I Fq q_star = (-2 : ℝ) • u := by
    rcases eq_or_ne q q_star with rfl | hne
    · have hu0 : u = 0 := bundleLogVec_self q
      have hcrit : mvfderiv I Fq q = 0 := by
        have hev : Fq =ᶠ[𝓝 q]
            fun y ↦ ‖riemannianLog I M q (Metric.ball 0 (geodesicNormalRadius I M q)) y‖ ^ 2 := by
          filter_upwards [hU0_open.mem_nhds hqs_U0,
            hN_q.isOpen_image.mem_nhds hN_q.self_mem_image] with y _ hy2
          obtain ⟨v, hv, rfl⟩ := hy2
          have hv_ρ : (TotalSpace.mk' E q v : TangentBundle I M) ∈ geodesicExpDomainBundle I M :=
            mem_ball_zero_iff.mp hv
          have hbp : (q, riemannianExp I M q v) =
              bundleProdExp I M (TotalSpace.mk' E q v) := rfl
          dsimp [Fq]
          rw [hbp, bundleLog_bundleProdExp hv_ρ, hN_q.riemannianLog_riemannianExp hv]
        rw [hev.mvfderiv_eq]
        have hlog_md : MDifferentiableAt I 𝓘(ℝ, TangentSpace I q)
            (riemannianLog I M q (Metric.ball 0 (geodesicNormalRadius I M q))) q :=
          hN_q.mdifferentiableAt_riemannianLog hN_q.self_mem_image
        ext z
        simpa only [Function.comp_def, fderiv_norm_sq_apply, hN_q.riemannianLog_self,
          map_zero, smul_zero, zero_apply] using
          TauCeti.mvfderiv_comp_apply_of_differentiableAt (φ := fun w : TangentSpace I q ↦ ‖w‖ ^ 2)
            ((contDiff_norm_sq ℝ (n := 2)).differentiable (by norm_num)).differentiableAt hlog_md z
      rw [mgradient_eq_zero_iff.mpr hcrit, hu0, smul_zero]
    · have hev_F : Fq =ᶠ[𝓝 q_star] (fun t : ℝ ↦ t ^ 2) ∘ dist q := by
        filter_upwards [hU0_open.mem_nhds hqs_U0] with y hy
        exact hFq_eq y hy
      have hdist_md : MDifferentiableAt I 𝓘(ℝ) (dist q) q_star :=
        (contMDiffAt_dist_of_mem_ball_ne hN_q hqs_ballQ hne.symm).mdifferentiableAt (by simp)
      have hgrad_congr : mgradient I Fq q_star =
          mgradient I ((fun t : ℝ ↦ t ^ 2) ∘ dist q) q_star := by
        refine ext_inner_right ℝ fun z ↦ ?_
        rw [inner_mgradient, inner_mgradient, hev_F.mvfderiv_eq]
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * dist q q_star) (dist q q_star) := by
        simpa using hasDerivAt_pow 2 (dist q q_star)
      rw [hgrad_congr, mgradient_comp_hasDerivAt_eq hpow hdist_md]
      have hdist_grad := mgradient_dist_eq_mfderiv_riemannianExp hN_q hqs_ballQ hne.symm
      dsimp only at hdist_grad
      rw [hdist_grad]
      have hvq_eq_log :
          riemannianLog I M q (Metric.ball 0 (geodesicNormalRadius I M q)) q_star = vq := by
        rw [← hexp_vq, hN_q.riemannianLog_riemannianExp (mem_ball_zero_iff.mpr hvq_norm)]
      have hdist_eq_norm : dist q q_star = ‖vq‖ := (norm_bundleLogVec_eq_dist hqqs).symm
      have hvq_ne : vq ≠ 0 := fun h0 ↦ hne ((bundleLogVec_eq_zero_iff hqqs).mp h0)
      have hcast_eq := cast_mfderiv_riemannianExp_bundleLogVec_eq_neg hqqs hqsq
      rw [hdist_eq_norm]
      have hcast_log := cast_mfderiv_congr
        (‖riemannianLog I M q (Metric.ball 0 (geodesicNormalRadius I M q)) q_star‖⁻¹ •
          riemannianLog I M q (Metric.ball 0 (geodesicNormalRadius I M q)) q_star)
        (‖vq‖⁻¹ • vq)
        hvq_eq_log (by rw [hvq_eq_log])
        (riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hN_q hqs_ballQ))
        hexp_vq
      rw [hcast_log]
      have hsmul_mf : mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) vq (‖vq‖⁻¹ • vq) =
          ‖vq‖⁻¹ • mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) vq vq :=
        (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) vq).map_smul ‖vq‖⁻¹ vq
      rw [hsmul_mf, cast_smul hexp_vq, hcast_eq, ← mul_smul, smul_neg]
      have hcoeff : (2 * ‖vq‖) * ‖vq‖⁻¹ = 2 := by
        field_simp [norm_ne_zero_iff.mpr hvq_ne]
      rw [hcoeff]
      module
  let γ : ℝ → M := fun s ↦ riemannianExp I M q_star (s • w)
  let sDom : Set ℝ := geodesicInterval I M q_star w ∩ γ ⁻¹' U0
  have hsDom_open : IsOpen sDom := by
    have heq : γ = maximalGeodesic I M q_star w := funext (riemannianExp_smul q_star w)
    dsimp [sDom]
    rw [heq]
    exact (isGeodesicCurveOnFrom_maximalGeodesic q_star w
      ).isGeodesicCurveOn.continuousOn.isOpen_inter_preimage
      isOpen_geodesicInterval hU0_open
  have h0_sDom : (0 : ℝ) ∈ sDom := ⟨zero_mem_geodesicInterval, by simpa [γ] using hqs_U0⟩
  have hγ_geo : IsGeodesicCurveOn I γ sDom := by
    have hmax := (isGeodesicCurveOnFrom_maximalGeodesic q_star w).isGeodesicCurveOn
    exact (hmax.mono hsDom_open.uniqueDiffOn inter_subset_left).congr fun s _ ↦
      riemannianExp_smul q_star w s
  have hd := (hasDerivAt_deriv_comp_geodesic_open hU0_open
    ((hFq_sm.mono inter_subset_left).of_le (by norm_num))
    hsDom_open hγ_geo h0_sDom (fun _ hs ↦ hs.2)).1
  have hγ_mk : (TotalSpace.mk' E (γ 0) (curveVelocity I γ 0) : TangentBundle I M) =
      TotalSpace.mk' E q_star w := by
    have hmax_init := (isGeodesicCurveOnFrom_maximalGeodesic q_star w).initial_eq
    have heq_γ : γ = maximalGeodesic I M q_star w := funext (riemannianExp_smul q_star w)
    convert hmax_init using 1
    rw [heq_γ, curveVelocityWithin_of_mem_nhds
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)]
  rw [inner_mgradient_eq_of_mk_eq hγ_mk, hgrad_Fq, inner_smul_left, RCLike.conj_to_real] at hd
  have hev_dist : (fun s : ℝ ↦ dist q (γ s) ^ 2) =ᶠ[𝓝 (0 : ℝ)] (Fq ∘ γ) := by
    filter_upwards [hsDom_open.mem_nhds h0_sDom] with s hs
    exact (hFq_eq (γ s) hs.2).symm
  exact hd.congr_of_eventuallyEq hev_dist

/-- **Metric-projection variational inequality on local convexity balls**: for a closed locally
geodesically convex set `C ⊆ M`, any `q ∈ metricProjDomain I C \ C`, `q* = metricProj I C q`,
and any local convexity ball `C ∩ Metric.ball q* ε` (`0 < ε`, `ENNReal.ofReal ε < convexityRadius`),
one has `⟪bundleLogVec I M q* q, bundleLogVec I M q* z⟫_ℝ ≤ 0` for every
`z ∈ C ∩ Metric.ball q* ε`. -/
theorem inner_bundleLogVec_le_zero_of_mem_ball_convex {C : Set M}
    (hC_closed : IsClosed C) (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty)
    {q : M} (hq : q ∈ metricProjDomain I C \ C) {ε : ℝ}
    (hε : 0 < ε) (hε_rad : ENNReal.ofReal ε < convexityRadius I M (metricProj I C q))
    (hconv : IsStronglyGeodesicConvex I (C ∩ Metric.ball (metricProj I C q) ε))
    {z : M} (hz : z ∈ C ∩ Metric.ball (metricProj I C q) ε) :
    ⟪bundleLogVec I M (metricProj I C q) q,
      bundleLogVec I M (metricProj I C q) z⟫_ℝ ≤ 0 := by
  by_cases hpz_pair : (metricProj I C q, z) ∈ geodesicLogDomainPair I M
  · let q_star : M := metricProj I C q
    have hsp := metricProj_spec hC_closed hC_loc hC_ne hq.1
    have hN_qs := isNormalDomain_of_lt_convexityRadius hε hε_rad
    let w : TangentSpace I q_star := bundleLogVec I M q_star z
    have hw_ball : w ∈ Metric.ball (0 : TangentSpace I q_star) ε := by
      rw [mem_ball_zero_iff, norm_bundleLogVec_eq_dist hpz_pair, dist_comm]
      exact Metric.mem_ball.mp hz.2
    have hexp_w : riemannianExp I M q_star w = z := riemannianExp_bundleLogVec hpz_pair
    have hseg_C : ∀ s ∈ Icc (0 : ℝ) 1, riemannianExp I M q_star (s • w) ∈ C := by
      intro s hs
      have hgeo : IsMinimalGeodesicFromTo I
          (fun t : ℝ ↦ riemannianExp I M q_star (t • w)) q_star z := by
        refine ⟨?_, by simp, by simpa using hexp_w, ?_⟩
        · have hmax := (isGeodesicCurveOnFrom_maximalGeodesic q_star w).isGeodesicCurveOn
          have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M q_star w := fun t ht ↦
            hN_qs.mem_geodesicInterval hw_ball ht.1 ht.2
          exact (hmax.mono (uniqueDiffOn_Icc zero_lt_one) hsub).congr fun t _ ↦
            riemannianExp_smul q_star w t
        · rw [hN_qs.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl hw_ball, hexp_w]
      exact (hconv.mapsTo_of_isMinimalGeodesicFromTo ⟨hsp.1, Metric.mem_ball_self hε⟩
        hz hgeo hs).1
    have hd_min : ∀ s ∈ Icc (0 : ℝ) 1,
        dist q q_star ^ 2 ≤ dist q (riemannianExp I M q_star (s • w)) ^ 2 := by
      intro s hs
      have hle : dist q q_star ≤ dist q (riemannianExp I M q_star (s • w)) := by
        rw [hsp.2.1]
        exact Metric.infDist_le_dist_of_mem (hseg_C s hs)
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg])
    have hd : HasDerivAt (fun s : ℝ ↦ dist q (riemannianExp I M q_star (s • w)) ^ 2)
        (-2 * ⟪bundleLogVec I M q_star q, w⟫_ℝ) 0 :=
      hasDerivAt_dist_sq_riemannianExp_zero hsp.2.2.2.2.1 hsp.2.2.2.1 w
    have hslope_lim := hd.tendsto_slope_zero_right
    have hderiv_nonneg : 0 ≤ -2 * ⟪bundleLogVec I M q_star q, w⟫_ℝ := by
      refine ge_of_tendsto hslope_lim
        (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦ ?_)
      simp only [zero_add, zero_smul, riemannianExp_zero, smul_eq_mul, inv_mul_eq_div]
      exact div_nonneg (sub_nonneg.mpr (hd_min s ⟨hs.1.le, hs.2.le⟩)) hs.1.le
    linarith
  · have h0 : bundleLogVec I M (metricProj I C q) z = 0 := by
      dsimp [bundleLogVec]
      exact dite_eq_right_of_eq_false (eq_false hpz_pair)
    rw [h0, inner_zero_right]

/-- **Walter's variational inequality, Part (i)**:
for a closed locally geodesically convex set `C ⊆ M`, any `q ∈ metricProjDomain I C \ C`, and
`q* = metricProj I C q`, the initial vector `u = exp_{q*}^{-1} q` satisfies
`⟪u, v⟫ ≤ 0` for every radial interior direction `v ∈ radialInteriorDirections I C q*`. -/
theorem inner_bundleLogVec_le_zero_of_mem_radialInteriorDirections {C : Set M}
    (hC_closed : IsClosed C) (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty)
    {q : M} (hq : q ∈ metricProjDomain I C \ C) {v : TangentSpace I (metricProj I C q)}
    (hv : v ∈ radialInteriorDirections I C (metricProj I C q)) :
    ⟪bundleLogVec I M (metricProj I C q) q, v⟫_ℝ ≤ 0 := by
  rcases eq_or_ne v 0 with rfl | hv_ne
  · simp
  let q_star : M := metricProj I C q
  obtain ⟨ε, hε, hε_rad, hconv, t₀, ht₀_pos, ht₀_lt, hz₀_int⟩ := hv
  have hN_qs := isNormalDomain_of_lt_convexityRadius hε hε_rad
  have hsp := metricProj_spec hC_closed hC_loc hC_ne hq.1
  let ρ_qs : ℝ := geodesicNormalRadius I M q_star
  have hρ_qs : 0 < ρ_qs := geodesicNormalRadius_pos q_star
  let t₁ : ℝ := min t₀ (ρ_qs / 2)
  have ht₁_pos : 0 < t₁ := lt_min ht₀_pos (half_pos hρ_qs)
  have ht₁_le_t₀ : t₁ ≤ t₀ := min_le_left _ _
  have ht₁_lt_ε : t₁ < ε := ht₁_le_t₀.trans_lt ht₀_lt
  have ht₁_lt_ρ : t₁ < ρ_qs := (min_le_right _ _).trans_lt (half_lt_self hρ_qs)
  let w₀ : TangentSpace I q_star := (t₀ / ‖v‖) • v
  have hw₀_norm : ‖w₀‖ = t₀ := by
    dsimp [w₀]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht₀_pos.le (norm_nonneg v)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv_ne)]
  have hw₀_ball : w₀ ∈ Metric.ball (0 : TangentSpace I q_star) ε := by
    rw [mem_ball_zero_iff, hw₀_norm]; exact ht₀_lt
  let z₀ : M := riemannianExp I M q_star w₀
  have hz₀_ball : z₀ ∈ Metric.ball q_star ε := by
    dsimp [z₀]
    rw [Metric.mem_ball, dist_comm,
      hN_qs.dist_riemannianExp_eq_of_mem_ball Subset.rfl hw₀_ball]
    exact mem_ball_zero_iff.mp hw₀_ball
  have hlog_w₀ : riemannianLog I M q_star (Metric.ball 0 ε) z₀ = w₀ :=
    hN_qs.riemannianLog_riemannianExp hw₀_ball
  have hz₁_int := riemannianExp_smul_mem_interior_of_mem_interior hsp.1 hε hε_rad hconv
    hz₀_int hz₀_ball (div_pos ht₁_pos ht₀_pos) ((div_le_one ht₀_pos).mpr ht₁_le_t₀)
  rw [hlog_w₀] at hz₁_int
  have hsmul_eq : (t₁ / t₀) • w₀ = (t₁ / ‖v‖) • v := by
    dsimp [w₀]; rw [smul_smul]; congr 1; field_simp [ht₀_pos.ne', (norm_pos_iff.mpr hv_ne).ne']
  rw [hsmul_eq] at hz₁_int
  let z₁ : M := riemannianExp I M q_star ((t₁ / ‖v‖) • v)
  have hdir_norm : ‖(t₁ / ‖v‖) • v‖ = t₁ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht₁_pos.le (norm_nonneg v)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv_ne)]
  have hdir_ball : (t₁ / ‖v‖) • v ∈ Metric.ball (0 : TangentSpace I q_star) ε := by
    rw [mem_ball_zero_iff, hdir_norm]; exact ht₁_lt_ε
  have hz₁_ball : z₁ ∈ Metric.ball q_star ε := by
    dsimp [z₁]
    rw [Metric.mem_ball, dist_comm,
      hN_qs.dist_riemannianExp_eq_of_mem_ball Subset.rfl hdir_ball]
    exact mem_ball_zero_iff.mp hdir_ball
  have hlog_z₁ : bundleLogVec I M q_star z₁ = (t₁ / ‖v‖) • v :=
    bundleLogVec_riemannianExp (by rwa [hdir_norm])
  have hle := inner_bundleLogVec_le_zero_of_mem_ball_convex hC_closed hC_loc hC_ne hq
    hε hε_rad hconv ⟨interior_subset hz₁_int, hz₁_ball⟩
  rw [hlog_z₁, inner_smul_right] at hle
  exact nonpos_of_mul_nonpos_right hle (div_pos ht₁_pos (norm_pos_iff.mpr hv_ne))

/-- **Walter's variational inequality, Part (ii)**:
if `p ∈ C`, `u ≠ 0` lies in `normalCone I C p`, and `t₁ > 0` is such that `exp_p (t • u) ∈ U`,
`t ↦ exp_p (t • u)` is a minimal geodesic on `[0, t₁]`, and `metricProj I C (exp_p (t • u)) = p` on
`[0, t₁]`, then `exp_p (t • u) ∈ U \ C` for all `t ∈ (0, t₁]`. -/
theorem riemannianExp_smul_mem_diff_of_metricProj_eq {C U : Set M} {p : M}
    {u : TangentSpace I p} (hu_ne : u ≠ 0) {t₁ : ℝ}
    (hexp_U : ∀ t ∈ Icc (0 : ℝ) t₁, riemannianExp I M p (t • u) ∈ U)
    (hgeo_min : IsMinimalGeodesicFromTo I
      (fun s : ℝ ↦ riemannianExp I M p ((s * t₁) • u)) p (riemannianExp I M p (t₁ • u)))
    (hproj : ∀ t ∈ Icc (0 : ℝ) t₁, metricProj I C (riemannianExp I M p (t • u)) = p) :
    ∀ t ∈ Ioc (0 : ℝ) t₁, riemannianExp I M p (t • u) ∈ U \ C := by
  intro t ht
  have ht_mem : t ∈ Icc (0 : ℝ) t₁ := ⟨ht.1.le, ht.2⟩
  refine ⟨hexp_U t ht_mem, fun hmemC ↦ ?_⟩
  have hproj_eq : metricProj I C (riemannianExp I M p (t • u)) = riemannianExp I M p (t • u) :=
    metricProj_of_mem hmemC
  have hp_eq : riemannianExp I M p (t • u) = p := hproj_eq.symm.trans (hproj t ht_mem)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht.1 ht.2
  have hs_le : t / t₁ ≤ 1 := (div_le_one ht₁_pos).mpr ht.2
  have hs_pos : 0 < t / t₁ := div_pos ht.1 ht₁_pos
  have hs_nonneg : 0 ≤ t / t₁ := hs_pos.le
  let γ : ℝ → M := fun s ↦ riemannianExp I M p ((s * t₁) • u)
  have hγ_eq : γ = maximalGeodesic I M p (t₁ • u) := by
    ext r; dsimp [γ]; rw [mul_smul, riemannianExp_smul]
  have h0_int : (0 : ℝ) ∈ geodesicInterval I M p (t₁ • u) := zero_mem_geodesicInterval
  have hN_p := isNormalDomain_ball_geodesicNormalRadius (I := I) p
  have hspd_0 : ‖curveVelocityWithin I γ (Icc 0 (t / t₁)) 0‖ = t₁ * ‖u‖ := by
    have hmax_init := (isGeodesicCurveOnFrom_maximalGeodesic p (t₁ • u)).initial_eq
    have hvel_norm : ‖curveVelocity I (maximalGeodesic I M p (t₁ • u)) 0‖ = ‖t₁ • u‖ := by
      have hnorm_eq := congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hmax_init
      dsimp only at hnorm_eq
      rwa [curveVelocityWithin_of_mem_nhds
        (isOpen_geodesicInterval.mem_nhds h0_int)] at hnorm_eq
    have hmd0 : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := by
      have hmax := (isGeodesicCurveOnFrom_maximalGeodesic p (t₁ • u)).isGeodesicCurveOn.contMDiffOn
      rw [hγ_eq]
      exact (hmax.contMDiffAt (isOpen_geodesicInterval.mem_nhds h0_int)).mdifferentiableAt
        two_ne_zero
    rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hasMFDerivAt_curveVelocity hmd0).hasMFDerivWithinAt
      (uniqueDiffOn_Icc hs_pos 0 ⟨le_rfl, hs_nonneg⟩), hγ_eq, hvel_norm, norm_smul,
      Real.norm_of_nonneg ht₁_pos.le]
  have hlen_pos : pathELength I γ 0 (t / t₁) = ENNReal.ofReal (t * ‖u‖) := by
    have hgeo_sub : IsGeodesicCurveOn I γ (Icc 0 (t / t₁)) :=
      hgeo_min.1.mono (uniqueDiffOn_Icc hs_pos) (Icc_subset_Icc le_rfl hs_le)
    rw [hgeo_sub.pathELength_eq isPreconnected_Icc ⟨le_rfl, hs_nonneg⟩
      ⟨hs_nonneg, le_rfl⟩ ⟨le_rfl, hs_nonneg⟩, ← ofReal_norm, hspd_0, sub_zero,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [ht₁_pos.ne']
  have hγ_t : γ (t / t₁) = p := by
    dsimp [γ]
    rw [div_mul_cancel₀ _ ht₁_pos.ne', hp_eq]
  have hγ_0 : γ 0 = p := by dsimp [γ]; rw [zero_mul, zero_smul, riemannianExp_zero]
  have hlen_eq : pathELength I γ 0 (t / t₁) = edist (γ 0) (γ (t / t₁)) := by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hdiv1 : t / t = 1 := div_self ht₁_pos.ne'
      rw [hdiv1]
      dsimp [γ]
      rw [one_mul, zero_mul, zero_smul, riemannianExp_zero]
      exact hgeo_min.2.2.2
    · have hs_lt1 : t / t₁ < 1 := (div_lt_one ht₁_pos).mpr ht_lt
      have hlen_split := pathELength_add (I := I) (γ := γ) hs_nonneg hs_le
      have hlen_sub1 : edist (γ 0) (γ (t / t₁)) ≤ pathELength I γ 0 (t / t₁) :=
        TauCeti.IsRiemannianManifold.edist_le_pathELength (a := 0) (b := t / t₁)
          ((hgeo_min.1.mono (uniqueDiffOn_Icc hs_pos)
            (Icc_subset_Icc le_rfl hs_le)).contMDiffOn.of_le (by norm_num)) hs_nonneg
      have hlen_sub2 : edist (γ (t / t₁)) (γ 1) ≤ pathELength I γ (t / t₁) 1 :=
        TauCeti.IsRiemannianManifold.edist_le_pathELength (a := t / t₁) (b := 1)
          ((hgeo_min.1.mono (uniqueDiffOn_Icc hs_lt1)
            (show Icc (t / t₁) 1 ⊆ Icc 0 1 from Icc_subset_Icc hs_nonneg le_rfl)).contMDiffOn.of_le
              (by norm_num)) hs_le
      have htot_eq :
          pathELength I γ 0 (t / t₁) + pathELength I γ (t / t₁) 1 = edist (γ 0) (γ 1) := by
        rw [hlen_split, hgeo_min.2.2.2]
        dsimp [γ]
        rw [zero_mul, one_mul, zero_smul, riemannianExp_zero]
      have htri := edist_triangle (γ 0) (γ (t / t₁)) (γ 1)
      have hfin2 : pathELength I γ (t / t₁) 1 ≠ ⊤ := by
        intro htop
        rw [htop, add_top] at htot_eq
        exact edist_ne_top (γ 0) (γ 1) htot_eq.symm
      exact le_antisymm (ENNReal.le_of_add_le_add_right hfin2 (htot_eq.le.trans (htri.trans
        (add_le_add le_rfl hlen_sub2)))) hlen_sub1
  rw [hγ_0, hγ_t, edist_self, hlen_pos, ENNReal.ofReal_eq_zero] at hlen_eq
  have hmul_pos : 0 < t * ‖u‖ := mul_pos ht.1 (norm_pos_iff.mpr hu_ne)
  linarith

/-- **Outward normal projection lemma**: if `K ⊆ M` is closed and locally geodesically convex,
`p ∈ K`, `ε > 0` has `ENNReal.ofReal ε < convexityRadius I M p` with `K ∩ Metric.ball p ε`
strongly geodesically convex, and `0 ≠ u ∈ TangentSpace I p` satisfies
`∀ z ∈ K ∩ Metric.ball p ε, ⟪u, bundleLogVec I M p z⟫_ℝ ≤ 0`, then there exists `t₁ > 0` such that
for all `t ∈ [0, t₁]`, `exp_p (t • u) ∈ metricProjDomain I K`, `s ↦ exp_p ((s * t₁) • u)` is a
minimal geodesic on `[0, 1]`, and `metricProj I K (exp_p (t • u)) = p`. -/
theorem exists_pos_metricProj_riemannianExp_eq {K : Set M}
    (hK_closed : IsClosed K) (hK_loc : IsLocallyGeodesicConvex I K) {p : M} (hp : p ∈ K)
    {ε : ℝ} (hε : 0 < ε) (hε_rad : ENNReal.ofReal ε < convexityRadius I M p)
    {u : TangentSpace I p} (hu_ne : u ≠ 0)
    (hu_cone : ∀ z ∈ K ∩ Metric.ball p ε, ⟪u, bundleLogVec I M p z⟫_ℝ ≤ 0) :
    ∃ t₁ : ℝ, 0 < t₁ ∧
      (∀ t ∈ Icc (0 : ℝ) t₁, riemannianExp I M p (t • u) ∈ metricProjDomain I K) ∧
      IsMinimalGeodesicFromTo I
        (fun s : ℝ ↦ riemannianExp I M p ((s * t₁) • u)) p (riemannianExp I M p (t₁ • u)) ∧
      (∀ t ∈ Icc (0 : ℝ) t₁, metricProj I K (riemannianExp I M p (t • u)) = p) := by
  have hK_ne : K.Nonempty := ⟨p, hp⟩
  have hN_p := isNormalDomain_of_lt_convexityRadius hε hε_rad
  have hN_full := isNormalDomain_ball_geodesicNormalRadius (I := I) p
  let R₀ : ℝ := min ε (geodesicNormalRadius I M p / 2)
  have hR₀ : 0 < R₀ := lt_min hε (half_pos (geodesicNormalRadius_pos (I := I) (M := M) p))
  have hR₀_lt_ρ : R₀ < geodesicNormalRadius I M p :=
    (min_le_right _ _).trans_lt (half_lt_self (geodesicNormalRadius_pos (I := I) (M := M) p))
  have hA_comp : IsCompact (Metric.closedBall p (R₀ / 2)) := by
    have hsub : Metric.closedBall (0 : TangentSpace I p) (R₀ / 2) ⊆
        Metric.ball 0 (geodesicNormalRadius I M p) := by
      refine Metric.closedBall_subset_ball ?_
      have : R₀ ≤ geodesicNormalRadius I M p / 2 := min_le_right _ _
      linarith [geodesicNormalRadius_pos (I := I) (M := M) p]
    have hK_img : IsCompact (riemannianExp I M p '' Metric.closedBall 0 (R₀ / 2)) :=
      (isCompact_closedBall (0 : TangentSpace I p) (R₀ / 2)).image_of_continuousOn
        (((contMDiffOn_riemannianExp (E := E) (I := I) (M := M) (p := p)).mono
          (hsub.trans hN_full.subset_expDomain)).continuousOn)
    have heq : riemannianExp I M p '' Metric.closedBall 0 (R₀ / 2) =
        Metric.closedBall p (R₀ / 2) := by
      rw [hN_full.image_riemannianExp_closedBall hsub (by positivity)]
      ext y
      simp [Metric.mem_closedEBall, edist_dist,
        ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ R₀ / 2),
        Metric.mem_closedBall, dist_comm]
    exact heq ▸ hK_img
  obtain ⟨r₁, hr₁, _, hmono⟩ := exists_pos_forall_strictMonoOn_dist_of_isCompact (I := I) hA_comp
  have hU_nhds : metricProjDomain I K ∈ 𝓝 p :=
    (isOpen_metricProjDomain K).mem_nhds (subset_metricProjDomain hp)
  obtain ⟨δ_U, hδ_U, hball_U⟩ := Metric.nhds_basis_ball.mem_iff.mp hU_nhds
  have hV_nhds : (geodesicLogDomainPair I M : Set (M × M)) ∈ 𝓝 (p, p) :=
    (geodesicLogDomainPair I M).isOpen.mem_nhds (self_mem_geodesicLogDomainPair p)
  rw [nhds_prod_eq, Metric.nhds_basis_ball.prod_self.mem_iff] at hV_nhds
  obtain ⟨δ_V, hδ_V, hball_V⟩ := hV_nhds
  let R : ℝ := min (R₀ / 2) (min r₁ (min δ_U δ_V))
  have hR : 0 < R := lt_min (half_pos hR₀) (lt_min hr₁ (lt_min hδ_U hδ_V))
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let t₁ : ℝ := R / (8 * ‖u‖)
  have ht₁ : 0 < t₁ := div_pos hR (by positivity)
  have ht₁_norm : t₁ * ‖u‖ = R / 8 := by dsimp [t₁]; field_simp [hu_pos.ne']
  have hR_le_R₀ : R ≤ R₀ / 2 := min_le_left _ _
  have hR₀_le_ε : R₀ ≤ ε := min_le_left _ _
  have hR_le_ε : R ≤ ε := by linarith
  have hR_le_r₁ : R ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hR_le_δU : R ≤ δ_U := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR_le_δV : R ≤ δ_V := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t₁, ht₁, ?_, ?_, ?_⟩
  · intro t ht
    have htu_ball : t • u ∈ Metric.ball (0 : TangentSpace I p) ε := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖u‖ ≤ t₁ * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 hu_pos.le
        _ = R / 8 := ht₁_norm
        _ < ε := by linarith
    have hdist_t : dist p (riemannianExp I M p (t • u)) < δ_U := by
      rw [hN_p.dist_riemannianExp_eq_of_mem_ball Subset.rfl htu_ball, norm_smul,
        Real.norm_of_nonneg ht.1]
      calc t * ‖u‖ ≤ t₁ * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 hu_pos.le
        _ = R / 8 := ht₁_norm
        _ < δ_U := by linarith
    exact hball_U (Metric.mem_ball.mpr (by rwa [dist_comm]))
  · have ht₁u_ball : t₁ • u ∈ Metric.ball (0 : TangentSpace I p) ε := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht₁.le, ht₁_norm]
      linarith
    refine ⟨?_, by simp, by simp [one_mul], ?_⟩
    · have hmax := (isGeodesicCurveOnFrom_maximalGeodesic p (t₁ • u)).isGeodesicCurveOn
      have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M p (t₁ • u) := fun s hs ↦
        hN_p.mem_geodesicInterval ht₁u_ball hs.1 hs.2
      exact (hmax.mono (uniqueDiffOn_Icc zero_lt_one) hsub).congr fun s _ ↦ by
        rw [mul_smul, riemannianExp_smul]
    · have h1 := hN_p.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl ht₁u_ball
      have hcon : EqOn (fun s : ℝ ↦ riemannianExp I M p ((s * t₁) • u))
          (fun s : ℝ ↦ riemannianExp I M p (s • (t₁ • u))) (Icc 0 1) := fun s _ ↦ by
        simp only [mul_smul]
      rw [pathELength_congr hcon]
      exact h1
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [zero_smul, riemannianExp_zero]
      exact metricProj_of_mem hp
    let q : M := riemannianExp I M p (t • u)
    have htu_norm_lt : ‖t • u‖ < R₀ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖u‖ ≤ t₁ * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 hu_pos.le
        _ = R / 8 := ht₁_norm
        _ < R₀ := by linarith
    have htu_ball : t • u ∈ Metric.ball (0 : TangentSpace I p) ε :=
      mem_ball_zero_iff.mpr (htu_norm_lt.trans_le hR₀_le_ε)
    have hdist_pq : dist p q = t * ‖u‖ := by
      dsimp [q]
      rw [hN_p.dist_riemannianExp_eq_of_mem_ball Subset.rfl htu_ball, norm_smul,
        Real.norm_of_nonneg ht.1]
    have hdist_pq_lt : dist p q < R / 4 := by
      calc dist p q = t * ‖u‖ := hdist_pq
        _ ≤ t₁ * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 hu_pos.le
        _ = R / 8 := ht₁_norm
        _ < R / 4 := by linarith
    have hq_mem_U : q ∈ metricProjDomain I K :=
      hball_U (Metric.mem_ball.mpr (by rw [dist_comm]; linarith))
    let q_star : M := metricProj I K q
    have hsp := metricProj_spec hK_closed hK_loc hK_ne hq_mem_U
    have hdist_qqs : dist q q_star ≤ dist q p := by
      rw [hsp.2.1]; exact Metric.infDist_le_dist_of_mem hp
    have hdist_pqs : dist p q_star < R / 2 := by
      calc dist p q_star ≤ dist p q + dist q q_star := dist_triangle p q q_star
        _ ≤ dist p q + dist q p := add_le_add le_rfl hdist_qqs
        _ = 2 * dist p q := by rw [dist_comm q p]; ring
        _ < 2 * (R / 4) := by linarith
        _ = R / 2 := by ring
    by_contra hne
    have hpqs_ne : p ≠ q_star := Ne.symm hne
    have hqs_ball_ε : q_star ∈ Metric.ball p ε :=
      Metric.mem_ball.mpr (by rw [dist_comm]; linarith)
    have hqs_ball_ρ : q_star ∈ Metric.ball p (geodesicNormalRadius I M p) :=
      Metric.mem_ball.mpr (by rw [dist_comm]; linarith)
    have hpqs_pair : (p, q_star) ∈ geodesicLogDomainPair I M := by
      obtain ⟨w', hw', hweq⟩ := mem_image_riemannianExp_ball_of_mem_ball hN_full hqs_ball_ρ
      rw [← hweq]
      exact mem_geodesicLogDomainPair_riemannianExp (mem_ball_zero_iff.mp hw')
    let w : TangentSpace I p := bundleLogVec I M p q_star
    have hw_ne : w ≠ 0 := fun h0 ↦ hpqs_ne ((bundleLogVec_eq_zero_iff hpqs_pair).mp h0)
    have hw_norm_lt : ‖w‖ < ε := by
      rw [norm_bundleLogVec_eq_dist hpqs_pair]; linarith
    have huw_nonpos : ⟪u, w⟫_ℝ ≤ 0 := hu_cone q_star ⟨hsp.1, hqs_ball_ε⟩
    have hpq_pair : (p, q) ∈ geodesicLogDomainPair I M :=
      mem_geodesicLogDomainPair_riemannianExp (htu_norm_lt.trans hR₀_lt_ρ)
    have hqp_pair : (q, p) ∈ geodesicLogDomainPair I M :=
      hball_V ⟨Metric.mem_ball.mpr (by rw [dist_comm]; linarith), Metric.mem_ball_self hδ_V⟩
    have hq_A : q ∈ Metric.closedBall p (R₀ / 2) :=
      Metric.mem_closedBall.mpr (by rw [dist_comm]; linarith)
    let σ : ℝ → M := fun s ↦ riemannianExp I M p (s • w)
    let γ₀ : ℝ → M := fun s ↦ riemannianExp I M q (s • bundleLogVec I M q p)
    have hw_ball_ε : w ∈ Metric.ball (0 : TangentSpace I p) ε := mem_ball_zero_iff.mpr hw_norm_lt
    have hσ_geo : IsGeodesicCurveOn I σ (Icc 0 1) := by
      have hmax := (isGeodesicCurveOnFrom_maximalGeodesic p w).isGeodesicCurveOn
      have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M p w := fun s hs ↦
        hN_p.mem_geodesicInterval hw_ball_ε hs.1 hs.2
      exact (hmax.mono (uniqueDiffOn_Icc zero_lt_one) hsub).congr fun s _ ↦
        riemannianExp_smul p w s
    have hσ_ball_q : MapsTo σ (Icc 0 1) (Metric.ball q R) := by
      intro s hs
      have hsw_ball : s • w ∈ Metric.ball (0 : TangentSpace I p) ε :=
        hN_p.smul_mem hw_ball_ε hs.1 hs.2
      have hd_ps : dist p (σ s) < R / 2 := by
        dsimp [σ]
        rw [hN_p.dist_riemannianExp_eq_of_mem_ball Subset.rfl hsw_ball, norm_smul,
          Real.norm_of_nonneg hs.1, norm_bundleLogVec_eq_dist hpqs_pair]
        nlinarith [hs.1, hs.2, hdist_pqs, dist_nonneg (x := p) (y := q_star)]
      exact Metric.mem_ball.mpr (by
        have h1 : dist (σ s) p < R / 2 := by rwa [dist_comm]
        have h2 : dist p q < R / 4 := hdist_pq_lt
        linarith [dist_triangle (σ s) p q])
    have hσ_vel0 : curveVelocityWithin I σ (Icc 0 1) 0 ≠ 0 := by
      have hmd0 : MDifferentiableAt 𝓘(ℝ, ℝ) I σ 0 := by
        have hmax := (isGeodesicCurveOnFrom_maximalGeodesic p w).isGeodesicCurveOn.contMDiffOn
        have h0_int : (0 : ℝ) ∈ geodesicInterval I M p w := zero_mem_geodesicInterval
        have heq_σ : σ = maximalGeodesic I M p w := funext (riemannianExp_smul p w)
        rw [heq_σ]
        exact (hmax.contMDiffAt (isOpen_geodesicInterval.mem_nhds h0_int)).mdifferentiableAt
          two_ne_zero
      rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt
        (hasMFDerivAt_curveVelocity hmd0).hasMFDerivWithinAt
        (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)]
      dsimp [σ]
      rw [curveVelocity_riemannianExp_smul (by simp [hN_p.subset_expDomain hN_p.zero_mem]),
        zero_smul, mfderiv_riemannianExp_zero]
      exact hw_ne
    have hγ₀_min : IsMinimalGeodesicFromTo I γ₀ q (σ 0) := by
      have hN_q := isNormalDomain_ball_geodesicNormalRadius (I := I) q
      have hvqp_norm : ‖bundleLogVec I M q p‖ < geodesicNormalRadius I M q :=
        norm_bundleLogVec_lt_geodesicNormalRadius hqp_pair
      have hσ0 : σ 0 = p := by dsimp [σ]; rw [zero_smul, riemannianExp_zero]
      rw [hσ0]
      refine ⟨?_, by simp [γ₀], by simp [γ₀, riemannianExp_bundleLogVec hqp_pair], ?_⟩
      · have hmax :=
          (isGeodesicCurveOnFrom_maximalGeodesic q (bundleLogVec I M q p)).isGeodesicCurveOn
        have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M q (bundleLogVec I M q p) := fun s hs ↦
          hN_q.mem_geodesicInterval (mem_ball_zero_iff.mpr hvqp_norm) hs.1 hs.2
        exact (hmax.mono (uniqueDiffOn_Icc zero_lt_one) hsub).congr fun s _ ↦
          riemannianExp_smul q _ s
      · rw [hN_q.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl
          (mem_ball_zero_iff.mpr hvqp_norm), riemannianExp_bundleLogVec hqp_pair]
    have hangle : 0 ≤ ⟪curveVelocityWithin I σ (Icc 0 1) 0,
        hγ₀_min.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1⟫_ℝ := by
      have hσ0 : σ 0 = p := by dsimp [σ]; rw [zero_smul, riemannianExp_zero]
      have hσ_vel_eq : curveVelocityWithin I σ (Icc 0 1) 0 =
          (hσ0.symm ▸ w : TangentSpace I (σ 0)) := by
        have hmd0 : MDifferentiableAt 𝓘(ℝ, ℝ) I σ 0 := by
          have hmax := (isGeodesicCurveOnFrom_maximalGeodesic p w).isGeodesicCurveOn.contMDiffOn
          have h0_int : (0 : ℝ) ∈ geodesicInterval I M p w := zero_mem_geodesicInterval
          have heq_σ : σ = maximalGeodesic I M p w := funext (riemannianExp_smul p w)
          rw [heq_σ]
          exact (hmax.contMDiffAt (isOpen_geodesicInterval.mem_nhds h0_int)).mdifferentiableAt
            two_ne_zero
        rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt
          (hasMFDerivAt_curveVelocity hmd0).hasMFDerivWithinAt
          (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)]
        have hw_at_p : curveVelocity I σ 0 = w := by
          dsimp [σ]
          rw [curveVelocity_riemannianExp_smul (by simp [hN_p.subset_expDomain hN_p.zero_mem]),
            zero_smul, mfderiv_riemannianExp_zero]
          rfl
        exact eq_cast_of_heq hσ0 (curveVelocity I σ 0) w (heq_of_eq hw_at_p)
      have hγ₀_vel1 : (hγ₀_min.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1 :
          TangentSpace I (σ 0)) = (hσ0.symm ▸ -(t • u) : TangentSpace I (σ 0)) := by
        have hN_q := isNormalDomain_ball_geodesicNormalRadius (I := I) q
        have hvqp_norm : ‖bundleLogVec I M q p‖ < geodesicNormalRadius I M q :=
          norm_bundleLogVec_lt_geodesicNormalRadius hqp_pair
        have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) I γ₀ 1 := by
          have hmax := (isGeodesicCurveOnFrom_maximalGeodesic q
            (bundleLogVec I M q p)).isGeodesicCurveOn.contMDiffOn
          have h1_int : (1 : ℝ) ∈ geodesicInterval I M q (bundleLogVec I M q p) :=
            hN_q.mem_geodesicInterval (mem_ball_zero_iff.mpr hvqp_norm) zero_le_one le_rfl
          have heq_γ₀ : γ₀ = maximalGeodesic I M q (bundleLogVec I M q p) :=
            funext (riemannianExp_smul q _)
          rw [heq_γ₀]
          exact (hmax.contMDiffAt (isOpen_geodesicInterval.mem_nhds h1_int)).mdifferentiableAt
            two_ne_zero
        rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt
          (hasMFDerivAt_curveVelocity hmd1).hasMFDerivWithinAt
          (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)]
        have hvel1_at_γ1 : curveVelocity I γ₀ 1 =
            mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q)
              (bundleLogVec I M q p) (bundleLogVec I M q p) := by
          dsimp [γ₀]
          rw [curveVelocity_riemannianExp_smul (hN_q.subset_expDomain
            (by simpa using mem_ball_zero_iff.mpr hvqp_norm)), one_smul]
        have hcast_neg := cast_mfderiv_riemannianExp_bundleLogVec_eq_neg hqp_pair hpq_pair
        have hpq_eq : bundleLogVec I M p q = t • u :=
          bundleLogVec_riemannianExp (htu_norm_lt.trans hR₀_lt_ρ)
        rw [hpq_eq] at hcast_neg
        refine (TotalSpace.mk_inj (F := E)).mp ?_
        refine TotalSpace.ext rfl ?_
        have hcast_heq : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (v : TangentSpace I q₁),
            HEq v (hq ▸ v : TangentSpace I q₂) := by
          rintro _ _ rfl _; exact HEq.rfl
        have h1 : HEq (hγ₀_min.2.2.1 ▸ curveVelocity I γ₀ 1 : TangentSpace I (σ 0))
            (curveVelocity I γ₀ 1) :=
          (hcast_heq hγ₀_min.2.2.1 (curveVelocity I γ₀ 1)).symm
        have h2 : HEq (curveVelocity I γ₀ 1) (-(t • u)) :=
          (heq_of_eq hvel1_at_γ1).trans
            ((hcast_heq (riemannianExp_bundleLogVec hqp_pair) _).trans (heq_of_eq hcast_neg))
        have h3 : HEq (hσ0.symm ▸ -(t • u) : TangentSpace I (σ 0)) (-(t • u)) :=
          (hcast_heq hσ0.symm (-(t • u))).symm
        exact h1.trans (h2.trans h3.symm)
      rw [hσ_vel_eq, hγ₀_vel1]
      have hinner_cast : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (v₁ w₁ : TangentSpace I q₁),
          ⟪(hq ▸ v₁ : TangentSpace I q₂), (hq ▸ w₁ : TangentSpace I q₂)⟫_ℝ = ⟪v₁, w₁⟫_ℝ := by
        rintro _ _ rfl _ _; rfl
      rw [hinner_cast hσ0.symm, inner_neg_right, inner_smul_right, real_inner_comm]
      nlinarith
    have hstrict :=
      hmono q hq_A R hR hR_le_r₁ 1 zero_lt_one σ γ₀ hσ_geo hσ_ball_q hσ_vel0 hγ₀_min hangle
    have hlt := hstrict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    dsimp only at hlt
    have hσ0 : σ 0 = p := by dsimp [σ]; rw [zero_smul, riemannianExp_zero]
    have hσ1 : σ 1 = q_star := by
      dsimp [σ]; rw [one_smul]; exact riemannianExp_bundleLogVec hpqs_pair
    rw [hσ0, hσ1, dist_comm p q, dist_comm q_star q] at hlt
    linarith

/-- **Tangent-cone characterization of interior points**: for `p ∈ C` with `C`
locally geodesically convex, `p ∈ interior C` if and only if `tangentCone I C p = univ`. -/
theorem mem_interior_iff_tangentCone_eq_univ {C : Set M}
    (hC_loc : IsLocallyGeodesicConvex I C) {p : M} (hp : p ∈ C) :
    p ∈ interior C ↔ tangentCone I C p = univ := by
  constructor
  · intro hp_int
    ext v
    simp only [mem_tangentCone_iff, mem_radialInteriorDirections_iff, mem_univ, iff_true]
    rcases eq_or_ne v 0 with rfl | hv_ne
    · exact Or.inr rfl
    · left
      obtain ⟨ε, hε, hε_rad, hconv⟩ := hC_loc p (subset_closure hp)
      have hN_p := isNormalDomain_of_lt_convexityRadius hε hε_rad
      have hexp_cont : ContinuousAt (riemannianExp I M p) 0 :=
        (contMDiffAt_riemannianExp (hN_p.subset_expDomain hN_p.zero_mem)).continuousAt
      have hp_exp : riemannianExp I M p 0 = p := riemannianExp_zero p
      have hnhds : riemannianExp I M p ⁻¹' interior C ∈ 𝓝 (0 : TangentSpace I p) :=
        hexp_cont.preimage_mem_nhds (isOpen_interior.mem_nhds (hp_exp.symm ▸ hp_int))
      obtain ⟨δ, hδ, hball_δ⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
      let t : ℝ := min (ε / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hδ)
      refine ⟨ε, hε, hε_rad, hconv, t, ht_pos, ?_, ?_⟩
      · have : t ≤ ε / 2 := min_le_left _ _
        linarith
      · apply hball_δ
        rw [mem_ball_zero_iff, norm_smul,
          Real.norm_of_nonneg (div_nonneg ht_pos.le (norm_nonneg v)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv_ne)]
        have : t ≤ δ / 2 := min_le_right _ _
        linarith
  · intro huniv
    obtain ⟨ε, hε, hε_rad, _⟩ := hC_loc p (subset_closure hp)
    by_cases hsub : Subsingleton (TangentSpace I p)
    · have hN_p := isNormalDomain_of_lt_convexityRadius hε hε_rad
      have hball_eq : Metric.ball p ε = {p} := by
        ext y
        refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ Metric.mem_ball_self hε⟩
        obtain ⟨v, _, rfl⟩ := mem_image_riemannianExp_ball_of_mem_ball hN_p hy
        rw [Subsingleton.elim v 0, riemannianExp_zero]
        exact mem_singleton p
      have hp_nhds : {p} ∈ 𝓝 p := hball_eq ▸ Metric.ball_mem_nhds p hε
      exact mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset hp_nhds (singleton_subset_iff.mpr hp))
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : TangentSpace I p)
      have hv₀_mem : v₀ ∈ tangentCone I C p := by rw [huniv]; trivial
      rcases hv₀_mem with ⟨ε₁, hε₁, hε₁_rad, hconv₁, t₁, ht₁_pos, ht₁_lt, hz_int⟩ | hv0_eq
      · have hN₁ := isNormalDomain_of_lt_convexityRadius hε₁ hε₁_rad
        let w : TangentSpace I p := (t₁ / ‖v₀‖) • v₀
        have hw_norm : ‖w‖ = t₁ := by
          dsimp [w]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht₁_pos.le (norm_nonneg v₀)),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₀)]
        have hw_ball₁ : w ∈ Metric.ball (0 : TangentSpace I p) ε₁ := by
          rw [mem_ball_zero_iff, hw_norm]; exact ht₁_lt
        let z : M := riemannianExp I M p w
        have hlog_z : riemannianLog I M p (Metric.ball 0 ε₁) z = w :=
          hN₁.riemannianLog_riemannianExp hw_ball₁
        have hneg_mem : -w ∈ tangentCone I C p := by rw [huniv]; trivial
        have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; linarith
        rcases hneg_mem with ⟨ε₂, hε₂, hε₂_rad, hconv₂, t₂, ht₂_pos, ht₂_lt, hz'_int⟩ | hneg0
        · let ε₃ : ℝ := min ε₁ ε₂
          have hε₃ : 0 < ε₃ := lt_min hε₁ hε₂
          have hε₃_rad : ENNReal.ofReal ε₃ < convexityRadius I M p :=
            lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hε₁_rad
          have hconv₃ : IsStronglyGeodesicConvex I (C ∩ Metric.ball p ε₃) := by
            have heq : C ∩ Metric.ball p ε₃ = (C ∩ Metric.ball p ε₁) ∩ (C ∩ Metric.ball p ε₂) := by
              ext y; simp [ε₃, Metric.mem_ball, lt_min_iff]; tauto
            rw [heq]; exact hconv₁.inter hconv₂
          have hV_nhds : (geodesicLogDomainPair I M : Set (M × M)) ∈ 𝓝 (p, p) :=
            (geodesicLogDomainPair I M).isOpen.mem_nhds (self_mem_geodesicLogDomainPair p)
          rw [nhds_prod_eq, Metric.nhds_basis_ball.prod_self.mem_iff] at hV_nhds
          obtain ⟨δ_V, hδ_V, hball_V⟩ := hV_nhds
          let ρ_p : ℝ := geodesicNormalRadius I M p
          have hρ_p : 0 < ρ_p := geodesicNormalRadius_pos p
          have hρ_nhds : {x : M | ρ_p / 2 < geodesicNormalRadius I M x} ∈ 𝓝 p :=
            (isOpen_lt continuous_const continuous_geodesicNormalRadius).mem_nhds
              (half_lt_self hρ_p)
          obtain ⟨δ_ρ, hδ_ρ, hball_ρ⟩ := Metric.nhds_basis_ball.mem_iff.mp hρ_nhds
          let r_small : ℝ :=
            min (t₁ / 2) (min (t₂ / 2) (min (ε₃ / 2) (min (δ_V / 2) (min (ρ_p / 8) (δ_ρ / 4)))))
          have hr_small : 0 < r_small := lt_min (half_pos ht₁_pos)
            (lt_min (half_pos ht₂_pos)
              (lt_min (half_pos hε₃)
                (lt_min (half_pos hδ_V) (lt_min (by positivity) (by positivity)))))
          let w₁ : TangentSpace I p := (r_small / t₁) • w
          have hw₁_norm : ‖w₁‖ = r_small := by
            dsimp [w₁]
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_small.le ht₁_pos.le), hw_norm,
              div_mul_cancel₀ _ ht₁_pos.ne']
          let z₁ : M := riemannianExp I M p w₁
          let z₂ : M := riemannianExp I M p (-w₁)
          have hz₁_int : z₁ ∈ interior C := by
            have hs0 : 0 < r_small / t₁ := div_pos hr_small ht₁_pos
            have hmin1 : r_small ≤ t₁ / 2 := min_le_left _ _
            have hs1 : r_small / t₁ ≤ 1 := (div_le_one ht₁_pos).mpr (by linarith)
            have hz_ball₁ : z ∈ Metric.ball p ε₁ := by
              rw [Metric.mem_ball, dist_comm,
                hN₁.dist_riemannianExp_eq_of_mem_ball Subset.rfl hw_ball₁]
              exact mem_ball_zero_iff.mp hw_ball₁
            have hmem := riemannianExp_smul_mem_interior_of_mem_interior hp hε₁ hε₁_rad hconv₁
              hz_int hz_ball₁ hs0 hs1
            rwa [hlog_z] at hmem
          have hz₂_int : z₂ ∈ interior C := by
            have hs0 : 0 < r_small / t₂ := div_pos hr_small ht₂_pos
            have hmin2 : r_small ≤ t₂ / 2 :=
              (min_le_right _ _).trans (min_le_left _ _)
            have hs1 : r_small / t₂ ≤ 1 := (div_le_one ht₂_pos).mpr (by linarith)
            have hN₂ := isNormalDomain_of_lt_convexityRadius hε₂ hε₂_rad
            let u₂ : TangentSpace I p := (t₂ / ‖-w‖) • (-w)
            have hu₂_norm : ‖u₂‖ = t₂ := by
              dsimp [u₂]
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht₂_pos.le (norm_nonneg (-w))),
                div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (neg_ne_zero.mpr hw_ne))]
            have hu₂_ball₂ : u₂ ∈ Metric.ball (0 : TangentSpace I p) ε₂ := by
              rw [mem_ball_zero_iff, hu₂_norm]; exact ht₂_lt
            have hz'_ball : riemannianExp I M p u₂ ∈ Metric.ball p ε₂ := by
              rw [Metric.mem_ball, dist_comm,
                hN₂.dist_riemannianExp_eq_of_mem_ball Subset.rfl hu₂_ball₂]
              exact mem_ball_zero_iff.mp hu₂_ball₂
            have hlog_z' : riemannianLog I M p (Metric.ball 0 ε₂) (riemannianExp I M p u₂) = u₂ :=
              hN₂.riemannianLog_riemannianExp hu₂_ball₂
            have hmem := riemannianExp_smul_mem_interior_of_mem_interior hp hε₂ hε₂_rad hconv₂
              hz'_int hz'_ball hs0 hs1
            rw [hlog_z'] at hmem
            have heq_neg_w₁ : (r_small / t₂) • u₂ = -w₁ := by
              dsimp [u₂, w₁]
              rw [norm_neg, hw_norm, smul_smul, smul_neg]
              congr 1; congr 1
              field_simp [ht₂_pos.ne', ht₁_pos.ne']
            rwa [heq_neg_w₁] at hmem
          have hN₃ := isNormalDomain_of_lt_convexityRadius hε₃ hε₃_rad
          have hr_small_lt_ε₃ : r_small < ε₃ :=
            lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
              (half_lt_self hε₃)
          have hr_small_lt_δV : r_small < δ_V :=
            lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _)))) (half_lt_self hδ_V)
          have hr_small_le_ρ8 : r_small ≤ ρ_p / 8 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          have hr_small_lt_ρ : r_small < ρ_p := by linarith
          have hr_small_le_δρ4 : r_small ≤ δ_ρ / 4 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
          have hw₁_ball₃ : w₁ ∈ Metric.ball (0 : TangentSpace I p) ε₃ := by
            rw [mem_ball_zero_iff, hw₁_norm]; exact hr_small_lt_ε₃
          have hnegw₁_ball₃ : -w₁ ∈ Metric.ball (0 : TangentSpace I p) ε₃ := by
            rw [mem_ball_zero_iff, norm_neg, hw₁_norm]; exact hr_small_lt_ε₃
          have hz₁_ball₃ : z₁ ∈ Metric.ball p ε₃ := by
            rw [Metric.mem_ball, dist_comm,
              hN₃.dist_riemannianExp_eq_of_mem_ball Subset.rfl hw₁_ball₃]
            exact mem_ball_zero_iff.mp hw₁_ball₃
          have hz₂_ball₃ : z₂ ∈ Metric.ball p ε₃ := by
            rw [Metric.mem_ball, dist_comm,
              hN₃.dist_riemannianExp_eq_of_mem_ball Subset.rfl hnegw₁_ball₃]
            exact mem_ball_zero_iff.mp hnegw₁_ball₃
          have hz₁_δV : z₁ ∈ Metric.ball p δ_V := by
            rw [Metric.mem_ball, dist_comm]
            have hd1 : dist p z₁ = r_small := by
              dsimp [z₁]
              rw [hN₃.dist_riemannianExp_eq_of_mem_ball Subset.rfl hw₁_ball₃, hw₁_norm]
            linarith
          have hz₂_δV : z₂ ∈ Metric.ball p δ_V := by
            rw [Metric.mem_ball, dist_comm]
            have hd2 : dist p z₂ = r_small := by
              dsimp [z₂]
              rw [hN₃.dist_riemannianExp_eq_of_mem_ball Subset.rfl hnegw₁_ball₃, norm_neg, hw₁_norm]
            linarith
          let refl : M → M := fun y ↦ riemannianExp I M y (-bundleLogVec I M y z₂)
          have hrefl_p : refl p = z₁ := by
            dsimp [refl]
            have hlog_pz₂ : bundleLogVec I M p z₂ = -w₁ :=
              bundleLogVec_riemannianExp (by simpa [norm_neg, hw₁_norm] using hr_small_lt_ρ)
            rw [hlog_pz₂, neg_neg]
          have hpz₂_pair : (p, z₂) ∈ geodesicLogDomainPair I M :=
            mem_geodesicLogDomainPair_riemannianExp
              (by simpa [norm_neg, hw₁_norm] using hr_small_lt_ρ)
          have hrefl_cont : ContinuousAt refl p := by
            have hlog_at : ContMDiffAt (I.prod I) I.tangent ∞ (bundleLog I M) (p, z₂) :=
              contMDiffOn_bundleLog.contMDiffAt
                ((geodesicLogDomainPair I M).isOpen.mem_nhds hpz₂_pair)
            have hslice : ContMDiffAt I (I.prod I) ∞ (fun y ↦ (y, z₂)) p :=
              contMDiffAt_id.prodMk contMDiffAt_const
            let u_log : TangentBundle I M := bundleLog I M (p, z₂)
            have hu_flow : (u_log, (-1 : ℝ)) ∈ geodesicFlowDomain I M := by
              rw [mem_geodesicFlowDomain_iff, mem_geodesicExpDomainBundle_iff, neg_one_smul,
                norm_neg]
              exact bundleLog_mem hpz₂_pair
            have hflow_at : ContMDiffAt (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (geodesicFlow I M)
                (u_log, (-1 : ℝ)) :=
              contMDiffOn_geodesicFlow.contMDiffAt
                ((geodesicFlowDomain I M).isOpen.mem_nhds hu_flow)
            have hpair_at : ContMDiffAt I (I.tangent.prod 𝓘(ℝ, ℝ)) ∞
                (fun y ↦ (bundleLog I M (y, z₂), (-1 : ℝ))) p :=
              (hlog_at.comp p hslice).prodMk contMDiffAt_const
            have hproj_cont : ContinuousAt
                (fun y ↦ (geodesicFlow I M (bundleLog I M (y, z₂), (-1 : ℝ))).proj) p := by
              have hcomp := (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp
                (hflow_at.comp p hpair_at).continuousAt
              exact hcomp
            have htot_eq : refl =ᶠ[𝓝 p]
                fun y ↦ (geodesicFlow I M (bundleLog I M (y, z₂), (-1 : ℝ))).proj := by
              filter_upwards
                [((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
                  ((geodesicLogDomainPair I M).isOpen.mem_nhds hpz₂_pair))] with y hy
              have hy_flow : (bundleLog I M (y, z₂), (-1 : ℝ)) ∈ geodesicFlowDomain I M := by
                rw [mem_geodesicFlowDomain_iff, mem_geodesicExpDomainBundle_iff, neg_one_smul,
                  norm_neg]
                exact bundleLog_mem hy
              rw [geodesicFlow_proj hy_flow, neg_one_smul]
              dsimp [refl]
              have hproj_y : (bundleLog I M (y, z₂)).proj = y := bundleLog_proj hy
              have hv_eq : bundleLogVec I M y z₂ = hproj_y ▸ (bundleLog I M (y, z₂)).2 := by
                dsimp [bundleLogVec]
                exact dite_eq_left_of_eq_true (eq_true hy)
              have hneg_cast : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (v : TangentSpace I q₂),
                  (TotalSpace.mk' E q₁ (-(hq ▸ v : TangentSpace I q₁)) : TangentBundle I M) =
                    TotalSpace.mk' E q₂ (-v) := by
                rintro _ _ rfl _; rfl
              have hneg_mk : (TotalSpace.mk' E y (-bundleLogVec I M y z₂) : TangentBundle I M) =
                  TotalSpace.mk' E (bundleLog I M (y, z₂)).proj (-(bundleLog I M (y, z₂)).2) := by
                rw [hv_eq]
                exact hneg_cast hproj_y.symm (bundleLog I M (y, z₂)).2
              exact congrArg (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) hneg_mk
            exact hproj_cont.congr_of_eventuallyEq htot_eq
          let W_nhds : Set M :=
            Metric.ball p r_small ∩ Metric.ball p (δ_ρ / 4) ∩
              (fun y ↦ (y, z₂)) ⁻¹' (geodesicLogDomainPair I M : Set (M × M)) ∩
              refl ⁻¹' (interior C ∩ Metric.ball p ε₃)
          have hW_nhds : W_nhds ∈ 𝓝 p := by
            have h1 : Metric.ball p r_small ∈ 𝓝 p := Metric.ball_mem_nhds p hr_small
            have h1' : Metric.ball p (δ_ρ / 4) ∈ 𝓝 p := Metric.ball_mem_nhds p (by positivity)
            have h2 : (fun y ↦ (y, z₂)) ⁻¹' (geodesicLogDomainPair I M : Set (M × M)) ∈ 𝓝 p :=
              (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
                ((geodesicLogDomainPair I M).isOpen.mem_nhds hpz₂_pair)
            have h3 : refl ⁻¹' (interior C ∩ Metric.ball p ε₃) ∈ 𝓝 p :=
              hrefl_cont.preimage_mem_nhds ((isOpen_interior.inter Metric.isOpen_ball).mem_nhds
                (hrefl_p.symm ▸ ⟨hz₁_int, hz₁_ball₃⟩))
            exact Filter.inter_mem (Filter.inter_mem (Filter.inter_mem h1 h1') h2) h3
          have hW_sub : W_nhds ⊆ C := by
            rintro y ⟨⟨⟨hy_r, hy_δρ⟩, hyz₂_pair⟩, hy_refl⟩
            let vy : TangentSpace I y := bundleLogVec I M y z₂
            have hvy_norm : ‖vy‖ < geodesicNormalRadius I M y :=
              norm_bundleLogVec_lt_geodesicNormalRadius hyz₂_pair
            have hN_y := isNormalDomain_ball_geodesicNormalRadius (I := I) y
            have h1_int : (1 : ℝ) ∈ geodesicInterval I M y vy :=
              hN_y.mem_geodesicInterval (mem_ball_zero_iff.mpr hvy_norm) zero_le_one le_rfl
            have hm1_int : (-1 : ℝ) ∈ geodesicInterval I M y vy :=
              mem_geodesicInterval_iff_smul_mem_expDomain.mpr (hN_y.subset_expDomain (by
                rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
                exact hvy_norm))
            obtain ⟨δ_m1, hδ_m1, hsub_m1⟩ :=
              Metric.isOpen_iff.mp isOpen_geodesicInterval (-1) hm1_int
            obtain ⟨δ_p1, hδ_p1, hsub_p1⟩ :=
              Metric.isOpen_iff.mp isOpen_geodesicInterval 1 h1_int
            let ε_int : ℝ := min δ_m1 δ_p1 / 2
            have hε_int : 0 < ε_int := half_pos (lt_min hδ_m1 hδ_p1)
            have hIoo_sub : Ioo (-1 - ε_int) (1 + ε_int) ⊆ geodesicInterval I M y vy := by
              intro r hr
              rcases lt_or_ge r (-1) with hr_lt | hr_ge1
              · refine hsub_m1 (Metric.mem_ball.mpr ?_)
                rw [Real.dist_eq, abs_of_neg (by linarith)]
                have : ε_int < δ_m1 :=
                  (half_lt_self (lt_min hδ_m1 hδ_p1)).trans_le (min_le_left _ _)
                linarith [hr.1]
              · rcases le_or_gt r 1 with hr_le1 | hr_gt1
                · exact ordConnected_geodesicInterval.out hm1_int h1_int ⟨hr_ge1, hr_le1⟩
                · refine hsub_p1 (Metric.mem_ball.mpr ?_)
                  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt1)]
                  have : ε_int < δ_p1 :=
                    (half_lt_self (lt_min hδ_m1 hδ_p1)).trans_le (min_le_right _ _)
                  linarith [hr.2]
            have hm1_Ioo : (-1 : ℝ) ∈ Ioo (-1 - ε_int) (1 + ε_int) :=
              ⟨by linarith, by linarith⟩
            have hmax_Ioo : IsGeodesicCurveOn I (maximalGeodesic I M y vy)
                (Ioo (-1 - ε_int) (1 + ε_int)) :=
              (isGeodesicCurveOnFrom_maximalGeodesic y vy).isGeodesicCurveOn.mono
                isOpen_Ioo.uniqueDiffOn hIoo_sub
            have hfrom_η := (hmax_Ioo.isGeodesicCurveOnFrom_comp_add_const hm1_Ioo).comp_mul_left 2
              (uniqueDiffOn_Icc zero_lt_one)
              (fun s hs ↦ ⟨by change -1 - ε_int - (-1) < 2 * s; linarith [hs.1],
                by change 2 * s < 1 + ε_int - (-1); linarith [hs.2]⟩)
              ⟨le_rfl, zero_le_one⟩
            let η : ℝ → M := fun s ↦ riemannianExp I M y ((2 * s - 1) • vy)
            have hcurve_η : η = ((maximalGeodesic I M y vy) ∘ fun u ↦ u + (-1 : ℝ)) ∘
                fun s : ℝ ↦ 2 * s := by
              ext s; dsimp [η]; rw [riemannianExp_smul]; congr 1
            have hη_geo : IsGeodesicCurveOn I η (Icc 0 1) := by
              rw [hcurve_η]; exact hfrom_η.isGeodesicCurveOn
            have hη0 : η 0 = refl y := by dsimp [η, refl, vy]; norm_num
            have hη1 : η 1 = z₂ := by
              dsimp [η, vy]; norm_num; exact riemannianExp_bundleLogVec hyz₂_pair
            have hspd_0 : ‖curveVelocityWithin I η (Icc 0 1) 0‖ = 2 * ‖vy‖ := by
              have h0_eq : ‖curveVelocityWithin I
                  (((maximalGeodesic I M y vy) ∘ fun u ↦ u + (-1 : ℝ)) ∘ fun s : ℝ ↦ 2 * s)
                  (Icc 0 1) 0‖ =
                  ‖(2 : ℝ) • curveVelocity I (maximalGeodesic I M y vy) (-1)‖ := by
                simpa only [curveVelocityLiftWithin_snd, norm_smul, Real.norm_eq_abs,
                  abs_of_pos (two_pos (α := ℝ))]
                  using congrArg (fun w : TangentBundle I M ↦ ‖w.2‖) hfrom_η.initial_eq
              rw [hcurve_η, h0_eq, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
              have hm1_within := norm_curveVelocityWithin_maximalGeodesic hm1_int
              rw [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds hm1_int)]
                at hm1_within
              rw [hm1_within]
            have hη_len : pathELength I η 0 1 = edist (refl y) z₂ := by
              have hlen_y : pathELength I η 0 1 = ENNReal.ofReal (2 * ‖vy‖) := by
                rw [hη_geo.pathELength_eq isPreconnected_Icc ⟨le_rfl, zero_le_one⟩
                  ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩, ← ofReal_norm, hspd_0, sub_zero,
                  ENNReal.ofReal_one, mul_one]
              have hd_ry_z₂ : edist (refl y) z₂ = ENNReal.ofReal (2 * ‖vy‖) := by
                have hd_ry_y : dist (refl y) y = ‖vy‖ := by
                  dsimp [refl, vy]
                  have hneg_ball : -vy ∈ Metric.ball (0 : TangentSpace I y)
                      (geodesicNormalRadius I M y) := by
                    rw [mem_ball_zero_iff, norm_neg]; exact hvy_norm
                  rw [dist_comm, hN_y.dist_riemannianExp_eq_of_mem_ball Subset.rfl hneg_ball,
                    norm_neg]
                have hd_yz₂ : dist y z₂ = ‖vy‖ := (norm_bundleLogVec_eq_dist hyz₂_pair).symm
                have hd_py : dist y p < r_small := Metric.mem_ball.mp hy_r
                have hd_pz₂ : dist p z₂ = r_small := by
                  dsimp [z₂]
                  rw [hN₃.dist_riemannianExp_eq_of_mem_ball Subset.rfl hnegw₁_ball₃, norm_neg,
                    hw₁_norm]
                have hvy_lt : ‖vy‖ < 2 * r_small := by
                  rw [← hd_yz₂]
                  linarith [dist_triangle y p z₂]
                have hry_ball : refl y ∈ Metric.ball p δ_ρ := by
                  rw [Metric.mem_ball]
                  have hd_py_ρ : dist y p < δ_ρ / 4 := Metric.mem_ball.mp hy_δρ
                  have htr := dist_triangle (refl y) y p
                  linarith
                have hρ_ry : ρ_p / 2 < geodesicNormalRadius I M (refl y) := hball_ρ hry_ball
                let v₀ : TangentSpace I (refl y) := hη0 ▸ curveVelocityWithin I η (Icc 0 1) 0
                have hv₀_norm : ‖v₀‖ = 2 * ‖vy‖ := by
                  have hcast : ∀ {a b : M} (hab : a = b) (w : TangentSpace I a),
                      ‖(hab ▸ w : TangentSpace I b)‖ = ‖w‖ := by
                    rintro _ _ rfl _; rfl
                  dsimp [v₀]
                  rw [hcast, hspd_0]
                have hv₀_lt : ‖v₀‖ < geodesicNormalRadius I M (refl y) := by
                  rw [hv₀_norm]; linarith
                have hN_ry := isNormalDomain_ball_geodesicNormalRadius (I := I) (refl y)
                have hη_from : IsGeodesicCurveOnFrom I η (Icc 0 1) (refl y) v₀ :=
                  ⟨hη_geo, ⟨le_rfl, zero_le_one⟩,
                    mk_eq_cast_eq hη0 (curveVelocityWithin I η (Icc 0 1) 0)⟩
                have hv₀_ball : v₀ ∈ Metric.ball (0 : TangentSpace I (refl y))
                    (geodesicNormalRadius I M (refl y)) :=
                  mem_ball_zero_iff.mpr hv₀_lt
                have hsub_ry : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M (refl y) v₀ := fun s hs ↦
                  hN_ry.mem_geodesicInterval hv₀_ball hs.1 hs.2
                have heq1 := hη_from.eqOn_maximalGeodesic_of_subset isPreconnected_Icc hsub_ry
                  ⟨zero_le_one, le_rfl⟩
                rw [← riemannianExp_smul, one_smul, hη1] at heq1
                rw [← heq1, hN_ry.edist_riemannianExp_eq_of_mem_ball Subset.rfl hv₀_ball,
                  ← ofReal_norm, hv₀_norm]
              rw [hlen_y, hd_ry_z₂]
            have hη_min : IsMinimalGeodesicFromTo I η (refl y) z₂ := ⟨hη_geo, hη0, hη1, hη_len⟩
            have ht_half : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
            have hmid := (hconv₃.mapsTo_of_isMinimalGeodesicFromTo
              ⟨interior_subset hy_refl.1, hy_refl.2⟩ ⟨interior_subset hz₂_int, hz₂_ball₃⟩
              hη_min ht_half).1
            dsimp [η] at hmid
            norm_num at hmid
            exact hmid
          exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hW_nhds hW_sub)
        · exact (neg_ne_zero.mpr hw_ne hneg0).elim
      · exact (hv₀ hv0_eq).elim

/-- **Outward normal projection into the normal cone**: for a closed locally geodesically convex
set `C ⊆ M` and any `q ∈ metricProjDomain I C \ C`, the initial vector
`u = bundleLogVec I M (metricProj I C q) q` belongs to `normalCone I C (metricProj I C q)`. -/
theorem bundleLogVec_mem_normalCone_of_mem_diff {C : Set M}
    (hC_closed : IsClosed C) (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty)
    {q : M} (hq : q ∈ metricProjDomain I C \ C) :
    bundleLogVec I M (metricProj I C q) q ∈ normalCone I C (metricProj I C q) :=
  mem_normalCone_iff_forall_mem_radialInteriorDirections.mpr fun _ hv ↦
    inner_bundleLogVec_le_zero_of_mem_radialInteriorDirections hC_closed hC_loc hC_ne hq hv

end VariationalInequality

end Papers.arxiv_2401_13316
