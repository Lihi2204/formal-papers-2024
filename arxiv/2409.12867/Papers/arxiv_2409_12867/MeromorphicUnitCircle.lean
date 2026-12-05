module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactness.Compact

/-!
# Analytic and Meromorphic Circle-Preserving Maps (`arXiv:2409.12867v1`)

This module formalizes Exercises 5.8 and 5.9 of Vahagn Aslanyan, *Complex solutions of polynomial
equations on the unit circle* (`arXiv:2409.12867v1`): the classification of holomorphic and
meromorphic functions defined on a neighborhood of the closed unit disc mapping `𝕊₁` into `𝕊₁` as
finite Blaschke products (and quotients thereof), and the essential-singularity example
`exp (z - z⁻¹)`. All results use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_12867

open Filter
open scoped Topology

private lemma analyticOnNhd_iterate_dslope {f : ℂ → ℂ} {s : Set ℂ}
    (hf : AnalyticOnNhd ℂ f s) (a : ℂ) :
    ∀ k : ℕ, AnalyticOnNhd ℂ ((Function.swap dslope a)^[k] f) s
  | 0 => hf
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (analyticOnNhd_iterate_dslope hf a k).dslope a

private lemma finite_zeros_closedBall {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R)) (hunit_ne : ∀ z ∈ unitCircle, f z ≠ 0) :
    {z ∈ Metric.closedBall (0 : ℂ) 1 | f z = 0}.Finite := by
  by_contra hinf
  obtain ⟨a, ha_ball, ha_acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall 0 1) (fun _ hz ↦ hz.1)
  have ha_cl : a ∈ closure ({z : ℂ | f z = 0} \ {a}) := by
    rw [accPt_iff_frequently_nhdsNE, frequently_nhdsWithin_iff] at ha_acc
    rw [mem_closure_iff_frequently]
    exact ha_acc.mono fun w ⟨hwZ, hwa⟩ ↦ ⟨hwZ.2, hwa⟩
  exact hunit_ne 1 one_mem_unitCircle (hf.eqOn_zero_of_preconnected_of_mem_closure
    (convex_ball 0 R).isPreconnected (Metric.closedBall_subset_ball hR ha_ball) ha_cl
    (by simpa using hR))

private lemma factor_zeros_closedBall {R : ℝ} (hR : 1 < R) :
    ∀ (k : ℕ) {f : ℂ → ℂ}, AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R) →
      (∀ z ∈ unitCircle, f z ≠ 0) →
      {z ∈ Metric.closedBall (0 : ℂ) 1 | f z = 0}.ncard ≤ k →
      ∃ (m : ℕ) (α : Fin m → ℂ) (g : ℂ → ℂ),
        (∀ i, ‖α i‖ < 1) ∧ AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) R) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
          f z = g z * ∏ i : Fin m, (z - α i) / (1 - starRingEnd ℂ (α i) * z))
  | 0, f, hf, hunit_ne, hk => by
    have hZ_fin := finite_zeros_closedBall hR hf hunit_ne
    have hZ_empty : {z ∈ Metric.closedBall (0 : ℂ) 1 | f z = 0} = ∅ :=
      (Set.ncard_eq_zero hZ_fin).1 (Nat.le_zero.1 hk)
    refine ⟨0, fun i ↦ Fin.elim0 i, f, fun i ↦ Fin.elim0 i, hf, fun z hz hfz ↦ ?_,
      fun z _ ↦ by simp⟩
    have hmem : z ∈ {z ∈ Metric.closedBall (0 : ℂ) 1 | f z = 0} := ⟨hz, hfz⟩
    rw [hZ_empty] at hmem
    exact hmem
  | k + 1, f, hf, hunit_ne, hk => by
    let Z := {z ∈ Metric.closedBall (0 : ℂ) 1 | f z = 0}
    have hZ_fin := finite_zeros_closedBall hR hf hunit_ne
    by_cases hZ_emp : Z = ∅
    · refine ⟨0, fun i ↦ Fin.elim0 i, f, fun i ↦ Fin.elim0 i, hf, fun z hz hfz ↦ ?_,
        fun z _ ↦ by simp⟩
      have hmem : z ∈ Z := ⟨hz, hfz⟩
      rw [hZ_emp] at hmem
      exact hmem
    · obtain ⟨a, ha_ball, ha_zero⟩ := Set.nonempty_iff_ne_empty.2 hZ_emp
      have ha_lt : ‖a‖ < 1 := by
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 ha_ball) with hlt | heq
        · exact hlt
        · exact absurd ha_zero (hunit_ne a (mem_unitCircle_iff.2 heq))
      have ha_mem : a ∈ Metric.ball (0 : ℂ) R := Metric.closedBall_subset_ball hR ha_ball
      obtain ⟨p, hp⟩ := hf a ha_mem
      have hp0 : p ≠ 0 := by
        intro h0
        have hloc : f =ᶠ[𝓝 a] 0 := by
          rw [h0] at hp
          exact hp.locally_zero_iff.2 rfl
        exact hunit_ne 1 one_mem_unitCircle (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball 0 R).isPreconnected ha_mem hloc (by simpa using hR))
      let d := p.order
      have hden_ball : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ a * z ≠ 0 := by
        intro z hz h0
        have hmul : starRingEnd ℂ a * z = 1 := (sub_eq_zero.1 h0).symm
        have hn := congrArg norm hmul
        have hzle : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
        rw [norm_mul, Complex.norm_conj, norm_one] at hn
        have hle : ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hzle (norm_nonneg a)
        linarith
      let h_dsl : ℂ → ℂ := (Function.swap dslope a)^[d] f
      let g₁ : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) ^ d * h_dsl z
      have hg₁_an : AnalyticOnNhd ℂ g₁ (Metric.ball (0 : ℂ) R) :=
        ((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).pow d).mul
          (analyticOnNhd_iterate_dslope hf a d)
      have hg₁_a : g₁ a ≠ 0 := mul_ne_zero
        (pow_ne_zero d (hden_ball a ha_ball)) (hp.iterate_dslope_fslope_ne_zero hp0)
      have hfac_eq : ∀ z, f z = (z - a) ^ d * h_dsl z := fun z ↦ by
        simpa [smul_eq_mul, h_dsl, d] using hp.eq_pow_order_mul_iterate_dslope z
      have hg₁_unit : ∀ z ∈ unitCircle, g₁ z ≠ 0 := by
        intro z hz
        have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, mem_unitCircle_iff.1 hz]
        have hfz := hunit_ne z hz
        rw [hfac_eq z] at hfz
        exact mul_ne_zero (pow_ne_zero d (hden_ball z hz_cb)) (right_ne_zero_of_mul hfz)
      have hZ_sub : {z ∈ Metric.closedBall (0 : ℂ) 1 | g₁ z = 0} ⊆ Z \ {a} := by
        intro z ⟨hzB, hgz⟩
        have hza : z ≠ a := fun h ↦ hg₁_a (h ▸ hgz)
        have hdsl0 : h_dsl z = 0 :=
          (mul_eq_zero.1 hgz).resolve_left (pow_ne_zero d (hden_ball z hzB))
        refine ⟨⟨hzB, ?_⟩, hza⟩
        rw [hfac_eq z, hdsl0, mul_zero]
      have hncard : {z ∈ Metric.closedBall (0 : ℂ) 1 | g₁ z = 0}.ncard ≤ k := by
        have haZ : a ∈ Z := ⟨ha_ball, ha_zero⟩
        have h1 := Set.ncard_le_ncard hZ_sub hZ_fin.sdiff
        rw [Set.ncard_sdiff_singleton_of_mem haZ] at h1
        change {z ∈ Metric.closedBall (0 : ℂ) 1 | g₁ z = 0}.ncard ≤ Z.ncard - 1 at h1
        have hkZ : Z.ncard ≤ k + 1 := hk
        omega
      obtain ⟨m', α', g, hα'lt, hg_an, hg_ne, hg_eq⟩ :=
        factor_zeros_closedBall hR k hg₁_an hg₁_unit hncard
      let α : Fin (m' + d) → ℂ := Fin.append α' (fun _ ↦ a)
      refine ⟨m' + d, α, g, fun i ↦ ?_, hg_an, hg_ne, fun z hz ↦ ?_⟩
      · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa [α] using hα'lt j
        · simpa [α] using ha_lt
      · have hprod_app : (∏ i : Fin (m' + d), (z - α i) / (1 - starRingEnd ℂ (α i) * z)) =
            (∏ j : Fin m', (z - α' j) / (1 - starRingEnd ℂ (α' j) * z)) *
              ((z - a) / (1 - starRingEnd ℂ a * z)) ^ d := by
          rw [Fin.prod_univ_add]
          congr 1
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            simp [α]
          · simp [α, div_pow]
        rw [hprod_app, ← mul_assoc, ← hg_eq z hz]
        dsimp [g₁]
        rw [hfac_eq z, div_pow]
        have hden_pow : (1 - starRingEnd ℂ a * z) ^ d ≠ 0 := pow_ne_zero d (hden_ball z hz)
        field_simp [hden_pow]
        exact (mul_div_cancel_right₀ _ (by simpa [mul_comm] using hden_pow)).symm

private lemma norm_blaschkeFactor_unitCircle {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ unitCircle) :
    ‖(z - a) / (1 - starRingEnd ℂ a * z)‖ = 1 := by
  have hz1 : ‖z‖ = 1 := mem_unitCircle_iff.1 hz
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 := by
    intro h0
    have hmul : starRingEnd ℂ a * z = 1 := (sub_eq_zero.1 h0).symm
    have hn := congrArg norm hmul
    rw [norm_mul, Complex.norm_conj, hz1, mul_one, norm_one] at hn
    linarith
  have hzsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz1, one_pow]
  have hid : Complex.normSq (1 - starRingEnd ℂ a * z) - Complex.normSq (z - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hzsq, sub_self, mul_zero, sub_eq_zero] at hid
  have hnorm : ‖z - a‖ = ‖1 - starRingEnd ℂ a * z‖ := by
    have h1 : ‖z - a‖ ^ 2 = ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hid]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  rw [norm_div, hnorm, div_self (norm_ne_zero_iff.2 hden)]

private lemma const_of_analytic_closedBall_unitCircle {R : ℝ} (hR : 1 < R) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R))
    (hg_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0)
    (hunit : ∀ z ∈ unitCircle, g z ∈ unitCircle) :
    g 0 ∈ unitCircle ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z = g 0 := by
  have hd : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1) := by
    have han : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) :=
      hg.mono (Metric.closedBall_subset_ball hR)
    refine ⟨(han.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact han.continuousOn
  have hinv_an : AnalyticOnNhd ℂ (fun z ↦ (g z)⁻¹) (Metric.closedBall (0 : ℂ) 1) :=
    (hg.mono (Metric.closedBall_subset_ball hR)).inv hg_ne
  have hd_inv : DiffContOnCl ℂ (fun z ↦ (g z)⁻¹) (Metric.ball (0 : ℂ) 1) := by
    refine ⟨(hinv_an.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hinv_an.continuousOn
  have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g z‖ ≤ 1 := by
    intro z hz
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hz
    have hzc : z ∈ unitCircle := mem_unitCircle_iff.2 (mem_sphere_zero_iff_norm.1 hz)
    exact (mem_unitCircle_iff.1 (hunit z hzc)).le
  have hfront_inv : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖(g z)⁻¹‖ ≤ 1 := by
    intro z hz
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hz
    have hzc : z ∈ unitCircle := mem_unitCircle_iff.2 (mem_sphere_zero_iff_norm.1 hz)
    rw [norm_inv, mem_unitCircle_iff.1 (hunit z hzc), inv_one]
  have hle1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1 := by
    intro z hz
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd hfront hz
  have hge1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 ≤ ‖g z‖ := by
    intro z hz
    have hcl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    have hinv_le := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd_inv
      hfront_inv hcl
    rwa [norm_inv, inv_le_one₀ (norm_pos_iff.2 (hg_ne z hz))] at hinv_le
  have hnorm1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖g z‖ = 1 := fun z hz ↦
    le_antisymm (hle1 z hz) (hge1 z hz)
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  have hmax : IsMaxOn (norm ∘ g) (Metric.ball (0 : ℂ) 1) 0 := by
    intro z hz
    change ‖g z‖ ≤ ‖g 0‖
    rw [hnorm1 z (Metric.ball_subset_closedBall hz), hnorm1 0 h0_mem]
  have hconst := Complex.eqOn_closedBall_of_isMaxOn_norm hd hmax
  exact ⟨mem_unitCircle_iff.2 (hnorm1 0 h0_mem), fun z hz ↦ hconst hz⟩

private lemma exists_radius_gt_one_subset_open {U : Set ℂ} (hU : IsOpen U)
    (hball : Metric.closedBall (0 : ℂ) 1 ⊆ U) : ∃ R : ℝ, 1 < R ∧ Metric.ball (0 : ℂ) R ⊆ U := by
  by_cases hUc : Uᶜ = ∅
  · have hUuniv : U = Set.univ := by rw [← compl_compl U, hUc, Set.compl_empty]
    exact ⟨2, by norm_num, hUuniv ▸ Set.subset_univ _⟩
  · have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
    obtain ⟨δ, hδpos, hδ⟩ := hcomp.exists_thickening_subset_open hU hball
    refine ⟨1 + δ / 2, by linarith, fun z hz ↦ hδ ?_⟩
    rw [Metric.mem_thickening_iff_exists_edist_lt]
    by_cases hz0 : ‖z‖ ≤ 1
    · exact ⟨z, mem_closedBall_zero_iff.2 hz0, by simpa using ENNReal.ofReal_pos.2 hδpos⟩
    · push Not at hz0
      let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
      have hw1 : w ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.2 (norm_nonneg z)), inv_mul_cancel₀ (by linarith)]
      refine ⟨w, hw1, ?_⟩
      rw [edist_dist, dist_eq_norm]
      have hsub : z - w = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z := by
        dsimp [w]
        push_cast
        ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hz0.le)), sub_mul, one_mul,
        inv_mul_cancel₀ (by linarith)]
      have hzr : ‖z‖ < 1 + δ / 2 := by simpa [mem_ball_zero_iff] using hz
      rw [ENNReal.ofReal_lt_ofReal_iff hδpos]
      linarith

/-- Exercise 5.8, analytic case (`tori.tex:657`): every function holomorphic on an open set
containing the closed unit disc that maps `𝕊₁` to `𝕊₁` agrees on the closed unit disc with a
finite Blaschke product with zeros in `B(0, 1)`. -/
theorem exercise_5_8_analytic {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hball : Metric.closedBall (0 : ℂ) 1 ⊆ U) (hf : AnalyticOnNhd ℂ f U)
    (hunit : ∀ z ∈ unitCircle, f z ∈ unitCircle) :
    ∃ (β : ℂ) (m : ℕ) (α : Fin m → ℂ), β ∈ unitCircle ∧ (∀ k, ‖α k‖ < 1) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        f z = β * ∏ k : Fin m, (z - α k) / (1 - starRingEnd ℂ (α k) * z) := by
  obtain ⟨R, hR, hRsub⟩ := exists_radius_gt_one_subset_open hU hball
  have hfB : AnalyticOnNhd ℂ f (Metric.ball 0 R) := hf.mono hRsub
  have hunit_ne : ∀ z ∈ unitCircle, f z ≠ 0 := fun z hz ↦ ne_zero_of_mem_unitCircle (hunit z hz)
  obtain ⟨m, α, g, hαlt, hg_an, hg_ne, hfg⟩ :=
    factor_zeros_closedBall hR ({z ∈ Metric.closedBall (0 : ℂ) 1 | f z = 0}.ncard) hfB hunit_ne
      le_rfl
  have hg_unit : ∀ z ∈ unitCircle, g z ∈ unitCircle := by
    intro z hz
    have hfz := mem_unitCircle_iff.1 (hunit z hz)
    have hze : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, mem_unitCircle_iff.1 hz]
    rw [hfg z hze, norm_mul, norm_prod] at hfz
    have hprod1 : ∏ i : Fin m, ‖(z - α i) / (1 - starRingEnd ℂ (α i) * z)‖ = 1 :=
      Finset.prod_eq_one fun i _ ↦ norm_blaschkeFactor_unitCircle (hαlt i) hz
    rw [hprod1, mul_one] at hfz
    exact mem_unitCircle_iff.2 hfz
  obtain ⟨hg0T, hg_const⟩ := const_of_analytic_closedBall_unitCircle hR hg_an hg_ne hg_unit
  refine ⟨g 0, m, α, hg0T, hαlt, fun z hz ↦ ?_⟩
  rw [hfg z hz, hg_const z hz]

/-- Exercise 5.8, meromorphic case (`tori.tex:657`): every meromorphic quotient `h₁ / h₂` on an
open set containing the closed unit disc that maps `𝕊₁` to `𝕊₁` agrees on the closed unit disc
(away from zeros of `h₂`) with a quotient of two finite Blaschke products with zeros in
`B(0, 1)`. -/
theorem exercise_5_8_meromorphic {U : Set ℂ} {h₁ h₂ : ℂ → ℂ} (hU : IsOpen U)
    (hball : Metric.closedBall (0 : ℂ) 1 ⊆ U) (hh₁ : AnalyticOnNhd ℂ h₁ U)
    (hh₂ : AnalyticOnNhd ℂ h₂ U) (h₂_ne : ∀ z ∈ unitCircle, h₂ z ≠ 0)
    (hunit : ∀ z ∈ unitCircle, h₁ z / h₂ z ∈ unitCircle) :
    ∃ (β : ℂ) (m k : ℕ) (α : Fin m → ℂ) (γ : Fin k → ℂ),
      β ∈ unitCircle ∧ (∀ i, ‖α i‖ < 1) ∧ (∀ j, ‖γ j‖ < 1) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h₂ z ≠ 0 →
        h₁ z / h₂ z =
          β * (∏ i : Fin m, (z - α i) / (1 - starRingEnd ℂ (α i) * z)) /
            (∏ j : Fin k, (z - γ j) / (1 - starRingEnd ℂ (γ j) * z)) := by
  obtain ⟨R, hR, hRsub⟩ := exists_radius_gt_one_subset_open hU hball
  have hh₁B : AnalyticOnNhd ℂ h₁ (Metric.ball 0 R) := hh₁.mono hRsub
  have hh₂B : AnalyticOnNhd ℂ h₂ (Metric.ball 0 R) := hh₂.mono hRsub
  have h₁_ne : ∀ z ∈ unitCircle, h₁ z ≠ 0 := fun z hz ↦ by
    have hq := hunit z hz
    intro h0
    rw [h0, zero_div, mem_unitCircle_iff, norm_zero] at hq
    norm_num at hq
  obtain ⟨m, α, g₁, hαlt, hg₁_an, hg₁_ne, hh₁_eq⟩ := factor_zeros_closedBall hR
    ({z ∈ Metric.closedBall (0 : ℂ) 1 | h₁ z = 0}.ncard) hh₁B h₁_ne le_rfl
  obtain ⟨k, γ, g₂, hγlt, hg₂_an, hg₂_ne, hh₂_eq⟩ := factor_zeros_closedBall hR
    ({z ∈ Metric.closedBall (0 : ℂ) 1 | h₂ z = 0}.ncard) hh₂B h₂_ne le_rfl
  let U₂ : Set ℂ := Metric.ball (0 : ℂ) R ∩ g₂ ⁻¹' {0}ᶜ
  have hU₂_open : IsOpen U₂ :=
    hg₂_an.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne
  have hU₂_ball : Metric.closedBall (0 : ℂ) 1 ⊆ U₂ := fun z hz ↦
    ⟨Metric.closedBall_subset_ball hR hz, hg₂_ne z hz⟩
  obtain ⟨R', hR', hR'sub⟩ := exists_radius_gt_one_subset_open hU₂_open hU₂_ball
  let g : ℂ → ℂ := fun z ↦ g₁ z / g₂ z
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R') :=
    (hg₁_an.mono (fun z hz ↦ (hR'sub hz).1)).div (hg₂_an.mono (fun z hz ↦ (hR'sub hz).1))
      fun z hz ↦ (hR'sub hz).2
  have hg_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0 := fun z hz ↦
    div_ne_zero (hg₁_ne z hz) (hg₂_ne z hz)
  have hg_unit : ∀ z ∈ unitCircle, g z ∈ unitCircle := by
    intro z hz
    have hze : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, mem_unitCircle_iff.1 hz]
    have hB₁ : ‖∏ i : Fin m, (z - α i) / (1 - starRingEnd ℂ (α i) * z)‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ ↦ norm_blaschkeFactor_unitCircle (hαlt i) hz
    have hB₂ : ‖∏ j : Fin k, (z - γ j) / (1 - starRingEnd ℂ (γ j) * z)‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun j _ ↦ norm_blaschkeFactor_unitCircle (hγlt j) hz
    have hratio : ‖h₁ z / h₂ z‖ = 1 := mem_unitCircle_iff.1 (hunit z hz)
    rw [hh₁_eq z hze, hh₂_eq z hze, norm_div, norm_mul, norm_mul, hB₁, hB₂, mul_one, mul_one,
      ← norm_div] at hratio
    exact mem_unitCircle_iff.2 hratio
  obtain ⟨hg0T, hg_const⟩ := const_of_analytic_closedBall_unitCircle hR' hg_an hg_ne hg_unit
  refine ⟨g 0, m, k, α, γ, hg0T, hαlt, hγlt, fun z hz h₂z ↦ ?_⟩
  rw [hh₁_eq z hz, hh₂_eq z hz]
  have hB₂_ne : (∏ j : Fin k, (z - γ j) / (1 - starRingEnd ℂ (γ j) * z)) ≠ 0 := by
    rw [hh₂_eq z hz] at h₂z
    exact right_ne_zero_of_mul h₂z
  have hconst_eq : g₁ z / g₂ z = g 0 := hg_const z hz
  dsimp [g] at hconst_eq
  calc (g₁ z * ∏ i : Fin m, (z - α i) / (1 - starRingEnd ℂ (α i) * z)) /
        (g₂ z * ∏ j : Fin k, (z - γ j) / (1 - starRingEnd ℂ (γ j) * z))
      = (g₁ z / g₂ z) * (∏ i : Fin m, (z - α i) / (1 - starRingEnd ℂ (α i) * z)) /
          (∏ j : Fin k, (z - γ j) / (1 - starRingEnd ℂ (γ j) * z)) := by
          field_simp [hg₂_ne z hz, hB₂_ne]
    _ = g 0 * (∏ i : Fin m, (z - α i) / (1 - starRingEnd ℂ (α i) * z)) /
          (∏ j : Fin k, (z - γ j) / (1 - starRingEnd ℂ (γ j) * z)) := by rw [hconst_eq]

/-- Exercise 5.9 (`tori.tex:659`): `f(z) = exp(z - z⁻¹)` is holomorphic on `ℂˣ`, maps `𝕊₁`
into `𝕊₁`, and has an essential singularity at `0`. -/
theorem exercise_5_9 :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (z - z⁻¹)
    AnalyticOnNhd ℂ f {z : ℂ | z ≠ 0} ∧
      (∀ z ∈ unitCircle, f z ∈ unitCircle) ∧
      (∀ L : ℂ, ¬ Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (𝓝 L)) ∧
      ¬ Filter.Tendsto (fun z ↦ ‖f z‖) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
  intro f
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hreal_c : Filter.Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hinv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hsub : AnalyticAt ℂ (fun w : ℂ ↦ w - w⁻¹) z :=
      analyticAt_id.sub (analyticAt_id.inv hz)
    exact (Complex.differentiable_exp.analyticAt _).comp hsub
  · intro z hz
    have hconj : z⁻¹ = starRingEnd ℂ z := (star_eq_inv_of_mem_unitCircle hz).symm
    have him : z - z⁻¹ = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
      rw [hconj, Complex.sub_conj]
    rw [mem_unitCircle_iff]
    dsimp [f]
    rw [him, Complex.norm_exp_ofReal_mul_I]
  · intro L hL
    let u : ℕ → ℂ := fun n ↦ -(((n : ℝ) + 1)⁻¹ : ℂ)
    have hu_mem : ∀ n, u n ∈ ({0}ᶜ : Set ℂ) := fun n ↦ by
      simp [u, Nat.cast_add_one_ne_zero]
    have hu_lim : Filter.Tendsto u Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall hu_mem)
      simpa [u] using hreal_c.neg
    have hnorm_lim : Filter.Tendsto (fun n ↦ ‖f (u n)‖) Filter.atTop (𝓝 ‖L‖) :=
      (continuous_norm.continuousAt.tendsto.comp (hL.comp hu_lim))
    have hnorm_eq : ∀ n : ℕ, ‖f (u n)‖ = Real.exp ((n : ℝ) + 1 - ((n : ℝ) + 1)⁻¹) := by
      intro n
      have harg : u n - (u n)⁻¹ = (((n : ℝ) + 1 - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
        dsimp [u]
        rw [inv_neg, inv_inv]
        push_cast
        ring
      dsimp [f]
      rw [harg, Complex.norm_exp_ofReal]
    have hge : ∀ n : ℕ, Real.exp (n : ℝ) ≤ ‖f (u n)‖ := by
      intro n
      rw [hnorm_eq n]
      refine Real.exp_le_exp.2 ?_
      have hpos : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpos
      linarith
    have hatTop : Filter.Tendsto (fun n ↦ ‖f (u n)‖) Filter.atTop Filter.atTop :=
      tendsto_atTop_mono hge (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_lim hatTop
  · intro htop
    let v : ℕ → ℂ := fun n ↦ (((n : ℝ) + 1)⁻¹ : ℂ)
    have hv_mem : ∀ n, v n ∈ ({0}ᶜ : Set ℂ) := fun n ↦ by
      simp [v, Nat.cast_add_one_ne_zero]
    have hv_lim : Filter.Tendsto v Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa [v] using hreal_c)
        (Filter.Eventually.of_forall hv_mem)
    have htop_v : Filter.Tendsto (fun n ↦ ‖f (v n)‖) Filter.atTop Filter.atTop := htop.comp hv_lim
    have hle1 : ∀ n : ℕ, ‖f (v n)‖ ≤ 1 := by
      intro n
      have harg : v n - (v n)⁻¹ = ((((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 1) : ℝ) : ℂ) := by
        dsimp [v]
        rw [inv_inv]
        push_cast
        ring
      dsimp [f]
      rw [harg, Complex.norm_exp_ofReal, Real.exp_le_one_iff]
      have hpos : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hinv1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpos
      linarith
    obtain ⟨n, hn⟩ := (htop_v.eventually_gt_atTop 1).exists
    linarith [hle1 n]

end Papers.arxiv_2409_12867

end
