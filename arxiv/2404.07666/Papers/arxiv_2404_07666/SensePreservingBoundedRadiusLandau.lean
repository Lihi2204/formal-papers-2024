module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Sheng Liu, Hao XU, "On the elliptic
   harmonic mappings and sense-preserving harmonic mappings", arXiv:2404.07666,
   https://arxiv.org/abs/2404.07666, DOI: https://doi.org/10.1007/s00605-024-02019-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.HarmonicMapping.Bloch

import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Theorem 5: Refutation and Partial Repairs for Sense-Preserving Bounded-Component Landau Radius

Formalizes Theorem 5 (`\label{HLP-th11}`, `main.tex:625-627, 879-905`) under standard Lean
axioms: extremal failure, proof-convexity counterexample at `M = 190 / 189`, preimage-ball and
squared-radius univalence for `M > 1`, full-disk univalence for `M ≥ 8 / 5`, strictly larger
univalence radii (explicitly `3 / 10` at `M = 2` and existentially for all `M ≥ 8 / 5`), and
direct extremal-free refutations of the sharpness assertion.

## Main declarations

* `Papers.arxiv_2404_07666.exists_sensePreserving_bounded_h_witness`
* `Papers.arxiv_2404_07666.not_isSensePreservingOn_classicalLandauExtremal`
* `Papers.arxiv_2404_07666.not_convex_image_ball_sensePreserving_bounded_h`
* `Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_preimage_ball`
* `Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_sq_radius`
* `Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_ge_eight_fifths`
* `Papers.arxiv_2404_07666.classicalLandauRadius_two_lt_three_tenths`
* `Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_three_tenths_at_two`
* `Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_exists_gt_of_ge_eight_fifths`
* `Papers.arxiv_2404_07666.not_sharp_classicalLandauRadius_of_ge_eight_fifths`
* `Papers.arxiv_2404_07666.not_sharp_classicalLandauRadius_sensePreserving_bounded_h`
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Shared local analytic helpers -/

section SharedHelpers

private lemma norm_lt_of_norm_le_of_deriv_zero_ne {h : ℂ → ℂ} {M : ℝ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hh'0 : deriv h 0 ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ < M := fun z hz ↦
  lt_of_le_of_ne (hbound z hz) fun heq ↦ hh'0 (by
    have hev : h =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ h z := Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      (eq_const_of_exists_max hh.differentiableOn hz fun w hw ↦ (hbound w hw).trans_eq heq.symm)
    rw [hev.deriv_eq, deriv_const])

private lemma sensePreserving_schwarz_omega {f h g : ℂ → ℂ}
    (hf : IsSensePreservingOn f (ball 0 1)) (hh : AnalyticOnNhd ℂ h (ball 0 1))
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hg'0 : deriv g 0 = 0) :
    (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖) ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ ‖z‖ * ‖deriv h z‖) := by
  have hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖ := fun z hz ↦ by
    have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
    have hdh := (hh z hz).differentiableAt; have hdg := (hg z hz).differentiableAt
    have hsp := hf z hz
    rwa [hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hdh hdg, planarWirtingerDerivBar_add_conj hdh hdg,
      norm_conj] at hsp
  have hne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0 := fun z hz h0 ↦ by
    have := hlt z hz; rw [h0, norm_zero] at this; linarith [norm_nonneg (deriv g z)]
  refine ⟨hlt, hne, fun z hz ↦ ?_⟩
  have hs := norm_le_norm_of_mapsTo_ball
    ((hg.differentiableOn.deriv isOpen_ball).div (hh.differentiableOn.deriv isOpen_ball) hne)
    (fun w hw ↦ mem_closedBall_zero_iff.mpr <| by
      rw [Pi.div_apply, norm_div, div_le_one (norm_pos_iff.mpr (hne w hw))]; exact (hlt w hw).le)
    (by simp [hg'0]) (mem_ball_zero_iff.mp hz)
  rwa [Pi.div_apply, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hne z hz))] at hs

private lemma classicalLandauRadius_eq_sub_sqrt {M : ℝ} (hM : 1 ≤ M) :
    classicalLandauRadius M = M - Real.sqrt (M ^ 2 - 1) := by
  have hsq := Real.sq_sqrt (by nlinarith : 0 ≤ M ^ 2 - 1)
  rw [classicalLandauRadius_def, div_eq_iff (by linarith [Real.sqrt_nonneg (M ^ 2 - 1)])]
  nlinarith

private lemma classicalLandauRadius_lt_one_of_one_lt {M : ℝ} (hM : 1 < M) :
    classicalLandauRadius M < 1 := by
  rw [classicalLandauRadius_def]; have := Real.sqrt_nonneg (M ^ 2 - 1)
  exact (div_lt_one (by linarith)).mpr (by linarith)

private lemma classicalLandauRadius_lt_of_sq {M r : ℝ} (hM : 1 ≤ M)
    (hsq : (M - r) ^ 2 < M ^ 2 - 1) : classicalLandauRadius M < r := by
  rw [classicalLandauRadius_eq_sub_sqrt hM]; linarith [Real.lt_sqrt_of_sq_lt hsq]

private lemma classicalLandauRadius_gt_of_sq {M r : ℝ} (hM : 1 ≤ M) (hr : r < M)
    (hsq : M ^ 2 - 1 < (M - r) ^ 2) : r < classicalLandauRadius M := by
  rw [classicalLandauRadius_eq_sub_sqrt hM]; linarith [(Real.sqrt_lt' (sub_pos.mpr hr)).mpr hsq]

end SharedHelpers

/-! ### Non-vacuity witness, literal refutation, and proof convexity counterexample -/

section Refutations

/-- Joint non-vacuity witness under all standing and local hypotheses (`g ≠ 0`). -/
theorem exists_sensePreserving_bounded_h_witness :
    ∃ (M : ℝ) (f h g : ℂ → ℂ),
      1 < M ∧ IsSensePreservingOn f (ball 0 1) ∧
        AnalyticOnNhd ℂ h (ball 0 1) ∧ AnalyticOnNhd ℂ g (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
        f 0 = 0 ∧ h 0 = 0 ∧ g 0 = 0 ∧
        planarWirtingerDeriv f 0 = 1 ∧ planarWirtingerDerivBar f 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) ∧ g ≠ 0 := by
  let g : ℂ → ℂ := fun z ↦ z ^ 2 / 4; let f : ℂ → ℂ := fun z ↦ z + conj (g z)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_an : AnalyticOnNhd ℂ g (ball 0 1) :=
    fun z hz ↦ ((analyticOnNhd_id z hz).pow 2).div_const
  have hg_d : ∀ z : ℂ, deriv g z = z / 2 := fun z ↦
    (((hasDerivAt_pow 2 z).div_const (4 : ℂ)).congr_deriv (by ring) : HasDerivAt g _ z).deriv
  refine ⟨2, f, id, g, by norm_num, (isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (analyticOnNhd_id z hz).differentiableAt)
      (fun z hz ↦ (hg_an z hz).differentiableAt)).mpr fun z hz ↦ ?_,
    analyticOnNhd_id, hg_an, fun _ _ ↦ rfl, by simp [f, g], rfl, by simp [g],
    by dsimp [f]; rw [planarWirtingerDeriv_add_conj (hasDerivAt_id' (0 : ℂ)).differentiableAt
      (hg_an 0 h0).differentiableAt, (hasDerivAt_id' (0 : ℂ)).deriv],
    by dsimp [f]; rw [planarWirtingerDerivBar_add_conj (hasDerivAt_id' (0 : ℂ)).differentiableAt
      (hg_an 0 h0).differentiableAt, hg_d 0, zero_div, map_zero],
    fun z hz ↦ (mem_ball_zero_iff.mp hz).le.trans (by norm_num),
    fun hg0 ↦ by have := congrFun hg0 2; norm_num [g] at this⟩
  rw [hg_d z, (hasDerivAt_id' z).deriv, norm_div, Complex.norm_ofNat, norm_one]
  linarith [mem_ball_zero_iff.mp hz]

/-- The classical Landau extremal `classicalLandauExtremal M` (`1 < M`) fails to be
sense-preserving on `Metric.ball 0 1` since its derivative vanishes at
`classicalLandauRadius M`. -/
theorem not_isSensePreservingOn_classicalLandauExtremal {M : ℝ} (hM : 1 < M) :
    ¬ IsSensePreservingOn (classicalLandauExtremal M) (ball 0 1) := by
  intro hsp; set r₀ : ℝ := classicalLandauRadius M
  have hr₀_lt := classicalLandauRadius_lt_one_of_one_lt hM
  have hr₀_mem : (r₀ : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa [r₀, mem_ball_zero_iff, abs_of_nonneg (classicalLandauRadius_pos hM.le).le] using hr₀_lt
  have hden : (M : ℂ) - (r₀ : ℂ) ≠ 0 := ofReal_sub M r₀ ▸ ofReal_ne_zero.mpr (by linarith)
  have hd_ext := ((hasDerivAt_id' (r₀ : ℂ)).const_mul (M : ℂ)).fun_mul
    ((((hasDerivAt_id' (r₀ : ℂ)).const_mul (M : ℂ)).const_sub 1).fun_div
      ((hasDerivAt_id' (r₀ : ℂ)).const_sub (M : ℂ)) hden)
  have hd0 : deriv (classicalLandauExtremal M) (r₀ : ℂ) = 0 := by
    rw [classicalLandauExtremal_def, hd_ext.deriv]; field_simp [hden]
    linear_combination (M : ℂ) ^ 2 *
      (by exact_mod_cast classicalLandauRadius_sq_sub_two_mul_add_one hM.le :
        (r₀ : ℂ) ^ 2 - 2 * (M : ℂ) * (r₀ : ℂ) + 1 = 0)
  have hlt := hsp (r₀ : ℂ) hr₀_mem
  rw [planarWirtingerDeriv_of_differentiableAt ((differentiableOn_classicalLandauExtremal
    hM).differentiableAt (isOpen_ball.mem_nhds hr₀_mem)), hd0, norm_zero] at hlt
  linarith [norm_nonneg (planarWirtingerDerivBar (classicalLandauExtremal M) (r₀ : ℂ))]

private noncomputable def convexCounterexampleH (z : ℂ) : ℂ :=
  (z - (9 / 10 : ℂ) * z ^ 2) / (1 - (89 / 100 : ℂ) * z)

private lemma convexCounterexampleH_den_ne {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - (89 / 100 : ℂ) * z ≠ 0 := fun h0 ↦ by
  have hnorm := congrArg norm (sub_eq_zero.mp h0)
  rw [norm_one, norm_mul, show ‖(89 / 100 : ℂ)‖ = (89 / 100 : ℝ) by norm_num] at hnorm
  linarith [mem_closedBall_zero_iff.mp hz]

private lemma hasDerivAt_convexCounterexampleH {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    HasDerivAt convexCounterexampleH
      (((801 : ℂ) * z ^ 2 - 1800 * z + 1000) / (1000 * (1 - (89 / 100 : ℂ) * z) ^ 2)) z := by
  have hden := convexCounterexampleH_den_ne hz
  refine (((hasDerivAt_id' z).fun_sub ((hasDerivAt_pow 2 z).const_mul (9 / 10 : ℂ))).fun_div
    (((hasDerivAt_id' z).const_mul (89 / 100 : ℂ)).const_sub 1) hden).congr_deriv ?_
  field_simp [hden]; ring

private lemma convexCounterexampleH_deriv_ne {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv convexCounterexampleH z ≠ 0 := by
  rw [(hasDerivAt_convexCounterexampleH (ball_subset_closedBall hz)).deriv, div_ne_zero_iff]
  refine ⟨fun hnum ↦ ?_, mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (convexCounterexampleH_den_ne (ball_subset_closedBall hz)))⟩
  let w : ℂ := 801 * z - 900
  have hw2 : w ^ 2 = (9000 : ℂ) := by dsimp [w]; linear_combination 801 * hnum
  have hre : w.re ^ 2 - w.im ^ 2 = 9000 := by simpa [sq, mul_re] using congrArg Complex.re hw2
  have him : w.re * w.im = 0 := by
    have := congrArg Complex.im hw2; norm_num [sq, mul_im] at this; linarith
  have hw_im : w.im = 0 :=
    (mul_eq_zero.mp him).elim (fun h ↦ by rw [h] at hre; nlinarith) id
  have hwi : w.im = 801 * z.im := by simp [w]
  have hz_re : z = (z.re : ℂ) := Complex.ext rfl (by rw [ofReal_im]; linarith)
  have hreal : 801 * z.re ^ 2 - 1800 * z.re + 1000 = 0 := by
    have hre0 := congrArg Complex.re hnum; rw [hz_re] at hre0; simpa [sq] using hre0
  have hz_lt : z.re < 1 :=
    (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))).2
  nlinarith [sq_nonneg (z.re - 1)]

/-- Refutation of the convexity assumption in the paper's proof: `h '' Metric.ball 0 ρ₀` fails
to be real-convex at `M = 190 / 189`. -/
theorem not_convex_image_ball_sensePreserving_bounded_h :
    ∃ (M : ℝ) (f h g : ℂ → ℂ),
      1 < M ∧ IsSensePreservingOn f (ball 0 1) ∧
        AnalyticOnNhd ℂ h (ball 0 1) ∧ AnalyticOnNhd ℂ g (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
        f 0 = 0 ∧ h 0 = 0 ∧ g 0 = 0 ∧
        planarWirtingerDeriv f 0 = 1 ∧ planarWirtingerDerivBar f 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) ∧
        ¬ Convex ℝ (h '' ball 0 (classicalLandauRadius M)) := by
  let M : ℝ := 190 / 189; let h : ℂ → ℂ := convexCounterexampleH; let g : ℂ → ℂ := 0
  have hM : 1 < M := by dsimp [M]; norm_num
  have hh_an : AnalyticOnNhd ℂ h (ball 0 1) := DifferentiableOn.analyticOnNhd (fun z hz ↦
    (hasDerivAt_convexCounterexampleH
      (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt) isOpen_ball
  have hh'0 : deriv h 0 = 1 := by
    rw [(hasDerivAt_convexCounterexampleH (mem_closedBall_self zero_le_one)).deriv]; norm_num
  have hsp : IsSensePreservingOn h (ball 0 1) := fun z hz ↦ by
    have hd := (hasDerivAt_convexCounterexampleH (ball_subset_closedBall hz)).differentiableAt
    rw [planarWirtingerDeriv_of_differentiableAt hd,
      planarWirtingerDerivBar_of_differentiableAt hd, norm_zero]
    exact norm_pos_iff.mpr (convexCounterexampleH_deriv_ne hz)
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M := fun z hz ↦ by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball ⟨hh_an.differentiableOn, by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact fun w hw ↦ (hasDerivAt_convexCounterexampleH hw).continuousAt.continuousWithinAt⟩
      (fun w hw ↦ ?_) (subset_closure hz)
    have hw_sph : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw)
    have hden_pos : 0 < ‖1 - (89 / 100 : ℂ) * w‖ := norm_pos_iff.mpr
      (convexCounterexampleH_den_ne (sphere_subset_closedBall (frontier_ball_subset_sphere hw)))
    have hid : M ^ 2 * Complex.normSq (1 - (89 / 100 : ℂ) * w) -
        Complex.normSq (w - (9 / 10 : ℂ) * w ^ 2) = (199 / 178605 : ℝ) * (1 + w.re) := by
      have hw_sq := (Complex.normSq_eq_norm_sq w).trans (by rw [hw_sph, one_pow])
      norm_num [Complex.normSq_apply, pow_two] at hw_sq ⊢; nlinarith [hw_sq]
    dsimp [h, convexCounterexampleH]; rw [norm_div, div_le_iff₀ hden_pos]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp ?_
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hid
    rw [mul_pow]; nlinarith [(abs_le.mp ((Complex.abs_re_le_norm w).trans_eq hw_sph)).1,
      show (0 : ℝ) < 199 / 178605 by norm_num]
  have hbound_lt := norm_lt_of_norm_le_of_deriv_zero_ne hh_an (hh'0.symm ▸ one_ne_zero) hbound
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨M, h, h, g, hM, hsp, hh_an, analyticOnNhd_const, fun _ _ ↦ by simp [g],
    by simp [h, convexCounterexampleH], by simp [h, convexCounterexampleH], rfl,
    by rw [planarWirtingerDeriv_of_differentiableAt (hh_an 0 h0_mem).differentiableAt, hh'0],
    planarWirtingerDerivBar_of_differentiableAt (hh_an 0 h0_mem).differentiableAt, hbound,
    fun hconv ↦ ?_⟩
  set ρ₀ : ℝ := classicalLandauRadius M
  have hsq_lo : (379 : ℝ) < (190 - 189 * (902 / 1000)) ^ 2 := by norm_num
  have hsq_hi : (190 - 189 * (903 / 1000)) ^ 2 < (379 : ℝ) := by norm_num
  have hρ₀_gt : (902 / 1000 : ℝ) < ρ₀ :=
    classicalLandauRadius_gt_of_sq hM.le (by dsimp [M]; norm_num) (by dsimp [M]; linarith)
  have hρ₀_lt : ρ₀ < 903 / 1000 := classicalLandauRadius_lt_of_sq hM.le (by dsimp [M]; linarith)
  let z₁ : ℂ := (89 / 100 : ℂ) + (13 / 100 : ℂ) * I
  have hz₁_mem : z₁ ∈ ball (0 : ℂ) ρ₀ := mem_ball_zero_iff.mpr
    (((sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 902 / 1000)).mp (by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num [z₁])).trans hρ₀_gt)
  have h_conj : ∀ z : ℂ, h (conj z) = conj (h z) := fun z ↦ by
    simp only [h, convexCounterexampleH, map_div₀, map_sub, map_mul, map_pow, map_one, map_ofNat]
  have hmid_eq : (1 / 2 : ℝ) • h z₁ + (1 / 2 : ℝ) • h (conj z₁) = ((h z₁).re : ℂ) := by
    rw [h_conj z₁, Complex.real_smul, Complex.real_smul, ← mul_add, Complex.add_conj]
    push_cast; ring
  obtain ⟨w, hw_mem, hw_eq⟩ := hmid_eq ▸ hconv ⟨z₁, hz₁_mem, rfl⟩
    ⟨conj z₁, by rwa [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff], rfl⟩
    (by norm_num) (by norm_num) (by norm_num)
  have hwc : conj w = w := injOn_ball_classicalLandauRadius hh_an.differentiableOn
    (by simp [h, convexCounterexampleH]) hh'0 hbound_lt
    (by rwa [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff]) hw_mem
    (by rw [h_conj w, hw_eq, conj_ofReal])
  have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by
    have := congrArg Complex.im hwc; simp only [conj_im] at this; rw [ofReal_im]; linarith)
  let t : ℝ := w.re; let b : ℝ := 903 / 1000
  have ht_lt : t < b := (abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt
    (mem_ball_zero_iff.mp hw_mem))).2.trans hρ₀_lt
  have hfrac_lt : (t - (9 / 10 : ℝ) * t ^ 2) / (1 - (89 / 100 : ℝ) * t) <
      (b - (9 / 10 : ℝ) * b ^ 2) / (1 - (89 / 100 : ℝ) * b) := by
    rw [div_lt_div_iff₀ (by dsimp [b] at ht_lt; linarith) (by dsimp [b]; norm_num)]
    have hpos2 : 0 < 1 - (9 / 10 : ℝ) * b - ((9 / 10 : ℝ) - (801 / 1000 : ℝ) * b) * t := by
      dsimp [b] at ht_lt ⊢; linarith
    nlinarith [mul_pos (sub_pos.mpr ht_lt) hpos2]
  have hz₁_val : (b - (9 / 10 : ℝ) * b ^ 2) / (1 - (89 / 100 : ℝ) * b) < (h z₁).re := by
    norm_num [h, convexCounterexampleH, z₁, b, Complex.div_re, Complex.normSq_apply, sq]
  have hre_eq : (h (t : ℂ)).re = (h z₁).re := by rw [← hw_real, hw_eq, ofReal_re]
  rw [show h (t : ℂ) = (((t - (9 / 10 : ℝ) * t ^ 2) / (1 - (89 / 100 : ℝ) * t) : ℝ) : ℂ) by
    simp only [h, convexCounterexampleH]; push_cast; rfl, ofReal_re] at hre_eq
  linarith

end Refutations

/-! ### Partial repair I: Univalence on the preimage ball for all `M > 1` -/

section PreimageBallRepair

/-- For all `M > 1`, `f = h + conj g` is univalent on
`Ω = Metric.ball 0 ρ₀ ∩ h ⁻¹' Metric.ball 0 R₀`, covers `Metric.ball 0 ((1 - ρ₀) * R₀)`, and
has a schlicht disk of radius `(1 - ρ₀) * R₀`. -/
theorem sensePreserving_bounded_h_injOn_preimage_ball {M : ℝ} (hM : 1 < M) {f h g : ℂ → ℂ}
    (hf : IsSensePreservingOn f (ball 0 1)) (hf0 : f 0 = 0)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hg0 : g 0 = 0) (hh'0 : deriv h 0 = 1) (hg'0 : deriv g 0 = 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    let ρ₀ := classicalLandauRadius M
    let R₀ := classicalLandauSchlichtRadius M
    let Ω := ball (0 : ℂ) ρ₀ ∩ h ⁻¹' ball 0 R₀
    Set.InjOn f Ω ∧ ball (0 : ℂ) ((1 - ρ₀) * R₀) ⊆ f '' Ω ∧
      IsSchlichtDisk f 0 ((1 - ρ₀) * R₀) := by
  intro ρ₀ R₀ Ω
  have hh0 : h 0 = 0 := by simpa [hf0, hg0] using (hfg 0 (mem_ball_self one_pos)).symm
  have hbound_lt := norm_lt_of_norm_le_of_deriv_zero_ne hh (hh'0.symm ▸ one_ne_zero) hbound
  have hρ₀_pos := classicalLandauRadius_pos hM.le
  have hρ₀_lt := classicalLandauRadius_lt_one_of_one_lt hM
  have hR₀_pos := classicalLandauSchlichtRadius_pos hM.le
  have hh_inj := injOn_ball_classicalLandauRadius hh.differentiableOn hh0 hh'0 hbound_lt
  have hh_cov := ball_classicalLandauSchlichtRadius_subset_image hh.differentiableOn hh0 hh'0
    hbound_lt
  obtain ⟨_, hh_ne, hω_le⟩ := sensePreserving_schwarz_omega hf hh hg hfg hg'0
  let h_inv : ℂ → ℂ := Function.invFunOn h (ball 0 ρ₀)
  have him (w : ℂ) (hw : w ∈ ball (0 : ℂ) R₀) : h_inv w ∈ ball (0 : ℂ) ρ₀ :=
    Function.invFunOn_mem (hh_cov hw)
  have hie (w : ℂ) (hw : w ∈ ball (0 : ℂ) R₀) : h (h_inv w) = w :=
    Function.invFunOn_eq (hh_cov hw)
  have hil (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ₀) : h_inv (h z) = z := hh_inj.leftInvOn_invFunOn hz
  have hid (w : ℂ) (hw : w ∈ ball (0 : ℂ) R₀) : HasDerivAt h_inv (deriv h (h_inv w))⁻¹ w := by
    simpa only [hie w hw] using TauCeti.hasDerivAt_invFunOn
      (hh.differentiableOn.mono (ball_subset_ball hρ₀_lt.le)) isOpen_ball hh_inj (him w hw)
  let ψ : ℂ → ℂ := fun w ↦ g (h_inv w); let F : ℂ → ℂ := fun w ↦ f (h_inv w)
  have hψd (w : ℂ) (hw : w ∈ ball (0 : ℂ) R₀) :
      HasDerivAt ψ (deriv g (h_inv w) / deriv h (h_inv w)) w :=
    ((hg _ (ball_subset_ball hρ₀_lt.le (him w hw))).differentiableAt.hasDerivAt.scomp w
      (hid w hw)).congr_deriv (by rw [smul_eq_mul, div_eq_mul_inv, mul_comm])
  have hψ_lip : ∀ w₁ ∈ ball (0 : ℂ) R₀, ∀ w₂ ∈ ball (0 : ℂ) R₀,
      ‖ψ w₁ - ψ w₂‖ ≤ ρ₀ * ‖w₁ - w₂‖ := fun w₁ hw₁ w₂ hw₂ ↦
    (convex_ball (0 : ℂ) R₀).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ (hψd w hw).differentiableAt) (fun w hw ↦ by
        have hzρ := him w hw; have hz1 := ball_subset_ball hρ₀_lt.le hzρ
        rw [(hψd w hw).deriv, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hh_ne _ hz1))]
        exact (hω_le _ hz1).trans
          (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hzρ).le (norm_nonneg _))) hw₂ hw₁
  have hF_eq (w : ℂ) (hw : w ∈ ball (0 : ℂ) R₀) : F w = w + conj (ψ w) := by
    dsimp [F, ψ]; rw [hfg _ (ball_subset_ball hρ₀_lt.le (him w hw)), hie w hw]
  have hF_lb : ∀ w₁ ∈ ball (0 : ℂ) R₀, ∀ w₂ ∈ ball (0 : ℂ) R₀,
      (1 - ρ₀) * ‖w₁ - w₂‖ ≤ ‖F w₁ - F w₂‖ := fun w₁ hw₁ w₂ hw₂ ↦ by
    rw [hF_eq w₁ hw₁, hF_eq w₂ hw₂, show (w₁ + conj (ψ w₁)) - (w₂ + conj (ψ w₂)) =
      (w₁ - w₂) + conj (ψ w₁ - ψ w₂) by rw [map_sub]; ring]
    have htri := norm_sub_norm_le (w₁ - w₂) (-conj (ψ w₁ - ψ w₂))
    rw [sub_neg_eq_add, norm_neg, norm_conj] at htri; linarith [hψ_lip w₁ hw₁ w₂ hw₂]
  have hF_inj : Set.InjOn F (ball 0 R₀) := fun w₁ hw₁ w₂ hw₂ heq ↦ sub_eq_zero.mp
    (norm_eq_zero.mp (by
      have := hF_lb w₁ hw₁ w₂ hw₂; rw [heq, sub_self, norm_zero] at this
      nlinarith [sub_pos.mpr hρ₀_lt, norm_nonneg (w₁ - w₂)]))
  have hf_inj : Set.InjOn f Ω := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    rw [← hil z₁ hz₁.1, ← hil z₂ hz₂.1,
      hF_inj hz₁.2 hz₂.2 (by dsimp [F]; rw [hil z₁ hz₁.1, hil z₂ hz₂.1, heq])]
  have hf_cov : ball (0 : ℂ) ((1 - ρ₀) * R₀) ⊆ f '' Ω := fun u hu ↦ by
    have h1ρ : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀_lt; let r : ℝ := (‖u‖ / (1 - ρ₀) + R₀) / 2
    have hu_lt : ‖u‖ / (1 - ρ₀) < R₀ := (div_lt_iff₀' h1ρ).mpr (mem_ball_zero_iff.mp hu)
    have hr_lt : r < R₀ := by dsimp [r]; linarith
    have hF0 : F 0 = 0 := by
      rw [show F 0 = f (h_inv (h 0)) by dsimp [F]; rw [hh0],
        hil 0 (mem_ball_self hρ₀_pos), hf0]
    obtain ⟨w, hw_r, hw_u⟩ := ball_subset_image_ball_of_continuousOn_of_injOn
      (by dsimp [r]; positivity)
      ((continuousOn_id.add (Complex.continuous_conj.comp_continuousOn fun w hw ↦
        (hψd w hw).differentiableAt.continuousAt.continuousWithinAt)).congr
        hF_eq |>.mono (closedBall_subset_ball hr_lt))
      (hF_inj.mono (ball_subset_ball hr_lt.le))
      (fun w hw ↦ by
        have hwr : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
        simpa [hwr, hF0] using
          hF_lb w (mem_ball_zero_iff.mpr (hwr ▸ hr_lt)) 0 (mem_ball_self hR₀_pos))
      (show u ∈ ball (F 0) ((1 - ρ₀) * r) by
        rw [hF0, mem_ball_zero_iff, ← div_lt_iff₀' h1ρ]; dsimp [r]; linarith)
    have hw_R₀ := ball_subset_ball hr_lt.le hw_r
    exact ⟨h_inv w, ⟨him w hw_R₀, by rwa [mem_preimage, hie w hw_R₀]⟩, hw_u⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := exists_open_connected_preimage_ball_of_continuousOn_of_injOn
    ((hh.continuousOn.mono (ball_subset_ball hρ₀_lt.le)).isOpen_inter_preimage isOpen_ball
      isOpen_ball)
    (((hh.continuousOn.add (Complex.continuous_conj.comp_continuousOn hg.continuousOn)).mono
      (inter_subset_left.trans (ball_subset_ball hρ₀_lt.le))).congr fun z hz ↦
        hfg z (ball_subset_ball hρ₀_lt.le hz.1))
    hf_inj (mul_pos (sub_pos.mpr hρ₀_lt) hR₀_pos) hf_cov
  exact ⟨hf_inj, hf_cov, mul_pos (sub_pos.mpr hρ₀_lt) hR₀_pos, _,
    h1.trans (inter_subset_left.trans (ball_subset_ball hρ₀_lt.le)), h2, h3, h4, h5⟩

/-- For all `M > 1`, `f = h + conj g` is univalent on the full disk
`Metric.ball 0 (classicalLandauRadius M ^ 2)` (a subset of
`Metric.ball 0 ρ₀ ∩ h ⁻¹' Metric.ball 0 R₀` by Schwarz's lemma). -/
theorem sensePreserving_bounded_h_injOn_sq_radius {M : ℝ} (hM : 1 < M) {f h g : ℂ → ℂ}
    (hf : IsSensePreservingOn f (ball 0 1)) (hf0 : f 0 = 0)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hg0 : g 0 = 0) (hh'0 : deriv h 0 = 1) (hg'0 : deriv g 0 = 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    Set.InjOn f (ball 0 (classicalLandauRadius M ^ 2)) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hh0 : h 0 = 0 := by simpa [hf0, hg0] using (hfg 0 (mem_ball_self one_pos)).symm
  have hρ₀_pos := classicalLandauRadius_pos hM.le
  have hρ₀_lt := classicalLandauRadius_lt_one_of_one_lt hM
  refine (sensePreserving_bounded_h_injOn_preimage_ball hM hf hf0 hh hg hfg hg0 hh'0 hg'0
    hbound).1.mono fun z hz ↦ ?_
  have hz_sq : ‖z‖ < classicalLandauRadius M ^ 2 := mem_ball_zero_iff.mp hz
  have hz_ρ₀ : ‖z‖ < classicalLandauRadius M := hz_sq.trans (by nlinarith)
  have hs := norm_le_norm_of_mapsTo_ball (hh.differentiableOn.div_const (M : ℂ))
    (fun w hw ↦ mem_closedBall_zero_iff.mpr <| by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM0.le, div_le_one hM0]
      exact hbound w hw)
    (by simp [hh0]) (hz_ρ₀.trans hρ₀_lt)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM0.le, div_le_iff₀ hM0] at hs
  refine ⟨mem_ball_zero_iff.mpr hz_ρ₀, ?_⟩
  rw [mem_preimage, mem_ball_zero_iff, classicalLandauSchlichtRadius_def]
  nlinarith

end PreimageBallRepair

/-! ### Partial repair II: Full-ball univalence for `M ≥ 8 / 5` -/

section EightFifthsRepair

private lemma norm_deriv_lt_of_norm_lt_three_fifths {M : ℝ} (hM : 1 < M) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hh0 : h 0 = 0) (hh'0 : deriv h 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    ∀ z ∈ ball (0 : ℂ) (3 / 5), ‖deriv h z‖ < (289 / 240) * M := fun z hz ↦ by
  have hz_lt := mem_ball_zero_iff.mp hz; have hM0 : 0 < M := zero_lt_one.trans hM
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
  let φ : ℂ → ℂ := fun w ↦ dslope (fun u ↦ h u / (M : ℂ)) 0 w
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      (hh.differentiableOn.div_const (M : ℂ))
  have hφ_le : ∀ w ∈ ball (0 : ℂ) 1, ‖φ w‖ ≤ 1 := fun w hw ↦ by
    simpa only [φ, div_one] using norm_dslope_le_div_of_mapsTo_ball
      (hh.differentiableOn.div_const (M : ℂ)) (fun u hu ↦ by
        rw [hh0, zero_div, mem_closedBall_zero_iff, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hM0.le, div_le_one hM0]; exact hbound u hu) hw
  have hφ_lt : ∀ w ∈ ball (0 : ℂ) 1, ‖φ w‖ < 1 := fun w hw ↦ lt_of_le_of_ne (hφ_le w hw)
    fun heq ↦ by
      have hn0 : ‖φ 0‖ = 1 := by
        rw [eq_const_of_exists_max hφ_diff hw (fun u hu ↦ (hφ_le u hu).trans_eq heq.symm)
          (mem_ball_self one_pos)]; simpa using heq
      have hφ0 : φ 0 = (1 / M : ℂ) := by
        dsimp [φ]; rw [dslope_same,
          ((hh 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt.div_const _).deriv,
          hh'0, one_div]
      rw [hφ0, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM0.le] at hn0
      linarith [inv_eq_one.mp hn0]
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ_diff
    (fun w hw ↦ mem_ball_zero_iff.mpr (hφ_lt w hw)) hz1
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1φ2 : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [hφ_lt z hz1, norm_nonneg (φ z)]
  have hdφ : ‖deriv φ z‖ ≤ (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
    rw [div_le_div_iff₀ h1φ2 h1z2, one_mul] at hsp; rwa [le_div_iff₀ h1z2]
  have hev : h =ᶠ[𝓝 z] fun w ↦ (M : ℂ) * w * φ w :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz1) fun w _ ↦ by
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [hh0]
      · dsimp [φ]; rw [dslope_of_ne _ hw0, slope_def_field, hh0, zero_div, sub_zero, sub_zero]
        field_simp [ofReal_ne_zero.mpr hM0.ne', hw0]
  have hdh : HasDerivAt (fun w ↦ (M : ℂ) * w * φ w) ((M : ℂ) * (φ z + z * deriv φ z)) z :=
    (((hasDerivAt_id z).const_mul (M : ℂ)).mul (hφ_diff.differentiableAt
      (isOpen_ball.mem_nhds hz1)).hasDerivAt).congr_deriv (by simp only [id_eq]; ring)
  rw [hev.deriv_eq, hdh.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM0.le]
  have hmul : ‖z‖ * ‖deriv φ z‖ < (15 / 16 : ℝ) * (1 - ‖φ z‖ ^ 2) :=
    ((mul_le_mul_of_nonneg_left hdφ (norm_nonneg z)).trans_eq (by ring)).trans_lt
      (mul_lt_mul_of_pos_right (show ‖z‖ / (1 - ‖z‖ ^ 2) < 15 / 16 by
        rw [div_lt_iff₀ h1z2]; nlinarith [norm_nonneg z]) h1φ2)
  exact (mul_lt_mul_of_pos_left ((norm_add_le (φ z) (z * deriv φ z)).trans_eq (by rw [norm_mul])
    |>.trans_lt (by nlinarith [sq_nonneg (‖φ z‖ - 8 / 15)])) hM0).trans_eq (mul_comm _ _)

private lemma exists_log_deriv_prim_M {M : ℝ} (hM : 1 < M) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hh'0 : deriv h 0 = 1)
    (hh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0)
    (hh_bound : ∀ z ∈ ball (0 : ℂ) (3 / 5), ‖deriv h z‖ < (289 / 240) * M) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧ L 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) 1, deriv h (((3 / 5 : ℝ) : ℂ) * w) = Complex.exp (L w)) ∧
      (∀ w ∈ ball (0 : ℂ) 1, (L w).re < Real.log ((289 / 240) * M)) := by
  let s : ℂ := ((3 / 5 : ℝ) : ℂ); let H : ℂ → ℂ := fun w ↦ deriv h (s * w)
  have hs_map : ∀ w ∈ ball (0 : ℂ) 1, s * w ∈ ball (0 : ℂ) (3 / 5) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)]; linarith [mem_ball_zero_iff.mp hw]
  have hs1 (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : s * w ∈ ball (0 : ℂ) 1 :=
    ball_subset_ball (by norm_num) (hs_map w hw)
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) :=
    (hh.differentiableOn.deriv isOpen_ball).comp (differentiableOn_id.const_mul s) hs1
  have hH_ne : ∀ w ∈ ball (0 : ℂ) 1, H w ≠ 0 := fun w hw ↦ hh_ne _ (hs1 w hw)
  obtain ⟨L, hL0, hL_deriv⟩ :=
    ((hH_diff.deriv isOpen_ball).div hH_diff hH_ne).isExactOn_ball.with_val_at 0 0
  have hL_diff : DifferentiableOn ℂ L (ball 0 1) :=
    fun w hw ↦ (hL_deriv w hw).differentiableAt.differentiableWithinAt
  have hH_exp : ∀ w ∈ ball (0 : ℂ) 1, H w = Complex.exp (L w) := fun w hw ↦ by
    have hq : H w * Complex.exp (-L w) = 1 :=
      (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        (hH_diff.fun_mul hL_diff.neg.cexp)
        (fun u hu ↦ by
          have hm := (hH_diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.fun_mul
            (hL_deriv u hu).neg.cexp
          rw [hm.deriv, Pi.div_apply, Pi.zero_apply]; field_simp [hH_ne u hu]; ring)
        hw (mem_ball_self one_pos)).trans (by simp [H, hh'0, hL0])
    simpa [mul_assoc, Complex.exp_neg, Complex.exp_ne_zero] using
      congrArg (· * Complex.exp (L w)) hq
  refine ⟨L, hL_diff, hL0, hH_exp, fun w hw ↦ Real.exp_lt_exp.mp ?_⟩
  rw [← Complex.norm_exp, ← hH_exp w hw, Real.exp_log (by linarith)]
  exact hh_bound _ (hs_map w hw)

private lemma abs_im_cayley_diff_le {u : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ‖u‖ ≤ r) : |(1 - (1 + u) / (1 - u)).im| ≤ 2 * r / (1 - r ^ 2) := by
  have hden_ne : 1 - u ≠ 0 := (isUnit_one_sub_of_norm_lt_one (hu.trans_lt hr1)).ne_zero
  have hns_pos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr hden_ne
  have heq : 1 - (1 + u) / (1 - u) =
      -(2 * u) * starRingEnd ℂ (1 - u) / ((Complex.normSq (1 - u) : ℝ) : ℂ) := by
    rw [show 1 - (1 + u) / (1 - u) = -(2 * u) / (1 - u) by field_simp [hden_ne]; ring,
      div_eq_div_iff hden_ne (ofReal_ne_zero.mpr hns_pos.ne'), ← mul_conj (1 - u)]; ring
  set x := u.re; set y := u.im; set t := ‖u‖
  have ht_sq : t ^ 2 = x ^ 2 + y ^ 2 := by
    dsimp [t, x, y]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hns : Complex.normSq (1 - u) = 1 + t ^ 2 - 2 * x := by
    rw [Complex.normSq_apply]; dsimp [x] at ht_sq ⊢; simp only [zero_sub]; linarith
  have hns_pos' : 0 < 1 + t ^ 2 - 2 * x := hns ▸ hns_pos
  have him_eq : (1 - (1 + u) / (1 - u)).im = -(2 * y) / (1 + t ^ 2 - 2 * x) := by
    rw [heq, div_ofReal_im, hns]; congr 1; simp [y, mul_im, mul_re, conj_re, conj_im]; ring
  have hsq_le : ((1 - t ^ 2) * |y|) ^ 2 ≤ (t * (1 + t ^ 2 - 2 * x)) ^ 2 := by
    rw [mul_pow, sq_abs]; nlinarith [sq_nonneg ((1 + t ^ 2) * x - 2 * t ^ 2), ht_sq]
  have ht1 : 0 < 1 - t ^ 2 := by nlinarith [hu.trans_lt hr1, norm_nonneg u]
  have hlin := (abs_le_of_sq_le_sq' hsq_le (mul_nonneg (norm_nonneg u) hns_pos'.le)).2
  rw [him_eq, abs_div, abs_neg, abs_mul, abs_of_pos two_pos, abs_of_pos hns_pos']
  have hstep1 : 2 * |y| / (1 + t ^ 2 - 2 * x) ≤ 2 * t / (1 - t ^ 2) :=
    (div_le_div_iff₀ hns_pos' ht1).mpr (by nlinarith)
  exact hstep1.trans (div_le_div₀ (by positivity) (by linarith)
    (by nlinarith [norm_nonneg u]) (by nlinarith [norm_nonneg u]))

private lemma abs_im_log_prim_le {L : ℂ → ℂ} {C r : ℝ} (hC : 0 < C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hL_diff : DifferentiableOn ℂ L (ball 0 1)) (hL0 : L 0 = 0)
    (hL_re : ∀ w ∈ ball (0 : ℂ) 1, (L w).re < C) {w : ℂ} (hw : ‖w‖ ≤ r) :
    |(L w).im| ≤ 2 * C * r / (1 - r ^ 2) := by
  let F : ℂ → ℂ := fun z ↦ 1 - L z / (C : ℂ)
  have hF_norm : IsNormalizedCaratheodory F := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    refine ⟨⟨(differentiableOn_const 1).sub (hL_diff.div_const (C : ℂ)), fun z hz ↦ ?_⟩,
      by simp [F, hL0]⟩
    simp only [F, sub_re, one_re, div_ofReal_re, sub_nonneg, div_le_one hC]; exact (hL_re z hz).le
  obtain ⟨_, _, hω_norm, hF_eq⟩ := hF_norm.cayleySchwarzMap_spec
  have hw1 : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw.trans_lt hr1)
  have him1 : |(1 - F w).im| ≤ 2 * r / (1 - r ^ 2) := by
    rw [hF_eq w hw1]; exact abs_im_cayley_diff_le hr0 hr1 ((hω_norm w hw1).trans hw)
  rw [sub_im, one_im, zero_sub, show (F w).im = -((L w).im / C) by simp [F, div_ofReal_im],
    neg_neg, abs_div, abs_of_pos hC, div_le_iff₀ hC] at him1
  linarith [show 2 * r / (1 - r ^ 2) * C = 2 * C * r / (1 - r ^ 2) by ring]

private lemma hasDerivAt_pow_div (n : ℕ) (c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * s ^ n / c) s := by
  simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (n + 1) s).div_const c

private lemma Ici_mono_of_deriv {φ : ℝ → ℝ} (φ' : ℝ → ℝ) (hd : ∀ s : ℝ, HasDerivAt φ (φ' s) s)
    (hp : ∀ s > 0, 0 ≤ φ' s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : φ a ≤ φ b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hd s).hasDerivWithinAt)
    (fun s hs ↦ by rw [interior_Ici] at hs; exact hp s hs) (mem_Ici.mpr ha)
    (mem_Ici.mpr (ha.trans hab)) hab

private lemma Ici_nonneg_of_deriv {φ : ℝ → ℝ} (φ' : ℝ → ℝ) (hd : ∀ s : ℝ, HasDerivAt φ (φ' s) s)
    (hp : ∀ s > 0, 0 ≤ φ' s) (h0 : φ 0 = 0) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ φ b :=
  h0 ▸ Ici_mono_of_deriv φ' hd hp le_rfl hb

private lemma taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hcos4 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := fun t ht ↦
    sub_nonneg.mp (Ici_nonneg_of_deriv (fun s ↦ -s + s ^ 3 / 6 + Real.sin s) (fun s ↦
      (((((hasDerivAt_const s 1).sub (hasDerivAt_pow_div 1 2 s)).add
        (hasDerivAt_pow_div 3 24 s)).sub (Real.hasDerivAt_cos s)).congr_deriv
        (by norm_num; ring))) (fun s hs ↦ by linarith [Real.sin_ge_sub_cube hs.le])
      (by norm_num) ht)
  have hsin5 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := fun t ht ↦
    sub_nonneg.mp (Ici_nonneg_of_deriv (fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
      (fun s ↦ (((((hasDerivAt_id s).sub (hasDerivAt_pow_div 2 6 s)).add
        (hasDerivAt_pow_div 4 120 s)).sub (Real.hasDerivAt_sin s)).congr_deriv
        (by norm_num; ring))) (fun s hs ↦ by linarith [hcos4 s hs.le]) (by norm_num) ht)
  exact sub_nonneg.mp (Ici_nonneg_of_deriv (fun s ↦ -Real.sin s + (s - s ^ 3 / 6 + s ^ 5 / 120))
    (fun s ↦ (((Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s 1).sub
      (hasDerivAt_pow_div 1 2 s)).add (hasDerivAt_pow_div 3 24 s)).sub
      (hasDerivAt_pow_div 5 720 s))).congr_deriv (by norm_num; ring)))
    (fun s hs ↦ by linarith [hsin5 s hs.le]) (by norm_num) hx)

private lemma taylor6_antitone_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 ≤ 1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720 := by
  linarith [Ici_mono_of_deriv (φ := fun t ↦ -(1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t ↦ t * ((1 - t ^ 2 / 12) ^ 2 + t ^ 4 / 720))
    (fun t ↦ (((((hasDerivAt_const t 1).sub (hasDerivAt_pow_div 1 2 t)).add
      (hasDerivAt_pow_div 3 24 t)).sub (hasDerivAt_pow_div 5 720 t)).neg.congr_deriv
      (by norm_num; ring))) (fun t ht ↦ by positivity) ha hab]

private lemma log_le_rat5 {y : ℝ} (hy : 1 ≤ y) :
    let u := (y - 1) / (y + 1)
    Real.log y ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) := by
  intro u; have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  let F : ℝ → ℝ := fun s ↦
    2 * (s + s ^ 3 / 3 + s ^ 5 / (5 * (1 - u ^ 2))) - Real.log ((1 + s) / (1 - s))
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) u,
      HasDerivAt F (2 * s ^ 4 * (u ^ 2 - s ^ 2) / ((1 - s ^ 2) * (1 - u ^ 2))) s := fun s hs ↦ by
    have hs1 : s < 1 := hs.2.trans hu1; have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1]
    have h1ms : 0 < 1 - s := sub_pos.mpr hs1; have h1ps : 0 < 1 + s := by linarith [hs.1]
    have hlog_eq : (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t))) =ᶠ[𝓝 s]
        fun t ↦ Real.log (1 + t) - Real.log (1 - t) := by
      filter_upwards [Ioo_mem_nhds (by linarith [hs.1] : -1 < s) hs1] with t ht
      exact Real.log_div (by linarith [ht.1]) (by linarith [ht.2])
    refine (((((hasDerivAt_id s).add (hasDerivAt_pow_div 2 3 s)).add
      (hasDerivAt_pow_div 4 (5 * (1 - u ^ 2)) s)).const_mul 2).sub
      (((((hasDerivAt_id s).const_add 1).log h1ps.ne').sub
        (((hasDerivAt_id s).const_sub 1).log h1ms.ne')).congr_of_eventuallyEq
        hlog_eq)).congr_deriv ?_
    norm_num; field_simp [h1ps.ne', h1ms.ne', h1s2.ne', h1u2.ne']; ring
  have hcont : ContinuousOn F (Icc 0 u) := ContinuousOn.sub (by fun_prop) (ContinuousOn.log
    ((continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ by linarith [hs.2.trans_lt hu1])
    fun s hs ↦ (div_pos (by linarith [hs.1]) (sub_pos.mpr (hs.2.trans_lt hu1))).ne')
  have h0 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u) hcont
    (fun s hs ↦ by rw [interior_Icc] at hs; exact (hderiv s hs).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs; have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1.le, hs.2.trans hu1]
      exact div_nonneg (mul_nonneg (by positivity) (by nlinarith [hs.1.le, hs.2.le]))
        (mul_nonneg h1s2.le h1u2.le)) ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hy_eq : (1 + u) / (1 - u) = y := by
    dsimp [u]; field_simp [show y + 1 ≠ 0 by linarith]; ring
  simp [F, hy_eq] at h0; linarith

private lemma classicalLandauRadius_antitone {M₁ M₂ : ℝ} (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂) :
    classicalLandauRadius M₂ ≤ classicalLandauRadius M₁ := by
  rw [classicalLandauRadius_def, classicalLandauRadius_def]
  exact one_div_le_one_div_of_le (by linarith [Real.sqrt_nonneg (M₁ ^ 2 - 1)])
    (by linarith [Real.sqrt_le_sqrt (by nlinarith : M₁ ^ 2 - 1 ≤ M₂ ^ 2 - 1)])

private lemma mul_classicalLandauRadius_antitone {M₁ M₂ : ℝ} (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂) :
    M₂ * classicalLandauRadius M₂ ≤ M₁ * classicalLandauRadius M₁ := by
  have hM₁0 : 0 ≤ M₁ := zero_le_one.trans hM₁; have hM₂0 : 0 ≤ M₂ := hM₁0.trans hM
  rw [classicalLandauRadius_def, classicalLandauRadius_def, mul_one_div, mul_one_div,
    div_le_div_iff₀ (by linarith [Real.sqrt_nonneg (M₂ ^ 2 - 1)])
      (by linarith [Real.sqrt_nonneg (M₁ ^ 2 - 1)])]
  have hsq : (M₂ * Real.sqrt (M₁ ^ 2 - 1)) ^ 2 ≤ (M₁ * Real.sqrt (M₂ ^ 2 - 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]; nlinarith
  linarith [(sq_le_sq₀ (by positivity) (by positivity)).mp hsq]

private lemma interval_cos_bound {M : ℝ} (M_lo M_hi r_ub θ_ub : ℝ)
    (hM_lo : M_lo ≤ M) (hM_hi : M ≤ M_hi) (h1 : 1 < M_lo := by norm_num)
    (hr35 : r_ub ≤ 3 / 5 := by norm_num) (hr_sq : (M_lo - r_ub) ^ 2 < M_lo ^ 2 - 1 := by norm_num)
    (hrw_lt : (5 / 3 : ℝ) * r_ub < 1 := by norm_num)
    (hθ : let u := ((289 / 240 : ℝ) * M_hi - 1) / ((289 / 240 : ℝ) * M_hi + 1)
      let log_ub := 2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2)))
      2 * log_ub * ((5 / 3 : ℝ) * r_ub) / (1 - ((5 / 3 : ℝ) * r_ub) ^ 2) ≤ θ_ub := by norm_num)
    (hcos : r_ub ≤ 1 - θ_ub ^ 2 / 2 + θ_ub ^ 4 / 24 - θ_ub ^ 6 / 720 := by norm_num) :
    classicalLandauRadius M < 3 / 5 ∧
      ∀ θ : ℝ, |θ| ≤ 2 * Real.log ((289 / 240) * M) * ((5 / 3) * classicalLandauRadius M) /
          (1 - ((5 / 3) * classicalLandauRadius M) ^ 2) →
        classicalLandauRadius M < Real.cos θ := by
  have hρ_ub := (classicalLandauRadius_antitone h1.le hM_lo).trans_lt
    (classicalLandauRadius_lt_of_sq h1.le hr_sq)
  refine ⟨hρ_ub.trans_le hr35, fun θ hθ_le ↦ ?_⟩
  have hρ_pos := classicalLandauRadius_pos (h1.le.trans hM_lo)
  set rw : ℝ := (5 / 3 : ℝ) * classicalLandauRadius M
  let u := ((289 / 240 : ℝ) * M_hi - 1) / ((289 / 240 : ℝ) * M_hi + 1)
  let log_ub := 2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2)))
  have hlog_le : Real.log ((289 / 240 : ℝ) * M) ≤ log_ub :=
    (Real.log_le_log (by linarith) (by linarith)).trans (log_le_rat5 (by linarith))
  have hC_pos : 0 ≤ Real.log ((289 / 240 : ℝ) * M) := Real.log_nonneg (by linarith)
  have hfrac_le : rw / (1 - rw ^ 2) ≤ ((5 / 3 : ℝ) * r_ub) / (1 - ((5 / 3 : ℝ) * r_ub) ^ 2) :=
    div_le_div₀ (mul_nonneg (by norm_num) (hρ_pos.le.trans hρ_ub.le)) (by dsimp [rw]; linarith)
      (by nlinarith) (by dsimp [rw]; nlinarith)
  have hmul : 2 * Real.log ((289 / 240 : ℝ) * M) * (rw / (1 - rw ^ 2)) ≤
      2 * log_ub * (((5 / 3 : ℝ) * r_ub) / (1 - ((5 / 3 : ℝ) * r_ub) ^ 2)) :=
    mul_le_mul (by linarith) hfrac_le
      (div_nonneg (by dsimp [rw]; positivity) (by dsimp [rw]; nlinarith)) (by linarith)
  have hθ_ub : |θ| ≤ θ_ub :=
    hθ_le.trans (by rw [mul_div_assoc]; exact hmul.trans (by rwa [← mul_div_assoc]))
  exact ((hρ_ub.trans_le hcos).trans_le (taylor6_antitone_nonneg (abs_nonneg θ)
    hθ_ub) |>.trans_le (taylor6_le_cos (abs_nonneg θ))).trans_eq (Real.cos_abs θ)

private lemma cos_bound_ge_eight_fifths {M : ℝ} (hM : 8 / 5 ≤ M) :
    classicalLandauRadius M < 3 / 5 ∧
      ∀ θ : ℝ, |θ| ≤ 2 * Real.log ((289 / 240) * M) * ((5 / 3) * classicalLandauRadius M) /
          (1 - ((5 / 3) * classicalLandauRadius M) ^ 2) →
        classicalLandauRadius M < Real.cos θ := by
  rcases le_or_gt M 1.63 with h1 | h1
  · exact interval_cos_bound 1.6 1.63 0.3511 1.201 (by linarith) h1
  rcases le_or_gt M 1.67 with h2 | h2; · exact interval_cos_bound 1.63 1.67 0.3428 1.186 h1.le h2
  rcases le_or_gt M 1.73 with h3 | h3; · exact interval_cos_bound 1.67 1.73 0.3326 1.175 h2.le h3
  rcases le_or_gt M 1.82 with h4 | h4; · exact interval_cos_bound 1.73 1.82 0.3183 1.159 h3.le h4
  rcases le_or_gt M 1.98 with h5 | h5; · exact interval_cos_bound 1.82 1.98 0.2994 1.156 h4.le h5
  rcases le_or_gt M 2.3 with h6 | h6; · exact interval_cos_bound 1.98 2.3 0.2711 1.158 h5.le h6
  have h23 : classicalLandauRadius 2.3 < 0.2288 :=
    classicalLandauRadius_lt_of_sq (M := 2.3) (r := 0.2288) (by norm_num) (by norm_num)
  have hρ_ub := (classicalLandauRadius_antitone (by norm_num) h6.le).trans_lt h23
  refine ⟨hρ_ub.trans (by norm_num), fun θ hθ_le ↦ ?_⟩
  have hM_pos : 0 < M := by linarith
  have hρ_pos := classicalLandauRadius_pos (by linarith : (1 : ℝ) ≤ M)
  have hmul_ub := (mul_classicalLandauRadius_antitone (by norm_num) h6.le).trans
    (by linarith : 2.3 * classicalLandauRadius 2.3 ≤ 2.3 * 0.2288)
  have hlog_ub : Real.log ((289 / 240) * M) / M ≤ (289 / 240 : ℝ) / 2.7182818283 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (289 / 240 : ℝ) * M / Real.exp 1)
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h1
    have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (289 / 240 : ℝ) * M)
      (by norm_num) Real.exp_one_gt_d9.le
    rw [div_le_iff₀ hM_pos]
    linarith [show (289 / 240 : ℝ) * M / 2.7182818283 =
      (289 / 240 : ℝ) / 2.7182818283 * M by ring]
  set rw : ℝ := (5 / 3 : ℝ) * classicalLandauRadius M
  have hθ_ub : |θ| ≤ 0.91 := by
    have htop : 2 * Real.log ((289 / 240) * M) * rw ≤
        2 * ((289 / 240 : ℝ) / 2.7182818283) * ((5 / 3 : ℝ) * (2.3 * 0.2288)) := by
      rw [show 2 * Real.log ((289 / 240) * M) * rw = 2 * (Real.log ((289 / 240) * M) / M) *
        ((5 / 3 : ℝ) * (M * classicalLandauRadius M)) by dsimp [rw]; field_simp [hM_pos.ne']]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    exact hθ_le.trans ((div_le_div₀ (by positivity) htop (by norm_num) (by
      dsimp [rw]; nlinarith : 1 - ((5 / 3 : ℝ) * 0.2288) ^ 2 ≤ 1 - rw ^ 2)).trans (by norm_num))
  exact ((hρ_ub.trans_le (by norm_num : (0.2288 : ℝ) ≤
    1 - (0.91 : ℝ) ^ 2 / 2 + (0.91 : ℝ) ^ 4 / 24 - (0.91 : ℝ) ^ 6 / 720)).trans_le
    (taylor6_antitone_nonneg (abs_nonneg θ) hθ_ub) |>.trans_le
    (taylor6_le_cos (abs_nonneg θ))).trans_eq (Real.cos_abs θ)

private lemma sensePreserving_bounded_h_injOn_of_cos_bound {M r : ℝ} (hM : 1 < M)
    (hr0 : 0 ≤ r) (hr35 : r < 3 / 5)
    (hcos_gt : ∀ θ : ℝ, |θ| ≤ 2 * Real.log ((289 / 240) * M) * ((5 / 3) * r) /
        (1 - ((5 / 3) * r) ^ 2) → r < Real.cos θ)
    {f h g : ℂ → ℂ} (hf : IsSensePreservingOn f (ball 0 1)) (hf0 : f 0 = 0)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hg0 : g 0 = 0) (hh'0 : deriv h 0 = 1) (hg'0 : deriv g 0 = 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    Set.InjOn f (ball 0 r) := by
  have hh0 : h 0 = 0 := by simpa [hf0, hg0] using (hfg 0 (mem_ball_self one_pos)).symm
  obtain ⟨_, hh_ne, hω_le⟩ := sensePreserving_schwarz_omega hf hh hg hfg hg'0
  obtain ⟨L, hL_diff, hL0, hH_exp, hL_re⟩ := exists_log_deriv_prim_M hM hh hh'0 hh_ne
    (norm_deriv_lt_of_norm_lt_three_fifths hM hh hh0 hh'0 hbound)
  have hr1 : r < 1 := hr35.trans (by norm_num)
  set C : ℝ := Real.log ((289 / 240) * M); have hC_pos : 0 < C := Real.log_pos (by linarith)
  set rw : ℝ := (5 / 3 : ℝ) * r; have hrw_1 : rw < 1 := by dsimp [rw]; linarith
  have hrot_inj : ∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h z + μ * g z) (ball 0 r) := fun μ hμ ↦ by
    refine (convex_ball (0 : ℂ) r).injOn_of_re_mul_deriv_pos 1 fun z hz ↦ ?_
    rw [one_mul]; have hz_r := mem_ball_zero_iff.mp hz; have hz_1 := ball_subset_ball hr1.le hz
    let w : ℂ := ((5 / 3 : ℝ) : ℂ) * z
    have hw_norm : ‖w‖ ≤ rw := by
      simpa [w, rw, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 3)] using
        mul_le_mul_of_nonneg_left hz_r.le (by norm_num : (0 : ℝ) ≤ 5 / 3)
    have hcos_pos := hcos_gt (L w).im (abs_im_log_prim_le hC_pos
      (mul_nonneg (by norm_num) hr0) hrw_1 hL_diff hL0 hL_re hw_norm)
    have hdh_exp : deriv h z = Complex.exp (L w) := by
      rw [← hH_exp w (mem_ball_zero_iff.mpr (hw_norm.trans_lt hrw_1))]
      congr 1; simp only [w, ← mul_assoc, ← Complex.ofReal_mul]; norm_num
    let v : ℂ := Complex.exp (L w); let u : ℂ := μ * (deriv g z / deriv h z)
    have hdf_eq : deriv (fun x ↦ h x + μ * g x) z = v + v * u := by
      rw [(((hh z hz_1).differentiableAt.hasDerivAt).fun_add
        (((hg z hz_1).differentiableAt.hasDerivAt).const_mul μ)).deriv]
      dsimp [v, u]; rw [← hdh_exp]; field_simp [hh_ne z hz_1]
    have hu_lt : ‖u‖ < r := by
      have hpos := norm_pos_iff.mpr (hh_ne z hz_1)
      dsimp [u]; rw [norm_mul, hμ, one_mul, norm_div, div_lt_iff₀ hpos]
      exact (hω_le z hz_1).trans_lt (mul_lt_mul_of_pos_right hz_r hpos)
    rw [hdf_eq, map_add]; change 0 < v.re + (v * u).re
    linarith [Complex.exp_re (L w) ▸ mul_lt_mul_of_pos_left hcos_pos (Real.exp_pos (L w).re),
      (show ‖v * u‖ < Real.exp (L w).re * r by
        rw [norm_mul, Complex.norm_exp]; exact mul_lt_mul_of_pos_left hu_lt (Real.exp_pos _)),
      (abs_le.mp (Complex.abs_re_le_norm (v * u))).1]
  intro z₁ hz₁ z₂ hz₂ heq
  rw [hfg z₁ (ball_subset_ball hr1.le hz₁), hfg z₂ (ball_subset_ball hr1.le hz₂)] at heq
  by_cases hg_eq : g z₁ = g z₂
  · exact hrot_inj 1 norm_one hz₁ hz₂ (by
      dsimp only; rw [one_mul, one_mul, hg_eq]; linear_combination heq - congrArg conj hg_eq)
  · let d : ℂ := g z₁ - g z₂; have hd_ne : d ≠ 0 := sub_ne_zero.mpr hg_eq
    refine hrot_inj (conj d / d) (by
      rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hd_ne)]) hz₁ hz₂ (sub_eq_zero.mp ?_)
    dsimp [d]; field_simp [hd_ne]; rw [map_sub]; linear_combination (g z₁ - g z₂) * heq

/-- For all `M ≥ 8 / 5`, `f = h + conj g` is univalent on the full classical Landau disk
`Metric.ball 0 (classicalLandauRadius M)`. -/
theorem sensePreserving_bounded_h_injOn_ge_eight_fifths {M : ℝ} (hM : 8 / 5 ≤ M)
    {f h g : ℂ → ℂ} (hf : IsSensePreservingOn f (ball 0 1)) (hf0 : f 0 = 0)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hg0 : g 0 = 0) (hh'0 : deriv h 0 = 1) (hg'0 : deriv g 0 = 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) :
    Set.InjOn f (ball 0 (classicalLandauRadius M)) := by
  have hM1 : 1 < M := by linarith
  obtain ⟨hρ₀_35, hcos_gt⟩ := cos_bound_ge_eight_fifths hM
  exact sensePreserving_bounded_h_injOn_of_cos_bound hM1
    (classicalLandauRadius_pos hM1.le).le hρ₀_35 hcos_gt hf hf0 hh hg hfg hg0 hh'0 hg'0 hbound

/-- At `M = 2`, `classicalLandauRadius 2 = 2 - √3 < 3 / 10`. -/
theorem classicalLandauRadius_two_lt_three_tenths : classicalLandauRadius 2 < 3 / 10 :=
  classicalLandauRadius_lt_of_sq (M := 2) (r := 3 / 10) (by norm_num) (by norm_num)

/-- At `M = 2`, every sense-preserving harmonic mapping `f = h + conj g` satisfying the
hypotheses of Theorem 5 is univalent on the strictly larger disk `Metric.ball 0 (3 / 10)`,
where `classicalLandauRadius 2 = 2 - √3 < 3 / 10`. -/
theorem sensePreserving_bounded_h_injOn_three_tenths_at_two {f h g : ℂ → ℂ}
    (hf : IsSensePreservingOn f (ball 0 1)) (hf0 : f 0 = 0)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hg0 : g 0 = 0) (hh'0 : deriv h 0 = 1) (hg'0 : deriv g 0 = 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 2) :
    Set.InjOn f (ball 0 (3 / 10)) := by
  have hcos_gt : ∀ θ : ℝ,
      |θ| ≤ 2 * Real.log ((289 / 240) * 2) * ((5 / 3) * (3 / 10)) /
          (1 - ((5 / 3) * (3 / 10)) ^ 2) → (3 / 10 : ℝ) < Real.cos θ := fun θ hθ ↦ by
    have hlog := log_le_rat5 (y := (289 / 240 : ℝ) * 2) (by norm_num)
    have hθ_ub : |θ| ≤ 1.18 := by
      have hnum : 2 * Real.log ((289 / 240 : ℝ) * 2) * ((5 / 3 : ℝ) * (3 / 10)) /
          (1 - ((5 / 3 : ℝ) * (3 / 10)) ^ 2) ≤ 1.18 := by
        dsimp only at hlog; norm_num at hlog ⊢; linarith
      exact hθ.trans hnum
    exact (((by norm_num : (3 / 10 : ℝ) <
      1 - (1.18 : ℝ) ^ 2 / 2 + (1.18 : ℝ) ^ 4 / 24 - (1.18 : ℝ) ^ 6 / 720).trans_le
      (taylor6_antitone_nonneg (abs_nonneg θ) hθ_ub)).trans_le
      (taylor6_le_cos (abs_nonneg θ))).trans_eq (Real.cos_abs θ)
  exact sensePreserving_bounded_h_injOn_of_cos_bound (by norm_num) (by norm_num) (by norm_num)
    hcos_gt hf hf0 hh hg hfg hg0 hh'0 hg'0 hbound

/-- For every `M ≥ 8 / 5`, there exists a radius `r > classicalLandauRadius M` on which every
sense-preserving harmonic mapping `f = h + conj g` satisfying all standing and local
hypotheses of Theorem 5 is univalent. -/
theorem sensePreserving_bounded_h_injOn_exists_gt_of_ge_eight_fifths {M : ℝ} (hM : 8 / 5 ≤ M) :
    ∃ r : ℝ, classicalLandauRadius M < r ∧
      ∀ f h g : ℂ → ℂ,
        IsSensePreservingOn f (ball 0 1) →
        AnalyticOnNhd ℂ h (ball 0 1) → AnalyticOnNhd ℂ g (ball 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) →
        f 0 = 0 → h 0 = 0 → g 0 = 0 →
        planarWirtingerDeriv f 0 = 1 → planarWirtingerDerivBar f 0 = 0 →
        (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) →
        Set.InjOn f (ball 0 r) := by
  have hM1 : 1 < M := by linarith
  set ρ₀ : ℝ := classicalLandauRadius M
  have hρ₀_pos : 0 < ρ₀ := classicalLandauRadius_pos hM1.le
  obtain ⟨hρ₀_35, hcos_gt⟩ := cos_bound_ge_eight_fifths hM
  set C : ℝ := Real.log ((289 / 240) * M)
  have hC_pos : 0 < C := Real.log_pos (by linarith)
  let Θ : ℝ → ℝ := fun r ↦ 2 * C * ((5 / 3) * r) / (1 - ((5 / 3) * r) ^ 2)
  have hden0 : 0 < 1 - ((5 / 3 : ℝ) * ρ₀) ^ 2 := by nlinarith
  have hΘ0_nn : 0 ≤ Θ ρ₀ := div_nonneg (by positivity) hden0.le
  have hcos0 : ρ₀ < Real.cos (Θ ρ₀) := hcos_gt (Θ ρ₀) (by rw [abs_of_nonneg hΘ0_nn])
  have hΘ0_lt : Θ ρ₀ < Real.pi / 2 := lt_of_not_ge fun hle ↦ by
    have hlt := hcos_gt (Real.pi / 2) (by rwa [abs_of_nonneg (by positivity)])
    rw [Real.cos_pi_div_two] at hlt
    linarith
  have hΘ_cont : ContinuousAt Θ ρ₀ :=
    (continuousAt_const.mul (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).pow 2)) hden0.ne'
  have hev1 : ∀ᶠ r in 𝓝 ρ₀, r < 3 / 5 := Iio_mem_nhds hρ₀_35
  have hev2 : ∀ᶠ r in 𝓝 ρ₀, Θ r < Real.pi / 2 := hΘ_cont.eventually (Iio_mem_nhds hΘ0_lt)
  have hev3 : ∀ᶠ r in 𝓝 ρ₀, r < Real.cos (Θ r) :=
    (((Real.continuous_cos.continuousAt.comp hΘ_cont).sub continuousAt_id).eventually
      (Ioi_mem_nhds (sub_pos.mpr hcos0))).mono fun r hr ↦ sub_pos.mp hr
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev1.and (hev2.and hev3))
  set r : ℝ := ρ₀ + δ / 2
  have hr_gt : ρ₀ < r := by dsimp [r]; linarith
  have hr_dist : dist r ρ₀ < δ := by
    rw [Real.dist_eq, show r - ρ₀ = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
    linarith
  obtain ⟨hr35, hΘr_lt, hcosr⟩ := hδ hr_dist
  refine ⟨r, hr_gt, fun f h g hf hh hg hfg hf0 _ hg0 hwf hwfb hbound ↦ ?_⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hevf : f =ᶠ[𝓝 (0 : ℂ)] fun w ↦ h w + conj (g w) :=
    eventually_of_mem (isOpen_ball.mem_nhds h0) hfg
  have hdh0 := (hh 0 h0).differentiableAt
  have hdg0 := (hg 0 h0).differentiableAt
  have hh'0 : deriv h 0 = 1 := by
    rwa [hevf.planarWirtingerDeriv, planarWirtingerDeriv_add_conj hdh0 hdg0] at hwf
  have hg'0 : deriv g 0 = 0 := by
    rw [hevf.planarWirtingerDerivBar, planarWirtingerDerivBar_add_conj hdh0 hdg0] at hwfb
    rw [← conj_conj (deriv g 0), hwfb, map_zero]
  refine sensePreserving_bounded_h_injOn_of_cos_bound hM1 (hρ₀_pos.trans hr_gt).le hr35
    (fun θ hθ ↦ ?_) hf hf0 hh hg hfg hg0 hh'0 hg'0 hbound
  exact (hcosr.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
    (by linarith [Real.pi_pos]) hθ)).trans_eq (Real.cos_abs θ)

/-- Direct, extremal-free refutation of the sharpness claim of Theorem 5 (`HLP-th11`) for
every `M ≥ 8 / 5` under all standing and local hypotheses (including `h 0 = 0` and `g 0 = 0`):
`classicalLandauRadius M` is not even sharp as a supremum over strictly sense-preserving
harmonic mappings with `‖h z‖ ≤ M`. -/
theorem not_sharp_classicalLandauRadius_of_ge_eight_fifths {M : ℝ} (hM : 8 / 5 ≤ M) :
    ¬ ∀ r : ℝ, classicalLandauRadius M < r →
      ∃ f h g : ℂ → ℂ,
        IsSensePreservingOn f (ball 0 1) ∧
        AnalyticOnNhd ℂ h (ball 0 1) ∧ AnalyticOnNhd ℂ g (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
        f 0 = 0 ∧ h 0 = 0 ∧ g 0 = 0 ∧
        planarWirtingerDeriv f 0 = 1 ∧ planarWirtingerDerivBar f 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) ∧
        ¬ Set.InjOn f (ball 0 r) := by
  intro H
  obtain ⟨r, hr, hinj⟩ := sensePreserving_bounded_h_injOn_exists_gt_of_ge_eight_fifths hM
  obtain ⟨f, h, g, hf, hh, hg, hfg, hf0, hh0, hg0, hwf, hwfb, hbound, hnot⟩ := H r hr
  exact hnot (hinj f h g hf hh hg hfg hf0 hh0 hg0 hwf hwfb hbound)

/-- Direct, extremal-free refutation of the universal sharpness assertion of Theorem 5
(`HLP-th11`, `main.tex:625-627`) under all standing and local hypotheses. -/
theorem not_sharp_classicalLandauRadius_sensePreserving_bounded_h :
    ¬ ∀ M : ℝ, 1 < M →
      ∀ r : ℝ, classicalLandauRadius M < r →
        ∃ f h g : ℂ → ℂ,
          IsSensePreservingOn f (ball 0 1) ∧
          AnalyticOnNhd ℂ h (ball 0 1) ∧ AnalyticOnNhd ℂ g (ball 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
          f 0 = 0 ∧ h 0 = 0 ∧ g 0 = 0 ∧
          planarWirtingerDeriv f 0 = 1 ∧ planarWirtingerDerivBar f 0 = 0 ∧
          (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ M) ∧
          ¬ Set.InjOn f (ball 0 r) :=
  fun H ↦ not_sharp_classicalLandauRadius_of_ge_eight_fifths (by norm_num : (8 / 5 : ℝ) ≤ 2)
    (H 2 (by norm_num))

end EightFifthsRepair

end Papers.arxiv_2404_07666
