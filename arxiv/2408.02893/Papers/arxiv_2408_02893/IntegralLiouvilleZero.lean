/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "A priori
   estimates and Liouville-type theorems for the semilinear parabolic equations involving the
   nonlinear gradient source", arXiv:2408.02893, https://arxiv.org/abs/2408.02893, DOI:
   https://doi.org/10.1007/s00526-024-02907-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2408_02893.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2408_02893.IntegralBernstein
import Papers.arxiv_2408_02893.IntegralBernsteinIdentities
import Papers.arxiv_2408_02893.IntegralVtBounds

/-!
# Section 3 `M = 0` Integral Liouville Theorem (`arXiv:2408.02893v1`)

This module proves the `M = 0` (Fujita/Gidas--Spruck sub-Bidaut-Véron) companion `them_int_q_zero`
to `them_int_q_eq`, showing that for `0 < N` and `1 < p < p_B`, any nonnegative classical solution
of `u_t - Δ u = u^p` on `ℝ^N × ℝ` vanishes identically.

This `M = 0` endpoint is used in Section 4 (`UniversalEstimates.lean`) when the critical gradient
couplings `M_k ∈ (0, ε₀)` of a blow-up sequence converge to `M_* = 0` in the limit.

## Main declarations

* `Papers.arxiv_2408_02893.int_bound_unit_zero`: unit-cylinder `L^{2p}` estimate for `M = 0`.
* `Papers.arxiv_2408_02893.them_int_q_zero`: every nonnegative classical solution of
  `u_t - Δ u = u^p` on `ℝ^N × ℝ` for `1 < p < p_B` vanishes identically.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Pointwise

namespace Papers.arxiv_2408_02893

section ZeroCouplingBound

private lemma rpow_sub_rpow_le_zero {p M_u a θ : ℝ} (hp : 1 < p) (ha0 : 0 ≤ a) (haM : a ≤ M_u)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |a ^ p - (a + θ) ^ p| ≤ p * (max M_u 0 + 1) ^ (p - 1) * θ := by
  let M1 : ℝ := max M_u 0 + 1
  have hM1 : 0 < M1 := by positivity
  have h_le := convex_Icc (0 : ℝ) M1 |>.norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inr hp.le)).differentiableAt)
    (fun s hs ↦ by
      rw [(Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inr hp.le)).deriv, Real.norm_eq_abs,
        abs_mul, abs_of_pos (zero_lt_one.trans hp),
        abs_of_nonneg (Real.rpow_nonneg hs.1 _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hs.2 (sub_pos.mpr hp).le)
        (zero_lt_one.trans hp).le)
    (show a ∈ Set.Icc 0 M1 from ⟨ha0, haM.trans ((le_max_left M_u 0).trans (by linarith))⟩)
    (show a + θ ∈ Set.Icc 0 M1 from ⟨by linarith, by linarith [le_max_left M_u 0]⟩)
  rw [norm_sub_rev, Real.norm_eq_abs, Real.norm_eq_abs,
    show a + θ - a = θ by ring, abs_of_nonneg hθ0] at h_le
  exact h_le

private lemma iz_ev_zero_t {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    φ x =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
  Filter.eventually_of_mem ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    ((isClosed_tsupport (Function.uncurry φ)).isOpen_compl.mem_nhds h))
    fun s hs ↦ φ_eq_zero_of_notMem x s hs

private lemma iz_ev_zero_x {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    (fun y ↦ φ y t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
  Filter.eventually_of_mem ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    ((isClosed_tsupport (Function.uncurry φ)).isOpen_compl.mem_nhds h))
    fun y hy ↦ φ_eq_zero_of_notMem y t hy

private lemma iz_deriv_φ_zero {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : deriv (φ x) t = 0 := by
  simpa using (iz_ev_zero_t x t h).deriv_eq

private lemma iz_gradient_φ_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    gradient (fun y ↦ φ y t) x = 0 := by
  simp [gradient, (iz_ev_zero_x x t h).fderiv_eq]

private lemma iz_mul_rpow_nn {E : Type*} [TopologicalSpace E] {Ω : Set E} {I₀ : Set ℝ}
    {φ g : E → ℝ → ℝ} (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I₀)
    (hφ0 : ∀ x t, 0 ≤ φ x t) (hg : ∀ x ∈ Ω, ∀ t ∈ I₀, 0 ≤ g x t)
    {r c : ℝ} (hc : 0 ≤ c) (x : E) (t : ℝ) :
    0 ≤ φ x t * g x t ^ r * c := by
  by_cases hmem : (x, t) ∈ tsupport (Function.uncurry φ)
  · exact mul_nonneg (mul_nonneg (hφ0 x t)
      (Real.rpow_nonneg (hg x (hφ_supp hmem).1 t (hφ_supp hmem).2) r)) hc
  · rw [φ_eq_zero_of_notMem x t hmem, zero_mul, zero_mul]

private lemma iz_bT5_pt_ineq {p q C_φ ε_out Cgc_out Cvtg_out Cgv_out φxt φg vxt g vt : ℝ}
    (hC_φ : 0 ≤ C_φ) (hφ0 : 0 ≤ φxt) (hφg0 : 0 ≤ φg) (hv : 0 < vxt) (hg : 0 ≤ g)
    (hφg : φg ≤ C_φ * φxt ^ ((3 * p + 1) / (4 * p)))
    (hgc : ∀ {φ v g cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ (-1 : ℝ) * g ^ 3 ≤
        ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε_out * (φ * v ^ (2 * p)) +
          Cgc_out * cR ^ (4 * p / (p - 1)))
    (hvtg : ∀ {φ v g vt cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * |vt| * g ≤
        ε_out * (φ * vt ^ 2) + ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) +
          ε_out * (φ * v ^ (2 * p)) + Cvtg_out * cR ^ (4 * p / (p - 1)))
    (hgv : ∀ {φ v g cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ p * g ≤
        ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε_out * (φ * v ^ (2 * p)) +
          Cgv_out * cR ^ (4 * p / (p - 1))) :
    φg * (vxt ^ (-1 : ℝ) * g ^ 3 + |vt - vxt ^ p - 0 * g ^ q| * g + vxt ^ p * g) ≤
      (ε_out * (φxt * vt ^ 2) +
        4 * ε_out * (φxt * vxt ^ (-2 : ℝ) * g ^ 4) + 4 * ε_out * (φxt * vxt ^ (2 * p))) +
        (Cgc_out + Cvtg_out + 2 * Cgv_out) * C_φ ^ (4 * p / (p - 1)) := by
  have hv_nn : 0 ≤ vxt := hv.le
  have hD : |vt - vxt ^ p - 0 * g ^ q| ≤ |vt| + vxt ^ p := by
    rw [zero_mul, sub_zero]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Real.rpow_nonneg hv_nn p)])
  have hsum : vxt ^ (-1 : ℝ) * g ^ 3 + |vt - vxt ^ p - 0 * g ^ q| * g + vxt ^ p * g ≤
      vxt ^ (-1 : ℝ) * g ^ 3 + |vt| * g + 2 * (vxt ^ p * g) := by
    linarith [mul_le_mul_of_nonneg_right hD hg]
  have hrhs_nn : 0 ≤ vxt ^ (-1 : ℝ) * g ^ 3 + |vt| * g + 2 * (vxt ^ p * g) := by positivity
  have hmul1 : φg * (vxt ^ (-1 : ℝ) * g ^ 3 + |vt - vxt ^ p - 0 * g ^ q| * g + vxt ^ p * g) ≤
      C_φ * φxt ^ ((3 * p + 1) / (4 * p)) *
        (vxt ^ (-1 : ℝ) * g ^ 3 + |vt| * g + 2 * (vxt ^ p * g)) :=
    (mul_le_mul_of_nonneg_left hsum hφg0).trans
      (mul_le_mul_of_nonneg_right hφg hrhs_nn)
  have heq : C_φ * φxt ^ ((3 * p + 1) / (4 * p)) *
      (vxt ^ (-1 : ℝ) * g ^ 3 + |vt| * g + 2 * (vxt ^ p * g)) =
      C_φ * φxt ^ ((3 * p + 1) / (4 * p)) * vxt ^ (-1 : ℝ) * g ^ 3 +
        C_φ * φxt ^ ((3 * p + 1) / (4 * p)) * |vt| * g +
        2 * (C_φ * φxt ^ ((3 * p + 1) / (4 * p)) * vxt ^ p * g) := by ring
  have h1 := hgc hφ0 hv hg hC_φ
  have h2 := hvtg (vt := vt) hφ0 hv hg hC_φ
  have h3 := hgv hφ0 hv hg hC_φ
  linarith [hmul1, heq, h1, h2, h3]

/-- Unit-cylinder `L^{2p}` bound for `M = 0`, `0 < N`, and `1 < p < p_B`. -/
theorem int_bound_unit_zero {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p)
    (hpB : BidautVeronLt N p) :
    ∃ C > 0, ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
      IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) 0 (Metric.ball 0 1)
        (Set.Ioo (-1) 1) u →
      ∫ t in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), u x t ^ (2 * p) ≤ C := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let q : ℝ := 2 * p / (p + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨k, _, _, hα_pos, hδ_pos, hβ_neg⟩ := exists_k_integral_signs hN hp hpB
  let α : ℝ := -((N : ℝ) - 1) / (N : ℝ) * k ^ 2 - k
  let δ : ℝ := -(k / p) * (((N : ℝ) + 2) / (N : ℝ)) - ((N : ℝ) - 1) / (N : ℝ)
  let β : ℝ := ((N : ℝ) + 2) / (N : ℝ) * k
  obtain ⟨C_est, hC_est, hest⟩ := est_u2p_repaired hN k
  let αbar : ℝ := ((3 * p + 1) / (4 * p) + 1) / 2
  have hα_lt1 : (3 * p + 1) / (4 * p) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hα_lo : (3 * p + 1) / (4 * p) < αbar := by dsimp [αbar]; linarith
  have hα_hi : αbar < 1 := by dsimp [αbar]; linarith
  have hα0 : 0 < αbar := lt_trans (by positivity) hα_lo
  have hp12 : (p + 1) / (2 * p) ≤ αbar := by
    have h1 : (p + 1) / (2 * p) ≤ (3 * p + 1) / (4 * p) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact h1.trans hα_lo.le
  obtain ⟨C_φ, hC_φ, hcut⟩ := exists_parabolic_bernstein_cutoff hN hα0 hα_hi
  have hm_min : 0 < min (α / 8) (δ / 4) := lt_min (by positivity) (by positivity)
  let ε_out : ℝ := min (α / 8) (δ / 4) / (C_est * 16)
  have hε_out : 0 < ε_out := by positivity
  obtain ⟨Cd_out, hCd_out, hpt_dt_out⟩ := pt_dt_phi_vp1 hp hε_out
  obtain ⟨Cs_out, hCs_out, hpt_sq_out⟩ := pt_sq_term hp hε_out
  obtain ⟨Cgc_out, hCgc_out, hpt_gc_out⟩ := pt_grad_cube hp hε_out
  obtain ⟨Cgv_out, hCgv_out, hpt_gv_out⟩ := pt_grad_vp hp hε_out
  obtain ⟨Cvtg_out, hCvtg_out, hpt_vtg_out⟩ := pt_vt_grad hp hε_out hε_out
  obtain ⟨Cf1_out, Cf2_out, hCf1_out, hCf2_out, hpt_fθ_out⟩ := pt_grad_fθ hp hε_out
  let K_vt : ℝ := C_est * (1 / (2 * ε_out) + 1 + 2 * ε_out)
  have hK_vt : 0 < K_vt := by positivity
  let ε_vt : ℝ := min (1 / 8) (min (α / 8) (δ / 4) / (K_vt * (2 * (1 / (p + 1) + 4))))
  have hε_vt : 0 < ε_vt := by positivity
  obtain ⟨_, C_R_vt, C_f_vt, _, hC_R_vt, _, hvt⟩ :=
    bound_vt_integral (N := N) hp hC_φ hε_vt
  let C_R_out : ℝ := C_est * (Cd_out * C_φ ^ (2 * p / (p - 1)) +
    Cs_out * C_φ ^ (2 * p / (p - 1)) + Cgc_out * C_φ ^ (4 * p / (p - 1)) +
    Cvtg_out * C_φ ^ (4 * p / (p - 1)) + 2 * Cgv_out * C_φ ^ (4 * p / (p - 1)) +
    Cf2_out * C_φ ^ (4 * p / (p - 1))) + K_vt * C_R_vt
  let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
  let I₀ : Set ℝ := Set.Ioo (-1) 1
  have hΩ_lt : volume Ω < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hI₀_lt : volume I₀ < ⊤ := (Metric.isBounded_Ioo _ _).measure_lt_top
  let Vol : ℝ := (volume I₀).toReal * (volume Ω).toReal
  have hVol_nn : 0 ≤ Vol := by positivity
  let C_final : ℝ := (4 / δ) * (Vol * C_R_out) + 1
  refine ⟨C_final, by positivity, fun {u} hu ↦ ?_⟩
  obtain ⟨φ, hφ_cd, hφ_cpt, hφ_supp, hφ_rng, hφ_one, hφ_zero, hφ_grad0, hφ_Δ0, hφ_dt0⟩ :=
    hcut one_pos
  simp only [one_pow, inv_one, mul_one, Real.one_rpow] at hφ_supp hφ_one hφ_grad0 hφ_Δ0 hφ_dt0
  have hφ_grad : ∀ x t, ‖gradient (fun y ↦ φ y t) x‖ ≤ C_φ * φ x t ^ ((3 * p + 1) / (4 * p)) :=
    fun x t ↦ (hφ_grad0 x t).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_le_one (hφ_rng x t).1 (hφ_rng x t).2 (by positivity) hα_lo.le)
      hC_φ.le)
  have hφ_Δ : ∀ x t, |Δ (fun y ↦ φ y t) x| ≤ C_φ * φ x t ^ ((p + 1) / (2 * p)) :=
    fun x t ↦ (hφ_Δ0 x t).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_le_one (hφ_rng x t).1 (hφ_rng x t).2 (by positivity) hp12)
      hC_φ.le)
  have hφ_dt : ∀ x t, |deriv (φ x) t| ≤ C_φ * φ x t ^ ((p + 1) / (2 * p)) :=
    fun x t ↦ (hφ_dt0 x t).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_le_one (hφ_rng x t).1 (hφ_rng x t).2 (by positivity) hp12)
      hC_φ.le)
  rcases isClassicalSemilinearGradientSolOn_iff.mp hu with ⟨hu_c21, hu_nn, _⟩
  have hu_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2) (Ω ×ˢ I₀) :=
    (isClassicalC21On_def.mp hu_c21).2.2.2.2.1
  have hK_bdd : ∃ M_u : ℝ, ∀ z ∈ tsupport (Function.uncurry φ), u z.1 z.2 ≤ M_u := by
    by_cases hne : (tsupport (Function.uncurry φ)).Nonempty
    · obtain ⟨z₀, _, hz₀⟩ := hφ_cpt.isCompact.exists_isMaxOn hne (hu_cont.mono hφ_supp)
      exact ⟨u z₀.1 z₀.2, fun z hz ↦ hz₀ hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun z hz ↦ by simp [hne] at hz⟩
  obtain ⟨M_u, hM_u⟩ := hK_bdd
  let K_F : ℝ := C_est * (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out + 1 + 2 / ε_out) +
    K_vt * C_f_vt
  let C_mvt : ℝ := (p * (max M_u 0 + 1) ^ (p - 1)) ^ 2
  let Φ : ℝ := ∫ t in I₀, ∫ x in Ω, φ x t
  have hΦ_nn : 0 ≤ Φ := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ (hφ_rng _ _).1
  have hK_F_nn : 0 ≤ K_F := by positivity
  have h_lhs_le : ∀ {θ : ℝ}, 0 < θ →
      (∫ t in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), u x t ^ (2 * p)) ≤
        ∫ t in I₀, ∫ x in Ω, φ x t * (u x t + θ) ^ (2 * p) := by
    intro θ hθ
    let Ω₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)
    let I₁ := Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
    have hΩ₁_sub : Ω₁ ⊆ Ω := Metric.ball_subset_ball (by norm_num)
    have hI₁_sub : I₁ ⊆ I₀ := Set.Ioo_subset_Ioo (by norm_num) (by norm_num)
    have hu2p_c : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2 ^ (2 * p))
        (Ω ×ˢ I₀) := hu_cont.rpow_const fun _ _ ↦ Or.inr (by positivity)
    have huθ_c : ContinuousOn
        (Function.uncurry (fun x t ↦ φ x t * (u x t + θ) ^ (2 * p))) (Ω ×ˢ I₀) :=
      hφ_cd.continuous.continuousOn.mul
        ((hu_cont.add continuousOn_const).rpow_const fun z hz ↦
          Or.inl (add_pos_of_nonneg_of_pos (hu_nn z.1 hz.1 z.2 hz.2) hθ).ne')
    have hI0_int : IntegrableOn (fun t ↦ ∫ x in Ω, φ x t * (u x t + θ) ^ (2 * p)) I₀ volume :=
      (prod_integrable_of_φ Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp huθ_c
        fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h]).integrableOn
    have h_u_int_I1 : IntegrableOn (fun t ↦ ∫ x in Ω₁, u x t ^ (2 * p)) I₁ volume := by
      have hK_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2) ×ˢ
            Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆ Ω ×ˢ I₀ := by
        rintro ⟨x, t⟩ ⟨hx, ht⟩
        have hxn : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        exact ⟨by simp only [Ω, Metric.mem_ball, dist_zero_right]; linarith,
          ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      have hint_K : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2 ^ (2 * p))
          (Metric.closedBall 0 (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
        ContinuousOn.integrableOn_compact
          ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)).prod isCompact_Icc)
          (hu2p_c.mono hK_sub)
      rw [Measure.volume_eq_prod] at hint_K
      have hint_p : Integrable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2 ^ (2 * p))
          ((volume.restrict Ω₁).prod (volume.restrict I₁)) := by
        rw [Measure.prod_restrict]
        exact hint_K.mono_set (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self)
      exact hint_p.integral_prod_right
    let Kx : Set (EuclideanSpace ℝ (Fin N)) := Prod.fst '' tsupport (Function.uncurry φ)
    have hKx_cpt : IsCompact Kx := hφ_cpt.isCompact.image continuous_fst
    have hKx_sub : Kx ⊆ Ω := fun x ⟨q, hq, hqx⟩ ↦ hqx ▸ (hφ_supp hq).1
    have h_slice : ∀ t ∈ I₁,
        (∫ x in Ω₁, u x t ^ (2 * p)) ≤ ∫ x in Ω, φ x t * (u x t + θ) ^ (2 * p) := by
      intro t ht
      have htI₀ : t ∈ I₀ := hI₁_sub ht
      have hc1 : ContinuousOn (fun x ↦ u x t ^ (2 * p))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) :=
        hu2p_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ by
          have hxn : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          exact ⟨by simpa only [Ω, Metric.mem_ball, dist_zero_right, id_eq] using
            show ‖x‖ < 1 by linarith, htI₀⟩
      have hi1 : IntegrableOn (fun x ↦ u x t ^ (2 * p)) Ω₁ volume :=
        (ContinuousOn.integrableOn_compact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) hc1).mono_set
          Metric.ball_subset_closedBall
      have hc2 : ContinuousOn (fun x ↦ (u x t + θ) ^ (2 * p))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) :=
        ((hu_cont.add continuousOn_const).rpow_const fun z hz ↦
          Or.inl (add_pos_of_nonneg_of_pos (hu_nn z.1 hz.1 z.2 hz.2) hθ).ne').comp
          (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ by
            have hxn : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
            exact ⟨by simpa only [Ω, Metric.mem_ball, dist_zero_right, id_eq] using
              show ‖x‖ < 1 by linarith, htI₀⟩
      have hi2 : IntegrableOn (fun x ↦ (u x t + θ) ^ (2 * p)) Ω₁ volume :=
        (ContinuousOn.integrableOn_compact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) hc2).mono_set
          Metric.ball_subset_closedBall
      have h1a : (∫ x in Ω₁, u x t ^ (2 * p)) ≤ ∫ x in Ω₁, (u x t + θ) ^ (2 * p) :=
        setIntegral_mono_on hi1 hi2 measurableSet_ball fun x hx ↦
          Real.rpow_le_rpow (hu_nn x (hΩ₁_sub hx) t htI₀) (by linarith) (by positivity)
      have h1b : (∫ x in Ω₁, (u x t + θ) ^ (2 * p)) =
          ∫ x in Ω₁, φ x t * (u x t + θ) ^ (2 * p) :=
        setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
          have hxn : ‖x‖ ≤ 1 / 2 := by
            have hx' : dist x 0 < 1 / 2 := Metric.mem_ball.mp hx
            rw [dist_zero_right] at hx'; exact hx'.le
          have htn : |t| ≤ 1 / 2 := (abs_lt.mpr ht).le
          rw [hφ_one x hxn t htn, one_mul]
      have hiK : IntegrableOn (fun x ↦ φ x t * (u x t + θ) ^ (2 * p)) Kx volume :=
        ContinuousOn.integrableOn_compact hKx_cpt
          (huθ_c.comp (continuous_id.prodMk continuous_const).continuousOn
            fun x hx ↦ ⟨hKx_sub hx, htI₀⟩)
      have hiKc : IntegrableOn (fun x ↦ φ x t * (u x t + θ) ^ (2 * p)) Kxᶜ volume :=
        (integrableOn_zero (μ := volume) (s := Kxᶜ)).congr_fun
          (fun x hx ↦ by
            simp [φ_eq_zero_of_notMem x t fun h ↦ hx ⟨(x, t), h, rfl⟩])
          hKx_cpt.isClosed.isOpen_compl.measurableSet
      have hiΩ : IntegrableOn (fun x ↦ φ x t * (u x t + θ) ^ (2 * p)) Ω volume :=
        ((hiK.union hiKc).congr_set_ae (by simp)).mono_set (Set.subset_univ _)
      have h2 : (∫ x in Ω₁, φ x t * (u x t + θ) ^ (2 * p)) ≤
          ∫ x in Ω, φ x t * (u x t + θ) ^ (2 * p) :=
        setIntegral_mono_set hiΩ (ae_of_all _ fun x ↦ by
          by_cases hx : (x, t) ∈ tsupport (Function.uncurry φ)
          · exact mul_nonneg (hφ_rng x t).1
              (Real.rpow_nonneg (add_pos_of_nonneg_of_pos (hu_nn x (hφ_supp hx).1 t htI₀) hθ).le _)
          · simp [φ_eq_zero_of_notMem x t hx]) hΩ₁_sub.eventuallySubset
      exact (h1a.trans_eq h1b).trans h2
    have h_le1 : (∫ t in I₁, ∫ x in Ω₁, u x t ^ (2 * p)) ≤
        ∫ t in I₁, ∫ x in Ω, φ x t * (u x t + θ) ^ (2 * p) :=
      setIntegral_mono_on h_u_int_I1 (hI0_int.mono_set hI₁_sub) measurableSet_Ioo h_slice
    have h_le2 : (∫ t in I₁, ∫ x in Ω, φ x t * (u x t + θ) ^ (2 * p)) ≤
        ∫ t in I₀, ∫ x in Ω, φ x t * (u x t + θ) ^ (2 * p) :=
      setIntegral_mono_set hI0_int (ae_of_all _ fun t ↦ integral_nonneg fun x ↦ by
        by_cases hx : (x, t) ∈ tsupport (Function.uncurry φ)
        · exact mul_nonneg (hφ_rng x t).1 (Real.rpow_nonneg
            (add_pos_of_nonneg_of_pos (hu_nn x (hφ_supp hx).1 t (hφ_supp hx).2) hθ).le _)
        · simp [φ_eq_zero_of_notMem x t hx]) hI₁_sub.eventuallySubset
    exact h_le1.trans h_le2
  have hF2_bound : ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
      (∫ t in I₀, ∫ x in Ω, φ x t * (u x t ^ p - (u x t + θ) ^ p) ^ 2) ≤
        C_mvt * θ ^ 2 * Φ := by
    intro θ hθ0 hθ1
    let f_θ := fun x t ↦ u x t ^ p - (u x t + θ) ^ p
    have hfθ_c : ContinuousOn (Function.uncurry f_θ) (Ω ×ˢ I₀) :=
      (hu_cont.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le).fun_sub
        ((hu_cont.add continuousOn_const).rpow_const fun z hz ↦
          Or.inl (add_pos_of_nonneg_of_pos (hu_nn z.1 hz.1 z.2 hz.2) hθ0).ne')
    have hφfθ_c : ContinuousOn (Function.uncurry (fun x t ↦ φ x t * f_θ x t ^ 2)) (Ω ×ˢ I₀) :=
      hφ_cd.continuous.continuousOn.fun_mul (hfθ_c.fun_pow 2)
    have hcmvt_c : ContinuousOn (Function.uncurry (fun x t ↦ C_mvt * θ ^ 2 * φ x t))
        (Ω ×ˢ I₀) := continuousOn_const.fun_mul hφ_cd.continuous.continuousOn
    have hm := setIntegral_time_space_mono Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp
      hφfθ_c hcmvt_c
      (fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h])
      (fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h])
      fun x hx t ht ↦ by
        by_cases hmem : (x, t) ∈ tsupport (Function.uncurry φ)
        · have hmvt := rpow_sub_rpow_le_zero hp (hu_nn x hx t ht) (hM_u (x, t) hmem)
            hθ0.le hθ1
          have hsq : f_θ x t ^ 2 ≤ C_mvt * θ ^ 2 := by
            rw [← sq_abs (f_θ x t)]
            refine (pow_le_pow_left₀ (abs_nonneg _) hmvt 2).trans_eq ?_
            dsimp [C_mvt]; ring
          exact (mul_le_mul_of_nonneg_left hsq (hφ_rng x t).1).trans_eq (by ring)
        · rw [φ_eq_zero_of_notMem x t hmem, zero_mul, mul_zero]
    rw [setIntegral_time_space_eq_prod Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp
        hcmvt_c (fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h]),
      show (∫ z, Function.uncurry (fun x t ↦ C_mvt * θ ^ 2 * φ x t) z) =
        C_mvt * θ ^ 2 * Φ by
          change ∫ z, C_mvt * θ ^ 2 * Function.uncurry φ z = _
          rw [integral_const_mul, ← setIntegral_time_space_eq_prod Metric.isOpen_ball isOpen_Ioo
            hφ_cpt hφ_supp hφ_cd.continuous.continuousOn
            (fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h])]] at hm
    exact hm
  have hθ_est : ∀ {θ : ℝ}, 0 < θ →
      let v := fun x t ↦ u x t + θ
      let f_θ := fun x t ↦ u x t ^ p - v x t ^ p
      (δ / 4) * (∫ t in I₀, ∫ x in Ω, φ x t * v x t ^ (2 * p)) ≤
        Vol * C_R_out +
          K_F * ∫ t in I₀, ∫ x in Ω, φ x t * f_θ x t ^ 2 := by
    intro θ hθ v f_θ
    have hMain := hest hp hq le_rfl one_pos Metric.isOpen_ball hu hφ_cd hφ_cpt hφ_supp
      (fun x t ↦ (hφ_rng x t).1) hθ
    dsimp only at hMain
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add, add_zero,
      sub_zero] at hMain
    have hv_c21 := isClassicalC21On_add_const hu_c21 θ
    rcases isClassicalC21On_def.mp hv_c21 with ⟨_, _, _, _, hv_cont0, hv_grad, _, hv_dt⟩
    have hv_cont : ContinuousOn (Function.uncurry v) (Ω ×ˢ I₀) :=
      hu_cont.add continuousOn_const
    have hv_pos : ∀ x ∈ Ω, ∀ t ∈ I₀, 0 < v x t := fun x hx t ht ↦
      add_pos_of_nonneg_of_pos (hu_nn x hx t ht) hθ
    have hv_rpow (r : ℝ) : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ v z.1 z.2 ^ r)
        (Ω ×ˢ I₀) := hv_cont.rpow_const fun z hz ↦ Or.inl (hv_pos z.1 hz.1 z.2 hz.2).ne'
    have hfθ_cont : ContinuousOn (Function.uncurry f_θ) (Ω ×ˢ I₀) :=
      (hu_cont.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le).fun_sub (hv_rpow p)
    have hφ_c0 : ContinuousOn (Function.uncurry φ) (Ω ×ˢ I₀) := hφ_cd.continuous.continuousOn
    have hφdt_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (φ z.1) z.2)
        (Ω ×ˢ I₀) := (continuous_deriv_φ (hφ_cd.of_le (by norm_num))).continuousOn
    have hφg_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
        gradient (fun y ↦ φ y z.2) z.1) (Ω ×ˢ I₀) :=
      (continuous_gradient_φ (hφ_cd.of_le (by norm_num))).continuousOn
    have hφΔ_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
        Δ (fun y ↦ φ y z.2) z.1) (Ω ×ˢ I₀) := (continuous_laplacian_φ hφ_cd).continuousOn
    let mkP (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (hF : ContinuousOn (Function.uncurry F)
        (Ω ×ˢ I₀)) (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :=
      setIntegral_time_space_eq_prod Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp hF hF0
    let mkI (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (hF : ContinuousOn (Function.uncurry F)
        (Ω ×ˢ I₀)) (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :
        Integrable (Function.uncurry F) volume := by
      rw [Measure.volume_eq_prod]
      exact integrable_of_φ Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp hF hF0
    let fI := fun x t ↦ φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4
    let fL := fun x t ↦ φ x t * v x t ^ (2 * p)
    let fVt := fun x t ↦ φ x t * deriv (v x) t ^ 2
    let fF2 := fun x t ↦ φ x t * f_θ x t ^ 2
    have cI : ContinuousOn (Function.uncurry fI) (Ω ×ˢ I₀) :=
      (hφ_c0.fun_mul (hv_rpow (-2))).fun_mul (hv_grad.norm.fun_pow 4)
    have zI (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fI x t = 0 := by
      simp [fI, φ_eq_zero_of_notMem x t h]
    have cL : ContinuousOn (Function.uncurry fL) (Ω ×ˢ I₀) := hφ_c0.fun_mul (hv_rpow (2 * p))
    have zL (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fL x t = 0 := by
      simp [fL, φ_eq_zero_of_notMem x t h]
    have cVt : ContinuousOn (Function.uncurry fVt) (Ω ×ˢ I₀) := hφ_c0.fun_mul (hv_dt.fun_pow 2)
    have zVt (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fVt x t = 0 := by
      simp [fVt, φ_eq_zero_of_notMem x t h]
    have cF2 : ContinuousOn (Function.uncurry fF2) (Ω ×ˢ I₀) := hφ_c0.fun_mul (hfθ_cont.fun_pow 2)
    have zF2 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fF2 x t = 0 := by
      simp [fF2, φ_eq_zero_of_notMem x t h]
    let I := ∫ t in I₀, ∫ x in Ω, fI x t
    let L := ∫ t in I₀, ∫ x in Ω, fL x t
    let Vt := ∫ t in I₀, ∫ x in Ω, fVt x t
    let F2 := ∫ t in I₀, ∫ x in Ω, fF2 x t
    have hI_nn : 0 ≤ I := integral_nonneg fun t ↦ integral_nonneg fun x ↦
      iz_mul_rpow_nn hφ_supp (fun a b ↦ (hφ_rng a b).1) (fun a ha b hb ↦ (hv_pos a ha b hb).le)
        (pow_nonneg (norm_nonneg (gradient (fun y ↦ v y t) x)) 4) x t
    have hL_nn : 0 ≤ L := integral_nonneg fun t ↦ integral_nonneg fun x ↦ by
      simpa [mul_one] using iz_mul_rpow_nn hφ_supp (fun a b ↦ (hφ_rng a b).1)
        (fun a ha b hb ↦ (hv_pos a ha b hb).le) zero_le_one x t
    let T1 := fun x t ↦ φ x t *
      (0 ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) +
        0 * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ q +
        v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
        v x t ^ p * |deriv (v x) t| + 0 * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ q)
    have cT1 : ContinuousOn (Function.uncurry T1) (Ω ×ˢ I₀) := by
      have h_eq : Function.uncurry T1 = Function.uncurry (fun x t ↦
          φ x t * (v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
            v x t ^ p * |deriv (v x) t|)) := by
        ext ⟨x, t⟩; simp [T1]
      rw [h_eq]
      exact hφ_c0.fun_mul ((((hv_rpow (-1)).fun_mul hv_dt.abs).fun_mul
        (hv_grad.norm.fun_pow 2)).fun_add ((hv_rpow p).fun_mul hv_dt.abs))
    have zT1 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T1 x t = 0 := by
      simp [T1, φ_eq_zero_of_notMem x t h]
    have bT1 : (∫ t in I₀, ∫ x in Ω, T1 x t) ≤
        (1 / (2 * ε_out)) * Vt + ε_out * I + ε_out * L := by
      let G1 := fun x t ↦ (1 / (2 * ε_out)) * fVt x t + ε_out * fI x t + ε_out * fL x t
      have cG1 : ContinuousOn (Function.uncurry G1) (Ω ×ˢ I₀) :=
        ((continuousOn_const.fun_mul cVt).fun_add
          (continuousOn_const.fun_mul cI)).fun_add (continuousOn_const.fun_mul cL)
      have zG1 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G1 x t = 0 := by
        simp [G1, zVt x t h, zI x t h, zL x t h]
      have hm := setIntegral_time_space_mono Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp cT1 cG1
        zT1 zG1 fun x hx t ht ↦ by
          have hvxt := hv_pos x hx t ht
          have y1 := young_two (a := v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2)
            (b := |deriv (v x) t|) hε_out
          have y2 := young_two (a := v x t ^ p) (b := |deriv (v x) t|) hε_out
          have m1 : (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2) ^ 2 =
              v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4 := by
            rw [mul_pow, ← Real.rpow_natCast (v x t ^ (-1 : ℝ)) 2,
              ← Real.rpow_mul hvxt.le, ← pow_mul]; norm_num
          have m2 : (v x t ^ p) ^ 2 = v x t ^ (2 * p) := by
            rw [← Real.rpow_natCast (v x t ^ p) 2, ← Real.rpow_mul hvxt.le]
            congr 1; push_cast; ring
          rw [m1, sq_abs] at y1; rw [m2, sq_abs] at y2
          have hT1_le : T1 x t ≤ G1 x t := by
            have hpt : v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
                v x t ^ p * |deriv (v x) t| ≤
                (1 / (2 * ε_out)) * deriv (v x) t ^ 2 +
                  ε_out * (v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
                  ε_out * v x t ^ (2 * p) := by
              have hhalf : 1 / (4 * ε_out) * deriv (v x) t ^ 2 +
                  1 / (4 * ε_out) * deriv (v x) t ^ 2 = 1 / (2 * ε_out) * deriv (v x) t ^ 2 := by
                rw [← add_mul]; congr 1; field_simp [hε_out.ne']; ring
              linarith [y1, y2, hhalf, show v x t ^ (-1 : ℝ) * |deriv (v x) t| *
                  ‖gradient (fun y ↦ v y t) x‖ ^ 2 =
                v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 * |deriv (v x) t| by ring]
            calc T1 x t = φ x t * (v x t ^ (-1 : ℝ) * |deriv (v x) t| *
                    ‖gradient (fun y ↦ v y t) x‖ ^ 2 + v x t ^ p * |deriv (v x) t|) := by
                  dsimp [T1]; ring
              _ ≤ φ x t * ((1 / (2 * ε_out)) * deriv (v x) t ^ 2 +
                    ε_out * (v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
                    ε_out * v x t ^ (2 * p)) :=
                  mul_le_mul_of_nonneg_left hpt (hφ_rng x t).1
              _ = G1 x t := by dsimp [G1, fVt, fI, fL]; ring
          exact hT1_le
      rw [mkP G1 cG1 zG1] at hm
      have iVt := mkI fVt cVt zVt; have iI := mkI fI cI zI; have iL := mkI fL cL zL
      have i12 : Integrable (fun z ↦ (1 / (2 * ε_out)) * Function.uncurry fVt z +
          ε_out * Function.uncurry fI z) volume := (iVt.const_mul _).add (iI.const_mul _)
      have hG1_eq : (∫ z, Function.uncurry G1 z) =
          ∫ z, ((1 / (2 * ε_out)) * Function.uncurry fVt z + ε_out * Function.uncurry fI z) +
            ε_out * Function.uncurry fL z := rfl
      rw [hG1_eq, integral_add i12 (iL.const_mul _),
        integral_add (iVt.const_mul _) (iI.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        ← mkP fVt cVt zVt, ← mkP fI cI zI, ← mkP fL cL zL] at hm
      exact hm
    let T3 := fun x t ↦ |deriv (φ x) t| * v x t ^ (p + 1)
    have cT3 : ContinuousOn (Function.uncurry T3) (Ω ×ˢ I₀) :=
      hφdt_c0.abs.fun_mul (hv_rpow (p + 1))
    have zT3 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T3 x t = 0 := by
      simp [T3, iz_deriv_φ_zero x t h]
    have bT3 : (∫ t in I₀, ∫ x in Ω, T3 x t) ≤
        ε_out * L + Cd_out * C_φ ^ (2 * p / (p - 1)) * Vol := by
      let G3 := fun x t ↦ ε_out * fL x t
      have cG3 : ContinuousOn (Function.uncurry G3) (Ω ×ˢ I₀) := continuousOn_const.fun_mul cL
      have zG3 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G3 x t = 0 := by
        simp [G3, zL x t h]
      have hm := setIntegral_time_space_le_add_const Metric.isOpen_ball hΩ_lt isOpen_Ioo hI₀_lt
        hφ_cpt hφ_supp (Cd_out * C_φ ^ (2 * p / (p - 1))) cT3 cG3 zT3 zG3
        fun x hx t ht ↦ (mul_le_mul_of_nonneg_right (hφ_dt x t)
          (Real.rpow_nonneg (hv_pos x hx t ht).le (p + 1))).trans
          (hpt_dt_out (hφ_rng x t).1 (hv_pos x hx t ht) hC_φ.le)
      have hrhs : ∫ z, Function.uncurry G3 z = ε_out * L := by
        change ∫ z, ε_out * Function.uncurry fL z = _
        rw [integral_const_mul, ← mkP fL cL zL]
      rw [mkP G3 cG3 zG3, hrhs] at hm
      refine hm.trans_eq ?_; dsimp [Vol]; ring
    let T4 := fun x t ↦ |Δ (fun y ↦ φ y t) x| * ‖gradient (fun y ↦ v y t) x‖ ^ 2
    have cT4 : ContinuousOn (Function.uncurry T4) (Ω ×ˢ I₀) :=
      hφΔ_c0.abs.fun_mul (hv_grad.norm.fun_pow 2)
    have zT4 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T4 x t = 0 := by
      simp [T4, laplacian_φ_eq_zero_of_notMem x t h]
    have bT4 : (∫ t in I₀, ∫ x in Ω, T4 x t) ≤
        ε_out * I + ε_out * L + Cs_out * C_φ ^ (2 * p / (p - 1)) * Vol := by
      let G4 := fun x t ↦ ε_out * fI x t + ε_out * fL x t
      have cG4 : ContinuousOn (Function.uncurry G4) (Ω ×ˢ I₀) :=
        (continuousOn_const.fun_mul cI).fun_add (continuousOn_const.fun_mul cL)
      have zG4 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G4 x t = 0 := by
        simp [G4, zI x t h, zL x t h]
      have hm := setIntegral_time_space_le_add_const Metric.isOpen_ball hΩ_lt isOpen_Ioo hI₀_lt
        hφ_cpt hφ_supp (Cs_out * C_φ ^ (2 * p / (p - 1))) cT4 cG4 zT4 zG4
        fun x hx t ht ↦ (mul_le_mul_of_nonneg_right (hφ_Δ x t)
          (sq_nonneg ‖gradient (fun y ↦ v y t) x‖)).trans
          (hpt_sq_out (hφ_rng x t).1 (hv_pos x hx t ht)
            (norm_nonneg (gradient (fun y ↦ v y t) x)) hC_φ.le)
      rw [mkP G4 cG4 zG4] at hm
      have iI := mkI fI cI zI; have iL := mkI fL cL zL
      have hG4_eq : (∫ z, Function.uncurry G4 z) =
          ∫ z, ε_out * Function.uncurry fI z + ε_out * Function.uncurry fL z := rfl
      rw [hG4_eq, integral_add (iI.const_mul _) (iL.const_mul _),
        integral_const_mul, integral_const_mul, ← mkP fI cI zI, ← mkP fL cL zL] at hm
      refine hm.trans_eq ?_; dsimp [Vol]; ring
    let T5 := fun x t ↦ ‖gradient (fun y ↦ φ y t) x‖ *
      (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 3 +
        |deriv (v x) t - v x t ^ p - 0 * ‖gradient (fun y ↦ v y t) x‖ ^ q| *
          ‖gradient (fun y ↦ v y t) x‖ + v x t ^ p * ‖gradient (fun y ↦ v y t) x‖)
    have cT5 : ContinuousOn (Function.uncurry T5) (Ω ×ˢ I₀) := by
      have hD_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
          deriv (v z.1) z.2 - v z.1 z.2 ^ p -
            0 * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q) (Ω ×ˢ I₀) :=
        (hv_dt.fun_sub (hv_rpow p)).fun_sub
          (continuousOn_const.fun_mul (hv_grad.norm.rpow_const fun _ _ ↦ Or.inr hq.le))
      exact hφg_c0.norm.fun_mul ((((hv_rpow (-1)).fun_mul (hv_grad.norm.fun_pow 3)).fun_add
        (hD_c0.abs.fun_mul hv_grad.norm)).fun_add ((hv_rpow p).fun_mul hv_grad.norm))
    have zT5 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T5 x t = 0 := by
      dsimp [T5]; rw [iz_gradient_φ_zero x t h, norm_zero, zero_mul]
    have bT5 : (∫ t in I₀, ∫ x in Ω, T5 x t) ≤
        ε_out * Vt + 4 * ε_out * I + 4 * ε_out * L +
          (Cgc_out + Cvtg_out + 2 * Cgv_out) * C_φ ^ (4 * p / (p - 1)) * Vol := by
      let G5 := fun x t ↦ ε_out * fVt x t + 4 * ε_out * fI x t + 4 * ε_out * fL x t
      have cG5 : ContinuousOn (Function.uncurry G5) (Ω ×ˢ I₀) :=
        ((continuousOn_const.fun_mul cVt).fun_add
          (continuousOn_const.fun_mul cI)).fun_add (continuousOn_const.fun_mul cL)
      have zG5 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G5 x t = 0 := by
        simp [G5, zVt x t h, zI x t h, zL x t h]
      have hm := setIntegral_time_space_le_add_const Metric.isOpen_ball hΩ_lt isOpen_Ioo hI₀_lt
        hφ_cpt hφ_supp ((Cgc_out + Cvtg_out + 2 * Cgv_out) * C_φ ^ (4 * p / (p - 1)))
        cT5 cG5 zT5 zG5 fun x hx t ht ↦ by
          dsimp only [T5, G5, fVt, fI, fL]
          exact (iz_bT5_pt_ineq (q := q) hC_φ.le (hφ_rng x t).1 (norm_nonneg _)
            (hv_pos x hx t ht) (norm_nonneg _) (hφ_grad x t) hpt_gc_out hpt_vtg_out hpt_gv_out
            ).trans_eq (by ring)
      rw [mkP G5 cG5 zG5] at hm
      have iVt := mkI fVt cVt zVt; have iI := mkI fI cI zI; have iL := mkI fL cL zL
      have i12 : Integrable (fun z ↦ ε_out * Function.uncurry fVt z +
          4 * ε_out * Function.uncurry fI z) volume := (iVt.const_mul _).add (iI.const_mul _)
      have hG5_eq : (∫ z, Function.uncurry G5 z) =
          ∫ z, (ε_out * Function.uncurry fVt z + 4 * ε_out * Function.uncurry fI z) +
            4 * ε_out * Function.uncurry fL z := rfl
      rw [hG5_eq, integral_add i12 (iL.const_mul _),
        integral_add (iVt.const_mul _) (iI.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        ← mkP fVt cVt zVt, ← mkP fI cI zI, ← mkP fL cL zL] at hm
      refine hm.trans_eq ?_; dsimp [Vol]; ring
    let T6 := fun x t ↦ (φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
      φ x t * v x t ^ p + ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖) * |f_θ x t|
    have cT6 : ContinuousOn (Function.uncurry T6) (Ω ×ˢ I₀) :=
      ((((hφ_c0.fun_mul (hv_rpow (-1))).fun_mul (hv_grad.norm.fun_pow 2)).fun_add
        (hφ_c0.fun_mul (hv_rpow p))).fun_add
        (hφg_c0.norm.fun_mul hv_grad.norm)).fun_mul hfθ_cont.abs
    have zT6 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T6 x t = 0 := by
      dsimp [T6]; rw [φ_eq_zero_of_notMem x t h, iz_gradient_φ_zero x t h]; norm_num
    have bT6 : (∫ t in I₀, ∫ x in Ω, T6 x t) ≤
        2 * ε_out * I + 2 * ε_out * L + (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out) * F2 +
          Cf2_out * C_φ ^ (4 * p / (p - 1)) * Vol := by
      let G6 := fun x t ↦ 2 * ε_out * fI x t + 2 * ε_out * fL x t +
        (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out) * fF2 x t
      have cG6 : ContinuousOn (Function.uncurry G6) (Ω ×ˢ I₀) :=
        ((continuousOn_const.fun_mul cI).fun_add
          (continuousOn_const.fun_mul cL)).fun_add (continuousOn_const.fun_mul cF2)
      have zG6 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G6 x t = 0 := by
        simp [G6, zI x t h, zL x t h, zF2 x t h]
      have hm := setIntegral_time_space_le_add_const Metric.isOpen_ball hΩ_lt isOpen_Ioo hI₀_lt
        hφ_cpt hφ_supp (Cf2_out * C_φ ^ (4 * p / (p - 1))) cT6 cG6 zT6 zG6 fun x hx t ht ↦ by
          have hvxt := hv_pos x hx t ht
          have hgr := norm_nonneg (gradient (fun y ↦ v y t) x)
          have y1 := young_two (a := v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2)
            (b := |f_θ x t|) hε_out
          have m1 : (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2) ^ 2 =
              v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4 := by
            rw [mul_pow, ← Real.rpow_natCast (v x t ^ (-1 : ℝ)) 2,
              ← Real.rpow_mul hvxt.le, ← pow_mul]; norm_num
          rw [m1, sq_abs] at y1
          have y2 := young_two (a := v x t ^ p) (b := |f_θ x t|) hε_out
          have m2 : (v x t ^ p) ^ 2 = v x t ^ (2 * p) := by
            rw [← Real.rpow_natCast (v x t ^ p) 2, ← Real.rpow_mul hvxt.le]
            congr 1; push_cast; ring
          rw [m2, sq_abs] at y2
          have h3a : ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖ * |f_θ x t| ≤
              C_φ * φ x t ^ ((3 * p + 1) / (4 * p)) *
                ‖gradient (fun y ↦ v y t) x‖ * |f_θ x t| := by
            calc ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖ * |f_θ x t|
                = ‖gradient (fun y ↦ φ y t) x‖ *
                    (‖gradient (fun y ↦ v y t) x‖ * |f_θ x t|) := mul_assoc _ _ _
              _ ≤ (C_φ * φ x t ^ ((3 * p + 1) / (4 * p))) *
                    (‖gradient (fun y ↦ v y t) x‖ * |f_θ x t|) :=
                  mul_le_mul_of_nonneg_right (hφ_grad x t) (mul_nonneg hgr (abs_nonneg _))
              _ = _ := by ring
          have h3b := hpt_fθ_out (φ := φ x t) (v := v x t) (g := ‖gradient (fun y ↦ v y t) x‖)
            (fθ := f_θ x t) (cR := C_φ) (hφ_rng x t).1 (hφ_rng x t).2 hvxt hgr hC_φ.le
          have h12 := mul_le_mul_of_nonneg_left (add_le_add y1 y2) (hφ_rng x t).1
          dsimp only [T6, G6, fI, fL, fF2]; linarith [h12, h3a, h3b]
      rw [mkP G6 cG6 zG6] at hm
      have iI := mkI fI cI zI; have iL := mkI fL cL zL; have iF2 := mkI fF2 cF2 zF2
      have i12 : Integrable (fun z ↦ 2 * ε_out * Function.uncurry fI z +
          2 * ε_out * Function.uncurry fL z) volume := (iI.const_mul _).add (iL.const_mul _)
      have hG6_eq : (∫ z, Function.uncurry G6 z) =
          ∫ z, (2 * ε_out * Function.uncurry fI z + 2 * ε_out * Function.uncurry fL z) +
            (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out) * Function.uncurry fF2 z := rfl
      rw [hG6_eq, integral_add i12 (iF2.const_mul _),
        integral_add (iI.const_mul _) (iL.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        ← mkP fI cI zI, ← mkP fL cL zL, ← mkP fF2 cF2 zF2] at hm
      refine hm.trans_eq ?_; dsimp [Vol]; ring
    have bFθ : |∫ t in I₀, ∫ x in Ω, φ x t * (f_θ x t ^ 2 -
          2 * (deriv (v x) t - v x t ^ p -
            0 * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t)| ≤
        ε_out * Vt + ε_out * L + (1 + 2 / ε_out) * F2 := by
      let Fin := fun x t ↦ φ x t * (f_θ x t ^ 2 -
        2 * (deriv (v x) t - v x t ^ p - 0 * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t)
      let Gin := fun x t ↦ ε_out * fVt x t + ε_out * fL x t + (1 + 2 / ε_out) * fF2 x t
      have cFin : ContinuousOn (Function.uncurry Fin) (Ω ×ˢ I₀) :=
        hφ_c0.fun_mul ((hfθ_cont.fun_pow 2).fun_sub
          ((continuousOn_const.fun_mul ((hv_dt.fun_sub (hv_rpow p)).fun_sub
            (continuousOn_const.fun_mul
              (hv_grad.norm.rpow_const fun _ _ ↦ Or.inr hq.le)))).fun_mul hfθ_cont))
      have zFin (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : Fin x t = 0 := by
        simp [Fin, φ_eq_zero_of_notMem x t h]
      have cGin : ContinuousOn (Function.uncurry Gin) (Ω ×ˢ I₀) :=
        ((continuousOn_const.fun_mul cVt).fun_add (continuousOn_const.fun_mul cL)).fun_add
          (continuousOn_const.fun_mul cF2)
      have zGin (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : Gin x t = 0 := by
        simp [Gin, zVt x t h, zL x t h, zF2 x t h]
      have hm := abs_setIntegral_time_space_le Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp
        cFin cGin zFin zGin fun x hx t ht ↦ by
          have hvxt := hv_pos x hx t ht
          have y1 := young_two (a := |deriv (v x) t|) (b := |f_θ x t|) (ε := ε_out / 2)
            (half_pos hε_out)
          have y2 := young_two (a := v x t ^ p) (b := |f_θ x t|) (ε := ε_out / 2)
            (half_pos hε_out)
          have m2 : (v x t ^ p) ^ 2 = v x t ^ (2 * p) := by
            rw [← Real.rpow_natCast (v x t ^ p) 2, ← Real.rpow_mul hvxt.le]
            congr 1; push_cast; ring
          rw [sq_abs, sq_abs] at y1; rw [m2, sq_abs] at y2
          have habs : |f_θ x t ^ 2 - 2 * (deriv (v x) t - v x t ^ p -
                0 * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t| ≤
              f_θ x t ^ 2 + 2 * |deriv (v x) t| * |f_θ x t| + 2 * v x t ^ p * |f_θ x t| := by
            rw [zero_mul, sub_zero]
            calc |f_θ x t ^ 2 - 2 * (deriv (v x) t - v x t ^ p) * f_θ x t|
                ≤ |f_θ x t ^ 2| + |2 * (deriv (v x) t - v x t ^ p) * f_θ x t| := abs_sub _ _
              _ = f_θ x t ^ 2 + 2 * |deriv (v x) t - v x t ^ p| * |f_θ x t| := by
                  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
              _ ≤ f_θ x t ^ 2 + 2 * (|deriv (v x) t| + v x t ^ p) * |f_θ x t| := by
                  gcongr
                  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Real.rpow_nonneg hvxt.le _)])
              _ = _ := by ring
          have hhc : 1 / (4 * (ε_out / 2)) = 1 / (2 * ε_out) := by
            field_simp [hε_out.ne']; ring
          rw [hhc] at y1 y2
          have h2 : f_θ x t ^ 2 + 2 * |deriv (v x) t| * |f_θ x t| + 2 * v x t ^ p * |f_θ x t| ≤
              ε_out * deriv (v x) t ^ 2 + ε_out * v x t ^ (2 * p) +
                (1 + 2 / ε_out) * f_θ x t ^ 2 := by
            have hsum := mul_le_mul_of_nonneg_left (add_le_add y1 y2) two_pos.le
            have hcc : 2 * (1 / (2 * ε_out) * f_θ x t ^ 2 + 1 / (2 * ε_out) * f_θ x t ^ 2) =
                (2 / ε_out) * f_θ x t ^ 2 := by field_simp [hε_out.ne']; ring
            linarith [hsum, hcc]
          have h1 : |Fin x t| = φ x t * |f_θ x t ^ 2 - 2 * (deriv (v x) t - v x t ^ p -
                0 * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t| := by
            dsimp [Fin]; rw [abs_mul, abs_of_nonneg (hφ_rng x t).1]
          rw [h1]
          exact (mul_le_mul_of_nonneg_left (habs.trans h2) (hφ_rng x t).1).trans_eq
            (by dsimp [Gin, fVt, fL, fF2]; ring)
      rw [mkP Gin cGin zGin] at hm
      have iVt := mkI fVt cVt zVt; have iL := mkI fL cL zL; have iF2 := mkI fF2 cF2 zF2
      have i12 : Integrable (fun z ↦ ε_out * Function.uncurry fVt z +
          ε_out * Function.uncurry fL z) volume := (iVt.const_mul _).add (iL.const_mul _)
      have hGin_eq : (∫ z, Function.uncurry Gin z) =
          ∫ z, (ε_out * Function.uncurry fVt z + ε_out * Function.uncurry fL z) +
            (1 + 2 / ε_out) * Function.uncurry fF2 z := rfl
      rw [hGin_eq, integral_add i12 (iF2.const_mul _),
        integral_add (iVt.const_mul _) (iL.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        ← mkP fVt cVt zVt, ← mkP fL cL zL, ← mkP fF2 cF2 zF2] at hm
      exact hm
    have bVt := hvt le_rfl zero_le_one one_pos hθ (by simpa only [one_pow] using hu) hφ_cd hφ_cpt
      (by simpa only [one_pow] using hφ_supp) hφ_rng hφ_zero
      (by simpa [inv_one, mul_one] using hφ_grad) (by simpa [Real.one_rpow, mul_one] using hφ_dt)
    simp only [one_pow, Real.one_rpow, mul_one,
      Real.zero_rpow (by positivity : 2 * (p + 1) / p ≠ 0), mul_zero, zero_mul, add_zero] at bVt
    have hε_out_bd : C_est * (10 * ε_out) ≤ min (α / 8) (δ / 4) := by
      have h1 : C_est * (10 * ε_out) = (10 / 16) * min (α / 8) (δ / 4) := by
        dsimp [ε_out]; field_simp [hC_est.ne']
      linarith only [h1, hm_min]
    have hε_vt_bd : K_vt * (ε_vt * (2 * (1 / (p + 1) + 4))) ≤ min (α / 8) (δ / 4) := by
      have h1 : ε_vt ≤ min (α / 8) (δ / 4) / (K_vt * (2 * (1 / (p + 1) + 4))) := min_le_right _ _
      have hp_pos : (0 : ℝ) < 2 * (1 / (p + 1) + 4) := by positivity
      calc K_vt * (ε_vt * (2 * (1 / (p + 1) + 4)))
          = K_vt * (2 * (1 / (p + 1) + 4)) * ε_vt := by ring
        _ ≤ K_vt * (2 * (1 / (p + 1) + 4)) *
              (min (α / 8) (δ / 4) / (K_vt * (2 * (1 / (p + 1) + 4)))) := by gcongr
        _ = min (α / 8) (δ / 4) := by field_simp [hK_vt.ne', hp_pos.ne']
    have hI_bd : C_est * (8 * ε_out) * I + K_vt * (ε_vt * (2 * (1 / (p + 1) + 4))) * I ≤
        α * I := by
      have h1 : C_est * (8 * ε_out) ≤ α / 8 :=
        (by nlinarith only [hC_est.le, hε_out.le] :
          C_est * (8 * ε_out) ≤ C_est * (10 * ε_out)).trans
          (hε_out_bd.trans (min_le_left _ _))
      have h2 : K_vt * (ε_vt * (2 * (1 / (p + 1) + 4))) ≤ α / 8 :=
        hε_vt_bd.trans (min_le_left _ _)
      have h3 : (C_est * (8 * ε_out) + K_vt * (ε_vt * (2 * (1 / (p + 1) + 4)))) * I ≤ α * I :=
        mul_le_mul_of_nonneg_right (by linarith only [h1, h2, hα_pos]) hI_nn
      linarith only [h3]
    have hL_bd : C_est * (10 * ε_out) * L + K_vt * (ε_vt * (2 * (1 / (p + 1) + 4))) * L ≤
        (3 * δ / 4) * L := by
      have h1 : C_est * (10 * ε_out) ≤ δ / 4 := hε_out_bd.trans (min_le_right _ _)
      have h2 : K_vt * (ε_vt * (2 * (1 / (p + 1) + 4))) ≤ δ / 4 :=
        hε_vt_bd.trans (min_le_right _ _)
      have h3 : (C_est * (10 * ε_out) + K_vt * (ε_vt * (2 * (1 / (p + 1) + 4)))) * L ≤
          (3 * δ / 4) * L :=
        mul_le_mul_of_nonneg_right (by linarith only [h1, h2, hδ_pos]) hL_nn
      linarith only [h3]
    simp only [zero_mul, sub_zero] at bFθ
    have hT1_eq : (∫ t in I₀, ∫ x in Ω, T1 x t) = ∫ t in I₀, ∫ x in Ω,
        φ x t * (v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
          v x t ^ p * |deriv (v x) t|) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
        setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
      dsimp [T1]; ring
    have hT5_eq : (∫ t in I₀, ∫ x in Ω, T5 x t) = ∫ t in I₀, ∫ x in Ω,
        ‖gradient (fun y ↦ φ y t) x‖ * (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 3 +
          |deriv (v x) t - v x t ^ p| * ‖gradient (fun y ↦ v y t) x‖ +
          v x t ^ p * ‖gradient (fun y ↦ v y t) x‖) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
        setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
      dsimp [T5]; rw [zero_mul, sub_zero]
    rw [hT1_eq] at bT1
    rw [hT5_eq] at bT5
    change α * I + δ * L ≤
      C_est * (∫ t in I₀, ∫ x in Ω,
        φ x t * (v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
          v x t ^ p * |deriv (v x) t|)) +
      C_est * Vt +
      C_est * (∫ t in I₀, ∫ x in Ω, T3 x t) +
      C_est * (∫ t in I₀, ∫ x in Ω, T4 x t) +
      C_est * (∫ t in I₀, ∫ x in Ω,
        ‖gradient (fun y ↦ φ y t) x‖ * (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 3 +
          |deriv (v x) t - v x t ^ p| * ‖gradient (fun y ↦ v y t) x‖ +
          v x t ^ p * ‖gradient (fun y ↦ v y t) x‖)) +
      C_est * (∫ t in I₀, ∫ x in Ω, T6 x t) +
      C_est * |∫ t in I₀, ∫ x in Ω,
        φ x t * (f_θ x t ^ 2 - 2 * (deriv (v x) t - v x t ^ p) * f_θ x t)| at hMain
    change Vt ≤ ε_vt * (2 * (1 / (p + 1) + 4)) * I + ε_vt * (2 * (1 / (p + 1) + 4)) * L +
      C_R_vt * (volume I₀).toReal * (volume Ω).toReal + C_f_vt * F2 at bVt
    have hsum1 : α * I + δ * L ≤
        C_est * (1 / (2 * ε_out) * Vt + ε_out * I + ε_out * L) + C_est * Vt +
        C_est * (ε_out * L + Cd_out * C_φ ^ (2 * p / (p - 1)) * Vol) +
        C_est * (ε_out * I + ε_out * L + Cs_out * C_φ ^ (2 * p / (p - 1)) * Vol) +
        C_est * (ε_out * Vt + 4 * ε_out * I + 4 * ε_out * L +
          (Cgc_out + Cvtg_out + 2 * Cgv_out) * C_φ ^ (4 * p / (p - 1)) * Vol) +
        C_est * (2 * ε_out * I + 2 * ε_out * L +
          (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out) * F2 +
          Cf2_out * C_φ ^ (4 * p / (p - 1)) * Vol) +
        C_est * (ε_out * Vt + ε_out * L + (1 + 2 / ε_out) * F2) :=
      hMain.trans (by gcongr)
    have hsum2 : α * I + δ * L ≤
        C_est * (8 * ε_out) * I + C_est * (10 * ε_out) * L + K_vt * Vt +
        (Vol * (C_R_out - K_vt * C_R_vt) + (K_F - K_vt * C_f_vt) * F2) :=
      hsum1.trans_eq (by dsimp [K_vt, C_R_out, K_F, Vol]; ring)
    have hVtm := mul_le_mul_of_nonneg_left bVt hK_vt.le
    have hsum3_raw : α * I + δ * L ≤
        C_est * (8 * ε_out) * I + C_est * (10 * ε_out) * L +
        K_vt * (ε_vt * (2 * (1 / (p + 1) + 4)) * I + ε_vt * (2 * (1 / (p + 1) + 4)) * L +
          C_R_vt * (volume I₀).toReal * (volume Ω).toReal + C_f_vt * F2) +
        (Vol * (C_R_out - K_vt * C_R_vt) + (K_F - K_vt * C_f_vt) * F2) := by
      linarith only [hsum2, hVtm]
    have hsum3 : α * I + δ * L ≤
        (C_est * (8 * ε_out) * I + K_vt * (ε_vt * (2 * (1 / (p + 1) + 4))) * I) +
        (C_est * (10 * ε_out) * L + K_vt * (ε_vt * (2 * (1 / (p + 1) + 4))) * L) +
        (Vol * C_R_out + K_F * F2) :=
      hsum3_raw.trans_eq (by dsimp [Vol]; ring)
    have hα_nn : 0 ≤ α * I := mul_nonneg hα_pos.le hI_nn
    linarith only [hsum3, hI_bd, hL_bd, hα_nn]
  have h_seq : ∀ n : ℕ,
      (∫ t in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), u x t ^ (2 * p)) ≤
        (4 / δ) * (Vol * C_R_out) + (4 / δ) * K_F * (C_mvt * ((n : ℝ) + 1)⁻¹ ^ 2 * Φ) := by
    intro n
    let θ : ℝ := ((n : ℝ) + 1)⁻¹
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have htheta := hθ_est hθ0
    have hlhs := h_lhs_le hθ0
    have hf2 := hF2_bound hθ0 hθ1
    have h1 := mul_le_mul_of_nonneg_left hlhs (by positivity : 0 ≤ δ / 4)
    have h2 := mul_le_mul_of_nonneg_left hf2 hK_F_nn
    have h3 : (δ / 4) * (∫ t in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), u x t ^ (2 * p)) ≤
        Vol * C_R_out + K_F * (C_mvt * θ ^ 2 * Φ) := by linarith [htheta, h1, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 / δ)
    have h4δ : (4 / δ) * (δ / 4) = 1 := by
      rw [div_mul_div_comm, mul_comm 4 δ, div_self (by positivity)]
    have h5l : (4 / δ) * ((δ / 4) * ∫ t in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), u x t ^ (2 * p)) =
        ∫ t in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), u x t ^ (2 * p) := by
      rw [← mul_assoc, h4δ, one_mul]
    rw [h5l] at h4
    exact h4.trans_eq (by ring)
  have htend : Tendsto (fun n : ℕ ↦
      (4 / δ) * (Vol * C_R_out) + (4 / δ) * K_F * (C_mvt * ((n : ℝ) + 1)⁻¹ ^ 2 * Φ)) atTop
      (𝓝 ((4 / δ) * (Vol * C_R_out))) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul (h0.pow 2)).mul tendsto_const_nhds))
  exact (le_of_tendsto_of_tendsto' tendsto_const_nhds htend h_seq).trans
    (by dsimp [C_final]; linarith)

/-- `M = 0` companion to `them_int_q_eq`: for `0 < N` and `1 < p < p_B`, any nonnegative classical
solution `u` of `u_t - Δ u = u^p` on `ℝ^N × ℝ` vanishes identically. -/
theorem them_int_q_zero {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) (hpB : BidautVeronLt N p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) 0 Set.univ Set.univ u) :
    ∀ x t, u x t = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨C, _, hunit⟩ := int_bound_unit_zero hN hp hpB
  have hres : ∀ {R : ℝ}, 0 < R →
      ∫ t in Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2),
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2), u x t ^ (2 * p) ≤
        C * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) := by
    intro R hR
    let uR : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
      fun y s ↦ R ^ (2 / (p - 1)) * u (R • y) (R ^ 2 * s)
    have huR0 : IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) 0 (Metric.ball 0 1)
        (Set.Ioo (-1) 1) (fun y s ↦ R ^ (2 / (p - 1)) * u (0 + R • y) (0 + R ^ 2 * s)) :=
      hu.rescale_critical hp Metric.isOpen_ball isOpen_Ioo 0 0 hR
        (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    have huR : IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) 0 (Metric.ball 0 1)
        (Set.Ioo (-1) 1) uR := by simpa only [zero_add] using huR0
    have hbd := hunit huR
    have hR_pow : R ^ (4 * p / (p - 1)) = (R ^ (2 / (p - 1))) ^ (2 * p) := by
      rw [← Real.rpow_mul hR.le]; congr 1; ring
    have hx_smul : R • Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2) =
        Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2) := by
      ext x
      simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', Metric.mem_ball, dist_zero_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div, div_lt_iff₀ hR]
      constructor <;> intro h <;> linarith
    have ht_smul : (R ^ 2) • Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) =
        Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2) := by
      have hR2 : 0 < R ^ 2 := pow_pos hR 2
      ext t
      simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hR2.ne', smul_eq_mul, Set.mem_Ioo,
        inv_mul_eq_div, lt_div_iff₀ hR2, div_lt_iff₀ hR2]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hchg : (∫ t in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), uR x t ^ (2 * p)) =
        R ^ (4 * p / (p - 1) - (N : ℝ) - 2) *
          ∫ s in Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2),
            ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2), u y s ^ (2 * p) := by
      have hin : ∀ t : ℝ, (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
            uR x t ^ (2 * p)) =
          R ^ (4 * p / (p - 1)) * (R ^ N)⁻¹ *
            ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2),
              u y (R ^ 2 * t) ^ (2 * p) := fun t ↦ by
        have hmul : (fun x ↦ uR x t ^ (2 * p)) =
            fun x ↦ R ^ (4 * p / (p - 1)) * u (R • x) (R ^ 2 * t) ^ (2 * p) := funext fun x ↦ by
          dsimp only [uR]
          rw [Real.mul_rpow (Real.rpow_nonneg hR.le _)
            ((isClassicalSemilinearGradientSolOn_iff.mp hu).2.1 _ (Set.mem_univ _) _
              (Set.mem_univ _)), hR_pow]
        rw [hmul, integral_const_mul]
        have hsc := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
          (fun y ↦ u y (R ^ 2 * t) ^ (2 * p))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) hR
        rw [finrank_euclideanSpace_fin, smul_eq_mul, hx_smul] at hsc
        rw [hsc]; ring
      simp_rw [hin, integral_const_mul]
      have hsc_t := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
        (μ := (volume : Measure ℝ))
        (fun s ↦ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2), u y s ^ (2 * p))
        (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) (pow_pos hR 2)
      rw [Module.finrank_self, pow_one, smul_eq_mul, ht_smul] at hsc_t
      simp_rw [smul_eq_mul] at hsc_t
      rw [hsc_t]
      have hexp : R ^ (4 * p / (p - 1)) * (R ^ N)⁻¹ * (R ^ 2)⁻¹ =
          R ^ (4 * p / (p - 1) - (N : ℝ) - 2) := by
        rw [← Real.rpow_natCast R N, ← Real.rpow_natCast R 2, ← Real.rpow_neg hR.le,
          ← Real.rpow_neg hR.le, ← Real.rpow_add hR, ← Real.rpow_add hR]
        congr 1
      rw [← mul_assoc, hexp]
    rw [hchg] at hbd
    have hpos_rpow : 0 < R ^ (4 * p / (p - 1) - (N : ℝ) - 2) := Real.rpow_pos_of_pos hR _
    have hfin := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hpos_rpow.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos_rpow.ne', one_mul] at hfin
    refine hfin.trans_eq ?_
    rw [← Real.rpow_neg hR.le, mul_comm, show -(4 * p / (p - 1) - (N : ℝ) - 2) =
      -(4 * p) / (p - 1) + (N : ℝ) + 2 by ring]
  intro x₀ t₀
  by_contra hne
  have hu_nn : ∀ x t, 0 ≤ u x t := fun x t ↦
    (isClassicalSemilinearGradientSolOn_iff.mp hu).2.1 x (Set.mem_univ _) t (Set.mem_univ _)
  have hu_pos : 0 < u x₀ t₀ := lt_of_le_of_ne (hu_nn x₀ t₀) (Ne.symm hne)
  have hu_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2) :=
    continuousOn_univ.mp (Set.univ_prod_univ ▸
      (isClassicalC21On_def.mp (isClassicalSemilinearGradientSolOn_iff.mp hu).1).2.2.2.2.1)
  obtain ⟨r, hr, hr_lt⟩ := Metric.continuousAt_iff.mp (hu_cont.continuousAt (x := (x₀, t₀)))
    (u x₀ t₀ / 2) (half_pos hu_pos)
  let B := Metric.ball x₀ (r / 2)
  let J := Set.Ioo (t₀ - r / 2) (t₀ + r / 2)
  have hBJ_val : ∀ x ∈ B, ∀ t ∈ J, u x₀ t₀ / 2 ≤ u x t := fun x hx t ht ↦ by
    have ht' : dist t t₀ < r / 2 := by
      rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd : dist (x, t) (x₀, t₀) < r :=
      max_lt ((hx : dist x x₀ < r / 2).trans (half_lt_self hr)) (ht'.trans (half_lt_self hr))
    have hlt := hr_lt hd; rw [Real.dist_eq, abs_sub_lt_iff] at hlt; linarith
  let c₀ : ℝ := (u x₀ t₀ / 2) ^ (2 * p) * (volume B).toReal * (volume J).toReal
  have hB_pos : 0 < (volume B).toReal := by
    have hr2 : 0 < r / 2 := half_pos hr
    dsimp only [B]; rw [EuclideanSpace.volume_ball, Fintype.card_fin]
    have hex : (0 : ℝ) < (r / 2) ^ N * (√Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1)) :=
      mul_pos (pow_pos hr2 _) (div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
        (Real.Gamma_pos_of_pos (by positivity)))
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr2.le,
      ENNReal.toReal_ofReal (by positivity)]
    exact hex
  have hJ_pos : 0 < (volume J).toReal := by
    dsimp only [J]; rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    linarith
  have hc₀_pos : 0 < c₀ := by positivity
  have h_lower : ∀ {R : ℝ}, 2 * (‖x₀‖ + r / 2 + 1) ≤ R →
      Real.sqrt (2 * (|t₀| + r / 2 + 1)) ≤ R →
      c₀ ≤ ∫ t in Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2),
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2), u x t ^ (2 * p) := by
    intro R hRx hRt
    have hR : 0 < R := by linarith [norm_nonneg x₀]
    let Ω₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2)
    let I₁ := Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2)
    have hB_sub : B ⊆ Ω₁ := fun x hx ↦ by
      have h1 := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at h1
      have h2 : ‖x - x₀‖ < r / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hx
      simp only [Ω₁, Metric.mem_ball, dist_zero_right]; linarith
    have hJ_sub : J ⊆ I₁ := fun t ht ↦ by
      have ht2 : 2 * (|t₀| + r / 2 + 1) ≤ R ^ 2 := by
        have hsq := Real.sq_sqrt (by linarith [abs_nonneg t₀] : 0 ≤ 2 * (|t₀| + r / 2 + 1))
        nlinarith [Real.sqrt_nonneg (2 * (|t₀| + r / 2 + 1))]
      have ht' : |t - t₀| < r / 2 := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have habs : |t| ≤ |t - t₀| + |t₀| := by simpa using abs_add_le (t - t₀) t₀
      exact abs_lt.mp (by linarith)
    have hu2p_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2 ^ (2 * p)) :=
      hu_cont.rpow_const fun _ ↦ Or.inr (by positivity)
    have h_int_K : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2 ^ (2 * p))
        (Metric.closedBall 0 (R / 2) ×ˢ Set.Icc (-(R ^ 2 / 2)) (R ^ 2 / 2)) volume :=
      ContinuousOn.integrableOn_compact
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2)).prod isCompact_Icc)
        hu2p_cont.continuousOn
    rw [Measure.volume_eq_prod] at h_int_K
    have h_int_p : Integrable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2 ^ (2 * p))
        ((volume.restrict Ω₁).prod (volume.restrict I₁)) := by
      rw [Measure.prod_restrict]
      exact h_int_K.mono_set (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self)
    have hI_int : IntegrableOn (fun t ↦ ∫ x in Ω₁, u x t ^ (2 * p)) I₁ volume :=
      h_int_p.integral_prod_right
    have hslice : ∀ t ∈ J, (u x₀ t₀ / 2) ^ (2 * p) * (volume B).toReal ≤
        ∫ x in Ω₁, u x t ^ (2 * p) := fun t ht ↦ by
      have hi_x : IntegrableOn (fun x ↦ u x t ^ (2 * p)) Ω₁ volume :=
        (ContinuousOn.integrableOn_compact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2))
          (hu2p_cont.comp (continuous_id.prodMk continuous_const)).continuousOn).mono_set
          Metric.ball_subset_closedBall
      have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ (u x₀ t₀ / 2) ^ (2 * p))
          B volume := integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
      have h1 : (u x₀ t₀ / 2) ^ (2 * p) * (volume B).toReal =
          ∫ _ in B, (u x₀ t₀ / 2) ^ (2 * p) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      have h2 : (∫ _ in B, (u x₀ t₀ / 2) ^ (2 * p)) ≤ ∫ x in B, u x t ^ (2 * p) :=
        setIntegral_mono_on hc_int (hi_x.mono_set hB_sub) measurableSet_ball fun x hx ↦
          Real.rpow_le_rpow (half_pos hu_pos).le (hBJ_val x hx t ht) (by positivity)
      have h3 : (∫ x in B, u x t ^ (2 * p)) ≤ ∫ x in Ω₁, u x t ^ (2 * p) :=
        setIntegral_mono_set hi_x (ae_of_all _ fun x ↦ Real.rpow_nonneg (hu_nn x t) _)
          hB_sub.eventuallySubset
      exact h1.trans_le (h2.trans h3)
    have hc_intJ : IntegrableOn (fun _ : ℝ ↦ (u x₀ t₀ / 2) ^ (2 * p) * (volume B).toReal)
        J volume := integrableOn_const (Metric.isBounded_Ioo _ _).measure_lt_top.ne
    have hJ1 : c₀ = ∫ _ in J, (u x₀ t₀ / 2) ^ (2 * p) * (volume B).toReal := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]; dsimp [c₀]; ring
    have hJ2 : (∫ _ in J, (u x₀ t₀ / 2) ^ (2 * p) * (volume B).toReal) ≤
        ∫ t in J, ∫ x in Ω₁, u x t ^ (2 * p) :=
      setIntegral_mono_on hc_intJ (hI_int.mono_set hJ_sub) measurableSet_Ioo hslice
    have hJ3 : (∫ t in J, ∫ x in Ω₁, u x t ^ (2 * p)) ≤ ∫ t in I₁, ∫ x in Ω₁, u x t ^ (2 * p) :=
      setIntegral_mono_set hI_int (ae_of_all _ fun t ↦ integral_nonneg fun x ↦
        Real.rpow_nonneg (hu_nn x t) _) hJ_sub.eventuallySubset
    exact hJ1.trans_le (hJ2.trans hJ3)
  have hexp_neg : -(4 * p) / (p - 1) + (N : ℝ) + 2 < 0 :=
    scaling_integral_exponent_neg hN hp hpB
  have htend : Tendsto (fun R : ℝ ↦ C * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2))
      atTop (𝓝 0) := by
    have hr := tendsto_rpow_neg_atTop (by linarith : 0 < -(-(4 * p) / (p - 1) + (N : ℝ) + 2))
    simpa using (tendsto_const_nhds (x := C)).mul (hr.congr fun R ↦ by rw [neg_neg])
  obtain ⟨R₀, hR₀⟩ := (eventually_atTop.mp (htend (Iio_mem_nhds hc₀_pos)))
  let R : ℝ := max (max (2 * (‖x₀‖ + r / 2 + 1)) (Real.sqrt (2 * (|t₀| + r / 2 + 1)))) (max R₀ 1)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have h_lo := h_lower (R := R) ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
  have h_lt : C * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) < c₀ :=
    hR₀ R ((le_max_left _ _).trans (le_max_right _ _))
  linarith [hres hR_pos, h_lo, h_lt]

end ZeroCouplingBound

end Papers.arxiv_2408_02893
