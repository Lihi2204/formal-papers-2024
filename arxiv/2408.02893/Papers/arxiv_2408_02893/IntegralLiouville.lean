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
import Papers.arxiv_2408_02893.IntegralLiouvilleBounds
import Papers.arxiv_2408_02893.IntegralVtBounds

/-!
# Section 3 Integral Liouville Theorem and Rescaled Bounds (`arXiv:2408.02893v1`)

This module proves Lemma `u^2p+nabu`, Remark `int-bound` (`\eqref{int-bound}`), and Theorem
`them:int-q=` from Section 3 of Liang--Zhang (`arXiv:2408.02893v1`), building on `est_u2p_repaired`
(`IntegralBernstein.lean`), `bound_vt_integral` (`IntegralVtBounds.lean`), and
`lem_u2p_nabu_theta` (`IntegralLiouvilleBounds.lean`).

## Main declarations

* `Papers.arxiv_2408_02893.lem_u2p_nabu`: uniform space-time `L^{2p}` integral estimate on
  `Q_{R/2}` for `1 < p < p_B`, `q = 2p / (p + 1)`, and `M ∈ (0, ε₀(N, p))`.
* `Papers.arxiv_2408_02893.int_bound_unit`: the `R = 1` universal integral bound
  `\eqref{int-bound}`.
* `Papers.arxiv_2408_02893.int_bound_of_rescale`: rescaled `Q_{R/2}` integral bound deduced from
  `\eqref{int-bound}` via `IsClassicalSemilinearGradientSolOn.rescale_critical`.
* `Papers.arxiv_2408_02893.them_int_q_eq`: Theorem `them:int-q=`: for `1 < p < p_B`,
  `q = 2p / (p + 1)`, and `M ∈ (0, ε₀(N, p))`, every nonnegative entire solution of `\eqref{eq1}`
  on `ℝ^N × ℝ` vanishes identically.

## Source correspondence

* `main.tex` (`arXiv:2408.02893v1`):
  * Lemma `u^2p+nabu` (`main.tex:905-1061`): `lem_u2p_nabu`.
  * Theorem `them:int-q=` (`main.tex:356-358`, `1064-1069`): `them_int_q_eq`.
  * Remark `int-bound` (`main.tex:1071-1086`): `int_bound_unit`, `int_bound_of_rescale`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Pointwise

namespace Papers.arxiv_2408_02893

private lemma rpow_sub_rpow_le {p M_u a θ : ℝ} (hp : 1 < p) (ha0 : 0 ≤ a) (haM : a ≤ M_u)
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

section MainResults

/-- Lemma `u^2p+nabu` (`main.tex:905-1061`): for `0 < N`, `1 < p < p_B`, and `q = 2p / (p + 1)`,
there exist `ε₀(N, p) > 0` and `C(N, p) > 0` such that for any `M ∈ (0, ε₀)`, `R > 0`, and
any nonnegative solution `u` of `\eqref{eq1}` on `Q_R = B_R × (-R², R²)`,
`∫_{-R²/2}^{R²/2} ∫_{B_{R/2}} u^{2p} ≤ C R^{-4p/(p - 1) + N + 2}`. -/
theorem lem_u2p_nabu {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) (hpB : BidautVeronLt N p) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {M R : ℝ}, 0 < M → M < ε₀ → 0 < R →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
        IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M (Metric.ball 0 R)
          (Set.Ioo (-(R ^ 2)) (R ^ 2)) u →
        ∫ t in Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2), u x t ^ (2 * p) ≤
          C * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let q : ℝ := 2 * p / (p + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨k, _, hk_ne, hα_pos, hδ_pos, hβ_neg⟩ := exists_k_integral_signs hN hp hpB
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
  let K_fM2 : ℝ := C_est * (1 + 1 / 4 + 1 / (4 * ε_out) + 1 + ε_out)
  have hK_fM2 : 0 < K_fM2 := by positivity
  let ε_M2 : ℝ := min (α / 8) (δ / 4) / K_fM2
  have hε_M2 : 0 < ε_M2 := by positivity
  obtain ⟨Cm_out, hCm_out, hpt_M_out⟩ := pt_M2_g2q hp hε_M2
  obtain ⟨Cd_out, hCd_out, hpt_dt_out⟩ := pt_dt_phi_vp1 hp hε_out
  obtain ⟨Cs_out, hCs_out, hpt_sq_out⟩ := pt_sq_term hp hε_out
  obtain ⟨Cgc_out, hCgc_out, hpt_gc_out⟩ := pt_grad_cube hp hε_out
  obtain ⟨Cgv_out, hCgv_out, hpt_gv_out⟩ := pt_grad_vp hp hε_out
  obtain ⟨Cvtg_out, hCvtg_out, hpt_vtg_out⟩ := pt_vt_grad hp hε_out hε_out
  obtain ⟨Cf1_out, Cf2_out, hCf1_out, hCf2_out, hpt_fθ_out⟩ := pt_grad_fθ hp hε_out
  let K_vt : ℝ := C_est * (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out) + 1 + 2 * ε_out)
  have hK_vt : 0 < K_vt := by positivity
  let ε_vt : ℝ := min (1 / 8) (min (α / 8) (δ / 4) / (K_vt * (2 * (1 / (p + 1) + 4))))
  have hε_vt : 0 < ε_vt := by positivity
  obtain ⟨C_M_vt, C_R_vt, C_f_vt, hC_M_vt, hC_R_vt, _, hvt⟩ :=
    bound_vt_integral (N := N) hp hC_φ hε_vt
  let K_M : ℝ := K_fM2 * Cm_out + K_vt * C_M_vt
  have hK_M : 0 < K_M := by positivity
  let expM : ℝ := 2 * (p + 1) / p
  have hexpM : 0 < expM := by dsimp [expM]; positivity
  let ε₀ : ℝ := min 1 ((α / (4 * K_M)) ^ expM⁻¹)
  have hε₀ : 0 < ε₀ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  let C_R_out : ℝ := C_est * (Cd_out * C_φ ^ (2 * p / (p - 1)) +
    Cs_out * C_φ ^ (2 * p / (p - 1)) + 2 * Cgc_out * C_φ ^ (4 * p / (p - 1)) +
    Cvtg_out * C_φ ^ (4 * p / (p - 1)) + 3 * Cgv_out * C_φ ^ (4 * p / (p - 1)) +
    Cf2_out * C_φ ^ (4 * p / (p - 1))) + K_vt * C_R_vt
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
  have hV₁_pos : 0 < V₁ := by
    dsimp only [V₁]; rw [EuclideanSpace.volume_ball]
    have hex : (0 : ℝ) < √Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1) :=
      div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))
    simpa [ENNReal.toReal_ofReal hex.le] using hex
  let C_final : ℝ := (4 / δ) * (2 * V₁ * C_R_out)
  refine ⟨ε₀, hε₀, C_final, by positivity, fun {M R} hM hMε₀ hR u hu ↦ ?_⟩
  have hM1 : M ≤ 1 := hMε₀.le.trans (min_le_left _ _)
  have hM_exp : K_M * M ^ (2 * (p + 1) / p) ≤ α / 4 := by
    have hM_le : M ≤ (α / (4 * K_M)) ^ expM⁻¹ := hMε₀.le.trans (min_le_right _ _)
    have hpow := Real.rpow_le_rpow hM.le hM_le hexpM.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hexpM.ne', Real.rpow_one] at hpow
    calc K_M * M ^ (2 * (p + 1) / p) ≤ K_M * (α / (4 * K_M)) :=
          mul_le_mul_of_nonneg_left hpow hK_M.le
      _ = α / 4 := by field_simp [hK_M.ne']
  have hVol_R : (volume (Set.Ioo (-(R ^ 2)) (R ^ 2))).toReal *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)).toReal *
      R ^ (-(4 * p) / (p - 1)) = 2 * V₁ * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) := by
    have hI_vol : (volume (Set.Ioo (-(R ^ 2)) (R ^ 2))).toReal = 2 * R ^ 2 := by
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [pow_pos hR 2])]; ring
    have hΩ_vol : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)).toReal = V₁ * R ^ N := by
      simp [V₁, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le, mul_comm]
    have hrp1 : R ^ (2 : ℝ) * R ^ (N : ℝ) = R ^ ((N : ℝ) + 2) := by
      rw [← Real.rpow_add hR]; congr 1; ring
    have hrp2 : R ^ ((N : ℝ) + 2) * R ^ (-(4 * p) / (p - 1)) =
        R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) := by
      rw [← Real.rpow_add hR]; congr 1; ring
    rw [hI_vol, hΩ_vol, ← Real.rpow_natCast R N, ← Real.rpow_natCast R 2]
    calc 2 * R ^ (2 : ℝ) * (V₁ * R ^ (N : ℝ)) * R ^ (-(4 * p) / (p - 1))
        = 2 * V₁ * ((R ^ (2 : ℝ) * R ^ (N : ℝ)) * R ^ (-(4 * p) / (p - 1))) := by ring
      _ = _ := by rw [hrp1, hrp2]
  have hε_out_bd : C_est * (13 * ε_out) ≤ min (α / 8) (δ / 4) := by
    dsimp [ε_out]; field_simp [hC_est.ne']; nlinarith
  have hε_M2_eq : K_fM2 * ε_M2 = min (α / 8) (δ / 4) := by
    dsimp [ε_M2]; field_simp [hK_fM2.ne']
  have hε_vt_bd : K_vt * (ε_vt * (2 * (1 / (p + 1) + 4))) ≤ min (α / 8) (δ / 4) := by
    have h1 : ε_vt ≤ min (α / 8) (δ / 4) / (K_vt * (2 * (1 / (p + 1) + 4))) := min_le_right _ _
    have hp_pos : (0 : ℝ) < 2 * (1 / (p + 1) + 4) := by positivity
    calc K_vt * (ε_vt * (2 * (1 / (p + 1) + 4)))
        = K_vt * (2 * (1 / (p + 1) + 4)) * ε_vt := by ring
      _ ≤ K_vt * (2 * (1 / (p + 1) + 4)) *
            (min (α / 8) (δ / 4) / (K_vt * (2 * (1 / (p + 1) + 4)))) := by gcongr
      _ = min (α / 8) (δ / 4) := by field_simp [hK_vt.ne', hp_pos.ne']
  obtain ⟨φ, hφ_cd, hφ_cpt, hφ_supp, hφ_rng, hφ_one, hφ_zero, hφ_grad0, hφ_Δ0, hφ_dt0⟩ := hcut hR
  let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
  let I₀ := Set.Ioo (-(R ^ 2)) (R ^ 2)
  rcases isClassicalSemilinearGradientSolOn_iff.mp hu with ⟨hu_c21, hu_nn, _⟩
  have hu_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2) (Ω ×ˢ I₀) :=
    (isClassicalC21On_def.mp hu_c21).2.2.2.2.1
  have hK_bdd : ∃ M_u : ℝ, ∀ z ∈ tsupport (Function.uncurry φ), u z.1 z.2 ≤ M_u := by
    by_cases hne : (tsupport (Function.uncurry φ)).Nonempty
    · obtain ⟨z₀, _, hz₀⟩ := hφ_cpt.isCompact.exists_isMaxOn hne (hu_cont.mono hφ_supp)
      exact ⟨u z₀.1 z₀.2, fun z hz ↦ hz₀ hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, fun z hz ↦ by simp [hne] at hz⟩
  obtain ⟨M_u, hM_u⟩ := hK_bdd
  let K_F : ℝ := C_est * (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out + 1 + 3 / ε_out) +
    K_vt * C_f_vt
  let C_mvt : ℝ := (p * (max M_u 0 + 1) ^ (p - 1)) ^ 2
  let Φ : ℝ := ∫ t in I₀, ∫ x in Ω, φ x t
  have hΦ_nn : 0 ≤ Φ := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ (hφ_rng _ _).1
  have hK_F_nn : 0 ≤ K_F := by positivity
  have h_lhs_le : ∀ {θ : ℝ}, 0 < θ →
      (∫ t in Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2), u x t ^ (2 * p)) ≤
        ∫ t in I₀, ∫ x in Ω, φ x t * (u x t + θ) ^ (2 * p) := by
    intro θ hθ
    let Ω₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2)
    let I₁ := Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2)
    have hΩ₁_sub : Ω₁ ⊆ Ω := Metric.ball_subset_ball (by linarith)
    have hI₁_sub : I₁ ⊆ I₀ :=
      Set.Ioo_subset_Ioo (by linarith [pow_pos hR 2]) (by linarith [pow_pos hR 2])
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
      have hK_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2) ×ˢ
            Set.Icc (-(R ^ 2 / 2)) (R ^ 2 / 2) ⊆ Ω ×ˢ I₀ := by
        rintro ⟨x, t⟩ ⟨hx, ht⟩
        have hxn : ‖x‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        exact ⟨by simp only [Ω, Metric.mem_ball, dist_zero_right]; linarith,
          ⟨by linarith [ht.1, pow_pos hR 2], by linarith [ht.2, pow_pos hR 2]⟩⟩
      have hint_K : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2 ^ (2 * p))
          (Metric.closedBall 0 (R / 2) ×ˢ Set.Icc (-(R ^ 2 / 2)) (R ^ 2 / 2)) volume :=
        ContinuousOn.integrableOn_compact
          ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2)).prod isCompact_Icc)
          (hu2p_c.mono hK_sub)
      rw [Measure.volume_eq_prod] at hint_K
      have hint_p : Integrable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2 ^ (2 * p))
          ((volume.restrict Ω₁).prod (volume.restrict I₁)) := by
        rw [Measure.prod_restrict]
        exact hint_K.mono_set (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self)
      exact hint_p.integral_prod_right
    let Kx : Set (EuclideanSpace ℝ (Fin N)) := Prod.fst '' tsupport (Function.uncurry φ)
    have hKx_cpt : IsCompact Kx := hφ_cpt.isCompact.image continuous_fst
    have hKx_sub : Kx ⊆ Ω := fun x ⟨p, hp, hpx⟩ ↦ hpx ▸ (hφ_supp hp).1
    have h_slice : ∀ t ∈ I₁,
        (∫ x in Ω₁, u x t ^ (2 * p)) ≤ ∫ x in Ω, φ x t * (u x t + θ) ^ (2 * p) := by
      intro t ht
      have htI₀ : t ∈ I₀ := hI₁_sub ht
      have hc1 : ContinuousOn (fun x ↦ u x t ^ (2 * p))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2)) :=
        hu2p_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ by
          have hxn : ‖x‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          exact ⟨by simpa only [Ω, Metric.mem_ball, dist_zero_right, id_eq] using
            show ‖x‖ < R by linarith, htI₀⟩
      have hi1 : IntegrableOn (fun x ↦ u x t ^ (2 * p)) Ω₁ volume :=
        (ContinuousOn.integrableOn_compact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2)) hc1).mono_set
          Metric.ball_subset_closedBall
      have hc2 : ContinuousOn (fun x ↦ (u x t + θ) ^ (2 * p))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2)) :=
        ((hu_cont.add continuousOn_const).rpow_const fun z hz ↦
          Or.inl (add_pos_of_nonneg_of_pos (hu_nn z.1 hz.1 z.2 hz.2) hθ).ne').comp
          (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ by
            have hxn : ‖x‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
            exact ⟨by simpa only [Ω, Metric.mem_ball, dist_zero_right, id_eq] using
              show ‖x‖ < R by linarith, htI₀⟩
      have hi2 : IntegrableOn (fun x ↦ (u x t + θ) ^ (2 * p)) Ω₁ volume :=
        (ContinuousOn.integrableOn_compact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (R / 2)) hc2).mono_set
          Metric.ball_subset_closedBall
      have h1a : (∫ x in Ω₁, u x t ^ (2 * p)) ≤ ∫ x in Ω₁, (u x t + θ) ^ (2 * p) :=
        setIntegral_mono_on hi1 hi2 measurableSet_ball fun x hx ↦
          Real.rpow_le_rpow (hu_nn x (hΩ₁_sub hx) t htI₀) (by linarith) (by positivity)
      have h1b : (∫ x in Ω₁, (u x t + θ) ^ (2 * p)) =
          ∫ x in Ω₁, φ x t * (u x t + θ) ^ (2 * p) :=
        setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
          have hxn : ‖x‖ ≤ R / 2 := by
            have hx' : dist x 0 < R / 2 := Metric.mem_ball.mp hx
            rw [dist_zero_right] at hx'; exact hx'.le
          have htn : |t| ≤ R ^ 2 / 2 := (abs_lt.mpr ht).le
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
        · have hmvt := rpow_sub_rpow_le hp (hu_nn x hx t ht) (hM_u (x, t) hmem) hθ0.le hθ1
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
  have h_seq : ∀ n : ℕ,
      (∫ t in Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2), u x t ^ (2 * p)) ≤
        C_final * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) +
          (4 / δ) * K_F * (C_mvt * ((n : ℝ) + 1)⁻¹ ^ 2 * Φ) := by
    intro n
    let θ : ℝ := ((n : ℝ) + 1)⁻¹
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have htheta := lem_u2p_nabu_theta hN hp hM hM1 hR hα_pos hδ_pos hβ_neg hα_lo hp12 hC_est hC_φ
      hε_out hK_fM2 hK_vt hK_M hε_out_bd hε_M2_eq hε_vt_bd hM_exp rfl rfl rfl rfl rfl hVol_R
      (fun {T'} hT' {Ω'} hΩ' {u' φ'} ↦ hest hp hq hM.le hT' hΩ')
      hpt_M_out hpt_dt_out hpt_sq_out hpt_gc_out hpt_gv_out hpt_vtg_out hpt_fθ_out
      (fun {θ'} hθ' {u' φ'} ↦ hvt hM.le hM1 hR hθ') hu hφ_cd hφ_cpt hφ_supp hφ_rng
      hφ_zero hφ_grad0 hφ_Δ0 hφ_dt0 hθ0
    dsimp only at htheta
    have hlhs := h_lhs_le hθ0
    have hf2 := hF2_bound hθ0 hθ1
    have h1 := mul_le_mul_of_nonneg_left hlhs (by positivity : 0 ≤ δ / 4)
    have h2 := mul_le_mul_of_nonneg_left hf2 hK_F_nn
    have h3 : (δ / 4) * (∫ t in Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2), u x t ^ (2 * p)) ≤
        C_final * (δ / 4) * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) +
          K_F * (C_mvt * θ ^ 2 * Φ) := by
      dsimp only [K_F] at h2 ⊢; linarith [htheta, h1, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 / δ)
    have h5l : (4 / δ) * ((δ / 4) * ∫ t in Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2),
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2), u x t ^ (2 * p)) =
        ∫ t in Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2), u x t ^ (2 * p) := by
      rw [← mul_assoc, show (4 / δ) * (δ / 4) = 1 by
        rw [div_mul_div_comm, mul_comm 4 δ, div_self (by positivity)], one_mul]
    have h5r : (4 / δ) * (C_final * (δ / 4) * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) +
        K_F * (C_mvt * θ ^ 2 * Φ)) =
        C_final * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) +
          (4 / δ) * K_F * (C_mvt * θ ^ 2 * Φ) := by
      have h4δ : (4 / δ) * (δ / 4) = 1 := by
        rw [div_mul_div_comm, mul_comm 4 δ, div_self (by positivity)]
      calc (4 / δ) * (C_final * (δ / 4) * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) +
              K_F * (C_mvt * θ ^ 2 * Φ))
          = ((4 / δ) * (δ / 4)) * C_final * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) +
              (4 / δ) * K_F * (C_mvt * θ ^ 2 * Φ) := by
            rw [mul_add, ← mul_assoc (4 / δ), ← mul_assoc (4 / δ) C_final,
              mul_right_comm (4 / δ) C_final (δ / 4), ← mul_assoc (4 / δ) K_F]
        _ = _ := by rw [h4δ, one_mul]
    rw [h5l, h5r] at h4
    exact h4
  have htend : Tendsto (fun n : ℕ ↦
      C_final * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) +
        (4 / δ) * K_F * (C_mvt * ((n : ℝ) + 1)⁻¹ ^ 2 * Φ)) atTop
      (𝓝 (C_final * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2))) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul (h0.pow 2)).mul tendsto_const_nhds))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend h_seq

/-- Remark `int-bound` (`\eqref{int-bound}`, `main.tex:1071-1075`): the `R = 1` specialization
of `lem_u2p_nabu` on `Q₁ = B₁ × (-1, 1)`. -/
theorem int_bound_unit {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) (hpB : BidautVeronLt N p) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {M : ℝ}, 0 < M → M < ε₀ →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
        IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M (Metric.ball 0 1)
          (Set.Ioo (-1) 1) u →
        ∫ t in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), u x t ^ (2 * p) ≤ C := by
  obtain ⟨ε₀, hε₀, C, hC, hlem⟩ := lem_u2p_nabu hN hp hpB
  refine ⟨ε₀, hε₀, C, hC, fun {M} hM hMε₀ u hu ↦ ?_⟩
  have h1 := hlem hM hMε₀ one_pos (u := u) (by simpa [one_pow] using hu)
  simpa [one_pow, Real.one_rpow] using h1

/-- Remark `int-bound` (`main.tex:1076-1084`): for an entire nonnegative solution `u` on `ℝ^N × ℝ`
and any `R > 0`, applying `int_bound_unit` to the critical rescaled solution
`u_R(x, t) = R^{2/(p - 1)} u(R x, R² t)` yields the scaled `Q_{R/2}` integral estimate. -/
theorem int_bound_of_rescale {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) (hpB : BidautVeronLt N p) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {M R : ℝ}, 0 < M → M < ε₀ → 0 < R →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
        IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M Set.univ Set.univ u →
        ∫ t in Set.Ioo (-(R ^ 2 / 2)) (R ^ 2 / 2),
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (R / 2), u x t ^ (2 * p) ≤
          C * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) := by
  obtain ⟨ε₀, hε₀, C, hC, hunit⟩ := int_bound_unit hN hp hpB
  refine ⟨ε₀, hε₀, C, hC, fun {M R} hM hMε₀ hR u hu ↦ ?_⟩
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  let uR : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
    fun y s ↦ R ^ (2 / (p - 1)) * u (R • y) (R ^ 2 * s)
  have huR0 : IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M (Metric.ball 0 1)
      (Set.Ioo (-1) 1) (fun y s ↦ R ^ (2 / (p - 1)) * u (0 + R • y) (0 + R ^ 2 * s)) :=
    hu.rescale_critical hp Metric.isOpen_ball isOpen_Ioo 0 0 hR
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
  have huR : IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M (Metric.ball 0 1)
      (Set.Ioo (-1) 1) uR := by
    simpa only [zero_add] using huR0
  have hbd := hunit hM hMε₀ huR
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

/-- Theorem `them:int-q=` (`main.tex:356-358`, `1064-1069`): for `0 < N`, `1 < p < p_B`, and
`q = 2p / (p + 1)`, there exists `ε₀(N, p) > 0` such that for any `M ∈ (0, ε₀)`, every
nonnegative classical solution `u` of `\eqref{eq1}` on `ℝ^N × ℝ` vanishes identically. -/
theorem them_int_q_eq {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) (hpB : BidautVeronLt N p) :
    ∃ ε₀ > 0, ∀ {M : ℝ}, 0 < M → M < ε₀ →
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
        IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M Set.univ Set.univ u →
        ∀ x t, u x t = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨ε₀, hε₀, C, hC, hres⟩ := int_bound_of_rescale hN hp hpB
  refine ⟨ε₀, hε₀, fun {M} hM hMε₀ u hu x₀ t₀ ↦ ?_⟩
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
  linarith [hres hM hMε₀ hR_pos hu, h_lo, h_lt]

end MainResults

end Papers.arxiv_2408_02893
