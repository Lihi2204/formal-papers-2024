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

public import Papers.arxiv_2408_02893.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2408_02893.BernsteinBarrier
import Papers.arxiv_2408_02893.BernsteinRegularity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Subcritical and Critical Pointwise Bernstein Estimates (`arXiv:2408.02893v1`)

This module proves Theorems `them:q<`, `them:liou<`, `them:q=`, and `them:liou=` from Section 2.1
of Liang--Zhang (`arXiv:2408.02893v1`), building on the shared barrier and differential inequality
machinery in `BernsteinBarrier.lean`.

## Main declarations

* `Papers.arxiv_2408_02893.them_q_lt`: Theorem `them:q<` (`main.tex:238-248, 619-667`), local
  pointwise gradient estimate in `Q_{T, R/2}` for `1 < q < 2p / (p + 1)` under
  `u ≤ c_{N, p, q} M^{2 / (2p - (p + 1)q)}` and `u_t ≤ 0`.
* `Papers.arxiv_2408_02893.them_liou_lt`: Theorem `them:liou<` (`main.tex:271-278, 669-686`),
  Liouville theorem on `ℝ^N × (-∞, 0)` for `1 < q < 2p / (p + 1)`.
* `Papers.arxiv_2408_02893.them_q_eq`: Theorem `them:q=` (`main.tex:283-296, 688-717`), local
  pointwise gradient estimate in `Q_{T, R/2}` for `q = 2p / (p + 1)`, `b ≥ 1`, `u ≤ b`, and
  `M ≥ criticalCouplingM0 N p`.
* `Papers.arxiv_2408_02893.them_liou_eq` and `Papers.arxiv_2408_02893.them_liou_eq_bounded`:
  Theorem `them:liou=` (`main.tex:301-307, 720-733`), Liouville theorem on `ℝ^N × (-∞, 0)` for
  `q = 2p / (p + 1)` and `M ≥ criticalCouplingM0 N p` under sublinear parabolic growth
  `u(x, t) = o(|x| + |t|^{(p+1)/(2p)})` (and in particular bounded solutions).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian

namespace Papers.arxiv_2408_02893

section SubcriticalAndCritical

private lemma subcritical_barrier_rhs_le {N : ℕ} (hN : 0 < N) {p q M m C_η R : ℝ}
    (_hp : 1 < p) (hq : 1 < q) (hq2 : q < 2) (hM : 0 < M) (hm : 0 < m)
    (hC_η : 0 < C_η) (hR : 0 < R) :
    let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
    let C_bd : ℝ := bernsteinBdConst N q M C_η
    let c_ψ : ℝ := (γ - 1) / 8 * (q - 1) * M * m ^ (q - 1)
    let K : ℝ := C_bd * (m ^ (-(2 * (q - 1) / q)) + M * m ^ (q - 1) + m ^ (-3 : ℝ))
    let A₀ : ℝ := K * (R ^ (-(q + 2)) + R ^ (-((q + 2) / (q - 1))))
    0 < c_ψ ∧ 0 ≤ A₀ ∧
      C_bd * (m ^ (-(2 * (q - 1) / q)) * R ^ (-(2 * (q + 2) / q)) +
        M * m ^ (q - 1) * R ^ (-(q + 2)) +
        m ^ (-3 : ℝ) * R ^ (-((q + 2) / (q - 1)))) ≤ A₀ ∧
      (2 * A₀ / c_ψ) ^ (((q + 2) / 2)⁻¹) ≤
        (4 * K / c_ψ) ^ (2 / (q + 2)) * (R⁻¹ + R ^ (-(1 / (q - 1)))) ^ 2 := by
  intro γ C_bd c_ψ K A₀
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hγ1 : 1 < γ := lt_add_of_pos_right 1 (div_pos hNp (by positivity))
  have hcψ : 0 < c_ψ := by dsimp [c_ψ]; positivity
  have hC_bd : 0 < C_bd := bernsteinBdConst_pos hN hq hM hC_η
  have hK : 0 < K := by dsimp [K]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hq_exp1 : -((q + 2) / (q - 1)) ≤ -(2 * (q + 2) / q) := by
    rw [neg_le_neg_iff]
    have h2q : 2 / q ≤ 1 / (q - 1) := by
      rw [div_le_div_iff₀ hq0 hq1]; nlinarith only [hq2]
    have hmul := mul_le_mul_of_nonneg_left h2q (by linarith only [hq0] : 0 ≤ q + 2)
    rw [show (q + 2) * (2 / q) = 2 * (q + 2) / q by ring,
      show (q + 2) * (1 / (q - 1)) = (q + 2) / (q - 1) by ring] at hmul
    linarith only [hmul]
  have hq_exp2 : -(2 * (q + 2) / q) ≤ -(q + 2) := by
    rw [neg_le_neg_iff]
    have h1q : 1 ≤ 2 / q := (one_le_div hq0).mpr hq2.le
    have hmul := mul_le_mul_of_nonneg_left h1q (by linarith only [hq0] : 0 ≤ q + 2)
    rw [mul_one, show (q + 2) * (2 / q) = 2 * (q + 2) / q by ring] at hmul
    linarith only [hmul]
  have hR_mid : R ^ (-(2 * (q + 2) / q)) ≤
      R ^ (-((q + 2) / (q - 1))) + R ^ (-(q + 2)) :=
    rpow_between_le_add hR hq_exp1 hq_exp2
  have hR_sum_nn : 0 ≤ R ^ (-(q + 2)) + R ^ (-((q + 2) / (q - 1))) := by positivity
  have hterm1 : m ^ (-(2 * (q - 1) / q)) * R ^ (-(2 * (q + 2) / q)) ≤
      m ^ (-(2 * (q - 1) / q)) * (R ^ (-(q + 2)) + R ^ (-((q + 2) / (q - 1)))) :=
    mul_le_mul_of_nonneg_left (hR_mid.trans_eq (add_comm _ _)) (by positivity)
  have hterm2 : M * m ^ (q - 1) * R ^ (-(q + 2)) ≤
      M * m ^ (q - 1) * (R ^ (-(q + 2)) + R ^ (-((q + 2) / (q - 1)))) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hterm3 : m ^ (-3 : ℝ) * R ^ (-((q + 2) / (q - 1))) ≤
      m ^ (-3 : ℝ) * (R ^ (-(q + 2)) + R ^ (-((q + 2) / (q - 1)))) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hA₀_le : C_bd * (m ^ (-(2 * (q - 1) / q)) * R ^ (-(2 * (q + 2) / q)) +
        M * m ^ (q - 1) * R ^ (-(q + 2)) +
        m ^ (-3 : ℝ) * R ^ (-((q + 2) / (q - 1)))) ≤ A₀ := by
    have hsum := add_le_add (add_le_add hterm1 hterm2) hterm3
    have hfac := mul_le_mul_of_nonneg_left hsum hC_bd.le
    refine hfac.trans_eq ?_
    dsimp only [A₀, K]; ring
  let X : ℝ := R⁻¹ + R ^ (-(1 / (q - 1)))
  have hX : 0 < X := by positivity
  have hR1 : R ^ (-(q + 2)) ≤ X ^ (q + 2) := by
    have hle1 : R⁻¹ ≤ X := le_add_of_nonneg_right (by positivity)
    rw [Real.rpow_neg hR.le, ← Real.inv_rpow hR.le]
    exact Real.rpow_le_rpow (by positivity) hle1 (by positivity)
  have hR2 : R ^ (-((q + 2) / (q - 1))) ≤ X ^ (q + 2) := by
    have hle2 : R ^ (-(1 / (q - 1))) ≤ X := le_add_of_nonneg_left (by positivity)
    have hpow := Real.rpow_le_rpow (by positivity) hle2 (by positivity : 0 ≤ q + 2)
    rw [← Real.rpow_mul hR.le, show -(1 / (q - 1)) * (q + 2) = -((q + 2) / (q - 1)) by ring]
      at hpow
    exact hpow
  have hA₀_X : 2 * A₀ / c_ψ ≤ (4 * K / c_ψ) * X ^ (q + 2) := by
    have h1 : A₀ ≤ K * (2 * X ^ (q + 2)) := by
      dsimp only [A₀]; exact mul_le_mul_of_nonneg_left (by linarith only [hR1, hR2]) hK.le
    calc 2 * A₀ / c_ψ ≤ 2 * (K * (2 * X ^ (q + 2))) / c_ψ :=
          div_le_div_of_nonneg_right (by linarith only [h1]) hcψ.le
      _ = (4 * K / c_ψ) * X ^ (q + 2) := by ring
  have hinv_eq : ((q + 2) / 2)⁻¹ = 2 / (q + 2) := inv_div _ _
  have hpow_le : (2 * A₀ / c_ψ) ^ (((q + 2) / 2)⁻¹) ≤
      (4 * K / c_ψ) ^ (2 / (q + 2)) * X ^ 2 := by
    rw [hinv_eq]
    calc (2 * A₀ / c_ψ) ^ (2 / (q + 2))
        ≤ ((4 * K / c_ψ) * X ^ (q + 2)) ^ (2 / (q + 2)) :=
          Real.rpow_le_rpow (by positivity) hA₀_X (by positivity)
      _ = (4 * K / c_ψ) ^ (2 / (q + 2)) * (X ^ (q + 2)) ^ (2 / (q + 2)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (4 * K / c_ψ) ^ (2 / (q + 2)) * X ^ 2 := by
          rw [← Real.rpow_mul hX.le,
            show (q + 2) * (2 / (q + 2)) = (2 : ℝ) by
              field_simp [(by linarith only [hq0] : q + 2 ≠ 0)],
            Real.rpow_two]
  exact ⟨hcψ, hA₀, hA₀_le, hpow_le⟩

private lemma grad_bound_from_barrier {N : ℕ} (hN : 0 < N) {p q M m C_η : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hq2 : q < 2) (hM : 0 < M) (hm : 0 < m) (hC_η : 0 < C_η)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 2 η)
    (hη_rng : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη_one : ∀ x, ‖x - x₀‖ ≤ R / 2 → η x = 1)
    (hη_zero : ∀ x, 3 * R / 4 ≤ ‖x - x₀‖ → η x = 0)
    (hη_g : ∀ x, ‖x - x₀‖ < 3 * R / 4 → ‖gradient η x‖ ≤ C_η * R⁻¹ * η x ^ (3 / (q + 2)))
    (hη_d2 : ∀ x, ‖x - x₀‖ < 3 * R / 4 →
      ‖fderiv ℝ (fderiv ℝ η) x‖ + (η x)⁻¹ * ‖gradient η x‖ ^ 2 ≤
        C_η * R ^ (-2 : ℝ) * η x ^ (3 / (q + 2)))
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalSemilinearGradientSolOn p q M (Metric.ball x₀ R) (Set.Ioo 0 T) u)
    (hu_bd : ∀ y ∈ Metric.ball x₀ R, ∀ s ∈ Set.Ioo 0 T, u y s ≤ m)
    (hu_dt : ∀ y ∈ Metric.ball x₀ R, ∀ s ∈ Set.Ioo 0 T, deriv (u y) s ≤ 0)
    (h_u_sign : ∀ y ∈ Metric.ball x₀ R, ∀ s ∈ Set.Ioo 0 T,
      bernsteinC N p q * M ^ (-(2 / (q - 1))) * u y s ^ ((p - 1) * q / (q - 1)) -
        ((q - 1) / (2 * (N : ℝ))) * u y s ^ (2 * p) ≤ 0) :
    let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
    let C_bd : ℝ := bernsteinBdConst N q M C_η
    let c_ψ : ℝ := (γ - 1) / 8 * (q - 1) * M * m ^ (q - 1)
    let K : ℝ := C_bd * (m ^ (-(2 * (q - 1) / q)) + M * m ^ (q - 1) + m ^ (-3 : ℝ))
    let D₁ : ℝ := (4 * K / c_ψ) ^ (2 / (q + 2))
    let D₂ : ℝ := (c_ψ / 2 * (q / 2)) ^ (-(2 / q))
    ∀ x ∈ Metric.ball x₀ (R / 2), ∀ t ∈ Set.Ioo 0 T,
      ‖gradient (fun y ↦ u y t) x‖ ≤
        2 * γ * m * √(max D₁ D₂) * (R⁻¹ + R ^ (-(1 / (q - 1))) + t ^ (-(1 / q))) := by
  intro γ C_bd c_ψ K D₁ D₂
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hγ1 : 1 < γ := lt_add_of_pos_right 1 (div_pos hNp (by positivity))
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hu_c21 := (isClassicalSemilinearGradientSolOn_iff.mp hu).1
  have hu_nn := (isClassicalSemilinearGradientSolOn_iff.mp hu).2.1
  let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := bernsteinV m γ u
  let z : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ ‖gradient (fun a ↦ v a s) y‖ ^ 2 * η y
  obtain ⟨hv_grad_cont, hu_grad_le⟩ := bernsteinV_grad_continuousOn_and_le hN hq hm hu_c21
    fun y hy s hs ↦ ⟨hu_nn y hy s hs, hu_bd y hy s hs⟩
  have hsub_ball : Metric.closedBall x₀ (3 * R / 4) ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball (by linarith only [hR])
  have hz_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ z p.1 p.2)
      (Metric.closedBall x₀ (3 * R / 4) ×ˢ Set.Ioo 0 T) :=
    ((hv_grad_cont.mono (Set.prod_mono hsub_ball le_rfl)).norm.pow 2).mul
      (hη_cd.continuous.comp continuous_fst).continuousOn
  have hz_bdry : ∀ x, 3 * R / 4 ≤ ‖x - x₀‖ → ∀ t ∈ Set.Ioo 0 T, z x t ≤ 0 := fun x hx t _ ↦ by
    simp [z, hη_zero x hx]
  obtain ⟨hcψ, hA₀, hA₀_le, hpow_le⟩ :=
    subcritical_barrier_rhs_le hN hp hq hq2 hM hm hC_η hR
  let A₀ : ℝ := K * (R ^ (-(q + 2)) + R ^ (-((q + 2) / (q - 1))))
  have hz_diff : ∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T, 0 < z x t →
      ContDiffAt ℝ 2 (fun y ↦ z y t) x ∧
      DifferentiableAt ℝ (z x) t ∧
      ∃ H : EuclideanSpace ℝ (Fin N),
        deriv (z x) t - Δ (fun y ↦ z y t) x + ⟪H, gradient (fun y ↦ z y t) x⟫_ℝ ≤
          -(c_ψ * z x t ^ ((q + 2) / 2)) + A₀ := fun x hx t ht hz ↦ by
    obtain ⟨_, _, hcd, hdt, H, hineq⟩ :=
      lz_diff_ineq_subcritical_critical hN hp hq hq2 hM hm hC_η hR hT hη_cd hη_rng hη_zero
        hη_g hη_d2 hu hu_bd hu_dt h_u_sign x hx t ht hz
    refine ⟨hcd, hdt, H, hineq.trans (add_le_add le_rfl hA₀_le)⟩
  have hbar := parabolic_bernstein_barrier_le hR hT
    (by linarith only [hq0] : 1 < (q + 2) / 2) hcψ hA₀ hz_cont hz_bdry hz_diff
  intro x hx t ht
  have hx_le : ‖x - x₀‖ ≤ R / 2 := by
    have : dist x x₀ < R / 2 := Metric.mem_ball.mp hx
    rw [dist_eq_norm] at this; exact this.le
  have hx_cb : x ∈ Metric.closedBall x₀ (3 * R / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hx_le, hR]
  have hx_ball : x ∈ Metric.ball x₀ R := hsub_ball hx_cb
  have hbar_xt := hbar x hx_cb t ht
  rw [show ((q + 2) / 2 - 1 : ℝ) = q / 2 by ring,
    show -(q / 2)⁻¹ = -(2 / q) by rw [inv_div]] at hbar_xt
  have ht_pow : t ^ (-(2 / q)) = (t ^ (-(1 / q))) ^ 2 := by
    rw [← Real.rpow_natCast (t ^ (-(1 / q))) 2, ← Real.rpow_mul ht.1.le]
    congr 1; push_cast; ring
  have hcψ_pos : 0 < c_ψ := by dsimp [c_ψ]; exact hcψ
  have hC_bd : 0 < C_bd := bernsteinBdConst_pos hN hq hM hC_η
  have hD₁_nn : 0 ≤ D₁ := by dsimp [D₁, K]; exact Real.rpow_nonneg (by positivity) _
  have hD₂_nn : 0 ≤ D₂ := by dsimp [D₂]; exact Real.rpow_nonneg (by positivity) _
  let X : ℝ := R⁻¹ + R ^ (-(1 / (q - 1)))
  let Y : ℝ := t ^ (-(1 / q))
  have ht0 : 0 < t := ht.1
  have hX_nn : 0 ≤ X := by dsimp [X]; positivity
  have hY_nn : 0 ≤ Y := by dsimp [Y]; exact Real.rpow_nonneg ht0.le _
  have hz_sq : z x t ≤ max D₁ D₂ * (X + Y) ^ 2 := by
    calc z x t ≤ D₁ * X ^ 2 + D₂ * Y ^ 2 := by
          rw [ht_pow] at hbar_xt
          dsimp only [D₁, D₂, X, Y, A₀, K, c_ψ, C_bd, γ] at hbar_xt hpow_le ⊢
          linarith only [hbar_xt, hpow_le]
      _ ≤ max D₁ D₂ * X ^ 2 + max D₁ D₂ * Y ^ 2 := by
          gcongr <;> first | exact le_max_left D₁ D₂ | exact le_max_right D₁ D₂
      _ = max D₁ D₂ * (X ^ 2 + Y ^ 2) := by ring
      _ ≤ max D₁ D₂ * (X ^ 2 + 2 * X * Y + Y ^ 2) := by
          have hxy : 0 ≤ 2 * X * Y := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith only [hxy]) (le_max_of_le_left hD₁_nn)
      _ = max D₁ D₂ * (X + Y) ^ 2 := by ring
  have hη1 : η x = 1 := hη_one x hx_le
  have hw_eq : ‖gradient (fun y ↦ v y t) x‖ ^ 2 = z x t := by dsimp [z]; rw [hη1, mul_one]
  have hgv_le : ‖gradient (fun y ↦ v y t) x‖ ≤ √(max D₁ D₂) * (X + Y) := by
    have hsq : ‖gradient (fun y ↦ v y t) x‖ ^ 2 ≤ (√(max D₁ D₂) * (X + Y)) ^ 2 := by
      rw [hw_eq, mul_pow, Real.sq_sqrt (le_max_of_le_left hD₁_nn)]
      exact hz_sq
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ √(max D₁ D₂) * (X + Y))]
    exact Real.sqrt_le_sqrt hsq
  calc ‖gradient (fun y ↦ u y t) x‖
      ≤ 2 * γ * m * ‖gradient (fun y ↦ v y t) x‖ := hu_grad_le x hx_ball t ht
    _ ≤ 2 * γ * m * (√(max D₁ D₂) * (X + Y)) := by gcongr
    _ = 2 * γ * m * √(max D₁ D₂) * (R⁻¹ + R ^ (-(1 / (q - 1))) + t ^ (-(1 / q))) := by ring

/-- Theorem `them:q<` (`main.tex:238-248`, `619-667`): for `p > 1` and `1 < q < 2p / (p + 1)`,
there exists `c = c(N, p, q) > 0` such that for any `M > 0`, there exists `C = C(N, M, p, q) > 0`
such that every nonnegative classical solution `u` of `\eqref{eq1}` on `Q_{T, R}` with
`u ≤ c M^{2 / (2p - (p + 1)q)}` and `u_t ≤ 0` satisfies
`|∇ u(x, t)| ≤ C (R⁻¹ + R^{-1/(q-1)} + t^{-1/q})` on `Q_{T, R/2}`. -/
theorem them_q_lt {N : ℕ} (hN : 0 < N) {p q : ℝ} (hp : 1 < p) (hq1 : 1 < q)
    (hq2 : q < 2 * p / (p + 1)) :
    ∃ c > 0, ∀ {M : ℝ}, 0 < M → ∃ C > 0, ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {R T : ℝ},
      0 < R → 0 < T → ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
        IsClassicalSemilinearGradientSolOn p q M (Metric.ball x₀ R) (Set.Ioo 0 T) u →
        (∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T,
          u x t ≤ c * M ^ (2 / (2 * p - (p + 1) * q))) →
        (∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T, deriv (u x) t ≤ 0) →
        ∀ x ∈ Metric.ball x₀ (R / 2), ∀ t ∈ Set.Ioo 0 T,
          ‖gradient (fun y ↦ u y t) x‖ ≤
            C * (R⁻¹ + R ^ (-(1 / (q - 1))) + t ^ (-(1 / q))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
  have hq_lt2 : q < 2 := hq2.trans (by rw [div_lt_iff₀ (by linarith only [hp])]; linarith only [hp])
  have hgap : 0 < 2 * p - (p + 1) * q := by
    have hmul := (lt_div_iff₀ (by linarith only [hp] : 0 < p + 1)).mp hq2
    linarith only [hmul]
  let c_base : ℝ := (q - 1) / (2 * (N : ℝ) * bernsteinC N p q)
  have hC_pos : 0 < bernsteinC N p q := bernsteinC_pos hN hp hq1
  have hc_base : 0 < c_base := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    dsimp [c_base]; positivity
  let expD : ℝ := (2 * p - (p + 1) * q) / (q - 1)
  have hexpD : 0 < expD := div_pos hgap hqm1
  let c : ℝ := c_base ^ expD⁻¹
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hc_base _
  refine ⟨c, hc_pos, fun {M} hM ↦ ?_⟩
  let m : ℝ := c * M ^ (2 / (2 * p - (p + 1) * q))
  have hm_pos : 0 < m := by positivity
  obtain ⟨C_η, hC_η, hcut⟩ := exists_bernstein_cutoff_uniform (N := N)
    (by positivity : 0 < 3 / (q + 2))
    (by rw [div_lt_one (by positivity)]; linarith only [hq1])
  let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
  let C_bd : ℝ := bernsteinBdConst N q M C_η
  let c_ψ : ℝ := (γ - 1) / 8 * (q - 1) * M * m ^ (q - 1)
  let K : ℝ := C_bd * (m ^ (-(2 * (q - 1) / q)) + M * m ^ (q - 1) + m ^ (-3 : ℝ))
  let D₁ : ℝ := (4 * K / c_ψ) ^ (2 / (q + 2))
  let D₂ : ℝ := (c_ψ / 2 * (q / 2)) ^ (-(2 / q))
  let C_out : ℝ := 2 * γ * m * √(max D₁ D₂)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hγ1 : 1 < γ := lt_add_of_pos_right 1 (div_pos hNp (by positivity))
  have hcψ_pos : 0 < c_ψ := by dsimp [c_ψ]; positivity
  have hC_bd_pos : 0 < C_bd := bernsteinBdConst_pos hN hq1 hM hC_η
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hD₁_pos : 0 < D₁ := by dsimp [D₁]; positivity
  have hD₂_pos : 0 < D₂ := by dsimp [D₂]; positivity
  have hC_out_pos : 0 < C_out := by
    have : 0 < √(max D₁ D₂) := Real.sqrt_pos.mpr (lt_max_of_lt_left hD₁_pos)
    dsimp [C_out]; positivity
  have hm_exp : m ^ expD = c_base * M ^ (2 / (q - 1)) := by
    dsimp only [m]
    rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hc_base.le,
      inv_mul_cancel₀ hexpD.ne', Real.rpow_one, ← Real.rpow_mul hM.le,
      show 2 / (2 * p - (p + 1) * q) * expD = 2 / (q - 1) by
        dsimp [expD]; field_simp [hgap.ne', hqm1.ne']]
  refine ⟨C_out, hC_out_pos, fun {x₀ R T} hR hT {u} hu hu_bd hu_dt ↦ ?_⟩
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_zero, _, hη_g, hη_d2⟩ := hcut x₀ hR
  have hu_nn := (isClassicalSemilinearGradientSolOn_iff.mp hu).2.1
  have h_u_sign : ∀ y ∈ Metric.ball x₀ R, ∀ s ∈ Set.Ioo 0 T,
      bernsteinC N p q * M ^ (-(2 / (q - 1))) * u y s ^ ((p - 1) * q / (q - 1)) -
        ((q - 1) / (2 * (N : ℝ))) * u y s ^ (2 * p) ≤ 0 := fun y hy s hs ↦ by
    have huy0 : 0 ≤ u y s := hu_nn y hy s hs
    rcases huy0.eq_or_lt with h0 | huy_pos
    · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
      simp
    · have hu_le : u y s ^ expD ≤ m ^ expD :=
        Real.rpow_le_rpow huy0 (hu_bd y hy s hs) hexpD.le
      rw [hm_exp] at hu_le
      have hc_le : bernsteinC N p q * M ^ (-(2 / (q - 1))) * u y s ^ expD ≤
          (q - 1) / (2 * (N : ℝ)) := by
        calc bernsteinC N p q * M ^ (-(2 / (q - 1))) * u y s ^ expD
            ≤ bernsteinC N p q * M ^ (-(2 / (q - 1))) * (c_base * M ^ (2 / (q - 1))) :=
              mul_le_mul_of_nonneg_left hu_le (by positivity)
          _ = bernsteinC N p q * c_base * (M ^ (-(2 / (q - 1))) * M ^ (2 / (q - 1))) := by ring
          _ = (q - 1) / (2 * (N : ℝ)) := by
              rw [← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero, mul_one]
              dsimp [c_base]; field_simp [hNp.ne', hC_pos.ne']
      have hpow_u : u y s ^ ((p - 1) * q / (q - 1)) = u y s ^ expD * u y s ^ (2 * p) := by
        rw [← Real.rpow_add huy_pos]
        congr 1; dsimp [expD]; field_simp [hqm1.ne']; ring
      rw [hpow_u, ← mul_assoc]
      have hmul := mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg huy0 (2 * p))
      linarith only [hmul]
  exact grad_bound_from_barrier hN hp hq1 hq_lt2 hM hm_pos hC_η hR hT hη_cd hη_rng hη_one
    hη_zero hη_g hη_d2 hu hu_bd hu_dt h_u_sign

/-- Theorem `them:liou<` (`main.tex:271-278`, `669-686`): for `p > 1` and
`1 < q < 2p / (p + 1)`, there exists `c = c(N, p, q) > 0` such that for any `M > 0`, every
nonnegative classical solution `u` of `\eqref{eq1}` on `ℝ^N × (-∞, 0)` satisfying
`u ≤ c M^{2 / (2p - (p + 1)q)}` and `u_t ≤ 0` vanishes identically. -/
theorem them_liou_lt {N : ℕ} (hN : 0 < N) {p q : ℝ} (hp : 1 < p) (hq1 : 1 < q)
    (hq2 : q < 2 * p / (p + 1)) :
    ∃ c > 0, ∀ {M : ℝ}, 0 < M → ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
      IsClassicalSemilinearGradientSolOn p q M Set.univ (Set.Iio 0) u →
      (∀ x, ∀ t < 0, u x t ≤ c * M ^ (2 / (2 * p - (p + 1) * q))) →
      (∀ x, ∀ t < 0, deriv (u x) t ≤ 0) →
      ∀ x, ∀ t < 0, u x t = 0 := by
  obtain ⟨c, hc, hq_est⟩ := them_q_lt hN hp hq1 hq2
  refine ⟨c, hc, fun {M} hM {u} hu hu_bd hu_dt ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hq_est hM
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
  have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin N), ∀ t < 0, gradient (fun y ↦ u y t) x = 0 := by
    intro x₀ t₀ ht₀
    let δ : ℝ := -t₀ / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith only [ht₀]
    have hbd_R : ∀ R : ℝ, 1 ≤ R → ‖gradient (fun y ↦ u y t₀) x₀‖ ≤
        C * (R⁻¹ + R ^ (-(1 / (q - 1))) + R ^ (-(1 / q))) := fun R hR1 ↦ by
      have hR : 0 < R := lt_of_lt_of_le one_pos hR1
      let T : ℝ := R + δ
      have hT : 0 < T := by positivity
      let t_base : ℝ := t₀ - R
      let U : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ u (x₀ + y) (t_base + s)
      have hmapΩ : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, x₀ + y ∈ Set.univ :=
        fun _ _ ↦ Set.mem_univ _
      have hmapI : ∀ s ∈ Set.Ioo 0 T, t_base + s ∈ Set.Iio 0 := fun s hs ↦ by
        change t₀ - R + s < 0
        have : s < R + (-t₀ / 2) := hs.2
        linarith only [this, ht₀]
      have hU_sol := hu.translate Metric.isOpen_ball isOpen_Ioo x₀ t_base hmapΩ hmapI
      have hU_bd : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, ∀ s ∈ Set.Ioo 0 T,
          U y s ≤ c * M ^ (2 / (2 * p - (p + 1) * q)) := fun y hy s hs ↦
        hu_bd (x₀ + y) (t_base + s) (hmapI s hs)
      have hU_dt : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, ∀ s ∈ Set.Ioo 0 T,
          deriv (U y) s ≤ 0 := fun y hy s hs ↦ by
        have hcomp : deriv (U y) s = deriv (u (x₀ + y)) (t_base + s) := by
          have hs_mem : t_base + s ∈ Set.Iio 0 := hmapI s hs
          have hud := ((((isClassicalC21On_def.mp
            (isClassicalSemilinearGradientSolOn_iff.mp hu).1).2.2.2.1 (x₀ + y)
              (Set.mem_univ _)).differentiableOn one_ne_zero) (t_base + s) hs_mem
            ).differentiableAt (isOpen_Iio.mem_nhds hs_mem)
          have h1 := hud.hasDerivAt.comp s ((hasDerivAt_id s).const_add t_base)
          simpa [U, Function.comp_def] using h1.deriv
        rw [hcomp]
        exact hu_dt (x₀ + y) (t_base + s) (hmapI s hs)
      have hR_half : (0 : EuclideanSpace ℝ (Fin N)) ∈ Metric.ball 0 (R / 2) :=
        Metric.mem_ball_self (half_pos hR)
      have hR_Ioo : R ∈ Set.Ioo 0 T := ⟨hR, by dsimp [T]; linarith only [hδ]⟩
      have hU_grad := hbd hR hT hU_sol hU_bd hU_dt 0 hR_half R hR_Ioo
      have hgrad_eq : gradient (fun y ↦ U y R) 0 = gradient (fun y ↦ u y t₀) x₀ := by
        have ht_eq : t_base + R = t₀ := by dsimp [t_base]; ring
        have hev : (fun y ↦ U y R) = (fun y ↦ u y t₀) ∘ (fun y ↦ x₀ + y) := by
          ext y; simp [U, ht_eq]
        rw [hev]
        have hu_diff : DifferentiableAt ℝ (fun y ↦ u y t₀) x₀ :=
          (((isClassicalC21On_def.mp (isClassicalSemilinearGradientSolOn_iff.mp hu).1).2.2.1
            t₀ ht₀).contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt
              (by decide)
        have hu_diff' : HasFDerivAt (fun y ↦ u y t₀) (fderiv ℝ (fun y ↦ u y t₀) x₀)
            (x₀ + 0) := by
          rw [add_zero]; exact hu_diff.hasFDerivAt
        have hfd := (hu_diff'.comp (0 : EuclideanSpace ℝ (Fin N))
          ((hasFDerivAt_id (𝕜 := ℝ) 0).const_add x₀)).fderiv
        have hcomp : (fderiv ℝ (fun y ↦ u y t₀) x₀).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) =
            fderiv ℝ (fun y ↦ u y t₀) x₀ := ContinuousLinearMap.comp_id _
        rw [gradient, hfd, hcomp, ← gradient]
      rwa [hgrad_eq] at hU_grad
    have htend : Tendsto (fun R : ℝ ↦ C * (R⁻¹ + R ^ (-(1 / (q - 1))) + R ^ (-(1 / q))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h2 : Tendsto (fun R : ℝ ↦ R ^ (-(1 / (q - 1)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by positivity)
      have h3 : Tendsto (fun R : ℝ ↦ R ^ (-(1 / q))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by positivity)
      simpa using tendsto_const_nhds.mul ((h1.add h2).add h3)
    have hnorm_le : ‖gradient (fun y ↦ u y t₀) x₀‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend
        (eventually_ge_atTop 1 |>.mono fun R hR ↦ hbd_R R hR)
    exact norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _))
  intro x t ht
  have hc21 := isClassicalC21On_def.mp (isClassicalSemilinearGradientSolOn_iff.mp hu).1
  have hu_nn := (isClassicalSemilinearGradientSolOn_iff.mp hu).2.1 x (Set.mem_univ _) t ht
  have hpde := (isClassicalSemilinearGradientSolOn_iff.mp hu).2.2 x (Set.mem_univ _) t ht
  have hΔ0 : Δ (fun y ↦ u y t) x = 0 := by
    have hf1 : fderiv ℝ (fun y ↦ u y t) = fun _ ↦ 0 := funext fun y ↦ by
      rw [← _root_.toDual_gradient (f := fun z ↦ u z t) (x := y), hgrad0 y t ht, map_zero]
    rw [TauCeti.laplacian_eq_traceL, hf1,
      (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) x).fderiv]
    simp
  rw [hΔ0, hgrad0 x t ht, sub_zero, norm_zero, Real.zero_rpow hq0.ne', mul_zero, add_zero] at hpde
  have hp_le : u x t ^ p ≤ 0 := hpde ▸ hu_dt x t ht
  by_contra hne
  have hpos : 0 < u x t := lt_of_le_of_ne hu_nn (Ne.symm hne)
  exact not_lt.mpr hp_le (Real.rpow_pos_of_pos hpos p)

/-- Theorem `them:q=` (`main.tex:283-296`, `688-717`): for `p > 1`, `q = 2p / (p + 1)`, and
`M ≥ criticalCouplingM0 N p`, there exists `C = C(N, M, p) > 0` such that for any `b ≥ 1` and
every nonnegative classical solution `u` of `\eqref{eq1}` on `Q_{T, R}` satisfying `u ≤ b` and
`u_t ≤ 0`, `|∇ u(x, t)| ≤ C b (R⁻¹ + R^{-(p+1)/(p-1)} + t^{-(p+1)/(2p)})` on `Q_{T, R/2}`. -/
theorem them_q_eq {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) {M : ℝ}
    (hM0 : criticalCouplingM0 N p ≤ M) :
    let q : ℝ := 2 * p / (p + 1)
    ∃ C > 0, ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {b R T : ℝ},
      1 ≤ b → 0 < R → 0 < T → ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
        IsClassicalSemilinearGradientSolOn p q M (Metric.ball x₀ R) (Set.Ioo 0 T) u →
        (∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T, u x t ≤ b) →
        (∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T, deriv (u x) t ≤ 0) →
        ∀ x ∈ Metric.ball x₀ (R / 2), ∀ t ∈ Set.Ioo 0 T,
          ‖gradient (fun y ↦ u y t) x‖ ≤
            C * b * (R⁻¹ + R ^ (-((p + 1) / (p - 1))) + t ^ (-((p + 1) / (2 * p)))) := by
  intro q
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1p : 0 < p + 1 := by linarith only [hp]
  have hq1 : 1 < q := by
    dsimp [q]; simpa [criticalGradExponent_def] using criticalGradExponent_gt_one hp
  have hq2 : q < 2 := by
    dsimp [q]; simpa [criticalGradExponent_def] using criticalGradExponent_lt_two hp
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
  have hM : 0 < M := lt_of_lt_of_le (criticalCouplingM0_pos hN hp) hM0
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hC_pos : 0 < bernsteinC N p q := bernsteinC_pos hN hp hq1
  have h_M0_pow : 2 * (N : ℝ) * bernsteinC N p q / (q - 1) ≤ M ^ (2 / (q - 1)) := by
    have heq := bernsteinC_critical_eq_M0 hN hp
    dsimp only at heq
    have hpow := Real.rpow_le_rpow (criticalCouplingM0_pos hN hp).le hM0
      (show 0 ≤ 2 / (q - 1) by positivity)
    rw [← heq, ← Real.rpow_mul (by positivity),
      show (q - 1) / 2 * (2 / (q - 1)) = 1 by field_simp [hqm1.ne'], Real.rpow_one] at hpow
    exact hpow
  have h_coef_crit : bernsteinC N p q * M ^ (-(2 / (q - 1))) ≤ (q - 1) / (2 * (N : ℝ)) := by
    have hpos_Mpow : 0 < M ^ (2 / (q - 1)) := Real.rpow_pos_of_pos hM _
    rw [Real.rpow_neg hM.le, ← div_eq_mul_inv, div_le_div_iff₀ hpos_Mpow (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left h_M0_pow hqm1.le
    rw [mul_div_cancel₀ _ hqm1.ne'] at h1
    linarith only [h1]
  have hexp_eq : (p - 1) * q / (q - 1) = 2 * p := by
    have hq1_eq : q - 1 = (p - 1) / (p + 1) := by dsimp [q]; field_simp [hp1p.ne']; ring
    dsimp [q] at hq1_eq ⊢
    rw [hq1_eq]
    field_simp [hp1.ne', hp1p.ne']
  obtain ⟨C_η, hC_η, hcut⟩ := exists_bernstein_cutoff_uniform (N := N)
    (by positivity : 0 < 3 / (q + 2))
    (by rw [div_lt_one (by positivity)]; linarith only [hq1])
  let γ : ℝ := 1 + (N : ℝ) / (3 * (q - 1))
  let C_bd : ℝ := bernsteinBdConst N q M C_η
  let c_ψ0 : ℝ := (γ - 1) / 8 * (q - 1) * M
  let K0 : ℝ := C_bd * (2 + M)
  let D₁0 : ℝ := (4 * K0 / c_ψ0) ^ (2 / (q + 2))
  let D₂0 : ℝ := (c_ψ0 / 2 * (q / 2)) ^ (-(2 / q))
  let C_out : ℝ := 2 * γ * √(max D₁0 D₂0)
  have hγ1 : 1 < γ := lt_add_of_pos_right 1 (div_pos hNp (by positivity))
  have hcψ0 : 0 < c_ψ0 := by dsimp [c_ψ0]; positivity
  have hC_bd : 0 < C_bd := bernsteinBdConst_pos hN hq1 hM hC_η
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have hD₁0 : 0 < D₁0 := by dsimp [D₁0]; positivity
  have hC_out : 0 < C_out := by
    have : 0 < √(max D₁0 D₂0) := Real.sqrt_pos.mpr (lt_max_of_lt_left hD₁0)
    dsimp [C_out]; positivity
  refine ⟨C_out, hC_out, fun {x₀ b R T} hb1 hR hT {u} hu hu_bd hu_dt ↦ ?_⟩
  have hb_pos : 0 < b := lt_of_lt_of_le one_pos hb1
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_zero, _, hη_g, hη_d2⟩ := hcut x₀ hR
  have hu_nn := (isClassicalSemilinearGradientSolOn_iff.mp hu).2.1
  have h_u_sign : ∀ y ∈ Metric.ball x₀ R, ∀ s ∈ Set.Ioo 0 T,
      bernsteinC N p q * M ^ (-(2 / (q - 1))) * u y s ^ ((p - 1) * q / (q - 1)) -
        ((q - 1) / (2 * (N : ℝ))) * u y s ^ (2 * p) ≤ 0 := fun y hy s hs ↦ by
    rw [hexp_eq]
    have h1 := mul_le_mul_of_nonneg_right h_coef_crit
      (Real.rpow_nonneg (hu_nn y hy s hs) (2 * p))
    linarith only [h1]
  have hraw := grad_bound_from_barrier hN hp hq1 hq2 hM hb_pos hC_η hR hT hη_cd hη_rng hη_one
    hη_zero hη_g hη_d2 hu hu_bd hu_dt h_u_sign
  dsimp only at hraw
  have hb_pow_ge1 : 1 ≤ b ^ (q - 1) := Real.one_le_rpow hb1 hqm1.le
  have hb_le1 : b ^ (-(2 * (q - 1) / q)) ≤ b ^ (q - 1) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by
      have : 0 ≤ 2 * (q - 1) / q := by positivity
      linarith only [this, hqm1])
  have hb_le2 : b ^ (-3 : ℝ) ≤ b ^ (q - 1) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by linarith only [hqm1])
  have hK_le : C_bd * (b ^ (-(2 * (q - 1) / q)) + M * b ^ (q - 1) + b ^ (-3 : ℝ)) ≤
      K0 * b ^ (q - 1) := by
    have hsum : b ^ (-(2 * (q - 1) / q)) + M * b ^ (q - 1) + b ^ (-3 : ℝ) ≤
        (2 + M) * b ^ (q - 1) := by
      linarith only [hb_le1, hb_le2]
    exact (mul_le_mul_of_nonneg_left hsum hC_bd.le).trans_eq (by dsimp [K0]; ring)
  have hD₁_le : (4 * (C_bd * (b ^ (-(2 * (q - 1) / q)) + M * b ^ (q - 1) + b ^ (-3 : ℝ))) /
        ((γ - 1) / 8 * (q - 1) * M * b ^ (q - 1))) ^ (2 / (q + 2)) ≤ D₁0 := by
    have hdiv_le : 4 * (C_bd * (b ^ (-(2 * (q - 1) / q)) + M * b ^ (q - 1) + b ^ (-3 : ℝ))) /
          ((γ - 1) / 8 * (q - 1) * M * b ^ (q - 1)) ≤
        4 * K0 / c_ψ0 := by
      have hnum : 4 * (C_bd * (b ^ (-(2 * (q - 1) / q)) + M * b ^ (q - 1) + b ^ (-3 : ℝ))) ≤
          (4 * K0) * b ^ (q - 1) := by linarith only [hK_le]
      have hden_eq : (γ - 1) / 8 * (q - 1) * M * b ^ (q - 1) = c_ψ0 * b ^ (q - 1) := rfl
      rw [hden_eq, div_le_div_iff₀ (by positivity) hcψ0]
      nlinarith [mul_le_mul_of_nonneg_right hnum hcψ0.le]
    exact Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
  have hD₂_le : ((γ - 1) / 8 * (q - 1) * M * b ^ (q - 1) / 2 * (q / 2)) ^ (-(2 / q)) ≤
      D₂0 := by
    have hmul_ge : c_ψ0 / 2 * (q / 2) ≤
        (γ - 1) / 8 * (q - 1) * M * b ^ (q - 1) / 2 * (q / 2) := by
      have heq : (γ - 1) / 8 * (q - 1) * M * b ^ (q - 1) / 2 * (q / 2) =
          (c_ψ0 / 2 * (q / 2)) * b ^ (q - 1) := by dsimp [c_ψ0]; ring
      rw [heq]
      exact le_mul_of_one_le_right (by positivity) hb_pow_ge1
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hmul_ge (neg_nonpos.mpr (by positivity))
  have hsqrt_le : √(max ((4 * (C_bd * (b ^ (-(2 * (q - 1) / q)) + M * b ^ (q - 1) +
        b ^ (-3 : ℝ))) / ((γ - 1) / 8 * (q - 1) * M * b ^ (q - 1))) ^ (2 / (q + 2)))
        (((γ - 1) / 8 * (q - 1) * M * b ^ (q - 1) / 2 * (q / 2)) ^ (-(2 / q)))) ≤
      √(max D₁0 D₂0) :=
    Real.sqrt_le_sqrt (max_le_max hD₁_le hD₂_le)
  have hq1_inv : 1 / (q - 1) = (p + 1) / (p - 1) := by
    have hq1_eq : q - 1 = (p - 1) / (p + 1) := by dsimp [q]; field_simp [hp1p.ne']; ring
    rw [hq1_eq, one_div_div]
  have hq_inv : 1 / q = (p + 1) / (2 * p) := by
    dsimp [q]; field_simp [hp0.ne', hp1p.ne']
  intro x hx t ht
  have hraw_xt := hraw x hx t ht
  rw [hq1_inv, hq_inv] at hraw_xt
  refine hraw_xt.trans ?_
  have hcoef_le : 2 * γ * b * √(max ((4 * (C_bd * (b ^ (-(2 * (q - 1) / q)) + M * b ^ (q - 1) +
        b ^ (-3 : ℝ))) / ((γ - 1) / 8 * (q - 1) * M * b ^ (q - 1))) ^ (2 / (q + 2)))
        (((γ - 1) / 8 * (q - 1) * M * b ^ (q - 1) / 2 * (q / 2)) ^ (-(2 / q)))) ≤
      C_out * b := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * γ * b)
    refine hmul.trans_eq ?_; dsimp [C_out]; ring
  exact mul_le_mul_of_nonneg_right hcoef_le
    (add_nonneg (add_nonneg (inv_nonneg.mpr hR.le) (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg ht.1.le _))

/-- Theorem `them:liou=` (`main.tex:301-307`, `720-733`): for `p > 1`, `q = 2p / (p + 1)`, and
`M ≥ criticalCouplingM0 N p`, every nonnegative classical solution `u` of `\eqref{eq1}` on
`ℝ^N × (-∞, 0)` satisfying `u_t ≤ 0` and `u(x, t) = o(|x| + |t|^{(p+1)/(2p)})` as
`|x| + |t|^{(p+1)/(2p)} → ∞` vanishes identically. -/
theorem them_liou_eq {N : ℕ} (hN : 0 < N) {p M : ℝ} (hp : 1 < p)
    (hM0 : criticalCouplingM0 N p ≤ M) {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M Set.univ (Set.Iio 0) u)
    (hu_dt : ∀ x, ∀ t < 0, deriv (u x) t ≤ 0)
    (ho : ∀ ε > 0, ∃ A > 0, ∀ x : EuclideanSpace ℝ (Fin N), ∀ t < 0,
      A ≤ ‖x‖ + |t| ^ ((p + 1) / (2 * p)) → u x t ≤ ε * (‖x‖ + |t| ^ ((p + 1) / (2 * p)))) :
    ∀ x, ∀ t < 0, u x t = 0 := by
  obtain ⟨C, hC, hbd⟩ := them_q_eq hN hp hM0
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1p : 0 < p + 1 := by linarith only [hp]
  have hα_pos : 0 < (p + 1) / (2 * p) := div_pos hp1p (by positivity)
  have hβ_pos : 0 < 2 * p / (p + 1) := div_pos (by positivity) hp1p
  have hcrit_gt1 : 1 ≤ (p + 1) / (p - 1) := (one_le_div hp1).mpr (by linarith only [hp])
  have hc21 := isClassicalC21On_def.mp (isClassicalSemilinearGradientSolOn_iff.mp hu).1
  have hu_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ u z.1 z.2)
      (Set.univ ×ˢ Set.Iio 0) := hc21.2.2.2.2.1
  have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin N), ∀ t < 0, gradient (fun y ↦ u y t) x = 0 := by
    intro x₀ t₀ ht₀
    let δ : ℝ := -t₀ / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith only [ht₀]
    have hnorm_lt : ∀ ε > 0, ‖gradient (fun y ↦ u y t₀) x₀‖ ≤ 9 * C * ε := fun ε hε ↦ by
      obtain ⟨A, hA_pos, hA⟩ := ho ε hε
      let K_cpt : Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) A ×ˢ
          Set.Icc (-(A ^ (2 * p / (p + 1)))) (t₀ / 2)
      have hK_cpt : IsCompact K_cpt :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) A).prod isCompact_Icc
      have hK_sub : K_cpt ⊆ Set.univ ×ˢ Set.Iio 0 := fun z hz ↦
        ⟨Set.mem_univ _, hz.2.2.trans_lt (by linarith only [ht₀])⟩
      have hbdd_K : ∃ M_A : ℝ, 1 ≤ M_A ∧ ∀ z ∈ K_cpt, u z.1 z.2 ≤ M_A := by
        by_cases hne : K_cpt.Nonempty
        · obtain ⟨z_m, -, hz_m⟩ := hK_cpt.exists_isMaxOn hne (hu_cont.mono hK_sub)
          exact ⟨max (u z_m.1 z_m.2) 1, le_max_right _ _,
            fun z hz ↦ (hz_m hz).trans (le_max_left _ _)⟩
        · exact ⟨1, le_rfl, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩
      obtain ⟨M_A, hMA1, hMA⟩ := hbdd_K
      have h_est_R : ∀ R : ℝ, 1 ≤ R →
          ‖gradient (fun y ↦ u y t₀) x₀‖ ≤
            3 * C * max M_A (ε * (‖x₀‖ + R + (|t₀| + R ^ (2 * p / (p + 1)) + δ) ^
              ((p + 1) / (2 * p)))) * R⁻¹ := fun R hR1 ↦ by
        have hR : 0 < R := lt_of_lt_of_le one_pos hR1
        let T_ev : ℝ := R ^ (2 * p / (p + 1))
        have hT_ev : 0 < T_ev := Real.rpow_pos_of_pos hR _
        let T : ℝ := T_ev + δ
        have hT : 0 < T := by positivity
        let t_base : ℝ := t₀ - T_ev
        let U : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ u (x₀ + y) (t_base + s)
        have hmapΩ : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, x₀ + y ∈ Set.univ :=
          fun _ _ ↦ Set.mem_univ _
        have hmapI : ∀ s ∈ Set.Ioo 0 T, t_base + s ∈ Set.Iio 0 := fun s hs ↦ by
          change t₀ - T_ev + s < 0
          have : s < T_ev + (-t₀ / 2) := hs.2
          linarith only [this, ht₀]
        have hU_sol := hu.translate Metric.isOpen_ball isOpen_Ioo x₀ t_base hmapΩ hmapI
        let b : ℝ := max M_A
          (ε * (‖x₀‖ + R + (|t₀| + R ^ (2 * p / (p + 1)) + δ) ^ ((p + 1) / (2 * p))))
        have hb1 : 1 ≤ b := le_max_of_le_left hMA1
        have hU_bd : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, ∀ s ∈ Set.Ioo 0 T,
            U y s ≤ b := fun y hy s hs ↦ by
          have hy_norm : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
          have hx_y : ‖x₀ + y‖ ≤ ‖x₀‖ + R := (norm_add_le x₀ y).trans (by linarith only [hy_norm])
          have hts_lt : t_base + s ≤ t₀ / 2 := by
            have : s < T_ev + (-t₀ / 2) := hs.2
            dsimp [t_base]; linarith only [this, ht₀]
          have hts_abs : |t_base + s| ≤ |t₀| + R ^ (2 * p / (p + 1)) + δ := by
            have h1 : t_base + s < |t₀| + T_ev + δ := by
              linarith only [hts_lt, hT_ev, hδ, ht₀, abs_nonneg t₀]
            have h2 : -(|t₀| + T_ev + δ) < t_base + s := by
              have := neg_abs_le t₀
              have hs0 := hs.1
              dsimp [t_base]
              linarith only [this, hs0, hδ]
            exact (abs_lt.mpr ⟨h2, h1⟩).le
          by_cases hbig : A ≤ ‖x₀ + y‖ + |t_base + s| ^ ((p + 1) / (2 * p))
          · have h1 := hA (x₀ + y) (t_base + s) (hmapI s hs) hbig
            have h2 : ‖x₀ + y‖ + |t_base + s| ^ ((p + 1) / (2 * p)) ≤
                ‖x₀‖ + R + (|t₀| + R ^ (2 * p / (p + 1)) + δ) ^ ((p + 1) / (2 * p)) :=
              add_le_add hx_y (Real.rpow_le_rpow (abs_nonneg _) hts_abs hα_pos.le)
            exact (h1.trans (mul_le_mul_of_nonneg_left h2 hε.le)).trans (le_max_right _ _)
          · push Not at hbig
            have hx_A : x₀ + y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) A := by
              rw [Metric.mem_closedBall, dist_zero_right]
              linarith only [hbig, Real.rpow_nonneg (abs_nonneg (t_base + s)) ((p + 1) / (2 * p))]
            have ht_absA : |t_base + s| ^ ((p + 1) / (2 * p)) ≤ A := by
              linarith only [hbig, norm_nonneg (x₀ + y)]
            have ht_A : |t_base + s| ≤ A ^ (2 * p / (p + 1)) := by
              have hpow := Real.rpow_le_rpow (by positivity) ht_absA hβ_pos.le
              rw [← Real.rpow_mul (abs_nonneg _),
                show (p + 1) / (2 * p) * (2 * p / (p + 1)) = 1 by
                  field_simp [hp0.ne', hp1p.ne'],
                Real.rpow_one] at hpow
              exact hpow
            have hmemK : (x₀ + y, t_base + s) ∈ K_cpt :=
              ⟨hx_A, (neg_le_of_abs_le ht_A).trans' (le_refl _), hts_lt⟩
            exact (hMA _ hmemK).trans (le_max_left _ _)
        have hU_dt : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, ∀ s ∈ Set.Ioo 0 T,
            deriv (U y) s ≤ 0 := fun y hy s hs ↦ by
          have hs_mem : t_base + s ∈ Set.Iio 0 := hmapI s hs
          have hud := (hc21.2.2.2.1 (x₀ + y) (Set.mem_univ _)).differentiableOn one_ne_zero
            (t_base + s) hs_mem |>.differentiableAt (isOpen_Iio.mem_nhds hs_mem)
          have hcomp : deriv (U y) s = deriv (u (x₀ + y)) (t_base + s) := by
            simpa [U, Function.comp_def] using
              (hud.hasDerivAt.comp s ((hasDerivAt_id s).const_add t_base)).deriv
          rw [hcomp]
          exact hu_dt (x₀ + y) (t_base + s) hs_mem
        have hR_half : (0 : EuclideanSpace ℝ (Fin N)) ∈ Metric.ball 0 (R / 2) :=
          Metric.mem_ball_self (half_pos hR)
        have hT_Ioo : T_ev ∈ Set.Ioo 0 T := ⟨hT_ev, by dsimp [T]; linarith only [hδ]⟩
        have hU_grad := hbd hb1 hR hT hU_sol hU_bd hU_dt 0 hR_half T_ev hT_Ioo
        have hgrad_eq : gradient (fun y ↦ U y T_ev) 0 = gradient (fun y ↦ u y t₀) x₀ := by
          have ht_eq : t_base + T_ev = t₀ := by dsimp [t_base]; ring
          have hev : (fun y ↦ U y T_ev) = (fun y ↦ u y t₀) ∘ (fun y ↦ x₀ + y) := by
            ext y; simp [U, ht_eq]
          rw [hev]
          have hu_diff : DifferentiableAt ℝ (fun y ↦ u y t₀) x₀ :=
            ((hc21.2.2.1 t₀ ht₀).contDiffAt
              (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by decide)
          have hu_diff' : HasFDerivAt (fun y ↦ u y t₀) (fderiv ℝ (fun y ↦ u y t₀) x₀)
              (x₀ + 0) := by
            rw [add_zero]; exact hu_diff.hasFDerivAt
          have hfd := (hu_diff'.comp (0 : EuclideanSpace ℝ (Fin N))
            ((hasFDerivAt_id (𝕜 := ℝ) 0).const_add x₀)).fderiv
          have hcomp : (fderiv ℝ (fun y ↦ u y t₀) x₀).comp
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) =
              fderiv ℝ (fun y ↦ u y t₀) x₀ := ContinuousLinearMap.comp_id _
          rw [gradient, hfd, hcomp, ← gradient]
        rw [hgrad_eq] at hU_grad
        have hR_crit : R ^ (-((p + 1) / (p - 1))) ≤ R⁻¹ := by
          rw [← Real.rpow_neg_one R]
          exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith only [hcrit_gt1])
        have hT_crit : T_ev ^ (-((p + 1) / (2 * p))) = R⁻¹ := by
          dsimp only [T_ev]
          rw [← Real.rpow_mul hR.le,
            show 2 * p / (p + 1) * -((p + 1) / (2 * p)) = -1 by
              field_simp [hp0.ne', hp1p.ne'],
            Real.rpow_neg_one]
        have hsum_R : R⁻¹ + R ^ (-((p + 1) / (p - 1))) + T_ev ^ (-((p + 1) / (2 * p))) ≤
            3 * R⁻¹ := by
          linarith only [hR_crit, hT_crit]
        have hCb : 0 ≤ C * b := mul_nonneg hC.le (by linarith only [hb1])
        calc ‖gradient (fun y ↦ u y t₀) x₀‖
            ≤ C * b * (R⁻¹ + R ^ (-((p + 1) / (p - 1))) + T_ev ^ (-((p + 1) / (2 * p)))) :=
              hU_grad
          _ ≤ C * b * (3 * R⁻¹) := mul_le_mul_of_nonneg_left hsum_R hCb
          _ = 3 * C * b * R⁻¹ := by ring
      have h_lim_t : Tendsto (fun R : ℝ ↦
          (|t₀| + R ^ (2 * p / (p + 1)) + δ) ^ ((p + 1) / (2 * p)) * R⁻¹) atTop (𝓝 1) := by
        have hpow_R : ∀ {R : ℝ}, 1 ≤ R →
            (|t₀| + R ^ (2 * p / (p + 1)) + δ) ^ ((p + 1) / (2 * p)) * R⁻¹ =
              ((|t₀| + δ) * R ^ (-(2 * p / (p + 1))) + 1) ^ ((p + 1) / (2 * p)) := by
          intro R hR1
          have hR : 0 < R := lt_of_lt_of_le one_pos hR1
          have heq1 : (|t₀| + R ^ (2 * p / (p + 1)) + δ) * R ^ (-(2 * p / (p + 1))) =
              (|t₀| + δ) * R ^ (-(2 * p / (p + 1))) + 1 := by
            rw [add_mul, add_mul, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
            ring
          have hpow1 : R⁻¹ = (R ^ (-(2 * p / (p + 1)))) ^ ((p + 1) / (2 * p)) := by
            rw [← Real.rpow_mul hR.le,
              show -(2 * p / (p + 1)) * ((p + 1) / (2 * p)) = -1 by
                field_simp [hp0.ne', hp1p.ne'],
              Real.rpow_neg_one]
          rw [hpow1, ← Real.mul_rpow (by positivity) (by positivity), heq1]
        have h_base : Tendsto (fun R : ℝ ↦ (|t₀| + δ) * R ^ (-(2 * p / (p + 1))) + 1)
            atTop (𝓝 (0 + 1)) := by
          simpa using ((tendsto_const_nhds (x := |t₀| + δ)).mul
            (tendsto_rpow_neg_atTop hβ_pos)).add (tendsto_const_nhds (x := (1 : ℝ)))
        have h_rpow : Tendsto (fun R : ℝ ↦
            ((|t₀| + δ) * R ^ (-(2 * p / (p + 1))) + 1) ^ ((p + 1) / (2 * p))) atTop (𝓝 1) := by
          simpa using h_base.rpow tendsto_const_nhds (Or.inl (by norm_num : (0 + 1 : ℝ) ≠ 0))
        exact h_rpow.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ (hpow_R hR).symm)
      have h_lim_rhs : Tendsto (fun R : ℝ ↦
          3 * C * max M_A (ε * (‖x₀‖ + R + (|t₀| + R ^ (2 * p / (p + 1)) + δ) ^
            ((p + 1) / (2 * p)))) * R⁻¹) atTop (𝓝 (3 * C * (2 * ε))) := by
        have h_in : Tendsto (fun R : ℝ ↦
            ε * (‖x₀‖ * R⁻¹ + 1 + (|t₀| + R ^ (2 * p / (p + 1)) + δ) ^
              ((p + 1) / (2 * p)) * R⁻¹)) atTop (𝓝 (ε * (0 + 1 + 1))) := by
          simpa using (tendsto_const_nhds (x := ε)).mul
            ((((tendsto_const_nhds (x := ‖x₀‖)).mul tendsto_inv_atTop_zero).add
              (tendsto_const_nhds (x := (1 : ℝ)))).add h_lim_t)
        have h_max : Tendsto (fun R : ℝ ↦
            max (M_A * R⁻¹) (ε * (‖x₀‖ * R⁻¹ + 1 +
              (|t₀| + R ^ (2 * p / (p + 1)) + δ) ^ ((p + 1) / (2 * p)) * R⁻¹)))
            atTop (𝓝 (max 0 (ε * (0 + 1 + 1)))) := by
          simpa using ((tendsto_const_nhds (x := M_A)).mul tendsto_inv_atTop_zero).max h_in
        have h_max_val : max (0 : ℝ) (ε * (0 + 1 + 1)) = 2 * ε := by
          rw [max_eq_right (by positivity)]; ring
        rw [h_max_val] at h_max
        refine (tendsto_const_nhds.mul h_max).congr'
          ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_)
        have hR : 0 < R := lt_of_lt_of_le one_pos hR
        dsimp only
        rw [mul_assoc (3 * C)]
        congr 1
        rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr hR.le)]
        congr 1; field_simp [hR.ne']
      have h_le : ‖gradient (fun y ↦ u y t₀) x₀‖ ≤ 3 * C * (2 * ε) :=
        le_of_tendsto_of_tendsto tendsto_const_nhds h_lim_rhs
          ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ h_est_R R hR)
      have hce : 0 < C * ε := mul_pos hC hε
      linarith only [h_le, hce]
    have hnorm0 : ‖gradient (fun y ↦ u y t₀) x₀‖ ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε ↦ by
        calc ‖gradient (fun y ↦ u y t₀) x₀‖ ≤ 9 * C * (ε / (9 * C)) :=
              hnorm_lt (ε / (9 * C)) (div_pos hε (by positivity))
          _ = ε := by field_simp [hC.ne']
          _ = 0 + ε := (zero_add ε).symm
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  intro x t ht
  have hu_nn := (isClassicalSemilinearGradientSolOn_iff.mp hu).2.1 x (Set.mem_univ _) t ht
  have hpde := (isClassicalSemilinearGradientSolOn_iff.mp hu).2.2 x (Set.mem_univ _) t ht
  have hΔ0 : Δ (fun y ↦ u y t) x = 0 := by
    have hf1 : fderiv ℝ (fun y ↦ u y t) = fun _ ↦ 0 := funext fun y ↦ by
      rw [← _root_.toDual_gradient (f := fun z ↦ u z t) (x := y), hgrad0 y t ht, map_zero]
    rw [TauCeti.laplacian_eq_traceL, hf1,
      (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) x).fderiv]
    simp
  rw [hΔ0, hgrad0 x t ht, sub_zero, norm_zero,
    Real.zero_rpow (by positivity : (0 : ℝ) < 2 * p / (p + 1)).ne',
    mul_zero, add_zero] at hpde
  have hp_le : u x t ^ p ≤ 0 := hpde ▸ hu_dt x t ht
  by_contra hne
  have hpos : 0 < u x t := lt_of_le_of_ne hu_nn (Ne.symm hne)
  exact not_lt.mpr hp_le (Real.rpow_pos_of_pos hpos p)

/-- Particular bounded case of Theorem `them:liou=` (`main.tex:306`): any bounded nonnegative
time-decreasing classical solution of `\eqref{eq1}` on `ℝ^N × (-∞, 0)` for `q = 2p / (p + 1)` and
`M ≥ criticalCouplingM0 N p` vanishes identically. -/
theorem them_liou_eq_bounded {N : ℕ} (hN : 0 < N) {p M B : ℝ} (hp : 1 < p)
    (hM0 : criticalCouplingM0 N p ≤ M) {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M Set.univ (Set.Iio 0) u)
    (hu_dt : ∀ x, ∀ t < 0, deriv (u x) t ≤ 0)
    (hu_bd : ∀ x, ∀ t < 0, u x t ≤ B) :
    ∀ x, ∀ t < 0, u x t = 0 := by
  refine them_liou_eq hN hp hM0 hu hu_dt fun ε hε ↦ ⟨max B 1 / ε + 1, by positivity, ?_⟩
  intro x t ht hA
  have hB1 : B ≤ max B 1 := le_max_left _ _
  have h1 : max B 1 / ε ≤ ‖x‖ + |t| ^ ((p + 1) / (2 * p)) := by linarith only [hA]
  have h2 : max B 1 ≤ ε * (‖x‖ + |t| ^ ((p + 1) / (2 * p))) := (div_le_iff₀' hε).mp h1
  exact (hu_bd x t ht).trans (hB1.trans h2)

end SubcriticalAndCritical

end Papers.arxiv_2408_02893
