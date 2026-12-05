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
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2408_02893.BernsteinBarrier
import Papers.arxiv_2408_02893.BernsteinRegularity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Supercritical Pointwise Bernstein Estimates and Errata Remark (`arXiv:2408.02893v1`)

This module formalizes Section 2.2 (`q > 2p / (p + 1)`) and Remark `\eqref{eq-u0}` from
Liang--Zhang (`arXiv:2408.02893v1`).

## Main declarations

* `Papers.arxiv_2408_02893.them_q_gt_i`: Theorem `them:q>` (i) (`main.tex:312-318, 735-790`),
  supercritical pointwise gradient bound with `M`- and `τ`-independent constant `C₁(N, p, q)`.
* `Papers.arxiv_2408_02893.them_q_gt_ii`: Theorem `them:q>` (ii) (`main.tex:320-328, 792-800`),
  improved bound dropping the global `M, τ` terms when
  `u ≥ c_{N, p, q}(M^{-2/((p+1)q-2p)} + τ^{1/p})`.
* `Papers.arxiv_2408_02893.them_liou_gt`: Theorem `them:liou>` (`main.tex:348-353, 802-804`),
  nonexistence of time-decreasing ancient solutions bounded below by `c_{N,p,q} M^{-2/((p+1)q-2p)}`.
* `Papers.arxiv_2408_02893.remark_eq_u0_counterexample`: Case-1 counterexample showing the
  literal `u_t ≤ |Δ u₀ + u₀^p + M |∇ u₀|^q|` claim in Remark `eq-u0` (`main.tex:331-345`) fails
  due to the positive zero-order reaction term `p u^{p-1} u_t`.
* `Papers.arxiv_2408_02893.remark_eq_u0_repaired`: sharp exponential repair
  `u_t(x, t) ≤ K₀ exp(p m^{p-1} t)` via the parabolic maximum principle for `u_t`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian

namespace Papers.arxiv_2408_02893

section SupercriticalBernstein

private lemma young_exact_weight {a b r W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 < r)
    (hW : 0 < W) :
    a * b ≤ W * a ^ r + youngExactConst r W * b ^ (r / (r - 1)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hconj : r.HolderConjugate (r / (r - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr, ?_⟩
    field_simp [hr0.ne', hr1.ne']; ring
  let q : ℝ := r / (r - 1)
  let c : ℝ := (W * r) ^ (r⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos (mul_pos hW hr0) _
  have hmul : a * b = (c * a) * (c⁻¹ * b) := by field_simp [hc.ne']
  have hy := Real.young_inequality_of_nonneg (mul_nonneg hc.le ha)
    (mul_nonneg (inv_nonneg.mpr hc.le) hb) hconj
  rw [← hmul] at hy
  have h1 : (c * a) ^ r / r = W * a ^ r := by
    rw [Real.mul_rpow hc.le ha, ← Real.rpow_mul (mul_pos hW hr0).le, inv_mul_cancel₀ hr0.ne',
      Real.rpow_one]
    field_simp [hr0.ne']
  have h2 : (c⁻¹ * b) ^ q / q = youngExactConst r W * b ^ q := by
    rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hb, ← Real.rpow_neg (mul_pos hW hr0).le,
      youngExactConst_def]
    dsimp [q]; ring
  dsimp only [q] at h2; rw [h1, h2] at hy; exact hy

private lemma supercritical_exponents_pos {N : ℕ} (hN : 0 < N) {p q : ℝ} (hp : 1 < p)
    (hq : 2 * p / (p + 1) < q) :
    0 < p ∧ 0 < p - 1 ∧ 0 < p + 1 ∧ (0 : ℝ) < N ∧ 1 < q ∧ 0 < q ∧ 0 < q - 1 ∧
      0 < (p + 1) * q - 2 * p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1p : 0 < p + 1 := by linarith only [hp]
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq_crit : 1 < 2 * p / (p + 1) := by
    simpa [criticalGradExponent_def] using criticalGradExponent_gt_one hp
  have hq1 : 1 < q := hq_crit.trans hq
  exact ⟨hp0, hp1, hp1p, hNp, hq1, zero_lt_one.trans hq1, sub_pos.mpr hq1,
    sub_pos.mpr (((div_lt_iff₀ hp1p).mp hq).trans_eq (mul_comm q (p + 1)))⟩

private lemma lz_diff_ineq_supercritical {N : ℕ} (hN : 0 < N) {p q C_η : ℝ}
    (hp : 1 < p) (hq : 2 * p / (p + 1) < q) (hC_η : 0 < C_η) :
    let r₁ : ℝ := 2 * p / (p - 1)
    let r₂ : ℝ := ((p + 1) * q) / (2 * p)
    let C₁ : ℝ := youngExactConst r₁ (1 / (4 * (N : ℝ))) * (2 * p) ^ (2 * p / (p + 1))
    let C_M : ℝ := youngExactConst r₂ (1 / (8 * (N : ℝ))) * C₁ ^ (r₂ / (r₂ - 1))
    ∀ {M : ℝ}, 0 < M →
      let C_R : ℝ :=
        youngExactConst q (M ^ 2 / (8 * (N : ℝ))) * ((N + 4) * C_η) ^ (q / (q - 1)) +
          youngExactConst (2 * q / (q + 1)) (M ^ 2 / (8 * (N : ℝ))) *
            (q * M * C_η) ^ (2 * q / (q - 1))
      ∀ {τ : ℝ}, 0 ≤ τ →
        ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {R T : ℝ}, 0 < R → 0 < T →
          ∀ {η : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 2 η →
            (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
            (∀ x, 3 * R / 4 ≤ ‖x - x₀‖ → η x = 0) →
            (∀ x, ‖x - x₀‖ < 3 * R / 4 →
              ‖gradient η x‖ ≤ C_η * R⁻¹ * η x ^ ((q + 1) / (2 * q))) →
            (∀ x, ‖x - x₀‖ < 3 * R / 4 →
              ‖fderiv ℝ (fderiv ℝ η) x‖ + (η x)⁻¹ * ‖gradient η x‖ ^ 2 ≤
                C_η * R ^ (-2 : ℝ) * η x ^ ((q + 1) / (2 * q))) →
            ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
              IsClassicalSemilinearGradientSolOn p q M (Metric.ball x₀ R) (Set.Ioo 0 T) u →
              (∀ y ∈ Metric.ball x₀ R, ∀ s ∈ Set.Ioo 0 T, deriv (u y) s ≤ τ) →
              ∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T,
                let z : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
                  fun y s ↦ ‖gradient (fun a ↦ -u a s) y‖ ^ 2 * η y
                0 < z x t →
                0 < η x ∧
                gradient (fun y ↦ u y t) x ≠ 0 ∧
                ContDiffAt ℝ 2 (fun y ↦ z y t) x ∧
                DifferentiableAt ℝ (z x) t ∧
                ∃ H : EuclideanSpace ℝ (Fin N),
                  deriv (z x) t - Δ (fun y ↦ z y t) x + ⟪H, gradient (fun y ↦ z y t) x⟫_ℝ ≤
                    -(1 / (2 * (N : ℝ))) * u x t ^ (2 * p) * η x -
                      (M ^ 2 / (4 * (N : ℝ))) * z x t ^ q +
                      (C_M * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) +
                        (8 / (N : ℝ)) * τ ^ 2) * η x +
                      C_R * R ^ (-(2 * q / (q - 1))) := by
  obtain ⟨hp0, hp1, hp1p, hNp, hq1, hq0, hqm1, hgap⟩ := supercritical_exponents_pos hN hp hq
  have hr₁_gt1 : 1 < 2 * p / (p - 1) := by
    rw [one_lt_div hp1]; linarith only [hp]
  have hr₂_gt1 : 1 < ((p + 1) * q) / (2 * p) := by
    rw [one_lt_div (by positivity : 0 < 2 * p)]
    exact (div_lt_iff₀ hp1p).mp hq |>.trans_eq (mul_comm q (p + 1))
  have hr3_gt1 : 1 < 2 * q / (q + 1) := by
    rw [one_lt_div (by positivity : 0 < q + 1)]; linarith only [hq1]
  have hr₁_conj : (2 * p / (p - 1)) / (2 * p / (p - 1) - 1) = 2 * p / (p + 1) := by
    have : 2 * p / (p - 1) - 1 = (p + 1) / (p - 1) := by field_simp [hp1.ne']; ring
    rw [this]; field_simp [hp1.ne', hp1p.ne']
  have hr₂_conj : ((p + 1) * q / (2 * p)) / ((p + 1) * q / (2 * p) - 1) =
      (p + 1) * q / ((p + 1) * q - 2 * p) := by
    have : (p + 1) * q / (2 * p) - 1 = ((p + 1) * q - 2 * p) / (2 * p) := by
      field_simp [hp0.ne']
    rw [this]; field_simp [hp0.ne', hgap.ne']
  have hr3_conj : (2 * q / (q + 1)) / (2 * q / (q + 1) - 1) = 2 * q / (q - 1) := by
    have : 2 * q / (q + 1) - 1 = (q - 1) / (q + 1) := by
      field_simp [(by positivity : q + 1 ≠ 0)]; ring
    rw [this]; field_simp [(by positivity : q + 1 ≠ 0), hqm1.ne']
  intro r₁ r₂ C₁ C_M M hM C_R τ hτ x₀ R T hR hT η hη_cd hη_rng hη_zero hη_g hη_d2 u hu
    hu_dt x hx t ht z hz
  have hηx : 0 < η x := by
    by_contra hle
    have hη0 : η x = 0 := le_antisymm (not_lt.mp hle) (hη_rng x).1
    dsimp only [z] at hz
    rw [hη0, mul_zero] at hz
    exact lt_irrefl 0 hz
  have hx_r34 : ‖x - x₀‖ < 3 * R / 4 := by
    by_contra hle; rw [hη_zero x (not_lt.mp hle)] at hηx; exact lt_irrefl 0 hηx
  have hg_ne0 : gradient (fun y ↦ u y t) x ≠ 0 := by
    intro hg0
    have hgn : gradient (fun a ↦ -u a t) x = 0 := by
      rw [show (fun a ↦ -u a t) = -(fun a ↦ u a t) from rfl, TauCeti.gradient_neg, hg0, neg_zero]
    dsimp only [z] at hz
    rw [hgn, norm_zero, zero_pow two_ne_zero, zero_mul] at hz
    exact lt_irrefl 0 hz
  let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ -u y s
  have hLz := lem_Lz hN hp hq1 hM hR hT hu isOpen_univ (contDiff_id.contDiffOn)
    (strictMono_id.strictMonoOn Set.univ) (fun s _ ↦ by simp) (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun _ _ _ _ ↦ rfl) hη_cd hx ht hηx hg_ne0
  dsimp only at hLz
  obtain ⟨hux_pos, hw_pos, hv_cd3, _, hz_cd2, hz_dt, _, hdt_u_eq, hpde_v, hLz_ineq⟩ := hLz
  have hf1_eq : deriv id (v x t) = 1 := by simp
  have hf2_eq : deriv (deriv id) (v x t) = 0 := by simp
  have hf'df_eq : deriv (fun s ↦ deriv (deriv id) s / deriv id s) (v x t) = 0 := by simp
  have hf0_eq : -id (v x t) = u x t := by dsimp [v]; ring
  set w0 : ℝ := ‖gradient (fun a ↦ v a t) x‖ ^ 2
  set H : EuclideanSpace ℝ (Fin N) :=
    (q * M * deriv id (v x t) ^ (q - 1) * w0 ^ ((q - 2) / 2) -
      2 * (deriv (deriv id) (v x t) / deriv id (v x t))) • gradient (fun a ↦ v a t) x
  have hLz_clean : deriv (z x) t - Δ (fun y ↦ z y t) x + ⟪H, gradient (fun y ↦ z y t) x⟫_ℝ ≤
      2 * p * u x t ^ (p - 1) * w0 * η x +
      √(N : ℝ) * (fderiv ℝ (gradient η) x).hilbertSchmidtNorm * w0 +
      q * M * ‖gradient η x‖ * w0 ^ ((q + 1) / 2) +
      4 * ‖gradient η x‖ ^ 2 * (η x)⁻¹ * w0 -
      (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2 * η x := by
    rw [hf1_eq, hf2_eq, hf'df_eq, hf0_eq] at hLz_ineq
    simp only [Real.one_rpow, zero_div, mul_zero, zero_mul, add_zero, sub_zero, abs_zero,
      mul_one] at hLz_ineq
    exact hLz_ineq
  have hpde_clean : Δ (fun y ↦ v y t) x = deriv (v x) t + u x t ^ p + M * w0 ^ (q / 2) := by
    rw [hf1_eq, hf2_eq, hf0_eq] at hpde_v
    simp only [Real.one_rpow, div_one, zero_mul, add_zero, mul_one] at hpde_v
    linarith only [hpde_v]
  have hvt_ge : -τ ≤ deriv (v x) t := by
    rw [hf1_eq] at hdt_u_eq
    have hd := hu_dt x hx t ht
    linarith only [hdt_u_eq, hd]
  have hcs : Δ (fun y ↦ v y t) x ^ 2 ≤
      (N : ℝ) * (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2 := by
    simpa [finrank_euclideanSpace_fin] using laplacian_sq_le_card_mul_hs (fun y ↦ v y t) x
  have hD2v_bound : -(fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2 * η x ≤
      -(3 / (4 * (N : ℝ))) * u x t ^ (2 * p) * η x -
        (3 / (4 * (N : ℝ))) * M ^ 2 * w0 ^ q * η x + (8 / (N : ℝ)) * τ ^ 2 * η x := by
    let U : ℝ := u x t ^ p + M * w0 ^ (q / 2)
    have hU_nn : 0 ≤ U := by positivity
    have hΔ_ge : Δ (fun y ↦ v y t) x ^ 2 ≥ U ^ 2 - 2 * τ * U := by
      have hid : Δ (fun y ↦ v y t) x ^ 2 = U ^ 2 + 2 * deriv (v x) t * U + deriv (v x) t ^ 2 := by
        dsimp [U]; rw [hpde_clean]; ring
      have hmul : -τ * U ≤ deriv (v x) t * U := mul_le_mul_of_nonneg_right hvt_ge hU_nn
      nlinarith only [hid, hmul, sq_nonneg (deriv (v x) t)]
    have hU_sq : u x t ^ (2 * p) + M ^ 2 * w0 ^ q ≤ U ^ 2 := by
      have hp2 : (u x t ^ p) ^ 2 = u x t ^ (2 * p) := by
        rw [← Real.rpow_natCast (u x t ^ p) 2, ← Real.rpow_mul hux_pos.le]
        congr 1; push_cast; ring
      have hq2 : (w0 ^ (q / 2)) ^ 2 = w0 ^ q := by
        rw [← Real.rpow_natCast (w0 ^ (q / 2)) 2, ← Real.rpow_mul hw_pos.le]
        congr 1; push_cast; ring
      have hcross : 0 ≤ 2 * (u x t ^ p) * (M * w0 ^ (q / 2)) := by positivity
      dsimp [U]; nlinarith only [hp2, hq2, hcross]
    have hy_u : 2 * τ * u x t ^ p ≤ (1 / 4) * u x t ^ (2 * p) + 4 * τ ^ 2 := by
      have hp2 : (u x t ^ p) ^ 2 = u x t ^ (2 * p) := by
        rw [← Real.rpow_natCast (u x t ^ p) 2, ← Real.rpow_mul hux_pos.le]
        congr 1; push_cast; ring
      nlinarith only [hp2, sq_nonneg (u x t ^ p / 2 - 2 * τ)]
    have hy_w : 2 * τ * (M * w0 ^ (q / 2)) ≤ (1 / 4) * (M ^ 2 * w0 ^ q) + 4 * τ ^ 2 := by
      have hq2 : (w0 ^ (q / 2)) ^ 2 = w0 ^ q := by
        rw [← Real.rpow_natCast (w0 ^ (q / 2)) 2, ← Real.rpow_mul hw_pos.le]
        congr 1; push_cast; ring
      nlinarith only [hq2, sq_nonneg (M * w0 ^ (q / 2) / 2 - 2 * τ)]
    have hΔ_low : (3 / 4) * u x t ^ (2 * p) + (3 / 4) * (M ^ 2 * w0 ^ q) - 8 * τ ^ 2 ≤
        Δ (fun y ↦ v y t) x ^ 2 := by
      have h2t : 2 * τ * U = 2 * τ * u x t ^ p + 2 * τ * (M * w0 ^ (q / 2)) := by
        dsimp [U]; ring
      linarith only [hΔ_ge, hU_sq, h2t, hy_u, hy_w]
    have hhs_ge : (3 / (4 * (N : ℝ))) * u x t ^ (2 * p) + (3 / (4 * (N : ℝ))) * M ^ 2 * w0 ^ q -
        (8 / (N : ℝ)) * τ ^ 2 ≤
        (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2 := by
      have hlhs : ((3 / (4 * (N : ℝ))) * u x t ^ (2 * p) +
          (3 / (4 * (N : ℝ))) * M ^ 2 * w0 ^ q - (8 / (N : ℝ)) * τ ^ 2) * (N : ℝ) =
          (3 / 4) * u x t ^ (2 * p) + (3 / 4) * (M ^ 2 * w0 ^ q) - 8 * τ ^ 2 := by
        field_simp [hNp.ne']
      refine le_of_mul_le_mul_right ?_ hNp
      rw [hlhs, mul_comm _ (N : ℝ)]
      exact hΔ_low.trans hcs
    have hneg := neg_le_neg hhs_ge
    have hmul := mul_le_mul_of_nonneg_right hneg hηx.le
    linarith only [hmul]
  have hterm1 : 2 * p * u x t ^ (p - 1) * w0 * η x ≤
      (1 / (4 * (N : ℝ))) * u x t ^ (2 * p) * η x +
        (M ^ 2 / (8 * (N : ℝ))) * w0 ^ q * η x +
        C_M * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) * η x := by
    have hy1 := young_exact_weight (a := u x t ^ (p - 1)) (b := 2 * p * w0) (r := r₁)
      (W := 1 / (4 * (N : ℝ))) (by positivity) (by positivity) hr₁_gt1 (by positivity)
    have ha1 : (u x t ^ (p - 1)) ^ r₁ = u x t ^ (2 * p) := by
      dsimp only [r₁]; rw [← Real.rpow_mul hux_pos.le]
      congr 1; field_simp [hp1.ne']
    have hb1 : (2 * p * w0) ^ (r₁ / (r₁ - 1)) =
        (2 * p) ^ (2 * p / (p + 1)) * w0 ^ (2 * p / (p + 1)) := by
      dsimp only [r₁]; rw [hr₁_conj, Real.mul_rpow (by positivity) hw_pos.le]
    have hstep1 : 2 * p * u x t ^ (p - 1) * w0 ≤
        (1 / (4 * (N : ℝ))) * u x t ^ (2 * p) + C₁ * w0 ^ (2 * p / (p + 1)) := by
      rw [ha1, hb1] at hy1
      dsimp only [C₁]
      linarith only [hy1,
        show u x t ^ (p - 1) * (2 * p * w0) = 2 * p * u x t ^ (p - 1) * w0 by ring]
    have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; rw [youngExactConst_def]; positivity
    have hy2 := young_exact_weight (a := M ^ (2 / r₂) * w0 ^ (2 * p / (p + 1)))
      (b := C₁ * M ^ (-(2 / r₂))) (r := r₂) (W := 1 / (8 * (N : ℝ)))
      (by positivity) (mul_nonneg hC₁_nn (by positivity)) hr₂_gt1 (by positivity)
    have hab2 : (M ^ (2 / r₂) * w0 ^ (2 * p / (p + 1))) * (C₁ * M ^ (-(2 / r₂))) =
        C₁ * w0 ^ (2 * p / (p + 1)) := by
      calc (M ^ (2 / r₂) * w0 ^ (2 * p / (p + 1))) * (C₁ * M ^ (-(2 / r₂)))
          = C₁ * w0 ^ (2 * p / (p + 1)) * (M ^ (2 / r₂) * M ^ (-(2 / r₂))) := by ring
        _ = C₁ * w0 ^ (2 * p / (p + 1)) * 1 := by
            rw [← Real.rpow_add hM, add_neg_cancel, Real.rpow_zero]
        _ = C₁ * w0 ^ (2 * p / (p + 1)) := mul_one _
    have ha2 : (M ^ (2 / r₂) * w0 ^ (2 * p / (p + 1))) ^ r₂ = M ^ 2 * w0 ^ q := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le,
        ← Real.rpow_mul hw_pos.le,
        show 2 / r₂ * r₂ = 2 by dsimp [r₂]; field_simp [hp0.ne', hp1p.ne', hq0.ne'],
        Real.rpow_two,
        show 2 * p / (p + 1) * r₂ = q by dsimp [r₂]; field_simp [hp0.ne', hp1p.ne']]
    have hb2 : (C₁ * M ^ (-(2 / r₂))) ^ (r₂ / (r₂ - 1)) =
        C₁ ^ (r₂ / (r₂ - 1)) * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) := by
      rw [Real.mul_rpow hC₁_nn (by positivity), ← Real.rpow_mul hM.le]
      congr 2; dsimp only [r₂]; rw [hr₂_conj]; field_simp [hp0.ne', hgap.ne']; ring
    rw [hab2, ha2, hb2] at hy2
    have hcomb : 2 * p * u x t ^ (p - 1) * w0 ≤
        (1 / (4 * (N : ℝ))) * u x t ^ (2 * p) +
          (M ^ 2 / (8 * (N : ℝ))) * w0 ^ q +
          C_M * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) := by
      dsimp only [C_M]
      have hre1 : 1 / (8 * (N : ℝ)) * (M ^ 2 * w0 ^ q) = (M ^ 2 / (8 * (N : ℝ))) * w0 ^ q := by
        ring
      have hre2 : youngExactConst r₂ (1 / (8 * (N : ℝ))) *
          (C₁ ^ (r₂ / (r₂ - 1)) * M ^ (-(4 * p / ((p + 1) * q - 2 * p)))) =
          youngExactConst r₂ (1 / (8 * (N : ℝ))) * C₁ ^ (r₂ / (r₂ - 1)) *
            M ^ (-(4 * p / ((p + 1) * q - 2 * p))) := by ring
      linarith only [hstep1, hy2, hre1, hre2]
    have hmul := mul_le_mul_of_nonneg_right hcomb hηx.le
    linarith only [hmul]
  have hη_exp : η x ^ ((q + 1) / (2 * q)) ≤ η x ^ (1 / q) := by
    refine Real.rpow_le_rpow_of_exponent_ge hηx (hη_rng x).2 ?_
    rw [div_le_div_iff₀ hq0 (by positivity)]
    nlinarith only [hq1]
  have hηg_exp := (hη_g x hx_r34).trans (mul_le_mul_of_nonneg_left hη_exp (by positivity))
  have hηd2_exp := (hη_d2 x hx_r34).trans (mul_le_mul_of_nonneg_left hη_exp (by positivity))
  have hhs_η : (fderiv ℝ (gradient η) x).hilbertSchmidtNorm ≤
      √(N : ℝ) * ‖fderiv ℝ (fderiv ℝ η) x‖ := by
    simpa [finrank_euclideanSpace_fin] using hilbertSchmidtNorm_fderiv_gradient_le η x
  have hterm2_4 : √(N : ℝ) * (fderiv ℝ (gradient η) x).hilbertSchmidtNorm * w0 +
      4 * ‖gradient η x‖ ^ 2 * (η x)⁻¹ * w0 ≤
      (M ^ 2 / (8 * (N : ℝ))) * w0 ^ q * η x +
        youngExactConst q (M ^ 2 / (8 * (N : ℝ))) * ((N + 4) * C_η) ^ (q / (q - 1)) *
          R ^ (-(2 * q / (q - 1))) := by
    have hsum_coef : √(N : ℝ) * (fderiv ℝ (gradient η) x).hilbertSchmidtNorm +
        4 * ‖gradient η x‖ ^ 2 * (η x)⁻¹ ≤
        (N + 4) * C_η * R ^ (-2 : ℝ) * η x ^ (1 / q) := by
      have h1 : √(N : ℝ) * (fderiv ℝ (gradient η) x).hilbertSchmidtNorm ≤
          (N : ℝ) * ‖fderiv ℝ (fderiv ℝ η) x‖ := by
        calc √(N : ℝ) * (fderiv ℝ (gradient η) x).hilbertSchmidtNorm
            ≤ √(N : ℝ) * (√(N : ℝ) * ‖fderiv ℝ (fderiv ℝ η) x‖) := by gcongr
          _ = (√(N : ℝ) ^ 2) * ‖fderiv ℝ (fderiv ℝ η) x‖ := by ring
          _ = (N : ℝ) * ‖fderiv ℝ (fderiv ℝ η) x‖ := by rw [Real.sq_sqrt hNp.le]
      have h2 : ‖fderiv ℝ (fderiv ℝ η) x‖ ≤ C_η * R ^ (-2 : ℝ) * η x ^ (1 / q) :=
        (le_add_of_nonneg_right (by positivity : 0 ≤ (η x)⁻¹ * ‖gradient η x‖ ^ 2)).trans hηd2_exp
      have h3 : (η x)⁻¹ * ‖gradient η x‖ ^ 2 ≤ C_η * R ^ (-2 : ℝ) * η x ^ (1 / q) :=
        (le_add_of_nonneg_left (norm_nonneg _)).trans hηd2_exp
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hnn : 0 ≤ C_η * R ^ (-2 : ℝ) * η x ^ (1 / q) := by positivity
      calc √(N : ℝ) * (fderiv ℝ (gradient η) x).hilbertSchmidtNorm +
            4 * ‖gradient η x‖ ^ 2 * (η x)⁻¹
          ≤ (N : ℝ) * (C_η * R ^ (-2 : ℝ) * η x ^ (1 / q)) +
              4 * (C_η * R ^ (-2 : ℝ) * η x ^ (1 / q)) := by
            nlinarith only [h1, h2, h3, hNp]
        _ = (N + 4) * C_η * R ^ (-2 : ℝ) * η x ^ (1 / q) := by ring
    have hy := young_exact_weight (a := w0 * η x ^ (1 / q)) (b := (N + 4) * C_η * R ^ (-2 : ℝ))
      (r := q) (W := M ^ 2 / (8 * (N : ℝ))) (by positivity) (by positivity) hq1 (by positivity)
    have ha : (w0 * η x ^ (1 / q)) ^ q = w0 ^ q * η x := by
      rw [Real.mul_rpow hw_pos.le (by positivity), ← Real.rpow_mul hηx.le,
        one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hb : ((N + 4) * C_η * R ^ (-2 : ℝ)) ^ (q / (q - 1)) =
        ((N + 4) * C_η) ^ (q / (q - 1)) * R ^ (-(2 * q / (q - 1))) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le]
      congr 2; ring
    rw [ha, hb] at hy
    calc √(N : ℝ) * (fderiv ℝ (gradient η) x).hilbertSchmidtNorm * w0 +
          4 * ‖gradient η x‖ ^ 2 * (η x)⁻¹ * w0
        ≤ ((N + 4) * C_η * R ^ (-2 : ℝ) * η x ^ (1 / q)) * w0 := by
          nlinarith only [hsum_coef, hw_pos]
      _ = (w0 * η x ^ (1 / q)) * ((N + 4) * C_η * R ^ (-2 : ℝ)) := by ring
      _ ≤ _ := by linarith only [hy]
  have hterm3 : q * M * ‖gradient η x‖ * w0 ^ ((q + 1) / 2) ≤
      (M ^ 2 / (8 * (N : ℝ))) * w0 ^ q * η x +
        youngExactConst (2 * q / (q + 1)) (M ^ 2 / (8 * (N : ℝ))) *
          (q * M * C_η) ^ (2 * q / (q - 1)) * R ^ (-(2 * q / (q - 1))) := by
    have hg_bd : q * M * ‖gradient η x‖ * w0 ^ ((q + 1) / 2) ≤
        (w0 ^ (q / 2) * η x ^ (1 / 2 : ℝ)) ^ ((q + 1) / q) * (q * M * C_η * R⁻¹) := by
      have hpow : (w0 ^ (q / 2) * η x ^ (1 / 2 : ℝ)) ^ ((q + 1) / q) =
          η x ^ ((q + 1) / (2 * q)) * w0 ^ ((q + 1) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hw_pos.le,
          ← Real.rpow_mul hηx.le,
          show q / 2 * ((q + 1) / q) = (q + 1) / 2 by field_simp [hq0.ne'],
          show (1 / 2 : ℝ) * ((q + 1) / q) = (q + 1) / (2 * q) by ring]
        ring
      rw [hpow]
      have hmul := mul_le_mul_of_nonneg_left (hη_g x hx_r34)
        (by positivity : 0 ≤ q * M * w0 ^ ((q + 1) / 2))
      linarith only [hmul]
    have hy := young_exact_weight (a := (w0 ^ (q / 2) * η x ^ (1 / 2 : ℝ)) ^ ((q + 1) / q))
      (b := q * M * C_η * R⁻¹) (r := 2 * q / (q + 1)) (W := M ^ 2 / (8 * (N : ℝ)))
      (by positivity) (by positivity) hr3_gt1 (by positivity)
    have ha : ((w0 ^ (q / 2) * η x ^ (1 / 2 : ℝ)) ^ ((q + 1) / q)) ^ (2 * q / (q + 1)) =
        w0 ^ q * η x := by
      rw [← Real.rpow_mul (by positivity),
        show (q + 1) / q * (2 * q / (q + 1)) = 2 by
          field_simp [hq0.ne', (by positivity : q + 1 ≠ 0)],
        Real.rpow_two, mul_pow, ← Real.rpow_natCast (w0 ^ (q / 2)) 2, ← Real.rpow_mul hw_pos.le,
        ← Real.rpow_natCast (η x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hηx.le]
      simp
    have hb : (q * M * C_η * R⁻¹) ^ ((2 * q / (q + 1)) / (2 * q / (q + 1) - 1)) =
        (q * M * C_η) ^ (2 * q / (q - 1)) * R ^ (-(2 * q / (q - 1))) := by
      rw [hr3_conj, Real.mul_rpow (by positivity) (inv_nonneg.mpr hR.le),
        ← Real.rpow_neg_one R, ← Real.rpow_mul hR.le]
      congr 2; ring
    rw [ha, hb] at hy
    exact hg_bd.trans (by linarith only [hy])
  have hz_pow : z x t ^ q ≤ w0 ^ q * η x := by
    dsimp only [z]
    rw [Real.mul_rpow hw_pos.le hηx.le]
    have hη_le : η x ^ q ≤ η x :=
      Real.rpow_le_rpow_of_exponent_ge hηx (hη_rng x).2 hq1.le |>.trans_eq (Real.rpow_one _)
    exact mul_le_mul_of_nonneg_left hη_le (by positivity)
  have hM_comb : -(3 / (4 * (N : ℝ))) * M ^ 2 * w0 ^ q * η x +
      (M ^ 2 / (8 * (N : ℝ))) * w0 ^ q * η x +
      (M ^ 2 / (8 * (N : ℝ))) * w0 ^ q * η x +
      (M ^ 2 / (8 * (N : ℝ))) * w0 ^ q * η x ≤
      -(M ^ 2 / (4 * (N : ℝ))) * z x t ^ q := by
    have h1 : -(3 / (4 * (N : ℝ))) * M ^ 2 * w0 ^ q * η x +
        (M ^ 2 / (8 * (N : ℝ))) * w0 ^ q * η x +
        (M ^ 2 / (8 * (N : ℝ))) * w0 ^ q * η x +
        (M ^ 2 / (8 * (N : ℝ))) * w0 ^ q * η x =
        -((3 / 8) * (M ^ 2 / (N : ℝ) * (w0 ^ q * η x))) := by ring
    have h2 := mul_le_mul_of_nonneg_left hz_pow (by positivity : 0 ≤ M ^ 2 / (4 * (N : ℝ)))
    have h3 : (M ^ 2 / (4 * (N : ℝ))) * (w0 ^ q * η x) ≤
        (3 / 8) * (M ^ 2 / (N : ℝ) * (w0 ^ q * η x)) := by
      have hnn : 0 ≤ M ^ 2 / (N : ℝ) * (w0 ^ q * η x) := by positivity
      linarith only [hnn, show (M ^ 2 / (4 * (N : ℝ))) * (w0 ^ q * η x) =
        (1 / 4) * (M ^ 2 / (N : ℝ) * (w0 ^ q * η x)) by ring]
    linarith only [h1, h2, h3]
  refine ⟨hηx, hg_ne0, hz_cd2, hz_dt, H, ?_⟩
  have hCu_eq : -(3 / (4 * (N : ℝ))) * u x t ^ (2 * p) * η x +
      (1 / (4 * (N : ℝ))) * u x t ^ (2 * p) * η x =
      -(1 / (2 * (N : ℝ))) * u x t ^ (2 * p) * η x := by ring
  have hCR_eq : youngExactConst q (M ^ 2 / (8 * (N : ℝ))) * ((N + 4) * C_η) ^ (q / (q - 1)) *
        R ^ (-(2 * q / (q - 1))) +
      youngExactConst (2 * q / (q + 1)) (M ^ 2 / (8 * (N : ℝ))) *
        (q * M * C_η) ^ (2 * q / (q - 1)) * R ^ (-(2 * q / (q - 1))) =
      C_R * R ^ (-(2 * q / (q - 1))) := by
    dsimp only [C_R]; ring
  linarith only [hLz_clean, hD2v_bound, hterm1, hterm2_4, hterm3, hM_comb, hCu_eq, hCR_eq]

/-- Theorem `them:q>` (i) (`main.tex:312-318, 735-790`): for `p > 1` and `q > 2p / (p + 1)`,
there exists `C₁(N, p, q) > 0` (independent of `M, τ, R, T, u`) and for each `M > 0` there
exists `C₂(N, M, p, q) > 0` (independent of `τ, R, T, u`) such that any nonnegative classical
solution `u` of `\eqref{eq1}` on `Q_{T, R}` with `u_t ≤ τ` (`τ ≥ 0`) satisfies
`|∇ u(x, t)| ≤ C₁ (M^{-(p+1)/((p+1)q - 2p)} + M^{-1/q} τ^{1/q}) +`
`C₂ (R^{-1/(q-1)} + t^{-1/(2(q-1))})` on `Q_{T, R/2}`. -/
theorem them_q_gt_i {N : ℕ} (hN : 0 < N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p / (p + 1) < q) :
    ∃ C₁ > 0, ∀ {M : ℝ}, 0 < M → ∃ C₂ > 0, ∀ {τ : ℝ}, 0 ≤ τ →
      ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {R T : ℝ}, 0 < R → 0 < T →
        ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
          IsClassicalSemilinearGradientSolOn p q M (Metric.ball x₀ R) (Set.Ioo 0 T) u →
          (∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T, deriv (u x) t ≤ τ) →
          ∀ x ∈ Metric.ball x₀ (R / 2), ∀ t ∈ Set.Ioo 0 T,
            ‖gradient (fun y ↦ u y t) x‖ ≤
              C₁ * (M ^ (-((p + 1) / ((p + 1) * q - 2 * p))) + M ^ (-(1 / q)) * τ ^ (1 / q)) +
                C₂ * (R ^ (-(1 / (q - 1))) + t ^ (-(1 / (2 * (q - 1))))) := by
  obtain ⟨hp0, hp1, hp1p, hNp, hq1, hq0, hqm1, hgap⟩ := supercritical_exponents_pos hN hp hq
  obtain ⟨C_η, hC_η, hcut⟩ := exists_bernstein_cutoff_uniform (N := N)
    (by positivity : 0 < (q + 1) / (2 * q))
    (by rw [div_lt_one (by positivity)]; linarith only [hq1])
  let r₁ : ℝ := 2 * p / (p - 1)
  let r₂ : ℝ := ((p + 1) * q) / (2 * p)
  let C_y1 : ℝ := youngExactConst r₁ (1 / (4 * (N : ℝ))) * (2 * p) ^ (2 * p / (p + 1))
  let C_M : ℝ := youngExactConst r₂ (1 / (8 * (N : ℝ))) * C_y1 ^ (r₂ / (r₂ - 1))
  have hr₁_gt1 : 1 < r₁ := by dsimp [r₁]; rw [one_lt_div hp1]; linarith only [hp]
  have hr₂_gt1 : 1 < r₂ := by
    dsimp [r₂]; rw [one_lt_div (by positivity : 0 < 2 * p)]
    exact ((div_lt_iff₀ hp1p).mp hq).trans_eq (mul_comm q (p + 1))
  have hC_y1 : 0 < C_y1 := by
    dsimp [C_y1]; rw [youngExactConst_def]; positivity
  have hC_M : 0 < C_M := by
    dsimp [C_M]; rw [youngExactConst_def]; positivity
  let C₁ : ℝ := √(8 * (N : ℝ) * max C_M (8 / (N : ℝ))) ^ (q⁻¹)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁, hC₁, fun {M} hM ↦ ?_⟩
  let C_R : ℝ :=
    youngExactConst q (M ^ 2 / (8 * (N : ℝ))) * ((N + 4) * C_η) ^ (q / (q - 1)) +
      youngExactConst (2 * q / (q + 1)) (M ^ 2 / (8 * (N : ℝ))) *
        (q * M * C_η) ^ (2 * q / (q - 1))
  have hr3_gt1 : 1 < 2 * q / (q + 1) := by rw [one_lt_div (by positivity)]; linarith only [hq1]
  have hC_R : 0 < C_R := by
    dsimp [C_R]; rw [youngExactConst_def, youngExactConst_def]; positivity
  let c_ψ : ℝ := M ^ 2 / (4 * (N : ℝ))
  let K_R : ℝ := (2 * C_R / c_ψ) ^ (q⁻¹)
  let K_t : ℝ := ((c_ψ / 2) * (q - 1)) ^ (-(q - 1)⁻¹)
  let C₂ : ℝ := √(max K_R K_t)
  have hc_ψ : 0 < c_ψ := by dsimp [c_ψ]; positivity
  have hK_R : 0 < K_R := by dsimp [K_R]; positivity
  have hK_t : 0 < K_t := by dsimp [K_t]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; exact Real.sqrt_pos.mpr (lt_max_of_lt_left hK_R)
  refine ⟨C₂, hC₂, fun {τ} hτ {x₀ R T} hR hT {u} hu hu_dt ↦ ?_⟩
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_zero, _, hη_g, hη_d2⟩ := hcut x₀ hR
  have hc21 := isClassicalC21On_def.mp (isClassicalSemilinearGradientSolOn_iff.mp hu).1
  let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ -u y s
  let z : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ ‖gradient (fun a ↦ v a s) y‖ ^ 2 * η y
  have hsub_ball : Metric.closedBall x₀ (3 * R / 4) ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball (by linarith only [hR])
  have hv_grad_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun a ↦ v a p.2) p.1)
      (Metric.ball x₀ R ×ˢ Set.Ioo 0 T) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun a ↦ v a p.2) p.1) =
        fun p ↦ -gradient (fun a ↦ u a p.2) p.1 := funext fun p ↦ by
      dsimp only [v]
      rw [show (fun a ↦ -u a p.2) = -(fun a ↦ u a p.2) from rfl, TauCeti.gradient_neg]
    rw [heq]
    exact hc21.2.2.2.2.2.1.neg
  have hz_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ z p.1 p.2)
      (Metric.closedBall x₀ (3 * R / 4) ×ˢ Set.Ioo 0 T) :=
    ((hv_grad_cont.mono (Set.prod_mono hsub_ball le_rfl)).norm.pow 2).mul
      (hη_cd.continuous.comp continuous_fst).continuousOn
  have hz_bdry : ∀ x, 3 * R / 4 ≤ ‖x - x₀‖ → ∀ t ∈ Set.Ioo 0 T, z x t ≤ 0 := fun x hx t _ ↦ by
    simp [z, hη_zero x hx]
  let A₀ : ℝ :=
    C_M * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) + (8 / (N : ℝ)) * τ ^ 2 +
      C_R * R ^ (-(2 * q / (q - 1)))
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hz_diff : ∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T, 0 < z x t →
      ContDiffAt ℝ 2 (fun y ↦ z y t) x ∧
      DifferentiableAt ℝ (z x) t ∧
      ∃ H : EuclideanSpace ℝ (Fin N),
        deriv (z x) t - Δ (fun y ↦ z y t) x + ⟪H, gradient (fun y ↦ z y t) x⟫_ℝ ≤
          -(c_ψ * z x t ^ q) + A₀ := fun x hx t ht hz ↦ by
    obtain ⟨_, _, hcd, hdt, H, hineq⟩ := lz_diff_ineq_supercritical hN hp hq hC_η hM hτ hR hT
      hη_cd hη_rng hη_zero hη_g hη_d2 hu hu_dt x hx t ht hz
    have hη_le1 : (C_M * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) + (8 / (N : ℝ)) * τ ^ 2) *
        η x ≤ C_M * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) + (8 / (N : ℝ)) * τ ^ 2 :=
      mul_le_of_le_one_right (by positivity) (hη_rng x).2
    have hu_nn : -(1 / (2 * (N : ℝ))) * u x t ^ (2 * p) * η x ≤ 0 := by
      have : 0 ≤ (1 / (2 * (N : ℝ))) * u x t ^ (2 * p) * η x := by
        have := (isClassicalSemilinearGradientSolOn_iff.mp hu).2.1 x hx t ht
        have := (hη_rng x).1
        positivity
      linarith only [this]
    refine ⟨hcd, hdt, H, ?_⟩
    dsimp only [c_ψ, A₀]
    linarith only [hineq, hη_le1, hu_nn]
  have hbar := parabolic_bernstein_barrier_le hR hT hq1 hc_ψ hA₀ hz_cont hz_bdry hz_diff
  intro x hx t ht
  have hx_le : ‖x - x₀‖ ≤ R / 2 := by
    have : dist x x₀ < R / 2 := Metric.mem_ball.mp hx
    rw [dist_eq_norm] at this; exact this.le
  have hx_cb : x ∈ Metric.closedBall x₀ (3 * R / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hx_le, hR]
  have hbar_xt := hbar x hx_cb t ht
  let B_M : ℝ := M ^ (-(4 * p / ((p + 1) * q - 2 * p)))
  let B_τ : ℝ := τ ^ 2
  let D_M : ℝ := M ^ (-((p + 1) / ((p + 1) * q - 2 * p)))
  let D_τ : ℝ := M ^ (-(1 / q)) * τ ^ (1 / q)
  have hA_split : (2 * A₀ / c_ψ) ^ (q⁻¹) ≤
      C₁ ^ 2 * (D_M + D_τ) ^ 2 + K_R * (R ^ (-(1 / (q - 1)))) ^ 2 := by
    let P₁ : ℝ := 8 * (N : ℝ) * max C_M (8 / (N : ℝ)) * M ^ (-2 : ℝ) * (B_M + B_τ)
    let P₂ : ℝ := (2 * C_R / c_ψ) * R ^ (-(2 * q / (q - 1)))
    have hP₁_nn : 0 ≤ P₁ := by dsimp [P₁, B_M, B_τ]; positivity
    have hP₂_nn : 0 ≤ P₂ := by dsimp [P₂]; positivity
    have hdiv : 2 * A₀ / c_ψ ≤ P₁ + P₂ := by
      have hc1 : 2 * (C_M * B_M + (8 / (N : ℝ)) * B_τ) / c_ψ ≤ P₁ := by
        have hM_eq : (2 * (C_M * B_M + (8 / (N : ℝ)) * B_τ)) / (M ^ 2 / (4 * (N : ℝ))) =
            8 * (N : ℝ) * M ^ (-2 : ℝ) * (C_M * B_M + (8 / (N : ℝ)) * B_τ) := by
          rw [Real.rpow_neg hM.le, Real.rpow_two]; field_simp [hM.ne', hNp.ne']; ring
        rw [show c_ψ = M ^ 2 / (4 * (N : ℝ)) from rfl, hM_eq]
        have hle : C_M * B_M + (8 / (N : ℝ)) * B_τ ≤ max C_M (8 / (N : ℝ)) * (B_M + B_τ) := by
          have h1 : 0 ≤ B_M := by dsimp [B_M]; positivity
          have h2 : 0 ≤ B_τ := by dsimp [B_τ]; positivity
          nlinarith [le_max_left C_M (8 / (N : ℝ)), le_max_right C_M (8 / (N : ℝ))]
        calc 8 * (N : ℝ) * M ^ (-2 : ℝ) * (C_M * B_M + (8 / (N : ℝ)) * B_τ)
            ≤ 8 * (N : ℝ) * M ^ (-2 : ℝ) * (max C_M (8 / (N : ℝ)) * (B_M + B_τ)) := by
              gcongr
          _ = P₁ := by dsimp [P₁]; ring
      dsimp only [A₀, B_M, B_τ, P₂]
      linarith only [hc1, show 2 * (C_M * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) +
          8 / (N : ℝ) * τ ^ 2 + C_R * R ^ (-(2 * q / (q - 1)))) / c_ψ =
          2 * (C_M * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) + 8 / (N : ℝ) * τ ^ 2) / c_ψ +
            2 * C_R / c_ψ * R ^ (-(2 * q / (q - 1))) by ring]
    have hrpow_sub : (P₁ + P₂) ^ q⁻¹ ≤ P₁ ^ q⁻¹ + P₂ ^ q⁻¹ :=
      Real.rpow_add_le_add_rpow hP₁_nn hP₂_nn (by positivity)
        (by rw [inv_le_one₀ hq0]; exact hq1.le)
    have hP₁_pow : P₁ ^ q⁻¹ ≤ C₁ ^ 2 * (D_M + D_τ) ^ 2 := by
      have hfac : P₁ = (8 * (N : ℝ) * max C_M (8 / (N : ℝ))) *
          (M ^ (-2 : ℝ) * B_M + M ^ (-2 : ℝ) * B_τ) := by dsimp [P₁]; ring
      rw [hfac, Real.mul_rpow (by positivity) (by positivity)]
      have hc1_sq : (8 * (N : ℝ) * max C_M (8 / (N : ℝ))) ^ q⁻¹ = C₁ ^ 2 := by
        dsimp only [C₁]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      have hsum_q : (M ^ (-2 : ℝ) * B_M + M ^ (-2 : ℝ) * B_τ) ^ q⁻¹ ≤
          (M ^ (-2 : ℝ) * B_M) ^ q⁻¹ + (M ^ (-2 : ℝ) * B_τ) ^ q⁻¹ :=
        Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by positivity)
          (by rw [inv_le_one₀ hq0]; exact hq1.le)
      have hBM_pow : (M ^ (-2 : ℝ) * B_M) ^ q⁻¹ = D_M ^ 2 := by
        dsimp only [B_M, D_M]
        rw [← Real.rpow_add hM, ← Real.rpow_mul hM.le, ← Real.rpow_natCast (M ^ _) 2,
          ← Real.rpow_mul hM.le]
        congr 1; push_cast; field_simp [hgap.ne', hq0.ne']; ring
      have hBτ_pow : (M ^ (-2 : ℝ) * B_τ) ^ q⁻¹ = D_τ ^ 2 := by
        dsimp only [B_τ, D_τ]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le,
          ← Real.rpow_natCast τ 2, ← Real.rpow_mul hτ, mul_pow, ← Real.rpow_natCast (M ^ _) 2,
          ← Real.rpow_mul hM.le, ← Real.rpow_natCast (τ ^ _) 2, ← Real.rpow_mul hτ]
        congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring
      have hsq_add : D_M ^ 2 + D_τ ^ 2 ≤ (D_M + D_τ) ^ 2 := by
        have : 0 ≤ 2 * D_M * D_τ := by dsimp [D_M, D_τ]; positivity
        nlinarith only [this]
      rw [hc1_sq]
      calc (C₁ ^ 2) * (M ^ (-2 : ℝ) * B_M + M ^ (-2 : ℝ) * B_τ) ^ q⁻¹
          ≤ C₁ ^ 2 * (D_M ^ 2 + D_τ ^ 2) := by gcongr; linarith only [hsum_q, hBM_pow, hBτ_pow]
        _ ≤ C₁ ^ 2 * (D_M + D_τ) ^ 2 := by gcongr
    have hP₂_pow : P₂ ^ q⁻¹ = K_R * (R ^ (-(1 / (q - 1)))) ^ 2 := by
      dsimp only [P₂, K_R]
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le,
        ← Real.rpow_natCast (R ^ _) 2, ← Real.rpow_mul hR.le]
      congr 2; push_cast; field_simp [hq0.ne', hqm1.ne']
    exact (Real.rpow_le_rpow (by positivity) hdiv (by positivity)).trans
      (hrpow_sub.trans (by linarith only [hP₁_pow, hP₂_pow]))
  have ht_pow : t ^ (-(q - 1)⁻¹) = (t ^ (-(1 / (2 * (q - 1))))) ^ 2 := by
    rw [← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht.1.le]
    congr 1; push_cast; field_simp [hqm1.ne']
  let X : ℝ := R ^ (-(1 / (q - 1)))
  let Y : ℝ := t ^ (-(1 / (2 * (q - 1))))
  have hX_nn : 0 ≤ X := by dsimp [X]; positivity
  have hY_nn : 0 ≤ Y := Real.rpow_nonneg ht.1.le _
  have hD_nn : 0 ≤ D_M + D_τ := by dsimp [D_M, D_τ]; positivity
  have hC₂_sq : C₂ ^ 2 = max K_R K_t := by
    dsimp only [C₂]; exact Real.sq_sqrt (le_max_of_le_left hK_R.le)
  have hz_sq : z x t ≤ (C₁ * (D_M + D_τ) + C₂ * (X + Y)) ^ 2 := by
    have h2 : C₂ ^ 2 * (X ^ 2 + Y ^ 2) ≤ (C₂ * (X + Y)) ^ 2 := by
      have : 0 ≤ 2 * C₂ ^ 2 * X * Y := by positivity
      nlinarith only [this]
    have h3 : 0 ≤ 2 * (C₁ * (D_M + D_τ)) * (C₂ * (X + Y)) := by positivity
    calc z x t ≤ (2 * A₀ / c_ψ) ^ q⁻¹ + K_t * t ^ (-(q - 1)⁻¹) := hbar_xt
      _ ≤ C₁ ^ 2 * (D_M + D_τ) ^ 2 + (K_R * X ^ 2 + K_t * Y ^ 2) := by
          rw [ht_pow]; linarith only [hA_split]
      _ ≤ C₁ ^ 2 * (D_M + D_τ) ^ 2 + (C₂ ^ 2 * X ^ 2 + C₂ ^ 2 * Y ^ 2) := by
          rw [hC₂_sq]; gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ ≤ C₁ ^ 2 * (D_M + D_τ) ^ 2 + (C₂ * (X + Y)) ^ 2 := by linarith only [h2]
      _ ≤ (C₁ * (D_M + D_τ) + C₂ * (X + Y)) ^ 2 := by nlinarith only [h3]
  have hgrad_eq : ‖gradient (fun y ↦ u y t) x‖ ^ 2 = z x t := by
    have hgn : gradient (fun y ↦ v y t) x = -gradient (fun y ↦ u y t) x := by
      dsimp only [v]
      rw [show (fun a ↦ -u a t) = -(fun a ↦ u a t) from rfl, TauCeti.gradient_neg]
    dsimp only [z]
    rw [hη_one x hx_le, mul_one, hgn, norm_neg]
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (by positivity : 0 ≤ C₁ * (D_M + D_τ) + C₂ * (X + Y))]
  rw [hgrad_eq]
  exact Real.sqrt_le_sqrt hz_sq

/-- Theorem `them:q>` (ii) (`main.tex:320-328, 792-800`): if in addition
`u ≥ c_{N, p, q} (M^{-2/((p+1)q - 2p)} + τ^{1/p})` on `Q_{T, R}`, then the global `M, τ`
terms vanish from the gradient estimate on `Q_{T, R/2}`. -/
theorem them_q_gt_ii {N : ℕ} (hN : 0 < N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p / (p + 1) < q) :
    ∃ c > 0, ∀ {M : ℝ}, 0 < M → ∃ C > 0, ∀ {τ : ℝ}, 0 ≤ τ →
      ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {R T : ℝ}, 0 < R → 0 < T →
        ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
          IsClassicalSemilinearGradientSolOn p q M (Metric.ball x₀ R) (Set.Ioo 0 T) u →
          (∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T, deriv (u x) t ≤ τ) →
          (∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T,
            c * (M ^ (-(2 / ((p + 1) * q - 2 * p))) + τ ^ (1 / p)) ≤ u x t) →
          ∀ x ∈ Metric.ball x₀ (R / 2), ∀ t ∈ Set.Ioo 0 T,
            ‖gradient (fun y ↦ u y t) x‖ ≤
              C * (R ^ (-(1 / (q - 1))) + t ^ (-(1 / (2 * (q - 1))))) := by
  obtain ⟨hp0, hp1, hp1p, hNp, hq1, hq0, hqm1, hgap⟩ := supercritical_exponents_pos hN hp hq
  obtain ⟨C_η, hC_η, hcut⟩ := exists_bernstein_cutoff_uniform (N := N)
    (by positivity : 0 < (q + 1) / (2 * q))
    (by rw [div_lt_one (by positivity)]; linarith only [hq1])
  let r₁ : ℝ := 2 * p / (p - 1)
  let r₂ : ℝ := ((p + 1) * q) / (2 * p)
  let C_y1 : ℝ := youngExactConst r₁ (1 / (4 * (N : ℝ))) * (2 * p) ^ (2 * p / (p + 1))
  let C_M : ℝ := youngExactConst r₂ (1 / (8 * (N : ℝ))) * C_y1 ^ (r₂ / (r₂ - 1))
  have hr₁_gt1 : 1 < r₁ := by dsimp [r₁]; rw [one_lt_div hp1]; linarith only [hp]
  have hr₂_gt1 : 1 < r₂ := by
    dsimp [r₂]; rw [one_lt_div (by positivity : 0 < 2 * p)]
    exact ((div_lt_iff₀ hp1p).mp hq).trans_eq (mul_comm q (p + 1))
  have hC_y1 : 0 < C_y1 := by
    dsimp [C_y1]; rw [youngExactConst_def]; positivity
  have hC_M : 0 < C_M := by
    dsimp [C_M]; rw [youngExactConst_def]; positivity
  let c : ℝ := (2 * max (2 * (N : ℝ) * C_M) 16) ^ (2 * p)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, fun {M} hM ↦ ?_⟩
  let C_R : ℝ :=
    youngExactConst q (M ^ 2 / (8 * (N : ℝ))) * ((N + 4) * C_η) ^ (q / (q - 1)) +
      youngExactConst (2 * q / (q + 1)) (M ^ 2 / (8 * (N : ℝ))) *
        (q * M * C_η) ^ (2 * q / (q - 1))
  have hr3_gt1 : 1 < 2 * q / (q + 1) := by rw [one_lt_div (by positivity)]; linarith only [hq1]
  have hC_R : 0 < C_R := by dsimp [C_R]; rw [youngExactConst_def, youngExactConst_def]; positivity
  let c_ψ : ℝ := M ^ 2 / (4 * (N : ℝ))
  let K_R : ℝ := (2 * C_R / c_ψ) ^ (q⁻¹)
  let K_t : ℝ := ((c_ψ / 2) * (q - 1)) ^ (-(q - 1)⁻¹)
  let C_out : ℝ := √(max K_R K_t)
  have hc_ψ : 0 < c_ψ := by dsimp [c_ψ]; positivity
  have hK_R : 0 < K_R := by dsimp [K_R]; positivity
  have hK_t : 0 < K_t := by dsimp [K_t]; positivity
  have hC_out : 0 < C_out := by dsimp [C_out]; exact Real.sqrt_pos.mpr (lt_max_of_lt_left hK_R)
  refine ⟨C_out, hC_out, fun {τ} hτ {x₀ R T} hR hT {u} hu hu_dt hu_lo ↦ ?_⟩
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_zero, _, hη_g, hη_d2⟩ := hcut x₀ hR
  have hc21 := isClassicalC21On_def.mp (isClassicalSemilinearGradientSolOn_iff.mp hu).1
  let v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ -u y s
  let z : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ ‖gradient (fun a ↦ v a s) y‖ ^ 2 * η y
  have hsub_ball : Metric.closedBall x₀ (3 * R / 4) ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball (by linarith only [hR])
  have hv_grad_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun a ↦ v a p.2) p.1)
      (Metric.ball x₀ R ×ˢ Set.Ioo 0 T) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun a ↦ v a p.2) p.1) =
        fun p ↦ -gradient (fun a ↦ u a p.2) p.1 := funext fun p ↦ by
      dsimp only [v]
      rw [show (fun a ↦ -u a p.2) = -(fun a ↦ u a p.2) from rfl, TauCeti.gradient_neg]
    rw [heq]
    exact hc21.2.2.2.2.2.1.neg
  have hz_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ z p.1 p.2)
      (Metric.closedBall x₀ (3 * R / 4) ×ˢ Set.Ioo 0 T) :=
    ((hv_grad_cont.mono (Set.prod_mono hsub_ball le_rfl)).norm.pow 2).mul
      (hη_cd.continuous.comp continuous_fst).continuousOn
  have hz_bdry : ∀ x, 3 * R / 4 ≤ ‖x - x₀‖ → ∀ t ∈ Set.Ioo 0 T, z x t ≤ 0 := fun x hx t _ ↦ by
    simp [z, hη_zero x hx]
  let A₀ : ℝ := C_R * R ^ (-(2 * q / (q - 1)))
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hz_diff : ∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo 0 T, 0 < z x t →
      ContDiffAt ℝ 2 (fun y ↦ z y t) x ∧
      DifferentiableAt ℝ (z x) t ∧
      ∃ H : EuclideanSpace ℝ (Fin N),
        deriv (z x) t - Δ (fun y ↦ z y t) x + ⟪H, gradient (fun y ↦ z y t) x⟫_ℝ ≤
          -(c_ψ * z x t ^ q) + A₀ := fun x hx t ht hz ↦ by
    obtain ⟨hηx, _, hcd, hdt, H, hineq⟩ := lz_diff_ineq_supercritical hN hp hq hC_η hM hτ hR hT
      hη_cd hη_rng hη_zero hη_g hη_d2 hu hu_dt x hx t ht hz
    have hu_ge := hu_lo x hx t ht
    have hpow2p : (2 * max (2 * (N : ℝ) * C_M) 16) *
        (M ^ (-(2 / ((p + 1) * q - 2 * p))) + τ ^ (1 / p)) ^ (2 * p) ≤ u x t ^ (2 * p) := by
      have h1 := Real.rpow_le_rpow (by positivity) hu_ge (by positivity : 0 ≤ 2 * p)
      have hmax_nn : (0 : ℝ) ≤ 2 * max (2 * (N : ℝ) * C_M) 16 := by positivity
      rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hmax_nn,
        inv_mul_cancel₀ (by positivity : 2 * p ≠ 0), Real.rpow_one] at h1
      exact h1
    have hM_part : M ^ (-(4 * p / ((p + 1) * q - 2 * p))) ≤
        (M ^ (-(2 / ((p + 1) * q - 2 * p))) + τ ^ (1 / p)) ^ (2 * p) := by
      have hle : M ^ (-(2 / ((p + 1) * q - 2 * p))) ≤
          M ^ (-(2 / ((p + 1) * q - 2 * p))) + τ ^ (1 / p) := le_add_of_nonneg_right (by positivity)
      have h1 := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ 2 * p)
      rw [← Real.rpow_mul hM.le] at h1
      refine h1.trans_eq' ?_; congr 1; ring
    have hτ_part : τ ^ 2 ≤ (M ^ (-(2 / ((p + 1) * q - 2 * p))) + τ ^ (1 / p)) ^ (2 * p) := by
      have hle : τ ^ (1 / p) ≤ M ^ (-(2 / ((p + 1) * q - 2 * p))) + τ ^ (1 / p) :=
        le_add_of_nonneg_left (by positivity)
      have h1 := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ 2 * p)
      rw [← Real.rpow_mul hτ, show 1 / p * (2 * p) = 2 by field_simp [hp0.ne'], Real.rpow_two]
        at h1
      exact h1
    have hu_cancel : C_M * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) + (8 / (N : ℝ)) * τ ^ 2 ≤
        (1 / (2 * (N : ℝ))) * u x t ^ (2 * p) := by
      have hsum : (2 * (N : ℝ) * C_M) * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) + 16 * τ ^ 2 ≤
          u x t ^ (2 * p) := by
        calc (2 * (N : ℝ) * C_M) * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) + 16 * τ ^ 2
            ≤ max (2 * (N : ℝ) * C_M) 16 * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) +
                max (2 * (N : ℝ) * C_M) 16 * τ ^ 2 := by
              gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
          _ ≤ (2 * max (2 * (N : ℝ) * C_M) 16) *
                (M ^ (-(2 / ((p + 1) * q - 2 * p))) + τ ^ (1 / p)) ^ (2 * p) := by
              have : 0 ≤ max (2 * (N : ℝ) * C_M) 16 := by positivity
              nlinarith only [hM_part, hτ_part, this]
          _ ≤ u x t ^ (2 * p) := hpow2p
      rw [show (1 / (2 * (N : ℝ))) * u x t ^ (2 * p) =
          u x t ^ (2 * p) / (2 * (N : ℝ)) by ring,
        le_div_iff₀ (by positivity : 0 < 2 * (N : ℝ))]
      have hmul : (C_M * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) + (8 / (N : ℝ)) * τ ^ 2) *
          (2 * (N : ℝ)) = (2 * (N : ℝ) * C_M) * M ^ (-(4 * p / ((p + 1) * q - 2 * p))) +
            16 * τ ^ 2 := by
        field_simp [hNp.ne']; ring
      linarith only [hsum, hmul]
    have hη_cancel := mul_le_mul_of_nonneg_right hu_cancel hηx.le
    refine ⟨hcd, hdt, H, ?_⟩
    dsimp only [c_ψ, A₀]
    linarith only [hineq, hη_cancel]
  have hbar := parabolic_bernstein_barrier_le hR hT hq1 hc_ψ hA₀ hz_cont hz_bdry hz_diff
  intro x hx t ht
  have hx_le : ‖x - x₀‖ ≤ R / 2 := by
    have : dist x x₀ < R / 2 := Metric.mem_ball.mp hx
    rw [dist_eq_norm] at this; exact this.le
  have hx_cb : x ∈ Metric.closedBall x₀ (3 * R / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hx_le, hR]
  have hbar_xt := hbar x hx_cb t ht
  have hA_pow : (2 * A₀ / c_ψ) ^ q⁻¹ = K_R * (R ^ (-(1 / (q - 1)))) ^ 2 := by
    dsimp only [A₀, K_R]
    rw [show 2 * (C_R * R ^ (-(2 * q / (q - 1)))) / c_ψ =
        (2 * C_R / c_ψ) * R ^ (-(2 * q / (q - 1))) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le,
      ← Real.rpow_natCast (R ^ _) 2, ← Real.rpow_mul hR.le]
    congr 2; push_cast; field_simp [hq0.ne', hqm1.ne']
  have ht_pow : t ^ (-(q - 1)⁻¹) = (t ^ (-(1 / (2 * (q - 1))))) ^ 2 := by
    rw [← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht.1.le]
    congr 1; push_cast; field_simp [hqm1.ne']
  let X : ℝ := R ^ (-(1 / (q - 1)))
  let Y : ℝ := t ^ (-(1 / (2 * (q - 1))))
  have hX_nn : 0 ≤ X := by dsimp [X]; positivity
  have hY_nn : 0 ≤ Y := Real.rpow_nonneg ht.1.le _
  have hC_sq : C_out ^ 2 = max K_R K_t := by
    dsimp only [C_out]; exact Real.sq_sqrt (le_max_of_le_left hK_R.le)
  have hz_sq : z x t ≤ (C_out * (X + Y)) ^ 2 := by
    have h2 : 0 ≤ 2 * C_out ^ 2 * X * Y := by positivity
    calc z x t ≤ K_R * X ^ 2 + K_t * Y ^ 2 := by
          rw [← hA_pow, ← ht_pow]; exact hbar_xt
      _ ≤ C_out ^ 2 * X ^ 2 + C_out ^ 2 * Y ^ 2 := by
          rw [hC_sq]; gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ ≤ (C_out * (X + Y)) ^ 2 := by nlinarith only [h2]
  have hgrad_eq : ‖gradient (fun y ↦ u y t) x‖ ^ 2 = z x t := by
    have hgn : gradient (fun y ↦ v y t) x = -gradient (fun y ↦ u y t) x := by
      dsimp only [v]
      rw [show (fun a ↦ -u a t) = -(fun a ↦ u a t) from rfl, TauCeti.gradient_neg]
    dsimp only [z]
    rw [hη_one x hx_le, mul_one, hgn, norm_neg]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ C_out * (X + Y)),
    hgrad_eq]
  exact Real.sqrt_le_sqrt hz_sq

/-- Theorem `them:liou>` (`main.tex:348-353, 802-804`): for `p > 1` and `q > 2p / (p + 1)`,
there exists `c = c(N, p, q) > 0` such that for any `M > 0`, no nonnegative classical solution `u`
of `\eqref{eq1}` on `ℝ^N × (-∞, 0)` can satisfy both `u_t ≤ 0` and
`u ≥ c M^{-2 / ((p + 1) q - 2 p)}`. -/
theorem them_liou_gt {N : ℕ} (hN : 0 < N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p / (p + 1) < q) :
    ∃ c > 0, ∀ {M : ℝ}, 0 < M → ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
      IsClassicalSemilinearGradientSolOn p q M Set.univ (Set.Iio 0) u →
      (∀ x, ∀ t < 0, deriv (u x) t ≤ 0) →
      (∀ x, ∀ t < 0, c * M ^ (-(2 / ((p + 1) * q - 2 * p))) ≤ u x t) → False := by
  obtain ⟨c, hc, hq_est⟩ := them_q_gt_ii hN hp hq
  refine ⟨c, hc, fun {M} hM {u} hu hu_dt hu_lo ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hq_est hM
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_crit : 1 < 2 * p / (p + 1) := by
    simpa [criticalGradExponent_def] using criticalGradExponent_gt_one hp
  have hq1 : 1 < q := hq_crit.trans hq
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
  have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin N), ∀ t < 0, gradient (fun y ↦ u y t) x = 0 := by
    intro x₀ t₀ ht₀
    let δ : ℝ := -t₀ / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith only [ht₀]
    have hbd_R : ∀ R : ℝ, 1 ≤ R → ‖gradient (fun y ↦ u y t₀) x₀‖ ≤
        C * (R ^ (-(1 / (q - 1))) + R ^ (-(1 / (2 * (q - 1))))) := fun R hR1 ↦ by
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
      have hc21 := isClassicalC21On_def.mp (isClassicalSemilinearGradientSolOn_iff.mp hu).1
      have hU_dt : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, ∀ s ∈ Set.Ioo 0 T,
          deriv (U y) s ≤ 0 := fun y hy s hs ↦ by
        have hs_mem : t_base + s ∈ Set.Iio 0 := hmapI s hs
        have hud := ((hc21.2.2.2.1 (x₀ + y) (Set.mem_univ _)).differentiableOn one_ne_zero
          (t_base + s) hs_mem).differentiableAt (isOpen_Iio.mem_nhds hs_mem)
        have hcomp : deriv (U y) s = deriv (u (x₀ + y)) (t_base + s) := by
          simpa only [Function.comp_def, mul_one] using
            (hud.hasDerivAt.comp s ((hasDerivAt_id s).const_add t_base)).deriv
        rw [hcomp]
        exact hu_dt (x₀ + y) (t_base + s) hs_mem
      have hU_lo : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, ∀ s ∈ Set.Ioo 0 T,
          c * (M ^ (-(2 / ((p + 1) * q - 2 * p))) + (0 : ℝ) ^ (1 / p)) ≤ U y s :=
        fun y _ s hs ↦ by
          rw [Real.zero_rpow (one_div_pos.mpr hp0).ne', add_zero]
          exact hu_lo (x₀ + y) (t_base + s) (hmapI s hs)
      have hR_half : (0 : EuclideanSpace ℝ (Fin N)) ∈ Metric.ball 0 (R / 2) :=
        Metric.mem_ball_self (half_pos hR)
      have hR_Ioo : R ∈ Set.Ioo 0 T := ⟨hR, by dsimp [T]; linarith only [hδ]⟩
      have hU_grad := hbd le_rfl hR hT hU_sol hU_dt hU_lo 0 hR_half R hR_Ioo
      have hgrad_eq : gradient (fun y ↦ U y R) 0 = gradient (fun y ↦ u y t₀) x₀ := by
        have ht_eq : t_base + R = t₀ := by dsimp [t_base]; ring
        have hev : (fun y ↦ U y R) = (fun y ↦ u y t₀) ∘ (fun y ↦ x₀ + y) := by
          ext y; simp [U, ht_eq]
        rw [hev]
        have hu_diff0 : DifferentiableAt ℝ (fun y ↦ u y t₀) (x₀ + 0) := by
          simpa only [add_zero] using
            ((hc21.2.2.1 t₀ ht₀).contDiffAt
              (isOpen_univ.mem_nhds (Set.mem_univ _))).differentiableAt (by decide)
        have hfd := (hu_diff0.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin N))
          ((hasFDerivAt_id (𝕜 := ℝ) 0).const_add x₀)).fderiv
        simp only [add_zero] at hfd
        have hcomp : (fderiv ℝ (fun y ↦ u y t₀) x₀).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) =
            fderiv ℝ (fun y ↦ u y t₀) x₀ := ContinuousLinearMap.comp_id _
        rw [gradient, hfd, hcomp, ← gradient]
      rwa [hgrad_eq] at hU_grad
    have htend : Tendsto
        (fun R : ℝ ↦ C * (R ^ (-(1 / (q - 1))) + R ^ (-(1 / (2 * (q - 1)))))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ R ^ (-(1 / (q - 1)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by positivity)
      have h2 : Tendsto (fun R : ℝ ↦ R ^ (-(1 / (2 * (q - 1))))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by positivity)
      simpa using tendsto_const_nhds.mul (h1.add h2)
    have hnorm0 : ‖gradient (fun y ↦ u y t₀) x₀‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend
        ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ hbd_R R hR)
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  have hpde := (isClassicalSemilinearGradientSolOn_iff.mp hu).2.2 0 (Set.mem_univ _) (-1)
    (by norm_num : (-1 : ℝ) ∈ Set.Iio 0)
  have hΔ0 : Δ (fun y ↦ u y (-1)) 0 = 0 := by
    have hf1 : fderiv ℝ (fun y ↦ u y (-1)) = fun _ ↦ 0 := funext fun y ↦ by
      rw [← toDual_gradient (f := fun z ↦ u z (-1)) (x := y),
        hgrad0 y (-1) (by norm_num), map_zero]
    simp [TauCeti.laplacian_eq_traceL, hf1]
  have hq0 : 0 < q := zero_lt_one.trans hq1
  rw [hΔ0, hgrad0 0 (-1) (by norm_num), sub_zero, norm_zero, Real.zero_rpow hq0.ne',
    mul_zero, add_zero] at hpde
  have hpos : 0 < u 0 (-1) :=
    lt_of_lt_of_le (by positivity) (hu_lo 0 (-1) (by norm_num))
  have hp_le : u 0 (-1) ^ p ≤ 0 := hpde ▸ hu_dt 0 (-1) (by norm_num)
  exact not_lt.mpr hp_le (Real.rpow_pos_of_pos hpos p)

end SupercriticalBernstein

section RemarkEqU0

/-- Case-1 counterexample for Remark `eq-u0` (`main.tex:331-345`): the spatially homogeneous
blow-up ODE solution `u(x, t) = (1 - t)^{-1}` on `ℝ^N × (0, 1/2)` solves `\eqref{eq1}` with
`p = 2, q = 3, M = 1`, is uniformly bounded (`0 ≤ u ≤ 2`), and has `u₀ ≡ 1 ∈ C¹(ℝ^N)` with
`|Δ u₀ + u₀^p + M |∇ u₀|^q| = 1`, yet `u_t(0, 1/4) = 16 / 9 > 1`. -/
theorem remark_eq_u0_counterexample {N : ℕ} :
    let p : ℝ := 2
    let q : ℝ := 3
    let M : ℝ := 1
    let T : ℝ := 1 / 2
    let u₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := odeGradientSol p 1
    IsClassicalSemilinearGradientSolOn p q M Set.univ (Set.Ioo 0 T) u ∧
      (∀ x : EuclideanSpace ℝ (Fin N), u x 0 = u₀ x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), ∀ t ∈ Set.Ioo 0 T, 0 ≤ u x t ∧ u x t ≤ 2) ∧
      ContDiff ℝ 1 u₀ ∧
      (∀ x : EuclideanSpace ℝ (Fin N),
        |Δ u₀ x + u₀ x ^ p + M * ‖gradient u₀ x‖ ^ q| = 1) ∧
      |Δ u₀ 0 + u₀ 0 ^ p + M * ‖gradient u₀ 0‖ ^ q| < deriv (u 0) (1 / 4) := by
  intro p q M T u₀ u
  have hode := isClassicalSemilinearGradientSolOn_ode (N := N) (p := p) (q := q) (M := M)
    (c₀ := 1) (by dsimp [p]; norm_num) (by dsimp [q]; norm_num) one_pos isOpen_univ (T := T)
    (by dsimp [p, T]; norm_num)
  rcases hode with ⟨hsol, hinit, hpos, hval⟩
  have hu0_eq : ∀ x : EuclideanSpace ℝ (Fin N), u x 0 = u₀ x := fun x ↦ hinit x
  have hu_bd : ∀ x : EuclideanSpace ℝ (Fin N), ∀ t ∈ Set.Ioo 0 T, 0 ≤ u x t ∧ u x t ≤ 2 := by
    intro x t ht
    refine ⟨(hpos x (Set.mem_univ _) t ht).le, ?_⟩
    dsimp only [u]; rw [(hval x (Set.mem_univ _) t ht).1]
    have hbase : 1 / 2 ≤ (1 : ℝ) ^ (-(p - 1)) - (p - 1) * t := by
      dsimp only [p, T] at ht ⊢
      norm_num
      linarith only [ht.2]
    have hexp : (1 : ℝ) / 2 ≤ ((1 : ℝ) ^ (-(p - 1)) - (p - 1) * t) := hbase
    rw [show -(1 : ℝ) / (p - 1) = -1 by norm_num [p], Real.rpow_neg_one]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith only [hexp]
  have hu0_cd : ContDiff ℝ 1 u₀ := contDiff_const
  have hRHS_val : ∀ x : EuclideanSpace ℝ (Fin N),
      |Δ u₀ x + u₀ x ^ p + M * ‖gradient u₀ x‖ ^ q| = 1 := fun x ↦ by
    have hΔ0 : Δ u₀ x = 0 := by
      have hf1 : fderiv ℝ u₀ = fun _ ↦ 0 := funext fun _ ↦ by dsimp [u₀]; simp
      simp [TauCeti.laplacian_eq_traceL, hf1]
    have hgr0 : gradient u₀ x = 0 := by dsimp [u₀]; simp [gradient]
    rw [hΔ0, hgr0]; norm_num [u₀, p, q, M]
  have hderiv_14 : deriv (u 0) (1 / 4) = 16 / 9 := by
    have ht : (1 / 4 : ℝ) ∈ Set.Ioo 0 T := by dsimp [T]; constructor <;> norm_num
    obtain ⟨hv, hd⟩ := hval 0 (Set.mem_univ _) (1 / 4) ht
    rw [hd, hv]
    norm_num [p]
  refine ⟨hsol, hu0_eq, hu_bd, hu0_cd, hRHS_val, ?_⟩
  rw [hRHS_val 0, hderiv_14]
  norm_num

private lemma hasDerivAt_rpow_norm_eq_zero_of_deriv_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ℝ → E} {t : ℝ} {q : ℝ} (hq : 1 < q) (hg : HasDerivAt g 0 t) :
    HasDerivAt (fun s ↦ ‖g s‖ ^ q) 0 t := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  by_cases hg0 : g t = 0
  · rw [hasDerivAt_iff_tendsto]
    simp only [hg0, norm_zero, Real.zero_rpow hq0.ne', sub_zero, smul_zero]
    have hdiff : Tendsto (fun s ↦ ‖s - t‖⁻¹ * ‖g s‖) (𝓝[≠] t) (𝓝 0) := by
      have h1 := hasDerivAt_iff_tendsto.mp hg
      simpa [hg0] using h1.mono_left nhdsWithin_le_nhds
    have hev_le : ∀ᶠ s in 𝓝 t, ‖g s‖ ≤ ‖s - t‖ := by
      have hnh : ∀ᶠ s in 𝓝[≠] t, ‖s - t‖⁻¹ * ‖g s‖ < 1 := hdiff (gt_mem_nhds zero_lt_one)
      rw [eventually_nhdsWithin_iff] at hnh
      filter_upwards [hnh] with s hs
      rcases eq_or_ne s t with rfl | hne
      · simp [hg0]
      · have hpos : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hlt := hs hne
        rw [inv_mul_lt_iff₀ hpos, mul_one] at hlt
        exact hlt.le
    have hlim : Tendsto (fun s : ℝ ↦ ‖s - t‖ ^ (q - 1)) (𝓝 t) (𝓝 0) := by
      have ht0 : Tendsto (fun s : ℝ ↦ ‖s - t‖) (𝓝 t) (𝓝 0) :=
        continuous_norm.continuousAt.comp (continuousAt_id.sub continuousAt_const) |>.mono_right
          (by simp)
      have h0 : (0 : ℝ) ^ (q - 1) = 0 := Real.zero_rpow hq1.ne'
      exact h0 ▸ (ht0.rpow tendsto_const_nhds (Or.inr hq1))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
    filter_upwards [hev_le] with s hs
    rcases eq_or_ne s t with rfl | hne
    · simp [Real.zero_rpow hq1.ne']
    · have hpos : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc ‖s - t‖⁻¹ * ‖g s‖ ^ q ≤ ‖s - t‖⁻¹ * ‖s - t‖ ^ q := by
            gcongr
        _ = ‖s - t‖ ^ (q - 1) := by
            nth_rw 1 [← Real.rpow_one ‖s - t‖, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
            congr 1; ring
  · have hpos : 0 < ‖g t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
    have hgt : 0 < ⟪g t, g t⟫_ℝ := by simpa only [real_inner_self_eq_norm_sq] using hpos
    have hin : HasDerivAt (fun s ↦ ⟪g s, g s⟫_ℝ) 0 t :=
      (hg.hasFDerivAt.inner ℝ hg.hasFDerivAt).hasDerivAt.congr_deriv (by simp)
    have hpow := (Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl hgt.ne')).comp t hin
    refine (hpow.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv
      (mul_zero _)
    dsimp only [Function.comp_apply]
    rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖g s‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring

private lemma hasDerivAt_rpow_pos_of_nonneg_near
    {f : ℝ → ℝ} {t p : ℝ} (hp : 1 < p) (hf_pos : ∀ᶠ s in 𝓝 t, 0 ≤ f s)
    (hf : HasDerivAt f (deriv f t) t) :
    HasDerivAt (fun s ↦ f s ^ p) (p * f t ^ (p - 1) * deriv f t) t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hft_nn : 0 ≤ f t := hf_pos.self_of_nhds
  rcases hft_nn.eq_or_lt with h0 | hpos
  · have hd0 : deriv f t = 0 := by
      have hmin : IsLocalMin f t := hf_pos.mono fun s hs ↦ by simpa [h0] using hs
      exact hmin.deriv_eq_zero
    rw [hd0, mul_zero]
    rw [hasDerivAt_iff_tendsto]
    simp only [← h0, Real.zero_rpow hp0.ne', sub_zero, smul_zero]
    have hev : ∀ᶠ s in 𝓝 t, |f s| ≤ ‖s - t‖ := by
      have hlim : Tendsto (fun s ↦ ‖s - t‖⁻¹ * ‖f s‖) (𝓝[≠] t) (𝓝 0) := by
        have h1 := hasDerivAt_iff_tendsto.mp hf
        simpa [← h0, hd0] using h1.mono_left nhdsWithin_le_nhds
      have hnh : ∀ᶠ s in 𝓝[≠] t, ‖s - t‖⁻¹ * ‖f s‖ < 1 := hlim (gt_mem_nhds zero_lt_one)
      rw [eventually_nhdsWithin_iff] at hnh
      filter_upwards [hnh] with s hs
      rcases eq_or_ne s t with rfl | hne
      · simp [← h0]
      · have hpos_st : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hlt := hs hne
        rw [inv_mul_lt_iff₀ hpos_st, mul_one, Real.norm_eq_abs] at hlt
        exact hlt.le
    have hlim : Tendsto (fun s : ℝ ↦ ‖s - t‖ ^ (p - 1)) (𝓝 t) (𝓝 0) := by
      have ht0 : Tendsto (fun s : ℝ ↦ ‖s - t‖) (𝓝 t) (𝓝 0) :=
        continuous_norm.continuousAt.comp (continuousAt_id.sub continuousAt_const) |>.mono_right
          (by simp)
      have h0p : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow hp1.ne'
      exact h0p ▸ (ht0.rpow tendsto_const_nhds (Or.inr hp1))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
    filter_upwards [hev, hf_pos] with s hs hfs
    rcases eq_or_ne s t with rfl | hne
    · simp [Real.zero_rpow hp1.ne']
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg hfs _)]
      rw [abs_of_nonneg hfs] at hs
      have hpos_st : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      calc ‖s - t‖⁻¹ * f s ^ p ≤ ‖s - t‖⁻¹ * ‖s - t‖ ^ p := by gcongr
        _ = ‖s - t‖ ^ (p - 1) := by
            nth_rw 1 [← Real.rpow_one ‖s - t‖, ← Real.rpow_neg hpos_st.le, ← Real.rpow_add hpos_st]
            congr 1; ring
  · exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')).comp t hf

private lemma hasFDerivAt_prodMk_left' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) (t : F) :
    HasFDerivAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E F) x :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

private lemma hasFDerivAt_prodMk_right' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) (t : F) :
    HasFDerivAt (fun s : F ↦ (x, s)) (ContinuousLinearMap.inr ℝ E F) t :=
  ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

private lemma hasFDerivAt_eval_comp {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {L : F → G →L[ℝ] H} {L' : F →L[ℝ] (G →L[ℝ] H)}
    {g : E → F} {g' : E →L[ℝ] F} {x : E}
    (hg : HasFDerivAt g g' x) (hL : HasFDerivAt L L' (g x)) (v : G) :
    HasFDerivAt (fun y ↦ L (g y) v)
      (((ContinuousLinearMap.apply ℝ H v).comp L').comp g') x :=
  ((ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp (g x) hL).comp x hg

private lemma u_t_commute_of_contDiffAt3 {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hu_cd : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 2 (fun y ↦ deriv (u y) t) x ∧
      ContDiffAt ℝ 2 (fun s ↦ deriv (u x) s) t ∧
      HasDerivAt (fun s ↦ gradient (fun y ↦ u y s) x) (gradient (fun y ↦ deriv (u y) t) x) t ∧
      HasDerivAt (fun s ↦ Δ (fun y ↦ u y s) x) (Δ (fun y ↦ deriv (u y) t) x) t := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
  let F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := Function.uncurry u
  have hF_ev : ∀ᶠ p : EuclideanSpace ℝ (Fin N) × ℝ in 𝓝 (x, t), ContDiffAt ℝ 3 F p :=
    hu_cd.eventually (by decide)
  have hderiv_ev : ∀ᶠ p : EuclideanSpace ℝ (Fin N) × ℝ in 𝓝 (x, t),
      deriv (u p.1) p.2 = fderiv ℝ F p (0, 1) := hF_ev.mono fun p hp ↦ by
    have hp1 : DifferentiableAt ℝ F p := hp.differentiableAt (by decide)
    have hcurve : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h1 := hp1.hasFDerivAt.comp_hasDerivAt p.2 hcurve
    exact h1.deriv
  have hxt_t : Tendsto (fun r : ℝ ↦ (x, r)) (𝓝 t) (𝓝 (x, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hyt_x : Tendsto (fun z : EuclideanSpace ℝ (Fin N) ↦ (z, t)) (𝓝 x) (𝓝 (x, t)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hderiv_x : (fun y ↦ deriv (u y) t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ F (y, t) (0, 1) :=
    hyt_x.eventually hderiv_ev
  have hderiv_t : (fun s ↦ deriv (u x) s) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ F (x, s) (0, 1) :=
    hxt_t.eventually hderiv_ev
  have hDF_cd2 : ContDiffAt ℝ 2 (fderiv ℝ F) (x, t) := hu_cd.fderiv_right (m := 2) (by decide)
  have h_cd2_x : ContDiffAt ℝ 2 (fun y ↦ deriv (u y) t) x := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hderiv_x
    exact (hDF_cd2.clm_apply contDiffAt_const).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have h_cd2_t : ContDiffAt ℝ 2 (fun s ↦ deriv (u x) s) t := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hderiv_t
    exact (hDF_cd2.clm_apply contDiffAt_const).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hf1_eq : ∀ᶠ p : EuclideanSpace ℝ (Fin N) × ℝ in 𝓝 (x, t),
      fderiv ℝ (fun y ↦ u y p.2) p.1 =
        (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ) :=
    hF_ev.mono fun p hp ↦ by
      have hp1 : DifferentiableAt ℝ F p := hp.differentiableAt (by decide)
      exact (hp1.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left' p.1 p.2)).fderiv
  have hf1_t : (fun s ↦ fderiv ℝ (fun y ↦ u y s) x) =ᶠ[𝓝 t]
      fun s ↦ (fderiv ℝ F (x, s)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ) :=
    hxt_t.eventually hf1_eq
  have hD2F : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x, t)) (x, t) :=
    hu_cd.hasFDerivAt_fderiv (by norm_num)
  have hD_f1 : HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ u y s) x)
      (((fderiv ℝ (fderiv ℝ F) (x, t) (0, 1))).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)) t := by
    have h1 := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin N))
        (EuclideanSpace ℝ (Fin N) × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)).hasFDerivAt.comp t
      ((hD2F.comp t (hasFDerivAt_prodMk_right' x t)).hasDerivAt.hasFDerivAt)
    have h2 : HasDerivAt
        (fun s ↦ (fderiv ℝ F (x, s)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ))
        ((fderiv ℝ (fderiv ℝ F) (x, t) (0, 1)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)) t := by
      refine h1.hasDerivAt.congr_deriv ?_
      ext v; simp
    exact h2.congr_of_eventuallyEq hf1_t
  have hsymm2 : IsSymmSndFDerivAt ℝ F (x, t) := hu_cd.isSymmSndFDerivAt (by norm_num)
  have hgrad_f1 : fderiv ℝ (fun y ↦ deriv (u y) t) x =
      (fderiv ℝ (fderiv ℝ F) (x, t) (0, 1)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ) := by
    rw [hderiv_x.fderiv_eq]
    have hd := hasFDerivAt_eval_comp (hasFDerivAt_prodMk_left' x t) hD2F
      ((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ))
    rw [hd.fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inl_apply]
    exact hsymm2.eq (v, 0) (0, 1)
  have hdt_grad : HasDerivAt (fun s ↦ gradient (fun y ↦ u y s) x)
      (gradient (fun y ↦ deriv (u y) t) x) t := by
    rw [gradient, hgrad_f1]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t hD_f1
  have hΔ_s_eq : ∀ᶠ s in 𝓝 t,
      Δ (fun y ↦ u y s) x =
        ∑ i, fderiv ℝ (fderiv ℝ F) (x, s) (b i, 0) (b i, 0) := by
    filter_upwards [hxt_t.eventually hF_ev] with s hs
    change ContDiffAt ℝ 3 F (x, s) at hs
    have hs_cd2 : ContDiffAt ℝ 2 F (x, s) := hs.of_le (by decide)
    have hslice_cd2 : ContDiffAt ℝ 2 (fun y ↦ u y s) x :=
      hs_cd2.comp x (contDiffAt_id.prodMk contDiffAt_const)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      (hslice_cd2.hasFDerivAt_fderiv le_rfl).differentiableAt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hys_x : Tendsto (fun y : EuclideanSpace ℝ (Fin N) ↦ (y, s)) (𝓝 x) (𝓝 (x, s)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hdir : (fun y ↦ fderiv ℝ (fun z ↦ u z s) y (b i)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ F (y, s) (b i, 0) := by
      filter_upwards [hys_x.eventually (hs.eventually (by decide))] with y hy
      change ContDiffAt ℝ 3 F (y, s) at hy
      have hy1 : DifferentiableAt ℝ F (y, s) := hy.differentiableAt (by decide)
      have h1 := hy1.hasFDerivAt.comp y (hasFDerivAt_prodMk_left' y s)
      have h1' : HasFDerivAt (fun z ↦ u z s)
          ((fderiv ℝ F (y, s)).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)) y := h1
      rw [h1'.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [hdir.fderiv_eq]
    have hd' := hasFDerivAt_eval_comp (hasFDerivAt_prodMk_left' x s)
      (hs.hasFDerivAt_fderiv (by norm_num)) (b i, (0 : ℝ))
    rw [hd'.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inl_apply]
  have hΔ_ut_eq : Δ (fun y ↦ deriv (u y) t) x =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (x, t) (b i, 0) (b i, 0) (0, 1) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      (h_cd2_x.hasFDerivAt_fderiv le_rfl).differentiableAt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦ deriv (u z) t) y (b i)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fderiv ℝ F) (y, t) (b i, 0) (0, 1) := by
      filter_upwards [hyt_x.eventually hderiv_ev, hyt_x.eventually hF_ev] with y _ hy_cd
      change ContDiffAt ℝ 3 F (y, t) at hy_cd
      have hzy_y : Tendsto (fun z : EuclideanSpace ℝ (Fin N) ↦ (z, t)) (𝓝 y) (𝓝 (y, t)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      have hev_y : (fun z ↦ deriv (u z) t) =ᶠ[𝓝 y] fun z ↦ fderiv ℝ F (z, t) (0, 1) := by
        filter_upwards [hzy_y.eventually (hy_cd.eventually (by decide))] with z hz
        change ContDiffAt ℝ 3 F (z, t) at hz
        have hz1 : DifferentiableAt ℝ F (z, t) := hz.differentiableAt (by decide)
        have hcurve : HasDerivAt (fun s : ℝ ↦ (z, s)) (0, 1) t :=
          (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
        exact (hz1.hasFDerivAt.comp_hasDerivAt t hcurve).deriv
      rw [hev_y.fderiv_eq]
      have hd := hasFDerivAt_eval_comp (hasFDerivAt_prodMk_left' y t)
        (hy_cd.hasFDerivAt_fderiv (by norm_num)) ((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ))
      rw [hd.fderiv]; simp [(hy_cd.isSymmSndFDerivAt (by norm_num)).eq]
    rw [h1.fderiv_eq]
    have hD3a := hasFDerivAt_eval_comp (hasFDerivAt_prodMk_left' x t)
      (hDF_cd2.hasFDerivAt_fderiv (by norm_num)) (b i, (0 : ℝ))
    have hD3b := (ContinuousLinearMap.apply ℝ ℝ
      ((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ))).hasFDerivAt.comp x hD3a
    change HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ F) (y, t) (b i, 0) (0, 1)) _ x at hD3b
    rw [hD3b.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inl_apply]
  have hD3F := (hDF_cd2.hasFDerivAt_fderiv (by norm_num)).comp t (hasFDerivAt_prodMk_right' x t)
  have hsum_d : HasDerivAt
      (fun s ↦ ∑ i, fderiv ℝ (fderiv ℝ F) (x, s) (b i, 0) (b i, 0))
      (∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (x, t) (0, 1) (b i, 0) (b i, 0)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h1 := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N) × ℝ →L[ℝ] ℝ)
      (b i, (0 : ℝ))).hasFDerivAt.comp t hD3F
    have h2 := (ContinuousLinearMap.apply ℝ ℝ (b i, (0 : ℝ))).hasFDerivAt.comp t h1
    refine h2.hasDerivAt.congr_deriv ?_
    simp
  have hsymm_sum :
      (∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (x, t) (0, 1) (b i, 0) (b i, 0)) =
      Δ (fun y ↦ deriv (u y) t) x := by
    rw [hΔ_ut_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm1 : fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (x, t) (0, 1) (b i, 0) (b i, 0) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (x, t) (b i, 0) (0, 1) (b i, 0) := by
      have hc : ContDiffAt ℝ 2 (fun p ↦ fderiv ℝ F p (b i, (0 : ℝ))) (x, t) :=
        hDF_cd2.clm_apply contDiffAt_const
      have h1 := TauCeti.fderiv_fderiv_fderiv_apply hu_cd (b i, (0 : ℝ)) (0, 1) (b i, 0)
      have h2 := TauCeti.fderiv_fderiv_fderiv_apply hu_cd (b i, (0 : ℝ)) (b i, 0) (0, 1)
      have hsym := (hc.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (b i, 0)
      exact (h1.symm.trans hsym).trans h2
    have hcomm2 := TauCeti.fderiv_fderiv_fderiv_apply_comm hu_cd (by norm_num)
      (b i, (0 : ℝ)) (0, 1) (b i, 0)
    exact hcomm1.trans hcomm2
  exact ⟨h_cd2_x, h_cd2_t, hdt_grad, (hsum_d.congr_of_eventuallyEq hΔ_s_eq).congr_deriv hsymm_sum⟩

/-- Sharp repaired maximum-principle bound for Remark `eq-u0` (`main.tex:331-345`):
for a bounded open domain `Ω` with `interior (closure Ω) = Ω`, homogeneous Dirichlet boundary
condition `u = 0` on `∂Ω × (0, T)`, bounded nonnegative `u ≤ m` on `Ω × (0, T)`, `C³` interior
regularity and `u_t ∈ C(\overline{Ω} × [0, T])`, and `|Δ u₀ + u₀^p + M |∇ u₀|^q| ≤ K₀`,
the time derivative satisfies `u_t(x, t) ≤ K₀ exp(p m^{p - 1} t)` on `\overline{Ω} × [0, T]`. -/
theorem remark_eq_u0_repaired {N : ℕ} {p q M T m K₀ : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hT : 0 < T) (hm : 0 ≤ m) (hK₀ : 0 ≤ K₀)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_reg : interior (closure Ω) = Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_sol : IsClassicalSemilinearGradientSolOn p q M Ω (Set.Ioo 0 T) u)
    (hu_c3 : ContDiffOn ℝ 3 (Function.uncurry u) (Ω ×ˢ Set.Ioo 0 T))
    (hut_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (u z.1) z.2)
      (closure Ω ×ˢ Set.Icc 0 T))
    (hu_bdd : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, u x t ≤ m)
    (hu_bdy : ∀ x ∈ frontier (closure Ω), ∀ t ∈ Set.Ioo 0 T, u x t = 0)
    (hu_init : ∀ x ∈ Ω,
      deriv (u x) 0 = Δ u₀ x + u₀ x ^ p + M * ‖gradient u₀ x‖ ^ q ∧
        |Δ u₀ x + u₀ x ^ p + M * ‖gradient u₀ x‖ ^ q| ≤ K₀) :
    ∀ x ∈ closure Ω, ∀ t ∈ Set.Icc 0 T,
      deriv (u x) t ≤ K₀ * Real.exp (p * m ^ (p - 1) * t) := by
  let E := EuclideanSpace ℝ (Fin N)
  let K : Set E := closure Ω
  have hK_cpt : IsCompact K := hΩ_bdd.isCompact_closure
  have hfr_eq : frontier K = K \ Ω := by
    dsimp only [K]; rw [frontier, closure_closure, hΩ_reg]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let μ : ℝ := p * m ^ (p - 1)
  have hμ_nn : 0 ≤ μ := by dsimp [μ]; positivity
  let v : ℝ → E → ℝ := fun s y ↦ Real.exp (-μ * s) * deriv (u y) s
  have hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ K) := by
    have hmap : ContinuousOn (fun q : ℝ × E ↦ (q.2, q.1)) (Set.Icc 0 T ×ˢ K) :=
      (continuous_snd.prodMk continuous_fst).continuousOn
    have hsub : MapsTo (fun q : ℝ × E ↦ (q.2, q.1)) (Set.Icc 0 T ×ˢ K) (K ×ˢ Set.Icc 0 T) :=
      fun q hq ↦ ⟨hq.2, hq.1⟩
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
      (hut_cont.comp hmap hsub)
  have hlat_zero : ∀ x ∈ frontier K, ∀ t ∈ Set.Icc 0 T, deriv (u x) t = 0 := fun x hx t ht ↦ by
    have hx_fr : x ∈ frontier (closure Ω) := hx
    have hIoo : ∀ s ∈ Set.Ioo 0 T, deriv (u x) s = 0 := fun s hs ↦ by
      have hev : u x =ᶠ[𝓝 s] 0 := eventually_of_mem (isOpen_Ioo.mem_nhds hs)
        fun r hr ↦ hu_bdy x hx_fr r hr
      exact hev.deriv_eq.trans (by simp)
    have ht_cl : t ∈ closure (Set.Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact ht
    have hcont_t : ContinuousOn (fun s ↦ deriv (u x) s) (Set.Icc 0 T) :=
      hut_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hK_cpt.isClosed.frontier_subset hx, hs⟩
    have hcw : ContinuousWithinAt (fun s ↦ deriv (u x) s) (Set.Ioo 0 T) t :=
      (hcont_t t ht).mono Set.Ioo_subset_Icc_self
    have : (𝓝[Set.Ioo 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
    exact tendsto_nhds_unique hcw
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hIoo s hs).symm))
  have hinit : ∀ x ∈ K, v 0 x ≤ K₀ := fun x hx ↦ by
    dsimp only [v]
    rw [mul_zero, Real.exp_zero, one_mul]
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨hd, hk⟩ := hu_init x hxΩ
      rw [hd]
      exact (le_abs_self _).trans hk
    · have hx_fr : x ∈ frontier K := hfr_eq ▸ ⟨hx, hxΩ⟩
      rw [hlat_zero x hx_fr 0 (Set.left_mem_Icc.mpr hT.le)]
      exact hK₀
  have hlat : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ frontier K, v s x ≤ K₀ := fun s hs x hx ↦ by
    dsimp only [v]
    rw [hlat_zero x hx s hs, mul_zero]
    exact hK₀
  have hdiff : ∀ ⦃s⦄, s ∈ Set.Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun r ↦ v r x) s := fun s hs x hx ↦ by
    have hxΩ : x ∈ Ω := hΩ_reg ▸ hx
    have hopen : IsOpen (Ω ×ˢ Set.Ioo 0 T) := hΩ_open.prod isOpen_Ioo
    obtain ⟨_, h_cd2_t, _, _⟩ :=
      u_t_commute_of_contDiffAt3 (hu_c3.contDiffAt (hopen.mem_nhds ⟨hxΩ, hs⟩))
    exact ((Real.differentiableAt_exp.comp s
      (differentiableAt_const (-μ) |>.mul differentiableAt_id)).mul
      (h_cd2_t.differentiableAt (by decide)))
  have hloc : ∀ ⦃s⦄, s ∈ Set.Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      IsLocalMax (v s) x → K₀ < v s x → deriv (fun r ↦ v r x) s ≤ 0 :=
    fun s hs x hx hmax hv_gt ↦ by
      have hxΩ : x ∈ Ω := hΩ_reg ▸ hx
      have hopen : IsOpen (Ω ×ˢ Set.Ioo 0 T) := hΩ_open.prod isOpen_Ioo
      obtain ⟨h_cd2_x, h_cd2_t, hdt_grad, hdt_Δ⟩ :=
        u_t_commute_of_contDiffAt3 (hu_c3.contDiffAt (hopen.mem_nhds ⟨hxΩ, hs⟩))
      have hexp_pos : 0 < Real.exp (-μ * s) := Real.exp_pos _
      have hw_gt0 : 0 < deriv (u x) s := by
        have hlt : 0 < Real.exp (-μ * s) * deriv (u x) s := hK₀.trans_lt hv_gt
        exact pos_of_mul_pos_right hlt hexp_pos.le
      have hw_max : IsLocalMax (fun y ↦ deriv (u y) s) x := by
        refine hmax.mono fun y hy ↦ ?_
        dsimp only [v] at hy
        exact le_of_mul_le_mul_left hy hexp_pos
      have hw_grad0 : gradient (fun y ↦ deriv (u y) s) x = 0 := by
        have hfd : fderiv ℝ (fun y ↦ deriv (u y) s) x = 0 :=
          hw_max.fderiv_eq_zero
        rw [gradient, hfd, map_zero]
      have hw_Δ_le0 : Δ (fun y ↦ deriv (u y) s) x ≤ 0 :=
        TauCeti.laplacian_nonpos_of_isLocalMax (h_cd2_x.of_le le_rfl) hw_max
      have hpde_ev : (fun r ↦ deriv (u x) r) =ᶠ[𝓝 s]
          fun r ↦ Δ (fun y ↦ u y r) x + u x r ^ p + M * ‖gradient (fun y ↦ u y r) x‖ ^ q :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ by
          have := (isClassicalSemilinearGradientSolOn_iff.mp hu_sol).2.2 x hxΩ r hr
          linarith only [this]
      have hu_nn_ev : ∀ᶠ r in 𝓝 s, 0 ≤ u x r :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦
          (isClassicalSemilinearGradientSolOn_iff.mp hu_sol).2.1 x hxΩ r hr
      have hu_dt : HasDerivAt (u x) (deriv (u x) s) s :=
        (((isClassicalC21On_def.mp (isClassicalSemilinearGradientSolOn_iff.mp hu_sol).1).2.2.2.1
          x hxΩ).differentiableOn one_ne_zero s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
          |>.hasDerivAt
      have hu_pow_d : HasDerivAt (fun r ↦ u x r ^ p)
          (p * u x s ^ (p - 1) * deriv (u x) s) s :=
        hasDerivAt_rpow_pos_of_nonneg_near hp hu_nn_ev hu_dt
      have hgrad_d : HasDerivAt (fun r ↦ M * ‖gradient (fun y ↦ u y r) x‖ ^ q) 0 s := by
        rw [hw_grad0] at hdt_grad
        simpa only [mul_zero] using
          (hasDerivAt_rpow_norm_eq_zero_of_deriv_zero hq hdt_grad).const_mul M
      have hsum_d := (hdt_Δ.add hu_pow_d).add hgrad_d
      have hutt_eq : deriv (deriv (u x)) s =
          Δ (fun y ↦ deriv (u y) s) x + p * u x s ^ (p - 1) * deriv (u x) s := by
        rw [hpde_ev.deriv_eq]; exact hsum_d.deriv.trans (add_zero _)
      have hv_d : HasDerivAt (fun r ↦ v r x)
          (Real.exp (-μ * s) * (deriv (deriv (u x)) s - μ * deriv (u x) s)) s := by
        have he_d : HasDerivAt (fun r ↦ Real.exp (-μ * r)) (-μ * Real.exp (-μ * s)) s :=
          (((hasDerivAt_id s).const_mul (-μ)).exp).congr_deriv (by simp only [id_eq]; ring)
        have hw_d := (h_cd2_t.differentiableAt (by decide)).hasDerivAt
        refine (he_d.mul hw_d).congr_deriv ?_; ring
      have hu_le_m : p * u x s ^ (p - 1) ≤ μ := by
        dsimp only [μ]
        have hu_nn := (isClassicalSemilinearGradientSolOn_iff.mp hu_sol).2.1 x hxΩ s hs
        have h1 := Real.rpow_le_rpow hu_nn (hu_bdd x hxΩ s hs) hp1.le
        exact mul_le_mul_of_nonneg_left h1 hp0.le
      have hneg : deriv (deriv (u x)) s - μ * deriv (u x) s ≤ 0 := by
        rw [hutt_eq]
        have hmul := mul_le_mul_of_nonneg_right hu_le_m hw_gt0.le
        linarith only [hw_Δ_le0, hmul]
      rw [hv_d.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hneg
  have hmax_bd := TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary
    hK_cpt hv_cont hdiff hloc hinit hlat
  intro x hx t ht
  have hbt := hmax_bd ht hx
  dsimp only [v] at hbt
  have hmul := mul_le_mul_of_nonneg_left hbt (Real.exp_pos (μ * t)).le
  rw [← mul_assoc, ← Real.exp_add, show μ * t + -μ * t = 0 by ring, Real.exp_zero, one_mul,
    mul_comm (Real.exp (μ * t)) K₀] at hmul
  exact hmul

end RemarkEqU0

end Papers.arxiv_2408_02893
