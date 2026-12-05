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
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2408_02893.IntegralLiouville
import Papers.arxiv_2408_02893.IntegralLiouvilleZero
import Papers.arxiv_2408_02893.ParabolicBlowupLimit
import Papers.arxiv_2408_02893.ParabolicDoubling
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Universal Estimates for Critical Equation `\eqref{eq1}` in `arxiv-2408.02893`

This module proves Theorem `unifor-esti` (`\eqref{uni-3}`, `\eqref{uni-2}`, `main.tex:364-369,
394-396`) from Section 4 of Liang--Zhang (`arXiv:2408.02893v1`), combining the Poláčik--Quittner--
Souplet doubling lemma (`ParabolicDoubling.lean`), Arzelà--Ascoli Duhamel compactness
(`ParabolicBlowupLimit.lean`), and the Section 3 Liouville theorems (`IntegralLiouville.lean`,
`IntegralLiouvilleZero.lean`).

## Main declarations

* `Papers.arxiv_2408_02893.them_unifor_esti_parabolic`: sharp parabolic-distance estimate
  `\eqref{uni-3}` for `\eqref{eq1}` with `1 < p < p_B`, `q = 2p/(p+1)`, `0 < M < ε₀`.
* `Papers.arxiv_2408_02893.them_unifor_esti`: Theorem `unifor-esti` (`\eqref{uni-2}`,
  `main.tex:364-369`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff Gradient

namespace Papers.arxiv_2408_02893

section UniversalCriticalEstimates

/-- Sharp parabolic-distance universal estimate `\eqref{uni-3}` (`main.tex:394-396`) for
`\eqref{eq1}`: when `0 < N`, `1 < p < p_B`, and `q = 2p / (p + 1)`, there exist `ε₀(N, p) > 0`
and `C(N, p) > 0` such that for any `M ∈ (0, ε₀)`, `T > 0`, open domain `Ω ⊆ ℝ^N`, and
nonnegative classical solution `u` of `\eqref{eq1}` on `Ω × (0, T)`,
`u(x, t) + |∇ u(x, t)|^{2/(p+1)} ≤ C d_P((x, t), ∂D)^{-2/(p-1)}`. -/
theorem them_unifor_esti_parabolic {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p)
    (hpB : BidautVeronLt N p) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {M : ℝ}, 0 < M → M < ε₀ → ∀ {T : ℝ}, 0 < T →
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
          IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M Ω (Set.Ioo 0 T) u →
          ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
            u x t + ‖gradient (fun y ↦ u y t) x‖ ^ ((2 : ℝ) / (p + 1)) ≤
              C * Metric.infDist (TauCeti.ParabolicSpaceTime.ofCoords x t)
                (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹'
                  (Ω ×ˢ Set.Ioo 0 T))) ^ (-(2 / (p - 1))) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨ε_int, hε_int, h_int_eq⟩ := them_int_q_eq hN hp hpB
  let ε₀ : ℝ := ε_int / 2
  have hε₀ : 0 < ε₀ := half_pos hε_int
  have hM_bound : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {M : ℝ}, 0 < M → M < ε₀ → ∀ {T : ℝ}, 0 < T →
      ∀ {Ω : Set E}, IsOpen Ω → ∀ {u : E → ℝ → ℝ},
        IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M Ω (Set.Ioo 0 T) u →
        ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
          u x t ^ ((p - 1) / 2) + ‖gradient (fun y ↦ u y t) x‖ ^ ((p - 1) / (p + 1)) ≤
            C₀ * Metric.infDist (TauCeti.ParabolicSpaceTime.ofCoords x t)
              (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹'
                (Ω ×ˢ Set.Ioo 0 T))) ^ (-1 : ℝ) := by
    by_contra hno
    push Not at hno
    have hfail : ∀ k : ℕ, ∃ (M T : ℝ) (Ω : Set E) (u : E → ℝ → ℝ) (y₀ : E) (s₀ : ℝ),
        0 < M ∧ M < ε₀ ∧ 0 < T ∧ IsOpen Ω ∧
        IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M Ω (Set.Ioo 0 T) u ∧
        y₀ ∈ Ω ∧ s₀ ∈ Set.Ioo 0 T ∧
        2 * (2 * ((k : ℝ) + 1)) * Metric.infDist (TauCeti.ParabolicSpaceTime.ofCoords y₀ s₀)
          (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹'
            (Ω ×ˢ Set.Ioo 0 T))) ^ (-1 : ℝ) <
          doublingM p u (TauCeti.ParabolicSpaceTime.ofCoords y₀ s₀) := by
      intro k
      obtain ⟨M, hM0, hM1, T, hT, Ω, hΩ, u, hu, y₀, hy₀, s₀, hs₀, hlt⟩ :=
        hno (2 * (2 * ((k : ℝ) + 1))) (by positivity)
      rw [← doublingM_ofCoords] at hlt
      exact ⟨M, T, Ω, u, y₀, s₀, hM0, hM1, hT, hΩ, hu, hy₀, hs₀, hlt⟩
    choose M_k T_k Ω_k u_k y₀_k s₀_k hM0_k hM1_k hT_k hΩ_k hu_k hy₀_k hs₀_k hbig_k using hfail
    let R_k : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    have h_resc : ∀ k : ℕ, ∃ v : E → ℝ → ℝ,
        IsClassicalC21On (Metric.ball 0 (R_k k)) (Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2)) v ∧
        (∀ y ∈ Metric.ball 0 (R_k k), ∀ s ∈ Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2),
          0 ≤ v y s ∧ v y s ≤ (2 : ℝ) ^ (2 / (p - 1)) ∧
          ‖gradient (fun z ↦ v z s) y‖ ≤ (2 : ℝ) ^ ((p + 1) / (p - 1)) ∧
          deriv (v y) s - Δ (fun z ↦ v z s) y =
            v y s ^ p + M_k k * ‖gradient (fun z ↦ v z s) y‖ ^ (2 * p / (p + 1))) ∧
        v 0 0 ^ ((p - 1) / 2) + ‖gradient (fun z ↦ v z 0) 0‖ ^ ((p - 1) / (p + 1)) = 1 := by
      intro k
      have hsol := isClassicalSemilinearGradientSolOn_iff.mp (hu_k k)
      obtain ⟨x₀, t₀, lam, v, hv_eq, -, -, hlam, -, hmap, hc21, hprop, h00⟩ :=
        blowup_rescale_of_doubling hp le_rfl (by positivity : 0 < 2 * ((k : ℝ) + 1))
          (hΩ_k k) hsol.1 hsol.2.1 (hy₀_k k) (hs₀_k k) (by simpa only [zero_add] using hbig_k k)
      have hR_eq : (2 * ((k : ℝ) + 1)) / 2 = R_k k := by dsimp [R_k]; ring
      rw [hR_eq] at hc21 hprop hmap
      refine ⟨v, hc21, fun y hy s hs ↦ ?_, h00⟩
      obtain ⟨hv_nn, hv_bd, hg_bd, hpde_sc⟩ := hprop y hy s hs
      have hxy := hmap y hy s hs
      have hpde_u := hsol.2.2 _ hxy.1 _ hxy.2
      have h_rhs : lam ^ (2 * p / (p - 1)) *
            (u_k k (x₀ + lam • y) (t₀ + lam ^ 2 * s) ^ p +
              M_k k * ‖gradient (fun z ↦ u_k k z (t₀ + lam ^ 2 * s)) (x₀ + lam • y)‖ ^
                (2 * p / (p + 1))) =
          v y s ^ p + M_k k * ‖gradient (fun z ↦ v z s) y‖ ^ (2 * p / (p + 1)) := by
        obtain ⟨_, hgrad_sc, _⟩ := rescale_deriv_sub_laplacian hp (hΩ_k k) Metric.isOpen_ball
          isOpen_Ioo isOpen_Ioo hsol.1 x₀ t₀ hlam
          (fun z hz ↦ (hmap z hz 0 ⟨neg_lt_zero.mpr (by positivity), by positivity⟩).1)
          (fun τ hτ ↦ (hmap 0 (Metric.mem_ball_self (by positivity)) τ hτ).2)
        have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
        have hp1p : p + 1 ≠ 0 := by linarith
        have hu_nn' := hsol.2.1 _ hxy.1 _ hxy.2
        have hv_p : v y s ^ p = lam ^ (2 * p / (p - 1)) *
            u_k k (x₀ + lam • y) (t₀ + lam ^ 2 * s) ^ p := by
          rw [hv_eq]
          dsimp only
          rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) hu_nn', ← Real.rpow_mul hlam.le]
          congr 2; ring
        have hg_q : ‖gradient (fun z ↦ v z s) y‖ ^ (2 * p / (p + 1)) =
            lam ^ (2 * p / (p - 1)) *
              ‖gradient (fun z ↦ u_k k z (t₀ + lam ^ 2 * s)) (x₀ + lam • y)‖ ^
                (2 * p / (p + 1)) := by
          rw [hv_eq, hgrad_sc y hy s hs, norm_smul,
            Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _),
            Real.mul_rpow (Real.rpow_nonneg hlam.le _) (norm_nonneg _), ← Real.rpow_mul hlam.le]
          congr 2; field_simp [hp1, hp1p]
        rw [hv_p, hg_q]; ring
      exact ⟨hv_nn, hv_bd, hg_bd, hpde_sc.trans (by rw [hpde_u, h_rhs])⟩
    choose v_k hv_c21 hv_prop hv_00 using h_resc
    let B₀ : ℝ := (2 : ℝ) ^ (2 / (p - 1))
    let B₁ : ℝ := (2 : ℝ) ^ ((p + 1) / (p - 1))
    let q : ℝ := 2 * p / (p + 1)
    let B_F : ℝ := B₀ ^ p + ε₀ * B₁ ^ q
    have hq_gt1 : 1 < q := by
      simpa only [q, ← criticalGradExponent_def] using criticalGradExponent_gt_one hp
    have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
    have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
    have hB_F : 0 ≤ B_F := by dsimp [B_F]; positivity
    have hdom : ∀ R : ℝ, ∃ K₀ : ℕ, ∀ k ≥ K₀, R < R_k k ∧
        IsClassicalC21On (Metric.ball 0 (R_k k)) (Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2)) (v_k k) :=
      fun R ↦ ⟨Nat.ceil (max R 0), fun k hk ↦ by
        have h1 : R < (k : ℝ) + 1 := by
          have hle : max R 0 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
          linarith [le_max_left R 0]
        exact ⟨h1, hv_c21 k⟩⟩
    have hbds : ∀ k, ∀ x ∈ Metric.ball 0 (R_k k),
        ∀ t ∈ Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2),
          |v_k k x t| ≤ B₀ ∧ ‖gradient (fun y ↦ v_k k y t) x‖ ≤ B₁ ∧
            |deriv (v_k k x) t - Δ (fun y ↦ v_k k y t) x| ≤ B_F := fun k x hx t ht ↦ by
      obtain ⟨hv_nn, hv_le, hg_le, hpde⟩ := hv_prop k x hx t ht
      refine ⟨by rwa [abs_of_nonneg hv_nn], hg_le, ?_⟩
      rw [hpde]
      have hvp : 0 ≤ v_k k x t ^ p := Real.rpow_nonneg hv_nn p
      have hgp : 0 ≤ M_k k * ‖gradient (fun y ↦ v_k k y t) x‖ ^ q :=
        mul_nonneg (hM0_k k).le (Real.rpow_nonneg (norm_nonneg _) _)
      rw [abs_of_nonneg (add_nonneg hvp hgp)]
      have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
      have hq0 : 0 ≤ q := (zero_lt_one.trans hq_gt1).le
      exact add_le_add (Real.rpow_le_rpow hv_nn hv_le hp0)
        (mul_le_mul (hM1_k k).le (Real.rpow_le_rpow (norm_nonneg _) hg_le hq0)
          (Real.rpow_nonneg (norm_nonneg _) _) hε₀.le)
    obtain ⟨φ₀, v, hφ₀_mono, hv_abs, hv_g_bd, hv_cont, hv_cd1, hg_hol, htend_v₀, htend_g₀⟩ :=
      exists_blowup_limit_subseq hB₀ hB₁ hB_F hdom hbds
    obtain ⟨M_lim, hM_mem, ψ, hψ_mono, hM_tend⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := ε₀)).isSeqCompact
        (fun n ↦ ⟨(hM0_k (φ₀ n)).le, (hM1_k (φ₀ n)).le⟩)
    let φ : ℕ → ℕ := φ₀ ∘ ψ
    have hφ_mono : StrictMono φ := hφ₀_mono.comp hψ_mono
    have hφ_tend : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
    have htend_v : ∀ K : Set (E × ℝ), IsCompact K →
        TendstoUniformlyOn (fun n z ↦ v_k (φ n) z.1 z.2) (Function.uncurry v) atTop K :=
      fun K hK ↦ (htend_v₀ K hK).seq_tendstoUniformlyOn ψ hψ_mono.tendsto_atTop
    have htend_g : ∀ K : Set (E × ℝ), IsCompact K →
        TendstoUniformlyOn (fun n z ↦ gradient (fun y ↦ v_k (φ n) y z.2) z.1)
          (fun z ↦ gradient (fun y ↦ v y z.2) z.1) atTop K :=
      fun K hK ↦ (htend_g₀ K hK).seq_tendstoUniformlyOn ψ hψ_mono.tendsto_atTop
    obtain ⟨hv_nn, hg_cont⟩ := limit_nonneg_and_grad_cont hφ_tend hdom
      (fun k x hx t ht ↦ (hv_prop k x hx t ht).1) htend_v htend_g
    have hv_bd : ∀ x t, v x t ≤ B₀ := fun x t ↦ (abs_le.mp (hv_abs x t)).2
    let F_lim : E → ℝ → ℝ :=
      fun x t ↦ v x t ^ p + M_lim * ‖gradient (fun y ↦ v y t) x‖ ^ q
    have hF_cont : Continuous (Function.uncurry F_lim) :=
      (hv_cont.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hp).le).add
        (continuous_const.mul (hg_cont.norm.rpow_const
          fun _ ↦ Or.inr (zero_lt_one.trans hq_gt1).le))
    have hF_hol := by
      simpa only [one_mul] using spatial_holder_of_limit hp hB₀ hB₁ M_lim 1 hM_mem.1 zero_le_one
        hv_nn hv_bd hv_g_bd hv_cd1 hg_hol
    have htend_F : ∀ K : Set (E × ℝ), IsCompact K →
        TendstoUniformlyOn (fun n z ↦ deriv (v_k (φ n) z.1) z.2 -
            Δ (fun y ↦ v_k (φ n) y z.2) z.1)
          (Function.uncurry F_lim) atTop K := fun K hK ↦ by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N_dom, hK_mem⟩ := limit_compact_mem_cyl hφ_tend hdom K hK
      have hM_lim_nn : 0 ≤ M_lim := hM_mem.1
      have hq_nn : 0 ≤ q := (zero_lt_one.trans hq_gt1).le
      have hC_p : 0 < p * B₀ ^ (p - 1) + 1 := by positivity
      have hC_q : 0 < (M_lim + 1) * (q * B₁ ^ (q - 1)) + 1 := by positivity
      have hC_B : 0 < B₁ ^ q + 1 := by positivity
      let δ_v : ℝ := ε / (3 * (p * B₀ ^ (p - 1) + 1))
      let δ_g : ℝ := ε / (3 * ((M_lim + 1) * (q * B₁ ^ (q - 1)) + 1))
      let δ_M : ℝ := ε / (3 * (B₁ ^ q + 1))
      have htv := Metric.tendstoUniformlyOn_iff.mp (htend_v K hK) δ_v (by positivity)
      have htg := Metric.tendstoUniformlyOn_iff.mp (htend_g K hK) δ_g (by positivity)
      have htM := eventually_atTop.mpr (Metric.tendsto_atTop.mp hM_tend δ_M (by positivity))
      filter_upwards [eventually_ge_atTop N_dom, htv, htg, htM] with n hn hnv hng hnM z hz
      obtain ⟨hzx, hzt⟩ := hK_mem n hn z hz
      obtain ⟨hvn_nn, hvn_bd, hgn_bd, hpde⟩ := hv_prop (φ n) z.1 hzx z.2 hzt
      rw [hpde]
      have h1 : |v z.1 z.2 ^ p - v_k (φ n) z.1 z.2 ^ p| < ε / 3 := by
        have hvp := abs_rpow_sub_rpow_le hp.le (hv_nn z.1 z.2) hvn_nn (hv_bd z.1 z.2) hvn_bd
        have hnv_le : |v z.1 z.2 - v_k (φ n) z.1 z.2| < δ_v := by
          simpa [Real.dist_eq, Function.uncurry] using hnv z hz
        calc |v z.1 z.2 ^ p - v_k (φ n) z.1 z.2 ^ p|
            ≤ p * B₀ ^ (p - 1) * |v z.1 z.2 - v_k (φ n) z.1 z.2| := hvp
          _ < (p * B₀ ^ (p - 1) + 1) * δ_v := by
              nlinarith [abs_nonneg (v z.1 z.2 - v_k (φ n) z.1 z.2),
                mul_nonneg (zero_lt_one.trans hp).le (Real.rpow_nonneg hB₀ (p - 1))]
          _ = ε / 3 := by dsimp [δ_v]; field_simp [hC_p.ne']
      have h2 : |M_lim * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q -
            M_lim * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q| < ε / 3 := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hM_mem.1]
        have hgp := abs_rpow_sub_rpow_le hq_gt1.le (norm_nonneg _) (norm_nonneg _)
          (hv_g_bd z.1 z.2) hgn_bd
        have hng_le : |‖gradient (fun y ↦ v y z.2) z.1‖ -
              ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖| < δ_g :=
          (abs_norm_sub_norm_le _ _).trans_lt (by simpa [dist_eq_norm] using hng z hz)
        calc M_lim * |‖gradient (fun y ↦ v y z.2) z.1‖ ^ q -
              ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q|
            ≤ M_lim * (q * B₁ ^ (q - 1) *
                |‖gradient (fun y ↦ v y z.2) z.1‖ -
                  ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖|) := by gcongr
          _ < ((M_lim + 1) * (q * B₁ ^ (q - 1)) + 1) * δ_g := by
              nlinarith [abs_nonneg (‖gradient (fun y ↦ v y z.2) z.1‖ -
                ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖),
                mul_nonneg (zero_lt_one.trans hq_gt1).le
                  (Real.rpow_nonneg hB₁ (q - 1))]
          _ = ε / 3 := by dsimp [δ_g]; field_simp [hC_q.ne']
      have h3 : |M_lim * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q -
            M_k (φ n) * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q| < ε / 3 := by
        rw [← sub_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hm_lt : |M_lim - M_k (φ n)| < δ_M := by
          rw [Real.dist_eq, abs_sub_comm] at hnM; exact hnM
        have hgq_bd : ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q ≤ B₁ ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) hgn_bd (zero_lt_one.trans hq_gt1).le
        calc |M_lim - M_k (φ n)| * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q
            ≤ |M_lim - M_k (φ n)| * B₁ ^ q := by gcongr
          _ < δ_M * (B₁ ^ q + 1) := by
              nlinarith [abs_nonneg (M_lim - M_k (φ n)), Real.rpow_nonneg hB₁ q]
          _ = ε / 3 := by dsimp [δ_M]; field_simp [hC_B.ne']
      rw [Real.dist_eq]
      change |(v z.1 z.2 ^ p + M_lim * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q) -
          (v_k (φ n) z.1 z.2 ^ p + M_k (φ n) * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q)| < ε
      have hsplit : (v z.1 z.2 ^ p + M_lim * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q) -
            (v_k (φ n) z.1 z.2 ^ p + M_k (φ n) * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q) =
          (v z.1 z.2 ^ p - v_k (φ n) z.1 z.2 ^ p) +
            ((M_lim * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q -
                M_lim * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q) +
              (M_lim * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q -
                M_k (φ n) * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q)) := by ring
      rw [hsplit]
      calc |(_ : ℝ) + ((_ : ℝ) + (_ : ℝ))|
          ≤ |v z.1 z.2 ^ p - v_k (φ n) z.1 z.2 ^ p| +
              (|M_lim * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q -
                  M_lim * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q| +
                |M_lim * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q -
                  M_k (φ n) * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
        _ = ε := by ring
    obtain ⟨hv_c21, hv_pde⟩ := isClassicalC21On_of_duhamel_limit hφ_tend hdom hv_cont hg_cont
      hF_cont hF_hol htend_v htend_g htend_F
    have hv_sol : IsClassicalSemilinearGradientSolOn p q M_lim Set.univ Set.univ v :=
      isClassicalSemilinearGradientSolOn_iff.mpr
        ⟨hv_c21, fun x _ t _ ↦ hv_nn x t, fun x _ t _ ↦ hv_pde x t⟩
    have hv_zero : ∀ x t, v x t = 0 := by
      rcases hM_mem.1.eq_or_lt with h0 | hpos
      · rw [← h0] at hv_sol
        exact them_int_q_zero hN hp hpB hv_sol
      · exact h_int_eq hpos (lt_of_le_of_lt hM_mem.2 (half_lt_self hε_int)) hv_sol
    exact limit_zero_contradicts_norm_one hp hv_zero hv_00 htend_v htend_g
  obtain ⟨C₀, hC₀, hM_est⟩ := hM_bound
  refine ⟨ε₀, hε₀, 2 * C₀ ^ (2 / (p - 1)), by positivity,
    fun {M} hM0 hMε₀ {T} hT {Ω} hΩ {u} hu x hx t ht ↦ ?_⟩
  have hsol := isClassicalSemilinearGradientSolOn_iff.mp hu
  have hst := M_bound_implies_u_plus_grad hp hC₀.le le_rfl Metric.infDist_nonneg
    (hsol.2.1 x hx t ht) (by simpa only [zero_add] using hM_est hM0 hMε₀ hT hΩ hu x hx t ht)
  rw [zero_add, ← Real.rpow_mul Metric.infDist_nonneg, neg_one_mul] at hst
  exact hst

/-- Theorem `unifor-esti` (`\eqref{uni-2}`, `main.tex:364-369`): universal a priori estimate
for nonnegative classical solutions of `\eqref{eq1}` on `Ω × (0, T)` with `1 < p < p_B`,
`q = 2p / (p + 1)`, and `0 < M < ε₀`. -/
theorem them_unifor_esti {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) (hpB : BidautVeronLt N p) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {M : ℝ}, 0 < M → M < ε₀ → ∀ {T : ℝ}, 0 < T →
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
        ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
          IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M Ω (Set.Ioo 0 T) u →
          ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
            u x t + ‖gradient (fun y ↦ u y t) x‖ ^ ((2 : ℝ) / (p + 1)) ≤
              C * (t ^ (-(1 / (p - 1))) + (T - t) ^ (-(1 / (p - 1))) +
                Metric.infDist x (frontier Ω) ^ (-(2 / (p - 1)))) := by
  obtain ⟨ε₀, hε₀, C, hC, hpar⟩ := them_unifor_esti_parabolic hN hp hpB
  refine ⟨ε₀, hε₀, C, hC, fun {M} hM0 hMε₀ {T} hT {Ω} hΩ {u} hu x hx t ht ↦ ?_⟩
  exact (hpar hM0 hMε₀ hT hΩ hu x hx t ht).trans
    (mul_le_mul_of_nonneg_left (parabolic_infDist_rpow_le hp hΩ hx ht) hC.le)

end UniversalCriticalEstimates

end Papers.arxiv_2408_02893
