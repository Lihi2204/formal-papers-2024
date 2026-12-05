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
# Universal Estimates for General Nonlinearities `\eqref{f-g}` in `arxiv-2408.02893`

This module proves Theorem `them:f-g` (`\eqref{uni-4}`, `\eqref{uni}`, `main.tex:377-387,
398-400`) from Section 4 of Liang--Zhang (`arXiv:2408.02893v1`), via Poláčik--Quittner--Souplet
doubling (`ParabolicDoubling.lean`), Duhamel compactness (`ParabolicBlowupLimit.lean`),
asymptotic scaling reduction to `w = l^{1/(p-1)} v`, and the critical Liouville theorems
(`IntegralLiouville.lean`, `IntegralLiouvilleZero.lean`).

## Main declarations

* `Papers.arxiv_2408_02893.them_f_g_parabolic`: sharp parabolic-distance estimate `\eqref{uni-4}`
  for `\eqref{f-g}`.
* `Papers.arxiv_2408_02893.them_f_g`: Theorem `them:f-g` (`\eqref{uni}`, `main.tex:377-387`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff Gradient

namespace Papers.arxiv_2408_02893

section UniversalGeneralEstimates

/-- Sharp parabolic-distance universal estimate `\eqref{uni-4}` (`main.tex:398-400`) for
`\eqref{f-g}`: when `0 < N`, `1 < p < p_B`, and `f : [0, ∞) → ℝ` is continuous with
`lim_{s → ∞} s^{-p} f(s) = l > 0`, there exist `ε₁(N, p, l) > 0` and `C(N, p, f) > 0`
such that for all `M ∈ (0, ε₁)`, `T > 0`, open `Ω ⊆ ℝ^N`, and nonnegative classical solutions
`u` of `\eqref{f-g}`, `u + |∇ u|^{2/(p+1)} ≤ C (1 + d_P((x, t), ∂D)^{-2/(p-1)})`. -/
theorem them_f_g_parabolic {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) (hpB : BidautVeronLt N p)
    {l : ℝ} (hl : 0 < l) :
    ∃ ε₁ > 0, ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ici 0) →
      Tendsto (fun s : ℝ ↦ s ^ (-p) * f s) atTop (𝓝 l) →
      ∃ C > 0, ∀ {M : ℝ}, 0 < M → M < ε₁ → ∀ {T : ℝ}, 0 < T →
        ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
          ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
            IsClassicalGeneralGradientSolOn p M f Ω (Set.Ioo 0 T) u →
            ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
              u x t + ‖gradient (fun y ↦ u y t) x‖ ^ ((2 : ℝ) / (p + 1)) ≤
                C * (1 + Metric.infDist (TauCeti.ParabolicSpaceTime.ofCoords x t)
                  (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹'
                    (Ω ×ˢ Set.Ioo 0 T))) ^ (-(2 / (p - 1)))) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨ε_int, hε_int, h_int_eq⟩ := them_int_q_eq hN hp hpB
  let ε₁ : ℝ := l ^ (1 / (p + 1)) * (ε_int / 2)
  have hε₁ : 0 < ε₁ := mul_pos (Real.rpow_pos_of_pos hl _) (half_pos hε_int)
  refine ⟨ε₁, hε₁, fun {f} hf_cont hf_lim ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1p : 0 < p + 1 := by linarith
  have h_growth : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ s : ℝ, 0 ≤ s → |f s| ≤ M₀ + (l + 1) * s ^ p := by
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (hf_lim (Metric.ball_mem_nhds l zero_lt_one))
    let S₁ : ℝ := max S₀ 1
    obtain ⟨M_S, hMS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S₁)).exists_bound_of_continuousOn
      (hf_cont.mono (fun _ h ↦ h.1))
    refine ⟨max M_S 0, le_max_right _ _, fun s hs ↦ ?_⟩
    by_cases hs1 : s ≤ S₁
    · have h1 := hMS s ⟨hs, hs1⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (by
        linarith [le_max_left M_S 0, mul_nonneg (by linarith : 0 ≤ l + 1) (Real.rpow_nonneg hs p)])
    · have hs_gt : S₀ ≤ s := (le_max_left S₀ 1).trans (le_of_not_ge hs1)
      have hs_pos : 0 < s :=
        lt_trans (lt_of_lt_of_le one_pos (le_max_right S₀ 1)) (lt_of_not_ge hs1)
      have hdist : |s ^ (-p) * f s - l| < 1 := by simpa [Real.dist_eq] using hS₀ s hs_gt
      have hfs_bd : |s ^ (-p) * f s| ≤ l + 1 := by
        have := abs_sub_abs_le_abs_sub (s ^ (-p) * f s) l
        rw [abs_of_pos hl] at this; linarith
      have heq : |f s| = s ^ p * |s ^ (-p) * f s| := by
        rw [← abs_of_pos (Real.rpow_pos_of_pos hs_pos p), ← abs_mul, ← mul_assoc,
          ← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [heq]
      have h1 : s ^ p * |s ^ (-p) * f s| ≤ (l + 1) * s ^ p := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfs_bd (Real.rpow_nonneg hs p)
      linarith [le_max_right M_S 0]
  obtain ⟨M₀, hM₀_nn, hM₀_bd⟩ := h_growth
  have hM_bound : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {M : ℝ}, 0 < M → M < ε₁ → ∀ {T : ℝ}, 0 < T →
      ∀ {Ω : Set E}, IsOpen Ω → ∀ {u : E → ℝ → ℝ},
        IsClassicalGeneralGradientSolOn p M f Ω (Set.Ioo 0 T) u →
        ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
          u x t ^ ((p - 1) / 2) + ‖gradient (fun y ↦ u y t) x‖ ^ ((p - 1) / (p + 1)) ≤
            C₀ * (1 + Metric.infDist (TauCeti.ParabolicSpaceTime.ofCoords x t)
              (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹'
                (Ω ×ˢ Set.Ioo 0 T))) ^ (-1 : ℝ)) := by
    by_contra hno
    push Not at hno
    have hfail : ∀ k : ℕ, ∃ (M T : ℝ) (Ω : Set E) (u : E → ℝ → ℝ) (y₀ : E) (s₀ : ℝ),
        0 < M ∧ M < ε₁ ∧ 0 < T ∧ IsOpen Ω ∧
        IsClassicalGeneralGradientSolOn p M f Ω (Set.Ioo 0 T) u ∧
        y₀ ∈ Ω ∧ s₀ ∈ Set.Ioo 0 T ∧
        2 * (2 * ((k : ℝ) + 1)) * (1 + Metric.infDist
          (TauCeti.ParabolicSpaceTime.ofCoords y₀ s₀)
          (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹'
            (Ω ×ˢ Set.Ioo 0 T))) ^ (-1 : ℝ)) <
          doublingM p u (TauCeti.ParabolicSpaceTime.ofCoords y₀ s₀) := by
      intro k
      obtain ⟨M, hM0, hM1, T, hT, Ω, hΩ, u, hu, y₀, hy₀, s₀, hs₀, hlt⟩ :=
        hno (2 * (2 * ((k : ℝ) + 1))) (by positivity)
      rw [← doublingM_ofCoords] at hlt
      exact ⟨M, T, Ω, u, y₀, s₀, hM0, hM1, hT, hΩ, hu, hy₀, hs₀, hlt⟩
    choose M_k T_k Ω_k u_k y₀_k s₀_k hM0_k hM1_k hT_k hΩ_k hu_k hy₀_k hs₀_k hbig_k using hfail
    let R_k : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    have h_resc : ∀ k : ℕ, ∃ (lam : ℝ) (v : E → ℝ → ℝ),
        0 < lam ∧ lam < (2 * (2 * ((k : ℝ) + 1)))⁻¹ ∧
        IsClassicalC21On (Metric.ball 0 (R_k k)) (Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2)) v ∧
        (∀ y ∈ Metric.ball 0 (R_k k), ∀ s ∈ Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2),
          0 ≤ v y s ∧ v y s ≤ (2 : ℝ) ^ (2 / (p - 1)) ∧
          ‖gradient (fun z ↦ v z s) y‖ ≤ (2 : ℝ) ^ ((p + 1) / (p - 1)) ∧
          deriv (v y) s - Δ (fun z ↦ v z s) y =
            lam ^ (2 * p / (p - 1)) * f (lam ^ (-(2 / (p - 1))) * v y s) +
              M_k k * ‖gradient (fun z ↦ v z s) y‖ ^ (2 * p / (p + 1))) ∧
        v 0 0 ^ ((p - 1) / 2) + ‖gradient (fun z ↦ v z 0) 0‖ ^ ((p - 1) / (p + 1)) = 1 := by
      intro k
      have hsol := isClassicalGeneralGradientSolOn_iff.mp (hu_k k)
      obtain ⟨x₀, t₀, lam, v, hv_eq, -, -, hlam, hlam_bd, hmap, hc21, hprop, h00⟩ :=
        blowup_rescale_of_doubling hp zero_le_one (by positivity : 0 < 2 * ((k : ℝ) + 1))
          (hΩ_k k) hsol.1 hsol.2.1 (hy₀_k k) (hs₀_k k) (hbig_k k)
      have hR_eq : (2 * ((k : ℝ) + 1)) / 2 = R_k k := by dsimp [R_k]; ring
      rw [hR_eq] at hc21 hprop hmap
      have hlam_lt : lam < (2 * (2 * ((k : ℝ) + 1)))⁻¹ := by
        rw [← one_div, lt_div_iff₀ (by positivity)]
        linarith [hlam_bd]
      refine ⟨lam, v, hlam, hlam_lt, hc21, fun y hy s hs ↦ ?_, h00⟩
      obtain ⟨hv_nn, hv_bd, hg_bd, hpde_sc⟩ := hprop y hy s hs
      have hxy := hmap y hy s hs
      have hpde_u := hsol.2.2 _ hxy.1 _ hxy.2
      obtain ⟨_, hgrad_sc, _⟩ := rescale_deriv_sub_laplacian hp (hΩ_k k) Metric.isOpen_ball
        isOpen_Ioo isOpen_Ioo hsol.1 x₀ t₀ hlam
        (fun z hz ↦ (hmap z hz 0 ⟨neg_lt_zero.mpr (by positivity), by positivity⟩).1)
        (fun τ hτ ↦ (hmap 0 (Metric.mem_ball_self (by positivity)) τ hτ).2)
      have h_u_eq : u_k k (x₀ + lam • y) (t₀ + lam ^ 2 * s) =
          lam ^ (-(2 / (p - 1))) * v y s := by
        rw [hv_eq]
        dsimp only
        rw [← mul_assoc, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul]
      have hg_q : ‖gradient (fun z ↦ v z s) y‖ ^ (2 * p / (p + 1)) =
          lam ^ (2 * p / (p - 1)) *
            ‖gradient (fun z ↦ u_k k z (t₀ + lam ^ 2 * s)) (x₀ + lam • y)‖ ^
              (2 * p / (p + 1)) := by
        rw [hv_eq, hgrad_sc y hy s hs, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _),
          Real.mul_rpow (Real.rpow_nonneg hlam.le _) (norm_nonneg _), ← Real.rpow_mul hlam.le]
        congr 2; field_simp [hp1.ne', hp1p.ne']
      refine ⟨hv_nn, hv_bd, hg_bd, hpde_sc.trans ?_⟩
      rw [hpde_u, h_u_eq, mul_add, ← mul_assoc, mul_comm (lam ^ (2 * p / (p - 1))) (M_k k),
        mul_assoc, ← hg_q]
    choose lam_k v_k hlam_pos hlam_lt hv_c21 hv_prop hv_00 using h_resc
    let B₀ : ℝ := (2 : ℝ) ^ (2 / (p - 1))
    let B₁ : ℝ := (2 : ℝ) ^ ((p + 1) / (p - 1))
    let q : ℝ := 2 * p / (p + 1)
    let B_F : ℝ := M₀ + (l + 1) * B₀ ^ p + ε₁ * B₁ ^ q
    have hq_gt1 : 1 < q := by
      simpa only [q, ← criticalGradExponent_def] using criticalGradExponent_gt_one hp
    have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
    have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
    have hB_F : 0 ≤ B_F := by dsimp [B_F]; positivity
    have hlam_le1 : ∀ k, lam_k k ≤ 1 := fun k ↦ by
      have h1 : (2 * (2 * ((k : ℝ) + 1)))⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]; linarith
      exact (hlam_lt k).le.trans h1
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
      have hlam_p : lam_k k ^ (2 * p / (p - 1)) ≤ 1 :=
        Real.rpow_le_one (hlam_pos k).le (hlam_le1 k) (by positivity)
      have hf_bd : |lam_k k ^ (2 * p / (p - 1)) * f (lam_k k ^ (-(2 / (p - 1))) * v_k k x t)| ≤
          M₀ + (l + 1) * B₀ ^ p := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hlam_pos k) _)]
        have harg_nn : 0 ≤ lam_k k ^ (-(2 / (p - 1))) * v_k k x t :=
          mul_nonneg (Real.rpow_nonneg (hlam_pos k).le _) hv_nn
        have hf_s := hM₀_bd _ harg_nn
        have hr_pow : (lam_k k ^ (-(2 / (p - 1))) * v_k k x t) ^ p =
            lam_k k ^ (-(2 * p / (p - 1))) * v_k k x t ^ p := by
          rw [Real.mul_rpow (Real.rpow_nonneg (hlam_pos k).le _) hv_nn,
            ← Real.rpow_mul (hlam_pos k).le]
          congr 2; ring
        rw [hr_pow] at hf_s
        calc lam_k k ^ (2 * p / (p - 1)) * |f (lam_k k ^ (-(2 / (p - 1))) * v_k k x t)|
            ≤ lam_k k ^ (2 * p / (p - 1)) *
                (M₀ + (l + 1) * (lam_k k ^ (-(2 * p / (p - 1))) * v_k k x t ^ p)) :=
              mul_le_mul_of_nonneg_left hf_s (Real.rpow_nonneg (hlam_pos k).le _)
          _ = lam_k k ^ (2 * p / (p - 1)) * M₀ +
                (l + 1) * (lam_k k ^ (2 * p / (p - 1)) * lam_k k ^ (-(2 * p / (p - 1)))) *
                  v_k k x t ^ p := by ring
          _ = lam_k k ^ (2 * p / (p - 1)) * M₀ + (l + 1) * v_k k x t ^ p := by
              rw [← Real.rpow_add (hlam_pos k), add_neg_cancel, Real.rpow_zero, mul_one]
          _ ≤ 1 * M₀ + (l + 1) * B₀ ^ p :=
              add_le_add (mul_le_mul_of_nonneg_right hlam_p hM₀_nn)
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv_nn hv_le hp0.le) (by linarith))
          _ = M₀ + (l + 1) * B₀ ^ p := by ring
      have hq0 : 0 ≤ q := (zero_lt_one.trans hq_gt1).le
      have hg_bd : |M_k k * ‖gradient (fun y ↦ v_k k y t) x‖ ^ q| ≤ ε₁ * B₁ ^ q := by
        rw [abs_mul, abs_of_pos (hM0_k k),
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_mul (hM1_k k).le (Real.rpow_le_rpow (norm_nonneg _) hg_le hq0)
          (Real.rpow_nonneg (norm_nonneg _) _) hε₁.le
      exact (abs_add_le _ _).trans (add_le_add hf_bd hg_bd)
    obtain ⟨φ₀, v, hφ₀_mono, hv_abs, hv_g_bd, hv_cont, hv_cd1, hg_hol, htend_v₀, htend_g₀⟩ :=
      exists_blowup_limit_subseq hB₀ hB₁ hB_F hdom hbds
    obtain ⟨M_lim, hM_mem, ψ, hψ_mono, hM_tend⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := ε₁)).isSeqCompact
        (fun n ↦ ⟨(hM0_k (φ₀ n)).le, (hM1_k (φ₀ n)).le⟩)
    let φ : ℕ → ℕ := φ₀ ∘ ψ
    have hφ_mono : StrictMono φ := hφ₀_mono.comp hψ_mono
    have hφ_tend : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
    have hlam_tend : Tendsto (fun n ↦ lam_k (φ n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 * (2 * ((n : ℝ) + 1)))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
            zero_lt_two).const_mul_atTop zero_lt_two)
      refine squeeze_zero (fun n ↦ (hlam_pos (φ n)).le) (fun n ↦ ?_) h1
      have hle : (2 * (2 * ((φ n : ℝ) + 1)))⁻¹ ≤ (2 * (2 * ((n : ℝ) + 1)))⁻¹ := by
        have hnat : (n : ℝ) ≤ φ n := by exact_mod_cast hφ_mono.id_le n
        exact inv_anti₀ (by positivity) (by linarith)
      exact (hlam_lt (φ n)).le.trans hle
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
      fun x t ↦ l * v x t ^ p + M_lim * ‖gradient (fun y ↦ v y t) x‖ ^ q
    have hF_cont : Continuous (Function.uncurry F_lim) :=
      (continuous_const.mul (hv_cont.rpow_const fun _ ↦ Or.inr hp0.le)).add
        (continuous_const.mul (hg_cont.norm.rpow_const
          fun _ ↦ Or.inr (zero_lt_one.trans hq_gt1).le))
    have hF_hol := spatial_holder_of_limit hp hB₀ hB₁ M_lim l hM_mem.1 hl.le
      hv_nn hv_bd hv_g_bd hv_cd1 hg_hol
    have htend_F : ∀ K : Set (E × ℝ), IsCompact K →
        TendstoUniformlyOn (fun n z ↦ deriv (v_k (φ n) z.1) z.2 -
            Δ (fun y ↦ v_k (φ n) y z.2) z.1)
          (Function.uncurry F_lim) atTop K := fun K hK ↦ by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N_dom, hK_mem⟩ := limit_compact_mem_cyl hφ_tend hdom K hK
      have hB_p : 0 < B₀ ^ p + 1 := by positivity
      obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
        (hf_lim (Metric.ball_mem_nhds l (by positivity : 0 < ε / (8 * (B₀ ^ p + 1)))))
      let S : ℝ := max S₀ 1
      obtain ⟨M_S, hMS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S)).exists_bound_of_continuousOn
        (hf_cont.mono fun _ h ↦ h.1)
      let M_S' : ℝ := max M_S 0
      have hMS' : 0 ≤ M_S' := le_max_right _ _
      have hS_nn : 0 ≤ S := zero_le_one.trans (le_max_right S₀ 1)
      have hC_lam : 0 < M_S' + l * S ^ p + 1 := by positivity
      let δ_lam_pow : ℝ := ε / (8 * (M_S' + l * S ^ p + 1))
      have h_lam_p : Tendsto (fun n ↦ lam_k (φ n) ^ (2 * p / (p - 1))) atTop (𝓝 0) := by
        have h := hlam_tend.rpow_const (p := 2 * p / (p - 1)) (Or.inr (by positivity))
        rwa [Real.zero_rpow (by positivity)] at h
      have hM_lim_nn : 0 ≤ M_lim := hM_mem.1
      have hq_nn : 0 ≤ q := (zero_lt_one.trans hq_gt1).le
      have hC_v : 0 < l * (p * B₀ ^ (p - 1)) + 1 := by positivity
      have hC_q : 0 < (M_lim + 1) * (q * B₁ ^ (q - 1)) + 1 := by positivity
      have hC_B : 0 < B₁ ^ q + 1 := by positivity
      let δ_v : ℝ := ε / (4 * (l * (p * B₀ ^ (p - 1)) + 1))
      let δ_g : ℝ := ε / (4 * ((M_lim + 1) * (q * B₁ ^ (q - 1)) + 1))
      let δ_M : ℝ := ε / (4 * (B₁ ^ q + 1))
      have htv := Metric.tendstoUniformlyOn_iff.mp (htend_v K hK) δ_v (by positivity)
      have htg := Metric.tendstoUniformlyOn_iff.mp (htend_g K hK) δ_g (by positivity)
      have htM := eventually_atTop.mpr (Metric.tendsto_atTop.mp hM_tend δ_M (by positivity))
      have htlp := eventually_atTop.mpr
        ((Metric.tendsto_atTop.mp h_lam_p) δ_lam_pow (by positivity))
      filter_upwards [eventually_ge_atTop N_dom, htv, htg, htM, htlp]
        with n hn hnv hng hnM hnlp z hz
      obtain ⟨hzx, hzt⟩ := hK_mem n hn z hz
      obtain ⟨hvn_nn, hvn_bd, hgn_bd, hpde⟩ := hv_prop (φ n) z.1 hzx z.2 hzt
      rw [hpde]
      have hlam_p_lt : lam_k (φ n) ^ (2 * p / (p - 1)) < δ_lam_pow := by
        simpa [Real.dist_eq, abs_of_pos (Real.rpow_pos_of_pos (hlam_pos (φ n)) _)] using hnlp
      have h1_a : |l * v_k (φ n) z.1 z.2 ^ p -
            lam_k (φ n) ^ (2 * p / (p - 1)) *
              f (lam_k (φ n) ^ (-(2 / (p - 1))) * v_k (φ n) z.1 z.2)| <
          ε / 4 := by
        let r : ℝ := lam_k (φ n) ^ (-(2 / (p - 1))) * v_k (φ n) z.1 z.2
        have hr_nn : 0 ≤ r := mul_nonneg (Real.rpow_nonneg (hlam_pos (φ n)).le _) hvn_nn
        by_cases hrS : S ≤ r
        · have hr0 : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right S₀ 1)) hrS
          have hrS0 : S₀ ≤ r := (le_max_left S₀ 1).trans hrS
          have hdist_f : |r ^ (-p) * f r - l| < ε / (8 * (B₀ ^ p + 1)) := by
            simpa [Real.dist_eq] using hS₀ r hrS0
          have hv_eq_r : v_k (φ n) z.1 z.2 ^ p = lam_k (φ n) ^ (2 * p / (p - 1)) * r ^ p := by
            dsimp only [r]
            rw [Real.mul_rpow (Real.rpow_nonneg (hlam_pos (φ n)).le _) hvn_nn, ← mul_assoc,
              ← Real.rpow_mul (hlam_pos (φ n)).le, ← Real.rpow_add (hlam_pos (φ n)),
              show 2 * p / (p - 1) + -(2 / (p - 1)) * p = 0 by ring, Real.rpow_zero, one_mul]
          have hdiff_eq : l * v_k (φ n) z.1 z.2 ^ p -
                lam_k (φ n) ^ (2 * p / (p - 1)) * f r =
              v_k (φ n) z.1 z.2 ^ p * (l - r ^ (-p) * f r) := by
            have h1 : lam_k (φ n) ^ (2 * p / (p - 1)) * f r =
                v_k (φ n) z.1 z.2 ^ p * (r ^ (-p) * f r) := by
              rw [hv_eq_r, mul_assoc, ← mul_assoc (r ^ p), ← Real.rpow_add hr0,
                add_neg_cancel, Real.rpow_zero, one_mul]
            rw [h1]; ring
          rw [hdiff_eq, abs_mul, abs_of_nonneg (Real.rpow_nonneg hvn_nn p), abs_sub_comm]
          calc v_k (φ n) z.1 z.2 ^ p * |r ^ (-p) * f r - l|
              ≤ B₀ ^ p * |r ^ (-p) * f r - l| :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hvn_nn hvn_bd hp0.le) (abs_nonneg _)
            _ ≤ (B₀ ^ p + 1) * |r ^ (-p) * f r - l| :=
                mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ < (B₀ ^ p + 1) * (ε / (8 * (B₀ ^ p + 1))) :=
                mul_lt_mul_of_pos_left hdist_f hB_p
            _ = ε / 8 := by field_simp [hB_p.ne']
            _ < ε / 4 := by linarith
        · have hr_lt : r < S := lt_of_not_ge hrS
          have hf_r : |f r| ≤ M_S' := by
            have h1 := hMS r ⟨hr_nn, hr_lt.le⟩
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (le_max_left _ _)
          have hv_le_S : v_k (φ n) z.1 z.2 ^ p ≤ lam_k (φ n) ^ (2 * p / (p - 1)) * S ^ p := by
            have h1 : v_k (φ n) z.1 z.2 = lam_k (φ n) ^ (2 / (p - 1)) * r := by
              dsimp only [r]
              rw [← mul_assoc, ← Real.rpow_add (hlam_pos (φ n)), add_neg_cancel,
                Real.rpow_zero, one_mul]
            rw [h1, Real.mul_rpow (Real.rpow_nonneg (hlam_pos (φ n)).le _) hr_nn,
              ← Real.rpow_mul (hlam_pos (φ n)).le]
            have hexp : 2 / (p - 1) * p = 2 * p / (p - 1) := by ring
            rw [hexp]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hr_nn hr_lt.le hp0.le)
              (Real.rpow_nonneg (hlam_pos (φ n)).le _)
          have ht1 : |l * v_k (φ n) z.1 z.2 ^ p| ≤
              lam_k (φ n) ^ (2 * p / (p - 1)) * (l * S ^ p) := by
            rw [abs_of_nonneg (mul_nonneg hl.le (Real.rpow_nonneg hvn_nn p))]
            exact (mul_le_mul_of_nonneg_left hv_le_S hl.le).trans_eq (by ring)
          have ht2 : |lam_k (φ n) ^ (2 * p / (p - 1)) * f r| ≤
              lam_k (φ n) ^ (2 * p / (p - 1)) * M_S' := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hlam_pos (φ n)) _)]
            exact mul_le_mul_of_nonneg_left hf_r (Real.rpow_nonneg (hlam_pos (φ n)).le _)
          calc |l * v_k (φ n) z.1 z.2 ^ p - lam_k (φ n) ^ (2 * p / (p - 1)) * f r|
              ≤ |l * v_k (φ n) z.1 z.2 ^ p| + |lam_k (φ n) ^ (2 * p / (p - 1)) * f r| :=
                abs_sub _ _
            _ ≤ lam_k (φ n) ^ (2 * p / (p - 1)) * (M_S' + l * S ^ p) := by linarith
            _ ≤ lam_k (φ n) ^ (2 * p / (p - 1)) * (M_S' + l * S ^ p + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (hlam_pos (φ n)).le _)
            _ < δ_lam_pow * (M_S' + l * S ^ p + 1) :=
                mul_lt_mul_of_pos_right hlam_p_lt hC_lam
            _ = ε / 8 := by dsimp [δ_lam_pow]; field_simp [hC_lam.ne']
            _ < ε / 4 := by linarith
      have h1_b : |l * v z.1 z.2 ^ p - l * v_k (φ n) z.1 z.2 ^ p| < ε / 4 := by
        rw [← mul_sub, abs_mul, abs_of_pos hl]
        have hvp := abs_rpow_sub_rpow_le hp.le (hv_nn z.1 z.2) hvn_nn (hv_bd z.1 z.2) hvn_bd
        have hnv_le : |v z.1 z.2 - v_k (φ n) z.1 z.2| < δ_v := by
          simpa [Real.dist_eq, Function.uncurry] using hnv z hz
        calc l * |v z.1 z.2 ^ p - v_k (φ n) z.1 z.2 ^ p|
            ≤ l * (p * B₀ ^ (p - 1) * |v z.1 z.2 - v_k (φ n) z.1 z.2|) := by gcongr
          _ ≤ (l * (p * B₀ ^ (p - 1)) + 1) * |v z.1 z.2 - v_k (φ n) z.1 z.2| := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (l * (p * B₀ ^ (p - 1)) + 1) * δ_v :=
              mul_lt_mul_of_pos_left hnv_le hC_v
          _ = ε / 4 := by dsimp [δ_v]; field_simp [hC_v.ne']
      have h2 : |M_lim * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q -
            M_lim * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q| < ε / 4 := by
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
          _ ≤ ((M_lim + 1) * (q * B₁ ^ (q - 1)) + 1) *
                |‖gradient (fun y ↦ v y z.2) z.1‖ -
                  ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖| := by
              rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              linarith [mul_nonneg hq_nn (Real.rpow_nonneg hB₁ (q - 1))]
          _ < ((M_lim + 1) * (q * B₁ ^ (q - 1)) + 1) * δ_g :=
              mul_lt_mul_of_pos_left hng_le hC_q
          _ = ε / 4 := by dsimp [δ_g]; field_simp [hC_q.ne']
      have h3 : |M_lim * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q -
            M_k (φ n) * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q| < ε / 4 := by
        rw [← sub_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hm_lt : |M_lim - M_k (φ n)| < δ_M := by
          rw [Real.dist_eq, abs_sub_comm] at hnM; exact hnM
        have hgq_bd : ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q ≤ B₁ ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) hgn_bd (zero_lt_one.trans hq_gt1).le
        calc |M_lim - M_k (φ n)| * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q
            ≤ |M_lim - M_k (φ n)| * B₁ ^ q := by gcongr
          _ ≤ |M_lim - M_k (φ n)| * (B₁ ^ q + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < δ_M * (B₁ ^ q + 1) := mul_lt_mul_of_pos_right hm_lt hC_B
          _ = ε / 4 := by dsimp [δ_M]; field_simp [hC_B.ne']
      rw [Real.dist_eq]
      change |(l * v z.1 z.2 ^ p + M_lim * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q) -
          (lam_k (φ n) ^ (2 * p / (p - 1)) *
              f (lam_k (φ n) ^ (-(2 / (p - 1))) * v_k (φ n) z.1 z.2) +
            M_k (φ n) * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q)| < ε
      let t1a := l * v_k (φ n) z.1 z.2 ^ p -
        lam_k (φ n) ^ (2 * p / (p - 1)) * f (lam_k (φ n) ^ (-(2 / (p - 1))) * v_k (φ n) z.1 z.2)
      let t1b := l * v z.1 z.2 ^ p - l * v_k (φ n) z.1 z.2 ^ p
      let t2 := M_lim * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q -
        M_lim * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q
      let t3 := M_lim * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q -
        M_k (φ n) * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q
      have hsplit : (l * v z.1 z.2 ^ p + M_lim * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q) -
            (lam_k (φ n) ^ (2 * p / (p - 1)) *
                f (lam_k (φ n) ^ (-(2 / (p - 1))) * v_k (φ n) z.1 z.2) +
              M_k (φ n) * ‖gradient (fun y ↦ v_k (φ n) y z.2) z.1‖ ^ q) =
          (t1a + t1b) + (t2 + t3) := by
        dsimp only [t1a, t1b, t2, t3]; ring
      rw [hsplit]
      calc |(t1a + t1b) + (t2 + t3)| ≤ |t1a + t1b| + |t2 + t3| := abs_add_le _ _
        _ ≤ (|t1a| + |t1b|) + (|t2| + |t3|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ < (ε / 4 + ε / 4) + (ε / 4 + ε / 4) :=
            add_lt_add (add_lt_add h1_a h1_b) (add_lt_add h2 h3)
        _ = ε := by ring
    obtain ⟨hv_c21, hv_pde⟩ := isClassicalC21On_of_duhamel_limit hφ_tend hdom hv_cont hg_cont
      hF_cont hF_hol htend_v htend_g htend_F
    let c_l : ℝ := l ^ (1 / (p - 1))
    have hcl : 0 < c_l := Real.rpow_pos_of_pos hl _
    let w : E → ℝ → ℝ := fun x t ↦ c_l * v x t
    let M_w : ℝ := M_lim * l ^ (-(1 / (p + 1)))
    have hw_c21 : IsClassicalC21On Set.univ Set.univ w := by
      have heq : (fun x t ↦ c_l * v ((0 : E) + (1 : ℝ) • x) (0 + (1 : ℝ) * t)) = w := by
        ext x t; simp [w]
      exact heq ▸ hv_c21.comp_affine isOpen_univ isOpen_univ 0 one_ne_zero 0 one_ne_zero c_l
        (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    have hw_sol : IsClassicalSemilinearGradientSolOn p q M_w Set.univ Set.univ w := by
      refine isClassicalSemilinearGradientSolOn_iff.mpr
        ⟨hw_c21, fun x _ t _ ↦ mul_nonneg hcl.le (hv_nn x t), fun x _ t _ ↦ ?_⟩
      have hdt : deriv (w x) t = c_l * deriv (v x) t := by
        dsimp only [w]; exact deriv_const_mul_field c_l
      have hgrad : gradient (fun y ↦ w y t) x = c_l • gradient (fun y ↦ v y t) x := by
        dsimp only [w]
        have hd := ((isClassicalC21On_def.mp hv_c21).2.2.1 t (Set.mem_univ t)).contDiffAt
          (isOpen_univ.mem_nhds (Set.mem_univ x)) |>.differentiableAt (by decide)
        rw [gradient, gradient, fderiv_const_mul hd c_l, map_smul]
      have hlap : Δ (fun y ↦ w y t) x = c_l * Δ (fun y ↦ v y t) x := by
        dsimp only [w]
        have hf1 : fderiv ℝ (fun y ↦ c_l * v y t) = c_l • fderiv ℝ (fun z ↦ v z t) :=
          funext fun y ↦ fderiv_const_mul
            (((isClassicalC21On_def.mp hv_c21).2.2.1 t (Set.mem_univ t)).contDiffAt
              (isOpen_univ.mem_nhds (Set.mem_univ y)) |>.differentiableAt (by decide)) c_l
        have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ v z t)) x :=
          ((contDiffOn_univ.mp ((isClassicalC21On_def.mp hv_c21).2.2.1 t
            (Set.mem_univ _))).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
        rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hf1,
          fderiv_const_smul hd2 c_l, map_smul, smul_eq_mul]
      have hwp : w x t ^ p = c_l * l * v x t ^ p := by
        dsimp only [w, c_l]
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hl _).le (hv_nn x t), ← Real.rpow_mul hl.le]
        congr 1
        nth_rw 3 [← Real.rpow_one l]
        rw [← Real.rpow_add hl]
        congr 1; field_simp [hp1.ne']; ring
      have hwq : M_w * ‖gradient (fun y ↦ w y t) x‖ ^ q =
          c_l * M_lim * ‖gradient (fun y ↦ v y t) x‖ ^ q := by
        rw [hgrad, norm_smul, Real.norm_of_nonneg hcl.le,
          Real.mul_rpow hcl.le (norm_nonneg _)]
        dsimp only [M_w, c_l, q]
        rw [← Real.rpow_mul hl.le]
        have hexp : l ^ (-(1 / (p + 1))) * l ^ (1 / (p - 1) * (2 * p / (p + 1))) =
            l ^ (1 / (p - 1)) := by
          rw [← Real.rpow_add hl]
          congr 1; field_simp [hp1.ne', hp1p.ne']; ring
        calc M_lim * l ^ (-(1 / (p + 1))) * (l ^ (1 / (p - 1) * (2 * p / (p + 1))) *
              ‖gradient (fun y ↦ v y t) x‖ ^ (2 * p / (p + 1)))
            = M_lim * (l ^ (-(1 / (p + 1))) * l ^ (1 / (p - 1) * (2 * p / (p + 1)))) *
                ‖gradient (fun y ↦ v y t) x‖ ^ (2 * p / (p + 1)) := by ring
          _ = M_lim * l ^ (1 / (p - 1)) * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * p / (p + 1)) := by
                rw [hexp]
          _ = l ^ (1 / (p - 1)) * M_lim * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * p / (p + 1)) := by
                ring
      rw [hdt, hlap, ← mul_sub, hv_pde x t, hwp, hwq]
      dsimp only [F_lim]; ring
    have hw_zero : ∀ x t, w x t = 0 := by
      rcases hM_mem.1.eq_or_lt with h0 | hpos
      · have hMw0 : M_w = 0 := by simp [M_w, ← h0]
        rw [hMw0] at hw_sol
        exact them_int_q_zero hN hp hpB hw_sol
      · have hMw_pos : 0 < M_w := mul_pos hpos (Real.rpow_pos_of_pos hl _)
        have hMw_lt : M_w < ε_int := by
          calc M_w = M_lim * l ^ (-(1 / (p + 1))) := rfl
            _ ≤ ε₁ * l ^ (-(1 / (p + 1))) := by gcongr; exact hM_mem.2
            _ = ε_int / 2 := by
                dsimp [ε₁]
                rw [mul_comm (l ^ (1 / (p + 1))), mul_assoc, ← Real.rpow_add hl,
                  add_neg_cancel, Real.rpow_zero, mul_one]
            _ < ε_int := half_lt_self hε_int
        exact h_int_eq hMw_pos hMw_lt hw_sol
    have hv_zero : ∀ x t, v x t = 0 := fun x t ↦
      mul_left_cancel₀ hcl.ne' (by simpa [w] using hw_zero x t)
    exact limit_zero_contradicts_norm_one hp hv_zero hv_00 htend_v htend_g
  obtain ⟨C₀, hC₀, hM_est⟩ := hM_bound
  refine ⟨2 * C₀ ^ (2 / (p - 1)) * 2 ^ (2 / (p - 1)), by positivity,
    fun {M} hM0 hMε₁ {T} hT {Ω} hΩ {u} hu x hx t ht ↦ ?_⟩
  have hsol := isClassicalGeneralGradientSolOn_iff.mp hu
  have hst := M_bound_implies_u_plus_grad hp hC₀.le zero_le_one Metric.infDist_nonneg
    (hsol.2.1 x hx t ht) (hM_est hM0 hMε₁ hT hΩ hu x hx t ht)
  let d_inv := Metric.infDist (TauCeti.ParabolicSpaceTime.ofCoords x t)
    (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Ω ×ˢ Set.Ioo 0 T))) ^ (-1 : ℝ)
  have hd_inv_nn : 0 ≤ d_inv := Real.rpow_nonneg Metric.infDist_nonneg _
  have h_add_rpow : (1 + d_inv) ^ (2 / (p - 1)) ≤
      2 ^ (2 / (p - 1)) * (1 + d_inv ^ (2 / (p - 1))) := by
    have hsum : 1 + d_inv ≤ 2 * max 1 d_inv := by
      linarith [le_max_left (1 : ℝ) d_inv, le_max_right (1 : ℝ) d_inv]
    have hmax_nn : 0 ≤ max (1 : ℝ) d_inv := le_max_of_le_left zero_le_one
    have hp2 : 0 ≤ 2 / (p - 1) := (div_pos two_pos hp1).le
    have h1 := Real.rpow_le_rpow (by positivity) hsum hp2
    rw [Real.mul_rpow zero_le_two hmax_nn] at h1
    have hmax_rpow : max (1 : ℝ) d_inv ^ (2 / (p - 1)) ≤ 1 + d_inv ^ (2 / (p - 1)) := by
      rcases le_total 1 d_inv with hd1 | hd1
      · rw [max_eq_right hd1]
        linarith
      · rw [max_eq_left hd1, Real.one_rpow]
        linarith [Real.rpow_nonneg hd_inv_nn (2 / (p - 1))]
    exact h1.trans (mul_le_mul_of_nonneg_left hmax_rpow (Real.rpow_nonneg zero_le_two _))
  have hd_eq : d_inv ^ (2 / (p - 1)) =
      Metric.infDist (TauCeti.ParabolicSpaceTime.ofCoords x t)
        (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹'
          (Ω ×ˢ Set.Ioo 0 T))) ^ (-(2 / (p - 1))) := by
    dsimp only [d_inv]
    rw [← Real.rpow_mul Metric.infDist_nonneg, neg_one_mul]
  calc u x t + ‖gradient (fun y ↦ u y t) x‖ ^ ((2 : ℝ) / (p + 1))
      ≤ 2 * C₀ ^ (2 / (p - 1)) * (1 + d_inv) ^ (2 / (p - 1)) := hst
    _ ≤ 2 * C₀ ^ (2 / (p - 1)) * (2 ^ (2 / (p - 1)) * (1 + d_inv ^ (2 / (p - 1)))) := by
        gcongr
    _ = 2 * C₀ ^ (2 / (p - 1)) * 2 ^ (2 / (p - 1)) *
          (1 + Metric.infDist (TauCeti.ParabolicSpaceTime.ofCoords x t)
            (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹'
              (Ω ×ˢ Set.Ioo 0 T))) ^ (-(2 / (p - 1)))) := by
        rw [hd_eq]; ring

/-- Theorem `them:f-g` (`\eqref{uni}`, `main.tex:377-387`): universal a priori estimate for
nonnegative classical solutions of the general equation `\eqref{f-g}` on `Ω × (0, T)`. -/
theorem them_f_g {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p) (hpB : BidautVeronLt N p)
    {l : ℝ} (hl : 0 < l) :
    ∃ ε₁ > 0, ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ici 0) →
      Tendsto (fun s : ℝ ↦ s ^ (-p) * f s) atTop (𝓝 l) →
      ∃ C > 0, ∀ {M : ℝ}, 0 < M → M < ε₁ → ∀ {T : ℝ}, 0 < T →
        ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
          ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
            IsClassicalGeneralGradientSolOn p M f Ω (Set.Ioo 0 T) u →
            ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
              u x t + ‖gradient (fun y ↦ u y t) x‖ ^ ((2 : ℝ) / (p + 1)) ≤
                C * (1 + t ^ (-(1 / (p - 1))) + (T - t) ^ (-(1 / (p - 1))) +
                  Metric.infDist x (frontier Ω) ^ (-(2 / (p - 1)))) := by
  obtain ⟨ε₁, hε₁, hpar⟩ := them_f_g_parabolic hN hp hpB hl
  refine ⟨ε₁, hε₁, fun hf_cont hf_lim ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hpar hf_cont hf_lim
  refine ⟨C, hC, fun {M} hM0 hMε₁ {T} hT {Ω} hΩ {u} hu x hx t ht ↦ ?_⟩
  have h1 := hbd hM0 hMε₁ hT hΩ hu x hx t ht
  have h2 := parabolic_infDist_rpow_le hp hΩ hx ht
  calc u x t + ‖gradient (fun y ↦ u y t) x‖ ^ ((2 : ℝ) / (p + 1))
      ≤ C * (1 + Metric.infDist (TauCeti.ParabolicSpaceTime.ofCoords x t)
          (frontier (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹'
            (Ω ×ˢ Set.Ioo 0 T))) ^ (-(2 / (p - 1)))) := h1
    _ ≤ C * (1 + (t ^ (-(1 / (p - 1))) + (T - t) ^ (-(1 / (p - 1))) +
          Metric.infDist x (frontier Ω) ^ (-(2 / (p - 1))))) := by gcongr
    _ = C * (1 + t ^ (-(1 / (p - 1))) + (T - t) ^ (-(1 / (p - 1))) +
          Metric.infDist x (frontier Ω) ^ (-(2 / (p - 1)))) := by ring

end UniversalGeneralEstimates

end Papers.arxiv_2408_02893
