module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09356.Defs
public import PaperLib.Analysis.EllipticPDE.RegularDomains

import PaperLib.Analysis.EllipticPDE.DomainGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Papers.arxiv_2403_09356.ConvexIntegrationPrep
import Papers.arxiv_2403_09356.ConvexIntegrationProp
import Papers.arxiv_2403_09356.CutoffStepZero
import Papers.arxiv_2403_09356.EllipticSolvers
import Papers.arxiv_2403_09356.MatrixDecomp
import Papers.arxiv_2403_09356.Mollification
import Papers.arxiv_2403_09356.Params
import Papers.arxiv_2403_09356.Structural
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Convex Integration Theorem and Interior Very Weak Solutions for the 2-Hessian Equation

This module formalizes Section 3 of `arXiv:2403.09356`:

* `Papers.«arxiv-2403.09356».thm1`: Lewicka's $C^{1,\alpha}$ convex integration theorem for
  prescribed symmetric $C^{0,\beta}$ matrix fields $A = \frac{1}{2}\nabla v \otimes \nabla v +
  \mathrm{sym}\,\nabla w$ on bounded open domains $\Omega \subset \mathbb{R}^n$.
* `Papers.«arxiv-2403.09356».exists_c1alpha_veryWeakSolution`: existence of interior
  $C^{1,\alpha}(\overline{\Omega})$ very weak solutions to $\sigma_2(\nabla^2 v) = f$ in
  $\Omega$ (without boundary conditions) uniformly close to any $v^b \in C^1(\overline{\Omega})$.

## Source correspondence

* `main.tex` (`arXiv:2403.09356`), Section 3 (`lines 258--856`):
  - Theorem `\label{thm1}` (`lines 314--327`) and Steps 1--4 (`lines 342--855`):
    `Papers.«arxiv-2403.09356».thm1`.
  - Part 1 + Part 2 (`lines 259--313`):
    `Papers.«arxiv-2403.09356».exists_c1alpha_veryWeakSolution`.

-/

public section

noncomputable section

namespace Papers.arxiv_2403_09356

open MeasureTheory Metric Set Filter
open scoped ContDiff Laplacian Matrix NNReal Topology

private lemma step1_prepare {n : ℕ} (hn : 0 < n)
    {v_s : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A_s : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {K_As : ℝ≥0} {β : ℝ≥0} (hβ0 : 0 < β) (R_B M_Ds c_out : ℝ)
    (hv_s_cd : ContDiff ℝ ∞ v_s) (hw_s_cd : ContDiff ℝ ∞ w_s)
    (h_out : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_B,
      v_s x = 0 ∧ w_s x = 0 ∧ A_s x = c_out • 1)
    (hA_symm : ∀ x, (A_s x).IsSymm) (hA_hol : ∀ i j, HolderWith K_As β (fun x ↦ A_s x i j))
    (hDs : ∀ x (ξ : EuclideanSpace ℝ (Fin n)), 2 * ‖ξ‖ ^ 2 ≤ dotProduct ξ ((A_s x -
        (1 / 2 : ℝ) • gradOuter v_s x - symGrad w_s x) *ᵥ ξ) ∧
      dotProduct ξ ((A_s x - (1 / 2 : ℝ) • gradOuter v_s x - symGrad w_s x) *ᵥ ξ) ≤ M_Ds * ‖ξ‖ ^ 2)
    {N_1 : ℕ} {LamStar_1 : ℝ} {ξ_1 : Fin N_1 → EuclideanSpace ℝ (Fin n)}
    {d_1 : Fin N_1 → (Fin n → Fin n → ℝ) → ℝ}
    (hN1 : 0 < N_1) (hξ1 : ∀ k, ‖ξ_1 k‖ = 1) (hd1 : ∀ k, ContDiff ℝ ∞ (d_1 k))
    (hdec1 : ∀ D : Matrix (Fin n) (Fin n) ℝ, D.IsSymm →
      (∀ v : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ dotProduct v (D *ᵥ v) ∧
        dotProduct v (D *ᵥ v) ≤ (M_Ds + 1) * ‖v‖ ^ 2) →
      (∀ k, 0 ≤ d_1 k (toEntryFun D) ∧ d_1 k (toEntryFun D) ≤ LamStar_1) ∧
      D = ∑ k : Fin N_1, (d_1 k (toEntryFun D)) ^ 2 • rankOneMat (ξ_1 k))
    {Mv1 Mv2 Mv3 Mw2 : ℝ} (hMv1 : 0 ≤ Mv1) (hMv2 : 0 ≤ Mv2) (hMv3 : 0 ≤ Mv3) (hMw2 : 0 ≤ Mw2)
    (hbv1 : ∀ x, ‖fderiv ℝ v_s x‖ ≤ Mv1) (hbv2 : ∀ x, ‖iteratedFDeriv ℝ 2 v_s x‖ ≤ Mv2)
    (hbv3 : ∀ x, ‖iteratedFDeriv ℝ 3 v_s x‖ ≤ Mv3)
    (hbw2 : ∀ x, ‖iteratedFDeriv ℝ 2 w_s x‖ ≤ Mw2)
    {σ r ε : ℝ} (hσ0 : 0 < σ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 16) (hε : 0 < ε) :
    let α₀ := max 1 LamStar_1; let B1 := Mv1 + 4 * (N_1 : ℝ) * α₀
    let B2 := Mv2 + 48 * (N_1 : ℝ) * α₀; let Bw1 := 2 * (2 * α₀ * B1 + α₀ * B2 + 2 * α₀ ^ 2)
    ∃ (v_bar : EuclideanSpace ℝ (Fin n) → ℝ)
      (w_bar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (M_2 : ℝ),
      ContDiff ℝ 2 v_bar ∧ ContDiff ℝ 2 w_bar ∧ 1 ≤ M_2 ∧
      (∀ x, |v_bar x - v_s x| ≤ min 1 (ε / 4) ∧ ‖w_bar x - w_s x‖ ≤ min 1 (ε / 4)) ∧
      (∀ x, ‖fderiv ℝ (fun y ↦ v_bar y - v_s y) x‖ ≤ (N_1 : ℝ) * (4 * α₀)) ∧
      (∀ x, ‖fderiv ℝ (fun y ↦ w_bar y - w_s y) x‖ ≤ (N_1 : ℝ) * Bw1) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 v_bar x‖ ≤ M_2 ∧ ‖iteratedFDeriv ℝ 2 w_bar x‖ ≤ M_2) ∧
      (∀ x i j, |(A_s x - (1 / 2 : ℝ) • gradOuter v_bar x - symGrad w_bar x - r • 1) i j| ≤
        σ * r) := by
  classical
  intro α₀ B1 B2 Bw1
  let l_fix := min 1 ((min (σ * r / 4) (1 / (2 * (n : ℝ) ^ 2)) / ((K_As : ℝ) + 1)) ^ ((β : ℝ)⁻¹))
  have hl_pos : 0 < l_fix := by positivity
  let A_m0 := mollifyMat l_fix A_s
  have hAm0_close : ∀ x i j, |A_m0 x i j - A_s x i j| ≤ min (σ * r / 4) (1 / (2 * (n : ℝ) ^ 2)) :=
    fun x i j ↦ by
      have h1 := abs_mollifyMat_sub_le_of_holderOnWith hl_pos hβ0
        ((hA_hol i j).holderOnWith (Metric.closedBall x l_fix))
      have h2 : l_fix ^ (β : ℝ) ≤ min (σ * r / 4) (1 / (2 * (n : ℝ) ^ 2)) / ((K_As : ℝ) + 1) := by
        have hp := Real.rpow_le_rpow hl_pos.le (min_le_right _ _) β.coe_nonneg
        rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.mpr hβ0).ne',
          Real.rpow_one] at hp
      calc |A_m0 x i j - A_s x i j| ≤ (K_As : ℝ) * l_fix ^ (β : ℝ) := h1
        _ ≤ (K_As : ℝ) * (min (σ * r / 4) (1 / (2 * (n : ℝ) ^ 2)) / ((K_As : ℝ) + 1)) := by gcongr
        _ = ((K_As : ℝ) / ((K_As : ℝ) + 1)) * min (σ * r / 4) (1 / (2 * (n : ℝ) ^ 2)) := by ring
        _ ≤ 1 * min (σ * r / 4) (1 / (2 * (n : ℝ) ^ 2)) := by
            gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
        _ = _ := one_mul _
  let D_m0 : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    A_m0 x - (1 / 2 : ℝ) • gradOuter v_s x - symGrad w_s x - r • 1
  have hDm0_symm : ∀ x, (D_m0 x).IsSymm := fun x ↦
    (((mollifyMat_isSymm hA_symm x).sub ((gradOuter_isSymm v_s x).smul _)).sub
      (symGrad_isSymm w_s x)).sub (Matrix.isSymm_one.smul _)
  have hDm0_quad : ∀ x (ξ : EuclideanSpace ℝ (Fin n)),
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (D_m0 x *ᵥ ξ) ∧
      dotProduct ξ (D_m0 x *ᵥ ξ) ≤ (M_Ds + 1) * ‖ξ‖ ^ 2 := fun x ξ ↦ by
    have hpert : |dotProduct ξ ((A_m0 x - A_s x) *ᵥ ξ)| ≤ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      exact (abs_dotProduct_mulVec_le (A_m0 x - A_s x) (by positivity)
        (fun i j ↦ (hAm0_close x i j).trans (min_le_right _ _)) ξ).trans_eq
        (by field_simp [hn0])
    have hdot : dotProduct ξ ξ = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hsp : dotProduct ξ (D_m0 x *ᵥ ξ) =
        dotProduct ξ ((A_s x - (1 / 2 : ℝ) • gradOuter v_s x - symGrad w_s x) *ᵥ ξ) +
        dotProduct ξ ((A_m0 x - A_s x) *ᵥ ξ) - r * ‖ξ‖ ^ 2 := by
      dsimp only [D_m0]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hdot]; ring
    rw [hsp]; have hDsx := hDs x ξ; have hpt := abs_le.mp hpert
    exact ⟨by nlinarith [sq_nonneg ‖ξ‖], by nlinarith [sq_nonneg ‖ξ‖]⟩
  have hAm0_cont : ∀ i j, ContDiff ℝ ∞ (fun x ↦ A_m0 x i j) := fun i j ↦
    contDiff_mollifyMat_entry hl_pos ((hA_hol i j).continuous hβ0).locallyIntegrable
  have hDm0_cd : ContDiff ℝ ∞ (fun x ↦ toEntryFun (D_m0 x)) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ by
      have hfn : (fun x ↦ toEntryFun (D_m0 x) i j) = fun x ↦
          A_m0 x i j - (1 / 2 : ℝ) * (partialDeriv i v_s x * partialDeriv j v_s x) -
            (1 / 2 : ℝ) * (partialDeriv i (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ w_s) x +
              partialDeriv j (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ w_s) x) -
            r * (1 : Matrix (Fin n) (Fin n) ℝ) i j := funext fun x ↦ by
        simp [toEntryFun_apply, D_m0, gradOuter_apply, symGrad_apply, partialDeriv_apply]; rfl
      rw [hfn]
      exact ((((hAm0_cont i j).sub (contDiff_const.mul ((contDiff_partialDeriv hv_s_cd i).mul
        (contDiff_partialDeriv hv_s_cd j)))).sub (contDiff_const.mul
        ((contDiff_partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hw_s_cd) i).add
         (contDiff_partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw_s_cd) j))))).sub
        contDiff_const
  have hDm0_out : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_B + 2),
      toEntryFun (D_m0 x) =
        toEntryFun ((c_out - r) • (1 : Matrix (Fin n) (Fin n) ℝ)) := fun x hx ↦ by
    have hnb : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_B)ᶜ ∈ 𝓝 x :=
      isClosed_closedBall.isOpen_compl.mem_nhds fun h ↦
        hx (Metric.closedBall_subset_closedBall (by linarith) h)
    have hgo : gradOuter v_s x = 0 := by
      rw [gradOuter_congr_nhds (Filter.eventually_of_mem hnb fun y hy ↦ (h_out y hy).1)]
      ext i j; simp
    have hsg : symGrad w_s x = 0 := by
      rw [symGrad_congr_nhds (Filter.eventually_of_mem hnb fun y hy ↦ (h_out y hy).2.1)]
      ext i j; simp
    have hAm : A_m0 x = c_out • 1 := by
      ext i j; dsimp only [A_m0]; rw [mollifyMat_apply]
      have hy_out : ∀ y ∈ Metric.closedBall x l_fix,
          y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_B := fun y hy h0 ↦ hx (by
        rw [Metric.mem_closedBall, dist_zero_right] at h0 ⊢
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
        linarith [norm_sub_norm_le x y, show l_fix ≤ 1 from min_le_left _ _])
      have hsub := abs_mollifyScalar_sub_le_of_osc hl_pos ((hA_hol i j).continuous hβ0)
        fun y hy ↦ by
          rw [(h_out y (hy_out y hy)).2.2,
            (h_out x (hy_out x (Metric.mem_closedBall_self hl_pos.le))).2.2, sub_self, abs_zero]
      rw [abs_le] at hsub
      have hAx := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)
        (h_out x (hy_out x (Metric.mem_closedBall_self hl_pos.le))).2.2
      linarith
    ext i j; simp [toEntryFun_apply, D_m0, hAm, hgo, hsg]; ring
  obtain ⟨Bm, hBm_nn, hDm0_b⟩ := exists_global_d_bounds_of_const
    (hDm0_cd.of_le (by simp) : ContDiff ℝ (3 : ℕ) (fun x ↦ toEntryFun (D_m0 x))) hDm0_out
  let B0 := Bm 0; let B1d := Bm 1; let B2d := Bm 2; let B3d := Bm 3
  choose Cd hCd1 hCd_bd using fun k : Fin N_1 ↦
    exists_comp_iteratedFDeriv_bounds_on_closedBall ((hd1 k).of_le (by simp)) (hBm_nn 0)
  let C_comp := Finset.univ.sup' ⟨⟨0, hN1⟩, Finset.mem_univ _⟩ Cd
  let a1 : Fin N_1 → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦ d_1 k (toEntryFun (D_m0 y))
  have ha1_cd : ∀ k, ContDiff ℝ 3 (a1 k) := fun k ↦ ((hd1 k).comp hDm0_cd).of_le (by simp)
  let R := max 1 (C_comp * (1 + B1d + B2d + B1d ^ 2 + B3d + B2d * B1d + B1d ^ 3))
  have hR1 : 1 ≤ R := le_max_left _ _; have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have ha1_der : ∀ k x, |a1 k x| ≤ α₀ ∧ ‖fderiv ℝ (a1 k) x‖ ≤ α₀ * R ∧
      ‖iteratedFDeriv ℝ 2 (a1 k) x‖ ≤ α₀ * R ^ 2 ∧
      ‖iteratedFDeriv ℝ 3 (a1 k) x‖ ≤ α₀ * R ^ 3 := fun k x ↦ by
    have hFmem : toEntryFun (D_m0 x) ∈ Metric.closedBall 0 B0 := by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_iteratedFDeriv_zero] using
        hDm0_b 0 (by decide) x
    have hbd := hCd_bd k (fun y ↦ toEntryFun (D_m0 y)) x (hDm0_cd.contDiffAt.of_le (by simp))
      hFmem B1d B2d B3d (hBm_nn 1) (hBm_nn 2) (hBm_nn 3)
      (by simpa [norm_iteratedFDeriv_one] using hDm0_b 1 (by decide) x)
      (hDm0_b 2 (by decide) x) (hDm0_b 3 (by decide) x)
    have hCdk : Cd k ≤ C_comp := Finset.le_sup' Cd (Finset.mem_univ k)
    have hα1 : 1 ≤ α₀ := le_max_left _ _
    have ha0_x : |a1 k x| ≤ α₀ := by
      have hk := (hdec1 (D_m0 x) (hDm0_symm x) (hDm0_quad x)).1 k
      rw [abs_of_nonneg hk.1]; exact hk.2.trans (le_max_right _ _)
    have hCd_nn : 0 ≤ Cd k := by linarith [hCd1 k]
    have hB1nn := hBm_nn 1; have hB2nn := hBm_nn 2; have hB3nn := hBm_nn 3
    have h1r : Cd k * B1d ≤ R := (mul_le_mul hCdk (by
      linarith [sq_nonneg B1d, mul_nonneg hB2nn hB1nn, pow_nonneg hB1nn 3])
      hB1nn (hCd_nn.trans hCdk)).trans (le_max_right _ _)
    refine ⟨ha0_x, hbd.1.trans (le_mul_of_one_le_left (mul_nonneg hCd_nn hB1nn) hα1 |>.trans
      (mul_le_mul_of_nonneg_left h1r (by positivity))), ?_, ?_⟩
    · have h2 : Cd k * (B2d + B1d ^ 2) ≤ R ^ 2 := (mul_le_mul hCdk
        (by linarith [pow_nonneg hB1nn 3, mul_nonneg hB2nn hB1nn])
        (by positivity) (hCd_nn.trans hCdk)).trans (le_max_right _ _) |>.trans
        (le_self_pow₀ hR1 (by decide))
      exact hbd.2.1.trans (le_mul_of_one_le_left (mul_nonneg hCd_nn (by positivity)) hα1 |>.trans
        (mul_le_mul_of_nonneg_left h2 (by positivity)))
    · have h3 : Cd k * (B3d + B2d * B1d + B1d ^ 3) ≤ R ^ 3 := (mul_le_mul hCdk
        (by linarith [sq_nonneg B1d])
        (by positivity) (hCd_nn.trans hCdk)).trans (le_max_right _ _) |>.trans
        (le_self_pow₀ hR1 (by decide))
      exact hbd.2.2.trans (le_mul_of_one_le_left (mul_nonneg hCd_nn (by positivity)) hα1 |>.trans
        (mul_le_mul_of_nonneg_left h3 (by positivity)))
  let C_err1 : ℝ := α₀ * (Mv2 + (N_1 : ℝ) * 48 * α₀) + α₀ ^ 2 + α₀ ^ 2
  let δ_min := min 1 (ε / 4); have hδmin_pos : 0 < δ_min := by positivity
  let R_bar := max 1 (max ((N_1 : ℝ) * α₀ / δ_min) (max ((N_1 : ℝ) *
    (α₀ * B1 + α₀ ^ 2) / δ_min) (4 * (N_1 : ℝ) * C_err1 / (σ * r))))
  have hRbar1 : 1 ≤ R_bar := le_max_left _ _
  have hRbar_pos : 0 < R_bar := zero_lt_one.trans_le hRbar1
  let μ : Fin N_1 → ℝ := fun i ↦ (R * R_bar) ^ (i.1 + 1)
  let μ_step : Fin (N_1 + 1) → ℝ := fun k ↦ if k.1 = 0 then 1 else (R * R_bar) ^ k.1
  have hRRb1 : 1 ≤ R * R_bar := one_le_mul_of_one_le_of_one_le hR1 hRbar1
  have hμ_ge1 : ∀ i, 1 ≤ μ i := fun i ↦ one_le_pow₀ hRRb1
  have hμ_inv : ∀ i, (μ i)⁻¹ ≤ R_bar⁻¹ * R⁻¹ := fun i ↦
    (inv_anti₀ (by positivity) (le_self_pow₀ hRRb1 (Nat.succ_ne_zero _))).trans_eq
      (by rw [mul_inv, mul_comm])
  have hR_le_μ : ∀ i, R ≤ μ i := fun i ↦
    (le_mul_of_one_le_right hR_pos.le hRbar1).trans (le_self_pow₀ hRRb1 (Nat.succ_ne_zero _))
  have hμ_cast : ∀ i : Fin N_1, μ_step i.castSucc ≤ μ i := fun i ↦ by
    dsimp only [μ_step, μ, Fin.val_castSucc]
    split_ifs; · exact one_le_pow₀ hRRb1
    · exact pow_le_pow_right₀ hRRb1 (Nat.le_succ _)
  have hiter := fun x k ↦ cutoff_corrugation_iter_bounds (α₀ := α₀) (R := R) (q := R_bar⁻¹)
    (Mv1 := Mv1) (Mv2 := Mv2) (Mv3_lin := Mv3) (Mw2 := Mw2) (μ := μ) (μ_step := μ_step)
    (by positivity) hR_pos (inv_le_one_of_one_le₀ hRbar1) hMv1 hMv2 hMv3 hMw2
    (fun i ↦ (hξ1 i).le) hμ_ge1 hμ_inv hR_le_μ (by simp [μ_step]) (fun i ↦ by simp [μ_step, μ])
    hμ_cast (fun i ↦ (ha1_cd i).contDiffAt) (hv_s_cd.contDiffAt.of_le (by simp))
    (hw_s_cd.contDiffAt.of_le (by simp)) (hbv1 x) (by simpa [μ_step] using hbv2 x)
    (fun i ↦ (hbv3 x).trans (le_mul_of_one_le_right hMv3 (hμ_ge1 i)))
    (by simpa [μ_step] using hbw2 x) (fun i ↦ (ha1_der i x).1) (fun i ↦ (ha1_der i x).2.1)
    (fun i ↦ (ha1_der i x).2.2.1) (fun i ↦ (ha1_der i x).2.2.2) k
  let step := corrugationStepPair a1 ξ_1 μ v_s w_s
  let v_bar := (step (Fin.last N_1)).1; let w_bar := (step (Fin.last N_1)).2
  let M_2 := max 1 (max ((Mv2 + (N_1 : ℝ) * (48 * α₀)) * μ_step (Fin.last N_1))
    ((Mw2 + (N_1 : ℝ) * (16 * (3 * α₀ * B1 + 2 * α₀ * B2 + α₀ * ((N_1 : ℝ) * (512 * α₀) + Mv3) +
      4 * α₀ ^ 2))) * μ_step (Fin.last N_1)))
  refine ⟨v_bar, w_bar, M_2,
    contDiff_iff_contDiffAt.mpr fun x ↦ (hiter x (Fin.last N_1)).1.of_le (by norm_num),
    contDiff_iff_contDiffAt.mpr fun x ↦ (hiter x (Fin.last N_1)).2.1, le_max_left _ _,
    fun x ↦ ?_, fun x ↦ (by simpa [Fin.val_last] using (hiter x (Fin.last N_1)).2.2.2.1),
    fun x ↦ (by simpa [Fin.val_last] using (hiter x (Fin.last N_1)).2.2.2.2.2.2.2.1),
    fun x ↦ ⟨(hiter x (Fin.last N_1)).2.2.2.2.1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hiter x (Fin.last N_1)).2.2.2.2.2.2.2.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩,
    fun x i j ↦ ?_⟩
  · have h := hiter x (Fin.last N_1); have hr1' : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have hRb_v : (N_1 : ℝ) * α₀ * R_bar⁻¹ ≤ δ_min := by
      rw [← div_eq_mul_inv, div_le_iff₀ hRbar_pos]
      nlinarith [(div_le_iff₀ hδmin_pos).mp (by simp [R_bar] : (N_1 : ℝ) * α₀ / δ_min ≤ R_bar)]
    have hRb_w : (N_1 : ℝ) * (α₀ * B1 + α₀ ^ 2) * R_bar⁻¹ ≤ δ_min := by
      rw [← div_eq_mul_inv, div_le_iff₀ hRbar_pos]
      nlinarith [(div_le_iff₀ hδmin_pos).mp (by
        simp [R_bar] : (N_1 : ℝ) * (α₀ * B1 + α₀ ^ 2) / δ_min ≤ R_bar)]
    refine ⟨h.2.2.1.trans (by
        simp only [Fin.val_last]
        calc _ ≤ (N_1 : ℝ) * α₀ * R_bar⁻¹ * 1 := by gcongr
          _ ≤ δ_min := by simpa using hRb_v),
      h.2.2.2.2.2.2.1.trans (by
        simp only [Fin.val_last]
        calc _ ≤ (N_1 : ℝ) * (α₀ * B1 + α₀ ^ 2) * R_bar⁻¹ * 1 := by gcongr
          _ ≤ δ_min := by simpa using hRb_w)⟩
  · have htel := corrugationStepPair_telescoping_identity (μ := μ) ξ_1
      (fun k ↦ (ha1_cd k).contDiffAt.of_le (by norm_num))
      (hv_s_cd.contDiffAt.of_le (by simp)) (hw_s_cd.contDiffAt.of_le (by simp))
      (fun k ↦ (zero_lt_one.trans_le (hμ_ge1 k)).ne') (x := x)
    rw [← (hdec1 (D_m0 x) (hDm0_symm x) (hDm0_quad x)).2] at htel
    have hsplit : A_s x - (1 / 2 : ℝ) • gradOuter v_bar x - symGrad w_bar x - r • 1 =
        (A_s x - A_m0 x) + ∑ k : Fin N_1, Matrix.of (corrugationError (a1 k) (ξ_1 k) (μ k)
          (step k.castSucc).1 x) := by rw [← htel]; dsimp only [D_m0]; abel
    have herr_k : ∀ k : Fin N_1, |corrugationError (a1 k) (ξ_1 k) (μ k) (step k.castSucc).1 x i j| ≤
        C_err1 * R_bar⁻¹ := fun k ↦ by
      have hk := hiter x k.castSucc
      have hμ_rat : μ_step k.castSucc / μ k ≤ R_bar⁻¹ := by
        dsimp only [μ_step, μ, Fin.val_castSucc]; split_ifs with h0
        · rw [h0, zero_add, pow_one, one_div, mul_inv]
          exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hR1)
        · rw [pow_succ, div_mul_cancel_left₀ (pow_pos (by positivity) _).ne', mul_inv]
          exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hR1)
      have h1 : (μ k)⁻¹ * |a1 k x| * ‖iteratedFDeriv ℝ 2 (step k.castSucc).1 x‖ ≤
          α₀ * (Mv2 + (N_1 : ℝ) * 48 * α₀) * R_bar⁻¹ := by
        have hkl : (k.castSucc.1 : ℝ) ≤ (N_1 : ℝ) := by
          simp only [Fin.val_castSucc]; exact_mod_cast k.isLt.le
        have hk2 : ‖iteratedFDeriv ℝ 2 (step k.castSucc).1 x‖ ≤
            (Mv2 + (N_1 : ℝ) * 48 * α₀) * μ_step k.castSucc := by
          refine hk.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right ?_
            (by dsimp [μ_step]; split_ifs <;> positivity))
          nlinarith [show (0 : ℝ) ≤ 48 * α₀ by positivity]
        calc (μ k)⁻¹ * |a1 k x| * ‖iteratedFDeriv ℝ 2 (step k.castSucc).1 x‖
            ≤ (μ k)⁻¹ * α₀ * ((Mv2 + (N_1 : ℝ) * 48 * α₀) * μ_step k.castSucc) := by
              gcongr; exact (ha1_der k x).1
          _ = α₀ * (Mv2 + (N_1 : ℝ) * 48 * α₀) * (μ_step k.castSucc / μ k) := by ring
          _ ≤ _ := by gcongr
      have h2 : (μ k)⁻¹ * |a1 k x| * ‖fderiv ℝ (a1 k) x‖ ≤ α₀ ^ 2 * R_bar⁻¹ := by
        calc _ ≤ (R_bar⁻¹ * R⁻¹) * α₀ * (α₀ * R) := by
              gcongr; exacts [hμ_inv k, (ha1_der k x).1, (ha1_der k x).2.1]
          _ = α₀ ^ 2 * R_bar⁻¹ := by field_simp [hR_pos.ne']
      have h3a : (μ k)⁻¹ * ‖fderiv ℝ (a1 k) x‖ ≤ α₀ * R_bar⁻¹ := by
        calc _ ≤ (R_bar⁻¹ * R⁻¹) * (α₀ * R) := by
              gcongr; exacts [hμ_inv k, (ha1_der k x).2.1]
          _ = α₀ * R_bar⁻¹ := by field_simp [hR_pos.ne']
      have h3 : (μ k)⁻¹ ^ 2 * ‖fderiv ℝ (a1 k) x‖ ^ 2 ≤ α₀ ^ 2 * R_bar⁻¹ := by
        calc _ = ((μ k)⁻¹ * ‖fderiv ℝ (a1 k) x‖) * ((μ k)⁻¹ * ‖fderiv ℝ (a1 k) x‖) := by ring
          _ ≤ (α₀ * R_bar⁻¹) * (α₀ * R_bar⁻¹) := mul_le_mul h3a h3a (by positivity) (by positivity)
          _ = α₀ ^ 2 * (R_bar⁻¹ * R_bar⁻¹) := by ring
          _ ≤ α₀ ^ 2 * (1 * R_bar⁻¹) := by gcongr; exact inv_le_one_of_one_le₀ hRbar1
          _ = α₀ ^ 2 * R_bar⁻¹ := by rw [one_mul]
      exact (abs_corrugationError_le (a1 k) (step k.castSucc).1 x i j (hξ1 k).le
        (zero_lt_one.trans_le (hμ_ge1 k))).trans (by dsimp [C_err1]; linarith)
    have hCerr_rb : (N_1 : ℝ) * (C_err1 * R_bar⁻¹) ≤ σ * r / 4 := by
      have h := (div_le_iff₀ (mul_pos hσ0 hr0)).mp
        (by simp [R_bar] : 4 * (N_1 : ℝ) * C_err1 / (σ * r) ≤ R_bar)
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ hRbar_pos (by norm_num)]; nlinarith
    rw [hsplit, Matrix.add_apply, Matrix.sum_apply]
    have ht1 : |(A_s x - A_m0 x) i j| ≤ σ * r / 4 := by
      rw [Matrix.sub_apply, abs_sub_comm]; exact (hAm0_close x i j).trans (min_le_left _ _)
    have ht2 : |∑ k : Fin N_1, (Matrix.of (corrugationError (a1 k) (ξ_1 k) (μ k)
        (step k.castSucc).1 x)) i j| ≤ σ * r / 4 :=
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ by
        simpa using herr_k k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))).trans hCerr_rb
    exact (abs_add_le _ _).trans (by linarith [mul_pos hσ0 hr0])

private lemma isC1Alpha_const_smul {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → F} {α : ℝ≥0} (hα0 : 0 < α) (c : ℝ) (hc : 0 ≤ c)
    (hcont : ContinuousOn u (closure Ω)) (hcd : ContDiffOn ℝ 1 u Ω)
    (hbdd : ∃ M, ∀ x ∈ Ω, ‖u x‖ ≤ M ∧ ‖fderiv ℝ u x‖ ≤ M)
    (hhol : ∃ Kh : ℝ≥0, HolderOnWith Kh α (fderiv ℝ u) Ω) :
    ContinuousOn (c • u) (closure Ω) ∧ ContDiffOn ℝ 1 (c • u) Ω ∧
      UniformContinuousOn (fderiv ℝ (c • u)) Ω ∧
      (∃ M, ∀ x ∈ Ω, ‖(c • u) x‖ ≤ M ∧ ‖fderiv ℝ (c • u) x‖ ≤ M) ∧
      (∃ Kh : ℝ≥0, HolderOnWith Kh α (fderiv ℝ (c • u)) Ω) := by
  obtain ⟨M, hM⟩ := hbdd; obtain ⟨Kh, hKh⟩ := hhol
  have hfd : ∀ z ∈ Ω, fderiv ℝ (c • u) z = c • fderiv ℝ u z := fun z hz ↦
    ((hcd.differentiableOn one_ne_zero z hz).differentiableAt
      (hΩ.mem_nhds hz)).hasFDerivAt.const_smul c |>.fderiv
  have hres_hol : HolderOnWith (‖c‖₊ * Kh) α (fderiv ℝ (c • u)) Ω :=
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      rw [hfd x hx, hfd y hy, dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
      simpa [NNReal.coe_mul, mul_assoc] using mul_le_mul_of_nonneg_left (hKh.dist_le hx hy)
        (norm_nonneg c)
  refine ⟨hcont.const_smul c, hcd.const_smul c, hres_hol.uniformContinuousOn hα0,
    ⟨c * M, fun x hx ↦ ?_⟩, ⟨‖c‖₊ * Kh, hres_hol⟩⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hfd x hx,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  exact ⟨mul_le_mul_of_nonneg_left (hM x hx).1 hc, mul_le_mul_of_nonneg_left (hM x hx).2 hc⟩

private lemma thm1_iter_limit {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {σ K₀ C_l C_err₀ K β K_A C_err a b c ε : ℝ} (hK : K₀ ≤ K) (hK_pos : 0 < K)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hKA : 0 ≤ K_A) (hCerr : C_err₀ * (1 + K_A) ≤ C_err)
    (hprop : Prop1Step n σ K₀ C_l C_err₀)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hA_cont : Continuous A) (hA_symm : ∀ x, (A x).IsSymm)
    (hA_hol : ∀ x y i j, |A x i j - A y i j| ≤ K_A * dist x y ^ β)
    (ha1 : 1 < a) (hb1 : 1 < b) (hcm : 1 / 2 < c) {α : ℝ≥0} (hα1 : α ≤ 1)
    (hdstep : ∀ q : ℕ, deltaSeq a b (q + 2) ≤ σ * deltaSeq a b (q + 1))
    (hq_prop : ∀ q : ℕ,
      let mu0 := K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) *
        (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q
      let l := σ / (C_l * mu0)
      1 ≤ mu0 ∧ mu0 ≤ lambdaSeq a b c (q + 1) ∧ l ≤ 1 ∧ l ^ β ≤ σ * deltaSeq a b (q + 2) / C_err ∧
      C_l * mu0 / σ ≤ stepFreq mu0 (lambdaSeq a b c (q + 1)) (symDim n) 1 ∧
      mu0 / lambdaSeq a b c (q + 1) ≤
        (σ * deltaSeq a b (q + 2) / (C_err * deltaSeq a b (q + 1))) ^ symDim n)
    (hsum1 : Summable fun q : ℕ ↦ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ))
    (htsum1 : (∑' q : ℕ, K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) ≤ min (Real.sqrt K / 4) (ε / 4))
    (hsum2 : Summable fun q : ℕ ↦
      K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * (lambdaSeq a b c (q + 1)) ^ (α : ℝ))
    {V₀ : EuclideanSpace ℝ (Fin n) → ℝ} {W₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV₀ : ContDiff ℝ 2 V₀) (hW₀ : ContDiff ℝ 2 W₀)
    (hV₀_1 : ∀ x, |V₀ x| ≤ Real.sqrt K / 2 ∧ ‖fderiv ℝ V₀ x‖ ≤ Real.sqrt K / 2 ∧
      ‖W₀ x‖ ≤ Real.sqrt K / 2 ∧ ‖fderiv ℝ W₀ x‖ ≤ Real.sqrt K / 2)
    (hV₀_2 : ∀ x,
      ‖iteratedFDeriv ℝ 2 V₀ x‖ ≤ K * (deltaSeq a b 0) ^ (1 / 2 : ℝ) * lambdaSeq a b c 0 ∧
      ‖iteratedFDeriv ℝ 2 W₀ x‖ ≤ K * (deltaSeq a b 0) ^ (1 / 2 : ℝ) * lambdaSeq a b c 0)
    (hV₀_def : ∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter V₀ x - symGrad W₀ x -
      deltaSeq a b 1 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * deltaSeq a b 1) :
    ∃ (v_lim : EuclideanSpace ℝ (Fin n) → ℝ)
      (w_lim : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContinuousOn v_lim (closure Ω) ∧ ContDiffOn ℝ 1 v_lim Ω ∧
      (∃ M, ∀ x ∈ Ω, ‖v_lim x‖ ≤ M ∧ ‖fderiv ℝ v_lim x‖ ≤ M) ∧
      (∃ Kh : ℝ≥0, HolderOnWith Kh α (fderiv ℝ v_lim) Ω) ∧
      ContinuousOn w_lim (closure Ω) ∧ ContDiffOn ℝ 1 w_lim Ω ∧
      (∃ M, ∀ x ∈ Ω, ‖w_lim x‖ ≤ M ∧ ‖fderiv ℝ w_lim x‖ ≤ M) ∧
      (∃ Kh : ℝ≥0, HolderOnWith Kh α (fderiv ℝ w_lim) Ω) ∧
      (∀ x ∈ closure Ω, |v_lim x - V₀ x| ≤ ε / 4 ∧ ‖w_lim x - W₀ x‖ ≤ ε / 4) ∧
      (∀ x ∈ Ω, A x = (1 / 2 : ℝ) • gradOuter v_lim x + symGrad w_lim x) := by
  classical
  have ha0 : 0 < a := zero_lt_one.trans ha1
  let sumK : ℕ → ℝ := fun q ↦ ∑ k ∈ Finset.range q, K * (deltaSeq a b (k + 1)) ^ (1 / 2 : ℝ)
  let StageOK : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) ×
      (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) → Prop := fun q p ↦
    ContDiff ℝ 2 p.1 ∧ ContDiff ℝ 2 p.2 ∧
    (∀ x, |p.1 x| ≤ Real.sqrt K / 2 + sumK q ∧ ‖fderiv ℝ p.1 x‖ ≤ Real.sqrt K / 2 + sumK q ∧
      ‖p.2 x‖ ≤ Real.sqrt K / 2 + sumK q ∧ ‖fderiv ℝ p.2 x‖ ≤ Real.sqrt K / 2 + sumK q) ∧
    (∀ x, ‖iteratedFDeriv ℝ 2 p.1 x‖ ≤ K * (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q ∧
      ‖iteratedFDeriv ℝ 2 p.2 x‖ ≤ K * (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q) ∧
    (∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter p.1 x - symGrad p.2 x -
      deltaSeq a b (q + 1) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * deltaSeq a b (q + 1))
  let StepOK (q : ℕ) (p p' : (EuclideanSpace ℝ (Fin n) → ℝ) ×
      (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) : Prop :=
    StageOK (q + 1) p' ∧
    (∀ x, |p'.1 x - p.1 x| ≤ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ p'.1 y - p.1 y) x‖ ≤ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) ∧
      ‖p'.2 x - p.2 x‖ ≤ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ p'.2 y - p.2 y) x‖ ≤ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ))
  have hstep_ex : ∀ q (p : {p // StageOK q p}), ∃ p', StepOK q p.1 p' := fun q ⟨⟨Vq, Wq⟩, hq⟩ ↦ by
    rcases hq with ⟨hVq, hWq, hq1, hq2, hqdef⟩
    have hts : sumK q ≤ Real.sqrt K / 4 :=
      (hsum1.sum_le_tsum (Finset.range q) fun k _ ↦
        mul_nonneg hK_pos.le (Real.rpow_nonneg (deltaSeq_pos ha0 b (k + 1)).le _)).trans
        (htsum1.trans (min_le_left _ _))
    have hq1' : ∀ x, |Vq x| ≤ Real.sqrt K ∧ ‖fderiv ℝ Vq x‖ ≤ Real.sqrt K ∧
        ‖Wq x‖ ≤ Real.sqrt K ∧ ‖fderiv ℝ Wq x‖ ≤ Real.sqrt K := fun x ↦ by
      have h := hq1 x; have := Real.sqrt_nonneg K
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rcases hq_prop q with ⟨hm1, hm_lam, hl1, hlβ, hsf, hrN⟩
    obtain ⟨Vq', Wq', hVq', hWq', hdiff, hq2', hqdef'⟩ := hprop K hK β hβ0 hβ1 K_A hKA C_err
      hCerr A hA_cont hA_symm hA_hol (deltaSeq a b q) (deltaSeq a b (q + 1)) (deltaSeq a b (q + 2))
      (lambdaSeq a b c q) (lambdaSeq a b c (q + 1)) (deltaSeq_pos ha0 _ _) (deltaSeq_pos ha0 _ _)
      (deltaSeq_le_one ha1.le (by linarith) _) (deltaSeq_pos ha0 _ _) (hdstep q)
      (lambdaSeq_pos ha0 _ _ _) (lambdaSeq_pos ha0 _ _ _) hm1 hm_lam hl1 hlβ hsf hrN Vq Wq
      hVq hWq hq1' hq2 hqdef
    refine ⟨(Vq', Wq'), ⟨hVq', hWq', fun x ↦ ?_, hq2', hqdef'⟩, hdiff⟩
    have hle_sum : K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) + (Real.sqrt K / 2 + sumK q) ≤
        Real.sqrt K / 2 + sumK (q + 1) := by
      dsimp only [sumK]; rw [Finset.sum_range_succ]; linarith
    exact pair_c1_tri (v := Vq') (w := Wq') (fun _ ↦ by ring) (fun _ ↦ by abel)
      ((hVq'.sub hVq).of_le one_le_two) ((hWq'.sub hWq).of_le one_le_two)
      (hVq.of_le one_le_two) (hWq.of_le one_le_two) (hdiff x) (hq1 x) hle_sum
  let seq : ∀ q : ℕ, {p // StageOK q p} := Nat.rec
    ⟨(V₀, W₀), hV₀, hW₀, fun x ↦ by simp [sumK, hV₀_1 x], hV₀_2, hV₀_def⟩
    fun q p ↦ ⟨(hstep_ex q p).choose, (hstep_ex q p).choose_spec.1⟩
  let V : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ (seq q).1.1
  let W : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q ↦ (seq q).1.2
  have hV_ok : ∀ q, StageOK q (V q, W q) := fun q ↦ (seq q).2
  have hVW_step : ∀ q x, |V (q + 1) x - V q x| ≤ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ V (q + 1) y - V q y) x‖ ≤ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) ∧
      ‖W (q + 1) x - W q x‖ ≤ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ W (q + 1) y - W q y) x‖ ≤ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) :=
    fun q x ↦ (hstep_ex q (seq q)).choose_spec.2 x
  obtain ⟨v_lim, hv_cont, hv_cd, hdv_unif, hv_lim_dist, hv_bdd, hv_hol⟩ :=
    c1alpha_limit_from_bounds hΩ hα1 ha1 hb1 hK_pos hcm hsum1 hsum2 (fun q ↦ (hV_ok q).1)
      (fun x ↦ ⟨(hV₀_1 x).1, (hV₀_1 x).2.1⟩) (fun q x ↦ ((hV_ok q).2.2.2.1 x).1)
      (fun q x ↦ ⟨(hVW_step q x).1, (hVW_step q x).2.1⟩)
  obtain ⟨w_lim, hw_cont, hw_cd, hdw_unif, hw_lim_dist, hw_bdd, hw_hol⟩ :=
    c1alpha_limit_from_bounds hΩ hα1 ha1 hb1 hK_pos hcm hsum1 hsum2 (fun q ↦ (hV_ok q).2.1)
      (fun x ↦ ⟨(hV₀_1 x).2.2.1, (hV₀_1 x).2.2.2⟩) (fun q x ↦ ((hV_ok q).2.2.2.1 x).2)
      (fun q x ↦ ⟨(hVW_step q x).2.2.1, (hVW_step q x).2.2.2⟩)
  have hts_ε := htsum1.trans (min_le_right (Real.sqrt K / 4) (ε / 4))
  refine ⟨v_lim, w_lim, hv_cont, hv_cd, hv_bdd, hv_hol, hw_cont, hw_cd, hw_bdd, hw_hol,
    fun x hx ↦ ⟨(hv_lim_dist x hx).trans hts_ε, (hw_lim_dist x hx).trans hts_ε⟩,
    fun x hx ↦ ?_⟩
  have hfdv_lim := hdv_unif.tendsto_at hx
  have hfdw_lim := hdw_unif.tendsto_at hx
  have hpv : ∀ k, Tendsto (fun q ↦ partialDeriv k (V q) x) atTop (𝓝 (partialDeriv k v_lim x)) :=
    fun k ↦ by
      simpa only [partialDeriv_apply, Function.comp_def, ContinuousLinearMap.apply_apply] using
        ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single k (1 : ℝ))).continuous.continuousAt.tendsto).comp hfdv_lim
  have hpw : ∀ k l, Tendsto (fun q ↦ fderiv ℝ (fun y ↦ W q y k) x (EuclideanSpace.single l 1))
      atTop (𝓝 (fderiv ℝ (fun y ↦ w_lim y k) x (EuclideanSpace.single l 1))) := fun k l ↦ by
    have heq : ∀ q, fderiv ℝ (fun y ↦ W q y k) x (EuclideanSpace.single l 1) =
        (fderiv ℝ (W q) x (EuclideanSpace.single l 1)) k := fun q ↦ by
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) k) ∘ W q) x _ = _
      rw [((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x
        ((hV_ok q).2.1.differentiable (by simp) x).hasFDerivAt).fderiv]; rfl
    have heq_l : fderiv ℝ (fun y ↦ w_lim y k) x (EuclideanSpace.single l 1) =
        (fderiv ℝ w_lim x (EuclideanSpace.single l 1)) k := by
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) k) ∘ w_lim) x _ = _
      rw [((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x
        ((hw_cd.differentiableOn one_ne_zero x hx).differentiableAt
          (hΩ.mem_nhds hx)).hasFDerivAt).fderiv]; rfl
    simp_rw [heq, heq_l]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single l (1 : ℝ))).continuous).continuousAt.tendsto.comp hfdw_lim
  ext i j
  have hmat_lim : Tendsto (fun q ↦ A x i j -
      ((1 / 2 : ℝ) * (partialDeriv i (V q) x * partialDeriv j (V q) x) +
        symGrad (W q) x i j) - deltaSeq a b (q + 1) * (1 : Matrix (Fin n) (Fin n) ℝ) i j)
      atTop (𝓝 (A x i j - ((1 / 2 : ℝ) * (partialDeriv i v_lim x * partialDeriv j v_lim x) +
        symGrad w_lim x i j) - 0)) := by
    have hsym : Tendsto (fun q ↦ symGrad (W q) x i j) atTop (𝓝 (symGrad w_lim x i j)) := by
      simp_rw [symGrad_apply]; exact tendsto_const_nhds.mul ((hpw j i).add (hpw i j))
    have hd_t : Tendsto (fun q ↦ deltaSeq a b (q + 1)) atTop (𝓝 0) :=
      (deltaSeq_tendsto_zero ha1 hb1).comp (tendsto_add_atTop_nat 1)
    have h_prod : Tendsto (fun q ↦ deltaSeq a b (q + 1) * (1 : Matrix (Fin n) (Fin n) ℝ) i j)
        atTop (𝓝 (0 * (1 : Matrix (Fin n) (Fin n) ℝ) i j)) := hd_t.mul tendsto_const_nhds
    rw [zero_mul] at h_prod
    exact (tendsto_const_nhds.sub ((tendsto_const_nhds.mul ((hpv i).mul (hpv j))).add
      hsym)).sub h_prod
  have hzero : |A x i j - ((1 / 2 : ℝ) * (partialDeriv i v_lim x * partialDeriv j v_lim x) +
      symGrad w_lim x i j) - 0| ≤ 0 := by
    have hbound : ∀ q, |A x i j - ((1 / 2 : ℝ) * (partialDeriv i (V q) x *
        partialDeriv j (V q) x) + symGrad (W q) x i j) -
        deltaSeq a b (q + 1) * (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤
        σ * deltaSeq a b (q + 1) := fun q ↦ by
      simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        gradOuter_apply, sub_add_eq_sub_sub] using (hV_ok q).2.2.2.2 x i j
    have hrhs : Tendsto (fun q ↦ σ * deltaSeq a b (q + 1)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((deltaSeq_tendsto_zero ha1 hb1).comp
        (tendsto_add_atTop_nat 1))
    exact le_of_tendsto_of_tendsto hmat_lim.abs hrhs (Eventually.of_forall hbound)
  have := abs_nonpos_iff.mp hzero
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gradOuter_apply]; linarith

/-- **Theorem 3.1 (`\label{thm1}`, Lewicka)**: $C^{1,\alpha}$ convex integration theorem on a
bounded open domain $\Omega \subset \mathbb{R}^n$. Given $v^b \in C^1(\overline{\Omega})$,
$w^b \in C^1(\overline{\Omega}, \mathbb{R}^n)$, symmetric $A \in C^{0,\beta}(\overline{\Omega},
\mathbb{S}^n)$ satisfying $A - \frac{1}{2}\nabla v^b \otimes \nabla v^b - \mathrm{sym}\,\nabla w^b
\ge \bar{\tau}\,I$ on $\overline{\Omega}$ for $\bar{\tau} > 0$, $\epsilon > 0$, and
$0 < \alpha < \min\{\frac{\beta}{2}, \frac{1}{1 + n + n^2}\}$, there exist $v \in
C^{1,\alpha}(\overline{\Omega})$ and $w \in C^{1,\alpha}(\overline{\Omega}, \mathbb{R}^n)$
$\epsilon$-close to $(v^b, w^b)$ in $C^0(\overline{\Omega})$ solving $A = \frac{1}{2}\nabla v
\otimes \nabla v + \mathrm{sym}\,\nabla w$ in $\Omega$. -/
theorem thm1 {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {vb : EuclideanSpace ℝ (Fin n) → ℝ}
    {wb : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hvb : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 1 vb U)
    (hwb : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 1 wb U)
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hA_symm : ∀ x ∈ closure Ω, (A x).IsSymm)
    (hA_hol : ∃ K_A : ℝ≥0, ∀ i j, HolderOnWith K_A β (fun x ↦ A x i j) (closure Ω))
    {τbar : ℝ} (hτ : 0 < τbar)
    (hDb : ∀ x ∈ closure Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      τbar * ‖ξ‖ ^ 2 ≤
        dotProduct ξ ((A x - (1 / 2 : ℝ) • gradOuter vb x - symGrad wb x) *ᵥ ξ))
    {ε : ℝ} (hε : 0 < ε)
    {α : ℝ≥0} (hα0 : 0 < α)
    (hα : (α : ℝ) < min ((β : ℝ) / 2) (1 / (1 + (n : ℝ) + (n : ℝ) ^ 2))) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ)
      (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsC1AlphaOn Ω α v ∧
      IsC1AlphaVecOn Ω α w ∧
      (∀ x ∈ closure Ω, |v x - vb x| ≤ ε ∧ ‖w x - wb x‖ ≤ ε) ∧
      (∀ x ∈ Ω, A x = (1 / 2 : ℝ) • gradOuter v x + symGrad w x) := by
  classical
  by_cases hΩ_ne : Ω.Nonempty
  · obtain ⟨σ, K₀, C_l, C_err₀, hσ0, hσ, hK₀, hCl, hCerr₀, hprop⟩ := prop1 hn
    obtain ⟨v_sm, w_sm, A_glob, K_Ag, R_B, M_D, -, hMD, hv_sm_cd, hw_sm_cd, h_out, hsm_close,
      hAg_eq, hAg_symm, hAg_hol, hD_glob⟩ := smooth_reg_and_extension hn hΩ_ne hΩ_bdd hvb hwb hβ0
      hβ1 hA_symm hA_hol hτ hDb hε
    let s : ℝ := max 1 (Real.sqrt (8 / τbar))
    have hs1 : 1 ≤ s := le_max_left _ _; have hs0 : 0 < s := zero_lt_one.trans_le hs1
    have hs_sq : 8 / τbar ≤ s ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ 8 / τbar by positivity)
      exact this ▸ pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
    let v_s : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ s * v_sm x
    let w_s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ (s ^ 2) • w_sm x
    let A_s : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦ (s ^ 2) • A_glob x
    let K_As : ℝ≥0 := K_Ag * ‖s ^ 2‖₊
    have hv_s_cd : ContDiff ℝ ∞ v_s := contDiff_const.mul hv_sm_cd
    have hw_s_cd : ContDiff ℝ ∞ w_s := hw_sm_cd.const_smul (s ^ 2)
    have hAs_hol : ∀ i j, HolderWith K_As β (fun x ↦ A_s x i j) := fun i j ↦
      holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ by
        have h1 := (hAg_hol i j).dist_le x y
        rw [Real.dist_eq] at h1 ⊢
        calc |A_s x i j - A_s y i j| = s ^ 2 * |A_glob x i j - A_glob y i j| := by
              simp only [A_s, Matrix.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
                abs_of_nonneg (sq_nonneg s)]
          _ ≤ s ^ 2 * ((K_Ag : ℝ) * dist x y ^ (β : ℝ)) := by gcongr
          _ = (K_As : ℝ) * dist x y ^ (β : ℝ) := by
              simp only [K_As, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
                abs_of_nonneg (sq_nonneg s)]; ring)
    have hAs_hol' : ∀ x y i j, |A_s x i j - A_s y i j| ≤ (K_As : ℝ) * dist x y ^ (β : ℝ) :=
      fun x y i j ↦ by simpa [Real.dist_eq] using (hAs_hol i j).dist_le x y
    have hDs : ∀ x (ξ : EuclideanSpace ℝ (Fin n)), 2 * ‖ξ‖ ^ 2 ≤ dotProduct ξ ((A_s x -
          (1 / 2 : ℝ) • gradOuter v_s x - symGrad w_s x) *ᵥ ξ) ∧
        dotProduct ξ ((A_s x - (1 / 2 : ℝ) • gradOuter v_s x - symGrad w_s x) *ᵥ ξ) ≤
          (s ^ 2 * M_D) * ‖ξ‖ ^ 2 := fun x ξ ↦ by
      have hDeq : A_s x - (1 / 2 : ℝ) • gradOuter v_s x - symGrad w_s x =
          (s ^ 2) • (A_glob x - (1 / 2 : ℝ) • gradOuter v_sm x - symGrad w_sm x) := by
        dsimp only [A_s, v_s, w_s]
        rw [show (fun x ↦ s * v_sm x) = s • v_sm from rfl,
          show (fun x ↦ (s ^ 2) • w_sm x) = (s ^ 2) • w_sm from rfl, gradOuter_smul, symGrad_smul]
        ext i j; simp; ring
      rw [hDeq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hd := hD_glob x ξ
      have hlow : 2 ≤ s ^ 2 * (τbar / 4) := by
        have := mul_le_mul_of_nonneg_right hs_sq (by positivity : 0 ≤ τbar / 4)
        exact le_trans (by field_simp [hτ.ne']; norm_num) this
      exact ⟨(mul_le_mul_of_nonneg_right hlow (sq_nonneg ‖ξ‖)).trans (by nlinarith [hd.1]),
        (mul_le_mul_of_nonneg_left hd.2 (sq_nonneg s)).trans_eq (by ring)⟩
    let M_Ds := s ^ 2 * M_D; have hMDs : 0 < M_Ds := by positivity
    obtain ⟨N_1, lamStar_1, LamStar_1, ξ_1, d_1, hN1, hlam1_nn, hLam1, hξ1, hd1, hdec1⟩ :=
      exists_compact_rankOne_decomp hn (lam := 1 / 2) (Lam := M_Ds + 1) (by norm_num) (by linarith)
    have hvs_out : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_B, v_s x = 0 :=
      fun x hx ↦ by simp [v_s, (h_out x hx).1]
    have hws_out : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_B, w_s x = 0 :=
      fun x hx ↦ by simp [w_s, (h_out x hx).2.1]
    obtain ⟨Mv, hMv_nn, hbv⟩ :=
      exists_global_d_bounds_of_const (hv_s_cd.of_le (by simp) : ContDiff ℝ (3 : ℕ) v_s) hvs_out
    obtain ⟨Mw, hMw_nn, hbw⟩ :=
      exists_global_d_bounds_of_const (hw_s_cd.of_le (by simp) : ContDiff ℝ (2 : ℕ) w_s) hws_out
    let α₀ := max 1 LamStar_1; let B1 := Mv 1 + 4 * (N_1 : ℝ) * α₀
    let B2 := Mv 2 + 48 * (N_1 : ℝ) * α₀; let Bw1 := 2 * (2 * α₀ * B1 + α₀ * B2 + 2 * α₀ ^ 2)
    let B_vw := max (max (Mv 0 + 1) (Mv 1 + (N_1 : ℝ) * (4 * α₀)))
      (max (Mw 0 + 1) (Mw 1 + (N_1 : ℝ) * Bw1))
    let K := max K₀ (4 * B_vw) ^ 2
    have hK : K₀ ≤ K := (le_max_left _ _).trans (le_self_pow₀ (hK₀.le.trans (le_max_left _ _))
      (by decide))
    have hK_vw : 4 * B_vw ≤ Real.sqrt K := (le_max_right _ _).trans (Real.le_sqrt_of_sq_le le_rfl)
    let C_err := C_err₀ * (1 + (K_As : ℝ))
    have hCerr : 1 ≤ C_err := one_le_mul_of_one_le_of_one_le hCerr₀ (by linarith [K_As.coe_nonneg])
    have hN_pos := symDim_pos hn
    have h2N : (2 : ℝ) * (symDim n : ℝ) = (n : ℝ) + (n : ℝ) ^ 2 := by
      have h2 : 2 * symDim n = n * (n + 1) := by
        rw [symDim_def]; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      have h2r : (2 : ℝ) * (symDim n : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast h2
      linarith
    have hα_lim : max (1 / (β : ℝ)) ((symDim n : ℝ) + 1 / 2) < 1 / (2 * (α : ℝ)) := by
      have hαβ : (α : ℝ) < (β : ℝ) / 2 := hα.trans_le (min_le_left _ _)
      have hαN : (α : ℝ) < 1 / (1 + 2 * (symDim n : ℝ)) := by
        simpa [h2N, add_assoc] using hα.trans_le (min_le_right _ _)
      refine max_lt ((div_lt_div_iff₀ (NNReal.coe_pos.mpr hβ0) (by positivity)).mpr
        (by linarith)) ?_
      have := (lt_div_iff₀ (by positivity)).mp hαN
      rw [lt_div_iff₀ (by positivity)]; linarith
    let cLow := max (1 / (β : ℝ)) ((symDim n : ℝ) + 1 / 2)
    let γ := (2 * cLow + 1 / (2 * (α : ℝ))) / 3
    let c := (cLow + 2 * (1 / (2 * (α : ℝ)))) / 3
    have hγ_β : 1 / (β : ℝ) < γ :=
      (le_max_left (1 / (β : ℝ)) ((symDim n : ℝ) + 1 / 2)).trans_lt (by dsimp [γ]; linarith)
    have hγ_N : (symDim n : ℝ) + 1 / 2 < γ :=
      (le_max_right (1 / (β : ℝ)) ((symDim n : ℝ) + 1 / 2)).trans_lt (by dsimp [γ]; linarith)
    have hγ_c : γ < c := by dsimp [γ, c]; linarith
    have hc_α : c * (α : ℝ) < 1 / 2 := by
      have hc_lt : c < 1 / (2 * (α : ℝ)) := by dsimp [c]; linarith
      linarith [(lt_div_iff₀ (by positivity)).mp hc_lt]
    have hθN : 0 < (γ - 1 / 2 : ℝ) - (symDim n : ℝ) := by linarith
    let r_N := (σ ^ (symDim n) / (K * C_err ^ (symDim n))) ^ (1 / ((γ - 1 / 2 : ℝ) - symDim n))
    let m_ε := min (Real.sqrt K / 4) (ε / 4)
    let r := min (min (1 / 16 : ℝ) (min σ (1 / C_l))) (min r_N ((m_ε / (2 * K)) ^ (2 : ℕ)))
    have hK_pos : 0 < K := lt_of_lt_of_le (by linarith) hK
    have hr0 : 0 < r := by positivity
    have hr16 : r ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
    have hrσ : r ≤ σ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrCl : r ≤ 1 / C_l := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hr_N : K * r ^ (γ - 1 / 2 : ℝ) ≤ (σ * r / C_err) ^ symDim n := by
      have h1 : r ^ ((γ - 1 / 2 : ℝ) - symDim n) ≤ σ ^ symDim n / (K * C_err ^ symDim n) := by
        calc r ^ ((γ - 1 / 2 : ℝ) - symDim n) ≤ r_N ^ ((γ - 1 / 2 : ℝ) - symDim n) :=
              Real.rpow_le_rpow hr0.le ((min_le_right _ _).trans (min_le_left _ _)) hθN.le
          _ = σ ^ symDim n / (K * C_err ^ symDim n) := by
              dsimp [r_N]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθN.ne',
                Real.rpow_one]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK_pos.le (pow_nonneg hr0.le (symDim n)))
      have h3 : K * r ^ (symDim n) * r ^ ((γ - 1 / 2 : ℝ) - symDim n) =
          K * r ^ (γ - 1 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_natCast r (symDim n), ← Real.rpow_add hr0]; congr 2; ring
      rw [h3] at h2; refine h2.trans_eq ?_
      rw [div_pow, mul_pow, mul_pow]; field_simp [hK_pos.ne']
    have hr_eps : 2 * K * r ^ (1 / 2 : ℝ) ≤ min (Real.sqrt K / 4) (ε / 4) := by
      have h1 : r ≤ (m_ε / (2 * K)) ^ (2 : ℕ) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := Real.rpow_le_rpow hr0.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h212 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [← Real.rpow_natCast (m_ε / (2 * K)) 2, ← Real.rpow_mul (by positivity), h212,
        Real.rpow_one] at h2
      calc 2 * K * r ^ (1 / 2 : ℝ) ≤ 2 * K * (m_ε / (2 * K)) := by gcongr
        _ = m_ε := by field_simp [hK_pos.ne']
    obtain ⟨v_bar, w_bar, M_2, hv_bar_cd, hw_bar_cd, hM2_ge1, hbar_close, hbar_dv, hbar_dw,
      hbar_d2, hbar_def⟩ := step1_prepare hn hβ0 R_B M_Ds (s ^ 2 * (τbar / 4)) hv_s_cd hw_s_cd
      (fun x hx ↦ ⟨hvs_out x hx, hws_out x hx, by simp [(h_out x hx).2.2, smul_smul]⟩)
      (fun x ↦ (hAg_symm x).smul _) hAs_hol hDs hN1 hξ1 hd1
      (fun D hs hd ↦ let ⟨h1, h2⟩ := hdec1 D hs hd
        ⟨fun k ↦ ⟨hlam1_nn.trans (h1 k).1, (h1 k).2⟩, h2⟩)
      (hMv_nn 1) (hMv_nn 2) (hMv_nn 3) (hMw_nn 2)
      (fun x ↦ by simpa [norm_iteratedFDeriv_one] using hbv 1 (by decide) x)
      (hbv 2 (by decide)) (hbv 3 (by decide)) (hbw 2 (by decide)) hσ0 hr0 hr16 hε
    let Λ₀ := max M_2 ((σ / (C_l * K)) * (C_err / (σ ^ 2 * r ^ 2)) ^ ((β : ℝ)⁻¹))
    have hΛ₀_ge1 : 1 ≤ Λ₀ := hM2_ge1.trans (le_max_left _ _)
    have hΛ₀_β : (σ / (C_l * K * Λ₀)) ^ (β : ℝ) ≤ σ ^ 2 * r ^ 2 / C_err := by
      have hΛ_ge : (σ / (C_l * K)) * (C_err / (σ ^ 2 * r ^ 2)) ^ ((β : ℝ)⁻¹) ≤ Λ₀ :=
        le_max_right _ _
      have h1 : σ / (C_l * K * Λ₀) ≤ (σ ^ 2 * r ^ 2 / C_err) ^ ((β : ℝ)⁻¹) := by
        rw [show C_l * K * Λ₀ = (C_l * K) * Λ₀ by ring, div_mul_eq_div_div, div_le_iff₀
          (by positivity), show (σ ^ 2 * r ^ 2 / C_err) ^ ((β : ℝ)⁻¹) =
            ((C_err / (σ ^ 2 * r ^ 2)) ^ ((β : ℝ)⁻¹))⁻¹ by
          rw [← Real.rpow_neg (by positivity), ← inv_div,
            Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]]
        calc σ / (C_l * K) = ((σ / (C_l * K)) * (C_err / (σ ^ 2 * r ^ 2)) ^ ((β : ℝ)⁻¹)) *
              ((C_err / (σ ^ 2 * r ^ 2)) ^ ((β : ℝ)⁻¹))⁻¹ := by
              rw [mul_inv_cancel_right₀ (Real.rpow_pos_of_pos (by positivity) _).ne']
          _ ≤ Λ₀ * ((C_err / (σ ^ 2 * r ^ 2)) ^ ((β : ℝ)⁻¹))⁻¹ := by gcongr
          _ = _ := mul_comm _ _
      have h2 := Real.rpow_le_rpow (by positivity) h1 β.coe_nonneg
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.mpr hβ0).ne',
        Real.rpow_one] at h2
    let M_pre := K * r ^ (-(1 / 2 : ℝ)) * Λ₀
    let C_pre := min ((σ ^ 2 * r / C_err) ^ symDim n) ((σ / C_l) ^ symDim n)
    obtain ⟨a, b, ha1, hb1, -, hbc, hd1_sr, hd1_d0, hdstep, hpre_M, hq_prop, hsum1, htsum1,
      hsum2⟩ := exists_params_thm1 hN_pos (NNReal.coe_pos.mpr hβ0) hσ0 hσ (hK₀.le.trans hK) hCerr
      hCl hε hr0 (hr16.trans (by norm_num)) hγ_β hγ_N hγ_c hc_α (by positivity : 0 < M_pre)
      (by positivity : 0 < C_pre)
    have hvw_1 : ∀ x, |v_bar x| ≤ Real.sqrt K / 4 ∧ ‖fderiv ℝ v_bar x‖ ≤ Real.sqrt K / 4 ∧
        ‖w_bar x‖ ≤ Real.sqrt K / 4 ∧ ‖fderiv ℝ w_bar x‖ ≤ Real.sqrt K / 4 := fun x ↦ by
      have hv0 : |v_s x| ≤ Mv 0 := by simpa [norm_iteratedFDeriv_zero] using hbv 0 (by decide) x
      have hw0 : ‖w_s x‖ ≤ Mw 0 := by simpa [norm_iteratedFDeriv_zero] using hbw 0 (by decide) x
      have hbv1' : ‖fderiv ℝ v_s x‖ ≤ Mv 1 := by
        simpa [norm_iteratedFDeriv_one] using hbv 1 (by decide) x
      have hbw1' : ‖fderiv ℝ w_s x‖ ≤ Mw 1 := by
        simpa [norm_iteratedFDeriv_one] using hbw 1 (by decide) x
      have h1 : Mv 0 + 1 ≤ Real.sqrt K / 4 := ((le_max_left _ _).trans (le_max_left _ _)).trans
        ((le_div_iff₀ (by norm_num)).mpr (by linarith [hK_vw]))
      have h2 : Mv 1 + (N_1 : ℝ) * (4 * α₀) ≤ Real.sqrt K / 4 :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans
          ((le_div_iff₀ (by norm_num)).mpr (by linarith [hK_vw]))
      have h3 : Mw 0 + 1 ≤ Real.sqrt K / 4 := ((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_div_iff₀ (by norm_num)).mpr (by linarith [hK_vw]))
      have h4 : Mw 1 + (N_1 : ℝ) * Bw1 ≤ Real.sqrt K / 4 :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans
          ((le_div_iff₀ (by norm_num)).mpr (by linarith [hK_vw]))
      have hdv : v_bar = (fun y ↦ v_bar y - v_s y) + v_s := funext fun y ↦ by simp
      have hdw : w_bar = (fun y ↦ w_bar y - w_s y) + w_s := funext fun y ↦ by simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show v_bar x = (v_bar x - v_s x) + v_s x by ring]
        exact (abs_add_le _ _).trans (by linarith [(hbar_close x).1.trans (min_le_left _ _), hv0])
      · rw [hdv, fderiv_add ((hv_bar_cd.sub (hv_s_cd.of_le (by simp))).differentiable (by simp) x)
          (hv_s_cd.differentiable (by simp) x)]
        exact (norm_add_le _ _).trans (by linarith [hbar_dv x, hbv1'])
      · rw [show w_bar x = (w_bar x - w_s x) + w_s x by abel]
        exact (norm_add_le _ _).trans (by linarith [(hbar_close x).2.trans (min_le_left _ _), hw0])
      · rw [hdw, fderiv_add ((hw_bar_cd.sub (hw_s_cd.of_le (by simp))).differentiable (by simp) x)
          (hw_s_cd.differentiable (by simp) x)]
        exact (norm_add_le _ _).trans (by linarith [hbar_dw x, hbw1'])
    have hAs_cont : Continuous A_s := continuous_matrix fun i j ↦ (hAs_hol i j).continuous hβ0
    have hAs_symm : ∀ x, (A_s x).IsSymm := fun x ↦ (hAg_symm x).smul _
    obtain ⟨V₀, W₀, hV₀, hW₀, hV₀_1, hV₀_2, hV₀_def, hV₀_close⟩ :=
      pre_iter_prop1 hn hσ0 hσ hK₀ hK hCl hCerr₀ le_rfl (NNReal.coe_pos.mpr hβ0) hβ1
        K_As.coe_nonneg hprop hAs_cont hAs_symm hAs_hol' hr0 hr16 hrσ hrCl hγ_β hΛ₀_ge1 hΛ₀_β hr_N
        ha1 hb1 hbc hε hd1_sr hd1_d0 hpre_M hr_eps hv_bar_cd hw_bar_cd hvw_1
        (fun x ↦ ⟨(hbar_d2 x).1.trans (le_max_left _ _), (hbar_d2 x).2.trans (le_max_left _ _)⟩)
        hbar_def
    have hα1 : α ≤ 1 := by
      have : (α : ℝ) < 1 / 2 :=
        by linarith [hα.trans_le (min_le_left _ _), show (β : ℝ) ≤ 1 from hβ1]
      exact mod_cast (show (α : ℝ) ≤ 1 by linarith)
    have hcm : 1 / 2 < c := by linarith [hγ_N.trans hγ_c]
    obtain ⟨v_lim, w_lim, hv_cont, hv_cd, hv_bdd, hv_hol, hw_cont, hw_cd, hw_bdd, hw_hol,
      hvw_close, hAs_eq⟩ := thm1_iter_limit hΩ_open hK hK_pos (NNReal.coe_pos.mpr hβ0) hβ1
      K_As.coe_nonneg le_rfl hprop hAs_cont hAs_symm hAs_hol' ha1 hb1 hcm hα1 hdstep hq_prop
      hsum1 htsum1 hsum2 hV₀ hW₀ hV₀_1 hV₀_2 hV₀_def
    refine ⟨s⁻¹ • v_lim, (s ^ 2)⁻¹ • w_lim,
      (isC1AlphaOn_iff _ _ _).mpr
        (isC1Alpha_const_smul hΩ_open hα0 s⁻¹ (by positivity) hv_cont hv_cd hv_bdd hv_hol),
      (isC1AlphaVecOn_iff _ _ _).mpr
        (isC1Alpha_const_smul hΩ_open hα0 (s ^ 2)⁻¹ (by positivity) hw_cont hw_cd hw_bdd hw_hol),
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hv_err : |v_lim x - v_s x| ≤ 3 * (ε / 4) := by
        have h1 : |v_lim x - V₀ x| ≤ ε / 4 := (hvw_close x hx).1
        have h2 : |V₀ x - v_bar x| ≤ ε / 4 := (hV₀_close x).1
        have h3 : |v_bar x - v_s x| ≤ ε / 4 := (hbar_close x).1.trans (min_le_right _ _)
        rw [show v_lim x - v_s x = (v_lim x - V₀ x) + (V₀ x - v_bar x) + (v_bar x - v_s x) by ring]
        linarith [abs_add_le ((v_lim x - V₀ x) + (V₀ x - v_bar x)) (v_bar x - v_s x),
          abs_add_le (v_lim x - V₀ x) (V₀ x - v_bar x)]
      have hw_err : ‖w_lim x - w_s x‖ ≤ 3 * (ε / 4) := by
        have h1 : ‖w_lim x - W₀ x‖ ≤ ε / 4 := (hvw_close x hx).2
        have h2 : ‖W₀ x - w_bar x‖ ≤ ε / 4 := (hV₀_close x).2
        have h3 : ‖w_bar x - w_s x‖ ≤ ε / 4 := (hbar_close x).2.trans (min_le_right _ _)
        rw [show w_lim x - w_s x = (w_lim x - W₀ x) + (W₀ x - w_bar x) + (w_bar x - w_s x) by abel]
        exact (norm_add_le _ _).trans (by linarith [norm_add_le (w_lim x - W₀ x) (W₀ x - w_bar x)])
      have hv_tot : |(s⁻¹ • v_lim) x - vb x| ≤ ε := by
        have heq : (s⁻¹ • v_lim) x - vb x = s⁻¹ * (v_lim x - v_s x) + (v_sm x - vb x) := by
          simp only [Pi.smul_apply, smul_eq_mul, v_s]; field_simp [hs0.ne']; ring
        rw [heq]
        have hmul := mul_le_mul (inv_le_one_of_one_le₀ hs1) hv_err (abs_nonneg _) zero_le_one
        have habs : |s⁻¹ * (v_lim x - v_s x)| ≤ 3 * (ε / 4) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hs0)]; linarith
        linarith [abs_add_le (s⁻¹ * (v_lim x - v_s x)) (v_sm x - vb x), (hsm_close x hx).1]
      have hw_tot : ‖((s ^ 2)⁻¹ • w_lim) x - wb x‖ ≤ ε := by
        have heq : ((s ^ 2)⁻¹ • w_lim) x - wb x =
            (s ^ 2)⁻¹ • (w_lim x - w_s x) + (w_sm x - wb x) := by
          simp [w_s, smul_sub, smul_smul, inv_mul_cancel₀ (sq_pos_of_pos hs0).ne']
        rw [heq]
        have h1 : ‖(s ^ 2)⁻¹ • (w_lim x - w_s x)‖ ≤ 3 * (ε / 4) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs0))]
          exact (mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ hs1 (n := 2))) hw_err
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith [norm_add_le ((s ^ 2)⁻¹ • (w_lim x - w_s x)) (w_sm x - wb x), (hsm_close x hx).2]
      exact ⟨hv_tot, hw_tot⟩
    · have hA_eq : A x = (s ^ 2)⁻¹ • A_s x := by
        rw [← hAg_eq x (subset_closure hx)]; dsimp only [A_s]
        rw [smul_smul, inv_mul_cancel₀ (sq_pos_of_pos hs0).ne', one_smul]
      rw [hA_eq, hAs_eq x hx, gradOuter_smul, symGrad_smul, smul_add, smul_smul, smul_smul,
        show (s ^ 2)⁻¹ * (1 / 2 : ℝ) = (1 / 2 : ℝ) * (s⁻¹) ^ 2 by ring]
  · rw [Set.not_nonempty_iff_eq_empty] at hΩ_ne
    refine ⟨vb, wb, ?_, ?_, fun x hx ↦ by simp [hΩ_ne] at hx, fun x hx ↦ by simp [hΩ_ne] at hx⟩
    · rw [isC1AlphaOn_iff, hΩ_ne, closure_empty]
      exact ⟨continuousOn_empty _, contDiffOn_empty,
        HolderOnWith.uniformContinuousOn
          (fun _ hx ↦ hx.elim : HolderOnWith 0 α (fderiv ℝ vb) ∅) hα0,
        ⟨0, fun _ hx ↦ hx.elim⟩, ⟨0, fun _ hx ↦ hx.elim⟩⟩
    · rw [isC1AlphaVecOn_iff, hΩ_ne, closure_empty]
      exact ⟨continuousOn_empty _, contDiffOn_empty,
        HolderOnWith.uniformContinuousOn
          (fun _ hx ↦ hx.elim : HolderOnWith 0 α (fderiv ℝ wb) ∅) hα0,
        ⟨0, fun _ hx ↦ hx.elim⟩, ⟨0, fun _ hx ↦ hx.elim⟩⟩

/-- **Interior $C^{1,\alpha}(\overline{\Omega})$ very weak solutions** (Section 3, Parts 1–2 of
`arXiv:2403.09356`): on any bounded $C^{2,\kappa}$ domain $\Omega \subset \mathbb{R}^n$
($n \ge 2$), for any $f \in C^{0,\kappa}(\overline{\Omega})$, $v^b \in C^1(\overline{\Omega})$,
$\varepsilon > 0$, and $0 \le \alpha < \frac{1}{1 + n + n^2}$, there exists a very weak solution
$v \in C^{1,\alpha}(\overline{\Omega})$ of $\sigma_2(\nabla^2 v) = f$ in $\Omega$ satisfying
$\|v - v^b\|_{C^0(\overline{\Omega})} \le \varepsilon$. -/
theorem exists_c1alpha_veryWeakSolution {n : ℕ} (hn : 2 ≤ n)
    {κ : ℝ≥0} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsC2AlphaDomain (by omega) Ω κ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_hol : ∃ Kf : ℝ≥0, HolderOnWith Kf κ f (closure Ω))
    {vb : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvb : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 1 vb U)
    {ε : ℝ} (hε : 0 < ε)
    {α : ℝ≥0} (hα : (α : ℝ) < 1 / (1 + (n : ℝ) + (n : ℝ) ^ 2)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      IsVeryWeakSolution ⟨Ω, hΩ.isOpen⟩ f v ∧
      IsC1AlphaOn Ω α v ∧
      (∀ x ∈ closure Ω, |v x - vb x| ≤ ε) := by
  classical
  rcases hf_hol with ⟨Kf, hf_hol⟩
  obtain ⟨Mf0, hMf0⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn (hf_hol.continuousOn hκ0)
  let Mh := max (Kf : ℝ) Mf0
  have hMh0 : 0 ≤ Mh := le_trans Kf.coe_nonneg (le_max_left _ _)
  have hf_bdd : ∀ x ∈ Ω, |f x| ≤ Mh := fun x hx ↦
    (show |f x| ≤ Mf0 by simpa [Real.norm_eq_abs] using hMf0 x (subset_closure hx)).trans
      (le_max_right _ _)
  have hf_hol' : HolderOnWith Mh.toNNReal κ f Ω :=
    (hf_hol.mono subset_closure).mono_const (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMh0]; exact le_max_left _ _)
  obtain ⟨ψ, hψ_cont, hψ_cd, ⟨Mψ, hMψ, hψ_bnd⟩, -, hψ_eq, -⟩ :=
    exists_poisson_c2alpha_solution hn hκ0 hκ1 hΩ hMh0 hf_bdd hf_hol'
  obtain ⟨C_lip, -, hlip_of⟩ := TauCeti.PDE.exists_lipschitzOnWith_of_contDiffOn_one hΩ
  have hψ_hol1 : HolderOnWith (C_lip * Mψ).toNNReal (1 : ℝ≥0) ψ (closure Ω) :=
    ((hlip_of (by linarith) (hψ_cd.of_le one_le_two) (fun x hx ↦ (hψ_bnd x hx).1)
      (fun x hx ↦ (hψ_bnd x hx).2.1)).closure hψ_cont).holderOnWith
  obtain ⟨Bψ, hBψ⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hψ_cont
  rcases hvb with ⟨Uv, hUv_open, hUv_sub, hvb_cd⟩
  have hgo_cont : ContinuousOn (fun x ↦ toEntryFun (gradOuter vb x)) (closure Ω) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      simp only [toEntryFun_apply, gradOuter_apply]
      exact ((continuousOn_partialDeriv hUv_open hvb_cd i).mul
        (continuousOn_partialDeriv hUv_open hvb_cd j)).mono hUv_sub
  obtain ⟨Bvb, hBvb⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hgo_cont
  let τ := max 1 (max 0 Bψ + (n : ℝ) ^ 2 * (1 / 2 * max 0 Bvb) + 1)
  let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦ (ψ x + τ) • 1
  have hA_hol : ∀ i j, HolderOnWith (C_lip * Mψ).toNNReal (1 : ℝ≥0) (fun x ↦ A x i j) (closure Ω) :=
    fun i j ↦ HolderOnWith.of_dist_le fun x hx y hy ↦ by
      by_cases hij : i = j
      · subst hij; simpa [A, Real.dist_eq] using hψ_hol1.dist_le hx hy
      · simp only [A, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
          dist_self]; positivity
  have hDb : ∀ x ∈ closure Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      1 * ‖ξ‖ ^ 2 ≤ dotProduct ξ ((A x - (1 / 2 : ℝ) • gradOuter vb x - symGrad 0 x) *ᵥ ξ) :=
    fun x hx ξ ↦ by
      have hψ_b : |ψ x| ≤ max 0 Bψ :=
        (show |ψ x| ≤ Bψ by simpa [Real.norm_eq_abs] using hBψ x hx).trans (le_max_right _ _)
      have hgo_b : ∀ i j, |((1 / 2 : ℝ) • gradOuter vb x) i j| ≤ 1 / 2 * max 0 Bvb := fun i j ↦ by
        have h1 := (norm_le_pi_norm (toEntryFun (gradOuter vb x) i) j).trans
          (norm_le_pi_norm (toEntryFun (gradOuter vb x)) i)
        rw [toEntryFun_apply, Real.norm_eq_abs] at h1
        simp only [Matrix.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left ((h1.trans (hBvb x hx)).trans (le_max_right _ _))
          (by norm_num)
      have hsg0 : symGrad (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0 := by
        ext i j; simp [symGrad_apply]
      have hquad := abs_dotProduct_mulVec_le ((1 / 2 : ℝ) • gradOuter vb x) (by positivity) hgo_b ξ
      rw [hsg0, sub_zero, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        show dotProduct ξ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ ξ) = ‖ξ‖ ^ 2 by
          rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq],
        smul_eq_mul]
      have hτ_ge : max 0 Bψ + (n : ℝ) ^ 2 * (1 / 2 * max 0 Bvb) + 1 ≤ τ := le_max_right _ _
      have hlow : 1 ≤ ψ x + τ - (n : ℝ) ^ 2 * (1 / 2 * max 0 Bvb) := by
        linarith [(abs_le.mp hψ_b).1]
      nlinarith [sq_nonneg ‖ξ‖, (abs_le.mp hquad).2]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden_pos : 0 < 1 + (n : ℝ) + (n : ℝ) ^ 2 := by positivity
  let α_def : ℝ≥0 := ⟨1 / (2 * (1 + (n : ℝ) + (n : ℝ) ^ 2)), by positivity⟩
  let α' : ℝ≥0 := if 0 < α then α else α_def
  have hα'0 : 0 < α' := by
    dsimp [α']; split_ifs with h0
    · exact h0
    · exact NNReal.coe_pos.mp (by change 0 < 1 / (2 * (1 + (n : ℝ) + (n : ℝ) ^ 2)); positivity)
  have hα'_lt : (α' : ℝ) < min ((1 : ℝ≥0) / 2 : ℝ) (1 / (1 + (n : ℝ) + (n : ℝ) ^ 2)) := by
    have hlt_main : (α' : ℝ) < 1 / (1 + (n : ℝ) + (n : ℝ) ^ 2) := by
      dsimp [α']; split_ifs with h0
      exacts [hα, div_lt_div_of_pos_left zero_lt_one hden_pos (by linarith)]
    exact lt_min (hlt_main.trans_le (one_div_le_one_div_of_le (by norm_num) (by nlinarith)))
      hlt_main
  obtain ⟨v, w, hv_c1a, hw_c1a, hvw_close, hvw_dec⟩ := thm1 (by omega : 0 < n) hΩ.isOpen
    hΩ.isBounded ⟨Uv, hUv_open, hUv_sub, hvb_cd⟩
      ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    zero_lt_one le_rfl (fun x _ ↦ Matrix.isSymm_one.smul _) ⟨_, hA_hol⟩ zero_lt_one hDb hε hα'0
    hα'_lt
  rw [isC1AlphaOn_iff] at hv_c1a; rw [isC1AlphaVecOn_iff] at hw_c1a
  rcases hv_c1a with ⟨hvc, hvcd, hv_uc, ⟨M, hMb⟩, ⟨Kh, hKh⟩⟩
  have hv_c1 : IsC1AlphaOn Ω α v := by
    rw [isC1AlphaOn_iff]; refine ⟨hvc, hvcd, hv_uc, ⟨M, hMb⟩, ?_⟩
    by_cases h0 : α = 0
    · subst h0; refine ⟨(2 * max 0 M).toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
      rw [NNReal.coe_zero, Real.rpow_zero, mul_one, Real.coe_toNNReal _ (by positivity),
        dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [(hMb x hx).2, (hMb y hy).2, le_max_right 0 M])
    · exact ⟨Kh, (by simp [α', pos_iff_ne_zero.mpr h0] : α = α') ▸ hKh⟩
  have hψτ_cd : ContDiffOn ℝ 2 (fun y ↦ ψ y + τ) Ω := hψ_cd.add contDiffOn_const
  have hψτ_eq : ∀ x ∈ Ω, -(2 * ((n : ℝ) - 1)) * Δ (fun y ↦ ψ y + τ) x = f x := fun x hx ↦ by
    have hΔ : Δ (fun y ↦ ψ y + τ) x = Δ ψ x := by
      simp_rw [laplacian_eq_sum_secondPartialDeriv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (fun y ↦ ψ y + τ) = ψ + fun _ ↦ τ from rfl, secondPartialDeriv_add i i
        (hψ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)) contDiffAt_const,
        secondPartialDeriv_const, add_zero]
    rw [hΔ, hψ_eq x hx]
  exact ⟨v, isVeryWeakSolution_of_solvesLinearOpLWeak_and_decomp
    (solvesLinearOpLWeak_smul_one hψτ_cd hψτ_eq) hvcd hw_c1a.2.1 hvw_dec,
    hv_c1, fun x hx ↦ (hvw_close x hx).1⟩

end Papers.arxiv_2403_09356

end
end
