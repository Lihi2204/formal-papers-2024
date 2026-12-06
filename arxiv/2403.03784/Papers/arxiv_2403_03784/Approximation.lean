/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqing Wang, Yuan Zhou, "A quantitative
   second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations",
   arXiv:2403.03784v1, https://arxiv.org/abs/2403.03784. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NormalizedPLaplace.RegularityPillars
public import PaperLib.Analysis.PDE.NormalizedPLaplace.Viscosity
public import Papers.arxiv_2403_03784.Defs
public import Papers.arxiv_2403_03784.Regularization

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Papers.arxiv_2403_03784.Stability
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient

/-!
# Smooth Mollification, Regularized Dirichlet Approximation, and Interior $C^1$ Regularity

Constructs simultaneous smooth bump mollifications and classical regularized Dirichlet
approximations on concentric balls $B(z, R) \Subset U$ converging uniformly to a given viscosity
solution $u$ of $-\Delta^N_{p(\cdot)} u = f$ with locally uniform convergence of gradients
$\nabla v_m \to \nabla u$ on $\overline{B(z, \frac{3}{4} R)}$, and deduces global interior
$C^1(\Omega)$ regularity for viscosity solutions with locally Lipschitz variable exponent
$p(\cdot) \in C^{0,1}(\Omega;(1,\infty))$.

## Main declarations

* `Papers.arxiv_2403_03784.exists_mollification_on_closedBall`.
* `Papers.arxiv_2403_03784.exists_reg_approx_seq_on_closedBall`.
* `Papers.arxiv_2403_03784.contDiffOn_one_of_isNormalizedPLaplaceViscositySolution`.

## Source correspondence

* Section 4 mollification, Dirichlet approximation, and gradient convergence (`\label{neq4-1}`,
  `\label{vvv}`, `\label{xx}`, `main.tex` L1571–1614) of `arXiv:2403.03784v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric NormalizedPLaplace PaperLib.NormalizedPLaplace
  Set TauCeti TauCeti.PDE Topology
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

section Mollification

private lemma locallyIntegrable_ball_indicator {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {r : ℝ} (_ : 0 < r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closedBall z r)) :
    LocallyIntegrable ((ball z r).indicator g) volume := by
  have hg_int : IntegrableOn g (ball z r) volume :=
    (hg.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  exact ((integrable_indicator_iff measurableSet_ball).mpr hg_int).locallyIntegrable

private lemma aestronglyMeasurable_ball_indicator {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (ball z r)) :
    AEStronglyMeasurable ((ball z r).indicator g) volume :=
  (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
    (hg.aestronglyMeasurable measurableSet_ball)

private lemma conv_normed_mem_Icc_on {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (_ : r₁ < r₂)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (hφ : φ.rOut ≤ r₂ - r₁)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closedBall z r₂))
    {a b : ℝ} (hg_bnd : ∀ y ∈ ball z r₂, a ≤ g y ∧ g y ≤ b)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall z r₁) :
    a ≤ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((ball z r₂).indicator g)) x ∧
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((ball z r₂).indicator g)) x ≤ b := by
  have hr₂ : 0 < r₂ := by
    have hx_nn : 0 ≤ dist x z := dist_nonneg
    have hz₁ : 0 ≤ r₁ := hx_nn.trans hx
    linarith
  have hloc := locallyIntegrable_ball_indicator z hr₂ hg
  have hex := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hloc x
  have hsub : ∀ y ∈ ball x φ.rOut, y ∈ ball z r₂ := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy ⊢
    calc
      ‖y - z‖ = ‖(y - x) + (x - z)‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x - z‖ := norm_add_le _ _
      _ < φ.rOut + r₁ := add_lt_add_of_lt_of_le hy hx
      _ ≤ r₂ := by linarith
  refine ⟨?_, ?_⟩
  · refine le_convolution_lsmul_of_forall_le (μ := volume)
      φ.support_normed_eq.subset φ.nonneg_normed φ.integral_normed hex fun y hy ↦ ?_
    have hyb := hsub y hy
    rw [Set.indicator_of_mem hyb]
    exact (hg_bnd _ hyb).1
  · refine convolution_lsmul_le_of_forall_le (μ := volume)
      φ.support_normed_eq.subset φ.nonneg_normed φ.integral_normed hex fun y hy ↦ ?_
    have hyb := hsub y hy
    rw [Set.indicator_of_mem hyb]
    exact (hg_bnd _ hyb).2

private lemma conv_normed_lipschitzOn {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (_ : r₁ < r₂)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (hφ : φ.rOut ≤ r₂ - r₁)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closedBall z r₂))
    {L : ℝ≥0} (hg_lip : LipschitzOnWith L g (ball z r₂)) :
    LipschitzOnWith L
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ((ball z r₂).indicator g))
      (closedBall z r₁) := by
  intro x hx y hy
  have hr₂ : 0 < r₂ := by
    have := (dist_nonneg : 0 ≤ dist x z).trans hx
    linarith
  have hloc := locallyIntegrable_ball_indicator z hr₂ hg
  have hcx := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hloc x
  have hcy := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hloc y
  rw [edist_dist, dist_eq_norm,
    ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top x y))]
  rw [convolution_def, convolution_def, ← integral_sub hcx.integrable hcy.integrable]
  have hbound :
      ‖∫ t, ContinuousLinearMap.lsmul ℝ ℝ (φ.normed volume t) ((ball z r₂).indicator g (x - t)) -
        ContinuousLinearMap.lsmul ℝ ℝ (φ.normed volume t) ((ball z r₂).indicator g (y - t))‖ ≤
      ∫ t, φ.normed volume t * ((L : ℝ) * dist x y) := by
    refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) ?_
    filter_upwards with t
    by_cases ht : t ∈ Function.support (φ.normed volume)
    · rw [φ.support_normed_eq, mem_ball, dist_zero_right] at ht
      have hx' : x - t ∈ ball z r₂ := by
        rw [mem_ball, dist_eq_norm]
        calc
          ‖x - t - z‖ = ‖(x - z) - t‖ := by congr 1; abel
          _ ≤ ‖x - z‖ + ‖t‖ := norm_sub_le _ _
          _ < r₁ + φ.rOut := add_lt_add_of_le_of_lt hx ht
          _ ≤ r₂ := by linarith
      have hy' : y - t ∈ ball z r₂ := by
        rw [mem_ball, dist_eq_norm]
        calc
          ‖y - t - z‖ = ‖(y - z) - t‖ := by congr 1; abel
          _ ≤ ‖y - z‖ + ‖t‖ := norm_sub_le _ _
          _ < r₁ + φ.rOut := add_lt_add_of_le_of_lt hy ht
          _ ≤ r₂ := by linarith
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← mul_sub, norm_mul,
        Real.norm_of_nonneg (φ.nonneg_normed t)]
      refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hy', Real.norm_eq_abs, ← Real.dist_eq]
      have hd := hg_lip.dist_le_mul (x - t) hx' (y - t) hy'
      rwa [dist_sub_right] at hd
    · have ht0 : φ.normed volume t = 0 := Function.notMem_support.mp ht
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ht0, zero_mul, sub_self, norm_zero]
      positivity
  calc
    ‖∫ t, ContinuousLinearMap.lsmul ℝ ℝ (φ.normed volume t) ((ball z r₂).indicator g (x - t)) -
        ContinuousLinearMap.lsmul ℝ ℝ (φ.normed volume t) ((ball z r₂).indicator g (y - t))‖
      ≤ ∫ t, φ.normed volume t * ((L : ℝ) * dist x y) := hbound
    _ = (L : ℝ) * dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]
    _ = ((L : ℝ≥0∞) * edist x y).toReal := by
      rw [edist_dist, ENNReal.toReal_mul, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal dist_nonneg]

private lemma tendstoUniformlyOn_ball_indicator_conv {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {R ρ : ℝ} (hρ : 0 < ρ)
    {φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}
    (hφ : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closedBall z (R + 2 * ρ))) :
    TendstoUniformlyOn
      (fun k ↦ (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        ((ball z (R + 2 * ρ)).indicator g))
      g atTop (closedBall z R) := by
  have hsub : thickening ρ (closedBall z R) ⊆ closedBall z (R + 2 * ρ) := by
    intro y hy
    obtain ⟨w, hw, hwy⟩ := mem_thickening_iff.mp hy
    rw [mem_closedBall] at hw ⊢
    calc
      dist y z ≤ dist y w + dist w z := dist_triangle y w z
      _ ≤ ρ + R := add_le_add hwy.le hw
      _ ≤ R + 2 * ρ := by linarith
  have hsub_ball : thickening ρ (closedBall z R) ⊆ ball z (R + 2 * ρ) := by
    intro y hy
    obtain ⟨w, hw, hwy⟩ := mem_thickening_iff.mp hy
    rw [mem_ball]
    calc
      dist y z ≤ dist y w + dist w z := dist_triangle y w z
      _ < ρ + R := add_lt_add_of_lt_of_le hwy hw
      _ < R + 2 * ρ := by linarith
  have huc : UniformContinuousOn ((ball z (R + 2 * ρ)).indicator g)
      (thickening ρ (closedBall z R)) := by
    have hg_uc : UniformContinuousOn g (thickening ρ (closedBall z R)) :=
      ((isCompact_closedBall z (R + 2 * ρ)).uniformContinuousOn_of_continuous hg).mono hsub
    refine hg_uc.congr fun y hy ↦ ?_
    exact (Set.indicator_of_mem (hsub_ball hy) g).symm
  have hconv := ContDiffBump.tendstoUniformlyOn_normed_convolution (μ := volume) hφ hρ huc
    (aestronglyMeasurable_ball_indicator z (hg.mono ball_subset_closedBall))
  exact hconv.congr_right fun x hx ↦
    Set.indicator_of_mem (closedBall_subset_ball (by linarith) hx) g

/-- Simultaneous smooth mollification of `(p, f, u)` on a ball `closedBall z R ⊆ U`:
returns $\rho_0 > 0$ with $\overline{B(z, R + 2\rho_0)} \subseteq U$, smooth sequences
$p_k, f_k, u_{0,k} \in C^\infty(\mathbb{R}^n)$ converging uniformly on $\overline{B(z, R)}$ to
$(p, f, u)$, preserving the interval $[t_-, t_+]$ and $L_p$-Lipschitz constant of $p$ on
$\overline{B(z, R)}$, together with uniform $L^\infty$ bounds $M_f, M_u$. -/
theorem exists_mollification_on_closedBall {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hBR : closedBall z R ⊆ U)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ} {t_minus t_plus : ℝ} {Lp : ℝ≥0}
    (hp_bnd : ∀ x ∈ U, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hp_lip : LipschitzOnWith Lp p U)
    (hf_cont : ContinuousOn f U) (hu_cont : ContinuousOn u U) :
    ∃ (ρ₀ : ℝ) (_ : 0 < ρ₀) (p_k f_k u0_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
      (Mf Mu : ℝ), 0 ≤ Mf ∧ 0 ≤ Mu ∧
      closedBall z (R + 2 * ρ₀) ⊆ U ∧
      (∀ k, ContDiff ℝ ∞ (p_k k) ∧ ContDiff ℝ ∞ (f_k k) ∧ ContDiff ℝ ∞ (u0_k k)) ∧
      (∀ k, ∀ x ∈ closedBall z R, t_minus ≤ p_k k x ∧ p_k k x ≤ t_plus) ∧
      (∀ k, LipschitzOnWith Lp (p_k k) (closedBall z R)) ∧
      (∀ x ∈ closedBall z (R + 2 * ρ₀), |f x| ≤ Mf ∧ |u x| ≤ Mu) ∧
      (∀ k x, |f_k k x| ≤ Mf ∧ |u0_k k x| ≤ Mu) ∧
      TendstoUniformlyOn p_k p atTop (closedBall z R) ∧
      TendstoUniformlyOn f_k f atTop (closedBall z R) ∧
      TendstoUniformlyOn u0_k u atTop (closedBall z R) := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall z R).exists_cthickening_subset_open hU hBR
  let ρ₀ : ℝ := min (R / 4) (δ / 2)
  have hρ₀ : 0 < ρ₀ := lt_min (by linarith) (half_pos hδ)
  have hB2_sub : closedBall z (R + 2 * ρ₀) ⊆ U := by
    refine Set.Subset.trans ?_ hδU
    intro x hx
    rw [mem_closedBall] at hx
    rcases le_or_gt (dist x z) R with hxR | hRx
    · exact Metric.self_subset_cthickening (closedBall z R) (by simpa [mem_closedBall] using hxR)
    · refine mem_cthickening_of_dist_le x (z + (R / dist x z) • (x - z)) δ _ ?_ ?_
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
          (div_nonneg hR.le dist_nonneg), dist_eq_norm]
        have hnz : ‖x - z‖ ≠ 0 := by rw [← dist_eq_norm]; linarith
        rw [div_mul_cancel₀ _ hnz]
      · rw [dist_eq_norm]
        have hnz : dist x z ≠ 0 := by linarith
        have heq : x - (z + (R / dist x z) • (x - z)) =
            (1 - R / dist x z) • (x - z) := by
          rw [sub_smul, one_smul]; abel
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr
          hRx.le)), ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hnz]
        have h2ρ : 2 * ρ₀ ≤ δ := by linarith [min_le_right (R / 4) (δ / 2)]
        linarith
  have hR2ρ : 0 < R + 2 * ρ₀ := by linarith
  have hp_cont : ContinuousOn p (closedBall z (R + 2 * ρ₀)) :=
    (hp_lip.continuousOn).mono hB2_sub
  have hf_cont' : ContinuousOn f (closedBall z (R + 2 * ρ₀)) := hf_cont.mono hB2_sub
  have hu_cont' : ContinuousOn u (closedBall z (R + 2 * ρ₀)) := hu_cont.mono hB2_sub
  obtain ⟨Mf₀, hMf₀⟩ := (isCompact_closedBall z (R + 2 * ρ₀)).exists_bound_of_continuousOn hf_cont'
  obtain ⟨Mu₀, hMu₀⟩ := (isCompact_closedBall z (R + 2 * ρ₀)).exists_bound_of_continuousOn hu_cont'
  let Mf : ℝ := max Mf₀ 0
  let Mu : ℝ := max Mu₀ 0
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ContDiffBump.shrinking hρ₀
  let p_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      ((ball z (R + 2 * ρ₀)).indicator p)
  let f_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      ((ball z (R + 2 * ρ₀)).indicator f)
  let u0_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      ((ball z (R + 2 * ρ₀)).indicator u)
  have hp_loc := locallyIntegrable_ball_indicator z hR2ρ hp_cont
  have hf_loc := locallyIntegrable_ball_indicator z hR2ρ hf_cont'
  have hu_loc := locallyIntegrable_ball_indicator z hR2ρ hu_cont'
  have hφ_le : ∀ k, (φ k).rOut ≤ (R + 2 * ρ₀) - R := fun k ↦ by
    simp only [φ, ContDiffBump.rOut_shrinking]
    calc
      ρ₀ / ((k : ℝ) + 1) ≤ ρ₀ := div_le_self hρ₀.le (by linarith)
      _ ≤ (R + 2 * ρ₀) - R := by linarith
  refine ⟨ρ₀, hρ₀, p_k, f_k, u0_k, Mf, Mu, le_max_right _ _, le_max_right _ _, hB2_sub,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · exact ((φ k).hasCompactSupport_normed).contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (φ k).contDiff_normed hp_loc
    · exact ((φ k).hasCompactSupport_normed).contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (φ k).contDiff_normed hf_loc
    · exact ((φ k).hasCompactSupport_normed).contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (φ k).contDiff_normed hu_loc
  · intro k x hx
    exact conv_normed_mem_Icc_on z (by linarith) (φ k) (hφ_le k) hp_cont
      (fun y hy ↦ hp_bnd y (hB2_sub (ball_subset_closedBall hy))) hx
  · intro k
    exact conv_normed_lipschitzOn z (by linarith) (φ k) (hφ_le k) hp_cont
      (hp_lip.mono (ball_subset_closedBall.trans hB2_sub))
  · intro x hx
    exact ⟨(hMf₀ x hx).trans (le_max_left _ _), (hMu₀ x hx).trans (le_max_left _ _)⟩
  · intro k x
    refine ⟨?_, ?_⟩
    · simpa [f_k, Real.norm_eq_abs] using
        ((φ k).norm_normed_convolution_le (μ := volume)
          (g := (ball z (R + 2 * ρ₀)).indicator f) (M := Mf) fun y ↦ by
          by_cases hy : y ∈ ball z (R + 2 * ρ₀)
          · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]
            exact (hMf₀ y (ball_subset_closedBall hy)).trans (le_max_left _ _)
          · rw [Set.indicator_of_notMem hy, norm_zero]
            exact le_max_right _ _) x
    · simpa [u0_k, Real.norm_eq_abs] using
        ((φ k).norm_normed_convolution_le (μ := volume)
          (g := (ball z (R + 2 * ρ₀)).indicator u) (M := Mu) fun y ↦ by
          by_cases hy : y ∈ ball z (R + 2 * ρ₀)
          · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]
            exact (hMu₀ y (ball_subset_closedBall hy)).trans (le_max_left _ _)
          · rw [Set.indicator_of_notMem hy, norm_zero]
            exact le_max_right _ _) x
  · exact tendstoUniformlyOn_ball_indicator_conv z hρ₀
      (ContDiffBump.tendsto_rOut_shrinking hρ₀) hp_cont
  · exact tendstoUniformlyOn_ball_indicator_conv z hρ₀
      (ContDiffBump.tendsto_rOut_shrinking hρ₀) hf_cont'
  · exact tendstoUniformlyOn_ball_indicator_conv z hρ₀
      (ContDiffBump.tendsto_rOut_shrinking hρ₀) hu_cont'

end Mollification

section ViscosityRestriction

private lemma exists_global_contDiff_eq_nhds {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ U) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ U) :
    ∃ φ_ext : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 φ_ext ∧ (φ_ext =ᶠ[𝓝 x₀] φ) ∧
        ∇ φ_ext x₀ = ∇ φ x₀ ∧
        TauCeti.hessianOperator φ_ext x₀ = TauCeti.hessianOperator φ x₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨r / 2, (3 / 4 : ℝ) * r, half_pos hr, by linarith⟩
  let φ_ext : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ χ y * φ y
  have hcd : ContDiff ℝ 2 φ_ext := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact ((χ.contDiff (n := (2 : ℕ∞))).contDiffAt).mul (hφ.contDiffAt (hU.mem_nhds hy))
    · have hy_not : y ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        intro hmem
        have hrOut : χ.rOut < r := by dsimp [χ]; linarith
        exact hy (hrU (closedBall_subset_ball hrOut hmem))
      have hev0 : φ_ext =ᶠ[𝓝 y] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy_not] with t ht
        simp [φ_ext, ht]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hev_x0 : φ_ext =ᶠ[𝓝 x₀] φ := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (mem_ball_self (half_pos hr))] with t ht
    simp [φ_ext, ht]
  have hgrad_x0 : ∇ φ_ext x₀ = ∇ φ x₀ := by
    simp only [gradient, hev_x0.fderiv_eq]
  have hgrad_ev : ∇ φ_ext =ᶠ[𝓝 x₀] ∇ φ := by
    filter_upwards [Metric.ball_mem_nhds x₀ (half_pos hr)] with t ht
    have hball_eq : φ_ext =ᶠ[𝓝 t] φ := by
      filter_upwards [IsOpen.mem_nhds isOpen_ball ht] with s hs
      have hchi : χ s = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hs)
      simp [φ_ext, hchi]
    simp only [gradient, hball_eq.fderiv_eq]
  have hhess_x0 : TauCeti.hessianOperator φ_ext x₀ = TauCeti.hessianOperator φ x₀ := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_ev.fderiv_eq]
  exact ⟨φ_ext, hcd, hev_x0, hgrad_x0, hhess_x0⟩

private lemma isNormalizedPLaplaceViscositySolution_mono_set {n : ℕ}
    {U Ω : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hΩ : IsOpen Ω) (hUΩ : U ⊆ Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsNormalizedPLaplaceViscositySolution Ω p f u) :
    IsNormalizedPLaplaceViscositySolution U p f u := by
  obtain ⟨hu_cont, hu_sup, hu_sub⟩ := isNormalizedPLaplaceViscositySolution_iff.mp hu
  have hsup_mem := ((isNormalizedPLaplaceViscositySupersolution_iff_isLocalMin hΩ).mp hu_sup).2
  have hsub_mem := ((isNormalizedPLaplaceViscositySubsolution_iff_localMax hΩ).mp hu_sub).2
  refine isNormalizedPLaplaceViscositySolution_iff.mpr ⟨hu_cont.mono hUΩ, ?_, ?_⟩
  · rw [isNormalizedPLaplaceViscositySupersolution_iff_isLocalMin hU]
    refine ⟨(hu_cont.mono hUΩ).lowerSemicontinuousOn, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
    obtain ⟨φ_ext, hcd, hev, hgrad, hhess⟩ := exists_global_contDiff_eq_nhds hU hx₀ hφ
    have hmin_ext : IsLocalMin (fun y ↦ u y - φ_ext y) x₀ :=
      hmin.congr (hev.mono fun t ht ↦ by simp [ht])
    have hres := hsup_mem x₀ (hUΩ hx₀) φ_ext hcd.contDiffOn hmin_ext
    rwa [hgrad, hhess] at hres
  · rw [isNormalizedPLaplaceViscositySubsolution_iff_localMax hU]
    refine ⟨(hu_cont.mono hUΩ).upperSemicontinuousOn, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
    obtain ⟨φ_ext, hcd, hev, hgrad, hhess⟩ := exists_global_contDiff_eq_nhds hU hx₀ hφ
    have hmax_ext : IsLocalMax (fun y ↦ u y - φ_ext y) x₀ :=
      hmax.congr (hev.mono fun t ht ↦ by simp [ht])
    have hres := hsub_mem x₀ (hUΩ hx₀) φ_ext hcd.contDiffOn hmax_ext
    rwa [hgrad, hhess] at hres

end ViscosityRestriction

section CompactnessAndApproximation

private lemma exists_subseq_tendstoUniformlyOn_of_equicontinuous {n : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] [FiniteDimensional ℝ β]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {F : ℕ → EuclideanSpace ℝ (Fin n) → β}
    (hcont : ∀ k, ContinuousOn (F k) K)
    {M : ℝ} (hbnd : ∀ k, ∀ x ∈ K, ‖F k x‖ ≤ M)
    (hequi : Equicontinuous (fun k (x : K) ↦ F k x)) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → β) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousOn g K ∧ (∀ x ∈ K, ‖g x‖ ≤ M) ∧
        TendstoUniformlyOn (fun m ↦ F (φ m)) g atTop K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f_k : ℕ → BoundedContinuousFunction K β := fun k ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K ↦ F k x.1, (hcont k).domRestrict⟩
  let A : Set (BoundedContinuousFunction K β) := Set.range f_k
  have hin : ∀ (f : BoundedContinuousFunction K β) (x : K),
      f ∈ A → f x ∈ closedBall (0 : β) M := by
    intro f x hf
    rcases hf with ⟨k, rfl⟩
    change F k x.1 ∈ closedBall (0 : β) M
    simpa [mem_closedBall, dist_zero_right] using hbnd k x.1 x.2
  have hequiA : Equicontinuous ((↑) : A → K → β) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro η hη
    obtain ⟨δ, hδ, hstep⟩ := Metric.equicontinuousAt_iff.mp (hequi x₀) η hη
    refine ⟨δ, hδ, fun x hx f ↦ ?_⟩
    obtain ⟨k, hk⟩ := f.2
    rw [← hk]
    exact hstep x hx k
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : β) M)
      (isCompact_closedBall (0 : β) M) A hin hequiA
  obtain ⟨g_bc, _, φ, hφ_mono, hg_lim⟩ :=
    hcomp.isSeqCompact fun k ↦ subset_closure ⟨k, rfl⟩
  have hg_unif : TendstoUniformly (fun m (x : K) ↦ f_k (φ m) x) g_bc atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg_lim
  classical
  let g : EuclideanSpace ℝ (Fin n) → β := fun x ↦ if hx : x ∈ K then g_bc ⟨x, hx⟩ else 0
  have hg_conv : TendstoUniformlyOn (fun m ↦ F (φ m)) g atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendstoUniformly_iff.mp hg_unif η hη] with m hm x hx
    have hm_pt : dist (g_bc ⟨x, hx⟩) (F (φ m) x) < η := hm ⟨x, hx⟩
    simpa [g, hx] using hm_pt
  have hg_cont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    simpa [Set.domRestrict, g] using g_bc.continuous
  have hg_bnd : ∀ x ∈ K, ‖g x‖ ≤ M := fun x hx ↦ by
    have hpt := hg_conv.tendsto_at hx
    exact le_of_tendsto hpt.norm (Eventually.of_forall fun m ↦ hbnd (φ m) x hx)
  exact ⟨g, φ, hφ_mono, hg_cont, hg_bnd, hg_conv⟩

private lemma tendstoUniformlyOn_subseq {α β : Type*} [PseudoMetricSpace β]
    {F : ℕ → α → β} {g : α → β} {s : Set α}
    (hconv : TendstoUniformlyOn F g atTop s) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoUniformlyOn (fun m ↦ F (φ m)) g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro η hη
  exact hφ.tendsto_atTop.eventually (hconv η hη)

/-- Simultaneous regularized Dirichlet approximation on a concentric ball
`closedBall z R ⊆ U` for a viscosity solution $u$ of $-\Delta^N_{p(\cdot)} u = f$:
produces sequences $\varepsilon_m \to 0^+$, smooth mollifications $(p_m, f_m, u_{0,m})$,
and classical $C^2$ solutions $v_m$ to $-\Delta^N_{p_m,\varepsilon_m} v_m + v_m = f_m + u_{0,m}$
on $B(z, R)$ with $v_m = u$ on $\partial B(z, R)$ such that $v_m \to u$ uniformly on
$\overline{B(z, R)}$, $u \in C^1(B(z, \frac{13}{16}R))$, and $\nabla v_m \to \nabla u$ uniformly
on $\overline{B(z, \frac{3}{4} R)}$ with uniform gradient bound $C_{\mathrm{grad}}$. -/
theorem exists_reg_approx_seq_on_closedBall {n : ℕ} (hn : 2 ≤ n)
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hU : IsSubdomain U Ω)
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) (hBR : closedBall z R ⊆ U)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ} {t_minus t_plus : ℝ} {Lp : ℝ≥0}
    (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (hp_bnd : ∀ x ∈ U, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hp_lip : LipschitzOnWith Lp p U)
    (hf_cont : ContinuousOn f U)
    (hu_sol : IsNormalizedPLaplaceViscositySolution Ω p f u) :
    ∃ (ε_m : ℕ → ℝ) (p_m f_m u0_m v_m : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
      (C_grad : ℝ), 0 ≤ C_grad ∧
      (∀ m, 0 < ε_m m ∧ ε_m m ≤ 1) ∧
      Tendsto ε_m atTop (𝓝 0) ∧
      (∀ m, IsClassicalRegNormalizedPLaplaceSolution (ball z R) (p_m m)
        (fun x ↦ f_m m x + u0_m m x) (ε_m m) (v_m m)) ∧
      (∀ m, ∀ x ∈ ball z R, t_minus ≤ p_m m x ∧ p_m m x ≤ t_plus) ∧
      (∀ m, ContinuousOn (fun x ↦ f_m m x + u0_m m x) (ball z R)) ∧
      TendstoUniformlyOn f_m f atTop (closedBall z R) ∧
      TendstoUniformlyOn u0_m u atTop (closedBall z R) ∧
      TendstoUniformlyOn v_m u atTop (closedBall z R) ∧
      ContDiffOn ℝ 1 u (ball z ((13 / 16 : ℝ) * R)) ∧
      (∀ m, ∀ x ∈ closedBall z ((3 / 4 : ℝ) * R), ‖∇ (v_m m) x‖ ≤ C_grad) ∧
      (∀ x ∈ closedBall z ((3 / 4 : ℝ) * R), ‖∇ u x‖ ≤ C_grad) ∧
      TendstoUniformlyOn (fun m ↦ ∇ (v_m m)) (∇ u) atTop (closedBall z ((3 / 4 : ℝ) * R)) := by
  have hu_cont_Ω : ContinuousOn u Ω := (isNormalizedPLaplaceViscositySolution_iff.mp hu_sol).1
  have hu_cont_U : ContinuousOn u U := hu_cont_Ω.mono hU.subset
  obtain ⟨ρ₀, hρ₀, p_k, f_k, u0_k, Mf, Mu, hMf, hMu, _, hcd_k, hp_k_bnd, hp_k_lip, hfu_bnd,
      hfg_k_bnd, hp_k_conv, hf_k_conv, hu0_k_conv⟩ :=
    exists_mollification_on_closedBall z hR hU.isOpen hBR hp_bnd hp_lip hf_cont hu_cont_U
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k ∧ ε k ≤ 1 := fun k ↦ by
    refine ⟨by dsimp [ε]; positivity, ?_⟩
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let g_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ f_k k x + u0_k k x
  have hv_ex : ∀ k : ℕ, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ v (ball z R) ∧ ContinuousOn v (closedBall z R) ∧
        Set.EqOn v u (sphere z R) ∧
        IsClassicalRegNormalizedPLaplaceSolution (ball z R) (p_k k) (g_k k) (ε k) v := fun k ↦
    gilbargTrudinger_regNormalizedPLaplace_dirichlet hn z hR isOpen_univ (subset_univ _)
      (hε k).1 ht_minus ht_plus (hcd_k k).1.contDiffOn
      ((hcd_k k).2.1.add (hcd_k k).2.2).contDiffOn (hp_k_bnd k)
      (hu_cont_U.mono (sphere_subset_closedBall.trans hBR))
  choose v_k hv_cd hv_cont hv_bd hv_sol using hv_ex
  let Mg : ℝ := Mf + Mu
  have hMg : 0 ≤ Mg := add_nonneg hMf hMu
  have hg_bnd : ∀ k x, |g_k k x| ≤ Mg := fun k x ↦
    (abs_add_le _ _).trans (add_le_add (hfg_k_bnd k x).1 (hfg_k_bnd k x).2)
  have hv_bnd : ∀ k, ∀ x ∈ closedBall z R, |v_k k x| ≤ Mg := fun k x hx ↦ by
    have hmax := abs_le_of_isClassicalRegNormalizedPLaplaceSolution z hR (hε k).1 ht_minus
      (fun y hy ↦ (hp_k_bnd k y (ball_subset_closedBall hy)).1) (hv_cont k) (hv_sol k)
      (fun y hy ↦ by
        rw [hv_bd k hy]
        have hy_cl : y ∈ closedBall z (R + 2 * ρ₀) :=
          closedBall_subset_closedBall (by linarith) (sphere_subset_closedBall hy)
        exact (hfu_bnd y hy_cl).2)
      (fun y _ ↦ hg_bnd k y) x hx
    simpa [Mg, max_eq_right (by linarith : Mu ≤ Mf + Mu)] using hmax
  have hequi_v : Equicontinuous (fun k (x : closedBall z R) ↦ v_k k x) :=
    equicontinuousOn_closedBall_of_regNormalizedPLaplace hn z hR hε
      (hu_cont_U.mono hBR) ht_minus ht_plus hMg hMg
      (fun k x hx ↦ hp_k_bnd k x (ball_subset_closedBall hx))
      (fun k ↦ (hp_k_lip k).mono ball_subset_closedBall)
      (fun k x _ ↦ hg_bnd k x) hv_cont hv_bd hv_sol hv_bnd
  obtain ⟨v, φ, hφ_mono, hv_lim_cont, _, hv_sub_conv⟩ :=
    exists_subseq_tendstoUniformlyOn_of_equicontinuous (isCompact_closedBall z R) hv_cont
      (fun k x hx ↦ by simpa [Real.norm_eq_abs] using hv_bnd k x hx) hequi_v
  have hv_eq_u : Set.EqOn v u (closedBall z R) := by
    let h_rhs : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x + u x
    have h_rhs_cont : ContinuousOn h_rhs (ball z R) :=
      (hf_cont.add hu_cont_U).mono (ball_subset_closedBall.trans hBR)
    have hp_sub_ball : TendstoLocallyUniformlyOn (fun m ↦ p_k (φ m)) p atTop (ball z R) :=
      ((tendstoUniformlyOn_subseq hp_k_conv hφ_mono).mono
        ball_subset_closedBall).tendstoLocallyUniformlyOn
    have hg_sub_ball : TendstoLocallyUniformlyOn (fun m ↦ g_k (φ m)) h_rhs atTop (ball z R) :=
      (((tendstoUniformlyOn_subseq hf_k_conv hφ_mono).add
        (tendstoUniformlyOn_subseq hu0_k_conv hφ_mono)).mono
        ball_subset_closedBall).tendstoLocallyUniformlyOn
    have hv_sub_ball : TendstoLocallyUniformlyOn (fun m ↦ v_k (φ m)) v atTop (ball z R) :=
      (hv_sub_conv.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
    have hv_visc : IsNormalizedPLaplaceViscositySolution (ball z R) p
        (fun x ↦ h_rhs x - v x) v :=
      isNormalizedPLaplaceViscositySolution_of_tendstoLocallyUniformlyOn hn isOpen_ball
        (fun m ↦ (hε (φ m)).1) (hε_lim.comp hφ_mono.tendsto_atTop)
        hp_sub_ball ((hp_lip.continuousOn).mono (ball_subset_closedBall.trans hBR))
        (fun x hx ↦ ht_minus.trans_le (hp_bnd x (hBR (ball_subset_closedBall hx))).1)
        hg_sub_ball h_rhs_cont hv_sub_ball (fun m ↦ hv_sol (φ m))
    have hu_visc_ball : IsNormalizedPLaplaceViscositySolution (ball z R) p f u :=
      isNormalizedPLaplaceViscositySolution_mono_set isOpen_ball hΩ
        ((ball_subset_closedBall.trans hBR).trans hU.subset) hu_sol
    have hu_visc : IsNormalizedPLaplaceViscositySolution (ball z R) p
        (fun x ↦ h_rhs x - u x) u := by
      have heq : (fun x ↦ h_rhs x - u x) = f := funext fun x ↦ by dsimp [h_rhs]; ring
      rwa [heq]
    have hfront : Set.EqOn v u (frontier (ball z R)) := by
      intro x hx
      rw [frontier_ball z hR.ne'] at hx
      have hpt : Tendsto (fun m ↦ v_k (φ m) x) atTop (𝓝 (v x)) :=
        hv_sub_conv.tendsto_at (sphere_subset_closedBall hx)
      have hconst : Tendsto (fun m ↦ v_k (φ m) x) atTop (𝓝 (u x)) := by
        simp [hv_bd _ hx]
      exact tendsto_nhds_unique hpt hconst
    have hball_eq : Set.EqOn v u (ball z R) :=
      siltakoski_normalizedPLaplace_eq_of_eqOn_frontier hn isOpen_ball isBounded_ball
        ht_minus ht_plus (fun x hx ↦ hp_bnd x (hBR (ball_subset_closedBall hx)))
        (hp_lip.mono (ball_subset_closedBall.trans hBR)) h_rhs_cont
        (by rwa [closure_ball z hR.ne'])
        (by rw [closure_ball z hR.ne']; exact hu_cont_U.mono hBR)
        hv_visc hu_visc hfront
    intro x hx
    rcases eq_or_lt_of_le (mem_closedBall.mp hx) with hsph | hint
    · exact hfront (by rw [frontier_ball z hR.ne']; exact mem_sphere.mpr hsph)
    · exact hball_eq (mem_ball.mpr hint)
  have hv_u_conv : TendstoUniformlyOn (fun m ↦ v_k (φ m)) u atTop (closedBall z R) :=
    hv_sub_conv.congr_right fun x hx ↦ hv_eq_u hx
  let r_grad : ℝ := (7 / 8 : ℝ) * R
  have hr_grad_pos : 0 < r_grad := by dsimp [r_grad]; positivity
  have hr_grad_lt : r_grad < R := by dsimp [r_grad]; linarith
  obtain ⟨α, hα_pos, _, C_grad, hC_grad, hholder⟩ :=
    siltakoski_regNormalizedPLaplace_holder_grad hn ht_minus ht_plus Lp hMg hMg
      hr_grad_pos hr_grad_lt
  have hgrad_all : ∀ k, (∀ x ∈ ball z r_grad, ‖∇ (v_k k) x‖ ≤ C_grad) ∧
      HolderOnWith C_grad.toNNReal α (∇ (v_k k)) (ball z r_grad) := fun k ↦
    hholder z (ε k) (p_k k) (g_k k) (v_k k) (hε k).1 (hε k).2
      (fun x hx ↦ hp_k_bnd k x (ball_subset_closedBall hx))
      ((hp_k_lip k).mono ball_subset_closedBall) (fun x _ ↦ hg_bnd k x)
      (fun x hx ↦ hv_bnd k x (ball_subset_closedBall hx)) (hv_sol k)
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := closedBall z ((13 / 16 : ℝ) * R)
  have hK₁_sub : K₁ ⊆ ball z r_grad :=
    closedBall_subset_ball (by dsimp [r_grad]; linarith)
  have hK₁_ball : K₁ ⊆ ball z R := hK₁_sub.trans (ball_subset_ball hr_grad_lt.le)
  have hgrad_cont : ∀ m, ContinuousOn (∇ (v_k (φ m))) K₁ := fun m x hx ↦
    (((hv_cd (φ m)).contDiffAt (isOpen_ball.mem_nhds (hK₁_ball hx))).gradient_right
      (m := 1) (by simp)).continuousAt.continuousWithinAt
  have hequi_grad : Equicontinuous (fun m (x : K₁) ↦ ∇ (v_k (φ m)) x) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro η hη
    have hα_real : (0 : ℝ) < α := hα_pos
    let δ : ℝ := (η / (C_grad + 1)) ^ (1 / (α : ℝ))
    have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hη (by linarith)) _
    refine ⟨δ, hδ, fun x hx m ↦ ?_⟩
    rw [Subtype.dist_eq] at hx
    have hhold_m := (hgrad_all (φ m)).2
    have hdist_le : dist (∇ (v_k (φ m)) x.1) (∇ (v_k (φ m)) x₀.1) ≤
        (C_grad.toNNReal : ℝ) * dist x.1 x₀.1 ^ (α : ℝ) :=
      hhold_m.dist_le (hK₁_sub x.2) (hK₁_sub x₀.2)
    rw [Real.coe_toNNReal C_grad hC_grad.le] at hdist_le
    have hrpow_le : dist x.1 x₀.1 ^ (α : ℝ) ≤ δ ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hx.le hα_real.le
    have hδ_pow : δ ^ (α : ℝ) = η / (C_grad + 1) := by
      dsimp [δ]
      rw [← Real.rpow_mul (div_pos hη (by linarith)).le,
        one_div_mul_cancel hα_real.ne', Real.rpow_one]
    rw [dist_comm]
    calc
      dist (∇ (v_k (φ m)) x.1) (∇ (v_k (φ m)) x₀.1)
        ≤ C_grad * dist x.1 x₀.1 ^ (α : ℝ) := hdist_le
      _ ≤ C_grad * (η / (C_grad + 1)) := by
        gcongr; exact hrpow_le.trans_eq hδ_pow
      _ < η := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  obtain ⟨w, ψ, hψ_mono, hw_cont, hw_bnd, hw_conv⟩ :=
    exists_subseq_tendstoUniformlyOn_of_equicontinuous (isCompact_closedBall _ _) hgrad_cont
      (fun m x hx ↦ (hgrad_all (φ m)).1 x (hK₁_sub hx)) hequi_grad
  let idx : ℕ → ℕ := φ ∘ ψ
  have hidx_mono : StrictMono idx := hφ_mono.comp hψ_mono
  let B₁₃ : Set (EuclideanSpace ℝ (Fin n)) := ball z ((13 / 16 : ℝ) * R)
  have hB₁₃_open : IsOpen B₁₃ := isOpen_ball
  have hB₁₃_sub : B₁₃ ⊆ K₁ := ball_subset_closedBall
  have hfderiv_conv : TendstoUniformlyOn
      (fun m x ↦ fderiv ℝ (v_k (idx m)) x)
      (fun x ↦ toDual ℝ (EuclideanSpace ℝ (Fin n)) (w x)) atTop B₁₃ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hw_conv.mono hB₁₃_sub) η hη]
      with m hm x hx
    rw [← toDual_gradient, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
    exact hm x hx
  have hu_fderiv : ∀ x ∈ B₁₃, HasFDerivAt u (toDual ℝ (EuclideanSpace ℝ (Fin n)) (w x)) x :=
    fun x hx ↦ hasFDerivAt_of_tendstoUniformlyOn hB₁₃_open hfderiv_conv
      (fun m y hy ↦
        (((hv_cd (idx m)).differentiableOn (by simp) y (hK₁_ball (hB₁₃_sub hy))).differentiableAt
          (isOpen_ball.mem_nhds (hK₁_ball (hB₁₃_sub hy)))).hasFDerivAt)
      (fun y hy ↦ (tendstoUniformlyOn_subseq hv_u_conv hψ_mono).tendsto_at
        (closedBall_subset_closedBall (by linarith) (hB₁₃_sub hy)))
      hx
  have hu_cd_B13 : ContDiffOn ℝ 1 u B₁₃ := by
    have hu_diff : DifferentiableOn ℝ u B₁₃ :=
      fun x hx ↦ (hu_fderiv x hx).differentiableAt.differentiableWithinAt
    have hfderiv_cont : ContinuousOn (fun y ↦ fderivWithin ℝ u B₁₃ y) B₁₃ := by
      refine ContinuousOn.congr (f := fun y ↦ toDual ℝ (EuclideanSpace ℝ (Fin n)) (w y))
        ((toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn
          (hw_cont.mono hB₁₃_sub)) ?_
      intro y hy
      dsimp only
      rw [fderivWithin_of_isOpen hB₁₃_open hy, (hu_fderiv y hy).fderiv]
    exact contDiffOn_succ_of_fderivWithin hu_diff (fun h ↦ by simp at h)
      (contDiffOn_zero.mpr hfderiv_cont)
  have hgrad_u_eq : ∀ x ∈ B₁₃, ∇ u x = w x := fun x hx ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hu_fderiv x hx)).gradient
  have hB₃₄_sub : closedBall z ((3 / 4 : ℝ) * R) ⊆ B₁₃ :=
    closedBall_subset_ball (by linarith)
  refine ⟨ε ∘ idx, fun m ↦ p_k (idx m), fun m ↦ f_k (idx m), fun m ↦ u0_k (idx m),
    fun m ↦ v_k (idx m), C_grad, hC_grad.le, fun m ↦ hε (idx m),
    hε_lim.comp hidx_mono.tendsto_atTop, fun m ↦ hv_sol (idx m),
    fun m x hx ↦ hp_k_bnd (idx m) x (ball_subset_closedBall hx),
    fun m ↦ ((hcd_k (idx m)).2.1.add (hcd_k (idx m)).2.2).continuous.continuousOn,
    tendstoUniformlyOn_subseq hf_k_conv hidx_mono,
    tendstoUniformlyOn_subseq hu0_k_conv hidx_mono,
    tendstoUniformlyOn_subseq hv_u_conv hψ_mono,
    hu_cd_B13,
    fun m x hx ↦ (hgrad_all (idx m)).1 x (hK₁_sub (hB₁₃_sub (hB₃₄_sub hx))),
    fun x hx ↦ ?_, ?_⟩
  · rw [hgrad_u_eq x (hB₃₄_sub hx)]
    exact hw_bnd x (hB₁₃_sub (hB₃₄_sub hx))
  · exact (hw_conv.mono (hB₃₄_sub.trans hB₁₃_sub)).congr_right fun x hx ↦
      (hgrad_u_eq x (hB₃₄_sub hx)).symm

/-- Global interior $C^1(\Omega)$ regularity for any viscosity solution $u$ of
$-\Delta^N_{p(\cdot)} u = f$ with locally Lipschitz $p(\cdot) \in C^{0,1}(\Omega; (1, \infty))$
and continuous $f \in C^0(\Omega)$. -/
theorem contDiffOn_one_of_isNormalizedPLaplaceViscositySolution {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : LocallyLipschitzExponent Ω p) (hf : ContinuousOn f Ω)
    (hu : IsNormalizedPLaplaceViscositySolution Ω p f u) :
    ContDiffOn ℝ 1 u Ω := by
  intro x₀ hx₀
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let R : ℝ := r / 2
  have hR : 0 < R := half_pos hr
  have hBR : closedBall x₀ R ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
  have hsub : IsSubdomain (ball x₀ R) Ω := isSubdomain_ball_of_closedBall_subset x₀ hR hBR
  obtain ⟨Lp, hp_lip⟩ := (locallyLipschitzExponent_iff.mp hp).2 (ball x₀ R) hsub
  have ht_minus := one_lt_sInf_image_subdomain hΩ hsub hp
  have ht_plus := sInf_image_le_sSup_image_subdomain hΩ hsub hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hu_cd, _⟩ :=
    exists_reg_approx_seq_on_closedBall hn hΩ hsub x₀ (half_pos hR)
      (closedBall_subset_ball (half_lt_self hR)) ht_minus ht_plus
      (fun x hx ↦ mem_Icc_sInf_sSup_subdomain hΩ hsub hp hx) hp_lip
      (hf.mono hsub.subset) hu
  have hcd_at : ContDiffAt ℝ 1 u x₀ :=
    hu_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  exact hcd_at.contDiffWithinAt

end CompactnessAndApproximation

end Papers.arxiv_2403_03784
