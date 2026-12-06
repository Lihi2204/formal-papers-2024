module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12137.SeriesModes

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Smoothness and $\alpha$-Harmonicity of Hypergeometric Series Expansions

This module establishes the direct half of **Theorem A** of Olofsson (2014), cited in Section 1.0
(eqs. (1.5)–(1.6)) of Bo-Yong Long's paper *Boundary behavior of $\alpha$-harmonic functions and
their Riesz-Fejér inequalities* (`arXiv:2410.12137`):

For every $\alpha \in \mathbb{R}$ and any complex coefficient sequence $\{c_n\}_{n \in \mathbb{Z}}$
satisfying the root-test growth bound $\limsup_{|n| \to \infty} |c_n|^{1/|n|} \le 1$, the
hypergeometric series `alphaSeries α c` converges in $C^\infty(\mathbb{D})$ and solves
$T_\alpha(S_\alpha[c]) = 0$ on $\mathbb{D}$.

## Main declarations

* `Papers.arxiv_2410_12137.contDiffOn_top_alphaSeries_of_growthCond`: $C^\infty(\mathbb{D})$
  convergence of `alphaSeries α c` under `alphaSeriesGrowthCond c`.
* `Papers.arxiv_2410_12137.isAlphaHarmonic_alphaSeries_of_growthCond`: $\alpha$-harmonicity
  `IsAlphaHarmonic α (alphaSeries α c)` on $\mathbb{D}$ under `alphaSeriesGrowthCond c`.

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 1.0 (`Theorem A`, `\label{1.5}`–`\label{1.6}`):
  `contDiffOn_top_alphaSeries_of_growthCond`, `isAlphaHarmonic_alphaSeries_of_growthCond`.
* Section 3, Proof of Theorem 1.2 & Proof of Theorem 1.5: termwise differentiation and
  $\alpha$-harmonicity of `alphaSeries α c`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_12137

open Complex Filter Finset Gradient InnerProductSpace Metric MeasureTheory Polynomial Real Set
open scoped Nat Real Topology

/-! ### Uniform derivative bounds on compact subdisks -/

private theorem norm_iteratedFDeriv_pow_le (n k : ℕ) {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖iteratedFDeriv ℝ k (fun w : ℂ ↦ w ^ n) z‖ ≤ ((n : ℝ) + 1) ^ k * R ^ (n - k) := by
  induction k generalizing n with
  | zero =>
    rw [norm_iteratedFDeriv_zero, norm_pow, pow_zero, one_mul, Nat.sub_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) hz n
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_right]
    dsimp only [Function.comp_apply]
    rw [LinearIsometryEquiv.norm_map]
    let L : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
      (n : ℝ) • ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) (ContinuousLinearMap.id ℝ ℂ)
    have hfd : fderiv ℝ (fun w : ℂ ↦ w ^ n) = L ∘ fun w : ℂ ↦ w ^ (n - 1) := by
      ext w v
      dsimp only [Function.comp_apply, L]
      rw [((hasDerivAt_pow n w).hasFDerivAt.restrictScalars ℝ).fderiv]
      simp [Complex.real_smul]; ring
    rw [hfd]
    have hL_norm : ‖L‖ ≤ (n : ℝ) := by
      dsimp only [L]
      rw [norm_smul, Real.norm_natCast]
      refine mul_le_of_le_one_right (Nat.cast_nonneg n) ?_
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp
    have hcomp := L.norm_iteratedFDeriv_comp_left
      ((contDiff_id.pow (n - 1)).contDiffAt : ContDiffAt ℝ ⊤ _ z)
      le_top (n := k)
    rcases n with _ | m
    · simp [L]
    · simp only [Nat.add_sub_cancel]
      have hih := ih m
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub]
      calc ‖iteratedFDeriv ℝ k (L ∘ fun w : ℂ ↦ w ^ m) z‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (fun w : ℂ ↦ w ^ m) z‖ := hcomp
        _ ≤ ((m + 1 : ℕ) : ℝ) * (((m : ℝ) + 1) ^ k * R ^ (m - k)) := by gcongr
        _ = ((m : ℝ) + 1) ^ (k + 1) * R ^ (m - k) := by
            push_cast; rw [pow_succ]; ring
        _ ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ (k + 1) * R ^ (m - k) := by
            gcongr; linarith

private lemma ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ (ascPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma ordinaryHypergeometricCoefficient_nonneg_of_nonneg {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (m : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient a b c m := by
  unfold ordinaryHypergeometricCoefficient
  have h1 : 0 ≤ ((m ! : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h2 : 0 ≤ (ascPochhammer ℝ m).eval a := ascPochhammer_eval_nonneg ha m
  have h3 : 0 ≤ (ascPochhammer ℝ m).eval b := ascPochhammer_eval_nonneg hb m
  have h4 : 0 ≤ ((ascPochhammer ℝ m).eval c)⁻¹ :=
    inv_nonneg.mpr (ascPochhammer_eval_nonneg hc.le m)
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4

private theorem abs_ordinaryHypergeometricCoefficient_le_uniform (α : ℝ) {n : ℕ}
    (hn : |α| / 2 + 1 ≤ (n : ℝ)) (m : ℕ) :
    |ordinaryHypergeometricCoefficient (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) m| ≤
      ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m := by
  induction m with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ m ih =>
    have hsucc_lhs :
        ordinaryHypergeometricCoefficient (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (m + 1) =
          ordinaryHypergeometricCoefficient (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) m *
            (((-(α / 2) + (m : ℝ)) * (((n : ℝ) - α / 2) + (m : ℝ))) /
              (((n : ℝ) + 1 + (m : ℝ)) * ((m : ℝ) + 1))) := by
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hden1 : ((n : ℝ) + 1 + (m : ℝ)) ≠ 0 := by
        have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      field_simp [hm1, hden1]
    have hsucc_rhs :
        ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 (m + 1) =
          ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m *
            (((|α| / 2 + (m : ℝ)) * ((|α| / 2 + 1) + (m : ℝ))) /
              (((1 : ℝ) + (m : ℝ)) * ((m : ℝ) + 1))) := by
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hm1]
    rw [hsucc_lhs, hsucc_rhs, abs_mul]
    have h1 : |-(α / 2) + (m : ℝ)| ≤ |α| / 2 + (m : ℝ) := by
      calc |-(α / 2) + (m : ℝ)| ≤ |-(α / 2)| + |(m : ℝ)| := abs_add_le _ _
        _ = |α| / 2 + (m : ℝ) := by
          rw [abs_neg, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    have h2 : |((n : ℝ) - α / 2) + (m : ℝ)| ≤ (n : ℝ) + |α| / 2 + (m : ℝ) := by
      calc |((n : ℝ) - α / 2) + (m : ℝ)|
          = |((n : ℝ) + (m : ℝ)) + (-(α / 2))| := by ring_nf
        _ ≤ |(n : ℝ) + (m : ℝ)| + |-(α / 2)| := abs_add_le _ _
        _ = (n : ℝ) + |α| / 2 + (m : ℝ) := by
          rw [abs_of_nonneg (by positivity), abs_neg, abs_div,
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
          ring
    have hden_pos : 0 < ((n : ℝ) + 1 + (m : ℝ)) * ((m : ℝ) + 1) := by positivity
    have hden_abs : |((n : ℝ) + 1 + (m : ℝ)) * ((m : ℝ) + 1)| =
        ((n : ℝ) + 1 + (m : ℝ)) * ((m : ℝ) + 1) := abs_of_pos hden_pos
    have hden1_pos : 0 < ((1 : ℝ) + (m : ℝ)) * ((m : ℝ) + 1) := by positivity
    have hfrac :
        |(-(α / 2) + (m : ℝ)) * (((n : ℝ) - α / 2) + (m : ℝ)) /
            (((n : ℝ) + 1 + (m : ℝ)) * ((m : ℝ) + 1))| ≤
        (|α| / 2 + (m : ℝ)) * ((|α| / 2 + 1) + (m : ℝ)) /
          (((1 : ℝ) + (m : ℝ)) * ((m : ℝ) + 1)) := by
      rw [abs_div, abs_mul, hden_abs]
      have hsub :
          (|α| / 2 + (m : ℝ)) * ((n : ℝ) + |α| / 2 + (m : ℝ)) /
            (((n : ℝ) + 1 + (m : ℝ)) * ((m : ℝ) + 1)) ≤
          (|α| / 2 + (m : ℝ)) * ((|α| / 2 + 1) + (m : ℝ)) /
            (((1 : ℝ) + (m : ℝ)) * ((m : ℝ) + 1)) := by
        rw [div_le_div_iff₀ hden_pos hden1_pos]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith [abs_nonneg α]
        have hA : 0 ≤ |α| / 2 := by positivity
        have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        have hlin : ((n : ℝ) + |α| / 2 + (m : ℝ)) * (1 + (m : ℝ)) ≤
            ((|α| / 2 + 1) + (m : ℝ)) * ((n : ℝ) + 1 + (m : ℝ)) := by nlinarith
        calc (|α| / 2 + (m : ℝ)) * ((n : ℝ) + |α| / 2 + (m : ℝ)) *
                (((1 : ℝ) + (m : ℝ)) * ((m : ℝ) + 1))
            = ((|α| / 2 + (m : ℝ)) * ((m : ℝ) + 1)) *
                (((n : ℝ) + |α| / 2 + (m : ℝ)) * (1 + (m : ℝ))) := by ring
          _ ≤ ((|α| / 2 + (m : ℝ)) * ((m : ℝ) + 1)) *
                (((|α| / 2 + 1) + (m : ℝ)) * ((n : ℝ) + 1 + (m : ℝ))) := by gcongr
          _ = (|α| / 2 + (m : ℝ)) * ((|α| / 2 + 1) + (m : ℝ)) *
                (((n : ℝ) + 1 + (m : ℝ)) * ((m : ℝ) + 1)) := by ring
      calc |-(α / 2) + (m : ℝ)| * |((n : ℝ) - α / 2) + (m : ℝ)| /
              (((n : ℝ) + 1 + (m : ℝ)) * ((m : ℝ) + 1))
          ≤ (|α| / 2 + (m : ℝ)) * ((n : ℝ) + |α| / 2 + (m : ℝ)) /
              (((n : ℝ) + 1 + (m : ℝ)) * ((m : ℝ) + 1)) := by gcongr
        _ ≤ (|α| / 2 + (m : ℝ)) * ((|α| / 2 + 1) + (m : ℝ)) /
              (((1 : ℝ) + (m : ℝ)) * ((m : ℝ) + 1)) := hsub
    exact mul_le_mul ih hfrac (abs_nonneg _)
      (ordinaryHypergeometricCoefficient_nonneg_of_nonneg
        (by positivity) (by positivity) zero_lt_one m)

private theorem norm_iteratedFDeriv_pow_real_le (m j : ℕ) {R : ℝ} (hR : 0 ≤ R) {t : ℝ}
    (ht : ‖t‖ ≤ R) :
    ‖iteratedFDeriv ℝ j (fun x : ℝ ↦ x ^ m) t‖ ≤ ((m : ℝ) + 1) ^ j * R ^ (m - j) := by
  induction j generalizing m with
  | zero =>
    rw [norm_iteratedFDeriv_zero, norm_pow, pow_zero, one_mul, Nat.sub_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) ht m
  | succ j ih =>
    rw [iteratedFDeriv_succ_eq_comp_right]
    dsimp only [Function.comp_apply]
    rw [LinearIsometryEquiv.norm_map]
    let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
      (m : ℝ) • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ)
    have hfd : fderiv ℝ (fun x : ℝ ↦ x ^ m) = L ∘ fun x : ℝ ↦ x ^ (m - 1) := by
      ext x
      dsimp only [Function.comp_apply, L]
      rw [((hasDerivAt_pow m x).hasFDerivAt.restrictScalars ℝ).fderiv]
      simp
    rw [hfd]
    have hL_norm : ‖L‖ ≤ (m : ℝ) := by
      dsimp only [L]
      rw [norm_smul, Real.norm_natCast]
      refine mul_le_of_le_one_right (Nat.cast_nonneg m) ?_
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp
    have hcomp := L.norm_iteratedFDeriv_comp_left
      ((contDiff_id.pow (m - 1)).contDiffAt : ContDiffAt ℝ ⊤ _ t)
      le_top (n := j)
    rcases m with _ | k
    · simp [L]
    · simp only [Nat.add_sub_cancel]
      have hih := ih k
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub]
      calc ‖iteratedFDeriv ℝ j (L ∘ fun x : ℝ ↦ x ^ k) t‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (fun x : ℝ ↦ x ^ k) t‖ := hcomp
        _ ≤ ((k + 1 : ℕ) : ℝ) * (((k : ℝ) + 1) ^ j * R ^ (k - j)) := by gcongr
        _ = ((k : ℝ) + 1) ^ (j + 1) * R ^ (k - j) := by push_cast; rw [pow_succ]; ring
        _ ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (j + 1) * R ^ (k - j) := by gcongr; linarith

private theorem tendsto_nat_add_one_pow_mul_pow_atTop_nhds_zero (k : ℕ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * q ^ n) Filter.atTop (𝓝 0) := by
  set c_log : ℝ := -Real.log q
  have hc_pos : 0 < c_log := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hx_tendsto : Tendsto (fun n : ℕ ↦ c_log * ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hc_pos
  have hexp_tendsto :
      Tendsto (fun n : ℕ ↦ (c_log * ((n : ℝ) + 1)) ^ k * Real.exp (-(c_log * ((n : ℝ) + 1))))
        Filter.atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hx_tendsto
  have hconst_pos : 0 < c_log ^ k * Real.exp (-c_log) := by positivity
  have hrew : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * q ^ n) =
      fun n : ℕ ↦ (c_log ^ k * Real.exp (-c_log))⁻¹ *
        ((c_log * ((n : ℝ) + 1)) ^ k * Real.exp (-(c_log * ((n : ℝ) + 1)))) := by
    ext n
    have hqn : Real.exp (-(c_log * ((n : ℝ) + 1))) = Real.exp (-c_log) * q ^ n := by
      have harg : -(c_log * ((n : ℝ) + 1)) = (-c_log) + (n : ℝ) * Real.log q := by
        dsimp only [c_log]; ring
      rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hq0]
    rw [hqn, mul_pow]
    field_simp [hconst_pos.ne']
  rw [hrew]
  simpa using hexp_tendsto.const_mul (c_log ^ k * Real.exp (-c_log))⁻¹

private theorem exists_uniform_bound_alphaModePos (α : ℝ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |α| / 2 + 1 + (k : ℝ) ≤ (n : ℝ) → ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖iteratedFDeriv ℝ k (alphaModePos α n) z‖ ≤ C * ((n : ℝ) + 1) ^ k * R ^ (n - k) := by
  set R₁ : ℝ := (R + 1) / 2
  have hRR₁ : R < R₁ := by dsimp only [R₁]; linarith
  have hR₁1 : R₁ < 1 := by dsimp only [R₁]; linarith
  have hR₁0 : 0 < R₁ := by linarith
  let b_t : ContDiffBump (0 : ℝ) := ⟨R ^ 2, R₁ ^ 2, sq_pos_of_pos hR0, by nlinarith⟩
  have hb_t_top : ContDiff ℝ (⊤ : ℕ∞) (b_t : ℝ → ℝ) := b_t.contDiff
  have hb_t_bound : ∀ j : ℕ, ∃ B_j : ℝ, 0 ≤ B_j ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ j b_t t‖ ≤ B_j := by
    intro j
    have hcont : Continuous (fun t : ℝ ↦ ‖iteratedFDeriv ℝ j b_t t‖) :=
      (hb_t_top.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨B_j, hB_j⟩ :=
      (ProperSpace.isCompact_closedBall (0 : ℝ) (R₁ ^ 2)).exists_bound_of_continuousOn
        hcont.continuousOn
    refine ⟨max 0 B_j, le_max_left 0 B_j, fun t ↦ ?_⟩
    by_cases ht : t ∈ Metric.closedBall (0 : ℝ) (R₁ ^ 2)
    · exact le_trans (le_trans (Real.le_norm_self _) (hB_j t ht)) (le_max_right 0 B_j)
    · have hopen : (Metric.closedBall (0 : ℝ) (R₁ ^ 2))ᶜ ∈ 𝓝 t :=
        isClosed_closedBall.isOpen_compl.mem_nhds ht
      have hev : (b_t : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        refine Filter.Eventually.mono hopen fun y hy ↦ b_t.zero_of_le_dist ?_
        rw [Metric.mem_closedBall, not_le] at hy
        exact hy.le
      rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [iteratedFDeriv_const_of_ne hj0]; simp
  choose B_t hB_t0 hB_t using hb_t_bound
  have hsum_maj : ∀ j : ℕ, Summable (fun m : ℕ ↦
      ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m *
        (((m : ℝ) + 1) ^ j * (R₁ ^ 2) ^ (m - j))) := by
    intro j
    set r₀ : ℝ := (R₁ ^ 2 + 1) / 2
    have hr₀_gt : R₁ ^ 2 < r₀ := by dsimp only [r₀]; nlinarith
    have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; nlinarith
    have hr₀_pos : 0 < r₀ := by nlinarith
    have hhyp_sum : Summable (fun m : ℕ ↦
        ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m * r₀ ^ m) := by
      have := (hasSum_ordinaryHypergeometric (|α| / 2) (|α| / 2 + 1) (c := (1 : ℝ))
        (z := r₀) (by rw [Real.norm_eq_abs, abs_of_nonneg hr₀_pos.le]; exact hr₀_lt1)).summable
      simpa [smul_eq_mul] using this
    have hpoly_tendsto : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) ^ j * (R₁ ^ 2) ^ (m - j)) / r₀ ^ m)
        Filter.atTop (𝓝 0) := by
      have hratio_pos : 0 < R₁ ^ 2 / r₀ := div_pos (sq_pos_of_pos hR₁0) hr₀_pos
      have hratio_lt1 : R₁ ^ 2 / r₀ < 1 := (div_lt_one hr₀_pos).mpr hr₀_gt
      have hlim_poly := tendsto_nat_add_one_pow_mul_pow_atTop_nhds_zero j hratio_pos hratio_lt1
      refine squeeze_zero_norm' ?_
        (by simpa using hlim_poly.const_mul (((R₁ ^ 2) ^ j)⁻¹))
      filter_upwards [eventually_ge_atTop j] with m hm
      rw [Real.norm_of_nonneg (by positivity)]
      have hsub : m = (m - j) + j := (Nat.sub_add_cancel hm).symm
      have hR1_ne : (R₁ ^ 2) ^ j ≠ 0 := pow_ne_zero j (sq_pos_of_pos hR₁0).ne'
      generalize R₁ ^ 2 = q at hR1_ne ⊢
      have h1 : q ^ (m - j) * q ^ j * (q ^ j)⁻¹ = q ^ (m - j) := by
        rw [mul_assoc, mul_inv_cancel₀ hR1_ne, mul_one]
      calc (((m : ℝ) + 1) ^ j * q ^ (m - j)) / r₀ ^ m
          = (((m : ℝ) + 1) ^ j * (q ^ (m - j) * q ^ j * (q ^ j)⁻¹)) / r₀ ^ m := by rw [h1]
        _ = (q ^ j)⁻¹ * (((m : ℝ) + 1) ^ j * (q ^ (m - j) * q ^ j) / r₀ ^ m) := by ring
        _ ≤ (q ^ j)⁻¹ * (((m : ℝ) + 1) ^ j * (q / r₀) ^ m) := le_of_eq (by
            generalize r₀ = u
            rw [← pow_add, ← hsub, div_pow, mul_div_assoc])
    have hev_le : ∀ᶠ m : ℕ in Filter.atTop,
        ((m : ℝ) + 1) ^ j * (R₁ ^ 2) ^ (m - j) ≤ r₀ ^ m :=
      (hpoly_tendsto.eventually (gt_mem_nhds zero_lt_one)).mono fun m hm ↦
        ((div_lt_one (pow_pos hr₀_pos m)).mp hm).le
    refine Summable.of_norm_bounded_eventually hhyp_sum
      (Nat.cofinite_eq_atTop ▸ hev_le.mono fun m hm ↦ ?_)
    have hcoeff := ordinaryHypergeometricCoefficient_nonneg_of_nonneg
      (div_nonneg (abs_nonneg α) two_pos.le)
      (add_nonneg (div_nonneg (abs_nonneg α) two_pos.le) zero_le_one) zero_lt_one m
    rw [Real.norm_of_nonneg (mul_nonneg hcoeff (by positivity))]
    exact mul_le_mul_of_nonneg_left hm hcoeff
  have hF_bound : ∀ j : ℕ, ∃ M_j : ℝ, 0 ≤ M_j ∧ ∀ n : ℕ, |α| / 2 + 1 ≤ (n : ℝ) →
      ∀ t ∈ Metric.ball (0 : ℝ) (R ^ 2),
        ‖iteratedFDeriv ℝ j (ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1)) t‖ ≤
          M_j := by
    intro j
    let M_j : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B_t i *
      ∑' m : ℕ, ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m *
        (((m : ℝ) + 1) ^ (j - i) * (R₁ ^ 2) ^ (m - (j - i)))
    refine ⟨max 0 M_j, le_max_left 0 M_j, fun n hn t ht ↦ ?_⟩
    let a_n : ℕ → ℝ := ordinaryHypergeometricCoefficient (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1)
    let g_m : ℕ → ℝ → ℝ := fun m x ↦ b_t x * (a_n m * x ^ m)
    have hg_cd : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (g_m m) := fun m ↦
      hb_t_top.mul ((contDiff_const.mul (contDiff_id.pow m)).of_le le_top)
    have hg_bound : ∀ (l : ℕ) (m : ℕ) (x : ℝ), (l : ℕ∞) ≤ ⊤ →
        ‖iteratedFDeriv ℝ l (g_m m) x‖ ≤
          (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * B_t i *
            (((m : ℝ) + 1) ^ (l - i) * (R₁ ^ 2) ^ (m - (l - i)))) *
          ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m := by
      intro l m x _
      by_cases hx : x ∈ Metric.closedBall (0 : ℝ) (R₁ ^ 2)
      · have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞))
          (f := (b_t : ℝ → ℝ)) (g := fun y : ℝ ↦ a_n m * y ^ m)
          b_t.contDiff ((contDiff_const.mul (contDiff_id.pow m)).of_le le_top) x (n := l)
          (WithTop.coe_le_coe.mpr le_top)
        refine hmul.trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hconst_pow :
            ‖iteratedFDeriv ℝ (l - i) (fun y : ℝ ↦ a_n m * y ^ m) x‖ ≤
              |a_n m| * (((m : ℝ) + 1) ^ (l - i) * (R₁ ^ 2) ^ (m - (l - i))) := by
          have h1 := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℝ) (N := (⊤ : ℕ∞))
            (f := fun _ : ℝ ↦ a_n m) (g := fun y : ℝ ↦ y ^ m)
            contDiff_const (contDiff_id.pow m) x (n := l - i) (WithTop.coe_le_coe.mpr le_top)
          refine h1.trans ?_
          rw [Finset.sum_eq_single 0]
          · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
              norm_iteratedFDeriv_zero, Real.norm_eq_abs]
            have hx_norm : ‖x‖ ≤ R₁ ^ 2 := by simpa [Metric.mem_closedBall] using hx
            exact mul_le_mul_of_nonneg_left
              (norm_iteratedFDeriv_pow_real_le m (l - i) (sq_nonneg _) hx_norm) (abs_nonneg _)
          · intro q _ hq0
            have h0 : iteratedFDeriv ℝ q (fun _ : ℝ ↦ a_n m) x = 0 :=
              congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) hq0 (a_n m)) x
            simp [h0]
          · intro h0; simp at h0
        have ha_le := abs_ordinaryHypergeometricCoefficient_le_uniform α hn m
        have hB_nn := hB_t0 i
        calc (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i b_t x‖ *
                ‖iteratedFDeriv ℝ (l - i) (fun y : ℝ ↦ a_n m * y ^ m) x‖
            ≤ (l.choose i : ℝ) * B_t i *
                (|a_n m| * (((m : ℝ) + 1) ^ (l - i) * (R₁ ^ 2) ^ (m - (l - i)))) := by
              gcongr
              exact hB_t i x
          _ ≤ (l.choose i : ℝ) * B_t i *
                (ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m *
                  (((m : ℝ) + 1) ^ (l - i) * (R₁ ^ 2) ^ (m - (l - i)))) := by
              gcongr
          _ = (l.choose i : ℝ) * B_t i *
                (((m : ℝ) + 1) ^ (l - i) * (R₁ ^ 2) ^ (m - (l - i))) *
                ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m := by ring
      · have hopen : (Metric.closedBall (0 : ℝ) (R₁ ^ 2))ᶜ ∈ 𝓝 x :=
          isClosed_closedBall.isOpen_compl.mem_nhds hx
        have hev : g_m m =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          refine Filter.Eventually.mono hopen fun y hy ↦ ?_
          have hb0 : b_t y = 0 := b_t.zero_of_le_dist (by
            rw [Metric.mem_closedBall, not_le] at hy; exact hy.le)
          simp [g_m, hb0]
        rw [(hev.iteratedFDeriv ℝ l).self_of_nhds]
        have hcoeff := ordinaryHypergeometricCoefficient_nonneg_of_nonneg
          (div_nonneg (abs_nonneg α) two_pos.le)
          (add_nonneg (div_nonneg (abs_nonneg α) two_pos.le) zero_le_one) zero_lt_one m
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * B_t i *
            (((m : ℝ) + 1) ^ (l - i) * (R₁ ^ 2) ^ (m - (l - i))) :=
          Finset.sum_nonneg fun i _ ↦ by
            have := hB_t0 i
            positivity
        by_cases hl0 : l = 0
        · subst hl0; simp only [norm_iteratedFDeriv_zero, norm_zero]
          exact mul_nonneg hsum_nn hcoeff
        · rw [iteratedFDeriv_const_of_ne hl0 (0 : ℝ)]; simp only [Pi.zero_apply, norm_zero]
          exact mul_nonneg hsum_nn hcoeff
    have hv_sum : ∀ (l : ℕ), (l : ℕ∞) ≤ ⊤ → Summable (fun m : ℕ ↦
        (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * B_t i *
          (((m : ℝ) + 1) ^ (l - i) * (R₁ ^ 2) ^ (m - (l - i)))) *
        ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m) := by
      intro l _
      have hrew : (fun m : ℕ ↦
          (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * B_t i *
            (((m : ℝ) + 1) ^ (l - i) * (R₁ ^ 2) ^ (m - (l - i)))) *
          ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m) =
        fun m : ℕ ↦ ∑ i ∈ Finset.range (l + 1), ((l.choose i : ℝ) * B_t i) *
          (ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m *
            (((m : ℝ) + 1) ^ (l - i) * (R₁ ^ 2) ^ (m - (l - i)))) := by
        ext m; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hrew]
      exact summable_sum fun i _ ↦ Summable.mul_left _ (hsum_maj (l - i))
    have hev_F : (fun x : ℝ ↦ ∑' m : ℕ, g_m m x) =ᶠ[𝓝 t]
        ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) := by
      refine Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ht) fun y hy ↦ ?_
      have hb1 : b_t y = 1 := b_t.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      rw [ordinaryHypergeometric_eq_tsum]
      refine tsum_congr fun m ↦ ?_
      simp [g_m, hb1, a_n, ordinaryHypergeometricCoefficient]
    rw [← (hev_F.iteratedFDeriv ℝ j).self_of_nhds,
      iteratedFDeriv_tsum_apply hg_cd hv_sum hg_bound le_top t]
    refine le_trans ?_ (le_max_right 0 M_j)
    calc ‖∑' m : ℕ, iteratedFDeriv ℝ j (g_m m) t‖
        ≤ ∑' m : ℕ, ‖iteratedFDeriv ℝ j (g_m m) t‖ :=
          norm_tsum_le_tsum_norm ((hv_sum j le_top).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun m ↦ hg_bound j m t le_top))
      _ ≤ ∑' m : ℕ, (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B_t i *
            (((m : ℝ) + 1) ^ (j - i) * (R₁ ^ 2) ^ (m - (j - i)))) *
          ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m :=
          Summable.tsum_le_tsum (fun m ↦ hg_bound j m t le_top)
            ((hv_sum j le_top).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun m ↦ hg_bound j m t le_top))
            (hv_sum j le_top)
      _ = M_j := by
          have hrew : (fun m : ℕ ↦
              (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B_t i *
                (((m : ℝ) + 1) ^ (j - i) * (R₁ ^ 2) ^ (m - (j - i)))) *
              ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m) =
            fun m : ℕ ↦ ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * B_t i) *
              (ordinaryHypergeometricCoefficient (|α| / 2) (|α| / 2 + 1) 1 m *
                (((m : ℝ) + 1) ^ (j - i) * (R₁ ^ 2) ^ (m - (j - i)))) := by
            ext m; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hrew, Summable.tsum_finsetSum fun i _ ↦ Summable.mul_left _ (hsum_maj (j - i))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [tsum_mul_left]
  choose M_F hM_F0 hM_F using hF_bound
  let C_rad : ℝ := ∑ j ∈ Finset.range (k + 1), M_F j
  have hC_rad0 : 0 ≤ C_rad := Finset.sum_nonneg fun j _ ↦ hM_F0 j
  have hq_bound : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ∃ D_i : ℝ, 0 ≤ D_i ∧ ∀ z ∈ Metric.ball (0 : ℂ) R,
        ‖iteratedFDeriv ℝ i (fun w : ℂ ↦ ‖w‖ ^ 2) z‖ ≤ D_i := by
    intro i _ _
    have hcont : Continuous (fun z : ℂ ↦ ‖iteratedFDeriv ℝ i (fun w : ℂ ↦ ‖w‖ ^ 2) z‖) :=
      ((contDiff_id.norm_sq ℝ).continuous_iteratedFDeriv (le_top : (i : WithTop ℕ∞) ≤ ⊤)).norm
    obtain ⟨D_i, hD_i⟩ := (ProperSpace.isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max 0 D_i, le_max_left 0 D_i, fun z hz ↦ ?_⟩
    exact le_trans (le_trans (Real.le_norm_self _) (hD_i z (Metric.ball_subset_closedBall hz)))
      (le_max_right 0 D_i)
  let D_max : ℝ := 1 + ∑ i ∈ Finset.range (k + 1),
    if h : 1 ≤ i ∧ i ≤ k then (hq_bound i h.1 h.2).choose else 0
  have hD_ge1 : 1 ≤ D_max := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1),
        if h : 1 ≤ i ∧ i ≤ k then (hq_bound i h.1 h.2).choose else 0 :=
      Finset.sum_nonneg fun i _ ↦ by
        split_ifs with h
        · exact (hq_bound i h.1 h.2).choose_spec.1
        · exact le_rfl
    dsimp only [D_max]; linarith
  have hrad_comp_bound : ∀ (m : ℕ), m ≤ k → ∀ (n : ℕ), |α| / 2 + 1 + (k : ℝ) ≤ (n : ℝ) →
      ∀ z ∈ Metric.ball (0 : ℂ) R,
        ‖iteratedFDeriv ℝ m (fun w : ℂ ↦
          ((ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (‖w‖ ^ 2) : ℝ) : ℂ))
          z‖ ≤ (k ! : ℝ) * C_rad * D_max ^ k := by
    intro m hm n hn z hz
    have hn' : |α| / 2 + 1 ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hz_ball : ‖z‖ ^ 2 ∈ Metric.ball (0 : ℝ) (R ^ 2) := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
      have : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      nlinarith [norm_nonneg z]
    let Fn : ℝ → ℝ := ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1)
    have hFn_an : AnalyticOnNhd ℝ Fn (Metric.ball (0 : ℝ) 1) :=
      TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1)
    have hFn_cd : ContDiffOn ℝ ↑(⊤ : ℕ∞) Fn (Metric.ball (0 : ℝ) (R ^ 2)) :=
      ((hFn_an.contDiffOn Metric.isOpen_ball.uniqueDiffOn).mono
        (Metric.ball_subset_ball (by nlinarith))).of_le le_top
    have hnsq_cd : ContDiff ℝ ⊤ (fun w : ℂ ↦ ‖w‖ ^ 2) := contDiff_id.norm_sq ℝ
    have hcomp := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := (⊤ : ℕ∞))
      (g := Fn) (f := fun w : ℂ ↦ ‖w‖ ^ 2) (s := Metric.ball (0 : ℂ) R)
      (t := Metric.ball (0 : ℝ) (R ^ 2)) hFn_cd (hnsq_cd.of_le le_top).contDiffOn
      (n := m) (WithTop.coe_le_coe.mpr le_top)
      Metric.isOpen_ball.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn
      (fun w hw ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
        have : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
        nlinarith [norm_nonneg w])
      hz
      (C := C_rad) (D := D_max)
      (fun i hi ↦ by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
          ((hFn_an _ (Metric.ball_subset_ball (by nlinarith) hz_ball)).contDiffAt.of_le le_top)
          hz_ball]
        refine (hM_F i n hn' (‖z‖ ^ 2) hz_ball).trans ?_
        have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
        exact Finset.single_le_sum (fun j _ ↦ hM_F0 j) hmem)
      (fun i hi1 him ↦ by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
          (hnsq_cd.contDiffAt.of_le le_top) hz]
        have hik : 1 ≤ i ∧ i ≤ k := ⟨hi1, le_trans him hm⟩
        have hle1 : ‖iteratedFDeriv ℝ i (fun w : ℂ ↦ ‖w‖ ^ 2) z‖ ≤ D_max := by
          refine le_trans ((hq_bound i hik.1 hik.2).choose_spec.2 z hz) ?_
          have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
          have hnonneg : ∀ j ∈ Finset.range (k + 1),
              0 ≤ if h : 1 ≤ j ∧ j ≤ k then (hq_bound j h.1 h.2).choose else 0 := by
            intro j _
            split_ifs with h
            · exact (hq_bound j h.1 h.2).choose_spec.1
            · exact le_rfl
          have hsingle := Finset.single_le_sum hnonneg hmem
          rw [dite_eq_left_of_eq_true (eq_true hik)] at hsingle
          dsimp only [D_max]; linarith
        exact hle1.trans (le_self_pow₀ hD_ge1 (by omega)))
    have hcd_at : ContDiffAt ℝ ⊤ (Fn ∘ fun w : ℂ ↦ ‖w‖ ^ 2) z :=
      ((hFn_an _ (Metric.ball_subset_ball (by nlinarith) hz_ball)).contDiffAt).comp z
        ((contDiff_id.norm_sq ℝ).contDiffAt)
    have hcomp_eq : iteratedFDeriv ℝ m
        (fun w : ℂ ↦ ((Fn (‖w‖ ^ 2) : ℝ) : ℂ)) z =
        Complex.ofRealCLM.compContinuousMultilinearMap
          (iteratedFDeriv ℝ m (Fn ∘ fun w : ℂ ↦ ‖w‖ ^ 2) z) := by
      have hfn : (fun w : ℂ ↦ ((Fn (‖w‖ ^ 2) : ℝ) : ℂ)) =
          Complex.ofRealCLM ∘ (Fn ∘ fun w : ℂ ↦ ‖w‖ ^ 2) := rfl
      rw [hfn, Complex.ofRealCLM.iteratedFDeriv_comp_left hcd_at le_top]
    rw [hcomp_eq]
    have hclm_norm : ‖Complex.ofRealCLM‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have hiter_eq : iteratedFDerivWithin ℝ m (Fn ∘ fun w : ℂ ↦ ‖w‖ ^ 2)
        (Metric.ball (0 : ℂ) R) z = iteratedFDeriv ℝ m (Fn ∘ fun w : ℂ ↦ ‖w‖ ^ 2) z :=
      iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
        (hcd_at.of_le le_top) hz
    rw [hiter_eq] at hcomp
    calc ‖Complex.ofRealCLM.compContinuousMultilinearMap
            (iteratedFDeriv ℝ m (Fn ∘ fun w : ℂ ↦ ‖w‖ ^ 2) z)‖
        ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ m (Fn ∘ fun w : ℂ ↦ ‖w‖ ^ 2) z‖ :=
          Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ((m ! : ℝ) * C_rad * D_max ^ m) :=
          mul_le_mul hclm_norm hcomp (norm_nonneg _) zero_le_one
      _ = (m ! : ℝ) * C_rad * D_max ^ m := one_mul _
      _ ≤ (k ! : ℝ) * C_rad * D_max ^ k := by gcongr
  let C_final : ℝ := (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
    ((k ! : ℝ) * C_rad * D_max ^ k)
  refine ⟨C_final, by positivity, fun n hn z hz ↦ ?_⟩
  let Fn : ℝ → ℝ := ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1)
  have hFn_an : AnalyticOnNhd ℝ Fn (Metric.ball (0 : ℝ) 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1)
  have hrad_cd : ContDiffOn ℝ ⊤ (fun w : ℂ ↦ (Fn (‖w‖ ^ 2) : ℂ)) (Metric.ball (0 : ℂ) R) := by
    intro w hw
    have hball : ‖w‖ ^ 2 ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
      have : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
      nlinarith [norm_nonneg w]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w
      ((hFn_an _ hball).contDiffAt.comp w (contDiff_id.norm_sq ℝ).contDiffAt)).contDiffWithinAt
  have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞))
    (hrad_cd.of_le le_top) ((contDiff_id.pow n).of_le le_top).contDiffOn
    Metric.isOpen_ball.uniqueDiffOn hz (n := k) (WithTop.coe_le_coe.mpr le_top)
  have hmode_cd : ContDiffOn ℝ ⊤
      ((fun w : ℂ ↦ (Fn (‖w‖ ^ 2) : ℂ)) * (fun w : ℂ ↦ w ^ n)) (Metric.ball (0 : ℂ) R) :=
    hrad_cd.mul (contDiff_id.pow n).contDiffOn
  have hmode_eq : alphaModePos α n =
      (fun w : ℂ ↦ (Fn (‖w‖ ^ 2) : ℂ)) * (fun w : ℂ ↦ w ^ n) := rfl
  rw [hmode_eq,
    ← iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
      (((hmode_cd z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).of_le le_top) hz,
    mul_assoc]
  change ‖iteratedFDerivWithin ℝ k (fun w : ℂ ↦ (Fn (‖w‖ ^ 2) : ℂ) * w ^ n)
      (Metric.ball (0 : ℂ) R) z‖ ≤ _
  refine hmul.trans ?_
  dsimp only [C_final]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
      (((hrad_cd z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).of_le le_top) hz,
    iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
      ((contDiff_id.pow n).contDiffAt) hz]
  have h1 := hrad_comp_bound i hik n hn z hz
  have hz_le : ‖z‖ ≤ R := (Metric.ball_subset_closedBall hz) |> fun h ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using h
  have h2 := norm_iteratedFDeriv_pow_le n (k - i) hR0.le hz_le
  have hpow_le : ((n : ℝ) + 1) ^ (k - i) ≤ ((n : ℝ) + 1) ^ k :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.sub_le k i)
  have hR_le : R ^ (n - (k - i)) ≤ R ^ (n - k) := by
    refine pow_le_pow_of_le_one hR0.le hR1.le ?_
    omega
  calc (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun w : ℂ ↦ (Fn (‖w‖ ^ 2) : ℂ)) z‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun w : ℂ ↦ w ^ n) z‖
      ≤ (k.choose i : ℝ) * ((k ! : ℝ) * C_rad * D_max ^ k) *
          (((n : ℝ) + 1) ^ (k - i) * R ^ (n - (k - i))) := by gcongr
    _ ≤ (k.choose i : ℝ) * ((k ! : ℝ) * C_rad * D_max ^ k) *
          (((n : ℝ) + 1) ^ k * R ^ (n - k)) := by gcongr
    _ ≤ ((k.choose i : ℝ) * ((k ! : ℝ) * C_rad * D_max ^ k)) *
          (((n : ℝ) + 1) ^ k * R ^ (n - k)) := le_of_eq (by ring)

/-! ### Localized smooth cutoff and termwise $\alpha$-harmonicity -/

private theorem exists_smooth_local_alphaSeries {α : ℝ} {c : ℤ → ℂ}
    (hc : alphaSeriesGrowthCond c) {z₀ : ℂ} (hz₀ : z₀ ∈ unitDisk) :
    ∃ (f_pos f_neg : ℕ → ℂ → ℂ),
      (∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (f_pos n)) ∧
      (∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (f_neg n)) ∧
      (∀ n : ℕ, f_pos n =ᶠ[𝓝 z₀] fun z ↦ c n * alphaModePos α n z) ∧
      (∀ n : ℕ, f_neg n =ᶠ[𝓝 z₀]
        fun z ↦ c (-((n + 1 : ℕ) : ℤ)) * alphaModeNeg α (n + 1) z) ∧
      (∀ k : ℕ, ∃ v_pos v_neg : ℕ → ℝ,
        Summable v_pos ∧ Summable v_neg ∧
        (∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (f_pos n) z‖ ≤ v_pos n) ∧
        (∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (f_neg n) z‖ ≤ v_neg n)) ∧
      ((fun z ↦ (∑' n : ℕ, f_pos n z) + (∑' n : ℕ, f_neg n z)) =ᶠ[𝓝 z₀]
        alphaSeries α c) := by
  set R : ℝ := (‖z₀‖ + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg z₀]
  have hR1 : R < 1 := by dsimp only [R]; linarith [mem_unitDisk_iff.mp hz₀]
  have hz₀R : z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith [mem_unitDisk_iff.mp hz₀]
  set R₁ : ℝ := (R + 1) / 2
  have hRR₁ : R < R₁ := by dsimp only [R₁]; linarith
  have hR₁1 : R₁ < 1 := by dsimp only [R₁]; linarith
  have hR₁0 : 0 < R₁ := by linarith
  set R₂ : ℝ := (R₁ + 1) / 2
  have hR₁R₂ : R₁ < R₂ := by dsimp only [R₂]; linarith
  have hR₂1 : R₂ < 1 := by dsimp only [R₂]; linarith
  have hR₂0 : 0 < R₂ := by linarith
  set r : ℝ := (R₂ + 1) / 2
  have hR₂r : R₂ < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨hsum_pos, hsum_neg⟩ := (alphaSeriesGrowthCond_iff_summable c).mp hc r hr0.le hr1
  let b : ContDiffBump (0 : ℂ) := ⟨R, R₁, hR0, hRR₁⟩
  have hb_top : ContDiff ℝ (⊤ : ℕ∞) (b : ℂ → ℝ) := b.contDiff
  have hb_bound : ∀ j : ℕ, ∃ B_j : ℝ, 0 ≤ B_j ∧ ∀ z : ℂ, ‖iteratedFDeriv ℝ j b z‖ ≤ B_j := by
    intro j
    have hcont : Continuous (fun z : ℂ ↦ ‖iteratedFDeriv ℝ j b z‖) :=
      (hb_top.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨B_j, hB_j⟩ := (ProperSpace.isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max 0 B_j, le_max_left 0 B_j, fun z ↦ ?_⟩
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R₁
    · exact le_trans (le_trans (Real.le_norm_self _) (hB_j z hz)) (le_max_right 0 B_j)
    · have hopen : (Metric.closedBall (0 : ℂ) R₁)ᶜ ∈ 𝓝 z :=
        isClosed_closedBall.isOpen_compl.mem_nhds hz
      have hev : (b : ℂ → ℝ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        refine Filter.Eventually.mono hopen fun y hy ↦ b.zero_of_le_dist ?_
        rw [Metric.mem_closedBall, not_le] at hy; exact hy.le
      rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [iteratedFDeriv_const_of_ne hj0]; simp
  choose B_b hB_b0 hB_b using hb_bound
  have hpoly_sum : ∀ (d : ℤ → ℂ) (k : ℕ),
      Summable (fun n : ℕ ↦ ‖d n‖ * r ^ n) →
      Summable (fun n : ℕ ↦ ‖d n‖ * (((n : ℝ) + 1) ^ k * R₂ ^ (n - k))) := by
    intro d k hd
    have hratio_pos : 0 < R₂ / r := div_pos hR₂0 hr0
    have hratio_lt1 : R₂ / r < 1 := (div_lt_one hr0).mpr hR₂r
    have hlim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ k * R₂ ^ (n - k)) / r ^ n)
        Filter.atTop (𝓝 0) := by
      have hlim_poly := tendsto_nat_add_one_pow_mul_pow_atTop_nhds_zero k hratio_pos hratio_lt1
      have hzero : (R₂ ^ k)⁻¹ * (0 : ℝ) = 0 := mul_zero _
      have hlim_mul :
          Tendsto (fun m : ℕ ↦ (R₂ ^ k)⁻¹ * (((m : ℝ) + 1) ^ k * (R₂ / r) ^ m))
            Filter.atTop (𝓝 0) := by
        simpa [hzero] using Tendsto.const_mul ((R₂ ^ k)⁻¹ : ℝ) hlim_poly
      refine squeeze_zero_norm' ?_ hlim_mul
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Real.norm_of_nonneg (by positivity)]
      have hsub : n = (n - k) + k := (Nat.sub_add_cancel hn).symm
      have hR2_ne : R₂ ^ k ≠ 0 := pow_ne_zero k hR₂0.ne'
      generalize R₂ = q at hR2_ne ⊢
      have h1 : q ^ (n - k) * q ^ k * (q ^ k)⁻¹ = q ^ (n - k) := by
        rw [mul_assoc, mul_inv_cancel₀ hR2_ne, mul_one]
      calc (((n : ℝ) + 1) ^ k * q ^ (n - k)) / r ^ n
          = (((n : ℝ) + 1) ^ k * (q ^ (n - k) * q ^ k * (q ^ k)⁻¹)) / r ^ n := by rw [h1]
        _ = (q ^ k)⁻¹ * (((n : ℝ) + 1) ^ k * (q ^ (n - k) * q ^ k) / r ^ n) := by ring
        _ ≤ (q ^ k)⁻¹ * (((n : ℝ) + 1) ^ k * (q / r) ^ n) := le_of_eq (by
            generalize r = u
            rw [← pow_add, ← hsub, div_pow, mul_div_assoc])
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) + 1) ^ k * R₂ ^ (n - k) ≤ r ^ n :=
      (hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦
        ((div_lt_one (pow_pos hr0 n)).mp hn).le
    refine Summable.of_norm_bounded_eventually hd
      (Nat.cofinite_eq_atTop ▸ hev.mono fun n hn ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  have hmodePos_cd : ∀ n : ℕ, ContDiffOn ℝ ⊤ (alphaModePos α n) (Metric.ball 0 R₂) := by
    intro n w hw
    let Fn : ℝ → ℝ := ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1)
    have hFn_an : AnalyticOnNhd ℝ Fn (Metric.ball (0 : ℝ) 1) :=
      TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1)
    have hball : ‖w‖ ^ 2 ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
      have : ‖w‖ < R₂ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      nlinarith [norm_nonneg w]
    have hrad : ContDiffWithinAt ℝ ⊤ (fun y : ℂ ↦ (Fn (‖y‖ ^ 2) : ℂ)) (Metric.ball 0 R₂) w :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp w
        ((hFn_an _ hball).contDiffAt.comp w (contDiff_id.norm_sq ℝ).contDiffAt)).contDiffWithinAt
    exact hrad.mul ((contDiff_id.pow n).contDiffOn w hw)
  have hmodeNeg_cd : ∀ n : ℕ, ContDiffOn ℝ ⊤ (alphaModeNeg α n) (Metric.ball 0 R₂) := by
    intro n
    have hstar : alphaModeNeg α n = Complex.conjLIE ∘ alphaModePos α n := by
      ext w; simp [alphaModeNeg_def, alphaModePos_def, mul_comm]
    rw [hstar]
    exact Complex.conjLIE.contDiff.comp_contDiffOn (hmodePos_cd n)
  let f_pos : ℕ → ℂ → ℂ := fun n z ↦ b z • (c n * alphaModePos α n z)
  let f_neg : ℕ → ℂ → ℂ := fun n z ↦ b z • (c (-((n + 1 : ℕ) : ℤ)) * alphaModeNeg α (n + 1) z)
  have hf_pos_cd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (f_pos n) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R₂
    · exact hb_top.contDiffAt.smul
        (((contDiffAt_const (c := c n)).mul
          ((hmodePos_cd n z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz))).of_le le_top)
    · have hout : z ∈ (Metric.closedBall (0 : ℂ) R₁)ᶜ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        linarith
      have hev : f_pos n =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        refine Filter.Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds hout) fun y hy ↦ ?_
        have hb0 : b y = 0 := b.zero_of_le_dist (by
          rw [Metric.mem_closedBall, not_le] at hy; exact hy.le)
        simp [f_pos, hb0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hf_neg_cd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (f_neg n) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R₂
    · exact hb_top.contDiffAt.smul
        (((contDiffAt_const (c := c (-((n + 1 : ℕ) : ℤ)))).mul
          ((hmodeNeg_cd (n + 1) z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz))).of_le le_top)
    · have hout : z ∈ (Metric.closedBall (0 : ℂ) R₁)ᶜ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        linarith
      have hev : f_neg n =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        refine Filter.Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds hout) fun y hy ↦ ?_
        have hb0 : b y = 0 := b.zero_of_le_dist (by
          rw [Metric.mem_closedBall, not_le] at hy; exact hy.le)
        simp [f_neg, hb0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hmode_unif : ∀ k : ℕ, ∃ M_k : ℝ, 0 ≤ M_k ∧
      ∀ n : ℕ, |α| / 2 + 1 + (k : ℝ) ≤ (n : ℝ) →
        ∀ z ∈ Metric.ball (0 : ℂ) R₂,
          ‖iteratedFDeriv ℝ k (alphaModePos α n) z‖ ≤ M_k * ((n : ℝ) + 1) ^ k * R₂ ^ (n - k) ∧
          ‖iteratedFDeriv ℝ k (alphaModeNeg α n) z‖ ≤ M_k * ((n : ℝ) + 1) ^ k * R₂ ^ (n - k) := by
    intro k
    obtain ⟨M_k, hM_k0, hM_k⟩ := exists_uniform_bound_alphaModePos α hR₂0 hR₂1 k
    refine ⟨M_k, hM_k0, fun n hn z hz ↦ ⟨hM_k n hn z hz, ?_⟩⟩
    have hstar : alphaModeNeg α n = Complex.conjLIE ∘ alphaModePos α n := by
      ext w; simp [alphaModeNeg_def, alphaModePos_def, mul_comm]
    rw [hstar, Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    exact hM_k n hn z hz
  choose M_mode hM_mode0 hM_mode using hmode_unif
  have hbound_pos : ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧
      ∀ n : ℕ, |α| / 2 + 1 + (k : ℝ) ≤ (n : ℝ) → ∀ z : ℂ,
        ‖iteratedFDeriv ℝ k (f_pos n) z‖ ≤
          C_k * (‖c n‖ * (((n : ℝ) + 1) ^ k * R₂ ^ (n - k))) := by
    intro k
    let C_k : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B_b i * M_mode (k - i)
    refine ⟨max 0 C_k, le_max_left 0 C_k, fun n hn z ↦ ?_⟩
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R₂
    · have hcd_cm : ContDiffOn ℝ ⊤ (fun w : ℂ ↦ c n * alphaModePos α n w) (Metric.ball 0 R₂) :=
        contDiffOn_const.mul (hmodePos_cd n)
      have hb_cd : ContDiffOn ℝ ↑(⊤ : ℕ∞) (fun w : ℂ ↦ b w) (Metric.ball 0 R₂) :=
        b.contDiff.contDiffOn
      have hcd_cm' : ContDiffOn ℝ ↑(⊤ : ℕ∞) (fun w : ℂ ↦ c n * alphaModePos α n w)
          (Metric.ball 0 R₂) := hcd_cm.of_le le_top
      have hsmul := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (𝕜' := ℝ) (N := (⊤ : ℕ∞))
        hb_cd hcd_cm' Metric.isOpen_ball.uniqueDiffOn hz (n := k)
        (WithTop.coe_le_coe.mpr le_top)
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
        ((hf_pos_cd n).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hz]
      refine hsmul.trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 0 C_k) (by positivity))
      dsimp only [C_k]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
        ((hb_cd z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz) |>.of_le
          (WithTop.coe_le_coe.mpr le_top)) hz,
        iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
        ((hcd_cm' z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz) |>.of_le
          (WithTop.coe_le_coe.mpr le_top)) hz]
      have hconst_mul :
          ‖iteratedFDeriv ℝ (k - i) (fun w : ℂ ↦ c n * alphaModePos α n w) z‖ ≤
            ‖c n‖ * ‖iteratedFDeriv ℝ (k - i) (alphaModePos α n) z‖ := by
        have hfn : (fun w : ℂ ↦ c n * alphaModePos α n w) =
            (ContinuousLinearMap.mul ℝ ℂ (c n)) ∘ alphaModePos α n := rfl
        have hcd_at : ContDiffAt ℝ ⊤ (alphaModePos α n) z :=
          (hmodePos_cd n z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
        rw [hfn]
        refine ((ContinuousLinearMap.mul ℝ ℂ (c n)).norm_iteratedFDeriv_comp_left
          hcd_at le_top).trans ?_
        gcongr
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by simp
      have hn' : |α| / 2 + 1 + ((k - i : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : ((k - i : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k i)
        linarith
      have hmode_le := (hM_mode (k - i) n hn' z hz).1
      have hpow_le : ((n : ℝ) + 1) ^ (k - i) ≤ ((n : ℝ) + 1) ^ k :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.sub_le k i)
      have hR_le : R₂ ^ (n - (k - i)) ≤ R₂ ^ (n - k) := by
        refine pow_le_pow_of_le_one hR₂0.le hR₂1.le ?_
        omega
      have hM0 : 0 ≤ M_mode (k - i) := hM_mode0 (k - i)
      have hB0 : 0 ≤ B_b i := hB_b0 i
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i b z‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun w : ℂ ↦ c n * alphaModePos α n w) z‖
          ≤ (k.choose i : ℝ) * B_b i *
              (‖c n‖ * (M_mode (k - i) * ((n : ℝ) + 1) ^ (k - i) * R₂ ^ (n - (k - i)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hB_b i z) (Nat.cast_nonneg _))
              (hconst_mul.trans (mul_le_mul_of_nonneg_left hmode_le (norm_nonneg _)))
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB0)
        _ ≤ (k.choose i : ℝ) * B_b i *
              (‖c n‖ * (M_mode (k - i) * ((n : ℝ) + 1) ^ k * R₂ ^ (n - k))) := by gcongr
        _ = (k.choose i : ℝ) * B_b i * M_mode (k - i) *
              (‖c n‖ * (((n : ℝ) + 1) ^ k * R₂ ^ (n - k))) := by ring
    · have hout : z ∈ (Metric.closedBall (0 : ℂ) R₁)ᶜ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        linarith
      have hev : f_pos n =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        refine Filter.Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds hout) fun y hy ↦ ?_
        have hb0 : b y = 0 := b.zero_of_le_dist (by
          rw [Metric.mem_closedBall, not_le] at hy; exact hy.le)
        simp [f_pos, hb0]
      rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
      by_cases hk0 : k = 0
      · subst hk0; simp only [norm_iteratedFDeriv_zero, norm_zero]; positivity
      · rw [iteratedFDeriv_const_of_ne hk0 (0 : ℂ)]
        simp only [Pi.zero_apply, norm_zero]
        positivity
  choose C_pos hC_pos0 hC_pos using hbound_pos
  have hbound_neg : ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧
      ∀ n : ℕ, |α| / 2 + 1 + (k : ℝ) ≤ (n : ℝ) → ∀ z : ℂ,
        ‖iteratedFDeriv ℝ k (f_neg n) z‖ ≤
          C_k * (‖c (-((n + 1 : ℕ) : ℤ))‖ * (((n + 1 : ℕ) + 1 : ℝ) ^ k * R₂ ^ (n + 1 - k))) := by
    intro k
    let C_k : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B_b i * M_mode (k - i)
    refine ⟨max 0 C_k, le_max_left 0 C_k, fun n hn z ↦ ?_⟩
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R₂
    · have hcd_cm : ContDiffOn ℝ ⊤
          (fun w : ℂ ↦ c (-((n + 1 : ℕ) : ℤ)) * alphaModeNeg α (n + 1) w) (Metric.ball 0 R₂) :=
        contDiffOn_const.mul (hmodeNeg_cd (n + 1))
      have hb_cd : ContDiffOn ℝ ↑(⊤ : ℕ∞) (fun w : ℂ ↦ b w) (Metric.ball 0 R₂) :=
        b.contDiff.contDiffOn
      have hcd_cm' : ContDiffOn ℝ ↑(⊤ : ℕ∞)
          (fun w : ℂ ↦ c (-((n + 1 : ℕ) : ℤ)) * alphaModeNeg α (n + 1) w) (Metric.ball 0 R₂) :=
        hcd_cm.of_le le_top
      have hsmul := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (𝕜' := ℝ) (N := (⊤ : ℕ∞))
        hb_cd hcd_cm' Metric.isOpen_ball.uniqueDiffOn hz (n := k)
        (WithTop.coe_le_coe.mpr le_top)
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
        ((hf_neg_cd n).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hz]
      refine hsmul.trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 0 C_k) (by positivity))
      dsimp only [C_k]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
        ((hb_cd z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz) |>.of_le
          (WithTop.coe_le_coe.mpr le_top)) hz,
        iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
        ((hcd_cm' z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz) |>.of_le
          (WithTop.coe_le_coe.mpr le_top)) hz]
      have hconst_mul :
          ‖iteratedFDeriv ℝ (k - i)
              (fun w : ℂ ↦ c (-((n + 1 : ℕ) : ℤ)) * alphaModeNeg α (n + 1) w) z‖ ≤
            ‖c (-((n + 1 : ℕ) : ℤ))‖ *
              ‖iteratedFDeriv ℝ (k - i) (alphaModeNeg α (n + 1)) z‖ := by
        have hfn : (fun w : ℂ ↦ c (-((n + 1 : ℕ) : ℤ)) * alphaModeNeg α (n + 1) w) =
            (ContinuousLinearMap.mul ℝ ℂ (c (-((n + 1 : ℕ) : ℤ)))) ∘ alphaModeNeg α (n + 1) := rfl
        have hcd_at : ContDiffAt ℝ ⊤ (alphaModeNeg α (n + 1)) z :=
          (hmodeNeg_cd (n + 1) z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
        rw [hfn]
        refine ((ContinuousLinearMap.mul ℝ ℂ (c (-((n + 1 : ℕ) : ℤ)))).norm_iteratedFDeriv_comp_left
          hcd_at le_top).trans ?_
        gcongr
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by simp
      have hn' : |α| / 2 + 1 + ((k - i : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        have : ((k - i : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k i)
        push_cast; linarith
      have hmode_le := (hM_mode (k - i) (n + 1) hn' z hz).2
      have hpow_le : (((n + 1 : ℕ) : ℝ) + 1) ^ (k - i) ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ k :=
        pow_le_pow_right₀ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.sub_le k i)
      have hR_le : R₂ ^ (n + 1 - (k - i)) ≤ R₂ ^ (n + 1 - k) := by
        refine pow_le_pow_of_le_one hR₂0.le hR₂1.le ?_
        omega
      have hM0 : 0 ≤ M_mode (k - i) := hM_mode0 (k - i)
      have hB0 : 0 ≤ B_b i := hB_b0 i
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i b z‖ *
              ‖iteratedFDeriv ℝ (k - i)
                (fun w : ℂ ↦ c (-((n + 1 : ℕ) : ℤ)) * alphaModeNeg α (n + 1) w) z‖
          ≤ (k.choose i : ℝ) * B_b i *
              (‖c (-((n + 1 : ℕ) : ℤ))‖ *
                (M_mode (k - i) * (((n + 1 : ℕ) : ℝ) + 1) ^ (k - i) * R₂ ^ (n + 1 - (k - i)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hB_b i z) (Nat.cast_nonneg _))
              (hconst_mul.trans (mul_le_mul_of_nonneg_left hmode_le (norm_nonneg _)))
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB_b0 i))
        _ ≤ (k.choose i : ℝ) * B_b i *
              (‖c (-((n + 1 : ℕ) : ℤ))‖ *
                (M_mode (k - i) * (((n + 1 : ℕ) : ℝ) + 1) ^ k * R₂ ^ (n + 1 - k))) := by gcongr
        _ = (k.choose i : ℝ) * B_b i * M_mode (k - i) *
              (‖c (-((n + 1 : ℕ) : ℤ))‖ *
                ((((n + 1 : ℕ) + 1 : ℝ) ^ k * R₂ ^ (n + 1 - k)))) := by push_cast; ring
    · have hout : z ∈ (Metric.closedBall (0 : ℂ) R₁)ᶜ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        linarith
      have hev : f_neg n =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        refine Filter.Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds hout) fun y hy ↦ ?_
        have hb0 : b y = 0 := b.zero_of_le_dist (by
          rw [Metric.mem_closedBall, not_le] at hy; exact hy.le)
        simp [f_neg, hb0]
      rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
      by_cases hk0 : k = 0
      · subst hk0; simp only [norm_iteratedFDeriv_zero, norm_zero]; positivity
      · rw [iteratedFDeriv_const_of_ne hk0 (0 : ℂ)]
        simp only [Pi.zero_apply, norm_zero]
        positivity
  choose C_neg hC_neg0 hC_neg using hbound_neg
  refine ⟨f_pos, f_neg, hf_pos_cd, hf_neg_cd, ?_, ?_, ?_, ?_⟩
  · intro n
    refine Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz₀R) fun z hz ↦ ?_
    simp [f_pos, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  · intro n
    refine Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz₀R) fun z hz ↦ ?_
    simp [f_neg, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  · intro k
    refine ⟨fun n ↦ C_pos k * (‖c n‖ * (((n : ℝ) + 1) ^ k * R₂ ^ (n - k))),
      fun n ↦ C_neg k * (‖c (-((n + 1 : ℕ) : ℤ))‖ *
        (((n + 1 : ℕ) + 1 : ℝ) ^ k * R₂ ^ (n + 1 - k))),
      Summable.mul_left (C_pos k) (hpoly_sum c k hsum_pos), ?_, ?_, ?_⟩
    · have h1 := (hpoly_sum (fun m : ℤ ↦ c (-m)) k (by
        simpa using hsum_neg)).comp_injective (add_left_injective (1 : ℕ))
      have h3 : (fun n : ℕ ↦ C_neg k * (‖c (-((n + 1 : ℕ) : ℤ))‖ *
          (((n + 1 : ℕ) + 1 : ℝ) ^ k * R₂ ^ (n + 1 - k)))) =
          fun n : ℕ ↦ C_neg k *
            ((fun m : ℕ ↦ ‖c (-((m : ℤ)))‖ * (((m : ℝ) + 1) ^ k * R₂ ^ (m - k))) (n + 1)) := by
        ext n; simp [Nat.cast_add]
      rw [h3]
      exact Summable.mul_left (C_neg k) h1
    · filter_upwards [eventually_ge_atTop (Nat.ceil (|α| / 2 + 1 + (k : ℝ)))] with n hn z
      exact hC_pos k n (Nat.ceil_le.mp hn) z
    · filter_upwards [eventually_ge_atTop (Nat.ceil (|α| / 2 + 1 + (k : ℝ)))] with n hn z
      exact hC_neg k n (Nat.ceil_le.mp hn) z
  · refine Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz₀R) fun z hz ↦ ?_
    have hb1 : b z = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp [alphaSeries_def, f_pos, f_neg, hb1]

private theorem fderiv_tsum_of_eventually_bound {g : ℕ → ℂ → ℂ} {v : ℕ → ℝ}
    (hg_diff : ∀ n : ℕ, Differentiable ℝ (g n))
    (hv : Summable v)
    (hbd : ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℂ, ‖fderiv ℝ (g n) z‖ ≤ v n)
    (hg_sum : ∀ z : ℂ, Summable (fun n : ℕ ↦ g n z))
    (z : ℂ) :
    fderiv ℝ (fun w ↦ ∑' n : ℕ, g n w) z = ∑' n : ℕ, fderiv ℝ (g n) z := by
  rw [Filter.eventually_atTop] at hbd
  obtain ⟨N, hN⟩ := hbd
  have hsplit : (fun w ↦ ∑' n : ℕ, g n w) =
      (fun w ↦ (∑ n ∈ Finset.range N, g n w) +
        ∑' n : {n : ℕ // N ≤ n}, g n w) := by
    ext w
    have h1 := (hg_sum w).sum_add_tsum_nat_add N
    have h2 : (∑' k : ℕ, g (k + N) w) = ∑' n : {n : ℕ // N ≤ n}, g n w := by
      let e : ℕ ≃ {n : ℕ // N ≤ n} :=
        { toFun := fun k ↦ ⟨k + N, Nat.le_add_left N k⟩
          invFun := fun n ↦ n.1 - N
          left_inv := fun k ↦ Nat.add_sub_cancel k N
          right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.2) }
      exact e.tsum_eq (fun n ↦ g n.1 w)
    rw [← h1, h2]
  have htail_fd : HasFDerivAt (fun w ↦ ∑' n : {n : ℕ // N ≤ n}, g n w)
      (∑' n : {n : ℕ // N ≤ n}, fderiv ℝ (g n) z) z :=
    hasFDerivAt_tsum (hv.subtype _) (fun n x ↦ (hg_diff n x).hasFDerivAt)
      (fun n x ↦ hN n.1 n.2 x) ((hg_sum z).subtype _) z
  have hhead_fd : HasFDerivAt (fun w ↦ ∑ n ∈ Finset.range N, g n w)
      (∑ n ∈ Finset.range N, fderiv ℝ (g n) z) z :=
    HasFDerivAt.fun_sum fun n _ ↦ (hg_diff n z).hasFDerivAt
  rw [hsplit]
  change fderiv ℝ ((fun w ↦ ∑ n ∈ Finset.range N, g n w) +
      (fun w ↦ ∑' n : {n : ℕ // N ≤ n}, g n w)) z = ∑' n : ℕ, fderiv ℝ (g n) z
  rw [(hhead_fd.add htail_fd).fderiv]
  have hfd_sum : Summable (fun n : ℕ ↦ fderiv ℝ (g n) z) :=
    Summable.of_norm_bounded_eventually hv
      (Nat.cofinite_eq_atTop ▸ Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hN n hn z⟩)
  have h1 := hfd_sum.sum_add_tsum_nat_add N
  have h2 : (∑' k : ℕ, fderiv ℝ (g (k + N)) z) =
      ∑' n : {n : ℕ // N ≤ n}, fderiv ℝ (g n) z := by
    let e : ℕ ≃ {n : ℕ // N ≤ n} :=
      { toFun := fun k ↦ ⟨k + N, Nat.le_add_left N k⟩
        invFun := fun n ↦ n.1 - N
        left_inv := fun k ↦ Nat.add_sub_cancel k N
        right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.2) }
    exact e.tsum_eq (fun n ↦ fderiv ℝ (g n.1) z)
  rw [← h1, h2]

private theorem isAlphaHarmonic_tsum_of_local {α : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ unitDisk)
    {g m : ℕ → ℂ → ℂ} {d : ℕ → ℂ}
    (hg_cd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (g n))
    (hev : ∀ n : ℕ, g n =ᶠ[𝓝 z₀] fun z ↦ d n * m n z)
    (hm_harm : ∀ n : ℕ, IsAlphaHarmonic α (m n))
    {v₀ v₁ v₂ : ℕ → ℝ}
    (hv₀ : Summable v₀) (hv₁ : Summable v₁) (hv₂ : Summable v₂)
    (hb₀ : ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℂ, ‖iteratedFDeriv ℝ 0 (g n) z‖ ≤ v₀ n)
    (hb₁ : ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℂ, ‖iteratedFDeriv ℝ 1 (g n) z‖ ≤ v₁ n)
    (hb₂ : ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℂ, ‖iteratedFDeriv ℝ 2 (g n) z‖ ≤ v₂ n)
    (hS_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∑' n : ℕ, g n z)) :
    alphaOperator α (fun z ↦ ∑' n : ℕ, g n z) z₀ = 0 := by
  let S : ℂ → ℂ := fun z ↦ ∑' n : ℕ, g n z
  have hsum0 : ∀ z : ℂ, Summable (fun n : ℕ ↦ g n z) := fun z ↦
    Summable.of_norm_bounded_eventually hv₀
      (Nat.cofinite_eq_atTop ▸ hb₀.mono fun n hn ↦ by simpa [norm_iteratedFDeriv_zero] using hn z)
  have hb₁' : ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℂ, ‖fderiv ℝ (g n) z‖ ≤ v₁ n :=
    hb₁.mono fun n hn z ↦ by simpa [norm_iteratedFDeriv_one] using hn z
  have hsum1 : ∀ z : ℂ, Summable (fun n : ℕ ↦ fderiv ℝ (g n) z) := fun z ↦
    Summable.of_norm_bounded_eventually hv₁ (Nat.cofinite_eq_atTop ▸ hb₁'.mono fun n hn ↦ hn z)
  have hfd_S : ∀ z : ℂ, fderiv ℝ S z = ∑' n : ℕ, fderiv ℝ (g n) z :=
    fderiv_tsum_of_eventually_bound (fun n ↦ (hg_cd n).differentiable (by decide)) hv₁ hb₁' hsum0
  have h2_bound : ∀ (v : ℂ), ∀ᶠ n : ℕ in Filter.atTop, ∀ w : ℂ,
      ‖fderiv ℝ (fun y ↦ fderiv ℝ (g n) y v) w‖ ≤ ‖v‖ * v₂ n := by
    intro v
    refine hb₂.mono fun n hn w ↦ ?_
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (g n)) w :=
      (hg_cd n).contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))
    have hle1 := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) hcd1 (c := v)
      (le_rfl : ((1 : ℕ∞) : WithTop ℕ∞) ≤ 1)
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at hle1
    have h2_le : ‖fderiv ℝ (fderiv ℝ (g n)) w‖ ≤ ‖iteratedFDeriv ℝ 2 (g n) w‖ := by
      let L := (continuousMultilinearCurryFin1 ℝ ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
      have hL_norm : ‖L‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m ↦ by simp [L]
      have hfd_eq : fderiv ℝ (g n) = L ∘ iteratedFDeriv ℝ 1 (g n) := by
        ext y u; simp [L]
      have h1_cd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 1 (g n)) w :=
        (hg_cd n).contDiffAt.iteratedFDeriv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))
      rw [hfd_eq, (L.hasFDerivAt.comp w (h1_cd.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
      have hiter2 : ‖iteratedFDeriv ℝ 2 (g n) w‖ = ‖fderiv ℝ (iteratedFDeriv ℝ 1 (g n)) w‖ := by
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
      rw [hiter2]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hL_norm)
    exact hle1.trans ((mul_le_mul_of_nonneg_left h2_le (norm_nonneg v)).trans
      (mul_le_mul_of_nonneg_left (hn w) (norm_nonneg v)))
  have h2_sum : ∀ (v : ℂ), Summable (fun n : ℕ ↦ fderiv ℝ (fun w ↦ fderiv ℝ (g n) w v) z₀ v) := by
    intro v
    refine Summable.of_norm_bounded_eventually (Summable.mul_left ‖v‖ (Summable.mul_left ‖v‖ hv₂))
      (Nat.cofinite_eq_atTop ▸ (h2_bound v).mono fun n hn ↦ ?_)
    calc ‖fderiv ℝ (fun w ↦ fderiv ℝ (g n) w v) z₀ v‖
        ≤ ‖fderiv ℝ (fun w ↦ fderiv ℝ (g n) w v) z₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖v‖ * v₂ n) * ‖v‖ := by gcongr; exact hn z₀
      _ = ‖v‖ * (‖v‖ * v₂ n) := by ring
  have hdir_S : ∀ (v : ℂ),
      fderiv ℝ (fun w ↦ fderiv ℝ S w v) z₀ v =
        ∑' n : ℕ, fderiv ℝ (fun w ↦ fderiv ℝ (g n) w v) z₀ v := by
    intro v
    have hfun : (fun w ↦ fderiv ℝ S w v) = fun w ↦ ∑' n : ℕ, fderiv ℝ (g n) w v := by
      ext w
      rw [hfd_S w]
      exact (ContinuousLinearMap.apply ℝ ℂ v).map_tsum (hsum1 w)
    rw [hfun]
    have hsum_dir : ∀ w : ℂ, Summable (fun n : ℕ ↦ fderiv ℝ (g n) w v) := fun w ↦
      Summable.of_norm_bounded_eventually (Summable.mul_left ‖v‖ hv₁)
        (Nat.cofinite_eq_atTop ▸ hb₁'.mono fun n hn ↦ by
          calc ‖fderiv ℝ (g n) w v‖ ≤ ‖fderiv ℝ (g n) w‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ v₁ n * ‖v‖ := by gcongr; exact hn w
            _ = ‖v‖ * v₁ n := mul_comm _ _)
    have hres := fderiv_tsum_of_eventually_bound
      (fun n ↦ (((hg_cd n).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))).clm_apply
        contDiff_const).differentiable one_ne_zero)
      (Summable.mul_left ‖v‖ hv₂) (h2_bound v) hsum_dir z₀
    rw [hres]
    have hsum_dir2 : Summable (fun n : ℕ ↦ fderiv ℝ (fun w ↦ fderiv ℝ (g n) w v) z₀) :=
      Summable.of_norm_bounded_eventually (Summable.mul_left ‖v‖ hv₂)
        (Nat.cofinite_eq_atTop ▸ (h2_bound v).mono fun n hn ↦ hn z₀)
    exact (ContinuousLinearMap.apply ℝ ℂ v).map_tsum hsum_dir2
  have hfd_z0 : fderiv ℝ S z₀ z₀ = ∑' n : ℕ, fderiv ℝ (g n) z₀ z₀ := by
    rw [hfd_S z₀]
    exact (ContinuousLinearMap.apply ℝ ℂ z₀).map_tsum (hsum1 z₀)
  have hlap_n : ∀ n : ℕ, Laplacian.laplacian (g n) z₀ =
      fderiv ℝ (fun w ↦ fderiv ℝ (g n) w 1) z₀ 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ (g n) w Complex.I) z₀ Complex.I := by
    intro n
    have hcd1n : ContDiffAt ℝ 1 (fderiv ℝ (g n)) z₀ :=
      (hg_cd n).contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))
    exact TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      (hcd1n.differentiableAt one_ne_zero)
  have hlap_z0 : Laplacian.laplacian S z₀ = ∑' n : ℕ, Laplacian.laplacian (g n) z₀ := by
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ S) z₀ :=
      hS_cd.contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
        (hcd1.differentiableAt one_ne_zero), hdir_S 1, hdir_S Complex.I,
      ← (h2_sum 1).tsum_add (h2_sum Complex.I)]
    exact tsum_congr fun n ↦ (hlap_n n).symm
  have hsum_fd_z0 : Summable (fun n : ℕ ↦ fderiv ℝ (g n) z₀ z₀) :=
    (ContinuousLinearMap.apply ℝ ℂ z₀).summable (hsum1 z₀)
  have hsum_lap_z0 : Summable (fun n : ℕ ↦ Laplacian.laplacian (g n) z₀) := by
    have hfun : (fun n : ℕ ↦ Laplacian.laplacian (g n) z₀) =
        fun n : ℕ ↦ fderiv ℝ (fun w ↦ fderiv ℝ (g n) w 1) z₀ 1 +
          fderiv ℝ (fun w ↦ fderiv ℝ (g n) w Complex.I) z₀ Complex.I := funext hlap_n
    rw [hfun]
    exact (h2_sum 1).add (h2_sum Complex.I)
  have heq_tsum : alphaOperator α S z₀ = ∑' n : ℕ, alphaOperator α (g n) z₀ := by
    rw [alphaOperator_def, hfd_z0, hlap_z0]
    dsimp only [S]
    have h1 := (Summable.mul_left
      ((-(α ^ 2 / 4) * (1 - ‖z₀‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) (hsum0 z₀)).tsum_add
      (Summable.mul_left
        ((α / 2 * (1 - ‖z₀‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) hsum_fd_z0)
    have h2 := ((Summable.mul_left
      ((-(α ^ 2 / 4) * (1 - ‖z₀‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) (hsum0 z₀)).add
      (Summable.mul_left
        ((α / 2 * (1 - ‖z₀‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) hsum_fd_z0)).tsum_add
      (Summable.mul_left
        (((1 / 4 : ℝ) * (1 - ‖z₀‖ ^ 2) ^ (-α) : ℝ) : ℂ) hsum_lap_z0)
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← h1, ← h2]
    rfl
  have hterm_zero : ∀ n : ℕ, alphaOperator α (g n) z₀ = 0 := by
    intro n
    have hev_n : g n =ᶠ[𝓝 z₀] (ContinuousLinearMap.mul ℝ ℂ (d n)) ∘ m n := hev n
    have hfd_n : fderiv ℝ (g n) z₀ z₀ = d n * fderiv ℝ (m n) z₀ z₀ := by
      rw [Filter.EventuallyEq.fderiv_eq hev_n,
        fderiv_comp z₀ (ContinuousLinearMap.mul ℝ ℂ (d n)).differentiableAt
          (((hm_harm n).1 z₀ hz₀).differentiableWithinAt two_ne_zero
            |>.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀))]
      simp
    have hlap_gn : Laplacian.laplacian (g n) z₀ = d n * Laplacian.laplacian (m n) z₀ := by
      have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (g n)) z₀ :=
        (hg_cd n).contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))
      have hcd1_m : ContDiffAt ℝ 1 (fderiv ℝ (m n)) z₀ :=
        (((hm_harm n).1 z₀ hz₀).contDiffAt
          (Metric.isOpen_ball.mem_nhds hz₀)).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
          (hcd1.differentiableAt one_ne_zero),
        TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
          (hcd1_m.differentiableAt one_ne_zero)]
      have hdir_n : ∀ v : ℂ,
          fderiv ℝ (fun w ↦ fderiv ℝ (g n) w v) z₀ v =
            d n * fderiv ℝ (fun w ↦ fderiv ℝ (m n) w v) z₀ v := by
        intro v
        have hev_v : (fun w ↦ fderiv ℝ (g n) w v) =ᶠ[𝓝 z₀]
            (ContinuousLinearMap.mul ℝ ℂ (d n)) ∘
              (fun w ↦ fderiv ℝ (m n) w v) := by
          refine ((Filter.EventuallyEq.fderiv (𝕜 := ℝ) (hev n)).and
            (Metric.isOpen_ball.mem_nhds hz₀)).mono fun w ⟨hw, hw_ball⟩ ↦ ?_
          dsimp only [Function.comp_apply]
          rw [hw, fderiv_const_mul (((hm_harm n).1.differentiableOn two_ne_zero
            |>.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)))]
          simp
        rw [Filter.EventuallyEq.fderiv_eq hev_v, fderiv_comp z₀
          (ContinuousLinearMap.mul ℝ ℂ (d n)).differentiableAt
          ((hcd1_m.differentiableAt one_ne_zero).clm_apply (differentiableAt_const v))]
        simp
      rw [hdir_n 1, hdir_n Complex.I]
      ring
    have hop_mode := (hm_harm n).2 z₀ hz₀
    rw [alphaOperator_def, (hev n).self_of_nhds, hfd_n, hlap_gn]
    rw [alphaOperator_def] at hop_mode
    linear_combination d n * hop_mode
  rw [heq_tsum, tsum_congr hterm_zero, tsum_zero]

/-! ### Main $C^\infty(\mathbb{D})$ convergence and $\alpha$-harmonicity theorems -/

/-- **Theorem A (smoothness, `\label{1.5}`–`\label{1.6}`)**: for every $\alpha \in \mathbb{R}$ and
any coefficient sequence $\{c_n\}_{n \in \mathbb{Z}}$ satisfying the root-test growth bound
$\limsup_{|n| \to \infty} |c_n|^{1/|n|} \le 1$, the series expansion `alphaSeries α c` is
$C^\infty$-smooth on $\mathbb{D}$. -/
theorem contDiffOn_top_alphaSeries_of_growthCond {α : ℝ} {c : ℤ → ℂ}
    (hc : alphaSeriesGrowthCond c) :
    ContDiffOn ℝ (⊤ : ℕ∞) (alphaSeries α c) unitDisk := by
  intro z₀ hz₀
  obtain ⟨f_pos, f_neg, hf_pos_cd, hf_neg_cd, _, _, hbounds, hev⟩ :=
    exists_smooth_local_alphaSeries (α := α) hc hz₀
  choose v_pos v_neg hv_pos hv_neg hb_pos hb_neg using hbounds
  have hsum_fpos : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∑' n : ℕ, f_pos n z) := by
    refine contDiff_tsum_of_eventually (𝕜 := ℝ) (N := (⊤ : ℕ∞)) hf_pos_cd
      (v := v_pos) (fun k _ ↦ hv_pos k) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact hb_pos k
  have hsum_fneg : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∑' n : ℕ, f_neg n z) := by
    refine contDiff_tsum_of_eventually (𝕜 := ℝ) (N := (⊤ : ℕ∞)) hf_neg_cd
      (v := v_neg) (fun k _ ↦ hv_neg k) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact hb_neg k
  exact ((hsum_fpos.add hsum_fneg).contDiffAt.congr_of_eventuallyEq
    hev.symm).contDiffWithinAt

/-- **Theorem A (direct direction, `\label{1.5}`–`\label{1.6}`)**: for every $\alpha \in \mathbb{R}$
and any coefficient sequence $\{c_n\}_{n \in \mathbb{Z}}$ satisfying the root-test growth bound
$\limsup_{|n| \to \infty} |c_n|^{1/|n|} \le 1$, the series expansion `alphaSeries α c` is
$\alpha$-harmonic on $\mathbb{D}$. -/
theorem isAlphaHarmonic_alphaSeries_of_growthCond {α : ℝ} {c : ℤ → ℂ}
    (hc : alphaSeriesGrowthCond c) :
    IsAlphaHarmonic α (alphaSeries α c) := by
  have hcd := contDiffOn_top_alphaSeries_of_growthCond (α := α) hc
  refine ⟨hcd.of_le (by decide), fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨f_pos, f_neg, hf_pos_cd, hf_neg_cd, hev_pos, hev_neg, hbounds, hev_sum⟩ :=
    exists_smooth_local_alphaSeries (α := α) hc hz₀
  choose v_pos v_neg hv_pos hv_neg hb_pos hb_neg using hbounds
  let S_pos : ℂ → ℂ := fun z ↦ ∑' n : ℕ, f_pos n z
  let S_neg : ℂ → ℂ := fun z ↦ ∑' n : ℕ, f_neg n z
  have hS_pos_cd : ContDiff ℝ (⊤ : ℕ∞) S_pos := by
    refine contDiff_tsum_of_eventually (𝕜 := ℝ) (N := (⊤ : ℕ∞)) hf_pos_cd
      (v := v_pos) (fun k _ ↦ hv_pos k) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact hb_pos k
  have hS_neg_cd : ContDiff ℝ (⊤ : ℕ∞) S_neg := by
    refine contDiff_tsum_of_eventually (𝕜 := ℝ) (N := (⊤ : ℕ∞)) hf_neg_cd
      (v := v_neg) (fun k _ ↦ hv_neg k) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact hb_neg k
  have hop_add : alphaOperator α (alphaSeries α c) z₀ =
      alphaOperator α S_pos z₀ + alphaOperator α S_neg z₀ := by
    have hev_fd : fderiv ℝ (alphaSeries α c) =ᶠ[𝓝 z₀] fderiv ℝ (S_pos + S_neg) :=
      Filter.EventuallyEq.fderiv hev_sum.symm
    have hfd_add : fderiv ℝ (alphaSeries α c) z₀ z₀ =
        fderiv ℝ S_pos z₀ z₀ + fderiv ℝ S_neg z₀ z₀ := by
      rw [hev_fd.self_of_nhds,
        ((hS_pos_cd.differentiable (by decide) z₀).hasFDerivAt.add
          (hS_neg_cd.differentiable (by decide) z₀).hasFDerivAt).fderiv]
      simp
    have hlap_add : Laplacian.laplacian (alphaSeries α c) z₀ =
        Laplacian.laplacian S_pos z₀ + Laplacian.laplacian S_neg z₀ := by
      have hfd_pos_cd : ContDiffAt ℝ 1 (fderiv ℝ S_pos) z₀ :=
        hS_pos_cd.contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))
      have hfd_neg_cd : ContDiffAt ℝ 1 (fderiv ℝ S_neg) z₀ :=
        hS_neg_cd.contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))
      have hfd_sum_cd : ContDiffAt ℝ 1 (fderiv ℝ (alphaSeries α c)) z₀ :=
        (hfd_pos_cd.add hfd_neg_cd).congr_of_eventuallyEq (by
          refine hev_fd.mono fun w hw ↦ ?_
          rw [hw, ((hS_pos_cd.differentiable (by decide) w).hasFDerivAt.add
            (hS_neg_cd.differentiable (by decide) w).hasFDerivAt).fderiv])
      rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
          (hfd_sum_cd.differentiableAt one_ne_zero),
        TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
          (hfd_pos_cd.differentiableAt one_ne_zero),
        TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
          (hfd_neg_cd.differentiableAt one_ne_zero)]
      have hdir_sum : ∀ v : ℂ,
          fderiv ℝ (fun w ↦ fderiv ℝ (alphaSeries α c) w v) z₀ v =
            fderiv ℝ (fun w ↦ fderiv ℝ S_pos w v) z₀ v +
              fderiv ℝ (fun w ↦ fderiv ℝ S_neg w v) z₀ v := by
        intro v
        have hev_v : (fun w ↦ fderiv ℝ (alphaSeries α c) w v) =ᶠ[𝓝 z₀]
            (fun w ↦ fderiv ℝ S_pos w v) + (fun w ↦ fderiv ℝ S_neg w v) := by
          refine hev_fd.mono fun w hw ↦ ?_
          dsimp only [Pi.add_apply]
          rw [hw, ((hS_pos_cd.differentiable (by decide) w).hasFDerivAt.add
            (hS_neg_cd.differentiable (by decide) w).hasFDerivAt).fderiv]
          simp
        rw [Filter.EventuallyEq.fderiv_eq hev_v,
          (((hfd_pos_cd.differentiableAt one_ne_zero).clm_apply
              (differentiableAt_const v)).hasFDerivAt.add
            ((hfd_neg_cd.differentiableAt one_ne_zero).clm_apply
              (differentiableAt_const v)).hasFDerivAt).fderiv]
        simp
      rw [hdir_sum 1, hdir_sum Complex.I]
      ring
    rw [alphaOperator_def, alphaOperator_def, alphaOperator_def, ← hev_sum.self_of_nhds,
      hfd_add, hlap_add]
    dsimp only [S_pos, S_neg, Pi.add_apply]
    ring
  have hop_Spos : alphaOperator α S_pos z₀ = 0 :=
    isAlphaHarmonic_tsum_of_local hz₀ hf_pos_cd hev_pos (isAlphaHarmonic_alphaModePos α)
      (hv_pos 0) (hv_pos 1) (hv_pos 2) (hb_pos 0) (hb_pos 1) (hb_pos 2) hS_pos_cd
  have hop_Sneg : alphaOperator α S_neg z₀ = 0 :=
    isAlphaHarmonic_tsum_of_local hz₀ hf_neg_cd hev_neg
      (fun n ↦ isAlphaHarmonic_alphaModeNeg α (n + 1))
      (hv_neg 0) (hv_neg 1) (hv_neg 2) (hb_neg 0) (hb_neg 1) (hb_neg 2) hS_neg_cd
  rw [hop_add, hop_Spos, hop_Sneg, add_zero]

end Papers.arxiv_2410_12137
