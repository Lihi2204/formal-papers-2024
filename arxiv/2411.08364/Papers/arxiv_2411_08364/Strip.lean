module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Roy, Kevin You, "Non-zero values of
   a family of approximations of a class of $L$-functions", arXiv:2411.08364,
   https://arxiv.org/abs/2411.08364. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LittlewoodRectangle.Basic
public import Papers.arxiv_2411_08364.Defs

import PaperLib.Analysis.Complex.LittlewoodRectangle.Backlund
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2411_08364.DirichletEstimates
import Papers.arxiv_2411_08364.GammaRatio

/-!
# Zero-Free Strip and Horizontal Backlund Argument Bound

This module establishes the zero-free vertical strip and exterior disk/lower bounds of Roy and
You (`arXiv:2411.08364`, Theorem 1.7 and Remark 1.8) together with the Jensen--Backlund horizontal
argument variation bound (`\eqref{bdphi2}` and `\eqref{bdphi4}`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_strip_bounds_of_F_bound`: parametric
  zero-free strip and exterior disk/lower bounds given an explicit polynomial-in-$N$ growth bound
  with $\mu < 2A\gamma$.
* `GeneralDirichletSeries.strip_zero_free_region`: Theorem 1.7 establishing the zero-free strip
  $|{\mathrm{Re}(s)}| < \sigma_a N^\gamma$
  and exterior behavior for $\mathrm{Im}(s) \ge T_0$.
* `Papers.arxiv_2411_08364.riemannZetaSeries_strip_of_one_lt_gamma`: Remark 1.8 specialization
  of Theorem 1.7 to `riemannZetaSeries` for every $\gamma > 1$.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_horiz_argLift_bound`: Backlund
  horizontal argument variation bound $|\theta(b_r) - \theta(a_l)| \le C_h N^\gamma \log T$ on
  $[a_l, b_r] \subseteq [-\sigma_a N^\gamma, \sigma_a N^\gamma]$ (`\eqref{bdphi2}` and
  `\eqref{bdphi4}`).

## Source correspondence

`main.tex` (`arXiv:2411.08364`):
* Section 1, Theorem 1.7 (`\label{Strip}`, `main.tex:291-295`) and Section 3 (`main.tex:501-553`):
  `GeneralDirichletSeries.exists_strip_bounds_of_F_bound`,
  `GeneralDirichletSeries.strip_zero_free_region`
* Section 1, Remark 1.8 (`main.tex:303-308`): `riemannZetaSeries_strip_of_one_lt_gamma`
* Section 4.3 (`\label{ssec:horizontal-edges}`, `\eqref{bdphi2}`, `\eqref{bdphi4}`,
  `main.tex:637-694`): `GeneralDirichletSeries.exists_horiz_argLift_bound`

## Formalization Notes

Theorem 1.7 (`\label{Strip}`, `main.tex:291-295`) states the exterior disk as
$D(|a_1 - a|, |a_1 - a|/2)$ when $a \neq a_1$, whereas the proof (`main.tex:521`) yields
$|\zeta_N(s) - a_1| \le |a_1 - a|/2$, i.e. center $a_1 - a$; Theorem 1.7 also requires
$N \ge 2$. `strip_zero_free_region` states the repaired disk centered at `d.a 1 - a` for
$N \ge 2$; see `README.md#formalization-notes`,
`Papers.arxiv_2411_08364.errata_strip_disk_center`, and
`Papers.arxiv_2411_08364.errata_N_eq_one_counterexample`.
-/

public section

namespace Papers.arxiv_2411_08364

open Complex Filter Metric Set Topology

namespace GeneralDirichletSeries

/-! ### 1. Zero-Free Strip and Exterior Bounds -/

private lemma mul_rpow_neg_lt_of_le {C b ε x : ℝ} (hC : 0 < C) (hb : 1 < b) (hε : 0 < ε)
    (hx : (Real.log (C / ε) + 1) / Real.log b ≤ x) :
    C * b ^ (-x) < ε := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  have h1 : Real.log (C / ε) + 1 ≤ x * Real.log b := (div_le_iff₀ hlogb_pos).mp hx
  have h2 : -x * Real.log b < -Real.log (C / ε) := by linarith
  have h3 : Real.log b * (-x) < Real.log (ε / C) := by
    rw [show Real.log (ε / C) = -Real.log (C / ε) by rw [← Real.log_inv, inv_div]]
    linarith
  have hexp : b ^ (-x) < ε / C := by
    rw [Real.rpow_def_of_pos hb_pos, ← Real.exp_log (div_pos hε hC)]
    exact Real.exp_lt_exp.mpr h3
  calc C * b ^ (-x) < C * (ε / C) := mul_lt_mul_of_pos_left hexp hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma exists_right_strip_sigma (d : GeneralDirichletSeries)
    {C_F μ ν : ℝ} (hC : 0 < C_F)
    (hF : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖d.F N s‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖d.F N ((d.δ : ℂ) - s)‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν))
    {γ : ℝ} (hγ : 0 < γ) (hμγ : μ < 2 * d.A * γ)
    {t₀ : ℝ}
    (hdecay : ∀ (ε μ ν c γ : ℝ), 0 < ε → 0 < c → 0 < γ → μ < 2 * d.A * γ →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, σ₀ * (N : ℝ) ^ γ ≤ s.re → t₀ ≤ |s.im| →
          ‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν) * c ^ s.re < ε)
    (a : ℂ) :
    ∃ σ_R : ℝ, 0 < σ_R ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, σ_R * (N : ℝ) ^ γ ≤ s.re → t₀ ≤ |s.im| →
        (a ≠ d.a 1 → d.h N a s ∈ Metric.ball (d.a 1 - a) (‖d.a 1 - a‖ / 2)) ∧
        (a = d.a 1 → d.h N a s * (d.lam 2 : ℂ) ^ s ∈ Metric.ball (d.a 2) (‖d.a 2‖ / 2)) := by
  by_cases ha : a = d.a 1
  · set δ₂ : ℝ := ‖d.a 2‖
    have hδ₂ : 0 < δ₂ := norm_pos_iff.mpr d.a_two_ne_zero
    obtain ⟨σ_F, C₂, hC₂, hF₂⟩ := d.exists_norm_F_sub_a_one_mul_lam_two_sub_a_two_le
    have hlam2_pos : 0 < d.lam 2 := d.lam_pos (by norm_num)
    have hratio : 1 < d.lam 3 / d.lam 2 := (one_lt_div hlam2_pos).mpr d.lam_two_lt_lam_three
    let σ_F' : ℝ := max 1 (max σ_F ((Real.log (C₂ / (δ₂ / 4)) + 1) /
      Real.log (d.lam 3 / d.lam 2)))
    obtain ⟨σ_G, hσ_G, hG⟩ := hdecay (δ₂ / (4 * C_F)) μ ν (d.lam 2) γ
      (by positivity) hlam2_pos hγ hμγ
    refine ⟨max σ_F' σ_G, lt_of_lt_of_le hσ_G (le_max_right _ _), fun {N} hN s hsre hsim ↦ ?_⟩
    refine ⟨fun hne ↦ (hne ha).elim, fun _ ↦ ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hNγ : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN_ge hγ.le
    have hσ_R_pos : 0 < max σ_F' σ_G := lt_of_lt_of_le hσ_G (le_max_right _ _)
    have hsre_ge_σR : max σ_F' σ_G ≤ s.re :=
      (le_mul_of_one_le_right hσ_R_pos.le hNγ).trans hsre
    have hsre_ge_σF' : σ_F' ≤ s.re := (le_max_left _ _).trans hsre_ge_σR
    have hsre_ge_σF : σ_F ≤ s.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hsre_ge_σF'
    have hsre_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hsre_ge_σF')
    have hsre_G : σ_G * (N : ℝ) ^ γ ≤ s.re :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hsre
    have hterm1 : ‖(d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2‖ < δ₂ / 4 := by
      have h1 := hF₂ N hN s hsre_ge_σF
      have h2 : C₂ * (d.lam 3 / d.lam 2) ^ (-s.re) < δ₂ / 4 :=
        mul_rpow_neg_lt_of_le hC₂ hratio (by positivity)
          (((le_max_right _ _).trans (le_max_right _ _)).trans hsre_ge_σF')
      exact h1.trans_lt h2
    have hterm2 : ‖d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s‖ < δ₂ / 4 := by
      have hG_bd := hG N hN1 s hsre_G hsim
      have hF_bd := (hF N hN1 s).2
      rw [abs_of_pos hsre_pos] at hF_bd
      have hlam_norm : ‖(d.lam 2 : ℂ) ^ s‖ = (d.lam 2) ^ s.re :=
        Complex.norm_cpow_eq_rpow_re_of_pos hlam2_pos s
      rw [norm_mul, norm_mul, hlam_norm]
      calc ‖d.G s‖ * ‖d.F N ((d.δ : ℂ) - s)‖ * (d.lam 2) ^ s.re
          ≤ ‖d.G s‖ * (C_F * (N : ℝ) ^ (μ * s.re + ν)) * (d.lam 2) ^ s.re := by
            gcongr
        _ = C_F * (‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν) * (d.lam 2) ^ s.re) := by ring
        _ < C_F * (δ₂ / (4 * C_F)) := mul_lt_mul_of_pos_left hG_bd hC
        _ = δ₂ / 4 := by field_simp [hC.ne']
    have heq : d.h N a s * (d.lam 2 : ℂ) ^ s - d.a 2 =
        ((d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2) +
          d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s := by
      rw [d.h_def, d.zetaApprox_def, ha]
      ring
    rw [Metric.mem_ball, Complex.dist_eq, heq]
    calc ‖((d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2) +
          d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s‖
        ≤ ‖(d.F N s - d.a 1) * (d.lam 2 : ℂ) ^ s - d.a 2‖ +
          ‖d.G s * d.F N ((d.δ : ℂ) - s) * (d.lam 2 : ℂ) ^ s‖ := norm_add_le _ _
      _ < δ₂ / 4 + δ₂ / 4 := add_lt_add hterm1 hterm2
      _ = ‖d.a 2‖ / 2 := by dsimp [δ₂]; ring
  · set δ₁ : ℝ := ‖d.a 1 - a‖
    have hδ₁ : 0 < δ₁ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha))
    obtain ⟨σ_F, C₁, hC₁, hF₁⟩ := d.exists_norm_F_sub_a_one_le
    let σ_F' : ℝ := max 1 (max σ_F ((Real.log (C₁ / (δ₁ / 4)) + 1) / Real.log (d.lam 2)))
    obtain ⟨σ_G, hσ_G, hG⟩ := hdecay (δ₁ / (4 * C_F)) μ ν 1 γ
      (by positivity) zero_lt_one hγ hμγ
    refine ⟨max σ_F' σ_G, lt_of_lt_of_le hσ_G (le_max_right _ _), fun {N} hN s hsre hsim ↦ ?_⟩
    refine ⟨fun _ ↦ ?_, fun heq ↦ (ha heq).elim⟩
    have hN1 : 1 ≤ N := by omega
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hNγ : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN_ge hγ.le
    have hσ_R_pos : 0 < max σ_F' σ_G := lt_of_lt_of_le hσ_G (le_max_right _ _)
    have hsre_ge_σR : max σ_F' σ_G ≤ s.re :=
      (le_mul_of_one_le_right hσ_R_pos.le hNγ).trans hsre
    have hsre_ge_σF' : σ_F' ≤ s.re := (le_max_left _ _).trans hsre_ge_σR
    have hsre_ge_σF : σ_F ≤ s.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hsre_ge_σF'
    have hsre_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hsre_ge_σF')
    have hsre_G : σ_G * (N : ℝ) ^ γ ≤ s.re :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hsre
    have hterm1 : ‖d.F N s - d.a 1‖ < δ₁ / 4 := by
      have h1 := hF₁ N hN1 s hsre_ge_σF
      have h2 : C₁ * (d.lam 2) ^ (-s.re) < δ₁ / 4 :=
        mul_rpow_neg_lt_of_le hC₁ d.one_lt_lam_two (by positivity)
          (((le_max_right _ _).trans (le_max_right _ _)).trans hsre_ge_σF')
      exact h1.trans_lt h2
    have hterm2 : ‖d.G s * d.F N ((d.δ : ℂ) - s)‖ < δ₁ / 4 := by
      have hG_bd := hG N hN1 s hsre_G hsim
      rw [Real.one_rpow, mul_one] at hG_bd
      have hF_bd := (hF N hN1 s).2
      rw [abs_of_pos hsre_pos] at hF_bd
      rw [norm_mul]
      calc ‖d.G s‖ * ‖d.F N ((d.δ : ℂ) - s)‖
          ≤ ‖d.G s‖ * (C_F * (N : ℝ) ^ (μ * s.re + ν)) := by gcongr
        _ = C_F * (‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν)) := by ring
        _ < C_F * (δ₁ / (4 * C_F)) := mul_lt_mul_of_pos_left hG_bd hC
        _ = δ₁ / 4 := by field_simp [hC.ne']
    have heq : d.h N a s - (d.a 1 - a) = (d.F N s - d.a 1) + d.G s * d.F N ((d.δ : ℂ) - s) := by
      rw [d.h_def, d.zetaApprox_def]
      ring
    rw [Metric.mem_ball, Complex.dist_eq, heq]
    calc ‖(d.F N s - d.a 1) + d.G s * d.F N ((d.δ : ℂ) - s)‖
        ≤ ‖d.F N s - d.a 1‖ + ‖d.G s * d.F N ((d.δ : ℂ) - s)‖ := norm_add_le _ _
      _ < δ₁ / 4 + δ₁ / 4 := add_lt_add hterm1 hterm2
      _ = ‖d.a 1 - a‖ / 2 := by dsimp [δ₁]; ring

private lemma exists_left_strip_sigma (d : GeneralDirichletSeries)
    {C_F μ ν : ℝ} (hC : 0 < C_F) (hμ : 0 < μ) (hν : 0 < ν)
    (hF : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖d.F N s‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖d.F N ((d.δ : ℂ) - s)‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν))
    {γ : ℝ} (hγ : 0 < γ) (hμγ : μ < 2 * d.A * γ)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hdecay : ∀ (ε μ ν c γ : ℝ), 0 < ε → 0 < c → 0 < γ → μ < 2 * d.A * γ →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, σ₀ * (N : ℝ) ^ γ ≤ s.re → t₀ ≤ |s.im| →
          ‖d.G s‖ * (N : ℝ) ^ (μ * s.re + ν) * c ^ s.re < ε)
    (a : ℂ) :
    ∃ σ_L : ℝ, 0 < σ_L ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, s.re ≤ -(σ_L * (N : ℝ) ^ γ) → t₀ ≤ s.im →
        1 < ‖d.h N a s‖ := by
  let ν' : ℝ := ν + μ * |d.δ|
  let M_a : ℝ := C_F + ‖a‖ + 1
  have hM_a : 0 < M_a := by positivity
  have hnorm_sub_le : ∀ {N : ℕ} {s : ℂ}, 2 ≤ N → 0 ≤ (d.δ : ℝ) - s.re → s.re ≤ 0 →
      ‖d.F N s - a‖ + 1 ≤ M_a * (N : ℝ) ^ (μ * (d.δ - s.re) + ν') := by
    intro N s hN hwre hsre_nonpos
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hF_bd := (hF N (by omega) s).1
    have hexp_le : μ * |s.re| + ν ≤ μ * (d.δ - s.re) + ν' := by
      rw [abs_of_nonpos hsre_nonpos]
      have hδ : -d.δ ≤ |d.δ| := neg_le_abs d.δ
      dsimp [ν']
      nlinarith
    have hN_pow_mono : (N : ℝ) ^ (μ * |s.re| + ν) ≤ (N : ℝ) ^ (μ * (d.δ - s.re) + ν') :=
      Real.rpow_le_rpow_of_exponent_le hN1 hexp_le
    have hN_pow_ge_one : (1 : ℝ) ≤ (N : ℝ) ^ (μ * (d.δ - s.re) + ν') :=
      Real.one_le_rpow hN1 (by dsimp [ν']; positivity)
    calc ‖d.F N s - a‖ + 1
        ≤ ‖d.F N s‖ + ‖a‖ + 1 := by linarith [norm_sub_le (d.F N s) a]
      _ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) + (‖a‖ + 1) := by linarith
      _ ≤ C_F * (N : ℝ) ^ (μ * (d.δ - s.re) + ν') +
            (‖a‖ + 1) * (N : ℝ) ^ (μ * (d.δ - s.re) + ν') := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) hN_pow_ge_one
      _ = M_a * (N : ℝ) ^ (μ * (d.δ - s.re) + ν') := by dsimp [M_a]; ring
  have finish_from_ineq : ∀ {N : ℕ} {s : ℂ}, t₀ ≤ s.im →
      ‖d.G ((d.δ : ℂ) - s)‖ * (‖d.F N s - a‖ + 1) < ‖d.F N ((d.δ : ℂ) - s)‖ →
      1 < ‖d.h N a s‖ := by
    intro N s hsim hineq
    set w : ℂ := (d.δ : ℂ) - s
    have hsim_ne : s.im ≠ 0 := (ht₀.trans_le hsim).ne'
    have hwim_ne : w.im ≠ 0 := by simp [w, hsim_ne]
    have hGw_pos : 0 < ‖d.G w‖ := norm_pos_iff.mpr (d.G_ne_zero_of_im_ne_zero hwim_ne)
    have hGG : d.G s * d.G w = 1 := d.G_mul_G_sub hsim_ne
    have hprod_eq : d.G w * d.h N a s = d.F N w + d.G w * (d.F N s - a) := by
      rw [d.h_def, d.zetaApprox_def]
      calc d.G w * (d.F N s + d.G s * d.F N w - a)
          = (d.G s * d.G w) * d.F N w + d.G w * (d.F N s - a) := by ring
        _ = d.F N w + d.G w * (d.F N s - a) := by rw [hGG, one_mul]
    have htri : ‖d.F N w‖ - ‖d.G w * (d.F N s - a)‖ ≤ ‖d.F N w + d.G w * (d.F N s - a)‖ := by
      have h := norm_sub_le (d.F N w + d.G w * (d.F N s - a)) (d.G w * (d.F N s - a))
      rw [add_sub_cancel_right] at h
      linarith
    have hlt : ‖d.G w‖ < ‖d.G w‖ * ‖d.h N a s‖ := by
      calc ‖d.G w‖
          = ‖d.G w‖ * (‖d.F N s - a‖ + 1) - ‖d.G w‖ * ‖d.F N s - a‖ := by ring
        _ < ‖d.F N w‖ - ‖d.G w‖ * ‖d.F N s - a‖ := by linarith
        _ = ‖d.F N w‖ - ‖d.G w * (d.F N s - a)‖ := by rw [norm_mul]
        _ ≤ ‖d.F N w + d.G w * (d.F N s - a)‖ := htri
        _ = ‖d.G w * d.h N a s‖ := by rw [hprod_eq]
        _ = ‖d.G w‖ * ‖d.h N a s‖ := norm_mul _ _
    exact (lt_mul_iff_one_lt_right hGw_pos).mp hlt
  by_cases ha1 : d.a 1 = 0
  · set δ₂ : ℝ := ‖d.a 2‖
    have hδ₂ : 0 < δ₂ := norm_pos_iff.mpr d.a_two_ne_zero
    obtain ⟨σ_F, C₂, hC₂, hF₂⟩ := d.exists_norm_F_sub_a_one_mul_lam_two_sub_a_two_le
    have hlam2_pos : 0 < d.lam 2 := d.lam_pos (by norm_num)
    have hratio : 1 < d.lam 3 / d.lam 2 := (one_lt_div hlam2_pos).mpr d.lam_two_lt_lam_three
    let σ_F' : ℝ := max 1 (max σ_F ((Real.log (C₂ / (δ₂ / 2)) + 1) /
      Real.log (d.lam 3 / d.lam 2)))
    obtain ⟨σ_G, hσ_G, hG⟩ := hdecay (δ₂ / (2 * M_a)) μ ν' (d.lam 2) γ
      (by positivity) hlam2_pos hγ hμγ
    let σ_w : ℝ := max σ_F' σ_G
    have hσ_w : 0 < σ_w := lt_of_lt_of_le hσ_G (le_max_right _ _)
    let σ_L : ℝ := 2 * σ_w + |d.δ| + 1
    refine ⟨σ_L, by positivity, fun {N} hN s hsre hsim ↦ ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hNγ : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN_ge hγ.le
    set w : ℂ := (d.δ : ℂ) - s
    have hwre_eq : w.re = d.δ - s.re := by simp [w]
    have hwre_ge_w : σ_w * (N : ℝ) ^ γ ≤ w.re := by
      have h1 : σ_L * (N : ℝ) ^ γ ≤ -s.re := by linarith
      have h2 : -|d.δ| ≤ d.δ := neg_abs_le d.δ
      have h3 : |d.δ| ≤ |d.δ| * (N : ℝ) ^ γ := le_mul_of_one_le_right (abs_nonneg _) hNγ
      have h4 : 0 ≤ σ_w * (N : ℝ) ^ γ := by positivity
      dsimp [σ_L] at h1
      nlinarith
    have hwre_ge_σw : σ_w ≤ w.re := (le_mul_of_one_le_right hσ_w.le hNγ).trans hwre_ge_w
    have hwre_ge_σF' : σ_F' ≤ w.re := (le_max_left _ _).trans hwre_ge_σw
    have hwre_ge_σF : σ_F ≤ w.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hwre_ge_σF'
    have hwre_nonneg : 0 ≤ w.re := (hσ_w.trans_le hwre_ge_σw).le
    have hsre_nonpos : s.re ≤ 0 := by
      have : 0 < σ_L * (N : ℝ) ^ γ := by positivity
      linarith
    have hwim : t₀ ≤ |w.im| := by
      have hwim_eq : |w.im| = |s.im| := by simp [w]
      rw [hwim_eq]
      exact hsim.trans (le_abs_self s.im)
    have hF_lower : δ₂ / 2 < ‖d.F N w‖ * (d.lam 2) ^ w.re := by
      have h1 := hF₂ N hN w hwre_ge_σF
      rw [ha1, sub_zero] at h1
      have h2 : C₂ * (d.lam 3 / d.lam 2) ^ (-w.re) < δ₂ / 2 :=
        mul_rpow_neg_lt_of_le hC₂ hratio (by positivity)
          (((le_max_right _ _).trans (le_max_right _ _)).trans hwre_ge_σF')
      have h3 : ‖d.F N w * (d.lam 2 : ℂ) ^ w - d.a 2‖ < δ₂ / 2 := h1.trans_lt h2
      have htri : δ₂ - ‖d.F N w * (d.lam 2 : ℂ) ^ w‖ ≤ ‖d.F N w * (d.lam 2 : ℂ) ^ w - d.a 2‖ := by
        have h := norm_add_le (d.a 2 - d.F N w * (d.lam 2 : ℂ) ^ w) (d.F N w * (d.lam 2 : ℂ) ^ w)
        rw [sub_add_cancel, norm_sub_rev] at h
        dsimp [δ₂]
        linarith
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlam2_pos w] at htri
      linarith
    have hG_upper : ‖d.G w‖ * (‖d.F N s - a‖ + 1) * (d.lam 2) ^ w.re < δ₂ / 2 := by
      have hG_bd := hG N hN1 w
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hwre_ge_w) hwim
      have hsub_bd := hnorm_sub_le hN (hwre_eq ▸ hwre_nonneg) hsre_nonpos
      rw [← hwre_eq] at hsub_bd
      calc ‖d.G w‖ * (‖d.F N s - a‖ + 1) * (d.lam 2) ^ w.re
          ≤ ‖d.G w‖ * (M_a * (N : ℝ) ^ (μ * w.re + ν')) * (d.lam 2) ^ w.re := by
            gcongr
        _ = M_a * (‖d.G w‖ * (N : ℝ) ^ (μ * w.re + ν') * (d.lam 2) ^ w.re) := by ring
        _ < M_a * (δ₂ / (2 * M_a)) := mul_lt_mul_of_pos_left hG_bd hM_a
        _ = δ₂ / 2 := by field_simp [hM_a.ne']
    have hlam_pow_pos : 0 < (d.lam 2) ^ w.re := Real.rpow_pos_of_pos hlam2_pos w.re
    exact finish_from_ineq hsim (lt_of_mul_lt_mul_right (hG_upper.trans hF_lower) hlam_pow_pos.le)
  · set δ₀ : ℝ := ‖d.a 1‖
    have hδ₀ : 0 < δ₀ := norm_pos_iff.mpr ha1
    obtain ⟨σ_F, C₁, hC₁, hF₁⟩ := d.exists_norm_F_sub_a_one_le
    let σ_F' : ℝ := max 1 (max σ_F ((Real.log (C₁ / (δ₀ / 2)) + 1) / Real.log (d.lam 2)))
    obtain ⟨σ_G, hσ_G, hG⟩ := hdecay (δ₀ / (2 * M_a)) μ ν' 1 γ
      (by positivity) zero_lt_one hγ hμγ
    let σ_w : ℝ := max σ_F' σ_G
    have hσ_w : 0 < σ_w := lt_of_lt_of_le hσ_G (le_max_right _ _)
    let σ_L : ℝ := 2 * σ_w + |d.δ| + 1
    refine ⟨σ_L, by positivity, fun {N} hN s hsre hsim ↦ ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hNγ : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN_ge hγ.le
    set w : ℂ := (d.δ : ℂ) - s
    have hwre_eq : w.re = d.δ - s.re := by simp [w]
    have hwre_ge_w : σ_w * (N : ℝ) ^ γ ≤ w.re := by
      have h1 : σ_L * (N : ℝ) ^ γ ≤ -s.re := by linarith
      have h2 : -|d.δ| ≤ d.δ := neg_abs_le d.δ
      have h3 : |d.δ| ≤ |d.δ| * (N : ℝ) ^ γ := le_mul_of_one_le_right (abs_nonneg _) hNγ
      have h4 : 0 ≤ σ_w * (N : ℝ) ^ γ := by positivity
      dsimp [σ_L] at h1
      nlinarith
    have hwre_ge_σw : σ_w ≤ w.re := (le_mul_of_one_le_right hσ_w.le hNγ).trans hwre_ge_w
    have hwre_ge_σF' : σ_F' ≤ w.re := (le_max_left _ _).trans hwre_ge_σw
    have hwre_ge_σF : σ_F ≤ w.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hwre_ge_σF'
    have hwre_nonneg : 0 ≤ w.re := (hσ_w.trans_le hwre_ge_σw).le
    have hsre_nonpos : s.re ≤ 0 := by
      have : 0 < σ_L * (N : ℝ) ^ γ := by positivity
      linarith
    have hwim : t₀ ≤ |w.im| := by
      have hwim_eq : |w.im| = |s.im| := by simp [w]
      rw [hwim_eq]
      exact hsim.trans (le_abs_self s.im)
    have hF_lower : δ₀ / 2 < ‖d.F N w‖ := by
      have h1 := hF₁ N hN1 w hwre_ge_σF
      have h2 : C₁ * (d.lam 2) ^ (-w.re) < δ₀ / 2 :=
        mul_rpow_neg_lt_of_le hC₁ d.one_lt_lam_two (by positivity)
          (((le_max_right _ _).trans (le_max_right _ _)).trans hwre_ge_σF')
      have h3 : ‖d.F N w - d.a 1‖ < δ₀ / 2 := h1.trans_lt h2
      have htri : δ₀ - ‖d.F N w‖ ≤ ‖d.F N w - d.a 1‖ := by
        have h := norm_add_le (d.a 1 - d.F N w) (d.F N w)
        rw [sub_add_cancel, norm_sub_rev] at h
        dsimp [δ₀]
        linarith
      linarith
    have hG_upper : ‖d.G w‖ * (‖d.F N s - a‖ + 1) < δ₀ / 2 := by
      have hG_bd := hG N hN1 w
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hwre_ge_w) hwim
      rw [Real.one_rpow, mul_one] at hG_bd
      have hsub_bd := hnorm_sub_le hN (hwre_eq ▸ hwre_nonneg) hsre_nonpos
      rw [← hwre_eq] at hsub_bd
      calc ‖d.G w‖ * (‖d.F N s - a‖ + 1)
          ≤ ‖d.G w‖ * (M_a * (N : ℝ) ^ (μ * w.re + ν')) := by gcongr
        _ = M_a * (‖d.G w‖ * (N : ℝ) ^ (μ * w.re + ν')) := by ring
        _ < M_a * (δ₀ / (2 * M_a)) := mul_lt_mul_of_pos_left hG_bd hM_a
        _ = δ₀ / 2 := by field_simp [hM_a.ne']
    exact finish_from_ineq hsim (hG_upper.trans hF_lower)

/-- Parametric zero-free strip and exterior disk/lower bounds given an explicit polynomial-in-$N$
growth bound for $F_N(s)$ and $F_N(\delta - s)$ with $\mu < 2A\gamma$ (Theorem 1.7 / Remark 1.8). -/
theorem exists_strip_bounds_of_F_bound (d : GeneralDirichletSeries)
    {C_F μ ν : ℝ} (hC : 0 < C_F) (hμ : 0 < μ) (hν : 0 < ν)
    (hF : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖d.F N s‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖d.F N ((d.δ : ℂ) - s)‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν))
    {γ : ℝ} (hγ : 0 < γ) (hμγ : μ < 2 * d.A * γ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (a : ℂ), ∃ σ_a : ℝ, 0 < σ_a ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, T₀ ≤ s.im →
        (σ_a * (N : ℝ) ^ γ ≤ s.re →
          (a ≠ d.a 1 →
            d.h N a s ∈ Metric.ball (d.a 1 - a) (‖d.a 1 - a‖ / 2)) ∧
          (a = d.a 1 →
            d.h N a s * (d.lam 2 : ℂ) ^ s ∈ Metric.ball (d.a 2) (‖d.a 2‖ / 2))) ∧
        (s.re ≤ -(σ_a * (N : ℝ) ^ γ) → 1 < ‖d.h N a s‖) ∧
        (d.h N a s = 0 → |s.re| < σ_a * (N : ℝ) ^ γ) := by
  obtain ⟨t₀, ht₀, hdecay⟩ := d.exists_t0_for_G_decay
  refine ⟨t₀, ht₀, fun a ↦ ?_⟩
  obtain ⟨σ_R, hσ_R, hR⟩ := d.exists_right_strip_sigma hC hF hγ hμγ hdecay a
  obtain ⟨σ_L, hσ_L, hL⟩ := d.exists_left_strip_sigma hC hμ hν hF hγ hμγ ht₀ hdecay a
  set σ_a : ℝ := max σ_R σ_L
  have hσ_a : 0 < σ_a := lt_of_lt_of_le hσ_R (le_max_left _ _)
  refine ⟨σ_a, hσ_a, fun {N} hN s hsim ↦ ?_⟩
  have hright : σ_a * (N : ℝ) ^ γ ≤ s.re →
      (a ≠ d.a 1 → d.h N a s ∈ Metric.ball (d.a 1 - a) (‖d.a 1 - a‖ / 2)) ∧
      (a = d.a 1 → d.h N a s * (d.lam 2 : ℂ) ^ s ∈ Metric.ball (d.a 2) (‖d.a 2‖ / 2)) := by
    intro hsre
    have hR_le : σ_R * (N : ℝ) ^ γ ≤ s.re :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hsre
    exact hR hN s hR_le (hsim.trans (le_abs_self s.im))
  have hleft : s.re ≤ -(σ_a * (N : ℝ) ^ γ) → 1 < ‖d.h N a s‖ := by
    intro hsre
    have hL_le : s.re ≤ -(σ_L * (N : ℝ) ^ γ) := by
      have : σ_L * (N : ℝ) ^ γ ≤ σ_a * (N : ℝ) ^ γ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith
    exact hL hN s hL_le hsim
  refine ⟨hright, hleft, fun hz ↦ ?_⟩
  by_contra hnot
  rw [not_lt] at hnot
  rcases le_abs.mp hnot with hsre_pos | hsre_neg
  · have hr := hright hsre_pos
    by_cases ha : a = d.a 1
    · have hmem := hr.2 ha
      rw [hz, zero_mul, Metric.mem_ball, Complex.dist_eq, zero_sub, norm_neg] at hmem
      have hpos : 0 < ‖d.a 2‖ := norm_pos_iff.mpr d.a_two_ne_zero
      linarith
    · have hmem := hr.1 ha
      rw [hz, Metric.mem_ball, Complex.dist_eq, zero_sub, norm_neg] at hmem
      have hpos : 0 < ‖d.a 1 - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha))
      linarith
  · have hlt := hleft (by linarith)
    rw [hz, norm_zero] at hlt
    linarith

/-- **Theorem 1.7:** There exists $T_0 > 0$ such that for every
$a \in \mathbb{C}$, there exist $\sigma_a, \gamma > 0$ so that for all $N \ge 2$ and
$\mathrm{Im}(s) \ge T_0$, all $a$-values of $\zeta_N(s)$ lie in
$|\mathrm{Re}(s)| < \sigma_a N^\gamma$, with explicit disk localization on
$\mathrm{Re}(s) \ge \sigma_a N^\gamma$ and $|\zeta_N(s) - a| > 1$ on
$\mathrm{Re}(s) \le -\sigma_a N^\gamma$. -/
theorem strip_zero_free_region (d : GeneralDirichletSeries) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (a : ℂ), ∃ σ_a γ : ℝ, 0 < σ_a ∧ 0 < γ ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, T₀ ≤ s.im →
        (σ_a * (N : ℝ) ^ γ ≤ s.re →
          (a ≠ d.a 1 →
            d.h N a s ∈ Metric.ball (d.a 1 - a) (‖d.a 1 - a‖ / 2)) ∧
          (a = d.a 1 →
            d.h N a s * (d.lam 2 : ℂ) ^ s ∈ Metric.ball (d.a 2) (‖d.a 2‖ / 2))) ∧
        (s.re ≤ -(σ_a * (N : ℝ) ^ γ) → 1 < ‖d.h N a s‖) ∧
        (d.h N a s = 0 → |s.re| < σ_a * (N : ℝ) ^ γ) := by
  obtain ⟨C_F, μ, ν, hC, hμ, hν, hF⟩ := d.exists_norm_F_rpow_bound
  set γ : ℝ := (μ + 1) / (2 * d.A)
  have hγ : 0 < γ := div_pos (by positivity) (by positivity [d.A_pos])
  have hμγ : μ < 2 * d.A * γ := by
    dsimp [γ]
    rw [mul_div_cancel₀ _ (by positivity [d.A_pos])]
    linarith
  obtain ⟨T₀, hT₀, hstrip⟩ := d.exists_strip_bounds_of_F_bound hC hμ hν hF hγ hμγ
  refine ⟨T₀, hT₀, fun a ↦ ?_⟩
  obtain ⟨σ_a, hσ_a, ha⟩ := hstrip a
  exact ⟨σ_a, γ, hσ_a, hγ, ha⟩

end GeneralDirichletSeries

/-- **Remark 1.8 for Theorem 1.7:** For `riemannZetaSeries` ($\mu = 1$, $A = 1/2$), the zero-free
strip and exterior bounds hold for every exponent $\gamma > 1$. -/
theorem riemannZetaSeries_strip_of_one_lt_gamma {γ : ℝ} (hγ : 1 < γ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (a : ℂ), ∃ σ_a : ℝ, 0 < σ_a ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, T₀ ≤ s.im →
        (σ_a * (N : ℝ) ^ γ ≤ s.re →
          (a ≠ riemannZetaSeries.a 1 →
            riemannZetaSeries.h N a s ∈
              Metric.ball (riemannZetaSeries.a 1 - a) (‖riemannZetaSeries.a 1 - a‖ / 2)) ∧
          (a = riemannZetaSeries.a 1 →
            riemannZetaSeries.h N a s * (riemannZetaSeries.lam 2 : ℂ) ^ s ∈
              Metric.ball (riemannZetaSeries.a 2) (‖riemannZetaSeries.a 2‖ / 2))) ∧
        (s.re ≤ -(σ_a * (N : ℝ) ^ γ) → 1 < ‖riemannZetaSeries.h N a s‖) ∧
        (riemannZetaSeries.h N a s = 0 → |s.re| < σ_a * (N : ℝ) ^ γ) := by
  refine riemannZetaSeries.exists_strip_bounds_of_F_bound (C_F := 1) (μ := 1) (ν := 2)
    zero_lt_one zero_lt_one zero_lt_two (fun N hN s ↦ ?_) (zero_lt_one.trans hγ) ?_
  · obtain ⟨h1, h2⟩ := riemannZetaSeries_norm_F_le hN s
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    refine ⟨?_, ?_⟩
    · simpa [one_mul] using h1.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    · simpa [riemannZetaSeries_δ, one_mul] using h2
  · simp [riemannZetaSeries_A, hγ]

/-! ### 2. Backlund Horizontal Argument Variation Bound -/

namespace GeneralDirichletSeries

private lemma horiz_half_proj_eq (d : GeneralDirichletSeries) (N : ℕ) (a : ℂ) (T α x : ℝ) :
    (1 / 2 : ℂ) *
      (d.zetaApprox N ((x : ℂ) + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I) +
        d.conj.zetaApprox N ((x : ℂ) - (T : ℂ) * I) * Complex.exp ((α : ℂ) * I) -
        ((2 * projAlpha α a : ℝ) : ℂ)) =
      (((d.h N a ((x : ℂ) + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I)).re : ℝ) : ℂ) := by
  have hconj : d.conj.zetaApprox N ((x : ℂ) - (T : ℂ) * I) =
      starRingEnd ℂ (d.zetaApprox N ((x : ℂ) + (T : ℂ) * I)) := by
    have hbar : starRingEnd ℂ ((x : ℂ) + (T : ℂ) * I) = (x : ℂ) - (T : ℂ) * I := by
      simp [map_add, map_mul, Complex.conj_ofReal, sub_eq_add_neg]
    rw [← hbar, d.zetaApprox_conj]
  rw [hconj, ← two_mul_projAlpha_ofReal α (d.zetaApprox N ((x : ℂ) + (T : ℂ) * I))]
  have hsub : ((2 * projAlpha α (d.zetaApprox N ((x : ℂ) + (T : ℂ) * I)) : ℝ) : ℂ) -
      ((2 * projAlpha α a : ℝ) : ℂ) =
      ((2 * projAlpha α (d.h N a ((x : ℂ) + (T : ℂ) * I)) : ℝ) : ℂ) := by
    rw [d.h_def, map_sub]
    push_cast
    ring
  rw [hsub, projAlpha_apply]
  push_cast
  ring

private lemma horiz_zetaApprox_norm_le (d : GeneralDirichletSeries)
    {C_F μ ν t₀ C₀ : ℝ} (hC_F : 0 < C_F) (hμ : 0 < μ)
    (ht₀ : 1 ≤ t₀) (hC₀ : 0 < C₀)
    (hF_bd : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖d.F N s‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖d.F N ((d.δ : ℂ) - s)‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν))
    (hG_bd : ∀ w : ℂ, t₀ ≤ |w.im| → 2 * |w.re| ≤ |w.im| →
      ‖d.G w‖ ≤ Real.exp (C₀ * (|w.re| + 1)) * |w.im| ^ (d.A * (2 * |w.re| + |d.δ|)))
    {N : ℕ} (hN : 1 ≤ N) {r T : ℝ} (hr : 0 < r) (hT : max (2 * t₀) (16 * r) ≤ T)
    {w : ℂ} (hwre : |w.re| ≤ 5 * r) (hwim_lo : T - 4 * r ≤ |w.im|)
    (hwim_hi : |w.im| ≤ T + 4 * r) :
    let P := (N : ℝ) ^ (5 * μ * r + ν) * Real.exp (C₀ * (5 * r + 1)) *
      (2 * T) ^ (d.A * (10 * r + |d.δ|))
    ‖d.zetaApprox N w‖ ≤ 2 * C_F * P ∧ ‖d.conj.zetaApprox N w‖ ≤ 2 * C_F * P := by
  intro P
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2t₀ : 2 * t₀ ≤ T := (le_max_left _ _).trans hT
  have h16r : 16 * r ≤ T := (le_max_right _ _).trans hT
  have hwim_12r : 12 * r ≤ |w.im| := by linarith
  have hwim_t₀ : t₀ ≤ |w.im| := by linarith
  have hwim_2re : 2 * |w.re| ≤ |w.im| := by linarith
  have hwim_ge1 : 1 ≤ |w.im| := ht₀.trans hwim_t₀
  have hwim_le_2T : |w.im| ≤ 2 * T := by linarith
  have h2T_ge1 : 1 ≤ 2 * T := hwim_ge1.trans hwim_le_2T
  have hGw_bd : ‖d.G w‖ ≤ Real.exp (C₀ * (5 * r + 1)) * (2 * T) ^ (d.A * (10 * r + |d.δ|)) := by
    have h1 := hG_bd w hwim_t₀ hwim_2re
    have h2 : Real.exp (C₀ * (|w.re| + 1)) ≤ Real.exp (C₀ * (5 * r + 1)) :=
      Real.exp_le_exp.mpr (by gcongr)
    have hexp_nonneg : 0 ≤ d.A * (2 * |w.re| + |d.δ|) := by positivity [d.A_pos]
    have hexp_le : d.A * (2 * |w.re| + |d.δ|) ≤ d.A * (10 * r + |d.δ|) :=
      mul_le_mul_of_nonneg_left (by linarith) d.A_pos.le
    have h3 : |w.im| ^ (d.A * (2 * |w.re| + |d.δ|)) ≤
        (2 * T) ^ (d.A * (10 * r + |d.δ|)) :=
      (Real.rpow_le_rpow (abs_nonneg _) hwim_le_2T hexp_nonneg).trans
        (Real.rpow_le_rpow_of_exponent_le h2T_ge1 hexp_le)
    exact h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
  have hGT_ge1 : 1 ≤ Real.exp (C₀ * (5 * r + 1)) * (2 * T) ^ (d.A * (10 * r + |d.δ|)) := by
    have h1 : 1 ≤ Real.exp (C₀ * (5 * r + 1)) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ (2 * T) ^ (d.A * (10 * r + |d.δ|)) :=
      Real.one_le_rpow h2T_ge1 (by positivity [d.A_pos])
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hF_exp : μ * |w.re| + ν ≤ 5 * μ * r + ν := by nlinarith
  have hF_bd_w := hF_bd N hN w
  have hF1 : ‖d.F N w‖ ≤ C_F * (N : ℝ) ^ (5 * μ * r + ν) :=
    hF_bd_w.1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 hF_exp) hC_F.le)
  have hF2 : ‖d.F N ((d.δ : ℂ) - w)‖ ≤ C_F * (N : ℝ) ^ (5 * μ * r + ν) :=
    hF_bd_w.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 hF_exp) hC_F.le)
  have hw_conj_re : (starRingEnd ℂ w).re = w.re := by simp
  have hFc_bd := hF_bd N hN (starRingEnd ℂ w)
  have hFc1 : ‖d.conj.F N w‖ ≤ C_F * (N : ℝ) ^ (5 * μ * r + ν) := by
    have hconj_eq : d.conj.F N w = starRingEnd ℂ (d.F N (starRingEnd ℂ w)) := by
      rw [← d.F_conj N (starRingEnd ℂ w), Complex.conj_conj]
    rw [hconj_eq, Complex.norm_conj]
    refine hFc_bd.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
      hC_F.le)
    rw [hw_conj_re]
    exact hF_exp
  have hFc2 : ‖d.conj.F N ((d.conj.δ : ℂ) - w)‖ ≤ C_F * (N : ℝ) ^ (5 * μ * r + ν) := by
    have hconj_eq : d.conj.F N ((d.conj.δ : ℂ) - w) =
        starRingEnd ℂ (d.F N ((d.δ : ℂ) - starRingEnd ℂ w)) := by
      rw [← d.F_conj N ((d.δ : ℂ) - starRingEnd ℂ w)]
      simp [map_sub, Complex.conj_ofReal]
    rw [hconj_eq, Complex.norm_conj]
    refine hFc_bd.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
      hC_F.le)
    rw [hw_conj_re]
    exact hF_exp
  have hcombine : ∀ z1 z2 g : ℂ,
      ‖z1‖ ≤ C_F * (N : ℝ) ^ (5 * μ * r + ν) →
      ‖z2‖ ≤ C_F * (N : ℝ) ^ (5 * μ * r + ν) →
      ‖g‖ ≤ Real.exp (C₀ * (5 * r + 1)) * (2 * T) ^ (d.A * (10 * r + |d.δ|)) →
      ‖z1 + g * z2‖ ≤ 2 * C_F * P := by
    intro z1 z2 g hz1 hz2 hg
    calc ‖z1 + g * z2‖ ≤ ‖z1‖ + ‖g‖ * ‖z2‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ C_F * (N : ℝ) ^ (5 * μ * r + ν) + ‖g‖ * (C_F * (N : ℝ) ^ (5 * μ * r + ν)) := by
          gcongr
      _ = C_F * (N : ℝ) ^ (5 * μ * r + ν) * (1 + ‖g‖) := by ring
      _ ≤ C_F * (N : ℝ) ^ (5 * μ * r + ν) *
            (2 * (Real.exp (C₀ * (5 * r + 1)) * (2 * T) ^ (d.A * (10 * r + |d.δ|)))) := by
          gcongr
          linarith
      _ = 2 * C_F * P := by dsimp [P]; ring
  refine ⟨?_, ?_⟩
  · rw [d.zetaApprox_def]
    exact hcombine _ _ _ hF1 hF2 hGw_bd
  · rw [d.conj.zetaApprox_def, d.conj_G]
    exact hcombine _ _ _ hFc1 hFc2 hGw_bd

/-- **Horizontal Backlund argument variation bound** (`\eqref{bdphi2}` and `\eqref{bdphi4}`):
assuming `1 < ‖d.h N a (-σ_a N^γ + it)‖` for `t ≥ T_l` and `2 ≤ N`, any continuous argument lift
`θ` of `x ↦ d.h N a (x + iT)` along `[a_l, b_r] ⊆ [-σ_a N^γ, σ_a N^γ]` for
`T ≥ max T_h (16 σ_a N^γ)` satisfies `|θ b_r - θ a_l| ≤ C_h N^γ log T`. -/
theorem exists_horiz_argLift_bound (d : GeneralDirichletSeries) (a : ℂ)
    {σ_a γ : ℝ} (hσ_a : 0 < σ_a) (hγ : 0 < γ)
    (hleft : ∃ T_l : ℝ, 0 < T_l ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ t : ℝ, T_l ≤ t →
      1 < ‖d.h N a (((-(σ_a * (N : ℝ) ^ γ) : ℝ) : ℂ) + (t : ℂ) * I)‖) :
    ∃ T_h C_h : ℝ, 2 ≤ T_h ∧ 0 < C_h ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {T a_l b_r : ℝ},
        max T_h (16 * σ_a * (N : ℝ) ^ γ) ≤ T →
        -(σ_a * (N : ℝ) ^ γ) ≤ a_l → a_l ≤ b_r → b_r ≤ σ_a * (N : ℝ) ^ γ →
        (∀ x ∈ Icc a_l b_r, d.h N a ((x : ℂ) + (T : ℂ) * I) ≠ 0) →
        ∀ {θ : ℝ → ℝ},
          Complex.IsArgLift (fun x : ℝ ↦ d.h N a ((x : ℂ) + (T : ℂ) * I)) a_l b_r θ →
          |θ b_r - θ a_l| ≤ C_h * (N : ℝ) ^ γ * Real.log T := by
  obtain ⟨T_l, _, hleft_bd⟩ := hleft
  obtain ⟨t₀, C₀, ht₀, hC₀, hG_bd⟩ := d.exists_norm_G_le_of_im_ge
  obtain ⟨C_F, μ, ν, hC_F, hμ, hν, hF_bd⟩ := d.exists_norm_F_rpow_bound
  let T_h : ℝ := max 2 (max T_l (2 * t₀))
  let K₀ : ℝ := 2 * C_F + ‖a‖ + 1
  have hK₀ : 1 ≤ K₀ := by dsimp [K₀]; linarith [norm_nonneg a]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_N : ℝ := (1 + |Real.log (16 * σ_a)| / Real.log 2) / γ
  let C_M : ℝ := Real.log K₀ / Real.log 2 + (5 * μ * σ_a + ν) * C_N +
    C₀ * (5 * σ_a + 1) / Real.log 2 + 2 * d.A * (10 * σ_a + |d.δ|)
  let C_h : ℝ := (C_M / Real.log 2 + 1 / Real.log 2) * Real.pi
  have hC_M_nonneg : 0 ≤ C_M := by
    have h1 : 0 ≤ Real.log K₀ := Real.log_nonneg hK₀
    have h2 : 0 ≤ C_N := by dsimp [C_N]; positivity
    have h3 : 0 ≤ d.A := d.A_pos.le
    dsimp [C_M]
    positivity
  have hC_h : 0 < C_h := by dsimp [C_h]; positivity [Real.pi_pos]
  refine ⟨T_h, C_h, le_max_left _ _, hC_h,
    fun {N} hN {T a_l b_r} hT ha_l hab hb_r hnz {θ} hθ ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
  have hNγ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN_ge1 hγ.le
  set r : ℝ := σ_a * (N : ℝ) ^ γ
  have hr : 0 < r := mul_pos hσ_a (lt_of_lt_of_le zero_lt_one hNγ_ge1)
  have hT_h : T_h ≤ T := (le_max_left _ _).trans hT
  have hT_ge2 : 2 ≤ T := (le_max_left _ _).trans hT_h
  have hT_Tl : T_l ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_h
  have hT_2t₀ : 2 * t₀ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT_h
  have hT_16r : 16 * r ≤ T := by
    have h1 := (le_max_right _ _).trans hT
    rwa [mul_assoc] at h1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_two hT_ge2
  set α : ℝ := (d.h N a ((-r : ℂ) + (T : ℂ) * I)).arg
  let g_half : ℂ → ℂ := fun s ↦ (1 / 2 : ℂ) *
    (d.zetaApprox N (s + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I) +
      d.conj.zetaApprox N (s - (T : ℂ) * I) * Complex.exp ((α : ℂ) * I) -
      ((2 * projAlpha α a : ℝ) : ℂ))
  have hg_an : AnalyticOnNhd ℂ g_half (Metric.closedBall (-r : ℂ) (4 * r)) := by
    intro z hz
    have hdist : ‖z - (-r : ℂ)‖ ≤ 4 * r := by
      simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
    have hzim : |z.im| ≤ 4 * r := by
      have h1 : (z - (-r : ℂ)).im = z.im := by simp
      calc |z.im| = |(z - (-r : ℂ)).im| := by rw [h1]
        _ ≤ ‖z - (-r : ℂ)‖ := Complex.abs_im_le_norm _
        _ ≤ 4 * r := hdist
    have him1 : (z + (T : ℂ) * I).im ≠ 0 := by
      have : (z + (T : ℂ) * I).im = z.im + T := by simp
      linarith [(abs_le.mp hzim).1]
    have him2 : (z - (T : ℂ) * I).im ≠ 0 := by
      have : (z - (T : ℂ) * I).im = z.im - T := by simp
      linarith [(abs_le.mp hzim).2]
    have han1 : AnalyticAt ℂ (fun s ↦ d.zetaApprox N (s + (T : ℂ) * I)) z :=
      (d.analyticAt_zetaApprox_of_im_ne_zero N him1).comp_of_eq
        (analyticAt_id.add analyticAt_const) rfl
    have han2 : AnalyticAt ℂ (fun s ↦ d.conj.zetaApprox N (s - (T : ℂ) * I)) z :=
      (d.conj.analyticAt_zetaApprox_of_im_ne_zero N him2).comp_of_eq
        (analyticAt_id.sub analyticAt_const) rfl
    exact analyticAt_const.mul
      (((han1.mul analyticAt_const).add (han2.mul analyticAt_const)).sub analyticAt_const)
  have hmatch : ∀ x : ℝ, g_half (x : ℂ) =
      (((d.h N a ((x : ℂ) + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I)).re : ℝ) : ℂ) :=
    fun x ↦ d.horiz_half_proj_eq N a T α x
  have hcenter_eq : g_half (-r : ℂ) =
      ((‖d.h N a ((-r : ℂ) + (T : ℂ) * I)‖ : ℝ) : ℂ) := by
    have h1 := hmatch (-r)
    rw [Complex.ofReal_neg] at h1
    set z₀ : ℂ := d.h N a ((-r : ℂ) + (T : ℂ) * I)
    have hz₀ : z₀ * Complex.exp (-(α : ℂ) * I) = (‖z₀‖ : ℂ) := by
      have hexp : Complex.exp ((α : ℂ) * I) * Complex.exp (-(α : ℂ) * I) = 1 := by
        rw [← Complex.exp_add, show (α : ℂ) * I + -(α : ℂ) * I = 0 by ring, Complex.exp_zero]
      calc z₀ * Complex.exp (-(α : ℂ) * I)
          = (‖z₀‖ : ℂ) * Complex.exp ((α : ℂ) * I) * Complex.exp (-(α : ℂ) * I) := by
            rw [Complex.norm_mul_exp_arg_mul_I]
        _ = (‖z₀‖ : ℂ) * (Complex.exp ((α : ℂ) * I) * Complex.exp (-(α : ℂ) * I)) := by ring
        _ = (‖z₀‖ : ℂ) := by rw [hexp, mul_one]
    rw [h1, hz₀, Complex.ofReal_re]
  have hcenter_gt : 1 < ‖g_half (-r : ℂ)‖ := by
    rw [hcenter_eq, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    simpa only [r, Complex.ofReal_neg] using hleft_bd hN T hT_Tl
  have hcenter_ne : g_half (-r : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_trans zero_lt_one hcenter_gt)
  let P : ℝ := (N : ℝ) ^ (5 * μ * r + ν) * Real.exp (C₀ * (5 * r + 1)) *
    (2 * T) ^ (d.A * (10 * r + |d.δ|))
  let M : ℝ := K₀ * P
  have h2T_ge1 : 1 ≤ 2 * T := by linarith
  have hP_ge1 : 1 ≤ P := by
    have h1 : 1 ≤ (N : ℝ) ^ (5 * μ * r + ν) := Real.one_le_rpow hN_ge1 (by positivity)
    have h2 : 1 ≤ Real.exp (C₀ * (5 * r + 1)) := Real.one_le_exp (by positivity)
    have h3 : 1 ≤ (2 * T) ^ (d.A * (10 * r + |d.δ|)) :=
      Real.one_le_rpow h2T_ge1 (by positivity [d.A_pos])
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hM_ge1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hK₀ hP_ge1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_ge1
  have hg_bd : ∀ z ∈ Metric.sphere (-r : ℂ) (4 * r), ‖g_half z‖ ≤ M := by
    intro z hz
    have hdist : ‖z - (-r : ℂ)‖ = 4 * r := by
      simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    have hzre : |z.re| ≤ 5 * r := by
      have hsub : z.re = (z - (-r : ℂ)).re - r := by simp
      calc |z.re| = |(z - (-r : ℂ)).re - r| := by rw [hsub]
        _ ≤ |(z - (-r : ℂ)).re| + |r| := abs_sub _ _
        _ ≤ ‖z - (-r : ℂ)‖ + r := add_le_add (Complex.abs_re_le_norm _) (le_of_eq (abs_of_pos hr))
        _ = 5 * r := by rw [hdist]; ring
    have hzim : |z.im| ≤ 4 * r := by
      have h1 : (z - (-r : ℂ)).im = z.im := by simp
      calc |z.im| = |(z - (-r : ℂ)).im| := by rw [h1]
        _ ≤ ‖z - (-r : ℂ)‖ := Complex.abs_im_le_norm _
        _ = 4 * r := hdist
    have hw1_re : |(z + (T : ℂ) * I).re| ≤ 5 * r := by simpa using hzre
    have hw2_re : |(z - (T : ℂ) * I).re| ≤ 5 * r := by simpa using hzre
    have hw1_im_lo : T - 4 * r ≤ |(z + (T : ℂ) * I).im| := by
      have h1 : (z + (T : ℂ) * I).im = z.im + T := by simp
      rw [h1]
      exact le_trans (by linarith [(abs_le.mp hzim).1]) (le_abs_self _)
    have hw1_im_hi : |(z + (T : ℂ) * I).im| ≤ T + 4 * r := by
      have h1 : (z + (T : ℂ) * I).im = z.im + T := by simp
      rw [h1]
      exact (abs_add_le z.im T).trans (by linarith [abs_of_pos hT_pos])
    have hw2_im_lo : T - 4 * r ≤ |(z - (T : ℂ) * I).im| := by
      have h1 : (z - (T : ℂ) * I).im = z.im - T := by simp
      rw [h1]
      exact le_trans (by linarith [(abs_le.mp hzim).2]) (neg_le_abs _)
    have hw2_im_hi : |(z - (T : ℂ) * I).im| ≤ T + 4 * r := by
      have h1 : (z - (T : ℂ) * I).im = z.im - T := by simp
      rw [h1]
      exact (abs_sub z.im T).trans (by linarith [abs_of_pos hT_pos])
    have hmax_T : max (2 * t₀) (16 * r) ≤ T := max_le hT_2t₀ hT_16r
    have hz1 := (d.horiz_zetaApprox_norm_le hC_F hμ ht₀ hC₀ hF_bd hG_bd hN1 hr hmax_T
      hw1_re hw1_im_lo hw1_im_hi).1
    have hz2 := (d.horiz_zetaApprox_norm_le hC_F hμ ht₀ hC₀ hF_bd hG_bd hN1 hr hmax_T
      hw2_re hw2_im_lo hw2_im_hi).2
    have hproj_bd : ‖((2 * projAlpha α a : ℝ) : ℂ)‖ ≤ 2 * ‖a‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, projAlpha_apply]
      have h1 : |(a * Complex.exp (-(α : ℂ) * I)).re| ≤ ‖a * Complex.exp (-(α : ℂ) * I)‖ :=
        Complex.abs_re_le_norm _
      have hexp : ‖Complex.exp (-(α : ℂ) * I)‖ = 1 := by
        rw [show -(α : ℂ) * I = ((-α : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, mul_one] at h1
      linarith
    have hexp1 : ‖Complex.exp (-(α : ℂ) * I)‖ = 1 := by
      rw [show -(α : ℂ) * I = ((-α : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hexp2 : ‖Complex.exp ((α : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I α
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    dsimp only [g_half]
    rw [norm_mul, hhalf]
    have htri : ‖d.zetaApprox N (z + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I) +
          d.conj.zetaApprox N (z - (T : ℂ) * I) * Complex.exp ((α : ℂ) * I) -
          ((2 * projAlpha α a : ℝ) : ℂ)‖ ≤
        2 * C_F * P + 2 * C_F * P + 2 * ‖a‖ := by
      let u1 : ℂ := d.zetaApprox N (z + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I)
      let u2 : ℂ := d.conj.zetaApprox N (z - (T : ℂ) * I) * Complex.exp ((α : ℂ) * I)
      let u3 : ℂ := ((2 * projAlpha α a : ℝ) : ℂ)
      change ‖u1 + u2 - u3‖ ≤ 2 * C_F * P + 2 * C_F * P + 2 * ‖a‖
      have hu1 : ‖u1‖ ≤ 2 * C_F * P := by dsimp [u1]; rw [norm_mul, hexp1, mul_one]; exact hz1
      have hu2 : ‖u2‖ ≤ 2 * C_F * P := by dsimp [u2]; rw [norm_mul, hexp2, mul_one]; exact hz2
      calc ‖u1 + u2 - u3‖ ≤ ‖u1 + u2‖ + ‖u3‖ := norm_sub_le _ _
        _ ≤ ‖u1‖ + ‖u2‖ + ‖u3‖ := add_le_add (norm_add_le u1 u2) le_rfl
        _ ≤ 2 * C_F * P + 2 * C_F * P + 2 * ‖a‖ := by linarith [hproj_bd]
    have ha_le : ‖a‖ ≤ (‖a‖ + 1) * P :=
      (by linarith [norm_nonneg a] : ‖a‖ ≤ ‖a‖ + 1).trans
        (le_mul_of_one_le_right (by positivity) hP_ge1)
    calc (1 / 2 : ℝ) * ‖d.zetaApprox N (z + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I) +
          d.conj.zetaApprox N (z - (T : ℂ) * I) * Complex.exp ((α : ℂ) * I) -
          ((2 * projAlpha α a : ℝ) : ℂ)‖
        ≤ (1 / 2 : ℝ) * (2 * C_F * P + 2 * C_F * P + 2 * ‖a‖) := by linarith
      _ = 2 * C_F * P + ‖a‖ := by ring
      _ ≤ 2 * C_F * P + (‖a‖ + 1) * P := by linarith
      _ = M := by dsimp [M, K₀]; ring
  have hf_an : ∀ x ∈ Icc a_l b_r, AnalyticAt ℂ (d.h N a) ((x : ℂ) + (T : ℂ) * I) := by
    intro x _
    exact d.analyticOnNhd_h_upperHalfPlane N a _ (by simp [hT_pos])
  have hsub : ∀ x ∈ Icc a_l b_r, (x : ℂ) ∈ Metric.closedBall (-r : ℂ) (2 * r) := by
    intro x hx
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have hx_lo : 0 ≤ x + r := by linarith [hx.1]
    have hx_hi : x + r ≤ 2 * r := by linarith [hx.2]
    have hnorm : ‖(x : ℂ) - (-r : ℂ)‖ = |x + r| := by
      rw [show (x : ℂ) - (-r : ℂ) = ((x + r : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    rwa [hnorm, abs_of_nonneg hx_lo]
  have hback := Complex.abs_sub_argLift_le_backlund hab (by positivity : 0 < 2 * r)
    (by linarith : 2 * r < 4 * r) hM_ge1 hf_an hnz hθ hg_an hcenter_ne hg_bd hsub
    (fun x _ ↦ hmatch x)
  have hdiv_eq : (4 * r) / (2 * r) = 2 := by
    rw [show 4 * r = 2 * (2 * r) by ring, mul_div_cancel_right₀ _ (by positivity)]
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log zero_lt_two hT_ge2
  have hlogT_pos : 0 < Real.log T := hlog2_pos.trans_le hlogT_ge
  have hlogN_bd : Real.log (N : ℝ) ≤ C_N * Real.log T := by
    have hNγ_le : (N : ℝ) ^ γ ≤ T / (16 * σ_a) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [hT_16r])
    have hlog_pow : γ * Real.log (N : ℝ) ≤ Real.log T - Real.log (16 * σ_a) := by
      calc γ * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ γ) := (Real.log_rpow hN_pos γ).symm
        _ ≤ Real.log (T / (16 * σ_a)) := Real.log_le_log (by positivity) hNγ_le
        _ = Real.log T - Real.log (16 * σ_a) := Real.log_div hT_pos.ne' (by positivity)
    have habs_le : -Real.log (16 * σ_a) ≤ (|Real.log (16 * σ_a)| / Real.log 2) * Real.log T := by
      have h1 : -Real.log (16 * σ_a) ≤ |Real.log (16 * σ_a)| := neg_le_abs _
      have h2 : |Real.log (16 * σ_a)| ≤ (|Real.log (16 * σ_a)| / Real.log 2) * Real.log T := by
        calc |Real.log (16 * σ_a)|
            = (|Real.log (16 * σ_a)| / Real.log 2) * Real.log 2 := by
              field_simp [hlog2_pos.ne']
          _ ≤ (|Real.log (16 * σ_a)| / Real.log 2) * Real.log T := by gcongr
      exact h1.trans h2
    have hmul : γ * Real.log (N : ℝ) ≤
        (1 + |Real.log (16 * σ_a)| / Real.log 2) * Real.log T := by linarith
    dsimp [C_N]
    rw [div_mul_eq_mul_div, le_div_iff₀' hγ]
    exact hmul
  have hlogM_bd : Real.log M ≤ C_M * (N : ℝ) ^ γ * Real.log T := by
    have hlogM_eq : Real.log M = Real.log K₀ + (5 * μ * r + ν) * Real.log (N : ℝ) +
        C₀ * (5 * r + 1) + d.A * (10 * r + |d.δ|) * Real.log (2 * T) := by
      have hp1 : 0 < K₀ := by positivity
      have hp2 : 0 < (N : ℝ) ^ (5 * μ * r + ν) := Real.rpow_pos_of_pos hN_pos _
      have hp3 : 0 < Real.exp (C₀ * (5 * r + 1)) := Real.exp_pos _
      have hp4 : 0 < (2 * T) ^ (d.A * (10 * r + |d.δ|)) := Real.rpow_pos_of_pos (by positivity) _
      dsimp only [M, P]
      rw [Real.log_mul hp1.ne' (mul_pos (mul_pos hp2 hp3) hp4).ne',
        Real.log_mul (mul_pos hp2 hp3).ne' hp4.ne',
        Real.log_mul hp2.ne' hp3.ne',
        Real.log_rpow hN_pos, Real.log_exp, Real.log_rpow (by positivity)]
      ring
    have h1 : Real.log K₀ ≤ (Real.log K₀ / Real.log 2) * (N : ℝ) ^ γ * Real.log T := by
      have hK0_nonneg : 0 ≤ Real.log K₀ := Real.log_nonneg hK₀
      calc Real.log K₀ = (Real.log K₀ / Real.log 2) * 1 * Real.log 2 := by
            field_simp [hlog2_pos.ne']
        _ ≤ (Real.log K₀ / Real.log 2) * (N : ℝ) ^ γ * Real.log T := by
            gcongr
    have h2 : (5 * μ * r + ν) * Real.log (N : ℝ) ≤
        ((5 * μ * σ_a + ν) * C_N) * (N : ℝ) ^ γ * Real.log T := by
      have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
      have hr_le : 5 * μ * r + ν ≤ (5 * μ * σ_a + ν) * (N : ℝ) ^ γ := by
        have : ν ≤ ν * (N : ℝ) ^ γ := le_mul_of_one_le_right hν.le hNγ_ge1
        dsimp [r]; linarith
      calc (5 * μ * r + ν) * Real.log (N : ℝ)
          ≤ ((5 * μ * σ_a + ν) * (N : ℝ) ^ γ) * (C_N * Real.log T) :=
            mul_le_mul hr_le hlogN_bd hlogN_nonneg (by positivity)
        _ = ((5 * μ * σ_a + ν) * C_N) * (N : ℝ) ^ γ * Real.log T := by ring
    have h3 : C₀ * (5 * r + 1) ≤ (C₀ * (5 * σ_a + 1) / Real.log 2) * (N : ℝ) ^ γ * Real.log T := by
      have hle : C₀ * (5 * r + 1) ≤ C₀ * (5 * σ_a + 1) * (N : ℝ) ^ γ := by
        have : 1 ≤ (N : ℝ) ^ γ := hNγ_ge1
        dsimp [r]; nlinarith
      calc C₀ * (5 * r + 1) ≤ C₀ * (5 * σ_a + 1) * (N : ℝ) ^ γ := hle
        _ = (C₀ * (5 * σ_a + 1) / Real.log 2) * (N : ℝ) ^ γ * Real.log 2 := by
            field_simp [hlog2_pos.ne']
        _ ≤ (C₀ * (5 * σ_a + 1) / Real.log 2) * (N : ℝ) ^ γ * Real.log T := by
            gcongr
    have h4 : d.A * (10 * r + |d.δ|) * Real.log (2 * T) ≤
        (2 * d.A * (10 * σ_a + |d.δ|)) * (N : ℝ) ^ γ * Real.log T := by
      have hlog2T : Real.log (2 * T) ≤ 2 * Real.log T := by
        rw [Real.log_mul two_ne_zero hT_pos.ne']
        linarith
      have hr_le : 10 * r + |d.δ| ≤ (10 * σ_a + |d.δ|) * (N : ℝ) ^ γ := by
        have : |d.δ| ≤ |d.δ| * (N : ℝ) ^ γ := le_mul_of_one_le_right (abs_nonneg _) hNγ_ge1
        dsimp [r]; linarith
      have hlog2T_nonneg : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
      calc d.A * (10 * r + |d.δ|) * Real.log (2 * T)
          ≤ d.A * ((10 * σ_a + |d.δ|) * (N : ℝ) ^ γ) * (2 * Real.log T) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le d.A_pos.le) hlog2T hlog2T_nonneg
              (by positivity [d.A_pos])
        _ = (2 * d.A * (10 * σ_a + |d.δ|)) * (N : ℝ) ^ γ * Real.log T := by ring
    rw [hlogM_eq]
    dsimp [C_M]
    linarith
  have hlog_div : Real.log (M / ‖g_half (-r : ℂ)‖) ≤ Real.log M := by
    refine Real.log_le_log (div_pos hM_pos (lt_trans zero_lt_one hcenter_gt)) ?_
    exact div_le_self hM_pos.le hcenter_gt.le
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * (N : ℝ) ^ γ * Real.log T := by
    calc (1 : ℝ) = (1 / Real.log 2) * 1 * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (1 / Real.log 2) * (N : ℝ) ^ γ * Real.log T := by gcongr
  rw [hdiv_eq] at hback
  calc |θ b_r - θ a_l|
      ≤ (Real.log (M / ‖g_half (-r : ℂ)‖) / Real.log 2 + 1) * Real.pi := hback
    _ ≤ (Real.log M / Real.log 2 + 1) * Real.pi := by gcongr
    _ ≤ (C_M * (N : ℝ) ^ γ * Real.log T / Real.log 2 +
          (1 / Real.log 2) * (N : ℝ) ^ γ * Real.log T) * Real.pi := by gcongr
    _ = C_h * (N : ℝ) ^ γ * Real.log T := by dsimp [C_h]; ring

end GeneralDirichletSeries

end Papers.arxiv_2411_08364
