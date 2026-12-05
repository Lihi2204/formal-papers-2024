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

public import Papers.arxiv_2411_08364.Defs

import PaperLib.Analysis.Complex.LittlewoodRectangle.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2411_08364.DirichletEstimates
import Papers.arxiv_2411_08364.GammaArgument
import Papers.arxiv_2411_08364.Strip

/-!
# Asymptotic Count of $a$-Values in Horizontal Strips

This module proves the asymptotic formula for the $a$-value counting function $N_a(T, U)$ of the
$L$-function approximations $\zeta_N(s)$ (Roy and You, `arXiv:2411.08364`, Theorem 1.3
`\label{Count}`, Remark 1.4, and Remark 1.8, proved in Section 4), together with a parametric form
for explicit polynomial-in-$N$ growth bounds $\mu < 2A\gamma$, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_count_asymp_of_F_bound`: parametric
  asymptotic count for $N_a(T, U)$ given an explicit bound
  $|F_N(s)|, |F_N(\delta - s)| \le C_F N^{\mu |\mathrm{Re}(s)| + \nu}$ with $\mu < 2A\gamma$.
* `GeneralDirichletSeries.aValueCount_asymptotic`: Theorem 1.3, establishing the asymptotic
  formula for $N_a(T, U)$ with
  $O_a(N^\gamma \log(T + U))$ error for $N \ge 2$, $T \ge T_a N^\gamma$, and $U \ge 0$.
* `Papers.arxiv_2411_08364.riemannZetaSeries_count_asymptotic_of_one_lt_gamma`: specialization
  of Theorem 1.3 to `riemannZetaSeries` ($\tilde{Z}_N(s)$) for every $\gamma > 1$ (Remarks 1.4
  and 1.8).

## Source correspondence

`main.tex` (`arXiv:2411.08364`, Sections 1 and 4):
* Section 1, Theorem 1.3 (`\label{Count}`, `main.tex:220-232`) and Section 4
  (`\label{pthmzerocount}`, `main.tex:555-702`):
  `GeneralDirichletSeries.exists_count_asymp_of_F_bound`,
  `GeneralDirichletSeries.aValueCount_asymptotic`
* Section 1, Remark 1.4 (`main.tex:233-246`) and Remark 1.8 (`main.tex:303-308`):
  `riemannZetaSeries_count_asymptotic_of_one_lt_gamma`

## Formalization Notes

In `main.tex:225-231` and `main.tex:598-602`, the contribution of the left vertical edge
$\varphi_3$ when $a_1 = 0$ has sign $-\log \lambda_2$ rather than $+\log \lambda_2$, so the
shift satisfies $2\Psi = -(\mathbf{1}_{a = a_1} + \mathbf{1}_{a_1 = 0})\log \lambda_2$
(`GeneralDirichletSeries.psiShift`). Theorem 1.3 also implicitly requires $N \ge 2$ and $U \ge 0$,
and the concluding display of Section 4 (`main.tex:698`) omits $\log$ in
$O_a(N^\gamma \log(T + U))$.
-/

public section

namespace Papers.arxiv_2411_08364

open Complex Filter Metric Set Topology

namespace GeneralDirichletSeries

/-! ### 1. Continuous Argument Lift Helpers along Vertical Edges -/

private theorem isArgLift_const_cpow_add_mul_I {lam : ℝ} (hlam : 0 < lam)
    (σ a b : ℝ) :
    Complex.IsArgLift (fun t : ℝ ↦ (lam : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) a b
      (fun t ↦ t * Real.log lam) := by
  refine ⟨(continuous_id.mul continuous_const).continuousOn, fun t _ ↦ ?_⟩
  dsimp only
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hnorm : ‖(lam : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ = lam ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam]
    simp
  rw [hnorm, Complex.cpow_def_of_ne_zero hlam_ne, ← Complex.ofReal_log hlam.le,
    Real.rpow_def_of_pos hlam σ, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem abs_sub_argLift_edge_le (d₀ : GeneralDirichletSeries) (a₀ : ℂ) (N : ℕ)
    (σ T₁ T₂ : ℝ) (hT : T₁ ≤ T₂)
    (hcont : ContinuousOn (fun t : ℝ ↦ d₀.h N a₀ ((σ : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂))
    (hbd : ∀ t ∈ Icc T₁ T₂,
      (a₀ ≠ d₀.a 1 →
        d₀.h N a₀ ((σ : ℂ) + (t : ℂ) * I) ∈
          Metric.ball (d₀.a 1 - a₀) (‖d₀.a 1 - a₀‖ / 2)) ∧
      (a₀ = d₀.a 1 →
        d₀.h N a₀ ((σ : ℂ) + (t : ℂ) * I) * (d₀.lam 2 : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) ∈
          Metric.ball (d₀.a 2) (‖d₀.a 2‖ / 2)))
    {θ : ℝ → ℝ}
    (hθ : Complex.IsArgLift (fun t : ℝ ↦ d₀.h N a₀ ((σ : ℂ) + (t : ℂ) * I)) T₁ T₂ θ) :
    |(θ T₂ - θ T₁) -
      (-(if a₀ = d₀.a 1 then Real.log (d₀.lam 2) else 0) * (T₂ - T₁))| ≤ Real.pi := by
  by_cases ha : a₀ = d₀.a 1
  · simp only [ha, ↓reduceIte]
    have hlam2_pos : 0 < d₀.lam 2 := d₀.lam_pos (by norm_num)
    have hpow_lift := isArgLift_const_cpow_add_mul_I hlam2_pos σ T₁ T₂
    have hprod_lift := hθ.mul hpow_lift
    have hpow_cont : ContinuousOn
        (fun t : ℝ ↦ (d₀.lam 2 : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂) := by
      refine Continuous.continuousOn ?_
      have hne : (d₀.lam 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam2_pos.ne'
      simp_rw [Complex.cpow_def_of_ne_zero hne]
      fun_prop
    have hda2_pos : 0 < ‖d₀.a 2‖ := norm_pos_iff.mpr d₀.a_two_ne_zero
    have hlt := Complex.abs_sub_argLift_lt_pi_of_mem_ball hT (hcont.mul hpow_cont) hprod_lift
      (half_pos hda2_pos) (half_le_self hda2_pos.le) fun t ht ↦ (hbd t ht).2 ha
    have heq : (θ T₂ + T₂ * Real.log (d₀.lam 2)) - (θ T₁ + T₁ * Real.log (d₀.lam 2)) =
        (θ T₂ - θ T₁) - (-(Real.log (d₀.lam 2)) * (T₂ - T₁)) := by ring
    rw [heq] at hlt
    exact hlt.le
  · simp only [ha, ↓reduceIte, neg_zero, zero_mul, sub_zero]
    have hda1_pos : 0 < ‖d₀.a 1 - a₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha))
    have hlt := Complex.abs_sub_argLift_lt_pi_of_mem_ball hT hcont hθ
      (half_pos hda1_pos) (half_le_self hda1_pos.le) fun t ht ↦ (hbd t ht).1 ha
    exact hlt.le

/-! ### 2. Reflection and Growth Bound for the Shifted Conjugated Series -/

private theorem shift_conj_F_bound (d : GeneralDirichletSeries) (a : ℂ)
    {C_F μ ν : ℝ} (_hC : 0 < C_F) (hμ : 0 < μ) (hν : 0 < ν)
    (hF : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖d.F N s‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖d.F N ((d.δ : ℂ) - s)‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν)) :
    ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖((d.shift a).conj).F N s‖ ≤ (C_F + ‖a‖) * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖((d.shift a).conj).F N ((((d.shift a).conj).δ : ℂ) - s)‖ ≤
        (C_F + ‖a‖) * (N : ℝ) ^ (μ * |s.re| + ν) := by
  intro N hN s
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp_nn : 0 ≤ μ * |s.re| + ν := by positivity
  have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (μ * |s.re| + ν) := Real.one_le_rpow hN1 hexp_nn
  have hconj_re : (starRingEnd ℂ s).re = s.re := by simp
  have hbd := hF N hN (starRingEnd ℂ s)
  rw [hconj_re] at hbd
  constructor
  · have h1 := (d.shift a).F_conj N (starRingEnd ℂ s)
    rw [Complex.conj_conj, d.shift_F hN] at h1
    rw [h1, Complex.norm_conj]
    calc ‖d.F N (starRingEnd ℂ s) - a‖
        ≤ ‖d.F N (starRingEnd ℂ s)‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) + ‖a‖ * (N : ℝ) ^ (μ * |s.re| + ν) :=
          add_le_add hbd.1 (le_mul_of_one_le_right (norm_nonneg a) hNpow)
      _ = (C_F + ‖a‖) * (N : ℝ) ^ (μ * |s.re| + ν) := by ring
  · have hbar : (((d.shift a).conj).δ : ℂ) - s =
        starRingEnd ℂ ((d.δ : ℂ) - starRingEnd ℂ s) := by
      rw [conj_δ, shift_δ]
      simp [map_sub, Complex.conj_ofReal]
    have h1 := (d.shift a).F_conj N ((d.δ : ℂ) - starRingEnd ℂ s)
    rw [← hbar, d.shift_F hN] at h1
    rw [h1, Complex.norm_conj]
    calc ‖d.F N ((d.δ : ℂ) - starRingEnd ℂ s) - a‖
        ≤ ‖d.F N ((d.δ : ℂ) - starRingEnd ℂ s)‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) + ‖a‖ * (N : ℝ) ^ (μ * |s.re| + ν) :=
          add_le_add hbd.2 (le_mul_of_one_le_right (norm_nonneg a) hNpow)
      _ = (C_F + ‖a‖) * (N : ℝ) ^ (μ * |s.re| + ν) := by ring

private theorem h_eq_G_mul_conj_shift_conj (d : GeneralDirichletSeries) {N : ℕ} (hN : 1 ≤ N)
    (a : ℂ) {r t : ℝ} (ht : t ≠ 0) :
    d.h N a (((-r : ℝ) : ℂ) + (t : ℂ) * I) =
      d.G (((-r : ℝ) : ℂ) + (t : ℂ) * I) *
        starRingEnd ℂ (((d.shift a).conj).h N (-starRingEnd ℂ a)
          (((d.δ + r : ℝ) : ℂ) + (t : ℂ) * I)) := by
  set s : ℂ := ((-r : ℝ) : ℂ) + (t : ℂ) * I
  set w : ℂ := ((d.δ + r : ℝ) : ℂ) + (t : ℂ) * I
  have hs_im : s.im ≠ 0 := by simp [s, ht]
  have hbar : starRingEnd ℂ w = (d.δ : ℂ) - s := by
    apply Complex.ext <;> simp [s, w]
  rw [d.h_reflection hN a hs_im]
  congr 1
  have hconj := congrArg (starRingEnd ℂ) ((d.shift a).zetaApprox_conj N (starRingEnd ℂ w))
  rw [Complex.conj_conj, Complex.conj_conj, hbar] at hconj
  rw [GeneralDirichletSeries.h_def, map_sub, map_neg, Complex.conj_conj, sub_neg_eq_add, hconj]

/-! ### 3. Zero-Free-Boundary Rectangle Counting Asymptotic -/

private theorem rect_zeroCount_asymp_of_bounds (d : GeneralDirichletSeries) (a : ℂ)
    {γ σ_a C_h C_G T_h t₀_G T₀ T₀' : ℝ}
    (hγ : 0 < γ) (hσ_a : 0 < σ_a) (_hC_h : 0 < C_h) (_hC_G : 0 < C_G)
    (hT_h : 2 ≤ T_h) (_ht₀_G : 1 ≤ t₀_G) (hT₀ : 0 < T₀) (_hT₀' : 0 < T₀')
    (hhor : ∀ {N : ℕ}, 2 ≤ N → ∀ {T a_l b_r : ℝ},
      max T_h (16 * σ_a * (N : ℝ) ^ γ) ≤ T →
      -(σ_a * (N : ℝ) ^ γ) ≤ a_l → a_l ≤ b_r → b_r ≤ σ_a * (N : ℝ) ^ γ →
      (∀ x ∈ Icc a_l b_r, d.h N a ((x : ℂ) + (T : ℂ) * I) ≠ 0) →
      ∀ {θ : ℝ → ℝ},
        Complex.IsArgLift (fun x : ℝ ↦ d.h N a ((x : ℂ) + (T : ℂ) * I)) a_l b_r θ →
        |θ b_r - θ a_l| ≤ C_h * (N : ℝ) ^ γ * Real.log T)
    (hG_asymp : ∀ (σ T U : ℝ), t₀_G ≤ T → 2 * |σ| ≤ T → 0 ≤ U →
      |(d.argLiftG σ T - d.argLiftG σ (T + U)) -
        (2 * d.A * ((T + U) * Real.log (T + U) - T * Real.log T) +
          (2 * d.B - 2 * Real.log d.lamFactor) * U)| ≤ C_G * (|σ| + 1))
    {N : ℕ} (hN : 2 ≤ N)
    (hright_bd : ∀ s : ℂ, T₀ ≤ s.im → σ_a * (N : ℝ) ^ γ ≤ s.re →
      (a ≠ d.a 1 → d.h N a s ∈ Metric.ball (d.a 1 - a) (‖d.a 1 - a‖ / 2)) ∧
      (a = d.a 1 → d.h N a s * (d.lam 2 : ℂ) ^ s ∈ Metric.ball (d.a 2) (‖d.a 2‖ / 2)))
    (hshift_bd : ∀ s : ℂ, T₀' ≤ s.im → (d.δ + σ_a * (N : ℝ) ^ γ) ≤ s.re →
      (-starRingEnd ℂ a ≠ ((d.shift a).conj).a 1 →
        ((d.shift a).conj).h N (-starRingEnd ℂ a) s ∈
          Metric.ball (((d.shift a).conj).a 1 - (-starRingEnd ℂ a))
            (‖((d.shift a).conj).a 1 - (-starRingEnd ℂ a)‖ / 2)) ∧
      (-starRingEnd ℂ a = ((d.shift a).conj).a 1 →
        ((d.shift a).conj).h N (-starRingEnd ℂ a) s * (((d.shift a).conj).lam 2 : ℂ) ^ s ∈
          Metric.ball (((d.shift a).conj).a 2) (‖((d.shift a).conj).a 2‖ / 2)))
    {T U T₁ T₂ : ℝ} (hT_ge2 : 2 ≤ T) (hU : 0 ≤ U)
    (hT₁_base : max T_h (max T₀ (max T₀' t₀_G)) ≤ T₁)
    (hT₁_16r : 16 * (σ_a * (N : ℝ) ^ γ) ≤ T₁)
    (hT₁₂ : T₁ ≤ T₂) (hT₂_hi : T₂ ≤ T + U + 1 / 4)
    (hfr : ∀ s ∈ frontier (Rectangle (((-(σ_a * (N : ℝ) ^ γ) : ℝ) : ℂ) + (T₁ : ℂ) * I)
      (((σ_a * (N : ℝ) ^ γ : ℝ) : ℂ) + (T₂ : ℂ) * I)), d.h N a s ≠ 0) :
    |(TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
        (Rectangle (((-(σ_a * (N : ℝ) ^ γ) : ℝ) : ℂ) + (T₁ : ℂ) * I)
          (((σ_a * (N : ℝ) ^ γ : ℝ) : ℂ) + (T₂ : ℂ) * I)) : ℝ) -
      ((d.A / Real.pi) * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
        ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * (T₂ - T₁))| ≤
      ((4 * C_h + (C_G * (σ_a + 1) + 2 * Real.pi) / Real.log 2) / (2 * Real.pi)) *
        (N : ℝ) ^ γ * Real.log (T + U) := by
  have hN1 : 1 ≤ N := by omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNγ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN_ge1 hγ.le
  set r : ℝ := σ_a * (N : ℝ) ^ γ
  have hr_pos : 0 < r := mul_pos hσ_a (lt_of_lt_of_le zero_lt_one hNγ_ge1)
  set z : ℂ := ((-r : ℝ) : ℂ) + (T₁ : ℂ) * I
  set w : ℂ := (r : ℂ) + (T₂ : ℂ) * I
  have hz_re : z.re = -r := by simp [z]
  have hw_re : w.re = r := by simp [w]
  have hz_im : z.im = T₁ := by simp [z]
  have hw_im : w.im = T₂ := by simp [w]
  have hre_le : z.re ≤ w.re := by rw [hz_re, hw_re]; linarith
  have him_le : z.im ≤ w.im := by rw [hz_im, hw_im]; exact hT₁₂
  have hT₁_Th : T_h ≤ T₁ := (le_max_left _ _).trans hT₁_base
  have hT₁_T₀ : T₀ ≤ T₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT₁_base
  have hT₁_T₀' : T₀' ≤ T₁ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT₁_base
  have hT₁_t₀G : t₀_G ≤ T₁ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT₁_base
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le hT₀ hT₁_T₀
  have hT₂_pos : 0 < T₂ := lt_of_lt_of_le hT₁_pos hT₁₂
  have hT₁_ge2 : 2 ≤ T₁ := hT_h.trans hT₁_Th
  have hT₂_ge2 : 2 ≤ T₂ := hT₁_ge2.trans hT₁₂
  have hU_open : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
  have hRU : Rectangle z w ⊆ {s : ℂ | 0 < s.im} := by
    intro s hs
    have him := hs.2
    rw [uIcc_of_le him_le, hz_im, hw_im] at him
    exact lt_of_lt_of_le hT₁_pos him.1
  have hfr_bot : ∀ x ∈ Icc (-r) r, d.h N a ((x : ℂ) + (T₁ : ℂ) * I) ≠ 0 := by
    intro x hx
    refine hfr ((x : ℂ) + (T₁ : ℂ) * I) ?_
    rw [Complex.frontier_rectangle z w]
    exact Or.inl ⟨by rw [hz_re, hw_re, uIcc_of_le (by linarith : -r ≤ r)]; simpa using hx,
      Or.inl (by simp [hz_im])⟩
  have hfr_top : ∀ x ∈ Icc (-r) r, d.h N a ((x : ℂ) + (T₂ : ℂ) * I) ≠ 0 := by
    intro x hx
    refine hfr ((x : ℂ) + (T₂ : ℂ) * I) ?_
    rw [Complex.frontier_rectangle z w]
    exact Or.inl ⟨by rw [hz_re, hw_re, uIcc_of_le (by linarith : -r ≤ r)]; simpa using hx,
      Or.inr (by simp [hw_im])⟩
  have hfr_right : ∀ t ∈ Icc T₁ T₂, d.h N a ((r : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro t ht
    refine hfr ((r : ℂ) + (t : ℂ) * I) ?_
    rw [Complex.frontier_rectangle z w]
    exact Or.inr ⟨Or.inr (by simp [hw_re]),
      by rw [hz_im, hw_im, uIcc_of_le hT₁₂]; simpa using ht⟩
  have hfr_left : ∀ t ∈ Icc T₁ T₂, d.h N a (((-r : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro t ht
    refine hfr (((-r : ℝ) : ℂ) + (t : ℂ) * I) ?_
    rw [Complex.frontier_rectangle z w]
    exact Or.inr ⟨Or.inl (by simp [hz_re]),
      by rw [hz_im, hw_im, uIcc_of_le hT₁₂]; simpa using ht⟩
  have hneU : ∃ s ∈ Rectangle z w, d.h N a s ≠ 0 := by
    refine ⟨w, ⟨right_mem_uIcc, right_mem_uIcc⟩, ?_⟩
    simpa [w] using hfr_right T₂ (right_mem_Icc.mpr hT₁₂)
  have hcont_h_uhp : ContinuousOn (d.h N a) {s : ℂ | 0 < s.im} :=
    (d.analyticOnNhd_h_upperHalfPlane N a).continuousOn
  have hcont_bot : ContinuousOn (fun x : ℝ ↦ d.h N a ((x : ℂ) + (T₁ : ℂ) * I)) (Icc (-r) r) :=
    hcont_h_uhp.comp (by fun_prop) fun x _ ↦ by simp [hT₁_pos]
  have hcont_top : ContinuousOn (fun x : ℝ ↦ d.h N a ((x : ℂ) + (T₂ : ℂ) * I)) (Icc (-r) r) :=
    hcont_h_uhp.comp (by fun_prop) fun x _ ↦ by simp [hT₂_pos]
  have hcont_right : ContinuousOn (fun t : ℝ ↦ d.h N a ((r : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂) :=
    hcont_h_uhp.comp (by fun_prop) fun t ht ↦ by simp [lt_of_lt_of_le hT₁_pos ht.1]
  obtain ⟨θ_bot, hθ_bot⟩ := Complex.exists_isArgLift (by linarith : -r ≤ r) hcont_bot hfr_bot
  obtain ⟨θ_top, hθ_top⟩ := Complex.exists_isArgLift (by linarith : -r ≤ r) hcont_top hfr_top
  obtain ⟨θ_right, hθ_right⟩ := Complex.exists_isArgLift hT₁₂ hcont_right hfr_right
  set d' : GeneralDirichletSeries := (d.shift a).conj
  set a' : ℂ := -starRingEnd ℂ a
  have hcont_d' : ContinuousOn
      (fun t : ℝ ↦ d'.h N a' (((d.δ + r : ℝ) : ℂ) + (t : ℂ) * I)) (Icc T₁ T₂) :=
    (d'.analyticOnNhd_h_upperHalfPlane N a').continuousOn.comp (by fun_prop) fun t ht ↦ by
      simp [lt_of_lt_of_le hT₁_pos ht.1]
  have hnz_d' : ∀ t ∈ Icc T₁ T₂,
      d'.h N a' (((d.δ + r : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro t ht h0
    have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht.1
    have heq := d.h_eq_G_mul_conj_shift_conj hN1 a (r := r) ht_pos.ne'
    change d.h N a (((-r : ℝ) : ℂ) + (t : ℂ) * I) =
      d.G (((-r : ℝ) : ℂ) + (t : ℂ) * I) *
        starRingEnd ℂ (d'.h N a' (((d.δ + r : ℝ) : ℂ) + (t : ℂ) * I)) at heq
    rw [h0, map_zero, mul_zero] at heq
    exact hfr_left t ht heq
  obtain ⟨φ_c, hφ_c⟩ := Complex.exists_isArgLift hT₁₂ hcont_d' hnz_d'
  let θ_left : ℝ → ℝ := fun t ↦ d.argLiftG (-r) t - φ_c t
  have hθ_left_prod : Complex.IsArgLift
      (fun t : ℝ ↦ d.G (((-r : ℝ) : ℂ) + (t : ℂ) * I) *
        starRingEnd ℂ (d'.h N a' (((d.δ + r : ℝ) : ℂ) + (t : ℂ) * I))) T₁ T₂ θ_left := by
    have hG_lift := d.isArgLift_argLiftG (-r) (T₂ := T₂) hT₁_pos
    have hconj_lift := hφ_c.conj
    have hmul := hG_lift.mul hconj_lift
    simpa only [θ_left, sub_eq_add_neg, Pi.neg_apply] using hmul
  have hθ_left : Complex.IsArgLift
      (fun t ↦ d.h N a ((z.re : ℂ) + (t : ℂ) * I)) T₁ T₂ θ_left := by
    refine hθ_left_prod.congr fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hT₁_pos ht.1
    rw [hz_re]
    exact (d.h_eq_G_mul_conj_shift_conj hN1 a (r := r) ht_pos.ne').symm
  have hAP := Complex.two_pi_mul_zeroCount_rectangle_eq (f := d.h N a) (U := {s : ℂ | 0 < s.im})
    hre_le him_le hU_open hRU (d.analyticOnNhd_h_upperHalfPlane N a) hfr hneU
    (by simpa only [hz_re, hw_re, hz_im] using hθ_bot)
    (by simpa only [hz_re, hw_re, hw_im] using hθ_top)
    (by simpa only [hw_re, hz_im, hw_im] using hθ_right)
    (by simpa only [hz_im, hw_im] using hθ_left)
  simp only [hz_re, hw_re, hz_im, hw_im] at hAP
  have hT₁_16r' : 16 * σ_a * (N : ℝ) ^ γ ≤ T₁ := by simpa only [r, mul_assoc] using hT₁_16r
  have hbot_bd : |θ_bot r - θ_bot (-r)| ≤ C_h * (N : ℝ) ^ γ * Real.log T₁ :=
    hhor hN (max_le hT₁_Th hT₁_16r') le_rfl (by linarith) le_rfl hfr_bot hθ_bot
  have htop_bd : |θ_top r - θ_top (-r)| ≤ C_h * (N : ℝ) ^ γ * Real.log T₂ :=
    hhor hN (max_le (hT₁_Th.trans hT₁₂) (hT₁_16r'.trans hT₁₂)) le_rfl (by linarith) le_rfl
      hfr_top hθ_top
  have hlogT₁_le : Real.log T₁ ≤ Real.log T₂ := Real.log_le_log hT₁_pos hT₁₂
  have hbot_bd2 : |θ_bot r - θ_bot (-r)| ≤ C_h * (N : ℝ) ^ γ * Real.log T₂ :=
    hbot_bd.trans (by gcongr)
  have hright_bd_Icc : ∀ t ∈ Icc T₁ T₂,
      (a ≠ d.a 1 → d.h N a ((r : ℂ) + (t : ℂ) * I) ∈
        Metric.ball (d.a 1 - a) (‖d.a 1 - a‖ / 2)) ∧
      (a = d.a 1 → d.h N a ((r : ℂ) + (t : ℂ) * I) * (d.lam 2 : ℂ) ^ ((r : ℂ) + (t : ℂ) * I) ∈
        Metric.ball (d.a 2) (‖d.a 2‖ / 2)) := fun t ht ↦
    hright_bd ((r : ℂ) + (t : ℂ) * I) (by simp [hT₁_T₀.trans ht.1]) (by simp [r])
  have hright_edge := abs_sub_argLift_edge_le d a N r T₁ T₂ hT₁₂ hcont_right hright_bd_Icc
    hθ_right
  have hshift_bd_Icc : ∀ t ∈ Icc T₁ T₂,
      (a' ≠ d'.a 1 → d'.h N a' (((d.δ + r : ℝ) : ℂ) + (t : ℂ) * I) ∈
        Metric.ball (d'.a 1 - a') (‖d'.a 1 - a'‖ / 2)) ∧
      (a' = d'.a 1 → d'.h N a' (((d.δ + r : ℝ) : ℂ) + (t : ℂ) * I) *
        (d'.lam 2 : ℂ) ^ (((d.δ + r : ℝ) : ℂ) + (t : ℂ) * I) ∈
          Metric.ball (d'.a 2) (‖d'.a 2‖ / 2)) := fun t ht ↦
    hshift_bd (((d.δ + r : ℝ) : ℂ) + (t : ℂ) * I) (by simp [hT₁_T₀'.trans ht.1]) (by simp [r])
  have hleft_shift_edge := abs_sub_argLift_edge_le d' a' N (d.δ + r) T₁ T₂ hT₁₂ hcont_d'
    hshift_bd_Icc hφ_c
  have ha'_eq : (a' = d'.a 1) ↔ (d.a 1 = 0) := by
    simp only [a', d', conj_a, shift_a_one, map_sub]
    constructor
    · intro ha1
      have h0 : starRingEnd ℂ (d.a 1) = 0 := by linear_combination -ha1
      exact (map_eq_zero (starRingEnd ℂ)).mp h0
    · intro ha1
      rw [ha1, map_zero, zero_sub]
  have hd'_lam2 : d'.lam 2 = d.lam 2 := by simp [d']
  simp only [ha'_eq, hd'_lam2] at hleft_shift_edge
  have hG_bd := hG_asymp (-r) T₁ (T₂ - T₁) hT₁_t₀G
    (by rw [abs_neg, abs_of_pos hr_pos]; linarith) (sub_nonneg.mpr hT₁₂)
  rw [add_sub_cancel, abs_neg, abs_of_pos hr_pos] at hG_bd
  have hpsi_eq : 2 * d.psiShift a =
      -((if a = d.a 1 then Real.log (d.lam 2) else 0) +
        (if d.a 1 = 0 then Real.log (d.lam 2) else 0)) := by
    rw [d.psiShift_def]; ring
  have hdiff_id :
      2 * Real.pi * (TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im} (Rectangle z w) : ℝ) -
        (2 * d.A * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
          (2 * d.B - 2 * Real.log d.lamFactor + 2 * d.psiShift a) * (T₂ - T₁)) =
      (θ_bot r - θ_bot (-r)) - (θ_top r - θ_top (-r)) +
        ((θ_right T₂ - θ_right T₁) -
          (-(if a = d.a 1 then Real.log (d.lam 2) else 0) * (T₂ - T₁))) +
        ((d.argLiftG (-r) T₁ - d.argLiftG (-r) T₂) -
          (2 * d.A * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
            (2 * d.B - 2 * Real.log d.lamFactor) * (T₂ - T₁))) +
        ((φ_c T₂ - φ_c T₁) -
          (-(if d.a 1 = 0 then Real.log (d.lam 2) else 0) * (T₂ - T₁))) := by
    rw [hAP, hpsi_eq]
    dsimp only [θ_left]
    ring
  have h2pi_err :
      |2 * Real.pi * (TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im} (Rectangle z w) : ℝ) -
        (2 * d.A * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
          (2 * d.B - 2 * Real.log d.lamFactor + 2 * d.psiShift a) * (T₂ - T₁))| ≤
      2 * C_h * (N : ℝ) ^ γ * Real.log T₂ + C_G * (r + 1) + 2 * Real.pi := by
    rw [hdiff_id]
    have h1 := abs_add_le
      ((θ_bot r - θ_bot (-r)) - (θ_top r - θ_top (-r)) +
        ((θ_right T₂ - θ_right T₁) -
          (-(if a = d.a 1 then Real.log (d.lam 2) else 0) * (T₂ - T₁))) +
        ((d.argLiftG (-r) T₁ - d.argLiftG (-r) T₂) -
          (2 * d.A * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
            (2 * d.B - 2 * Real.log d.lamFactor) * (T₂ - T₁))))
      ((φ_c T₂ - φ_c T₁) - (-(if d.a 1 = 0 then Real.log (d.lam 2) else 0) * (T₂ - T₁)))
    have h2 := abs_add_le
      ((θ_bot r - θ_bot (-r)) - (θ_top r - θ_top (-r)) +
        ((θ_right T₂ - θ_right T₁) -
          (-(if a = d.a 1 then Real.log (d.lam 2) else 0) * (T₂ - T₁))))
      ((d.argLiftG (-r) T₁ - d.argLiftG (-r) T₂) -
        (2 * d.A * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
          (2 * d.B - 2 * Real.log d.lamFactor) * (T₂ - T₁)))
    have h3 := abs_add_le ((θ_bot r - θ_bot (-r)) - (θ_top r - θ_top (-r)))
      ((θ_right T₂ - θ_right T₁) - (-(if a = d.a 1 then Real.log (d.lam 2) else 0) * (T₂ - T₁)))
    have h4 := abs_sub (θ_bot r - θ_bot (-r)) (θ_top r - θ_top (-r))
    linarith
  have hTU_ge2 : 2 ≤ T + U := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTU_ge : Real.log 2 ≤ Real.log (T + U) := Real.log_le_log zero_lt_two hTU_ge2
  have hlogT₂_le : Real.log T₂ ≤ 2 * Real.log (T + U) := by
    have hT₂_le : T₂ ≤ 2 * (T + U) := by linarith
    calc Real.log T₂ ≤ Real.log (2 * (T + U)) := Real.log_le_log hT₂_pos hT₂_le
      _ = Real.log 2 + Real.log (T + U) := Real.log_mul two_ne_zero (by linarith)
      _ ≤ 2 * Real.log (T + U) := by linarith
  have h1_le_log : 1 ≤ Real.log (T + U) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogTU_ge
  have hr1_le : C_G * (r + 1) ≤
      (C_G * (σ_a + 1) / Real.log 2) * (N : ℝ) ^ γ * Real.log (T + U) := by
    have hr1 : r + 1 ≤ (σ_a + 1) * (N : ℝ) ^ γ := by dsimp [r]; linarith
    calc C_G * (r + 1) ≤ C_G * ((σ_a + 1) * (N : ℝ) ^ γ) := by gcongr
      _ = C_G * (σ_a + 1) * (N : ℝ) ^ γ * 1 := by ring
      _ ≤ C_G * (σ_a + 1) * (N : ℝ) ^ γ * (Real.log (T + U) / Real.log 2) := by gcongr
      _ = (C_G * (σ_a + 1) / Real.log 2) * (N : ℝ) ^ γ * Real.log (T + U) := by ring
  have h2pi_le : 2 * Real.pi ≤ (2 * Real.pi / Real.log 2) * (N : ℝ) ^ γ * Real.log (T + U) := by
    calc 2 * Real.pi = 2 * Real.pi * 1 * 1 := by ring
      _ ≤ 2 * Real.pi * (N : ℝ) ^ γ * (Real.log (T + U) / Real.log 2) := by gcongr
      _ = (2 * Real.pi / Real.log 2) * (N : ℝ) ^ γ * Real.log (T + U) := by ring
  have h2Ch_le : 2 * C_h * (N : ℝ) ^ γ * Real.log T₂ ≤
      4 * C_h * (N : ℝ) ^ γ * Real.log (T + U) := by
    calc 2 * C_h * (N : ℝ) ^ γ * Real.log T₂
        ≤ 2 * C_h * (N : ℝ) ^ γ * (2 * Real.log (T + U)) := by gcongr
      _ = 4 * C_h * (N : ℝ) ^ γ * Real.log (T + U) := by ring
  have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hdiv_eq :
      |(TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im} (Rectangle z w) : ℝ) -
        ((d.A / Real.pi) * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
          ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * (T₂ - T₁))| =
      |2 * Real.pi * (TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im} (Rectangle z w) : ℝ) -
        (2 * d.A * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
          (2 * d.B - 2 * Real.log d.lamFactor + 2 * d.psiShift a) * (T₂ - T₁))| /
        (2 * Real.pi) := by
    have hmul :
        2 * Real.pi * (TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im} (Rectangle z w) : ℝ) -
          (2 * d.A * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
            (2 * d.B - 2 * Real.log d.lamFactor + 2 * d.psiShift a) * (T₂ - T₁)) =
        (2 * Real.pi) *
          ((TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im} (Rectangle z w) : ℝ) -
            ((d.A / Real.pi) * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
              ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * (T₂ - T₁))) := by
      field_simp [Real.pi_ne_zero]
    rw [hmul, abs_mul, abs_of_pos h2pi_pos, mul_div_cancel_left₀ _ h2pi_pos.ne']
  rw [hdiv_eq]
  calc |2 * Real.pi * (TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im} (Rectangle z w) : ℝ) -
        (2 * d.A * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
          (2 * d.B - 2 * Real.log d.lamFactor + 2 * d.psiShift a) * (T₂ - T₁))| / (2 * Real.pi)
      ≤ (2 * C_h * (N : ℝ) ^ γ * Real.log T₂ + C_G * (r + 1) + 2 * Real.pi) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right h2pi_err h2pi_pos.le
    _ ≤ (4 * C_h * (N : ℝ) ^ γ * Real.log (T + U) +
          (C_G * (σ_a + 1) / Real.log 2) * (N : ℝ) ^ γ * Real.log (T + U) +
          (2 * Real.pi / Real.log 2) * (N : ℝ) ^ γ * Real.log (T + U)) / (2 * Real.pi) := by
        gcongr
    _ = ((4 * C_h + (C_G * (σ_a + 1) + 2 * Real.pi) / Real.log 2) / (2 * Real.pi)) *
          (N : ℝ) ^ γ * Real.log (T + U) := by ring

/-! ### 4. Endpoint Perturbation and Boundary-Zero-Free Sandwiching -/

private theorem abs_mul_log_sub_mul_log_le {x y M : ℝ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hxM : x ≤ M) (hyM : y ≤ M) (hdiff : |x - y| ≤ 1 / 4) :
    |x * Real.log x - y * Real.log y| ≤ (Real.log M + 1) / 4 := by
  have hM_ge2 : 2 ≤ M := hx.trans hxM
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hAux : ∀ {u v : ℝ}, 2 ≤ u → u < v → v ≤ M → |u - v| ≤ 1 / 4 →
      |u * Real.log u - v * Real.log v| ≤ (Real.log M + 1) / 4 := by
    intro u v hu huv hvM huv_diff
    let f : ℝ → ℝ := fun t ↦ t * Real.log t
    have hcont : ContinuousOn f (Icc u v) := by
      refine continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦ ?_)
      have : 0 < t := by linarith [ht.1]
      exact this.ne'
    have hderiv : ∀ t ∈ Ioo u v, HasDerivAt f (Real.log t + 1) t := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne')
      refine h1.congr_deriv ?_
      simp only [id_eq, one_mul, mul_inv_cancel₀ ht_pos.ne']
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ huv hcont hderiv
    have hc_pos : 0 < c := by linarith [hc.1]
    have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg (by linarith [hc.1])
    have hlogc_le : Real.log c ≤ Real.log M := Real.log_le_log hc_pos (hc.2.le.trans hvM)
    have hslope_eq : f v - f u = (Real.log c + 1) * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
    calc |u * Real.log u - v * Real.log v|
        = |f v - f u| := abs_sub_comm (f u) (f v)
      _ = |(Real.log c + 1) * (v - u)| := by rw [hslope_eq]
      _ = |Real.log c + 1| * |v - u| := abs_mul _ _
      _ = (Real.log c + 1) * |u - v| := by rw [abs_of_nonneg (by linarith), abs_sub_comm]
      _ ≤ (Real.log M + 1) * (1 / 4) := by gcongr
      _ = (Real.log M + 1) / 4 := by ring
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hAux hx hlt hyM hdiff
  · rw [sub_self, abs_zero]; linarith
  · rw [abs_sub_comm]
    exact hAux hy hgt hxM (by rwa [abs_sub_comm])

private theorem mainTerm_perturb_le (d : GeneralDirichletSeries) (a : ℂ)
    {T U T₁ T₂ : ℝ} (hT : 2 ≤ T) (hU : 0 ≤ U)
    (hT₁_lo : 2 ≤ T₁) (hT₂_lo : 2 ≤ T₂)
    (hT₁_d : |T₁ - T| ≤ 1 / 4) (hT₂_d : |T₂ - (T + U)| ≤ 1 / 4) :
    |((d.A / Real.pi) * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
        ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * (T₂ - T₁)) -
      ((d.A / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T) +
        ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * U)| ≤
      (((d.A / Real.pi) * (1 + 1 / (2 * Real.log 2)) +
        |(d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi| / (2 * Real.log 2))) *
        Real.log (T + U) := by
  have hTU_ge2 : 2 ≤ T + U := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTU_ge : Real.log 2 ≤ Real.log (T + U) := Real.log_le_log zero_lt_two hTU_ge2
  have hlog2T_le : Real.log (2 * (T + U)) ≤ 2 * Real.log (T + U) := by
    rw [Real.log_mul two_ne_zero (by linarith)]
    linarith
  have hM : T ≤ 2 * (T + U) ∧ T + U ≤ 2 * (T + U) ∧ T₁ ≤ 2 * (T + U) ∧ T₂ ≤ 2 * (T + U) := by
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · linarith [(abs_le.mp hT₁_d).2]
    · linarith [(abs_le.mp hT₂_d).2]
  have hmul₁ := abs_mul_log_sub_mul_log_le hT₁_lo hT hM.2.2.1 hM.1 hT₁_d
  have hmul₂ := abs_mul_log_sub_mul_log_le hT₂_lo hTU_ge2 hM.2.2.2 hM.2.1 hT₂_d
  have hlog_step : (Real.log (2 * (T + U)) + 1) / 4 + (Real.log (2 * (T + U)) + 1) / 4 ≤
      (1 + 1 / (2 * Real.log 2)) * Real.log (T + U) := by
    have h1 : 1 ≤ Real.log (T + U) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogTU_ge
    calc (Real.log (2 * (T + U)) + 1) / 4 + (Real.log (2 * (T + U)) + 1) / 4
        = (Real.log (2 * (T + U)) + 1) / 2 := by ring
      _ ≤ (2 * Real.log (T + U) + Real.log (T + U) / Real.log 2) / 2 := by gcongr
      _ = (1 + 1 / (2 * Real.log 2)) * Real.log (T + U) := by ring
  have hA_nn : 0 ≤ d.A / Real.pi := div_nonneg d.A_pos.le Real.pi_pos.le
  have hlin_d : |(T₂ - T₁) - U| ≤ 1 / 2 := by
    have heq : (T₂ - T₁) - U = (T₂ - (T + U)) - (T₁ - T) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith)
  have h1_le_log : 1 ≤ Real.log (T + U) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogTU_ge
  have hlin_bd : |((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * ((T₂ - T₁) - U)| ≤
      (|(d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi| / (2 * Real.log 2)) *
        Real.log (T + U) := by
    rw [abs_mul]
    calc |(d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi| * |(T₂ - T₁) - U|
        ≤ |(d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi| * (1 / 2) := by gcongr
      _ ≤ |(d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi| *
            ((Real.log (T + U) / Real.log 2) / 2) := by gcongr
      _ = (|(d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi| / (2 * Real.log 2)) *
            Real.log (T + U) := by ring
  have hlog_term : |(d.A / Real.pi) * ((T₂ * Real.log T₂ - T₁ * Real.log T₁) -
        ((T + U) * Real.log (T + U) - T * Real.log T))| ≤
      (d.A / Real.pi) * (1 + 1 / (2 * Real.log 2)) * Real.log (T + U) := by
    rw [abs_mul, abs_of_nonneg hA_nn]
    have hsub_eq : (T₂ * Real.log T₂ - T₁ * Real.log T₁) -
          ((T + U) * Real.log (T + U) - T * Real.log T) =
        (T₂ * Real.log T₂ - (T + U) * Real.log (T + U)) -
          (T₁ * Real.log T₁ - T * Real.log T) := by ring
    have htri : |(T₂ * Real.log T₂ - T₁ * Real.log T₁) -
          ((T + U) * Real.log (T + U) - T * Real.log T)| ≤
        (1 + 1 / (2 * Real.log 2)) * Real.log (T + U) := by
      rw [hsub_eq]
      exact (abs_sub _ _).trans (by linarith)
    calc (d.A / Real.pi) * |(T₂ * Real.log T₂ - T₁ * Real.log T₁) -
          ((T + U) * Real.log (T + U) - T * Real.log T)|
        ≤ (d.A / Real.pi) * ((1 + 1 / (2 * Real.log 2)) * Real.log (T + U)) :=
          mul_le_mul_of_nonneg_left htri hA_nn
      _ = (d.A / Real.pi) * (1 + 1 / (2 * Real.log 2)) * Real.log (T + U) := by ring
  have hmain_eq :
      ((d.A / Real.pi) * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
        ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * (T₂ - T₁)) -
      ((d.A / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T) +
        ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * U) =
      (d.A / Real.pi) * ((T₂ * Real.log T₂ - T₁ * Real.log T₁) -
        ((T + U) * Real.log (T + U) - T * Real.log T)) +
      ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * ((T₂ - T₁) - U) := by ring
  rw [hmain_eq]
  exact (abs_add_le _ _).trans (by linarith)

private theorem eq_zero_of_divisor_toNat_ne_zero (d : GeneralDirichletSeries) (N : ℕ) (a : ℂ)
    {s : ℂ} (hs : 0 < s.im)
    (hne : (MeromorphicOn.divisor (d.h N a) {w : ℂ | 0 < w.im} s).toNat ≠ 0) :
    d.h N a s = 0 := by
  by_contra hnz
  have ha : AnalyticAt ℂ (d.h N a) s := d.analyticOnNhd_h_upperHalfPlane N a s hs
  have hm : MeromorphicOn (d.h N a) {w : ℂ | 0 < w.im} :=
    (d.analyticOnNhd_h_upperHalfPlane N a).meromorphicOn
  rw [hm.divisor_eq_analyticOrderNatAt ha hs, Int.toNat_natCast] at hne
  have h0 : analyticOrderNatAt (d.h N a) s = 0 := by
    rw [analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr hnz, ENat.toNat_zero]
  exact hne h0

private theorem aValueCount_sandwich (d : GeneralDirichletSeries) {N : ℕ} (a : ℂ)
    {r T U T₀ : ℝ} (hr : 0 < r) (hT₀ : 0 < T₀) (hT : T₀ ≤ T - 1 / 2) (hU : 0 < U)
    (hstrip_zero : ∀ s : ℂ, T₀ ≤ s.im → d.h N a s = 0 → |s.re| < r) :
    ∃ T₁_in T₂_in T₁_out T₂_out : ℝ,
      T < T₁_in ∧ T₁_in < T₂_in ∧ T₂_in < T + U ∧
      |T₁_in - T| ≤ 1 / 4 ∧ |T₂_in - (T + U)| ≤ 1 / 4 ∧
      T - 1 / 4 ≤ T₁_out ∧ T₁_out < T ∧ T + U < T₂_out ∧ T₂_out ≤ T + U + 1 / 4 ∧
      (∀ s ∈ frontier (Rectangle (((-r : ℝ) : ℂ) + (T₁_in : ℂ) * I) ((r : ℂ) + (T₂_in : ℂ) * I)),
        d.h N a s ≠ 0) ∧
      (∀ s ∈ frontier (Rectangle (((-r : ℝ) : ℂ) + (T₁_out : ℂ) * I) ((r : ℂ) + (T₂_out : ℂ) * I)),
        d.h N a s ≠ 0) ∧
      TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
        (Rectangle (((-r : ℝ) : ℂ) + (T₁_in : ℂ) * I) ((r : ℂ) + (T₂_in : ℂ) * I)) ≤
        d.aValueCount N a T U ∧
      d.aValueCount N a T U ≤ TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
        (Rectangle (((-r : ℝ) : ℂ) + (T₁_out : ℂ) * I) ((r : ℂ) + (T₂_out : ℂ) * I)) := by
  let K₀ : Set ℂ :=
    Rectangle (((-r : ℝ) : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I) ((r : ℂ) + ((T + U + 1 / 2 : ℝ) : ℂ) * I)
  have hK₀_comp : IsCompact K₀ := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK₀_uhp : K₀ ⊆ {s : ℂ | 0 < s.im} := by
    intro s hs
    have him := hs.2
    rw [show (((-r : ℝ) : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I).im = T - 1 / 2 by simp,
      show ((r : ℂ) + ((T + U + 1 / 2 : ℝ) : ℂ) * I).im = T + U + 1 / 2 by simp,
      uIcc_of_le (by linarith : T - 1 / 2 ≤ T + U + 1 / 2)] at him
    exact lt_of_lt_of_le (lt_of_lt_of_le hT₀ hT) him.1
  have hs₀_im : (0 : ℝ) < ((r : ℂ) + (T : ℂ) * I).im := by simp; linarith
  have hs₀_ne : d.h N a ((r : ℂ) + (T : ℂ) * I) ≠ 0 := fun hz ↦ by
    have hbd := hstrip_zero ((r : ℂ) + (T : ℂ) * I) (by simp; linarith) hz
    simp [abs_of_pos hr] at hbd
  have hZ_fin : {s ∈ K₀ | d.h N a s = 0}.Finite :=
    d.finite_zeros_h_of_isCompact hs₀_im hs₀_ne hK₀_comp hK₀_uhp
  let Z_im : Set ℝ := Complex.im '' {s ∈ K₀ | d.h N a s = 0}
  have hZ_im_fin : Z_im.Finite := hZ_fin.image Complex.im
  let δ_in : ℝ := min (1 / 4) (U / 4)
  have hδ_in_pos : 0 < δ_in := lt_min (by norm_num) (by linarith)
  have hδ_in_le1 : δ_in ≤ 1 / 4 := min_le_left _ _
  have hδ_in_le2 : δ_in ≤ U / 4 := min_le_right _ _
  obtain ⟨T₁_in, hT₁_in_mem, hT₁_in_nZ⟩ :=
    ((Set.Ioo_infinite (by linarith : T < T + δ_in)).sdiff hZ_im_fin).nonempty
  obtain ⟨T₂_in, hT₂_in_mem, hT₂_in_nZ⟩ :=
    ((Set.Ioo_infinite (by linarith : T + U - δ_in < T + U)).sdiff hZ_im_fin).nonempty
  obtain ⟨T₁_out, hT₁_out_mem, hT₁_out_nZ⟩ :=
    ((Set.Ioo_infinite (by linarith : T - 1 / 4 < T)).sdiff hZ_im_fin).nonempty
  obtain ⟨T₂_out, hT₂_out_mem, hT₂_out_nZ⟩ :=
    ((Set.Ioo_infinite (by linarith : T + U < T + U + 1 / 4)).sdiff hZ_im_fin).nonempty
  have hfr_of_avoid : ∀ {T₁ T₂ : ℝ}, T - 1 / 2 ≤ T₁ → T₁ ≤ T₂ → T₂ ≤ T + U + 1 / 2 →
      T₁ ∉ Z_im → T₂ ∉ Z_im →
      ∀ s ∈ frontier (Rectangle (((-r : ℝ) : ℂ) + (T₁ : ℂ) * I) ((r : ℂ) + (T₂ : ℂ) * I)),
        d.h N a s ≠ 0 := by
    intro T₁ T₂ hT₁_lo hT₁₂ hT₂_hi h1_nZ h2_nZ s hs h0
    rw [Complex.frontier_rectangle] at hs
    simp only [Set.mem_union, Complex.mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add] at hs
    rcases hs with ⟨hsre, hsim⟩ | ⟨hsre, hsim⟩
    · have hsK : s ∈ K₀ := by
        refine ⟨?_, ?_⟩
        · simpa [K₀] using hsre
        · rw [show (((-r : ℝ) : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I).im = T - 1 / 2 by simp,
            show ((r : ℂ) + ((T + U + 1 / 2 : ℝ) : ℂ) * I).im = T + U + 1 / 2 by simp,
            uIcc_of_le (by linarith : T - 1 / 2 ≤ T + U + 1 / 2)]
          rcases hsim with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      have himZ : s.im ∈ Z_im := ⟨s, ⟨hsK, h0⟩, rfl⟩
      rcases hsim with h1 | h2
      · exact h1_nZ (h1 ▸ himZ)
      · exact h2_nZ (h2 ▸ himZ)
    · have hsim_bounds : T₁ ≤ s.im ∧ s.im ≤ T₂ := by rwa [uIcc_of_le hT₁₂] at hsim
      have hbd := hstrip_zero s (by linarith) h0
      rcases hsre with hre | hre
      · rw [hre, abs_neg, abs_of_pos hr] at hbd; exact lt_irrefl r hbd
      · rw [hre, abs_of_pos hr] at hbd; exact lt_irrefl r hbd
  have hT₁_in_lt_T₂ : T₁_in < T₂_in := by linarith [hT₁_in_mem.2, hT₂_in_mem.1]
  have hT₁_out_lt_T₂ : T₁_out < T₂_out := by linarith [hT₁_out_mem.2, hT₂_out_mem.1]
  have hfr_in := hfr_of_avoid (by linarith [hT₁_in_mem.1]) hT₁_in_lt_T₂.le
    (by linarith [hT₂_in_mem.2]) hT₁_in_nZ hT₂_in_nZ
  have hfr_out := hfr_of_avoid (by linarith [hT₁_out_mem.1]) hT₁_out_lt_T₂.le
    (by linarith [hT₂_out_mem.2]) hT₁_out_nZ hT₂_out_nZ
  let U_uhp : Set ℂ := {s : ℂ | 0 < s.im}
  let S : Set ℂ := {s : ℂ | T < s.im ∧ s.im < T + U}
  let R_in : Set ℂ := Rectangle (((-r : ℝ) : ℂ) + (T₁_in : ℂ) * I) ((r : ℂ) + (T₂_in : ℂ) * I)
  let R_out : Set ℂ := Rectangle (((-r : ℝ) : ℂ) + (T₁_out : ℂ) * I) ((r : ℂ) + (T₂_out : ℂ) * I)
  let g : ℂ → ℕ := fun s ↦ (MeromorphicOn.divisor (d.h N a) U_uhp s).toNat
  have hR_out_fin : (R_out ∩ Function.support g).Finite := by
    refine hZ_fin.subset fun s ⟨hsR, hsg⟩ ↦ ?_
    have hs_im_pos : 0 < s.im := by
      have him := hsR.2
      rw [show (((-r : ℝ) : ℂ) + (T₁_out : ℂ) * I).im = T₁_out by simp,
        show ((r : ℂ) + (T₂_out : ℂ) * I).im = T₂_out by simp,
        uIcc_of_le hT₁_out_lt_T₂.le] at him
      linarith [hT₁_out_mem.1, him.1]
    have hhs : d.h N a s = 0 := d.eq_zero_of_divisor_toNat_ne_zero N a hs_im_pos hsg
    have hsK : s ∈ K₀ := by
      refine ⟨?_, ?_⟩
      · simpa [K₀, R_out] using hsR.1
      · have him := hsR.2
        rw [show (((-r : ℝ) : ℂ) + (T₁_out : ℂ) * I).im = T₁_out by simp,
          show ((r : ℂ) + (T₂_out : ℂ) * I).im = T₂_out by simp,
          uIcc_of_le hT₁_out_lt_T₂.le] at him
        rw [show (((-r : ℝ) : ℂ) + ((T - 1 / 2 : ℝ) : ℂ) * I).im = T - 1 / 2 by simp,
          show ((r : ℂ) + ((T + U + 1 / 2 : ℝ) : ℂ) * I).im = T + U + 1 / 2 by simp,
          uIcc_of_le (by linarith : T - 1 / 2 ≤ T + U + 1 / 2)]
        exact ⟨by linarith [hT₁_out_mem.1, him.1], by linarith [hT₂_out_mem.2, him.2]⟩
    exact ⟨hsK, hhs⟩
  have hS_sub_R_out : S ∩ Function.support g ⊆ R_out ∩ Function.support g := by
    intro s ⟨hsS, hsg⟩
    have hs_im_pos : 0 < s.im := by linarith [hsS.1]
    have hhs : d.h N a s = 0 := d.eq_zero_of_divisor_toNat_ne_zero N a hs_im_pos hsg
    have hre_lt : |s.re| < r := hstrip_zero s (by linarith [hsS.1]) hhs
    have hs_re : s.re ∈ uIcc (-r) r := by
      rw [uIcc_of_le (by linarith : -r ≤ r)]
      exact ⟨by linarith [(abs_lt.mp hre_lt).1], by linarith [(abs_lt.mp hre_lt).2]⟩
    have hs_im : s.im ∈ uIcc T₁_out T₂_out := by
      rw [uIcc_of_le hT₁_out_lt_T₂.le]
      exact ⟨by linarith [hT₁_out_mem.2, hsS.1], by linarith [hT₂_out_mem.1, hsS.2]⟩
    refine ⟨⟨?_, ?_⟩, hsg⟩
    · simpa [R_out] using hs_re
    · simpa [R_out] using hs_im
  have hS_fin : (S ∩ Function.support g).Finite := hR_out_fin.subset hS_sub_R_out
  have hR_in_sub_S : R_in ⊆ S := by
    intro s hs
    have him := hs.2
    rw [show (((-r : ℝ) : ℂ) + (T₁_in : ℂ) * I).im = T₁_in by simp,
      show ((r : ℂ) + (T₂_in : ℂ) * I).im = T₂_in by simp,
      uIcc_of_le hT₁_in_lt_T₂.le] at him
    exact ⟨by linarith [hT₁_in_mem.1, him.1], by linarith [hT₂_in_mem.2, him.2]⟩
  have hle_in : TauCeti.zeroCount (d.h N a) U_uhp R_in ≤ d.aValueCount N a T U := by
    rw [d.aValueCount_def]
    exact TauCeti.zeroCount_mono hR_in_sub_S hS_fin
  have hle_out : d.aValueCount N a T U ≤ TauCeti.zeroCount (d.h N a) U_uhp R_out := by
    rw [d.aValueCount_def]
    have hcongr : TauCeti.zeroCount (d.h N a) U_uhp S =
        TauCeti.zeroCount (d.h N a) U_uhp (S ∩ R_out) := by
      rw [TauCeti.zeroCount_def, TauCeti.zeroCount_def, finsum_mem_def, finsum_mem_def]
      congr 1
      ext s
      by_cases hsS : s ∈ S
      · by_cases hg0 : g s = 0
        · dsimp only [g] at hg0
          by_cases hsR : s ∈ R_out <;> simp [Set.indicator, hsS, hsR, hg0]
        · have hsR : s ∈ R_out := (hS_sub_R_out ⟨hsS, hg0⟩).1
          simp [hsS, hsR]
      · simp [hsS]
    rw [hcongr]
    exact TauCeti.zeroCount_mono Set.inter_subset_right hR_out_fin
  refine ⟨T₁_in, T₂_in, T₁_out, T₂_out, hT₁_in_mem.1, hT₁_in_lt_T₂, hT₂_in_mem.2,
    ?_, ?_, hT₁_out_mem.1.le, hT₁_out_mem.2, hT₂_out_mem.1, hT₂_out_mem.2.le,
    hfr_in, hfr_out, hle_in, hle_out⟩
  · rw [abs_of_nonneg (by linarith [hT₁_in_mem.1])]
    linarith [hT₁_in_mem.2]
  · rw [abs_of_nonpos (by linarith [hT₂_in_mem.2]), neg_sub]
    linarith [hT₂_in_mem.1]

/-! ### 5. Main $a$-Value Counting Asymptotics (Theorem 1.3 and Remarks 1.4, 1.8) -/

/-- Parametric asymptotic formula for $N_a(T, U)$ given an explicit polynomial-in-$N$ growth bound
for $F_N(s)$ and $F_N(\delta - s)$ with $\mu < 2A\gamma$. -/
theorem exists_count_asymp_of_F_bound (d : GeneralDirichletSeries)
    {C_F μ ν : ℝ} (hC : 0 < C_F) (hμ : 0 < μ) (hν : 0 < ν)
    (hF : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ,
      ‖d.F N s‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν) ∧
      ‖d.F N ((d.δ : ℂ) - s)‖ ≤ C_F * (N : ℝ) ^ (μ * |s.re| + ν))
    {γ : ℝ} (hγ : 0 < γ) (hμγ : μ < 2 * d.A * γ) (a : ℂ) :
    ∃ T_a C_a : ℝ, 0 < T_a ∧ 0 < C_a ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {T U : ℝ},
        T_a * (N : ℝ) ^ γ ≤ T → 0 ≤ U →
          |(d.aValueCount N a T U : ℝ) -
            ((d.A / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T) +
              ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * U)| ≤
            C_a * (N : ℝ) ^ γ * Real.log (T + U) := by
  let d' : GeneralDirichletSeries := (d.shift a).conj
  let a' : ℂ := -starRingEnd ℂ a
  have hC' : 0 < C_F + ‖a‖ := by positivity
  have hF' := d.shift_conj_F_bound a hC hμ hν hF
  have hμγ' : μ < 2 * d'.A * γ := by simpa [d'] using hμγ
  obtain ⟨T₀, hT₀, hstrip⟩ := d.exists_strip_bounds_of_F_bound hC hμ hν hF hγ hμγ
  obtain ⟨σ₀_a, hσ₀_a, ha_strip⟩ := hstrip a
  obtain ⟨T₀', hT₀', hstrip'⟩ := d'.exists_strip_bounds_of_F_bound hC' hμ hν hF' hγ hμγ'
  obtain ⟨σ'_a, hσ'_a, ha'_strip⟩ := hstrip' a'
  let σ_a : ℝ := max σ₀_a (σ'_a + |d.δ|) + 1
  have hσ_a : 0 < σ_a := by positivity
  have hleft_hor : ∃ T_l : ℝ, 0 < T_l ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ t : ℝ, T_l ≤ t →
      1 < ‖d.h N a (((-(σ_a * (N : ℝ) ^ γ) : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
    refine ⟨T₀, hT₀, fun {N} hN t ht ↦ ?_⟩
    have hNγ_nn : 0 ≤ (N : ℝ) ^ γ := by positivity
    have hσ_le : σ₀_a ≤ σ_a := le_trans (le_max_left _ _) (by linarith)
    refine (ha_strip hN _ (by simp [ht])).2.1 ?_
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hσ_le hNγ_nn
  obtain ⟨T_h, C_h, hT_h, hC_h, hhor⟩ := d.exists_horiz_argLift_bound a hσ_a hγ hleft_hor
  obtain ⟨t₀_G, C_G, ht₀_G, hC_G, hG_asymp⟩ := d.exists_abs_argLiftG_sub_asymptotic_le
  let T_base : ℝ := max T_h (max T₀ (max T₀' t₀_G))
  let T_a : ℝ := T_base + 1 + 16 * σ_a
  have hT_base_ge2 : 2 ≤ T_base := le_trans hT_h (le_max_left _ _)
  have hT_a : 0 < T_a := by dsimp [T_a]; positivity
  let C_rect : ℝ := (4 * C_h + (C_G * (σ_a + 1) + 2 * Real.pi) / Real.log 2) / (2 * Real.pi)
  let C_pert : ℝ := (d.A / Real.pi) * (1 + 1 / (2 * Real.log 2)) +
    |(d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi| / (2 * Real.log 2)
  let C_a : ℝ := C_rect + C_pert + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_rect_pos : 0 < C_rect := by
    dsimp [C_rect]
    have : 0 < (C_G * (σ_a + 1) + 2 * Real.pi) / Real.log 2 := by positivity [Real.pi_pos]
    positivity [Real.pi_pos]
  have hC_pert_nn : 0 ≤ C_pert := by
    dsimp [C_pert]
    have h1 : 0 ≤ d.A / Real.pi := div_nonneg d.A_pos.le Real.pi_pos.le
    positivity
  have hC_a : 0 < C_a := by dsimp [C_a]; linarith
  refine ⟨T_a, C_a, hT_a, hC_a, fun {N} hN {T U} hT hU ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNγ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN_ge1 hγ.le
  set r : ℝ := σ_a * (N : ℝ) ^ γ
  have hr_pos : 0 < r := mul_pos hσ_a (lt_of_lt_of_le zero_lt_one hNγ_ge1)
  have hT_lo : T_base + 1 + 16 * r ≤ T := by
    calc T_base + 1 + 16 * r
        = (T_base + 1) * 1 + 16 * σ_a * (N : ℝ) ^ γ := by dsimp [r]; ring
      _ ≤ (T_base + 1) * (N : ℝ) ^ γ + 16 * σ_a * (N : ℝ) ^ γ := by gcongr
      _ = T_a * (N : ℝ) ^ γ := by dsimp [T_a]; ring
      _ ≤ T := hT
  have hT_ge2 : 2 ≤ T := by
    have h16r : 0 < 16 * r := by positivity
    linarith
  have hTU_ge2 : 2 ≤ T + U := by linarith
  have hlogTU_pos : 0 < Real.log (T + U) :=
    lt_of_lt_of_le hlog2_pos (Real.log_le_log zero_lt_two hTU_ge2)
  rcases eq_or_lt_of_le hU with rfl | hU_pos
  · have hcount0 : d.aValueCount N a T 0 = 0 := by
      rw [d.aValueCount_def]
      have hemp : {s : ℂ | T < s.im ∧ s.im < T + 0} = ∅ := by
        ext s; simp only [add_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1; exact not_lt.mpr h1.le
      rw [hemp, TauCeti.zeroCount_empty]
    have hlogT_pos : 0 < Real.log T := by simpa only [add_zero] using hlogTU_pos
    simp only [hcount0, Nat.cast_zero, add_zero, sub_self, mul_zero, abs_zero]
    positivity
  have hright_bd : ∀ s : ℂ, T₀ ≤ s.im → σ_a * (N : ℝ) ^ γ ≤ s.re →
      (a ≠ d.a 1 → d.h N a s ∈ Metric.ball (d.a 1 - a) (‖d.a 1 - a‖ / 2)) ∧
      (a = d.a 1 → d.h N a s * (d.lam 2 : ℂ) ^ s ∈ Metric.ball (d.a 2) (‖d.a 2‖ / 2)) := by
    intro s hs_im hs_re
    refine (ha_strip hN s hs_im).1 ?_
    have hσ_le : σ₀_a ≤ σ_a := le_trans (le_max_left _ _) (by linarith)
    exact (mul_le_mul_of_nonneg_right hσ_le (by positivity)).trans hs_re
  have hshift_bd : ∀ s : ℂ, T₀' ≤ s.im → (d.δ + σ_a * (N : ℝ) ^ γ) ≤ s.re →
      (a' ≠ d'.a 1 → d'.h N a' s ∈ Metric.ball (d'.a 1 - a') (‖d'.a 1 - a'‖ / 2)) ∧
      (a' = d'.a 1 → d'.h N a' s * (d'.lam 2 : ℂ) ^ s ∈ Metric.ball (d'.a 2) (‖d'.a 2‖ / 2)) := by
    intro s hs_im hs_re
    refine (ha'_strip hN s hs_im).1 ?_
    have h1 : σ'_a * (N : ℝ) ^ γ ≤ (σ_a - |d.δ|) * (N : ℝ) ^ γ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := le_max_right σ₀_a (σ'_a + |d.δ|)
      dsimp [σ_a]; linarith
    have h2 : |d.δ| ≤ |d.δ| * (N : ℝ) ^ γ := le_mul_of_one_le_right (abs_nonneg _) hNγ_ge1
    have h3 : -|d.δ| ≤ d.δ := neg_abs_le d.δ
    linarith
  have hstrip_zero : ∀ s : ℂ, T₀ ≤ s.im → d.h N a s = 0 → |s.re| < r := by
    intro s hs_im hz
    have h1 := (ha_strip hN s hs_im).2.2 hz
    have hσ_lt : σ₀_a * (N : ℝ) ^ γ ≤ σ_a * (N : ℝ) ^ γ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_trans (le_max_left _ _) (by linarith)
    exact lt_of_lt_of_le h1 hσ_lt
  have hT_T₀ : T₀ ≤ T - 1 / 2 := by
    have h1 : T₀ ≤ T_base := (le_max_left _ _).trans (le_max_right _ _)
    linarith [show 0 < 16 * r by positivity]
  obtain ⟨T₁_in, T₂_in, T₁_out, T₂_out,
      hT_T₁in, hT₁₂_in, hT₂_in_TU, hT₁in_d, hT₂in_d,
      hT₁out_lo, hT₁out_T, hTU_T₂out, hT₂out_hi,
      hfr_in, hfr_out, hle_in, hle_out⟩ :=
    d.aValueCount_sandwich a hr_pos hT₀ hT_T₀ hU_pos hstrip_zero
  let M_main : ℝ := (d.A / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T) +
    ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * U
  have hsum_bd : C_rect * (N : ℝ) ^ γ * Real.log (T + U) +
      C_pert * (N : ℝ) ^ γ * Real.log (T + U) ≤ C_a * (N : ℝ) ^ γ * Real.log (T + U) := by
    have hpos_nr : 0 ≤ (N : ℝ) ^ γ * Real.log (T + U) := by positivity
    have hca : C_rect + C_pert ≤ C_a := by dsimp [C_a]; linarith
    calc C_rect * (N : ℝ) ^ γ * Real.log (T + U) +
          C_pert * (N : ℝ) ^ γ * Real.log (T + U)
        = (C_rect + C_pert) * ((N : ℝ) ^ γ * Real.log (T + U)) := by ring
      _ ≤ C_a * ((N : ℝ) ^ γ * Real.log (T + U)) := mul_le_mul_of_nonneg_right hca hpos_nr
      _ = C_a * (N : ℝ) ^ γ * Real.log (T + U) := by ring
  have hbd_rect : ∀ {T₁ T₂ : ℝ}, T_base ≤ T₁ → 16 * r ≤ T₁ → T₁ ≤ T₂ → T₂ ≤ T + U + 1 / 4 →
      |T₁ - T| ≤ 1 / 4 → |T₂ - (T + U)| ≤ 1 / 4 →
      (∀ s ∈ frontier (Rectangle (((-r : ℝ) : ℂ) + (T₁ : ℂ) * I) ((r : ℂ) + (T₂ : ℂ) * I)),
        d.h N a s ≠ 0) →
      |(TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
          (Rectangle (((-r : ℝ) : ℂ) + (T₁ : ℂ) * I) ((r : ℂ) + (T₂ : ℂ) * I)) : ℝ) -
        M_main| ≤ C_a * (N : ℝ) ^ γ * Real.log (T + U) := by
    intro T₁ T₂ hT₁_b hT₁_16 hT₁₂ hT₂_hi hT₁_d hT₂_d hfr
    have hrect := d.rect_zeroCount_asymp_of_bounds a hγ hσ_a hC_h hC_G hT_h ht₀_G hT₀ hT₀'
      hhor hG_asymp hN hright_bd hshift_bd hT_ge2 hU_pos.le hT₁_b hT₁_16 hT₁₂ hT₂_hi hfr
    have hpert := d.mainTerm_perturb_le a hT_ge2 hU_pos.le
      (hT_base_ge2.trans hT₁_b) (hT_base_ge2.trans (hT₁_b.trans hT₁₂)) hT₁_d hT₂_d
    have hpert_N : C_pert * Real.log (T + U) ≤ C_pert * (N : ℝ) ^ γ * Real.log (T + U) := by
      calc C_pert * Real.log (T + U) = C_pert * 1 * Real.log (T + U) := by ring
        _ ≤ C_pert * (N : ℝ) ^ γ * Real.log (T + U) := by gcongr
    have h1 := (abs_add_le _ _).trans (add_le_add hrect (hpert.trans hpert_N))
    have heq :
        (TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
          (Rectangle (((-r : ℝ) : ℂ) + (T₁ : ℂ) * I) ((r : ℂ) + (T₂ : ℂ) * I)) : ℝ) -
        M_main =
        ((TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
          (Rectangle (((-r : ℝ) : ℂ) + (T₁ : ℂ) * I) ((r : ℂ) + (T₂ : ℂ) * I)) : ℝ) -
          ((d.A / Real.pi) * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
            ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * (T₂ - T₁))) +
        (((d.A / Real.pi) * (T₂ * Real.log T₂ - T₁ * Real.log T₁) +
            ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * (T₂ - T₁)) -
          M_main) := by ring
    rw [heq]
    exact h1.trans hsum_bd
  have hbd_in := hbd_rect (by linarith [show 0 < 16 * r by positivity]) (by linarith)
    hT₁₂_in.le (by linarith) hT₁in_d hT₂in_d hfr_in
  have hbd_out := hbd_rect (by linarith [show 0 < 16 * r by positivity]) (by linarith)
    (by linarith) hT₂out_hi (by rw [abs_of_nonpos (by linarith)]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith) hfr_out
  have hle_in_real : (TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
      (Rectangle (((-r : ℝ) : ℂ) + (T₁_in : ℂ) * I) ((r : ℂ) + (T₂_in : ℂ) * I)) : ℝ) ≤
      (d.aValueCount N a T U : ℝ) := by exact_mod_cast hle_in
  have hle_out_real : (d.aValueCount N a T U : ℝ) ≤ (TauCeti.zeroCount (d.h N a) {s : ℂ | 0 < s.im}
      (Rectangle (((-r : ℝ) : ℂ) + (T₁_out : ℂ) * I) ((r : ℂ) + (T₂_out : ℂ) * I)) : ℝ) := by
    exact_mod_cast hle_out
  rw [abs_le] at hbd_in hbd_out ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 1.3:** For any general Dirichlet series `d` and any
$a \in \mathbb{C}$, there exist constants $T_a, \gamma, C_a > 0$ such that for all $N \ge 2$,
$T \ge T_a N^\gamma$, and $U \ge 0$,
$$N_a(T, U) = \frac{A}{\pi}\bigl((T + U)\log(T + U) - T\log T\bigr) +
  \frac{B - \log\lambda + \Psi}{\pi} U + O_a\bigl(N^\gamma \log(T + U)\bigr).$$ -/
theorem aValueCount_asymptotic (d : GeneralDirichletSeries) (a : ℂ) :
    ∃ T_a γ C_a : ℝ, 0 < T_a ∧ 0 < γ ∧ 0 < C_a ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {T U : ℝ},
        T_a * (N : ℝ) ^ γ ≤ T → 0 ≤ U →
          |(d.aValueCount N a T U : ℝ) -
            ((d.A / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T) +
              ((d.B - Real.log d.lamFactor + d.psiShift a) / Real.pi) * U)| ≤
            C_a * (N : ℝ) ^ γ * Real.log (T + U) := by
  obtain ⟨C_F, μ, ν, hC, hμ, hν, hF⟩ := d.exists_norm_F_rpow_bound
  set γ : ℝ := (μ + 1) / (2 * d.A)
  have hγ : 0 < γ := div_pos (by positivity) (by positivity [d.A_pos])
  have hμγ : μ < 2 * d.A * γ := by
    dsimp [γ]
    rw [mul_div_cancel₀ _ (by positivity [d.A_pos])]
    linarith
  obtain ⟨T_a, C_a, hT_a, hC_a, hbd⟩ := d.exists_count_asymp_of_F_bound hC hμ hν hF hγ hμγ a
  exact ⟨T_a, γ, C_a, hT_a, hγ, hC_a, hbd⟩

end GeneralDirichletSeries

/-- **Remarks 1.4 and 1.8 for Theorem 1.3:** For `riemannZetaSeries` ($\tilde{Z}_N(s)$, where
$A = 1/2$, $B = \frac{1}{2}\log\frac{1}{2} - \frac{1}{2}$, $\lambda = \sqrt{\pi}$, $\mu = 1$),
the $a$-value counting asymptotic holds for every exponent $\gamma > 1$. -/
theorem riemannZetaSeries_count_asymptotic_of_one_lt_gamma {γ : ℝ} (hγ : 1 < γ) (a : ℂ) :
    ∃ T_a C_a : ℝ, 0 < T_a ∧ 0 < C_a ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {T U : ℝ},
        T_a * (N : ℝ) ^ γ ≤ T → 0 ≤ U →
          |(riemannZetaSeries.aValueCount N a T U : ℝ) -
            ((1 / (2 * Real.pi)) * ((T + U) * Real.log (T + U) - T * Real.log T) +
              (U / (2 * Real.pi)) * Real.log (1 / (2 * Real.pi)) +
              ((2 * riemannZetaSeries.psiShift a - 1) / (2 * Real.pi)) * U)| ≤
            C_a * (N : ℝ) ^ γ * Real.log (T + U) := by
  obtain ⟨T_a, C_a, hT_a, hC_a, hbd⟩ := riemannZetaSeries.exists_count_asymp_of_F_bound
    (C_F := 1) (μ := 1) (ν := 2) zero_lt_one zero_lt_one zero_lt_two
    (fun N hN s ↦ by
      obtain ⟨h1, h2⟩ := riemannZetaSeries_norm_F_le hN s
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      refine ⟨?_, ?_⟩
      · simpa [one_mul] using h1.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
      · simpa [riemannZetaSeries_δ, one_mul] using h2)
    (zero_lt_one.trans hγ) (by simp [riemannZetaSeries_A, hγ]) a
  refine ⟨T_a, C_a, hT_a, hC_a, fun {N} hN {T U} hT hU ↦ ?_⟩
  have hmain := hbd hN hT hU
  have hlog_eq : Real.log (1 / (2 * Real.pi)) = -(Real.log 2 + Real.log Real.pi) := by
    rw [one_div, Real.log_inv, Real.log_mul two_ne_zero Real.pi_pos.ne']
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog_sqrt : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 :=
    Real.log_sqrt Real.pi_pos.le
  rw [riemannZetaSeries_A, riemannZetaSeries_B, riemannZetaSeries_lamFactor, hlog_half,
    hlog_sqrt] at hmain
  have heq :
      ((1 / 2 : ℝ) / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T) +
        ((1 / 2 * -Real.log 2 - 1 / 2 - Real.log Real.pi / 2 +
          riemannZetaSeries.psiShift a) / Real.pi) * U =
      (1 / (2 * Real.pi)) * ((T + U) * Real.log (T + U) - T * Real.log T) +
        (U / (2 * Real.pi)) * Real.log (1 / (2 * Real.pi)) +
        ((2 * riemannZetaSeries.psiShift a - 1) / (2 * Real.pi)) * U := by
    rw [hlog_eq]
    field_simp [Real.pi_ne_zero]
    ring
  rwa [heq] at hmain

end Papers.arxiv_2411_08364
