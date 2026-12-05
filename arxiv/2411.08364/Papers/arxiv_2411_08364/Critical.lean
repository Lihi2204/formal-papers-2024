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

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2411_08364.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2411_08364.DirichletEstimates
import Papers.arxiv_2411_08364.GammaArgument
import Papers.arxiv_2411_08364.GammaRatio
import TauCeti.Analysis.Meromorphic.Counting.Basic
import TauCeti.Analysis.Meromorphic.Counting.Jensen
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Critical-Line Simplicity and Upper Bound for Non-Zero $a$-Values

This module establishes the critical-line simplicity and $O(U \log N)$ upper bound of Roy and You
(`arXiv:2411.08364`, Theorem 1.6 `\label{Critical}` and Remark 1.9, proved in Section 7) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08364.GeneralDirichletSeries.critical_aValue_simple`: for real
  coefficients $a_n$, all non-zero $a$-values of $\zeta_N(s)$ on the critical line with
  $t \ge T_0$ are simple.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_critical_aValue_bound_of_sum_log_bound`:
  parametric critical-line $O(U \log N)$ upper bound with constant independent of $a$, given a
  polynomial bound $\sum_{n=1}^N |a_n| \lambda_n^{-\delta/2} \log \lambda_n \le C_s N^\nu$.
* `GeneralDirichletSeries.critical_aValue_upper_bound`: Theorem 1.6, combining critical-line
  simplicity and $N_{a,0}(T, U) = O(U \log N)$
  with constants independent of $a$.
* `Papers.arxiv_2411_08364.riemannZetaSeries_critical_of_one_half_lt_nu`: Remark 1.9
  specialization of the critical-line upper bound to `riemannZetaSeries` for any $\nu > 1/2$.

## Source correspondence

`main.tex` (`arXiv:2411.08364`):
* Section 1, Theorem 1.6 (`\label{Critical}`, `main.tex:273-279`) and Section 7
  (`main.tex:863-943`): `GeneralDirichletSeries.critical_aValue_simple`,
  `GeneralDirichletSeries.exists_critical_aValue_bound_of_sum_log_bound`,
  `GeneralDirichletSeries.critical_aValue_upper_bound`
* Section 1, Remark 1.9 (`main.tex:309-314`): `riemannZetaSeries_critical_of_one_half_lt_nu`

## Formalization Notes

Theorem 1.6 implicitly requires $N \ge 2$ and $T \ge T_0$ for the critical-line count bound
$N_{a,0}(T, U) = O(U \log N)$, and the Section 7 lower bound $|g(ic)| \ge b_2 / 10$ uses $|b_2|$
so that negative real coefficients $a_2$ are handled uniformly.
-/

public section

namespace Papers.arxiv_2411_08364

open Complex Filter Metric Set Topology

namespace GeneralDirichletSeries

/-! ### 1. Non-Vanishing on the Upper Half-Plane and Zero Finiteness -/

private lemma mul_rpow_neg_lt_of_le_crit {C b ε x : ℝ} (hC : 0 < C) (hb : 1 < b) (hε : 0 < ε)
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

private theorem exists_h_ne_zero_upperHalfPlane (d : GeneralDirichletSeries)
    {N : ℕ} (hN : 2 ≤ N) (a : ℂ) :
    ∃ s₀ : ℂ, 0 < s₀.im ∧ d.h N a s₀ ≠ 0 := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨C_F, μ, ν, hC_F, _, _, hF⟩ := d.exists_norm_F_rpow_bound
  obtain ⟨t₀, ht₀, hdecay⟩ := d.exists_t0_for_G_decay
  let γ : ℝ := max 1 ((|μ| + 1) / (2 * d.A))
  have hγ : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hμγ : μ < 2 * d.A * γ := by
    have h1 : (|μ| + 1) / (2 * d.A) ≤ γ := le_max_right _ _
    rw [div_le_iff₀ (by positivity [d.A_pos])] at h1
    linarith [le_abs_self μ]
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
    let σ : ℝ := max σ_F' (σ_G * (N : ℝ) ^ γ)
    let s₀ : ℂ := (σ : ℂ) + (t₀ : ℂ) * I
    refine ⟨s₀, by simp [s₀, ht₀], ?_⟩
    have hs_re : σ_F' ≤ s₀.re := by simp [s₀, σ]
    have hs_pos : 0 < s₀.re := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs_re)
    have hs_σF : σ_F ≤ s₀.re :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs_re
    have hs_σG : σ_G * (N : ℝ) ^ γ ≤ s₀.re := by simp [s₀, σ]
    have hs_im : t₀ ≤ |s₀.im| := by simp [s₀, abs_of_pos ht₀]
    have hterm1 : ‖(d.F N s₀ - d.a 1) * (d.lam 2 : ℂ) ^ s₀ - d.a 2‖ < δ₂ / 4 := by
      have h1 := hF₂ N hN s₀ hs_σF
      have h2 := mul_rpow_neg_lt_of_le_crit hC₂ hratio (by positivity)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hs_re)
      exact h1.trans_lt h2
    have hterm2 : ‖d.G s₀ * d.F N ((d.δ : ℂ) - s₀) * (d.lam 2 : ℂ) ^ s₀‖ < δ₂ / 4 := by
      have hG_bd := hG N hN1 s₀ hs_σG hs_im
      have hF_bd := (hF N hN1 s₀).2
      rw [abs_of_pos hs_pos] at hF_bd
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlam2_pos s₀]
      calc ‖d.G s₀‖ * ‖d.F N ((d.δ : ℂ) - s₀)‖ * (d.lam 2) ^ s₀.re
          ≤ ‖d.G s₀‖ * (C_F * (N : ℝ) ^ (μ * s₀.re + ν)) * (d.lam 2) ^ s₀.re := by gcongr
        _ = C_F * (‖d.G s₀‖ * (N : ℝ) ^ (μ * s₀.re + ν) * (d.lam 2) ^ s₀.re) := by ring
        _ < C_F * (δ₂ / (4 * C_F)) := mul_lt_mul_of_pos_left hG_bd hC_F
        _ = δ₂ / 4 := by field_simp [hC_F.ne']
    have heq : d.h N a s₀ * (d.lam 2 : ℂ) ^ s₀ - d.a 2 =
        ((d.F N s₀ - d.a 1) * (d.lam 2 : ℂ) ^ s₀ - d.a 2) +
          d.G s₀ * d.F N ((d.δ : ℂ) - s₀) * (d.lam 2 : ℂ) ^ s₀ := by
      rw [d.h_def, d.zetaApprox_def, ha]
      ring
    have hdiff_lt : ‖d.h N a s₀ * (d.lam 2 : ℂ) ^ s₀ - d.a 2‖ < δ₂ / 2 := by
      rw [heq]
      calc ‖((d.F N s₀ - d.a 1) * (d.lam 2 : ℂ) ^ s₀ - d.a 2) +
            d.G s₀ * d.F N ((d.δ : ℂ) - s₀) * (d.lam 2 : ℂ) ^ s₀‖
          ≤ ‖(d.F N s₀ - d.a 1) * (d.lam 2 : ℂ) ^ s₀ - d.a 2‖ +
            ‖d.G s₀ * d.F N ((d.δ : ℂ) - s₀) * (d.lam 2 : ℂ) ^ s₀‖ := norm_add_le _ _
        _ < δ₂ / 4 + δ₂ / 4 := add_lt_add hterm1 hterm2
        _ = δ₂ / 2 := by ring
    intro h0
    rw [h0, zero_mul, zero_sub, norm_neg] at hdiff_lt
    linarith
  · set δ₁ : ℝ := ‖d.a 1 - a‖
    have hδ₁ : 0 < δ₁ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha))
    obtain ⟨σ_F, C₁, hC₁, hF₁⟩ := d.exists_norm_F_sub_a_one_le
    let σ_F' : ℝ := max 1 (max σ_F ((Real.log (C₁ / (δ₁ / 4)) + 1) / Real.log (d.lam 2)))
    obtain ⟨σ_G, hσ_G, hG⟩ := hdecay (δ₁ / (4 * C_F)) μ ν 1 γ
      (by positivity) zero_lt_one hγ hμγ
    let σ : ℝ := max σ_F' (σ_G * (N : ℝ) ^ γ)
    let s₀ : ℂ := (σ : ℂ) + (t₀ : ℂ) * I
    refine ⟨s₀, by simp [s₀, ht₀], ?_⟩
    have hs_re : σ_F' ≤ s₀.re := by simp [s₀, σ]
    have hs_pos : 0 < s₀.re := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs_re)
    have hs_σF : σ_F ≤ s₀.re :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs_re
    have hs_σG : σ_G * (N : ℝ) ^ γ ≤ s₀.re := by simp [s₀, σ]
    have hs_im : t₀ ≤ |s₀.im| := by simp [s₀, abs_of_pos ht₀]
    have hterm1 : ‖d.F N s₀ - d.a 1‖ < δ₁ / 4 := by
      have h1 := hF₁ N hN1 s₀ hs_σF
      have h2 := mul_rpow_neg_lt_of_le_crit hC₁ d.one_lt_lam_two (by positivity)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hs_re)
      exact h1.trans_lt h2
    have hterm2 : ‖d.G s₀ * d.F N ((d.δ : ℂ) - s₀)‖ < δ₁ / 4 := by
      have hG_bd := hG N hN1 s₀ hs_σG hs_im
      rw [Real.one_rpow, mul_one] at hG_bd
      have hF_bd := (hF N hN1 s₀).2
      rw [abs_of_pos hs_pos] at hF_bd
      rw [norm_mul]
      calc ‖d.G s₀‖ * ‖d.F N ((d.δ : ℂ) - s₀)‖
          ≤ ‖d.G s₀‖ * (C_F * (N : ℝ) ^ (μ * s₀.re + ν)) := by gcongr
        _ = C_F * (‖d.G s₀‖ * (N : ℝ) ^ (μ * s₀.re + ν)) := by ring
        _ < C_F * (δ₁ / (4 * C_F)) := mul_lt_mul_of_pos_left hG_bd hC_F
        _ = δ₁ / 4 := by field_simp [hC_F.ne']
    have heq : d.h N a s₀ - (d.a 1 - a) = (d.F N s₀ - d.a 1) + d.G s₀ * d.F N ((d.δ : ℂ) - s₀) := by
      rw [d.h_def, d.zetaApprox_def]
      ring
    have hdiff_lt : ‖d.h N a s₀ - (d.a 1 - a)‖ < δ₁ / 2 := by
      rw [heq]
      calc ‖(d.F N s₀ - d.a 1) + d.G s₀ * d.F N ((d.δ : ℂ) - s₀)‖
          ≤ ‖d.F N s₀ - d.a 1‖ + ‖d.G s₀ * d.F N ((d.δ : ℂ) - s₀)‖ := norm_add_le _ _
        _ < δ₁ / 4 + δ₁ / 4 := add_lt_add hterm1 hterm2
        _ = δ₁ / 2 := by ring
    intro h0
    rw [h0, zero_sub, norm_neg] at hdiff_lt
    linarith

private theorem finite_zeros_h_critical_segment (d : GeneralDirichletSeries)
    {N : ℕ} (hN : 2 ≤ N) (a : ℂ) {T U : ℝ} (hT : 0 < T) :
    {t : ℝ | T < t ∧ t < T + U ∧ d.h N a ((d.δ / 2 : ℝ) + (t : ℂ) * I) = 0}.Finite := by
  obtain ⟨s₀, hs₀, hne0⟩ := d.exists_h_ne_zero_upperHalfPlane hN a
  let γ : ℝ → ℂ := fun t ↦ ((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hγ_cont : Continuous γ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hγ_inj : Function.Injective γ := fun t₁ t₂ hEq ↦ by
    have := congrArg Complex.im hEq
    simpa [γ] using this
  let K : Set ℂ := γ '' Set.Icc T (T + U)
  have hK : IsCompact K := isCompact_Icc.image hγ_cont
  have hKU : K ⊆ {s : ℂ | 0 < s.im} := by
    rintro z ⟨t, ht, rfl⟩
    change 0 < (γ t).im
    rw [show (γ t).im = t by simp [γ]]
    exact hT.trans_le ht.1
  have hfin_K := d.finite_zeros_h_of_isCompact hs₀ hne0 hK hKU
  have hsub : {t : ℝ | T < t ∧ t < T + U ∧ d.h N a (γ t) = 0} ⊆
      γ ⁻¹' {z ∈ K | d.h N a z = 0} := fun t ht ↦
    ⟨⟨t, ⟨ht.1.le, ht.2.1.le⟩, rfl⟩, ht.2.2⟩
  exact (hfin_K.preimage hγ_inj.injOn).subset hsub

/-! ### 2. Simplicity on the Critical Line (`critical_aValue_simple`) -/

private theorem im_zetaApprox_mul_exp_neg_half_argLiftG_eq_zero (d : GeneralDirichletSeries)
    (hreal : d.IsRealCoeff) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    (d.zetaApprox N ((d.δ / 2 : ℝ) + (t : ℂ) * I) *
      Complex.exp (((-(d.argLiftG (d.δ / 2) t / 2) : ℝ) : ℂ) * I)).im = 0 := by
  set s : ℂ := ((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I
  set ϑ : ℝ := d.argLiftG (d.δ / 2) t
  have hbar : (d.δ : ℂ) - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp only [s, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, Complex.conj_re]; ring
    · simp only [s, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, zero_sub, Complex.conj_im]
  have hG : d.G s = Complex.exp ((ϑ : ℂ) * I) := d.G_critical_line_eq_exp_argLiftG ht
  have hF : d.F N ((d.δ : ℂ) - s) = starRingEnd ℂ (d.F N s) := by
    rw [hbar, d.F_conj_of_isRealCoeff hreal N s]
  set E : ℂ := Complex.exp (((-(ϑ / 2) : ℝ) : ℂ) * I)
  have hE_conj : starRingEnd ℂ E = Complex.exp (((ϑ / 2 : ℝ) : ℂ) * I) := by
    simp only [E, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have hGE : d.G s * E = starRingEnd ℂ E := by
    rw [hG, hE_conj]
    dsimp only [E]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  set z : ℂ := d.F N s * E
  have hprod : d.zetaApprox N s * E = z + starRingEnd ℂ z := by
    calc d.zetaApprox N s * E
        = d.F N s * E + starRingEnd ℂ (d.F N s) * (d.G s * E) := by
            rw [d.zetaApprox_def, add_mul, hF]; ring
      _ = z + starRingEnd ℂ z := by rw [hGE]; simp [z, map_mul]
  rw [hprod, Complex.add_im, Complex.conj_im, add_neg_cancel]

/-- For real coefficients $a_n$, every non-zero $a$-value of $\zeta_N(s)$ on the critical line
$\mathrm{Re}(s) = \delta / 2$ with $\mathrm{Im}(s) \ge T_0$ is simple (Theorem 1.6, part 1). -/
theorem critical_aValue_simple (d : GeneralDirichletSeries) (hreal : d.IsRealCoeff) :
    ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {a : ℂ}, a ≠ 0 → ∀ {t : ℝ}, T₀ ≤ t →
        d.zetaApprox N ((d.δ / 2 : ℝ) + (t : ℂ) * I) = a →
        analyticOrderNatAt (d.h N a) ((d.δ / 2 : ℝ) + (t : ℂ) * I) = 1 := by
  obtain ⟨T₀, hT₀, hderiv_neg⟩ := d.exists_deriv_argLiftG_lt_zero (d.δ / 2)
  refine ⟨T₀, hT₀, fun {N} _ {a} ha {t} ht hzeta ↦ ?_⟩
  have htp : 0 < t := lt_of_lt_of_le hT₀ ht
  set s : ℂ := ((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I
  let ϑ : ℝ → ℝ := d.argLiftG (d.δ / 2)
  let γ : ℝ → ℂ := fun u ↦ ((d.δ / 2 : ℝ) : ℂ) + (u : ℂ) * I
  let W : ℝ → ℂ := fun u ↦ d.zetaApprox N (γ u) *
    Complex.exp (((-(ϑ u / 2) : ℝ) : ℂ) * I)
  have hW_im_zero : (fun u : ℝ ↦ (W u).im) =ᶠ[𝓝 t] 0 := by
    filter_upwards [Ioi_mem_nhds htp] with u hu
    exact d.im_zetaApprox_mul_exp_neg_half_argLiftG_eq_zero hreal N hu
  have hderiv_zero : HasDerivAt (fun u : ℝ ↦ (W u).im) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hW_im_zero
  have hγ_deriv : HasDerivAt γ I t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := (hasDerivAt_id (t : ℂ)).comp_ofReal
    simpa only [γ, one_mul] using (h1.mul_const I).const_add ((d.δ / 2 : ℝ) : ℂ)
  have hζ_ana : AnalyticAt ℂ (d.zetaApprox N) s :=
    d.analyticAt_zetaApprox_of_im_ne_zero N (by simp [s, htp.ne'])
  have hζ_deriv : HasDerivAt (fun u : ℝ ↦ d.zetaApprox N (γ u))
      (I * deriv (d.zetaApprox N) s) t :=
    (hζ_ana.differentiableAt.hasDerivAt).scomp t hγ_deriv
  have hϑ_deriv : HasDerivAt ϑ (deriv ϑ t) t :=
    (d.differentiableAt_argLiftG (d.δ / 2) htp).hasDerivAt
  have harg_deriv : HasDerivAt (fun u : ℝ ↦ (((-(ϑ u / 2) : ℝ) : ℂ) * I))
      (((-(deriv ϑ t / 2) : ℝ) : ℂ) * I) t := by
    have hreal_d : HasDerivAt (fun u : ℝ ↦ -(ϑ u / 2)) (-(deriv ϑ t / 2)) t :=
      (hϑ_deriv.div_const 2).neg
    have hc_d : HasDerivAt (fun u : ℝ ↦ ((-(ϑ u / 2) : ℝ) : ℂ))
        (((-(deriv ϑ t / 2) : ℝ) : ℂ)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hreal_d
    exact hc_d.mul_const I
  have hE_deriv : HasDerivAt (fun u : ℝ ↦ Complex.exp (((-(ϑ u / 2) : ℝ) : ℂ) * I))
      (Complex.exp (((-(ϑ t / 2) : ℝ) : ℂ) * I) * (((-(deriv ϑ t / 2) : ℝ) : ℂ) * I)) t :=
    harg_deriv.cexp
  set E : ℂ := Complex.exp (((-(ϑ t / 2) : ℝ) : ℂ) * I)
  have hW_deriv : HasDerivAt W
      ((I * deriv (d.zetaApprox N) s) * E +
        d.zetaApprox N s * (E * (((-(deriv ϑ t / 2) : ℝ) : ℂ) * I))) t :=
    hζ_deriv.mul hE_deriv
  have hW_im_deriv : HasDerivAt (fun u : ℝ ↦ (W u).im)
      (((I * deriv (d.zetaApprox N) s) * E +
        d.zetaApprox N s * (E * (((-(deriv ϑ t / 2) : ℝ) : ℂ) * I))).im) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hW_deriv
  have him_eq : ((I * deriv (d.zetaApprox N) s) * E +
      d.zetaApprox N s * (E * (((-(deriv ϑ t / 2) : ℝ) : ℂ) * I))).im = 0 :=
    hW_im_deriv.unique hderiv_zero
  have hWt_im : (W t).im = 0 := d.im_zetaApprox_mul_exp_neg_half_argLiftG_eq_zero hreal N htp
  have hWt_eq : d.zetaApprox N s * E = ((W t).re : ℂ) := by
    have h1 : W t = ((W t).re : ℂ) := Complex.ext rfl (by simp [hWt_im])
    simpa [W, γ, s, E] using h1
  have hWt_re_ne : (W t).re ≠ 0 := by
    have hnorm : ‖W t‖ = ‖a‖ := by
      have hE_norm : ‖E‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      calc ‖W t‖ = ‖d.zetaApprox N s‖ * ‖E‖ := norm_mul _ _
        _ = ‖a‖ * 1 := by rw [hzeta, hE_norm]
        _ = ‖a‖ := mul_one _
    have hre_abs : |(W t).re| = ‖W t‖ := by
      have hsq : (W t).re ^ 2 = ‖W t‖ ^ 2 := by
        calc (W t).re ^ 2 = (W t).re ^ 2 + (W t).im ^ 2 := by simp [hWt_im]
          _ = Complex.normSq (W t) := by rw [Complex.normSq_apply]; ring
          _ = ‖W t‖ ^ 2 := Complex.normSq_eq_norm_sq (W t)
      calc |(W t).re| = Real.sqrt ((W t).re ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ = Real.sqrt (‖W t‖ ^ 2) := by rw [hsq]
        _ = ‖W t‖ := Real.sqrt_sq (norm_nonneg _)
    intro h0
    rw [h0, abs_zero] at hre_abs
    exact ha (norm_eq_zero.mp (hnorm.symm.trans hre_abs.symm))
  have him_second : (d.zetaApprox N s * (E * (((-(deriv ϑ t / 2) : ℝ) : ℂ) * I))).im =
      -((W t).re * (deriv ϑ t / 2)) := by
    rw [← mul_assoc, hWt_eq]
    simp
  have him_first : ((I * deriv (d.zetaApprox N) s) * E).im = (W t).re * (deriv ϑ t / 2) := by
    rw [Complex.add_im, him_second] at him_eq
    linarith
  have hϑ_neg : deriv ϑ t < 0 := hderiv_neg t ht
  have hfirst_ne : ((I * deriv (d.zetaApprox N) s) * E).im ≠ 0 := by
    rw [him_first]
    exact mul_ne_zero hWt_re_ne (div_ne_zero hϑ_neg.ne two_ne_zero)
  have hderiv_ζ_ne : deriv (d.zetaApprox N) s ≠ 0 := by
    intro h0
    apply hfirst_ne
    simp [h0]
  have hh_ana : AnalyticAt ℂ (d.h N a) s :=
    d.analyticOnNhd_h_upperHalfPlane N a s (by simp [s, htp])
  have hh_zero : d.h N a s = 0 := by rw [d.h_def, hzeta, sub_self]
  have hh_deriv_ne : deriv (d.h N a) s ≠ 0 := by
    have hfun : d.h N a = fun w ↦ d.zetaApprox N w - a := by ext w; exact d.h_def N a w
    rw [hfun, deriv_sub_const]
    exact hderiv_ζ_ne
  have hord : analyticOrderAt (d.h N a) s = 1 :=
    hh_ana.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hh_zero hh_deriv_ne
  change (analyticOrderAt (d.h N a) s).toNat = 1
  rw [hord]
  rfl

/-! ### 3. Critical-Line Projection Identity and Auxiliary Entire Functions -/

private theorem two_mul_projAlpha_F_critical_eq_norm (d : GeneralDirichletSeries)
    (hreal : d.IsRealCoeff) {N : ℕ} {a : ℂ} (ha : a ≠ 0) {t : ℝ} (ht : 0 < t)
    (hzeta : d.zetaApprox N ((d.δ / 2 : ℝ) + (t : ℂ) * I) = a) :
    2 * projAlpha a.arg (d.F N ((d.δ / 2 : ℝ) + (t : ℂ) * I)) = ‖a‖ := by
  set s : ℂ := ((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I
  set z : ℂ := d.F N s
  set w : ℂ := d.G s * d.F N ((d.δ : ℂ) - s)
  set α : ℝ := a.arg
  have hsum : z + w = a := by simpa [z, w, d.zetaApprox_def] using hzeta
  have hbar : (d.δ : ℂ) - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp only [s, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, Complex.conj_re]; ring
    · simp only [s, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, zero_sub, Complex.conj_im]
  have hnorm_eq : ‖w‖ = ‖z‖ := by
    have hF : d.F N ((d.δ : ℂ) - s) = starRingEnd ℂ z := by
      rw [hbar, d.F_conj_of_isRealCoeff hreal N s]
    rw [show w = d.G s * d.F N ((d.δ : ℂ) - s) from rfl, hF, norm_mul,
      d.norm_G_critical_line ht.ne', one_mul, Complex.norm_conj]
  have ha_polar : (‖a‖ : ℂ) * Complex.exp ((α : ℂ) * I) = a := Complex.norm_mul_exp_arg_mul_I a
  have ha_mul : a * Complex.exp (-(α : ℂ) * I) = (‖a‖ : ℂ) := by
    calc a * Complex.exp (-(α : ℂ) * I)
        = (‖a‖ : ℂ) * Complex.exp ((α : ℂ) * I) * Complex.exp (-(α : ℂ) * I) :=
            congrArg (· * Complex.exp (-(α : ℂ) * I)) ha_polar.symm
      _ = (‖a‖ : ℂ) * (Complex.exp ((α : ℂ) * I) * Complex.exp (-(α : ℂ) * I)) := by ring
      _ = (‖a‖ : ℂ) := by
            rw [← Complex.exp_add, show (α : ℂ) * I + -(α : ℂ) * I = 0 by ring,
              Complex.exp_zero, mul_one]
  have hpa1 : projAlpha α a = ‖a‖ := by
    rw [projAlpha_apply, ha_mul, Complex.ofReal_re]
  have hpa2 : projAlpha (α + Real.pi / 2) a = 0 := by
    have hsqa := projAlpha_sq_add_sq α a
    rw [hpa1] at hsqa
    nlinarith [sq_nonneg (projAlpha (α + Real.pi / 2) a)]
  have hsum1 : projAlpha α z + projAlpha α w = ‖a‖ := by
    rw [← map_add, hsum, hpa1]
  have hsum2 : projAlpha (α + Real.pi / 2) z + projAlpha (α + Real.pi / 2) w = 0 := by
    rw [← map_add, hsum, hpa2]
  have hsq1 := projAlpha_sq_add_sq α z
  have hsq2 := projAlpha_sq_add_sq α w
  have hsq_eq : (projAlpha α z) ^ 2 = (projAlpha α w) ^ 2 := by
    have h1 : (projAlpha (α + Real.pi / 2) w) ^ 2 = (projAlpha (α + Real.pi / 2) z) ^ 2 := by
      rw [show projAlpha (α + Real.pi / 2) w = -projAlpha (α + Real.pi / 2) z by linarith]
      ring
    linarith [show ‖z‖ ^ 2 = ‖w‖ ^ 2 by rw [hnorm_eq]]
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  nlinarith

private noncomputable def hExt (d : GeneralDirichletSeries) (N : ℕ) (α : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 N,
    (d.a n * (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) - s) * Complex.exp (-(α : ℂ) * I) +
     d.a n * (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) + s) * Complex.exp ((α : ℂ) * I))

private noncomputable def gExt (d : GeneralDirichletSeries) (N : ℕ) (α : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 N,
    (-(Real.log (d.lam n) : ℂ) * I * d.a n * (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) - s) *
        Complex.exp (-(α : ℂ) * I) +
     (Real.log (d.lam n) : ℂ) * I * d.a n * (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) + s) *
        Complex.exp ((α : ℂ) * I))

private theorem analyticOnNhd_gExt (d : GeneralDirichletSeries) (N : ℕ) (α : ℝ) :
    AnalyticOnNhd ℂ (d.gExt N α) Set.univ := by
  have hdiff : Differentiable ℂ (d.gExt N α) := fun z ↦ by
    have hfun : d.gExt N α = fun s ↦ ∑ n ∈ Finset.Icc 2 N,
        (-(Real.log (d.lam n) : ℂ) * I * d.a n * (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) - s) *
            Complex.exp (-(α : ℂ) * I) +
         (Real.log (d.lam n) : ℂ) * I * d.a n * (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) + s) *
            Complex.exp ((α : ℂ) * I)) := rfl
    rw [hfun]
    refine DifferentiableAt.fun_sum fun n hn ↦ ?_
    have hpos : 0 < d.lam n := d.lam_pos (by have := (Finset.mem_Icc.mp hn).1; omega)
    have hlam_ne : (d.lam n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hd1 : DifferentiableAt ℂ (fun s : ℂ ↦ (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) - s)) z :=
      DifferentiableAt.const_cpow ((differentiableAt_const _).sub differentiableAt_id)
        (Or.inl hlam_ne)
    have hd2 : DifferentiableAt ℂ (fun s : ℂ ↦ (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) + s)) z :=
      DifferentiableAt.const_cpow ((differentiableAt_const _).add differentiableAt_id)
        (Or.inl hlam_ne)
    exact ((hd1.const_mul _).mul_const _).add ((hd2.const_mul _).mul_const _)
  exact fun s _ ↦ hdiff.analyticAt s

private theorem hExt_pure_im (d : GeneralDirichletSeries) (hreal : d.IsRealCoeff)
    {N : ℕ} (hN : 1 ≤ N) (α t : ℝ) :
    d.hExt N α ((t : ℂ) * I) =
      ((2 * projAlpha α (d.F N ((d.δ / 2 : ℝ) + (t : ℂ) * I) - d.a 1) : ℝ) : ℂ) := by
  set s₀ : ℂ := ((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I
  rw [two_mul_projAlpha_ofReal]
  have hF_sub : d.F N s₀ - d.a 1 = ∑ n ∈ Finset.Icc 2 N, d.a n * (d.lam n : ℂ) ^ (-s₀) := by
    rw [d.F_def, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩),
      d.lam_one, Complex.ofReal_one, Complex.one_cpow, mul_one, add_sub_cancel_left]
    rw [show (Finset.Icc 1 N).erase 1 = Finset.Icc 2 N by
      ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega]
  rw [hF_sub, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  dsimp only [hExt]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hlam_pos : 0 < d.lam n := d.lam_pos hn1
  have ha_conj : starRingEnd ℂ (d.a n) = d.a n :=
    Complex.conj_eq_iff_im.mpr (d.isRealCoeff_iff.mp hreal n hn1)
  have hneg : -s₀ = -(d.δ / 2 : ℂ) - (t : ℂ) * I := by
    simp only [s₀]; push_cast; ring
  have hconj_pow : starRingEnd ℂ ((d.lam n : ℂ) ^ (-s₀)) =
      (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) + (t : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne'),
      ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hlam_pos.le, Complex.conj_ofReal]
    congr 2
    simp only [s₀, map_neg, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]
    push_cast
    ring
  rw [map_mul, ha_conj, hconj_pow, hneg]

private theorem hasDerivAt_re_hExt_pure_im (d : GeneralDirichletSeries) (N : ℕ) (α t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (d.hExt N α ((u : ℂ) * I)).re)
      (d.gExt N α ((t : ℂ) * I)).re t := by
  have hc : HasDerivAt (fun u : ℝ ↦ d.hExt N α ((u : ℂ) * I))
      (d.gExt N α ((t : ℂ) * I)) t := by
    have hfun : (fun u : ℝ ↦ d.hExt N α ((u : ℂ) * I)) = fun u : ℝ ↦
        ∑ n ∈ Finset.Icc 2 N,
          (d.a n * (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) - (u : ℂ) * I) * Complex.exp (-(α : ℂ) * I) +
           d.a n * (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) + (u : ℂ) * I) * Complex.exp ((α : ℂ) * I)) :=
      rfl
    rw [hfun]
    refine HasDerivAt.fun_sum fun n hn ↦ ?_
    have hpos : 0 < d.lam n := d.lam_pos (by have := (Finset.mem_Icc.mp hn).1; omega)
    have hlam_ne : (d.lam n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hlog : Complex.log (d.lam n : ℂ) = (Real.log (d.lam n) : ℂ) :=
      (Complex.ofReal_log hpos.le).symm
    have hofR : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := (hasDerivAt_id (t : ℂ)).comp_ofReal
    have huI : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * I) I t := by
      simpa only [one_mul] using hofR.mul_const I
    have hf1 : HasDerivAt (fun z : ℂ ↦ (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) - z))
        ((d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) - (t : ℂ) * I) * Complex.log (d.lam n : ℂ) * (-1))
        ((t : ℂ) * I) :=
      (((hasDerivAt_id ((t : ℂ) * I)).const_sub _).const_cpow (Or.inl hlam_ne))
    have hf2 : HasDerivAt (fun z : ℂ ↦ (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) + z))
        ((d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) + (t : ℂ) * I) * Complex.log (d.lam n : ℂ) * 1)
        ((t : ℂ) * I) :=
      (((hasDerivAt_id ((t : ℂ) * I)).const_add _).const_cpow (Or.inl hlam_ne))
    have hc1 := ((hf1.scomp t huI).const_mul (d.a n)).mul_const (Complex.exp (-(α : ℂ) * I))
    have hc2 := ((hf2.scomp t huI).const_mul (d.a n)).mul_const (Complex.exp ((α : ℂ) * I))
    refine (hc1.add hc2).congr_deriv ?_
    rw [hlog]
    simp only [smul_eq_mul]
    ring
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc

private theorem gExt_pure_im (d : GeneralDirichletSeries) (hreal : d.IsRealCoeff)
    (N : ℕ) (α t : ℝ) :
    d.gExt N α ((t : ℂ) * I) =
      ((∑ n ∈ Finset.Icc 2 N,
        (-2 * (d.a n).re * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n)) *
          Real.sin (Real.log (d.lam n) * t + α) : ℝ) : ℂ) := by
  rw [gExt, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
  have hlam_pos : 0 < d.lam n := d.lam_pos hn1
  have hlam_ne : (d.lam n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have ha_eq : d.a n = ((d.a n).re : ℂ) := Complex.ext rfl (d.isRealCoeff_iff.mp hreal n hn1)
  have hpow_neg : (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) - (t : ℂ) * I) =
      (((d.lam n) ^ (-d.δ / 2) : ℝ) : ℂ) *
        Complex.exp (-((Real.log (d.lam n) * t : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hlam_ne, Real.rpow_def_of_pos hlam_pos, Complex.ofReal_exp,
      ← Complex.exp_add, ← Complex.ofReal_log hlam_pos.le]
    congr 1
    push_cast
    ring
  have hpow_pos : (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) + (t : ℂ) * I) =
      (((d.lam n) ^ (-d.δ / 2) : ℝ) : ℂ) *
        Complex.exp (((Real.log (d.lam n) * t : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hlam_ne, Real.rpow_def_of_pos hlam_pos, Complex.ofReal_exp,
      ← Complex.exp_add, ← Complex.ofReal_log hlam_pos.le]
    congr 1
    push_cast
    ring
  set θ : ℝ := Real.log (d.lam n) * t + α
  have hexp1 : Complex.exp (-((Real.log (d.lam n) * t : ℝ) : ℂ) * I) *
      Complex.exp (-(α : ℂ) * I) = Complex.exp (-(θ : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [θ]
    push_cast
    ring
  have hexp2 : Complex.exp (((Real.log (d.lam n) * t : ℝ) : ℂ) * I) *
      Complex.exp ((α : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [θ]
    push_cast
    ring
  have hsin : Complex.exp ((θ : ℂ) * I) - Complex.exp (-(θ : ℂ) * I) =
      (2 * Real.sin θ : ℝ) * I := by
    rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [ha_eq, hpow_neg, hpow_pos]
  calc -(Real.log (d.lam n) : ℂ) * I * ((d.a n).re : ℂ) *
          ((((d.lam n) ^ (-d.δ / 2) : ℝ) : ℂ) *
            Complex.exp (-((Real.log (d.lam n) * t : ℝ) : ℂ) * I)) *
          Complex.exp (-(α : ℂ) * I) +
        (Real.log (d.lam n) : ℂ) * I * ((d.a n).re : ℂ) *
          ((((d.lam n) ^ (-d.δ / 2) : ℝ) : ℂ) *
            Complex.exp (((Real.log (d.lam n) * t : ℝ) : ℂ) * I)) *
          Complex.exp ((α : ℂ) * I)
      = ((Real.log (d.lam n) : ℂ) * ((d.a n).re : ℂ) * (((d.lam n) ^ (-d.δ / 2) : ℝ) : ℂ)) *
          I * (Complex.exp (((Real.log (d.lam n) * t : ℝ) : ℂ) * I) * Complex.exp ((α : ℂ) * I) -
            Complex.exp (-((Real.log (d.lam n) * t : ℝ) : ℂ) * I) *
              Complex.exp (-(α : ℂ) * I)) := by ring
    _ = ((Real.log (d.lam n) : ℂ) * ((d.a n).re : ℂ) * (((d.lam n) ^ (-d.δ / 2) : ℝ) : ℂ)) *
          I * ((2 * Real.sin θ : ℝ) * I) := by rw [hexp1, hexp2, hsin]
    _ = (((-2 * (d.a n).re * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n)) *
          Real.sin θ : ℝ) : ℂ) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
          calc (Real.log (d.lam n) : ℂ) * ((d.a n).re : ℂ) *
                (((d.lam n) ^ (-d.δ / 2) : ℝ) : ℂ) * I * ((2 * (Real.sin θ : ℂ)) * I)
              = (2 : ℂ) * ((d.a n).re : ℂ) * (((d.lam n) ^ (-d.δ / 2) : ℝ) : ℂ) *
                  (Real.log (d.lam n) : ℂ) * (Real.sin θ : ℂ) * (I * I) := by ring
            _ = _ := by rw [Complex.I_mul_I]; ring

private theorem exists_norm_gExt_rpow_bound (d : GeneralDirichletSeries) :
    ∃ C_g μ_g ν_g : ℝ, 0 < C_g ∧ 0 < μ_g ∧ 0 < ν_g ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ (α : ℝ) (z : ℂ),
        ‖d.gExt N α z‖ ≤ C_g * (N : ℝ) ^ (μ_g * |z.re| + ν_g) := by
  obtain ⟨C_a, d_a, hC_a, hd_a, hbd_a⟩ := d.a_poly_growth
  obtain ⟨C_l, d_l, hC_l, hd_l, hbd_lam⟩ := d.lam_poly_growth
  let k_l : ℝ := Real.log (max 1 C_l) / Real.log 2
  have hk_l : 0 ≤ k_l :=
    div_nonneg (Real.log_nonneg (le_max_left 1 C_l)) (Real.log_pos one_lt_two).le
  let μ_g : ℝ := k_l + d_l + 1
  have hμ_g : 0 < μ_g := by dsimp [μ_g]; linarith
  let ν_g : ℝ := μ_g + d_a + μ_g * |d.δ / 2| + 1
  have hν_g : 0 < ν_g := by positivity
  refine ⟨2 * C_a, μ_g, ν_g, by positivity, hμ_g, hν_g, fun {N} hN α z ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hlam_bound : ∀ {n : ℕ}, 1 ≤ n → n ≤ N → d.lam n ≤ (N : ℝ) ^ μ_g := fun {n} hn1 hnN ↦ by
    have hC_le_two : C_l ≤ (2 : ℝ) ^ k_l := by
      have hmax_pos : 0 < max 1 C_l := lt_of_lt_of_le zero_lt_one (le_max_left 1 C_l)
      have h2log : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      calc C_l ≤ max 1 C_l := le_max_right 1 C_l
        _ = Real.exp (Real.log (max 1 C_l)) := (Real.exp_log hmax_pos).symm
        _ = Real.exp (Real.log 2 * k_l) := by congr 1; dsimp [k_l]; field_simp [h2log]
        _ = (2 : ℝ) ^ k_l := (Real.rpow_def_of_pos zero_lt_two k_l).symm
    have h2_le_N : (2 : ℝ) ^ k_l ≤ (N : ℝ) ^ k_l :=
      Real.rpow_le_rpow zero_le_two hN2 hk_l
    have hn_le_N : (n : ℝ) ^ d_l ≤ (N : ℝ) ^ d_l :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN) hd_l
    calc d.lam n ≤ C_l * (n : ℝ) ^ d_l := hbd_lam n hn1
      _ ≤ (N : ℝ) ^ k_l * (N : ℝ) ^ d_l :=
          mul_le_mul (hC_le_two.trans h2_le_N) hn_le_N (by positivity) (by positivity)
      _ = (N : ℝ) ^ (k_l + d_l) := (Real.rpow_add hN_pos k_l d_l).symm
      _ ≤ (N : ℝ) ^ μ_g := Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [μ_g]; linarith)
  have hterm : ∀ n ∈ Finset.Icc 2 N,
      ‖-(Real.log (d.lam n) : ℂ) * I * d.a n * (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) - z) *
          Complex.exp (-(α : ℂ) * I) +
       (Real.log (d.lam n) : ℂ) * I * d.a n * (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) + z) *
          Complex.exp ((α : ℂ) * I)‖ ≤
        2 * C_a * (N : ℝ) ^ (μ_g + d_a + μ_g * (|d.δ / 2| + |z.re|)) := by
    intro n hn
    obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hlam_pos : 0 < d.lam n := d.lam_pos hn1
    have hlam_ge : 1 ≤ d.lam n := d.one_le_lam hn1
    have hlam_le : d.lam n ≤ (N : ℝ) ^ μ_g := hlam_bound hn1 hnN
    have hlog_nn : 0 ≤ Real.log (d.lam n) := Real.log_nonneg hlam_ge
    have hlog_le : Real.log (d.lam n) ≤ (N : ℝ) ^ μ_g := by
      linarith [Real.log_le_sub_one_of_pos hlam_pos]
    have ha_le : ‖d.a n‖ ≤ C_a * (N : ℝ) ^ d_a :=
      (hbd_a n hn1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN) hd_a) hC_a.le)
    have hrpow_le : ∀ σ : ℝ, σ ≤ |d.δ / 2| + |z.re| →
        (d.lam n) ^ σ ≤ (N : ℝ) ^ (μ_g * (|d.δ / 2| + |z.re|)) := fun σ hσ ↦ by
      calc (d.lam n) ^ σ ≤ (d.lam n) ^ (|d.δ / 2| + |z.re|) :=
            Real.rpow_le_rpow_of_exponent_le hlam_ge hσ
        _ ≤ ((N : ℝ) ^ μ_g) ^ (|d.δ / 2| + |z.re|) :=
            Real.rpow_le_rpow hlam_pos.le hlam_le (by positivity)
        _ = (N : ℝ) ^ (μ_g * (|d.δ / 2| + |z.re|)) :=
            (Real.rpow_mul hN_pos.le _ _).symm
    have hp1 : (d.lam n) ^ (-d.δ / 2 - z.re) ≤ (N : ℝ) ^ (μ_g * (|d.δ / 2| + |z.re|)) := by
      refine hrpow_le _ ?_
      have h1 : -(d.δ / 2) ≤ |d.δ / 2| := neg_le_abs _
      have h2 : -z.re ≤ |z.re| := neg_le_abs _
      linarith
    have hp2 : (d.lam n) ^ (-d.δ / 2 + z.re) ≤ (N : ℝ) ^ (μ_g * (|d.δ / 2| + |z.re|)) := by
      refine hrpow_le _ ?_
      have h1 : -(d.δ / 2) ≤ |d.δ / 2| := neg_le_abs _
      have h2 : z.re ≤ |z.re| := le_abs_self _
      linarith
    have hE1 : ‖Complex.exp (-(α : ℂ) * I)‖ = 1 := by
      rw [show -(α : ℂ) * I = ((-α : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hE2 : ‖Complex.exp ((α : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hn1_re : (-(d.δ / 2 : ℂ) - z).re = -d.δ / 2 - z.re := by simp; ring
    have hn2_re : (-(d.δ / 2 : ℂ) + z).re = -d.δ / 2 + z.re := by simp; ring
    have hnrm1 : ‖-(Real.log (d.lam n) : ℂ) * I * d.a n *
          (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) - z) * Complex.exp (-(α : ℂ) * I)‖ ≤
        C_a * (N : ℝ) ^ (μ_g + d_a + μ_g * (|d.δ / 2| + |z.re|)) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hlog_nn, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hlam_pos, hn1_re, hE1, mul_one]
      calc Real.log (d.lam n) * ‖d.a n‖ * (d.lam n) ^ (-d.δ / 2 - z.re)
          ≤ (N : ℝ) ^ μ_g * (C_a * (N : ℝ) ^ d_a) * (N : ℝ) ^ (μ_g * (|d.δ / 2| + |z.re|)) := by
            gcongr
        _ = C_a * ((N : ℝ) ^ μ_g * (N : ℝ) ^ d_a * (N : ℝ) ^ (μ_g * (|d.δ / 2| + |z.re|))) := by
            ring
        _ = C_a * (N : ℝ) ^ (μ_g + d_a + μ_g * (|d.δ / 2| + |z.re|)) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    have hnrm2 : ‖(Real.log (d.lam n) : ℂ) * I * d.a n *
          (d.lam n : ℂ) ^ (-(d.δ / 2 : ℂ) + z) * Complex.exp ((α : ℂ) * I)‖ ≤
        C_a * (N : ℝ) ^ (μ_g + d_a + μ_g * (|d.δ / 2| + |z.re|)) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hlog_nn, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hlam_pos, hn2_re, hE2, mul_one]
      calc Real.log (d.lam n) * ‖d.a n‖ * (d.lam n) ^ (-d.δ / 2 + z.re)
          ≤ (N : ℝ) ^ μ_g * (C_a * (N : ℝ) ^ d_a) * (N : ℝ) ^ (μ_g * (|d.δ / 2| + |z.re|)) := by
            gcongr
        _ = C_a * ((N : ℝ) ^ μ_g * (N : ℝ) ^ d_a * (N : ℝ) ^ (μ_g * (|d.δ / 2| + |z.re|))) := by
            ring
        _ = C_a * (N : ℝ) ^ (μ_g + d_a + μ_g * (|d.δ / 2| + |z.re|)) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ 2 * C_a * (N : ℝ) ^ (μ_g + d_a + μ_g * (|d.δ / 2| + |z.re|)) := by linarith
  have hcard : ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : N + 1 - 2 ≤ N)
  rw [gExt]
  calc ‖∑ n ∈ Finset.Icc 2 N, _‖ ≤ ∑ n ∈ Finset.Icc 2 N, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 2 N, (2 * C_a * (N : ℝ) ^ (μ_g + d_a + μ_g * (|d.δ / 2| + |z.re|))) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 2 N).card : ℝ) *
          (2 * C_a * (N : ℝ) ^ (μ_g + d_a + μ_g * (|d.δ / 2| + |z.re|))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (2 * C_a * (N : ℝ) ^ (μ_g + d_a + μ_g * (|d.δ / 2| + |z.re|))) := by
        gcongr
    _ = 2 * C_a * ((N : ℝ) ^ (μ_g + d_a + μ_g * (|d.δ / 2| + |z.re|)) * (N : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = 2 * C_a * (N : ℝ) ^ (μ_g * |z.re| + ν_g) := by
        rw [← Real.rpow_add hN_pos]
        congr 2
        dsimp [ν_g]
        ring

/-! ### 4. Critical-Line Upper Bound (`Theorem 1.6` and `Remark 1.9`) -/

private theorem exists_center_norm_gExt_ge (d : GeneralDirichletSeries) (hreal : d.IsRealCoeff)
    {C_s ν : ℝ}
    (hsum : ∀ (N : ℕ), 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, ‖d.a n‖ * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n) ≤
        C_s * (N : ℝ) ^ ν)
    {N : ℕ} (hN : 2 ≤ N) (α T U : ℝ)
    (hU1 : 3 / Real.log (d.lam 2) ≤ U)
    (hU2 : 24 * C_s /
        (|-2 * (d.a 2).re * (d.lam 2) ^ (-d.δ / 2) * Real.log (d.lam 2)| *
          Real.log (d.lam 3 / d.lam 2)) * (N : ℝ) ^ ν ≤ U) :
    ∃ c ∈ Set.Icc T (T + U),
      |-2 * (d.a 2).re * (d.lam 2) ^ (-d.δ / 2) * Real.log (d.lam 2)| / 6 ≤
        ‖d.gExt N α ((c : ℂ) * I)‖ := by
  let b : ℕ → ℝ := fun n ↦ -2 * (d.a n).re * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n)
  let ω : ℕ → ℝ := fun n ↦ Real.log (d.lam n)
  have hω2_pos : 0 < ω 2 := d.log_lam_two_pos
  have hlam2_pos : 0 < d.lam 2 := d.lam_pos (by norm_num)
  have hlam3_pos : 0 < d.lam 3 := d.lam_pos (by norm_num)
  have hL_pos : 0 < Real.log (d.lam 3 / d.lam 2) :=
    Real.log_pos ((one_lt_div hlam2_pos).mpr d.lam_two_lt_lam_three)
  have hb2_ne : b 2 ≠ 0 := by
    have ha2_re : (d.a 2).re ≠ 0 := fun h0 ↦
      d.a_two_ne_zero (Complex.ext h0 (d.isRealCoeff_iff.mp hreal 2 (by norm_num)))
    have hrpow : (d.lam 2) ^ (-d.δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hlam2_pos _).ne'
    dsimp [b]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha2_re) hrpow) hω2_pos.ne'
  have hb2_pos : 0 < |b 2| := abs_pos.mpr hb2_ne
  have hU_pos : 0 < U := lt_of_lt_of_le (div_pos zero_lt_three hω2_pos) hU1
  let f : ℝ → ℝ := fun t ↦ Real.sin (ω 2 * t + α) * (d.gExt N α ((t : ℂ) * I)).re
  have hf_eq : ∀ t : ℝ, f t =
      b 2 * (Real.sin (ω 2 * t + α)) ^ 2 +
        ∑ n ∈ Finset.Icc 3 N, b n * (Real.sin (ω 2 * t + α) * Real.sin (ω n * t + α)) := by
    intro t
    have hg_re : (d.gExt N α ((t : ℂ) * I)).re =
        ∑ n ∈ Finset.Icc 2 N, b n * Real.sin (ω n * t + α) := by
      rw [d.gExt_pure_im hreal N α t, Complex.ofReal_re]
    have hsplit : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2_notin : (2 : ℕ) ∉ Finset.Icc 3 N := by simp
    dsimp only [f]
    rw [hg_re, hsplit, Finset.sum_insert h2_notin, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hint_sq : IntervalIntegrable (fun t : ℝ ↦ (Real.sin (ω 2 * t + α)) ^ 2)
      MeasureTheory.volume T (T + U) :=
    ((Real.continuous_sin.comp ((continuous_const.mul continuous_id').add continuous_const)).pow 2)
      |>.intervalIntegrable T (T + U)
  have hint_prod : ∀ n ∈ Finset.Icc 3 N,
      IntervalIntegrable (fun t : ℝ ↦ Real.sin (ω 2 * t + α) * Real.sin (ω n * t + α))
        MeasureTheory.volume T (T + U) := fun n _ ↦
    ((Real.continuous_sin.comp ((continuous_const.mul continuous_id').add continuous_const)).mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id').add continuous_const)))
      |>.intervalIntegrable T (T + U)
  have hint_sum : IntervalIntegrable
      (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 3 N, b n * (Real.sin (ω 2 * t + α) * Real.sin (ω n * t + α)))
      MeasureTheory.volume T (T + U) := by
    rw [show (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 3 N,
          b n * (Real.sin (ω 2 * t + α) * Real.sin (ω n * t + α))) =
        ∑ n ∈ Finset.Icc 3 N, fun t : ℝ ↦
          b n * (Real.sin (ω 2 * t + α) * Real.sin (ω n * t + α)) by
      ext t; simp]
    exact IntervalIntegrable.sum (Finset.Icc 3 N) fun n hn ↦ (hint_prod n hn).const_mul (b n)
  have hint_f : (∫ t in T..(T + U), f t) =
      b 2 * (∫ t in T..(T + U), (Real.sin (ω 2 * t + α)) ^ 2) +
        ∑ n ∈ Finset.Icc 3 N,
          b n * (∫ t in T..(T + U), Real.sin (ω 2 * t + α) * Real.sin (ω n * t + α)) := by
    simp_rw [hf_eq]
    rw [intervalIntegral.integral_add (hint_sq.const_mul (b 2)) hint_sum,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun n hn ↦ (hint_prod n hn).const_mul (b n)]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ intervalIntegral.integral_const_mul _ _
  have hsq_ge : U / 3 ≤ ∫ t in T..(T + U), (Real.sin (ω 2 * t + α)) ^ 2 :=
    integral_sin_sq_ge hω2_pos α T U hU1
  have hmain_ge : |b 2| * (U / 3) ≤
      |b 2 * ∫ t in T..(T + U), (Real.sin (ω 2 * t + α)) ^ 2| := by
    conv_rhs =>
      rw [abs_mul, abs_of_nonneg (le_trans (div_nonneg hU_pos.le zero_le_three) hsq_ge)]
    exact mul_le_mul_of_nonneg_left hsq_ge (abs_nonneg _)
  have hb_abs : ∀ n ∈ Finset.Icc 3 N,
      |b n| = 2 * (‖d.a n‖ * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hlam_pos : 0 < d.lam n := d.lam_pos hn1
    have hlog_nn : 0 ≤ Real.log (d.lam n) := Real.log_nonneg (d.one_le_lam hn1)
    have hrpow_nn : 0 ≤ (d.lam n) ^ (-d.δ / 2) := (Real.rpow_pos_of_pos hlam_pos _).le
    have ha_abs : |(d.a n).re| = ‖d.a n‖ := by
      have him := d.isRealCoeff_iff.mp hreal n hn1
      rw [show d.a n = ((d.a n).re : ℂ) from Complex.ext rfl him, Complex.norm_real]
      rfl
    dsimp only [b]
    rw [show -2 * (d.a n).re * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n) =
        (-2) * ((d.a n).re * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n)) by ring,
      abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, ha_abs,
      abs_of_nonneg hrpow_nn, abs_of_nonneg hlog_nn]
  have htail_sum : ∑ n ∈ Finset.Icc 3 N, |b n| ≤ 2 * C_s * (N : ℝ) ^ ν := by
    calc ∑ n ∈ Finset.Icc 3 N, |b n|
        = ∑ n ∈ Finset.Icc 3 N, 2 * (‖d.a n‖ * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n)) :=
          Finset.sum_congr rfl hb_abs
      _ = 2 * ∑ n ∈ Finset.Icc 3 N, ‖d.a n‖ * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ n ∈ Finset.Icc 1 N, ‖d.a n‖ * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) zero_le_two
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro n hn _
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have : 0 < d.lam n := d.lam_pos hn1
            have : 0 ≤ Real.log (d.lam n) := Real.log_nonneg (d.one_le_lam hn1)
            positivity
      _ ≤ 2 * (C_s * (N : ℝ) ^ ν) := mul_le_mul_of_nonneg_left (hsum N (by omega)) zero_le_two
      _ = 2 * C_s * (N : ℝ) ^ ν := by ring
  have hcross_term : ∀ n ∈ Finset.Icc 3 N,
      |b n * ∫ t in T..(T + U), Real.sin (ω 2 * t + α) * Real.sin (ω n * t + α)| ≤
        |b n| * (2 / Real.log (d.lam 3 / d.lam 2)) := fun n hn ↦ by
    obtain ⟨hn3, _⟩ := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hlam3_le : d.lam 3 ≤ d.lam n := d.lam_strictMono.monotoneOn (by norm_num) hn1 hn3
    have hωn_ge : Real.log (d.lam 3) ≤ ω n := Real.log_le_log hlam3_pos hlam3_le
    have hgap : Real.log (d.lam 3 / d.lam 2) ≤ ω n - ω 2 := by
      rw [Real.log_div hlam3_pos.ne' hlam2_pos.ne']
      exact sub_le_sub_right hωn_ge (ω 2)
    have hωn_pos : 0 < ω n :=
      lt_of_lt_of_le (Real.log_pos (lt_trans d.one_lt_lam_two d.lam_two_lt_lam_three)) hωn_ge
    have hne : ω 2 ≠ ω n := ne_of_lt (sub_pos.mp (hL_pos.trans_le hgap))
    have hbd := abs_integral_sin_mul_sin_le hω2_pos hωn_pos hne α α T (T + U)
    have habs_gap : Real.log (d.lam 3 / d.lam 2) ≤ |ω 2 - ω n| := by
      calc Real.log (d.lam 3 / d.lam 2) ≤ ω n - ω 2 := hgap
        _ = |ω n - ω 2| := (abs_of_pos (lt_of_lt_of_le hL_pos hgap)).symm
        _ = |ω 2 - ω n| := abs_sub_comm _ _
    have hdiv : 2 / |ω 2 - ω n| ≤ 2 / Real.log (d.lam 3 / d.lam 2) :=
      div_le_div_of_nonneg_left zero_le_two hL_pos habs_gap
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hbd.trans hdiv) (abs_nonneg _)
  have hcross_le : |∑ n ∈ Finset.Icc 3 N,
      b n * ∫ t in T..(T + U), Real.sin (ω 2 * t + α) * Real.sin (ω n * t + α)| ≤
      |b 2| * (U / 6) := by
    have hU2' : 4 * C_s * (N : ℝ) ^ ν / Real.log (d.lam 3 / d.lam 2) ≤ |b 2| * (U / 6) := by
      have hmul := mul_le_mul_of_nonneg_left hU2 (div_nonneg hb2_pos.le (by norm_num : (0 : ℝ) ≤ 6))
      have heq : (|b 2| / 6) * (24 * C_s / (|b 2| * Real.log (d.lam 3 / d.lam 2)) * (N : ℝ) ^ ν) =
          4 * C_s * (N : ℝ) ^ ν / Real.log (d.lam 3 / d.lam 2) := by
        field_simp [hb2_pos.ne', hL_pos.ne']
        ring
      linarith
    calc |∑ n ∈ Finset.Icc 3 N,
          b n * ∫ t in T..(T + U), Real.sin (ω 2 * t + α) * Real.sin (ω n * t + α)|
        ≤ ∑ n ∈ Finset.Icc 3 N,
            |b n * ∫ t in T..(T + U), Real.sin (ω 2 * t + α) * Real.sin (ω n * t + α)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 3 N, |b n| * (2 / Real.log (d.lam 3 / d.lam 2)) :=
          Finset.sum_le_sum hcross_term
      _ = (∑ n ∈ Finset.Icc 3 N, |b n|) * (2 / Real.log (d.lam 3 / d.lam 2)) := by
          rw [← Finset.sum_mul]
      _ ≤ (2 * C_s * (N : ℝ) ^ ν) * (2 / Real.log (d.lam 3 / d.lam 2)) :=
          mul_le_mul_of_nonneg_right htail_sum (by positivity)
      _ = 4 * C_s * (N : ℝ) ^ ν / Real.log (d.lam 3 / d.lam 2) := by ring
      _ ≤ |b 2| * (U / 6) := hU2'
  have hint_abs_ge : (|b 2| / 6) * U ≤ |∫ t in T..(T + U), f t| := by
    rw [hint_f]
    have htri := abs_sub_abs_le_abs_add
      (b 2 * ∫ t in T..(T + U), (Real.sin (ω 2 * t + α)) ^ 2)
      (∑ n ∈ Finset.Icc 3 N,
        b n * ∫ t in T..(T + U), Real.sin (ω 2 * t + α) * Real.sin (ω n * t + α))
    linarith
  have hf_cont : Continuous f := by
    have hg_cont : Continuous (fun t : ℝ ↦ (d.gExt N α ((t : ℂ) * I)).re) :=
      Complex.continuous_re.comp ((d.analyticOnNhd_gExt N α).continuousOn.comp_continuous
        (Complex.continuous_ofReal.mul continuous_const) (fun _ ↦ Set.mem_univ _))
    exact (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id').add continuous_const)).mul hg_cont
  have hIcc_ne : (Set.Icc T (T + U)).Nonempty := ⟨T, Set.left_mem_Icc.mpr (by linarith)⟩
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hf_cont.abs.continuousOn
  have hint_le : |∫ t in T..(T + U), f t| ≤ |f c| * U := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (f := f) (μ := MeasureTheory.volume)
      (a := T) (b := T + U) (by linarith)
    have h2 : (∫ t in T..(T + U), |f t|) ≤ ∫ _t in T..(T + U), |f c| :=
      intervalIntegral.integral_mono_on (by linarith) (hf_cont.abs.intervalIntegrable T (T + U))
        intervalIntegrable_const (fun t ht ↦ hc_max ht)
    rw [intervalIntegral.integral_const, smul_eq_mul, show T + U - T = U by ring, mul_comm] at h2
    exact h1.trans h2
  have hfc_ge : |b 2| / 6 ≤ |f c| := by
    have h1 : (|b 2| / 6) * U ≤ |f c| * U := hint_abs_ge.trans hint_le
    exact (mul_le_mul_iff_of_pos_right hU_pos).mp h1
  have hfc_le_norm : |f c| ≤ ‖d.gExt N α ((c : ℂ) * I)‖ := by
    dsimp only [f]
    rw [abs_mul]
    calc |Real.sin (ω 2 * c + α)| * |(d.gExt N α ((c : ℂ) * I)).re|
        ≤ 1 * ‖d.gExt N α ((c : ℂ) * I)‖ :=
          mul_le_mul (Real.abs_sin_le_one _) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
      _ = ‖d.gExt N α ((c : ℂ) * I)‖ := one_mul _
  exact ⟨c, hc_mem, hfc_ge.trans hfc_le_norm⟩

/-- Parametric critical-line $O(U \log N)$ upper bound: given a polynomial bound
$\sum_{n=1}^N |a_n| \lambda_n^{-\delta/2} \log \lambda_n \le C_s N^\nu$, we have
$N_{a,0}(T, U) \le C U \log N$ for all $N \ge 2$, $a \neq 0$, $T \ge T_0$, and $U \ge U_0 N^\nu$,
with $T_0, U_0, C$ independent of $a, N, T, U$. -/
theorem exists_critical_aValue_bound_of_sum_log_bound (d : GeneralDirichletSeries)
    (hreal : d.IsRealCoeff) {C_s ν : ℝ} (hC_s : 0 < C_s) (hν : 0 < ν)
    (hsum : ∀ (N : ℕ), 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, ‖d.a n‖ * (d.lam n) ^ (-d.δ / 2) * Real.log (d.lam n) ≤
        C_s * (N : ℝ) ^ ν) :
    ∃ T₀ U₀ C : ℝ, 0 < T₀ ∧ 0 < U₀ ∧ 0 < C ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {a : ℂ}, a ≠ 0 → ∀ {T U : ℝ},
        T₀ ≤ T → U₀ * (N : ℝ) ^ ν ≤ U →
          (d.aValueCriticalCount N a T U : ℝ) ≤ C * (U * Real.log (N : ℝ)) := by
  obtain ⟨T₀, hT₀, hsimp⟩ := d.critical_aValue_simple hreal
  obtain ⟨C_g, μ_g, ν_g, hC_g, hμ_g, hν_g, hg_bd⟩ := d.exists_norm_gExt_rpow_bound
  have hlam2_pos : 0 < d.lam 2 := d.lam_pos (by norm_num)
  have hω2_pos : 0 < Real.log (d.lam 2) := d.log_lam_two_pos
  have hL_pos : 0 < Real.log (d.lam 3 / d.lam 2) :=
    Real.log_pos ((one_lt_div hlam2_pos).mpr d.lam_two_lt_lam_three)
  let b2 : ℝ := -2 * (d.a 2).re * (d.lam 2) ^ (-d.δ / 2) * Real.log (d.lam 2)
  have hb2_ne : b2 ≠ 0 := by
    have ha2_re : (d.a 2).re ≠ 0 := fun h0 ↦
      d.a_two_ne_zero (Complex.ext h0 (d.isRealCoeff_iff.mp hreal 2 (by norm_num)))
    have hrpow : (d.lam 2) ^ (-d.δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hlam2_pos _).ne'
    dsimp [b2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha2_re) hrpow) hω2_pos.ne'
  have hb2_pos : 0 < |b2| := abs_pos.mpr hb2_ne
  let U₀ : ℝ := max 1 (max (3 / Real.log (d.lam 2))
    (24 * C_s / (|b2| * Real.log (d.lam 3 / d.lam 2))))
  have hU₀_ge1 : 1 ≤ U₀ := le_max_left _ _
  have hU₀_pos : 0 < U₀ :=
    lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hC_s) (mul_pos hb2_pos hL_pos))
      ((le_max_right _ _).trans (le_max_right _ _))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K_c : ℝ := |Real.log ((C_g + 1) / (|b2| / 6))|
  let C : ℝ := (2 * μ_g + ν_g / 1 + K_c / Real.log 2) / Real.log 2 + 1 / Real.log 2 + 1
  have hC_pos : 0 < C := by
    have hK_nn : 0 ≤ K_c := abs_nonneg _
    positivity
  refine ⟨T₀, U₀, C, hT₀, hU₀_pos, hC_pos, fun {N} hN {a} ha {T U} hT hU ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNν_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ν := Real.one_le_rpow hN_ge1 hν.le
  have hU_ge1 : 1 ≤ U := calc (1 : ℝ) ≤ U₀ * 1 := by linarith
    _ ≤ U₀ * (N : ℝ) ^ ν := mul_le_mul_of_nonneg_left hNν_ge1 hU₀_pos.le
    _ ≤ U := hU
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
  have hT_pos : 0 < T := lt_of_lt_of_le hT₀ hT
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log two_pos hN_ge2
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
  have hU_logN_pos : 0 < U * Real.log (N : ℝ) := mul_pos hU_pos hlogN_pos
  have hfin_t : {t : ℝ | T < t ∧ t < T + U ∧
      d.h N a ((d.δ / 2 : ℝ) + (t : ℂ) * I) = 0}.Finite :=
    d.finite_zeros_h_critical_segment hN a hT_pos
  let S_t : Finset ℝ := hfin_t.toFinset
  have hcard_eq : d.aValueCriticalCount N a T U = S_t.card := by
    rw [d.aValueCriticalCount_def]
    let R_crit : Set ℂ := {s : ℂ | s.re = d.δ / 2 ∧ T < s.im ∧ s.im < T + U}
    let U_uhp : Set ℂ := {s : ℂ | 0 < s.im}
    have hm : MeromorphicOn (d.h N a) U_uhp := (d.analyticOnNhd_h_upperHalfPlane N a).meromorphicOn
    let γ : ℝ → ℂ := fun t ↦ ((d.δ / 2 : ℝ) : ℂ) + (t : ℂ) * I
    let S_z : Finset ℂ := S_t.image γ
    have hγ_inj : Function.Injective γ := fun t₁ t₂ hEq ↦ by
      simpa [γ] using congrArg Complex.im hEq
    have hSz_card : S_z.card = S_t.card := Finset.card_image_of_injective _ hγ_inj
    have hmem_Sz : ∀ z : ℂ, z ∈ S_z ↔ z ∈ R_crit ∧ d.h N a z = 0 := fun z ↦ by
      simp only [S_z, Finset.mem_image, S_t, Finite.mem_toFinset, Set.mem_ofPred_eq, R_crit]
      constructor
      · rintro ⟨t, ⟨ht1, ht2, hz⟩, rfl⟩
        exact ⟨⟨by simp [γ], by simp [γ, ht1], by simp [γ, ht2]⟩, hz⟩
      · rintro ⟨⟨hre, ht1, ht2⟩, hz⟩
        refine ⟨z.im, ⟨ht1, ht2, ?_⟩, ?_⟩
        · have hz_eq : γ z.im = z := Complex.ext (by simp [γ, hre]) (by simp [γ])
          change d.h N a (γ z.im) = 0
          rwa [hz_eq]
        · exact Complex.ext (by simp [γ, hre]) (by simp [γ])
    have hdiv_val : ∀ z ∈ R_crit,
        (MeromorphicOn.divisor (d.h N a) U_uhp z).toNat = if z ∈ S_z then 1 else 0 := by
      intro z hz
      have hz_uhp : z ∈ U_uhp := hT_pos.trans hz.2.1
      have hana : AnalyticAt ℂ (d.h N a) z := d.analyticOnNhd_h_upperHalfPlane N a z hz_uhp
      rw [hm.divisor_eq_analyticOrderNatAt hana hz_uhp]
      simp only [Int.toNat_natCast]
      by_cases h0 : d.h N a z = 0
      · have hz_mem : z ∈ S_z := (hmem_Sz z).mpr ⟨hz, h0⟩
        simp only [hz_mem, ↓reduceIte]
        have hz_eq : ((d.δ / 2 : ℝ) : ℂ) + (z.im : ℂ) * I = z :=
          Complex.ext (by simp [hz.1]) (by simp)
        have hzeta : d.zetaApprox N ((d.δ / 2 : ℝ) + (z.im : ℂ) * I) = a := by
          rw [hz_eq, ← sub_eq_zero, ← d.h_def]; exact h0
        have hord := hsimp hN1 ha (hT.trans hz.2.1.le) hzeta
        rwa [hz_eq] at hord
      · have hz_nmem : z ∉ S_z := fun hm' ↦ h0 ((hmem_Sz z).mp hm').2
        simp only [hz_nmem, ↓reduceIte]
        have hord0 : analyticOrderAt (d.h N a) z = 0 := hana.analyticOrderAt_eq_zero.mpr h0
        change (analyticOrderAt (d.h N a) z).toNat = 0
        rw [hord0]; rfl
    have hsupp : (R_crit ∩ Function.support
        (fun z ↦ (MeromorphicOn.divisor (d.h N a) U_uhp z).toNat)) ⊆ (S_z : Set ℂ) := by
      intro z ⟨hzR, hzS⟩
      by_contra hnz
      apply hzS
      rw [Finset.mem_coe] at hnz
      change (MeromorphicOn.divisor (d.h N a) U_uhp z).toNat = 0
      simp only [hdiv_val z hzR, hnz, ↓reduceIte]
    have hSz_sub : (S_z : Set ℂ) ⊆ R_crit := fun z hz ↦ ((hmem_Sz z).mp hz).1
    rw [TauCeti.zeroCount_def, finsum_mem_eq_sum_of_subset _ hsupp hSz_sub]
    calc ∑ z ∈ S_z, (MeromorphicOn.divisor (d.h N a) U_uhp z).toNat
        = ∑ _z ∈ S_z, 1 := Finset.sum_congr rfl fun z hz ↦ by
            simp only [hdiv_val z (hSz_sub hz), hz, ↓reduceIte]
      _ = S_z.card := by simp
      _ = S_t.card := hSz_card
  rw [hcard_eq]
  rcases Nat.eq_zero_or_pos S_t.card with hcard0 | hcard_pos
  · rw [hcard0, Nat.cast_zero]
    positivity
  · have hU1 : 3 / Real.log (d.lam 2) ≤ U := by
      have h1 : 3 / Real.log (d.lam 2) ≤ U₀ := (le_max_left _ _).trans (le_max_right _ _)
      exact h1.trans (le_trans (le_mul_of_one_le_right hU₀_pos.le hNν_ge1) hU)
    have hU2 : 24 * C_s / (|b2| * Real.log (d.lam 3 / d.lam 2)) * (N : ℝ) ^ ν ≤ U := by
      have h1 : 24 * C_s / (|b2| * Real.log (d.lam 3 / d.lam 2)) ≤ U₀ :=
        (le_max_right _ _).trans (le_max_right _ _)
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hU
    obtain ⟨c, hc_mem, hc_ge⟩ :=
      d.exists_center_norm_gExt_ge hreal hsum hN a.arg T U hU1 hU2
    let m : ℕ := S_t.card - 1
    have hcard_eq_m : S_t.card = m + 1 := (Nat.sub_add_cancel hcard_pos).symm
    let e : Fin (m + 1) ↪o ℝ := S_t.orderEmbOfFin hcard_eq_m
    let α : ℝ := a.arg
    let φ : ℝ → ℝ := fun t ↦ (d.hExt N α ((t : ℂ) * I)).re - (‖a‖ - 2 * projAlpha α (d.a 1))
    have hφ_zero : ∀ i : Fin (m + 1), φ (e i) = 0 := fun i ↦ by
      have hei_mem : e i ∈ S_t := Finset.orderEmbOfFin_mem S_t hcard_eq_m i
      simp only [S_t, Finite.mem_toFinset, Set.mem_ofPred_eq] at hei_mem
      have hti_pos : 0 < e i := hT_pos.trans hei_mem.1
      have hzeta : d.zetaApprox N ((d.δ / 2 : ℝ) + ((e i : ℝ) : ℂ) * I) = a := by
        rw [← sub_eq_zero, ← d.h_def]; exact hei_mem.2.2
      have hproj := d.two_mul_projAlpha_F_critical_eq_norm hreal ha hti_pos hzeta
      have hhExt := d.hExt_pure_im hreal hN1 α (e i)
      have hre_eq : (d.hExt N α (((e i : ℝ) : ℂ) * I)).re =
          2 * projAlpha α (d.F N ((d.δ / 2 : ℝ) + ((e i : ℝ) : ℂ) * I)) -
            2 * projAlpha α (d.a 1) := by
        rw [hhExt, Complex.ofReal_re, map_sub, mul_sub]
      dsimp only [φ]
      rw [hre_eq, hproj]
      ring
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (d.gExt N α ((t : ℂ) * I)).re t := fun t ↦
      (d.hasDerivAt_re_hExt_pure_im N α t).sub_const _
    have hφ_cont : Continuous φ :=
      continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
    have hrolle : ∀ i : Fin m, ∃ ξ : ℝ,
        e i.castSucc < ξ ∧ ξ < e i.succ ∧ d.gExt N α ((ξ : ℂ) * I) = 0 := fun i ↦ by
      have hlt : e i.castSucc < e i.succ := e.strictMono (Fin.castSucc_lt_succ (n := m))
      have heq : φ (e i.castSucc) = φ (e i.succ) := by rw [hφ_zero, hφ_zero]
      obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_deriv_eq_zero hlt hφ_cont.continuousOn heq
      have hre0 : (d.gExt N α ((ξ : ℂ) * I)).re = 0 := by
        rwa [(hφ_deriv ξ).deriv] at hξ_deriv
      have him0 : (d.gExt N α ((ξ : ℂ) * I)).im = 0 := by
        rw [d.gExt_pure_im hreal N α ξ, Complex.ofReal_im]
      exact ⟨ξ, hξ_mem.1, hξ_mem.2, Complex.ext hre0 him0⟩
    choose ξ hξ_lt1 hξ_lt2 hξ_zero using hrolle
    have hξ_strictMono : StrictMono ξ := fun i j hij ↦ by
      have hle : i.succ ≤ j.castSucc := hij
      calc ξ i < e i.succ := hξ_lt2 i
        _ ≤ e j.castSucc := e.monotone hle
        _ < ξ j := hξ_lt1 j
    let Z : Finset ℂ := Finset.univ.image (fun i : Fin m ↦ ((ξ i : ℝ) : ℂ) * I)
    have hZ_inj : Function.Injective (fun i : Fin m ↦ ((ξ i : ℝ) : ℂ) * I) := fun i j hEq ↦ by
      have h1 : ξ i = ξ j := by simpa using congrArg Complex.im hEq
      exact hξ_strictMono.injective h1
    have hZ_card : Z.card = m := by
      rw [Finset.card_image_of_injective _ hZ_inj, Finset.card_univ, Fintype.card_fin]
    have hZ_sub : (Z : Set ℂ) ⊆ Metric.closedBall ((c : ℂ) * I) U := by
      rintro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨i, _, rfl⟩ := hz
      have hi1 : e i.castSucc ∈ S_t := Finset.orderEmbOfFin_mem S_t hcard_eq_m i.castSucc
      have hi2 : e i.succ ∈ S_t := Finset.orderEmbOfFin_mem S_t hcard_eq_m i.succ
      simp only [S_t, Finite.mem_toFinset, Set.mem_ofPred_eq] at hi1 hi2
      have hξ_Icc : ξ i ∈ Set.Icc T (T + U) :=
        ⟨(hi1.1.trans (hξ_lt1 i)).le, ((hξ_lt2 i).trans hi2.2.1).le⟩
      rw [Metric.mem_closedBall, Complex.dist_eq,
        show ((ξ i : ℝ) : ℂ) * I - (c : ℂ) * I = (((ξ i - c : ℝ) : ℂ) * I) by push_cast; ring,
        norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hξ_Icc.1, hξ_Icc.2, hc_mem.1, hc_mem.2]
    have hg_ana := d.analyticOnNhd_gExt N α
    have hg_c_ne : d.gExt N α ((c : ℂ) * I) ≠ 0 := by
      have hpos : 0 < ‖d.gExt N α ((c : ℂ) * I)‖ := lt_of_lt_of_le (by positivity) hc_ge
      exact norm_pos_iff.mp hpos
    have hg_ne_zero : d.gExt N α ≠ 0 := fun h0 ↦ hg_c_ne (by simp [h0])
    have hg_ord_ne_top : ∀ z : ℂ, analyticOrderAt (d.gExt N α) z ≠ ⊤ := fun z ↦
      (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
        (fun w ↦ hg_ana w (Set.mem_univ w))).not.mpr hg_ne_zero
    have hm_le_zeroCount : (m : ℝ) ≤
        (TauCeti.zeroCount (d.gExt N α) Set.univ (Metric.closedBall ((c : ℂ) * I) U) : ℝ) := by
      norm_cast
      have hfin_ball : (Metric.closedBall ((c : ℂ) * I) U ∩
          Function.support
            (fun z ↦ (MeromorphicOn.divisor (d.gExt N α) Set.univ z).toNat)).Finite :=
        TauCeti.zeroCount_support_finite
          (MeromorphicOn.divisor_finite_inter_support_of_isCompact
            (isCompact_closedBall _ _) (Set.subset_univ _) Set.Subset.rfl)
      have hm_le_Z : m ≤ TauCeti.zeroCount (d.gExt N α) Set.univ (Z : Set ℂ) := by
        rw [TauCeti.zeroCount_def, finsum_mem_eq_sum_of_subset _
          (Set.inter_subset_left) Set.Subset.rfl, ← hZ_card]
        calc Z.card = ∑ _z ∈ Z, 1 := by simp
          _ ≤ ∑ z ∈ Z, (MeromorphicOn.divisor (d.gExt N α) Set.univ z).toNat := by
              refine Finset.sum_le_sum fun z hz ↦ ?_
              rw [Finset.mem_image] at hz
              obtain ⟨i, _, rfl⟩ := hz
              have hana_z : AnalyticAt ℂ (d.gExt N α) (((ξ i : ℝ) : ℂ) * I) :=
                hg_ana _ (Set.mem_univ _)
              rw [hg_ana.meromorphicOn.divisor_eq_analyticOrderNatAt hana_z (Set.mem_univ _),
                Int.toNat_natCast]
              have hne0 : analyticOrderAt (d.gExt N α) (((ξ i : ℝ) : ℂ) * I) ≠ 0 :=
                hana_z.analyticOrderAt_ne_zero.mpr (hξ_zero i)
              have hnetop := hg_ord_ne_top (((ξ i : ℝ) : ℂ) * I)
              by_contra hle
              have h0 : analyticOrderNatAt (d.gExt N α) (((ξ i : ℝ) : ℂ) * I) = 0 := by omega
              apply hne0
              rw [← Nat.cast_analyticOrderNatAt hnetop, h0, Nat.cast_zero]
      exact hm_le_Z.trans (TauCeti.zeroCount_mono hZ_sub hfin_ball)
    let M : ℝ := (C_g + 1) * (N : ℝ) ^ (2 * μ_g * U + ν_g)
    have hM_ge1 : 1 ≤ M := by
      have h1 : 1 ≤ C_g + 1 := by linarith
      have h2 : 1 ≤ (N : ℝ) ^ (2 * μ_g * U + ν_g) := Real.one_le_rpow hN_ge1 (by positivity)
      exact one_le_mul_of_one_le_of_one_le h1 h2
    have hbound : ∀ z ∈ Metric.sphere ((c : ℂ) * I) (2 * U), ‖d.gExt N α z‖ ≤ M := by
      intro z hz
      have hz_re : |z.re| ≤ 2 * U := by
        have hdist : ‖z - (c : ℂ) * I‖ = 2 * U := by
          simpa [Metric.mem_sphere, Complex.dist_eq] using hz
        have h1 : |z.re| = |(z - (c : ℂ) * I).re| := by simp
        rw [h1, ← hdist]
        exact Complex.abs_re_le_norm _
      have hle := hg_bd hN α z
      have hexp : μ_g * |z.re| + ν_g ≤ 2 * μ_g * U + ν_g := by nlinarith
      calc ‖d.gExt N α z‖ ≤ C_g * (N : ℝ) ^ (μ_g * |z.re| + ν_g) := hle
        _ ≤ C_g * (N : ℝ) ^ (2 * μ_g * U + ν_g) := by
            gcongr
        _ ≤ M := by
            dsimp [M]
            gcongr
            linarith
    have hjensen := (hg_ana.mono (Set.subset_univ _)).zeroCount_le
      hU_pos (by linarith : U < 2 * U) hM_ge1 hg_c_ne hbound Set.univ
      (Set.Subset.rfl : Metric.closedBall ((c : ℂ) * I) U ⊆ Metric.closedBall ((c : ℂ) * I) U)
    have hratio_eq : 2 * U / U = 2 := mul_div_cancel_right₀ 2 hU_pos.ne'
    rw [hratio_eq] at hjensen
    have hlog_bound : Real.log (M / ‖d.gExt N α ((c : ℂ) * I)‖) ≤
        (2 * μ_g * U + ν_g) * Real.log (N : ℝ) + K_c := by
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
      have hdiv_le : M / ‖d.gExt N α ((c : ℂ) * I)‖ ≤ M / (|b2| / 6) :=
        div_le_div_of_nonneg_left hM_pos.le (by positivity) hc_ge
      have hlog1 := Real.log_le_log (div_pos hM_pos (norm_pos_iff.mpr hg_c_ne)) hdiv_le
      have hN_pos : 0 < (N : ℝ) := by positivity
      have hlog_eq : Real.log (M / (|b2| / 6)) =
          (2 * μ_g * U + ν_g) * Real.log (N : ℝ) + Real.log ((C_g + 1) / (|b2| / 6)) := by
        dsimp [M]
        rw [mul_div_right_comm, Real.log_mul (div_pos (by positivity) (by positivity)).ne'
          (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos]
        ring
      have hK_bd : Real.log ((C_g + 1) / (|b2| / 6)) ≤ K_c := le_abs_self _
      linarith
    have hcard_le : (S_t.card : ℝ) ≤
        ((2 * μ_g * U + ν_g) * Real.log (N : ℝ) + K_c) / Real.log 2 + 1 := by
      rw [hcard_eq_m, Nat.cast_add, Nat.cast_one]
      have h1 : (m : ℝ) ≤ Real.log (M / ‖d.gExt N α ((c : ℂ) * I)‖) / Real.log 2 :=
        hm_le_zeroCount.trans hjensen
      have h2 : Real.log (M / ‖d.gExt N α ((c : ℂ) * I)‖) / Real.log 2 ≤
          ((2 * μ_g * U + ν_g) * Real.log (N : ℝ) + K_c) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_bound hlog2_pos.le
      linarith
    have hterm1 : (2 * μ_g * U * Real.log (N : ℝ)) ≤
        (2 * μ_g) * (U * Real.log (N : ℝ)) := by rw [mul_assoc]
    have hterm2 : ν_g * Real.log (N : ℝ) ≤ ν_g * (U * Real.log (N : ℝ)) := by
      have h1 : Real.log (N : ℝ) ≤ U * Real.log (N : ℝ) :=
        le_mul_of_one_le_left hlogN_pos.le hU_ge1
      exact mul_le_mul_of_nonneg_left h1 hν_g.le
    have hterm3 : K_c ≤ (K_c / Real.log 2) * (U * Real.log (N : ℝ)) := by
      have h1 : Real.log 2 ≤ U * Real.log (N : ℝ) :=
        hlogN_ge.trans (le_mul_of_one_le_left hlogN_pos.le hU_ge1)
      have h2 : K_c = (K_c / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      calc K_c = (K_c / Real.log 2) * Real.log 2 := h2
        _ ≤ (K_c / Real.log 2) * (U * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg (abs_nonneg _) hlog2_pos.le)
    have hterm4 : (1 : ℝ) ≤ (1 / Real.log 2) * (U * Real.log (N : ℝ)) := by
      have h1 : Real.log 2 ≤ U * Real.log (N : ℝ) :=
        hlogN_ge.trans (le_mul_of_one_le_left hlogN_pos.le hU_ge1)
      calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (1 / Real.log 2) * (U * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one hlog2_pos.le)
    have hnum_le : (2 * μ_g * U + ν_g) * Real.log (N : ℝ) + K_c ≤
        (2 * μ_g + ν_g / 1 + K_c / Real.log 2) * (U * Real.log (N : ℝ)) := by
      linarith [show (2 * μ_g * U + ν_g) * Real.log (N : ℝ) =
        2 * μ_g * U * Real.log (N : ℝ) + ν_g * Real.log (N : ℝ) by ring]
    have hdiv_le : ((2 * μ_g * U + ν_g) * Real.log (N : ℝ) + K_c) / Real.log 2 ≤
        ((2 * μ_g + ν_g / 1 + K_c / Real.log 2) / Real.log 2) * (U * Real.log (N : ℝ)) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum_le hlog2_pos.le
    calc (S_t.card : ℝ)
        ≤ ((2 * μ_g * U + ν_g) * Real.log (N : ℝ) + K_c) / Real.log 2 + 1 := hcard_le
      _ ≤ ((2 * μ_g + ν_g / 1 + K_c / Real.log 2) / Real.log 2) * (U * Real.log (N : ℝ)) +
            (1 / Real.log 2) * (U * Real.log (N : ℝ)) := add_le_add hdiv_le hterm4
      _ ≤ C * (U * Real.log (N : ℝ)) := by
            dsimp [C]
            linarith [hU_logN_pos]

/-- **Theorem 1.6**: For real coefficients $a_n$, there exist constants
$T_0, U_0, \nu, C > 0$ such that for all non-zero $a \in \mathbb{C}$:
1. every $a$-value of $\zeta_N(s)$ on the critical line $\mathrm{Re}(s) = \delta/2$ with
   $\mathrm{Im}(s) \ge T_0$ is simple ($N \ge 1$);
2. for all $N \ge 2$, $T \ge T_0$, and $U \ge U_0 N^\nu$,
   $N_{a,0}(T, U) \le C U \log N$ with $C$ independent of $a$. -/
theorem critical_aValue_upper_bound (d : GeneralDirichletSeries) (hreal : d.IsRealCoeff) :
    ∃ T₀ U₀ ν C : ℝ, 0 < T₀ ∧ 0 < U₀ ∧ 0 < ν ∧ 0 < C ∧
      (∀ {N : ℕ}, 1 ≤ N → ∀ {a : ℂ}, a ≠ 0 → ∀ {t : ℝ}, T₀ ≤ t →
        d.zetaApprox N ((d.δ / 2 : ℝ) + (t : ℂ) * I) = a →
        analyticOrderNatAt (d.h N a) ((d.δ / 2 : ℝ) + (t : ℂ) * I) = 1) ∧
      (∀ {N : ℕ}, 2 ≤ N → ∀ {a : ℂ}, a ≠ 0 → ∀ {T U : ℝ},
        T₀ ≤ T → U₀ * (N : ℝ) ^ ν ≤ U →
          (d.aValueCriticalCount N a T U : ℝ) ≤ C * (U * Real.log (N : ℝ))) := by
  obtain ⟨T₁, hT₁, hsimp⟩ := d.critical_aValue_simple hreal
  obtain ⟨C_s, ν, hC_s, hν, hsum⟩ := d.exists_sum_log_lam_rpow_bound
  obtain ⟨T₂, U₀, C, hT₂, hU₀, hC, hbd⟩ :=
    d.exists_critical_aValue_bound_of_sum_log_bound hreal hC_s hν hsum
  refine ⟨max T₁ T₂, U₀, ν, C, lt_of_lt_of_le hT₁ (le_max_left _ _), hU₀, hν, hC, ?_, ?_⟩
  · intro N hN a ha t ht hzeta
    exact hsimp hN ha ((le_max_left T₁ T₂).trans ht) hzeta
  · intro N hN a ha T U hT hU
    exact hbd hN ha ((le_max_right T₁ T₂).trans hT) hU

end GeneralDirichletSeries

/-- **Remark 1.9** specialization of Theorem 1.6 to `riemannZetaSeries`: for every $\nu > 1/2$,
there exist $T_0, U_0, C > 0$ such that for all $N \ge 2$, $a \neq 0$, $T \ge T_0$, and
$U \ge U_0 N^\nu$, $N_{a,0}(T, U) \le C U \log N$. -/
theorem riemannZetaSeries_critical_of_one_half_lt_nu {ν : ℝ} (hν : 1 / 2 < ν) :
    ∃ T₀ U₀ C : ℝ, 0 < T₀ ∧ 0 < U₀ ∧ 0 < C ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {a : ℂ}, a ≠ 0 → ∀ {T U : ℝ},
        T₀ ≤ T → U₀ * (N : ℝ) ^ ν ≤ U →
          (riemannZetaSeries.aValueCriticalCount N a T U : ℝ) ≤ C * (U * Real.log (N : ℝ)) := by
  obtain ⟨C_s, hC_s, hsum⟩ := exists_riemannZetaSeries_sum_log_lam_le hν
  exact riemannZetaSeries.exists_critical_aValue_bound_of_sum_log_bound
    riemannZetaSeries_isRealCoeff hC_s (by linarith) hsum

end Papers.arxiv_2411_08364
