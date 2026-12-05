module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Combinatorics.SpectralGraph.NonBacktracking.ChebyshevPoly
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2406_17505.Joukowsky

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Decompositions of Holomorphic and Special Functions along Chebyshev-Type Polynomials

This module formalizes Section 6.1 ("Decompositions of holomorphic functions") of Yulin Gong,
Wenbo Li, and Shiping Liu, *Discrete trace formulas and holomorphic functional calculus for the
adjacency matrix of regular graphs* (`arXiv:2406.17505v3`):

1. **Taylor-to-Chebyshev coefficient bridge** (Lemma 6.1, `\ref{taylortocheby}`):
   * `hasSum_choose_mul_iteratedDeriv_chebyshevContourCoeff`: for $h$ holomorphic on $B(0, R)$
     ($R > 2$) with Taylor coefficients $b_n = h^{(n)}(0) / n!$,
     $a_{r,1}(h) = \sum_{k=0}^{\infty} \binom{2k+r}{k} b_{2k+r}$.
2. **Monomial power decompositions** (Lemma 6.2, `\ref{decompositionofpower}`):
   * `pow_eq_sum_eval_vietaLucas`, `pow_eq_sum_eval_vietaFibonacci`, and
     `pow_eq_sum_eval_serreChebyshev`.
3. **Logarithmic expansion** (Lemma 6.3, `\ref{logarithm}`):
   * `hasSum_neg_eval_vietaLucas_succ_div_mul_pow_log` and
     `hasSum_neg_eval_vietaLucas_div_mul_pow_log`: for $x = w + w^{-1}$ ($w \neq 0$) and
     $\|t\| < \min(\|w\|, \|w\|^{-1})$,
     $\log(1 - x t + t^2) = -\sum_{r=1}^{\infty} \frac{Y_r(x)}{r} t^r$.
4. **Exponential expansions in modified Bessel functions `Complex.besselI`** (Lemma 6.4,
   `\ref{exponential}`, and Remark 6.1):
   * `hasSum_exp_mul_eq_besselI_vietaLucas`, `hasSum_exp_mul_eq_besselI_vietaFibonacci`, and
     `hasSum_exp_mul_eq_besselI_serreChebyshev`.
   * Remark 6.1 Bessel identities `besselI_sub_besselI_add_two` and
     `hasSum_odd_mul_besselI_eq_mul_besselI`.
5. **Oscillatory wave expansions in Bessel functions `Complex.besselJ`** (Corollary 6.1,
   `\ref{wavechebyshev1}`–`\ref{wavechebyshevq}`):
   * `hasSum_exp_I_mul_eq_besselJ_vietaLucas`, `hasSum_exp_I_mul_eq_besselJ_vietaFibonacci`, and
     `hasSum_exp_I_mul_eq_besselJ_serreChebyshev`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open PaperLib PaperLib.Polynomial
open scoped Nat Real ENNReal

namespace Papers.arxiv_2406_17505

/-! ### 1. Taylor-to-Chebyshev coefficient bridge (Lemma 6.1) -/

private lemma two_pi_I_inv_mul_circleIntegral_zpow_one (m : ℤ) :
    (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, 1), ξ ^ m = if m = -1 then 1 else 0 := by
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  by_cases hm : m = -1
  · subst hm
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by simp
    have hint := circleIntegral.integral_sub_inv_of_mem_ball h0
    simp only [sub_zero, abs_one] at hint
    simp only [zpow_neg, zpow_one]
    rw [hint, inv_mul_cancel₀ h2piI]
    simp
  · have hint := circleIntegral.integral_sub_zpow_of_ne hm (0 : ℂ) (0 : ℂ) (1 : ℝ)
    simp only [sub_zero] at hint
    rw [hint, mul_zero]
    simp [hm]

private lemma circleIntegral_joukowsky_pow_mul_zpow (n r : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
      ∮ ξ in C(0, 1), (joukowsky ξ) ^ n * ξ ^ ((r : ℤ) - 1) =
    if r ≤ n ∧ (n - r) % 2 = 0 then ((n.choose ((n - r) / 2) : ℂ)) else 0 := by
  have hsum_fn : (fun ξ : ℂ ↦ (joukowsky ξ) ^ n * ξ ^ ((r : ℤ) - 1)) =
      fun ξ : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * (ξ ^ k * (ξ⁻¹) ^ (n - k) * ξ ^ ((r : ℤ) - 1)) := by
    ext ξ
    rw [joukowsky_def, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h0_not : (0 : ℂ) ∉ sphere (0 : ℂ) |(1 : ℝ)| := by simp
  have hint_k : ∀ k ∈ Finset.range (n + 1),
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ξ in C(0, 1), (n.choose k : ℂ) * (ξ ^ k * (ξ⁻¹) ^ (n - k) * ξ ^ ((r : ℤ) - 1)) =
      if 2 * k + r = n then (n.choose k : ℂ) else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [circleIntegral.integral_const_mul, ← mul_assoc, mul_comm _ (n.choose k : ℂ), mul_assoc]
    have hcongr : (∮ ξ in C(0, 1), ξ ^ k * (ξ⁻¹) ^ (n - k) * ξ ^ ((r : ℤ) - 1)) =
        ∮ ξ in C(0, 1), ξ ^ ((2 * (k : ℤ) - (n : ℤ) + (r : ℤ)) - 1) := by
      refine circleIntegral.integral_congr zero_le_one fun ξ hξ ↦ ?_
      have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (mem_sphere_zero_iff_norm.mp hξ ▸ one_ne_zero)
      rw [← zpow_natCast ξ k, inv_pow, ← zpow_natCast ξ (n - k), ← zpow_neg,
        ← zpow_add₀ hξ0, ← zpow_add₀ hξ0]
      congr 1
      omega
    rw [hcongr, two_pi_I_inv_mul_circleIntegral_zpow_one]
    have hexp_iff : (2 * (k : ℤ) - (n : ℤ) + (r : ℤ)) - 1 = -1 ↔ 2 * k + r = n := by omega
    by_cases hkr : 2 * k + r = n
    · have h1 : (if (2 * (k : ℤ) - (n : ℤ) + (r : ℤ)) - 1 = -1 then (1 : ℂ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun hne ↦ absurd (hexp_iff.mpr hkr) hne
      have h2 : (if 2 * k + r = n then (n.choose k : ℂ) else 0) = (n.choose k : ℂ) :=
        ite_eq_left_iff.mpr fun hne ↦ absurd hkr hne
      rw [h1, h2, mul_one]
    · have h1 : (if (2 * (k : ℤ) - (n : ℤ) + (r : ℤ)) - 1 = -1 then (1 : ℂ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun heq ↦ absurd (hexp_iff.mp heq) hkr
      have h2 : (if 2 * k + r = n then (n.choose k : ℂ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun heq ↦ absurd heq hkr
      rw [h1, h2, mul_zero]
  have hint_ci : ∀ k ∈ Finset.range (n + 1),
      CircleIntegrable
        (fun ξ : ℂ ↦ (n.choose k : ℂ) * (ξ ^ k * (ξ⁻¹) ^ (n - k) * ξ ^ ((r : ℤ) - 1))) 0 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 : CircleIntegrable (fun ξ : ℂ ↦ (1 : ℂ) * ξ ^ ((2 * (k : ℤ) - (n : ℤ) + (r : ℤ)) - 1))
        0 1 := by
      simpa [smul_eq_mul] using
        (circleIntegrable_const (1 : ℂ) 0 1).sub_zpow_smul
          ((2 * (k : ℤ) - (n : ℤ) + (r : ℤ)) - 1) h0_not
    refine (h1.const_mul (n.choose k : ℂ)).congr fun ξ _ ↦ ?_
    dsimp only
    have hξ0 : circleMap 0 1 ξ ≠ 0 := circleMap_ne_center one_ne_zero
    rw [one_mul, ← zpow_natCast _ k, inv_pow, ← zpow_natCast _ (n - k), ← zpow_neg,
      ← zpow_add₀ hξ0, ← zpow_add₀ hξ0]
    congr 2
    omega
  rw [hsum_fn, circleIntegral.integral_fun_sum hint_ci, Finset.mul_sum]
  rw [Finset.sum_congr rfl hint_k]
  by_cases hex : r ≤ n ∧ (n - r) % 2 = 0
  · set k : ℕ := (n - r) / 2
    have hnk : n = 2 * k + r := by dsimp [k]; omega
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hpos : (if r ≤ n ∧ (n - r) % 2 = 0 then (n.choose ((n - r) / 2) : ℂ) else 0) =
        (n.choose k : ℂ) :=
      ite_eq_left_iff.mpr fun hne ↦ absurd hex hne
    rw [hpos, Finset.sum_eq_single k]
    · exact ite_eq_left_iff.mpr fun hne ↦ absurd hnk.symm hne
    · intro j _ hjk
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega : j = k) hjk
    · intro hnot
      exact absurd hk_mem hnot
  · have hneg : (if r ≤ n ∧ (n - r) % 2 = 0 then (n.choose ((n - r) / 2) : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hex
    rw [hneg]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ite_eq_right_iff.mpr fun heq ↦ absurd ⟨by omega, by omega⟩ hex

private lemma norm_taylorCoeff_le_of_differentiableOn_ball {R r₀ : ℝ} (hr₀0 : 0 < r₀)
    (hr₀R : r₀ < R) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ≤ M / r₀ ^ n := by
  have hcl_sub : Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hr₀R
  have hcl : closure (Metric.ball (0 : ℂ) r₀) = Metric.closedBall 0 r₀ :=
    closure_ball (0 : ℂ) hr₀0.ne'
  have hdiff_cl : DiffContOnCl ℂ h (Metric.ball 0 r₀) :=
    ⟨(hh.mono hcl_sub).mono Metric.ball_subset_closedBall, hcl ▸ (hh.mono hcl_sub).continuousOn⟩
  have hsp_sub : Metric.sphere (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) R :=
    Metric.sphere_subset_closedBall.trans hcl_sub
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_sphere (0 : ℂ) r₀).exists_bound_of_continuousOn (hh.continuousOn.mono hsp_sub)
  set M : ℝ := max M₀ 0
  refine ⟨M, le_max_right _ _, fun n ↦ ?_⟩
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr₀0 hdiff_cl
    fun z hz ↦ (hM₀ z hz).trans (le_max_left M₀ 0)
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfact_pos]
  calc
    ‖iteratedDeriv n h 0‖ ≤ (n.factorial : ℝ) * M / r₀ ^ n := hcauchy
    _ = M / r₀ ^ n * (n.factorial : ℝ) := by ring

private lemma chebyshevContourCoeff_one_eq (h : ℂ → ℂ) (r : ℕ) :
    chebyshevContourCoeff 1 h r =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, 1), h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) := by
  rw [chebyshevContourCoeff_def]
  congr 1
  refine circleIntegral.circleIntegral_congr_codiscreteWithin ?_ one_ne_zero
  rw [abs_of_pos zero_lt_one]
  have hcod : ({(1 : ℂ), -1} : Set ℂ)ᶜ ∈ codiscreteWithin (sphere (0 : ℂ) 1) := by
    refine mem_codiscreteWithin.mpr fun x _ ↦ Filter.disjoint_iff.mpr ?_
    have hv : {(1 : ℂ), -1} ∈ 𝓟 (sphere (0 : ℂ) 1 \ ({(1 : ℂ), -1} : Set ℂ)ᶜ) :=
      Filter.mem_principal.mpr fun y hy ↦ by
        simp only [Set.mem_sdiff, mem_compl_iff, not_not] at hy; exact hy.2
    by_cases hx1 : x = 1
    · subst hx1
      have hneg : ({(-1 : ℂ)} : Set ℂ)ᶜ ∈ 𝓝 (1 : ℂ) :=
        isClosed_singleton.isOpen_compl.mem_nhds
          (by simp only [mem_compl_iff, mem_singleton_iff]; norm_num)
      refine ⟨_, Filter.inter_mem (nhdsWithin_le_nhds hneg) self_mem_nhdsWithin, _, hv, ?_⟩
      rw [Set.disjoint_left]
      intro y hy1 hy2
      simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_insert_iff] at hy1 hy2
      rcases hy2 with rfl | rfl <;> tauto
    · by_cases hx2 : x = -1
      · subst hx2
        have hpos : ({(1 : ℂ)} : Set ℂ)ᶜ ∈ 𝓝 (-1 : ℂ) :=
          isClosed_singleton.isOpen_compl.mem_nhds
            (by simp only [mem_compl_iff, mem_singleton_iff]; norm_num)
        refine ⟨_, Filter.inter_mem (nhdsWithin_le_nhds hpos) self_mem_nhdsWithin, _, hv, ?_⟩
        rw [Set.disjoint_left]
        intro y hy1 hy2
        simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_insert_iff] at hy1 hy2
        rcases hy2 with rfl | rfl <;> tauto
      · have hopen : IsOpen ({(1 : ℂ), -1} : Set ℂ)ᶜ :=
          (isClosed_singleton.union isClosed_singleton).isOpen_compl
        have hmem : ({(1 : ℂ), -1} : Set ℂ)ᶜ ∈ 𝓝 x := by
          refine hopen.mem_nhds ?_
          simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
          exact ⟨hx1, hx2⟩
        exact ⟨_, nhdsWithin_le_nhds hmem, _, hv, disjoint_compl_left⟩
  filter_upwards [hcod] with ξ hξ
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hξ
  have hne : 1 - ξ ^ 2 ≠ 0 := by
    intro h0
    have hsq : (ξ - 1) * (ξ + 1) = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact hξ.1 (sub_eq_zero.mp h1)
    · exact hξ.2 (add_eq_zero_iff_eq_neg.mp h2)
  rw [Polynomial.serreParamInv_one, one_mul, div_self hne, mul_one]

/-- **Lemma 6.1 (`\ref{taylortocheby}`)**: for $h : \mathbb{C} \to \mathbb{C}$ holomorphic on
$B(0, R)$ ($R > 2$) with Taylor coefficients $b_n(h) = h^{(n)}(0) / n!$,
$$a_{r,1}(h) = \sum_{k=0}^{\infty} \binom{2k+r}{k} b_{2k+r}(h).$$ -/
theorem hasSum_choose_mul_iteratedDeriv_chebyshevContourCoeff {R : ℝ} (hR : 2 < R)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) (r : ℕ) :
    HasSum
      (fun k : ℕ ↦
        ((2 * k + r).choose k : ℂ) *
          (iteratedDeriv (2 * k + r) h 0 / ((2 * k + r).factorial : ℂ)))
      (chebyshevContourCoeff 1 h r) := by
  let r₀ : ℝ := (2 + R) / 2
  have hr₀_gt2 : 2 < r₀ := by dsimp [r₀]; linarith
  have hr₀_ltR : r₀ < R := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  obtain ⟨M, hM0, hM⟩ := norm_taylorCoeff_le_of_differentiableOn_ball hr₀_pos hr₀_ltR hh
  let b : ℕ → ℂ := fun n ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
  let g : ℕ → ℂ → ℂ := fun n ξ ↦ b n * (joukowsky ξ) ^ n * ξ ^ ((r : ℤ) - 1)
  have hgeom_ratio : 2 / r₀ < 1 := (div_lt_one hr₀_pos).mpr hr₀_gt2
  have hgeom : Summable (fun n : ℕ ↦ M * (2 / r₀) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hgeom_ratio).mul_left M
  have hg_bound : ∀ n : ℕ, ∀ ξ ∈ sphere (0 : ℂ) 1, ‖g n ξ‖ ≤ M * (2 / r₀) ^ n := by
    intro n ξ hξ
    have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    have hj_le : ‖joukowsky ξ‖ ≤ 2 := by
      rw [joukowsky_def]
      calc
        ‖ξ + ξ⁻¹‖ ≤ ‖ξ‖ + ‖ξ⁻¹‖ := norm_add_le _ _
        _ = 1 + 1 := by rw [norm_inv, hξ1, inv_one]
        _ = 2 := by norm_num
    dsimp [g]
    rw [norm_mul, norm_mul, norm_pow, norm_zpow, hξ1, one_zpow, mul_one]
    calc
      ‖b n‖ * ‖joukowsky ξ‖ ^ n ≤ (M / r₀ ^ n) * 2 ^ n :=
        mul_le_mul (hM n) (pow_le_pow_left₀ (norm_nonneg _) hj_le n)
          (pow_nonneg (norm_nonneg _) n) (div_nonneg hM0 (pow_nonneg hr₀_pos.le n))
      _ = M * (2 ^ n / r₀ ^ n) := by ring
      _ = M * (2 / r₀) ^ n := by rw [← div_pow]
  have hg_cont : ∀ n : ℕ, ContinuousOn (g n) (sphere (0 : ℂ) 1) := by
    intro n
    have h0_not : ∀ ξ ∈ sphere (0 : ℂ) 1, ξ ≠ 0 := fun ξ hξ ↦
      norm_ne_zero_iff.mp (mem_sphere_zero_iff_norm.mp hξ ▸ one_ne_zero)
    refine (continuousOn_const.mul ((continuousOn_id.add
      (continuousOn_id.inv₀ h0_not)).pow n)).mul
      (ContinuousOn.zpow₀ continuousOn_id _ fun ξ hξ ↦ Or.inl (h0_not ξ hξ))
  have hsum_cont : ∀ N : ℕ,
      ContinuousOn (fun ξ ↦ ∑ n ∈ Finset.range N, g n ξ) (sphere (0 : ℂ) 1) := by
    intro N
    induction N with
    | zero => simpa using continuousOn_const
    | succ N ih =>
      have hadd : ContinuousOn (fun ξ ↦ (∑ n ∈ Finset.range N, g n ξ) + g N ξ)
          (sphere (0 : ℂ) 1) := ih.add (hg_cont N)
      simpa [Finset.sum_range_succ] using hadd
  have hunif := tendstoUniformlyOn_tsum_nat (s := sphere (0 : ℂ) 1) hgeom hg_bound
  have hint_lim := hunif.tendsto_circleIntegral_of_continuousOn zero_le_one
    (Eventually.of_forall hsum_cont)
  have htsum_eq : (∮ ξ in C(0, 1), ∑' n : ℕ, g n ξ) =
      ∮ ξ in C(0, 1), h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1) := by
    refine circleIntegral.integral_congr zero_le_one fun ξ hξ ↦ ?_
    have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    have hj_mem : joukowsky ξ ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, joukowsky_def]
      calc
        ‖ξ + ξ⁻¹‖ ≤ ‖ξ‖ + ‖ξ⁻¹‖ := norm_add_le _ _
        _ = 2 := by rw [norm_inv, hξ1, inv_one]; norm_num
        _ < R := hR
    have htaylor := Complex.hasSum_taylorSeries_on_ball hh hj_mem
    have hterm : HasSum (fun n : ℕ ↦ g n ξ) (h (joukowsky ξ) * ξ ^ ((r : ℤ) - 1)) := by
      refine (htaylor.mul_right (ξ ^ ((r : ℤ) - 1))).congr_fun fun n ↦ ?_
      dsimp [g, b]
      rw [sub_zero, div_eq_inv_mul]
      ring
    exact hterm.tsum_eq
  rw [htsum_eq] at hint_lim
  have hg_term : ∀ n : ℕ, (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, 1), g n ξ =
      b n * (if r ≤ n ∧ (n - r) % 2 = 0 then ((n.choose ((n - r) / 2) : ℂ)) else 0) := by
    intro n
    rw [← circleIntegral_joukowsky_pow_mul_zpow n r]
    have hconst : (∮ ξ in C(0, 1), g n ξ) =
        b n * ∮ ξ in C(0, 1), (joukowsky ξ) ^ n * ξ ^ ((r : ℤ) - 1) := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr zero_le_one fun ξ _ ↦ ?_
      dsimp [g]; ring
    rw [hconst]; ring
  have hsumm_norm : Summable (fun n : ℕ ↦
      ‖(2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, 1), g n ξ‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hgeom.mul_left (‖(2 * Real.pi * Complex.I)⁻¹‖ * (2 * Real.pi * 1)))
    rw [norm_mul]
    have hci := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := (1 : ℝ))
      zero_le_one (fun ξ hξ ↦ hg_bound n ξ (by simpa using hξ))
    calc
      ‖(2 * Real.pi * Complex.I)⁻¹‖ * ‖∮ ξ in C(0, 1), g n ξ‖
        ≤ ‖(2 * Real.pi * Complex.I)⁻¹‖ * (2 * Real.pi * 1 * (M * (2 / r₀) ^ n)) :=
          mul_le_mul_of_nonneg_left hci (norm_nonneg _)
      _ = ‖(2 * Real.pi * Complex.I)⁻¹‖ * (2 * Real.pi * 1) * (M * (2 / r₀) ^ n) := by ring
  have hsum_all : HasSum (fun n : ℕ ↦ (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, 1), g n ξ)
      (chebyshevContourCoeff 1 h r) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm]
    have hlim_all : Tendsto (fun N : ℕ ↦
        (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, 1), ∑ n ∈ Finset.range N, g n ξ) atTop
        (𝓝 (chebyshevContourCoeff 1 h r)) := by
      rw [chebyshevContourCoeff_one_eq]
      exact tendsto_const_nhds.mul hint_lim
    refine hlim_all.congr fun N ↦ ?_
    rw [circleIntegral.integral_fun_sum fun n _ ↦ (hg_cont n).circleIntegrable zero_le_one,
      Finset.mul_sum]
  let idx : ℕ → ℕ := fun k ↦ 2 * k + r
  have hidx_inj : Function.Injective idx := fun a b hab ↦ by dsimp [idx] at hab; omega
  have houtside : ∀ n ∉ Set.range idx,
      (2 * Real.pi * Complex.I)⁻¹ * ∮ ξ in C(0, 1), g n ξ = 0 := by
    intro n hn
    rw [hg_term]
    have hnot : ¬ (r ≤ n ∧ (n - r) % 2 = 0) := by
      rintro ⟨hrn, hmod⟩
      exact hn ⟨(n - r) / 2, by dsimp [idx]; omega⟩
    have hzero : (if r ≤ n ∧ (n - r) % 2 = 0 then (n.choose ((n - r) / 2) : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hnot
    rw [hzero, mul_zero]
  have hsum_reindex := (Function.Injective.hasSum_iff hidx_inj houtside).mpr hsum_all
  refine hsum_reindex.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hg_term (idx k)]
  have hpos :
      (if r ≤ idx k ∧ (idx k - r) % 2 = 0 then ((idx k).choose ((idx k - r) / 2) : ℂ) else 0) =
      ((2 * k + r).choose k : ℂ) := by
    have hcond : r ≤ idx k ∧ (idx k - r) % 2 = 0 := ⟨by dsimp [idx]; omega, by dsimp [idx]; omega⟩
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd hcond hne]
    dsimp [idx]
    rw [show (2 * k + r - r) / 2 = k by omega]
  rw [hpos]
  dsimp [idx, b]
  rw [mul_comm]

/-! ### 2. Decomposition of monomial powers (Lemma 6.2) -/

/-- **Lemma 6.2 (`\ref{decompositionofpower}`, Vieta–Lucas)**: for $n \in \mathbb{N}$ and
$x \in \mathbb{C}$, $x^n = \sum_{0 \le k \le n/2} \binom{n}{k} Y_{n-2k}(x)$. -/
theorem pow_eq_sum_eval_vietaLucas (n : ℕ) (x : ℂ) :
    x ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (n.choose k : ℂ) * (Polynomial.vietaLucas ℂ (n - 2 * k)).eval x :=
  Polynomial.pow_eq_sum_eval_vietaLucas n x

/-- **Lemma 6.2 (`\ref{decompositionofpower}`, Vieta–Fibonacci)**: for $n \in \mathbb{N}$ and
$x \in \mathbb{C}$,
$x^n = \sum_{0 \le k \le n/2} (\binom{n}{k} - \binom{n}{k-1}) X_{n-2k}(x)$. -/
theorem pow_eq_sum_eval_vietaFibonacci (n : ℕ) (x : ℂ) :
    x ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (Polynomial.ballotChooseDiff n k : ℂ) * (Polynomial.vietaFibonacci ℂ (n - 2 * k)).eval x :=
  Polynomial.pow_eq_sum_eval_vietaFibonacci n x

/-- **Lemma 6.2 (`\ref{decompositionofpower}`, parameterized Serre–Chebyshev)**: for
$q \in \mathbb{N}^\infty$, $n \in \mathbb{N}$, and $x \in \mathbb{C}$,
$x^n = \sum_{0 \le k \le n/2} (\sum_{m=0}^k q^{-(k-m)} (\binom{n}{m} - \binom{n}{m-1}))
X_{n-2k,q}(x)$. -/
theorem pow_eq_sum_eval_serreChebyshev (q : ℕ∞) (n : ℕ) (x : ℂ) :
    x ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (∑ m ∈ Finset.range (k + 1),
          Polynomial.serreParamInv ℂ q ^ (k - m) * (Polynomial.ballotChooseDiff n m : ℂ)) *
          (Polynomial.serreChebyshev ℂ q (n - 2 * k)).eval x :=
  Polynomial.pow_eq_sum_eval_serreChebyshev q n x

/-! ### 3. Decomposition of the logarithm (Lemma 6.3) -/

private lemma one_sub_add_inv_mul_add_sq_mem_slitPlane {w t : ℂ} (hw : w ≠ 0)
    (ht : ‖t‖ < min ‖w‖ ‖w‖⁻¹) :
    1 - (w + w⁻¹) * t + t ^ 2 ∈ Complex.slitPlane := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have ht1 : ‖t‖ < ‖w‖ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : ‖t‖ < ‖w‖⁻¹ := lt_of_lt_of_le ht (min_le_right _ _)
  let u₁ : ℂ := 1 - w * t
  let u₂ : ℂ := 1 - w⁻¹ * t
  have hu₁_re : 0 < u₁.re := by
    have hle : (w * t).re ≤ ‖w * t‖ := Complex.re_le_norm _
    have hlt : ‖w * t‖ < 1 := by
      rw [norm_mul]
      exact (mul_lt_mul_of_pos_left ht2 hw_pos).trans_eq (mul_inv_cancel₀ hw_pos.ne')
    dsimp [u₁]; linarith
  have hu₂_re : 0 < u₂.re := by
    have hle : (w⁻¹ * t).re ≤ ‖w⁻¹ * t‖ := Complex.re_le_norm _
    have hlt : ‖w⁻¹ * t‖ < 1 := by
      rw [norm_mul, norm_inv]
      exact (mul_lt_mul_of_pos_left ht1 (inv_pos.mpr hw_pos)).trans_eq (inv_mul_cancel₀ hw_pos.ne')
    dsimp [u₂]; linarith
  rw [Polynomial.one_sub_add_inv_mul_add_sq hw t]
  change u₁ * u₂ ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (u₁ * u₂).im = 0
  · refine Or.inl ?_
    simp only [Complex.mul_im] at him
    simp only [Complex.mul_re]
    have hprod : u₁.re * (u₁.re * u₂.re - u₁.im * u₂.im) =
        (u₁.re ^ 2 + u₁.im ^ 2) * u₂.re := by
      linear_combination -u₁.im * him
    have hpos : 0 < (u₁.re ^ 2 + u₁.im ^ 2) * u₂.re := by positivity
    exact pos_of_mul_pos_right (hprod ▸ hpos) hu₁_re.le
  · exact Or.inr him

/-- **Lemma 6.3 (`\ref{logarithm}`, shifted index)**: for $x = w + w^{-1}$ ($w \neq 0$) and
$\|t\| < \min(\|w\|, \|w\|^{-1})$,
$$\log(1 - x t + t^2) = -\sum_{r=0}^{\infty} \frac{Y_{r+1}(x)}{r + 1} t^{r+1}.$$
(Note the minus sign, correcting the sign typo in `Lemma \ref{logarithm}` of
`arXiv:2406.17505v3`.) -/
theorem hasSum_neg_eval_vietaLucas_succ_div_mul_pow_log {w t : ℂ} (hw : w ≠ 0)
    (ht : ‖t‖ < min ‖w‖ ‖w‖⁻¹) :
    HasSum
      (fun r : ℕ ↦
        -((Polynomial.vietaLucas ℂ (r + 1)).eval (w + w⁻¹) / ((r : ℂ) + 1)) * t ^ (r + 1))
      (Complex.log (1 - (w + w⁻¹) * t + t ^ 2)) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set ρ₀ : ℝ := min ‖w‖ ‖w‖⁻¹
  have hρ₀_pos : 0 < ρ₀ := lt_min hw_pos (inv_pos.mpr hw_pos)
  set ρ : ℝ := (‖t‖ + ρ₀) / 2
  have ht_lt_ρ : ‖t‖ < ρ := by dsimp [ρ]; linarith
  have hρ_lt_ρ₀ : ρ < ρ₀ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := (norm_nonneg t).trans_lt ht_lt_ρ
  set M : ℝ := max ‖w‖ ‖w‖⁻¹
  have hM_eq : M = ρ₀⁻¹ := by
    dsimp [M, ρ₀]
    rcases le_total ‖w‖ ‖w‖⁻¹ with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]
    · rw [max_eq_left hle, min_eq_right hle, inv_inv]
  have hM_pos : 0 < M := hM_eq ▸ inv_pos.mpr hρ₀_pos
  have hMρ_lt1 : M * ρ < 1 := by
    rw [hM_eq]
    exact (mul_lt_mul_of_pos_left hρ_lt_ρ₀ (inv_pos.mpr hρ₀_pos)).trans_eq
      (inv_mul_cancel₀ hρ₀_pos.ne')
  have hY_bound : ∀ m : ℕ, ‖(Polynomial.vietaLucas ℂ m).eval (w + w⁻¹)‖ ≤ (m + 1 : ℝ) * M ^ m := by
    intro m
    obtain ⟨u, hu1, hu_eq, hu_norm⟩ :
        ∃ u : ℂ, 1 ≤ ‖u‖ ∧ u + u⁻¹ = w + w⁻¹ ∧ ‖u‖ = M := by
      rcases le_or_gt 1 ‖w‖ with hw1 | hw1
      · exact ⟨w, hw1, rfl, (max_eq_left ((inv_le_one_of_one_le₀ hw1).trans hw1)).symm⟩
      · have hinv1 : 1 ≤ ‖w‖⁻¹ := (one_le_inv₀ hw_pos).mpr hw1.le
        exact ⟨w⁻¹, by simpa using hinv1, by rw [inv_inv, add_comm],
          by dsimp [M]; rw [norm_inv, max_eq_right (hw1.le.trans hinv1)]⟩
    rw [← hu_eq, ← hu_norm]
    have h1 : (Polynomial.vietaLucas ℂ m).eval (u + u⁻¹) =
        (Polynomial.serreChebyshev ℂ 1 m).eval (u + u⁻¹) := by
      rw [Polynomial.serreChebyshev_one_left]
    rw [h1]
    exact Polynomial.norm_eval_serreChebyshev_add_inv_le one_ne_zero m hu1
  let g : ℕ → ℂ → ℂ := fun r s ↦
    -((Polynomial.vietaLucas ℂ (r + 1)).eval (w + w⁻¹) / ((r : ℂ) + 1)) * s ^ (r + 1)
  let g' : ℕ → ℂ → ℂ := fun r s ↦
    -((Polynomial.vietaLucas ℂ (r + 1)).eval (w + w⁻¹)) * s ^ r
  let u : ℕ → ℝ := fun r ↦ M * (((r + 1 : ℕ) + 1 : ℝ) * (M * ρ) ^ r)
  have hu_summ : Summable u := by
    have hnorm : ‖M * ρ‖ < 1 := by
      rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM_pos.le hρ_pos.le)]
    have h1 : Summable (fun r : ℕ ↦ (r : ℝ) * (M * ρ) ^ r) := by
      simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
    have h2 : Summable (fun r : ℕ ↦ (2 : ℝ) * (M * ρ) ^ r) :=
      (summable_geometric_of_norm_lt_one hnorm).mul_left 2
    exact ((h1.add h2).congr fun r ↦ by push_cast; ring).mul_left M
  have hg_deriv : ∀ (r : ℕ) (s : ℂ), s ∈ Metric.ball (0 : ℂ) ρ →
      HasDerivAt (g r) (g' r s) s := by
    intro r s _
    dsimp [g, g']
    have hr1 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : r + 1 ≠ 0)
    have hpow : HasDerivAt (fun z : ℂ ↦ z ^ (r + 1)) (((r + 1 : ℕ) : ℂ) * s ^ r) s :=
      hasDerivAt_pow (r + 1) s
    refine (hpow.const_mul (-((Polynomial.vietaLucas ℂ (r + 1)).eval (w + w⁻¹) /
      ((r : ℂ) + 1)))).congr_deriv ?_
    push_cast
    field_simp [hr1]
  have hg'_bound : ∀ (r : ℕ) (s : ℂ), s ∈ Metric.ball (0 : ℂ) ρ → ‖g' r s‖ ≤ u r := by
    intro r s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    dsimp [g', u]
    rw [norm_mul, norm_neg, norm_pow]
    calc
      ‖(Polynomial.vietaLucas ℂ (r + 1)).eval (w + w⁻¹)‖ * ‖s‖ ^ r
        ≤ (((r + 1 : ℕ) + 1 : ℝ) * M ^ (r + 1)) * ρ ^ r :=
          mul_le_mul (hY_bound (r + 1)) (pow_le_pow_left₀ (norm_nonneg _) hs.le r)
            (pow_nonneg (norm_nonneg _) r) (by positivity)
      _ = M * (((r + 1 : ℕ) + 1 : ℝ) * (M * ρ) ^ r) := by
          rw [pow_succ', mul_pow]; ring
  have hg0_summ : Summable (fun r : ℕ ↦ g r 0) := by
    have heq : (fun r : ℕ ↦ g r 0) = fun _ ↦ (0 : ℂ) := by
      ext r; simp [g]
    rw [heq]; exact summable_zero
  let F : ℂ → ℂ := fun s ↦ Complex.log (1 - (w + w⁻¹) * s + s ^ 2) - ∑' r : ℕ, g r s
  have hF_deriv_zero : ∀ s ∈ Metric.ball (0 : ℂ) ρ, HasDerivAt F 0 s := by
    intro s hs
    have hs_lt : ‖s‖ < min ‖w‖ ‖w‖⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right] at hs
      exact hs.trans hρ_lt_ρ₀
    have hpoly : HasDerivAt (fun z : ℂ ↦ 1 - (w + w⁻¹) * z + z ^ 2) (-(w + w⁻¹) + 2 * s) s := by
      have h1 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - (w + w⁻¹) * z) (0 - (w + w⁻¹) * 1) s :=
        (hasDerivAt_const s (1 : ℂ)).sub ((hasDerivAt_id' s).const_mul (w + w⁻¹))
      have h2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (((2 : ℕ) : ℂ) * s ^ 1) s := hasDerivAt_pow 2 s
      refine (h1.add h2).congr_deriv ?_
      push_cast; ring
    have hlog := hpoly.clog (one_sub_add_inv_mul_add_sq_mem_slitPlane hw hs_lt)
    have hser := hasDerivAt_tsum_of_isPreconnected hu_summ isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected hg_deriv hg'_bound (Metric.mem_ball_self hρ_pos)
      hg0_summ hs
    have hden : 1 - (w + w⁻¹) * s + s ^ 2 ≠ 0 :=
      Polynomial.one_sub_add_inv_mul_add_sq_ne_zero hw hs_lt
    have hgen := Polynomial.hasSum_eval_serreChebyshev_add_inv_mul_pow 1 hw hs_lt
    simp only [Polynomial.serreChebyshev_one_left, Polynomial.serreParamInv_one, one_mul] at hgen
    have hgen_shift : HasSum (fun r : ℕ ↦ (Polynomial.vietaLucas ℂ (r + 1)).eval (w + w⁻¹) *
        s ^ (r + 1)) ((1 - s ^ 2) / (1 - (w + w⁻¹) * s + s ^ 2) - 1) := by
      have h0 := (hasSum_nat_add_iff' 1).mpr hgen
      simpa [Finset.sum_range_one] using h0
    have htsum_g' : (∑' r : ℕ, g' r s) = (-(w + w⁻¹) + 2 * s) / (1 - (w + w⁻¹) * s + s ^ 2) := by
      by_cases hs0 : s = 0
      · subst hs0
        have heq0 : (fun r : ℕ ↦ g' r 0) = fun r : ℕ ↦ if r = 0 then -(w + w⁻¹) else 0 := by
          ext r; cases r <;> simp [g']
        rw [heq0, tsum_ite_eq]; simp
      · have hmul_s : s * (∑' r : ℕ, g' r s) =
            s * ((-(w + w⁻¹) + 2 * s) / (1 - (w + w⁻¹) * s + s ^ 2)) := by
          have hrel : (fun r : ℕ ↦ s * g' r s) =
              fun r : ℕ ↦ -((Polynomial.vietaLucas ℂ (r + 1)).eval (w + w⁻¹) * s ^ (r + 1)) := by
            ext r; dsimp [g']; rw [pow_succ']; ring
          have hsum_s : HasSum (fun r : ℕ ↦ s * g' r s)
              (-((1 - s ^ 2) / (1 - (w + w⁻¹) * s + s ^ 2) - 1)) := by
            rw [hrel]; exact hgen_shift.neg
          rw [← tsum_mul_left, hsum_s.tsum_eq, div_sub_one hden, ← neg_div, ← mul_div_assoc]
          congr 1
          ring
        exact mul_left_cancel₀ hs0 hmul_s
    refine (hlog.sub hser).congr_deriv ?_
    rw [htsum_g', sub_self]
  have hF_const : F t = F 0 := by
    refine (convex_ball (0 : ℂ) ρ).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hF_deriv_zero s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_) (by rw [Metric.mem_ball, dist_zero_right]; exact ht_lt_ρ)
      (Metric.mem_ball_self hρ_pos)
    rw [(hF_deriv_zero s hs).differentiableAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hs)]
    ext
    simp [(hF_deriv_zero s hs).deriv]
  have hF0 : F 0 = 0 := by
    dsimp [F]
    have htsum0 : (∑' r : ℕ, g r 0) = 0 := by
      have heq : (fun r : ℕ ↦ g r 0) = fun _ ↦ (0 : ℂ) := by ext r; simp [g]
      rw [heq, tsum_zero]
    simp [htsum0]
  have hFt : Complex.log (1 - (w + w⁻¹) * t + t ^ 2) = ∑' r : ℕ, g r t :=
    sub_eq_zero.mp (hF_const.trans hF0)
  have hsumm_g : Summable (fun r : ℕ ↦ g r t) :=
    hu_summ.of_norm_bounded fun r ↦ ?_
  · rw [hFt]; exact hsumm_g.hasSum
  · dsimp [g, u]
    rw [norm_mul, norm_neg, norm_div, norm_pow]
    have hr1_ge1 : (1 : ℝ) ≤ ‖(r : ℂ) + 1‖ := by
      have hcast : ((r : ℂ) + 1) = ((r + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_natCast]
      exact_mod_cast (by omega : 1 ≤ r + 1)
    have hdiv_le : ‖(Polynomial.vietaLucas ℂ (r + 1)).eval (w + w⁻¹)‖ / ‖(r : ℂ) + 1‖ ≤
        ‖(Polynomial.vietaLucas ℂ (r + 1)).eval (w + w⁻¹)‖ :=
      div_le_self (norm_nonneg _) hr1_ge1
    calc
      ‖(Polynomial.vietaLucas ℂ (r + 1)).eval (w + w⁻¹)‖ / ‖(r : ℂ) + 1‖ * ‖t‖ ^ (r + 1)
        ≤ (((r + 1 : ℕ) + 1 : ℝ) * M ^ (r + 1)) * ρ ^ (r + 1) :=
          mul_le_mul (hdiv_le.trans (hY_bound (r + 1)))
            (pow_le_pow_left₀ (norm_nonneg _) ht_lt_ρ.le (r + 1))
            (pow_nonneg (norm_nonneg _) (r + 1)) (by positivity)
      _ ≤ (((r + 1 : ℕ) + 1 : ℝ) * M ^ (r + 1)) * ρ ^ r := by
          by_cases hρ1 : ρ ≤ 1
          · exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hρ_pos.le hρ1 (by omega)) (by positivity)
          · push Not at hρ1
            exfalso
            have hρ₀_le1 : ρ₀ ≤ 1 := by
              dsimp [ρ₀]
              rcases le_or_gt 1 ‖w‖ with hw1 | hw1
              · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ hw1)
              · exact (min_le_left _ _).trans hw1.le
            linarith
      _ = M * (((r + 1 : ℕ) + 1 : ℝ) * (M * ρ) ^ r) := by rw [pow_succ', mul_pow]; ring

/-- **Lemma 6.3 (`\ref{logarithm}`, natural-indexed)**: for $x = w + w^{-1}$ ($w \neq 0$) and
$\|t\| < \min(\|w\|, \|w\|^{-1})$,
$$\log(1 - x t + t^2) = -\sum_{r=1}^{\infty} \frac{Y_r(x)}{r} t^r.$$ -/
theorem hasSum_neg_eval_vietaLucas_div_mul_pow_log {w t : ℂ} (hw : w ≠ 0)
    (ht : ‖t‖ < min ‖w‖ ‖w‖⁻¹) :
    HasSum
      (fun r : ℕ ↦
        if r = 0 then 0 else -((Polynomial.vietaLucas ℂ r).eval (w + w⁻¹) / (r : ℂ)) * t ^ r)
      (Complex.log (1 - (w + w⁻¹) * t + t ^ 2)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, Nat.cast_add, Nat.cast_one]
  exact hasSum_neg_eval_vietaLucas_succ_div_mul_pow_log hw ht

/-! ### 4. Exponential decompositions in modified Bessel functions `Complex.besselI` (Lemma 6.4) -/

private lemma iteratedDeriv_exp_const_mul (z : ℂ) (m : ℕ) :
    iteratedDeriv m (fun w : ℂ ↦ Complex.exp (z * w)) 0 = z ^ m := by
  have hfun : ∀ k : ℕ, iteratedDeriv k (fun w : ℂ ↦ Complex.exp (z * w)) =
      fun w : ℂ ↦ z ^ k * Complex.exp (z * w) := by
    intro k
    induction k with
    | zero => ext w; simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext w
      have hd : HasDerivAt (fun u : ℂ ↦ z ^ k * Complex.exp (z * u))
          (z ^ (k + 1) * Complex.exp (z * w)) w := by
        have h1 : HasDerivAt (fun u : ℂ ↦ z * u) z w := by
          simpa using (hasDerivAt_id' w).const_mul z
        refine ((Complex.hasDerivAt_exp (z * w)).comp w h1 |>.const_mul (z ^ k)).congr_deriv ?_
        rw [pow_succ']; ring
      exact hd.deriv
  rw [hfun m]
  simp

private lemma chebyshevContourCoeff_one_exp_const_mul (z : ℂ) (n : ℕ) :
    chebyshevContourCoeff 1 (fun w : ℂ ↦ Complex.exp (z * w)) n = Complex.besselI n (2 * z) := by
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (z * w)) (Metric.ball 0 3) := by
    fun_prop
  have h1 := hasSum_choose_mul_iteratedDeriv_chebyshevContourCoeff (by norm_num : (2 : ℝ) < 3)
    hdiff n
  have h2 := Complex.hasSum_besselI_natCast n (2 * z)
  have heq : (fun k : ℕ ↦
      ((2 * k + n).choose k : ℂ) *
        (iteratedDeriv (2 * k + n) (fun w : ℂ ↦ Complex.exp (z * w)) 0 /
          ((2 * k + n).factorial : ℂ))) =
      fun k : ℕ ↦ (2 * z / 2) ^ (2 * k + n) / (k.factorial * (k + n).factorial) := by
    ext k
    rw [iteratedDeriv_exp_const_mul, mul_div_cancel_left₀ _ two_ne_zero]
    have hchoose : (((2 * k + n).choose k : ℂ)) * (k.factorial : ℂ) * ((k + n).factorial : ℂ) =
        ((2 * k + n).factorial : ℂ) := by
      have hnat :
          (2 * k + n).choose k * k.factorial * (k + n).factorial = (2 * k + n).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + n by omega)
        rw [show 2 * k + n - k = k + n by omega] at h
        exact h
      exact_mod_cast hnat
    have hfact1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfact2 : ((k + n).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + n))
    have hfact3 : ((2 * k + n).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k + n))
    field_simp [hfact1, hfact2, hfact3]
    linear_combination z ^ (2 * k + n) * hchoose
  rw [heq] at h1
  exact h1.unique h2

private lemma mem_joukowskyEllipse_two_mul_add_three (x : ℂ) :
    x ∈ joukowskyEllipse (2 * ‖x‖ + 3) := by
  set R : ℝ := 2 * ‖x‖ + 3
  have hR : 3 ≤ R := by dsimp [R]; linarith [norm_nonneg x]
  have hR_pos : 0 < R := by linarith
  have ha : 2 * (‖x‖ + 1) ≤ R + R⁻¹ := by dsimp [R]; linarith [inv_pos.mpr hR_pos]
  have hb : 2 * (‖x‖ + 1) ≤ R - R⁻¹ := by
    have hinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    dsimp [R]; linarith
  rw [mem_joukowskyEllipse_iff]
  have hre : x.re ^ 2 ≤ (‖x‖ + 1) ^ 2 := by
    have h1 : |x.re| ≤ ‖x‖ + 1 := (Complex.abs_re_le_norm x).trans (by linarith)
    rw [← sq_abs x.re]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have him : x.im ^ 2 ≤ (‖x‖ + 1) ^ 2 := by
    have h1 : |x.im| ≤ ‖x‖ + 1 := (Complex.abs_im_le_norm x).trans (by linarith)
    rw [← sq_abs x.im]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hnn : 0 ≤ ‖x‖ + 1 := by positivity
  have ha_sq : 4 * (‖x‖ + 1) ^ 2 ≤ (R + R⁻¹) ^ 2 := by nlinarith
  have hb_sq : 4 * (‖x‖ + 1) ^ 2 ≤ (R - R⁻¹) ^ 2 := by nlinarith
  have ha_pos : 0 < (R + R⁻¹) ^ 2 := by positivity
  have hb_pos : 0 < (R - R⁻¹) ^ 2 := by nlinarith
  have h1 : x.re ^ 2 / (R + R⁻¹) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h2 : x.im ^ 2 / (R - R⁻¹) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  linarith

private lemma circleIntegrable_exp_mul_joukowsky (z : ℂ) :
    CircleIntegrable (fun ξ : ℂ ↦ Complex.exp (z * joukowsky ξ)) 0 1 := by
  have h0_not : ∀ ξ ∈ sphere (0 : ℂ) 1, ξ ≠ 0 := fun ξ hξ ↦
    norm_ne_zero_iff.mp (mem_sphere_zero_iff_norm.mp hξ ▸ one_ne_zero)
  have hcont : ContinuousOn (fun ξ : ℂ ↦ Complex.exp (z * joukowsky ξ)) (sphere (0 : ℂ) 1) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.add (continuousOn_id.inv₀ h0_not)))
  exact hcont.circleIntegrable zero_le_one

/-- **Lemma 6.4 (`\ref{exponential}`, `\ref{exponentialChebyshev1}`)**:
for all $z, x \in \mathbb{C}$,
$$e^{zx} = \sum_{n=0}^{\infty} I_n(2z) Y_n(x).$$ -/
theorem hasSum_exp_mul_eq_besselI_vietaLucas (z x : ℂ) :
    HasSum (fun n : ℕ ↦ Complex.besselI n (2 * z) * (Polynomial.vietaLucas ℂ n).eval x)
      (Complex.exp (z * x)) := by
  set R : ℝ := 2 * ‖x‖ + 3
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg x]
  have hR_ne1 : R ≠ 1 := by dsimp [R]; linarith [norm_nonneg x]
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (z * w)) (joukowskyEllipse R) := by
    fun_prop
  have hexp := hasSum_chebyshevContourCoeff_mul_serreChebyshev hR_pos hR_ne1 hdiff 1
    (mem_joukowskyEllipse_two_mul_add_three x)
  refine hexp.congr_fun fun n ↦ ?_
  rw [chebyshevContourCoeff_one_exp_const_mul, Polynomial.serreChebyshev_one_left]

/-- **Remark 6.1 (contiguous Bessel identity)**: for all $n \in \mathbb{N}$ and $z \in \mathbb{C}$,
$$z (I_n(z) - I_{n+2}(z)) = 2 (n + 1) I_{n+1}(z).$$ -/
theorem besselI_sub_besselI_add_two (n : ℕ) (z : ℂ) :
    z * (Complex.besselI n z - Complex.besselI (n + 2) z) =
      2 * ((n : ℂ) + 1) * Complex.besselI (n + 1) z := by
  have h := Complex.two_mul_self_mul_besselI ((n : ℂ) + 1) z
  have hsub : ((n : ℂ) + 1) - 1 = (n : ℂ) := by ring
  have hadd : ((n : ℂ) + 1) + 1 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
  have hmid : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hsub, hadd, hmid] at h
  push_cast at h ⊢
  exact h.symm

/-- **Remark 6.1 (Vieta–Fibonacci difference expansion)**: for all $z, x \in \mathbb{C}$,
$$e^{zx} = \sum_{n=0}^{\infty} (I_n(2z) - I_{n+2}(2z)) X_n(x).$$ -/
theorem hasSum_exp_mul_eq_besselI_sub_vietaFibonacci (z x : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (Complex.besselI n (2 * z) - Complex.besselI (n + 2) (2 * z)) *
          (Polynomial.vietaFibonacci ℂ n).eval x)
      (Complex.exp (z * x)) := by
  set R : ℝ := 2 * ‖x‖ + 3
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg x]
  have hR_ne1 : R ≠ 1 := by dsimp [R]; linarith [norm_nonneg x]
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (z * w)) (joukowskyEllipse R) := by
    fun_prop
  have hexp := hasSum_chebyshevContourCoeff_mul_serreChebyshev hR_pos hR_ne1 hdiff ⊤
    (mem_joukowskyEllipse_two_mul_add_three x)
  refine hexp.congr_fun fun n ↦ ?_
  rw [chebyshevContourCoeff_top_eq_sub (circleIntegrable_exp_mul_joukowsky z),
    chebyshevContourCoeff_one_exp_const_mul, chebyshevContourCoeff_one_exp_const_mul,
    Polynomial.serreChebyshev_top_left]
  push_cast
  rfl

/-- **Lemma 6.4 (`\ref{exponential}`, `\ref{exponentialChebyshev2}`)**:
for all $z, x \in \mathbb{C}$,
$$z e^{zx} = \sum_{n=0}^{\infty} (n + 1) I_{n+1}(2z) X_n(x).$$ -/
theorem hasSum_exp_mul_eq_besselI_vietaFibonacci (z x : ℂ) :
    HasSum
      (fun n : ℕ ↦
        ((n : ℂ) + 1) * Complex.besselI (n + 1) (2 * z) *
          (Polynomial.vietaFibonacci ℂ n).eval x)
      (z * Complex.exp (z * x)) := by
  refine ((hasSum_exp_mul_eq_besselI_sub_vietaFibonacci z x).mul_left z).congr_fun fun n ↦ ?_
  have hrec := besselI_sub_besselI_add_two n (2 * z)
  have hhalf : z * (Complex.besselI n (2 * z) - Complex.besselI (n + 2) (2 * z)) =
      ((n : ℂ) + 1) * Complex.besselI (n + 1) (2 * z) := by
    linear_combination (1 / 2 : ℂ) * hrec
  rw [← mul_assoc, hhalf]

/-- Divided form of `hasSum_exp_mul_eq_besselI_vietaFibonacci` for $z \neq 0$. -/
theorem hasSum_exp_mul_eq_besselI_vietaFibonacci_of_ne_zero {z : ℂ} (hz : z ≠ 0) (x : ℂ) :
    HasSum
      (fun n : ℕ ↦
        z⁻¹ * (((n : ℂ) + 1) * Complex.besselI (n + 1) (2 * z) *
          (Polynomial.vietaFibonacci ℂ n).eval x))
      (Complex.exp (z * x)) := by
  simpa [inv_mul_cancel_left₀ hz] using (hasSum_exp_mul_eq_besselI_vietaFibonacci z x).mul_left z⁻¹

/-- **Remark 6.1 (series identity for `Complex.besselI`)**: for all $n \in \mathbb{N}$ and
$z \in \mathbb{C}$,
$$z I_n(2z) = \sum_{k=0}^{\infty} (n + 2k + 1) I_{n + 2k + 1}(2z).$$
(Note: Remark 6.1 of `arXiv:2406.17505v3` wrote $z I_n(z)$ as a typo for $z I_n(2z)$.) -/
theorem hasSum_odd_mul_besselI_eq_mul_besselI (n : ℕ) (z : ℂ) :
    HasSum
      (fun k : ℕ ↦ ((n : ℂ) + 2 * (k : ℂ) + 1) * Complex.besselI (n + 2 * k + 1) (2 * z))
      (z * Complex.besselI n (2 * z)) := by
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (z * w)) (joukowskyEllipse 2) := by
    fun_prop
  have hprop := (hasSum_chebyshevContourCoeff_natCast (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1) hdiff (q := 1) le_rfl n).mul_left z
  simp only [Nat.cast_one, chebyshevContourCoeff_one_exp_const_mul] at hprop
  refine hprop.congr_fun fun k ↦ ?_
  rw [chebyshevContourCoeff_top_eq_sub (circleIntegrable_exp_mul_joukowsky z),
    chebyshevContourCoeff_one_exp_const_mul, chebyshevContourCoeff_one_exp_const_mul]
  simp only [inv_one, one_pow, one_mul]
  have hrec := besselI_sub_besselI_add_two (n + 2 * k) (2 * z)
  have hcast : (((n + 2 * k : ℕ) : ℂ) + 1) = (n : ℂ) + 2 * (k : ℂ) + 1 := by push_cast; ring
  rw [hcast] at hrec
  push_cast at hrec ⊢
  linear_combination -(1 / 2 : ℂ) * hrec

/-- **Lemma 6.4 (`\ref{exponential}`, `\ref{exponentialChebyshevq}`)**:
for $q \in \mathbb{N}$ ($1 \le q$) and $z, x \in \mathbb{C}$,
$$z e^{zx} = \sum_{n=0}^{\infty} \left(\sum_{k=0}^{\infty} q^{-k} (n + 2k + 1)
I_{n + 2k + 1}(2z)\right) X_{n,q}(x).$$ -/
theorem hasSum_exp_mul_eq_besselI_serreChebyshev {q : ℕ} (hq : 1 ≤ q) (z x : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (∑' k : ℕ,
          ((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
            Complex.besselI (n + 2 * k + 1) (2 * z)) *
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval x)
      (z * Complex.exp (z * x)) := by
  set R : ℝ := 2 * ‖x‖ + 3
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg x]
  have hR_ne1 : R ≠ 1 := by dsimp [R]; linarith [norm_nonneg x]
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (z * w)) (joukowskyEllipse R) := by
    fun_prop
  have hexp := (hasSum_chebyshevContourCoeff_mul_serreChebyshev hR_pos hR_ne1 hdiff (q : ℕ∞)
    (mem_joukowskyEllipse_two_mul_add_three x)).mul_left z
  refine hexp.congr_fun fun n ↦ ?_
  have hcoeff := (hasSum_chebyshevContourCoeff_natCast hR_pos hR_ne1 hdiff hq n).mul_left z
  have hterm_k : ∀ k : ℕ,
      z * (((q : ℂ)⁻¹) ^ k * chebyshevContourCoeff ⊤ (fun w : ℂ ↦ Complex.exp (z * w))
        (n + 2 * k)) =
      ((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) * Complex.besselI (n + 2 * k + 1) (2 * z) := by
    intro k
    rw [chebyshevContourCoeff_top_eq_sub (circleIntegrable_exp_mul_joukowsky z),
      chebyshevContourCoeff_one_exp_const_mul, chebyshevContourCoeff_one_exp_const_mul]
    have hrec := besselI_sub_besselI_add_two (n + 2 * k) (2 * z)
    have hcast : (((n + 2 * k : ℕ) : ℂ) + 1) = (n : ℂ) + 2 * (k : ℂ) + 1 := by push_cast; ring
    rw [hcast] at hrec
    push_cast at hrec ⊢
    linear_combination (1 / 2 : ℂ) * ((q : ℂ)⁻¹) ^ k * hrec
  have hcoeff' := hcoeff.congr_fun fun k ↦ (hterm_k k).symm
  rw [← mul_assoc, ← hcoeff'.tsum_eq]

/-- Divided form of `hasSum_exp_mul_eq_besselI_serreChebyshev` for $z \neq 0$. -/
theorem hasSum_exp_mul_eq_besselI_serreChebyshev_of_ne_zero {q : ℕ} (hq : 1 ≤ q)
    {z : ℂ} (hz : z ≠ 0) (x : ℂ) :
    HasSum
      (fun n : ℕ ↦
        z⁻¹ * ((∑' k : ℕ,
          ((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
            Complex.besselI (n + 2 * k + 1) (2 * z)) *
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval x))
      (Complex.exp (z * x)) := by
  simpa [inv_mul_cancel_left₀ hz] using
    (hasSum_exp_mul_eq_besselI_serreChebyshev hq z x).mul_left z⁻¹

/-! ### 5. Oscillatory wave decompositions in Bessel functions `Complex.besselJ` (Corollary 6.1) -/

/-- Relationship $I_n(i w) = i^n J_n(w)$ between `Complex.besselI` and `Complex.besselJ` at
natural order $n \in \mathbb{N}$. -/
theorem besselI_I_mul_natCast (n : ℕ) (w : ℂ) :
    Complex.besselI n (Complex.I * w) = Complex.I ^ n * Complex.besselJ n w := by
  have hI := Complex.hasSum_besselI_natCast n (Complex.I * w)
  have hJ := (Complex.hasSum_besselJ_natCast n w).mul_left (Complex.I ^ n)
  have heq : (fun j : ℕ ↦
      Complex.I ^ n * ((-1 : ℂ) ^ j * (w / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial))) =
      fun j : ℕ ↦ (Complex.I * w / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial) := by
    ext j
    have hpow : (Complex.I * w / 2) ^ (2 * j + n) =
        Complex.I ^ n * ((-1 : ℂ) ^ j * (w / 2) ^ (2 * j + n)) := by
      rw [mul_div_assoc, mul_pow, pow_add, pow_mul, Complex.I_sq]
      ring
    rw [hpow]
    ring
  rw [heq] at hJ
  exact hI.unique hJ

/-- **Corollary 6.1 (`\ref{wavechebyshev1}`)**: for all $z, x \in \mathbb{C}$,
$$e^{izx} = \sum_{n=0}^{\infty} i^n J_n(2z) Y_n(x).$$ -/
theorem hasSum_exp_I_mul_eq_besselJ_vietaLucas (z x : ℂ) :
    HasSum
      (fun n : ℕ ↦ Complex.I ^ n * Complex.besselJ n (2 * z) * (Polynomial.vietaLucas ℂ n).eval x)
      (Complex.exp (Complex.I * z * x)) := by
  refine (hasSum_exp_mul_eq_besselI_vietaLucas (Complex.I * z) x).congr_fun fun n ↦ ?_
  rw [show 2 * (Complex.I * z) = Complex.I * (2 * z) by ring, besselI_I_mul_natCast]

/-- **Corollary 6.1 (`\ref{wavechebyshev2}`)**: for all $z, x \in \mathbb{C}$,
$$z e^{izx} = \sum_{n=0}^{\infty} (n + 1) i^{n} J_{n+1}(2z) X_n(x).$$
(Note: `\eqref{wavechebyshev2}` (`main.tex:927`) of `arXiv:2406.17505v3` omitted the $1/i$ factor
when dividing $i z e^{izx} = \sum (n+1) i^{n+1} J_{n+1}(2z) X_n(x)$ by $i$.) -/
theorem hasSum_exp_I_mul_eq_besselJ_vietaFibonacci (z x : ℂ) :
    HasSum
      (fun n : ℕ ↦
        ((n : ℂ) + 1) * Complex.I ^ n * Complex.besselJ (n + 1) (2 * z) *
          (Polynomial.vietaFibonacci ℂ n).eval x)
      (z * Complex.exp (Complex.I * z * x)) := by
  have h := (hasSum_exp_mul_eq_besselI_vietaFibonacci (Complex.I * z) x).mul_left (-Complex.I)
  have hlhs : -Complex.I * (Complex.I * z * Complex.exp (Complex.I * z * x)) =
      z * Complex.exp (Complex.I * z * x) := by
    linear_combination -z * Complex.exp (Complex.I * z * x) * Complex.I_sq
  rw [hlhs] at h
  refine h.congr_fun fun n ↦ ?_
  have hI_term : Complex.besselI ((n : ℂ) + 1) (2 * (Complex.I * z)) =
      Complex.I ^ n * Complex.I * Complex.besselJ ((n : ℂ) + 1) (2 * z) := by
    have h1 := besselI_I_mul_natCast (n + 1) (2 * z)
    push_cast at h1
    rw [show 2 * (Complex.I * z) = Complex.I * (2 * z) by ring, h1, pow_succ]
  rw [hI_term]
  have hI2 : -Complex.I * (Complex.I ^ n * Complex.I) = Complex.I ^ n := by
    linear_combination -Complex.I ^ n * Complex.I_sq
  symm
  calc
    -Complex.I *
        (((n : ℂ) + 1) * (Complex.I ^ n * Complex.I * Complex.besselJ ((n : ℂ) + 1) (2 * z)) *
          (Polynomial.vietaFibonacci ℂ n).eval x)
      = (-Complex.I * (Complex.I ^ n * Complex.I)) * ((n : ℂ) + 1) *
          Complex.besselJ ((n : ℂ) + 1) (2 * z) * (Polynomial.vietaFibonacci ℂ n).eval x := by ring
    _ = ((n : ℂ) + 1) * Complex.I ^ n * Complex.besselJ ((n : ℂ) + 1) (2 * z) *
          (Polynomial.vietaFibonacci ℂ n).eval x := by rw [hI2]; ring

/-- Divided form of `hasSum_exp_I_mul_eq_besselJ_vietaFibonacci` for $z \neq 0$. -/
theorem hasSum_exp_I_mul_eq_besselJ_vietaFibonacci_of_ne_zero {z : ℂ} (hz : z ≠ 0) (x : ℂ) :
    HasSum
      (fun n : ℕ ↦
        z⁻¹ * (((n : ℂ) + 1) * Complex.I ^ n * Complex.besselJ (n + 1) (2 * z) *
          (Polynomial.vietaFibonacci ℂ n).eval x))
      (Complex.exp (Complex.I * z * x)) := by
  simpa [inv_mul_cancel_left₀ hz] using
    (hasSum_exp_I_mul_eq_besselJ_vietaFibonacci z x).mul_left z⁻¹

/-- **Corollary 6.1 (`\ref{wavechebyshevq}`)**: for $q \in \mathbb{N}$ ($1 \le q$) and
$z, x \in \mathbb{C}$,
$$z e^{izx} = \sum_{n=0}^{\infty} \left(\sum_{k=0}^{\infty} i^{n + 2k} q^{-k}
(n + 2k + 1) J_{n + 2k + 1}(2z)\right) X_{n,q}(x).$$
(Note: `\eqref{wavechebyshevq}` (`main.tex:931`) of `arXiv:2406.17505v3` wrote $(-i)^{n+2k+1}$ as
a typo for $i^{n+2k}$.) -/
theorem hasSum_exp_I_mul_eq_besselJ_serreChebyshev {q : ℕ} (hq : 1 ≤ q) (z x : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (∑' k : ℕ,
          Complex.I ^ (n + 2 * k) * ((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
            Complex.besselJ (n + 2 * k + 1) (2 * z)) *
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval x)
      (z * Complex.exp (Complex.I * z * x)) := by
  have h := (hasSum_exp_mul_eq_besselI_serreChebyshev hq (Complex.I * z) x).mul_left (-Complex.I)
  have hlhs : -Complex.I * (Complex.I * z * Complex.exp (Complex.I * z * x)) =
      z * Complex.exp (Complex.I * z * x) := by
    linear_combination -z * Complex.exp (Complex.I * z * x) * Complex.I_sq
  rw [hlhs] at h
  refine h.congr_fun fun n ↦ ?_
  have htsum_mul :
      -Complex.I * ((∑' k : ℕ,
        ((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
          Complex.besselI (n + 2 * k + 1) (2 * (Complex.I * z))) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval x) =
      (∑' k : ℕ,
        -Complex.I * (((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
          Complex.besselI (n + 2 * k + 1) (2 * (Complex.I * z)))) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval x := by
    rw [← mul_assoc, tsum_mul_left]
  rw [htsum_mul]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hI_term : Complex.besselI ((n : ℂ) + 2 * (k : ℂ) + 1) (2 * (Complex.I * z)) =
      Complex.I ^ (n + 2 * k) * Complex.I *
        Complex.besselJ ((n : ℂ) + 2 * (k : ℂ) + 1) (2 * z) := by
    have h1 := besselI_I_mul_natCast (n + 2 * k + 1) (2 * z)
    push_cast at h1
    rw [show 2 * (Complex.I * z) = Complex.I * (2 * z) by ring, h1, pow_succ]
  rw [hI_term]
  have hI2 : -Complex.I * (Complex.I ^ (n + 2 * k) * Complex.I) = Complex.I ^ (n + 2 * k) := by
    linear_combination -Complex.I ^ (n + 2 * k) * Complex.I_sq
  symm
  calc
    -Complex.I *
        (((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
          (Complex.I ^ (n + 2 * k) * Complex.I *
            Complex.besselJ ((n : ℂ) + 2 * (k : ℂ) + 1) (2 * z)))
      = (-Complex.I * (Complex.I ^ (n + 2 * k) * Complex.I)) * ((q : ℂ)⁻¹) ^ k *
          ((n : ℂ) + 2 * (k : ℂ) + 1) *
          Complex.besselJ ((n : ℂ) + 2 * (k : ℂ) + 1) (2 * z) := by ring
    _ = Complex.I ^ (n + 2 * k) * ((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
          Complex.besselJ ((n : ℂ) + 2 * (k : ℂ) + 1) (2 * z) := by rw [hI2]

/-- Divided form of `hasSum_exp_I_mul_eq_besselJ_serreChebyshev` for $z \neq 0$. -/
theorem hasSum_exp_I_mul_eq_besselJ_serreChebyshev_of_ne_zero {q : ℕ} (hq : 1 ≤ q)
    {z : ℂ} (hz : z ≠ 0) (x : ℂ) :
    HasSum
      (fun n : ℕ ↦
        z⁻¹ * ((∑' k : ℕ,
          Complex.I ^ (n + 2 * k) * ((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
            Complex.besselJ (n + 2 * k + 1) (2 * z)) *
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval x))
      (Complex.exp (Complex.I * z * x)) := by
  simpa [inv_mul_cancel_left₀ hz] using
    (hasSum_exp_I_mul_eq_besselJ_serreChebyshev hq z x).mul_left z⁻¹


/-! ### 6. Printed source-discrepancy counterexamples (Section 6.1) -/

/-- Counterexample showing why `Lemma \ref{logarithm}` (`main.tex:857, 869` of
`arXiv:2406.17505v3`) requires a minus sign even for $\|t\| < \delta$: at $x = 0$ and
$t = \min(\delta / 2, 1 / 3)$, the printed series sums to $-\log(1 + t^2) \neq \log(1 + t^2)$. -/
theorem logarithm_printed_positive_sign_false :
    ¬ ∀ (x : ℂ), ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, ‖t‖ < δ →
      Complex.log (1 - x * t + t ^ 2) =
        ∑' r : ℕ, if r = 0 then 0 else
          ((Polynomial.vietaLucas ℂ r).eval x / (r : ℂ)) * t ^ r := by
  intro h
  obtain ⟨δ, hδ_pos, hδ⟩ := h 0
  let t₀ : ℝ := min (δ / 2) (1 / 3)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) (by norm_num)
  have ht₀_lt_δ : ‖(t₀ : ℂ)‖ < δ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have ht₀_lt_min : ‖(t₀ : ℂ)‖ < min ‖Complex.I‖ ‖Complex.I‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀_pos, Complex.norm_I, inv_one,
      min_self]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h0 := hδ (t₀ : ℂ) ht₀_lt_δ
  have htrue := hasSum_neg_eval_vietaLucas_div_mul_pow_log Complex.I_ne_zero ht₀_lt_min
  have hI_add : Complex.I + Complex.I⁻¹ = 0 := by
    rw [Complex.inv_I]; ring
  rw [hI_add] at htrue
  have hneg :
      HasSum
        (fun r : ℕ ↦
          if r = 0 then 0
          else ((Polynomial.vietaLucas ℂ r).eval 0 / (r : ℂ)) * (t₀ : ℂ) ^ r)
        (-Complex.log (1 - 0 * (t₀ : ℂ) + (t₀ : ℂ) ^ 2)) := by
    refine htrue.neg.congr_fun fun r ↦ ?_
    by_cases hr : r = 0 <;> simp [hr]
  rw [hneg.tsum_eq] at h0
  have hre := congrArg Complex.re h0
  have hval : (1 - 0 * (t₀ : ℂ) + (t₀ : ℂ) ^ 2) = (((1 + t₀ ^ 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hval, Complex.neg_re, Complex.log_ofReal_re] at hre
  have hpos : 0 < Real.log (1 + t₀ ^ 2) := Real.log_pos (by nlinarith [sq_pos_of_pos ht₀_pos])
  linarith

/-- Counterexample showing the typo `I_{n+2}(2)` for `I_{n+2}(z)` in `Remark 6.1`
(Eq. `\eqref{Besselproperty}` of `arXiv:2406.17505v3`) at $n = 0, z = 1$. -/
theorem besselI_sub_printed_two_false :
    Complex.besselI 0 1 - Complex.besselI 2 2 ≠
      2 * ((0 : ℂ) + 1) * Complex.besselI 1 1 / 1 := by
  have htrue := besselI_sub_besselI_add_two 0 1
  simp only [Nat.cast_zero, zero_add] at htrue
  intro hbad
  rw [div_one, show 2 * ((0 : ℂ) + 1) * Complex.besselI 1 1 =
    2 * 1 * Complex.besselI 1 1 by ring, ← htrue] at hbad
  have hI2 : Complex.besselI 2 2 = Complex.besselI 2 1 := by
    linear_combination -hbad
  have hre := congrArg Complex.re hI2
  have hs1 :=
    (Complex.hasSum_besselI_natCast 2 1).map Complex.reCLM Complex.continuous_re
  have hs2 :=
    (Complex.hasSum_besselI_natCast 2 2).map Complex.reCLM Complex.continuous_re
  let f₁ : ℕ → ℝ := fun j ↦
    (1 / 2 : ℝ) ^ (2 * j + 2) / ((j.factorial : ℝ) * ((j + 2).factorial : ℝ))
  let f₂ : ℕ → ℝ := fun j ↦
    (1 : ℝ) ^ (2 * j + 2) / ((j.factorial : ℝ) * ((j + 2).factorial : ℝ))
  have hf1 : HasSum f₁ (Complex.besselI 2 1).re := by
    rw [Complex.reCLM_apply] at hs1
    refine hs1.congr_fun fun j ↦ ?_
    have hc : (((1 : ℂ) / 2) ^ (2 * j + 2) /
        ((j.factorial : ℂ) * ((j + 2).factorial : ℂ))) = ((f₁ j : ℝ) : ℂ) := by
      dsimp [f₁]; push_cast; rfl
    rw [Function.comp_apply, Complex.reCLM_apply, hc, Complex.ofReal_re]
  have hf2 : HasSum f₂ (Complex.besselI 2 2).re := by
    rw [Complex.reCLM_apply] at hs2
    refine hs2.congr_fun fun j ↦ ?_
    have hc : (((2 : ℂ) / 2) ^ (2 * j + 2) /
        ((j.factorial : ℂ) * ((j + 2).factorial : ℂ))) = ((f₂ j : ℝ) : ℂ) := by
      dsimp [f₂]; push_cast; norm_num
    rw [Function.comp_apply, Complex.reCLM_apply, hc, Complex.ofReal_re]
  have hlt : (∑' j : ℕ, f₁ j) < ∑' j : ℕ, f₂ j := by
    refine hf1.summable.tsum_lt_tsum (i := 0) (fun j ↦ ?_) ?_ hf2.summable
    · dsimp [f₁, f₂]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    · dsimp [f₁, f₂]; norm_num
  rw [hf1.tsum_eq, hf2.tsum_eq] at hlt
  linarith

/-- Counterexample showing the missing factor of `2` in `z I_n(z)` (typo for `z I_n(2z)`)
in `Remark 6.1` of `arXiv:2406.17505v3`, witnessed at $n = 0, z = 1$. -/
theorem odd_mul_besselI_printed_unscaled_false :
    ∃ n : ℕ, ∃ z : ℂ,
      (∑' k : ℕ,
          ((n : ℂ) + 2 * (k : ℂ) + 1) * Complex.besselI (n + 2 * k + 1) (2 * z)) ≠
        z * Complex.besselI n z := by
  refine ⟨0, 1, ?_⟩
  rw [(hasSum_odd_mul_besselI_eq_mul_besselI 0 1).tsum_eq, one_mul, one_mul]
  intro heq
  have hre := congrArg Complex.re heq
  rw [Nat.cast_zero, mul_one] at hre
  have hs1 :=
    (Complex.hasSum_besselI_natCast 0 1).map Complex.reCLM Complex.continuous_re
  have hs2 :=
    (Complex.hasSum_besselI_natCast 0 2).map Complex.reCLM Complex.continuous_re
  let f₁ : ℕ → ℝ := fun j ↦
    (1 / 2 : ℝ) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ))
  let f₂ : ℕ → ℝ := fun j ↦
    (1 : ℝ) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ))
  have hf1 : HasSum f₁ (Complex.besselI 0 1).re := by
    rw [Complex.reCLM_apply, Nat.cast_zero] at hs1
    refine hs1.congr_fun fun j ↦ ?_
    have hc : (((1 : ℂ) / 2) ^ (2 * j + 0) /
        ((j.factorial : ℂ) * ((j + 0).factorial : ℂ))) = ((f₁ j : ℝ) : ℂ) := by
      dsimp [f₁]; push_cast; rfl
    rw [Function.comp_apply, Complex.reCLM_apply, hc, Complex.ofReal_re]
  have hf2 : HasSum f₂ (Complex.besselI 0 2).re := by
    rw [Complex.reCLM_apply, Nat.cast_zero] at hs2
    refine hs2.congr_fun fun j ↦ ?_
    have hc : (((2 : ℂ) / 2) ^ (2 * j + 0) /
        ((j.factorial : ℂ) * ((j + 0).factorial : ℂ))) = ((f₂ j : ℝ) : ℂ) := by
      dsimp [f₂]; push_cast; norm_num
    rw [Function.comp_apply, Complex.reCLM_apply, hc, Complex.ofReal_re]
  have hlt : (∑' j : ℕ, f₁ j) < ∑' j : ℕ, f₂ j := by
    refine hf1.summable.tsum_lt_tsum (i := 1) (fun j ↦ ?_) ?_ hf2.summable
    · dsimp [f₁, f₂]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    · dsimp [f₁, f₂]; norm_num
  rw [hf1.tsum_eq, hf2.tsum_eq] at hlt
  linarith

/-- Counterexample showing the extra factor of `i` in `Corollary 6.1` (`\eqref{wavechebyshev2}`,
`main.tex:927` of `arXiv:2406.17505v3`) at $z = 1, x = 0$. -/
theorem exp_I_mul_vietaFibonacci_printed_false :
    ¬ ∀ z x : ℂ,
      HasSum
        (fun n : ℕ ↦
          ((n : ℂ) + 1) * Complex.I ^ (n + 1) * Complex.besselJ (n + 1) (2 * z) *
            (Polynomial.vietaFibonacci ℂ n).eval x)
        (z * Complex.exp (Complex.I * z * x)) := by
  intro h
  have hbad := h 1 0
  have hgood := (hasSum_exp_I_mul_eq_besselJ_vietaFibonacci 1 0).mul_left Complex.I
  have hcongr :
      (fun n : ℕ ↦
        Complex.I *
          (((n : ℂ) + 1) * Complex.I ^ n * Complex.besselJ (n + 1) (2 * 1) *
            (Polynomial.vietaFibonacci ℂ n).eval 0)) =
      fun n : ℕ ↦
        ((n : ℂ) + 1) * Complex.I ^ (n + 1) * Complex.besselJ (n + 1) (2 * 1) *
          (Polynomial.vietaFibonacci ℂ n).eval 0 := by
    ext n; rw [pow_succ]; ring
  rw [hcongr] at hgood
  have heq := hbad.unique hgood
  simp only [mul_zero, Complex.exp_zero, mul_one] at heq
  have him := congrArg Complex.im heq
  norm_num at him

/-- Counterexample showing the sign/phase typo `(-i)^{n+2k+1}` for `i^{n+2k}` in `Corollary 6.1`
(`\eqref{wavechebyshevq}`, `main.tex:931` of `arXiv:2406.17505v3`), witnessed at
$q = 1, z = 1, x = 0$. -/
theorem exp_I_mul_serreChebyshev_printed_false :
    ¬ ∀ (q : ℕ), 1 ≤ q → ∀ z x : ℂ,
      HasSum
        (fun n : ℕ ↦
          (∑' k : ℕ,
            (-Complex.I) ^ (n + 2 * k + 1) * ((q : ℂ)⁻¹) ^ k *
              ((n : ℂ) + 2 * (k : ℂ) + 1) * Complex.besselJ (n + 2 * k + 1) (2 * z)) *
            (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval x)
        (z * Complex.exp (Complex.I * z * x)) := by
  intro h
  have hbad := h 1 le_rfl 1 0
  have hbJ_im : ∀ r : ℕ, (Complex.besselJ r 2).im = 0 := by
    intro r
    have hs := (Complex.hasSum_besselJ_natCast r 2).map Complex.imCLM Complex.continuous_im
    rw [Complex.imCLM_apply] at hs
    have h0 : (Complex.imCLM ∘ fun j : ℕ ↦
        (-1 : ℂ) ^ j * (2 / 2 : ℂ) ^ (2 * j + r) /
          ((j.factorial : ℂ) * ((j + r).factorial : ℂ))) = fun _ ↦ 0 := by
      ext j
      rw [Function.comp_apply, Complex.imCLM_apply]
      have hreal :
          ((-1 : ℂ) ^ j * (2 / 2 : ℂ) ^ (2 * j + r) /
            ((j.factorial : ℂ) * ((j + r).factorial : ℂ))) =
          ((((-1 : ℝ) ^ j * (1 : ℝ) ^ (2 * j + r) /
            ((j.factorial : ℝ) * ((j + r).factorial : ℝ)) : ℝ)) : ℂ) := by
        push_cast; norm_num
      rw [hreal, Complex.ofReal_im]
    rw [h0] at hs
    exact hs.unique hasSum_zero
  have hterm_re : ∀ n : ℕ,
      (((∑' k : ℕ,
          (-Complex.I) ^ (n + 2 * k + 1) * (((1 : ℕ) : ℂ)⁻¹) ^ k *
            ((n : ℂ) + 2 * (k : ℂ) + 1) * Complex.besselJ (n + 2 * k + 1) (2 * 1)) *
          (Polynomial.serreChebyshev ℂ ((1 : ℕ) : ℕ∞) n).eval 0)).re = 0 := by
    intro n
    simp only [Nat.cast_one, inv_one, one_pow, mul_one, Polynomial.serreChebyshev_one_left]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · let f : ℕ → ℂ := fun k ↦
        (-Complex.I) ^ (2 * m + 2 * k + 1) * (↑(2 * m) + 2 * (k : ℂ) + 1) *
          Complex.besselJ (↑(2 * m) + 2 * (k : ℂ) + 1) 2
      have hre_k : ∀ k : ℕ, (f k).re = 0 := by
        intro k
        dsimp [f]
        have hcast : (↑(2 * m) + 2 * (k : ℂ) + 1) = ((2 * m + 2 * k + 1 : ℕ) : ℂ) := by
          push_cast; ring
        have hpow : (-Complex.I) ^ (2 * m + 2 * k + 1) =
            (((-1 : ℝ) ^ (m + k) : ℝ) : ℂ) * (-Complex.I) := by
          rw [show 2 * m + 2 * k + 1 = 2 * (m + k) + 1 by omega, pow_succ, pow_mul, neg_sq,
            Complex.I_sq]
          push_cast; ring
        have him : (Complex.besselJ ((2 * m + 2 * k + 1 : ℕ) : ℂ) 2).im = 0 :=
          hbJ_im (2 * m + 2 * k + 1)
        have hb_eq : Complex.besselJ ((2 * m + 2 * k + 1 : ℕ) : ℂ) 2 =
            ((Complex.besselJ ((2 * m + 2 * k + 1 : ℕ) : ℂ) 2).re : ℂ) :=
          Complex.ext (by simp) (by simpa using him)
        let c : ℝ := (-1 : ℝ) ^ (m + k) * ((2 * m + 2 * k + 1 : ℕ) : ℝ) *
          (Complex.besselJ ((2 * m + 2 * k + 1 : ℕ) : ℂ) 2).re
        have hfc :
            (-Complex.I) ^ (2 * m + 2 * k + 1) * (↑(2 * m) + 2 * (k : ℂ) + 1) *
              Complex.besselJ (↑(2 * m) + 2 * (k : ℂ) + 1) 2 =
            (c : ℂ) * (-Complex.I) := by
          rw [hcast, hpow, hb_eq]
          dsimp [c]
          push_cast; ring
        rw [hfc]
        simp [Complex.mul_re]
      have hsum_re : (∑' k : ℕ, f k).re = 0 := by
        by_cases hsum : Summable f
        · have hs := hsum.hasSum.map Complex.reCLM Complex.continuous_re
          rw [Complex.reCLM_apply] at hs
          have h0 : (Complex.reCLM ∘ f) = fun _ ↦ 0 := funext fun k ↦ hre_k k
          rw [h0] at hs
          exact hs.unique hasSum_zero
        · rw [tsum_eq_zero_of_not_summable hsum, Complex.zero_re]
      have hvl_im : ((Polynomial.vietaLucas ℂ (2 * m)).eval 0).im = 0 := by
        rw [← Complex.ofReal_zero, ← Polynomial.ofReal_eval_vietaLucas 0 (2 * m), Complex.ofReal_im]
      change ((∑' k : ℕ, f k) * (Polynomial.vietaLucas ℂ (2 * m)).eval 0).re = 0
      rw [Complex.mul_re, hsum_re, hvl_im, zero_mul, mul_zero, sub_zero]
    · rw [Polynomial.eval_zero_vietaLucas_two_mul_add_one, mul_zero, Complex.zero_re]
  have hre_sum := hbad.map Complex.reCLM Complex.continuous_re
  have h0 : (Complex.reCLM ∘ fun n : ℕ ↦
      (∑' k : ℕ,
        (-Complex.I) ^ (n + 2 * k + 1) * (((1 : ℕ) : ℂ)⁻¹) ^ k *
          ((n : ℂ) + 2 * (k : ℂ) + 1) * Complex.besselJ (n + 2 * k + 1) (2 * 1)) *
        (Polynomial.serreChebyshev ℂ ((1 : ℕ) : ℕ∞) n).eval 0) = fun _ ↦ 0 :=
    funext fun n ↦ hterm_re n
  rw [h0] at hre_sum
  have heq := hre_sum.unique hasSum_zero
  simp at heq

/-- Counterexample showing `I_n(i z) = (-i)^n J_n(z)` in the proof of `Corollary 6.1` of
`arXiv:2406.17505v3` fails at $n = 1, z = 1$
(the true identity is $I_n(i z) = i^n J_n(z)$). -/
theorem besselI_I_mul_printed_neg_false :
    ∃ n : ℕ, ∃ z : ℂ,
      Complex.besselI n (Complex.I * z) ≠ (-Complex.I) ^ n * Complex.besselJ n z := by
  refine ⟨1, 1, ?_⟩
  intro hbad
  have hgood := besselI_I_mul_natCast 1 1
  rw [hgood] at hbad
  have hJ0 : Complex.besselJ 1 1 = 0 := by
    have hmul : (2 * Complex.I) * Complex.besselJ 1 1 = 0 := by
      simp only [Nat.cast_one] at hbad
      linear_combination hbad
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hre0 : (Complex.besselJ 1 1).re = 0 := by rw [hJ0, Complex.zero_re]
  let a : ℕ → ℝ := fun j ↦
    (1 / 2 : ℝ) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ by dsimp [a]; positivity
  have ha_anti : ∀ m : ℕ, a (2 * m + 1) ≤ a (2 * m) := by
    intro m
    dsimp [a]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · have hf1 : ((2 * m).factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hf2 : ((2 * m + 1).factorial : ℝ) ≤ ((2 * m + 1 + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      exact mul_le_mul hf1 hf2 (by positivity) (by positivity)
  have hs := (Complex.hasSum_besselJ_natCast 1 1).map Complex.reCLM Complex.continuous_re
  rw [Complex.reCLM_apply, Nat.cast_one] at hs
  have hs_real : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * a j) (Complex.besselJ 1 1).re := by
    refine hs.congr_fun fun j ↦ ?_
    have hc : (((-1 : ℂ) ^ j * ((1 : ℂ) / 2) ^ (2 * j + 1) /
        ((j.factorial : ℂ) * ((j + 1).factorial : ℂ)))) =
        ((((-1 : ℝ) ^ j * a j : ℝ)) : ℂ) := by
      dsimp [a]; push_cast; ring
    rw [Function.comp_apply, Complex.reCLM_apply, hc, Complex.ofReal_re]
  have hpart_ge : ∀ M : ℕ,
      (7 / 16 : ℝ) ≤ ∑ j ∈ Finset.range (2 * (M + 1)), (-1 : ℝ) ^ j * a j := by
    intro M
    induction M with
    | zero =>
      simp only [zero_add, mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      dsimp [a]
      norm_num
    | succ M ih =>
      rw [show 2 * (M + 1 + 1) = 2 * (M + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hev : (-1 : ℝ) ^ (2 * (M + 1)) = 1 := by rw [pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * (M + 1) + 1) = -1 := by rw [pow_succ, hev]; norm_num
      have hpair : 0 ≤ (-1 : ℝ) ^ (2 * (M + 1)) * a (2 * (M + 1)) +
          (-1 : ℝ) ^ (2 * (M + 1) + 1) * a (2 * (M + 1) + 1) := by
        rw [hev, hodd, one_mul, neg_one_mul]
        linarith [ha_anti (M + 1)]
      linarith
  have htend :
      Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (2 * (M + 1)), (-1 : ℝ) ^ j * a j)
        atTop (𝓝 (Complex.besselJ 1 1).re) :=
    hs_real.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun M hM ↦ by omega⟩)
  have hge := ge_of_tendsto htend (Filter.Eventually.of_forall hpart_ge)
  linarith

end Papers.arxiv_2406_17505

