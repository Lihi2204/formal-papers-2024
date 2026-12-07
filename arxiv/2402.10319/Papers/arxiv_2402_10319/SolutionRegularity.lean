module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Kalthoum Wanassi, Delfim F. M. Torres,
   "Modeling Blood Alcohol Concentration Using Fractional Differential Equations Based on the
   $\psi$-Caputo Derivative", arXiv:2402.10319 (v1), https://arxiv.org/abs/2402.10319, DOI:
   https://doi.org/10.1002/mma.10002. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10319.BloodAlcoholModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exponential Order and Absolute Continuity of Analytical Solutions

Establishes that the explicit Mittag-Leffler solutions `stomachAlcohol` and `bloodAlcohol` of
Section 3.1 of Wanassi and Torres (`arXiv:2402.10319v1`) satisfy the full $AC_\psi^n[0, b]$
and $\psi$-exponential order hypotheses of Lemma 7 and `theorem_new_uniqueness_of_isPsiAbsContOn` /
`theorem_new_uniqueness_le_one_of_isAbsContOn`:

- Global exponential growth bounds for `Real.mittagLeffler` (`abs_mittagLeffler_rpow_le_exp`) and
  `bivariateMittagLeffler` (`abs_bivariateMittagLeffler_rpow_le_exp`).
- Local absolute continuity `IsAbsContOn` on every $[0, b]$ (`b > 0`) for `stomachAlcohol`
  (`isAbsContOn_stomachAlcohol`) and `bloodAlcohol` (`isAbsContOn_bloodAlcohol`).
- Existence of a uniform $\psi$-exponential order exponent `c > 0` for all iterated
  $\psi$-derivatives up to $\lceil\alpha\rceil$ and $\lceil\beta\rceil$
  (`exists_isPsiExpOrder_stomachAlcohol_iteratedPsiDeriv`,
  `exists_isPsiExpOrder_bloodAlcohol_iteratedPsiDeriv`).

## Main declarations

- `Papers.arxiv_2402_10319.abs_mittagLeffler_rpow_le_exp`
- `Papers.arxiv_2402_10319.abs_bivariateMittagLeffler_rpow_le_exp`
- `Papers.arxiv_2402_10319.isAbsContOn_stomachAlcohol`
- `Papers.arxiv_2402_10319.isAbsContOn_bloodAlcohol`
- `Papers.arxiv_2402_10319.exists_isPsiExpOrder_stomachAlcohol_iteratedPsiDeriv`
- `Papers.arxiv_2402_10319.exists_isPsiExpOrder_bloodAlcohol_iteratedPsiDeriv`
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2402_10319

section ExpOrderBounds

private lemma isPsiExpOrder_mono_exponent {ψ : ℝ → ℝ} {c₁ c₂ : ℝ} {f : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) (hcc : c₁ ≤ c₂) (hf : IsPsiExpOrder ψ c₁ f) :
    IsPsiExpOrder ψ c₂ f := by
  obtain ⟨M, hM, T, hT0, hT⟩ := isPsiExpOrder_iff.mp hf
  obtain ⟨T₁, hT₁⟩ := (hψ.tendsto_atTop.eventually_ge_atTop 0).exists_forall_of_atTop
  refine isPsiExpOrder_iff.mpr ⟨M, hM, max T (max T₁ 0), le_max_of_le_right (le_max_right _ _),
    fun t ht ↦ ?_⟩
  have htT : T < t := lt_of_le_of_lt (le_max_left _ _) ht
  have htT₁ : T₁ ≤ t :=
    (le_max_left T₁ 0 |>.trans (le_max_right T (max T₁ 0))).trans ht.le
  have hψt : 0 ≤ ψ t := hT₁ t htT₁
  exact (hT t htT).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcc hψt)) hM.le)

private lemma gamma_mul_gamma_le_gamma_add' {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Real.Gamma u * Real.Gamma v ≤ Real.Gamma (u + v) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have huv0 : 0 < u + v := by linarith
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ)
    (by simp [hu0]) (by simp [hv0])
  have hre : (Complex.betaIntegral (u : ℂ) (v : ℂ)).re =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
    rw [hbeta, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have hle : (Complex.betaIntegral (u : ℂ) (v : ℂ)).re ≤ 1 := by
    rw [Complex.betaIntegral]
    have hint := Complex.betaIntegral_convergent (u := (u : ℂ)) (v := (v : ℂ))
      (by simp [hu0]) (by simp [hv0])
    have hre_int :
        (∫ x in (0 : ℝ)..1, (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re =
          ∫ x in (0 : ℝ)..1,
            ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [hre_int, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    calc ∫ x in Ioo (0 : ℝ) 1,
            ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re
        ≤ ∫ _x in Ioo (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun x hx ↦ ?_
          · exact Complex.reCLM.integrable_comp
              ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint)
          · have hx0 : 0 < x := hx.1
            have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
            have h1 : (x : ℂ) ^ ((u : ℂ) - 1) = ((x ^ (u - 1) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx0.le]
            have h2 : (1 - (x : ℂ)) ^ ((v : ℂ) - 1) = (((1 - x) ^ (v - 1) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
                Complex.ofReal_cpow hx1.le]
            rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
            have hp1 : x ^ (u - 1) ≤ 1 := Real.rpow_le_one hx0.le hx.2.le (by linarith)
            have hp2 : (1 - x) ^ (v - 1) ≤ 1 := Real.rpow_le_one hx1.le (by linarith) (by linarith)
            exact (mul_le_mul hp1 hp2 (Real.rpow_nonneg hx1.le _) zero_le_one).trans_eq
              (one_mul 1)
      _ = 1 := by simp
  rw [hre, div_le_one (Real.Gamma_pos_of_pos huv0)] at hle
  exact hle

private lemma pow_div_factorial_le_exp' {y : ℝ} (hy : 0 ≤ y) (M : ℕ) :
    y ^ M ≤ (M.factorial : ℝ) * Real.exp y := by
  have h1 : y ^ M / (M.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (M + 1), y ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ y ^ i / (i.factorial : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg hy _) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self M))
  have h2 := h1.trans (Real.sum_le_exp_of_nonneg hy (M + 1))
  exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos M))).mp h2).trans_eq
    (mul_comm _ _)

private lemma mittagLeffler_nonneg_of_nonneg {α β z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hz : 0 ≤ z) :
    0 ≤ Real.mittagLeffler α β z := by
  rw [← (Real.hasSum_mittagLeffler hα β z).tsum_eq]
  exact tsum_nonneg fun n ↦
    div_nonneg (pow_nonneg hz n) (Real.Gamma_pos_of_pos (by positivity)).le

private lemma sum_nat_abs_mittagLeffler_unit_le_exp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ C > (0 : ℝ), ∀ x ≥ (0 : ℝ),
      ∑' n : ℕ, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) ≤ C * Real.exp (2 * x) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1 - β) / α)
  have hN₀_le : ∀ n : ℕ, N₀ ≤ n → 1 ≤ α * (n : ℝ) + β := fun n hn ↦ by
    have hlt : 1 - β < (N₀ : ℝ) * α := (div_lt_iff₀ hα).mp hN₀
    have hcast : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith
  have hG_cont : ContinuousOn Real.Gamma (Icc (1 : ℝ) 2) := fun y hy ↦
    (Real.differentiableAt_Gamma fun m _ ↦ by linarith [hy.1]).continuousAt.continuousWithinAt
  obtain ⟨y₀, hy₀, hy₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr one_le_two) hG_cont
  let γ_min : ℝ := Real.Gamma y₀
  have hγ_pos : 0 < γ_min := Real.Gamma_pos_of_pos (by linarith [hy₀.1])
  have hgamma_fac : ∀ m : ℕ, ∀ r ∈ Icc (1 : ℝ) 2,
      γ_min * (m.factorial : ℝ) ≤ Real.Gamma (r + (m : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro r hr; simpa using hy₀_min hr
    | succ k ih =>
      intro r hr
      have hrk : 0 < r + (k : ℝ) := by linarith [hr.1]
      rw [show r + ((k + 1 : ℕ) : ℝ) = (r + (k : ℝ)) + 1 by push_cast; ring,
        Real.Gamma_add_one hrk.ne', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have h1 : (k : ℝ) + 1 ≤ r + (k : ℝ) := by linarith [hr.1]
      calc γ_min * (((k : ℝ) + 1) * (k.factorial : ℝ))
          = ((k : ℝ) + 1) * (γ_min * (k.factorial : ℝ)) := by ring
        _ ≤ (r + (k : ℝ)) * Real.Gamma (r + (k : ℝ)) :=
            mul_le_mul h1 (ih r hr) (by positivity) (by positivity)
  have hpoly_two : ∀ m : ℕ, (m + 1) * (m + 2) ≤ 6 * 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rcases k with _ | k
      · norm_num
      · have hle : (k + 1 + 2) * (k + 1 + 3) ≤ 2 * ((k + 1 + 1) * (k + 1 + 2)) := by nlinarith
        calc (k + 1 + 2) * (k + 1 + 3)
            ≤ 2 * ((k + 1 + 1) * (k + 1 + 2)) := hle
          _ ≤ 2 * (6 * 2 ^ (k + 1)) := Nat.mul_le_mul_left 2 ih
          _ = 6 * 2 ^ (k + 2) := by ring
  let K : ℕ := Nat.ceil (1 / α) + 1
  let M₀ : ℕ := Nat.ceil (α * (N₀ : ℝ))
  let C₀ : ℝ := ∑ n ∈ Finset.range N₀, (M₀.factorial : ℝ) / Real.Gamma (α * (n : ℝ) + β)
  let C₁ : ℝ := C₀ + (K : ℝ) * (6 / γ_min)
  have hC₁_pos : 0 < C₁ := by
    have h0 : 0 ≤ C₀ := Finset.sum_nonneg fun n _ ↦
      div_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le
    have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h1 : 0 < (K : ℝ) * (6 / γ_min) := mul_pos hK (div_pos (by norm_num) hγ_pos)
    linarith
  have hbound_ge_one : ∀ x ≥ (1 : ℝ),
      ∑' n : ℕ, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) ≤ C₁ * Real.exp (2 * x) := by
    intro x hx1
    have hx0 : 0 ≤ x := by linarith
    have hs_sum : Summable fun n : ℕ ↦ (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) := by
      have hs := summable_abs_pow_div_gamma hα β (x ^ α)
      refine hs.of_norm_bounded fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_div,
        abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hx0 _) _),
        abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
    refine hs_sum.tsum_le_of_sum_le fun s ↦ ?_
    let s₁ := s.filter (· < N₀)
    let s₂ := s.filter (fun n ↦ N₀ ≤ n)
    have hsplit : ∑ n ∈ s, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) =
        (∑ n ∈ s₁, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)) +
        (∑ n ∈ s₂, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (· < N₀)]
      congr 2; ext n; simp [s₂]
    have hs₁_le :
        ∑ n ∈ s₁, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) ≤ C₀ * Real.exp (2 * x) := by
      have hterm : ∀ n ∈ s₁,
          (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) ≤
            ((M₀.factorial : ℝ) / Real.Gamma (α * (n : ℝ) + β)) * Real.exp (2 * x) :=
        fun n hn ↦ by
          have hn_lt : n < N₀ := (Finset.mem_filter.mp hn).2
          have hpow_le : (x ^ α) ^ n ≤ x ^ M₀ := by
            rw [← Real.rpow_natCast (x ^ α) n, ← Real.rpow_mul hx0, ← Real.rpow_natCast x M₀]
            refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
            have hnm : α * (n : ℝ) ≤ α * (N₀ : ℝ) :=
              mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn_lt.le) hα.le
            exact hnm.trans (Nat.le_ceil _)
          have hexp_le : x ^ M₀ ≤ (M₀.factorial : ℝ) * Real.exp (2 * x) :=
            (pow_le_pow_left₀ hx0 (by linarith) M₀).trans
              (pow_div_factorial_le_exp' (by linarith) M₀)
          have hGpos : 0 < Real.Gamma (α * (n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
          calc (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)
              ≤ ((M₀.factorial : ℝ) * Real.exp (2 * x)) / Real.Gamma (α * (n : ℝ) + β) :=
                div_le_div_of_nonneg_right (hpow_le.trans hexp_le) hGpos.le
            _ = ((M₀.factorial : ℝ) / Real.Gamma (α * (n : ℝ) + β)) * Real.exp (2 * x) := by ring
      calc ∑ n ∈ s₁, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)
          ≤ ∑ n ∈ s₁, ((M₀.factorial : ℝ) / Real.Gamma (α * (n : ℝ) + β)) * Real.exp (2 * x) :=
            Finset.sum_le_sum hterm
        _ = (∑ n ∈ s₁, (M₀.factorial : ℝ) / Real.Gamma (α * (n : ℝ) + β)) * Real.exp (2 * x) := by
            rw [← Finset.sum_mul]
        _ ≤ C₀ * Real.exp (2 * x) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦
              div_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le)
            intro n hn; exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    let idx : ℕ → ℕ := fun n ↦ Nat.floor (α * (n : ℝ) + β) - 1
    let t := s₂.image idx
    have hs₂_le :
        ∑ n ∈ s₂, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) ≤
          ((K : ℝ) * (6 / γ_min)) * Real.exp (2 * x) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := s₂) (t := t) (g := idx)
        (fun n hn ↦ Finset.mem_image_of_mem idx hn)
        (fun n ↦ (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β))
      rw [← hfib]
      have hfib_bd : ∀ m ∈ t,
          (∑ n ∈ s₂ with idx n = m, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)) ≤
            ((K : ℝ) * (6 / γ_min)) * ((2 * x) ^ (m + 2) / ((m + 2).factorial : ℝ)) := by
        intro m _
        let fib := s₂.filter (fun n ↦ idx n = m)
        have hfib_prop : ∀ n ∈ fib,
            ((m : ℝ) + 1 ≤ α * (n : ℝ) + β ∧ α * (n : ℝ) + β < (m : ℝ) + 2) ∧
              (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) ≤
                (6 / γ_min) * ((2 * x) ^ (m + 2) / ((m + 2).factorial : ℝ)) := by
          intro n hn
          have hn_ge : N₀ ≤ n := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
          have hn_idx : idx n = m := (Finset.mem_filter.mp hn).2
          have hu1 : 1 ≤ α * (n : ℝ) + β := hN₀_le n hn_ge
          have hfl1 : 1 ≤ Nat.floor (α * (n : ℝ) + β) :=
            (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hu1)
          have hfl_eq : Nat.floor (α * (n : ℝ) + β) = m + 1 := by
            dsimp only [idx] at hn_idx; omega
          have hfl_le : (m + 1 : ℝ) ≤ α * (n : ℝ) + β := by
            have h := Nat.floor_le (by linarith : 0 ≤ α * (n : ℝ) + β)
            rw [hfl_eq, Nat.cast_add, Nat.cast_one] at h; exact h
          have hlt_fl : α * (n : ℝ) + β < (m : ℝ) + 2 := by
            have h := Nat.lt_floor_add_one (α * (n : ℝ) + β)
            rw [hfl_eq, Nat.cast_add, Nat.cast_one] at h; linarith
          refine ⟨⟨hfl_le, hlt_fl⟩, ?_⟩
          let r := α * (n : ℝ) + β - (m : ℝ)
          have hr_mem : r ∈ Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
          have hG_lb : γ_min * (m.factorial : ℝ) ≤ Real.Gamma (α * (n : ℝ) + β) := by
            simpa [r] using hgamma_fac m r hr_mem
          have hpow_ub : (x ^ α) ^ n ≤ x ^ (m + 2) := by
            rw [← Real.rpow_natCast (x ^ α) n, ← Real.rpow_mul hx0, ← Real.rpow_natCast x (m + 2)]
            refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
            push_cast; linarith
          have hfac_ub : ((m + 2).factorial : ℝ) ≤ 6 * (2 : ℝ) ^ (m + 2) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
            have hp : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ 6 * (2 : ℝ) ^ m := by
              exact_mod_cast hpoly_two m
            have hpow2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 2) :=
              pow_le_pow_right₀ one_le_two (by omega)
            have h12 : ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ 6 * (2 : ℝ) ^ (m + 2) := by linarith
            push_cast
            nlinarith [show (0 : ℝ) ≤ (m.factorial : ℝ) by positivity]
          have hfac_m_pos : 0 < γ_min * (m.factorial : ℝ) :=
            mul_pos hγ_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
          have hdiv1 : (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) ≤
              x ^ (m + 2) / (γ_min * (m.factorial : ℝ)) :=
            div_le_div₀ (by positivity) hpow_ub hfac_m_pos hG_lb
          have hfac2_pos : (0 : ℝ) < ((m + 2).factorial : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos (m + 2))
          have hdiv2 : x ^ (m + 2) / (γ_min * (m.factorial : ℝ)) ≤
              (6 / γ_min) * ((2 * x) ^ (m + 2) / ((m + 2).factorial : ℝ)) := by
            rw [div_le_iff₀ hfac_m_pos]
            calc x ^ (m + 2)
                = (x ^ (m + 2) / ((m + 2).factorial : ℝ)) * ((m + 2).factorial : ℝ) := by
                  field_simp [hfac2_pos.ne']
              _ ≤ (x ^ (m + 2) / ((m + 2).factorial : ℝ)) *
                    (6 * (2 : ℝ) ^ (m + 2) * (m.factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left hfac_ub (by positivity)
              _ = ((6 / γ_min) * ((2 * x) ^ (m + 2) / ((m + 2).factorial : ℝ))) *
                    (γ_min * (m.factorial : ℝ)) := by
                  rw [mul_pow]; field_simp [hγ_pos.ne']
          exact hdiv1.trans hdiv2
        have hcard : fib.card ≤ K := by
          by_cases hne : fib.Nonempty
          · let n₀ := fib.min' hne
            have hn₀ : n₀ ∈ fib := Finset.min'_mem fib hne
            have hsub : fib ⊆ Finset.Ico n₀ (n₀ + K) := fun n hn ↦ by
              rw [Finset.mem_Ico]
              have hmin : n₀ ≤ n := Finset.min'_le fib n hn
              have h1 := (hfib_prop n₀ hn₀).1
              have h2 := (hfib_prop n hn).1
              have hdiff : α * ((n : ℝ) - (n₀ : ℝ)) < 1 := by linarith
              have hdiff' : (n : ℝ) - (n₀ : ℝ) < 1 / α := (lt_div_iff₀' hα).mpr hdiff
              have hK_gt : (n : ℝ) - (n₀ : ℝ) < (K : ℝ) := by
                have hc : 1 / α ≤ (Nat.ceil (1 / α) : ℝ) := Nat.le_ceil _
                dsimp only [K]; push_cast; linarith
              have hlt_nat : n < n₀ + K := by
                by_contra hnot
                have hge : ((n₀ + K : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (not_lt.mp hnot)
                push_cast at hge; linarith
              exact ⟨hmin, hlt_nat⟩
            exact (Finset.card_le_card hsub).trans (by simp)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        calc (∑ n ∈ fib, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β))
            ≤ ∑ _n ∈ fib, (6 / γ_min) * ((2 * x) ^ (m + 2) / ((m + 2).factorial : ℝ)) :=
              Finset.sum_le_sum fun n hn ↦ (hfib_prop n hn).2
          _ = (fib.card : ℝ) *
                ((6 / γ_min) * ((2 * x) ^ (m + 2) / ((m + 2).factorial : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℝ) * ((6 / γ_min) * ((2 * x) ^ (m + 2) / ((m + 2).factorial : ℝ))) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
          _ = ((K : ℝ) * (6 / γ_min)) * ((2 * x) ^ (m + 2) / ((m + 2).factorial : ℝ)) := by ring
      have himg : ∑ m ∈ t, (2 * x) ^ (m + 2) / ((m + 2).factorial : ℝ) =
          ∑ j ∈ t.image (· + 2), (2 * x) ^ j / (j.factorial : ℝ) :=
        (Finset.sum_image (f := fun j ↦ (2 * x) ^ j / (j.factorial : ℝ))
          (fun a _ b _ h ↦ by omega)).symm
      calc ∑ m ∈ t, ∑ n ∈ s₂ with idx n = m, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)
          ≤ ∑ m ∈ t, ((K : ℝ) * (6 / γ_min)) * ((2 * x) ^ (m + 2) / ((m + 2).factorial : ℝ)) :=
            Finset.sum_le_sum hfib_bd
        _ = ((K : ℝ) * (6 / γ_min)) *
              ∑ m ∈ t, (2 * x) ^ (m + 2) / ((m + 2).factorial : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ ((K : ℝ) * (6 / γ_min)) * Real.exp (2 * x) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            let S := t.image (· + 2)
            let N := S.sup id + 1
            have hsub : S ⊆ Finset.range N := fun j hj ↦
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
            have hsum_sub : ∑ j ∈ S, (2 * x) ^ j / (j.factorial : ℝ) ≤
                ∑ j ∈ Finset.range N, (2 * x) ^ j / (j.factorial : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
                div_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)
            rw [himg]
            exact hsum_sub.trans (Real.sum_le_exp_of_nonneg (by positivity) N)
    linarith
  refine ⟨C₁ * Real.exp 2, mul_pos hC₁_pos (Real.exp_pos 2), fun x hx ↦ ?_⟩
  by_cases hx1 : 1 ≤ x
  · have h1 := hbound_ge_one x hx1
    have h2 : C₁ ≤ C₁ * Real.exp 2 :=
      le_mul_of_one_le_right hC₁_pos.le (Real.one_le_exp (by norm_num))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  · have hle1 : ∑' n : ℕ, (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) ≤
        ∑' n : ℕ, ((1 : ℝ) ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) := by
      have hsx : Summable fun n : ℕ ↦ (x ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) := by
        have hs := summable_abs_pow_div_gamma hα β (x ^ α)
        refine hs.of_norm_bounded fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_div,
          abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hx _) _),
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
      have hs1 : Summable fun n : ℕ ↦ ((1 : ℝ) ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) := by
        have hs := summable_abs_pow_div_gamma hα β ((1 : ℝ) ^ α)
        refine hs.of_norm_bounded fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity),
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
      refine hsx.tsum_le_tsum (fun n ↦ ?_) hs1
      refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos (by positivity)).le
      exact pow_le_pow_left₀ (Real.rpow_nonneg hx _)
        (Real.rpow_le_one hx (le_of_not_ge hx1) hα.le |>.trans (by norm_num)) n
    have h1 := hle1.trans (hbound_ge_one 1 le_rfl)
    rw [mul_one] at h1
    exact h1.trans (le_mul_of_one_le_right (mul_nonneg hC₁_pos.le (Real.exp_pos 2).le)
      (Real.one_le_exp (by linarith)))

/-- Exponential growth bound for the one-parameter / two-parameter Mittag-Leffler function:
for $\alpha, \beta > 0$ and $w \in \mathbb{R}$, there exist $C, c > 0$ such that
$|E_{\alpha, \beta}(w u^\alpha)| \le C e^{c u}$ for all $u \ge 0$. -/
theorem abs_mittagLeffler_rpow_le_exp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (w : ℝ) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ u ≥ (0 : ℝ), |Real.mittagLeffler α β (w * u ^ α)| ≤ C * Real.exp (c * u) := by
  obtain ⟨C, hC, hbd⟩ := sum_nat_abs_mittagLeffler_unit_le_exp hα hβ
  let a : ℝ := (|w| + 1) ^ (1 / α)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, hC, 2 * a, by positivity, fun u hu ↦ ?_⟩
  rw [← (Real.hasSum_mittagLeffler hα β (w * u ^ α)).tsum_eq]
  have hs_abs : Summable fun n : ℕ ↦ |(w * u ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)| :=
    summable_abs_pow_div_gamma hα β (w * u ^ α)
  have hs_norm : Summable fun n : ℕ ↦ ‖(w * u ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)‖ := by
    simpa only [Real.norm_eq_abs] using hs_abs
  have hs_rhs : Summable fun n : ℕ ↦ ((a * u) ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) := by
    have hs := summable_abs_pow_div_gamma hα β ((a * u) ^ α)
    refine hs.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div,
      abs_of_nonneg (pow_nonneg (Real.rpow_nonneg (mul_nonneg ha_pos.le hu) _) _),
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
  have hnorm : |∑' n : ℕ, (w * u ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)| ≤
      ∑' n : ℕ, |(w * u ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
  have hle_rhs : ∑' n : ℕ, |(w * u ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)| ≤
      ∑' n : ℕ, ((a * u) ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) := by
    refine hs_abs.tsum_le_tsum (fun n ↦ ?_) hs_rhs
    rw [abs_div, abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
    refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos (by positivity)).le
    rw [abs_pow, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu _)]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have ha_pow : |w| ≤ a ^ α := by
      have h := Real.rpow_mul (by positivity : (0 : ℝ) ≤ |w| + 1) (1 / α) α
      rw [one_div_mul_cancel hα.ne', Real.rpow_one] at h
      have h' : a ^ α = |w| + 1 := h.symm
      linarith
    calc |w| * u ^ α ≤ a ^ α * u ^ α := mul_le_mul_of_nonneg_right ha_pow (Real.rpow_nonneg hu _)
      _ = (a * u) ^ α := (Real.mul_rpow ha_pos.le hu).symm
  have h3 := hbd (a * u) (mul_nonneg ha_pos.le hu)
  rw [show 2 * (a * u) = (2 * a) * u by ring] at h3
  exact (hnorm.trans hle_rhs).trans h3

private lemma rpow_le_exp_mul {p : ℝ} (hp : 0 ≤ p) :
    ∃ C > (0 : ℝ), ∀ u ≥ (0 : ℝ), u ^ p ≤ C * Real.exp u := by
  let M : ℕ := Nat.ceil p
  refine ⟨(M.factorial : ℝ), Nat.cast_pos.mpr (Nat.factorial_pos M), fun u hu ↦ ?_⟩
  by_cases hu1 : 1 ≤ u
  · have hp_le : u ^ p ≤ u ^ M := by
      rw [← Real.rpow_natCast u M]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (Nat.le_ceil p)
    exact hp_le.trans (pow_div_factorial_le_exp' hu M)
  · have hp_le : u ^ p ≤ 1 := Real.rpow_le_one hu (le_of_not_ge hu1) hp
    have h1 : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
    exact hp_le.trans (h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp hu)))

private lemma bivariate_row_term_le_exp {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (x y : ℝ) (m : ℕ) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ u ≥ (0 : ℝ),
      (|x| * u ^ α) ^ m * Real.mittagLeffler β (α * (m : ℝ) + γ) (|y| * u ^ β) ≤
        C * Real.exp (c * u) := by
  have hparam : 0 < α * (m : ℝ) + γ := by positivity
  obtain ⟨Cm, hCm, cm, hcm, hml⟩ := abs_mittagLeffler_rpow_le_exp hβ hparam |y|
  obtain ⟨Cp, hCp, hp_le⟩ := rpow_le_exp_mul (by positivity : 0 ≤ α * (m : ℝ))
  refine ⟨|x| ^ m * Cp * Cm + 1, by positivity, 1 + cm, by linarith, fun u hu ↦ ?_⟩
  have hpow : (|x| * u ^ α) ^ m ≤ |x| ^ m * (Cp * Real.exp u) := by
    rw [mul_pow, ← Real.rpow_natCast (u ^ α) m, ← Real.rpow_mul hu]
    exact mul_le_mul_of_nonneg_left (hp_le u hu) (by positivity)
  have hml_le : Real.mittagLeffler β (α * (m : ℝ) + γ) (|y| * u ^ β) ≤ Cm * Real.exp (cm * u) :=
    (le_abs_self _).trans (hml u hu)
  have h0 : 0 ≤ Real.mittagLeffler β (α * (m : ℝ) + γ) (|y| * u ^ β) :=
    mittagLeffler_nonneg_of_nonneg hβ hparam (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hu _))
  calc (|x| * u ^ α) ^ m * Real.mittagLeffler β (α * (m : ℝ) + γ) (|y| * u ^ β)
      ≤ (|x| ^ m * (Cp * Real.exp u)) * (Cm * Real.exp (cm * u)) :=
        mul_le_mul hpow hml_le h0 (by positivity)
    _ = (|x| ^ m * Cp * Cm) * Real.exp ((1 + cm) * u) := by
        rw [add_mul, one_mul, Real.exp_add]; ring
    _ ≤ (|x| ^ m * Cp * Cm + 1) * Real.exp ((1 + cm) * u) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma bivariate_dom_le_blocks {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (N₁ N₂ : ℕ) (hN₁ : (1 - γ / 2) / α < N₁) (hN₂ : (1 - γ / 2) / β < N₂)
    (x y u : ℝ) (hu : 0 ≤ u) :
    |bivariateMittagLeffler α β γ (x * u ^ α) (y * u ^ β)| ≤
      Real.mittagLeffler α (γ / 2) (|x| * u ^ α) * Real.mittagLeffler β (γ / 2) (|y| * u ^ β) +
      (∑ m ∈ Finset.range N₁,
        (|x| * u ^ α) ^ m * Real.mittagLeffler β (α * (m : ℝ) + γ) (|y| * u ^ β)) +
      (∑ n ∈ Finset.range N₂,
        (|y| * u ^ β) ^ n * Real.mittagLeffler α (β * (n : ℝ) + γ) (|x| * u ^ α)) := by
  let a := |x| * u ^ α
  let b := |y| * u ^ β
  have ha : 0 ≤ a := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hu _)
  have hb : 0 ≤ b := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hu _)
  let f : ℕ × ℕ → ℝ := fun p ↦
    a ^ p.1 * b ^ p.2 / Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ)
  let g_main : ℕ × ℕ → ℝ := fun p ↦
    (a ^ p.1 / Real.Gamma (α * (p.1 : ℝ) + γ / 2)) *
      (b ^ p.2 / Real.Gamma (β * (p.2 : ℝ) + γ / 2))
  let g_row : ℕ × ℕ → ℝ := fun p ↦ if p.1 < N₁ then f p else 0
  let g_col : ℕ × ℕ → ℝ := fun p ↦ if p.2 < N₂ then f p else 0
  have hga : ∀ m : ℕ, 0 < Real.Gamma (α * (m : ℝ) + γ / 2) := fun m ↦
    Real.Gamma_pos_of_pos (by positivity)
  have hgb : ∀ n : ℕ, 0 < Real.Gamma (β * (n : ℝ) + γ / 2) := fun n ↦
    Real.Gamma_pos_of_pos (by positivity)
  have hgp : ∀ m n : ℕ, 0 < Real.Gamma (α * (m : ℝ) + β * (n : ℝ) + γ) := fun m n ↦
    Real.Gamma_pos_of_pos (by positivity)
  have hf_sum : Summable fun p : ℕ × ℕ ↦
      (x * u ^ α) ^ p.1 * (y * u ^ β) ^ p.2 /
        Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ) :=
    (summable_norm_bivariateMittagLeffler_term hα hβ γ (x * u ^ α) (y * u ^ β)).of_norm
  have hs1 : Summable fun m : ℕ ↦ a ^ m / Real.Gamma (α * (m : ℝ) + γ / 2) :=
    (summable_abs_pow_div_gamma hα (γ / 2) a).of_norm_bounded fun m ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg ha _), abs_of_pos (hga m)]
  have hs2 : Summable fun n : ℕ ↦ b ^ n / Real.Gamma (β * (n : ℝ) + γ / 2) :=
    (summable_abs_pow_div_gamma hβ (γ / 2) b).of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hb _), abs_of_pos (hgb n)]
  have hmain_sum : Summable g_main :=
    hs1.mul_of_nonneg hs2 (fun m ↦ div_nonneg (pow_nonneg ha _) (hga m).le)
      (fun n ↦ div_nonneg (pow_nonneg hb _) (hgb n).le)
  have hrow_sum : Summable g_row := by
    rw [summable_prod_of_nonneg fun p ↦ by
      dsimp only [g_row]; split_ifs
      · exact div_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (hgp p.1 p.2).le
      · exact le_rfl]
    refine ⟨fun m ↦ ?_, ?_⟩
    · by_cases hm : m < N₁
      · simp only [g_row, hm, ↓reduceIte, f]
        have h1 := ((summable_abs_pow_div_gamma hβ (α * (m : ℝ) + γ) b).of_norm_bounded fun n ↦ by
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hb _),
            abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]).mul_left (a ^ m)
        refine h1.congr fun n ↦ ?_
        rw [mul_div_assoc', show β * (n : ℝ) + (α * (m : ℝ) + γ) =
          α * (m : ℝ) + β * (n : ℝ) + γ by ring]
      · simp [g_row, hm]
    · refine summable_of_ne_finset_zero (s := Finset.range N₁) fun m hm ↦ ?_
      have hge : ¬ m < N₁ := by simpa [Finset.mem_range] using hm
      simp [g_row, hge]
  have hcol_sum : Summable g_col := by
    have hswap_sum : Summable fun p : ℕ × ℕ ↦ g_col (p.2, p.1) := by
      rw [summable_prod_of_nonneg fun p ↦ by
        dsimp only [g_col]; split_ifs
        · exact div_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (hgp p.2 p.1).le
        · exact le_rfl]
      refine ⟨fun n ↦ ?_, ?_⟩
      · by_cases hn : n < N₂
        · simp only [g_col, hn, ↓reduceIte, f]
          have h1 := ((summable_abs_pow_div_gamma hα (β * (n : ℝ) + γ) a).of_norm_bounded fun m ↦ by
            rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg ha _),
              abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]).mul_left (b ^ n)
          refine h1.congr fun m ↦ ?_
          rw [show α * (m : ℝ) + (β * (n : ℝ) + γ) = α * (m : ℝ) + β * (n : ℝ) + γ by ring]
          ring
        · simp [g_col, hn]
      · refine summable_of_ne_finset_zero (s := Finset.range N₂) fun n hn ↦ ?_
        have hge : ¬ n < N₂ := by simpa [Finset.mem_range] using hn
        simp [g_col, hge]
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hswap_sum
  have hf_le : ∀ p : ℕ × ℕ,
      ‖(x * u ^ α) ^ p.1 * (y * u ^ β) ^ p.2 /
          Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ)‖ ≤
        g_main p + g_row p + g_col p := fun p ↦ by
    have hnorm_eq :
        ‖(x * u ^ α) ^ p.1 * (y * u ^ β) ^ p.2 /
            Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ)‖ = f p := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hu _), abs_of_nonneg (Real.rpow_nonneg hu _),
        abs_of_pos (hgp p.1 p.2)]
    rw [hnorm_eq]
    have hm0 : 0 ≤ g_main p :=
      mul_nonneg (div_nonneg (pow_nonneg ha _) (hga p.1).le)
        (div_nonneg (pow_nonneg hb _) (hgb p.2).le)
    have hr0 : 0 ≤ g_row p := by
      dsimp only [g_row]; split_ifs
      · exact div_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (hgp p.1 p.2).le
      · exact le_rfl
    have hc0 : 0 ≤ g_col p := by
      dsimp only [g_col]; split_ifs
      · exact div_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)) (hgp p.1 p.2).le
      · exact le_rfl
    by_cases h1 : p.1 < N₁
    · have : f p ≤ g_row p := by simp [g_row, h1]
      linarith
    · by_cases h2 : p.2 < N₂
      · have : f p ≤ g_col p := by simp [g_col, h2]
        linarith
      · have hp1 : 1 ≤ α * (p.1 : ℝ) + γ / 2 := by
          have hN : (N₁ : ℝ) ≤ (p.1 : ℝ) := Nat.cast_le.mpr (le_of_not_gt h1)
          have hlt : 1 - γ / 2 < (N₁ : ℝ) * α := (div_lt_iff₀ hα).mp hN₁
          nlinarith
        have hp2 : 1 ≤ β * (p.2 : ℝ) + γ / 2 := by
          have hN : (N₂ : ℝ) ≤ (p.2 : ℝ) := Nat.cast_le.mpr (le_of_not_gt h2)
          have hlt : 1 - γ / 2 < (N₂ : ℝ) * β := (div_lt_iff₀ hβ).mp hN₂
          nlinarith
        have hgam := gamma_mul_gamma_le_gamma_add' hp1 hp2
        have hadd : α * (p.1 : ℝ) + γ / 2 + (β * (p.2 : ℝ) + γ / 2) =
            α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ := by ring
        rw [hadd] at hgam
        have hfm : f p ≤ g_main p := by
          dsimp only [f, g_main]
          rw [div_mul_div_comm]
          exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _))
            (mul_pos (hga p.1) (hgb p.2)) hgam
        linarith
  have hnorm_biv : |bivariateMittagLeffler α β γ (x * u ^ α) (y * u ^ β)| ≤
      (∑' p : ℕ × ℕ, g_main p) + (∑' p : ℕ × ℕ, g_row p) + (∑' p : ℕ × ℕ, g_col p) := by
    rw [bivariateMittagLeffler_def]
    have h1 : |∑' p : ℕ × ℕ, (x * u ^ α) ^ p.1 * (y * u ^ β) ^ p.2 /
          Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ)| ≤
        ∑' p : ℕ × ℕ, ‖(x * u ^ α) ^ p.1 * (y * u ^ β) ^ p.2 /
          Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ)‖ :=
      norm_tsum_le_tsum_norm hf_sum.norm
    have h2 := h1.trans (hf_sum.norm.tsum_le_tsum hf_le ((hmain_sum.add hrow_sum).add hcol_sum))
    rwa [((hmain_sum.add hrow_sum).tsum_add hcol_sum), (hmain_sum.tsum_add hrow_sum)] at h2
  have heq_mul : ∑' p : ℕ × ℕ, g_main p =
      Real.mittagLeffler α (γ / 2) a * Real.mittagLeffler β (γ / 2) b := by
    rw [← (hs1.tsum_mul_tsum hs2 hmain_sum), ← (Real.hasSum_mittagLeffler hα (γ / 2) a).tsum_eq,
      ← (Real.hasSum_mittagLeffler hβ (γ / 2) b).tsum_eq]
  have heq_row : ∑' p : ℕ × ℕ, g_row p =
      ∑ m ∈ Finset.range N₁, a ^ m * Real.mittagLeffler β (α * (m : ℝ) + γ) b := by
    have hprod :=
      hrow_sum.tsum_prod' (fun m ↦ hrow_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)
    rw [hprod, tsum_eq_sum (s := Finset.range N₁)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' : m < N₁ := Finset.mem_range.mp hm
      simp only [g_row, hm', ↓reduceIte, f,
        ← (Real.hasSum_mittagLeffler hβ (α * (m : ℝ) + γ) b).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [mul_div_assoc', show β * (n : ℝ) + (α * (m : ℝ) + γ) =
        α * (m : ℝ) + β * (n : ℝ) + γ by ring]
    · intro m hm
      have hge : ¬ m < N₁ := by simpa [Finset.mem_range] using hm
      simp [g_row, hge]
  have heq_col : ∑' p : ℕ × ℕ, g_col p =
      ∑ n ∈ Finset.range N₂, b ^ n * Real.mittagLeffler α (β * (n : ℝ) + γ) a := by
    have hswap : Summable fun p : ℕ × ℕ ↦ g_col (Equiv.prodComm ℕ ℕ p) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hcol_sum
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq g_col,
      hswap.tsum_prod' (fun n ↦ hswap.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2),
      tsum_eq_sum (s := Finset.range N₂)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' : n < N₂ := Finset.mem_range.mp hn
      simp only [Equiv.prodComm_apply, Prod.swap, g_col, hn', ↓reduceIte, f,
        ← (Real.hasSum_mittagLeffler hα (β * (n : ℝ) + γ) a).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [show α * (m : ℝ) + (β * (n : ℝ) + γ) = α * (m : ℝ) + β * (n : ℝ) + γ by ring]
      ring
    · intro n hn
      have hge : ¬ n < N₂ := by simpa [Finset.mem_range] using hn
      simp [Equiv.prodComm_apply, Prod.swap, g_col, hge]
  rw [← heq_mul, ← heq_row, ← heq_col]
  exact hnorm_biv

/-- Exponential growth bound for the bivariate Mittag-Leffler function:
for $\alpha, \beta, \gamma > 0$ and $x, y \in \mathbb{R}$, there exist $C, c > 0$ such that
$|E_{\alpha, \beta, \gamma}(x u^\alpha, y u^\beta)| \le C e^{c u}$ for all $u \ge 0$. -/
theorem abs_bivariateMittagLeffler_rpow_le_exp {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (x y : ℝ) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ u ≥ (0 : ℝ),
      |bivariateMittagLeffler α β γ (x * u ^ α) (y * u ^ β)| ≤ C * Real.exp (c * u) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 - γ / 2) / α)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((1 - γ / 2) / β)
  obtain ⟨Ca, hCa, ca, hca, hbd_a⟩ := abs_mittagLeffler_rpow_le_exp hα (half_pos hγ) |x|
  obtain ⟨Cb, hCb, cb, hcb, hbd_b⟩ := abs_mittagLeffler_rpow_le_exp hβ (half_pos hγ) |y|
  choose Cr hCr cr hcr hrow_bd using fun m ↦ bivariate_row_term_le_exp hα hβ hγ x y m
  choose Cc hCc cc hcc hcol_bd using fun n ↦ bivariate_row_term_le_exp hβ hα hγ y x n
  let C_row : ℝ := ∑ m ∈ Finset.range N₁, Cr m
  let c_row : ℝ := 1 + ∑ m ∈ Finset.range N₁, cr m
  let C_col : ℝ := ∑ n ∈ Finset.range N₂, Cc n
  let c_col : ℝ := 1 + ∑ n ∈ Finset.range N₂, cc n
  have hC_row_nn : 0 ≤ C_row := Finset.sum_nonneg fun m _ ↦ (hCr m).le
  have hC_col_nn : 0 ≤ C_col := Finset.sum_nonneg fun n _ ↦ (hCc n).le
  have hc_row_pos : 0 < c_row := by
    have : 0 ≤ ∑ m ∈ Finset.range N₁, cr m := Finset.sum_nonneg fun m _ ↦ (hcr m).le
    linarith
  have hc_col_pos : 0 < c_col := by
    have : 0 ≤ ∑ n ∈ Finset.range N₂, cc n := Finset.sum_nonneg fun n _ ↦ (hcc n).le
    linarith
  let C_tot : ℝ := Ca * Cb + C_row + C_col
  let c_tot : ℝ := max (ca + cb) (max c_row c_col)
  refine ⟨C_tot, by positivity, c_tot, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun u hu ↦ ?_⟩
  have hdom := bivariate_dom_le_blocks hα hβ hγ N₁ N₂ hN₁ hN₂ x y u hu
  have hmain_bd : Real.mittagLeffler α (γ / 2) (|x| * u ^ α) *
      Real.mittagLeffler β (γ / 2) (|y| * u ^ β) ≤ (Ca * Cb) * Real.exp (c_tot * u) := by
    have ha_le := (le_abs_self _).trans (hbd_a u hu)
    have hb_le := (le_abs_self _).trans (hbd_b u hu)
    have hb0 : 0 ≤ Real.mittagLeffler β (γ / 2) (|y| * u ^ β) :=
      mittagLeffler_nonneg_of_nonneg hβ (half_pos hγ)
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hu _))
    calc Real.mittagLeffler α (γ / 2) (|x| * u ^ α) * Real.mittagLeffler β (γ / 2) (|y| * u ^ β)
        ≤ (Ca * Real.exp (ca * u)) * (Cb * Real.exp (cb * u)) :=
          mul_le_mul ha_le hb_le hb0 (by positivity)
      _ = (Ca * Cb) * Real.exp ((ca + cb) * u) := by rw [add_mul, Real.exp_add]; ring
      _ ≤ (Ca * Cb) * Real.exp (c_tot * u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hu)) (by positivity)
  have hrow_bd_tot :
      ∑ m ∈ Finset.range N₁,
        (|x| * u ^ α) ^ m * Real.mittagLeffler β (α * (m : ℝ) + γ) (|y| * u ^ β) ≤
      C_row * Real.exp (c_tot * u) := by
    calc ∑ m ∈ Finset.range N₁,
          (|x| * u ^ α) ^ m * Real.mittagLeffler β (α * (m : ℝ) + γ) (|y| * u ^ β)
        ≤ ∑ m ∈ Finset.range N₁, Cr m * Real.exp (cr m * u) :=
          Finset.sum_le_sum fun m _ ↦ hrow_bd m u hu
      _ ≤ ∑ m ∈ Finset.range N₁, Cr m * Real.exp (c_tot * u) := by
          refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right ?_ hu)) (hCr m).le
          have hle1 : cr m ≤ ∑ k ∈ Finset.range N₁, cr k :=
            Finset.single_le_sum (fun k _ ↦ (hcr k).le) hm
          have hle2 : c_row ≤ c_tot := (le_max_left _ _).trans (le_max_right _ _)
          linarith
      _ = C_row * Real.exp (c_tot * u) := by rw [← Finset.sum_mul]
  have hcol_bd_tot :
      ∑ n ∈ Finset.range N₂,
        (|y| * u ^ β) ^ n * Real.mittagLeffler α (β * (n : ℝ) + γ) (|x| * u ^ α) ≤
      C_col * Real.exp (c_tot * u) := by
    calc ∑ n ∈ Finset.range N₂,
          (|y| * u ^ β) ^ n * Real.mittagLeffler α (β * (n : ℝ) + γ) (|x| * u ^ α)
        ≤ ∑ n ∈ Finset.range N₂, Cc n * Real.exp (cc n * u) :=
          Finset.sum_le_sum fun n _ ↦ hcol_bd n u hu
      _ ≤ ∑ n ∈ Finset.range N₂, Cc n * Real.exp (c_tot * u) := by
          refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right ?_ hu)) (hCc n).le
          have hle1 : cc n ≤ ∑ k ∈ Finset.range N₂, cc k :=
            Finset.single_le_sum (fun k _ ↦ (hcc k).le) hn
          have hle2 : c_col ≤ c_tot := (le_max_right _ _).trans (le_max_right _ _)
          linarith
      _ = C_col * Real.exp (c_tot * u) := by rw [← Finset.sum_mul]
  calc |bivariateMittagLeffler α β γ (x * u ^ α) (y * u ^ β)|
      ≤ Real.mittagLeffler α (γ / 2) (|x| * u ^ α) * Real.mittagLeffler β (γ / 2) (|y| * u ^ β) +
          (∑ m ∈ Finset.range N₁,
            (|x| * u ^ α) ^ m * Real.mittagLeffler β (α * (m : ℝ) + γ) (|y| * u ^ β)) +
          (∑ n ∈ Finset.range N₂,
            (|y| * u ^ β) ^ n * Real.mittagLeffler α (β * (n : ℝ) + γ) (|x| * u ^ α)) := hdom
    _ ≤ (Ca * Cb) * Real.exp (c_tot * u) + C_row * Real.exp (c_tot * u) +
          C_col * Real.exp (c_tot * u) := add_le_add (add_le_add hmain_bd hrow_bd_tot) hcol_bd_tot
    _ = C_tot * Real.exp (c_tot * u) := by dsimp only [C_tot]; ring

end ExpOrderBounds

section AbsContAndIteratedExpOrder

private lemma psi_lower_linear_bound {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci 0 ψ)
    {b : ℝ} (hb : 0 < b) :
    ∃ δ > (0 : ℝ), ∃ K > (0 : ℝ),
      (∀ x ∈ Icc (0 : ℝ) b, δ * x ≤ ψ x - ψ 0) ∧
      (∀ x ∈ Ioo (0 : ℝ) b, deriv ψ x ≤ K) := by
  have hψ_ic := hψ.isIncreasingC1On hb
  have hcont_d : ContinuousOn (derivWithin ψ (Icc 0 b)) (Icc 0 b) :=
    hψ_ic.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl
  obtain ⟨y_min, hy_min, hy_min_le⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) hcont_d
  obtain ⟨y_max, hy_max, hy_max_le⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.le) hcont_d
  let δ := derivWithin ψ (Icc 0 b) y_min
  let K := max (derivWithin ψ (Icc 0 b) y_max) 1
  have hδ_pos : 0 < δ := hψ_ic.derivWithin_pos hy_min
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨δ, hδ_pos, K, hK_pos, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp
    · have hcont_x : ContinuousOn ψ (Icc 0 x) :=
        hψ.continuousOn.mono (Icc_subset_Ici_self)
      have hderiv_x : ∀ t ∈ Ioo 0 x, HasDerivAt ψ (deriv ψ t) t := fun t ht ↦
        hψ.hasDerivAt ht.1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hx0 hcont_x hderiv_x
      have hc_oo : c ∈ Ioo 0 b := ⟨hc.1, hc.2.trans_le hx.2⟩
      have hdc : deriv ψ c = derivWithin ψ (Icc 0 b) c := hψ_ic.deriv_eq_derivWithin hc_oo
      have hge : δ ≤ deriv ψ c := by rw [hdc]; exact hy_min_le (Ioo_subset_Icc_self hc_oo)
      rw [sub_zero] at hslope
      have hdiv := (eq_div_iff hx0.ne').mp hslope
      nlinarith
  · rw [hψ_ic.deriv_eq_derivWithin hx]
    exact (hy_max_le (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)

private lemma contDiffOn_prabhakarKernel_Ioi {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ r : ℕ, ∀ μ w : ℝ, ContDiffOn ℝ r (Real.prabhakarKernel ρ μ w 1) (Ioi 0)
  | 0, μ, w => by
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    exact (Real.hasDerivAt_prabhakarKernel_of_pos hρ μ w 1
      (mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  | r + 1, μ, w => by
    have hih := contDiffOn_prabhakarKernel_Ioi hρ r (μ - 1) w
    have hdiff : DifferentiableOn ℝ (Real.prabhakarKernel ρ μ w 1) (Ioi 0) := fun x hx ↦
      (Real.hasDerivAt_prabhakarKernel_of_pos hρ μ w 1
        (mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
    have hdeq : EqOn (deriv (Real.prabhakarKernel ρ μ w 1))
        (Real.prabhakarKernel ρ (μ - 1) w 1) (Ioi 0) := fun x hx ↦
      (Real.hasDerivAt_prabhakarKernel_of_pos hρ μ w 1 (mem_Ioi.mp hx)).deriv
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hdiff, by simp, hih.congr hdeq⟩

private lemma eqOn_iteratedPsiDeriv_of_isOpen' {s : Set ℝ} {ψ f g : ℝ → ℝ}
    (h : EqOn f g s) (hs : IsOpen s) :
    ∀ n : ℕ, EqOn (iteratedPsiDeriv n ψ f) (iteratedPsiDeriv n ψ g) s
  | 0 => h
  | n + 1 => fun t ht ↦ by
      rw [iteratedPsiDeriv_succ, iteratedPsiDeriv_succ, psiDeriv_def, psiDeriv_def,
        ((eqOn_iteratedPsiDeriv_of_isOpen' h hs n).eventuallyEq_of_mem
          (hs.mem_nhds ht)).deriv_eq]

private lemma iteratedPsiDeriv_comp_psi_sub {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci 0 ψ) :
    ∀ k : ℕ, ∀ G : ℝ → ℝ, ContDiffOn ℝ k G (Ioi 0) →
      EqOn (iteratedPsiDeriv k ψ (fun τ ↦ G (ψ τ - ψ 0)))
        (fun τ ↦ iteratedDeriv k G (ψ τ - ψ 0)) (Ioi 0)
  | 0, G, _ => fun τ _ ↦ by simp [iteratedPsiDeriv_zero]
  | k + 1, G, hG => fun τ hτ ↦ by
    have hmaps : MapsTo (fun τ ↦ ψ τ - ψ 0) (Ioi 0) (Ioi 0) := fun x hx ↦
      sub_pos.mpr (hψ.strictMonoOn self_mem_Ici (le_of_lt hx) hx)
    have hG' : ContDiffOn ℝ ((k : ℕ∞ω) + 1) G (Ioi 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hG
    have hG_s := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hG'
    have hst : EqOn (psiDeriv ψ (fun x ↦ G (ψ x - ψ 0)))
        (fun x ↦ deriv G (ψ x - ψ 0)) (Ioi 0) := fun r hr ↦ by
      have hdG := (hG_s.1.differentiableAt (isOpen_Ioi.mem_nhds (hmaps hr))).hasDerivAt
      have hdψ := (hψ.hasDerivAt hr).sub_const (ψ 0)
      have hcomp : HasDerivAt (fun x ↦ G (ψ x - ψ 0))
          (deriv G (ψ r - ψ 0) * deriv ψ r) r := hdG.comp r hdψ
      rw [psiDeriv_def, hcomp.deriv, smul_eq_mul, mul_left_comm,
        inv_mul_cancel₀ (hψ.deriv_pos hr).ne', mul_one]
    rw [iteratedPsiDeriv_succ', eqOn_iteratedPsiDeriv_of_isOpen' hst isOpen_Ioi k hτ,
      iteratedPsiDeriv_comp_psi_sub hψ k (deriv G) hG_s.2.2 hτ, iteratedDeriv_succ']

private lemma prabhakarKernel_one_sub_nat {ρ : ℝ} (hρ : 0 < ρ) (w : ℝ) :
    ∀ m : ℕ, 1 ≤ m → ∀ u > (0 : ℝ),
      Real.prabhakarKernel ρ (1 - (m : ℝ)) w 1 u =
        w * Real.prabhakarKernel ρ (ρ + 1 - (m : ℝ)) w 1 u := by
  intro m hm u hu
  rw [Real.prabhakarKernel_def, Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
    Real.prabhakar_one_gamma,
    ← (Real.hasSum_mittagLeffler hρ (1 - (m : ℝ)) (w * u ^ ρ)).tsum_eq,
    ← (Real.hasSum_mittagLeffler hρ (ρ + 1 - (m : ℝ)) (w * u ^ ρ)).tsum_eq]
  have hsum := (Real.hasSum_mittagLeffler hρ (1 - (m : ℝ)) (w * u ^ ρ)).summable
  rw [hsum.tsum_eq_zero_add]
  have hgam0 : Real.Gamma (1 - (m : ℝ)) = 0 := by
    have hm1 : 1 - (m : ℝ) = -(((m - 1 : ℕ) : ℝ)) := by
      have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hm).symm
      linarith
    rw [hm1]
    exact Real.Gamma_neg_nat_eq_zero (m - 1)
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, hgam0, div_zero, zero_add]
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [pow_succ', mul_pow, show ρ * ((j + 1 : ℕ) : ℝ) + (1 - (m : ℝ)) =
      ρ * (j : ℝ) + (ρ + 1 - (m : ℝ)) by push_cast; ring,
    show ρ + 1 - (m : ℝ) - 1 = (1 - (m : ℝ) - 1) + ρ by ring, Real.rpow_add hu]
  ring

private lemma abs_mittagLeffler_rpow_le_of_le {α β w u b : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hu : 0 ≤ u) (hub : u ≤ b) :
    |Real.mittagLeffler α β (w * u ^ α)| ≤ Real.mittagLeffler α β (|w| * b ^ α) := by
  have hb0 : 0 ≤ b := hu.trans hub
  have hgam : ∀ n : ℕ, 0 < Real.Gamma (α * (n : ℝ) + β) := fun n ↦
    Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos (mul_nonneg hα.le (Nat.cast_nonneg _)) hβ)
  rw [← (Real.hasSum_mittagLeffler hα β (w * u ^ α)).tsum_eq,
    ← (Real.hasSum_mittagLeffler hα β (|w| * b ^ α)).tsum_eq]
  have hs1 : Summable fun n : ℕ ↦ |(w * u ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)| :=
    summable_abs_pow_div_gamma hα β (w * u ^ α)
  have hs1_norm : Summable fun n : ℕ ↦ ‖(w * u ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)‖ := by
    simpa only [Real.norm_eq_abs] using hs1
  have hs2 : Summable fun n : ℕ ↦ (|w| * b ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β) := by
    have hs := summable_abs_pow_div_gamma hα β (|w| * b ^ α)
    refine hs.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (by positivity) _),
      abs_of_pos (hgam n)]
  have hnorm : |∑' n : ℕ, (w * u ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)| ≤
      ∑' n : ℕ, |(w * u ^ α) ^ n / Real.Gamma (α * (n : ℝ) + β)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs1_norm
  refine hnorm.trans (hs1.tsum_le_tsum (fun n ↦ ?_) hs2)
  rw [abs_div, abs_of_pos (hgam n)]
  refine div_le_div_of_nonneg_right ?_ (hgam n).le
  rw [abs_pow, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu _)]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hub hα.le) (abs_nonneg _)) n

private lemma abs_bivariateMittagLeffler_rpow_le_of_le {α β γ x y u b : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 ≤ u) (hub : u ≤ b) :
    |bivariateMittagLeffler α β γ (x * u ^ α) (y * u ^ β)| ≤
      bivariateMittagLeffler α β γ (|x| * b ^ α) (|y| * b ^ β) := by
  have hb0 : 0 ≤ b := hu.trans hub
  have hgam : ∀ p : ℕ × ℕ, 0 < Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ) := fun p ↦
    Real.Gamma_pos_of_pos
      (by nlinarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2])
  rw [bivariateMittagLeffler_def, bivariateMittagLeffler_def]
  have hs1 := summable_norm_bivariateMittagLeffler_term hα hβ γ (x * u ^ α) (y * u ^ β)
  have hs2 := (summable_norm_bivariateMittagLeffler_term hα hβ γ
    (|x| * b ^ α) (|y| * b ^ β)).of_norm
  have hnorm : |∑' p : ℕ × ℕ, (x * u ^ α) ^ p.1 * (y * u ^ β) ^ p.2 /
        Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ)| ≤
      ∑' p : ℕ × ℕ, ‖(x * u ^ α) ^ p.1 * (y * u ^ β) ^ p.2 /
        Real.Gamma (α * (p.1 : ℝ) + β * (p.2 : ℝ) + γ)‖ :=
    norm_tsum_le_tsum_norm hs1
  refine hnorm.trans (hs1.tsum_le_tsum (fun p ↦ ?_) hs2)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hu _), abs_of_nonneg (Real.rpow_nonneg hu _),
    abs_of_pos (hgam p)]
  refine div_le_div_of_nonneg_right ?_ (hgam p).le
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hub hα.le) (abs_nonneg _)) _)
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hub hβ.le) (abs_nonneg _)) _)
    (by positivity) (by positivity)

private lemma intervalIntegrable_deriv_mul_psi_sub_rpow {ψ g' : ℝ → ℝ} {γ b C : ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) (hγ : 0 < γ) (hb : 0 < b)
    (hmeas : AEStronglyMeasurable g' (volume.restrict (Ioo 0 b)))
    (hbd : ∀ x ∈ Ioo (0 : ℝ) b,
      ‖g' x‖ ≤ C * deriv ψ x * (ψ x - ψ 0) ^ (γ - 1)) (hC : 0 ≤ C) :
    IntervalIntegrable g' volume 0 b := by
  obtain ⟨δ, hδ, K, hK, hlow, hupp⟩ := psi_lower_linear_bound hψ hb
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le]
  by_cases hγ1 : 1 ≤ γ
  · let B_const : ℝ := C * K * (ψ b - ψ 0) ^ (γ - 1)
    have hdom : IntegrableOn (fun _ : ℝ ↦ B_const) (Ioo 0 b) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun x hx ↦ ?_))
    have hψx0 : 0 ≤ ψ x - ψ 0 := sub_nonneg.mpr (hψ.strictMonoOn.monotoneOn le_rfl hx.1.le hx.1.le)
    have hψxb : ψ x - ψ 0 ≤ ψ b - ψ 0 :=
      sub_le_sub_right (hψ.strictMonoOn.monotoneOn hx.1.le hb.le hx.2.le) _
    have hp : (ψ x - ψ 0) ^ (γ - 1) ≤ (ψ b - ψ 0) ^ (γ - 1) :=
      Real.rpow_le_rpow hψx0 hψxb (by linarith)
    calc ‖g' x‖ ≤ C * deriv ψ x * (ψ x - ψ 0) ^ (γ - 1) := hbd x hx
      _ ≤ C * K * (ψ b - ψ 0) ^ (γ - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hupp x hx) hC) hp
            (Real.rpow_nonneg hψx0 _) (mul_nonneg hC hK.le)
  · have hγ_lt : γ < 1 := lt_of_not_ge hγ1
    let B_const : ℝ := C * K * δ ^ (γ - 1)
    have hint_rpow : IntervalIntegrable (fun x : ℝ ↦ B_const * x ^ (γ - 1)) volume 0 b :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < γ - 1)).const_mul B_const
    have hdom : IntegrableOn (fun x : ℝ ↦ B_const * x ^ (γ - 1)) (Ioo 0 b) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hint_rpow
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun x hx ↦ ?_))
    have hx_pos : 0 < x := hx.1
    have hψx0 : 0 < ψ x - ψ 0 := sub_pos.mpr (hψ.strictMonoOn self_mem_Ici hx.1.le hx.1)
    have hlow_x : δ * x ≤ ψ x - ψ 0 := hlow x (Ioo_subset_Icc_self hx)
    have hp : (ψ x - ψ 0) ^ (γ - 1) ≤ (δ * x) ^ (γ - 1) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hδ hx_pos) hlow_x (by linarith)
    rw [Real.mul_rpow hδ.le hx_pos.le] at hp
    calc ‖g' x‖ ≤ C * deriv ψ x * (ψ x - ψ 0) ^ (γ - 1) := hbd x hx
      _ ≤ C * K * (δ ^ (γ - 1) * x ^ (γ - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hupp x hx) hC) hp
            (Real.rpow_nonneg hψx0.le _) (mul_nonneg hC hK.le)
      _ = B_const * x ^ (γ - 1) := by dsimp only [B_const]; ring

/-- Local absolute continuity of `stomachAlcohol` on every compact interval $[0, b]$ ($b > 0$)
for **all** $\alpha > 0$ and `IsPsiScaleOnIci 0 ψ`. -/
theorem isAbsContOn_stomachAlcohol {α : ℝ} (hα : 0 < α) (k₁ A₀ : ℝ) {ψ : ℝ → ℝ}
    (hψ : IsPsiScaleOnIci 0 ψ) {b : ℝ} (hb : 0 < b) :
    IsAbsContOn (stomachAlcohol α k₁ A₀ ψ) 0 b := by
  let g' : ℝ → ℝ := fun x ↦
    A₀ * (-k₁) * deriv ψ x * (ψ x - ψ 0) ^ (α - 1) *
      Real.mittagLeffler α α (-k₁ * (ψ x - ψ 0) ^ α)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt (stomachAlcohol α k₁ A₀ ψ) (g' x) x := by
    intro x hx
    have hcongr : EqOn (stomachAlcohol α k₁ A₀ ψ)
        (fun τ ↦ A₀ * Real.prabhakarKernel α 1 (-k₁) 1 (ψ τ - ψ 0)) (Ioo 0 b) := fun τ _ ↦ by
      dsimp only
      rw [stomachAlcohol_def, Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
        sub_self, Real.rpow_zero, one_mul, Real.mittagLefflerOne_def]
    have hev : stomachAlcohol α k₁ A₀ ψ =ᶠ[𝓝 x]
        fun τ ↦ A₀ * Real.prabhakarKernel α 1 (-k₁) 1 (ψ τ - ψ 0) :=
      hcongr.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
    have hu : 0 < ψ x - ψ 0 := sub_pos.mpr (hψ.strictMonoOn self_mem_Ici hx.1.le hx.1)
    have h1 := (Real.hasDerivAt_prabhakarKernel_of_pos hα 1 (-k₁) 1 hu).comp x
      ((hψ.hasDerivAt hx.1).sub_const (ψ 0))
    have h2 := h1.const_mul A₀
    have hshift : Real.prabhakarKernel α (1 - 1) (-k₁) 1 (ψ x - ψ 0) =
        (-k₁) * ((ψ x - ψ 0) ^ (α - 1) *
          Real.mittagLeffler α α (-k₁ * (ψ x - ψ 0) ^ α)) := by
      have h := prabhakarKernel_one_sub_nat hα (-k₁) 1 le_rfl (ψ x - ψ 0) hu
      rw [Nat.cast_one, add_sub_cancel_right] at h
      rw [h, Real.prabhakarKernel_def, Real.prabhakar_one_gamma]
    have hg'_eq : A₀ * (Real.prabhakarKernel α (1 - 1) (-k₁) 1 (ψ x - ψ 0) * deriv ψ x) = g' x := by
      rw [hshift]; dsimp only [g']; ring
    rw [hg'_eq] at h2
    exact h2.congr_of_eventuallyEq hev
  have hcont_g' : ContinuousOn g' (Ioo 0 b) := by
    have hIoo_sub : Ioo (0 : ℝ) b ⊆ Ici 0 := Ioo_subset_Icc_self.trans Icc_subset_Ici_self
    have hψd : ContinuousOn (deriv ψ) (Ioo 0 b) :=
      ((hψ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
        hIoo_sub).congr fun x hx ↦ hψ.deriv_eq_derivWithin hx.1
    have hml : Continuous (Real.mittagLeffler α α) :=
      (Real.contDiff_prabhakar hα α 1).continuous.congr fun x ↦ by
        rw [Real.prabhakar_one_gamma]
    have hsub : ContinuousOn (fun x ↦ ψ x - ψ 0) (Ioo 0 b) :=
      (hψ.continuousOn.mono hIoo_sub).sub continuousOn_const
    refine (((continuousOn_const.mul hψd).mul
      (hsub.rpow_const fun x hx ↦
        Or.inl (sub_pos.mpr (hψ.strictMonoOn self_mem_Ici hx.1.le hx.1)).ne')).mul
      (hml.continuousOn.comp (continuousOn_const.mul (hsub.rpow_const fun _ _ ↦
        Or.inr hα.le)) (mapsTo_univ _ _)))
  let ub := ψ b - ψ 0
  have hub_nn : 0 ≤ ub := sub_nonneg.mpr (hψ.strictMonoOn.monotoneOn le_rfl hb.le hb.le)
  let M_ml := Real.mittagLeffler α α (|-k₁| * ub ^ α)
  have hM_nn : 0 ≤ M_ml :=
    mittagLeffler_nonneg_of_nonneg hα hα (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hub_nn _))
  have hbd : ∀ x ∈ Ioo (0 : ℝ) b,
      ‖g' x‖ ≤ (|A₀| * |-k₁| * M_ml) * deriv ψ x * (ψ x - ψ 0) ^ (α - 1) := fun x hx ↦ by
    have hψx0 : 0 ≤ ψ x - ψ 0 := sub_nonneg.mpr (hψ.strictMonoOn.monotoneOn le_rfl hx.1.le hx.1.le)
    have hψxb : ψ x - ψ 0 ≤ ub :=
      sub_le_sub_right (hψ.strictMonoOn.monotoneOn hx.1.le hb.le hx.2.le) _
    have hml := abs_mittagLeffler_rpow_le_of_le hα hα hψx0 hψxb (w := -k₁)
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (hψ.deriv_pos hx.1), abs_of_nonneg (Real.rpow_nonneg hψx0 _)]
    calc |A₀| * |-k₁| * deriv ψ x * (ψ x - ψ 0) ^ (α - 1) *
          |Real.mittagLeffler α α (-k₁ * (ψ x - ψ 0) ^ α)|
        ≤ |A₀| * |-k₁| * deriv ψ x * (ψ x - ψ 0) ^ (α - 1) * M_ml :=
          mul_le_mul_of_nonneg_left hml (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
            (abs_nonneg _)) (hψ.deriv_pos hx.1).le) (Real.rpow_nonneg hψx0 _))
      _ = (|A₀| * |-k₁| * M_ml) * deriv ψ x * (ψ x - ψ 0) ^ (α - 1) := by ring
  have hint := intervalIntegrable_deriv_mul_psi_sub_rpow hψ hα hb
    (hcont_g'.aestronglyMeasurable measurableSet_Ioo) hbd (by positivity)
  exact isAbsContOn_of_continuousOn_hasDerivAt_intervalIntegrable hb.le
    ((continuousOn_stomachAlcohol hα k₁ A₀ hψ).mono Icc_subset_Ici_self) hderiv hint

/-- Local absolute continuity of `bloodAlcohol` on every compact interval $[0, b]$ ($b > 0$)
for **all** $\alpha, \beta > 0$ and `IsPsiScaleOnIci 0 ψ`. -/
theorem isAbsContOn_bloodAlcohol {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k₁ k₂ A₀ B₀ : ℝ)
    {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci 0 ψ) {b : ℝ} (hb : 0 < b) :
    IsAbsContOn (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) 0 b := by
  let F : ℝ → ℝ := fun τ ↦ forcedMittagLefflerKernel α β k₁ k₂ (ψ τ - ψ 0)
  have hF_ac : IsAbsContOn F 0 b := by
    let g' : ℝ → ℝ := fun x ↦
      deriv ψ x * ((ψ x - ψ 0) ^ (β - 1) *
        bivariateMittagLeffler α β β (-k₁ * (ψ x - ψ 0) ^ α) (-k₂ * (ψ x - ψ 0) ^ β))
    have hcd1 := (contDiffOn_and_iteratedDeriv_forcedMittagLefflerKernel hα hβ k₁ k₂ 1)
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt F (g' x) x := fun x hx ↦ by
      have hu : 0 < ψ x - ψ 0 := sub_pos.mpr (hψ.strictMonoOn self_mem_Ici hx.1.le hx.1)
      have hda_G : HasDerivAt (forcedMittagLefflerKernel α β k₁ k₂)
          (iteratedDeriv 1 (forcedMittagLefflerKernel α β k₁ k₂) (ψ x - ψ 0)) (ψ x - ψ 0) := by
        have hdiff := (hcd1.1.differentiableOn one_ne_zero (ψ x - ψ 0) hu).differentiableAt
          (isOpen_Ioi.mem_nhds hu)
        simpa only [← iteratedDeriv_one] using hdiff.hasDerivAt
      have hcomp := hda_G.comp x ((hψ.hasDerivAt hx.1).sub_const (ψ 0))
      have hval : iteratedDeriv 1 (forcedMittagLefflerKernel α β k₁ k₂) (ψ x - ψ 0) =
          (ψ x - ψ 0) ^ (β - 1) *
            bivariateMittagLeffler α β β (-k₁ * (ψ x - ψ 0) ^ α) (-k₂ * (ψ x - ψ 0) ^ β) := by
        rw [hcd1.2 (ψ x - ψ 0) hu, Nat.cast_one, show β + 1 - 1 = β by ring,
          ← rpow_mul_bivariateMittagLeffler_eq_tsum_prabhakarKernel hα hβ β (-k₁) (-k₂) hu]
      rw [hval] at hcomp
      dsimp only [F]
      rw [show g' x =
        ((ψ x - ψ 0) ^ (β - 1) *
          bivariateMittagLeffler α β β (-k₁ * (ψ x - ψ 0) ^ α) (-k₂ * (ψ x - ψ 0) ^ β)) *
        deriv ψ x by dsimp only [g']; ring]
      exact hcomp
    have hcont_F : ContinuousOn F (Icc 0 b) := by
      refine (continuousOn_forcedMittagLefflerKernel hα hβ k₁ k₂).comp
        ((hψ.continuousOn.mono Icc_subset_Ici_self).sub continuousOn_const) fun x hx ↦ ?_
      exact sub_nonneg.mpr (hψ.strictMonoOn.monotoneOn le_rfl hx.1 hx.1)
    have hmeas_g' : AEStronglyMeasurable g' (volume.restrict (Ioo 0 b)) := by
      have hF_diff : ∀ x ∈ Ioo (0 : ℝ) b, deriv F x = g' x := fun x hx ↦ (hderiv x hx).deriv
      have hF_cd : ContDiffOn ℝ 1 F (Ioo 0 b) := by
        have hIoo_sub : Ioo (0 : ℝ) b ⊆ Ici 0 := Ioo_subset_Icc_self.trans Icc_subset_Ici_self
        have hcomp_cd : ContDiffOn ℝ 1 (ψ · - ψ 0) (Ioo 0 b) :=
          (hψ.contDiffOn.mono hIoo_sub).sub contDiffOn_const
        refine hcd1.1.comp hcomp_cd fun x hx ↦
          sub_pos.mpr (hψ.strictMonoOn self_mem_Ici hx.1.le hx.1)
      have hc : ContinuousOn (deriv F) (Ioo 0 b) :=
        ((hF_cd.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl).congr
          fun x hx ↦ (derivWithin_of_isOpen isOpen_Ioo hx).symm)
      exact (hc.congr fun x hx ↦ (hF_diff x hx).symm).aestronglyMeasurable measurableSet_Ioo
    let ub := ψ b - ψ 0
    have hub_nn : 0 ≤ ub := sub_nonneg.mpr (hψ.strictMonoOn.monotoneOn le_rfl hb.le hb.le)
    let M_biv := bivariateMittagLeffler α β β (|-k₁| * ub ^ α) (|-k₂| * ub ^ β)
    have hM_nn : 0 ≤ M_biv := by
      dsimp only [M_biv]
      rw [bivariateMittagLeffler_def]
      refine tsum_nonneg fun p ↦ ?_
      have hgp : 0 < α * (p.1 : ℝ) + β * (p.2 : ℝ) + β := by positivity
      exact div_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg hub_nn _)) _) (pow_nonneg (mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg hub_nn _)) _)) (Real.Gamma_pos_of_pos hgp).le
    have hbd : ∀ x ∈ Ioo (0 : ℝ) b,
        ‖g' x‖ ≤ M_biv * deriv ψ x * (ψ x - ψ 0) ^ (β - 1) := fun x hx ↦ by
      have hψx0 : 0 ≤ ψ x - ψ 0 :=
        sub_nonneg.mpr (hψ.strictMonoOn.monotoneOn le_rfl hx.1.le hx.1.le)
      have hψxb : ψ x - ψ 0 ≤ ub :=
        sub_le_sub_right (hψ.strictMonoOn.monotoneOn hx.1.le hb.le hx.2.le) _
      have hbiv := abs_bivariateMittagLeffler_rpow_le_of_le hα hβ hβ hψx0 hψxb
        (x := -k₁) (y := -k₂)
      dsimp only [g']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hψ.deriv_pos hx.1),
        abs_of_nonneg (Real.rpow_nonneg hψx0 _)]
      calc deriv ψ x * ((ψ x - ψ 0) ^ (β - 1) *
            |bivariateMittagLeffler α β β (-k₁ * (ψ x - ψ 0) ^ α) (-k₂ * (ψ x - ψ 0) ^ β)|)
          ≤ deriv ψ x * ((ψ x - ψ 0) ^ (β - 1) * M_biv) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbiv
              (Real.rpow_nonneg hψx0 _)) (hψ.deriv_pos hx.1).le
        _ = M_biv * deriv ψ x * (ψ x - ψ 0) ^ (β - 1) := by ring
    have hint := intervalIntegrable_deriv_mul_psi_sub_rpow hψ hβ hb hmeas_g' hbd hM_nn
    exact isAbsContOn_of_continuousOn_hasDerivAt_intervalIntegrable hb.le hcont_F hderiv hint
  have hcomb : IsAbsContOn (fun τ ↦ stomachAlcohol β k₂ B₀ ψ τ + (k₁ * A₀) * F τ) 0 b :=
    (isAbsContOn_stomachAlcohol hβ k₂ B₀ hψ hb).add (hF_ac.const_mul (k₁ * A₀))
  refine hcomb.congr fun t ht ↦ ?_
  dsimp only [F]
  rw [bloodAlcohol_eq_forcedMittagLefflerKernel hα hβ k₁ k₂ A₀ B₀ hψ ht.1, stomachAlcohol_def]

/-- Uniform $\psi$-exponential order exponent $c > 0$ for all iterated $\psi$-derivatives
`iteratedPsiDeriv k ψ (stomachAlcohol α k₁ A₀ ψ)` with $k \le \lceil\alpha\rceil$. -/
theorem exists_isPsiExpOrder_stomachAlcohol_iteratedPsiDeriv {α : ℝ} (hα : 0 < α)
    (k₁ A₀ : ℝ) {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci 0 ψ) :
    ∃ c > (0 : ℝ), ∀ k ≤ Nat.ceil α,
      IsPsiExpOrder ψ c (iteratedPsiDeriv k ψ (stomachAlcohol α k₁ A₀ ψ)) := by
  let G : ℝ → ℝ := fun u ↦ A₀ * Real.mittagLefflerOne α (-k₁ * u ^ α)
  have hG_eq : EqOn G (fun u ↦ A₀ * Real.prabhakarKernel α 1 (-k₁) 1 u) (Ioi 0) :=
    fun u _ ↦ by
      dsimp only [G]
      rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, sub_self, Real.rpow_zero, one_mul,
        Real.mittagLefflerOne_def]
  have hsto_eq : EqOn (stomachAlcohol α k₁ A₀ ψ) (fun τ ↦ G (ψ τ - ψ 0)) (Ioi 0) :=
    fun τ _ ↦ by simp [G, stomachAlcohol_def]
  have hcd : ∀ k : ℕ, ContDiffOn ℝ k G (Ioi 0) := fun k ↦
    (contDiffOn_const.mul (contDiffOn_prabhakarKernel_Ioi hα k 1 (-k₁))).congr
      (fun u hu ↦ hG_eq hu)
  have hsingle : ∀ k : ℕ, ∃ c > (0 : ℝ),
      k ≤ Nat.ceil α → IsPsiExpOrder ψ c (iteratedPsiDeriv k ψ (stomachAlcohol α k₁ A₀ ψ)) := by
    intro k
    by_cases hk : k ≤ Nat.ceil α
    · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
      · obtain ⟨C₀, hC₀, c₀, hc₀, hml0⟩ := abs_mittagLeffler_rpow_le_exp hα zero_lt_one (-k₁)
        let T_u := psiShiftInv 0 ψ 1
        have hTu_nn : 0 ≤ T_u := hψ.mapsTo_psiShiftInv (zero_le_one : (0 : ℝ) ≤ 1)
        let M₀ := |A₀| * C₀ * Real.exp (-c₀ * ψ 0) + 1
        refine ⟨c₀, hc₀, fun _ ↦ isPsiExpOrder_iff.mpr
          ⟨M₀, by positivity, T_u, hTu_nn, fun t ht ↦ ?_⟩⟩
        have ht0 : 0 < t := lt_of_le_of_lt hTu_nn ht
        rw [eqOn_iteratedPsiDeriv_of_isOpen' hsto_eq isOpen_Ioi 0 ht0,
          iteratedPsiDeriv_comp_psi_sub hψ 0 G (hcd 0) ht0,
          iteratedDeriv_zero, Real.norm_eq_abs]
        have hu0 : 0 ≤ ψ t - ψ 0 :=
          sub_nonneg.mpr (hψ.strictMonoOn.monotoneOn le_rfl ht0.le ht0.le)
        have hbd := hml0 (ψ t - ψ 0) hu0
        dsimp only [G]
        rw [abs_mul, Real.mittagLefflerOne_def]
        have hexp_eq : Real.exp (c₀ * (ψ t - ψ 0)) =
            Real.exp (-c₀ * ψ 0) * Real.exp (c₀ * ψ t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc |A₀| * |Real.mittagLeffler α 1 (-k₁ * (ψ t - ψ 0) ^ α)|
            ≤ |A₀| * (C₀ * Real.exp (c₀ * (ψ t - ψ 0))) :=
              mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
          _ = (|A₀| * C₀ * Real.exp (-c₀ * ψ 0)) * Real.exp (c₀ * ψ t) := by
              rw [hexp_eq]; ring
          _ ≤ M₀ * Real.exp (c₀ * ψ t) :=
              mul_le_mul_of_nonneg_right (by dsimp only [M₀]; linarith) (Real.exp_pos _).le
      · have hpos_param : 0 < α + 1 - (k : ℝ) := by
          have hk1 : (k : ℝ) ≤ (Nat.ceil α : ℝ) := Nat.cast_le.mpr hk
          linarith [Nat.ceil_lt_add_one hα.le]
        obtain ⟨C_ml, hC_ml, c_ml, hc_ml, hml_bd⟩ :=
          abs_mittagLeffler_rpow_le_exp hα hpos_param (-k₁)
        obtain ⟨C_pow, hC_pow, hpow_bd⟩ := rpow_le_exp_mul hα.le
        let c_k := 1 + c_ml
        let T_u := psiShiftInv 0 ψ 1
        have hTu_nn : 0 ≤ T_u := hψ.mapsTo_psiShiftInv (zero_le_one : (0 : ℝ) ≤ 1)
        let M_k := (|A₀| * |-k₁| * C_pow * C_ml) * Real.exp (-c_k * ψ 0) + 1
        refine ⟨c_k, by positivity, fun _ ↦ isPsiExpOrder_iff.mpr
          ⟨M_k, by positivity, T_u, hTu_nn, fun t ht ↦ ?_⟩⟩
        have ht0 : 0 < t := lt_of_le_of_lt hTu_nn ht
        have hu1 : 1 ≤ ψ t - ψ 0 := by
          have hlt : ψ T_u < ψ t := hψ.strictMonoOn hTu_nn ht0.le ht
          rw [hψ.apply_psiShiftInv zero_le_one] at hlt
          linarith
        have hu0 : 0 < ψ t - ψ 0 := by linarith
        rw [eqOn_iteratedPsiDeriv_of_isOpen' hsto_eq isOpen_Ioi k ht0,
          iteratedPsiDeriv_comp_psi_sub hψ k G (hcd k) ht0]
        dsimp only
        rw [Real.norm_eq_abs,
          (hG_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu0)).iteratedDeriv_eq,
          iteratedDeriv_const_mul_field,
          Real.iteratedDeriv_prabhakarKernel_of_pos hα 1 (-k₁) 1 k hu0,
          prabhakarKernel_one_sub_nat hα (-k₁) k hk0 _ hu0,
          Real.prabhakarKernel_def, Real.prabhakar_one_gamma]
        have hpow_le : (ψ t - ψ 0) ^ (α + 1 - (k : ℝ) - 1) ≤ C_pow * Real.exp (ψ t - ψ 0) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk0
          have hexp1 : (ψ t - ψ 0) ^ (α + 1 - (k : ℝ) - 1) ≤ (ψ t - ψ 0) ^ α :=
            Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
          exact hexp1.trans (hpow_bd (ψ t - ψ 0) hu0.le)
        have hml_le := hml_bd (ψ t - ψ 0) hu0.le
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
        have hexp_eq : Real.exp (c_k * (ψ t - ψ 0)) =
            Real.exp (-c_k * ψ 0) * Real.exp (c_k * ψ t) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_split : Real.exp (ψ t - ψ 0) * Real.exp (c_ml * (ψ t - ψ 0)) =
            Real.exp (c_k * (ψ t - ψ 0)) := by
          rw [← Real.exp_add]; congr 1; dsimp only [c_k]; ring
        calc |A₀| * (|-k₁| * ((ψ t - ψ 0) ^ (α + 1 - (k : ℝ) - 1) *
              |Real.mittagLeffler α (α + 1 - (k : ℝ)) (-k₁ * (ψ t - ψ 0) ^ α)|))
            ≤ |A₀| * (|-k₁| * ((C_pow * Real.exp (ψ t - ψ 0)) *
                (C_ml * Real.exp (c_ml * (ψ t - ψ 0))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul hpow_le hml_le (abs_nonneg _) (by positivity))
                (abs_nonneg _)) (abs_nonneg _)
          _ = (|A₀| * |-k₁| * C_pow * C_ml) * Real.exp (c_k * (ψ t - ψ 0)) := by
              rw [← hexp_split]; ring
          _ = ((|A₀| * |-k₁| * C_pow * C_ml) * Real.exp (-c_k * ψ 0)) *
                Real.exp (c_k * ψ t) := by
              rw [hexp_eq]; ring
          _ ≤ M_k * Real.exp (c_k * ψ t) :=
              mul_le_mul_of_nonneg_right (by dsimp only [M_k]; linarith) (Real.exp_pos _).le
    · exact ⟨1, zero_lt_one, fun hle ↦ (hk hle).elim⟩
  choose c_fun hc_pos hc_exp using hsingle
  let c : ℝ := 1 + ∑ j ∈ Finset.range (Nat.ceil α + 1), c_fun j
  have hc_sum_nn : 0 ≤ ∑ j ∈ Finset.range (Nat.ceil α + 1), c_fun j :=
    Finset.sum_nonneg fun j _ ↦ (hc_pos j).le
  refine ⟨c, by linarith, fun k hk ↦ ?_⟩
  have hmem : k ∈ Finset.range (Nat.ceil α + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hle : c_fun k ≤ c := by
    have h1 : c_fun k ≤ ∑ j ∈ Finset.range (Nat.ceil α + 1), c_fun j :=
      Finset.single_le_sum (fun j _ ↦ (hc_pos j).le) hmem
    dsimp only [c]
    linarith
  exact isPsiExpOrder_mono_exponent hψ hle (hc_exp k hk)

/-- Uniform $\psi$-exponential order exponent $c > 0$ for all iterated $\psi$-derivatives
`iteratedPsiDeriv k ψ (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ)` with $k \le \lceil\beta\rceil$. -/
theorem exists_isPsiExpOrder_bloodAlcohol_iteratedPsiDeriv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (k₁ k₂ A₀ B₀ : ℝ) {ψ : ℝ → ℝ} (hψ : IsPsiScaleOnIci 0 ψ) :
    ∃ c > (0 : ℝ), ∀ k ≤ Nat.ceil β,
      IsPsiExpOrder ψ c (iteratedPsiDeriv k ψ (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ)) := by
  obtain ⟨c₁, hc₁, hsto_exp⟩ := exists_isPsiExpOrder_stomachAlcohol_iteratedPsiDeriv hβ k₂ B₀ hψ
  let G₁ : ℝ → ℝ := fun u ↦ B₀ * Real.mittagLefflerOne β (-k₂ * u ^ β)
  let G₂ : ℝ → ℝ := fun u ↦ (k₁ * A₀) * forcedMittagLefflerKernel α β k₁ k₂ u
  let G : ℝ → ℝ := fun u ↦ G₁ u + G₂ u
  have hG₁_eq : EqOn G₁ (fun u ↦ B₀ * Real.prabhakarKernel β 1 (-k₂) 1 u) (Ioi 0) :=
    fun u _ ↦ by
      dsimp only [G₁]
      rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, sub_self, Real.rpow_zero, one_mul,
        Real.mittagLefflerOne_def]
  have hG₁_cd : ∀ k : ℕ, ContDiffOn ℝ k G₁ (Ioi 0) := fun k ↦
    (contDiffOn_const.mul (contDiffOn_prabhakarKernel_Ioi hβ k 1 (-k₂))).congr
      (fun u hu ↦ hG₁_eq hu)
  have hG₂_cd : ∀ k : ℕ, ContDiffOn ℝ k G₂ (Ioi 0) := fun k ↦
    contDiffOn_const.mul (contDiffOn_and_iteratedDeriv_forcedMittagLefflerKernel hα hβ k₁ k₂ k).1
  have hG_cd : ∀ k : ℕ, ContDiffOn ℝ k G (Ioi 0) := fun k ↦ (hG₁_cd k).add (hG₂_cd k)
  have hB_eq : EqOn (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) (fun τ ↦ G (ψ τ - ψ 0)) (Ioi 0) :=
    fun τ hτ ↦ by
      dsimp only [G, G₁, G₂]
      exact bloodAlcohol_eq_forcedMittagLefflerKernel hα hβ k₁ k₂ A₀ B₀ hψ (le_of_lt hτ)
  have hsto_eq : EqOn (stomachAlcohol β k₂ B₀ ψ) (fun τ ↦ G₁ (ψ τ - ψ 0)) (Ioi 0) :=
    fun τ _ ↦ by simp [G₁, stomachAlcohol_def]
  have hsingle2 : ∀ k : ℕ, ∃ c > (0 : ℝ), k ≤ Nat.ceil β →
      IsPsiExpOrder ψ c (fun t ↦ iteratedDeriv k G₂ (ψ t - ψ 0)) := by
    intro k
    by_cases hk : k ≤ Nat.ceil β
    · have hpos_param : 0 < β + 1 - (k : ℝ) := by
        have hk1 : (k : ℝ) ≤ (Nat.ceil β : ℝ) := Nat.cast_le.mpr hk
        linarith [Nat.ceil_lt_add_one hβ.le]
      obtain ⟨C_biv, hC_biv, c_biv, hc_biv, hbiv_bd⟩ :=
        abs_bivariateMittagLeffler_rpow_le_exp hα hβ hpos_param (-k₁) (-k₂)
      obtain ⟨C_pow, hC_pow, hpow_bd⟩ := rpow_le_exp_mul hβ.le
      let c_k := 1 + c_biv
      let T_u := psiShiftInv 0 ψ 1
      have hTu_nn : 0 ≤ T_u := hψ.mapsTo_psiShiftInv (zero_le_one : (0 : ℝ) ≤ 1)
      let M_k := (|k₁ * A₀| * C_pow * C_biv) * Real.exp (-c_k * ψ 0) + 1
      refine ⟨c_k, by positivity, fun _ ↦ isPsiExpOrder_iff.mpr
        ⟨M_k, by positivity, T_u, hTu_nn, fun t ht ↦ ?_⟩⟩
      have ht0 : 0 < t := lt_of_le_of_lt hTu_nn ht
      have hu1 : 1 ≤ ψ t - ψ 0 := by
        have hlt : ψ T_u < ψ t := hψ.strictMonoOn hTu_nn ht0.le ht
        rw [hψ.apply_psiShiftInv zero_le_one] at hlt
        linarith
      have hu0 : 0 < ψ t - ψ 0 := by linarith
      have hid := (contDiffOn_and_iteratedDeriv_forcedMittagLefflerKernel hα hβ k₁ k₂ k).2
        (ψ t - ψ 0) hu0
      have hbiv_eq := rpow_mul_bivariateMittagLeffler_eq_tsum_prabhakarKernel
        hα hβ (β + 1 - (k : ℝ)) (-k₁) (-k₂) hu0
      rw [Real.norm_eq_abs]
      have hval : iteratedDeriv k G₂ (ψ t - ψ 0) =
          (k₁ * A₀) * ((ψ t - ψ 0) ^ (β + 1 - (k : ℝ) - 1) *
            bivariateMittagLeffler α β (β + 1 - (k : ℝ))
              (-k₁ * (ψ t - ψ 0) ^ α) (-k₂ * (ψ t - ψ 0) ^ β)) := by
        dsimp only [G₂]
        rw [iteratedDeriv_const_mul_field, hid, hbiv_eq]
      rw [hval, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
      have hpow_le : (ψ t - ψ 0) ^ (β + 1 - (k : ℝ) - 1) ≤ C_pow * Real.exp (ψ t - ψ 0) := by
        have hexp1 : (ψ t - ψ 0) ^ (β + 1 - (k : ℝ) - 1) ≤ (ψ t - ψ 0) ^ β :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact hexp1.trans (hpow_bd (ψ t - ψ 0) hu0.le)
      have hbiv_le := hbiv_bd (ψ t - ψ 0) hu0.le
      have hexp_eq : Real.exp (c_k * (ψ t - ψ 0)) =
          Real.exp (-c_k * ψ 0) * Real.exp (c_k * ψ t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_split : Real.exp (ψ t - ψ 0) * Real.exp (c_biv * (ψ t - ψ 0)) =
          Real.exp (c_k * (ψ t - ψ 0)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c_k]; ring
      calc |k₁| * |A₀| * ((ψ t - ψ 0) ^ (β + 1 - (k : ℝ) - 1) *
            |bivariateMittagLeffler α β (β + 1 - (k : ℝ))
              (-k₁ * (ψ t - ψ 0) ^ α) (-k₂ * (ψ t - ψ 0) ^ β)|)
          ≤ |k₁| * |A₀| * ((C_pow * Real.exp (ψ t - ψ 0)) *
              (C_biv * Real.exp (c_biv * (ψ t - ψ 0)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpow_le hbiv_le (abs_nonneg _) (by positivity)) (by positivity)
        _ = (|k₁ * A₀| * C_pow * C_biv) * Real.exp (c_k * (ψ t - ψ 0)) := by
            rw [← hexp_split, ← abs_mul k₁ A₀]; ring
        _ = ((|k₁ * A₀| * C_pow * C_biv) * Real.exp (-c_k * ψ 0)) * Real.exp (c_k * ψ t) := by
            rw [hexp_eq]; ring
        _ ≤ M_k * Real.exp (c_k * ψ t) :=
            mul_le_mul_of_nonneg_right (by dsimp only [M_k]; linarith) (Real.exp_pos _).le
    · exact ⟨1, zero_lt_one, fun hle ↦ (hk hle).elim⟩
  choose c₂ hc₂_pos hc₂_exp using hsingle2
  let c : ℝ := c₁ + (1 + ∑ j ∈ Finset.range (Nat.ceil β + 1), c₂ j)
  have hc₂_sum_nn : 0 ≤ ∑ j ∈ Finset.range (Nat.ceil β + 1), c₂ j :=
    Finset.sum_nonneg fun j _ ↦ (hc₂_pos j).le
  refine ⟨c, by linarith, fun k hk ↦ ?_⟩
  have hmem : k ∈ Finset.range (Nat.ceil β + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hle1 : c₁ ≤ c := by dsimp only [c]; linarith
  have hle2 : c₂ k ≤ c := by
    have h1 : c₂ k ≤ ∑ j ∈ Finset.range (Nat.ceil β + 1), c₂ j :=
      Finset.single_le_sum (fun j _ ↦ (hc₂_pos j).le) hmem
    dsimp only [c]; linarith
  obtain ⟨M₁, hM₁, T₁, hT₁, hbd₁⟩ :=
    isPsiExpOrder_iff.mp (isPsiExpOrder_mono_exponent hψ hle1 (hsto_exp k hk))
  obtain ⟨M₂, hM₂, T₂, hT₂, hbd₂⟩ :=
    isPsiExpOrder_iff.mp (isPsiExpOrder_mono_exponent hψ hle2 (hc₂_exp k hk))
  refine isPsiExpOrder_iff.mpr ⟨M₁ + M₂, by linarith, max T₁ T₂, le_max_of_le_left hT₁,
    fun t ht ↦ ?_⟩
  have ht₁ : T₁ < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht₂ : T₂ < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht0 : 0 < t := lt_of_le_of_lt hT₁ ht₁
  have hu0 : 0 < ψ t - ψ 0 := sub_pos.mpr (hψ.strictMonoOn self_mem_Ici ht0.le ht0)
  have hiter_B : iteratedPsiDeriv k ψ (bloodAlcohol α β k₁ k₂ A₀ B₀ ψ) t =
      iteratedDeriv k G (ψ t - ψ 0) := by
    rw [eqOn_iteratedPsiDeriv_of_isOpen' hB_eq isOpen_Ioi k ht0]
    exact iteratedPsiDeriv_comp_psi_sub hψ k G (hG_cd k) ht0
  have hiter_sto : iteratedPsiDeriv k ψ (stomachAlcohol β k₂ B₀ ψ) t =
      iteratedDeriv k G₁ (ψ t - ψ 0) := by
    rw [eqOn_iteratedPsiDeriv_of_isOpen' hsto_eq isOpen_Ioi k ht0]
    exact iteratedPsiDeriv_comp_psi_sub hψ k G₁ (hG₁_cd k) ht0
  have hadd : iteratedDeriv k G (ψ t - ψ 0) =
      iteratedDeriv k G₁ (ψ t - ψ 0) + iteratedDeriv k G₂ (ψ t - ψ 0) :=
    iteratedDeriv_add ((hG₁_cd k).contDiffAt (isOpen_Ioi.mem_nhds hu0))
      ((hG₂_cd k).contDiffAt (isOpen_Ioi.mem_nhds hu0))
  rw [hiter_B, hadd, ← hiter_sto, Real.norm_eq_abs]
  have h1 := hbd₁ t ht₁
  have h2 := hbd₂ t ht₂
  rw [Real.norm_eq_abs] at h1 h2
  calc |iteratedPsiDeriv k ψ (stomachAlcohol β k₂ B₀ ψ) t + iteratedDeriv k G₂ (ψ t - ψ 0)|
      ≤ |iteratedPsiDeriv k ψ (stomachAlcohol β k₂ B₀ ψ) t| + |iteratedDeriv k G₂ (ψ t - ψ 0)| :=
        abs_add_le _ _
    _ ≤ M₁ * Real.exp (c * ψ t) + M₂ * Real.exp (c * ψ t) := add_le_add h1 h2
    _ = (M₁ + M₂) * Real.exp (c * ψ t) := by ring

end AbsContAndIteratedExpOrder

end Papers.arxiv_2402_10319

