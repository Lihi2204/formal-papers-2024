module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v3,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00502.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2406_00502.ConvexTransport
import Papers.arxiv_2406_00502.NonAsymptoticRates
import Papers.arxiv_2406_00502.SemiFBEuler
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete

/-!
# Łojasiewicz Convergence Rates for Semi Forward-Backward Euler

This module proves the fast objective and Wasserstein convergence rates of the semi Forward-Backward
(FB) Euler scheme on $\mathcal{P}_2(\mathbb{R}^d)$ under the Wasserstein Łojasiewicz inequality:

1. **Scalar power-descent rate lemma (`lem:skp1`)**: finite-step ($\alpha = 0$, with $0^0 = 0$),
   linear ($\alpha \in (0, 1]$), and $O(k^{-1/(\alpha - 1)})$ sublinear ($\alpha > 1$) convergence
   of nonincreasing nonnegative sequences satisfying $s_{k+1}^\alpha \le \beta(s_k - s_{k+1})$.
2. **Objective value convergence under Wasserstein Łojasiewicz (`thm:objKL`)**: finite-step,
   linear, and sublinear objective rates under $\mathcal{F}(\mu_0) - \mathcal{F}^* < r_0$.
3. **Full-sequence Wasserstein convergence and rates (`thm:wassKL`)**: finite-length Cauchy
   estimate $\sum_n W_2(\mu_n, \mu_{n+1}) < +\infty$, convergence $\mu_n \xrightarrow{W_2} \mu^*$
   to a global minimizer $\mu^*$, and finite-step, linear, and sublinear $W_2(\mu_n, \mu^*)$ rates.

## Main declarations

* `Papers.«arxiv-2406.00502».nonincreasing_seq_rate_zero`,
  `Papers.«arxiv-2406.00502».nonincreasing_seq_rate_Ioc`,
  `Papers.«arxiv-2406.00502».nonincreasing_seq_rate_gt_one`,
  `Papers.«arxiv-2406.00502».nonincreasing_seq_rate`
* `Papers.«arxiv-2406.00502».objective_lojasiewicz_convergence`
* `Papers.«arxiv-2406.00502».wasserstein_lojasiewicz_convergence`

## Source correspondence

* `arXiv:2406.00502v3` (`plain.tex`, Section 4.3 and Appendix B.7–B.8):
  `\label{assump:lojaciewicz}`, `\label{thm:objKL}`, `\label{thm:wassKL}`,
  `\label{subsect:proofobjKL}`, `\label{lem:skp1}`, `\label{subsect:proofwassKL}`.
-/

public section

namespace Papers.arxiv_2406_00502

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction Gradient RealInnerProductSpace

/-! ### Section 1: Scalar power-descent sequence rate lemma (`lem:skp1`) -/

private lemma tel_sum_range_le (f g : ℕ → ℝ) (hstep : ∀ j, f j ≤ g j - g (j + 1)) (M : ℕ) :
    ∑ j ∈ Finset.range M, f j ≤ g 0 - g M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [hstep m]

/-- Regime (i) of `lem:skp1` ($\alpha = 0$ with $0^0 = 0$): finite-step convergence to $0$. -/
theorem nonincreasing_seq_rate_zero {s : ℕ → ℝ} (hs_anti : Antitone s) (hs_nn : ∀ k, 0 ≤ s k)
    {β : ℝ} (hβ : 0 < β)
    (hrec : ∃ k₀ : ℕ, ∀ k ≥ k₀, zeroZeroPow (s (k + 1)) 0 ≤ β * (s k - s (k + 1))) :
    ∃ K : ℕ, ∀ k ≥ K, s k = 0 := by
  obtain ⟨k₀, hk₀⟩ := hrec
  set M := Nat.floor (β * s k₀) + 1
  have hzero : s (k₀ + M) = 0 := by
    by_contra hne
    have hpos : 0 < s (k₀ + M) := lt_of_le_of_ne (hs_nn _) (Ne.symm hne)
    have hstep : ∀ j ∈ Finset.range M, (1 : ℝ) ≤ β * s (k₀ + j) - β * s (k₀ + (j + 1)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj_pos : 0 < s (k₀ + j + 1) :=
        hpos.trans_le (hs_anti (by omega : k₀ + j + 1 ≤ k₀ + M))
      have h1 := hk₀ (k₀ + j) (Nat.le_add_right k₀ j)
      rw [zeroZeroPow_of_pos hj_pos, Real.rpow_zero] at h1
      have hidx : k₀ + (j + 1) = k₀ + j + 1 := by omega
      rw [hidx]
      linarith
    have hsum : (M : ℝ) ≤ β * s k₀ - β * s (k₀ + M) := by
      have htel : ∑ j ∈ Finset.range M,
          (β * s (k₀ + j) - β * s (k₀ + (j + 1))) = β * s k₀ - β * s (k₀ + M) := by
        clear hstep
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      calc (M : ℝ) = ∑ _ ∈ Finset.range M, (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ Finset.range M, (β * s (k₀ + j) - β * s (k₀ + (j + 1))) :=
            Finset.sum_le_sum hstep
        _ = β * s k₀ - β * s (k₀ + M) := htel
    have hlt : β * s k₀ < (M : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (β * s k₀)
    nlinarith [hs_nn (k₀ + M)]
  refine ⟨k₀ + M, fun k hk ↦ le_antisymm ?_ (hs_nn k)⟩
  exact hzero ▸ hs_anti hk

/-- Regime (ii) of `lem:skp1` ($\alpha \in (0, 1]$): linear convergence with factor
$\frac{\beta}{\beta + 1}$. -/
theorem nonincreasing_seq_rate_Ioc {s : ℕ → ℝ} (hs_anti : Antitone s) (hs_nn : ∀ k, 0 ≤ s k)
    {α β : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hβ : 0 < β)
    (hrec : ∃ k₀ : ℕ, ∀ k ≥ k₀, zeroZeroPow (s (k + 1)) α ≤ β * (s k - s (k + 1))) :
    ∃ C > 0, ∀ k : ℕ, s k ≤ C * (β / (β + 1)) ^ k := by
  obtain ⟨k₀, hk₀⟩ := hrec
  set M := Nat.floor (β * s k₀) + 1
  have hle1 : s (k₀ + M) ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    have hstep : ∀ j ∈ Finset.range M, (1 : ℝ) ≤ β * s (k₀ + j) - β * s (k₀ + (j + 1)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj_gt1 : 1 < s (k₀ + j + 1) :=
        hgt1.trans_le (hs_anti (by omega : k₀ + j + 1 ≤ k₀ + M))
      have h1 := hk₀ (k₀ + j) (Nat.le_add_right k₀ j)
      rw [zeroZeroPow_of_theta_pos hα.1] at h1
      have h1_pow : 1 ≤ s (k₀ + j + 1) ^ α := Real.one_le_rpow hj_gt1.le hα.1.le
      have hidx : k₀ + (j + 1) = k₀ + j + 1 := by omega
      rw [hidx]
      linarith
    have htel : ∑ j ∈ Finset.range M,
        (β * s (k₀ + j) - β * s (k₀ + (j + 1))) = β * s k₀ - β * s (k₀ + M) := by
      clear hstep
      induction M with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum : (M : ℝ) ≤ β * s k₀ - β * s (k₀ + M) := by
      calc (M : ℝ) = ∑ _ ∈ Finset.range M, (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ Finset.range M, (β * s (k₀ + j) - β * s (k₀ + (j + 1))) :=
            Finset.sum_le_sum hstep
        _ = β * s k₀ - β * s (k₀ + M) := htel
    have hlt : β * s k₀ < (M : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (β * s k₀)
    nlinarith [hs_nn (k₀ + M)]
  set k₁ := k₀ + M
  set q := β / (β + 1)
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hq_step : ∀ m : ℕ, s (k₁ + m) ≤ s k₁ * q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hk_ge : k₀ ≤ k₁ + j := by omega
      have hs_le1 : s (k₁ + j + 1) ≤ 1 := (hs_anti (by omega : k₁ ≤ k₁ + j + 1)).trans hle1
      have hself_le_pow : s (k₁ + j + 1) ≤ s (k₁ + j + 1) ^ α := by
        rcases eq_or_lt_of_le (hs_nn (k₁ + j + 1)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hα.1.ne']
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hs_le1 hα.2
      have hrec_j := hk₀ (k₁ + j) hk_ge
      rw [zeroZeroPow_of_theta_pos hα.1] at hrec_j
      have hlin : (β + 1) * s (k₁ + j + 1) ≤ β * s (k₁ + j) := by linarith
      have hdiv : s (k₁ + j + 1) ≤ q * s (k₁ + j) := by
        dsimp only [q]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      have hidx : k₁ + (j + 1) = k₁ + j + 1 := by omega
      rw [hidx, pow_succ]
      calc s (k₁ + j + 1) ≤ q * s (k₁ + j) := hdiv
        _ ≤ q * (s k₁ * q ^ j) := mul_le_mul_of_nonneg_left ih hq_pos.le
        _ = s k₁ * (q ^ j * q) := by ring
  set C := (s 0 + 1) / q ^ k₁
  have hC_pos : 0 < C := div_pos (by linarith [hs_nn 0]) (pow_pos hq_pos k₁)
  refine ⟨C, hC_pos, fun k ↦ ?_⟩
  by_cases hk : k ≤ k₁
  · have hq_mono : q ^ k₁ ≤ q ^ k := pow_le_pow_of_le_one hq_pos.le hq_lt1.le hk
    have h1_le : 1 ≤ q ^ k / q ^ k₁ := (one_le_div (pow_pos hq_pos k₁)).2 hq_mono
    have hs_le0 : s k ≤ s 0 + 1 := by linarith [hs_anti (Nat.zero_le k)]
    calc s k ≤ (s 0 + 1) * 1 := by linarith
      _ ≤ (s 0 + 1) * (q ^ k / q ^ k₁) :=
          mul_le_mul_of_nonneg_left h1_le (by linarith [hs_nn 0])
      _ = C * q ^ k := by dsimp only [C]; ring
  · push Not at hk
    have hk_eq : k = k₁ + (k - k₁) := by omega
    rw [hk_eq, pow_add]
    have hsk1 : s k₁ ≤ s 0 + 1 := by linarith [hs_anti (Nat.zero_le k₁)]
    calc s (k₁ + (k - k₁)) ≤ s k₁ * q ^ (k - k₁) := hq_step (k - k₁)
      _ ≤ (s 0 + 1) * q ^ (k - k₁) :=
          mul_le_mul_of_nonneg_right hsk1 (pow_nonneg hq_pos.le _)
      _ = C * (q ^ k₁ * q ^ (k - k₁)) := by
          dsimp only [C]
          field_simp [(pow_pos hq_pos k₁).ne']

private lemma inv_rpow_sub_ge_of_pos {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p) :
    p * (b ^ (p + 1))⁻¹ * (b - a) ≤ (a ^ p)⁻¹ - (b ^ p)⁻¹ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let f : ℝ → ℝ := fun t ↦ t ^ (-p)
  have hf_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt f ((-p) * t ^ (-p - 1)) t := by
    intro t ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    exact Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hf_cont
    fun t ht ↦ hf_deriv t (Set.Ioo_subset_Icc_self ht)
  have hξ_pos : 0 < ξ := ha.trans hξ.1
  have hb_pos : 0 < b := ha.trans hlt
  have hdiff : (a ^ p)⁻¹ - (b ^ p)⁻¹ = p * ξ ^ (-p - 1) * (b - a) := by
    have hfa : f a = (a ^ p)⁻¹ := Real.rpow_neg ha.le p
    have hfb : f b = (b ^ p)⁻¹ := Real.rpow_neg hb_pos.le p
    have hba : b - a ≠ 0 := sub_ne_zero.2 hlt.ne'
    rw [eq_div_iff hba] at hslope
    dsimp only [f] at hfa hfb
    linarith
  rw [hdiff]
  have hexp : -p - 1 = -(p + 1) := by ring
  rw [hexp, Real.rpow_neg hξ_pos.le]
  have hpow_le : ξ ^ (p + 1) ≤ b ^ (p + 1) :=
    Real.rpow_le_rpow hξ_pos.le hξ.2.le (by positivity)
  have hinv_le : (b ^ (p + 1))⁻¹ ≤ (ξ ^ (p + 1))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _) hpow_le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinv_le hp.le) (sub_pos.2 hlt).le

/-- Regime (iii) of `lem:skp1` ($\alpha > 1$): sublinear $O(k^{-1/(\alpha - 1)})$ convergence. -/
theorem nonincreasing_seq_rate_gt_one {s : ℕ → ℝ} (hs_anti : Antitone s) (hs_nn : ∀ k, 0 ≤ s k)
    {α β : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hrec : ∃ k₀ : ℕ, ∀ k ≥ k₀, zeroZeroPow (s (k + 1)) α ≤ β * (s k - s (k + 1))) :
    ∃ τ > 0, ∀ k ≥ 1, s k ≤ τ * (k : ℝ) ^ (-1 / (α - 1)) := by
  obtain ⟨k₀, hk₀⟩ := hrec
  set p := α - 1
  have hp_pos : 0 < p := sub_pos.2 hα
  have hp1 : p + 1 = α := sub_add_cancel α 1
  have hα_pos : 0 < α := zero_lt_one.trans hα
  set K₀ := max k₀ 1
  have hK₀_ge_k₀ : k₀ ≤ K₀ := le_max_left _ _
  have hK₀_pos : 1 ≤ K₀ := le_max_right _ _
  by_cases hzero_ex : ∃ K ≥ K₀, s K = 0
  · obtain ⟨K, hK_ge, hsK⟩ := hzero_ex
    have hK_pos_real : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
    set τ := (s 0 + 1) * (K : ℝ) ^ (1 / p)
    have hτ_pos : 0 < τ := mul_pos (by linarith [hs_nn 0]) (Real.rpow_pos_of_pos hK_pos_real _)
    refine ⟨τ, hτ_pos, fun k hk ↦ ?_⟩
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 hk
    by_cases hkK : k ≤ K
    · have hkK_real : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 hkK
      have hpow_le : (k : ℝ) ^ (1 / p) ≤ (K : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow hk_pos.le hkK_real (by positivity)
      have h1_le : 1 ≤ (K : ℝ) ^ (1 / p) * (k : ℝ) ^ (-1 / p) := by
        rw [neg_div, Real.rpow_neg hk_pos.le]
        exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hk_pos _)).2 (by simpa using hpow_le)
      calc s k ≤ (s 0 + 1) * 1 := by linarith [hs_anti (Nat.zero_le k)]
        _ ≤ (s 0 + 1) * ((K : ℝ) ^ (1 / p) * (k : ℝ) ^ (-1 / p)) :=
            mul_le_mul_of_nonneg_left h1_le (by linarith [hs_nn 0])
        _ = τ * (k : ℝ) ^ (-1 / p) := by dsimp only [τ]; ring
    · push Not at hkK
      have hsk0 : s k = 0 := le_antisymm (hsK ▸ hs_anti hkK.le) (hs_nn k)
      rw [hsk0]
      exact mul_nonneg hτ_pos.le (Real.rpow_nonneg hk_pos.le _)
  · push Not at hzero_ex
    have hs_pos : ∀ k ≥ K₀, 0 < s k := fun k hk ↦
      lt_of_le_of_ne (hs_nn k) (Ne.symm (hzero_ex k hk))
    have h2p_gt1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp_pos
    have h1_sub_pos : 0 < 1 - ((2 : ℝ) ^ p)⁻¹ :=
      sub_pos.2 ((inv_lt_one_of_one_lt₀ h2p_gt1))
    set δ := min (p / (β * 2 ^ α)) ((1 - ((2 : ℝ) ^ p)⁻¹) * (s K₀ ^ p)⁻¹)
    have hδ_pos : 0 < δ := lt_min (by positivity)
      (mul_pos h1_sub_pos (inv_pos.2 (Real.rpow_pos_of_pos (hs_pos K₀ le_rfl) p)))
    have hstep_inv : ∀ k ≥ K₀, δ ≤ (s (k + 1) ^ p)⁻¹ - (s k ^ p)⁻¹ := by
      intro k hk
      have hsk_pos : 0 < s k := hs_pos k hk
      have hsk1_pos : 0 < s (k + 1) := hs_pos (k + 1) (by omega)
      by_cases hdyad : s k ≤ 2 * s (k + 1)
      · have hmvt := inv_rpow_sub_ge_of_pos hsk1_pos (hs_anti (Nat.le_succ k)) hp_pos
        rw [hp1] at hmvt
        have hpow_le : s k ^ α ≤ (2 : ℝ) ^ α * s (k + 1) ^ α := by
          calc s k ^ α ≤ (2 * s (k + 1)) ^ α := Real.rpow_le_rpow hsk_pos.le hdyad hα_pos.le
            _ = (2 : ℝ) ^ α * s (k + 1) ^ α := Real.mul_rpow (by norm_num) hsk1_pos.le
        have hinv_ge : ((2 : ℝ) ^ α * s (k + 1) ^ α)⁻¹ ≤ (s k ^ α)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hsk_pos α) hpow_le
        have hrec_k := hk₀ k (hK₀_ge_k₀.trans hk)
        rw [zeroZeroPow_of_theta_pos hα_pos] at hrec_k
        have hdiff_ge : s (k + 1) ^ α / β ≤ s k - s (k + 1) :=
          (div_le_iff₀ hβ).2 (by linarith)
        have hsk1α_pos : 0 < s (k + 1) ^ α := Real.rpow_pos_of_pos hsk1_pos α
        have h2α_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
        have hprod : p / (β * (2 : ℝ) ^ α) ≤ p * (s k ^ α)⁻¹ * (s k - s (k + 1)) := by
          calc p / (β * (2 : ℝ) ^ α)
              = p * ((2 : ℝ) ^ α * s (k + 1) ^ α)⁻¹ * (s (k + 1) ^ α / β) := by
                  field_simp [hβ.ne', h2α_pos.ne', hsk1α_pos.ne']
            _ ≤ p * (s k ^ α)⁻¹ * (s k - s (k + 1)) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_ge hp_pos.le) hdiff_ge
                    (by positivity) (by positivity)
        exact (min_le_left _ _).trans (hprod.trans hmvt)
      · push Not at hdyad
        have hpow_gt : (2 : ℝ) ^ p * s (k + 1) ^ p ≤ s k ^ p := by
          calc (2 : ℝ) ^ p * s (k + 1) ^ p = (2 * s (k + 1)) ^ p :=
                (Real.mul_rpow (by norm_num) hsk1_pos.le).symm
            _ ≤ s k ^ p := Real.rpow_le_rpow (by positivity) hdyad.le hp_pos.le
        have hinv_lt : (s k ^ p)⁻¹ ≤ ((2 : ℝ) ^ p)⁻¹ * (s (k + 1) ^ p)⁻¹ := by
          rw [← mul_inv]
          exact inv_anti₀ (mul_pos (Real.rpow_pos_of_pos (by norm_num) p)
            (Real.rpow_pos_of_pos hsk1_pos p)) hpow_gt
        have hsub1 : (1 - ((2 : ℝ) ^ p)⁻¹) * (s (k + 1) ^ p)⁻¹ ≤
            (s (k + 1) ^ p)⁻¹ - (s k ^ p)⁻¹ := by linarith
        have hmono_K0 : (s K₀ ^ p)⁻¹ ≤ (s (k + 1) ^ p)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hsk1_pos p)
            (Real.rpow_le_rpow hsk1_pos.le (hs_anti (by omega : K₀ ≤ k + 1)) hp_pos.le)
        exact (min_le_right _ _).trans
          ((mul_le_mul_of_nonneg_left hmono_K0 h1_sub_pos.le).trans hsub1)
    have htel_inv : ∀ m : ℕ, (m : ℝ) * δ ≤ (s (K₀ + m) ^ p)⁻¹ := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact inv_nonneg.2 (Real.rpow_nonneg (hs_nn K₀) p)
      | succ j ih =>
        have hst := hstep_inv (K₀ + j) (Nat.le_add_right K₀ j)
        have hidx : K₀ + (j + 1) = K₀ + j + 1 := by omega
        rw [hidx, Nat.cast_add, Nat.cast_one]
        linarith
    set τ₁ := ((δ / 2)⁻¹) ^ (1 / p)
    set τ₂ := (s 0 + 1) * (2 * K₀ : ℝ) ^ (1 / p)
    set τ := max τ₁ τ₂
    have h2K0_pos : 0 < (2 * K₀ : ℝ) := by exact_mod_cast (by omega : 0 < 2 * K₀)
    have hτ_pos : 0 < τ := lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨τ, hτ_pos, fun k hk ↦ ?_⟩
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 hk
    by_cases hk2 : k ≤ 2 * K₀
    · have hk2_real : (k : ℝ) ≤ (2 * K₀ : ℝ) := by exact_mod_cast hk2
      have hpow_le : (k : ℝ) ^ (1 / p) ≤ (2 * K₀ : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow hk_pos.le hk2_real (by positivity)
      have h1_le : 1 ≤ (2 * K₀ : ℝ) ^ (1 / p) * (k : ℝ) ^ (-1 / p) := by
        rw [neg_div, Real.rpow_neg hk_pos.le]
        exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hk_pos _)).2 (by simpa using hpow_le)
      calc s k ≤ (s 0 + 1) * 1 := by linarith [hs_anti (Nat.zero_le k)]
        _ ≤ (s 0 + 1) * ((2 * K₀ : ℝ) ^ (1 / p) * (k : ℝ) ^ (-1 / p)) :=
            mul_le_mul_of_nonneg_left h1_le (by linarith [hs_nn 0])
        _ = τ₂ * (k : ℝ) ^ (-1 / p) := by dsimp only [τ₂]; ring
        _ ≤ τ * (k : ℝ) ^ (-1 / p) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hk_pos.le _)
    · push Not at hk2
      have hk_eq : k = K₀ + (k - K₀) := by omega
      have hm_ge : (k : ℝ) / 2 ≤ ((k - K₀ : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : K₀ ≤ k)]
        have hK0_real : (2 : ℝ) * (K₀ : ℝ) < (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hinv_ge : (δ / 2) * (k : ℝ) ≤ (s k ^ p)⁻¹ := by
        calc (δ / 2) * (k : ℝ) = ((k : ℝ) / 2) * δ := by ring
          _ ≤ ((k - K₀ : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hm_ge hδ_pos.le
          _ ≤ (s (K₀ + (k - K₀)) ^ p)⁻¹ := htel_inv (k - K₀)
          _ = (s k ^ p)⁻¹ := by rw [← hk_eq]
      have hsk_pos : 0 < s k := hs_pos k (by omega)
      have hsp_le : s k ^ p ≤ (δ / 2)⁻¹ * ((k : ℝ)⁻¹) := by
        rw [← mul_inv]
        exact (le_inv_comm₀ (mul_pos (half_pos hδ_pos) hk_pos)
          (Real.rpow_pos_of_pos hsk_pos p)).1 hinv_ge
      have hsk_le : s k ≤ τ₁ * (k : ℝ) ^ (-1 / p) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hsk_pos.le p) hsp_le
          (by positivity : 0 ≤ 1 / p)
        rw [← Real.rpow_mul hsk_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (inv_nonneg.2 hk_pos.le),
          Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le, ← neg_div] at h1
        exact h1
      exact hsk_le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk_pos.le _))

/-- Lemma (`lem:skp1`, `plain.tex` lines 1420–1437): full three-regime convergence characterization
for nonincreasing nonnegative sequences satisfying $s_{k+1}^\alpha \le \beta(s_k - s_{k+1})$ (with
$0^0 = 0$). -/
theorem nonincreasing_seq_rate {s : ℕ → ℝ} (hs_anti : Antitone s) (hs_nn : ∀ k, 0 ≤ s k)
    {α β : ℝ} (hβ : 0 < β)
    (hrec : ∃ k₀ : ℕ, ∀ k ≥ k₀, zeroZeroPow (s (k + 1)) α ≤ β * (s k - s (k + 1))) :
    (α = 0 → ∃ K : ℕ, ∀ k ≥ K, s k = 0) ∧
      (α ∈ Set.Ioc (0 : ℝ) 1 → ∃ C > 0, ∀ k : ℕ, s k ≤ C * (β / (β + 1)) ^ k) ∧
      (1 < α → ∃ τ > 0, ∀ k ≥ 1, s k ≤ τ * (k : ℝ) ^ (-1 / (α - 1))) :=
  ⟨fun h0 ↦ nonincreasing_seq_rate_zero hs_anti hs_nn hβ (h0 ▸ hrec),
    fun hIoc ↦ nonincreasing_seq_rate_Ioc hs_anti hs_nn hIoc hβ hrec,
    fun hgt ↦ nonincreasing_seq_rate_gt_one hs_anti hs_nn hgt hβ hrec⟩

/-! ### Section 2: Objective value convergence under Wasserstein Łojasiewicz (`thm:objKL`) -/

private lemma warm_iterates_properties {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ φ_star c θ : ℝ} {r₀ : EReal}
    (h : MainProblemAssumptions G H ℋ η₀)
    (hKL : SatisfiesWassersteinLojasiewicz (dcObjective G H ℋ) φ_star r₀ c θ)
    {S : EucSpace d → EucSpace d} (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (hwarm : dcObjective G H ℋ (μ 0) - (φ_star : EReal) < r₀) :
    (∀ n : ℕ, μ n ∈ effDom (dcObjective G H ℋ)) ∧
      Antitone (fun n ↦ (dcObjective G H ℋ (μ n)).toReal - φ_star) ∧
      (∀ n : ℕ, 0 ≤ (dcObjective G H ℋ (μ n)).toReal - φ_star) ∧
      (∀ n : ℕ, dcObjective G H ℋ (μ n) - (φ_star : EReal) < r₀) := by
  have hdom0 : μ 0 ∈ effDom (dcObjective G H ℋ) := by
    rw [mem_effDom_iff, lt_top_iff_ne_top]
    intro htop
    rw [htop, EReal.top_sub_coe] at hwarm
    exact not_top_lt hwarm
  have hdom : ∀ n : ℕ, μ n ∈ effDom (dcObjective G H ℋ) := fun n ↦ by
    cases n with
    | zero => exact hdom0
    | succ k => exact (mem_effDom_iterates_succ h hη.1 hseq k).2.1
  have hcoe : ∀ n : ℕ, dcObjective G H ℋ (μ n) = ((dcObjective G H ℋ (μ n)).toReal : EReal) :=
    fun n ↦ (EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 (hdom n)))
      (h.dcObjective_ne_bot _)).symm
  have hanti_E := antitone_dcObjective_iterates h hS hη hseq hμ₀
  have hanti : Antitone (fun n ↦ (dcObjective G H ℋ (μ n)).toReal - φ_star) := by
    intro m n hmn
    have hle := hanti_E hmn
    dsimp only at hle
    rw [hcoe n, hcoe m, EReal.coe_le_coe_iff] at hle
    linarith
  have hglb := (satisfiesWassersteinLojasiewicz_iff.1 hKL).1
  have hnn : ∀ n : ℕ, 0 ≤ (dcObjective G H ℋ (μ n)).toReal - φ_star := fun n ↦ by
    have hlb : (φ_star : EReal) ≤ dcObjective G H ℋ (μ n) := hglb.1 ⟨μ n, rfl⟩
    rw [hcoe n, EReal.coe_le_coe_iff] at hlb
    linarith
  refine ⟨hdom, hanti, hnn, fun n ↦ ?_⟩
  have hle0 : dcObjective G H ℋ (μ n) - (φ_star : EReal) ≤
      dcObjective G H ℋ (μ 0) - (φ_star : EReal) := by
    rw [hcoe n, hcoe 0, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hanti (Nat.zero_le n)
  exact hle0.trans_lt hwarm

private lemma lojasiewicz_gap_le_sqrt_step_integral {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ L_H φ_star c θ : ℝ} {r₀ : EReal}
    (h : MainProblemAssumptions G H ℋ η₀) (hH_hess : HasUniformlyBoundedHessian H L_H)
    (hKL : SatisfiesWassersteinLojasiewicz (dcObjective G H ℋ) φ_star r₀ c θ)
    {S : EucSpace d → EucSpace d} {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (hwarm : dcObjective G H ℋ (μ 0) - (φ_star : EReal) < r₀) (n : ℕ) :
    c * zeroZeroPow ((dcObjective G H ℋ (μ (n + 1))).toReal - φ_star) θ ≤
      (Real.sqrt (2 * (η ^ 2 * L_H ^ 2 + 1)) / η) *
        Real.sqrt (∫ x, ‖optimalTransportMap (ν n) (μ n) x -
          optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2 ∂(wMeasure (ν n))) := by
  obtain ⟨-, hS⟩ := isMeasurableSelector_of_hasUniformlyBoundedHessian_seq hH_hess hseq
  obtain ⟨-, -, hnn, hsublvl⟩ := warm_iterates_properties h hKL hS hη hseq hμ₀ hwarm
  obtain ⟨-, -, -, hc_pos, hKL_ineq⟩ := satisfiesWassersteinLojasiewicz_iff.1 hKL
  have hENN := hKL_ineq (μ (n + 1)) (hsublvl (n + 1))
  have hne_top := frechetSubdiffEDistZero_iterates_ne_top h hH_hess hη hseq hμ₀ n
  have hlhs_nn : 0 ≤ c * zeroZeroPow ((dcObjective G H ℋ (μ (n + 1))).toReal - φ_star) θ :=
    mul_nonneg hc_pos.le (zeroZeroPow_nonneg (hnn (n + 1)) θ)
  have hreal : c * zeroZeroPow ((dcObjective G H ℋ (μ (n + 1))).toReal - φ_star) θ ≤
      frechetSubdiffDistZero (dcObjective G H ℋ) (μ (n + 1)) := by
    rw [frechetSubdiffDistZero_def, ← ENNReal.toReal_ofReal hlhs_nn]
    exact ENNReal.toReal_mono hne_top hENN
  exact hreal.trans (frechetSubdiffDistZero_iterates_le h hH_hess hη hseq hμ₀ n)

private lemma sq_zeroZeroPow {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    (zeroZeroPow x θ) ^ 2 = zeroZeroPow x (2 * θ) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [zeroZeroPow_of_pos hpos, zeroZeroPow_of_pos hpos, ← Real.rpow_natCast,
      ← Real.rpow_mul hpos.le]
    congr 1
    norm_num
    ring

/-- Finite-step ($\theta = 0$), linear ($\theta \in (0, 1/2]$), and sublinear
($\theta \in (1/2, 1)$) objective value convergence of semi FB Euler under the Wasserstein
Łojasiewicz inequality and warm-start condition $\mathcal{F}(\mu_0) - \mathcal{F}^* < r_0$
(`thm:objKL`). -/
theorem objective_lojasiewicz_convergence {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ L_H φ_star c θ : ℝ} {r₀ : EReal}
    (h : MainProblemAssumptions G H ℋ η₀) (hH_hess : HasUniformlyBoundedHessian H L_H)
    (hKL : SatisfiesWassersteinLojasiewicz (dcObjective G H ℋ) φ_star r₀ c θ)
    {S : EucSpace d → EucSpace d} {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (hwarm : dcObjective G H ℋ (μ 0) - (φ_star : EReal) < r₀) :
    (θ = 0 → ∃ N : ℕ, ∀ n ≥ N, dcObjective G H ℋ (μ n) = (φ_star : EReal)) ∧
      (θ ∈ Set.Ioc (0 : ℝ) (1 / 2) →
        let M := 2 * (η ^ 2 * L_H ^ 2 + 1) / (c ^ 2 * η)
        ∃ C ≥ 0, ∀ n : ℕ, (dcObjective G H ℋ (μ n)).toReal - φ_star ≤ C * (M / (M + 1)) ^ n) ∧
      (θ ∈ Set.Ioo (1 / 2 : ℝ) 1 →
        ∃ C ≥ 0, ∀ n ≥ 1,
          (dcObjective G H ℋ (μ n)).toReal - φ_star ≤ C * (n : ℝ) ^ (-1 / (2 * θ - 1))) := by
  obtain ⟨-, hS⟩ := isMeasurableSelector_of_hasUniformlyBoundedHessian_seq hH_hess hseq
  obtain ⟨hdom, hg_anti, hg_nn, -⟩ := warm_iterates_properties h hKL hS hη hseq hμ₀ hwarm
  obtain ⟨-, -, -, hc_pos, -⟩ := satisfiesWassersteinLojasiewicz_iff.1 hKL
  have hη_pos : 0 < η := hη.1
  set g : ℕ → ℝ := fun n ↦ (dcObjective G H ℋ (μ n)).toReal - φ_star
  set M := 2 * (η ^ 2 * L_H ^ 2 + 1) / (c ^ 2 * η)
  have hM_pos : 0 < M := by positivity
  have hrec : ∀ n : ℕ, zeroZeroPow (g (n + 1)) (2 * θ) ≤ M * (g n - g (n + 1)) := by
    intro n
    have hgap := lojasiewicz_gap_le_sqrt_step_integral h hH_hess hKL hη hseq hμ₀ hwarm n
    have hlhs_nn : 0 ≤ c * zeroZeroPow (g (n + 1)) θ :=
      mul_nonneg hc_pos.le (zeroZeroPow_nonneg (hg_nn (n + 1)) θ)
    have hsq := pow_le_pow_left₀ hlhs_nn hgap 2
    have hr_nn : 0 ≤ ∫ x, ‖optimalTransportMap (ν n) (μ n) x -
        optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2 ∂(wMeasure (ν n)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [mul_pow, sq_zeroZeroPow (hg_nn (n + 1)) θ, mul_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hr_nn] at hsq
    have hdesc := step_integral_le_dcObjective_sub h hS hη hseq hμ₀ (hdom n)
    have hsub_eq : (dcObjective G H ℋ (μ n)).toReal - (dcObjective G H ℋ (μ (n + 1))).toReal =
        g n - g (n + 1) := by dsimp only [g]; ring
    rw [hsub_eq] at hdesc
    have hsq' : c ^ 2 * zeroZeroPow (g (n + 1)) (2 * θ) ≤
        (2 * (η ^ 2 * L_H ^ 2 + 1) / η ^ 2) * (η * (g n - g (n + 1))) :=
      hsq.trans (mul_le_mul_of_nonneg_left hdesc (by positivity))
    dsimp only [M]
    rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < c ^ 2 * η by positivity)]
    have h_alg : (2 * (η ^ 2 * L_H ^ 2 + 1) / η ^ 2) * (η * (g n - g (n + 1))) * η =
        2 * (η ^ 2 * L_H ^ 2 + 1) * (g n - g (n + 1)) := by
      field_simp [hη_pos.ne']
    nlinarith [hη_pos]
  have hrates := nonincreasing_seq_rate hg_anti hg_nn hM_pos ⟨0, fun k _ ↦ hrec k⟩
  refine ⟨fun hθ0 ↦ ?_, fun hθ_Ioc ↦ ?_, fun hθ_Ioo ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hrates.1 (by simp [hθ0])
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgn : g n = 0 := hN n hn
    have htr : (dcObjective G H ℋ (μ n)).toReal = φ_star := sub_eq_zero.1 hgn
    rw [← EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 (hdom n)))
      (h.dcObjective_ne_bot _), htr]
  · obtain ⟨C, hC_pos, hC⟩ := hrates.2.1 ⟨by linarith [hθ_Ioc.1], by linarith [hθ_Ioc.2]⟩
    exact ⟨C, hC_pos.le, hC⟩
  · obtain ⟨τ, hτ_pos, hτ⟩ := hrates.2.2 (by linarith [hθ_Ioo.1])
    exact ⟨τ, hτ_pos.le, hτ⟩

/-! ### Section 3: Wasserstein Cauchy property and convergence rates (`thm:wassKL`) -/

private lemma concave_rpow_tangent_ineq {a b θ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    b - a ≤ (b ^ θ / (1 - θ)) * (b ^ (1 - θ) - a ^ (1 - θ)) := by
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ.2
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let f : ℝ → ℝ := fun t ↦ t ^ (1 - θ)
  have hf_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt f ((1 - θ) * t ^ (-θ)) t := by
    intro t ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    simpa [sub_sub_cancel_left] using Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := 1 - θ)
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hf_cont
    fun t ht ↦ hf_deriv t (Set.Ioo_subset_Icc_self ht)
  have hξ_pos : 0 < ξ := ha.trans hξ.1
  have hb_pos : 0 < b := ha.trans hlt
  have hba : b - a ≠ 0 := sub_ne_zero.2 hlt.ne'
  rw [eq_div_iff hba] at hslope
  have hξ_pow : ξ ^ θ ≤ b ^ θ := Real.rpow_le_rpow hξ_pos.le hξ.2.le hθ.1.le
  have hinv_le : (b ^ θ)⁻¹ ≤ ξ ^ (-θ) := by
    rw [Real.rpow_neg hξ_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos θ) hξ_pow
  have hlow : (1 - θ) * (b ^ θ)⁻¹ * (b - a) ≤ b ^ (1 - θ) - a ^ (1 - θ) := by
    calc (1 - θ) * (b ^ θ)⁻¹ * (b - a)
        ≤ (1 - θ) * ξ ^ (-θ) * (b - a) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le h1θ_pos.le)
            (sub_pos.2 hlt).le
      _ = b ^ (1 - θ) - a ^ (1 - θ) := hslope
  have hbθ_pos : 0 < b ^ θ := Real.rpow_pos_of_pos hb_pos θ
  rw [div_mul_eq_mul_div, le_div_iff₀ h1θ_pos]
  calc (b - a) * (1 - θ) = (b ^ θ) * ((1 - θ) * (b ^ θ)⁻¹ * (b - a)) := by
        field_simp [hbθ_pos.ne']
    _ ≤ b ^ θ * (b ^ (1 - θ) - a ^ (1 - θ)) := mul_le_mul_of_nonneg_left hlow hbθ_pos.le

private lemma lsc_ereal_le_of_tendsto_coe {α : Type*} [TopologicalSpace α] {ℋ : α → EReal}
    (hlsc : LowerSemicontinuous ℋ) {u : ℕ → α} {x : α} (hu : Tendsto u atTop (𝓝 x))
    {rs : ℕ → ℝ} (h_eq : ∀ n, ℋ (u n) = (rs n : EReal)) {L : ℝ}
    (hrs : Tendsto rs atTop (𝓝 L)) :
    ℋ x ≤ (L : EReal) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c_mid, hL_lt, hc_lt⟩ : ∃ c_mid : ℝ, L < c_mid ∧ (c_mid : EReal) < ℋ x := by
    induction hHx : ℋ x using EReal.rec with
    | bot => rw [hHx] at hlt; exact absurd hlt (not_lt_bot)
    | top => exact ⟨L + 1, by linarith, EReal.coe_lt_top _⟩
    | coe r =>
      rw [hHx, EReal.coe_lt_coe_iff] at hlt
      exact ⟨(L + r) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  have hopen := lowerSemicontinuous_iff_isOpen_preimage.1 hlsc (c_mid : EReal)
  have hev_gt : ∀ᶠ n in atTop, c_mid < rs n := by
    filter_upwards [hu.eventually (hopen.mem_nhds hc_lt)] with n hn
    simp only [Set.mem_Ioi] at hn
    rw [h_eq n, EReal.coe_lt_coe_iff] at hn
    exact hn
  have hev_lt : ∀ᶠ n in atTop, rs n < c_mid :=
    hrs.eventually (Iio_mem_nhds hL_lt)
  obtain ⟨n, hn1, hn2⟩ := (hev_gt.and hev_lt).exists
  exact (hn1.trans hn2).false

/-- Under the same assumptions as `objective_lojasiewicz_convergence`, the semi FB Euler sequence
$\{\mu_n\}$ is $W_2$-Cauchy and converges in $\mathcal{P}_2(\mathbb{R}^d)$ to a global minimizer
$\mu^*$ of $\mathcal{F}$ with $\mathcal{F}(\mu^*) = \varphi^*$, achieving finite-step
($\theta = 0$), linear ($\theta \in (0, 1/2]$), and sublinear ($\theta \in (1/2, 1)$) Wasserstein
convergence rates (`thm:wassKL`). -/
theorem wasserstein_lojasiewicz_convergence {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ L_H φ_star c θ : ℝ} {r₀ : EReal}
    (h : MainProblemAssumptions G H ℋ η₀) (hH_hess : HasUniformlyBoundedHessian H L_H)
    (hKL : SatisfiesWassersteinLojasiewicz (dcObjective G H ℋ) φ_star r₀ c θ)
    {S : EucSpace d → EucSpace d} {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (hwarm : dcObjective G H ℋ (μ 0) - (φ_star : EReal) < r₀) :
    CauchySeq μ ∧
      ∃ μ_star : WSpace d,
        Tendsto μ atTop (𝓝 μ_star) ∧
          IsGlobalMinimizer (dcObjective G H ℋ) μ_star ∧
          dcObjective G H ℋ μ_star = (φ_star : EReal) ∧
          (θ = 0 → ∃ N : ℕ, ∀ n ≥ N, dist (μ n) μ_star = 0) ∧
          (θ ∈ Set.Ioc (0 : ℝ) (1 / 2) →
            let M := 1 + (2 * (η ^ 2 * L_H ^ 2 + 1)) ^ (1 / (2 * θ)) /
              ((1 - θ) * η ^ ((1 - θ) / θ) * c ^ (1 / θ))
            ∃ C ≥ 0, ∀ n : ℕ, dist (μ n) μ_star ≤ C * (M / (M + 1)) ^ n) ∧
          (θ ∈ Set.Ioo (1 / 2 : ℝ) 1 →
            ∃ C ≥ 0, ∀ n ≥ 1,
              dist (μ n) μ_star ≤ C * (n : ℝ) ^ (-(1 - θ) / (2 * θ - 1))) := by
  obtain ⟨-, hS⟩ := isMeasurableSelector_of_hasUniformlyBoundedHessian_seq hH_hess hseq
  obtain ⟨hdom, hg_anti, hg_nn, -⟩ := warm_iterates_properties h hKL hS hη hseq hμ₀ hwarm
  obtain ⟨hglb, -, hθ_Ico, hc_pos, -⟩ := satisfiesWassersteinLojasiewicz_iff.1 hKL
  have hη_pos : 0 < η := hη.1
  have hobj_rates := objective_lojasiewicz_convergence h hH_hess hKL hη hseq hμ₀ hwarm
  let g : ℕ → ℝ := fun n ↦ (dcObjective G H ℋ (μ n)).toReal - φ_star
  let r : ℕ → ℝ := fun n ↦
    ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
      ∂(wMeasure (ν n))
  have hr_nn : ∀ n, 0 ≤ r n := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hdist_le_sqrt : ∀ n, dist (μ n) (μ (n + 1)) ≤ Real.sqrt (r n) := fun n ↦ by
    have := Real.sqrt_le_sqrt (dist_sq_iterates_le_step_integral h hS hη hseq hμ₀ n)
    rwa [Real.sqrt_sq dist_nonneg] at this
  have hr_le_sub : ∀ n, r n ≤ η * (g n - g (n + 1)) := fun n ↦ by
    have hs := step_integral_le_dcObjective_sub h hS hη hseq hμ₀ (hdom n)
    have heq : (dcObjective G H ℋ (μ n)).toReal - (dcObjective G H ℋ (μ (n + 1))).toReal =
        g n - g (n + 1) := by dsimp only [g]; ring
    rwa [heq] at hs
  by_cases hhit : ∃ n₀ : ℕ, g n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hhit
    have hg_zero : ∀ n ≥ n₀, g n = 0 := fun n hn ↦
      le_antisymm (hn₀ ▸ hg_anti hn) (hg_nn n)
    have hμ_const : ∀ n ≥ n₀, μ n = μ n₀ := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hr0 : r k = 0 := le_antisymm
          ((hr_le_sub k).trans_eq (by rw [hg_zero k hk, hg_zero (k + 1) (by omega)]; ring))
          (hr_nn k)
        have hd0 : dist (μ k) (μ (k + 1)) = 0 := le_antisymm
          ((hdist_le_sqrt k).trans_eq (by rw [hr0, Real.sqrt_zero])) dist_nonneg
        rw [(dist_eq_zero.1 hd0).symm, ih]
    set μ_star := μ n₀
    have htend : Tendsto μ atTop (𝓝 μ_star) :=
      tendsto_atTop_of_eventually_const hμ_const
    have hcauchy : CauchySeq μ := htend.cauchySeq
    have hF_star : dcObjective G H ℋ μ_star = (φ_star : EReal) := by
      have htr : (dcObjective G H ℋ (μ n₀)).toReal = φ_star := sub_eq_zero.1 hn₀
      rw [← EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 (hdom n₀)))
        (h.dcObjective_ne_bot _), htr]
    have hglob : IsGlobalMinimizer (dcObjective G H ℋ) μ_star :=
      isGlobalMinimizer_iff.2 fun σ ↦ hF_star ▸ hglb.1 ⟨σ, rfl⟩
    set B_max := ∑ k ∈ Finset.range (n₀ + 1), dist (μ k) μ_star
    have hB_nn : 0 ≤ B_max := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    have hdist_le_B : ∀ n, dist (μ n) μ_star ≤ B_max := fun n ↦ by
      by_cases hn : n ≤ n₀
      · exact Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_range.2 (by omega))
      · rw [hμ_const n (by omega), dist_self]; exact hB_nn
    refine ⟨hcauchy, μ_star, htend, hglob, hF_star,
      fun _ ↦ ⟨n₀, fun n hn ↦ by rw [hμ_const n hn, dist_self]⟩,
      fun hθ_Ioc ↦ ?_, fun hθ_Ioo ↦ ?_⟩
    · intro M
      have h1θ : 0 < 1 - θ := by linarith [hθ_Ioc.2]
      have hθ_pos : 0 < θ := hθ_Ioc.1
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      set q := M / (M + 1)
      have hq_pos : 0 < q := by positivity
      have hq_lt1 : q < 1 := (div_lt_one (by positivity)).2 (by linarith)
      refine ⟨B_max / q ^ n₀, div_nonneg hB_nn (pow_nonneg hq_pos.le _), fun n ↦ ?_⟩
      by_cases hn : n ≤ n₀
      · have hqn : q ^ n₀ ≤ q ^ n := pow_le_pow_of_le_one hq_pos.le hq_lt1.le hn
        calc dist (μ n) μ_star ≤ B_max * 1 := by linarith [hdist_le_B n]
          _ ≤ B_max * (q ^ n / q ^ n₀) :=
              mul_le_mul_of_nonneg_left ((one_le_div (pow_pos hq_pos n₀)).2 hqn) hB_nn
          _ = (B_max / q ^ n₀) * q ^ n := by ring
      · rw [hμ_const n (by omega), dist_self]
        exact mul_nonneg (div_nonneg hB_nn (pow_nonneg hq_pos.le _)) (pow_nonneg hq_pos.le _)
    · set e_pos := (1 - θ) / (2 * θ - 1)
      have he_pos : 0 < e_pos := div_pos (by linarith [hθ_Ioo.2]) (by linarith [hθ_Ioo.1])
      refine ⟨B_max * ((n₀ + 1 : ℕ) : ℝ) ^ e_pos,
        mul_nonneg hB_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _), fun n hn ↦ ?_⟩
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
      by_cases hn0_le : n ≤ n₀
      · have hn_le : (n : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
        have hpow : (n : ℝ) ^ e_pos ≤ ((n₀ + 1 : ℕ) : ℝ) ^ e_pos :=
          Real.rpow_le_rpow hn_pos.le hn_le he_pos.le
        have h1_le : 1 ≤ ((n₀ + 1 : ℕ) : ℝ) ^ e_pos * (n : ℝ) ^ (-(1 - θ) / (2 * θ - 1)) := by
          rw [neg_div, Real.rpow_neg hn_pos.le]
          exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hn_pos _)).2 (by simpa using hpow)
        calc dist (μ n) μ_star ≤ B_max * 1 := by linarith [hdist_le_B n]
          _ ≤ B_max * (((n₀ + 1 : ℕ) : ℝ) ^ e_pos * (n : ℝ) ^ (-(1 - θ) / (2 * θ - 1))) :=
              mul_le_mul_of_nonneg_left h1_le hB_nn
          _ = (B_max * ((n₀ + 1 : ℕ) : ℝ) ^ e_pos) * (n : ℝ) ^ (-(1 - θ) / (2 * θ - 1)) := by
              ring
      · rw [hμ_const n (by omega), dist_self]
        exact mul_nonneg (mul_nonneg hB_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg hn_pos.le _)
  · push Not at hhit
    have hg_pos : ∀ n : ℕ, 0 < g n := fun n ↦ lt_of_le_of_ne (hg_nn n) (Ne.symm (hhit n))
    have hθ_ne0 : θ ≠ 0 := by
      intro hθ0
      obtain ⟨N, hN⟩ := hobj_rates.1 hθ0
      have hN_eq := hN N le_rfl
      have hgn0 : g N = 0 := by dsimp only [g]; rw [hN_eq, EReal.toReal_coe, sub_self]
      exact hhit N hgn0
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_Ico.1 hθ_ne0.symm
    have hθ_Ioo01 : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ_pos, hθ_Ico.2⟩
    have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ_Ico.2
    set A_num := 2 * (η ^ 2 * L_H ^ 2 + 1)
    have hA_pos : 0 < A_num := by positivity
    have hgap_pos : ∀ k : ℕ,
        c * g (k + 1) ^ θ ≤ (Real.sqrt A_num / η) * Real.sqrt (r k) := fun k ↦ by
      have h0 := lojasiewicz_gap_le_sqrt_step_integral h hH_hess hKL hη hseq hμ₀ hwarm k
      rwa [zeroZeroPow_of_pos (hg_pos (k + 1))] at h0
    have hsqrt_r_pos : ∀ k : ℕ, 0 < Real.sqrt (r k) := fun k ↦ by
      have hlhs : 0 < c * g (k + 1) ^ θ := mul_pos hc_pos (Real.rpow_pos_of_pos (hg_pos _) θ)
      have hprod := hlhs.trans_le (hgap_pos k)
      have hcoeff_nn : 0 ≤ Real.sqrt A_num / η := div_nonneg (Real.sqrt_nonneg _) hη_pos.le
      exact pos_of_mul_pos_right hprod hcoeff_nn
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ Real.sqrt_pos.1 (hsqrt_r_pos k)
    set K₁ := Real.sqrt A_num / ((1 - θ) * c)
    have hK₁_pos : 0 < K₁ := by positivity
    have hstep_sqrt : ∀ k : ℕ,
        Real.sqrt (r (k + 1)) ≤
          (Real.sqrt (r k) - Real.sqrt (r (k + 1))) +
            K₁ * (g (k + 1) ^ (1 - θ) - g (k + 2) ^ (1 - θ)) := by
      intro k
      have hconc := concave_rpow_tangent_ineq (hg_pos (k + 2)) (hg_anti (Nat.le_succ (k + 1)))
        hθ_Ioo01
      have hηg : η * g (k + 1) ^ θ ≤ (Real.sqrt A_num / c) * Real.sqrt (r k) := by
        have h1 := hgap_pos k
        rw [div_mul_eq_mul_div, le_div_iff₀ hη_pos] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
        linarith
      have hdiff_nn : 0 ≤ g (k + 1) ^ (1 - θ) - g (k + 2) ^ (1 - θ) :=
        sub_nonneg.2 (Real.rpow_le_rpow (hg_pos _).le (hg_anti (Nat.le_succ _)) h1θ_pos.le)
      have hrk1 : r (k + 1) ≤
          K₁ * Real.sqrt (r k) * (g (k + 1) ^ (1 - θ) - g (k + 2) ^ (1 - θ)) := by
        calc r (k + 1) ≤ η * (g (k + 1) - g (k + 2)) := hr_le_sub (k + 1)
          _ ≤ η * ((g (k + 1) ^ θ / (1 - θ)) * (g (k + 1) ^ (1 - θ) - g (k + 2) ^ (1 - θ))) :=
              mul_le_mul_of_nonneg_left hconc hη_pos.le
          _ = ((η * g (k + 1) ^ θ) / (1 - θ)) * (g (k + 1) ^ (1 - θ) - g (k + 2) ^ (1 - θ)) := by
              ring
          _ ≤ (((Real.sqrt A_num / c) * Real.sqrt (r k)) / (1 - θ)) *
                (g (k + 1) ^ (1 - θ) - g (k + 2) ^ (1 - θ)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hηg h1θ_pos.le) hdiff_nn
          _ = K₁ * Real.sqrt (r k) * (g (k + 1) ^ (1 - θ) - g (k + 2) ^ (1 - θ)) := by
              dsimp only [K₁]
              field_simp [hc_pos.ne', h1θ_pos.ne']
      have hquot : r (k + 1) / Real.sqrt (r k) ≤
          K₁ * (g (k + 1) ^ (1 - θ) - g (k + 2) ^ (1 - θ)) := by
        rw [div_le_iff₀ (hsqrt_r_pos k)]
        linarith
      have hamgm : 2 * Real.sqrt (r (k + 1)) ≤ r (k + 1) / Real.sqrt (r k) + Real.sqrt (r k) := by
        have hsq : 0 ≤ (Real.sqrt (r (k + 1)) - Real.sqrt (r k)) ^ 2 := sq_nonneg _
        have hx2 : Real.sqrt (r (k + 1)) ^ 2 = r (k + 1) := Real.sq_sqrt (hr_nn _)
        have hy2 : Real.sqrt (r k) ^ 2 = r k := Real.sq_sqrt (hr_nn _)
        have hmul : (r (k + 1) / Real.sqrt (r k) + Real.sqrt (r k)) * Real.sqrt (r k) =
            r (k + 1) + r k := by
          field_simp [(hsqrt_r_pos k).ne']
          linarith
        have hprod_le : (2 * Real.sqrt (r (k + 1))) * Real.sqrt (r k) ≤
            (r (k + 1) / Real.sqrt (r k) + Real.sqrt (r k)) * Real.sqrt (r k) := by nlinarith
        exact le_of_mul_le_mul_right hprod_le (hsqrt_r_pos k)
      linarith
    have hsum_tail_le : ∀ i m : ℕ,
        ∑ j ∈ Finset.range m, Real.sqrt (r (i + 1 + j)) ≤
          Real.sqrt (r i) + K₁ * g (i + 1) ^ (1 - θ) := by
      intro i m
      have htel := tel_sum_range_le
        (fun j ↦ Real.sqrt (r (i + 1 + j)))
        (fun j ↦ Real.sqrt (r (i + j)) + K₁ * g (i + 1 + j) ^ (1 - θ))
        (fun j ↦ by
          have hs := hstep_sqrt (i + j)
          have h1 : i + 1 + j = i + j + 1 := by omega
          have h2 : i + (j + 1) = i + j + 1 := by omega
          have h3 : i + 1 + (j + 1) = i + j + 2 := by omega
          rw [h1, h2, h3]
          linarith) m
      simp only [add_zero] at htel
      have hnn_rem : 0 ≤ Real.sqrt (r (i + m)) + K₁ * g (i + 1 + m) ^ (1 - θ) :=
        add_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg hK₁_pos.le (Real.rpow_nonneg (hg_pos _).le _))
      linarith
    have hsum_sqrt : Summable (fun n ↦ Real.sqrt (r n)) := by
      rw [← summable_nat_add_iff 1]
      refine summable_of_sum_range_le (fun _ ↦ Real.sqrt_nonneg _)
        (c := Real.sqrt (r 0) + K₁ * g 1 ^ (1 - θ)) fun m ↦ ?_
      simpa only [zero_add, add_comm 1] using hsum_tail_le 0 m
    have hsum_dist : Summable (fun n ↦ dist (μ n) (μ (n + 1))) :=
      hsum_sqrt.of_nonneg_of_le (fun _ ↦ dist_nonneg) hdist_le_sqrt
    have hcauchy : CauchySeq μ :=
      cauchySeq_of_dist_le_of_summable _ (fun _ ↦ le_rfl) hsum_dist
    obtain ⟨μ_star, htend⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hg_tend0 : Tendsto g atTop (𝓝 0) := by
      by_cases hθ_le : θ ≤ 1 / 2
      · obtain ⟨C, _, hC⟩ := hobj_rates.2.1 ⟨hθ_pos, hθ_le⟩
        set M₀ := 2 * (η ^ 2 * L_H ^ 2 + 1) / (c ^ 2 * η)
        have hM₀_pos : 0 < M₀ := by positivity
        have hq_lt1 : M₀ / (M₀ + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
        have hlim0 : Tendsto (fun n ↦ C * (M₀ / (M₀ + 1)) ^ n) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt1).const_mul C
        exact squeeze_zero hg_nn hC hlim0
      · push Not at hθ_le
        obtain ⟨C, _, hC⟩ := hobj_rates.2.2 ⟨hθ_le, hθ_Ico.2⟩
        have hexp_pos : 0 < 1 / (2 * θ - 1) := div_pos zero_lt_one (by linarith)
        have hlim0 : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-1 / (2 * θ - 1))) atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop hexp_pos).comp
            tendsto_natCast_atTop_atTop).const_mul C
            |>.congr fun n ↦ by simp [neg_div]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
          (.of_forall hg_nn) ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact hC n hn
    have hF_star : dcObjective G H ℋ μ_star = (φ_star : EReal) := by
      have hG_tend : Tendsto (fun n ↦ ∫ x, G x ∂(wMeasure (μ n))) atTop
          (𝓝 (∫ x, G x ∂(wMeasure μ_star))) :=
        ((continuous_integral_of_hasQuadraticGrowth h.continuous_G h.quadGrowth_G).tendsto _).comp
          htend
      have hH_tend : Tendsto (fun n ↦ ∫ x, H x ∂(wMeasure (μ n))) atTop
          (𝓝 (∫ x, H x ∂(wMeasure μ_star))) :=
        ((continuous_integral_of_hasQuadraticGrowth h.continuous_H h.quadGrowth_H).tendsto _).comp
          htend
      have hℋ_dom : ∀ n, μ n ∈ effDom ℋ := fun n ↦ h.effDom_dcObjective_eq ▸ hdom n
      have hℋ_coe : ∀ n, ℋ (μ n) = ((ℋ (μ n)).toReal : EReal) := fun n ↦
        (EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 (hℋ_dom n)))
          ((isProperFunctional_iff.1 h.proper_reg).1 _)).symm
      have hℋ_real_eq : ∀ n, (ℋ (μ n)).toReal =
          (g n + φ_star) - (∫ x, G x ∂(wMeasure (μ n)) - ∫ x, H x ∂(wMeasure (μ n))) := by
        intro n
        have hdc_n := h.dcObjective_eq (μ n)
        rw [hℋ_coe n, ← EReal.coe_add] at hdc_n
        have htr := congrArg EReal.toReal hdc_n
        simp only [EReal.toReal_coe] at htr
        dsimp only [g]; linarith
      have hℋ_tend : Tendsto (fun n ↦ (ℋ (μ n)).toReal) atTop
          (𝓝 (φ_star - (∫ x, G x ∂(wMeasure μ_star) - ∫ x, H x ∂(wMeasure μ_star)))) := by
        simp_rw [hℋ_real_eq]
        simpa using (hg_tend0.add tendsto_const_nhds).sub (hG_tend.sub hH_tend)
      have hℋ_le := lsc_ereal_le_of_tendsto_coe h.lsc_reg htend hℋ_coe hℋ_tend
      have hdc_le : dcObjective G H ℋ μ_star ≤ (φ_star : EReal) := by
        rw [h.dcObjective_eq μ_star]
        refine (add_le_add le_rfl hℋ_le).trans_eq ?_
        rw [← EReal.coe_add]; congr 1; ring
      exact le_antisymm hdc_le (hglb.1 ⟨μ_star, rfl⟩)
    have hglob : IsGlobalMinimizer (dcObjective G H ℋ) μ_star :=
      isGlobalMinimizer_iff.2 fun σ ↦ hF_star ▸ hglb.1 ⟨σ, rfl⟩
    let s : ℕ → ℝ := fun i ↦ ∑' j, Real.sqrt (r (i + j))
    have hs_sum : ∀ i, Summable (fun j ↦ Real.sqrt (r (i + j))) := fun i ↦ by
      simpa only [add_comm i] using (summable_nat_add_iff i).2 hsum_sqrt
    have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ tsum_nonneg fun _ ↦ Real.sqrt_nonneg _
    have hs_step : ∀ k, s k - s (k + 1) = Real.sqrt (r k) := fun k ↦ by
      have hsplit := (hs_sum k).tsum_eq_zero_add
      have htail : (∑' j, Real.sqrt (r (k + (j + 1)))) = s (k + 1) :=
        tsum_congr fun j ↦ by rw [show k + (j + 1) = k + 1 + j by omega]
      dsimp only [s]
      rw [hsplit, add_zero, htail]
      ring
    have hs_anti : Antitone s := antitone_nat_of_succ_le fun k ↦ by
      linarith [hs_step k, Real.sqrt_nonneg (r k)]
    have hdist_le_s : ∀ i : ℕ, dist (μ i) μ_star ≤ s i := by
      intro i
      have htri : ∀ m : ℕ, dist (μ i) (μ (i + m)) ≤
          ∑ j ∈ Finset.range m, Real.sqrt (r (i + j)) := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, show i + (k + 1) = i + k + 1 by omega]
          exact (dist_triangle (μ i) (μ (i + k)) (μ (i + k + 1))).trans
            (add_le_add ih (hdist_le_sqrt (i + k)))
      have htri_s : ∀ m : ℕ, dist (μ i) (μ (i + m)) ≤ s i := fun m ↦
        (htri m).trans ((hs_sum i).sum_le_tsum (Finset.range m) fun _ _ ↦ Real.sqrt_nonneg _)
      have htend_dist : Tendsto (fun m ↦ dist (μ i) (μ (i + m))) atTop (𝓝 (dist (μ i) μ_star)) := by
        have hcomp : Tendsto (fun m ↦ μ (i + m)) atTop (𝓝 μ_star) :=
          (htend.comp (tendsto_add_atTop_nat i)).congr fun m ↦ by dsimp; rw [add_comm]
        exact ((continuous_const.dist continuous_id).tendsto μ_star).comp hcomp
      exact le_of_tendsto_of_tendsto htend_dist tendsto_const_nhds (.of_forall htri_s)
    have hs_succ_le : ∀ k : ℕ, s (k + 1) ≤ Real.sqrt (r k) + K₁ * g (k + 1) ^ (1 - θ) := fun k ↦
      (hs_sum (k + 1)).tsum_le_of_sum_range_le (hsum_tail_le k)
    set K₂ := A_num ^ (1 / (2 * θ)) / ((1 - θ) * η ^ ((1 - θ) / θ) * c ^ (1 / θ))
    have hK₂_pos : 0 < K₂ := by positivity
    have hK1_g_le : ∀ k : ℕ, K₁ * g (k + 1) ^ (1 - θ) ≤ K₂ * r k ^ ((1 - θ) / (2 * θ)) := by
      intro k
      have hgθ_le : g (k + 1) ^ θ ≤ (A_num ^ (1 / 2 : ℝ) / (c * η)) * r k ^ (1 / 2 : ℝ) := by
        have h1 := hgap_pos k
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ hη_pos] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc_pos hη_pos)]
        linarith
      have hexp_pos : 0 < (1 - θ) / θ := div_pos h1θ_pos hθ_pos
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (hg_pos _).le θ) hgθ_le hexp_pos.le
      have hlhs : (g (k + 1) ^ θ) ^ ((1 - θ) / θ) = g (k + 1) ^ (1 - θ) := by
        rw [← Real.rpow_mul (hg_pos _).le, mul_div_cancel₀ _ hθ_pos.ne']
      rw [hlhs, Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hc_pos.le hη_pos.le,
        ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul (hr_pos k).le] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow hK₁_pos.le
      refine hmul.trans_eq ?_
      dsimp only [K₁, K₂]
      rw [Real.sqrt_eq_rpow]
      have hA_comb : A_num ^ (1 / 2 : ℝ) * A_num ^ ((1 / 2 : ℝ) * ((1 - θ) / θ)) =
          A_num ^ (1 / (2 * θ)) := by
        rw [← Real.rpow_add hA_pos]
        congr 1; field_simp [hθ_pos.ne']; ring
      have hc_comb : c * c ^ ((1 - θ) / θ) = c ^ (1 / θ) := by
        calc c * c ^ ((1 - θ) / θ) = c ^ (1 : ℝ) * c ^ ((1 - θ) / θ) := by rw [Real.rpow_one]
          _ = c ^ (1 + (1 - θ) / θ) := (Real.rpow_add hc_pos _ _).symm
          _ = c ^ (1 / θ) := by congr 1; field_simp [hθ_pos.ne']; ring
      have hr_exp : (1 / 2 : ℝ) * ((1 - θ) / θ) = (1 - θ) / (2 * θ) := by ring
      rw [hr_exp]
      have hc1 : c ^ ((1 - θ) / θ) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
      have hc2 : c ^ (1 / θ) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
      have hη1 : η ^ ((1 - θ) / θ) ≠ 0 := (Real.rpow_pos_of_pos hη_pos _).ne'
      field_simp [h1θ_pos.ne', hc_pos.ne', hc1, hc2, hη1]
      calc A_num ^ (1 / 2 : ℝ) * A_num ^ ((1 - θ) / (2 * θ)) * r k ^ ((1 - θ) / (2 * θ)) *
            c ^ (1 / θ)
          = (A_num ^ (1 / 2 : ℝ) * A_num ^ ((1 / 2 : ℝ) * ((1 - θ) / θ))) *
              r k ^ ((1 - θ) / (2 * θ)) * c ^ (1 / θ) := by rw [hr_exp]
        _ = A_num ^ (1 / (2 * θ)) * r k ^ ((1 - θ) / (2 * θ)) * c ^ (1 / θ) := by rw [hA_comb]
        _ = (c * c ^ ((1 - θ) / θ)) * r k ^ ((1 - θ) / (2 * θ)) * A_num ^ (1 / (2 * θ)) := by
            rw [hc_comb]; ring
    have hs_bound : ∀ k : ℕ,
        s (k + 1) ≤ r k ^ (1 / 2 : ℝ) + K₂ * r k ^ ((1 - θ) / (2 * θ)) := fun k ↦ by
      rw [← Real.sqrt_eq_rpow]
      exact (hs_succ_le k).trans (add_le_add le_rfl (hK1_g_le k))
    have hr_tend0 : Tendsto r atTop (𝓝 0) :=
      (summable_step_integral h hS hη hseq hμ₀).tendsto_atTop_zero
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (hr_tend0.eventually (Iio_mem_nhds zero_lt_one))
    refine ⟨hcauchy, μ_star, htend, hglob, hF_star,
      fun hθ0 ↦ absurd hθ0 hθ_ne0, fun hθ_Ioc ↦ ?_, fun hθ_Ioo ↦ ?_⟩
    · intro M
      have hM_eq : M = 1 + K₂ := rfl
      have hM_pos : 0 < M := by rw [hM_eq]; positivity
      have hexp_ge : (1 / 2 : ℝ) ≤ (1 - θ) / (2 * θ) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith [hθ_Ioc.2]
      have hrec_s : ∀ k ≥ k₀, zeroZeroPow (s (k + 1)) 1 ≤ M * (s k - s (k + 1)) := by
        intro k hk
        rw [zeroZeroPow_of_theta_pos zero_lt_one, Real.rpow_one, hs_step k, Real.sqrt_eq_rpow,
          hM_eq]
        have hr_le1 : r k ≤ 1 := (hk₀ k hk).le
        have hpow_le : r k ^ ((1 - θ) / (2 * θ)) ≤ r k ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (hr_pos k) hr_le1 hexp_ge
        calc s (k + 1) ≤ r k ^ (1 / 2 : ℝ) + K₂ * r k ^ ((1 - θ) / (2 * θ)) := hs_bound k
          _ ≤ r k ^ (1 / 2 : ℝ) + K₂ * r k ^ (1 / 2 : ℝ) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow_le hK₂_pos.le)
          _ = (1 + K₂) * r k ^ (1 / 2 : ℝ) := by ring
      obtain ⟨C, hC_pos, hC⟩ := nonincreasing_seq_rate_Ioc hs_anti hs_nn ⟨zero_lt_one, le_rfl⟩
        hM_pos ⟨k₀, hrec_s⟩
      exact ⟨C, hC_pos.le, fun n ↦ (hdist_le_s n).trans (hC n)⟩
    · set M := 1 + K₂
      have hM_pos : 0 < M := by positivity
      set α := θ / (1 - θ)
      have hα_gt1 : 1 < α := (one_lt_div h1θ_pos).2 (by linarith [hθ_Ioo.1])
      have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
      have hexp_le : (1 - θ) / (2 * θ) ≤ (1 / 2 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [hθ_Ioo.1]
      have hrec_s : ∀ k ≥ k₀, zeroZeroPow (s (k + 1)) α ≤ M ^ α * (s k - s (k + 1)) := by
        intro k hk
        rw [zeroZeroPow_of_theta_pos hα_pos, hs_step k]
        have hr_le1 : r k ≤ 1 := (hk₀ k hk).le
        have hpow_le : r k ^ (1 / 2 : ℝ) ≤ r k ^ ((1 - θ) / (2 * θ)) :=
          Real.rpow_le_rpow_of_exponent_ge (hr_pos k) hr_le1 hexp_le
        have hs1 : s (k + 1) ≤ M * r k ^ ((1 - θ) / (2 * θ)) := by
          calc s (k + 1) ≤ r k ^ (1 / 2 : ℝ) + K₂ * r k ^ ((1 - θ) / (2 * θ)) := hs_bound k
            _ ≤ r k ^ ((1 - θ) / (2 * θ)) + K₂ * r k ^ ((1 - θ) / (2 * θ)) :=
                add_le_add hpow_le le_rfl
            _ = M * r k ^ ((1 - θ) / (2 * θ)) := by dsimp only [M]; ring
        have hp_pow := Real.rpow_le_rpow (hs_nn (k + 1)) hs1 hα_pos.le
        refine hp_pow.trans_eq ?_
        rw [Real.mul_rpow hM_pos.le (by positivity), ← Real.rpow_mul (hr_pos k).le]
        have hexp_eq : ((1 - θ) / (2 * θ)) * α = 1 / 2 := by
          dsimp only [α]; field_simp [hθ_pos.ne', h1θ_pos.ne']
        rw [hexp_eq, ← Real.sqrt_eq_rpow]
      obtain ⟨τ, hτ_pos, hτ⟩ := nonincreasing_seq_rate_gt_one hs_anti hs_nn hα_gt1
        (Real.rpow_pos_of_pos hM_pos α) ⟨k₀, hrec_s⟩
      have hexp_rate : -1 / (α - 1) = -(1 - θ) / (2 * θ - 1) := by
        dsimp only [α]
        have h2θ1 : 2 * θ - 1 ≠ 0 := by linarith [hθ_Ioo.1]
        field_simp [h1θ_pos.ne', h2θ1]; ring
      rw [hexp_rate] at hτ
      exact ⟨τ, hτ_pos.le, fun n hn ↦ (hdist_le_s n).trans (hτ n hn)⟩

end Papers.arxiv_2406_00502
