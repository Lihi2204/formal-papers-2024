module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, symmetry, smoothing: I", arXiv:2405.13143,
   https://arxiv.org/abs/2405.13143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13143.SymmetricNoise
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias.Pointwise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Bias Plus Noise vs. Uniform and Bounded Uniformity

This module formalizes Section 2 (`thm:sbpn-vs-uniform`, `thm:sbpn-vs-k-wise`, and all supporting
claims) of `arXiv:2405.13143`:

- The symmetric distribution `distAlpha` ($D_\alpha$) supported on Fourier level `2k`, its
  nonnegativity (`distAlphaWeight_nonneg`, `claim:krawtchouk-even`) proved without Levenshtein's
  root bound, its basic `(2k-1)`-wise uniformity / small-bias / TV-closeness properties (unlabeled
  claim at L452), and its noise invariance (`convolve_distAlpha_noiseDist`,
  `claim:noise-invariant`).
- The pointwise lower bound `distAlpha_ptwise_lb` (`claim:ptwise-lb`, repaired at threshold
  `t ≥ 2 √(2k(n - 2k))` and denominator `8kn`), an explicit counterexample
  `claim_ptwise_lb_counterexample` to the literal `2 √(kn)` threshold at `n = 42, k = 6, w = 5`,
  an elementary universal binomial lower tail `prob_uniform_signSum_ge_ge`, and the threshold
  separation theorem `sbpn_vs_uniform` (`thm:sbpn-vs-uniform`, repaired at `2 √(2kn)`).
- Deterministic symmetric Boolean rounding (`exists_symmetric_bool_advantage_ge`, unlabeled claim
  at L518), the truncated-polynomial distinguisher `distAlpha_oz_distinguish`
  (`claim:OZ-distinguish`, repaired for `(2k)`-wise uniform distributions with
  `β = 1 / (100 log(1 / α))`), a counterexample `claim_OZ_distinguish_kwise_counterexample` to the
  literal `k`-wise uniform wording, and the full symmetric separation theorem `sbpn_vs_kwise`
  (`thm:sbpn-vs-k-wise`, with `log (2 / ρ)`).
-/

public section

namespace Papers.arxiv_2405_13143

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators Cslib.Probability.PMF

/-! ### Elementary binomial lower bound `(n / m)^m ≤ C(n, m)` -/

/-- For `1 ≤ m ≤ n`, `(n / m)^m ≤ C(n, m)`. -/
theorem div_pow_le_choose {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ((n : ℝ) / m) ^ m ≤ (n.choose m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
  suffices h : (n : ℝ) ^ m * (m.factorial : ℝ) ≤
    (m : ℝ) ^ m * ((n.choose m : ℝ) * (m.factorial : ℝ)) by
    rw [← mul_assoc] at h
    have h1 := le_of_mul_le_mul_right h hfact_pos
    rwa [div_pow, div_le_iff₀ (pow_pos hm_pos m), mul_comm]
  have hdesc : (n.choose m : ℝ) * (m.factorial : ℝ) = ((n.descFactorial m : ℕ) : ℝ) := by
    exact_mod_cast (by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm])
  rw [hdesc]
  -- Both sides are products over `j ∈ range m`: `n * (m - j) ≤ m * (n - j)`
  have hprod_desc : ∀ r ≤ n, ((n.descFactorial r : ℕ) : ℝ) = ∏ j ∈ range r, ((n - j : ℕ) : ℝ) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), prod_range_succ, mul_comm]
  have hprod_fact : ∀ r : ℕ, (r.factorial : ℝ) = ∏ j ∈ range r, ((r - j : ℕ) : ℝ) := by
    intro r
    have := hprod_desc r
    -- Prove directly by induction
    clear this
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, ih, prod_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, mul_comm]
  rw [hprod_desc m hmn, hprod_fact m]
  have hpow_n : (n : ℝ) ^ m = ∏ _j ∈ range m, (n : ℝ) := by rw [prod_const, card_range]
  have hpow_m : (m : ℝ) ^ m = ∏ _j ∈ range m, (m : ℝ) := by rw [prod_const, card_range]
  rw [hpow_n, hpow_m, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
  have hjm : j < m := mem_range.1 hj
  have hjn : j ≤ n := hjm.le.trans hmn
  rw [Nat.cast_sub hjm.le, Nat.cast_sub hjn]
  have hmn_r : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
  have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-! ### The distribution `D_α` and its properties (`claim:krawtchouk-even`,
  `claim:noise-invariant`) -/

/-- Unnormalized probability weight function of `D_α` on `BitString n`. -/
@[expose] noncomputable def distAlphaWeight (n k : ℕ) (α : ℝ) (x : BitString n) : ℝ :=
  (2 : ℝ)⁻¹ ^ n *
    (1 + α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
      Real.krawtchoukEval 2 n (2 * k) (weight x))

/-- Explicit expansion of `distAlphaWeight`. -/
theorem distAlphaWeight_eq (n k : ℕ) (α : ℝ) (x : BitString n) :
    distAlphaWeight n k α x =
      (2 : ℝ)⁻¹ ^ n *
        (1 + α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
          Real.krawtchoukEval 2 n (2 * k) (weight x)) := rfl

/-- **Claim (`claim:krawtchouk-even`)**: for `1 ≤ k`, `2 k ≤ n`, and `0 ≤ α ≤ 1 / (5 e)`,
`distAlphaWeight n k α x ≥ 0` for every `x : BitString n`. -/
theorem distAlphaWeight_nonneg {n k : ℕ} {α : ℝ} (hk1 : 1 ≤ k) (h2kn : 2 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) (x : BitString n) :
    0 ≤ distAlphaWeight n k α x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hc_pos : (0 : ℝ) < (n.choose (2 * k) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos h2kn)
  refine mul_nonneg (by positivity) ?_
  by_cases hbal : |signSum x| ≤ 2 * Real.sqrt (2 * (k : ℝ) * n)
  · -- Balanced regime: `|1^T x| ≤ 2 √(2 k n)`, bound via `cor:bijlsv-ineq`
    have hK_le : |Real.krawtchoukEval 2 n (2 * k) (weight x)| ≤
        (n.choose (2 * k) : ℝ) * ((10 * (k : ℝ)) / n) ^ k := by
      have hbij := abs_normKrawtchouk_le (n := n) (ℓ := 2 * k) (w := weight x)
        (by omega) h2kn (weight_le_length x)
      rw [normKrawtchouk_eq_div, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos,
        mul_comm _ (n.choose (2 * k) : ℝ)] at hbij
      refine hbij.trans (mul_le_mul_of_nonneg_left ?_ hc_pos.le)
      rw [show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have hsq : ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 ≤ 8 * (k : ℝ) * n := by
        rw [← signSum_fin x, ← sq_abs]
        calc |signSum x| ^ 2 ≤ (2 * Real.sqrt (2 * (k : ℝ) * n)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hbal 2
          _ = 8 * (k : ℝ) * n := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hdiv : ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤ 8 * (k : ℝ) / n := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
        nlinarith
      push_cast
      linarith [show 2 * (k : ℝ) / n + 8 * (k : ℝ) / n = 10 * (k : ℝ) / n by ring]
    have hchoose_sqrt : Real.sqrt (n.choose (2 * k) : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (2 * k)) ^ k := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [← pow_mul, mul_comm k 2]
      simpa [Nat.cast_mul, Nat.cast_ofNat] using choose_le_exp_div_pow (n := n) (k := 2 * k)
        (by omega)
    have hterm_le : |α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
        Real.krawtchoukEval 2 n (2 * k) (weight x)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hα0 k),
        abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      calc α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
              |Real.krawtchoukEval 2 n (2 * k) (weight x)|
          ≤ α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
              ((n.choose (2 * k) : ℝ) * (10 * (k : ℝ) / n) ^ k) :=
            mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ = α ^ k * Real.sqrt (n.choose (2 * k) : ℝ) * (10 * (k : ℝ) / n) ^ k := by
            have hinv : (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * (n.choose (2 * k) : ℝ) =
                Real.sqrt (n.choose (2 * k) : ℝ) := by
              rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.2 hc_pos).ne', Real.mul_self_sqrt hc_pos.le]
            linear_combination α ^ k * (10 * (k : ℝ) / n) ^ k * hinv
        _ ≤ α ^ k * (Real.exp 1 * (n : ℝ) / (2 * k)) ^ k * (10 * (k : ℝ) / n) ^ k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hchoose_sqrt (by positivity)) (by positivity)
        _ = (5 * Real.exp 1 * α) ^ k := by
            rw [← mul_pow, ← mul_pow]
            congr 1; field_simp [hn_pos.ne', hk_pos.ne']; ring
        _ ≤ 1 ^ k := pow_le_pow_left₀ (by positivity) (by
            have h := (le_div_iff₀ (show (0 : ℝ) < 5 * Real.exp 1 by positivity)).1 hα1
            linarith) k
        _ = 1 := one_pow k
    linarith [(abs_le.1 hterm_le).1]
  · -- Unbalanced regime: `|1^T x| > 2 √(2 k n)` implies `4 k ≤ n` and `K(2k, wt x) ≥ 0`
    have hgt : 2 * Real.sqrt (2 * (k : ℝ) * n) < |signSum x| := not_le.1 hbal
    have h4k_le : 4 * k ≤ n := by
      have hle_n : |signSum x| ≤ n := by simpa using abs_signSum_le x
      have hsq : (2 * Real.sqrt (2 * (k : ℝ) * n)) ^ 2 < (n : ℝ) ^ 2 :=
        pow_lt_pow_left₀ (hgt.trans_le hle_n) (by positivity) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have h8 : 8 * (k : ℝ) < n := by nlinarith
      have hnat : 8 * k < n := by exact_mod_cast h8
      omega
    have ht_ge : 2 * Real.sqrt ((2 * k : ℝ) * ((n : ℝ) - 2 * k)) ≤
      |(n : ℝ) - 2 * (weight x : ℝ)| := by
      rw [← signSum_fin x]
      refine le_trans ?_ hgt.le
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
      nlinarith
    have hK_nn : 0 ≤ Real.krawtchoukEval 2 n (2 * k) (weight x) := by
      have hlb := normKrawtchouk_even_ge_pow h4k_le (weight_le_length x) ht_ge
      have hnn : 0 ≤ normKrawtchouk n (2 * k) (weight x) := le_trans (by positivity) hlb
      rw [normKrawtchouk_eq_div, le_div_iff₀ hc_pos, zero_mul] at hnn
      exact hnn
    have hterm_nn : 0 ≤ α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
        Real.krawtchoukEval 2 n (2 * k) (weight x) := by positivity
    linarith

/-- The sum of `distAlphaWeight n k α x` over `BitString n` equals `1`. -/
theorem sum_distAlphaWeight {n k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) :
    ∑ x : BitString n, distAlphaWeight n k α x = 1 := by
  have hsumK : ∑ x : BitString n, Real.krawtchoukEval 2 n (2 * k) (weight x) = 0 := by
    simp_rw [← sum_powersetCard_chi_eq_krawtchoukEval]
    rw [sum_comm]
    refine sum_eq_zero fun S hS => ?_
    have hne : S ≠ ∅ := by
      intro h0
      have hcard := (mem_powersetCard.1 hS).2
      rw [h0, card_empty] at hcard
      omega
    simp only [sum_chi, hne, ↓reduceIte]
  simp only [distAlphaWeight, ← mul_sum, sum_add_distrib, ← mul_sum, hsumK, mul_zero, add_zero,
    sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_one, inv_pow]
  field_simp

/-- The O'Donnell–Zhao / Derksen–Ivanov–Lee–Viola distribution `D_α` on `BitString n`
for `1 ≤ k`, `2 k ≤ n`, `0 ≤ α ≤ 1 / (5 e)`. -/
noncomputable def distAlpha (n k : ℕ) (hk1 : 1 ≤ k) (h2kn : 2 * k ≤ n) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) : PMF (BitString n) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (distAlphaWeight n k α x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => distAlphaWeight_nonneg hk1 h2kn hα0 hα1 x),
      sum_distAlphaWeight hk1 α, ENNReal.ofReal_one])

/-- Real probability mass of `distAlpha`. -/
theorem distAlpha_apply_toReal {n k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) (x : BitString n) :
    (distAlpha n k hk1 h2kn α hα0 hα1 x).toReal = distAlphaWeight n k α x := by
  simp [distAlpha, ENNReal.toReal_ofReal (distAlphaWeight_nonneg hk1 h2kn hα0 hα1 x)]

/-- `D_α` is a symmetric distribution. -/
theorem isSymmetricDist_distAlpha {n k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) :
    IsSymmetricDist (distAlpha n k hk1 h2kn α hα0 hα1) := by
  intro x y hxy
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
  simp only [distAlpha_apply_toReal, distAlphaWeight, hxy]

/-- Exact parity bias of `D_α`: `1` on `∅`, `α^k / √C(n, 2k)` on `#S = 2k`, and `0` otherwise. -/
theorem bias_distAlpha {n k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) (S : Finset (Fin n)) :
    bias (distAlpha n k hk1 h2kn α hα0 hα1) S =
      if S = ∅ then 1
      else if #S = 2 * k then α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹
      else 0 := by
  rw [bias]
  simp_rw [distAlpha_apply_toReal, distAlphaWeight]
  have h1 : ∑ x : BitString n, (2 : ℝ)⁻¹ ^ n *
      (1 + α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
        Real.krawtchoukEval 2 n (2 * k) (weight x)) * chi ℝ S x =
      𝔼 x : BitString n, (1 + α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
        Real.krawtchoukEval 2 n (2 * k) (weight x)) * chi ℝ S x := by
    rw [Fintype.expect_eq_sum_div_card, sum_div]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      inv_pow, div_eq_inv_mul, mul_assoc]
  rw [h1]
  simp_rw [add_mul, one_mul, mul_assoc]
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, expect_chi]
  have hinner : 𝔼 x : BitString n, Real.krawtchoukEval 2 n (2 * k) (weight x) * chi ℝ S x =
      if #S = 2 * k then 1 else 0 := by
    simp_rw [← sum_powersetCard_chi_eq_krawtchoukEval, sum_mul]
    rw [expect_sum_comm]
    simp_rw [expect_chi_mul_chi]
    by_cases hS : #S = 2 * k
    · simp only [hS, ↓reduceIte]
      rw [sum_eq_single S]
      · simp
      · intro T _ hTS; simp only [hTS, ↓reduceIte]
      · intro hnot; exact absurd (mem_powersetCard.2 ⟨subset_univ _, hS⟩) hnot
    · simp only [hS, ↓reduceIte]
      refine sum_eq_zero fun T hT => ?_
      have hne : T ≠ S := fun hTS => hS (hTS ▸ (mem_powersetCard.1 hT).2)
      simp only [hne, ↓reduceIte]
  rw [hinner]
  by_cases hS0 : S = ∅
  · subst hS0
    have hne : #(∅ : Finset (Fin n)) ≠ 2 * k := by simp; omega
    simp only [↓reduceIte, hne, mul_zero, add_zero]
  · simp only [hS0, ↓reduceIte, zero_add]
    split_ifs <;> ring

/-- **Unlabeled Claim (L452, properties 1–3)**: for `1 ≤ k`, `2 k ≤ n`, `0 ≤ α ≤ 1 / (5 e)`:
(1) `D_α` is `(2k - 1)`-wise uniform;
(2) `D_α` is `α^k C(n, 2k)^(-1/2)`-biased;
(3) `D_α` is `(α e^3 / 2)^k`-close to a `(2k)`-wise uniform distribution (in fact within
`(1 / 2) α^k` of uniform). -/
theorem distAlpha_properties {n k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) :
    IsKWiseIndependent (2 * k - 1) (distAlpha n k hk1 h2kn α hα0 hα1) ∧
    IsSmallBias (α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹) (distAlpha n k hk1 h2kn α hα0 hα1) ∧
    dist (distAlpha n k hk1 h2kn α hα0 hα1) (uniformOfFintype (BitString n)) ≤
      (α * Real.exp 3 / 2) ^ k := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS hSk
    have hne : #S ≠ 2 * k := by omega
    simp only [bias_distAlpha hk1 h2kn hα0 hα1 S, hS.ne_empty, hne, ↓reduceIte, abs_zero]
    exact le_rfl
  · intro S hS
    simp only [bias_distAlpha hk1 h2kn hα0 hα1 S, hS.ne_empty, ↓reduceIte]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  · -- `dist D_α U = (1/2) 𝔼_x [α^k C(n, 2k)^(-1/2) |K(2k, wt x)|] ≤ (1/2) α^k ≤ (α e^3 / 2)^k`
    have hc_pos : (0 : ℝ) < (n.choose (2 * k) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos h2kn)
    have hdist_le_half : dist (distAlpha n k hk1 h2kn α hα0 hα1)
        (uniformOfFintype (BitString n)) ≤ α ^ k / 2 := by
      rw [dist_eq]
      have hterm (x : BitString n) :
          |(distAlpha n k hk1 h2kn α hα0 hα1 x).toReal -
            ((uniformOfFintype (BitString n)) x).toReal| =
          (2 : ℝ)⁻¹ ^ n * (α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
            |Real.krawtchoukEval 2 n (2 * k) (weight x)|) := by
        rw [distAlpha_apply_toReal, distAlphaWeight, uniformOfFintype_apply]
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
          Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, inv_pow]
        rw [show (2 ^ n : ℝ)⁻¹ * (1 + α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
            Real.krawtchoukEval 2 n (2 * k) (weight x)) - (2 ^ n : ℝ)⁻¹ =
            (2 ^ n : ℝ)⁻¹ * (α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
              Real.krawtchoukEval 2 n (2 * k) (weight x)) by ring,
          abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹),
          abs_of_nonneg (pow_nonneg hα0 k), abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      simp_rw [hterm]
      rw [← mul_sum, ← mul_sum]
      have hexp_abs : (2 : ℝ)⁻¹ ^ n * ∑ x : BitString n,
        |Real.krawtchoukEval 2 n (2 * k) (weight x)| =
          𝔼 x : BitString n, |Real.krawtchoukEval 2 n (2 * k) (weight x)| := by
        rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
        simp [inv_pow]
      rw [mul_left_comm, hexp_abs]
      have hcs : 𝔼 x : BitString n, |Real.krawtchoukEval 2 n (2 * k) (weight x)| ≤
          Real.sqrt (n.choose (2 * k) : ℝ) := by
        have h := Real.expect_mul_le_sqrt_mul_sqrt (univ : Finset (BitString n))
          (fun x => |Real.krawtchoukEval 2 n (2 * k) (weight x)|) (fun _ => (1 : ℝ))
        simp only [mul_one, one_pow, expect_const univ_nonempty (1 : ℝ), Real.sqrt_one, sq_abs,
          expect_krawtchoukEval_two_sq] at h
        exact h
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      calc α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
              𝔼 x : BitString n, |Real.krawtchoukEval 2 n (2 * k) (weight x)|
          ≤ α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * Real.sqrt (n.choose (2 * k) : ℝ) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = α ^ k := by rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hc_pos).ne', mul_one]
    refine hdist_le_half.trans ?_
    have he3 : (2 : ℝ) ≤ Real.exp 3 := by
      have : (1 : ℝ) + 3 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      linarith
    have hpow_ge : (1 : ℝ) ≤ (Real.exp 3 / 2) ^ k :=
      one_le_pow₀ ((one_le_div zero_lt_two).2 he3)
    calc α ^ k / 2 ≤ α ^ k := by linarith [pow_nonneg hα0 k]
      _ ≤ α ^ k * (Real.exp 3 / 2) ^ k := le_mul_of_one_le_right (pow_nonneg hα0 k) hpow_ge
      _ = (α * Real.exp 3 / 2) ^ k := by rw [← mul_pow]; congr 1; ring

/-- Bias upper bound `(2 k α / n)^k` for `D_α`. -/
theorem distAlpha_isSmallBias_pow {n k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) :
    IsSmallBias ((2 * (k : ℝ) * α / n) ^ k) (distAlpha n k hk1 h2kn α hα0 hα1) := by
  refine (distAlpha_properties hk1 h2kn hα0 hα1).2.1.mono ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hclb := div_pow_le_choose (n := n) (m := 2 * k) (by omega) h2kn
  have hsqrt : ((n : ℝ) / (2 * k)) ^ k ≤ Real.sqrt (n.choose (2 * k) : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _), ← pow_mul, mul_comm k 2]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hclb
  have hinv : (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ ≤ (2 * (k : ℝ) / n) ^ k := by
    rw [inv_le_comm₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.choose_pos h2kn))) (by positivity),
      ← inv_pow, inv_div]
    exact hsqrt
  calc α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹
      ≤ α ^ k * (2 * (k : ℝ) / n) ^ k := mul_le_mul_of_nonneg_left hinv (pow_nonneg hα0 k)
    _ = (2 * (k : ℝ) * α / n) ^ k := by rw [← mul_pow]; congr 1; ring

/-- **Claim (`claim:noise-invariant`)**: `D_α · N_ρ = D_{α * ρ^2}` for every `ρ ∈ [0, 1]`. -/
theorem convolve_distAlpha_noiseDist {n k : ℕ} (hk1 : 1 ≤ k) (h2kn : 2 * k ≤ n) {α ρ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    convolve (distAlpha n k hk1 h2kn α hα0 hα1) (noiseDist (Fin n) ρ (by linarith) hρ1) =
      distAlpha n k hk1 h2kn (α * ρ ^ 2) (by positivity)
        ((mul_le_of_le_one_right hα0 (pow_le_one₀ hρ0 hρ1)).trans hα1) := by
  have hα'0 : 0 ≤ α * ρ ^ 2 := by positivity
  have hα'1 : α * ρ ^ 2 ≤ 1 / (5 * Real.exp 1) :=
    (mul_le_of_le_one_right hα0 (pow_le_one₀ hρ0 hρ1)).trans hα1
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
  have h1 := sum_bias_mul_chi
    (convolve (distAlpha n k hk1 h2kn α hα0 hα1) (noiseDist (Fin n) ρ (by linarith) hρ1)) z
  have h2 := sum_bias_mul_chi (distAlpha n k hk1 h2kn (α * ρ ^ 2) hα'0 hα'1) z
  have hbias_eq : ∀ S : Finset (Fin n),
      bias (convolve (distAlpha n k hk1 h2kn α hα0 hα1) (noiseDist (Fin n) ρ (by linarith) hρ1)) S =
      bias (distAlpha n k hk1 h2kn (α * ρ ^ 2) hα'0 hα'1) S := by
    intro S
    rw [bias_convolve_noiseDist, bias_distAlpha hk1 h2kn hα0 hα1,
      bias_distAlpha hk1 h2kn hα'0 hα'1]
    split_ifs with h1' h2'
    · subst h1'; simp
    · rw [h2', mul_pow, ← pow_mul, mul_comm 2 k]; ring
    · simp
  have heq : (2 : ℝ) ^ n *
      (convolve (distAlpha n k hk1 h2kn α hα0 hα1)
        (noiseDist (Fin n) ρ (by linarith) hρ1) z).toReal =
      (2 : ℝ) ^ n * (distAlpha n k hk1 h2kn (α * ρ ^ 2) hα'0 hα'1 z).toReal := by
    simpa only [Fintype.card_fin] using
      h1.symm.trans ((sum_congr rfl fun S _ => by rw [hbias_eq S]).trans h2)
  exact mul_left_cancel₀ (by positivity) heq

/-! ### Pointwise lower bound (`claim:ptwise-lb`) and threshold separation -/

/-- **Claim (`claim:ptwise-lb`, sharp form)**: for `1 ≤ k`, `4 k ≤ n`, `α ∈ [0, 1 / (5 e)]`,
and every string `x` with `|signSum x| ≥ 2 √(2 k (n - 2 k))`,
`D_α(x) ≥ U(x) * (1 + (α * (signSum x)^2 / (8 k n))^k)`. -/
theorem distAlpha_ptwise_lb {n k : ℕ} (hk1 : 1 ≤ k) (h4kn : 4 * k ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) (x : BitString n)
    (ht : 2 * Real.sqrt ((2 * k : ℝ) * ((n : ℝ) - 2 * k)) ≤ |signSum x|) :
    ((uniformOfFintype (BitString n)) x).toReal *
        (1 + (α * signSum x ^ 2 / (8 * (k : ℝ) * n)) ^ k) ≤
      (distAlpha n k hk1 (by omega) α hα0 hα1 x).toReal := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hc_pos : (0 : ℝ) < (n.choose (2 * k) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  rw [distAlpha_apply_toReal, distAlphaWeight, uniformOfFintype_apply]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, inv_pow]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have hK_lb := normKrawtchouk_even_ge_pow h4kn (weight_le_length x) (by rwa [← signSum_fin x])
  rw [normKrawtchouk_eq_div, le_div_iff₀ hc_pos, ← signSum_fin x] at hK_lb
  have hclb := div_pow_le_choose (n := n) (m := 2 * k) (by omega) (by omega)
  have hsqrt_lb : ((n : ℝ) / (2 * k)) ^ k ≤ Real.sqrt (n.choose (2 * k) : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _), ← pow_mul, mul_comm k 2]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hclb
  have hinv_cancel : (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ * (n.choose (2 * k) : ℝ) =
      Real.sqrt (n.choose (2 * k) : ℝ) := by
    rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.2 hc_pos).ne', Real.mul_self_sqrt hc_pos.le]
  calc (α * signSum x ^ 2 / (8 * (k : ℝ) * n)) ^ k
      = α ^ k * ((n : ℝ) / (2 * k)) ^ k * (|signSum x| / (2 * n)) ^ (2 * k) := by
        rw [pow_mul, div_pow (|signSum x|), sq_abs, ← mul_pow, ← mul_pow]
        congr 1; field_simp [hk_pos.ne', hn_pos.ne']; ring
    _ ≤ α ^ k * Real.sqrt (n.choose (2 * k) : ℝ) * (|signSum x| / (2 * n)) ^ (2 * k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_lb (pow_nonneg hα0 k)) (by positivity)
    _ = α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
          ((|signSum x| / (2 * n)) ^ (2 * k) * (n.choose (2 * k) : ℝ)) := by
        linear_combination -α ^ k * (|signSum x| / (2 * n)) ^ (2 * k) * hinv_cancel
    _ ≤ α ^ k * (Real.sqrt (n.choose (2 * k) : ℝ))⁻¹ *
          Real.krawtchoukEval 2 n (2 * k) (weight x) :=
        mul_le_mul_of_nonneg_left hK_lb (by positivity)

/-- **Counterexample to literal `claim:ptwise-lb` at threshold `2 √(k n)`**:
at `n = 42, k = 6, w = 5`, we have `t = 42 - 10 = 32 ≥ 2 √(6 * 42)`, yet
`K_42(12, 5) = -467976 < 0`, so `D_α(x) < U(x)` for every `α > 0`. -/
theorem claim_ptwise_lb_counterexample :
    2 * Real.sqrt ((6 : ℝ) * 42) ≤ (42 : ℝ) - 2 * 5 ∧
      Real.krawtchoukEval 2 42 12 5 < 0 := by
  constructor
  · have h1 : (2 * Real.sqrt ((6 : ℝ) * 42)) ^ 2 ≤ ((42 : ℝ) - 2 * 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg ((6 : ℝ) * 42)]
  · have hZ : (∑ a ∈ range 13, (-1 : ℤ) ^ a * (5 : ℕ).choose a * (37 : ℕ).choose (12 - a)) =
        -467976 := by decide
    have hK : Real.krawtchoukEval 2 42 12 5 = -467976 := by
      rw [Real.krawtchoukEval_def]
      have hcast : (∑ a ∈ range 13, (-1 : ℝ) ^ a * ((2 : ℝ) - 1) ^ (12 - a) *
          ((5 : ℕ).choose a : ℝ) * (((42 - 5 : ℕ).choose (12 - a) : ℕ) : ℝ)) =
          ((∑ a ∈ range 13, (-1 : ℤ) ^ a * (5 : ℕ).choose a *
            (37 : ℕ).choose (12 - a) : ℤ) : ℝ) := by
        push_cast
        refine sum_congr rfl fun a _ => ?_
        norm_num
      rw [hcast, hZ]
      norm_num
    linarith

/-- Universal lower bound on the symmetric binomial tail: for all `n ≥ 16` and `0 ≤ T ≤ n / 2`,
`Pr[signSum U ≥ T] ≥ (1 / 50) * 2^(-2 * T^2 / n)`. -/
theorem prob_uniform_signSum_ge_ge {n : ℕ} {T : ℝ} (hn : 16 ≤ n) (hT0 : 0 ≤ T)
    (hTn : T ≤ (n : ℝ) / 2) :
    (1 / 50 : ℝ) * (2 : ℝ) ^ (-(2 * T ^ 2 / n)) ≤
      ((uniformOfFintype (BitString n)).toOuterMeasure {x : BitString n | T ≤
        signSum x}).toReal := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  -- Take `m := Nat.sqrt n / 4` consecutive weights `w ∈ Ioc (w_top - m) w_top`
  set w_top : ℕ := Nat.floor (((n : ℝ) - T) / 2)
  set m : ℕ := Nat.sqrt n / 4
  have hsqrt_ge4 : 4 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]; omega
  have hm1 : 1 ≤ m := by omega
  have hm_le : (m : ℝ) ≤ Real.sqrt n / 4 := by
    have h1 : (4 * m : ℕ) ≤ Nat.sqrt n := by omega
    have h2 : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_pow, sq]
      exact_mod_cast Nat.sqrt_le n
    have h1' : 4 * (m : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast h1
    linarith
  have hm_ge : Real.sqrt n / 8 ≤ (m : ℝ) := by
    have h1 : Nat.sqrt n < 4 * m + 4 := by omega
    have h2 : Real.sqrt n < ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_lt' (by positivity), ← Nat.cast_pow, sq]
      exact_mod_cast Nat.lt_succ_sqrt n
    have h3 : (Nat.sqrt n : ℝ) + 1 ≤ 4 * (m : ℝ) + 4 := by exact_mod_cast h1
    have h4 : (4 : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ 4 * m)
    push_cast at h2
    linarith
  have hw_top_ge : (n : ℝ) / 4 - 1 < (w_top : ℝ) := by
    have hfl := Nat.lt_floor_add_one (((n : ℝ) - T) / 2)
    linarith
  have hw_top_le : 2 * (w_top : ℝ) ≤ (n : ℝ) - T := by
    have hfl := Nat.floor_le (show 0 ≤ ((n : ℝ) - T) / 2 by linarith)
    linarith
  have hw_top_gt : (n : ℝ) - T - 2 < 2 * (w_top : ℝ) := by
    have hfl := Nat.lt_floor_add_one (((n : ℝ) - T) / 2)
    linarith
  have hm_lt_wtop : m < w_top := by
    have hsq_le : Real.sqrt n ≤ (n : ℝ) / 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hn16 : (16 : ℝ) ≤ n := Nat.cast_le.2 hn
      nlinarith
    have h1 : (m : ℝ) ≤ (n : ℝ) / 16 := by linarith
    have h2 : (m : ℝ) < (w_top : ℝ) := by
      have hn16 : (16 : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    exact_mod_cast h2
  have hw_top_lt_n : w_top < n := by
    have h1 : (w_top : ℝ) < n := by linarith
    exact_mod_cast h1
  -- Every weight `w ∈ Ioc (w_top - m) w_top` has `1 ≤ w < n`, `T ≤ n - 2 w ≤ T + √n`
  set W : Finset ℕ := Ioc (w_top - m) w_top
  have hW_card : W.card = m := by
    rw [Nat.card_Ioc]; omega
  -- Express event probability as sum over weights and lower-bound by sum over `W`
  have hprob_ge :
      ∑ w ∈ W, (n.choose w : ℝ) / (2 : ℝ) ^ n ≤
        ((uniformOfFintype (BitString n)).toOuterMeasure {x : BitString n | T ≤
          signSum x}).toReal := by
    rw [toOuterMeasure_apply_toReal]
    have hsub : (univ.filter fun x : BitString n => weight x ∈ W) ⊆
        univ.filter fun x : BitString n => T ≤ signSum x := by
      intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_⟩
      have hw : weight x ≤ w_top := (mem_Ioc.1 hx.2).2
      rw [signSum_fin x]
      have hw' : (weight x : ℝ) ≤ w_top := Nat.cast_le.2 hw
      linarith
    calc ∑ w ∈ W, (n.choose w : ℝ) / (2 : ℝ) ^ n
        = ∑ w ∈ W, ∑ _x ∈ weightLayer n w, ((uniformOfFintype (BitString n)) _x).toReal := by
          refine sum_congr rfl fun w _ => ?_
          simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv,
            ENNReal.toReal_pow, ENNReal.toReal_ofNat, sum_const, card_weightLayer, nsmul_eq_mul,
            div_eq_mul_inv]
      _ = ∑ x ∈ univ.filter (fun x : BitString n => weight x ∈ W),
            ((uniformOfFintype (BitString n)) x).toReal := by
          rw [← sum_fiberwise_of_maps_to (g := weight) (t := W) (fun x hx => (mem_filter.1 hx).2)]
          refine sum_congr rfl fun w hw => ?_
          have hfilt : (univ.filter fun x : BitString n => weight x ∈ W).filter
              (fun x => weight x = w) = weightLayer n w := by
            ext x
            simp only [mem_filter, mem_univ, true_and, mem_weightLayer]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩
          rw [hfilt]
      _ ≤ ∑ x ∈ univ.filter (fun x : BitString n => T ≤ signSum x),
            ((uniformOfFintype (BitString n)) x).toReal :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg
      _ = ∑ x : BitString n, if x ∈ {x : BitString n | T ≤ signSum x} then
            ((uniformOfFintype (BitString n)) x).toReal else 0 := by
          rw [sum_filter]; rfl
  -- Lower bound each term `w ∈ W` by `(2 / (3 √n)) * 2^(-(2 T^2 / n + 2))`
  have hterm_lb : ∀ w ∈ W,
      (2 / (3 * Real.sqrt n)) * (2 : ℝ) ^ (-(2 * T ^ 2 / n) - 2) ≤
        (n.choose w : ℝ) / (2 : ℝ) ^ n := by
    intro w hw
    have hw_gt : w_top - m < w := (mem_Ioc.1 hw).1
    have hw_le : w ≤ w_top := (mem_Ioc.1 hw).2
    have hw1 : 1 ≤ w := by omega
    have hwn : w < n := by omega
    have hst := choose_ge_two_div_three_sqrt hw1 hwn
    have hdiv : (2 / (3 * Real.sqrt n)) *
        (2 : ℝ) ^ ((n : ℝ) * (Real.qaryEntropyReal 2 ((w : ℝ) / n) - 1)) ≤
        (n.choose w : ℝ) / (2 : ℝ) ^ n := by
      rw [le_div_iff₀ (by positivity), mul_assoc, ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_add two_pos]
      have hexp : (n : ℝ) * (Real.qaryEntropyReal 2 ((w : ℝ) / n) - 1) + n =
          (n : ℝ) * Real.qaryEntropyReal 2 ((w : ℝ) / n) := by ring
      rw [hexp]
      exact hst
    refine le_trans ?_ hdiv
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      (by positivity)
    set γ : ℝ := (w : ℝ) / n - 1 / 2
    have hγ0 : -(1 / 2) ≤ γ := by
      have : (0 : ℝ) ≤ (w : ℝ) / n := by positivity
      dsimp only [γ]; linarith
    have hγ1 : γ ≤ 1 / 2 := by
      have : (w : ℝ) / n ≤ 1 := (div_le_one hn_pos).2 (Nat.cast_le.2 hwn.le)
      dsimp only [γ]; linarith
    have hH := one_sub_four_sq_le_binEntropy2 hγ0 hγ1
    rw [show 1 / 2 + γ = (w : ℝ) / n by simp [γ]] at hH
    have h4γ : 4 * γ ^ 2 = ((n : ℝ) - 2 * w) ^ 2 / (n : ℝ) ^ 2 := by
      simp only [γ]; field_simp [hn_pos.ne']; ring
    rw [h4γ] at hH
    -- Bound `0 ≤ n - 2 w ≤ T + √n`
    have hdiff_nn : 0 ≤ (n : ℝ) - 2 * w := by
      have : (w : ℝ) ≤ w_top := Nat.cast_le.2 hw_le
      linarith
    have hdiff_le : (n : ℝ) - 2 * w ≤ T + Real.sqrt n := by
      have h1 : (w_top : ℝ) - m ≤ w := by
        have hnat : w_top - m ≤ w := hw_gt.le
        have hcast : ((w_top - m : ℕ) : ℝ) ≤ w := Nat.cast_le.2 hnat
        rwa [Nat.cast_sub hm_lt_wtop.le] at hcast
      have hsq4 : (4 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
        exact_mod_cast hn
      linarith
    have hsq_le : ((n : ℝ) - 2 * w) ^ 2 ≤ 2 * T ^ 2 + 2 * n := by
      have h1 : ((n : ℝ) - 2 * w) ^ 2 ≤ (T + Real.sqrt n) ^ 2 :=
        pow_le_pow_left₀ hdiff_nn hdiff_le 2
      have h2 : (T + Real.sqrt n) ^ 2 ≤ 2 * T ^ 2 + 2 * Real.sqrt n ^ 2 := by
        nlinarith [sq_nonneg (T - Real.sqrt n)]
      rw [Real.sq_sqrt (Nat.cast_nonneg n)] at h2
      linarith
    have hneg : -(2 * T ^ 2 / n) - 2 ≤ -(((n : ℝ) - 2 * w) ^ 2 / n) := by
      have h1 : ((n : ℝ) - 2 * w) ^ 2 / n ≤ (2 * T ^ 2 + 2 * n) / n :=
        div_le_div_of_nonneg_right hsq_le hn_pos.le
      have h2 : (2 * T ^ 2 + 2 * n) / n = 2 * T ^ 2 / n + 2 := by field_simp [hn_pos.ne']
      linarith
    have hmul_eq : (n : ℝ) * (((n : ℝ) - 2 * w) ^ 2 / (n : ℝ) ^ 2) =
        ((n : ℝ) - 2 * w) ^ 2 / n := by field_simp [hn_pos.ne']
    nlinarith
  have hsum_lb : (m : ℝ) * ((2 / (3 * Real.sqrt n)) * (2 : ℝ) ^ (-(2 * T ^ 2 / n) - 2)) ≤
      ∑ w ∈ W, (n.choose w : ℝ) / (2 : ℝ) ^ n := by
    calc _ = ∑ _w ∈ W, (2 / (3 * Real.sqrt n)) * (2 : ℝ) ^ (-(2 * T ^ 2 / n) - 2) := by
            rw [sum_const, hW_card, nsmul_eq_mul]
      _ ≤ ∑ w ∈ W, (n.choose w : ℝ) / (2 : ℝ) ^ n := sum_le_sum hterm_lb
  refine le_trans ?_ (hsum_lb.trans hprob_ge)
  rw [show (-(2 * T ^ 2 / n) - 2) = -(2 * T ^ 2 / n) + (-2) by ring,
    Real.rpow_add two_pos,
    show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num]
  have hpref : (1 / 50 : ℝ) ≤ (m : ℝ) * (2 / (3 * Real.sqrt n)) * (1 / 4) := by
    have hs_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
    have h1 : (Real.sqrt n / 8) * (2 / (3 * Real.sqrt n)) * (1 / 4) = 1 / 48 := by
      field_simp [hs_pos.ne']; ring
    have h2 : (Real.sqrt n / 8) * (2 / (3 * Real.sqrt n)) * (1 / 4) ≤
        (m : ℝ) * (2 / (3 * Real.sqrt n)) * (1 / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_ge (by positivity)) (by positivity)
    linarith
  have hpow_nn : 0 ≤ (2 : ℝ) ^ (-(2 * T ^ 2 / n)) := by positivity
  calc (1 / 50 : ℝ) * (2 : ℝ) ^ (-(2 * T ^ 2 / n))
      ≤ (m : ℝ) * (2 / (3 * Real.sqrt n)) * (1 / 4) * (2 : ℝ) ^ (-(2 * T ^ 2 / n)) :=
        mul_le_mul_of_nonneg_right hpref hpow_nn
    _ = (m : ℝ) * ((2 / (3 * Real.sqrt n)) * ((2 : ℝ) ^ (-(2 * T ^ 2 / n)) * (1 / 4))) := by ring

/-- **General threshold advantage of `D_α` over uniform**: for `1 ≤ k`, `4 k ≤ n`, `16 ≤ n`,
`α ∈ [0, 1 / (5 e)]`, and any threshold `T` with `2 √(2 k (n - 2 k)) ≤ T ≤ n / 2`,
`Pr[signSum D_α ≥ T] ≥ Pr[signSum U ≥ T] * (1 + (α * T^2 / (8 k n))^k)`. -/
theorem distAlpha_tail_ge {n k : ℕ} (hk1 : 1 ≤ k) (h4kn : 4 * k ≤ n) {α T : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1))
    (hT : 2 * Real.sqrt ((2 * k : ℝ) * ((n : ℝ) - 2 * k)) ≤ T) :
    ((uniformOfFintype (BitString n)).toOuterMeasure {x : BitString n | T ≤ signSum x}).toReal *
        (1 + (α * T ^ 2 / (8 * (k : ℝ) * n)) ^ k) ≤
      ((distAlpha n k hk1 (by omega) α hα0 hα1).toOuterMeasure
        {x : BitString n | T ≤ signSum x}).toReal := by
  classical
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : T ≤ signSum x
  · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte]
    have habs : T ≤ |signSum x| := hx.trans (le_abs_self _)
    have hpt := distAlpha_ptwise_lb hk1 h4kn hα0 hα1 x (hT.trans habs)
    refine le_trans ?_ hpt
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) ?_ k))
      ENNReal.toReal_nonneg
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hα0) (by positivity)
    exact pow_le_pow_left₀ hT0 hx 2
  · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, zero_mul, le_refl]

/-- **Theorem (`thm:sbpn-vs-uniform`, sharp form at threshold `2 √(2 k n)`)**:
for all `1 ≤ k` and `32 * k ≤ n`, there exists a symmetric, `(2k - 1)`-wise uniform,
`((2 k) / (5 e n))^k`-biased distribution `D` on `BitString n` such that for every `ρ ∈ [0, 1]`,
`Pr[signSum (D · N_ρ) ≥ 2 √(2 k n)] ≥ Pr[signSum U ≥ 2 √(2 k n)] + (ρ / 16384)^(2 k)`. -/
theorem sbpn_vs_uniform {n k : ℕ} (hk1 : 1 ≤ k) (h32kn : 32 * k ≤ n) :
    ∃ D : PMF (BitString n),
      IsSymmetricDist D ∧ IsKWiseIndependent (2 * k - 1) D ∧
      IsSmallBias ((2 * (k : ℝ) / (5 * Real.exp 1 * n)) ^ k) D ∧
      ∀ (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1),
        ((uniformOfFintype (BitString n)).toOuterMeasure
            {x : BitString n | 2 * Real.sqrt (2 * (k : ℝ) * n) ≤ signSum x}).toReal +
          (ρ / 16384) ^ (2 * k) ≤
        ((convolve D (noiseDist (Fin n) ρ (by linarith) hρ1)).toOuterMeasure
            {x : BitString n | 2 * Real.sqrt (2 * (k : ℝ) * n) ≤ signSum x}).toReal := by
  set α₀ : ℝ := 1 / (5 * Real.exp 1)
  have hα₀_pos : 0 < α₀ := by positivity
  let D := distAlpha n k hk1 (by omega) α₀ hα₀_pos.le le_rfl
  refine ⟨D, isSymmetricDist_distAlpha hk1 (by omega) hα₀_pos.le le_rfl,
    (distAlpha_properties hk1 (by omega) hα₀_pos.le le_rfl).1, ?_, ?_⟩
  · have hsb := distAlpha_isSmallBias_pow (n := n) (k := k) hk1 (by omega) hα₀_pos.le le_rfl
    have heq : 2 * (k : ℝ) * α₀ / n = 2 * (k : ℝ) / (5 * Real.exp 1 * n) := by
      simp only [α₀]; field_simp [(Real.exp_pos 1).ne']
    rwa [heq] at hsb
  · intro ρ hρ0 hρ1
    rw [convolve_distAlpha_noiseDist hk1 (by omega) hα₀_pos.le le_rfl hρ0 hρ1]
    set T : ℝ := 2 * Real.sqrt (2 * (k : ℝ) * n)
    have hT_ge : 2 * Real.sqrt ((2 * k : ℝ) * ((n : ℝ) - 2 * k)) ≤ T := by
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
      nlinarith
    have hT_le : T ≤ (n : ℝ) / 2 := by
      have hsq : T ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by
        simp only [T]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h32 : 32 * (k : ℝ) ≤ n := by exact_mod_cast h32kn
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [show (0 : ℝ) ≤ T by positivity, show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity]
    have htail := distAlpha_tail_ge hk1 (by omega)
      (by positivity : 0 ≤ α₀ * ρ ^ 2)
      ((mul_le_of_le_one_right hα₀_pos.le (pow_le_one₀ hρ0 hρ1)).trans le_rfl) hT_ge
    have hT_sq : T ^ 2 = 8 * (k : ℝ) * n := by
      simp only [T]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hratio : α₀ * ρ ^ 2 * T ^ 2 / (8 * (k : ℝ) * n) = α₀ * ρ ^ 2 := by
      rw [hT_sq]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      field_simp [hk_pos.ne', hn_pos.ne']
    rw [hratio, mul_add, mul_one] at htail
    refine le_trans ?_ htail
    refine add_le_add le_rfl ?_
    have hU_lb := prob_uniform_signSum_ge_ge (by omega : 16 ≤ n) (by positivity) hT_le
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hexp_eq : -(2 * T ^ 2 / n) = -((16 * k : ℕ) : ℝ) := by
      rw [hT_sq]; push_cast; field_simp [hn_pos.ne']; ring
    rw [hexp_eq, Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_mul, ← inv_pow] at hU_lb
    have h50 : ((1 / 50 : ℝ)) ^ k ≤ 1 / 50 := by
      calc (1 / 50 : ℝ) ^ k ≤ (1 / 50 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
        _ = 1 / 50 := pow_one _
    have hbase : ρ ^ 2 / 16384 ^ 2 ≤ (1 / 50 : ℝ) * ((2 : ℝ) ^ 16)⁻¹ * (α₀ * ρ ^ 2) := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hcoef : (1 : ℝ) / 16384 ^ 2 ≤ (1 / 50 : ℝ) * ((2 : ℝ) ^ 16)⁻¹ * α₀ := by
        simp only [α₀, one_div]
        rw [inv_le_iff_one_le_mul₀' (by positivity)]
        have hpos : (0 : ℝ) < 50 * 2 ^ 16 * (5 * Real.exp 1) := by positivity
        have hmul : (16384 : ℝ) ^ 2 * ((50 : ℝ)⁻¹ * ((2 : ℝ) ^ 16)⁻¹ * (5 * Real.exp 1)⁻¹) =
            (16384 : ℝ) ^ 2 / (50 * 2 ^ 16 * (5 * Real.exp 1)) := by ring
        rw [hmul, one_le_div hpos]
        nlinarith
      calc ρ ^ 2 / 16384 ^ 2 = (1 / 16384 ^ 2) * ρ ^ 2 := by ring
        _ ≤ ((1 / 50 : ℝ) * ((2 : ℝ) ^ 16)⁻¹ * α₀) * ρ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg ρ)
        _ = (1 / 50 : ℝ) * ((2 : ℝ) ^ 16)⁻¹ * (α₀ * ρ ^ 2) := by ring
    calc (ρ / 16384) ^ (2 * k)
        = (ρ ^ 2 / 16384 ^ 2) ^ k := by rw [pow_mul, div_pow]
      _ ≤ ((1 / 50 : ℝ) * ((2 : ℝ) ^ 16)⁻¹ * (α₀ * ρ ^ 2)) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
      _ = (1 / 50 : ℝ) ^ k * (((2 : ℝ) ^ 16)⁻¹) ^ k * (α₀ * ρ ^ 2) ^ k := by
          rw [mul_pow, mul_pow]
      _ ≤ (1 / 50 : ℝ) * (((2 : ℝ) ^ 16)⁻¹) ^ k * (α₀ * ρ ^ 2) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h50 (by positivity))
            (by positivity)
      _ ≤ ((uniformOfFintype (BitString n)).toOuterMeasure
            {x : BitString n | T ≤ signSum x}).toReal * (α₀ * ρ ^ 2) ^ k :=
          mul_le_mul_of_nonneg_right hU_lb (by positivity)


end Papers.arxiv_2405_13143
