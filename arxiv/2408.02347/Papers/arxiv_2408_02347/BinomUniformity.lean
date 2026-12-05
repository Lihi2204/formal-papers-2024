module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Adar, Eldar Fischer, Amit Levi,
   "Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries",
   arXiv:2408.02347, https://arxiv.org/abs/2408.02347. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02347.Defs
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Uniform

import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Probability.ChiSquare
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Binomial Anti-Concentration, Marginal Bias, and Product-Uniformity Lower Bound

This file formalizes the technical lemmas and cited uniformity lower bound in Section 5 of
`arXiv:2408.02347`:
* Lemma 5.6 (`lemma:binom-bound`): for `n ≥ 70`, the Hamming weight `C₁(y)` of a uniform string
  `y ~ π_n` exceeds `n / 2 + √n / 4` with probability at least `1 / 4`, via the Wallis bound
  `C(n, ⌊n/2⌋) ≤ 2^n √(2 / (π n))`.
* Lemma 5.7 (`lemma:marginal-ratio-to-dtv`): for `n ≥ 70` and `0 < δ < 1 / (4 √n)`, any binary
  product distribution `τ` with `|Pr_τ[x_i = 1] - 1/2| ≥ δ` on every coordinate has
  `d_TV(τ, π_n) ≥ (1 / 16) δ √n`.
* Lemma 5.1 (`lemma:bayesnets-sqrt-lbnd-uniformity`): unconditional proof (via Ingster's `χ²`
  second-moment method) that distinguishing `π_n` from the uniform mixture over
  `∏_i Ber(1/2 + b_i ε / √n)` (`b ∈ {±1}^n`) requires `Ω(√n / ε²)` unconditional samples, while
  every draw is `Ω(ε)`-far from `π_n`.

## Main definitions

* `Papers.arxiv_2408_02347.unifBits`: uniform distribution `π_n` over `{0, 1}^n`.
* `Papers.arxiv_2408_02347.countOnes`: Hamming weight `C₁(y)` of `y : Fin n → Bool`.
* `Papers.arxiv_2408_02347.biasedProductDist`: biased product distribution
  `∏_i Ber(1/2 + sign(b_i) ε / √n)` used in Lemma 5.1.

## Main results

* `Papers.arxiv_2408_02347.binom_bound`: Lemma 5.6 (`lemma:binom-bound`).
* `Papers.arxiv_2408_02347.marginal_ratio_to_dtv`: Lemma 5.7 (`lemma:marginal-ratio-to-dtv`).
* `Papers.arxiv_2408_02347.sampleProg_to_iid_kernel`: reduction of any `k`-sample randomized
  program over `sampleSpec` to a Markov kernel applied to `k` i.i.d. draws.
* `Papers.arxiv_2408_02347.bayesnets_sqrt_lbnd_uniformity`: Lemma 5.1
  (`lemma:bayesnets-sqrt-lbnd-uniformity`).
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib

/-! ### Uniform distribution `π_n` and Hamming weight `C₁(y)` -/

/-- The uniform distribution `π_n` over `{0, 1}^n` (`main.tex:613, 686`). -/
noncomputable def unifBits (n : ℕ) : PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)

/-- Pointwise mass of `unifBits n`. -/
theorem unifBits_apply (n : ℕ) (y : Fin n → Bool) :
    unifBits n y = ((2 : ENNReal) ^ n)⁻¹ := by
  simp [unifBits, Cslib.Probability.PMF.uniformOfFintype_apply]

/-- Real-valued pointwise mass of `unifBits n`. -/
theorem unifBits_toReal (n : ℕ) (y : Fin n → Bool) :
    (unifBits n y).toReal = (2 : ℝ)⁻¹ ^ n := by
  rw [unifBits_apply, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, inv_pow]

/-- Every bit string lies in the support of `unifBits n`. -/
theorem mem_support_unifBits (n : ℕ) (y : Fin n → Bool) :
    y ∈ (unifBits n).support := by
  rw [PMF.mem_support_iff, unifBits_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- `unifBits n` equals the product of `n` fair Bernoulli distributions. -/
theorem unifBits_eq_productDist (n : ℕ) :
    unifBits n = productDist (fun _ : Fin n =>
      bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩) := by
  ext y
  rw [unifBits_apply, productDist_eq_pi, Cslib.Probability.PMF.pi_apply]
  have hbit : ∀ b : Bool,
      bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩ b = (2 : ENNReal)⁻¹ := by
    intro b
    cases b
    · rw [bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, ite_eq_right Bool.false_ne_true,
        show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    · rw [bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, ite_eq_left rfl]
      change ENNReal.ofReal (1 / 2) = (2 : ENNReal)⁻¹
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  simp_rw [hbit, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]

/-- `unifBits n` belongs to `ProductProperty n (fun _ => Bool)`. -/
theorem unifBits_mem_productProperty (n : ℕ) :
    unifBits n ∈ ProductProperty n (fun _ => Bool) :=
  mem_productProperty_iff.mpr
    ⟨fun _ => bernoulliPMF (1 / 2) ⟨by norm_num, by norm_num⟩, unifBits_eq_productDist n⟩

/-- Hamming weight `C₁(y)` of a binary string `y ∈ {0, 1}^n` (`main.tex:691`). -/
def countOnes {n : ℕ} (y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => y i = true).card

private theorem countOnes_le {n : ℕ} (y : Fin n → Bool) : countOnes y ≤ n := by
  unfold countOnes
  calc (Finset.univ.filter fun i : Fin n => y i = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

private theorem countOnes_not {n : ℕ} (y : Fin n → Bool) :
    countOnes (fun i => !(y i)) = n - countOnes y := by
  unfold countOnes
  have hpart : (Finset.univ.filter fun i : Fin n => y i = true).card +
      (Finset.univ.filter fun i : Fin n => ¬(y i = true)).card = n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq, Finset.card_univ, Fintype.card_fin]
  have hfilt : (Finset.univ.filter fun i : Fin n => (!y i) = true) =
      (Finset.univ.filter fun i : Fin n => ¬(y i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases y i <;> simp
  dsimp only
  rw [hfilt]
  omega

private theorem card_filter_countOnes (n k : ℕ) :
    (Finset.univ.filter fun y : Fin n → Bool => countOnes y = k).card = n.choose k := by
  let S : Finset (Finset (Fin n)) := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have hcard : S.card = n.choose k := by
    simp [S, Finset.card_powersetCard]
  rw [← hcard]
  refine Finset.card_bij (fun y _ => Finset.univ.filter fun i : Fin n => y i = true) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [S, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hy⟩
  · intro y₁ _ y₂ _ heq
    funext i
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => y₁ j = true) ↔
        i ∈ Finset.univ.filter (fun j : Fin n => y₂ j = true) := by rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases h1 : y₁ i <;> cases h2 : y₂ i <;> simp_all
  · intro A hA
    simp only [S, Finset.mem_powersetCard] at hA
    refine ⟨fun i => decide (i ∈ A), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold countOnes
      have hset : (Finset.univ.filter fun i : Fin n => decide (i ∈ A) = true) = A := by
        ext i; simp
      rw [hset, hA.2]
    · ext i; simp

/-! ### Central binomial Wallis bound and Lemma 5.6 (`lemma:binom-bound`) -/

private theorem wallis_central_binom_sq (m : ℕ) :
    ((2 * m).choose m : ℝ) ^ 2 * (Real.pi / 2) * (2 * (m : ℝ) + 1) ^ 2 ≤
      (2 : ℝ) ^ (4 * m) * (2 * (m : ℝ) + 2) := by
  have hW := Real.Wallis.le_W m
  rw [Real.Wallis.W_eq_factorial_ratio m] at hW
  have hch_nat : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    simpa [show 2 * m - m = m by omega] using h
  have hchR : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 = ((2 * m).factorial : ℝ) := by
    have h : (((2 * m).choose m * m.factorial * m.factorial : ℕ) : ℝ) =
        ((2 * m).factorial : ℝ) := congrArg Nat.cast hch_nat
    push_cast at h
    linarith
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h2m_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * m)
  have hch_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m ≤ 2 * m by omega)
  have hW_eq : (2 : ℝ) ^ (4 * m) * (m.factorial : ℝ) ^ 4 /
      (((2 * m).factorial : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) =
      (2 : ℝ) ^ (4 * m) / (((2 * m).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := by
    rw [← hchR]
    field_simp
  rw [hW_eq] at hW
  have hden1 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have hden2 : (0 : ℝ) < ((2 * m).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) := by positivity
  have hmul : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * (Real.pi / 2)) *
      (((2 * m).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) ≤ (2 : ℝ) ^ (4 * m) :=
    (le_div_iff₀ hden2).mp hW
  have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hden1)
  have hlhs : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * (Real.pi / 2)) *
      (((2 * m).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) * (2 * (m : ℝ) + 2) =
      ((2 * m).choose m : ℝ) ^ 2 * (Real.pi / 2) * (2 * (m : ℝ) + 1) ^ 2 := by
    field_simp
  linarith

private theorem central_binom_le_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n * Real.sqrt (2 / (Real.pi * (n : ℝ))) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ n * Real.sqrt (2 / (Real.pi * (n : ℝ))) := by positivity
  have hsq : (n.choose (n / 2) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * n) * (2 / (Real.pi * (n : ℝ))) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      rw [show m + m = 2 * m by omega, show (2 * m) / 2 = m by omega]
      have hw := wallis_central_binom_sq m
      have hquad : (2 * (m : ℝ)) * (2 * (m : ℝ) + 2) ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith
      have h1 : ((2 * m).choose m : ℝ) ^ 2 * (Real.pi / 2) * ((2 * (m : ℝ)) * (2 * (m : ℝ) + 2)) ≤
          (2 : ℝ) ^ (4 * m) * (2 * (m : ℝ) + 2) := by
        calc _ ≤ ((2 * m).choose m : ℝ) ^ 2 * (Real.pi / 2) * (2 * (m : ℝ) + 1) ^ 2 := by
              exact mul_le_mul_of_nonneg_left hquad (by positivity)
          _ ≤ _ := hw
      have hden : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
      have h2 : ((2 * m).choose m : ℝ) ^ 2 * (Real.pi * (2 * (m : ℝ))) ≤
          (2 : ℝ) ^ (4 * m) * 2 := by
        nlinarith
      rw [show 2 * (2 * m) = 4 * m by omega]
      push_cast
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    · have hhalf : (2 * m + 1) / 2 = m := by omega
      rw [hhalf]
      have hrel_nat : (2 * m + 1).choose m * (m + 1) = (2 * m + 1) * (2 * m).choose m := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [show 2 * m + 1 - m = m + 1 by omega, Nat.factorial_succ (2 * m),
          Nat.factorial_succ m] at h1
        rw [show 2 * m - m = m by omega] at h2
        have hpos : 0 < m.factorial * m.factorial := by positivity
        nlinarith
      have hrelR : ((2 * m + 1).choose m : ℝ) * ((m : ℝ) + 1) =
          (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) hrel_nat
        push_cast at h
        linarith
      have hw := wallis_central_binom_sq m
      have hsq_eq : ((2 * m + 1).choose m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 =
          ((2 * m).choose m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ^ 2 := by
        calc _ = (((2 * m + 1).choose m : ℝ) * ((m : ℝ) + 1)) ^ 2 := by ring
          _ = ((2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) ^ 2 := by rw [hrelR]
          _ = _ := by ring
      have h1 : ((2 * m + 1).choose m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 * (Real.pi / 2) ≤
          (2 : ℝ) ^ (4 * m) * (2 * ((m : ℝ) + 1)) := by
        calc _ = ((2 * m).choose m : ℝ) ^ 2 * (Real.pi / 2) * (2 * (m : ℝ) + 1) ^ 2 := by
              rw [hsq_eq]; ring
          _ ≤ (2 : ℝ) ^ (4 * m) * (2 * (m : ℝ) + 2) := hw
          _ = (2 : ℝ) ^ (4 * m) * (2 * ((m : ℝ) + 1)) := by ring
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h2 : ((2 * m + 1).choose m : ℝ) ^ 2 * (Real.pi * (2 * (m : ℝ) + 2)) ≤
          (2 : ℝ) ^ (4 * m + 2) * 2 := by
        have hpow : (2 : ℝ) ^ (4 * m + 2) = 4 * (2 : ℝ) ^ (4 * m) := by ring
        rw [hpow]
        nlinarith
      have h3 : ((2 * m + 1).choose m : ℝ) ^ 2 * (Real.pi * (2 * (m : ℝ) + 1)) ≤
          (2 : ℝ) ^ (4 * m + 2) * 2 := by
        have hle : Real.pi * (2 * (m : ℝ) + 1) ≤ Real.pi * (2 * (m : ℝ) + 2) := by
          nlinarith
        nlinarith [sq_nonneg ((2 * m + 1).choose m : ℝ)]
      rw [show 2 * (2 * m + 1) = 4 * m + 2 by omega]
      push_cast
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
  have hrhs_sq : ((2 : ℝ) ^ n * Real.sqrt (2 / (Real.pi * (n : ℝ)))) ^ 2 =
      (2 : ℝ) ^ (2 * n) * (2 / (Real.pi * (n : ℝ))) := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg ((n.choose (n / 2) : ℝ) - (2 : ℝ) ^ n * Real.sqrt (2 / (Real.pi * (n : ℝ)))),
    Real.sqrt_nonneg (2 / (Real.pi * (n : ℝ)))]

/-- **Lemma 5.6** (`lemma:binom-bound`, `main.tex:690-713`):
for `n ≥ 70`, the Hamming weight `C₁(y)` of `y ~ π_n` satisfies
`Pr[C₁(y) > n / 2 + √n / 4] ≥ 1 / 4`. -/
theorem binom_bound {n : ℕ} (hn : 70 ≤ n) :
    (1 / 4 : ℝ) ≤
      ((unifBits n).toOuterMeasure
        {y : Fin n → Bool | (n : ℝ) / 2 + Real.sqrt n / 4 < (countOnes y : ℝ)}).toReal := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let Ehi : Set (Fin n → Bool) := {y | (n : ℝ) / 2 + Real.sqrt n / 4 < (countOnes y : ℝ)}
  let Elo : Set (Fin n → Bool) := {y | (countOnes y : ℝ) < (n : ℝ) / 2 - Real.sqrt n / 4}
  let Emid : Set (Fin n → Bool) := {y | |(countOnes y : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt n / 4}
  -- First bound Pr[Emid] ≤ 1/2
  let K : Finset ℕ := (Finset.range (n + 1)).filter
    fun k : ℕ => |(k : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt n / 4
  have hK_card : (K.card : ℝ) ≤ Real.sqrt n / 2 + 1 := by
    by_cases hne : K.Nonempty
    · let lo := K.min' hne
      let hi := K.max' hne
      have hlo_mem : lo ∈ K := Finset.min'_mem K hne
      have hhi_mem : hi ∈ K := Finset.max'_mem K hne
      have hsub : K ⊆ Finset.Icc lo hi := fun k hk =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le K k hk, Finset.le_max' K k hk⟩
      have hcard_le : K.card ≤ hi - lo + 1 := by
        calc K.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
          _ = hi + 1 - lo := Nat.card_Icc lo hi
          _ = hi - lo + 1 := by
            have hle : lo ≤ hi := Finset.min'_le K hi hhi_mem
            omega
      have hlo_abs : |(lo : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt n / 4 :=
        (Finset.mem_filter.mp hlo_mem).2
      have hhi_abs : |(hi : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt n / 4 :=
        (Finset.mem_filter.mp hhi_mem).2
      have hlo_le_hi : lo ≤ hi := Finset.min'_le K hi hhi_mem
      have hcast : ((hi - lo + 1 : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hlo_le_hi, Nat.cast_one]
      have hK_leR : (K.card : ℝ) ≤ ((hi - lo + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      rw [abs_le] at hlo_abs hhi_abs
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hmid_eq : ((unifBits n).toOuterMeasure Emid).toReal =
      ∑ k ∈ K, (n.choose k : ℝ) * (2 : ℝ)⁻¹ ^ n := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hfilt : (∑ y : Fin n → Bool, if y ∈ Emid then (unifBits n y).toReal else 0) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => countOnes y ∈ K), (2 : ℝ)⁻¹ ^ n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hiff : y ∈ Emid ↔ countOnes y ∈ K := by
        simp only [Emid, K, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => ⟨Nat.lt_succ_of_le (countOnes_le y), h⟩, fun h => h.2⟩
      by_cases hy : y ∈ Emid
      · rw [ite_eq_left hy, ite_eq_left (hiff.mp hy), unifBits_toReal]
      · rw [ite_eq_right hy, ite_eq_right (fun hc => hy (hiff.mpr hc))]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hfiber : (Finset.univ.filter (fun y : Fin n → Bool => countOnes y ∈ K)).card =
        ∑ k ∈ K, (Finset.univ.filter (fun y : Fin n → Bool => countOnes y = k)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext y
        simp
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        exact hne (hy₁.symm.trans hy₂)
    rw [hfiber, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [card_filter_countOnes]
  have hmid_le : ((unifBits n).toOuterMeasure Emid).toReal ≤ 1 / 2 := by
    rw [hmid_eq]
    have h1 : (∑ k ∈ K, (n.choose k : ℝ) * (2 : ℝ)⁻¹ ^ n) ≤
        (K.card : ℝ) * ((n.choose (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
      calc ∑ k ∈ K, (n.choose k : ℝ) * (2 : ℝ)⁻¹ ^ n
          ≤ ∑ _k ∈ K, (n.choose (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ n := by
            refine Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast Nat.choose_le_middle k n) (by positivity)
        _ = (K.card : ℝ) * ((n.choose (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcb : (n.choose (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ Real.sqrt (2 / (Real.pi * (n : ℝ))) := by
      have h2 := mul_le_mul_of_nonneg_right (central_binom_le_sqrt hn1)
        (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity)
      have hcancel : (2 : ℝ) ^ n * Real.sqrt (2 / (Real.pi * (n : ℝ))) * (2 : ℝ)⁻¹ ^ n =
          Real.sqrt (2 / (Real.pi * (n : ℝ))) := by
        rw [mul_comm ((2 : ℝ) ^ n), mul_assoc, ← mul_pow]
        simp
      linarith
    have h2 : (K.card : ℝ) * ((n.choose (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ n) ≤
        (Real.sqrt n / 2 + 1) * Real.sqrt (2 / (Real.pi * (n : ℝ))) :=
      mul_le_mul hK_card hcb (by positivity) (by positivity)
    have h3 : (Real.sqrt n / 2 + 1) * Real.sqrt (2 / (Real.pi * (n : ℝ))) ≤ 1 / 2 := by
      have hs_ge : (8.36 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have hn70 : (70 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hs_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      have hsq_le : ((Real.sqrt n / 2 + 1) * Real.sqrt (2 / (Real.pi * (n : ℝ)))) ^ 2 ≤
          (1 / 2 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (Real.sqrt n - 8.36)]
      nlinarith [sq_nonneg ((Real.sqrt n / 2 + 1) * Real.sqrt (2 / (Real.pi * (n : ℝ))) - 1 / 2),
        Real.sqrt_nonneg (2 / (Real.pi * (n : ℝ))), Real.sqrt_nonneg (n : ℝ)]
    linarith
  -- Symmetry: Pr[Ehi] = Pr[Elo] and Pr[Ehi] + Pr[Elo] + Pr[Emid] = 1
  have hsym : ((unifBits n).toOuterMeasure Ehi).toReal =
      ((unifBits n).toOuterMeasure Elo).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    let notEquiv : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun y i => !(y i)
        invFun := fun y i => !(y i)
        left_inv := fun y => funext fun i => Bool.not_not (y i)
        right_inv := fun y => funext fun i => Bool.not_not (y i) }
    refine Fintype.sum_equiv notEquiv _ _ fun y => ?_
    have hnot : countOnes (fun i => !(y i)) = n - countOnes y := countOnes_not y
    have hle := countOnes_le y
    have hcast : ((countOnes (fun i => !(y i)) : ℕ) : ℝ) = (n : ℝ) - (countOnes y : ℝ) := by
      rw [hnot, Nat.cast_sub hle]
    have hiff : y ∈ Ehi ↔ (fun i => !(y i)) ∈ Elo := by
      simp only [Ehi, Elo, Set.mem_ofPred_eq, hcast]
      constructor <;> intro h <;> linarith
    change (if y ∈ Ehi then (unifBits n y).toReal else 0) =
      (if (fun i => !(y i)) ∈ Elo then (unifBits n (fun i => !(y i))).toReal else 0)
    rw [unifBits_toReal, unifBits_toReal]
    by_cases hy : y ∈ Ehi
    · rw [ite_eq_left hy, ite_eq_left (hiff.mp hy)]
    · rw [ite_eq_right hy, ite_eq_right (fun hc => hy (hiff.mpr hc))]
  have hsum1 : ((unifBits n).toOuterMeasure Ehi).toReal +
      ((unifBits n).toOuterMeasure Elo).toReal +
      ((unifBits n).toOuterMeasure Emid).toReal = 1 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have htot := Cslib.Probability.PMF.sum_toReal (unifBits n)
    rw [← htot]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : y ∈ Ehi
    · have h2 : y ∉ Elo := by
        simp only [Ehi, Elo, Set.mem_ofPred_eq] at h1 ⊢
        have := Real.sqrt_nonneg (n : ℝ); linarith
      have h3 : y ∉ Emid := by
        simp only [Ehi, Emid, Set.mem_ofPred_eq, abs_le] at h1 ⊢
        intro hc; linarith
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
    · by_cases h2 : y ∈ Elo
      · have h3 : y ∉ Emid := by
          simp only [Elo, Emid, Set.mem_ofPred_eq, abs_le] at h2 ⊢
          intro hc; linarith
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, zero_add, add_zero]
      · have h3 : y ∈ Emid := by
          simp only [Ehi, Elo, Emid, Set.mem_ofPred_eq, abs_le] at h1 h2 ⊢
          exact ⟨by linarith, by linarith⟩
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, zero_add, zero_add]
  linarith

/-! ### Product stochastic dominance and Lemma 5.7 (`lemma:marginal-ratio-to-dtv`) -/

private theorem productDist_bool_mono_sum : ∀ {n : ℕ}
    (p q : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (_hpq : ∀ i, p i ≤ q i)
    (f : (Fin n → Bool) → ℝ)
    (_hf : ∀ x y : Fin n → Bool, (∀ i, x i ≤ y i) → f x ≤ f y),
    (∑ x : Fin n → Bool, (productDist (fun i => bernoulliPMF (p i) (hp i)) x).toReal * f x) ≤
      ∑ x : Fin n → Bool, (productDist (fun i => bernoulliPMF (q i) (hq i)) x).toReal * f x
  | 0, p, q, hp, hq, _, f, _ => by
    refine Finset.sum_le_sum fun x _ => ?_
    simp [productDist_eq_pi, Cslib.Probability.PMF.pi_apply]
  | n + 1, p, q, hp, hq, hpq, f, hf => by
    let splitEquiv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun x => (x 0, Fin.tail x)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => Fin.cons_self_tail x
        right_inv := fun ⟨b, t⟩ => Prod.ext (by simp) (by simp) }
    have hsplit : ∀ (r : Fin (n + 1) → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1),
        (∑ x : Fin (n + 1) → Bool,
          (productDist (fun i => bernoulliPMF (r i) (hr i)) x).toReal * f x) =
          (1 - r 0) * (∑ t : Fin n → Bool,
            (productDist (fun j => bernoulliPMF (r j.succ) (hr j.succ)) t).toReal *
              f (Fin.cons false t)) +
          r 0 * (∑ t : Fin n → Bool,
            (productDist (fun j => bernoulliPMF (r j.succ) (hr j.succ)) t).toReal *
              f (Fin.cons true t)) := by
      intro r hr
      rw [Fintype.sum_equiv splitEquiv _
        (fun bt => (productDist (fun i => bernoulliPMF (r i) (hr i)) (Fin.cons bt.1 bt.2)).toReal *
          f (Fin.cons bt.1 bt.2))
        (fun x => by simp [splitEquiv]), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      have hterm : ∀ (b : Bool) (t : Fin n → Bool),
          (productDist (fun i => bernoulliPMF (r i) (hr i)) (Fin.cons b t)).toReal =
            (bernoulliPMF (r 0) (hr 0) b).toReal *
              (productDist (fun j => bernoulliPMF (r j.succ) (hr j.succ)) t).toReal := by
        intro b t
        simp only [productDist_eq_pi, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ, ENNReal.toReal_mul]
      simp_rw [hterm, mul_assoc, ← Finset.mul_sum, bernoulliPMF_false_toReal,
        bernoulliPMF_true_toReal]
    rw [hsplit p hp, hsplit q hq]
    have hmono_b : ∀ b : Bool,
        (∑ t : Fin n → Bool,
          (productDist (fun j => bernoulliPMF (p j.succ) (hp j.succ)) t).toReal *
            f (Fin.cons b t)) ≤
        ∑ t : Fin n → Bool,
          (productDist (fun j => bernoulliPMF (q j.succ) (hq j.succ)) t).toReal *
            f (Fin.cons b t) := fun b =>
      productDist_bool_mono_sum (fun j => p j.succ) (fun j => q j.succ)
        (fun j => hp j.succ) (fun j => hq j.succ) (fun j => hpq j.succ)
        (fun t => f (Fin.cons b t)) (fun x y hxy => hf _ _ fun i => by
          refine Fin.cases (by simp) (fun j => by simpa using hxy j) i)
    have hft_ge :
        (∑ t : Fin n → Bool,
          (productDist (fun j => bernoulliPMF (q j.succ) (hq j.succ)) t).toReal *
            f (Fin.cons false t)) ≤
        ∑ t : Fin n → Bool,
          (productDist (fun j => bernoulliPMF (q j.succ) (hq j.succ)) t).toReal *
            f (Fin.cons true t) := by
      refine Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hf _ _ fun i =>
          Fin.cases (by simp) (fun j => by simp) i) ENNReal.toReal_nonneg
    rcases hp 0 with ⟨hp0_lo, hp0_hi⟩
    rcases hq 0 with ⟨hq0_lo, hq0_hi⟩
    have hpq0 := hpq 0
    nlinarith [hmono_b false, hmono_b true, hft_ge]

private theorem one_add_mul_le_rpow_of_ge_one {a b : ℝ} (ha : -1 ≤ a) (hb : 1 ≤ b) :
    1 + b * a ≤ (1 + a) ^ b := by
  have h := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hb (by linarith : 0 ≤ 1 + a) zero_le_one
  simpa using h

/-- **Lemma 5.7** (`lemma:marginal-ratio-to-dtv`, `main.tex:715-740`):
for `n ≥ 70`, `0 < δ < 1 / (4 √n)`, and any product distribution `τ` over `{0, 1}^n` whose
single-coordinate marginals all satisfy `|Pr_τ[x_i = 1] - 1/2| ≥ δ`, we have
`d_TV(τ, π_n) ≥ (1 / 16) δ √n`. -/
theorem marginal_ratio_to_dtv {n : ℕ} (hn : 70 ≤ n) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / (4 * Real.sqrt n)) {τ : PMF (Fin n → Bool)}
    (hτ : τ ∈ ProductProperty n (fun _ => Bool))
    (hbias : ∀ i : Fin n, δ ≤ |((coordMarginal τ i) true).toReal - 1 / 2|) :
    (1 / 16 : ℝ) * δ * Real.sqrt n ≤ tvDist τ (unifBits n) := by
  classical
  obtain ⟨μs, rfl⟩ := mem_productProperty_iff.mp hτ
  have hn1 : 1 ≤ n := by omega
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hδ_sqrt : δ * Real.sqrt n < 1 / 4 := by
    have h := (lt_div_iff₀ (show (0 : ℝ) < 4 * Real.sqrt n by positivity)).mp hδ_lt
    linarith
  have hδ_lt1 : δ < 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; norm_num; exact_mod_cast hn1
    nlinarith
  -- Flip coordinates with Pr[x_i = 1] < 1/2 so all marginals are ≥ 1/2 + δ ≥ (1 + δ)/2
  let flip : Fin n → Bool := fun i => decide (((μs i) true).toReal < 1 / 2)
  let flipMap : (Fin n → Bool) → (Fin n → Bool) := fun x i => Bool.xor (flip i) (x i)
  have hflip_inj : Function.Injective flipMap := by
    intro x y h
    funext i
    have hi := congrFun h i
    dsimp only [flipMap] at hi
    cases flip i <;> cases hx : x i <;> cases hy : y i <;> simp_all
  have hunif_flip : (unifBits n).map flipMap = unifBits n := by
    ext y
    rw [PMF.map_apply, tsum_eq_single (flipMap y)]
    · have hinv : flipMap (flipMap y) = y := by
        funext i; dsimp only [flipMap]; cases flip i <;> cases y i <;> rfl
      rw [hinv, ite_eq_left rfl, unifBits_apply, unifBits_apply]
    · intro x hx
      refine ite_eq_right fun h => hx ?_
      apply hflip_inj
      have hinv : flipMap (flipMap y) = y := by
        funext i; dsimp only [flipMap]; cases flip i <;> cases y i <;> rfl
      rw [hinv, h]
  let p : Fin n → ℝ := fun i =>
    if ((μs i) true).toReal < 1 / 2 then 1 - ((μs i) true).toReal else ((μs i) true).toReal
  have hp_mem : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have h0 : 0 ≤ ((μs i) true).toReal := ENNReal.toReal_nonneg
    have h1 : ((μs i) true).toReal ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one _ true
    dsimp only [p]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hp_ge : ∀ i, (1 + δ) / 2 ≤ p i := by
    intro i
    have hb := hbias i
    rw [coordMarginal_productDist] at hb
    dsimp only [p]
    split_ifs with hlt
    · rw [abs_of_neg (by linarith)] at hb
      linarith
    · rw [abs_of_nonneg (by linarith)] at hb
      linarith
  have hmap_prod : (productDist μs).map flipMap =
      productDist (fun i => bernoulliPMF (p i) (hp_mem i)) := by
    have hcoord : ∀ i : Fin n,
        (μs i).map (fun b => Bool.xor (flip i) b) = bernoulliPMF (p i) (hp_mem i) := by
      intro i
      refine Cslib.Probability.PMF.ext_bool ?_
      rw [bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, ite_eq_left rfl, PMF.map_apply]
      dsimp only [flip, p]
      by_cases hlt : ((μs i) true).toReal < 1 / 2
      · rw [ite_eq_left hlt]
        have hfl : decide (((μs i) true).toReal < 1 / 2) = true := decide_eq_true hlt
        simp only [tsum_fintype, Fintype.sum_bool, hfl]
        have hfalse : ((μs i) false).toReal = 1 - ((μs i) true).toReal :=
          Cslib.Probability.PMF.toReal_false_eq_one_sub (μs i)
        rw [← hfalse, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        simp
      · rw [ite_eq_right hlt]
        have hfl : decide (((μs i) true).toReal < 1 / 2) = false := decide_eq_false hlt
        simp only [tsum_fintype, Fintype.sum_bool, hfl]
        rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        simp
    have hpi : (productDist μs).map flipMap =
        productDist (fun i => (μs i).map (fun b => Bool.xor (flip i) b)) := by
      ext y
      rw [PMF.map_apply, tsum_eq_single (flipMap y)]
      · have hinv : flipMap (flipMap y) = y := by
          funext i; dsimp only [flipMap]; cases flip i <;> cases y i <;> rfl
        rw [hinv, ite_eq_left rfl, productDist_eq_pi, productDist_eq_pi,
          Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [PMF.map_apply, tsum_eq_single (Bool.xor (flip i) (y i))]
        · have hbi : Bool.xor (flip i) (Bool.xor (flip i) (y i)) = y i := by
            cases flip i <;> cases y i <;> rfl
          rw [hbi, ite_eq_left rfl]
        · intro b hb
          refine ite_eq_right fun h => hb ?_
          cases flip i <;> cases y i <;> cases b <;> simp_all
      · intro x hx
        refine ite_eq_right fun h => hx ?_
        apply hflip_inj
        have hinv : flipMap (flipMap y) = y := by
          funext i; dsimp only [flipMap]; cases flip i <;> cases y i <;> rfl
        rw [hinv, h]
    rw [hpi]
    congr 1
    funext i
    exact hcoord i
  have hq_mem : (1 + δ) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let τ' : PMF (Fin n → Bool) := productDist (fun _ : Fin n => bernoulliPMF ((1 + δ) / 2) hq_mem)
  let E : Set (Fin n → Bool) := {y | (n : ℝ) / 2 + Real.sqrt n / 4 < (countOnes y : ℝ)}
  -- Step 1: Pr_{τ_flip}[E] ≥ Pr_{τ'}[E] by stochastic dominance on monotone indicator of E
  have hdom : (τ'.toOuterMeasure E).toReal ≤
      ((productDist (fun i => bernoulliPMF (p i) (hp_mem i))).toOuterMeasure E).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hrew : ∀ (μ : PMF (Fin n → Bool)),
        (∑ x : Fin n → Bool, if x ∈ E then (μ x).toReal else 0) =
          ∑ x : Fin n → Bool, (μ x).toReal * (if x ∈ E then (1 : ℝ) else 0) := by
      intro μ; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hrew, hrew]
    refine productDist_bool_mono_sum (fun _ => (1 + δ) / 2) p (fun _ => hq_mem) hp_mem hp_ge
      (fun x => if x ∈ E then (1 : ℝ) else 0) fun x y hxy => ?_
    have hcnt : countOnes x ≤ countOnes y := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hle := hxy i
      rw [hi] at hle
      cases hy : y i
      · rw [hy] at hle; exact absurd hle (by decide)
      · rfl
    have hcntR : (countOnes x : ℝ) ≤ (countOnes y : ℝ) := by exact_mod_cast hcnt
    by_cases hx : x ∈ E
    · have hy : y ∈ E := by simp only [E, Set.mem_ofPred_eq] at hx ⊢; linarith
      simp [hx, hy]
    · by_cases hy : y ∈ E <;> simp [hx, hy]
  -- Step 2: Pointwise likelihood ratio on E
  have hratio : ∀ y ∈ E,
      (1 + (1 / 4 : ℝ) * δ * Real.sqrt n) * (unifBits n y).toReal ≤ (τ' y).toReal := by
    intro y hy
    simp only [E, Set.mem_ofPred_eq] at hy
    set c1 : ℕ := countOnes y
    set c0 : ℕ := n - c1
    have hc1_le : c1 ≤ n := countOnes_le y
    have hc_sum : c1 + c0 = n := by omega
    have hτ'_val : (τ' y).toReal =
        (2 : ℝ)⁻¹ ^ n * ((1 + δ) ^ c1 * (1 - δ) ^ c0) := by
      simp only [τ', productDist_eq_pi, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      have hfactor : ∀ i : Fin n,
          (bernoulliPMF ((1 + δ) / 2) hq_mem (y i)).toReal =
            (2 : ℝ)⁻¹ * if y i = true then (1 + δ) else (1 - δ) := by
        intro i
        cases hyi : y i
        · rw [bernoulliPMF_false_toReal]; simp; ring
        · rw [bernoulliPMF_true_toReal]; simp; ring
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => y i = true)]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => y i = true),
          if y i = true then (1 + δ) else (1 - δ)) = (1 + δ) ^ c1 := by
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin n => y i = true), (1 + δ) :=
              Finset.prod_congr rfl fun i hi => by
                simp [(Finset.mem_filter.mp hi).2]
          _ = (1 + δ) ^ c1 := by rw [Finset.prod_const]; rfl
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬(y i = true)),
          if y i = true then (1 + δ) else (1 - δ)) = (1 - δ) ^ c0 := by
        have hcard0 : (Finset.univ.filter (fun i : Fin n => ¬(y i = true))).card = c0 := by
          have hpart : (Finset.univ.filter fun i : Fin n => y i = true).card +
              (Finset.univ.filter fun i : Fin n => ¬(y i = true)).card = n := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
              Finset.filter_union_filter_not_eq, Finset.card_univ, Fintype.card_fin]
          change c1 + _ = n at hpart
          omega
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin n => ¬(y i = true)), (1 - δ) :=
              Finset.prod_congr rfl fun i hi => by
                simp [(Finset.mem_filter.mp hi).2]
          _ = (1 - δ) ^ c0 := by rw [Finset.prod_const, hcard0]
      rw [h1, h2]
    rw [hτ'_val, unifBits_toReal, mul_comm (1 + (1 / 4 : ℝ) * δ * Real.sqrt n)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc1_ge_c0 : c0 ≤ c1 := by
      have : (c0 : ℝ) < (c1 : ℝ) := by
        have hcast : (c0 : ℝ) = (n : ℝ) - (c1 : ℝ) := by rw [Nat.cast_sub hc1_le]
        linarith
      exact_mod_cast le_of_lt this
    have hsplit_pow : (1 + δ) ^ c1 * (1 - δ) ^ c0 =
        (1 + δ) ^ (c1 - c0) * (1 - δ ^ 2) ^ c0 := by
      have h1 : (1 + δ) ^ c1 = (1 + δ) ^ (c1 - c0) * (1 + δ) ^ c0 := by
        rw [← pow_add, Nat.sub_add_cancel hc1_ge_c0]
      rw [h1, mul_assoc, ← mul_pow]
      congr 2
      ring
    rw [hsplit_pow]
    have hdiff_ge : Real.sqrt n / 2 ≤ ((c1 - c0 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hc1_ge_c0, show (c0 : ℝ) = (n : ℝ) - (c1 : ℝ) from Nat.cast_sub hc1_le]
      linarith
    have hc0_le : (c0 : ℝ) ≤ (n : ℝ) / 2 := by
      rw [show (c0 : ℝ) = (n : ℝ) - (c1 : ℝ) from Nat.cast_sub hc1_le]
      linarith
    have hpow1 : (1 + δ) ^ (Real.sqrt n / 2) ≤ (1 + δ) ^ (c1 - c0) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hdiff_ge
    have hpow2 : (1 - δ ^ 2) ^ ((n : ℝ) / 2) ≤ (1 - δ ^ 2) ^ c0 := by
      rw [← Real.rpow_natCast (1 - δ ^ 2) c0]
      exact Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 1 - δ ^ 2 by nlinarith)
        (show 1 - δ ^ 2 ≤ 1 by nlinarith) hc0_le
    have hb1 : 1 ≤ Real.sqrt n / 2 := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      have : (2 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith
      linarith
    have hb2 : 1 ≤ (n : ℝ) / 2 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    have hbern1 : 1 + (1 / 2 : ℝ) * δ * Real.sqrt n ≤ (1 + δ) ^ (Real.sqrt n / 2) := by
      have h := one_add_mul_le_rpow_of_ge_one (a := δ) (by linarith) hb1
      linarith
    have hbern2 : 1 - (1 / 2 : ℝ) * δ ^ 2 * (n : ℝ) ≤ (1 - δ ^ 2) ^ ((n : ℝ) / 2) := by
      have h := one_add_mul_le_rpow_of_ge_one (a := -(δ ^ 2)) (by nlinarith) hb2
      have heq : 1 + -(δ ^ 2) = 1 - δ ^ 2 := by ring
      rw [heq] at h
      linarith
    have hsq_t : (δ * Real.sqrt n) ^ 2 = δ ^ 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsq_lt : δ ^ 2 * (n : ℝ) < 1 / 16 := by
      have h0 : 0 ≤ δ * Real.sqrt n := by positivity
      nlinarith
    have hprod_ge : (1 + (1 / 2 : ℝ) * δ * Real.sqrt n) * (1 - (1 / 2 : ℝ) * δ ^ 2 * (n : ℝ)) ≤
        (1 + δ) ^ (c1 - c0) * (1 - δ ^ 2) ^ c0 :=
      mul_le_mul (le_trans hbern1 hpow1) (le_trans hbern2 hpow2) (by linarith) (by positivity)
    have halg : 1 + (1 / 4 : ℝ) * δ * Real.sqrt n ≤
        (1 + (1 / 2 : ℝ) * δ * Real.sqrt n) * (1 - (1 / 2 : ℝ) * δ ^ 2 * (n : ℝ)) := by
      set t := δ * Real.sqrt n
      have ht_pos : 0 < t := by positivity
      have ht_lt : t < 1 / 4 := hδ_sqrt
      have hrewrite :
          (1 + (1 / 2 : ℝ) * δ * Real.sqrt n) * (1 - (1 / 2 : ℝ) * δ ^ 2 * (n : ℝ)) =
            (1 + t / 2) * (1 - t ^ 2 / 2) := by
        have ht2 : t ^ 2 = δ ^ 2 * (n : ℝ) := hsq_t
        rw [ht2]
        dsimp only [t]
        ring
      rw [hrewrite]
      nlinarith [sq_nonneg t]
    linarith
  -- Step 3: Sum over E and combine with Lemma 5.6
  have hE_ge : (1 + (1 / 4 : ℝ) * δ * Real.sqrt n) * ((unifBits n).toOuterMeasure E).toReal ≤
      (τ'.toOuterMeasure E).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y ∈ E
    · rw [ite_eq_left hy, ite_eq_left hy]
      exact hratio y hy
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]
  have hbin : (1 / 4 : ℝ) ≤ ((unifBits n).toOuterMeasure E).toReal := binom_bound hn
  have hdiff : (1 / 16 : ℝ) * δ * Real.sqrt n ≤
      ((productDist (fun i => bernoulliPMF (p i) (hp_mem i))).toOuterMeasure E).toReal -
        ((unifBits n).toOuterMeasure E).toReal := by
    have hcoeff : 0 < (1 / 4 : ℝ) * δ * Real.sqrt n := by positivity
    nlinarith [hdom, hE_ge, hbin, hcoeff]
  have htv_eq : tvDist (productDist μs) (unifBits n) =
      tvDist (productDist (fun i => bernoulliPMF (p i) (hp_mem i))) (unifBits n) := by
    rw [← tvDist_map_of_injective _ _ hflip_inj, hmap_prod, hunif_flip]
  rw [htv_eq]
  have hle_tv := abs_toOuterMeasure_sub_le_tvDist
    (productDist (fun i => bernoulliPMF (p i) (hp_mem i))) (unifBits n) E
  linarith [le_abs_self
    (((productDist (fun i => bernoulliPMF (p i) (hp_mem i))).toOuterMeasure E).toReal -
      ((unifBits n).toOuterMeasure E).toReal)]

/-! ### Query-bounded `sampleSpec` lifter and Lemma 5.1 (`lemma:bayesnets-sqrt-lbnd-uniformity`) -/

/-- Any `k`-sample randomized oracle program over `sampleSpec α` is equivalent, uniformly across
all distributions `μ : PMF α`, to drawing `k` i.i.d. samples from `μ` and applying a fixed Markov
kernel `K : (Fin k → α) → PMF β`. -/
theorem sampleProg_to_iid_kernel {α β : Type} {k : ℕ}
    {prog : ProbOracleComp (sampleSpec α) β} (h : prog.IsQueryBounded k) :
    ∃ K : (Fin k → α) → PMF β, ∀ μ : PMF α,
      evalOracle (sampleOracle μ) prog = (Cslib.Probability.PMF.iid μ k).bind K := by
  induction h with
  | pure a m =>
    refine ⟨fun _ => PMF.pure a, fun μ => ?_⟩
    rw [evalOracle_pure, PMF.bind_const]
  | liftBind q cont m hcont ih =>
    cases q with
    | inl r =>
      dsimp only [Sum.elim_inl, Nat.add_zero]
      choose Ks hKs using ih
      refine ⟨fun v => (ProbComp.unifOracle r).bind (fun x => Ks x v), fun μ => ?_⟩
      have hq_sample : (OracleComp.query (Sum.inl r) :
          ProbOracleComp (sampleSpec α) (Fin (r + 1))) =
          ProbOracleComp.sample (OracleComp.query r) :=
        (OracleComp.substitute_query _ _).symm
      rw [evalOracle_bind, hq_sample, evalOracle_sample]
      have hunif_eval : ProbComp.eval (OracleComp.query r) = ProbComp.unifOracle r :=
        OracleComp.evalWith_query ProbComp.unifOracle r
      rw [hunif_eval]
      simp_rw [fun x => hKs x μ]
      rw [PMF.bind_comm]
    | inr u =>
      cases u
      dsimp only [Sum.elim_inr]
      choose Ks hKs using ih
      refine ⟨fun v => Ks (v 0) (Fin.tail v), fun μ => ?_⟩
      have hq_ext : (OracleComp.query (Sum.inr ()) : ProbOracleComp (sampleSpec α) α) =
          ProbOracleComp.query (spec := sampleSpec α) () := by
        exact (OracleComp.substitute_query _ _).symm
      rw [evalOracle_bind, hq_ext, evalOracle_query, sampleOracle_apply]
      simp_rw [fun a => hKs a μ]
      rw [Cslib.Probability.PMF.iid]
      change (μ.bind fun a => (Cslib.Probability.PMF.iid μ m).bind (Ks a)) =
        (μ.bind fun a => (Cslib.Probability.PMF.iid μ m).map (Fin.cons a)).bind
          fun (v : Fin (m + 1) → α) => Ks (v 0) (Fin.tail v)
      rw [PMF.bind_bind]
      congr 1
      funext a
      rw [PMF.bind_map]
      rfl

/-- Sign `±1` of a Boolean bit (`true ↦ 1`, `false ↦ -1`). -/
def bitSign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
theorem bitSign_true : bitSign true = 1 := by rfl

@[simp]
theorem bitSign_false : bitSign false = -1 := by rfl

private theorem biasedProb_mem (b : Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 2) :
    1 / 2 + bitSign b * δ ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp only [bitSign, ↓reduceIte, Bool.false_eq_true] <;>
    exact ⟨by linarith, by linarith⟩

/-- Biased product distribution `∏_{i=1}^n Ber(1/2 + sign(b_i) * δ)` (`main.tex:617`). -/
noncomputable def biasedProductDist (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 2)
    (b : Fin n → Bool) : PMF (Fin n → Bool) :=
  productDist (fun i => bernoulliPMF (1 / 2 + bitSign (b i) * δ) (biasedProb_mem (b i) hδ0 hδ_le))

/-- Pointwise mass formula for `biasedProductDist`. -/
theorem biasedProductDist_apply (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 2)
    (b x : Fin n → Bool) :
    biasedProductDist n δ hδ0 hδ_le b x =
      ∏ i : Fin n,
        bernoulliPMF (1 / 2 + bitSign (b i) * δ)
          (by cases b i <;> simp only [bitSign, ↓reduceIte, Bool.false_eq_true] <;>
            exact ⟨by linarith, by linarith⟩) (x i) := by
  simp only [biasedProductDist, productDist_eq_pi, Cslib.Probability.PMF.pi_apply]

private theorem ingster_chiSquare_biasedProduct (n k : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ_le : δ ≤ 1 / 2) :
    1 + Cslib.Probability.PMF.chiSquare
      ((unifBits n).bind fun b =>
        Cslib.Probability.PMF.iid (biasedProductDist n δ hδ0 hδ_le b) k)
      (Cslib.Probability.PMF.iid (unifBits n) k) ≤
      Real.exp (8 * (k : ℝ) ^ 2 * δ ^ 4 * (n : ℝ)) := by
  have hsupp : ∀ b ∈ (unifBits n).support,
      (biasedProductDist n δ hδ0 hδ_le b).support ⊆ (unifBits n).support :=
    fun _ _ y _ => mem_support_unifBits n y
  rw [Cslib.Probability.PMF.one_add_chiSquare_bind_iid_eq (unifBits n)
    (biasedProductDist n δ hδ0 hδ_le) (unifBits n) k hsupp]
  -- Evaluate the inner sum ∑ x, D_b(x) D_{b'}(x) / π_n(x) = ∏ i, (1 + 4 s(b_i) s(b'_i) δ²)
  have hinner : ∀ b b' : Fin n → Bool,
      (∑ x : Fin n → Bool,
        (biasedProductDist n δ hδ0 hδ_le b x).toReal *
          (biasedProductDist n δ hδ0 hδ_le b' x).toReal / (unifBits n x).toReal) =
        ∏ i : Fin n, (1 + 4 * bitSign (b i) * bitSign (b' i) * δ ^ 2) := by
    intro b b'
    have hterm : ∀ x : Fin n → Bool,
        (biasedProductDist n δ hδ0 hδ_le b x).toReal *
          (biasedProductDist n δ hδ0 hδ_le b' x).toReal / (unifBits n x).toReal =
          ∏ i : Fin n,
            ((bernoulliPMF (1 / 2 + bitSign (b i) * δ) (biasedProb_mem (b i) hδ0 hδ_le)
                (x i)).toReal *
              (bernoulliPMF (1 / 2 + bitSign (b' i) * δ) (biasedProb_mem (b' i) hδ0 hδ_le)
                (x i)).toReal / (1 / 2 : ℝ)) := by
      intro x
      simp only [biasedProductDist, productDist_eq_pi, Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod, unifBits_toReal]
      have h2inv : (2 : ℝ)⁻¹ ^ n = ∏ _i : Fin n, (1 / 2 : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
      rw [h2inv, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun i bit =>
      (bernoulliPMF (1 / 2 + bitSign (b i) * δ) (biasedProb_mem (b i) hδ0 hδ_le) bit).toReal *
        (bernoulliPMF (1 / 2 + bitSign (b' i) * δ) (biasedProb_mem (b' i) hδ0 hδ_le) bit).toReal /
        (1 / 2 : ℝ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, bernoulliPMF_true_toReal, bernoulliPMF_true_toReal,
      bernoulliPMF_false_toReal, bernoulliPMF_false_toReal]
    ring
  simp_rw [hinner, ← Finset.prod_pow, unifBits_toReal]
  -- Factor the double sum over (b, b') via Fintype.prod_sum on Fin n → Bool × Bool
  let r : ℝ := 4 * δ ^ 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by dsimp only [r]; nlinarith
  have hdouble : (∑ b : Fin n → Bool, ∑ b' : Fin n → Bool,
      (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n *
        ∏ i : Fin n, (1 + 4 * bitSign (b i) * bitSign (b' i) * δ ^ 2) ^ k) =
      (((1 + r) ^ k + (1 - r) ^ k) / 2) ^ n := by
    let pairEquiv : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hpe : (∑ b : Fin n → Bool, ∑ b' : Fin n → Bool,
        (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n *
          ∏ i : Fin n, (1 + 4 * bitSign (b i) * bitSign (b' i) * δ ^ 2) ^ k) =
        ∑ f : Fin n → Bool × Bool,
          (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n *
            ∏ i : Fin n, (1 + 4 * bitSign (f i).1 * bitSign (f i).2 * δ ^ 2) ^ k := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv pairEquiv _ _ fun ⟨_, _⟩ => rfl
    rw [hpe]
    have hterm : ∀ f : Fin n → Bool × Bool,
        (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n *
          ∏ i : Fin n, (1 + 4 * bitSign (f i).1 * bitSign (f i).2 * δ ^ 2) ^ k =
          ∏ i : Fin n, ((1 / 4 : ℝ) *
            (1 + 4 * bitSign (f i).1 * bitSign (f i).2 * δ ^ 2) ^ k) := by
      intro f
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [← mul_pow]
      norm_num
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_i : Fin n) (p : Bool × Bool) =>
      (1 / 4 : ℝ) * (1 + 4 * bitSign p.1 * bitSign p.2 * δ ^ 2) ^ k)]
    have hcoord :
        (∑ p : Bool × Bool, (1 / 4 : ℝ) *
          (1 + 4 * bitSign p.1 * bitSign p.2 * δ ^ 2) ^ k) =
          ((1 + r) ^ k + (1 - r) ^ k) / 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp only [bitSign, ↓reduceIte, Bool.false_eq_true, r]
      ring
    rw [Finset.prod_congr rfl (fun _ _ => hcoord), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hdouble]
  have hsingle : ((1 + r) ^ k + (1 - r) ^ k) / 2 ≤ Real.exp (((k : ℝ) * r) ^ 2 / 2) := by
    have h1 : (1 + r) ^ k ≤ Real.exp ((k : ℝ) * r) := by
      calc (1 + r) ^ k ≤ (Real.exp r) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) k
        _ = Real.exp ((k : ℝ) * r) := by rw [← Real.exp_nat_mul]
    have h2 : (1 - r) ^ k ≤ Real.exp (-((k : ℝ) * r)) := by
      calc (1 - r) ^ k ≤ (Real.exp (-r)) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-r)]) k
        _ = Real.exp (-((k : ℝ) * r)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hcosh : ((1 + r) ^ k + (1 - r) ^ k) / 2 ≤ Real.cosh ((k : ℝ) * r) := by
      rw [Real.cosh_eq]
      linarith
    exact le_trans hcosh (Real.cosh_le_exp_half_sq ((k : ℝ) * r))
  have hnn : 0 ≤ ((1 + r) ^ k + (1 - r) ^ k) / 2 := by
    have : 0 ≤ (1 - r) ^ k := pow_nonneg (by linarith) k
    positivity
  calc (((1 + r) ^ k + (1 - r) ^ k) / 2) ^ n
      ≤ (Real.exp (((k : ℝ) * r) ^ 2 / 2)) ^ n := pow_le_pow_left₀ hnn hsingle n
    _ = Real.exp ((n : ℝ) * (((k : ℝ) * r) ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (8 * (k : ℝ) ^ 2 * δ ^ 4 * (n : ℝ)) := by congr 1; dsimp only [r]; ring

/-- Core sample lower bound for distinguishing `unifBits n` from the uniform mixture of
`biasedProductDist n δ`: if `acceptProb (unifBits n) prog ≥ 2/3` and the average acceptance
probability under `biasedProductDist n δ` is `≤ 1/3`, then `1 / (6 * δ^2 * √n) ≤ k`. -/
theorem biasedProduct_sample_lower_bound {n k : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 1 / 2) {prog : ProbOracleComp (sampleSpec (Fin n → Bool)) Bool}
    (hq : prog.IsQueryBounded k)
    (hacc : (2 / 3 : ℝ) ≤ acceptProb (sampleOracle (unifBits n)) prog)
    (hrej : (∑ b : Fin n → Bool,
      ((unifBits n) b).toReal *
        acceptProb (sampleOracle (biasedProductDist n δ hδ_pos.le hδ_le b)) prog) ≤ 1 / 3) :
    1 / (6 * δ ^ 2 * Real.sqrt n) ≤ (k : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨K, hK⟩ := sampleProg_to_iid_kernel hq
  let Pmix : PMF (Fin k → Fin n → Bool) :=
    (unifBits n).bind fun b => Cslib.Probability.PMF.iid (biasedProductDist n δ hδ_pos.le hδ_le b) k
  let Qunif : PMF (Fin k → Fin n → Bool) := Cslib.Probability.PMF.iid (unifBits n) k
  have hmix_acc : ((Pmix.bind K) true).toReal =
      ∑ b : Fin n → Bool,
        ((unifBits n) b).toReal *
          acceptProb (sampleOracle (biasedProductDist n δ hδ_pos.le hδ_le b)) prog := by
    dsimp only [Pmix]
    rw [PMF.bind_bind]
    have hfun : (fun b =>
        (Cslib.Probability.PMF.iid (biasedProductDist n δ hδ_pos.le hδ_le b) k).bind K) =
        fun b => evalOracle (sampleOracle (biasedProductDist n δ hδ_pos.le hδ_le b)) prog :=
      funext fun b => (hK _).symm
    rw [hfun, Cslib.Probability.PMF.bind_apply_toReal]
    simp_rw [acceptProb_eq_toReal]
  have hunif_acc : ((Qunif.bind K) true).toReal = acceptProb (sampleOracle (unifBits n)) prog := by
    rw [← hK, acceptProb_eq_toReal]
  have htv_ge : (1 / 3 : ℝ) ≤ tvDist Pmix Qunif := by
    have hdiff : (1 / 3 : ℝ) ≤ ((Qunif.bind K) true).toReal - ((Pmix.bind K) true).toReal := by
      linarith
    have h1 : |((Pmix.bind K) true).toReal - ((Qunif.bind K) true).toReal| ≤
        tvDist (Pmix.bind K) (Qunif.bind K) := by
      have h := abs_toOuterMeasure_sub_le_tvDist (Pmix.bind K) (Qunif.bind K) {true}
      simpa [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] using h
    have h2 : tvDist (Pmix.bind K) (Qunif.bind K) ≤ tvDist Pmix Qunif :=
      tvDist_bind_le Pmix Qunif K
    have habs : ((Qunif.bind K) true).toReal - ((Pmix.bind K) true).toReal ≤
        |((Pmix.bind K) true).toReal - ((Qunif.bind K) true).toReal| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  have hsupp : Pmix.support ⊆ Qunif.support :=
    Cslib.Probability.PMF.support_bind_subset_of_forall fun b _ v _ => by
      rw [Cslib.Probability.PMF.mem_support_iid_iff]
      exact fun _ => mem_support_unifBits n _
  have h4tv : 4 * tvDist Pmix Qunif ^ 2 ≤ Cslib.Probability.PMF.chiSquare Pmix Qunif := by
    rw [tvDist_eq_sum, ← Cslib.Probability.PMF.dist_eq]
    exact Cslib.Probability.PMF.four_mul_dist_sq_le_chiSquare hsupp
  have hing := ingster_chiSquare_biasedProduct n k hδ_pos.le hδ_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hk_mul : (k : ℝ) * (6 * δ ^ 2 * Real.sqrt n) < 1 := by
    exact (lt_div_iff₀ (by positivity)).mp hlt
  have harg : 8 * (k : ℝ) ^ 2 * δ ^ 4 * (n : ℝ) < 2 / 9 := by
    have hnn : 0 ≤ (k : ℝ) * (6 * δ ^ 2 * Real.sqrt n) := by positivity
    have hsq : ((k : ℝ) * (6 * δ ^ 2 * Real.sqrt n)) ^ 2 < 1 ^ 2 := by nlinarith
    have hexp : ((k : ℝ) * (6 * δ ^ 2 * Real.sqrt n)) ^ 2 =
        36 * (k : ℝ) ^ 2 * δ ^ 4 * (n : ℝ) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      ring
    linarith
  set x : ℝ := 8 * (k : ℝ) ^ 2 * δ ^ 4 * (n : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hexp_le : Real.exp x ≤ 1 / (1 - x) := by
    have h1mx_pos : 0 < 1 - x := by linarith
    have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    rw [Real.exp_neg] at hneg
    rw [le_div_iff₀ h1mx_pos, mul_comm]
    have hmul := mul_le_mul_of_nonneg_left hneg (le_of_lt (Real.exp_pos x))
    rw [mul_inv_cancel₀ (Real.exp_pos x).ne'] at hmul
    linarith
  have hexp_lt : Real.exp x < 9 / 7 := by
    have h1 : 1 / (1 - x) < 9 / 7 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hchi_lt : Cslib.Probability.PMF.chiSquare Pmix Qunif < 2 / 7 := by linarith
  have h4tv_ge : (4 / 9 : ℝ) ≤ 4 * tvDist Pmix Qunif ^ 2 := by nlinarith
  linarith

/-- **Lemma 5.1** (`lemma:bayesnets-sqrt-lbnd-uniformity`, `main.tex:616-618`):
for `n ≥ 70` and `0 < ε < 1 / 4`, drawing `b ~ Unif({±1}^n)` and returning
`∏_{i=1}^n Ber(1/2 + b_i ε / √n)` always produces a distribution at least `(1 / 16) ε`-far from
`π_n`, and any unconditional sampling algorithm distinguishing `π_n` from this mixture must make at
least `√n / (6 ε²)` samples. -/
theorem bayesnets_sqrt_lbnd_uniformity {n : ℕ} (hn : 70 ≤ n) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) :
    have hδ_le : ε / Real.sqrt n ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt zero_le_one (by positivity)]
        norm_num
        exact_mod_cast (show 1 ≤ n by omega)
      rw [div_le_iff₀ (by positivity)]
      linarith
    (∀ b : Fin n → Bool,
      (1 / 16 : ℝ) * ε ≤ tvDist (biasedProductDist n (ε / Real.sqrt n) (by positivity) hδ_le b)
        (unifBits n)) ∧
    (∀ (k : ℕ) (prog : ProbOracleComp (sampleSpec (Fin n → Bool)) Bool),
      prog.IsQueryBounded k →
      (2 / 3 : ℝ) ≤ acceptProb (sampleOracle (unifBits n)) prog →
      (∑ b : Fin n → Bool,
        ((unifBits n) b).toReal *
          acceptProb (sampleOracle (biasedProductDist n (ε / Real.sqrt n)
            (by positivity) hδ_le b)) prog) ≤ 1 / 3 →
      Real.sqrt n / (6 * ε ^ 2) ≤ (k : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hδ_le : ε / Real.sqrt n ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; norm_num; exact_mod_cast hn1
    rw [div_le_iff₀ hsqn_pos]; linarith
  refine ⟨?_, ?_⟩
  · intro b
    have hδ_pos : 0 < ε / Real.sqrt n := div_pos hε_pos hsqn_pos
    have hδ_lt : ε / Real.sqrt n < 1 / (4 * Real.sqrt n) := by
      rw [div_lt_div_iff₀ hsqn_pos (by positivity)]
      nlinarith
    have hprod : biasedProductDist n (ε / Real.sqrt n) (by positivity) hδ_le b ∈
        ProductProperty n (fun _ => Bool) :=
      mem_productProperty_iff.mpr ⟨_, rfl⟩
    have hbias : ∀ i : Fin n,
        ε / Real.sqrt n ≤
          |((coordMarginal (biasedProductDist n (ε / Real.sqrt n) (by positivity) hδ_le b) i)
            true).toReal - 1 / 2| := by
      intro i
      unfold biasedProductDist
      rw [coordMarginal_productDist, bernoulliPMF_true_toReal]
      cases b i
      · simp only [bitSign, Bool.false_eq_true, ↓reduceIte]
        rw [show 1 / 2 + -1 * (ε / Real.sqrt n) - 1 / 2 = -(ε / Real.sqrt n) by ring, abs_neg,
          abs_of_pos hδ_pos]
      · simp only [bitSign, ↓reduceIte]
        rw [show 1 / 2 + 1 * (ε / Real.sqrt n) - 1 / 2 = ε / Real.sqrt n by ring,
          abs_of_pos hδ_pos]
    have h := marginal_ratio_to_dtv hn hδ_pos hδ_lt hprod hbias
    have hcancel : (1 / 16 : ℝ) * (ε / Real.sqrt n) * Real.sqrt n = (1 / 16 : ℝ) * ε := by
      field_simp
    linarith
  · intro k prog hq hacc hrej
    have hlb := biasedProduct_sample_lower_bound hn1 (div_pos hε_pos hsqn_pos) hδ_le hq hacc hrej
    have heq : 1 / (6 * (ε / Real.sqrt n) ^ 2 * Real.sqrt n) = Real.sqrt n / (6 * ε ^ 2) := by
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      field_simp
    rwa [heq] at hlb

end Papers.arxiv_2408_02347
