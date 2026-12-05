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
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Symmetric Small-Bias Distributions

This module formalizes the core shifted-symmetric small-bias fooling theorem
(`thm:shifted-sym-bias`, Section 4 of `arXiv:2405.13143`):

- `shifted_sym_bias` (`thm:shifted-sym-bias`, repaired with the bias term `(e^3 n / (2 k))^k * ε`
  actually established in `SSS-I.tex` L1002 & L1054, with exact literal constant `11` inside
  `((11 * max(s, √(k n)) / n)) ^ (k / 2)`).
-/

public section

namespace Papers.arxiv_2405_13143

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators Cslib.Probability.PMF

/-! ### Helper estimates for `thm:shifted-sym-bias` -/

/-- Elementary inequality `H₂(1 / 5) ≥ 72 / 100`. -/
private theorem binEntropy2_one_fifth_ge :
    (72 / 100 : ℝ) ≤ Real.qaryEntropyReal 2 (1 / 5 : ℝ) := by
  have h1 : Real.qaryEntropyReal 2 (1 / 5 : ℝ) =
      ((1 / 5 : ℝ) * Real.log 5 + (4 / 5 : ℝ) * Real.log (5 / 4)) / Real.log 2 := by
    rw [Real.qaryEntropyReal_eq_logb]
    simp only [Real.logb, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, zero_div, mul_zero,
      zero_sub, show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num]
    rw [show Real.log (1 / 5 : ℝ) = -Real.log 5 by rw [one_div, Real.log_inv],
      show Real.log (4 / 5 : ℝ) = -Real.log (5 / 4) by rw [← Real.log_inv, inv_div]]
    ring
  rw [h1, le_div_iff₀ (Real.log_pos one_lt_two)]
  have hpow : (2 : ℝ) ^ (58 : ℕ) ≤ (5 : ℝ) ^ (25 : ℕ) := by norm_num
  have hlog_ineq : (58 : ℝ) * Real.log 2 ≤ 25 * Real.log 5 := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at h
  have hlog54 : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [hlog54]
  linarith

/-- Binary entropy `H₂` is nondecreasing on `[0, 1 / 2]`. -/
private theorem binEntropy2_mono_on_half {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    Real.qaryEntropyReal 2 a ≤ Real.qaryEntropyReal 2 b :=
  (Real.qaryEntropyReal_strictMonoOn (s := 2) one_lt_two).monotoneOn
    ⟨ha.le, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hab

/-- Elementary exponential-vs-polynomial decay `u * (4 / 5)^u ≤ 11` for all `u ≥ 0`. -/
private theorem mul_pow_four_fifths_le {u : ℝ} (hu : 0 ≤ u) :
    u * (4 / 5 : ℝ) ^ u ≤ 11 := by
  have hlog : (1 / 5 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have h5 : Real.exp (1 / 5 : ℝ) ^ 5 < (5 / 4 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul, show (5 : ℕ) * (1 / 5 : ℝ) = 1 by norm_num]
      calc Real.exp 1 < 2.72 := he
        _ < (5 / 4 : ℝ) ^ 5 := by norm_num
    by_contra hgt
    have hle : (5 / 4 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := (not_le.1 hgt).le
    have hpow := pow_le_pow_left₀ (by norm_num) hle 5
    linarith
  have h1 : (4 / 5 : ℝ) ^ u ≤ Real.exp (-(u / 5)) := by
    rw [Real.rpow_def_of_pos (by norm_num),
      show Real.log (4 / 5 : ℝ) = -Real.log (5 / 4 : ℝ) by rw [← Real.log_inv, inv_div]]
    exact Real.exp_le_exp.2 (by nlinarith only [hlog, hu])
  have h2 : u / 5 ≤ Real.exp (u / 5) := by linarith [Real.add_one_le_exp (u / 5)]
  calc u * (4 / 5 : ℝ) ^ u ≤ u * Real.exp (-(u / 5)) :=
        mul_le_mul_of_nonneg_left h1 hu
    _ = 5 * ((u / 5) * (Real.exp (u / 5))⁻¹) := by rw [Real.exp_neg]; ring
    _ ≤ 5 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]; exact h2
    _ ≤ 11 := by norm_num

/-- Elementary polynomial-times-exponential ceiling:
`n ^ 3 * 2 ^ (-(n / 40)) ≤ 2 ^ 30` for all `n`. -/
private theorem cube_mul_two_rpow_neg_div_40_le (n : ℕ) :
    (n : ℝ) ^ 3 * (2 : ℝ) ^ (-((n : ℝ) / 40)) ≤ (2 : ℝ) ^ 30 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set u : ℝ := (n : ℝ) * Real.log 2 / 120
  have hu0 : 0 ≤ u := by positivity
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hcube : u ^ 3 ≤ Real.exp (3 * u) := by
    calc u ^ 3 ≤ (Real.exp u) ^ 3 := pow_le_pow_left₀ hu0 h1 3
      _ = Real.exp (3 * u) := by rw [← Real.exp_nat_mul]; norm_num
  have h2r : (2 : ℝ) ^ (-((n : ℝ) / 40)) = (Real.exp (3 * u))⁻¹ := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_neg]
    congr 1; simp only [u]; ring
  rw [h2r]
  have hnu : (n : ℝ) ≤ 240 * u := by simp only [u]; nlinarith only [hlog2, hn0]
  calc (n : ℝ) ^ 3 * (Real.exp (3 * u))⁻¹
      ≤ (240 * u) ^ 3 * (Real.exp (3 * u))⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn0 hnu 3) (by positivity)
    _ = 240 ^ 3 * (u ^ 3 * (Real.exp (3 * u))⁻¹) := by ring
    _ ≤ 240 ^ 3 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]; exact hcube
    _ ≤ (2 : ℝ) ^ 30 := by norm_num

/-- Degree-complement symmetry of binary Krawtchouk polynomials:
`K_n(n - ℓ, w) = (-1)^w * K_n(ℓ, w)` for `ℓ, w ≤ n`. -/
private theorem krawtchoukEval_two_sub_deg {n ℓ w : ℕ} (hℓ : ℓ ≤ n) (hw : w ≤ n) :
    Real.krawtchoukEval 2 n (n - ℓ) w = (-1 : ℝ) ^ w * Real.krawtchoukEval 2 n ℓ w := by
  have hcw : (n.choose w : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.choose_pos hw)).ne'
  have h1 := krawtchoukEval_two_duality (n := n) (ℓ := n - ℓ) (w := w)
  have h2 := krawtchoukEval_two_duality (n := n) (ℓ := ℓ) (w := w)
  rw [Nat.choose_symm hℓ, krawtchoukEval_two_sub hℓ] at h1
  apply mul_left_cancel₀ hcw
  linear_combination h1 + (-1 : ℝ) ^ w * h2.symm

/-- Moment-method tail bound on `|signSum x| > t` under an `ε`-biased distribution. -/
private theorem shifted_sym_tail_bound {n k : ℕ} {ε M t : ℝ} (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (hM_pos : 0 < M) (ht_pos : 0 < t)
    (ht_sq : t ^ 2 = (k : ℝ) * (n : ℝ) ^ 2 / (Real.exp 1 * M))
    {D_sym : PMF (BitString n)} (hD_sb : IsSmallBias ε D_sym)
    (hδ_lt1 : (Real.exp 3 * (n : ℝ) / (2 * k)) ^ k * ε < 1) :
    (D_sym.toOuterMeasure {x : BitString n | |signSum x| ≤ t}ᶜ).toReal ≤
      3 * (2 * M / n) ^ k := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hε_nn : 0 ≤ ε := (abs_nonneg _).trans (hD_sb {⟨0, hn1⟩} (singleton_nonempty _))
  let G : Set (BitString n) := {x | |signSum x| ≤ t}
  have hmom : ∑ x, (D_sym x).toReal * signSum x ^ (2 * k) ≤
      Real.sqrt 2 * (2 * (k : ℝ) * n / Real.exp 1) ^ k + (n : ℝ) ^ (2 * k) * ε := by
    have hexpand (x : BitString n) :
        signSum x ^ (2 * k) =
          ∑ tuple : Fin (2 * k) → Fin n,
            chi ℝ (univ.filter fun i : Fin n => Odd (#(univ.filter fun j => tuple j = i))) x := by
      simp only [signSum_eq_sum, Fintype.sum_pow]
      refine sum_congr rfl fun tuple _ => ?_
      have hfib : ∏ j : Fin (2 * k), signVal (x (tuple j)) =
          ∏ i : Fin n, ∏ j ∈ univ.filter (fun j => tuple j = i), signVal (x (tuple j)) := by
        rw [← prod_fiberwise_of_maps_to (g := tuple) (t := univ) (fun _ _ => mem_univ _)]
      rw [hfib]
      have hinner (i : Fin n) :
          ∏ j ∈ univ.filter (fun j => tuple j = i), signVal (x (tuple j)) =
          if Odd (#(univ.filter fun j => tuple j = i)) then signVal (x i) else 1 := by
        have hconst : ∀ j ∈ univ.filter (fun j => tuple j = i), signVal (x (tuple j)) =
          signVal (x i) := fun j hj => by rw [(mem_filter.1 hj).2]
        rw [prod_congr rfl hconst, prod_const]
        rcases Nat.even_or_odd (#(univ.filter fun j => tuple j = i)) with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hnot : ¬Odd (#(univ.filter fun j => tuple j = i)) := by
            rw [hr]; exact Nat.not_odd_iff_even.2 ⟨r, rfl⟩
          simp only [hnot, ↓reduceIte]
          rw [hr, ← two_mul, pow_mul]
          cases x i <;> norm_num [signVal]
        · have hodd : Odd (#(univ.filter fun j => tuple j = i)) := ⟨r, hr⟩
          simp only [hodd, ↓reduceIte]
          rw [hr, pow_succ, pow_mul]
          cases x i <;> norm_num [signVal]
      simp_rw [hinner, prod_ite, prod_const_one, mul_one, chi]
      refine prod_congr rfl fun i _ => ?_
      cases x i <;> simp [signVal]
    have hU_mom : 𝔼 x : BitString n, signSum x ^ (2 * k) ≤
        Real.sqrt 2 * (2 * (k : ℝ) * n / Real.exp 1) ^ k := by
      have hU_2k : IsKWiseIndependent (2 * k) (uniformOfFintype (BitString n)) := by
        intro S hS _
        simp only [bias_uniformOfFintype, hS.ne_empty, ↓reduceIte, abs_zero]
        exact le_rfl
      have hm := IsKWiseIndependent.expect_signSum_pow_two_mul_le (k := k) hU_2k
      have heq : ∑ x : BitString n,
          ((uniformOfFintype (BitString n)) x).toReal * signSum x ^ (2 * k) =
          𝔼 x : BitString n, signSum x ^ (2 * k) := by
        rw [Fintype.expect_eq_sum_div_card, sum_div]
        simp [uniformOfFintype_apply, div_eq_inv_mul]
      rwa [heq] at hm
    have hdiff : ∑ x, (D_sym x).toReal * signSum x ^ (2 * k) -
        𝔼 x : BitString n, signSum x ^ (2 * k) ≤ (n : ℝ) ^ (2 * k) * ε := by
      have hD_sum : ∑ x, (D_sym x).toReal * signSum x ^ (2 * k) =
          ∑ tuple : Fin (2 * k) → Fin n,
            bias D_sym
              (univ.filter fun i : Fin n => Odd (#(univ.filter fun j => tuple j = i))) := by
        simp_rw [hexpand, mul_sum]
        rw [sum_comm]
        rfl
      have hU_sum : 𝔼 x : BitString n, signSum x ^ (2 * k) =
          ∑ tuple : Fin (2 * k) → Fin n,
            if (univ.filter fun i : Fin n => Odd (#(univ.filter fun j => tuple j = i))) = ∅
            then (1 : ℝ) else 0 := by
        simp_rw [hexpand]
        rw [expect_sum_comm]
        simp_rw [expect_chi]
      rw [hD_sum, hU_sum, ← sum_sub_distrib]
      calc _ ≤ ∑ _tuple : Fin (2 * k) → Fin n, ε := by
            refine sum_le_sum fun tuple _ => ?_
            by_cases h0 :
                (univ.filter fun i : Fin n => Odd (#(univ.filter fun j => tuple j = i))) = ∅
            · simp only [h0, ↓reduceIte, bias_empty, sub_self]; exact hε_nn
            · simp only [h0, ↓reduceIte, sub_zero]
              exact (le_abs_self _).trans (hD_sb _ (nonempty_iff_ne_empty.2 h0))
        _ = (n : ℝ) ^ (2 * k) * ε := by
            simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow]
    linarith
  have hmarkov : t ^ (2 * k) * (D_sym.toOuterMeasure Gᶜ).toReal ≤
      ∑ x, (D_sym x).toReal * signSum x ^ (2 * k) := by
    rw [toOuterMeasure_apply_toReal, mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ Gᶜ
    · simp only [hx, ↓reduceIte]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hgt : t < |signSum x| := not_le.1 hx
      have heven : signSum x ^ (2 * k) = |signSum x| ^ (2 * k) := by
        rw [pow_mul, ← sq_abs, ← pow_mul]
      rw [heven]
      exact pow_le_pow_left₀ ht_pos.le hgt.le (2 * k)
    · simp only [hx, ↓reduceIte, mul_zero]
      have heven : 0 ≤ signSum x ^ (2 * k) := by rw [pow_mul]; positivity
      exact mul_nonneg ENNReal.toReal_nonneg heven
  have hdiv : (D_sym.toOuterMeasure Gᶜ).toReal ≤
      Real.sqrt 2 * (2 * (k : ℝ) * n / (Real.exp 1 * t ^ 2)) ^ k +
        ((n : ℝ) ^ 2 / t ^ 2) ^ k * ε := by
    rw [← le_div_iff₀' (pow_pos ht_pos (2 * k))] at hmarkov
    refine hmarkov.trans ((div_le_div_of_nonneg_right hmom (pow_nonneg ht_pos.le (2 * k))).trans ?_)
    rw [add_div]
    refine add_le_add ?_ ?_
    · have heq : Real.sqrt 2 * (2 * (k : ℝ) * n / Real.exp 1) ^ k / t ^ (2 * k) =
          Real.sqrt 2 * (2 * (k : ℝ) * n / (Real.exp 1 * t ^ 2)) ^ k := by
        rw [mul_div_assoc, pow_mul, ← div_pow, div_div]
      rw [heq]
    · have heq : (n : ℝ) ^ (2 * k) * ε / t ^ (2 * k) = ((n : ℝ) ^ 2 / t ^ 2) ^ k * ε := by
        rw [mul_div_right_comm, pow_mul, pow_mul, ← div_pow]
      rw [heq]
  have hrat1 : 2 * (k : ℝ) * n / (Real.exp 1 * t ^ 2) = 2 * M / n := by
    rw [ht_sq]; field_simp [hn_pos.ne', hk_pos.ne', (Real.exp_pos 1).ne', hM_pos.ne']
  have hrat2 : ((n : ℝ) ^ 2 / t ^ 2) ^ k * ε ≤ (2 * M / n) ^ k := by
    have heq : (n : ℝ) ^ 2 / t ^ 2 = (M / n) * (Real.exp 1 * (n : ℝ) / k) := by
      rw [ht_sq]; field_simp [hn_pos.ne', hk_pos.ne', (Real.exp_pos 1).ne', hM_pos.ne']
    rw [heq, mul_pow, mul_assoc]
    have h1 : (Real.exp 1 * (n : ℝ) / k) ^ k * ε ≤ 1 := by
      refine le_trans ?_ hδ_lt1.le
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) hε_nn
      have h2e : 2 * Real.exp 1 ≤ Real.exp 3 := by
        rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.exp_add]
        have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        nlinarith only [he2, Real.exp_pos 1]
      rw [div_le_div_iff₀ hk_pos (by positivity)]
      have hnk : (0 : ℝ) < (n : ℝ) * k := by positivity
      nlinarith only [h2e, hnk]
    calc (M / n) ^ k * ((Real.exp 1 * (n : ℝ) / k) ^ k * ε)
        ≤ (M / n) ^ k * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (M / n) ^ k := mul_one _
      _ ≤ (2 * M / n) ^ k := pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by linarith) hn_pos.le) k
  rw [hrat1] at hdiv
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hpow_nn : (0 : ℝ) ≤ (2 * M / n) ^ k := by positivity
  nlinarith only [hdiv, hrat2, hsqrt2, hpow_nn]

/-- Symmetry averaging on the weight-symmetric event `G = {y | |signSum y| ≤ t}`:
`∑_{y ∈ G} D_sym(y) * χ_S(y) = ∑_{y ∈ G} D_sym(y) * normKrawtchouk n ℓ (weight y)`. -/
private theorem shifted_sym_layer_sym {n ℓ : ℕ} (hℓ : ℓ ≤ n) {t : ℝ}
    {D_sym : PMF (BitString n)} (hD_sym : IsSymmetricDist D_sym)
    {S : Finset (Fin n)} (hS : S ∈ (univ : Finset (Fin n)).powersetCard ℓ) :
    let G : Set (BitString n) := {x | |signSum x| ≤ t}
    ∑ y : BitString n, (D_sym y).toReal * (if y ∈ G then chi ℝ S y else 0) =
      ∑ y : BitString n, (D_sym y).toReal *
        (if y ∈ G then normKrawtchouk n ℓ (weight y) else 0) := by
  classical
  dsimp only
  let G : Set (BitString n) := {x | |signSum x| ≤ t}
  have hScard : #S = ℓ := (mem_powersetCard.1 hS).2
  have havg : (n.choose ℓ : ℝ) *
      (∑ y : BitString n, (D_sym y).toReal * (if y ∈ G then chi ℝ S y else 0)) =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard ℓ,
        ∑ y : BitString n, (D_sym y).toReal * (if y ∈ G then chi ℝ T y else 0) := by
    have heqT : ∀ T ∈ (univ : Finset (Fin n)).powersetCard ℓ,
        ∑ y : BitString n, (D_sym y).toReal * (if y ∈ G then chi ℝ T y else 0) =
        ∑ y : BitString n, (D_sym y).toReal * (if y ∈ G then chi ℝ S y else 0) := by
      intro T hT
      have hTcard : #T = ℓ := (mem_powersetCard.1 hT).2
      have hST : #S = #T := hScard.trans hTcard.symm
      let e1 : {i // i ∈ S} ≃ {i // i ∈ T} := Fintype.equivOfCardEq (by simpa using hST)
      let e2 : {i // i ∉ S} ≃ {i // i ∉ T} := Fintype.equivOfCardEq (by
        simpa [Fintype.card_subtype_compl] using congrArg (Fintype.card (Fin n) - ·) hST)
      let e : Equiv.Perm (Fin n) :=
        (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
      have he : S.map e.toEmbedding = T := by
        ext j
        simp only [mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨i, hi, rfl⟩
          simp [e, hi]
        · intro hj
          refine ⟨(e1.symm ⟨j, hj⟩ : Fin n), (e1.symm ⟨j, hj⟩).2, ?_⟩
          simp [e]
      rw [← he]
      let σ : BitString n ≃ BitString n := Equiv.arrowCongr e (Equiv.refl Bool)
      refine (Fintype.sum_equiv σ _ _ fun y => ?_).symm
      have hwt : weight (σ y) = weight y := weight_comp_equiv y e.symm
      have hG_iff : σ y ∈ G ↔ y ∈ G := by simp only [G, Set.mem_ofPred_eq, signSum_fin, hwt]
      have hchi : chi ℝ (S.map e.toEmbedding) (σ y) = chi ℝ S y := by
        rw [chi, chi, prod_map]
        refine prod_congr rfl fun i _ => ?_
        simp [σ, Equiv.arrowCongr_apply]
      rw [hD_sym (σ y) y hwt, hchi]
      by_cases hy : y ∈ G
      · simp only [hG_iff.2 hy, hy, ↓reduceIte]
      · simp only [mt hG_iff.1 hy, hy, ↓reduceIte]
    rw [sum_congr rfl heqT, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [sum_comm] at havg
  have hK_eq : ∑ y : BitString n, ∑ T ∈ (univ : Finset (Fin n)).powersetCard ℓ,
      (D_sym y).toReal * (if y ∈ G then chi ℝ T y else 0) =
      (n.choose ℓ : ℝ) * ∑ y : BitString n, (D_sym y).toReal *
        (if y ∈ G then normKrawtchouk n ℓ (weight y) else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ G
    · simp only [hy, ↓reduceIte, ← mul_sum, sum_powersetCard_chi_eq_krawtchoukEval,
        normKrawtchouk_eq_div]
      have hc : (n.choose ℓ : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.choose_pos hℓ)).ne'
      field_simp [hc]
    · simp [hy]
  rw [hK_eq] at havg
  exact mul_left_cancel₀ (Nat.cast_pos.2 (Nat.choose_pos hℓ)).ne' havg

/-- Per-layer upper bound for `ℓ ∈ (k, n - k)` in `thm:shifted-sym-bias`. -/
private theorem shifted_sym_term_bound {n k ℓ : ℕ} {M t : ℝ} (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (h121k : 121 * k < n) (hM_pos : 0 < M) (h11M : 11 * M < n)
    {D_sym : PMF (BitString n)} {z : BitString n} {f : BitString n → ℝ}
    (hf_sym : IsSymmetricFun f) (hf_bd : ∀ x, |f x| ≤ 1)
    (hM_s : |signSum z| ≤ M) (hM_kn : Real.sqrt ((k : ℝ) * n) ≤ M)
    (ht_def : t = Real.sqrt ((k : ℝ) * (n : ℝ) ^ 2 / (Real.exp 1 * M)))
    (hℓ : ℓ ∈ Ioo k (n - k)) :
    let s := |signSum z|
    let G : Set (BitString n) := {x | |signSum x| ≤ t}
    let ℓ' := min ℓ (n - ℓ)
    |(∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S * chi ℝ S z) *
      (∑ y : BitString n, (D_sym y).toReal *
        (if y ∈ G then normKrawtchouk n ℓ (weight y) else 0))| ≤
    if ℓ' ≤ n / 5 then
      (Real.exp 1 * ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2 +
        t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * ℓ'))) ^ ((ℓ' : ℝ) / 2)
    else
      (3 * (n : ℝ)) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / 20)) := by
  classical
  dsimp only
  set s : ℝ := |signSum z|
  let G : Set (BitString n) := {x | |signSum x| ≤ t}
  set ℓ' : ℕ := min ℓ (n - ℓ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have ht_sq : t ^ 2 = (k : ℝ) * (n : ℝ) ^ 2 / (Real.exp 1 * M) := by
    rw [ht_def, Real.sq_sqrt (by positivity)]
  have ht2_div_n2 : t ^ 2 / (n : ℝ) ^ 2 = (k : ℝ) / (Real.exp 1 * M) := by
    rw [ht_sq]; field_simp [hn_pos.ne', (Real.exp_pos 1).ne', hM_pos.ne']
  have h11s : 11 * s < n := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hM_s (by norm_num)) h11M
  have hℓ_le : ℓ ≤ n := by have := (mem_Ioo.1 hℓ).2; omega
  have hℓ'_ge : k + 1 ≤ ℓ' := by have := (mem_Ioo.1 hℓ).1; have := (mem_Ioo.1 hℓ).2; omega
  have hℓ'_le : 2 * ℓ' ≤ n := by have := (mem_Ioo.1 hℓ).2; omega
  have hℓ'_pos : 1 ≤ ℓ' := by omega
  have hc_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hℓ_le)
  have hc'_pos : (0 : ℝ) < (n.choose ℓ' : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  set W_G := univ.filter fun w : Fin (n + 1) => |(n : ℝ) - 2 * w.1| ≤ t
  have hWG_ne : W_G.Nonempty := by
    refine ⟨⟨n / 2, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have ht1 : (1 : ℝ) ≤ t := by
      rw [ht_def, Real.le_sqrt (by norm_num) (by positivity)]
      have hk1r : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk1
      have hn1r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
      have hge1 : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ 2 / (Real.exp 1 * M) := by
        rw [one_le_div (by positivity)]
        have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith only [he, h11M, hM_pos, hk1r, hn1r]
      linarith only [hge1]
    have hpar : |(n : ℝ) - 2 * ((n / 2 : ℕ) : ℝ)| ≤ 1 := by
      have hnat : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
      rcases hnat with h | h
      · have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h
        rw [this, sub_self, abs_zero]; norm_num
      · have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h
        rw [this, show 2 * ((n / 2 : ℕ) : ℝ) + 1 - 2 * ((n / 2 : ℕ) : ℝ) = 1 by ring, abs_one]
    exact hpar.trans ht1
  -- Product of the two factors in terms of `ℓ`
  have hbase_ℓ :
      |(∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S * chi ℝ S z) *
        (∑ y : BitString n, (D_sym y).toReal *
          (if y ∈ G then normKrawtchouk n ℓ (weight y) else 0))| ≤
      (n.choose ℓ : ℝ) ^ (-(3 / 2 : ℝ)) * |Real.krawtchoukEval 2 n ℓ (weight z)| *
        W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ w.1|) := by
    have hfac1 : |∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S * chi ℝ S z| ≤
        (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * |Real.krawtchoukEval 2 n ℓ (weight z)| := by
      obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset (Fin n), S₀ ∈ (univ : Finset (Fin n)).powersetCard ℓ := by
        have hcard : ((univ : Finset (Fin n)).powersetCard ℓ).card = n.choose ℓ := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
        exact card_pos.1 (hcard ▸ Nat.choose_pos hℓ_le)
      have hconst : ∀ S ∈ (univ : Finset (Fin n)).powersetCard ℓ,
          fourierCoeff f S = fourierCoeff f S₀ := fun S hS =>
        hf_sym.fourierCoeff_eq_of_card_eq
          ((mem_powersetCard.1 hS).2.trans (mem_powersetCard.1 hS₀).2.symm)
      have hsum_eq : ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S * chi ℝ S z =
          fourierCoeff f S₀ * Real.krawtchoukEval 2 n ℓ (weight z) := by
        rw [← sum_powersetCard_chi_eq_krawtchoukEval, mul_sum]
        exact sum_congr rfl fun S hS => by rw [hconst S hS]
      rw [hsum_eq, abs_mul]
      have hf_le := hf_sym.abs_fourierCoeff_le hf_bd S₀
      rw [(mem_powersetCard.1 hS₀).2] at hf_le
      exact mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)
    have hfac2 : |∑ y : BitString n, (D_sym y).toReal *
        (if y ∈ G then normKrawtchouk n ℓ (weight y) else 0)| ≤
        (n.choose ℓ : ℝ)⁻¹ * W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ w.1|) := by
      calc _ ≤ ∑ y : BitString n, (D_sym y).toReal *
            ((n.choose ℓ : ℝ)⁻¹ * W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ w.1|)) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
            by_cases hy : y ∈ G
            · simp only [hy, ↓reduceIte, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              rw [normKrawtchouk_eq_div, abs_div, abs_of_pos hc_pos, div_eq_inv_mul]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
                ENNReal.toReal_nonneg
              have hmem : weightFin y ∈ W_G := by
                simp only [W_G, mem_filter, mem_univ, true_and, weightFin_val]
                simpa [G, signSum_fin y] using hy
              exact Finset.le_sup' (f :=
                fun w : Fin (n + 1) => |Real.krawtchoukEval 2 n ℓ w.1|) hmem
            · simp only [hy, ↓reduceIte, mul_zero, abs_zero]
              have hsup_nn : 0 ≤ W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ w.1|) := by
                obtain ⟨w₀, hw₀⟩ := hWG_ne
                exact (abs_nonneg _).trans (Finset.le_sup' (f := fun w : Fin (n + 1) =>
                  |Real.krawtchoukEval 2 n ℓ w.1|) hw₀)
              exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity) hsup_nn)
        _ = (n.choose ℓ : ℝ)⁻¹ * W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ w.1|) := by
            rw [← sum_mul, sum_toReal, one_mul]
    rw [abs_mul]
    have hpow_eq : (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (n.choose ℓ : ℝ)⁻¹ =
        (n.choose ℓ : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hc_pos.le, ← Real.rpow_neg_one,
        ← Real.rpow_add hc_pos]
      norm_num
    calc _ ≤ ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ * |Real.krawtchoukEval 2 n ℓ (weight z)|) *
            ((n.choose ℓ : ℝ)⁻¹ * W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ w.1|)) :=
          mul_le_mul hfac1 hfac2 (abs_nonneg _) (by positivity)
      _ = (n.choose ℓ : ℝ) ^ (-(3 / 2 : ℝ)) * |Real.krawtchoukEval 2 n ℓ (weight z)| *
            W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ w.1|) := by
          rw [← hpow_eq]; ring
  -- Fold `ℓ` to `ℓ' = min ℓ (n - ℓ)`
  have hchoose_eq : n.choose ℓ = n.choose ℓ' := by
    by_cases h : ℓ ≤ n - ℓ
    · simp [ℓ', min_eq_left h]
    · simp only [ℓ', min_eq_right (le_of_not_ge h)]
      exact (Nat.choose_symm hℓ_le).symm
  have hK_abs_eq : ∀ w ≤ n, |Real.krawtchoukEval 2 n ℓ w| = |Real.krawtchoukEval 2 n ℓ' w| := by
    intro w hw
    by_cases h : ℓ ≤ n - ℓ
    · simp [ℓ', min_eq_left h]
    · simp only [ℓ', min_eq_right (le_of_not_ge h)]
      conv_lhs => rw [show ℓ = n - (n - ℓ) by omega, krawtchoukEval_two_sub_deg (by omega) hw]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hsup_eq : W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ w.1|) =
      W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ' w.1|) :=
    Finset.sup'_congr hWG_ne rfl fun w _ => hK_abs_eq w.1 (Nat.lt_succ_iff.1 w.2)
  rw [hchoose_eq, hK_abs_eq (weight z) (weight_le_length z), hsup_eq] at hbase_ℓ
  split_ifs with hsmall
  · -- Small-ℓ' region `ℓ' ≤ n / 5`: apply `cor:bijlsv-ineq`
    have hK_z : |Real.krawtchoukEval 2 n ℓ' (weight z)| ≤
        (n.choose ℓ' : ℝ) * ((ℓ' : ℝ) / n + s ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ' : ℝ) / 2) := by
      have h := abs_normKrawtchouk_le (n := n) (ℓ := ℓ') (w := weight z) hℓ'_pos (by omega)
        (weight_le_length z)
      rw [normKrawtchouk_eq_div, abs_div, abs_of_pos hc'_pos, div_le_iff₀ hc'_pos,
        mul_comm _ (n.choose ℓ' : ℝ), ← signSum_fin z, ← sq_abs] at h
      exact h
    have hK_w : W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ' w.1|) ≤
        (n.choose ℓ' : ℝ) * ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ' : ℝ) / 2) := by
      refine Finset.sup'_le hWG_ne _ fun w hw => ?_
      have hw_t : |(n : ℝ) - 2 * w.1| ≤ t := (mem_filter.1 hw).2
      have h := abs_normKrawtchouk_le (n := n) (ℓ := ℓ') (w := w.1) hℓ'_pos (by omega)
        (Nat.lt_succ_iff.1 w.2)
      rw [normKrawtchouk_eq_div, abs_div, abs_of_pos hc'_pos, div_le_iff₀ hc'_pos,
        mul_comm _ (n.choose ℓ' : ℝ), ← sq_abs] at h
      refine h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) hc'_pos.le)
      have hsq : |(n : ℝ) - 2 * w.1| ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_t 2
      have := div_le_div_of_nonneg_right hsq (sq_nonneg (n : ℝ))
      linarith
    have hch_ub : (n.choose ℓ' : ℝ) ^ ((1 : ℝ) / 2) ≤
        (Real.exp 1 * (n : ℝ) / ℓ') ^ ((ℓ' : ℝ) / 2) := by
      have h1 := choose_le_exp_div_pow (n := n) (k := ℓ') hℓ'_pos
      calc (n.choose ℓ' : ℝ) ^ ((1 : ℝ) / 2)
          ≤ ((Real.exp 1 * (n : ℝ) / ℓ') ^ ℓ') ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hc'_pos.le h1 (by positivity)
        _ = (Real.exp 1 * (n : ℝ) / ℓ') ^ ((ℓ' : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
    refine hbase_ℓ.trans ?_
    have hc_comb : (n.choose ℓ' : ℝ) ^ (-(3 / 2 : ℝ)) * (n.choose ℓ' : ℝ) * (n.choose ℓ' : ℝ) =
        (n.choose ℓ' : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (n.choose ℓ' : ℝ) ^ (-(3 / 2 : ℝ)) * (n.choose ℓ' : ℝ) * (n.choose ℓ' : ℝ)
          = (n.choose ℓ' : ℝ) ^ (-(3 / 2 : ℝ)) * (n.choose ℓ' : ℝ) ^ (1 : ℝ) *
              (n.choose ℓ' : ℝ) ^ (1 : ℝ) := by simp only [Real.rpow_one]
        _ = (n.choose ℓ' : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hc'_pos, ← Real.rpow_add hc'_pos]; norm_num
    have hprod_mul : (Real.exp 1 * (n : ℝ) / ℓ') * ((ℓ' : ℝ) / n + s ^ 2 / (n : ℝ) ^ 2) *
        ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2) =
        Real.exp 1 * ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2 +
          t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * ℓ')) := by
      have hℓ'_ne : (ℓ' : ℝ) ≠ 0 := by positivity
      field_simp [hn_pos.ne', hℓ'_ne]; ring
    calc (n.choose ℓ' : ℝ) ^ (-(3 / 2 : ℝ)) * |Real.krawtchoukEval 2 n ℓ' (weight z)| *
            W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ' w.1|)
        ≤ (n.choose ℓ' : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((n.choose ℓ' : ℝ) * ((ℓ' : ℝ) / n + s ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ' : ℝ) / 2)) *
            ((n.choose ℓ' : ℝ) * ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ' : ℝ) / 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hK_z (by positivity)) hK_w
            (by
              obtain ⟨w₀, hw₀⟩ := hWG_ne
              exact (abs_nonneg _).trans (Finset.le_sup' (f := fun w : Fin (n + 1) =>
                |Real.krawtchoukEval 2 n ℓ' w.1|) hw₀))
            (by positivity)
      _ = (n.choose ℓ' : ℝ) ^ ((1 : ℝ) / 2) *
            ((ℓ' : ℝ) / n + s ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ' : ℝ) / 2) *
            ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ' : ℝ) / 2) := by
          linear_combination ((ℓ' : ℝ) / n + s ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ' : ℝ) / 2) *
            ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ' : ℝ) / 2) * hc_comb
      _ ≤ (Real.exp 1 * (n : ℝ) / ℓ') ^ ((ℓ' : ℝ) / 2) *
            ((ℓ' : ℝ) / n + s ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ' : ℝ) / 2) *
            ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2) ^ ((ℓ' : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch_ub (by positivity))
            (by positivity)
      _ = (Real.exp 1 * ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2 +
            t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * ℓ'))) ^ ((ℓ' : ℝ) / 2) := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity), hprod_mul]
  · -- Large-ℓ' region `n / 5 < ℓ' ≤ n / 2`: apply `cor:Harm-bound` + Stirling
    have hℓ'_gt : n / 5 < ℓ' := not_le.1 hsmall
    have hℓ'_lt_n : ℓ' < n := by omega
    have hst := choose_ge_two_div_three_sqrt hℓ'_pos hℓ'_lt_n
    have hchoose_inv : (n.choose ℓ' : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (3 * (n : ℝ)) ^ (3 / 2 : ℝ) *
          (2 : ℝ) ^ (-((3 / 2 : ℝ) * (n : ℝ) * Real.qaryEntropyReal 2 ((ℓ' : ℝ) / n))) := by
      have h1 : (1 / (3 * (n : ℝ))) *
            (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 ((ℓ' : ℝ) / n)) ≤
          (n.choose ℓ' : ℝ) := by
        refine le_trans ?_ hst
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : Real.sqrt (n : ℝ) ≤ n := by
          rw [Real.sqrt_le_left hn_pos.le]
          nlinarith only [show (1 : ℝ) ≤ n by exact_mod_cast hn1]
        linarith
      have h2 : (n.choose ℓ' : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          ((1 / (3 * (n : ℝ))) * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyReal 2 ((ℓ' : ℝ) / n))) ^
            (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
      refine h2.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, one_div, Real.inv_rpow (by positivity),
        Real.rpow_neg (by positivity), inv_inv]
      congr 2; ring
    have hK_z : |Real.krawtchoukEval 2 n ℓ' (weight z)| ≤
        (2 : ℝ) ^ ((n : ℝ) / 2 * (Real.qaryEntropyReal 2 ((ℓ' : ℝ) / n) +
          s ^ 2 / (n : ℝ) ^ 2)) := by
      have h := abs_krawtchoukEval_two_le_two_rpow_sq (n := n) (ℓ := ℓ') (w := weight z)
        hn1 (by omega) (weight_le_length z)
      rwa [← signSum_fin z, ← sq_abs] at h
    have hK_w : W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ' w.1|) ≤
        (2 : ℝ) ^ ((n : ℝ) / 2 * (Real.qaryEntropyReal 2 ((ℓ' : ℝ) / n) +
          t ^ 2 / (n : ℝ) ^ 2)) := by
      refine Finset.sup'_le hWG_ne _ fun w hw => ?_
      have hw_t : |(n : ℝ) - 2 * w.1| ≤ t := (mem_filter.1 hw).2
      have h := abs_krawtchoukEval_two_le_two_rpow_sq (n := n) (ℓ := ℓ') (w := w.1)
        hn1 (by omega) (Nat.lt_succ_iff.1 w.2)
      refine h.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      rw [← sq_abs]
      have hsq : |(n : ℝ) - 2 * w.1| ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_t 2
      have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg (n : ℝ))
      nlinarith only [hdiv, hn_pos]
    have hH_ge : (72 / 100 : ℝ) ≤ Real.qaryEntropyReal 2 ((ℓ' : ℝ) / n) := by
      refine binEntropy2_one_fifth_ge.trans (binEntropy2_mono_on_half (by norm_num) ?_ ?_)
      · rw [div_le_div_iff₀ (by norm_num) hn_pos]
        have : n < 5 * ℓ' := by omega
        have : (n : ℝ) < 5 * (ℓ' : ℝ) := by exact_mod_cast this
        linarith
      · rw [div_le_div_iff₀ hn_pos zero_lt_two]
        have : (2 * ℓ' : ℝ) ≤ n := by exact_mod_cast hℓ'_le
        linarith
    have hs2_le : s ^ 2 / (n : ℝ) ^ 2 ≤ 1 / 121 := by
      rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
      have h11s' : 11 * s ≤ n := h11s.le
      nlinarith only [h11s', show (0 : ℝ) ≤ s by positivity, hn_pos]
    have ht2_le : t ^ 2 / (n : ℝ) ^ 2 ≤ 1 / 25 := by
      rw [ht2_div_n2]
      have h1 : (k : ℝ) / (Real.exp 1 * M) ≤ 1 / (11 * Real.exp 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h11k : 11 * (k : ℝ) ≤ Real.sqrt ((k : ℝ) * n) := by
          have hsq : (11 * (k : ℝ)) ^ 2 ≤ (k : ℝ) * n := by
            have h121 : 121 * (k : ℝ) ≤ n := by exact_mod_cast h121k.le
            nlinarith only [h121, hk_pos]
          exact Real.le_sqrt_of_sq_le hsq
        nlinarith only [hM_kn, h11k, Real.exp_pos 1]
      refine h1.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_)
      linarith [Real.exp_one_gt_d9]
    refine hbase_ℓ.trans ?_
    calc (n.choose ℓ' : ℝ) ^ (-(3 / 2 : ℝ)) * |Real.krawtchoukEval 2 n ℓ' (weight z)| *
            W_G.sup' hWG_ne (fun w => |Real.krawtchoukEval 2 n ℓ' w.1|)
        ≤ ((3 * (n : ℝ)) ^ (3 / 2 : ℝ) *
            (2 : ℝ) ^ (-((3 / 2 : ℝ) * (n : ℝ) * Real.qaryEntropyReal 2 ((ℓ' : ℝ) / n)))) *
            (2 : ℝ) ^ ((n : ℝ) / 2 * (Real.qaryEntropyReal 2 ((ℓ' : ℝ) / n) +
              s ^ 2 / (n : ℝ) ^ 2)) *
            (2 : ℝ) ^ ((n : ℝ) / 2 * (Real.qaryEntropyReal 2 ((ℓ' : ℝ) / n) +
              t ^ 2 / (n : ℝ) ^ 2)) := by
          refine mul_le_mul (mul_le_mul hchoose_inv hK_z (abs_nonneg _) (by positivity)) hK_w
            (by
              obtain ⟨w₀, hw₀⟩ := hWG_ne
              exact (abs_nonneg _).trans (Finset.le_sup' (f := fun w : Fin (n + 1) =>
                |Real.krawtchoukEval 2 n ℓ' w.1|) hw₀))
            (by positivity)
      _ = (3 * (n : ℝ)) ^ (3 / 2 : ℝ) *
            (2 : ℝ) ^ ((n : ℝ) / 2 * (s ^ 2 / (n : ℝ) ^ 2 + t ^ 2 / (n : ℝ) ^ 2 -
              Real.qaryEntropyReal 2 ((ℓ' : ℝ) / n))) := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 2; ring
      _ ≤ (3 * (n : ℝ)) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / 20)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
            (by positivity)
          nlinarith only [hH_ge, hs2_le, ht2_le, hn_pos]

/-- Middle-layer sum bound in `thm:shifted-sym-bias`. -/
private theorem shifted_sym_mid_bound {n k : ℕ} {M t : ℝ} (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (h121k : 121 * k < n) (hM_pos : 0 < M) (h11M : 11 * M < n)
    {D_sym : PMF (BitString n)} (hD_sym : IsSymmetricDist D_sym)
    {z : BitString n} {f : BitString n → ℝ}
    (hf_sym : IsSymmetricFun f) (hf_bd : ∀ x, |f x| ≤ 1)
    (hM_s : |signSum z| ≤ M) (hM_kn : Real.sqrt ((k : ℝ) * n) ≤ M)
    (ht_def : t = Real.sqrt ((k : ℝ) * (n : ℝ) ^ 2 / (Real.exp 1 * M))) :
    let G : Set (BitString n) := {x | |signSum x| ≤ t}
    let S_mid : Finset (Finset (Fin n)) := univ.filter fun S => k < #S ∧ #S < n - k
    let f_mid : BitString n → ℝ := fun x => ∑ S ∈ S_mid, fourierCoeff f S * chi ℝ S x
    |∑ y : BitString n, (D_sym y).toReal * (if y ∈ G then f_mid (z + y) else 0)| ≤
      (2 : ℝ) ^ 34 * (11 * M / n) ^ ((k : ℝ) / 2) := by
  classical
  dsimp only
  set s : ℝ := |signSum z|
  set α_M : ℝ := 11 * M / n
  let G : Set (BitString n) := {x | |signSum x| ≤ t}
  let S_mid : Finset (Finset (Fin n)) := univ.filter fun S => k < #S ∧ #S < n - k
  let f_mid : BitString n → ℝ := fun x => ∑ S ∈ S_mid, fourierCoeff f S * chi ℝ S x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have ht_sq : t ^ 2 = (k : ℝ) * (n : ℝ) ^ 2 / (Real.exp 1 * M) := by
    rw [ht_def, Real.sq_sqrt (by positivity)]
  have ht2_div_n2 : t ^ 2 / (n : ℝ) ^ 2 = (k : ℝ) / (Real.exp 1 * M) := by
    rw [ht_sq]; field_simp [hn_pos.ne', (Real.exp_pos 1).ne', hM_pos.ne']
  -- Expand `f_mid` by layer `ℓ ∈ Ioo k (n - k)`
  have hmid_eq : ∑ y : BitString n, (D_sym y).toReal * (if y ∈ G then f_mid (z + y) else 0) =
      ∑ ℓ ∈ Ioo k (n - k),
        (∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S * chi ℝ S z) *
        (∑ y : BitString n, (D_sym y).toReal *
          (if y ∈ G then normKrawtchouk n ℓ (weight y) else 0)) := by
    have hpart : S_mid =
        (Ioo k (n - k)).biUnion (fun ℓ => (univ : Finset (Fin n)).powersetCard ℓ) := by
      ext S; simp only [S_mid, mem_filter, mem_univ, true_and, mem_biUnion, mem_Ioo,
        mem_powersetCard]
      exact ⟨fun h => ⟨#S, h, subset_univ _, rfl⟩, fun ⟨ℓ, hℓ, _, hc⟩ => hc ▸ hℓ⟩
    have hdisj : (Ioo k (n - k) : Set ℕ).PairwiseDisjoint
        (fun ℓ => (univ : Finset (Fin n)).powersetCard ℓ) := fun i _ j _ hij =>
      disjoint_left.2 fun S h1 h2 =>
        hij ((mem_powersetCard.1 h1).2.symm.trans (mem_powersetCard.1 h2).2)
    have h1 : ∀ y : BitString n, (D_sym y).toReal * (if y ∈ G then f_mid (z + y) else 0) =
        ∑ ℓ ∈ Ioo k (n - k), ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ,
          (fourierCoeff f S * chi ℝ S z) *
            ((D_sym y).toReal * (if y ∈ G then chi ℝ S y else 0)) := by
      intro y
      by_cases hy : y ∈ G
      · simp only [hy, ↓reduceIte, f_mid, hpart, sum_biUnion hdisj, mul_sum]
        refine sum_congr rfl fun ℓ _ => sum_congr rfl fun S _ => ?_
        rw [chi_add]; ring
      · simp [hy]
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun ℓ hℓ => ?_
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun S hS => ?_
    rw [← mul_sum]
    exact congrArg _ (shifted_sym_layer_sym (by have := (mem_Ioo.1 hℓ).2; omega) hD_sym hS)
  rw [hmid_eq]
  let g_term (ℓ' : ℕ) : ℝ :=
    if ℓ' ≤ n / 5 then
      (Real.exp 1 * ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2 +
        t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * ℓ'))) ^ ((ℓ' : ℝ) / 2)
    else
      (3 * (n : ℝ)) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / 20))
  have hg_nn (ℓ' : ℕ) : 0 ≤ g_term ℓ' := by simp only [g_term]; split_ifs <;> positivity
  have hsum_fold :
      |∑ ℓ ∈ Ioo k (n - k),
        (∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, fourierCoeff f S * chi ℝ S z) *
        (∑ y : BitString n, (D_sym y).toReal *
          (if y ∈ G then normKrawtchouk n ℓ (weight y) else 0))| ≤
      2 * ∑ ℓ' ∈ Ioc k (n / 2), g_term ℓ' := by
    calc _ ≤ ∑ ℓ ∈ Ioo k (n - k), g_term (min ℓ (n - ℓ)) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ℓ hℓ =>
            shifted_sym_term_bound hk1 hn1 h121k hM_pos h11M hf_sym hf_bd hM_s hM_kn ht_def hℓ)
      _ = (∑ ℓ ∈ (Ioo k (n - k)).filter (fun ℓ => ℓ ≤ n / 2), g_term (min ℓ (n - ℓ))) +
          (∑ ℓ ∈ (Ioo k (n - k)).filter (fun ℓ => ¬ℓ ≤ n / 2), g_term (min ℓ (n - ℓ))) :=
          (sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ (∑ ℓ' ∈ Ioc k (n / 2), g_term ℓ') + (∑ ℓ' ∈ Ioc k (n / 2), g_term ℓ') := by
          refine add_le_add ?_ ?_
          · have hsub : (Ioo k (n - k)).filter (fun ℓ => ℓ ≤ n / 2) ⊆ Ioc k (n / 2) := by
              intro ℓ hℓ; rw [mem_filter, mem_Ioo] at hℓ; exact mem_Ioc.2 ⟨hℓ.1.1, hℓ.2⟩
            have heq : ∑ ℓ ∈ (Ioo k (n - k)).filter (fun ℓ => ℓ ≤ n / 2), g_term (min ℓ (n - ℓ)) =
                ∑ ℓ ∈ (Ioo k (n - k)).filter (fun ℓ => ℓ ≤ n / 2), g_term ℓ :=
              sum_congr rfl fun ℓ hℓ => by
                rw [min_eq_left (by have := (mem_filter.1 hℓ).2; omega)]
            rw [heq]
            exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _
          · have hinj : ∑ ℓ ∈ (Ioo k (n - k)).filter (fun ℓ => ¬ℓ ≤ n / 2),
                  g_term (min ℓ (n - ℓ)) =
                ∑ ℓ' ∈ ((Ioo k (n - k)).filter (fun ℓ => ¬ℓ ≤ n / 2)).image (fun ℓ => n - ℓ),
                  g_term ℓ' := by
              rw [sum_image]
              · refine sum_congr rfl fun ℓ hℓ => by
                  have := (mem_filter.1 hℓ).2; rw [min_eq_right (by omega)]
              · intro a ha b hb hab
                dsimp only at hab
                have ha' := (mem_Ioo.1 (mem_filter.1 ha).1).2
                have hb' := (mem_Ioo.1 (mem_filter.1 hb).1).2
                omega
            rw [hinj]
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg_nn _
            intro ℓ' hℓ'
            rcases mem_image.1 hℓ' with ⟨ℓ, hℓ, rfl⟩
            have h1 := mem_Ioo.1 (mem_filter.1 hℓ).1
            have h2 := (mem_filter.1 hℓ).2
            exact mem_Ioc.2 ⟨by omega, by omega⟩
      _ = 2 * ∑ ℓ' ∈ Ioc k (n / 2), g_term ℓ' := by ring
  refine hsum_fold.trans ?_
  set A := (Ioc k (n / 2)).filter fun ℓ' => ℓ' ≤ n / 5 ∧ (ℓ' : ℝ) ≤ 2 * M
  set B := (Ioc k (n / 2)).filter fun ℓ' => ℓ' ≤ n / 5 ∧ ¬((ℓ' : ℝ) ≤ 2 * M)
  set Cset := (Ioc k (n / 2)).filter fun ℓ' => ¬(ℓ' ≤ n / 5)
  have hsplit_ABC : ∑ ℓ' ∈ Ioc k (n / 2), g_term ℓ' =
      (∑ ℓ' ∈ A, g_term ℓ') + (∑ ℓ' ∈ B, g_term ℓ') + (∑ ℓ' ∈ Cset, g_term ℓ') := by
    have h1 := (sum_filter_add_sum_filter_not (Ioc k (n / 2)) (fun ℓ' => ℓ' ≤ n / 5) g_term).symm
    have h2 := (sum_filter_add_sum_filter_not ((Ioc k (n / 2)).filter (fun ℓ' => ℓ' ≤ n / 5))
      (fun ℓ' => (ℓ' : ℝ) ≤ 2 * M) g_term).symm
    simp only [filter_filter] at h2
    rw [h1, h2]
  -- Unified base bound for `ℓ' > k`
  have hbase_small (ℓ' : ℕ) (hℓk : k < ℓ') :
      Real.exp 1 * ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2 +
        t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * ℓ')) ≤
      Real.exp 1 * ((ℓ' : ℝ) / n) + (23 / 10 : ℝ) * (M / n) := by
    have hℓ'_pos : (0 : ℝ) < ℓ' := Nat.cast_pos.2 (by omega)
    have h1 : Real.exp 1 * (t ^ 2 / (n : ℝ) ^ 2) ≤ M / n := by
      rw [ht2_div_n2]
      have heq : Real.exp 1 * ((k : ℝ) / (Real.exp 1 * M)) = (k : ℝ) / M := by
        field_simp [(Real.exp_pos 1).ne', hM_pos.ne']
      rw [heq, div_le_div_iff₀ hM_pos hn_pos]
      have hM2 : (k : ℝ) * n ≤ M ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_kn 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      nlinarith only [hM2, hM_pos, hn_pos]
    have h2 : Real.exp 1 * (s ^ 2 / (n : ℝ) ^ 2) ≤ (3 / 10 : ℝ) * (M / n) := by
      have hMn : M / n ≤ 1 / 11 := by rw [div_le_iff₀ hn_pos]; linarith
      have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsq : s ^ 2 / (n : ℝ) ^ 2 ≤ (M / n) * (1 / 11) := by
        rw [← div_pow, sq]
        exact mul_le_mul (div_le_div_of_nonneg_right hM_s hn_pos.le)
          ((div_le_div_of_nonneg_right hM_s hn_pos.le).trans hMn) (by positivity) (by positivity)
      nlinarith only [hsq, he, Real.exp_pos 1, show (0 : ℝ) ≤ M / n by positivity]
    have h3 : Real.exp 1 * (t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * ℓ')) ≤ M / n := by
      have heq : Real.exp 1 * (t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * ℓ')) =
          ((k : ℝ) / ℓ') * ((s / M) * (s / n)) := by
        rw [ht_sq]; field_simp [hn_pos.ne', hℓ'_pos.ne', (Real.exp_pos 1).ne', hM_pos.ne']
      rw [heq]
      have hkℓ : (k : ℝ) / ℓ' ≤ 1 := (div_le_one hℓ'_pos).2 (Nat.cast_le.2 hℓk.le)
      have hsM : s / M ≤ 1 := (div_le_one hM_pos).2 hM_s
      have hsn : s / n ≤ M / n := div_le_div_of_nonneg_right hM_s hn_pos.le
      calc ((k : ℝ) / ℓ') * ((s / M) * (s / n))
          ≤ 1 * (1 * (M / n)) :=
            mul_le_mul hkℓ (mul_le_mul hsM hsn (by positivity) zero_le_one)
              (by positivity) zero_le_one
        _ = M / n := by ring
    linarith [show Real.exp 1 * ((ℓ' : ℝ) / n + t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2 +
      t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * ℓ')) = Real.exp 1 * ((ℓ' : ℝ) / n) +
      Real.exp 1 * (t ^ 2 / (n : ℝ) ^ 2) + Real.exp 1 * (s ^ 2 / (n : ℝ) ^ 2) +
      Real.exp 1 * (t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * ℓ')) by ring]
  -- Region A: `k < ℓ' ≤ 2 * M`
  have hsum_A : ∑ ℓ' ∈ A, g_term ℓ' ≤ 12 * α_M ^ ((k : ℝ) / 2) := by
    set rA : ℝ := Real.sqrt (8 * M / n)
    have hrA_lt : rA ≤ 9 / 10 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : 8 * M / n ≤ 8 / 11 := by rw [div_le_iff₀ hn_pos]; linarith
      linarith
    have hterm_A : ∀ ℓ' ∈ A, g_term ℓ' ≤ rA ^ ℓ' := by
      intro ℓ' hℓ'
      have hmem := mem_filter.1 hℓ'
      have hℓk : k < ℓ' := (mem_Ioc.1 hmem.1).1
      simp only [g_term, hmem.2.1, ↓reduceIte]
      have hbase := hbase_small ℓ' hℓk
      have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      have hℓM : (ℓ' : ℝ) / n ≤ 2 * (M / n) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hmem.2.2 hn_pos.le
      have hle8 : Real.exp 1 * ((ℓ' : ℝ) / n) + (23 / 10 : ℝ) * (M / n) ≤ 8 * M / n := by
        have hMn0 : 0 ≤ M / n := by positivity
        have hℓn0 : 0 ≤ (ℓ' : ℝ) / n := by positivity
        have h8eq : 8 * (M / n) = 8 * M / n := by ring
        nlinarith only [he, Real.exp_pos 1, hℓM, hMn0, hℓn0, h8eq]
      calc _ ≤ (8 * M / n) ^ ((ℓ' : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (hbase.trans hle8) (by positivity)
        _ = rA ^ ℓ' := by
            simp only [rA]
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; ring
    have hsub_A : A ⊆ Ico (k + 1) (n + 1) := by
      intro ℓ' hℓ'; have h1 := mem_Ioc.1 (mem_filter.1 hℓ').1
      exact mem_Ico.2 ⟨by omega, by omega⟩
    have hgeom : ∑ ℓ' ∈ Ico (k + 1) (n + 1), rA ^ ℓ' ≤ 10 * rA ^ (k + 1) := by
      have h1 : (1 - rA) * ∑ ℓ' ∈ Ico (k + 1) (n + 1), rA ^ ℓ' = rA ^ (k + 1) - rA ^ (n + 1) := by
        have := geom_sum_Ico_mul rA (by omega : k + 1 ≤ n + 1)
        linarith
      have hrA_nn : 0 ≤ rA := Real.sqrt_nonneg _
      have hsum_nn : 0 ≤ ∑ ℓ' ∈ Ico (k + 1) (n + 1), rA ^ ℓ' :=
        sum_nonneg fun _ _ => pow_nonneg hrA_nn _
      nlinarith only [h1, hrA_lt, pow_nonneg hrA_nn (n + 1), hsum_nn]
    calc ∑ ℓ' ∈ A, g_term ℓ'
        ≤ ∑ ℓ' ∈ A, rA ^ ℓ' := sum_le_sum hterm_A
      _ ≤ ∑ ℓ' ∈ Ico (k + 1) (n + 1), rA ^ ℓ' :=
          sum_le_sum_of_subset_of_nonneg hsub_A fun _ _ _ => by positivity
      _ ≤ 10 * rA ^ (k + 1) := hgeom
      _ ≤ 10 * rA ^ k := by
          have : rA ^ (k + 1) ≤ rA ^ k := by
            rw [pow_succ]; exact mul_le_of_le_one_right (by positivity)
              (hrA_lt.trans (by norm_num))
          linarith
      _ = 10 * (8 * M / n) ^ ((k : ℝ) / 2) := by
          congr 1
          simp only [rA]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
      _ ≤ 12 * α_M ^ ((k : ℝ) / 2) := by
          have hle : (8 * M / n) ^ ((k : ℝ) / 2) ≤ α_M ^ ((k : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_right (by linarith) hn_pos.le) (by positivity)
          linarith [show (0 : ℝ) ≤ (8 * M / n) ^ ((k : ℝ) / 2) by positivity]
  -- Region B: `2 * M < ℓ' ≤ n / 5`
  have hsum_B : ∑ ℓ' ∈ B, g_term ℓ' ≤ 20 * α_M ^ ((k : ℝ) / 2) := by
    set rB : ℝ := Real.sqrt (4 / 5 : ℝ)
    have hrB_le : rB ≤ 9 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hterm_B : ∀ ℓ' ∈ B, g_term ℓ' ≤ rB ^ ℓ' := by
      intro ℓ' hℓ'
      have hmem := mem_filter.1 hℓ'
      have hℓk : k < ℓ' := (mem_Ioc.1 hmem.1).1
      simp only [g_term, hmem.2.1, ↓reduceIte]
      have hbase := hbase_small ℓ' hℓk
      have hM_lt : M / n < ((ℓ' : ℝ) / n) / 2 := by
        have h2M : 2 * M < (ℓ' : ℝ) := not_le.1 hmem.2.2
        rw [div_div, div_lt_div_iff₀ hn_pos (by positivity)]
        nlinarith only [h2M, hn_pos]
      have hℓn : (ℓ' : ℝ) / n ≤ 1 / 5 := by
        rw [div_le_iff₀ hn_pos]
        have : 5 * ℓ' ≤ n := by omega
        have : 5 * (ℓ' : ℝ) ≤ n := by exact_mod_cast this
        linarith
      have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      have hle45 : Real.exp 1 * ((ℓ' : ℝ) / n) + (23 / 10 : ℝ) * (M / n) ≤ 4 / 5 := by
        have hℓn0 : 0 ≤ (ℓ' : ℝ) / n := by positivity
        nlinarith only [he, Real.exp_pos 1, hM_lt, hℓn, hℓn0]
      calc _ ≤ (4 / 5 : ℝ) ^ ((ℓ' : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) (hbase.trans hle45) (by positivity)
        _ = rB ^ ℓ' := by
            simp only [rB]
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
    set m₀ : ℕ := Nat.ceil (2 * M)
    have hsub_B : B ⊆ Ico m₀ (n + 1) := by
      intro ℓ' hℓ'
      have hmem := mem_filter.1 hℓ'
      have hgt : 2 * M < (ℓ' : ℝ) := not_le.1 hmem.2.2
      have hle_n : ℓ' ≤ n / 2 := (mem_Ioc.1 hmem.1).2
      exact mem_Ico.2 ⟨Nat.ceil_le.2 hgt.le, by omega⟩
    by_cases hm₀ : m₀ ≤ n + 1
    · have hgeom : ∑ ℓ' ∈ Ico m₀ (n + 1), rB ^ ℓ' ≤ 10 * rB ^ m₀ := by
        have h1 := geom_sum_Ico_mul rB hm₀
        have hrB_nn : 0 ≤ rB := Real.sqrt_nonneg _
        have hsum_nn : 0 ≤ ∑ ℓ' ∈ Ico m₀ (n + 1), rB ^ ℓ' :=
          sum_nonneg fun _ _ => pow_nonneg hrB_nn _
        nlinarith only [h1, hrB_le, pow_nonneg hrB_nn (n + 1), hsum_nn]
      have hrB_m₀ : rB ^ m₀ ≤ α_M ^ ((k : ℝ) / 2) := by
        have h1 : rB ^ m₀ ≤ (4 / 5 : ℝ) ^ M := by
          have h2M : 2 * M ≤ (m₀ : ℝ) := Nat.le_ceil _
          rw [show rB = (4 / 5 : ℝ) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        refine h1.trans ?_
        set u : ℝ := n / M
        have hu_pos : 0 < u := by positivity
        have hM_ge_ku : (k : ℝ) * u ≤ M := by
          simp only [u]
          rw [mul_div_assoc', div_le_iff₀ hM_pos]
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_kn 2
          rwa [Real.sq_sqrt (by positivity), sq] at hsq
        have h45_le : (4 / 5 : ℝ) ^ u ≤ (11 / u) ^ ((1 : ℝ) / 2) := by
          have hmul := mul_pow_four_fifths_le hu_pos.le
          have h1' : (4 / 5 : ℝ) ^ u ≤ 11 / u := (le_div_iff₀ hu_pos).2 (by linarith)
          have hle1 : (4 / 5 : ℝ) ^ u ≤ 1 :=
            Real.rpow_le_one (by norm_num) (by norm_num) hu_pos.le
          have h2' : ((4 / 5 : ℝ) ^ u) ^ 2 ≤ 11 / u := by
            calc ((4 / 5 : ℝ) ^ u) ^ 2 ≤ (4 / 5 : ℝ) ^ u := by
                  nlinarith only [hle1, show 0 ≤ (4 / 5 : ℝ) ^ u by positivity]
              _ ≤ 11 / u := h1'
          rw [← Real.sqrt_eq_rpow]
          exact Real.le_sqrt_of_sq_le h2'
        calc (4 / 5 : ℝ) ^ M
            ≤ (4 / 5 : ℝ) ^ ((k : ℝ) * u) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hM_ge_ku
          _ = ((4 / 5 : ℝ) ^ u) ^ (k : ℝ) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
          _ ≤ ((11 / u) ^ ((1 : ℝ) / 2)) ^ (k : ℝ) :=
              Real.rpow_le_rpow (by positivity) h45_le (by positivity)
          _ = α_M ^ ((k : ℝ) / 2) := by
              rw [← Real.rpow_mul (by positivity)]
              have hu_eq : 11 / u = α_M := by
                simp only [u, α_M]; field_simp [hn_pos.ne', hM_pos.ne']
              rw [hu_eq]; congr 1; ring
      calc ∑ ℓ' ∈ B, g_term ℓ'
          ≤ ∑ ℓ' ∈ B, rB ^ ℓ' := sum_le_sum hterm_B
        _ ≤ ∑ ℓ' ∈ Ico m₀ (n + 1), rB ^ ℓ' :=
            sum_le_sum_of_subset_of_nonneg hsub_B fun _ _ _ => by positivity
        _ ≤ 10 * rB ^ m₀ := hgeom
        _ ≤ 20 * α_M ^ ((k : ℝ) / 2) := by
            linarith [show 0 ≤ α_M ^ ((k : ℝ) / 2) by positivity]
    · have hB_empty : B = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro ℓ' hℓ'; have := mem_Ico.1 (hsub_B hℓ'); omega
      rw [hB_empty, sum_empty]; positivity
  -- Region C: `n / 5 < ℓ' ≤ n / 2`
  have hsum_C' : ∑ ℓ' ∈ Cset, g_term ℓ' ≤ (6 * (2 : ℝ) ^ 30) * α_M ^ ((k : ℝ) / 2) := by
    have hcard_C : Cset.card ≤ n :=
      (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
    have hterm_C : ∀ ℓ' ∈ Cset, g_term ℓ' =
      (3 * (n : ℝ)) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / 20)) :=
      fun ℓ' hℓ' => by simp only [g_term, (mem_filter.1 hℓ').2, ↓reduceIte]
    rw [sum_congr rfl hterm_C, sum_const, nsmul_eq_mul]
    have h3r : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 6 := by
      have hsq : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) ≤ 6 ^ 2 := by
        rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith only [hsq, show (0 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) by positivity]
    have hnr : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
    have hpoly : (Cset.card : ℝ) * (3 * (n : ℝ)) ^ (3 / 2 : ℝ) ≤ 6 * (n : ℝ) ^ 3 := by
      rw [Real.mul_rpow (by norm_num) hn_pos.le]
      have hcn : (Cset.card : ℝ) ≤ n := Nat.cast_le.2 hcard_C
      have hprod := mul_le_mul h3r hnr (by positivity) (by norm_num)
      calc (Cset.card : ℝ) * ((3 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ))
          ≤ (n : ℝ) * (6 * (n : ℝ) ^ 2) := mul_le_mul hcn hprod (by positivity) hn_pos.le
        _ = 6 * (n : ℝ) ^ 3 := by ring
    have hdecay : (2 : ℝ) ^ (-((n : ℝ) / 40)) ≤ α_M ^ ((k : ℝ) / 2) := by
      set u : ℝ := n / M
      have hu_gt11 : 11 < u := by simp only [u]; rw [lt_div_iff₀ hM_pos]; linarith
      have hn_ge : (k : ℝ) * u ^ 2 ≤ n := by
        simp only [u]
        have hsq : (k : ℝ) * n ≤ M ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_kn 2
          rwa [Real.sq_sqrt (by positivity)] at this
        rw [div_pow, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hM_pos)]
        nlinarith only [hsq, hM_pos, hn_pos]
      have hstep' : (2 : ℝ) ^ (-(u ^ 2 / 40)) ≤ (11 / u) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.le_sqrt_of_sq_le ?_
        rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul zero_le_two,
          show -(u ^ 2 / 40) * (2 : ℕ) = -(u ^ 2 / 20) by norm_num; ring,
          le_div_iff₀ (by linarith : 0 < u), Real.rpow_def_of_pos two_pos,
          show Real.log 2 * -(u ^ 2 / 20) = -(Real.log 2 * u ^ 2 / 20) by ring,
          Real.exp_neg, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hexp : Real.log 2 * u ^ 2 / 20 ≤ Real.exp (Real.log 2 * u ^ 2 / 20) := by
          linarith [Real.add_one_le_exp (Real.log 2 * u ^ 2 / 20)]
        nlinarith only [hlog2, hexp, hu_gt11]
      calc (2 : ℝ) ^ (-((n : ℝ) / 40))
          ≤ (2 : ℝ) ^ (-((k : ℝ) * u ^ 2 / 40)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = ((2 : ℝ) ^ (-(u ^ 2 / 40))) ^ (k : ℝ) := by
            rw [← Real.rpow_mul zero_le_two]; congr 1; ring
        _ ≤ ((11 / u) ^ ((1 : ℝ) / 2)) ^ (k : ℝ) :=
            Real.rpow_le_rpow (by positivity) hstep' (by positivity)
        _ = α_M ^ ((k : ℝ) / 2) := by
            rw [← Real.rpow_mul (by positivity)]
            have hu_eq : 11 / u = α_M := by
              simp only [u, α_M]; field_simp [hn_pos.ne', hM_pos.ne']
            rw [hu_eq]; congr 1; ring
    have hsplit_2 : (2 : ℝ) ^ (-((n : ℝ) / 20)) =
        (2 : ℝ) ^ (-((n : ℝ) / 40)) * (2 : ℝ) ^ (-((n : ℝ) / 40)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [hsplit_2, ← mul_assoc, ← mul_assoc]
    calc (Cset.card : ℝ) * (3 * (n : ℝ)) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / 40)) *
            (2 : ℝ) ^ (-((n : ℝ) / 40))
        ≤ (6 * ((n : ℝ) ^ 3 * (2 : ℝ) ^ (-((n : ℝ) / 40)))) * α_M ^ ((k : ℝ) / 2) := by
          refine mul_le_mul ?_ hdecay (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_right hpoly
            (by positivity : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) / 40)))
          linarith
      _ ≤ (6 * (2 : ℝ) ^ 30) * α_M ^ ((k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (cube_mul_two_rpow_neg_div_40_le n) (by norm_num))
            (by positivity)
  rw [hsplit_ABC]
  have hα_nn : 0 ≤ α_M ^ ((k : ℝ) / 2) := by positivity
  have hC_tight : 2 * (12 + 20 + 6 * (2 : ℝ) ^ 30) ≤ (2 : ℝ) ^ 34 := by norm_num
  nlinarith only [hsum_A, hsum_B, hsum_C', hα_nn, hC_tight]

/-! ### Theorem `thm:shifted-sym-bias` (sharp form) -/

/-- **Theorem (`thm:shifted-sym-bias`, sharp form matching `SSS-I.tex` L1002 & L1054)**:
there exists an absolute constant `C > 0` such that for all `n ≥ 1`, `k ≥ 1`, every symmetric
`ε`-biased distribution `D_sym` on `BitString n`, every shift `z : BitString n`, and every
symmetric function `f : BitString n → [-1, 1]`,
`|𝔼[f(z · D_sym)] - 𝔼[f(U)]| ≤
  C * ((11 * max |signSum z| √(k n) / n)^(k / 2) + (e^3 n / (2 k))^k * ε)`. -/
theorem shifted_sym_bias :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k : ℕ} {ε : ℝ}, 1 ≤ k → 1 ≤ n →
      ∀ (D_sym : PMF (BitString n)) (z : BitString n) (f : BitString n → ℝ),
        IsSymmetricDist D_sym → IsSmallBias ε D_sym →
        IsSymmetricFun f → (∀ x, |f x| ≤ 1) →
        |∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x - 𝔼 x : BitString n, f x| ≤
          C * ((11 * max |signSum z| (Real.sqrt ((k : ℝ) * n)) / n) ^ ((k : ℝ) / 2) +
            (Real.exp 3 * (n : ℝ) / (2 * k)) ^ k * ε) := by
  classical
  refine ⟨(2 : ℝ) ^ 35, by positivity,
    fun {n k ε} hk1 hn1 D_sym z f hD_sym hD_sb hf_sym hf_bd => ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hε_nn : 0 ≤ ε := (abs_nonneg _).trans (hD_sb {⟨0, hn1⟩} (singleton_nonempty _))
  set s : ℝ := |signSum z|
  set M : ℝ := max s (Real.sqrt ((k : ℝ) * n))
  set α_M : ℝ := 11 * M / n
  set δ : ℝ := (Real.exp 3 * (n : ℝ) / (2 * k)) ^ k * ε
  have htriv_lhs :
      |∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x - 𝔼 x : BitString n, f x| ≤ 2 := by
    have h1 : |∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x| ≤ 1 := by
      calc _ ≤ ∑ x, |(convolve (PMF.pure z) D_sym x).toReal * f x| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ x, (convolve (PMF.pure z) D_sym x).toReal * 1 := by
            refine sum_le_sum fun x _ => ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hf_bd x) ENNReal.toReal_nonneg
        _ = 1 := by simp [sum_toReal]
    have h2 : |𝔼 x : BitString n, f x| ≤ 1 := by
      calc _ ≤ 𝔼 x : BitString n, |f x| := abs_expect_le _ _
        _ ≤ 𝔼 _x : BitString n, (1 : ℝ) := expect_le_expect fun x _ => hf_bd x
        _ = 1 := expect_const univ_nonempty 1
    linarith [(abs_sub _ _).trans (add_le_add h1 h2)]
  -- Trivial regime: `α_M ≥ 1` or `δ ≥ 1`
  by_cases htriv : 1 ≤ α_M ∨ 1 ≤ δ
  · rcases htriv with hα1 | hδ1
    · have hpow1 : (1 : ℝ) ≤ α_M ^ ((k : ℝ) / 2) := Real.one_le_rpow hα1 (by positivity)
      have hδ0 : 0 ≤ δ := by positivity
      calc _ ≤ 2 := htriv_lhs
        _ ≤ (2 : ℝ) ^ 35 * (α_M ^ ((k : ℝ) / 2) + δ) := by
          nlinarith only [hpow1, hδ0, show (2 : ℝ) ≤ (2 : ℝ) ^ 35 by norm_num]
    · have hpow0 : 0 ≤ α_M ^ ((k : ℝ) / 2) := by positivity
      calc _ ≤ 2 := htriv_lhs
        _ ≤ (2 : ℝ) ^ 35 * (α_M ^ ((k : ℝ) / 2) + δ) := by
          nlinarith only [hpow0, hδ1, show (2 : ℝ) ≤ (2 : ℝ) ^ 35 by norm_num]
  -- Non-trivial regime: `11 * M < n` (so `121 * k < n`) and `δ < 1`
  push Not at htriv
  obtain ⟨hα_lt1, hδ_lt1⟩ := htriv
  have h11M : 11 * M < n := (div_lt_one hn_pos).1 hα_lt1
  have h11kn : 11 * Real.sqrt ((k : ℝ) * n) < n :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) h11M
  have h121k : 121 * k < n := by
    have hsq : (11 * Real.sqrt ((k : ℝ) * n)) ^ 2 < (n : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h11kn (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have h1 : 121 * (k : ℝ) < n := by nlinarith only [hsq, hn_pos]
    exact_mod_cast h1
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set t : ℝ := Real.sqrt ((k : ℝ) * (n : ℝ) ^ 2 / (Real.exp 1 * M))
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht_sq : t ^ 2 = (k : ℝ) * (n : ℝ) ^ 2 / (Real.exp 1 * M) := Real.sq_sqrt (by positivity)
  let G : Set (BitString n) := {x | |signSum x| ≤ t}
  set Z := convolve (PMF.pure z) D_sym
  have hZ_sb : IsSmallBias ε Z := by
    simp only [Z]
    rw [convolve_comm]
    exact IsSmallBias.convolve_left hD_sb (PMF.pure z)
  let S_ends : Finset (Finset (Fin n)) := univ.filter fun S => #S ≤ k ∨ n - k ≤ #S
  let S_mid : Finset (Finset (Fin n)) := univ.filter fun S => k < #S ∧ #S < n - k
  let f_ends : BitString n → ℝ := fun x => ∑ S ∈ S_ends, fourierCoeff f S * chi ℝ S x
  let f_mid : BitString n → ℝ := fun x => ∑ S ∈ S_mid, fourierCoeff f S * chi ℝ S x
  have hf_split (x : BitString n) : f x = f_ends x + f_mid x := by
    have hf_exp := (sum_fourierCoeff_mul_chi f x).symm
    rw [hf_exp]
    have hdisj : Disjoint S_ends S_mid := disjoint_left.2 fun S h1 h2 => by
      have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
    have hunion : S_ends ∪ S_mid = univ := by
      ext S; simp only [S_ends, S_mid, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
    rw [← sum_union hdisj, hunion]
  -- Bound `∑_{S ∈ S_ends} |f̂(S)| ≤ 2 * (e * n / k)^(k / 2)`
  have hL1_ends : ∑ S ∈ S_ends, |fourierCoeff f S| ≤
      2 * (Real.exp 1 * (n : ℝ) / k) ^ ((k : ℝ) / 2) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt S_ends (fun S => |fourierCoeff f S|)
      (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, sq_abs] at hcs
    have hparseval : ∑ S ∈ S_ends, fourierCoeff f S ^ 2 ≤ 1 := by
      calc ∑ S ∈ S_ends, fourierCoeff f S ^ 2
          ≤ ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = 𝔼 x : BitString n, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
        _ ≤ 𝔼 _x : BitString n, (1 : ℝ) := expect_le_expect fun x _ => by
            rw [← sq_abs]; nlinarith only [hf_bd x, abs_nonneg (f x)]
        _ = 1 := expect_const univ_nonempty 1
    have hcard_ends : (#S_ends : ℝ) ≤ 2 * (Real.exp 1 * (n : ℝ) / k) ^ k := by
      have hsub : S_ends ⊆ (univ.filter fun S : Finset (Fin n) => #S ≤ k) ∪
          (univ.filter fun S : Finset (Fin n) => n - k ≤ #S) := by
        intro S hS; simp only [S_ends, mem_union, mem_filter, mem_univ, true_and] at hS ⊢; exact hS
      have hcard_low : #(univ.filter fun S : Finset (Fin n) => #S ≤ k) =
          ∑ ℓ ∈ range (k + 1), n.choose ℓ := by
        have hbi : (univ.filter fun S : Finset (Fin n) => #S ≤ k) =
            (range (k + 1)).biUnion (fun ℓ => (univ : Finset (Fin n)).powersetCard ℓ) := by
          ext S
          simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard]
          exact ⟨fun h => ⟨#S, Nat.lt_succ_of_le h, subset_univ _, rfl⟩,
            fun ⟨ℓ, hℓ, _, hc⟩ => hc ▸ Nat.le_of_lt_succ hℓ⟩
        rw [hbi, card_biUnion (fun i _ j _ hij => disjoint_left.2 fun S h1 h2 =>
          hij ((mem_powersetCard.1 h1).2.symm.trans (mem_powersetCard.1 h2).2))]
        refine sum_congr rfl fun ℓ _ => ?_
        rw [card_powersetCard, card_univ, Fintype.card_fin]
      have hcard_high : #(univ.filter fun S : Finset (Fin n) => n - k ≤ #S) =
          #(univ.filter fun S : Finset (Fin n) => #S ≤ k) := by
        refine card_bij (fun S _ => Sᶜ) (fun S hS => ?_) (fun S₁ _ S₂ _ h => compl_inj_iff.1 h)
          (fun T hT => ⟨Tᶜ, mem_filter.2 ⟨mem_univ _, by
            rw [card_compl, Fintype.card_fin]; have := (mem_filter.1 hT).2; omega⟩, compl_compl T⟩)
        rw [mem_filter] at hS ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [card_compl, Fintype.card_fin]; omega
      have hnat : #S_ends ≤ 2 * ∑ ℓ ∈ range (k + 1), n.choose ℓ := by
        calc #S_ends ≤ #((univ.filter fun S : Finset (Fin n) => #S ≤ k) ∪
              (univ.filter fun S : Finset (Fin n) => n - k ≤ #S)) := card_le_card hsub
          _ ≤ #(univ.filter fun S : Finset (Fin n) => #S ≤ k) +
              #(univ.filter fun S : Finset (Fin n) => n - k ≤ #S) := card_union_le _ _
          _ = 2 * ∑ ℓ ∈ range (k + 1), n.choose ℓ := by rw [hcard_high, hcard_low]; omega
      have hsum_le := sum_choose_le_exp_div_pow (n := n) (k := k) hk1 (by omega)
      have hcast : (#S_ends : ℝ) ≤ 2 * ∑ ℓ ∈ range (k + 1), (n.choose ℓ : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hsqrt_card : Real.sqrt (#S_ends : ℝ) ≤ 2 * (Real.exp 1 * (n : ℝ) / k) ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, ← Real.rpow_natCast ((Real.exp 1 * (n : ℝ) / k) ^ ((k : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity), show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by norm_num,
        Real.rpow_natCast]
      have : (0 : ℝ) ≤ (Real.exp 1 * (n : ℝ) / k) ^ k := by positivity
      linarith
    calc ∑ S ∈ S_ends, |fourierCoeff f S|
        ≤ Real.sqrt (∑ S ∈ S_ends, fourierCoeff f S ^ 2) * Real.sqrt (#S_ends : ℝ) := by
          simpa using hcs
      _ ≤ 1 * (2 * (Real.exp 1 * (n : ℝ) / k) ^ ((k : ℝ) / 2)) :=
          mul_le_mul (Real.sqrt_le_one.2 hparseval) hsqrt_card (Real.sqrt_nonneg _) zero_le_one
      _ = 2 * (Real.exp 1 * (n : ℝ) / k) ^ ((k : ℝ) / 2) := one_mul _
  -- Step 1: `|𝔼[f_ends(Z)] - 𝔼[f]| ≤ 2 * δ`
  have hf_ends_mean : |∑ x, (Z x).toReal * f_ends x - 𝔼 x : BitString n, f x| ≤ 2 * δ := by
    have hsum_eq : ∑ x, (Z x).toReal * f_ends x = ∑ S ∈ S_ends, fourierCoeff f S * bias Z S := by
      simp only [f_ends, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [bias, mul_sum]
      refine sum_congr rfl fun x _ => by ring
    have h0_mem : (∅ : Finset (Fin n)) ∈ S_ends := by simp [S_ends]
    rw [hsum_eq, ← add_sum_erase _ _ h0_mem, fourierCoeff_empty, bias_empty, mul_one,
      add_sub_cancel_left]
    calc |∑ S ∈ S_ends.erase ∅, fourierCoeff f S * bias Z S|
        ≤ ∑ S ∈ S_ends.erase ∅, |fourierCoeff f S * bias Z S| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ S_ends.erase ∅, |fourierCoeff f S| * ε := by
          refine sum_le_sum fun S hS => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hZ_sb S (nonempty_iff_ne_empty.2 (ne_of_mem_erase hS))) (abs_nonneg _)
      _ ≤ (∑ S ∈ S_ends, |fourierCoeff f S|) * ε := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun _ _ _ => abs_nonneg _) hε_nn
      _ ≤ (2 * (Real.exp 1 * (n : ℝ) / k) ^ ((k : ℝ) / 2)) * ε :=
          mul_le_mul_of_nonneg_right hL1_ends hε_nn
      _ ≤ 2 * δ := by
          simp only [δ]
          have h1 : (Real.exp 1 * (n : ℝ) / k) ^ ((k : ℝ) / 2) ≤
              (Real.exp 3 * (n : ℝ) / (2 * k)) ^ k := by
            have hbase_ge1 : (1 : ℝ) ≤ Real.exp 1 * (n : ℝ) / k := by
              rw [one_le_div hk_pos]
              have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have hkn : (k : ℝ) ≤ n := Nat.cast_le.2 (by omega)
              nlinarith only [he1, hkn, hk_pos]
            have hbase_le : Real.exp 1 * (n : ℝ) / k ≤ Real.exp 3 * (n : ℝ) / (2 * k) := by
              have h2e : 2 * Real.exp 1 ≤ Real.exp 3 := by
                rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.exp_add]
                have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
                nlinarith only [he2, Real.exp_pos 1]
              rw [div_le_div_iff₀ hk_pos (by positivity)]
              have hnk : (0 : ℝ) < (n : ℝ) * k := by positivity
              nlinarith only [h2e, hnk]
            calc (Real.exp 1 * (n : ℝ) / k) ^ ((k : ℝ) / 2)
                ≤ (Real.exp 1 * (n : ℝ) / k) ^ (k : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hbase_ge1 (by linarith)
              _ = (Real.exp 1 * (n : ℝ) / k) ^ k := Real.rpow_natCast _ k
              _ ≤ (Real.exp 3 * (n : ℝ) / (2 * k)) ^ k :=
                pow_le_pow_left₀ (by positivity) hbase_le k
          nlinarith only [h1, hε_nn]
  -- Step 2: `𝔼[f_ends(Z)^2] ≤ 5`
  have hf_ends_sq : ∑ x, (Z x).toReal * f_ends x ^ 2 ≤ 5 := by
    have hexpand : ∑ x, (Z x).toReal * f_ends x ^ 2 =
        ∑ S ∈ S_ends, ∑ T ∈ S_ends,
          fourierCoeff f S * fourierCoeff f T * bias Z (symmDiff S T) := by
      have hsq (x : BitString n) : f_ends x ^ 2 =
          ∑ S ∈ S_ends, ∑ T ∈ S_ends,
            fourierCoeff f S * fourierCoeff f T * chi ℝ (symmDiff S T) x := by
        rw [sq, sum_mul_sum]
        refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
        rw [← chi_mul_chi]; ring
      simp_rw [hsq, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rw [bias, mul_sum]
      refine sum_congr rfl fun x _ => by ring
    rw [hexpand]
    have hsplit : ∑ S ∈ S_ends, ∑ T ∈ S_ends,
        fourierCoeff f S * fourierCoeff f T * bias Z (symmDiff S T) ≤
        (∑ S ∈ S_ends, fourierCoeff f S ^ 2) + (∑ S ∈ S_ends, |fourierCoeff f S|) ^ 2 * ε := by
      have hsq_L1 : (∑ S ∈ S_ends, |fourierCoeff f S|) ^ 2 * ε =
          ∑ S ∈ S_ends, ∑ T ∈ S_ends, |fourierCoeff f S| * |fourierCoeff f T| * ε := by
        rw [sq, sum_mul_sum, sum_mul]
        refine sum_congr rfl fun S _ => by rw [sum_mul]
      rw [hsq_L1, ← sum_add_distrib]
      refine sum_le_sum fun S hS => ?_
      rw [← add_sum_erase _ _ hS, symmDiff_self, bot_eq_empty, bias_empty, mul_one, ← sq]
      have hnonneg : 0 ≤ |fourierCoeff f S| * |fourierCoeff f S| * ε := by positivity
      rw [← add_sum_erase _ _ hS]
      refine add_le_add le_rfl ?_
      refine le_trans ?_ (le_add_of_nonneg_left hnonneg)
      refine sum_le_sum fun T hT => ?_
      have hne : symmDiff S T ≠ ∅ := by
        intro h0; exact (ne_of_mem_erase hT)
          (symmDiff_eq_bot.1 (by simpa [bot_eq_empty] using h0)).symm
      calc fourierCoeff f S * fourierCoeff f T * bias Z (symmDiff S T)
          ≤ |fourierCoeff f S * fourierCoeff f T * bias Z (symmDiff S T)| := le_abs_self _
        _ = |fourierCoeff f S| * |fourierCoeff f T| * |bias Z (symmDiff S T)| := by
          rw [abs_mul, abs_mul]
        _ ≤ |fourierCoeff f S| * |fourierCoeff f T| * ε :=
            mul_le_mul_of_nonneg_left (hZ_sb _ (nonempty_iff_ne_empty.2 hne)) (by positivity)
    have hparseval : ∑ S ∈ S_ends, fourierCoeff f S ^ 2 ≤ 1 := by
      calc _ ≤ ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = 𝔼 x : BitString n, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
        _ ≤ 𝔼 _x : BitString n, (1 : ℝ) := expect_le_expect fun x _ => by
            rw [← sq_abs]; nlinarith only [hf_bd x, abs_nonneg (f x)]
        _ = 1 := expect_const univ_nonempty 1
    have hL1_sq : (∑ S ∈ S_ends, |fourierCoeff f S|) ^ 2 * ε ≤ 4 * δ := by
      have h1 : (∑ S ∈ S_ends, |fourierCoeff f S|) ^ 2 ≤ 4 * (Real.exp 1 * (n : ℝ) / k) ^ k := by
        calc _ ≤ (2 * (Real.exp 1 * (n : ℝ) / k) ^ ((k : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hL1_ends 2
          _ = 4 * ((Real.exp 1 * (n : ℝ) / k) ^ ((k : ℝ) / 2)) ^ (2 : ℕ) := by ring
          _ = 4 * (Real.exp 1 * (n : ℝ) / k) ^ k := by
              rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
                show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by norm_num, Real.rpow_natCast]
      have h2 : (Real.exp 1 * (n : ℝ) / k) ^ k ≤ (Real.exp 3 * (n : ℝ) / (2 * k)) ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        have h2e : 2 * Real.exp 1 ≤ Real.exp 3 := by
          rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.exp_add]
          have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          nlinarith only [he2, Real.exp_pos 1]
        rw [div_le_div_iff₀ hk_pos (by positivity)]
        have hnk : (0 : ℝ) < (n : ℝ) * k := by positivity
        nlinarith only [h2e, hnk]
      simp only [δ]
      calc (∑ S ∈ S_ends, |fourierCoeff f S|) ^ 2 * ε
          ≤ (4 * (Real.exp 1 * (n : ℝ) / k) ^ k) * ε := mul_le_mul_of_nonneg_right h1 hε_nn
        _ ≤ (4 * (Real.exp 3 * (n : ℝ) / (2 * k)) ^ k) * ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hε_nn
        _ = 4 * ((Real.exp 3 * (n : ℝ) / (2 * k)) ^ k * ε) := by ring
    linarith
  have hZ_apply (g : BitString n → ℝ) :
      ∑ x, (Z x).toReal * g x = ∑ y, (D_sym y).toReal * g (z + y) := by
    have hconv : Z = D_sym.map (fun y => z + y) := by
      simp only [Z, convolve, PMF.pure_bind]
    rw [hconv]
    exact sum_map_mul D_sym (fun y => z + y) g
  -- Step 3: Split expectation by `D_sym ∈ G` vs `D_sym ∉ G`
  have hmain_split :
      |∑ x, (Z x).toReal * f x - 𝔼 x : BitString n, f x| ≤
        |∑ y, (D_sym y).toReal * (if y ∈ G then f_mid (z + y) else 0)| +
        4 * Real.sqrt (D_sym.toOuterMeasure Gᶜ).toReal + 2 * δ := by
    rw [hZ_apply f]
    have hsplit1 : ∑ y, (D_sym y).toReal * f (z + y) - 𝔼 x : BitString n, f x =
        (∑ y, (D_sym y).toReal * (if y ∈ G then f_mid (z + y) else 0)) +
        (∑ y, (D_sym y).toReal * f_ends (z + y) - 𝔼 x : BitString n, f x) -
        (∑ y, (D_sym y).toReal * (if y ∈ Gᶜ then f_ends (z + y) else 0)) +
        (∑ y, (D_sym y).toReal * (if y ∈ Gᶜ then f (z + y) else 0)) := by
      have h1 : ∑ y, (D_sym y).toReal * f (z + y) =
          (∑ y, (D_sym y).toReal * (if y ∈ G then f_mid (z + y) else 0)) +
          (∑ y, (D_sym y).toReal * f_ends (z + y)) -
          (∑ y, (D_sym y).toReal * (if y ∈ Gᶜ then f_ends (z + y) else 0)) +
          (∑ y, (D_sym y).toReal * (if y ∈ Gᶜ then f (z + y) else 0)) := by
        rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ G
        · have hnot : y ∉ Gᶜ := fun hc => hc hy
          simp only [hy, hnot, ↓reduceIte, mul_zero, sub_zero, add_zero, hf_split (z + y)]
          ring
        · have hmem : y ∈ Gᶜ := hy
          simp only [hy, hmem, ↓reduceIte, mul_zero, zero_add]
          ring
      linarith
    rw [hsplit1]
    have hcs_ends : |∑ y, (D_sym y).toReal * (if y ∈ Gᶜ then f_ends (z + y) else 0)| ≤
        Real.sqrt 5 * Real.sqrt (D_sym.toOuterMeasure Gᶜ).toReal := by
      calc |∑ y, (D_sym y).toReal * (if y ∈ Gᶜ then f_ends (z + y) else 0)|
          ≤ ∑ y, (Real.sqrt (D_sym y).toReal * |f_ends (z + y)|) *
              (if y ∈ Gᶜ then Real.sqrt (D_sym y).toReal else 0) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
            by_cases hy : y ∈ Gᶜ
            · simp only [hy, ↓reduceIte, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              rw [mul_right_comm, Real.mul_self_sqrt ENNReal.toReal_nonneg]
            · simp [hy]
        _ ≤ Real.sqrt (∑ y, (Real.sqrt (D_sym y).toReal * |f_ends (z + y)|) ^ 2) *
              Real.sqrt (∑ y, (if y ∈ Gᶜ then Real.sqrt (D_sym y).toReal else 0) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ = Real.sqrt (∑ x, (Z x).toReal * f_ends x ^ 2) *
              Real.sqrt (D_sym.toOuterMeasure Gᶜ).toReal := by
            rw [hZ_apply (fun x => f_ends x ^ 2), toOuterMeasure_apply_toReal]
            congr 2
            · refine sum_congr rfl fun y _ => by
                rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
            · refine sum_congr rfl fun y _ => by
                split_ifs <;> simp [Real.sq_sqrt ENNReal.toReal_nonneg]
        _ ≤ Real.sqrt 5 * Real.sqrt (D_sym.toOuterMeasure Gᶜ).toReal :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf_ends_sq) (Real.sqrt_nonneg _)
    have hbd_out : |∑ y, (D_sym y).toReal * (if y ∈ Gᶜ then f (z + y) else 0)| ≤
        Real.sqrt (D_sym.toOuterMeasure Gᶜ).toReal := by
      have h1 : |∑ y, (D_sym y).toReal * (if y ∈ Gᶜ then f (z + y) else 0)| ≤
          (D_sym.toOuterMeasure Gᶜ).toReal := by
        rw [toOuterMeasure_apply_toReal]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        by_cases hy : y ∈ Gᶜ
        · simp only [hy, ↓reduceIte, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hf_bd _)
        · simp [hy]
      have hle1 : (D_sym.toOuterMeasure Gᶜ).toReal ≤ 1 := by
        rw [toOuterMeasure_apply_toReal]
        refine (sum_le_sum fun y _ => ?_).trans (sum_toReal D_sym).le
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      exact h1.trans (Real.le_sqrt_of_sq_le (by
        nlinarith only [hle1, ENNReal.toReal_nonneg (a := D_sym.toOuterMeasure Gᶜ)]))
    have hsqrt5 : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [← hZ_apply f_ends]
    have htri := abs_add_le
      ((∑ y, (D_sym y).toReal * (if y ∈ G then f_mid (z + y) else 0)) +
        (∑ x, (Z x).toReal * f_ends x - 𝔼 x : BitString n, f x) -
        (∑ y, (D_sym y).toReal * (if y ∈ Gᶜ then f_ends (z + y) else 0)))
      (∑ y, (D_sym y).toReal * (if y ∈ Gᶜ then f (z + y) else 0))
    have htri2 := abs_sub
      ((∑ y, (D_sym y).toReal * (if y ∈ G then f_mid (z + y) else 0)) +
        (∑ x, (Z x).toReal * f_ends x - 𝔼 x : BitString n, f x))
      (∑ y, (D_sym y).toReal * (if y ∈ Gᶜ then f_ends (z + y) else 0))
    have htri3 := abs_add_le
      (∑ y, (D_sym y).toReal * (if y ∈ G then f_mid (z + y) else 0))
      (∑ x, (Z x).toReal * f_ends x - 𝔼 x : BitString n, f x)
    nlinarith only [htri, htri2, htri3, hf_ends_mean, hcs_ends, hbd_out, hsqrt5,
      Real.sqrt_nonneg (D_sym.toOuterMeasure Gᶜ).toReal]
  have htail_clean : (D_sym.toOuterMeasure Gᶜ).toReal ≤ 3 * (2 * M / n) ^ k :=
    shifted_sym_tail_bound hk1 hn1 hM_pos ht_pos ht_sq hD_sb hδ_lt1
  have hmid_bound :
      |∑ y, (D_sym y).toReal * (if y ∈ G then f_mid (z + y) else 0)| ≤
        (2 : ℝ) ^ 34 * α_M ^ ((k : ℝ) / 2) :=
    shifted_sym_mid_bound hk1 hn1 h121k hM_pos h11M hD_sym hf_sym hf_bd
      (le_max_left _ _) (le_max_right _ _) rfl
  -- Combine `hmain_split`, `hmid_bound`, and `htail_clean`
  have hsqrt_tail : 4 * Real.sqrt (D_sym.toOuterMeasure Gᶜ).toReal ≤ 8 * α_M ^ ((k : ℝ) / 2) := by
    have h1 : Real.sqrt (D_sym.toOuterMeasure Gᶜ).toReal ≤ 2 * (2 * M / n) ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, ← Real.rpow_natCast ((2 * M / n) ^ ((k : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity), show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by norm_num,
        Real.rpow_natCast]
      have : (0 : ℝ) ≤ (2 * M / n) ^ k := by positivity
      linarith
    have h2 : (2 * M / n) ^ ((k : ℝ) / 2) ≤ α_M ^ ((k : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
        (by positivity)
    linarith
  have hα_nn : 0 ≤ α_M ^ ((k : ℝ) / 2) := by positivity
  have hδ_nn : 0 ≤ δ := by positivity
  linarith [hmain_split, hmid_bound, hsqrt_tail]

end Papers.arxiv_2405_13143
