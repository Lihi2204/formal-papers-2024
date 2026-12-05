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

public import Papers.arxiv_2405_13143.ShiftedSymmetric
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to Literal `thm:shifted-sym-bias`, Special Cases, XOR of Symmetric Distributions,
and Lower Bound

This module formalizes:
- `shifted_sym_bias_odd_k1_counterexample`: counterexample to the literal `k / 2` exponent on `ε`
  in `thm:shifted-sym-bias` (L975) at `k = 1` for every `C > 0`.
- `shifted_sym_bias_special` (`thm:shifted-sym-bias-special`),
  `cor_shifted_sym_bias_special` (`cor:shifted-sym-bias-special`), and
  `sym_xor_sym_fools_any` (`thm:sym-xor-sym-fools-any`).
- `shifted_sym_bias_lb` (`claim:shifted-sym-bias-lb`) using the odd modulus `M = 2 m - 1`.
-/

public section

namespace Papers.arxiv_2405_13143

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators Cslib.Probability.PMF

/-- **Counterexample to the literal `k / 2` exponent on `ε` in `thm:shifted-sym-bias` (L975)**:
at `k = 1`, for EVERY constant `C > 0`, taking the symmetric mixture
`D_sym = (1 / 2) N_p + (1 / 2) N_{-p}` (which is `p^2`-biased) and a shift `z` with
`signSum z ≈ α n` (`p = 10 / (α √n)`), the symmetric test `f(x) = decide (|signSum x| ≥ 5 √n)`
achieves advantage `≥ 1 / 2`, while `C * ((11 max(|signSum z|, √n) / n)^(1/2) +
  (e^3 n / 2)^(1/2) * p^2) < 1 / 2`. -/
theorem shifted_sym_bias_odd_k1_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ (n : ℕ) (_hn : 1 ≤ n) (ε : ℝ) (D_sym : PMF (BitString n)) (z : BitString n)
      (f : BitString n → ℝ),
      IsSymmetricDist D_sym ∧ IsSmallBias ε D_sym ∧ IsSymmetricFun f ∧ (∀ x, |f x| ≤ 1) ∧
      C * ((11 * max |signSum z| (Real.sqrt ((1 : ℕ) * (n : ℝ))) / n) ^ ((1 : ℝ) / 2) +
        (Real.exp 3 * (n : ℝ) / (2 * (1 : ℕ))) ^ ((1 : ℝ) / 2) * ε) <
      |∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x - 𝔼 x : BitString n, f x| := by
  classical
  -- Choose `A : ℕ` so `11 / A` makes `C * √(11 / A) < 1 / 4`, then `n = 2 * A * m` huge
  set A : ℕ := max 20 (Nat.ceil (400 * (C + 1) ^ 2))
  have hA_ge20 : 20 ≤ A := le_max_left _ _
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.2 (by omega)
  have hC_A : C * Real.sqrt (11 / (A : ℝ)) < 1 / 4 := by
    have hA_big : 400 * (C + 1) ^ 2 ≤ (A : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
    have h1 : 11 / (A : ℝ) < (1 / (4 * C)) ^ 2 := by
      rw [div_pow, one_pow, div_lt_div_iff₀ hA_pos (by positivity)]
      nlinarith
    have h2 : Real.sqrt (11 / (A : ℝ)) < 1 / (4 * C) := by
      rw [Real.sqrt_lt' (by positivity)]; exact h1
    calc C * Real.sqrt (11 / (A : ℝ)) < C * (1 / (4 * C)) := mul_lt_mul_of_pos_left h2 hC
      _ = 1 / 4 := by field_simp [hC.ne']
  -- Choose `m` huge so `n = 2 * A * m` makes `p = 10 * A / √n ≤ 1 / 2` and `C * √(e^3 n / 2) * p^2
  -- < 1 / 4`
  set B_const : ℝ := 10000 * (C + 1) ^ 2 * (A : ℝ) ^ 4 * Real.exp 3
  set m : ℕ := max 100 (Nat.ceil B_const)
  set n : ℕ := 2 * A * m
  have hn_pos_nat : 1 ≤ n := by
    have : 100 ≤ m := le_max_left _ _; dsimp only [n]; nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos_nat
  have hn_ge_B : B_const ≤ (n : ℝ) := by
    have h1 : B_const ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
    have h2 : (m : ℝ) ≤ (n : ℝ) := by
      have : m ≤ n := by dsimp only [n]; nlinarith
      exact_mod_cast this
    linarith
  set p : ℝ := 10 * (A : ℝ) / Real.sqrt n
  have hp_pos : 0 < p := by positivity
  have hp_le_half : p ≤ 1 / 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hn_pos)]
    have hsq : (20 * (A : ℝ)) ^ 2 ≤ n := by
      have he3 : (1 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
      have hB : 400 * (A : ℝ) ^ 2 ≤ B_const := by
        simp only [B_const]
        have hA2_1 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith only [hA1]
        have hA2 : (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 4 := by nlinarith only [hA2_1, sq_nonneg (A : ℝ)]
        have hC1 : (1 : ℝ) ≤ (C + 1) ^ 2 := by nlinarith only [hC]
        have hA4_nn : 0 ≤ (A : ℝ) ^ 4 := by positivity
        calc 400 * (A : ℝ) ^ 2 ≤ 10000 * (A : ℝ) ^ 4 := by nlinarith only [hA2, hA4_nn]
          _ = 10000 * 1 * (A : ℝ) ^ 4 * 1 := by ring
          _ ≤ 10000 * (C + 1) ^ 2 * (A : ℝ) ^ 4 * Real.exp 3 := by gcongr
      linarith
    have hsqrt : 20 * (A : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hsq
    linarith
  -- Construct `D_sym = (1/2) * noiseDist p + (1/2) * noiseDist (-p)`
  let Npos : PMF (BitString n) := noiseDist (Fin n) p (by linarith) (by linarith)
  let Nneg : PMF (BitString n) := noiseDist (Fin n) (-p) (by linarith) (by linarith)
  let D_sym : PMF (BitString n) :=
    (uniformOfFintype Bool).bind fun b => if b then Npos else Nneg
  have hD_apply (x : BitString n) :
      (D_sym x).toReal = ((Npos x).toReal + (Nneg x).toReal) / 2 := by
    simp only [D_sym, bind_apply_toReal, Fintype.sum_bool, uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    ring
  have hD_sym : IsSymmetricDist D_sym := by
    intro x y hxy
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
    rw [hD_apply, hD_apply]
    have h1 := isSymmetricDist_noiseDist n p (by linarith) (by linarith) x y hxy
    have h2 := isSymmetricDist_noiseDist n (-p) (by linarith) (by linarith) x y hxy
    rw [h1, h2]
  have hD_bias (S : Finset (Fin n)) :
      bias D_sym S = (p ^ #S + (-p) ^ #S) / 2 := by
    rw [bias]
    simp_rw [hD_apply]
    have hsplit : ∑ x, ((Npos x).toReal + (Nneg x).toReal) / 2 * chi ℝ S x =
        ((∑ x, (Npos x).toReal * chi ℝ S x) + (∑ x, (Nneg x).toReal * chi ℝ S x)) / 2 := by
      rw [← sum_add_distrib, sum_div]; refine sum_congr rfl fun x _ => by ring
    rw [hsplit]
    change (bias Npos S + bias Nneg S) / 2 = _
    rw [bias_noiseDist, bias_noiseDist]
  have hD_sb : IsSmallBias (p ^ 2) D_sym := by
    intro S hS
    rw [hD_bias]
    rcases Nat.even_or_odd #S with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr1 : 1 ≤ r := by have := card_pos.2 hS; omega
      rw [hr, ← two_mul, neg_pow, show (-1 : ℝ) ^ (2 * r) = 1 by rw [pow_mul]; norm_num, one_mul,
        show (p ^ (2 * r) + p ^ (2 * r)) / 2 = p ^ (2 * r) by ring, abs_of_nonneg (by positivity)]
      exact pow_le_pow_of_le_one hp_pos.le (by linarith) (by omega)
    · rw [hr, neg_pow, show (-1 : ℝ) ^ (2 * r + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
        show (p ^ (2 * r + 1) + -1 * p ^ (2 * r + 1)) / 2 = 0 by ring, abs_zero]
      positivity
  -- Construct `z : BitString n` with weight `(A - 1) * m`, so `signSum z = 2 * m = n / A`!
  let z : BitString n := fun i => decide (i.1 < (A - 1) * m)
  have hz_wt : weight z = (A - 1) * m := by
    simp only [weight, z, decide_eq_true_eq]
    have hlt : (A - 1) * m ≤ n := by
      have : (A - 1) * m ≤ 2 * A * m := Nat.mul_le_mul_right m (by omega)
      simpa [n] using this
    have hbij : #(univ.filter fun i : Fin n => i.1 < (A - 1) * m) = #(range ((A - 1) * m)) := by
      refine card_bij (fun i _ => i.1) (fun i hi => mem_range.2 (mem_filter.1 hi).2)
        (fun i₁ _ i₂ _ h => Fin.ext h)
        (fun a ha => ⟨⟨a, lt_of_lt_of_le (mem_range.1 ha) hlt⟩,
          mem_filter.2 ⟨mem_univ _, mem_range.1 ha⟩, rfl⟩)
    rw [hbij, card_range]
  have hz_sign : signSum z = (n : ℝ) / A := by
    rw [signSum_fin z, hz_wt]
    have hA1 : 1 ≤ A := by omega
    have hsub : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hA1
    have hn_eq : (n : ℝ) = 2 * (A : ℝ) * m := by simp [n]
    rw [hn_eq, Nat.cast_mul, hsub]
    field_simp [hA_pos.ne']; ring
  -- Symmetric test `f(x) = if 5 √n ≤ |signSum x| then 1 else 0`
  let f : BitString n → ℝ := fun x => if 5 * Real.sqrt n ≤ |signSum x| then 1 else 0
  have hf_sym : IsSymmetricFun f := fun x y hxy => by simp [f, signSum_fin, hxy]
  have hf_bd : ∀ x, |f x| ≤ 1 := fun x => by simp only [f]; split_ifs <;> norm_num
  refine ⟨n, hn_pos_nat, p ^ 2, D_sym, z, f, hD_sym, hD_sb, hf_sym, hf_bd, ?_⟩
  -- Under uniform `U`: `𝔼[f(U)] ≤ 1 / 25` by Markov on `(signSum U)^2`
  have hU_f : 𝔼 x : BitString n, f x ≤ 1 / 25 := by
    have hU_sq : 𝔼 x : BitString n, signSum x ^ 2 = n := by
      simp_rw [signSum_eq_sum, sq, sum_mul_sum]
      rw [expect_sum_comm]
      have hinner (i : Fin n) : ∑ j : Fin n, 𝔼 x : BitString n, signVal (x i) * signVal (x j) =
        1 := by
        rw [sum_eq_single i]
        · have h1 (x : BitString n) : signVal (x i) * signVal (x i) = 1 := by
            cases x i <;> norm_num [signVal]
          simp_rw [h1, expect_const univ_nonempty (1 : ℝ)]
        · intro j _ hji
          have hchi (x : BitString n) : signVal (x i) * signVal (x j) =
            chi ℝ ({i, j} : Finset (Fin n)) x := by
            rw [chi_eq_prod_signVal, prod_pair hji.symm]
          simp_rw [hchi, expect_chi]
          simp only [(insert_nonempty i {j}).ne_empty, ↓reduceIte]
        · intro hi; exact absurd (mem_univ i) hi
      simp_rw [expect_sum_comm, hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    have hle : 25 * (n : ℝ) * 𝔼 x : BitString n, f x ≤ 𝔼 x : BitString n, signSum x ^ 2 := by
      rw [mul_expect]
      refine expect_le_expect fun x _ => ?_
      simp only [f]
      split_ifs with h5
      · rw [mul_one, ← sq_abs]
        calc 25 * (n : ℝ) = (5 * Real.sqrt n) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
          _ ≤ |signSum x| ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      · rw [mul_zero]; exact sq_nonneg _
    rw [hU_sq] at hle
    have : 𝔼 x : BitString n, f x ≤ (n : ℝ) / (25 * n) := (le_div_iff₀' (by positivity)).2 hle
    have : (n : ℝ) / (25 * n) = 1 / 25 := by field_simp [hn_pos.ne']
    linarith
  -- Under `z · N_q` (for `q = p` or `q = -p`), `𝔼[signSum] = q * (n / A) = ±10 √n`, variance `≤ n`,
  -- so `Pr[|signSum| < 5 √n] ≤ 1 / 25`, hence `𝔼[f(z · N_q)] ≥ 24 / 25`!
  have hNoise_f (q : ℝ) (hq0 : -1 ≤ q) (hq1 : q ≤ 1) (hq_abs : |q| = p) :
      (24 / 25 : ℝ) ≤
        ∑ x, (convolve (PMF.pure z) (noiseDist (Fin n) q hq0 hq1) x).toReal * f x := by
    set Zq := convolve (PMF.pure z) (noiseDist (Fin n) q hq0 hq1)
    set μ : ℝ := q * signSum z
    have hμ_abs : |μ| = 10 * Real.sqrt n := by
      simp only [μ, abs_mul, hq_abs, hz_sign, p, abs_of_pos (show 0 < (n : ℝ) / A by positivity)]
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
      have hs_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
      field_simp [hA_pos.ne', hs_ne]; linarith
    have hZq_bias (S : Finset (Fin n)) : bias Zq S = chi ℝ S z * q ^ #S := by
      rw [bias_convolve, bias_pure, bias_noiseDist]
    have hmean : ∑ x, (Zq x).toReal * signSum x = μ := by
      simp_rw [signSum_eq_sum, mul_sum]
      rw [sum_comm]
      have h1 (i : Fin n) : ∑ x, (Zq x).toReal * signVal (x i) = q * signVal (z i) := by
        have hb := hZq_bias {i}
        simp only [bias, chi_eq_prod_signVal, prod_singleton, card_singleton, pow_one] at hb
        linarith
      simp_rw [h1, ← mul_sum]; rfl
    have hvar : ∑ x, (Zq x).toReal * (signSum x - μ) ^ 2 ≤ n := by
      have hexp : ∑ x, (Zq x).toReal * (signSum x - μ) ^ 2 =
          (∑ x, (Zq x).toReal * signSum x ^ 2) - μ ^ 2 := by
        have h1 : ∑ x, (Zq x).toReal * (signSum x - μ) ^ 2 =
            (∑ x, (Zq x).toReal * signSum x ^ 2) - 2 * μ * (∑ x, (Zq x).toReal * signSum x) +
            μ ^ 2 * (∑ x, (Zq x).toReal) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => by ring
        rw [h1, hmean, sum_toReal]; ring
      rw [hexp]
      have hsq_sum : ∑ x, (Zq x).toReal * signSum x ^ 2 =
          (n : ℝ) + q ^ 2 * (signSum z ^ 2 - n) := by
        simp_rw [signSum_eq_sum, sq, sum_mul_sum, mul_sum]
        rw [sum_comm]
        have hinner (i : Fin n) :
            ∑ j : Fin n, ∑ x, (Zq x).toReal * (signVal (x i) * signVal (x j)) =
              1 + q ^ 2 * (signVal (z i) * signSum z - 1) := by
          rw [← add_sum_erase _ _ (mem_univ i)]
          have hdiag : ∑ x, (Zq x).toReal * (signVal (x i) * signVal (x i)) = 1 := by
            have h1 (x : BitString n) : signVal (x i) * signVal (x i) = 1 := by
              cases x i <;> norm_num [signVal]
            simp_rw [h1, mul_one, sum_toReal]
          have hoff (j : Fin n) (hj : j ∈ univ.erase i) :
              ∑ x, (Zq x).toReal * (signVal (x i) * signVal (x j)) =
                q ^ 2 * (signVal (z i) * signVal (z j)) := by
            have hne : i ≠ j := (ne_of_mem_erase hj).symm
            have hb := hZq_bias {i, j}
            simp only [bias, chi_eq_prod_signVal, prod_pair hne, card_pair hne] at hb
            linarith
          rw [hdiag, sum_congr rfl hoff, ← mul_sum]
          have hrest : ∑ j ∈ univ.erase i, signVal (z i) * signVal (z j) =
              signVal (z i) * signSum z - 1 := by
            have h1 : signVal (z i) * signSum z = ∑ j : Fin n, signVal (z i) * signVal (z j) := by
              rw [signSum_eq_sum, mul_sum]
            rw [h1, ← add_sum_erase _ _ (mem_univ i)]
            have h2 : signVal (z i) * signVal (z i) = 1 := by cases z i <;> norm_num [signVal]
            linarith
          rw [hrest]
        have hswap : ∀ i : Fin n,
            ∑ x, ∑ j : Fin n, (Zq x).toReal * (signVal (x i) * signVal (x j)) =
              ∑ j : Fin n, ∑ x, (Zq x).toReal * (signVal (x i) * signVal (x j)) :=
          fun _ => sum_comm
        simp_rw [hswap, hinner, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        simp only [← signSum_eq_sum]; ring
      rw [hsq_sum]
      have hμ2 : μ ^ 2 = q ^ 2 * signSum z ^ 2 := by simp [μ, mul_pow]
      rw [hμ2]
      nlinarith [sq_nonneg q, hn_pos]
    have hch := sum_mul_ite_le_sum_mul_sq_div Zq signSum μ (show 0 < 5 * Real.sqrt n by positivity)
      (fun x => |signSum x| < 5 * Real.sqrt n) (fun x hx => by
        have htri : |μ| - |signSum x| ≤ |signSum x - μ| := by
          have := abs_sub_abs_le_abs_sub μ (signSum x)
          rw [abs_sub_comm] at this
          exact this
        linarith)
    have hfail : ∑ x, (Zq x).toReal * (if |signSum x| < 5 * Real.sqrt n then 1 else 0) ≤
      1 / 25 := by
      refine hch.trans ?_
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      calc (∑ x, (Zq x).toReal * (signSum x - μ) ^ 2) / (5 ^ 2 * n)
          ≤ (n : ℝ) / (5 ^ 2 * n) := div_le_div_of_nonneg_right hvar (by positivity)
        _ = 1 / 25 := by field_simp [hn_pos.ne']; ring
    have hcomp : ∑ x, (Zq x).toReal * f x =
        1 - ∑ x, (Zq x).toReal * (if |signSum x| < 5 * Real.sqrt n then 1 else 0) := by
      rw [show (1 : ℝ) - ∑ x, (Zq x).toReal * (if |signSum x| < 5 * Real.sqrt n then 1 else 0) =
          (∑ x, (Zq x).toReal) -
            ∑ x, (Zq x).toReal * (if |signSum x| < 5 * Real.sqrt n then 1 else 0) by
          rw [sum_toReal Zq], ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [f]
      by_cases h5 : 5 * Real.sqrt n ≤ |signSum x|
      · have hnot : ¬|signSum x| < 5 * Real.sqrt n := not_lt.2 h5
        simp [h5, hnot]
      · have hlt : |signSum x| < 5 * Real.sqrt n := not_le.1 h5
        simp [h5, hlt]
    linarith
  have hD_f : (24 / 25 : ℝ) ≤ ∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x := by
    have hsplit : ∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x =
        ((∑ x, (convolve (PMF.pure z) Npos x).toReal * f x) +
         (∑ x, (convolve (PMF.pure z) Nneg x).toReal * f x)) / 2 := by
      have hconv (P : PMF (BitString n)) :
          ∑ x, (convolve (PMF.pure z) P x).toReal * f x = ∑ y, (P y).toReal * f (z + y) := by
        have h1 : convolve (PMF.pure z) P = P.map (fun y => z + y) := by
          simp only [convolve, PMF.pure_bind]
        rw [h1]; exact sum_map_mul P (fun y => z + y) f
      rw [hconv D_sym, hconv Npos, hconv Nneg]
      simp_rw [hD_apply]
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun y _ => by ring
    rw [hsplit]
    have h1 := hNoise_f p (by linarith) (by linarith) (abs_of_pos hp_pos)
    have h2 := hNoise_f (-p) (by linarith) (by linarith) (by rw [abs_neg, abs_of_pos hp_pos])
    linarith
  -- Compare with literal `k = 1` RHS: `< 1/4 + 1/4 = 1/2 < 23/25 ≤ |LHS|`
  have hmax_eq : max |signSum z| (Real.sqrt ((1 : ℕ) * (n : ℝ))) = (n : ℝ) / A := by
    rw [hz_sign, abs_of_pos (show 0 < (n : ℝ) / A by positivity), Nat.cast_one, one_mul]
    refine max_eq_left ?_
    rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (sq_pos_of_pos hA_pos)]
    have h1 : (A : ℝ) ^ 2 ≤ n := by
      have he3 : (1 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
      have hA2_1 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := by nlinarith only [hA1]
      have hA2 : (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 4 := by nlinarith only [hA2_1, sq_nonneg (A : ℝ)]
      have hC1 : (1 : ℝ) ≤ (C + 1) ^ 2 := by nlinarith only [hC]
      have hA4_nn : 0 ≤ (A : ℝ) ^ 4 := by positivity
      have hB : (A : ℝ) ^ 2 ≤ B_const := by
        simp only [B_const]
        calc (A : ℝ) ^ 2 ≤ 10000 * (A : ℝ) ^ 4 := by nlinarith only [hA2, hA4_nn]
          _ = 10000 * 1 * (A : ℝ) ^ 4 * 1 := by ring
          _ ≤ 10000 * (C + 1) ^ 2 * (A : ℝ) ^ 4 * Real.exp 3 := by gcongr
      linarith
    nlinarith
  have hterm1 :
      C * (11 * max |signSum z| (Real.sqrt ((1 : ℕ) * (n : ℝ))) / n) ^ ((1 : ℝ) / 2) < 1 / 4 := by
    rw [hmax_eq, ← Real.sqrt_eq_rpow]
    have hsimp : 11 * ((n : ℝ) / A) / n = 11 / (A : ℝ) := by field_simp [hn_pos.ne', hA_pos.ne']
    rw [hsimp]
    exact hC_A
  have hterm2 : C * ((Real.exp 3 * (n : ℝ) / (2 * (1 : ℕ))) ^ ((1 : ℝ) / 2) * p ^ 2) < 1 / 4 := by
    rw [← Real.sqrt_eq_rpow]
    have hn_ge_40B : 40 * B_const ≤ (n : ℝ) := by
      have hm_ge : B_const ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
      have h2A : (40 : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast (by omega : 40 ≤ 2 * A)
      have hn_eq : (n : ℝ) = (2 * (A : ℝ)) * (m : ℝ) := by simp [n]
      rw [hn_eq]
      exact mul_le_mul h2A hm_ge (by positivity) (by positivity)
    have hsq_lt' :
        (C * (Real.sqrt (Real.exp 3 * (n : ℝ) / (2 * (1 : ℕ))) * p ^ 2)) ^ 2 <
          (1 / 4 : ℝ) ^ 2 := by
      have hp4 : p ^ 4 = 10000 * (A : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
        simp only [p, div_pow, mul_pow]
        rw [show Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 by ring, Real.sq_sqrt hn_pos.le]
        ring
      have hpow : (C * (Real.sqrt (Real.exp 3 * (n : ℝ) / (2 * (1 : ℕ))) * p ^ 2)) ^ 2 =
          (5000 * C ^ 2 * (A : ℝ) ^ 4 * Real.exp 3) / n := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), show (p ^ 2) ^ 2 = p ^ 4 by ring, hp4]
        simp only [Nat.cast_one, mul_one]; field_simp [hn_pos.ne']; ring
      rw [hpow, div_lt_iff₀ hn_pos]
      have hlt_B : 5000 * C ^ 2 * (A : ℝ) ^ 4 * Real.exp 3 < (1 / 16 : ℝ) * (40 * B_const) := by
        simp only [B_const]
        have hpos : 0 < (A : ℝ) ^ 4 * Real.exp 3 := by positivity
        nlinarith [sq_nonneg C]
      nlinarith
    nlinarith [show 0 ≤
      C * (Real.sqrt (Real.exp 3 * (n : ℝ) / (2 * (1 : ℕ))) * p ^ 2) by positivity]
  have hmul_rhs :
      C * ((11 * max |signSum z| (Real.sqrt ((1 : ℕ) * (n : ℝ))) / n) ^ ((1 : ℝ) / 2) +
        (Real.exp 3 * (n : ℝ) / (2 * (1 : ℕ))) ^ ((1 : ℝ) / 2) * p ^ 2) =
      C * (11 * max |signSum z| (Real.sqrt ((1 : ℕ) * (n : ℝ))) / n) ^ ((1 : ℝ) / 2) +
      C * ((Real.exp 3 * (n : ℝ) / (2 * (1 : ℕ))) ^ ((1 : ℝ) / 2) * p ^ 2) := by ring
  have habs_ge : (23 / 25 : ℝ) ≤
    |∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x - 𝔼 x : BitString n, f x| :=
    (by linarith : (23 / 25 : ℝ) ≤
      ∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x - 𝔼 x : BitString n, f x).trans
      (le_abs_self _)
  linarith

/-! ### `thm:shifted-sym-bias-special`, `cor:shifted-sym-bias-special`,
  `thm:sym-xor-sym-fools-any` -/

/-- **Theorem (`thm:shifted-sym-bias-special`)**: for every `k ≥ 1`, there exists `C_k > 0` such
that for every `n ≥ 1`, every symmetric `(n : ℝ) ^ (-(20 * k : ℤ))`-biased distribution `D_sym` on
`BitString n`, every string `z` with `|signSum z| ≤ n ^ (3 / 5 : ℝ)` (`n ^ 0.6`), and every
symmetric function `f : BitString n → [-1, 1]`,
`|𝔼[f(z · D_sym)] - 𝔼[f(U)]| ≤ C_k * n ^ (-(3 / 10 : ℝ) * k)`. -/
theorem shifted_sym_bias_special {k : ℕ} (hk1 : 1 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ {n : ℕ}, 1 ≤ n →
      ∀ (D_sym : PMF (BitString n)) (z : BitString n) (f : BitString n → ℝ),
        IsSymmetricDist D_sym → IsSmallBias ((n : ℝ) ^ (-(20 * (k : ℝ)))) D_sym →
        |signSum z| ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
        IsSymmetricFun f → (∀ x, |f x| ≤ 1) →
        |∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x - 𝔼 x : BitString n, f x| ≤
          C_k * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) := by
  obtain ⟨C, hC_pos, hgen⟩ := shifted_sym_bias
  -- Apply `shifted_sym_bias` at parameter `k' := 2 * k`!
  -- Term 1: `(11 * max(n^0.6, √(2 k n)) / n) ^ k ≤ (11 * √(2 k))^k * n ^ (-0.4 k) ≤ C1 * n ^ (-0.3
  -- k)`
  -- Term 2: `(e^3 n / (4 k))^(2 k) * n ^ (-20 k) ≤ (e^3 / 4)^(2 k) * n ^ (-18 k) ≤ C2 * n ^ (-0.3
  -- k)`
  refine ⟨C * ((11 * Real.sqrt (2 * (k : ℝ))) ^ k + (Real.exp 3 / 4) ^ (2 * k)), by positivity,
    fun {n} hn1 D_sym z f hD_sym hD_sb hz hf_sym hf_bd => ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hmain := hgen (n := n) (k := 2 * k) (by omega) hn1 D_sym z f hD_sym hD_sb hf_sym hf_bd
  refine hmain.trans ?_
  rw [show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hmax_le : max |signSum z| (Real.sqrt ((2 * k : ℕ) * (n : ℝ))) ≤
      Real.sqrt (2 * (k : ℝ)) * (n : ℝ) ^ (3 / 5 : ℝ) := by
    refine max_le ?_ ?_
    · have h1 : (1 : ℝ) ≤ Real.sqrt (2 * (k : ℝ)) :=
        Real.le_sqrt_of_sq_le (by have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk1; nlinarith)
      exact hz.trans (le_mul_of_one_le_left (by positivity) h1)
    · rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
        (Real.sqrt_nonneg _)
  have hterm1 : (11 * max |signSum z| (Real.sqrt ((2 * k : ℕ) * (n : ℝ))) / n) ^ k ≤
      (11 * Real.sqrt (2 * (k : ℝ))) ^ k * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) := by
    have hbase : 11 * max |signSum z| (Real.sqrt ((2 * k : ℕ) * (n : ℝ))) / n ≤
        (11 * Real.sqrt (2 * (k : ℝ))) * (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
      calc _ ≤ 11 * (Real.sqrt (2 * (k : ℝ)) * (n : ℝ) ^ (3 / 5 : ℝ)) / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by norm_num)) hn_pos.le
        _ = (11 * Real.sqrt (2 * (k : ℝ))) * ((n : ℝ) ^ (3 / 5 : ℝ) / (n : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (11 * Real.sqrt (2 * (k : ℝ))) * (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
            rw [← Real.rpow_sub hn_pos]; norm_num
    calc _ ≤ ((11 * Real.sqrt (2 * (k : ℝ))) * (n : ℝ) ^ (-(2 / 5 : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
      _ = (11 * Real.sqrt (2 * (k : ℝ))) ^ k * (n : ℝ) ^ (-(2 / 5 : ℝ) * k) := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hn_pos.le]
      _ ≤ (11 * Real.sqrt (2 * (k : ℝ))) ^ k * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
            (by positivity)
  have hterm2 : (Real.exp 3 * (n : ℝ) / (2 * ((2 * k : ℕ) : ℝ))) ^ (2 * k) *
      (n : ℝ) ^ (-(20 * (k : ℝ))) ≤
      (Real.exp 3 / 4) ^ (2 * k) * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) := by
    have hbase : Real.exp 3 * (n : ℝ) / (2 * ((2 * k : ℕ) : ℝ)) ≤ (Real.exp 3 / 4) * n := by
      push_cast
      rw [div_le_iff₀ (by positivity)]
      have hk1' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk1
      have hen : 0 < Real.exp 3 * (n : ℝ) := by positivity
      nlinarith only [hk1', hen]
    calc _ ≤ ((Real.exp 3 / 4) * n) ^ (2 * k) * (n : ℝ) ^ (-(20 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase (2 * k))
            (by positivity)
      _ = (Real.exp 3 / 4) ^ (2 * k) * (n : ℝ) ^ (-(18 * (k : ℝ))) := by
          rw [mul_pow, mul_assoc, ← Real.rpow_natCast (n : ℝ) (2 * k), ← Real.rpow_add hn_pos]
          congr 2; push_cast; ring
      _ ≤ (Real.exp 3 / 4) ^ (2 * k) * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
            (by positivity)
  calc C * ((11 * max |signSum z| (Real.sqrt ((2 * k : ℕ) * (n : ℝ))) / n) ^ k +
          (Real.exp 3 * (n : ℝ) / (2 * ((2 * k : ℕ) : ℝ))) ^ (2 * k) * (n : ℝ) ^ (-(20 * (k : ℝ))))
      ≤ C * ((11 * Real.sqrt (2 * (k : ℝ))) ^ k * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) +
          (Real.exp 3 / 4) ^ (2 * k) * (n : ℝ) ^ (-(3 / 10 : ℝ) * k)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC_pos.le
    _ = C * ((11 * Real.sqrt (2 * (k : ℝ))) ^ k + (Real.exp 3 / 4) ^ (2 * k)) *
          (n : ℝ) ^ (-(3 / 10 : ℝ) * k) := by ring

/-- **Corollary (`cor:shifted-sym-bias-special`)**: for every `k ≥ 1`, there exists `C_k > 0`
such that for all `n ≥ 1`, any two `n^(-20 k)`-biased distributions `D_sym` and `D` on `BitString n`
with `D_sym` symmetric, and any symmetric function `f : BitString n → [-1, 1]`,
`|𝔼[f(D_sym · D)] - 𝔼[f(U)]| ≤ C_k * n ^ (-0.3 * k)`. -/
theorem cor_shifted_sym_bias_special {k : ℕ} (hk1 : 1 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ {n : ℕ}, 1 ≤ n →
      ∀ (D_sym D : PMF (BitString n)) (f : BitString n → ℝ),
        IsSymmetricDist D_sym →
        IsSmallBias ((n : ℝ) ^ (-(20 * (k : ℝ)))) D_sym →
        IsSmallBias ((n : ℝ) ^ (-(20 * (k : ℝ)))) D →
        IsSymmetricFun f → (∀ x, |f x| ≤ 1) →
        |∑ x, (convolve D_sym D x).toReal * f x - 𝔼 x : BitString n, f x| ≤
          C_k * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) := by
  classical
  obtain ⟨C₁, hC₁_pos, hspec⟩ := shifted_sym_bias_special hk1
  -- Tail of `|signSum D| > n^0.6` via direct `(10 k)`-th moment of `ε`-biased `D`:
  -- `𝔼[(signSum D)^(10 k)] ≤ √2 (10 k n / e)^(5 k) + n^(10 k) * n^(-20 k)`,
  -- dividing by `n^(6 k)` gives `≤ (√2 (10 k / e)^(5 k) + 1) * n^(-k) ≤ C₂ * n^(-0.3 k)`!
  set C₂ : ℝ := 2 * (Real.sqrt 2 * (10 * (k : ℝ) / Real.exp 1) ^ (5 * k) + 1)
  refine ⟨C₁ + C₂, by positivity, fun {n} hn1 D_sym D f hD_sym hD_sym_sb hD_sb hf_sym hf_bd => ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  -- Tail bound on `D`: `Pr[|signSum D| > n^0.6] ≤ (C₂ / 2) * n^(-k)`
  let Bad : Set (BitString n) := {z | (n : ℝ) ^ (3 / 5 : ℝ) < |signSum z|}
  have hD_tail : (D.toOuterMeasure Bad).toReal ≤ (C₂ / 2) * (n : ℝ) ^ (-(k : ℝ)) := by
    have hmom : ∑ z, (D z).toReal * signSum z ^ (2 * (5 * k)) ≤
        Real.sqrt 2 * (2 * ((5 * k : ℕ) : ℝ) * n / Real.exp 1) ^ (5 * k) +
          (n : ℝ) ^ (2 * (5 * k)) * (n : ℝ) ^ (-(20 * (k : ℝ))) := by
      have hexpand (x : BitString n) :
          signSum x ^ (2 * (5 * k)) =
            ∑ tuple : Fin (2 * (5 * k)) → Fin n,
              chi ℝ (univ.filter fun i : Fin n => Odd (#(univ.filter fun j => tuple j = i))) x := by
        simp only [signSum_eq_sum, Fintype.sum_pow]
        refine sum_congr rfl fun tuple _ => ?_
        have hfib : ∏ j : Fin (2 * (5 * k)), signVal (x (tuple j)) =
            ∏ i : Fin n, ∏ j ∈ univ.filter (fun j => tuple j = i), signVal (x (tuple j)) := by
          rw [← prod_fiberwise_of_maps_to (g := tuple) (t := univ) (fun _ _ => mem_univ _)]
        rw [hfib]
        have hinner (i : Fin n) :
            ∏ j ∈ univ.filter (fun j => tuple j = i), signVal (x (tuple j)) =
            if Odd (#(univ.filter fun j => tuple j = i)) then signVal (x i) else 1 := by
          have hconst : ∀ j ∈ univ.filter (fun j => tuple j = i), signVal (x (tuple j)) =
            signVal (x i) :=
            fun j hj => by rw [(mem_filter.1 hj).2]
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
        refine prod_congr rfl fun i _ => by cases x i <;> simp [signVal]
      have hU_mom : 𝔼 x : BitString n, signSum x ^ (2 * (5 * k)) ≤
          Real.sqrt 2 * (2 * ((5 * k : ℕ) : ℝ) * n / Real.exp 1) ^ (5 * k) := by
        have hU_k : IsKWiseIndependent (2 * (5 * k)) (uniformOfFintype (BitString n)) := by
          intro S hS _
          simp only [bias_uniformOfFintype, hS.ne_empty, ↓reduceIte, abs_zero]
          exact le_rfl
        have hm := IsKWiseIndependent.expect_signSum_pow_two_mul_le (k := 5 * k) hU_k
        have heq : ∑ x : BitString n, ((uniformOfFintype (BitString n)) x).toReal *
            signSum x ^ (2 * (5 * k)) = 𝔼 x : BitString n, signSum x ^ (2 * (5 * k)) := by
          rw [Fintype.expect_eq_sum_div_card, sum_div]
          simp [uniformOfFintype_apply, div_eq_inv_mul]
        rwa [heq] at hm
      have hdiff : ∑ z, (D z).toReal * signSum z ^ (2 * (5 * k)) -
          𝔼 x : BitString n, signSum x ^ (2 * (5 * k)) ≤
          (n : ℝ) ^ (2 * (5 * k)) * (n : ℝ) ^ (-(20 * (k : ℝ))) := by
        have hD_sum : ∑ z, (D z).toReal * signSum z ^ (2 * (5 * k)) =
            ∑ tuple : Fin (2 * (5 * k)) → Fin n,
              bias D (univ.filter fun i : Fin n => Odd (#(univ.filter fun j => tuple j = i))) := by
          simp_rw [hexpand, mul_sum]; rw [sum_comm]; rfl
        have hU_sum : 𝔼 x : BitString n, signSum x ^ (2 * (5 * k)) =
            ∑ tuple : Fin (2 * (5 * k)) → Fin n,
              if (univ.filter fun i : Fin n => Odd (#(univ.filter fun j => tuple j = i))) = ∅
              then (1 : ℝ) else 0 := by
          simp_rw [hexpand]; rw [expect_sum_comm]; simp_rw [expect_chi]
        rw [hD_sum, hU_sum, ← sum_sub_distrib]
        calc _ ≤ ∑ _tuple : Fin (2 * (5 * k)) → Fin n, (n : ℝ) ^ (-(20 * (k : ℝ))) := by
              refine sum_le_sum fun tuple _ => ?_
              by_cases h0 : (univ.filter fun i : Fin n => Odd (#(univ.filter fun j => tuple j =
                i))) = ∅
              · simp only [h0, ↓reduceIte, bias_empty, sub_self]; positivity
              · simp only [h0, ↓reduceIte, sub_zero]
                exact (le_abs_self _).trans (hD_sb _ (nonempty_iff_ne_empty.2 h0))
          _ = (n : ℝ) ^ (2 * (5 * k)) * (n : ℝ) ^ (-(20 * (k : ℝ))) := by
              simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow]
      linarith
    have hmarkov : ((n : ℝ) ^ (3 / 5 : ℝ)) ^ (2 * (5 * k)) * (D.toOuterMeasure Bad).toReal ≤
        ∑ z, (D z).toReal * signSum z ^ (2 * (5 * k)) := by
      rw [toOuterMeasure_apply_toReal, mul_sum]
      refine sum_le_sum fun z _ => ?_
      by_cases hz : z ∈ Bad
      · simp only [hz, ↓reduceIte]
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have heven : signSum z ^ (2 * (5 * k)) = |signSum z| ^ (2 * (5 * k)) := by
          rw [pow_mul, ← sq_abs, ← pow_mul]
        rw [heven]
        exact pow_le_pow_left₀ (by positivity) (le_of_lt hz) (2 * (5 * k))
      · simp only [hz, ↓reduceIte, mul_zero]
        have heven : 0 ≤ signSum z ^ (2 * (5 * k)) := by rw [pow_mul]; positivity
        exact mul_nonneg ENNReal.toReal_nonneg heven
    have hthresh : ((n : ℝ) ^ (3 / 5 : ℝ)) ^ (2 * (5 * k)) = (n : ℝ) ^ (6 * (k : ℝ)) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
    rw [hthresh, ← le_div_iff₀' (Real.rpow_pos_of_pos hn_pos _)] at hmarkov
    refine hmarkov.trans ?_
    refine (div_le_div_of_nonneg_right hmom (by positivity)).trans ?_
    rw [add_div]
    have ht1 : Real.sqrt 2 * (2 * ((5 * k : ℕ) : ℝ) * n / Real.exp 1) ^ (5 * k) /
        (n : ℝ) ^ (6 * (k : ℝ)) =
        Real.sqrt 2 * (10 * (k : ℝ) / Real.exp 1) ^ (5 * k) * (n : ℝ) ^ (-(k : ℝ)) := by
      have h1 : (2 * ((5 * k : ℕ) : ℝ) * n / Real.exp 1) ^ (5 * k) =
          (10 * (k : ℝ) / Real.exp 1) ^ (5 * k) * (n : ℝ) ^ (5 * (k : ℝ)) := by
        rw [show 2 * ((5 * k : ℕ) : ℝ) * n / Real.exp 1 =
          (10 * (k : ℝ) / Real.exp 1) * n by push_cast; ring, mul_pow,
          ← Real.rpow_natCast (n : ℝ) (5 * k)]
        congr 2; push_cast; ring
      rw [h1, ← mul_assoc, mul_div_assoc, ← Real.rpow_sub hn_pos,
        show 5 * (k : ℝ) - 6 * (k : ℝ) = -(k : ℝ) by ring]
    have ht2 : (n : ℝ) ^ (2 * (5 * k)) * (n : ℝ) ^ (-(20 * (k : ℝ))) /
        (n : ℝ) ^ (6 * (k : ℝ)) ≤ (n : ℝ) ^ (-(k : ℝ)) := by
      rw [← Real.rpow_natCast (n : ℝ) (2 * (5 * k)), ← Real.rpow_add hn_pos,
        ← Real.rpow_sub hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
      push_cast; linarith
    rw [ht1]
    simp only [C₂]
    linarith
  -- Condition on `z ~ D`: `convolve D_sym D = D.bind (fun z => convolve (PMF.pure z) D_sym)`
  have hconv_eq : ∑ x, (convolve D_sym D x).toReal * f x - 𝔼 x : BitString n, f x =
      ∑ z, (D z).toReal *
        ((∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x) - 𝔼 x : BitString n, f x) := by
    have h1 : ∑ x, (convolve D_sym D x).toReal * f x =
        ∑ z, (D z).toReal * ∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x := by
      rw [convolve_comm]
      have hbind : convolve D D_sym = D.bind fun z => convolve (PMF.pure z) D_sym := by
        simp only [convolve, PMF.pure_bind]
      rw [hbind]
      have hsum := sum_bind_mul D (fun z => convolve (PMF.pure z) D_sym) f
      exact hsum
    rw [h1]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, sum_toReal, one_mul]
  rw [hconv_eq]
  calc |∑ z, (D z).toReal *
          ((∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x) - 𝔼 x : BitString n, f x)|
      ≤ ∑ z, (D z).toReal *
          |(∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x) - 𝔼 x : BitString n, f x| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ z, (D z).toReal *
          (C₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) + if z ∈ Bad then 2 else 0) := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hz : z ∈ Bad
        · simp only [hz, ↓reduceIte]
          have h1 : |∑ x, (convolve (PMF.pure z) D_sym x).toReal * f x| ≤ 1 := by
            calc _ ≤ ∑ x, (convolve (PMF.pure z) D_sym x).toReal * 1 := by
                  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
                  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                  exact mul_le_mul_of_nonneg_left (hf_bd x) ENNReal.toReal_nonneg
              _ = 1 := by simp [sum_toReal]
          have h2 : |𝔼 x : BitString n, f x| ≤ 1 := by
            calc _ ≤ 𝔼 x : BitString n, |f x| := abs_expect_le _ _
              _ ≤ 𝔼 _x : BitString n, (1 : ℝ) := expect_le_expect fun x _ => hf_bd x
              _ = 1 := expect_const univ_nonempty 1
          have h3 : 0 ≤ C₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) := by positivity
          linarith [(abs_sub _ _).trans (add_le_add h1 h2)]
        · simp only [hz, ↓reduceIte, add_zero]
          exact hspec hn1 D_sym z f hD_sym hD_sym_sb (not_lt.1 hz) hf_sym hf_bd
    _ = C₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) + 2 * (D.toOuterMeasure Bad).toReal := by
        simp_rw [mul_add]
        rw [sum_add_distrib, ← sum_mul, sum_toReal, one_mul, toOuterMeasure_apply_toReal,
          mul_sum]
        congr 1; refine sum_congr rfl fun z _ => by split_ifs <;> ring
    _ ≤ C₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) + C₂ * (n : ℝ) ^ (-(k : ℝ)) := by linarith
    _ ≤ (C₁ + C₂) * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) := by
        have h1 : (n : ℝ) ^ (-(k : ℝ)) ≤ (n : ℝ) ^ (-(3 / 10 : ℝ) * k) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        have hC2_nn : 0 ≤ C₂ := by positivity
        nlinarith

/-- **Theorem (`thm:sym-xor-sym-fools-any`)**: for every `k ≥ 1`, there exists `C_k > 0` such that
for all `n ≥ 1`, any two symmetric `n ^ (-20 k)`-biased distributions `D₁, D₂` on `BitString n`,
and ANY function `f : BitString n → [-1, 1]` (not necessarily symmetric!),
`|𝔼[f(D₁ · D₂)] - 𝔼[f(U)]| ≤ C_k * n ^ (-0.3 * k)`. -/
theorem sym_xor_sym_fools_any {k : ℕ} (hk1 : 1 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ {n : ℕ}, 1 ≤ n →
      ∀ (D₁ D₂ : PMF (BitString n)) (f : BitString n → ℝ),
        IsSymmetricDist D₁ → IsSymmetricDist D₂ →
        IsSmallBias ((n : ℝ) ^ (-(20 * (k : ℝ)))) D₁ →
        IsSmallBias ((n : ℝ) ^ (-(20 * (k : ℝ)))) D₂ →
        (∀ x, |f x| ≤ 1) →
        |∑ x, (convolve D₁ D₂ x).toReal * f x - 𝔼 x : BitString n, f x| ≤
          C_k * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) := by
  classical
  obtain ⟨C₁, hC₁_pos, hcor⟩ := cor_shifted_sym_bias_special hk1
  refine ⟨C₁, hC₁_pos, fun {n} hn1 D₁ D₂ f hD₁_sym hD₂_sym hD₁_sb hD₂_sb hf_bd => ?_⟩
  set P := convolve D₁ D₂
  have hP_sym : IsSymmetricDist P := hD₁_sym.convolve hD₂_sym
  -- By `cor:shifted-sym-bias-special` applied to the optimal symmetric sign function `g` on
  -- weights,
  -- `2 * dist (P.map weightFin) (U.map weightFin) ≤ C₁ * n^(-0.3 k)`!
  let g : BitString n → ℝ := fun x =>
    if ((uniformOfFintype (BitString n)).map weightFin (weightFin x)).toReal ≤
        ((P.map weightFin) (weightFin x)).toReal then 1 else -1
  have hg_sym : IsSymmetricFun g := fun x y hxy => by
    have hw : weightFin x = weightFin y := Fin.ext hxy
    simp only [g, hw]
  have hg_bd : ∀ x, |g x| ≤ 1 := fun x => by simp only [g]; split_ifs <;> norm_num
  have hdist_wt : 2 * dist (P.map weightFin) ((uniformOfFintype (BitString n)).map weightFin) =
      ∑ x, (P x).toReal * g x - 𝔼 x : BitString n, g x := by
    rw [dist_eq, mul_div_cancel₀ _ two_ne_zero]
    have hU_exp : 𝔼 x : BitString n, g x =
        ∑ x, ((uniformOfFintype (BitString n)) x).toReal * g x := by
      rw [Fintype.expect_eq_sum_div_card, sum_div]
      simp [uniformOfFintype_apply, div_eq_inv_mul]
    rw [hU_exp]
    let g_w : Fin (n + 1) → ℝ := fun w =>
      if ((uniformOfFintype (BitString n)).map weightFin w).toReal ≤
          ((P.map weightFin) w).toReal then 1 else -1
    have hg_eq (x : BitString n) : g x = g_w (weightFin x) := rfl
    simp_rw [hg_eq, ← sum_map_mul P weightFin g_w,
      ← sum_map_mul (uniformOfFintype (BitString n)) weightFin g_w, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    simp only [g_w]
    split_ifs with hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]; ring
    · rw [abs_of_neg (sub_neg.2 (not_le.1 hle))]; ring
  have hdist_P : 2 * dist P (uniformOfFintype (BitString n)) ≤
    C₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * k) := by
    rw [hP_sym.dist_eq_dist_map_weightFin (isSymmetricDist_uniformOfFintype n), hdist_wt]
    exact (le_abs_self _).trans (hcor hn1 D₁ D₂ g hD₁_sym hD₁_sb hD₂_sb hg_sym hg_bd)
  -- For any `f : BitString n → [-1, 1]`, `|𝔼[f(P)] - 𝔼[f(U)]| ≤ 2 * dist P U`
  have htv_f : |∑ x, (P x).toReal * f x - 𝔼 x : BitString n, f x| ≤
      2 * dist P (uniformOfFintype (BitString n)) := by
    rw [dist_eq, mul_div_cancel₀ _ two_ne_zero]
    have hU_exp : 𝔼 x : BitString n, f x =
        ∑ x, ((uniformOfFintype (BitString n)) x).toReal * f x := by
      rw [Fintype.expect_eq_sum_div_card, sum_div]
      simp [uniformOfFintype_apply, div_eq_inv_mul]
    rw [hU_exp, ← sum_sub_distrib]
    calc |∑ x, ((P x).toReal * f x - ((uniformOfFintype (BitString n)) x).toReal * f x)|
        ≤ ∑ x, |((P x).toReal - ((uniformOfFintype (BitString n)) x).toReal) * f x| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by ring_nf; exact le_rfl)
      _ ≤ ∑ x, |(P x).toReal - ((uniformOfFintype (BitString n)) x).toReal| := by
          refine sum_le_sum fun x _ => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hf_bd x)
  exact htv_f.trans hdist_P

/-! ### Claim `claim:shifted-sym-bias-lb` via odd modulus `M = 2 m - 1` -/

/-- Trigonometric exponential bound: for `θ ∈ [0, π]`, `cos θ ≤ exp (-(2 / π^2) * θ^2)`. -/
private theorem cos_le_exp_neg_sq {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    Real.cos θ ≤ Real.exp (-(2 / Real.pi ^ 2) * θ ^ 2) := by
  have hsin : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) := by
    have := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
    linarith
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hsq : (2 / Real.pi ^ 2) * θ ^ 2 ≤ 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsin 2
    calc (2 / Real.pi ^ 2) * θ ^ 2 = 2 * ((2 / Real.pi) * (θ / 2)) ^ 2 := by ring
      _ ≤ 2 * Real.sin (θ / 2) ^ 2 := by linarith
  calc Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := hcos
    _ ≤ 1 + (-(2 / Real.pi ^ 2) * θ ^ 2) := by linarith
    _ ≤ Real.exp (-(2 / Real.pi ^ 2) * θ ^ 2) := by
        linarith [Real.add_one_le_exp (-(2 / Real.pi ^ 2) * θ ^ 2)]

/-- Norm bound for `1 ± exp (2 π i r / M)` when `M` is odd and `1 ≤ r ≤ M - 1`:
both `‖1 + ζ^r‖` and `‖1 - ζ^r‖` are at most `2 * exp (-1 / (2 M^2))`. -/
private theorem norm_one_pm_root_le {M r : ℕ} (hM_odd : Odd M) (hM3 : 3 ≤ M)
    (hr1 : 1 ≤ r) (hrM : r < M) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (M : ℂ))
    ‖(1 : ℂ) + ζ‖ ≤ 2 * Real.exp (-(1 / (2 * (M : ℝ) ^ 2))) ∧
    ‖(1 : ℂ) - ζ‖ ≤ 2 * Real.exp (-(1 / (2 * (M : ℝ) ^ 2))) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  set θ : ℝ := 2 * Real.pi * r / M
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (M : ℂ))
  have hζ_eq : ζ = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [ζ, θ]; push_cast; congr 1; ring
  have hnorm_add : ‖(1 : ℂ) + ζ‖ = 2 * |Real.cos (θ / 2)| := by
    rw [hζ_eq]
    have hre : ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)).re = 1 + Real.cos θ := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im]
    have hnsq : ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (2 * |Real.cos (θ / 2)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, mul_pow, sq_abs]
      have h1 := Real.sin_sq_add_cos_sq θ
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      nlinarith
    nlinarith [norm_nonneg ((1 : ℂ) +
      Complex.exp ((θ : ℂ) * Complex.I)), abs_nonneg (Real.cos (θ / 2))]
  have hnorm_sub : ‖(1 : ℂ) - ζ‖ = 2 * |Real.sin (θ / 2)| := by
    rw [hζ_eq]
    have hre : ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)).re = 1 - Real.cos θ := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)).im = -Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im]
    have hnsq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, mul_pow, sq_abs]
      have h1 := Real.sin_sq_add_cos_sq θ
      have h2 := Real.cos_two_mul (θ / 2)
      have h3 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      nlinarith
    nlinarith [norm_nonneg ((1 : ℂ) -
      Complex.exp ((θ : ℂ) * Complex.I)), abs_nonneg (Real.sin (θ / 2))]
  have hcos_bd : ∀ α : ℝ, Real.pi / (2 * M) ≤ α → α ≤ Real.pi / 2 →
      Real.cos α ≤ Real.exp (-(1 / (2 * (M : ℝ) ^ 2))) := by
    intro α hα1 hα2
    have h1 := cos_le_exp_neg_sq (le_trans (by positivity) hα1)
      (hα2.trans (by linarith [Real.pi_pos]))
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have hsq : (Real.pi / (2 * M)) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by positivity) hα1 2
    have heq : -(2 / Real.pi ^ 2) * (Real.pi / (2 * M)) ^ 2 = -(1 / (2 * (M : ℝ) ^ 2)) := by
      field_simp [Real.pi_pos.ne', hM_pos.ne']
    have h2 : (2 / Real.pi ^ 2) * (Real.pi / (2 * M)) ^ 2 ≤ (2 / Real.pi ^ 2) * α ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hhalf : θ / 2 = Real.pi * r / M := by simp only [θ]; ring
  constructor
  · rw [hnorm_add, hhalf]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    -- Either `r / M ≤ 1 / 2` (`cos(π r / M) ≥ 0`) or `r / M > 1 / 2` (`|cos(π r / M)| = cos(π (M -
    -- r) / M)`)
    by_cases hle : 2 * r ≤ M
    · have hα1 : Real.pi / (2 * M) ≤ Real.pi * r / M := by
        rw [div_le_div_iff₀ (by positivity) hM_pos]
        have hr1' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr1
        have h1' : (M : ℝ) ≤ (r : ℝ) * (2 * (M : ℝ)) := by nlinarith [hM_pos]
        nlinarith [Real.pi_pos]
      have hα2 : Real.pi * r / M ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hM_pos zero_lt_two]
        have : (2 * r : ℝ) ≤ M := by exact_mod_cast hle
        nlinarith [Real.pi_pos]
      have hα_nn : 0 ≤ Real.pi * r / M := by positivity
      rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα2⟩)]
      exact hcos_bd _ hα1 hα2
    · have hgt : M < 2 * r := not_le.1 hle
      have hsymm : |Real.cos (Real.pi * r / M)| = Real.cos (Real.pi * ((M - r : ℕ) : ℝ) / M) := by
        have hsub : Real.pi * ((M - r : ℕ) : ℝ) / M = Real.pi - Real.pi * r / M := by
          rw [Nat.cast_sub hrM.le]; field_simp [hM_pos.ne']
        rw [hsub, Real.cos_pi_sub, abs_of_nonpos]
        have h1 : Real.pi / 2 ≤ Real.pi * r / M := by
          rw [div_le_div_iff₀ zero_lt_two hM_pos]
          have : (M : ℝ) ≤ 2 * r := by exact_mod_cast hgt.le
          nlinarith [Real.pi_pos]
        have h2 : Real.pi * r / M ≤ Real.pi := by
          rw [div_le_iff₀ hM_pos]
          have : (r : ℝ) ≤ M := Nat.cast_le.2 hrM.le
          nlinarith [Real.pi_pos]
        have h3 : 0 ≤ Real.cos (Real.pi - Real.pi * r / M) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
        rw [Real.cos_pi_sub] at h3
        linarith
      rw [hsymm]
      refine hcos_bd _ ?_ ?_
      · rw [div_le_div_iff₀ (by positivity) hM_pos]
        have h1 : (1 : ℝ) ≤ ((M - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - r)
        have h1' : (M : ℝ) ≤ ((M - r : ℕ) : ℝ) * (2 * (M : ℝ)) := by nlinarith [hM_pos]
        nlinarith [Real.pi_pos]
      · rw [div_le_div_iff₀ hM_pos zero_lt_two]
        have h1 : 2 * ((M - r : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : 2 * (M - r) ≤ M)
        nlinarith [Real.pi_pos]
  · rw [hnorm_sub, hhalf]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    -- `sin(π r / M) ≥ 0` and equals `cos(|π / 2 - π r / M|)`; since `M` is odd, `|M - 2 r| ≥ 1`!
    have hpos_sin : 0 ≤ Real.sin (Real.pi * r / M) := by
      refine Real.sin_nonneg_of_mem_Icc ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hM_pos]
      have : (r : ℝ) ≤ M := Nat.cast_le.2 hrM.le
      nlinarith [Real.pi_pos]
    rw [abs_of_nonneg hpos_sin, ← Real.cos_pi_div_two_sub, ← Real.cos_abs]
    have hne : 2 * r ≠ M := by
      rcases hM_odd with ⟨q, rfl⟩; omega
    have hgap : (1 : ℝ) ≤ |(M : ℝ) - 2 * r| := by
      have hint : (1 : ℤ) ≤ |(M : ℤ) - 2 * r| := Int.one_le_abs (by omega)
      exact_mod_cast hint
    refine hcos_bd _ ?_ ?_
    · have heq : |Real.pi / 2 - Real.pi * r / M| = Real.pi * |(M : ℝ) - 2 * r| / (2 * M) := by
        have h1 : Real.pi / 2 - Real.pi * r / M = (Real.pi / (2 * M)) * ((M : ℝ) - 2 * r) := by
          field_simp [hM_pos.ne']
        rw [h1, abs_mul, abs_of_pos (show 0 < Real.pi / (2 * M) by positivity), div_mul_eq_mul_div]
      rw [heq]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
    · rw [abs_le]
      have h1 : 0 ≤ Real.pi * r / M := by positivity
      have h2 : Real.pi * r / M ≤ Real.pi := by
        rw [div_le_iff₀ hM_pos]
        have : (r : ℝ) ≤ M := Nat.cast_le.2 hrM.le
        nlinarith [Real.pi_pos]
      constructor <;> linarith

/-- **Claim (`claim:shifted-sym-bias-lb`, repaired with odd modulus `M = 2 m - 1`)**:
taking `c = 1 / 100`, for every `m ≥ 3` and every `n ≥ 1`, there exists a symmetric
`exp (-(n / (100 * m^2)))`-biased distribution `D` on `BitString n` such that for every string
`z : BitString n` of Hamming weight at most `m / 2 - 1`, there exists a symmetric Boolean function
`f : BooleanFunction n` with `f (z + x) = false` for all `x ∈ D.support` and
`Pr[f(U) = true] ≥ 1 / m - exp (-(n / (100 * m^2)))`. -/
theorem shifted_sym_bias_lb :
    ∃ c : ℝ, 0 < c ∧ ∀ {m n : ℕ}, 3 ≤ m → 1 ≤ n →
      ∃ D : PMF (BitString n),
        IsSymmetricDist D ∧ IsSmallBias (Real.exp (-c * (n : ℝ) / (m : ℝ) ^ 2)) D ∧
        ∀ z : BitString n, weight z ≤ m / 2 - 1 →
          ∃ f : BooleanFunction n, f.IsSymmetric ∧
            (∀ x ∈ D.support, f (z + x) = false) ∧
            (1 / (m : ℝ)) - Real.exp (-c * (n : ℝ) / (m : ℝ) ^ 2) ≤
              ((uniformOfFintype (BitString n)).toOuterMeasure {x | f x = true}).toReal := by
  classical
  refine ⟨1 / 100, by norm_num, fun {m n} hm3 hn1 => ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  -- Small-`n` regime: if `1 / m ≤ exp (-n / (100 m^2))`, take `D = U` and `f ≡ false`
  by_cases hsmall : 1 / (m : ℝ) ≤ Real.exp (-(1 / 100 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2)
  · refine ⟨uniformOfFintype (BitString n), ?_, ?_, fun _ _ => ⟨fun _ => false,
      fun _ _ _ => rfl, fun _ _ => rfl, ?_⟩⟩
    · intro x y _; simp [uniformOfFintype_apply]
    · exact isSmallBias_uniformOfFintype.mono (Real.exp_pos _).le
    · have : (0 : ℝ) ≤ ((uniformOfFintype (BitString n)).toOuterMeasure {x | (false : Bool) =
      true}).toReal :=
        ENNReal.toReal_nonneg
      linarith
  -- Large-`n` regime: `exp (-n / (100 m^2)) < 1 / m`, so `n > 100 m^2 log m`!
  have hlarge : Real.exp (-(1 / 100 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2) < 1 / (m : ℝ) := not_le.1 hsmall
  have hn_gt_log : 100 * (m : ℝ) ^ 2 * Real.log m < (n : ℝ) := by
    have hlog := Real.log_lt_log (Real.exp_pos _) hlarge
    rw [Real.log_exp, Real.log_div one_ne_zero hm_pos.ne', Real.log_one, zero_sub] at hlog
    rw [neg_mul, neg_div, neg_lt_neg_iff] at hlog
    have h1 := (lt_div_iff₀ (sq_pos_of_pos hm_pos)).1 hlog
    linarith
  set M : ℕ := 2 * m - 1
  have hM_odd : Odd M := ⟨m - 1, by omega⟩
  have hM_ge5 : 5 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hM_lt2m : (M : ℝ) < 2 * m := by exact_mod_cast (by omega : M < 2 * m)
  -- Key decay estimate: `2 * M * exp (-n / (2 M^2)) ≤ exp (-n / (100 m^2))` and `M * exp (-n / (2
  -- M^2)) ≤ 1 / 2`
  have hexp_M : Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) ≤
    Real.exp (-(n : ℝ) / (8 * (m : ℝ) ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have hM2 : 2 * (M : ℝ) ^ 2 ≤ 8 * (m : ℝ) ^ 2 := by nlinarith
    have := div_le_div_of_nonneg_left hn_pos.le (by positivity) hM2
    linarith [show -(n : ℝ) / (2 * (M : ℝ) ^ 2) = -((n : ℝ) / (2 * (M : ℝ) ^ 2)) by ring,
      show -(n : ℝ) / (8 * (m : ℝ) ^ 2) = -((n : ℝ) / (8 * (m : ℝ) ^ 2)) by ring]
  have h4m_decay : 4 * (m : ℝ) * Real.exp (-(n : ℝ) / (16 * (m : ℝ) ^ 2)) ≤ 1 := by
    have hlog4m : Real.log (4 * (m : ℝ)) ≤ (n : ℝ) / (16 * (m : ℝ) ^ 2) := by
      have hm3' : (3 : ℝ) ≤ m := Nat.cast_le.2 hm3
      have hlogm_ge1 : (1 : ℝ) ≤ Real.log m := by
        rw [Real.le_log_iff_exp_le hm_pos]
        linarith [Real.exp_one_lt_d9]
      have h4le : 4 * (m : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
      have hlog_le : Real.log (4 * (m : ℝ)) ≤ 3 * Real.log m := by
        calc Real.log (4 * (m : ℝ)) ≤ Real.log ((m : ℝ) ^ 3) := Real.log_le_log (by positivity) h4le
          _ = 3 * Real.log m := by rw [Real.log_pow]; norm_num
      have hdiv : 6 * Real.log m ≤ (n : ℝ) / (16 * (m : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    calc 4 * (m : ℝ) * Real.exp (-(n : ℝ) / (16 * (m : ℝ) ^ 2))
        = Real.exp (Real.log (4 * (m : ℝ))) * Real.exp (-(n : ℝ) / (16 * (m : ℝ) ^ 2)) := by
          rw [Real.exp_log (by positivity)]
      _ = Real.exp (Real.log (4 * (m : ℝ)) - (n : ℝ) / (16 * (m : ℝ) ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have h2M_decay : 2 * (M : ℝ) * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) ≤
      Real.exp (-(1 / 100 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2) := by
    have hsplit : Real.exp (-(n : ℝ) / (8 * (m : ℝ) ^ 2)) =
        Real.exp (-(n : ℝ) / (16 * (m : ℝ) ^ 2)) * Real.exp (-(n : ℝ) / (16 * (m : ℝ) ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h16_100 : Real.exp (-(n : ℝ) / (16 * (m : ℝ) ^ 2)) ≤
        Real.exp (-(1 / 100 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have : (0 : ℝ) ≤ (n : ℝ) / (m : ℝ) ^ 2 := by positivity
      linarith [show -(n : ℝ) / (16 * (m : ℝ) ^ 2) =
        -(1 / 16 : ℝ) * ((n : ℝ) / (m : ℝ) ^ 2) by ring,
        show -(1 / 100 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2 =
          -(1 / 100 : ℝ) * ((n : ℝ) / (m : ℝ) ^ 2) by ring]
    calc 2 * (M : ℝ) * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2))
        ≤ 4 * (m : ℝ) * Real.exp (-(n : ℝ) / (8 * (m : ℝ) ^ 2)) :=
          mul_le_mul (by linarith) hexp_M (Real.exp_pos _).le (by positivity)
      _ = (4 * (m : ℝ) * Real.exp (-(n : ℝ) / (16 * (m : ℝ) ^ 2))) *
            Real.exp (-(n : ℝ) / (16 * (m : ℝ) ^ 2)) := by rw [hsplit]; ring
      _ ≤ 1 * Real.exp (-(1 / 100 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2) :=
          mul_le_mul h4m_decay h16_100 (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-(1 / 100 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2) := one_mul _
  -- Master root-of-unity sum identity for residue `a < M` and character `S : Finset (Fin n)`
  let ζ (r : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (M : ℂ))
  have hroot_filter (w a : ℕ) (ha : a < M) :
      (∑ r : Fin M, ζ r ^ (w : ℤ) * (ζ r) ^ (-(a : ℤ))) =
        if w % M = a then (M : ℂ) else 0 := by
    have hpow (r : Fin M) : ζ r ^ (w : ℤ) * ζ r ^ (-(a : ℤ)) =
        (Complex.exp (2 * Real.pi * Complex.I * (((w : ℤ) -
          (a : ℤ) : ℤ) : ℂ) / (M : ℂ))) ^ r.1 := by
      simp only [ζ, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hpow]
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((w : ℤ) - (a : ℤ) : ℤ) : ℂ) / (M : ℂ))
    by_cases hmod : w % M = a
    · simp only [hmod, ↓reduceIte]
      have hω1 : ω = 1 := by
        have hdvd : (M : ℤ) ∣ ((w : ℤ) - (a : ℤ)) := by
          refine ⟨((w / M : ℕ) : ℤ), ?_⟩
          have hdiv := Nat.div_add_mod w M
          rw [hmod] at hdiv
          have hdivz : (M : ℤ) * ((w / M : ℕ) : ℤ) + (a : ℤ) = (w : ℤ) := by exact_mod_cast hdiv
          linarith
        rcases hdvd with ⟨q, hq⟩
        simp only [ω, hq]
        have heq : 2 * Real.pi * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) / (M : ℂ) =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [(Nat.cast_ne_zero.2 (by omega : M ≠ 0) : (M : ℂ) ≠ 0)]
        rw [heq]
        exact Complex.exp_int_mul_two_pi_mul_I q
      simp [hω1]
    · simp only [hmod, ↓reduceIte]
      have hω_ne1 : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨q, hq⟩
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have heq : (((w : ℤ) - (a : ℤ) : ℤ) : ℂ) = ((q * (M : ℤ) : ℤ) : ℂ) := by
          have hmul : (2 * Real.pi * Complex.I) * (((w : ℤ) - (a : ℤ) : ℤ) : ℂ) =
              (2 * Real.pi * Complex.I) * ((q * (M : ℤ) : ℤ) : ℂ) := by
            have h' := congrArg (· * (M : ℂ)) hq
            simp only [div_mul_cancel₀ _ hM_ne] at h'
            push_cast at h' ⊢
            linear_combination h'
          exact mul_left_cancel₀ h2piI hmul
        have hint : (w : ℤ) - (a : ℤ) = q * (M : ℤ) := by exact_mod_cast heq
        have hmod' : (w : ℤ) % M = (a : ℤ) % M := by
          have : (w : ℤ) = (a : ℤ) + (M : ℤ) * q := by linarith
          rw [this, Int.add_mul_emod_self_left]
        rw [Int.emod_eq_of_lt (Nat.cast_nonneg a) (by exact_mod_cast ha)] at hmod'
        exact hmod (by exact_mod_cast hmod')
      have hωM : ω ^ M = 1 := by
        simp only [ω, ← Complex.exp_nat_mul]
        have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have heq : (M : ℂ) * (2 * Real.pi * Complex.I * (((w : ℤ) - (a : ℤ) : ℤ) : ℂ) / (M : ℂ)) =
            (((w : ℤ) - (a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hM_ne]
        rw [heq]
        exact Complex.exp_int_mul_two_pi_mul_I ((w : ℤ) - (a : ℤ))
      have hgeom : (ω - 1) * ∑ r : Fin M, ω ^ r.1 = ω ^ M - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun r => ω ^ r) M, mul_comm, geom_sum_mul]
      rw [hωM, sub_self] at hgeom
      exact (mul_eq_zero.1 hgeom).resolve_left (sub_ne_zero.2 hω_ne1)
  have hchar_sum (S : Finset (Fin n)) (r : ℕ) :
      ∑ x : BitString n, (ζ r) ^ (weight x) * chi ℂ S x =
        (1 - ζ r) ^ #S * (1 + ζ r) ^ (n - #S) := by
    have hterm (x : BitString n) :
        (ζ r) ^ (weight x) * chi ℂ S x =
          ∏ i : Fin n,
            (if x i = true then ζ r else 1) * (if i ∈ S then (signVal (x i) : ℂ) else 1) := by
      have hwt : (ζ r) ^ (weight x) = ∏ i : Fin n, if x i = true then ζ r else 1 := by
        rw [weight, prod_ite, prod_const_one, mul_one, prod_const]
      have hchi : chi ℂ S x = ∏ i : Fin n, if i ∈ S then (signVal (x i) : ℂ) else 1 := by
        rw [chi, prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
        refine prod_congr rfl fun i _ => by cases x i <;> norm_num [signVal]
      rw [hwt, hchi, prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum
      (fun (i : Fin n) (b : Bool) =>
        (if b = true then ζ r else 1) * (if i ∈ S then (signVal b : ℂ) else 1))]
    have hfac (i : Fin n) :
        ∑ b : Bool, (if b = true then ζ r else 1) * (if i ∈ S then (signVal b : ℂ) else 1) =
          if i ∈ S then 1 - ζ r else 1 + ζ r := by
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, Bool.false_eq_true, signVal]
        push_cast; ring
      · simp only [hi, ↓reduceIte, Bool.false_eq_true]
        ring
    simp_rw [hfac]
    rw [prod_ite, prod_const, prod_const]
    have hcard_in : #(univ.filter fun i : Fin n => i ∈ S) = #S := by
      rw [filter_mem_eq_inter, univ_inter]
    have hcard_out : #(univ.filter fun i : Fin n => i ∉ S) = n - #S := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => i ∈ S)
      rw [hcard_in, card_univ, Fintype.card_fin] at h; omega
    rw [hcard_in, hcard_out]
  -- Residue count & parity sum bound for any `a < M` and `S`
  have hres_bound (a : ℕ) (ha : a < M) (S : Finset (Fin n)) :
      ‖(∑ x ∈ univ.filter (fun x : BitString n => weight x % M = a), chi ℂ S x) -
        (if S = ∅ then (2 : ℂ) ^ n / (M : ℂ) else 0)‖ ≤
      (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) := by
    have hsum_filt : (M : ℂ) * ∑ x ∈ univ.filter (fun x : BitString n => weight x % M =
      a), chi ℂ S x =
        ∑ r : Fin M, (ζ r) ^ (-(a : ℤ)) * ((1 - ζ r) ^ #S * (1 + ζ r) ^ (n - #S)) := by
      have h1 : (M : ℂ) * ∑ x ∈ univ.filter (fun x : BitString n => weight x % M = a), chi ℂ S x =
          ∑ x : BitString n, (∑ r : Fin M,
            ζ r ^ (weight x : ℤ) * ζ r ^ (-(a : ℤ))) * chi ℂ S x := by
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun x _ => ?_
        rw [hroot_filter (weight x) a ha]
        split_ifs <;> ring
      rw [h1]
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← hchar_sum S r.1, mul_sum]
      refine sum_congr rfl fun x _ => by rw [zpow_natCast]; ring
    have hr0 : (ζ 0) ^ (-(a : ℤ)) * ((1 - ζ 0) ^ #S * (1 + ζ 0) ^ (n - #S)) =
        if S = ∅ then (2 : ℂ) ^ n else 0 := by
      have hζ0 : ζ 0 = 1 := by simp [ζ]
      rw [hζ0, one_zpow, one_mul, sub_self, show (1 : ℂ) + 1 = 2 by norm_num]
      by_cases hS : S = ∅
      · simp only [hS, ↓reduceIte, card_empty, pow_zero, Nat.sub_zero, one_mul]
      · have hpos : 0 < #S := card_pos.2 (nonempty_iff_ne_empty.2 hS)
        simp only [hS, ↓reduceIte, zero_pow hpos.ne', zero_mul]
    have hdiff_eq : (M : ℂ) * ((∑ x ∈ univ.filter (fun x : BitString n => weight x % M =
      a), chi ℂ S x) -
        (if S = ∅ then (2 : ℂ) ^ n / (M : ℂ) else 0)) =
        ∑ r ∈ (univ : Finset (Fin M)).erase ⟨0, by omega⟩,
          (ζ r) ^ (-(a : ℤ)) * ((1 - ζ r) ^ #S * (1 + ζ r) ^ (n - #S)) := by
      rw [mul_sub, hsum_filt, ← add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin M)), hr0]
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      split_ifs
      · rw [mul_div_cancel₀ _ hM_ne]; ring
      · simp
    have hnorm_rhs : ‖∑ r ∈ (univ : Finset (Fin M)).erase ⟨0, by omega⟩,
        (ζ r) ^ (-(a : ℤ)) * ((1 - ζ r) ^ #S * (1 + ζ r) ^ (n - #S))‖ ≤
        ((M - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2))) := by
      calc _ ≤ ∑ r ∈ (univ : Finset (Fin M)).erase ⟨0, by omega⟩,
              ‖(ζ r) ^ (-(a : ℤ)) * ((1 - ζ r) ^ #S * (1 + ζ r) ^ (n - #S))‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ (univ : Finset (Fin M)).erase ⟨0, by omega⟩,
              (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) := by
            refine sum_le_sum fun r hr => ?_
            have hr_ne0 : r.1 ≠ 0 := fun h => (ne_of_mem_erase hr) (Fin.ext h)
            have hnorm_ζ : ‖ζ r‖ = 1 := by
              simp only [ζ]
              rw [show 2 * Real.pi * Complex.I * (r.1 : ℂ) / (M : ℂ) =
                ((2 * Real.pi * r.1 / M : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            obtain ⟨hadd, hsub⟩ := norm_one_pm_root_le hM_odd (by omega) (by omega : 1 ≤ r.1) r.2
            rw [norm_mul, norm_zpow, hnorm_ζ, one_zpow, one_mul, norm_mul, norm_pow, norm_pow]
            have hcard_le : #S ≤ n := (card_le_univ S).trans (by simp)
            calc ‖1 - ζ r‖ ^ #S * ‖1 + ζ r‖ ^ (n - #S)
                ≤ (2 * Real.exp (-(1 / (2 * (M : ℝ) ^ 2)))) ^ #S *
                    (2 * Real.exp (-(1 / (2 * (M : ℝ) ^ 2)))) ^ (n - #S) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsub _)
                    (pow_le_pow_left₀ (norm_nonneg _) hadd _) (by positivity) (by positivity)
              _ = (2 * Real.exp (-(1 / (2 * (M : ℝ) ^ 2)))) ^ n := by
                  rw [← pow_add, Nat.add_sub_of_le hcard_le]
              _ = (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) := by
                  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ = ((M - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2))) := by
            rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    have hnorm_eq := congrArg norm hdiff_eq
    rw [norm_mul, Complex.norm_natCast] at hnorm_eq
    have hM_le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 (Nat.sub_le M 1)
    have h1 : (M : ℝ) * ‖(∑ x ∈ univ.filter (fun x : BitString n => weight x % M = a), chi ℂ S x) -
        (if S = ∅ then (2 : ℂ) ^ n / (M : ℂ) else 0)‖ ≤
        (M : ℝ) * ((2 : ℝ) ^ n * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2))) := by
      rw [hnorm_eq]
      exact hnorm_rhs.trans (mul_le_mul_of_nonneg_right hM_le (by positivity))
    exact le_of_mul_le_mul_left h1 hM_pos
  -- Construct `D` = uniform on `A = {x | weight x % M = 0}`
  let A : Finset (BitString n) := univ.filter fun x => weight x % M = 0
  have hA_ne : A.Nonempty := ⟨fun _ => false, mem_filter.2 ⟨mem_univ _, by simp [weight]⟩⟩
  let D : PMF (BitString n) := uniformOfFinset A hA_ne
  have hA_card_lb : (2 : ℝ) ^ n / (2 * (M : ℝ)) ≤ (#A : ℝ) := by
    have h0 := hres_bound 0 (by omega) ∅
    simp only [↓reduceIte, chi_empty, sum_const, nsmul_eq_mul, mul_one] at h0
    have hre : |(#A : ℝ) - (2 : ℝ) ^ n / (M : ℝ)| ≤
      (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) := by
      have hcast : ((#A : ℂ) - (2 : ℂ) ^ n / (M : ℂ)) =
        (((#A : ℝ) - (2 : ℝ) ^ n / (M : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h0
      exact h0
    have hM_small : (M : ℝ) * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) ≤ 1 / 2 := by
      have h1 : 2 * (M : ℝ) * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) ≤ 1 / (m : ℝ) :=
        h2M_decay.trans hlarge.le
      have hm3' : (3 : ℝ) ≤ m := Nat.cast_le.2 hm3
      have : 1 / (m : ℝ) ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hm3'
      linarith
    have h1 := (abs_le.1 hre).1
    have h2 : (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) ≤
      (2 : ℝ) ^ n / (2 * (M : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ (2 : ℝ) ^ n := by positivity
      nlinarith
    linarith [show (2 : ℝ) ^ n / (M : ℝ) - (2 : ℝ) ^ n / (2 * (M : ℝ)) =
      (2 : ℝ) ^ n / (2 * (M : ℝ)) by ring]
  refine ⟨D, ?_, ?_, ?_⟩
  · -- Symmetry of `D`
    intro x y hxy
    simp only [D, uniformOfFinset_apply, A, mem_filter, mem_univ, true_and, hxy]
  · -- Small bias `exp (-n / (100 m^2))`
    intro S hS
    have hS_ne : S ≠ ∅ := hS.ne_empty
    have hbias_eq' : bias D S = (∑ x ∈ A, chi ℝ S x) / (#A : ℝ) := by
      rw [bias, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ A)]
      have h1 : ∑ x ∈ univ.filter (fun x => x ∈ A), (D x).toReal * chi ℝ S x =
          (∑ x ∈ A, chi ℝ S x) / (#A : ℝ) := by
        rw [filter_mem_eq_inter, univ_inter, sum_div]
        refine sum_congr rfl fun x hx => ?_
        simp only [D, uniformOfFinset_apply, hx, ↓reduceIte, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, div_eq_inv_mul]
      have h2 : ∑ x ∈ univ.filter (fun x => x ∉ A), (D x).toReal * chi ℝ S x = 0 :=
        sum_eq_zero fun x hx => by
          have hnot : x ∉ A := (mem_filter.1 hx).2
          simp [D, uniformOfFinset_apply, hnot]
      rw [h1, h2, add_zero]
    rw [hbias_eq', abs_div, abs_of_pos (a := (#A : ℝ)) (Nat.cast_pos.2 hA_ne.card_pos)]
    have hrb := hres_bound 0 (by omega) S
    simp only [hS_ne, ↓reduceIte, sub_zero] at hrb
    have hsum_cast : (∑ x ∈ A, chi ℂ S x) = ((∑ x ∈ A, chi ℝ S x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [chi, Complex.ofReal_prod]
      refine prod_congr rfl fun i _ => by cases x i <;> simp
    rw [hsum_cast, Complex.norm_real, Real.norm_eq_abs] at hrb
    calc |∑ x ∈ A, chi ℝ S x| / (#A : ℝ)
        ≤ ((2 : ℝ) ^ n * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2))) / ((2 : ℝ) ^ n / (2 * (M : ℝ))) :=
          div_le_div₀ (by positivity) hrb (by positivity) hA_card_lb
      _ = 2 * (M : ℝ) * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) := by
          field_simp [(show (2 : ℝ) ^ n ≠ 0 by positivity), hM_pos.ne']
      _ ≤ Real.exp (-(1 / 100 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2) := h2M_decay
  · -- Distinguishing symmetric function `f(x) = decide (weight x % M = m - 1 ∨ weight x % M = m)`
    intro z hz
    let f : BooleanFunction n := fun x => decide (weight x % M = m - 1 ∨ weight x % M = m)
    refine ⟨f, fun x y hxy => by simp [f, hxy], ?_, ?_⟩
    · -- `f (z + x) = false` for all `x ∈ D.support`
      intro x hx
      have hxA : x ∈ A := by
        rw [PMF.mem_support_iff] at hx
        by_contra hnot
        exact hx (by simp [D, uniformOfFinset_apply, hnot])
      have hx_mod : weight x % M = 0 := (mem_filter.1 hxA).2
      -- Hamming weight triangle inequality: `|weight (z + x) - weight x| ≤ weight z`
      have htri1 : weight (z + x) ≤ weight x + weight z := by
        simp only [weight]
        have hsub : (univ.filter fun i : Fin n => (z + x) i = true) ⊆
            (univ.filter fun i : Fin n => x i = true) ∪ (univ.filter fun i : Fin n => z i =
              true) := by
          intro i hi
          simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hi ⊢
          revert hi; cases z i <;> cases x i <;> decide
        exact (card_le_card hsub).trans (card_union_le _ _)
      have htri2 : weight x ≤ weight (z + x) + weight z := by
        have hsub : (univ.filter fun i : Fin n => x i = true) ⊆
            (univ.filter fun i : Fin n => (z + x) i = true) ∪ (univ.filter fun i : Fin n => z i =
              true) := by
          intro i hi
          simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hi ⊢
          revert hi; cases z i <;> cases x i <;> decide
        exact (card_le_card hsub).trans (card_union_le _ _)
      simp only [f, decide_eq_false_iff_not]
      obtain ⟨q, hq⟩ : ∃ q, weight x = M * q := Nat.dvd_of_mod_eq_zero hx_mod
      rintro (h1 | h2) <;>
      · have hmod_zx : weight (z + x) % M = m - 1 ∨ weight (z + x) % M = m := by
          first | exact Or.inl h1 | exact Or.inr h2
        -- Let `r = weight (z + x) % M`; either `weight (z + x) ≥ weight x` (`r ≤ weight z`) or `<`
        -- (`M - r ≤ weight z`)
        by_cases hge : weight x ≤ weight (z + x)
        · have hdiff : weight (z + x) - weight x ≤ m / 2 - 1 := by omega
          have hrem : weight (z + x) % M = weight (z + x) - weight x := by
            have hdec : weight (z + x) = M * q + (weight (z + x) - weight x) := by omega
            conv_lhs => rw [hdec]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hdiff : weight x - weight (z + x) ≤ m / 2 - 1 := by omega
          have hq1 : 1 ≤ q := by rcases q with _ | q' <;> omega
          have hrem : weight (z + x) % M = M - (weight x - weight (z + x)) := by
            have hdec : weight (z + x) = M * (q - 1) + (M - (weight x - weight (z + x))) := by
              have : M * q = M * (q - 1) + M := by
                cases q with | zero => omega | succ q' => simp [Nat.mul_succ]
              omega
            conv_lhs => rw [hdec]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
    · -- `Pr[f(U) = true] ≥ 2 / M - 2 * exp (-n / (2 M^2)) ≥ 1 / m - exp (-n / (100 m^2))`
      have hres_prob (a : ℕ) (ha : a < M) :
          (1 / (M : ℝ)) - Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) ≤
            (#(univ.filter fun x : BitString n => weight x % M = a) : ℝ) / (2 : ℝ) ^ n := by
        have h0 := hres_bound a ha ∅
        simp only [↓reduceIte, chi_empty, sum_const, nsmul_eq_mul, mul_one] at h0
        have hcast : ((#(univ.filter fun x : BitString n => weight x % M = a) : ℂ) -
            (2 : ℂ) ^ n / (M : ℂ)) =
            (((#(univ.filter fun x : BitString n => weight x % M = a) : ℝ) -
              (2 : ℝ) ^ n / (M : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h0
        have h1 := (abs_le.1 h0).1
        rw [le_div_iff₀ (by positivity)]
        have h2 : ((1 / (M : ℝ)) - Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2))) * (2 : ℝ) ^ n =
            (2 : ℝ) ^ n / (M : ℝ) - (2 : ℝ) ^ n * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) := by ring
        linarith
      have hprob_eq : ((uniformOfFintype (BitString n)).toOuterMeasure {x | f x =
        true}).toReal =
          (#(univ.filter fun x : BitString n => weight x % M = m - 1) : ℝ) / (2 : ℝ) ^ n +
          (#(univ.filter fun x : BitString n => weight x % M = m) : ℝ) / (2 : ℝ) ^ n := by
        rw [toOuterMeasure_apply_toReal]
        trans (∑ a ∈ univ.filter (fun x : BitString n => f x = true),
          ((uniformOfFintype (BitString n)) a).toReal)
        · rw [sum_filter]
          refine sum_congr rfl fun a _ => by by_cases ha : f a = true <;> simp [ha]
        have hdisj : Disjoint (univ.filter fun x : BitString n => weight x % M = m - 1)
            (univ.filter fun x : BitString n => weight x % M = m) :=
          disjoint_left.2 fun x h1 h2 => by
            have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
        have hunion : (univ.filter fun x : BitString n => f x = true) =
            (univ.filter fun x : BitString n => weight x % M = m - 1) ∪
            (univ.filter fun x : BitString n => weight x % M = m) := by
          ext x; simp [f]
        rw [hunion, sum_union hdisj]
        simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv,
          ENNReal.toReal_pow, ENNReal.toReal_ofNat, sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hprob_eq]
      have hp1 := hres_prob (m - 1) (by omega)
      have hp2 := hres_prob m (by omega)
      have h2M_ge : 1 / (m : ℝ) ≤ 2 / (M : ℝ) := by
        rw [div_le_div_iff₀ hm_pos hM_pos]; linarith
      have h2exp : 2 * Real.exp (-(n : ℝ) / (2 * (M : ℝ) ^ 2)) ≤
          Real.exp (-(1 / 100 : ℝ) * (n : ℝ) / (m : ℝ) ^ 2) := by
        refine le_trans ?_ h2M_decay
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
        nlinarith [Real.exp_pos (-(n : ℝ) / (2 * (M : ℝ) ^ 2))]
      linarith [show (1 / (M : ℝ)) + (1 / (M : ℝ)) = 2 / (M : ℝ) by ring]

end Papers.arxiv_2405_13143
