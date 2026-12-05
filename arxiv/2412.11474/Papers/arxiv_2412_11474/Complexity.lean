module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shuriya, S. Vimal Kumar, K.
   Bagyalakshmi, "Noise-Resilient Homomorphic Encryption: A Framework for Secure Data Processing
   in Health care Domain", arXiv:2412.11474, https://arxiv.org/abs/2412.11474. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_11474/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Computational Complexity Analysis for HIM

This module formalizes the asymptotic complexity expressions stated in Section 3
(*Computational complexity*, `main.tex`, lines 400–428,
`arXiv:2412.11474`) using Mathlib's `Asymptotics.IsBigO` (`=O[Filter.atTop]`), proves the
resulting aggregate bound for `T_Tot(n)`, proves unconditional non-vacuity of the component
predicates, and refutes the paper's claim (`main.tex:405`) that generating an `n`-bit prime
with the Sieve of Eratosthenes runs in `O(n^k)` with `k = 1`.

## Main definitions

* `Papers.arxiv_2412_11474.HasKeygenComplexity`: `T_Keygen(n) = O(n^k) + O(log^2 n)`
  (`main.tex:403`).
* `Papers.arxiv_2412_11474.HasEncryptComplexity`: `T_Encryp(n) = O(n^2) + O(k * m)`
  (`main.tex:407`).
* `Papers.arxiv_2412_11474.HasDecryptComplexity`: `T_Decryp(n) = O(n * log n) + O(m^2)`
  (`main.tex:411`).
* `Papers.arxiv_2412_11474.HasAddComplexity` and
  `Papers.arxiv_2412_11474.HasMulComplexity`: `T_ADD(n) = O(n)` and `T_MUL(n) = O(n^2)`
  (`main.tex:415-416`).
* `Papers.arxiv_2412_11474.HasBootstrapComplexity`: `T_BST(n) = O(n^3) + O(n * log n)`
  (`main.tex:420`).
* `Papers.arxiv_2412_11474.totalComplexity`:
  `T_Tot(n) = T_Keygen(n) + T_Encryp(n) + T_Decryp(n) + T_Eval(n) + T_BST(n)` (`main.tex:424`).

## Main results

* `Papers.arxiv_2412_11474.bootstrap_complexity_isBigO_cube`: `T_BST(n) = O(n^3)`.
* `Papers.arxiv_2412_11474.total_complexity_isBigO` and
  `Papers.arxiv_2412_11474.total_complexity_isBigO_cube`: aggregate bound
  `T_Tot(n) = O(n^(max k 3))`, and `O(n^3)` whenever `k ≤ 3` (bootstrapping dominates).
* `Papers.arxiv_2412_11474.complexity_hypotheses_nonvacuous`: unconditional concrete witness
  inhabiting all component complexity predicates simultaneously.
* `Papers.arxiv_2412_11474.refute_sieve_bitlength_poly` and
  `Papers.arxiv_2412_11474.refute_sieve_bitlength_linear`: the `2^(n - 1)` lower bound on
  sieving integers up to an `n`-bit prime is not `O(n^k)` for any `k : ℕ` (in particular not
  `O(n^1)` as claimed in `main.tex:405`).
-/

public section

namespace Papers.arxiv_2412_11474

open Asymptotics Filter

/-- Key generation time complexity `T_Keygen(n) = O(n^k) + O(log^2 n)` (`main.tex:403`). -/
def HasKeygenComplexity (T : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ T₁ T₂ : ℕ → ℝ,
    (∀ n, T n = T₁ n + T₂ n) ∧
    T₁ =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ k) ∧
    T₂ =O[atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2)

/-- Encryption time complexity `T_Encryp(n) = O(n^2) + O(k * m)` for fixed parameters `k, m`
(`main.tex:407`). -/
def HasEncryptComplexity (T : ℕ → ℝ) (k m : ℕ) : Prop :=
  ∃ T₁ T₂ : ℕ → ℝ,
    (∀ n, T n = T₁ n + T₂ n) ∧
    T₁ =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
    T₂ =O[atTop] (fun _ : ℕ ↦ ((k * m : ℕ) : ℝ))

/-- Decryption time complexity `T_Decryp(n) = O(n * log n) + O(m^2)` for fixed degree bound `m`
(`main.tex:411`). -/
def HasDecryptComplexity (T : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ T₁ T₂ : ℕ → ℝ,
    (∀ n, T n = T₁ n + T₂ n) ∧
    T₁ =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
    T₂ =O[atTop] (fun _ : ℕ ↦ ((m ^ 2 : ℕ) : ℝ))

/-- Homomorphic addition time complexity `T_ADD(n) = O(n)` (`main.tex:415`). -/
def HasAddComplexity (T : ℕ → ℝ) : Prop :=
  T =O[atTop] (fun n : ℕ ↦ (n : ℝ))

/-- Homomorphic multiplication time complexity `T_MUL(n) = O(n^2)` (`main.tex:416`). -/
def HasMulComplexity (T : ℕ → ℝ) : Prop :=
  T =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)

/-- Bootstrapping time complexity `T_BST(n) = O(n^3) + O(n * log n)` (`main.tex:420`). -/
def HasBootstrapComplexity (T : ℕ → ℝ) : Prop :=
  ∃ T₁ T₂ : ℕ → ℝ,
    (∀ n, T n = T₁ n + T₂ n) ∧
    T₁ =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) ∧
    T₂ =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ))

/-- Overall HIM time complexity (`main.tex:424`):
`T_Tot(n) = T_Keygen(n) + T_Encryp(n) + T_Decryp(n) + T_Eval(n) + T_BST(n)`. -/
def totalComplexity (TKeygen TEnc TDec TEval TBst : ℕ → ℝ) (n : ℕ) : ℝ :=
  TKeygen n + TEnc n + TDec n + TEval n + TBst n

private theorem isBigO_pow_pow_of_le {a b : ℕ} (hab : a ≤ b) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg hn0 a), Real.norm_of_nonneg (pow_nonneg hn0 b)]
  exact pow_le_pow_right₀ hn1 hab

private theorem isBigO_const_pow (c : ℝ) (d : ℕ) :
    (fun _ : ℕ ↦ c) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d) := by
  refine IsBigO.of_bound |c| ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ hn1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  nlinarith [abs_nonneg c]

/-- `(Real.log n)^2 = O(n^2)` as `n → ∞`. -/
theorem isBigO_log_sq_sq :
    (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hn0
    linarith
  rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

/-- `n * Real.log n = O(n^2)` as `n → ∞`. -/
theorem isBigO_mul_log_sq :
    (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hn0
    linarith
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg hn0.le hlog0), Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

/-- Bootstrapping complexity `O(n^3) + O(n * log n)` simplifies to `O(n^3)` (`main.tex:420`). -/
theorem bootstrap_complexity_isBigO_cube {TBst : ℕ → ℝ} (hBst : HasBootstrapComplexity TBst) :
    TBst =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  obtain ⟨T₁, T₂, hsum, h1, h2⟩ := hBst
  have heq : TBst = T₁ + T₂ := funext hsum
  rw [heq]
  exact h1.add (h2.trans (isBigO_mul_log_sq.trans (isBigO_pow_pow_of_le (by norm_num))))

/-- Aggregate time complexity bound (`main.tex:402-425`): for fixed parameters `k, m`, if every
HIM phase meets its Section 3 asymptotic specification (with `TEval = TAdd + TMul`), then
`totalComplexity` is `O(n^(max k 3))`. -/
theorem total_complexity_isBigO {TKeygen TEnc TDec TAdd TMul TBst : ℕ → ℝ} {k m : ℕ}
    (hKey : HasKeygenComplexity TKeygen k)
    (hEnc : HasEncryptComplexity TEnc k m)
    (hDec : HasDecryptComplexity TDec m)
    (hAdd : HasAddComplexity TAdd)
    (hMul : HasMulComplexity TMul)
    (hBst : HasBootstrapComplexity TBst) :
    totalComplexity TKeygen TEnc TDec (fun n ↦ TAdd n + TMul n) TBst =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ max k 3) := by
  have hk_le : k ≤ max k 3 := le_max_left k 3
  have h3_le : 3 ≤ max k 3 := le_max_right k 3
  have h2_le : 2 ≤ max k 3 := le_trans (by norm_num) h3_le
  have h1_le : 1 ≤ max k 3 := le_trans (by norm_num) h3_le
  have hKeyO : TKeygen =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ max k 3) := by
    obtain ⟨T₁, T₂, hsum, h1, h2⟩ := hKey
    have heq : TKeygen = T₁ + T₂ := funext hsum
    rw [heq]
    exact (h1.trans (isBigO_pow_pow_of_le hk_le)).add
      (h2.trans (isBigO_log_sq_sq.trans (isBigO_pow_pow_of_le h2_le)))
  have hEncO : TEnc =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ max k 3) := by
    obtain ⟨T₁, T₂, hsum, h1, h2⟩ := hEnc
    have heq : TEnc = T₁ + T₂ := funext hsum
    rw [heq]
    exact (h1.trans (isBigO_pow_pow_of_le h2_le)).add
      (h2.trans (isBigO_const_pow _ (max k 3)))
  have hDecO : TDec =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ max k 3) := by
    obtain ⟨T₁, T₂, hsum, h1, h2⟩ := hDec
    have heq : TDec = T₁ + T₂ := funext hsum
    rw [heq]
    exact (h1.trans (isBigO_mul_log_sq.trans (isBigO_pow_pow_of_le h2_le))).add
      (h2.trans (isBigO_const_pow _ (max k 3)))
  have hAddO : TAdd =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ max k 3) := by
    have hpow1 : (fun n : ℕ ↦ (n : ℝ)) = (fun n : ℕ ↦ (n : ℝ) ^ 1) := by
      funext n; simp
    rw [HasAddComplexity, hpow1] at hAdd
    exact hAdd.trans (isBigO_pow_pow_of_le h1_le)
  have hMulO : TMul =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ max k 3) :=
    hMul.trans (isBigO_pow_pow_of_le h2_le)
  have hBstO : TBst =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ max k 3) :=
    (bootstrap_complexity_isBigO_cube hBst).trans (isBigO_pow_pow_of_le h3_le)
  have hfun :
      totalComplexity TKeygen TEnc TDec (fun n ↦ TAdd n + TMul n) TBst =
        ((((TKeygen + TEnc) + TDec) + (TAdd + TMul)) + TBst) := by
    funext n
    unfold totalComplexity
    simp [Pi.add_apply]
  rw [hfun]
  exact (((hKeyO.add hEncO).add hDecO).add (hAddO.add hMulO)).add hBstO

/-- When `k ≤ 3`, bootstrapping (`O(n^3)`) dominates the aggregate HIM complexity
(`main.tex:418-425`). -/
theorem total_complexity_isBigO_cube {TKeygen TEnc TDec TAdd TMul TBst : ℕ → ℝ} {k m : ℕ}
    (hk : k ≤ 3)
    (hKey : HasKeygenComplexity TKeygen k)
    (hEnc : HasEncryptComplexity TEnc k m)
    (hDec : HasDecryptComplexity TDec m)
    (hAdd : HasAddComplexity TAdd)
    (hMul : HasMulComplexity TMul)
    (hBst : HasBootstrapComplexity TBst) :
    totalComplexity TKeygen TEnc TDec (fun n ↦ TAdd n + TMul n) TBst =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  have hmax : max k 3 = 3 := max_eq_right hk
  simpa [hmax] using total_complexity_isBigO hKey hEnc hDec hAdd hMul hBst

/-- Unconditional joint non-vacuity witness showing all six Section 3 complexity predicates are
simultaneously satisfied by concrete nontrivial cost functions (for `k = 2, m = 4`). -/
theorem complexity_hypotheses_nonvacuous :
    ∃ (TKeygen TEnc TDec TAdd TMul TBst : ℕ → ℝ),
      HasKeygenComplexity TKeygen 2 ∧
      HasEncryptComplexity TEnc 2 4 ∧
      HasDecryptComplexity TDec 4 ∧
      HasAddComplexity TAdd ∧
      HasMulComplexity TMul ∧
      HasBootstrapComplexity TBst := by
  refine ⟨
    fun n ↦ (n : ℝ) ^ 2 + (Real.log (n : ℝ)) ^ 2,
    fun n ↦ (n : ℝ) ^ 2 + ((2 * 4 : ℕ) : ℝ),
    fun n ↦ (n : ℝ) * Real.log (n : ℝ) + ((4 ^ 2 : ℕ) : ℝ),
    fun n ↦ (n : ℝ),
    fun n ↦ (n : ℝ) ^ 2,
    fun n ↦ (n : ℝ) ^ 3 + (n : ℝ) * Real.log (n : ℝ),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, _, fun _ ↦ rfl, isBigO_refl _ _, isBigO_refl _ _⟩
  · exact ⟨_, _, fun _ ↦ rfl, isBigO_refl _ _, isBigO_refl _ _⟩
  · exact ⟨_, _, fun _ ↦ rfl, isBigO_refl _ _, isBigO_refl _ _⟩
  · exact isBigO_refl _ _
  · exact isBigO_refl _ _
  · exact ⟨_, _, fun _ ↦ rfl, isBigO_refl _ _, isBigO_refl _ _⟩

/-- **Refutation of the Sieve of Eratosthenes Bit-Length Complexity Claim (`main.tex:405`)**:
With `n` denoting the bit-length of the prime to be generated, sieving integers up to the
smallest `n`-bit value `2^(n - 1)` takes at least `2^(n - 1)` steps, which is NOT `O(n^k)` for
any polynomial exponent `k : ℕ`. -/
theorem refute_sieve_bitlength_poly (k : ℕ) :
    ¬ ((fun n : ℕ ↦ (2 : ℝ) ^ (n - 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ k)) := by
  intro hO
  rw [isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k / (2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  let B : ℝ := max C 1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hinv : (0 : ℝ) < (2 * B)⁻¹ := inv_pos.mpr (by linarith)
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k / (2 : ℝ) ^ n < (2 * B)⁻¹ :=
    (tendsto_order.mp htend).2 _ hinv
  have hboth := (hC.and hsmall).and (eventually_ge_atTop 1)
  obtain ⟨n, ⟨hbound, hlt⟩, hn1⟩ := hboth.exists
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ']
  have hpos_den : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnorm_lhs : ‖(2 : ℝ) ^ (n - 1)‖ = (2 : ℝ) ^ (n - 1) :=
    Real.norm_of_nonneg (by positivity)
  have hnorm_rhs : ‖(n : ℝ) ^ k‖ = (n : ℝ) ^ k :=
    Real.norm_of_nonneg (by positivity)
  rw [hnorm_lhs, hnorm_rhs] at hbound
  have hCleB : C ≤ B := le_max_left C 1
  have hpow_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
  have hboundB : (2 : ℝ) ^ (n - 1) ≤ B * (n : ℝ) ^ k :=
    le_trans hbound (mul_le_mul_of_nonneg_right hCleB hpow_nonneg)
  have hdiv : (n : ℝ) ^ k < (2 * B)⁻¹ * (2 : ℝ) ^ n := (div_lt_iff₀ hpos_den).mp hlt
  rw [h2pow] at hdiv
  have hcancel : (2 * B)⁻¹ * (2 * (2 : ℝ) ^ (n - 1)) = (2 : ℝ) ^ (n - 1) / B := by
    field_simp
  rw [hcancel] at hdiv
  have hlt2 : B * (n : ℝ) ^ k < (2 : ℝ) ^ (n - 1) := by
    have := (lt_div_iff₀ hBpos).mp hdiv
    linarith
  linarith

/-- Specialization of `refute_sieve_bitlength_poly` to `k = 1`, directly refuting `main.tex:405`
("`$k = 1$` for Sieve of Eratosthenes"). -/
theorem refute_sieve_bitlength_linear :
    ¬ ((fun n : ℕ ↦ (2 : ℝ) ^ (n - 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 1)) :=
  refute_sieve_bitlength_poly 1

end Papers.arxiv_2412_11474
