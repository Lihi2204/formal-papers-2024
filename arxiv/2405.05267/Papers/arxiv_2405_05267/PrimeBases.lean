module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Bispels, Muhammet Boran, Steven J.
   Miller, Eliel Sosis, Daniel Tsai, "$v$-Palindromes: An Analogy to the Palindromes",
   arXiv:2405.05267 (v1), https://arxiv.org/abs/2405.05267v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05267.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Infinite Families of $v$-Palindromes in Bases $p + 1$, $p^2 + 1$, and $10$

This module formalizes the explicit infinite families of $v$-palindromes in bases $p + 1$ and
$p^2 + 1$ (for every odd prime $p$) from Section 4, together with the base-$10$ families from
Section 2, of Bispels, Boran, Miller, Sosis, and Tsai,
*$v$-Palindromes: An Analogy to the Palindromes* (`arXiv:2405.05267v1`).

## Main declarations

- `Papers.arxiv_2405_05267.digitReverse_succ_two_mul`:
  base-$(n + 1)$ digit reversal $r_{n+1}(2n) = n^2$ for all $n \in \mathbb{N}$.
- `Papers.arxiv_2405_05267.factorizationSum_two_mul_prime_eq_sq`:
  $v(2p) = v(p^2)$ for every odd prime $p$.
- `Papers.arxiv_2405_05267.two_mul_prime_mem_vPalindromes_succ`:
  $2p \in \mathbb{V}_{p+1}$ for every odd prime $p$.
- `Papers.arxiv_2405_05267.repeatConcat_two_mul_prime_mem_vPalindromes_iff`:
  for any odd prime $p$ and $k \ge 1$, $(2p)(k)_{p+1} \in \mathbb{V}_{p+1}$ if and only if
  $p \nmid k$.
- `Papers.arxiv_2405_05267.ofDigits_one_replicate_sub_one`,
  `Papers.arxiv_2405_05267.ofDigits_sub_one_replicate_one`,
  `Papers.arxiv_2405_05267.digitReverse_two_mul_mul_repeatConcat_one`:
  base-$(n + 1)$ digit expansions of $2n \cdot 1(k+1)_{n+1}$ and $n^2 \cdot 1(k+1)_{n+1}$ for
  $n \ge 2$, and their digit-reversal relation.
- `Papers.arxiv_2405_05267.two_mul_prime_mul_repunit_mem_vPalindromes_succ`:
  $2p \cdot 1(k+1)_{p+1} \in \mathbb{V}_{p+1}$ whenever $p$ is an odd prime and $p \nmid k + 1$.
- `Papers.arxiv_2405_05267.two_mul_sq_mul_palindrome_mem_vPalindromes_sq_add_one`,
  `Papers.arxiv_2405_05267.two_mul_sq_mul_digitReverse_eq_mem_vPalindromes_sq_add_one`:
  for any odd prime $p$ and base-$(p^2 + 1)$ palindrome $\rho$ with digits in $\{0, 1\}$,
  $2p^2 \rho \in \mathbb{V}_{p^2+1}$.
- `Papers.arxiv_2405_05267.two_mul_sq_mem_vPalindromes_sq_add_one`,
  `Papers.arxiv_2405_05267.repeatConcat_two_mul_sq_mem_vPalindromes_sq_add_one`,
  `Papers.arxiv_2405_05267.two_mul_sq_mul_repunit_mem_vPalindromes_sq_add_one`:
  infinitude of $v$-palindromes in base $p^2 + 1$, including $2p^2$, $(2p^2)(k)_{p^2+1}$
  ($k \ge 1$), and $2p^2 \cdot 1(k+1)_{p^2+1}$.
- `Papers.arxiv_2405_05267.eighteen_mul_palindrome_mem_vPalindromes_ten`,
  `Papers.arxiv_2405_05267.eighteen_mul_repunit_mem_vPalindromes_ten`,
  `Papers.arxiv_2405_05267.repeatConcat_eighteen_mem_vPalindromes_ten`,
  `Papers.arxiv_2405_05267.eighteen_mul_pow_add_one_mem_vPalindromes_ten`:
  base-$10$ $v$-palindromes $18\rho$ for binary-digit palindromes $\rho$, the repunit family
  $18, 198, 1998, \dots$, the concatenated family $18, 1818, 181818, \dots$, and the
  zero-padded family $1818, 18018, 180018, \dots$.

## Source correspondence

- `main.tex` (`arXiv:2405.05267v1`):
  - Section 4:
    `digitReverse_succ_two_mul`, `factorizationSum_two_mul_prime_eq_sq`.
  - Section 4.1:
    `two_mul_prime_mem_vPalindromes_succ`, `repeatConcat_two_mul_prime_mem_vPalindromes_iff`,
    `ofDigits_one_replicate_sub_one`, `ofDigits_sub_one_replicate_one`,
    `digitReverse_two_mul_mul_repeatConcat_one`, `two_mul_prime_mul_repunit_mem_vPalindromes_succ`.
  - Section 4.2:
    `two_mul_sq_mul_palindrome_mem_vPalindromes_sq_add_one`,
    `two_mul_sq_mul_digitReverse_eq_mem_vPalindromes_sq_add_one`,
    `two_mul_sq_mem_vPalindromes_sq_add_one`,
    `repeatConcat_two_mul_sq_mem_vPalindromes_sq_add_one`,
    `two_mul_sq_mul_repunit_mem_vPalindromes_sq_add_one`.
  - Section 2 (`\label{sec:vpal10}`, Theorem 1):
    `eighteen_mul_palindrome_mem_vPalindromes_ten`, `eighteen_mul_repunit_mem_vPalindromes_ten`,
    `repeatConcat_eighteen_mem_vPalindromes_ten`, `eighteen_mul_pow_add_one_mem_vPalindromes_ten`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05267

open Finset Nat

/-! ### Private Arithmetic and Positional Helpers -/

private lemma digits_succ_two_mul {n : ℕ} (hn : 2 ≤ n) :
    Nat.digits (n + 1) (2 * n) = [n - 1, 1] := by
  have hval : Nat.ofDigits (n + 1) [n - 1, 1] = 2 * n := by
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    omega
  rw [← hval]
  refine Nat.digits_ofDigits (n + 1) (by omega) [n - 1, 1] ?_ ?_
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    · rcases List.mem_singleton.mp hd with rfl
      omega
  · intro _
    simp

private lemma not_succ_dvd_two_mul {n : ℕ} (hn : 2 ≤ n) : ¬ (n + 1) ∣ 2 * n := by
  rintro ⟨_ | _ | k, hk⟩ <;> nlinarith

private lemma not_two_dvd_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ 2 ∣ p :=
  fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm

private lemma repeatConcat_one_eq_repunit {b k : ℕ} (hb : 2 ≤ b) :
    repeatConcat b 1 k = Nat.repunit b k := by
  rw [repeatConcat_eq_mul_repunit, Nat.digits_of_lt b 1 one_ne_zero (by omega),
    List.length_singleton, pow_one, one_mul]

private lemma repunit_succ_modEq (p k : ℕ) : Nat.repunit (p + 1) k ≡ k [MOD p] := by
  induction k with
  | zero =>
    rw [Nat.repunit_zero]
  | succ k ih =>
    rw [Nat.repunit_succ']
    have hp1 : p + 1 ≡ 1 [MOD p] := by
      rw [Nat.ModEq, Nat.add_mod_left]
    have hstep := Nat.ModEq.add_left 1 (hp1.mul ih)
    simpa only [one_mul, Nat.add_comm 1 k] using hstep

private lemma repunit_sq_succ_modEq (p k : ℕ) : Nat.repunit ((p + 1) ^ 2) k ≡ k [MOD p] := by
  induction k with
  | zero =>
    rw [Nat.repunit_zero]
  | succ k ih =>
    rw [Nat.repunit_succ']
    have hsq : (p + 1) ^ 2 ≡ 1 [MOD p] := by
      rw [Nat.ModEq, show (p + 1) ^ 2 = 1 + p * (p + 2) by ring, Nat.add_mul_mod_self_left]
    have hstep := Nat.ModEq.add_left 1 (hsq.mul ih)
    simpa only [one_mul, Nat.add_comm 1 k] using hstep

private lemma factorizationSum_two_mul_prime_pow_mul {p ρ c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hρ0 : ρ ≠ 0) (h2ρ : ¬ 2 ∣ ρ) (hca : 2 ≤ c + ρ.factorization p) :
    factorizationSum (2 * p ^ c * ρ) =
      2 + (p + (c + ρ.factorization p)) + factorizationSum (ordCompl[p] ρ) := by
  set a := ρ.factorization p
  set m := ordCompl[p] ρ
  have hdecomp : p ^ a * m = ρ := Nat.ordProj_mul_ordCompl_eq_self ρ p
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hρ0
  have h2m : ¬ 2 ∣ m := fun h ↦ h2ρ (h.trans (Nat.ordCompl_dvd ρ p))
  have h2p : ¬ 2 ∣ p := not_two_dvd_of_odd_prime hp hp2
  have hcop_p : Nat.Coprime (p ^ (c + a)) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left (c + a)
  have hcop_2 : Nat.Coprime 2 (p ^ (c + a) * m) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h2p).pow_right (c + a)).mul_right
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2m)
  have hprod : 2 * p ^ c * ρ = 2 * (p ^ (c + a) * m) := by
    calc
      2 * p ^ c * ρ = 2 * p ^ c * (p ^ a * m) := by rw [hdecomp]
      _ = 2 * (p ^ c * p ^ a * m) := by ring
      _ = 2 * (p ^ (c + a) * m) := by rw [← pow_add]
  rw [hprod, factorizationSum_mul_of_coprime hcop_2, factorizationSum_mul_of_coprime hcop_p,
    factorizationSum_prime Nat.prime_two, factorizationSum_prime_pow_of_two_le hp hca]
  ring

private lemma factorizationSum_prime_pow_mul {p ρ c : ℕ} (hp : p.Prime) (hρ0 : ρ ≠ 0)
    (hca : 2 ≤ c + ρ.factorization p) :
    factorizationSum (p ^ c * ρ) =
      p + (c + ρ.factorization p) + factorizationSum (ordCompl[p] ρ) := by
  set a := ρ.factorization p
  set m := ordCompl[p] ρ
  have hdecomp : p ^ a * m = ρ := Nat.ordProj_mul_ordCompl_eq_self ρ p
  have hcop_p : Nat.Coprime (p ^ (c + a)) m :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hρ0)).pow_left (c + a)
  have hprod : p ^ c * ρ = p ^ (c + a) * m := by
    calc
      p ^ c * ρ = p ^ c * (p ^ a * m) := by rw [hdecomp]
      _ = p ^ c * p ^ a * m := by ring
      _ = p ^ (c + a) * m := by rw [← pow_add]
  rw [hprod, factorizationSum_mul_of_coprime hcop_p, factorizationSum_prime_pow_of_two_le hp hca]

private lemma getLast_cons_append_one_ne_zero (a b : ℕ) (l : List ℕ)
    (h : ((a :: l) ++ [b + 1]) ≠ []) : ((a :: l) ++ [b + 1]).getLast h ≠ 0 := by
  rw [List.getLast_append_singleton]
  exact Nat.succ_ne_zero b

/-! ### Base-`n + 1` Digit Reversal and Factorization Identities -/

/-- For every natural number `n`, the base-`(n + 1)` digit reversal of `2 * n` equals `n ^ 2`. -/
theorem digitReverse_succ_two_mul (n : ℕ) : digitReverse (n + 1) (2 * n) = n ^ 2 := by
  rcases n with _ | _ | n
  · simp
  · rw [Nat.mul_one, digitReverse_def]
    decide
  · set m := n + 2
    have hdig : Nat.ofDigits (m + 1) [m - 1, 1] = 2 * m := by
      simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
      omega
    rw [← hdig]
    refine (digitReverse_ofDigits (by omega) [m - 1, 1] ?_ (by simp)).trans ?_
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · omega
      · rcases List.mem_singleton.mp hd with rfl
        omega
    · rw [List.reverse_cons, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, Nat.ofDigits_cons, Nat.ofDigits_cons, Nat.ofDigits_nil]
      zify [show 1 ≤ m by omega]
      ring

/-- For any odd prime `p`, `v(2 * p) = v(p ^ 2)`. -/
theorem factorizationSum_two_mul_prime_eq_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    factorizationSum (2 * p) = factorizationSum (p ^ 2) := by
  have h2p : ¬ 2 ∣ p := not_two_dvd_of_odd_prime hp hp2
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr h2p
  rw [factorizationSum_mul_of_coprime hcop, factorizationSum_prime Nat.prime_two,
    factorizationSum_prime hp, factorizationSum_prime_pow_of_two_le hp le_rfl, Nat.add_comm]

/-! ### $v$-Palindromes in Base $p + 1$ -/

/-- For every odd prime `p`, `2 * p` is a $v$-palindrome in base `p + 1`. -/
theorem two_mul_prime_mem_vPalindromes_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * p ∈ vPalindromes (p + 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [mem_vPalindromes_iff, isVPalindrome_iff]
  refine ⟨by omega, not_succ_dvd_two_mul (by omega), ?_, ?_⟩
  · rw [digitReverse_succ_two_mul]
    nlinarith
  · rw [digitReverse_succ_two_mul]
    exact factorizationSum_two_mul_prime_eq_sq hp hp2

/-- For an odd prime `p` and `1 ≤ k`, the `k`-fold base-`(p + 1)` concatenation `(2p)(k)_{p+1}` is
a $v$-palindrome in base `p + 1` if and only if `¬ p ∣ k`. -/
theorem repeatConcat_two_mul_prime_mem_vPalindromes_iff {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) :
    repeatConcat (p + 1) (2 * p) k ∈ vPalindromes (p + 1) ↔ ¬ p ∣ k := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hb : 2 ≤ p + 1 := by omega
  have hndvd : ¬ (p + 1) ∣ 2 * p := not_succ_dvd_two_mul (by omega)
  have hlen_2p : (Nat.digits (p + 1) (2 * p)).length = 2 := by
    rw [digits_succ_two_mul (by omega)]
    rfl
  have hlen_sq : (Nat.digits (p + 1) (p ^ 2)).length = 2 := by
    rw [← digitReverse_succ_two_mul p, length_digits_digitReverse_of_not_dvd hb hndvd, hlen_2p]
  set ρ := Nat.repunit ((p + 1) ^ 2) k
  have hρ_pos : 0 < ρ := Nat.repunit_pos _ hk
  have hrc : repeatConcat (p + 1) (2 * p) k = 2 * p * ρ := by
    rw [repeatConcat_eq_mul_repunit, hlen_2p]
  have hrev : digitReverse (p + 1) (repeatConcat (p + 1) (2 * p) k) = p ^ 2 * ρ := by
    rw [digitReverse_repeatConcat hb hndvd hk, digitReverse_succ_two_mul,
      repeatConcat_eq_mul_repunit, hlen_sq]
  have hne : 2 * p ≠ digitReverse (p + 1) (2 * p) := by
    rw [digitReverse_succ_two_mul]
    nlinarith
  have h2dvd_sq : 2 ∣ (p + 1) ^ 2 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    exact ⟨2 * (t + 1) ^ 2, by rw [ht]; ring⟩
  have h2ρ : ¬ 2 ∣ ρ := by
    have hmod : ρ % 2 = 1 := Nat.repunit_modEq_one hk h2dvd_sq
    omega
  have hmod_p : ρ % p = k % p := repunit_sq_succ_modEq p k
  rw [mem_vPalindromes_iff, isVPalindrome_iff]
  refine ⟨fun ⟨_, _, _, hval⟩ hpk ↦ ?_, fun hnpk ↦ ?_⟩
  · rw [hrev, hrc] at hval
    have hpρ : p ∣ ρ := Nat.dvd_iff_mod_eq_zero.mpr (hmod_p.trans (Nat.dvd_iff_mod_eq_zero.mp hpk))
    have h1le : 1 ≤ ρ.factorization p := (hp.dvd_iff_one_le_factorization hρ_pos.ne').mp hpρ
    have hv1 := factorizationSum_two_mul_prime_pow_mul (c := 1) hp hp2 hρ_pos.ne' h2ρ (by omega)
    have hv2 := factorizationSum_prime_pow_mul (c := 2) hp hρ_pos.ne' (by omega)
    rw [pow_one] at hv1
    omega
  · refine ⟨hb, not_dvd_repeatConcat hndvd hk, repeatConcat_ne_digitReverse hb hndvd hne hk, ?_⟩
    rw [hrev, hrc]
    have hnpρ : ¬ p ∣ ρ := fun h ↦
      hnpk (Nat.dvd_iff_mod_eq_zero.mpr (hmod_p.symm.trans (Nat.dvd_iff_mod_eq_zero.mp h)))
    have hcop_2p : Nat.Coprime (2 * p) ρ :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2ρ).mul_left (hp.coprime_iff_not_dvd.mpr hnpρ)
    have hcop_sq : Nat.Coprime (p ^ 2) ρ := (hp.coprime_iff_not_dvd.mpr hnpρ).pow_left 2
    rw [factorizationSum_mul_of_coprime hcop_2p, factorizationSum_mul_of_coprime hcop_sq,
      factorizationSum_two_mul_prime_eq_sq hp hp2]

/-- Base-`(n + 1)` evaluation of `(1, n, ..., n, n - 1)_{n+1}` (little-endian
`(n - 1) :: List.replicate k n ++ [1]`) equals `2 * n * 1(k + 1)_{n+1}` for `2 ≤ n`. -/
theorem ofDigits_one_replicate_sub_one {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Nat.ofDigits (n + 1) ((n - 1) :: List.replicate k n ++ [1]) =
      2 * n * repeatConcat (n + 1) 1 (k + 1) := by
  rw [repeatConcat_one_eq_repunit (by omega), List.cons_append, Nat.ofDigits_cons,
    Nat.ofDigits_append, Nat.ofDigits_replicate, List.length_replicate, Nat.ofDigits_singleton,
    mul_one]
  have h1 : n * Nat.repunit (n + 1) k = (n + 1) ^ k - 1 := by
    simpa only [Nat.add_sub_cancel] using Nat.sub_one_mul_repunit (n + 1) k
  have h2 : n * Nat.repunit (n + 1) (k + 1) = (n + 1) ^ (k + 1) - 1 := by
    simpa only [Nat.add_sub_cancel] using Nat.sub_one_mul_repunit (n + 1) (k + 1)
  have hmul : 2 * n * Nat.repunit (n + 1) (k + 1) = 2 * (n * Nat.repunit (n + 1) (k + 1)) := by
    ring
  rw [hmul, h2]
  have hrep : (n + 1) * (n * Nat.repunit (n + 1) k + (n + 1) ^ k) =
      (n + 1) * ((n + 1) ^ k - 1 + (n + 1) ^ k) := by
    rw [h1]
  rw [show n - 1 + (n + 1) * (n * Nat.repunit (n + 1) k + (n + 1) ^ k) =
      n - 1 + (n + 1) * ((n + 1) ^ k - 1 + (n + 1) ^ k) by rw [hrep]]
  have hp1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (by omega)
  have hp2 : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow (k + 1) (n + 1) (by omega)
  zify [show 1 ≤ n by omega, hp1, hp2]
  ring

/-- Base-`(n + 1)` evaluation of `(n - 1, n, ..., n, 1)_{n+1}` (little-endian
`1 :: List.replicate k n ++ [n - 1]`) equals `n ^ 2 * 1(k + 1)_{n+1}` for `2 ≤ n`. -/
theorem ofDigits_sub_one_replicate_one {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Nat.ofDigits (n + 1) (1 :: List.replicate k n ++ [n - 1]) =
      n ^ 2 * repeatConcat (n + 1) 1 (k + 1) := by
  rw [repeatConcat_one_eq_repunit (by omega), List.cons_append, Nat.ofDigits_cons,
    Nat.ofDigits_append, Nat.ofDigits_replicate, List.length_replicate, Nat.ofDigits_singleton]
  have h1 : n * Nat.repunit (n + 1) k = (n + 1) ^ k - 1 := by
    simpa only [Nat.add_sub_cancel] using Nat.sub_one_mul_repunit (n + 1) k
  have h2 : n * Nat.repunit (n + 1) (k + 1) = (n + 1) ^ (k + 1) - 1 := by
    simpa only [Nat.add_sub_cancel] using Nat.sub_one_mul_repunit (n + 1) (k + 1)
  have hmul : n ^ 2 * Nat.repunit (n + 1) (k + 1) = n * (n * Nat.repunit (n + 1) (k + 1)) := by
    ring
  rw [hmul, h2]
  have hrep : (n + 1) * (n * Nat.repunit (n + 1) k + (n + 1) ^ k * (n - 1)) =
      (n + 1) * ((n + 1) ^ k - 1 + (n + 1) ^ k * (n - 1)) := by
    rw [h1]
  rw [show 1 + (n + 1) * (n * Nat.repunit (n + 1) k + (n + 1) ^ k * (n - 1)) =
      1 + (n + 1) * ((n + 1) ^ k - 1 + (n + 1) ^ k * (n - 1)) by rw [hrep]]
  have hp1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (by omega)
  have hp2 : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow (k + 1) (n + 1) (by omega)
  zify [show 1 ≤ n by omega, hp1, hp2]
  ring

/-- For `2 ≤ n`, the base-`(n + 1)` digit reversal of `2 * n * 1(k + 1)_{n+1}` equals
`n ^ 2 * 1(k + 1)_{n+1}`. -/
theorem digitReverse_two_mul_mul_repeatConcat_one {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    digitReverse (n + 1) (2 * n * repeatConcat (n + 1) 1 (k + 1)) =
      n ^ 2 * repeatConcat (n + 1) 1 (k + 1) := by
  set L := (n - 1) :: List.replicate k n ++ [1]
  have hrev_list : L.reverse = 1 :: List.replicate k n ++ [n - 1] := by
    simp only [L, List.cons_append, List.reverse_append, List.reverse_cons,
      List.reverse_replicate]
    simp
  rw [← ofDigits_one_replicate_sub_one hn k, ← ofDigits_sub_one_replicate_one hn k, ← hrev_list]
  refine digitReverse_ofDigits (by omega) L ?_ ?_
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    · rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd
        omega
      · rcases List.mem_singleton.mp hd with rfl
        omega
  · exact getLast_cons_append_one_ne_zero (n - 1) 0 (List.replicate k n)

/-- For any odd prime `p` and `k : ℕ` with `¬ p ∣ k + 1`, `2 * p * 1(k + 1)_{p+1}` is a
$v$-palindrome in base `p + 1`. -/
theorem two_mul_prime_mul_repunit_mem_vPalindromes_succ {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : ¬ p ∣ k + 1) :
    2 * p * repeatConcat (p + 1) 1 (k + 1) ∈ vPalindromes (p + 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hb : 2 ≤ p + 1 := by omega
  set r := repeatConcat (p + 1) 1 (k + 1)
  have hr_eq : r = Nat.repunit (p + 1) (k + 1) := repeatConcat_one_eq_repunit hb
  have hr_pos : 0 < r := hr_eq ▸ Nat.repunit_pos (p + 1) (Nat.succ_pos k)
  have hrev : digitReverse (p + 1) (2 * p * r) = p ^ 2 * r :=
    digitReverse_two_mul_mul_repeatConcat_one (by omega) k
  have hndvd_b : ¬ (p + 1) ∣ 2 * p * r := by
    have hmod_r : r % (p + 1) = 1 := by
      rw [hr_eq]
      exact Nat.repunit_mod_base hb (Nat.succ_pos k)
    have hcop_p : Nat.Coprime (p + 1) p :=
      Nat.coprime_self_add_left.mpr (Nat.coprime_one_left p)
    intro hdvd
    have hdvd2 : p + 1 ∣ 2 * r :=
      hcop_p.dvd_of_dvd_mul_left (by simpa only [mul_assoc, mul_left_comm] using hdvd)
    have hmod2 : (2 * r) % (p + 1) = 2 := by
      rw [Nat.mul_mod, hmod_r, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 2 < p + 1)]
    omega
  have hmod_p : r % p = (k + 1) % p := by
    rw [hr_eq]
    exact repunit_succ_modEq p (k + 1)
  have hnpr : ¬ p ∣ r := fun h ↦
    hk (Nat.dvd_iff_mod_eq_zero.mpr (hmod_p.symm.trans (Nat.dvd_iff_mod_eq_zero.mp h)))
  have h2b : 2 ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    exact ⟨t + 1, by omega⟩
  have h2r : ¬ 2 ∣ r := by
    have hmod2 : r % 2 = 1 := by
      rw [hr_eq]
      exact Nat.repunit_modEq_one (Nat.succ_pos k) h2b
    omega
  have hcop_2p : Nat.Coprime (2 * p) r :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2r).mul_left (hp.coprime_iff_not_dvd.mpr hnpr)
  have hcop_sq : Nat.Coprime (p ^ 2) r := (hp.coprime_iff_not_dvd.mpr hnpr).pow_left 2
  rw [mem_vPalindromes_iff, isVPalindrome_iff]
  refine ⟨hb, hndvd_b, ?_, ?_⟩
  · rw [hrev]
    intro heq
    have : 2 * p = p ^ 2 := Nat.eq_of_mul_eq_mul_right hr_pos heq
    nlinarith
  · rw [hrev, factorizationSum_mul_of_coprime hcop_2p, factorizationSum_mul_of_coprime hcop_sq,
      factorizationSum_two_mul_prime_eq_sq hp hp2]

/-! ### $v$-Palindromes in Base $p^2 + 1$ -/

private def shiftAdd (q : ℕ) (D : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (D.map (q * ·) ++ [0]) (0 :: D)

private def shiftAddRev (q : ℕ) (D : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (0 :: D.map (q * ·)) (D ++ [0])

private lemma ofDigits_zipWith_add (b : ℕ) :
    ∀ {L₁ L₂ : List ℕ}, L₁.length = L₂.length →
      Nat.ofDigits b (List.zipWith (· + ·) L₁ L₂) = Nat.ofDigits b L₁ + Nat.ofDigits b L₂
  | [], [], _ => by simp
  | a :: t₁, c :: t₂, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zipWith_cons_cons, Nat.ofDigits_cons, ofDigits_zipWith_add b hlen]
    ring

private lemma ofDigits_map_mul (b q : ℕ) :
    ∀ (D : List ℕ), Nat.ofDigits b (D.map (q * ·)) = q * Nat.ofDigits b D
  | [] => by simp
  | d :: t => by
    simp only [List.map_cons, Nat.ofDigits_cons, ofDigits_map_mul b q t]
    ring

private lemma ofDigits_shiftAdd (b q : ℕ) (D : List ℕ) :
    Nat.ofDigits b (shiftAdd q D) = (q + b) * Nat.ofDigits b D := by
  have hlen : (D.map (q * ·) ++ [0]).length = (0 :: D).length := by simp
  rw [shiftAdd, ofDigits_zipWith_add b hlen, Nat.ofDigits_append, ofDigits_map_mul,
    Nat.ofDigits_singleton, Nat.ofDigits_cons]
  simp only [mul_zero, add_zero, zero_add]
  ring

private lemma ofDigits_shiftAddRev (b q : ℕ) (D : List ℕ) :
    Nat.ofDigits b (shiftAddRev q D) = (1 + q * b) * Nat.ofDigits b D := by
  have hlen : (0 :: D.map (q * ·)).length = (D ++ [0]).length := by simp
  rw [shiftAddRev, ofDigits_zipWith_add b hlen, Nat.ofDigits_cons, ofDigits_map_mul,
    Nat.ofDigits_append]
  simp only [Nat.ofDigits_singleton, mul_zero, add_zero, zero_add]
  ring

private lemma reverse_zipWith {α β γ : Type*} (f : α → β → γ) :
    ∀ {L₁ : List α} {L₂ : List β}, L₁.length = L₂.length →
      (List.zipWith f L₁ L₂).reverse = List.zipWith f L₁.reverse L₂.reverse
  | [], [], _ => rfl
  | a :: t₁, c :: t₂, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hrev_len : t₁.reverse.length = t₂.reverse.length := by
      simpa only [List.length_reverse] using hlen
    simp only [List.zipWith_cons_cons, List.reverse_cons, reverse_zipWith f hlen,
      List.zipWith_append hrev_len, List.zipWith_nil_right]

private lemma shiftAdd_reverse (q : ℕ) (D : List ℕ) :
    (shiftAdd q D).reverse = shiftAddRev q D.reverse := by
  have hlen : (D.map (q * ·) ++ [0]).length = (0 :: D).length := by simp
  rw [shiftAdd, reverse_zipWith (· + ·) hlen, List.reverse_append, List.reverse_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    shiftAddRev, List.map_reverse]

private lemma mem_zipWith_add {x : ℕ} :
    ∀ {L₁ L₂ : List ℕ}, x ∈ List.zipWith (· + ·) L₁ L₂ →
      ∃ u ∈ L₁, ∃ v ∈ L₂, x = u + v
  | [], _, hx => by simp at hx
  | _, [], hx => by simp at hx
  | a :: t₁, c :: t₂, hx => by
    rw [List.zipWith_cons_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨a, List.mem_cons_self, c, List.mem_cons_self, rfl⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_zipWith_add hx'
      exact ⟨u, List.mem_cons_of_mem a hu, v, List.mem_cons_of_mem c hv, rfl⟩

private lemma mem_shiftAdd_lt {b q : ℕ} {D : List ℕ} (hq : q + 1 < b)
    (hD : ∀ d ∈ D, d = 0 ∨ d = 1) {x : ℕ} (hx : x ∈ shiftAdd q D) : x < b := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_zipWith_add hx
  have hu_le : u ≤ q := by
    rcases List.mem_append.mp hu with hu' | hu'
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu'
      rcases hD d hd with rfl | rfl <;> omega
    · rcases List.mem_singleton.mp hu' with rfl
      omega
  have hv_le : v ≤ 1 := by
    rcases List.mem_cons.mp hv with rfl | hv'
    · omega
    · rcases hD v hv' with rfl | rfl <;> omega
  omega

private lemma getLast_zipWith_map_mul (q : ℕ) :
    ∀ (t : List ℕ) (d : ℕ) (h : List.zipWith (· + ·) (t.map (q * ·) ++ [0]) (d :: t) ≠ []),
      (List.zipWith (· + ·) (t.map (q * ·) ++ [0]) (d :: t)).getLast h =
        (d :: t).getLast (List.cons_ne_nil d t)
  | [], d, _ => by simp
  | d' :: t', d, h => by
    have hrec : List.zipWith (· + ·) (t'.map (q * ·) ++ [0]) (d' :: t') ≠ [] := by
      simp
    simpa only [List.map_cons, List.cons_append, List.zipWith_cons_cons,
      List.getLast_cons hrec, List.getLast_cons (List.cons_ne_nil d' t')] using
      getLast_zipWith_map_mul q t' d' hrec

private lemma getLast_shiftAdd (q : ℕ) :
    ∀ {D : List ℕ} (hD : D ≠ []) (hS : shiftAdd q D ≠ []),
      (shiftAdd q D).getLast hS = D.getLast hD
  | [], hD, _ => absurd rfl hD
  | d :: t, _, hS => by
    have hrec : List.zipWith (· + ·) (t.map (q * ·) ++ [0]) (d :: t) ≠ [] := by
      rcases t with _ | ⟨d', t'⟩ <;> simp
    simpa only [shiftAdd, List.map_cons, List.cons_append, List.zipWith_cons_cons,
      List.getLast_cons hrec] using getLast_zipWith_map_mul q t d hrec

/-- For any odd prime `p` and any base-`(p ^ 2 + 1)` palindrome `ρ` whose base-`(p ^ 2 + 1)`
digits lie in `{0, 1}`, the product `2 * p ^ 2 * ρ` is a $v$-palindrome in base `p ^ 2 + 1`. -/
theorem two_mul_sq_mul_palindrome_mem_vPalindromes_sq_add_one {p ρ : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpal : Nat.IsBasePalindrome (p ^ 2 + 1) ρ)
    (hdig : ∀ d ∈ Nat.digits (p ^ 2 + 1) ρ, d = 0 ∨ d = 1) :
    2 * p ^ 2 * ρ ∈ vPalindromes (p ^ 2 + 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set b := p ^ 2 + 1
  set q := p ^ 2 - 1
  set D := Nat.digits b ρ
  have hb : 2 ≤ b := by
    dsimp only [b]
    nlinarith
  have hqb : q + 1 < b := by
    dsimp only [q, b]
    have : 9 ≤ p ^ 2 := by nlinarith
    omega
  have hqb_sum : q + b = 2 * p ^ 2 := by
    dsimp only [q, b]
    have : 9 ≤ p ^ 2 := by nlinarith
    omega
  have hqb_prod : 1 + q * b = p ^ 4 := by
    dsimp only [q, b]
    zify [show 1 ≤ p ^ 2 by nlinarith]
    ring
  have hρ_pos : 0 < ρ := hpal.pos
  have hD_ne : D ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hρ_pos.ne'
  have hD_cons : D = ρ % b :: Nat.digits b (ρ / b) := Nat.digits_of_two_le_of_pos hb hρ_pos
  have hmod_one : ρ % b = 1 := by
    have hmem : ρ % b ∈ D := by
      rw [hD_cons]
      exact List.mem_cons_self
    rcases hdig (ρ % b) hmem with h0 | h1
    · exact absurd h0 hpal.mod_ne_zero
    · exact h1
  have hdiv : ρ = b * (ρ / b) + 1 := by
    have h := Nat.div_add_mod ρ b
    omega
  have h2b : 2 ∣ b := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    exact ⟨2 * t ^ 2 + 2 * t + 1, by dsimp only [b]; rw [ht]; ring⟩
  have h2ρ : ¬ 2 ∣ ρ := by
    obtain ⟨c, hc⟩ := h2b
    intro h2
    have hmod2 : ρ % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
    have hmod2' : ρ % 2 = 1 := by
      rw [hdiv, hc, mul_assoc, Nat.mul_add_mod]
    omega
  have hshift_val : Nat.ofDigits b (shiftAdd q D) = 2 * p ^ 2 * ρ := by
    rw [ofDigits_shiftAdd, hqb_sum, Nat.ofDigits_digits]
  have hshift_rev_val : Nat.ofDigits b (shiftAddRev q D) = p ^ 4 * ρ := by
    rw [ofDigits_shiftAddRev, hqb_prod, Nat.ofDigits_digits]
  have hrev_eq : digitReverse b (2 * p ^ 2 * ρ) = p ^ 4 * ρ := by
    rw [← hshift_val]
    refine (digitReverse_ofDigits hb (shiftAdd q D)
      (fun d hd ↦ mem_shiftAdd_lt hqb hdig hd) ?_).trans ?_
    · intro hS
      rw [getLast_shiftAdd q hD_ne hS]
      exact Nat.getLast_digit_ne_zero b hρ_pos.ne'
    · rw [shiftAdd_reverse, hpal.palindrome_digits.reverse_eq, hshift_rev_val]
  have hndvd_b : ¬ b ∣ 2 * p ^ 2 * ρ := by
    have h1 : 2 * p ^ 2 * ρ = q + b * (1 + 2 * p ^ 2 * (ρ / b)) := by
      calc
        2 * p ^ 2 * ρ = 2 * p ^ 2 * (b * (ρ / b) + 1) := by rw [← hdiv]
        _ = (q + b) + b * (2 * p ^ 2 * (ρ / b)) := by rw [hqb_sum]; ring
        _ = q + b * (1 + 2 * p ^ 2 * (ρ / b)) := by ring
    have hmod_eq : (2 * p ^ 2 * ρ) % b = q := by
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hq_pos : 0 < q := by
      dsimp only [q]
      have : 9 ≤ p ^ 2 := by nlinarith
      omega
    intro hdvd
    have := Nat.dvd_iff_mod_eq_zero.mp hdvd
    omega
  rw [mem_vPalindromes_iff, isVPalindrome_iff]
  refine ⟨hb, hndvd_b, ?_, ?_⟩
  · rw [hrev_eq]
    intro heq
    have hpow_eq : 2 * p ^ 2 = p ^ 4 := Nat.eq_of_mul_eq_mul_right hρ_pos heq
    have : 2 < p ^ 2 := by nlinarith
    have hlt : 2 * p ^ 2 < p ^ 2 * p ^ 2 := Nat.mul_lt_mul_of_pos_right this (by positivity)
    have h4 : p ^ 4 = p ^ 2 * p ^ 2 := by ring
    omega
  · rw [hrev_eq]
    have hv1 := factorizationSum_two_mul_prime_pow_mul (c := 2) hp hp2 hρ_pos.ne' h2ρ (by omega)
    have hv2 := factorizationSum_prime_pow_mul (c := 4) hp hρ_pos.ne' (by omega)
    omega

/-- Digit-reversal formulation of `two_mul_sq_mul_palindrome_mem_vPalindromes_sq_add_one`: for any
odd prime `p` and positive `ρ` with `ρ = digitReverse (p ^ 2 + 1) ρ` and digits in `{0, 1}`,
`2 * p ^ 2 * ρ ∈ vPalindromes (p ^ 2 + 1)`. -/
theorem two_mul_sq_mul_digitReverse_eq_mem_vPalindromes_sq_add_one {p ρ : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hρ : 0 < ρ) (hrev : ρ = digitReverse (p ^ 2 + 1) ρ)
    (hdig : ∀ d ∈ Nat.digits (p ^ 2 + 1) ρ, d = 0 ∨ d = 1) :
    2 * p ^ 2 * ρ ∈ vPalindromes (p ^ 2 + 1) := by
  have hb : 2 ≤ p ^ 2 + 1 := by
    have := hp.two_le
    nlinarith
  exact two_mul_sq_mul_palindrome_mem_vPalindromes_sq_add_one hp hp2
    ((digitReverse_eq_self_iff_isBasePalindrome hb hρ).mp hrev.symm) hdig

/-- For every odd prime `p`, `2 * p ^ 2` is a $v$-palindrome in base `p ^ 2 + 1`. -/
theorem two_mul_sq_mem_vPalindromes_sq_add_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * p ^ 2 ∈ vPalindromes (p ^ 2 + 1) := by
  have hp2_ge : 4 ≤ p ^ 2 := by
    have := hp.two_le
    nlinarith
  have hb : 2 ≤ p ^ 2 + 1 := by omega
  have h1 : 1 < p ^ 2 + 1 := by omega
  simpa only [mul_one] using
    two_mul_sq_mul_palindrome_mem_vPalindromes_sq_add_one hp hp2
      (Nat.isBasePalindrome_of_lt hb one_pos h1)
      (fun d hd ↦ by
        rw [Nat.digits_of_lt (p ^ 2 + 1) 1 one_ne_zero h1] at hd
        rcases List.mem_singleton.mp hd with rfl
        exact Or.inr rfl)

private def altOnes : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => 1 :: 0 :: altOnes m

private lemma altOnes_succ_append (m : ℕ) : altOnes (m + 1) = altOnes m ++ [0, 1] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc
      altOnes (m + 2) = 1 :: 0 :: altOnes (m + 1) := rfl
      _ = 1 :: 0 :: (altOnes m ++ [0, 1]) := by rw [ih]
      _ = (1 :: 0 :: altOnes m) ++ [0, 1] := rfl
      _ = altOnes (m + 1) ++ [0, 1] := rfl

private lemma altOnes_reverse (m : ℕ) : (altOnes m).reverse = altOnes m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc
      (altOnes (m + 1)).reverse = (1 :: 0 :: altOnes m).reverse := rfl
      _ = (altOnes m).reverse ++ [0, 1] := by
        simp only [List.reverse_cons, List.append_assoc]
        rfl
      _ = altOnes m ++ [0, 1] := by rw [ih]
      _ = altOnes (m + 1) := (altOnes_succ_append m).symm

private lemma mem_altOnes : ∀ (m d : ℕ), d ∈ altOnes m → d = 0 ∨ d = 1
  | 0, d, hd => by
    rcases List.mem_singleton.mp hd with rfl
    exact Or.inr rfl
  | m + 1, d, hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Or.inr rfl
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact Or.inl rfl
      · exact mem_altOnes m d hd

private lemma digits_repunit_sq {b : ℕ} (hb : 2 ≤ b) :
    ∀ m : ℕ, Nat.digits b (Nat.repunit (b ^ 2) (m + 1)) = altOnes m
  | 0 => by
    rw [Nat.zero_add, Nat.repunit_one, Nat.digits_of_lt b 1 one_ne_zero (by omega)]
    rfl
  | m + 1 => by
    have hpos : 0 < Nat.repunit (b ^ 2) (m + 1) := Nat.repunit_pos (b ^ 2) (Nat.succ_pos m)
    have hbpos : 0 < b := by omega
    have hmul_ne : b * Nat.repunit (b ^ 2) (m + 1) ≠ 0 :=
      (Nat.mul_pos hbpos hpos).ne'
    have hstep : Nat.repunit (b ^ 2) (m + 2) = 1 + b * (0 + b * Nat.repunit (b ^ 2) (m + 1)) := by
      rw [Nat.repunit_succ', zero_add, sq, mul_assoc]
    rw [hstep, Nat.digits_add b hb 1 (0 + b * Nat.repunit (b ^ 2) (m + 1)) (by omega)
        (Or.inr (by simpa only [zero_add] using hmul_ne)),
      Nat.digits_add b hb 0 (Nat.repunit (b ^ 2) (m + 1)) hbpos (Or.inr hpos.ne'),
      digits_repunit_sq hb m]
    rfl

/-- For every odd prime `p` and `1 ≤ k`, the `k`-fold base-`(p ^ 2 + 1)` concatenation
`(2p^2)(k)_{p^2+1}` is a $v$-palindrome in base `p ^ 2 + 1`. -/
theorem repeatConcat_two_mul_sq_mem_vPalindromes_sq_add_one {p k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    repeatConcat (p ^ 2 + 1) (2 * p ^ 2) k ∈ vPalindromes (p ^ 2 + 1) := by
  have hp2_ge : 2 ≤ p ^ 2 := by have := hp.two_le; nlinarith
  have hb : 2 ≤ p ^ 2 + 1 := by omega
  have hlen : (Nat.digits (p ^ 2 + 1) (2 * p ^ 2)).length = 2 := by
    rw [digits_succ_two_mul hp2_ge]
    rfl
  rw [repeatConcat_eq_mul_repunit, hlen]
  set m := k - 1
  have hk_eq : k = m + 1 := (Nat.sub_add_cancel hk).symm
  rw [hk_eq]
  have hdig_eq : Nat.digits (p ^ 2 + 1) (Nat.repunit ((p ^ 2 + 1) ^ 2) (m + 1)) = altOnes m :=
    digits_repunit_sq hb m
  have hpal : Nat.IsBasePalindrome (p ^ 2 + 1) (Nat.repunit ((p ^ 2 + 1) ^ 2) (m + 1)) :=
    Nat.isBasePalindrome_iff.mpr
      ⟨hb, Nat.repunit_pos _ (Nat.succ_pos m),
        List.Palindrome.of_reverse_eq (by rw [hdig_eq, altOnes_reverse])⟩
  refine two_mul_sq_mul_palindrome_mem_vPalindromes_sq_add_one hp hp2 hpal fun d hd ↦ ?_
  rw [hdig_eq] at hd
  exact mem_altOnes m d hd

/-- For every odd prime `p` and `k : ℕ`, `2 * p ^ 2 * 1(k + 1)_{p^2+1}` is a $v$-palindrome in
base `p ^ 2 + 1`. -/
theorem two_mul_sq_mul_repunit_mem_vPalindromes_sq_add_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k : ℕ) :
    2 * p ^ 2 * repeatConcat (p ^ 2 + 1) 1 (k + 1) ∈ vPalindromes (p ^ 2 + 1) := by
  have hp2_ge : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
  have hb : 2 ≤ p ^ 2 + 1 := by omega
  rw [repeatConcat_one_eq_repunit hb]
  have hdig_eq : Nat.digits (p ^ 2 + 1) (Nat.repunit (p ^ 2 + 1) (k + 1)) =
      List.replicate (k + 1) 1 := by
    simpa only [one_mul] using
      Nat.digits_mul_repunit hb (Nat.succ_pos k) le_rfl (by omega : 1 < p ^ 2 + 1)
  have hpal : Nat.IsBasePalindrome (p ^ 2 + 1) (Nat.repunit (p ^ 2 + 1) (k + 1)) :=
    Nat.isBasePalindrome_iff.mpr
      ⟨hb, Nat.repunit_pos (p ^ 2 + 1) (Nat.succ_pos k),
        List.Palindrome.of_reverse_eq (by rw [hdig_eq, List.reverse_replicate])⟩
  refine two_mul_sq_mul_palindrome_mem_vPalindromes_sq_add_one hp hp2 hpal fun d hd ↦ ?_
  rw [hdig_eq] at hd
  exact Or.inr (List.mem_replicate.mp hd).2

/-! ### Base-10 $v$-Palindrome Families -/

/-- If `ρ` is a base-`10` palindrome consisting entirely of digits `0` and `1`, then `18 * ρ` is a
base-`10` $v$-palindrome. -/
theorem eighteen_mul_palindrome_mem_vPalindromes_ten {ρ : ℕ}
    (hpal : Nat.IsBasePalindrome 10 ρ) (hdig : ∀ d ∈ Nat.digits 10 ρ, d = 0 ∨ d = 1) :
    18 * ρ ∈ vPalindromes 10 := by
  simpa only [show 3 ^ 2 + 1 = 10 by norm_num, show 2 * 3 ^ 2 = 18 by norm_num] using
    two_mul_sq_mul_palindrome_mem_vPalindromes_sq_add_one Nat.prime_three (by decide) hpal hdig

/-- Every integer of the form `18 * Nat.repunit 10 (k + 1)` (`18, 198, 1998, ...`) is a base-`10`
$v$-palindrome. -/
theorem eighteen_mul_repunit_mem_vPalindromes_ten (k : ℕ) :
    18 * Nat.repunit 10 (k + 1) ∈ vPalindromes 10 := by
  have h := two_mul_sq_mul_repunit_mem_vPalindromes_sq_add_one Nat.prime_three (by decide) k
  rwa [show 3 ^ 2 + 1 = 10 by norm_num, show 2 * 3 ^ 2 = 18 by norm_num,
    repeatConcat_one_eq_repunit (by decide)] at h

/-- Every repeated base-`10` concatenation of `18` (`18, 1818, 181818, ...` for `1 ≤ k`) is a
base-`10` $v$-palindrome. -/
theorem repeatConcat_eighteen_mem_vPalindromes_ten {k : ℕ} (hk : 1 ≤ k) :
    repeatConcat 10 18 k ∈ vPalindromes 10 := by
  simpa only [show 3 ^ 2 + 1 = 10 by norm_num, show 2 * 3 ^ 2 = 18 by norm_num] using
    repeatConcat_two_mul_sq_mem_vPalindromes_sq_add_one Nat.prime_three (by decide) hk

/-- Every integer of the form `18 * (10 ^ (k + 1) + 1)` (`198, 1818, 18018, 180018, ...`) is a
base-`10` $v$-palindrome. -/
theorem eighteen_mul_pow_add_one_mem_vPalindromes_ten (k : ℕ) :
    18 * (10 ^ (k + 1) + 1) ∈ vPalindromes 10 := by
  have hval : Nat.ofDigits 10 (1 :: List.replicate k 0 ++ [1]) = 10 ^ (k + 1) + 1 := by
    rw [List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_replicate,
      List.length_replicate, Nat.ofDigits_singleton]
    ring
  have hdig_eq : Nat.digits 10 (10 ^ (k + 1) + 1) = 1 :: List.replicate k 0 ++ [1] := by
    rw [← hval]
    refine Nat.digits_ofDigits 10 (by omega) (1 :: List.replicate k 0 ++ [1]) ?_ ?_
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · omega
      · rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd
          omega
        · rcases List.mem_singleton.mp hd with rfl
          omega
    · exact fun _ ↦ getLast_cons_append_one_ne_zero 1 0 (List.replicate k 0) (by simp)
  have hrev : (1 :: List.replicate k 0 ++ [1]).reverse = 1 :: List.replicate k 0 ++ [1] := by
    simp only [List.cons_append, List.reverse_append, List.reverse_cons, List.reverse_replicate]
    simp
  have hpal : Nat.IsBasePalindrome 10 (10 ^ (k + 1) + 1) :=
    Nat.isBasePalindrome_iff.mpr
      ⟨by decide, by positivity, List.Palindrome.of_reverse_eq (by rw [hdig_eq, hrev])⟩
  refine eighteen_mul_palindrome_mem_vPalindromes_ten hpal fun d hd ↦ ?_
  rw [hdig_eq] at hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact Or.inr rfl
  · rcases List.mem_append.mp hd with hd | hd
    · exact Or.inl (List.mem_replicate.mp hd).2
    · rcases List.mem_singleton.mp hd with rfl
      exact Or.inr rfl

end Papers.arxiv_2405_05267
