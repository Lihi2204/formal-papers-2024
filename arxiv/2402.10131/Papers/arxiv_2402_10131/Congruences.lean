module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Ravi Kalwaniya, Prabhakar
   Yadav, "A Study of monogenity of Binomial Composition", arXiv:2402.10131,
   https://arxiv.org/abs/2402.10131v1, DOI: https://doi.org/10.4064/aa250406-17-6. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.FieldTheory.Finite.Basic

/-!
# `p`-adic Valuations, Polynomial Frobenius Congruences, and Ideal-Square Reductions

This module develops the arithmetic, binomial valuation, Frobenius polynomial lift, and
Dedekind `<p, g>^2` ideal-square reduction lemmas over `ℤ` and `ℤ[X]` used to formalize
*A Study of monogenity of Binomial Composition* by Anuj Jakhar, Ravi Kalwaniya, and Prabhakar Yadav
(`arXiv:2402.10131v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_10131.emultiplicity_pow_prime_pow_sub_one`,
  `Papers.arxiv_2402_10131.padicValInt_pow_prime_pow_sub_one`,
  `Papers.arxiv_2402_10131.pow_dvd_pow_prime_pow_sub_one_iff`,
  `Papers.arxiv_2402_10131.pow_dvd_pow_prime_pow_sub_self_iff`,
  `Papers.arxiv_2402_10131.sq_dvd_pow_prime_pow_sub_self_iff`: `p`-adic valuation and prime-power
  divisibility invariance for `a ^ (p ^ s - 1) - 1` and `a ^ (p ^ s) - a` when `¬ (p : ℤ) ∣ a`.
- `Papers.arxiv_2402_10131.prime_dvd_choose_prime_pow`,
  `Papers.arxiv_2402_10131.not_sq_dvd_choose_prime_pow_imp`: divisibility of
  `Nat.choose (p ^ j) i`.
- `Papers.arxiv_2402_10131.exists_add_C_pow_prime_pow_sub_C_eq`,
  `Papers.arxiv_2402_10131.exists_X_pow_prime_pow_sub_C_eq`,
  `Papers.arxiv_2402_10131.exists_pow_prime_pow_add_C_mul_eq`,
  `Papers.arxiv_2402_10131.exists_comp_X_pow_prime_pow_eq_add_C_mul`: Frobenius polynomial lift
  expansions.
- `Papers.arxiv_2402_10131.caseIvRemainder`, `Papers.arxiv_2402_10131.caseIvRemainder_def`,
  `Papers.arxiv_2402_10131.exists_C_mul_eq_caseIvRemainder`,
  `Papers.arxiv_2402_10131.exists_case_iv_expansion`,
  `Papers.arxiv_2402_10131.exists_C_mul_eq_caseIiRemainder`,
  `Papers.arxiv_2402_10131.exists_case_ii_expansion`:
  modulo-`p^2` expansions and `C (p : ℤ)`-divisible remainders for `(X ^ m - C b) ^ n - C a`.
- `Papers.arxiv_2402_10131.notMem_span_sq_of_not_sq_dvd_map`,
  `Papers.arxiv_2402_10131.C_mul_mem_span_sq_iff`,
  `Papers.arxiv_2402_10131.C_mem_span_sq_iff`,
  `Papers.arxiv_2402_10131.forall_monic_notMem_span_sq_of_pow_expansion`,
  `Papers.arxiv_2402_10131.forall_monic_notMem_span_sq_of_pow_expansion_const`:
  `<p, g>^2` criteria.
- `Papers.arxiv_2402_10131.radical_dvd_iff_forall_prime_dvd`: prime-divisor characterization of
  radical divisibility for nonzero integers.

## Source correspondence

- Section 1 (`main.tex` lines 340, 364–366): `radical_dvd_iff_forall_prime_dvd`,
  `emultiplicity_pow_prime_pow_sub_one`, `padicValInt_pow_prime_pow_sub_one`,
  `pow_dvd_pow_prime_pow_sub_one_iff`, `sq_dvd_pow_prime_pow_sub_self_iff`.
- Section 3 (`main.tex` lines 471–556): `exists_X_pow_prime_pow_sub_C_eq`,
  `exists_case_ii_expansion`, `exists_comp_X_pow_prime_pow_eq_add_C_mul`,
  `exists_case_iv_expansion`, `forall_monic_notMem_span_sq_of_pow_expansion`,
  `forall_monic_notMem_span_sq_of_pow_expansion_const`.

## Formalization Notes

In `arXiv:2402.10131v1`, Section 3 Case (iv) (`main.tex` lines 519–527) and Section 1 (`main.tex`
line 353), distributing $n(x^s - b)^{(n - 1)p^j}$ across
$\sum_{i = 1}^{p^j - 1} \binom{p^j}{i} (x^s - b)^{p^j - i} b^i + (b^{p^j} - b)$ omits the factor
$(x^s - b)^{(n - 1)p^j}$ on $n(b^{p^j} - b)$. `caseIvRemainder` retains
`(X ^ s - C b) ^ ((n - 1) * p ^ j)` so `exists_case_iv_expansion` holds for all `n ≥ 2`, `j ≥ 1`.
-/

public section

open Polynomial

namespace Papers.arxiv_2402_10131

/-! ### Finite-Sum Splitting Helpers -/

private lemma sum_range_succ_split_ends {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range (N + 1), f i = f 0 + f N + ∑ i ∈ Finset.Ico 1 N, f i := by
  have hsplit : Finset.range (N + 1) = insert 0 (insert N (Finset.Ico 1 N)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0 : 0 ∉ insert N (Finset.Ico 1 N) := by simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert h0, Finset.sum_insert (by simp), add_assoc]

private lemma sum_range_succ_split_two {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range (N + 1), f i = f 0 + f 1 + ∑ i ∈ Finset.Icc 2 N, f i := by
  have hsplit : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : 0 ∉ insert 1 (Finset.Icc 2 N) := by simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert h0, Finset.sum_insert (by simp), add_assoc]

private lemma exists_add_C_mul_pow_eq (A B : ℤ[X]) (m : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℤ[X],
      (A + C m * B) ^ n = A ^ n + C (n : ℤ) * A ^ (n - 1) * (C m * B) + C (m ^ 2) * R := by
  refine ⟨∑ k ∈ Finset.Icc 2 n, C (m ^ (k - 2) * (n.choose k : ℤ)) * B ^ k * A ^ (n - k), ?_⟩
  rw [add_comm A, add_pow, sum_range_succ_split_two _ (by omega)]
  simp only [pow_zero, pow_one, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, mul_one, one_mul]
  have hrest :
      (∑ k ∈ Finset.Icc 2 n, (C m * B) ^ k * A ^ (n - k) * (n.choose k : ℤ[X])) =
      C (m ^ 2) * ∑ k ∈ Finset.Icc 2 n,
        C (m ^ (k - 2) * (n.choose k : ℤ)) * B ^ k * A ^ (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hmk : m ^ k = m ^ 2 * m ^ (k - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk.1, pow_add, mul_comm]
    rw [mul_pow, ← C_pow, hmk, ← C_eq_natCast]; simp only [map_mul]; ring
  rw [hrest, ← C_eq_natCast]; ring

/-! ### Section 1: `p`-adic Valuation of `a ^ (p ^ s - 1) - 1` -/

private lemma geom_sum_prime_pow_eq (p s : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range s, p ^ i) = p ^ s - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases p with _ | p
    · cases s <;> simp
    · simp only [Nat.add_sub_cancel]
      have h1 : 1 ≤ (p + 1) ^ s := Nat.one_le_pow s (p + 1) (Nat.succ_pos p)
      have hpow : (p + 1) ^ (s + 1) = (p + 1) ^ s + p * (p + 1) ^ s := by rw [pow_succ]; ring
      omega

private lemma prime_not_dvd_geom_sum {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) :
    ¬ (p : ℤ) ∣ (∑ i ∈ Finset.range s, (p : ℤ) ^ i) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := Nat.exists_eq_add_of_le' hs
  rw [Finset.sum_range_succ', pow_zero]
  have hdvd : (p : ℤ) ∣ ∑ k ∈ Finset.range t, (p : ℤ) ^ (k + 1) :=
    Finset.dvd_sum fun k _ ↦ by rw [pow_succ']; exact dvd_mul_right (p : ℤ) _
  exact fun hsum ↦ (Nat.prime_iff_prime_int.mp hp).not_dvd_one (by simpa using dvd_sub hsum hdvd)

private lemma prime_dvd_pow_prime_pow_sub_self {p : ℕ} (hp : p.Prime) (a : ℤ) (k : ℕ) :
    (p : ℤ) ∣ a ^ (p ^ k) - a := by
  let hFact : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card_pow, sub_self]

/-- For any prime `p`, integer `a` not divisible by `p`, and `1 ≤ s`, the extended `p`-adic
multiplicity of `a ^ (p ^ s - 1) - 1` equals that of `a ^ (p - 1) - 1`. -/
theorem emultiplicity_pow_prime_pow_sub_one {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) {s : ℕ} (hs : 1 ≤ s) :
    emultiplicity (p : ℤ) (a ^ (p ^ s - 1) - 1) = emultiplicity (p : ℤ) (a ^ (p - 1) - 1) := by
  let hFact : Fact p.Prime := ⟨hp⟩
  set m : ℕ := ∑ i ∈ Finset.range s, p ^ i with hm_def
  have hm_pos : 1 ≤ m := by
    obtain ⟨t, hst⟩ := Nat.exists_eq_add_of_le' hs
    rw [hm_def, hst, Finset.sum_range_succ', pow_zero]; omega
  set k : ℤ := a ^ (p - 1) - 1
  have hk_dvd : (p : ℤ) ∣ k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [k, ZMod.pow_card_sub_one_eq_one ha0]
  rw [← geom_sum_prime_pow_eq p s, pow_mul, (by simp [k] : a ^ (p - 1) = k + 1)]
  rcases eq_or_ne k 0 with hkz | hkz
  · simp [hkz]
  · have hexp :
        (k + 1) ^ m - 1 = k * ((m : ℤ) + ∑ r ∈ Finset.Icc 2 m, (m.choose r : ℤ) * k ^ (r - 1)) := by
      rw [add_pow, sum_range_succ_split_two _ hm_pos]
      simp only [pow_zero, pow_one, one_pow, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.cast_one, mul_one]
      have hsum_k :
          (∑ r ∈ Finset.Icc 2 m, k ^ r * (m.choose r : ℤ)) =
            k * ∑ r ∈ Finset.Icc 2 m, (m.choose r : ℤ) * k ^ (r - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr1 : 1 ≤ r := by simp only [Finset.mem_Icc] at hr; omega
        have hpow : k ^ r = k * k ^ (r - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
        rw [hpow]; ring
      rw [hsum_k]; ring
    set u : ℤ := (m : ℤ) + ∑ r ∈ Finset.Icc 2 m, (m.choose r : ℤ) * k ^ (r - 1)
    have hp_not_dvd_u : ¬ (p : ℤ) ∣ u := by
      have hdvd_rest : (p : ℤ) ∣ ∑ r ∈ Finset.Icc 2 m, (m.choose r : ℤ) * k ^ (r - 1) :=
        Finset.dvd_sum fun r hr ↦ dvd_mul_of_dvd_right
          (dvd_pow hk_dvd (by simp only [Finset.mem_Icc] at hr; omega)) _
      have hm_ndvd : ¬ (p : ℤ) ∣ (m : ℤ) := by simpa [hm_def] using prime_not_dvd_geom_sum hp hs
      exact fun hu ↦ hm_ndvd (by simpa [u] using dvd_sub hu hdvd_rest)
    rw [hexp, emultiplicity_mul (Nat.prime_iff_prime_int.mp hp),
      emultiplicity_eq_zero.mpr hp_not_dvd_u, add_zero]

/-- For any prime `p`, integer `a` not divisible by `p`, and `1 ≤ s`, the integer `p`-adic valuation
`padicValInt p (a ^ (p ^ s - 1) - 1)` equals `padicValInt p (a ^ (p - 1) - 1)`. -/
theorem padicValInt_pow_prime_pow_sub_one {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) {s : ℕ} (hs : 1 ≤ s) :
    padicValInt p (a ^ (p ^ s - 1) - 1) = padicValInt p (a ^ (p - 1) - 1) := by
  rw [padicValInt.of_ne_one_ne_zero, padicValInt.of_ne_one_ne_zero]
  exact multiplicity_eq_of_emultiplicity_eq (emultiplicity_pow_prime_pow_sub_one hp ha hs)

/-- For any prime `p`, integer `a` not divisible by `p`, `1 ≤ s`, and `r : ℕ`, `(p : ℤ) ^ r`
divides `a ^ (p ^ s - 1) - 1` if and only if `(p : ℤ) ^ r` divides `a ^ (p - 1) - 1`. -/
theorem pow_dvd_pow_prime_pow_sub_one_iff {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    (p : ℤ) ^ r ∣ (a ^ (p ^ s - 1) - 1) ↔ (p : ℤ) ^ r ∣ (a ^ (p - 1) - 1) := by
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
    emultiplicity_pow_prime_pow_sub_one hp ha hs]

/-- For any prime `p`, integer `a` not divisible by `p`, `1 ≤ s`, and `r : ℕ`, `(p : ℤ) ^ r`
divides `a ^ (p ^ s) - a` if and only if `(p : ℤ) ^ r` divides `a ^ p - a`. -/
theorem pow_dvd_pow_prime_pow_sub_self_iff {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    (p : ℤ) ^ r ∣ (a ^ (p ^ s) - a) ↔ (p : ℤ) ^ r ∣ (a ^ p - a) := by
  have hlhs : a ^ (p ^ s) - a = a * (a ^ (p ^ s - 1) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_pow s p hp.pos), pow_succ']
    ring
  have hrhs : a ^ p - a = a * (a ^ (p - 1) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp.one_lt.le, pow_succ']
    ring
  have hcop : IsCoprime ((p : ℤ) ^ r) a :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).pow_left
  have hdvd_iff (x : ℤ) : (p : ℤ) ^ r ∣ a * x ↔ (p : ℤ) ^ r ∣ x :=
    ⟨hcop.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h a⟩
  rw [hlhs, hrhs, hdvd_iff, hdvd_iff]; exact pow_dvd_pow_prime_pow_sub_one_iff hp ha hs r

/-- For any prime `p`, integer `a` not divisible by `p`, and `1 ≤ s`, `(p : ℤ) ^ 2` divides
`a ^ (p ^ s) - a` if and only if `(p : ℤ) ^ 2` divides `a ^ p - a`. -/
theorem sq_dvd_pow_prime_pow_sub_self_iff {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    {s : ℕ} (hs : 1 ≤ s) : (p : ℤ) ^ 2 ∣ (a ^ (p ^ s) - a) ↔ (p : ℤ) ^ 2 ∣ (a ^ p - a) :=
  pow_dvd_pow_prime_pow_sub_self_iff hp ha hs 2

/-! ### Section 2: Binomial Valuations and Frobenius Lift Expansions in `ℤ[X]` -/

/-- If `p` is prime and `1 ≤ i < p ^ j`, then `p` divides `Nat.choose (p ^ j) i`. -/
theorem prime_dvd_choose_prime_pow {p j i : ℕ} (hp : p.Prime) (hi₁ : 1 ≤ i) (hi₂ : i < p ^ j) :
    p ∣ Nat.choose (p ^ j) i := hp.dvd_choose_pow (by omega) hi₂.ne

/-- If `p` is prime, `1 ≤ j`, `1 ≤ i < p ^ j`, and `p ^ 2` does not divide `Nat.choose (p ^ j) i`,
then `p ^ (j - 1)` divides `i`. -/
theorem not_sq_dvd_choose_prime_pow_imp {p j i : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hi₁ : 1 ≤ i) (hi₂ : i < p ^ j) (hndvd : ¬ p ^ 2 ∣ Nat.choose (p ^ j) i) :
    p ^ (j - 1) ∣ i := by
  have hsum := hp.emultiplicity_choose_prime_pow_add_emultiplicity hi₂.le (by omega)
  have hj_eq : (j : ℕ∞) = (j - 1 : ℕ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hj).symm
  rw [hj_eq] at hsum
  have hlt : emultiplicity p (Nat.choose (p ^ j) i) < ((2 : ℕ) : ℕ∞) := by
    rwa [← not_le, ← pow_dvd_iff_le_emultiplicity]
  rw [pow_dvd_iff_le_emultiplicity]
  cases hc : emultiplicity p (Nat.choose (p ^ j) i) with
  | top => simp [hc] at hlt
  | coe c =>
    rw [hc] at hlt hsum
    have hlt' : c < 2 := by exact_mod_cast hlt
    cases hi_m : emultiplicity p i with
    | top => exact le_top
    | coe d =>
      rw [hi_m] at hsum
      have hcd : c + d = (j - 1) + 1 := by exact_mod_cast hsum
      exact_mod_cast (by omega : j - 1 ≤ d)

private lemma exists_C_intCast_mul_of_map_eq_zero {n : ℕ} {P : ℤ[X]}
    (hP : P.map (Int.castRingHom (ZMod n)) = 0) :
    ∃ Q : ℤ[X], P = C (n : ℤ) * Q := by
  refine ⟨∑ d ∈ P.support, monomial d (P.coeff d / (n : ℤ)), ?_⟩
  conv_lhs => rw [P.as_sum_support]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [C_mul_monomial]; congr 1
  have hdvd : (n : ℤ) ∣ P.coeff d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using congrArg (fun q ↦ q.coeff d) hP
  exact (Int.mul_ediv_cancel' hdvd).symm

/-- For a prime `p`, polynomial `H : ℤ[X]`, integer `a`, and `k : ℕ`,
`(H + C a) ^ (p ^ k) - C a = H ^ (p ^ k) + C (p : ℤ) * H * M + C (a ^ (p ^ k) - a)`
for some `M : ℤ[X]`. -/
theorem exists_add_C_pow_prime_pow_sub_C_eq {p : ℕ} (hp : p.Prime) (H : ℤ[X])
    (a : ℤ) (k : ℕ) :
    ∃ M : ℤ[X],
      (H + C a) ^ (p ^ k) - C a = H ^ (p ^ k) + C (p : ℤ) * H * M + C (a ^ (p ^ k) - a) := by
  have hdvd_mid :
      C (p : ℤ) * H ∣
        ∑ i ∈ Finset.Ico 1 (p ^ k), H ^ i * (C a) ^ (p ^ k - i) * ((p ^ k).choose i : ℤ[X]) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    obtain ⟨q, hq⟩ := prime_dvd_choose_prime_pow hp hi.1 hi.2
    refine ⟨H ^ (i - 1) * (C a) ^ (p ^ k - i) * C (q : ℤ), ?_⟩
    have hi_pow : H ^ i = H * H ^ (i - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi.1, pow_succ']
    have hchoose : ((p ^ k).choose i : ℤ[X]) = C (p : ℤ) * C (q : ℤ) := by
      rw [hq, Nat.cast_mul, ← C_eq_natCast, ← C_eq_natCast]
    rw [hi_pow, hchoose]; ring
  obtain ⟨M, hM⟩ := hdvd_mid
  refine ⟨M, ?_⟩
  rw [add_pow, sum_range_succ_split_ends _ (Nat.one_le_pow k p hp.pos)]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
    Nat.sub_self, Nat.choose_self]
  rw [hM, ← C_pow, map_sub]; ring

/-- For a prime `p`, integer `b`, and `j s : ℕ`, setting `h = X ^ s - C b`, we have
`X ^ (p ^ j * s) - C b = h ^ (p ^ j) + C (p : ℤ) * h * T + C (b ^ (p ^ j) - b)` for some
`T : ℤ[X]`. -/
theorem exists_X_pow_prime_pow_sub_C_eq {p : ℕ} (hp : p.Prime) (b : ℤ) (j s : ℕ) :
    ∃ T : ℤ[X],
      X ^ (p ^ j * s) - C b =
        (X ^ s - C b) ^ (p ^ j) + C (p : ℤ) * (X ^ s - C b) * T + C (b ^ (p ^ j) - b) := by
  obtain ⟨T, hT⟩ := exists_add_C_pow_prime_pow_sub_C_eq hp (X ^ s - C b) b j
  have hpow : ((X ^ s - C b : ℤ[X]) + C b) ^ (p ^ j) = X ^ (p ^ j * s) := by
    rw [sub_add_cancel, ← pow_mul, mul_comm]
  exact ⟨T, by rwa [hpow] at hT⟩

/-- For a prime `p`, polynomials `A B : ℤ[X]`, and `1 ≤ k`,
`(A + C (p : ℤ) * B) ^ (p ^ k) = A ^ (p ^ k) + C ((p : ℤ) ^ 2) * Q` for some `Q : ℤ[X]`. -/
theorem exists_pow_prime_pow_add_C_mul_eq {p : ℕ} (hp : p.Prime) (A B : ℤ[X])
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ Q : ℤ[X], (A + C (p : ℤ) * B) ^ (p ^ k) = A ^ (p ^ k) + C ((p : ℤ) ^ 2) * Q := by
  have hpk_two : 2 ≤ p ^ k := (by simpa using hp.two_le : 2 ≤ p ^ 1).trans
    (Nat.pow_le_pow_right hp.pos hk)
  obtain ⟨R, hR⟩ := exists_add_C_mul_pow_eq A B (p : ℤ) hpk_two
  refine ⟨C ((p : ℤ) ^ (k - 1)) * A ^ (p ^ k - 1) * B + R, ?_⟩
  have hpk_cast : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    push_cast; rfl
  rw [hR, hpk_cast]; simp only [sq, map_mul]; ring

private lemma zmod_comp_X_pow_card {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) :
    f.comp (X ^ p) = f ^ p := by
  refine Polynomial.induction_on' f (fun f₁ f₂ hf₁ hf₂ ↦ by rw [add_comp, hf₁, hf₂, add_pow_char])
    fun n c ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
    ZMod.pow_card, ← pow_mul, mul_comm p n, pow_mul]

private lemma zmod_comp_X_pow_card_pow {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (j : ℕ) :
    f.comp (X ^ (p ^ j)) = f ^ (p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hX : (X : (ZMod p)[X]) ^ (p ^ (j + 1)) = (X ^ (p ^ j)).comp (X ^ p) := by
      rw [pow_comp, X_comp, ← pow_mul, ← pow_succ']
    rw [hX, ← comp_assoc, ih, pow_comp, zmod_comp_X_pow_card, ← pow_mul, ← pow_succ']

/-- Frobenius congruence for integer polynomials: for any prime `p`, `h : ℤ[X]`, and `j : ℕ`,
`h.comp (X ^ (p ^ j)) = h ^ (p ^ j) + C (p : ℤ) * M` for some `M : ℤ[X]`. -/
theorem exists_comp_X_pow_prime_pow_eq_add_C_mul {p : ℕ} (hp : p.Prime) (h : ℤ[X]) (j : ℕ) :
    ∃ M : ℤ[X], h.comp (X ^ (p ^ j)) = h ^ (p ^ j) + C (p : ℤ) * M := by
  let hFact : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  have hmap : (h.comp (X ^ (p ^ j)) - h ^ (p ^ j)).map φ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_pow, zmod_comp_X_pow_card_pow, sub_self]
  obtain ⟨M, hM⟩ := exists_C_intCast_mul_of_map_eq_zero hmap
  exact ⟨M, sub_eq_iff_eq_add'.mp hM⟩

/-- The explicit modulo-`p^2` remainder polynomial in the expansion of
`(X ^ (p ^ j * s) - C b) ^ n - C a` when `p` divides `m = p ^ j * s`, retaining the factor
`(X ^ s - C b) ^ ((n - 1) * p ^ j)` on `n * (b ^ (p ^ j) - b)`. -/
@[expose] noncomputable def caseIvRemainder (p n j s : ℕ) (a b : ℤ) : ℤ[X] :=
  C (a ^ (p ^ j) - a) + C (n : ℤ) * (∑ i ∈ Finset.Icc 1 (p - 1),
    C ((Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) * b ^ i) *
      (X ^ s - C b) ^ (n * p ^ j - i * p ^ (j - 1))) +
    C ((n : ℤ) * (b ^ (p ^ j) - b)) * (X ^ s - C b) ^ ((n - 1) * p ^ j)

theorem caseIvRemainder_def (p n j s : ℕ) (a b : ℤ) :
    caseIvRemainder p n j s a b = C (a ^ (p ^ j) - a) + C (n : ℤ) * (∑ i ∈ Finset.Icc 1 (p - 1),
      C ((Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) * b ^ i) *
        (X ^ s - C b) ^ (n * p ^ j - i * p ^ (j - 1))) +
      C ((n : ℤ) * (b ^ (p ^ j) - b)) * (X ^ s - C b) ^ ((n - 1) * p ^ j) := rfl

private lemma mul_pow_pred_bounds {p j i : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hi : i ∈ Finset.Icc 1 (p - 1)) : 1 ≤ i * p ^ (j - 1) ∧ i * p ^ (j - 1) < p ^ j := by
  simp only [Finset.mem_Icc] at hi
  have hpos : 1 ≤ p ^ (j - 1) := Nat.one_le_pow (j - 1) p hp.pos
  have hpj_eq : p * p ^ (j - 1) = p ^ j := by conv_rhs => rw [← Nat.sub_add_cancel hj, pow_succ']
  exact ⟨Nat.mul_pos hi.1 hpos,
    hpj_eq ▸ Nat.mul_lt_mul_of_pos_right (by have := hp.pos; omega) hpos⟩

/-- For a prime `p` and `1 ≤ j`, `caseIvRemainder p n j s a b` is divisible by `C (p : ℤ)` in
`ℤ[X]`. -/
theorem exists_C_mul_eq_caseIvRemainder {p : ℕ} (hp : p.Prime) (n : ℕ)
    {j : ℕ} (hj : 1 ≤ j) (s : ℕ) (a b : ℤ) :
    ∃ Q : ℤ[X], C (p : ℤ) * Q = caseIvRemainder p n j s a b := by
  suffices hdvd : C (p : ℤ) ∣ caseIvRemainder p n j s a b from
    let ⟨Q, hQ⟩ := hdvd; ⟨Q, hQ.symm⟩
  rw [caseIvRemainder_def]
  have h1 : C (p : ℤ) ∣ C (a ^ (p ^ j) - a) :=
    let ⟨qa, hqa⟩ := prime_dvd_pow_prime_pow_sub_self hp a j; ⟨C qa, by rw [hqa, map_mul]⟩
  have h2 : C (p : ℤ) ∣ C (n : ℤ) * (∑ i ∈ Finset.Icc 1 (p - 1),
      C ((Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) * b ^ i) *
        (X ^ s - C b) ^ (n * p ^ j - i * p ^ (j - 1))) := by
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun i hi ↦ ?_) _
    obtain ⟨hb1, hb2⟩ := mul_pow_pred_bounds hp hj hi
    obtain ⟨qi, hqi⟩ := prime_dvd_choose_prime_pow hp hb1 hb2
    refine ⟨C ((qi : ℤ) * b ^ i) * (X ^ s - C b) ^ (n * p ^ j - i * p ^ (j - 1)), ?_⟩
    have hch : (Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) = (p : ℤ) * qi := by exact_mod_cast hqi
    rw [hch, mul_assoc, map_mul, mul_assoc]
  have h3 : C (p : ℤ) ∣ C ((n : ℤ) * (b ^ (p ^ j) - b)) * (X ^ s - C b) ^ ((n - 1) * p ^ j) := by
    obtain ⟨qb, hqb⟩ := prime_dvd_pow_prime_pow_sub_self hp b j
    exact ⟨C ((n : ℤ) * qb) * (X ^ s - C b) ^ ((n - 1) * p ^ j),
      by rw [hqb]; simp only [map_mul]; ring⟩
  exact dvd_add (dvd_add h1 h2) h3

private lemma case_iv_sum_mod_sq {p n j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (g : ℤ[X]) (b : ℤ) :
    ∃ Q : ℤ[X], (∑ m ∈ Finset.Icc 1 (p ^ j - 1),
        C ((Nat.choose (p ^ j) m : ℤ) * b ^ m) * g ^ (n * p ^ j - m)) =
      (∑ i ∈ Finset.Icc 1 (p - 1), C ((Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) * b ^ i) *
        g ^ (n * p ^ j - i * p ^ (j - 1))) + C ((p : ℤ) ^ 2) * Q := by
  have hpj_eq : p * p ^ (j - 1) = p ^ j := by conv_rhs => rw [← Nat.sub_add_cancel hj, pow_succ']
  set S_dvd := {m ∈ Finset.Icc 1 (p ^ j - 1) | p ^ (j - 1) ∣ m} with hSdvd_def
  set S_ndvd := {m ∈ Finset.Icc 1 (p ^ j - 1) | ¬ p ^ (j - 1) ∣ m} with hSndvd_def
  have hndvd_sq : C ((p : ℤ) ^ 2) ∣
      ∑ m ∈ S_ndvd, C ((Nat.choose (p ^ j) m : ℤ) * b ^ m) * g ^ (n * p ^ j - m) := by
    refine Finset.dvd_sum fun m hm ↦ ?_
    rw [hSndvd_def] at hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨qm, hqm⟩ : p ^ 2 ∣ Nat.choose (p ^ j) m := by
      by_contra hnsq; exact hm.2 (not_sq_dvd_choose_prime_pow_imp hp hj hm.1.1 (by omega) hnsq)
    refine ⟨C ((qm : ℤ) * b ^ m) * g ^ (n * p ^ j - m), ?_⟩
    have hch : (Nat.choose (p ^ j) m : ℤ) = (p : ℤ) ^ 2 * qm := by exact_mod_cast hqm
    rw [hch, mul_assoc, map_mul, mul_assoc]
  have hdvd_bij : (∑ m ∈ S_dvd, C ((Nat.choose (p ^ j) m : ℤ) * b ^ m) * g ^ (n * p ^ j - m)) =
      ∑ i ∈ Finset.Icc 1 (p - 1), C ((Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) *
        b ^ (i * p ^ (j - 1))) * g ^ (n * p ^ j - i * p ^ (j - 1)) := by
    symm; refine Finset.sum_nbij (fun i ↦ i * p ^ (j - 1)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro i hi
      obtain ⟨hb1, hb2⟩ := mul_pow_pred_bounds hp hj hi
      rw [hSdvd_def]; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hb1, by omega⟩, dvd_mul_left _ _⟩
    · exact fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) heq
    · intro m hm
      rw [Finset.mem_coe, hSdvd_def] at hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨i, hi_eq⟩ := hm.2
      refine ⟨i, ?_, by dsimp; rw [mul_comm, ← hi_eq]⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero fun hi0 ↦ by simp [hi0] at hi_eq; omega
      have hlt : i * p ^ (j - 1) < p * p ^ (j - 1) := by rw [mul_comm, ← hi_eq, hpj_eq]; omega
      exact ⟨hi1, by have := lt_of_mul_lt_mul_right' hlt; omega⟩
  have hdvd_diff : C ((p : ℤ) ^ 2) ∣
      (∑ i ∈ Finset.Icc 1 (p - 1), C ((Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) *
        b ^ (i * p ^ (j - 1))) * g ^ (n * p ^ j - i * p ^ (j - 1))) -
      (∑ i ∈ Finset.Icc 1 (p - 1), C ((Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) * b ^ i) *
        g ^ (n * p ^ j - i * p ^ (j - 1))) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun i hi ↦ ?_
    obtain ⟨hb1, hb2⟩ := mul_pow_pred_bounds hp hj hi
    obtain ⟨q₁, hq₁⟩ := prime_dvd_choose_prime_pow hp hb1 hb2
    obtain ⟨q₂, hq₂⟩ : (p : ℤ) ∣ b ^ (i * p ^ (j - 1)) - b ^ i := by
      let hFact : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, mul_comm i, pow_mul]
      push_cast; rw [ZMod.pow_card_pow, sub_self]
    refine ⟨C ((q₁ : ℤ) * q₂) * g ^ (n * p ^ j - i * p ^ (j - 1)), ?_⟩
    have hch : (Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) = (p : ℤ) * q₁ := by exact_mod_cast hq₁
    have hsub_eq : (Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) * b ^ (i * p ^ (j - 1)) -
        (Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) * b ^ i = (p : ℤ) ^ 2 * ((q₁ : ℤ) * q₂) := by
      calc (Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) * b ^ (i * p ^ (j - 1)) -
            (Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) * b ^ i
          = (Nat.choose (p ^ j) (i * p ^ (j - 1)) : ℤ) * (b ^ (i * p ^ (j - 1)) - b ^ i) := by ring
        _ = ((p : ℤ) * q₁) * ((p : ℤ) * q₂) := by rw [hch, hq₂]
        _ = (p : ℤ) ^ 2 * ((q₁ : ℤ) * q₂) := by ring
    rw [← sub_mul, ← map_sub, hsub_eq, map_mul, mul_assoc]
  obtain ⟨Q_ndvd, hQ_ndvd⟩ := hndvd_sq; obtain ⟨Q_dvd, hQ_dvd⟩ := hdvd_diff
  refine ⟨Q_dvd + Q_ndvd, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p ^ j - 1))
    (fun m ↦ p ^ (j - 1) ∣ m), ← hSdvd_def, ← hSndvd_def, hdvd_bij,
    sub_eq_iff_eq_add.mp hQ_dvd, hQ_ndvd]; ring

/-- Exact modulo-`p^2` expansion for `(X ^ (p ^ j * s) - C b) ^ n - C a` when `p` is prime,
`2 ≤ n`, and `1 ≤ j`. -/
theorem exists_case_iv_expansion {p : ℕ} (hp : p.Prime) {n j : ℕ}
    (hn : 2 ≤ n) (hj : 1 ≤ j) (s : ℕ) (a b : ℤ) :
    ∃ N₂ N₃ : ℤ[X],
      (X ^ (p ^ j * s) - C b) ^ n - C a =
        ((X ^ s - C b) ^ n - C a) ^ (p ^ j) + C (p : ℤ) * ((X ^ s - C b) ^ n - C a) * N₂ +
          C ((p : ℤ) ^ 2) * N₃ + caseIvRemainder p n j s a b := by
  set g : ℤ[X] := X ^ s - C b
  set h : ℤ[X] := g ^ n - C a
  have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
  set Δ : ℤ[X] := (∑ m ∈ Finset.Icc 1 (p ^ j - 1),
    C ((Nat.choose (p ^ j) m : ℤ) * b ^ m) * g ^ (p ^ j - m)) + C (b ^ (p ^ j) - b) with hΔ_def
  have hIco_eq : Finset.Ico 1 (p ^ j) = Finset.Icc 1 (p ^ j - 1) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hXpow : X ^ (p ^ j * s) - C b = g ^ (p ^ j) + Δ := by
    have hgb : C b + g = X ^ s := by rw [add_comm]; exact sub_add_cancel _ _
    have h1 : X ^ (p ^ j * s) - C b = (C b + g) ^ (p ^ j) - C b := by rw [hgb, ← pow_mul, mul_comm]
    rw [h1, add_pow, sum_range_succ_split_ends _ hpj_pos, hIco_eq]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
      Nat.sub_self, Nat.choose_self, ← C_pow]
    have hinner :
        (∑ m ∈ Finset.Icc 1 (p ^ j - 1), C (b ^ m) * g ^ (p ^ j - m) * ((p ^ j).choose m : ℤ[X])) =
        ∑ m ∈ Finset.Icc 1 (p ^ j - 1), C ((Nat.choose (p ^ j) m : ℤ) * b ^ m) * g ^ (p ^ j - m) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [← C_eq_natCast, map_mul]; ring
    rw [hinner, hΔ_def, map_sub]; ring
  obtain ⟨Δ₀, hΔ₀⟩ : C (p : ℤ) ∣ Δ := by
    rw [hΔ_def]
    refine dvd_add (Finset.dvd_sum fun m hm ↦ ?_) ?_
    · simp only [Finset.mem_Icc] at hm
      obtain ⟨qm, hqm⟩ := prime_dvd_choose_prime_pow (j := j) hp hm.1 (by omega)
      refine ⟨C ((qm : ℤ) * b ^ m) * g ^ (p ^ j - m), ?_⟩
      have hch : (Nat.choose (p ^ j) m : ℤ) = (p : ℤ) * qm := by exact_mod_cast hqm
      rw [hch, mul_assoc, map_mul, mul_assoc]
    · obtain ⟨qb, hqb⟩ := prime_dvd_pow_prime_pow_sub_self hp b j
      exact ⟨C qb, by rw [hqb, map_mul]⟩
  obtain ⟨R₁, hR₁⟩ := exists_add_C_mul_pow_eq (g ^ (p ^ j)) Δ₀ (p : ℤ) hn
  have hdist :
      g ^ ((n - 1) * p ^ j) *
        (∑ m ∈ Finset.Icc 1 (p ^ j - 1), C ((Nat.choose (p ^ j) m : ℤ) * b ^ m) * g ^ (p ^ j - m)) =
        ∑ m ∈ Finset.Icc 1 (p ^ j - 1),
          C ((Nat.choose (p ^ j) m : ℤ) * b ^ m) * g ^ (n * p ^ j - m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Icc] at hm
    have hnp : (n - 1) * p ^ j + p ^ j = n * p ^ j := by
      calc (n - 1) * p ^ j + p ^ j = ((n - 1) + 1) * p ^ j := by ring
        _ = n * p ^ j := by rw [Nat.sub_add_cancel (by omega)]
    rw [mul_left_comm, ← pow_add, (by omega : (n - 1) * p ^ j + (p ^ j - m) = n * p ^ j - m)]
  obtain ⟨Q_sum, hQ_sum⟩ := case_iv_sum_mod_sq (n := n) hp hj g b
  obtain ⟨N₂, hN₂⟩ := exists_add_C_pow_prime_pow_sub_C_eq hp h a j
  have hg_ha : (g ^ (p ^ j)) ^ n = (h + C a) ^ (p ^ j) := by
    rw [sub_add_cancel (g ^ n) (C a), ← pow_mul, ← pow_mul, mul_comm]
  have hg_n1 : (g ^ (p ^ j)) ^ (n - 1) = g ^ ((n - 1) * p ^ j) := by rw [← pow_mul, mul_comm]
  refine ⟨N₂, R₁ + C (n : ℤ) * Q_sum, ?_⟩
  rw [hXpow, hΔ₀, hR₁, hg_ha, hg_n1, ← hΔ₀, hΔ_def, mul_assoc (C (n : ℤ)), mul_add, hdist,
    hQ_sum, caseIvRemainder_def, sub_eq_iff_eq_add.mp hN₂]
  simp only [g, h, map_mul]; ring

/-- For a prime `p` dividing `b`, the polynomial
`C (a ^ (p ^ (j + k)) - a) - C (((p ^ k * s' : ℕ) : ℤ) * b) * (X ^ (p ^ j * s) - C b) ^
  (p ^ k * s' - 1)` is divisible by `C (p : ℤ)` in `ℤ[X]`. -/
theorem exists_C_mul_eq_caseIiRemainder {p : ℕ} (hp : p.Prime) {b : ℤ}
    (hb : (p : ℤ) ∣ b) (a : ℤ) (j k s s' : ℕ) :
    ∃ Q : ℤ[X],
      C (p : ℤ) * Q = C (a ^ (p ^ (j + k)) - a) -
        C (((p ^ k * s' : ℕ) : ℤ) * b) * (X ^ (p ^ j * s) - C b) ^ (p ^ k * s' - 1) := by
  obtain ⟨qa, hqa⟩ := prime_dvd_pow_prime_pow_sub_self hp a (j + k)
  obtain ⟨qb, rfl⟩ := hb
  refine ⟨C qa - C (((p ^ k * s' : ℕ) : ℤ) * qb) * (X ^ (p ^ j * s) - C ((p : ℤ) * qb)) ^
    (p ^ k * s' - 1), ?_⟩
  rw [hqa]; simp only [map_mul, mul_sub]; ring

/-- Exact modulo-`p^2` expansion for `(X ^ (p ^ j * s) - C b) ^ (p ^ k * s') - C a` when `p` is
prime, `(p : ℤ) ∣ b`, and `2 ≤ p ^ k * s'`. -/
theorem exists_case_ii_expansion {p : ℕ} (hp : p.Prime) {b : ℤ}
    (hb : (p : ℤ) ∣ b) (a : ℤ) (j k s s' : ℕ) (hn : 2 ≤ p ^ k * s') :
    ∃ M₁ M₂ : ℤ[X],
      (X ^ (p ^ j * s) - C b) ^ (p ^ k * s') - C a =
        (X ^ (s * s') - C a) ^ (p ^ (j + k)) + C (p : ℤ) * (X ^ (s * s') - C a) * M₁ +
          C ((p : ℤ) ^ 2) * M₂ + (C (a ^ (p ^ (j + k)) - a) -
            C (((p ^ k * s' : ℕ) : ℤ) * b) * (X ^ (p ^ j * s) - C b) ^ (p ^ k * s' - 1)) := by
  set m : ℕ := p ^ j * s
  set n : ℕ := p ^ k * s'
  set g : ℤ[X] := X ^ m - C b
  set h : ℤ[X] := X ^ (s * s') - C a
  obtain ⟨qb, hqb⟩ := hb
  have hXmn : (g + C (p : ℤ) * C qb) ^ n = (h + C a) ^ (p ^ (j + k)) := by
    have hgb : g + C (p : ℤ) * C qb = X ^ m := by rw [← map_mul, ← hqb]; exact sub_add_cancel _ _
    rw [hgb, sub_add_cancel (X ^ (s * s')) (C a), ← pow_mul, ← pow_mul]
    congr 1; simp only [m, n, pow_add]; ring
  obtain ⟨R, hR⟩ := exists_add_C_mul_pow_eq g (C qb) (p : ℤ) hn
  obtain ⟨M₁, hM₁⟩ := exists_add_C_pow_prime_pow_sub_C_eq hp h a (j + k)
  refine ⟨M₁, -R, ?_⟩
  have hg_eq : g ^ n - C a = (h + C a) ^ (p ^ (j + k)) - C a -
      C (n : ℤ) * g ^ (n - 1) * (C (p : ℤ) * C qb) - C ((p : ℤ) ^ 2) * R := by
    rw [← hXmn, hR]; ring
  rw [hg_eq, hM₁, hqb]; simp only [map_mul]; ring

/-! ### Section 3: Master Ideal-Square `<p, g>^2` Reduction Lemmas in `ℤ[X]` -/

private lemma mem_span_C_pair_sq_iff {p : ℕ} {f g : ℤ[X]} :
    f ∈ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2 ↔
      ∃ A B D : ℤ[X], f = C ((p : ℤ) ^ 2) * A + C (p : ℤ) * g * B + g ^ 2 * D := by
  set I : Ideal ℤ[X] := Ideal.span ({C (p : ℤ), g} : Set ℤ[X])
  have hp_mem : C (p : ℤ) ∈ I := Ideal.subset_span (by simp)
  have hg_mem : g ∈ I := Ideal.subset_span (by simp)
  constructor
  · intro hf; rw [sq] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy ↦ ?_) ?_
    · rw [Ideal.mem_span_pair] at hx hy
      obtain ⟨r₁, s₁, rfl⟩ := hx; obtain ⟨r₂, s₂, rfl⟩ := hy
      exact ⟨r₁ * r₂, r₁ * s₂ + s₁ * r₂, s₁ * s₂, by simp only [sq, map_mul]; ring⟩
    · rintro x y ⟨A₁, B₁, D₁, rfl⟩ ⟨A₂, B₂, D₂, rfl⟩
      exact ⟨A₁ + A₂, B₁ + B₂, D₁ + D₂, by ring⟩
  · rintro ⟨A, B, D, rfl⟩; rw [sq]
    have h1 : C ((p : ℤ) ^ 2) * A ∈ I * I := by
      rw [sq, map_mul]; exact Ideal.mul_mem_right A (I * I) (Ideal.mul_mem_mul hp_mem hp_mem)
    have h2 : C (p : ℤ) * g * B ∈ I * I :=
      Ideal.mul_mem_right B (I * I) (Ideal.mul_mem_mul hp_mem hg_mem)
    have h3 : g ^ 2 * D ∈ I * I := by
      rw [sq]; exact Ideal.mul_mem_right D (I * I) (Ideal.mul_mem_mul hg_mem hg_mem)
    exact add_mem (add_mem h1 h2) h3

/-- If `(g.map (Int.castRingHom (ZMod p))) ^ 2` does not divide `f.map (Int.castRingHom (ZMod p))`
in `(ZMod p)[X]`, then `f ∉ (Ideal.span {C (p : ℤ), g}) ^ 2` in `ℤ[X]`. -/
theorem notMem_span_sq_of_not_sq_dvd_map {p : ℕ} {f g : ℤ[X]}
    (h : ¬ (g.map (Int.castRingHom (ZMod p))) ^ 2 ∣ f.map (Int.castRingHom (ZMod p))) :
    f ∉ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2 := by
  intro hf; apply h
  obtain ⟨A, B, D, rfl⟩ := mem_span_C_pair_sq_iff.mp hf
  let φ := Int.castRingHom (ZMod p)
  have hmap : (C ((p : ℤ) ^ 2) * A + C (p : ℤ) * g * B + g ^ 2 * D).map φ =
      (g.map φ) ^ 2 * D.map φ := by
    simp [φ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmap]; exact dvd_mul_right _ _

private lemma exists_map_zmod_eq {p : ℕ} [Fact p.Prime] (q : (ZMod p)[X]) :
    ∃ B : ℤ[X], B.map (Int.castRingHom (ZMod p)) = q := by
  refine ⟨∑ i ∈ q.support, monomial i ((q.coeff i).val : ℤ), ?_⟩
  conv_rhs => rw [q.as_sum_support]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_monomial]; congr 1
  change (((q.coeff i).val : ℤ) : ZMod p) = q.coeff i; simp

private lemma exists_monic_map_zmod_eq {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]} (hq : q.Monic) :
    ∃ g : ℤ[X], g.Monic ∧ g.map (Int.castRingHom (ZMod p)) = q := by
  let d := q.natDegree
  let r : ℤ[X] := ∑ i ∈ Finset.range d, C ((q.coeff i).val : ℤ) * X ^ i
  refine ⟨X ^ d + r, ?_, ?_⟩
  · rcases eq_or_ne d 0 with hd0 | hd0
    · simp [r, hd0, monic_one]
    · refine monic_X_pow_add ((degree_sum_le _ _).trans_lt ?_)
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi ↦ ?_
      simp only [Finset.mem_range] at hi
      exact (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.mpr hi)
  · simp only [r, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    have hval (i : ℕ) : Int.castRingHom (ZMod p) ((q.coeff i).val : ℤ) = q.coeff i := by
      change (((q.coeff i).val : ℤ) : ZMod p) = q.coeff i; simp
    simp_rw [hval]; conv_rhs => rw [q.as_sum_range_C_mul_X_pow, Finset.sum_range_succ]
    rw [hq.coeff_natDegree, C_1, one_mul, add_comm]

/-- For a prime `p`, a monic polynomial `g : ℤ[X]`, and `Q : ℤ[X]`, `C (p : ℤ) * Q` belongs to
`(Ideal.span {C (p : ℤ), g}) ^ 2` if and only if `g mod p` divides `Q mod p` in `(ZMod p)[X]`. -/
theorem C_mul_mem_span_sq_iff {p : ℕ} [Fact p.Prime] {g : ℤ[X]} (hg : g.Monic) (Q : ℤ[X]) :
    C (p : ℤ) * Q ∈ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2 ↔
      g.map (Int.castRingHom (ZMod p)) ∣ Q.map (Int.castRingHom (ZMod p)) := by
  let φ := Int.castRingHom (ZMod p)
  have hp : p.Prime := Fact.out
  constructor
  · intro hmem
    obtain ⟨A, B, D, hEq⟩ := mem_span_C_pair_sq_iff.mp hmem
    have hmap : (g.map φ) ^ 2 * D.map φ = 0 := by
      simpa [φ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow] using
        (congrArg (Polynomial.map φ) hEq).symm
    obtain ⟨D₀, hD₀⟩ := exists_C_intCast_mul_of_map_eq_zero
      ((mul_eq_zero.mp hmap).resolve_left (pow_ne_zero 2 (hg.map φ).ne_zero))
    have hQ : Q = C (p : ℤ) * A + g * (B + g * D₀) := by
      apply mul_left_cancel₀ (by simp [hp.ne_zero] : (C (p : ℤ) : ℤ[X]) ≠ 0)
      calc C (p : ℤ) * Q = C ((p : ℤ) ^ 2) * A + C (p : ℤ) * g * B + g ^ 2 * D := hEq
        _ = C (p : ℤ) * (C (p : ℤ) * A + g * (B + g * D₀)) := by
          rw [hD₀]; simp only [sq, map_mul]; ring
    have hQ_map : Q.map φ = g.map φ * (B + g * D₀).map φ := by
      simpa [φ, Polynomial.map_add, Polynomial.map_mul] using congrArg (Polynomial.map φ) hQ
    rw [hQ_map]; exact dvd_mul_right _ _
  · rintro ⟨q, hq⟩
    obtain ⟨B, rfl⟩ := exists_map_zmod_eq q
    obtain ⟨A, hA⟩ := exists_C_intCast_mul_of_map_eq_zero (n := p) (P := Q - g * B)
      (by rw [Polynomial.map_sub, Polynomial.map_mul, hq, sub_self])
    exact mem_span_C_pair_sq_iff.mpr ⟨A, B, 0, by
      rw [sub_eq_iff_eq_add.mp hA]; simp only [sq, map_mul]; ring⟩

/-- For a monic polynomial `g : ℤ[X]` with `1 ≤ g.natDegree` and an integer `c`, `C c` belongs to
`(Ideal.span {C (p : ℤ), g}) ^ 2` if and only if `(p : ℤ) ^ 2 ∣ c`. -/
theorem C_mem_span_sq_iff {p : ℕ} {g : ℤ[X]} (hg : g.Monic) (hg_deg : 1 ≤ g.natDegree)
    (c : ℤ) : C c ∈ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2 ↔ (p : ℤ) ^ 2 ∣ c := by
  constructor
  · intro hmem
    obtain ⟨A, B, D, hEq⟩ := mem_span_C_pair_sq_iff.mp hmem
    let R := A %ₘ g
    let Q_div := A /ₘ g
    have hdiv : A = R + g * Q_div := (modByMonic_add_div A g).symm
    let P : ℤ[X] := C c - C ((p : ℤ) ^ 2) * R
    have hP_dvd : g ∣ P := ⟨C ((p : ℤ) ^ 2) * Q_div + C (p : ℤ) * B + g * D, by
      change C c - C ((p : ℤ) ^ 2) * R = g * (C ((p : ℤ) ^ 2) * Q_div + C (p : ℤ) * B + g * D)
      rw [hEq, hdiv]; ring⟩
    have hCR_lt : (C ((p : ℤ) ^ 2) * R).degree < g.degree := calc
      (C ((p : ℤ) ^ 2) * R).degree ≤ 0 + R.degree :=
        (degree_mul_le _ _).trans (add_le_add degree_C_le le_rfl)
      _ = R.degree := zero_add _
      _ < g.degree := degree_modByMonic_lt A hg
    have hP_lt : P.degree < g.degree := (degree_sub_le _ _).trans_lt
      (max_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hg_deg)) hCR_lt)
    have hP_zero : P = 0 := by
      by_contra hP_ne; exact not_le_of_gt hP_lt (degree_le_of_dvd hP_dvd hP_ne)
    have hcoeff := congrArg (fun q ↦ q.coeff 0) (sub_eq_zero.mp hP_zero)
    simp only [coeff_C_zero, coeff_C_mul] at hcoeff
    exact ⟨R.coeff 0, hcoeff⟩
  · rintro ⟨k, rfl⟩; exact mem_span_C_pair_sq_iff.mpr ⟨C k, 0, 0, by simp [map_mul]⟩

/-- Master Frobenius-power `<p, g>^2` criterion: if `2 ≤ e`, `h : ℤ[X]` is monic, and
`F = h ^ e + C (p : ℤ) * h * N₂ + C ((p : ℤ) ^ 2) * N₃ + C (p : ℤ) * Q`, then `F` avoids
`(Ideal.span {C (p : ℤ), g}) ^ 2` for every monic lift `g : ℤ[X]` of an irreducible divisor of
`F mod p` if and only if `h mod p` and `Q mod p` are coprime in `(ZMod p)[X]`. -/
theorem forall_monic_notMem_span_sq_of_pow_expansion {p : ℕ} [Fact p.Prime]
    {F h N₂ N₃ Q : ℤ[X]} {e : ℕ} (he : 2 ≤ e) (hh : h.Monic)
    (hF : F = h ^ e + C (p : ℤ) * h * N₂ + C ((p : ℤ) ^ 2) * N₃ + C (p : ℤ) * Q) :
    (∀ g : ℤ[X], g.Monic → Irreducible (g.map (Int.castRingHom (ZMod p))) →
        g.map (Int.castRingHom (ZMod p)) ∣ F.map (Int.castRingHom (ZMod p)) →
        F ∉ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2) ↔
      IsCoprime (h.map (Int.castRingHom (ZMod p))) (Q.map (Int.castRingHom (ZMod p))) := by
  let φ := Int.castRingHom (ZMod p)
  have hF_map : F.map φ = (h.map φ) ^ e := by
    rw [hF]; simp [φ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hprefix_mem (g : ℤ[X]) (hdvd : g.map φ ∣ h.map φ) :
      h ^ e + C (p : ℤ) * h * N₂ + C ((p : ℤ) ^ 2) * N₃ ∈
        (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2 := by
    obtain ⟨q, hq⟩ := hdvd
    set I : Ideal ℤ[X] := Ideal.span ({C (p : ℤ), g} : Set ℤ[X])
    have hp_mem : C (p : ℤ) ∈ I := Ideal.subset_span (by simp)
    have hg_mem : g ∈ I := Ideal.subset_span (by simp)
    obtain ⟨B, rfl⟩ := exists_map_zmod_eq q
    obtain ⟨A, hA⟩ := exists_C_intCast_mul_of_map_eq_zero (n := p) (P := h - g * B)
      (by rw [Polynomial.map_sub, Polynomial.map_mul, hq, sub_self])
    have hh_mem : h ∈ I := sub_eq_iff_eq_add.mp hA ▸
      add_mem (Ideal.mul_mem_right _ _ hp_mem) (Ideal.mul_mem_right _ _ hg_mem)
    rw [sq]
    have h1 : h ^ e ∈ I * I := by
      have he_eq : h ^ e = (h * h) * h ^ (e - 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel he, pow_add, mul_comm, sq]
      rw [he_eq]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hh_mem hh_mem)
    have h2 : C (p : ℤ) * h * N₂ ∈ I * I :=
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hp_mem hh_mem)
    have h3 : C ((p : ℤ) ^ 2) * N₃ ∈ I * I := by
      rw [sq, map_mul]; exact Ideal.mul_mem_right N₃ (I * I) (Ideal.mul_mem_mul hp_mem hp_mem)
    exact add_mem (add_mem h1 h2) h3
  constructor
  · intro hall; by_contra hncop
    let d := EuclideanDomain.gcd (h.map φ) (Q.map φ)
    have hd_dvd_h : d ∣ h.map φ := EuclideanDomain.gcd_dvd_left _ _
    have hd_dvd_Q : d ∣ Q.map φ := EuclideanDomain.gcd_dvd_right _ _
    have hd_ne : d ≠ 0 := fun hd0 ↦ (hh.map φ).ne_zero (zero_dvd_iff.mp (hd0 ▸ hd_dvd_h))
    have hd_nunit : ¬ IsUnit d := by
      rintro ⟨u, hu_eq⟩
      refine hncop ⟨↑u⁻¹ * EuclideanDomain.gcdA (h.map φ) (Q.map φ),
        ↑u⁻¹ * EuclideanDomain.gcdB (h.map φ) (Q.map φ), ?_⟩
      calc ↑u⁻¹ * EuclideanDomain.gcdA (h.map φ) (Q.map φ) * h.map φ +
            ↑u⁻¹ * EuclideanDomain.gcdB (h.map φ) (Q.map φ) * Q.map φ
          = ↑u⁻¹ * ((h.map φ) * EuclideanDomain.gcdA (h.map φ) (Q.map φ) +
              (Q.map φ) * EuclideanDomain.gcdB (h.map φ) (Q.map φ)) := by ring
        _ = ↑u⁻¹ * d := by rw [← EuclideanDomain.gcd_eq_gcd_ab (h.map φ) (Q.map φ)]
        _ = ↑u⁻¹ * ↑u := by rw [← hu_eq]
        _ = 1 := Units.inv_mul u
    obtain ⟨q₀, hq₀_irr, hq₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hd_nunit hd_ne
    have hlead_ne : q₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq₀_irr.ne_zero
    let q₁ : (ZMod p)[X] := C q₀.leadingCoeff⁻¹ * q₀
    have hq₁_monic : q₁.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlead_ne]
    have hassoc : Associated q₀ q₁ :=
      ⟨Units.map C.toMonoidHom (Units.mk0 q₀.leadingCoeff⁻¹ (inv_ne_zero hlead_ne)),
        by simp [q₁, mul_comm]⟩
    have hq₁_dvd_d : q₁ ∣ d := hassoc.symm.dvd.trans hq₀_dvd
    obtain ⟨g, hg_monic, hg_map⟩ := exists_monic_map_zmod_eq hq₁_monic
    have hg_irr : Irreducible (g.map φ) := hg_map ▸ hassoc.irreducible hq₀_irr
    have hg_dvd_h : g.map φ ∣ h.map φ := hg_map ▸ hq₁_dvd_d.trans hd_dvd_h
    have hg_dvd_Q : g.map φ ∣ Q.map φ := hg_map ▸ hq₁_dvd_d.trans hd_dvd_Q
    exact hall g hg_monic hg_irr (hF_map ▸ dvd_pow hg_dvd_h (by omega))
      (hF ▸ add_mem (hprefix_mem g hg_dvd_h) ((C_mul_mem_span_sq_iff hg_monic Q).mpr hg_dvd_Q))
  · intro hcop g hg_monic hg_irr hg_dvd_F hF_mem
    rw [hF_map] at hg_dvd_F
    have hg_dvd_h : g.map φ ∣ h.map φ := hg_irr.prime.dvd_of_dvd_pow hg_dvd_F
    have hCQ_mem : C (p : ℤ) * Q ∈ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2 := by
      have hsub := sub_mem hF_mem (hprefix_mem g hg_dvd_h)
      rwa [hF, add_sub_cancel_left] at hsub
    exact hg_irr.not_isUnit
      (hcop.isUnit_of_dvd' hg_dvd_h ((C_mul_mem_span_sq_iff hg_monic Q).mp hCQ_mem))

/-- Constant-remainder specialization of `forall_monic_notMem_span_sq_of_pow_expansion`: when
`2 ≤ e`, `h` is monic of positive degree, `(p : ℤ) ∣ c`, and
`F = h ^ e + C (p : ℤ) * h * N₂ + C ((p : ℤ) ^ 2) * N₃ + C c`, `F` avoids `<p, g>^2` for all
monic lifts `g` of irreducible divisors of `F mod p` if and only if `¬ (p : ℤ) ^ 2 ∣ c`. -/
theorem forall_monic_notMem_span_sq_of_pow_expansion_const {p : ℕ} [Fact p.Prime]
    {F h N₂ N₃ : ℤ[X]} {c : ℤ} {e : ℕ} (he : 2 ≤ e) (hh : h.Monic)
    (hh_deg : 1 ≤ h.natDegree) (hc : (p : ℤ) ∣ c)
    (hF : F = h ^ e + C (p : ℤ) * h * N₂ + C ((p : ℤ) ^ 2) * N₃ + C c) :
    (∀ g : ℤ[X], g.Monic → Irreducible (g.map (Int.castRingHom (ZMod p))) →
        g.map (Int.castRingHom (ZMod p)) ∣ F.map (Int.castRingHom (ZMod p)) →
        F ∉ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2) ↔
      ¬ (p : ℤ) ^ 2 ∣ c := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, rfl⟩ := hc
  have hF' : F = h ^ e + C (p : ℤ) * h * N₂ + C ((p : ℤ) ^ 2) * N₃ + C (p : ℤ) * C k := by
    rwa [← map_mul]
  rw [forall_monic_notMem_span_sq_of_pow_expansion he hh hF']
  let φ := Int.castRingHom (ZMod p)
  have hCk_map : (C k : ℤ[X]).map φ = C (k : ZMod p) := by simp [φ]
  have hsq_iff : (p : ℤ) ^ 2 ∣ (p : ℤ) * k ↔ (k : ZMod p) = 0 := by
    rw [sq, mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero),
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [hCk_map, hsq_iff]
  constructor
  · intro hcop hk0
    rw [hk0, map_zero, isCoprime_zero_right] at hcop
    have hdeg0 : (h.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
    rw [hh.natDegree_map] at hdeg0; omega
  · exact fun hk0 ↦ ⟨0, C (k : ZMod p)⁻¹, by rw [zero_mul, zero_add, ← map_mul,
      inv_mul_cancel₀ hk0, map_one]⟩

/-! ### Section 4: Radical Divisibility -/

/-- For nonzero integers `x` and `y`, `UniqueFactorizationMonoid.radical x` divides
`UniqueFactorizationMonoid.radical y` if and only if every prime `p` dividing `x` also divides
`y`. -/
theorem radical_dvd_iff_forall_prime_dvd {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    UniqueFactorizationMonoid.radical x ∣ UniqueFactorizationMonoid.radical y ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ y := by
  rw [← Int.radical_natAbs_eq_radical, ← Int.radical_natAbs_eq_radical, Int.natCast_dvd_natCast,
    Nat.radical_dvd_iff UniqueFactorizationMonoid.radical_ne_zero, Nat.primeFactors_radical,
    Finset.subset_iff]
  have hx_abs : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hy_abs : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  constructor
  · intro hsub p hp hpx
    have hmem : p ∈ x.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Int.ofNat_dvd_left.mp hpx, hx_abs⟩
    exact Int.ofNat_dvd_left.mpr (Nat.mem_primeFactors.mp (hsub hmem)).2.1
  · intro hall p hmem
    obtain ⟨hp, hpx, _⟩ := Nat.mem_primeFactors.mp hmem
    exact Nat.mem_primeFactors.mpr
      ⟨hp, Int.ofNat_dvd_left.mp (hall p hp (Int.ofNat_dvd_left.mpr hpx)), hy_abs⟩

end Papers.arxiv_2402_10131
