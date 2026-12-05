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

public import Papers.arxiv_2402_10131.Preliminaries
public import Papers.arxiv_2402_10131.Congruences

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Polynomial.MapZMod

/-!
# Prime Divisors of the Index for Binomial Compositions

This module formalizes the main theorem of *A Study of monogenity of Binomial
Composition* by Anuj Jakhar, Ravi Kalwaniya, and Prabhakar Yadav (`arXiv:2402.10131v1`), under
standard Lean axioms, together with the polynomial-level monogenicity characterization and a
compiling counterexample and repair for Case (iv).

## Main declarations

- `Papers.arxiv_2402_10131.caseIiRemainder`, `Papers.arxiv_2402_10131.caseIiRemainder_def`:
  the modulo-`p^2` remainder polynomial in Case (ii) when `p ∤ a` and `p ∣ b`.
- `Papers.arxiv_2402_10131.not_dvd_index_binomial_comp_iff`: characterization of all prime
  factors `p` of the discriminant of `F(x) = (x^m - b)^n - a` (`m ≥ 1`, `n ≥ 2`) that do not
  divide `[𝓞 K : ℤ[θ]]`.
- `Papers.arxiv_2402_10131.isMonogenicPoly_binomial_comp_iff`: necessary and sufficient
  conditions for an irreducible binomial composition `(x^m - b)^n - a` (`m ≥ 1`, `n ≥ 2`) to be
  monogenic.
- `Papers.arxiv_2402_10131.irreducible_caseIv_counterexample`,
  `Papers.arxiv_2402_10131.three_dvd_discr_caseIv_counterexample`,
  `Papers.arxiv_2402_10131.paper_caseIv_condition_fails_counterexample`,
  `Papers.arxiv_2402_10131.three_not_dvd_index_caseIv_counterexample`: verification on the
  degree-12 number field defined by `(x^3 - 2)^4 - 13` at `p = 3` that the un-multiplied
  Case (iv) condition fails while `3` does not divide `[𝓞 K : ℤ[θ]]`.

## Source correspondence

- `main.tex`:
  - Section 1: Theorem `\label{1.1}` (lines 347–356).
  - Section 3: Proof of Theorem `\label{1.1}`, Cases (i)–(v) (lines 470–569).

## Formalization Notes

- In `arXiv:2402.10131v1`, Section 1 (line 353) and Section 3 Case (iv) (lines 519–527) omit the
  factor `(x^s - b)^((n - 1) * p^j)` multiplying `n * (b^(p^j) - b)` when distributing
  `n * (x^s - b)^((n - 1) * p^j)`. For `F(x) = (x^3 - 2)^4 - 13` (`m = 3`, `n = 4`, `a = 13`,
  `b = 2`) at `p = 3`, `F(x)` is irreducible over `ℚ`, `3 ∣ D_F`, `3 ∤ a * b * n`, and `3 ∣ m`;
  the un-multiplied remainder vanishes at `x = 1` modulo `3` (failing coprimality with
  `(x - 2)^4 - 13`), whereas the true remainder is coprime to `(x - 2)^4 - 13` modulo `3` and
  `3 ∤ [𝓞 K : ℤ[θ]]`. `not_dvd_index_binomial_comp_iff` formalizes the repaired criterion using
  `caseIvRemainder`.
-/

public section

open Polynomial NumberField Module
open scoped NumberField IntermediateField

namespace Papers.arxiv_2402_10131

/-! ### Prime-Power Decomposition Helper -/

section PrimePowerSplit

/-- Every nonzero natural number `N` factors as `p ^ k * s` with `¬ p ∣ s` for any prime `p`. -/
theorem exists_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : N ≠ 0) :
    ∃ k s : ℕ, N = p ^ k * s ∧ ¬ p ∣ s := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hdiv : p ∣ N
    · obtain ⟨M, rfl⟩ := hdiv
      have hM : M ≠ 0 := right_ne_zero_of_mul hN
      have hlt : M < p * M := by nlinarith [hp.two_le, Nat.pos_of_ne_zero hM]
      obtain ⟨k, s, hMs, hps⟩ := ih M hlt hM
      refine ⟨k + 1, s, ?_, hps⟩
      rw [pow_succ', mul_assoc, ← hMs]
    · exact ⟨0, N, by simp, hdiv⟩

end PrimePowerSplit

/-! ### Case-by-Case Reductions for Theorem 1.1 -/

section Cases

private lemma exists_add_C_mul_pow_two_sub {A B : ℤ[X]} {c : ℤ} {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : ℤ[X],
      (A + C c * B) ^ n = A ^ n + C ((n : ℤ) * c) * A ^ (n - 1) * B + C (c ^ 2) * R := by
  refine ⟨∑ k ∈ Finset.Icc 2 n, C (c ^ (k - 2) * (n.choose k : ℤ)) * B ^ k * A ^ (n - k), ?_⟩
  have hsplit : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : 0 ∉ insert 1 (Finset.Icc 2 n) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [add_comm A, add_pow, hsplit, Finset.sum_insert h0, Finset.sum_insert (by simp), add_assoc]
  simp only [pow_zero, pow_one, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, mul_one, one_mul]
  have hrest :
      (∑ k ∈ Finset.Icc 2 n, (C c * B) ^ k * A ^ (n - k) * (n.choose k : ℤ[X])) =
        C (c ^ 2) * ∑ k ∈ Finset.Icc 2 n,
          C (c ^ (k - 2) * (n.choose k : ℤ)) * B ^ k * A ^ (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hck : c ^ k = c ^ 2 * c ^ (k - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk.1, pow_add, mul_comm]
    rw [mul_pow, ← C_pow, hck, ← C_eq_natCast]
    simp only [map_mul]
    ring
  rw [hrest, ← C_eq_natCast]
  simp only [map_mul]
  ring

private lemma prime_dvd_pow_prime_pow_sub_self' {p : ℕ} (hp : p.Prime) (x : ℤ) (k : ℕ) :
    (p : ℤ) ∣ x ^ (p ^ k) - x := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card_pow, sub_self]

/-- **Case (i) of Theorem 1.1**: when `p ∣ a`, `F(x) = (x^m - b)^n - a` (`m ≥ 1`, `n ≥ 2`) avoids
`<p, g>^2` for all monic lifts `g` of irreducible factors of `F mod p` iff `p^2 ∤ a`. -/
theorem notMem_span_sq_case_i {p : ℕ} (hp : p.Prime) {a b : ℤ} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hpa : (p : ℤ) ∣ a) :
    (∀ g : ℤ[X], g.Monic → Irreducible (g.map (Int.castRingHom (ZMod p))) →
        g.map (Int.castRingHom (ZMod p)) ∣
          (((X ^ m - C b) ^ n - C a : ℤ[X]).map (Int.castRingHom (ZMod p))) →
        ((X ^ m - C b) ^ n - C a : ℤ[X]) ∉ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2) ↔
      ¬ (p : ℤ) ^ 2 ∣ a := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpa_neg : (p : ℤ) ∣ -a := dvd_neg.mpr hpa
  have hsq_neg : ¬ (p : ℤ) ^ 2 ∣ -a ↔ ¬ (p : ℤ) ^ 2 ∣ a := by rw [dvd_neg]
  rw [← hsq_neg]
  by_cases hpb : (p : ℤ) ∣ b
  · obtain ⟨b₀, rfl⟩ := hpb
    have hsplit : (X ^ m - C ((p : ℤ) * b₀) : ℤ[X]) = X ^ m + C (p : ℤ) * (-C b₀) := by
      rw [map_mul]
      ring
    obtain ⟨R, hR⟩ := exists_add_C_mul_pow_two_sub (A := (X : ℤ[X]) ^ m) (B := -C b₀)
      (c := (p : ℤ)) hn
    have hm1 : 1 ≤ m * (n - 1) := Nat.mul_pos hm (by omega)
    have hpow_split : (X ^ m : ℤ[X]) ^ (n - 1) = X ^ m * X ^ (m * (n - 1) - m) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_right m (by omega))]
    have hF_exp : ((X ^ m - C ((p : ℤ) * b₀)) ^ n - C a : ℤ[X]) =
        (X ^ m) ^ n + C (p : ℤ) * X ^ m * (C ((n : ℤ) * (-b₀)) * X ^ (m * (n - 1) - m)) +
          C ((p : ℤ) ^ 2) * R + C (-a) := by
      rw [hsplit, hR, hpow_split]
      simp only [map_mul, map_neg]
      ring
    exact forall_monic_notMem_span_sq_of_pow_expansion_const hn (monic_X_pow m)
      (by simpa using hm) hpa_neg hF_exp
  · obtain ⟨j, s, rfl, hps⟩ := exists_prime_pow_mul_not_dvd hp (by omega : m ≠ 0)
    have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 => hps (hs0 ▸ dvd_zero p)
    let h : ℤ[X] := X ^ s - C b
    have hh_monic : h.Monic := monic_X_pow_sub_C b (by omega)
    have hh_deg : 1 ≤ h.natDegree := by
      rw [natDegree_X_pow_sub_C]
      exact hs_pos
    obtain ⟨T, hT⟩ := exists_X_pow_prime_pow_sub_C_eq hp b j s
    obtain ⟨qb, hqb⟩ := prime_dvd_pow_prime_pow_sub_self' hp b j
    have hXm_eq : X ^ (p ^ j * s) - C b = h ^ (p ^ j) + C (p : ℤ) * (h * T + C qb) := by
      rw [hT, hqb]
      simp only [h, map_mul]
      ring
    obtain ⟨R, hR⟩ := exists_add_C_mul_pow_two_sub (A := h ^ (p ^ j)) (B := h * T + C qb)
      (c := (p : ℤ)) hn
    have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have hexp_pos : 1 ≤ p ^ j * (n - 1) := Nat.mul_pos hpj_pos (by omega)
    have hpow_split : (h ^ (p ^ j)) ^ (n - 1) = h * h ^ (p ^ j * (n - 1) - 1) := by
      rw [← pow_mul]
      conv_lhs => rw [← Nat.sub_add_cancel hexp_pos, pow_succ']
    have hF_exp : ((X ^ (p ^ j * s) - C b) ^ n - C a : ℤ[X]) =
        h ^ (n * p ^ j) +
          C (p : ℤ) * h * (C (n : ℤ) * h ^ (p ^ j * (n - 1) - 1) * (h * T + C qb)) +
          C ((p : ℤ) ^ 2) * R + C (-a) := by
      rw [hXm_eq, hR, ← pow_mul, mul_comm (p ^ j) n, hpow_split, map_neg]
      simp only [map_mul]
      ring
    exact forall_monic_notMem_span_sq_of_pow_expansion_const (by nlinarith) hh_monic hh_deg
      hpa_neg hF_exp

/-- The explicit modulo-`p^2` remainder polynomial in Case (ii) of Theorem 1.1 when `p ∤ a` and
`p ∣ b`: `a ^ (p ^ (j + k)) - a - n * b * (X ^ m - C b) ^ (n - 1)`. -/
@[expose] noncomputable def caseIiRemainder (p j k s s' : ℕ) (a b : ℤ) : ℤ[X] :=
  C (a ^ (p ^ (j + k)) - a) -
    C (((p ^ k * s' : ℕ) : ℤ) * b) * (X ^ (p ^ j * s) - C b) ^ (p ^ k * s' - 1)

theorem caseIiRemainder_def (p j k s s' : ℕ) (a b : ℤ) :
    caseIiRemainder p j k s s' a b = C (a ^ (p ^ (j + k)) - a) -
      C (((p ^ k * s' : ℕ) : ℤ) * b) * (X ^ (p ^ j * s) - C b) ^ (p ^ k * s' - 1) := rfl

/-- **Case (ii) of Theorem 1.1**: when `p ∤ a`, `p ∣ b`, `m = p^j * s`, `n = p^k * s'` (`n ≥ 2`),
`p ∤ s * s'`, and `1 ≤ j + k`, `F` avoids `<p, g>^2` for all monic lifts `g` of irreducible
factors of `F mod p` iff `Q` (with `p * Q = caseIiRemainder`) and `x^(s*s') - a` are coprime
modulo `p`. -/
theorem notMem_span_sq_case_ii {p : ℕ} (hp : p.Prime) {a b : ℤ} {j k s s' : ℕ}
    (hpb : (p : ℤ) ∣ b) (hs : 1 ≤ s) (hn : 2 ≤ p ^ k * s') (hjk : 1 ≤ j + k) :
    (∀ g : ℤ[X], g.Monic → Irreducible (g.map (Int.castRingHom (ZMod p))) →
        g.map (Int.castRingHom (ZMod p)) ∣
          (((X ^ (p ^ j * s) - C b) ^ (p ^ k * s') - C a : ℤ[X]).map (Int.castRingHom (ZMod p))) →
        ((X ^ (p ^ j * s) - C b) ^ (p ^ k * s') - C a : ℤ[X]) ∉
          (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2) ↔
      ∃ Q : ℤ[X], C (p : ℤ) * Q = caseIiRemainder p j k s s' a b ∧
        IsCoprime ((X ^ (s * s') - C a).map (Int.castRingHom (ZMod p)))
          (Q.map (Int.castRingHom (ZMod p))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q₀, hQ₀⟩ := exists_C_mul_eq_caseIiRemainder hp hpb a j k s s'
  obtain ⟨M₁, M₂, hF_exp⟩ := exists_case_ii_expansion hp hpb a j k s s' hn
  have hF_exp' : ((X ^ (p ^ j * s) - C b) ^ (p ^ k * s') - C a : ℤ[X]) =
      (X ^ (s * s') - C a) ^ (p ^ (j + k)) + C (p : ℤ) * (X ^ (s * s') - C a) * M₁ +
        C ((p : ℤ) ^ 2) * M₂ + C (p : ℤ) * Q₀ := by
    rw [hF_exp]
    exact congrArg (_ + ·) hQ₀.symm
  have he_two : 2 ≤ p ^ (j + k) :=
    (by simpa using hp.two_le : 2 ≤ p ^ 1).trans (Nat.pow_le_pow_right hp.pos hjk)
  have hh_monic : (X ^ (s * s') - C a : ℤ[X]).Monic := by
    apply monic_X_pow_sub_C
    intro h0
    rcases mul_eq_zero.mp h0 with hs0 | hs'0
    · omega
    · rw [hs'0, mul_zero] at hn
      omega
  rw [forall_monic_notMem_span_sq_of_pow_expansion he_two hh_monic hF_exp']
  constructor
  · intro hcop
    exact ⟨Q₀, hQ₀, hcop⟩
  · rintro ⟨Q, hQ, hcop⟩
    have hQ_eq : Q = Q₀ :=
      mul_left_cancel₀ (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) (hQ.trans hQ₀.symm)
    rwa [hQ_eq] at hcop

/-- **Case (iii) of Theorem 1.1**: when `p ∤ a * b`, `p ∣ n` with `n = p^k * s'` (`k ≥ 1`,
`p ∤ s'`), and `m = p^j * s` (`p ∤ s`), `F` avoids `<p, g>^2` for all monic lifts `g` of
irreducible factors of `F mod p` iff `p^2 ∤ (a ^ (p ^ k) - a)`. -/
theorem notMem_span_sq_case_iii {p : ℕ} (hp : p.Prime) (a b : ℤ) {j k s s' : ℕ}
    (hk : 1 ≤ k) (hps : ¬ p ∣ s) (hps' : ¬ p ∣ s') :
    (∀ g : ℤ[X], g.Monic → Irreducible (g.map (Int.castRingHom (ZMod p))) →
        g.map (Int.castRingHom (ZMod p)) ∣
          (((X ^ (p ^ j * s) - C b) ^ (p ^ k * s') - C a : ℤ[X]).map (Int.castRingHom (ZMod p))) →
        ((X ^ (p ^ j * s) - C b) ^ (p ^ k * s') - C a : ℤ[X]) ∉
          (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2) ↔
      ¬ (p : ℤ) ^ 2 ∣ (a ^ (p ^ k) - a) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 => hps (hs0 ▸ dvd_zero p)
  have hs'_pos : 1 ≤ s' := Nat.pos_of_ne_zero fun hs0 => hps' (hs0 ▸ dvd_zero p)
  let h : ℤ[X] := (X ^ s - C b) ^ s' - C a
  have hh_monic : h.Monic := by
    have hg : (X ^ s - C b : ℤ[X]).Monic := monic_X_pow_sub_C b (by omega)
    have hgs : ((X ^ s - C b : ℤ[X]) ^ s').Monic := hg.pow s'
    have hlt : (C a : ℤ[X]).degree < ((X ^ s - C b : ℤ[X]) ^ s').degree := by
      rw [degree_eq_natDegree hgs.ne_zero, hg.natDegree_pow s', natDegree_X_pow_sub_C]
      exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (Nat.mul_pos hs'_pos hs_pos))
    exact hgs.sub_of_left hlt
  have hh_deg : 1 ≤ h.natDegree := by
    have hg : (X ^ s - C b : ℤ[X]).Monic := monic_X_pow_sub_C b (by omega)
    have hgs : ((X ^ s - C b : ℤ[X]) ^ s').Monic := hg.pow s'
    have hlt : (C a : ℤ[X]).degree < ((X ^ s - C b : ℤ[X]) ^ s').degree := by
      rw [degree_eq_natDegree hgs.ne_zero, hg.natDegree_pow s', natDegree_X_pow_sub_C]
      exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (Nat.mul_pos hs'_pos hs_pos))
    have hdeg_eq : h.natDegree = s' * s := by
      change ((X ^ s - C b) ^ s' - C a : ℤ[X]).natDegree = s' * s
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by simpa using hlt),
        hg.natDegree_pow s', natDegree_X_pow_sub_C]
    rw [hdeg_eq]
    exact Nat.mul_pos hs'_pos hs_pos
  obtain ⟨M₁, hM₁⟩ := exists_comp_X_pow_prime_pow_eq_add_C_mul hp h j
  have hcomp_eq : h.comp (X ^ (p ^ j)) = (X ^ (p ^ j * s) - C b) ^ s' - C a := by
    simp [h, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm]
  obtain ⟨M₃, hM₃⟩ := exists_pow_prime_pow_add_C_mul_eq hp (h ^ (p ^ j) + C a) M₁ hk
  obtain ⟨M₂, hM₂⟩ := exists_add_C_pow_prime_pow_sub_C_eq hp (h ^ (p ^ j)) a k
  have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
  have hh_pow_split : h ^ (p ^ j) = h * h ^ (p ^ j - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpj_pos, pow_succ']
  have hF_exp : ((X ^ (p ^ j * s) - C b) ^ (p ^ k * s') - C a : ℤ[X]) =
      h ^ (p ^ (j + k)) + C (p : ℤ) * h * (h ^ (p ^ j - 1) * M₂) +
        C ((p : ℤ) ^ 2) * M₃ + C (a ^ (p ^ k) - a) := by
    have hF_rew : ((X ^ (p ^ j * s) - C b) ^ (p ^ k * s') - C a : ℤ[X]) =
        ((X ^ (p ^ j * s) - C b) ^ s' - C a + C a) ^ (p ^ k) - C a := by
      rw [sub_add_cancel, ← pow_mul, mul_comm (p ^ k) s']
    rw [hF_rew, ← hcomp_eq, hM₁, add_assoc (h ^ (p ^ j)), add_comm (C (p : ℤ) * M₁) (C a),
      ← add_assoc (h ^ (p ^ j)), hM₃, add_sub_right_comm, hM₂, ← pow_mul, ← pow_add, hh_pow_split]
    ring
  have he_two : 2 ≤ p ^ (j + k) :=
    (by simpa using hp.two_le : 2 ≤ p ^ 1).trans (Nat.pow_le_pow_right hp.pos (by omega))
  exact forall_monic_notMem_span_sq_of_pow_expansion_const he_two hh_monic hh_deg
    (prime_dvd_pow_prime_pow_sub_self' hp a k) hF_exp

/-- **Case (iv) of Theorem 1.1** (repaired with `caseIvRemainder`): when `p ∤ a * b * n` and
`p ∣ m` with `m = p^j * s` (`j ≥ 1`, `p ∤ s`), `F` avoids `<p, g>^2` for all monic lifts `g` of
irreducible factors of `F mod p` iff `Q` (with `p * Q = caseIvRemainder`) and `(x^s - b)^n - a`
are coprime modulo `p`. -/
theorem notMem_span_sq_case_iv {p : ℕ} (hp : p.Prime) (a b : ℤ) {n j s : ℕ}
    (hn : 2 ≤ n) (hj : 1 ≤ j) (hps : ¬ p ∣ s) :
    (∀ g : ℤ[X], g.Monic → Irreducible (g.map (Int.castRingHom (ZMod p))) →
        g.map (Int.castRingHom (ZMod p)) ∣
          (((X ^ (p ^ j * s) - C b) ^ n - C a : ℤ[X]).map (Int.castRingHom (ZMod p))) →
        ((X ^ (p ^ j * s) - C b) ^ n - C a : ℤ[X]) ∉
          (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2) ↔
      ∃ Q : ℤ[X], C (p : ℤ) * Q = caseIvRemainder p n j s a b ∧
        IsCoprime (((X ^ s - C b) ^ n - C a).map (Int.castRingHom (ZMod p)))
          (Q.map (Int.castRingHom (ZMod p))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 => hps (hs0 ▸ dvd_zero p)
  obtain ⟨Q₀, hQ₀⟩ := exists_C_mul_eq_caseIvRemainder hp n hj s a b
  obtain ⟨N₂, N₃, hF_exp⟩ := exists_case_iv_expansion hp hn hj s a b
  have hF_exp' : ((X ^ (p ^ j * s) - C b) ^ n - C a : ℤ[X]) =
      ((X ^ s - C b) ^ n - C a) ^ (p ^ j) + C (p : ℤ) * ((X ^ s - C b) ^ n - C a) * N₂ +
        C ((p : ℤ) ^ 2) * N₃ + C (p : ℤ) * Q₀ := by
    rw [hF_exp, ← hQ₀]
  have he_two : 2 ≤ p ^ j :=
    (by simpa using hp.two_le : 2 ≤ p ^ 1).trans (Nat.pow_le_pow_right hp.pos hj)
  have hh_monic : ((X ^ s - C b) ^ n - C a : ℤ[X]).Monic := by
    have hg : (X ^ s - C b : ℤ[X]).Monic := monic_X_pow_sub_C b (by omega)
    have hgn : ((X ^ s - C b : ℤ[X]) ^ n).Monic := hg.pow n
    have hlt : (C a : ℤ[X]).degree < ((X ^ s - C b : ℤ[X]) ^ n).degree := by
      rw [degree_eq_natDegree hgn.ne_zero, hg.natDegree_pow n, natDegree_X_pow_sub_C]
      exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (Nat.mul_pos (by omega) hs_pos))
    exact hgn.sub_of_left hlt
  rw [forall_monic_notMem_span_sq_of_pow_expansion he_two hh_monic hF_exp']
  constructor
  · intro hcop
    exact ⟨Q₀, hQ₀, hcop⟩
  · rintro ⟨Q, hQ, hcop⟩
    have hQ_eq : Q = Q₀ :=
      mul_left_cancel₀ (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) (hQ.trans hQ₀.symm)
    rwa [hQ_eq] at hcop

private lemma exists_X_pow_mul_eq_binomial_pow_sub {R : Type*} [CommRing R] (b : R) (m n : ℕ) :
    ∃ G : R[X], (X ^ m - C b) ^ n = C ((-b) ^ n) + X ^ m * G := by
  refine ⟨∑ k ∈ Finset.Icc 1 n, C ((n.choose k : R) * (-b) ^ (n - k)) * X ^ (m * (k - 1)), ?_⟩
  rw [sub_eq_add_neg, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
    ← C_pow, ← C_neg]
  rw [add_comm]
  congr 1
  have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact ⟨k', by omega, rfl⟩
    · rintro ⟨k', hk', rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmk : m * (k + 1) = m + m * k := by ring
  rw [← pow_mul, hmk, pow_add, ← C_eq_natCast, Nat.add_sub_cancel]
  simp only [map_mul]
  ring

/-- **Case (v) of Theorem 1.1**: when `p ∣ D_F` and `p ∤ a * b * m * n`, `F` avoids `<p, g>^2`
for all monic lifts `g` of irreducible factors of `F mod p` iff `p^2 ∤ ((-b)^n - a)`. -/
theorem notMem_span_sq_case_v {p : ℕ} (hp : p.Prime) {a b : ℤ} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hp_abmn : ¬ (p : ℤ) ∣ a * b * (m : ℤ) * (n : ℤ))
    (hp_discr : (p : ℤ) ∣ (((X ^ m - C b) ^ n - C a : ℤ[X]).discr)) :
    (∀ g : ℤ[X], g.Monic → Irreducible (g.map (Int.castRingHom (ZMod p))) →
        g.map (Int.castRingHom (ZMod p)) ∣
          (((X ^ m - C b) ^ n - C a : ℤ[X]).map (Int.castRingHom (ZMod p))) →
        ((X ^ m - C b) ^ n - C a : ℤ[X]) ∉ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2) ↔
      ¬ (p : ℤ) ^ 2 ∣ ((-b) ^ n - a) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_a : ¬ (p : ℤ) ∣ a := fun h => hp_abmn (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) (m : ℤ)) (n : ℤ))
  have hp_b : ¬ (p : ℤ) ∣ b := fun h => hp_abmn (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) (m : ℤ)) (n : ℤ))
  have hp_m : ¬ (p : ℤ) ∣ (m : ℤ) := fun h => hp_abmn (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right h (a * b)) (n : ℤ))
  have hp_n : ¬ (p : ℤ) ∣ (n : ℤ) := fun h => hp_abmn (dvd_mul_of_dvd_right h (a * b * (m : ℤ)))
  rw [discr_binomial_comp a b hm (by omega : 1 ≤ n)] at hp_discr
  have hp_ndvd_pref : ¬ (p : ℤ) ∣
      (-1 : ℤ) ^ (m * n * (m * n - 1) / 2 + m * (n - 1)) * ((m : ℤ) * (n : ℤ)) ^ (m * n) *
        a ^ (m * (n - 1)) := by
    intro hdvd
    rcases hp_int.dvd_or_dvd hdvd with h1 | h2
    · rcases hp_int.dvd_or_dvd h1 with hsign | hmn
      · exact hp_int.not_isUnit (isUnit_of_dvd_unit hsign (isUnit_neg_one.pow _))
      · rcases hp_int.dvd_or_dvd (hp_int.dvd_of_dvd_pow hmn) with hm' | hn'
        · exact hp_m hm'
        · exact hp_n hn'
    · exact hp_a (hp_int.dvd_of_dvd_pow h2)
  have hp_pow : (p : ℤ) ∣ ((-b) ^ n - a) ^ (m - 1) :=
    (hp_int.dvd_or_dvd hp_discr).resolve_left hp_ndvd_pref
  have hm_two : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m - 1 = 0 := by omega
    rw [hm1, pow_zero] at hp_pow
    exact hp_int.not_dvd_one hp_pow
  have hp_const : (p : ℤ) ∣ ((-b) ^ n - a) := hp_int.dvd_of_dvd_pow hp_pow
  obtain ⟨G, hG⟩ := exists_X_pow_mul_eq_binomial_pow_sub b m n
  have hF_X : ((X ^ m - C b) ^ n - C a : ℤ[X]) = X ^ m * G + C ((-b) ^ n - a) := by
    rw [hG, map_sub]
    ring
  let φ := Int.castRingHom (ZMod p)
  have hφ_const : φ ((-b) ^ n - a) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((-b) ^ n - a) p).mpr hp_const
  have hX_monic : (X : ℤ[X]).Monic := monic_X
  have hX_irr : Irreducible ((X : ℤ[X]).map φ) :=
    (Polynomial.map_X φ).symm ▸ (irreducible_X : Irreducible (X : (ZMod p)[X]))
  have hX_dvd : (X : ℤ[X]).map φ ∣ (((X ^ m - C b) ^ n - C a : ℤ[X]).map φ) := by
    have hmap : (((X ^ m - C b) ^ n - C a : ℤ[X]).map φ) =
        (X : (ZMod p)[X]) ^ m * G.map φ := by
      rw [hF_X, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, hφ_const, C_0, add_zero]
    rw [Polynomial.map_X, hmap]
    exact dvd_mul_of_dvd_left (dvd_pow_self (X : (ZMod p)[X]) (by omega : m ≠ 0)) _
  constructor
  · intro hall
    have hnotMem := hall X hX_monic hX_irr hX_dvd
    have hXm_mem : X ^ m * G ∈ (Ideal.span ({C (p : ℤ), (X : ℤ[X])} : Set ℤ[X])) ^ 2 := by
      set I : Ideal ℤ[X] := Ideal.span ({C (p : ℤ), (X : ℤ[X])} : Set ℤ[X])
      have hX_mem : (X : ℤ[X]) ∈ I := Ideal.subset_span (by simp)
      have hXm_eq : (X : ℤ[X]) ^ m = (X * X) * X ^ (m - 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_two, pow_add, mul_comm, sq]
      rw [sq, hXm_eq, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hX_mem hX_mem)
    have hC_notMem : C ((-b) ^ n - a) ∉ (Ideal.span ({C (p : ℤ), (X : ℤ[X])} : Set ℤ[X])) ^ 2 :=
      fun hmem => hnotMem (hF_X ▸ add_mem hXm_mem hmem)
    rwa [C_mem_span_sq_iff hX_monic (by simp)] at hC_notMem
  · intro hnsq g hg_monic hg_irr hg_dvd
    by_cases hgX : g.map φ = X
    · have hspan_eq : Ideal.span ({C (p : ℤ), g} : Set ℤ[X]) =
          Ideal.span ({C (p : ℤ), (X : ℤ[X])} : Set ℤ[X]) := by
        have hmap_eq : g.map φ = (X : ℤ[X]).map φ := by rw [hgX, Polynomial.map_X]
        obtain ⟨D, hD⟩ := Polynomial.exists_C_mul_eq_sub_of_map_zmod_eq (n := p) hmap_eq
        have hx1 : g = X + C (p : ℤ) * D := by
          rw [← sub_add_cancel g X, ← hD, add_comm]
        have hx2 : (X : ℤ[X]) = g - C (p : ℤ) * D := by
          rw [hD, sub_sub_self]
        apply le_antisymm <;> rw [Ideal.span_le]
        · rintro y (rfl | rfl)
          · exact Ideal.subset_span (Set.mem_insert _ _)
          · rw [hx1]
            exact Ideal.add_mem _
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
              (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        · rintro y (rfl | rfl)
          · exact Ideal.subset_span (Set.mem_insert _ _)
          · rw [hx2]
            exact Ideal.sub_mem _
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
              (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      rw [hspan_eq, hF_X]
      intro hmem
      have hXm_mem : X ^ m * G ∈ (Ideal.span ({C (p : ℤ), (X : ℤ[X])} : Set ℤ[X])) ^ 2 := by
        set I : Ideal ℤ[X] := Ideal.span ({C (p : ℤ), (X : ℤ[X])} : Set ℤ[X])
        have hX_mem : (X : ℤ[X]) ∈ I := Ideal.subset_span (by simp)
        have hXm_eq : (X : ℤ[X]) ^ m = (X * X) * X ^ (m - 2) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm_two, pow_add, mul_comm, sq]
        rw [sq, hXm_eq, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hX_mem hX_mem)
      have hC_mem : C ((-b) ^ n - a) ∈ (Ideal.span ({C (p : ℤ), (X : ℤ[X])} : Set ℤ[X])) ^ 2 := by
        have hsub := sub_mem hmem hXm_mem
        rwa [add_sub_cancel_left] at hsub
      exact hnsq ((C_mem_span_sq_iff hX_monic (by simp) _).mp hC_mem)
    · apply notMem_span_sq_of_not_sq_dvd_map
      intro hsq_dvd
      have hF_mod : (((X ^ m - C b) ^ n - C a : ℤ[X]).map φ) = X ^ m * G.map φ := by
        rw [hF_X, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, hφ_const, C_0, add_zero]
      have hg_prime : Prime (g.map φ) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
      have hnot_dvd_X : ¬ g.map φ ∣ (X : (ZMod p)[X]) := by
        intro hdvdX
        have hassoc : Associated (g.map φ) X := hg_irr.associated_of_dvd irreducible_X hdvdX
        exact hgX (Polynomial.eq_of_monic_of_associated (hg_monic.map φ) monic_X hassoc)
      have hcop_X : IsCoprime ((g.map φ) ^ 2) (X ^ m) :=
        (hg_prime.coprime_iff_not_dvd.mpr hnot_dvd_X).pow
      have hsq_dvd_G : (g.map φ) ^ 2 ∣ G.map φ :=
        hcop_X.dvd_of_dvd_mul_left (hF_mod ▸ hsq_dvd)
      have hg_dvd_G : g.map φ ∣ G.map φ := (dvd_pow_self _ two_ne_zero).trans hsq_dvd_G
      have hg_dvd_G' : g.map φ ∣ (G.map φ).derivative := by
        obtain ⟨Q, hQ⟩ := hsq_dvd_G
        rw [hQ, derivative_mul, derivative_pow, Nat.cast_ofNat]
        exact dvd_add
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _) _)
          (dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _)
      have hident : X ^ m * G.map φ = (X ^ m - C (b : ZMod p)) ^ n - C (a : ZMod p) := by
        rw [← hF_mod]
        simp [φ]
      have hderiv_ident := congrArg Polynomial.derivative hident
      simp only [derivative_mul, derivative_pow, derivative_X, mul_one, derivative_sub,
        derivative_C, sub_zero] at hderiv_ident
      have hXm1_eq : (X : (ZMod p)[X]) ^ m = X ^ (m - 1) * X := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
      have hcancel : (X : (ZMod p)[X]) ^ (m - 1) *
          (C (m : ZMod p) * G.map φ + X * (G.map φ).derivative) =
          (X : (ZMod p)[X]) ^ (m - 1) *
            (C (n : ZMod p) * ((X ^ m - C (b : ZMod p)) ^ (n - 1) * C (m : ZMod p))) := by
        calc (X : (ZMod p)[X]) ^ (m - 1) *
              (C (m : ZMod p) * G.map φ + X * (G.map φ).derivative)
            = C (m : ZMod p) * X ^ (m - 1) * G.map φ +
                (X ^ (m - 1) * X) * (G.map φ).derivative := by ring
          _ = C (m : ZMod p) * X ^ (m - 1) * G.map φ + X ^ m * (G.map φ).derivative := by
                rw [← hXm1_eq]
          _ = C (n : ZMod p) * ((X ^ m - C (b : ZMod p)) ^ (n - 1) *
                (C (m : ZMod p) * X ^ (m - 1))) := by rw [hderiv_ident, mul_assoc]
          _ = (X : (ZMod p)[X]) ^ (m - 1) *
                (C (n : ZMod p) * ((X ^ m - C (b : ZMod p)) ^ (n - 1) * C (m : ZMod p))) := by ring
      have hderiv_rel : C (m : ZMod p) * G.map φ + X * (G.map φ).derivative =
          C (n : ZMod p) * ((X ^ m - C (b : ZMod p)) ^ (n - 1) * C (m : ZMod p)) :=
        mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hcancel
      have hg_dvd_rhs : g.map φ ∣
          C (n : ZMod p) * ((X ^ m - C (b : ZMod p)) ^ (n - 1) * C (m : ZMod p)) := by
        rw [← hderiv_rel]
        exact dvd_add (dvd_mul_of_dvd_right hg_dvd_G _) (dvd_mul_of_dvd_right hg_dvd_G' _)
      have hn_ne : (n : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun h => hp_n (Int.ofNat_dvd.mpr h)
      have hm_ne : (m : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun h => hp_m (Int.ofNat_dvd.mpr h)
      have hg_dvd_pow : g.map φ ∣ (X ^ m - C (b : ZMod p)) ^ (n - 1) := by
        have h1 : g.map φ ∣
            C ((n : ZMod p) * (m : ZMod p)) * (X ^ m - C (b : ZMod p)) ^ (n - 1) := by
          convert hg_dvd_rhs using 1
          rw [map_mul]
          ring
        exact (IsUnit.dvd_mul_left (isUnit_C.mpr (mul_ne_zero hn_ne hm_ne).isUnit)).mp h1
      have hg_dvd_base : g.map φ ∣ X ^ m - C (b : ZMod p) := hg_prime.dvd_of_dvd_pow hg_dvd_pow
      have hg_dvd_Ca : g.map φ ∣ C (a : ZMod p) := by
        have hg_dvd_F' : g.map φ ∣ (X ^ m - C (b : ZMod p)) ^ n - C (a : ZMod p) := by
          rw [← hident, ← hF_mod]
          exact hg_dvd
        have hsub := dvd_sub (dvd_pow hg_dvd_base (by omega : n ≠ 0)) hg_dvd_F'
        rwa [sub_sub_cancel] at hsub
      have ha_ne : (a : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hp_a
      exact hg_irr.not_isUnit (isUnit_of_dvd_unit hg_dvd_Ca (isUnit_C.mpr ha_ne.isUnit))

end Cases

/-! ### Theorem 1.1: Characterization of Primes Not Dividing `[𝓞 K : ℤ[θ]]` -/

section MainTheorem

/-- **Theorem 1.1 (`\label{1.1}`, repaired in Case (iv)).**
Let `K = ℚ(θ)` be an algebraic number field with `θ ∈ 𝓞 K` having minimal polynomial
`F(x) = (x^m - b)^n - a` over `ℚ` with `m ≥ 1` and `n ≥ 2`. A prime factor `p` of the discriminant
`D_F` of `F(x)` does not divide `[𝓞 K : ℤ[θ]]` if and only if `p` satisfies:
- (i) when `p ∣ a`, `p^2 ∤ a`;
- (ii) when `p ∤ a` and `p ∣ b` with `m = p^j * s`, `n = p^k * s'`, `p ∤ s * s'`, the polynomials
  `(1/p)[a^(p^(j+k)) - a - n * b * (x^m - b)^(n - 1)]` and `x^(s * s') - a` are coprime modulo `p`;
- (iii) when `p ∤ a * b` and `p ∣ n` with `n = p^k * s'` (`p ∤ s'`), `p^2 ∤ (a^(p^k) - a)`;
- (iv) when `p ∤ a * b * n` and `p ∣ m` with `m = p^j * s` (`p ∤ s`), `(x^s - b)^n - a` and
  `(1/p) * caseIvRemainder p n j s a b` are coprime modulo `p`;
- (v) when `p ∤ a * b * m * n`, `p^2 ∤ ((-b)^n - a)`. -/
theorem not_dvd_index_binomial_comp_iff {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) {a b : ℤ} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hmin : minpoly ℤ θ.1 = (X ^ m - C b) ^ n - C a)
    {p : ℕ} (hp : p.Prime) (hp_discr : (p : ℤ) ∣ (minpoly ℤ θ.1).discr) :
    ¬ p ∣ θ.index ↔
      ((p : ℤ) ∣ a → ¬ (p : ℤ) ^ 2 ∣ a) ∧
      (¬ (p : ℤ) ∣ a → (p : ℤ) ∣ b → ∀ j k s s' : ℕ,
        m = p ^ j * s → n = p ^ k * s' → ¬ p ∣ s * s' →
          ∃ Q : ℤ[X], C (p : ℤ) * Q = caseIiRemainder p j k s s' a b ∧
            IsCoprime ((X ^ (s * s') - C a).map (Int.castRingHom (ZMod p)))
              (Q.map (Int.castRingHom (ZMod p)))) ∧
      (¬ (p : ℤ) ∣ a * b → (p : ℤ) ∣ n → ∀ k s' : ℕ,
        n = p ^ k * s' → ¬ p ∣ s' → ¬ (p : ℤ) ^ 2 ∣ (a ^ (p ^ k) - a)) ∧
      (¬ (p : ℤ) ∣ a * b * (n : ℤ) → (p : ℤ) ∣ m → ∀ j s : ℕ,
        m = p ^ j * s → ¬ p ∣ s →
          ∃ Q : ℤ[X], C (p : ℤ) * Q = caseIvRemainder p n j s a b ∧
            IsCoprime (((X ^ s - C b) ^ n - C a).map (Int.castRingHom (ZMod p)))
              (Q.map (Int.castRingHom (ZMod p)))) ∧
      (¬ (p : ℤ) ∣ a * b * (m : ℤ) * (n : ℤ) → ¬ (p : ℤ) ^ 2 ∣ ((-b) ^ n - a)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [not_dvd_index_iff_forall_monic_notMem_span_sq θ, hmin]
  rw [hmin] at hp_discr
  by_cases hpa : (p : ℤ) ∣ a
  · have h_i := notMem_span_sq_case_i (b := b) hp hm hn hpa
    refine ⟨fun hall => ⟨fun _ => h_i.mp hall, fun hna => absurd hpa hna,
      fun hnab => absurd (dvd_mul_of_dvd_left hpa b) hnab,
      fun hnabn => absurd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa b) (n : ℤ)) hnabn,
      fun hnabmn => absurd (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa b) (m : ℤ)) (n : ℤ)) hnabmn⟩,
      fun hcond => h_i.mpr (hcond.1 hpa)⟩
  · by_cases hpb : (p : ℤ) ∣ b
    · have hp_not_const : ¬ (p : ℤ) ∣ (-b) ^ n - a := by
        intro hdvd
        have hpb_pow : (p : ℤ) ∣ (-b) ^ n := dvd_pow (dvd_neg.mpr hpb) (by omega : n ≠ 0)
        exact hpa (by simpa using dvd_sub hpb_pow hdvd)
      have hp_mn : (p : ℤ) ∣ ((m : ℤ) * (n : ℤ)) := by
        have hd := hp_discr
        rw [discr_binomial_comp a b hm (by omega : 1 ≤ n)] at hd
        rcases hp_int.dvd_or_dvd hd with h1 | h2
        · rcases hp_int.dvd_or_dvd h1 with h2' | h3'
          · rcases hp_int.dvd_or_dvd h2' with hsign | hmn_pow
            · exact False.elim (hp_int.not_isUnit (isUnit_of_dvd_unit hsign (isUnit_neg_one.pow _)))
            · exact hp_int.dvd_of_dvd_pow hmn_pow
          · exact False.elim (hpa (hp_int.dvd_of_dvd_pow h3'))
        · exact False.elim (hp_not_const (hp_int.dvd_of_dvd_pow h2))
      have h_ii_of : ∀ j k s s' : ℕ, m = p ^ j * s → n = p ^ k * s' → ¬ p ∣ s * s' →
          ((∀ g : ℤ[X], g.Monic → Irreducible (g.map (Int.castRingHom (ZMod p))) →
            g.map (Int.castRingHom (ZMod p)) ∣
              (((X ^ m - C b) ^ n - C a : ℤ[X]).map (Int.castRingHom (ZMod p))) →
            ((X ^ m - C b) ^ n - C a : ℤ[X]) ∉ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2) ↔
          ∃ Q : ℤ[X], C (p : ℤ) * Q = caseIiRemainder p j k s s' a b ∧
            IsCoprime ((X ^ (s * s') - C a).map (Int.castRingHom (ZMod p)))
              (Q.map (Int.castRingHom (ZMod p)))) := by
        intro j k s s' hm_eq hn_eq hpss'
        have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 => hpss' (by simp [hs0])
        have hjk : 1 ≤ j + k := by
          by_contra hjk0
          have hj0 : j = 0 := by omega
          have hk0 : k = 0 := by omega
          rw [hj0, pow_zero, one_mul] at hm_eq
          rw [hk0, pow_zero, one_mul] at hn_eq
          apply hpss'
          rw [← hm_eq, ← hn_eq]
          exact Int.ofNat_dvd.mp (by simpa using hp_mn)
        have hn' : 2 ≤ p ^ k * s' := hn_eq ▸ hn
        subst hm_eq hn_eq
        exact notMem_span_sq_case_ii hp hpb hs_pos hn' hjk
      constructor
      · intro hall
        refine ⟨fun h => absurd h hpa, fun _ _ j k s s' hm_eq hn_eq hpss' =>
          (h_ii_of j k s s' hm_eq hn_eq hpss').mp hall,
          fun hnab => absurd (dvd_mul_of_dvd_right hpb a) hnab,
          fun hnabn => absurd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb a) (n : ℤ)) hnabn,
          fun hnabmn => absurd (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb a) (m : ℤ)) (n : ℤ)) hnabmn⟩
      · intro hcond
        obtain ⟨j, s, hm_eq, hps⟩ := exists_prime_pow_mul_not_dvd hp (by omega : m ≠ 0)
        obtain ⟨k, s', hn_eq, hps'⟩ := exists_prime_pow_mul_not_dvd hp (by omega : n ≠ 0)
        have hpss' : ¬ p ∣ s * s' := fun hd =>
          (hp.prime.dvd_or_dvd hd).elim hps hps'
        exact (h_ii_of j k s s' hm_eq hn_eq hpss').mpr
          (hcond.2.1 hpa hpb j k s s' hm_eq hn_eq hpss')
    · have hp_ab : ¬ (p : ℤ) ∣ a * b := fun h =>
        (hp_int.dvd_or_dvd h).elim hpa hpb
      by_cases hpn : (p : ℤ) ∣ (n : ℤ)
      · have h_iii_of : ∀ j k s s' : ℕ, m = p ^ j * s → n = p ^ k * s' → ¬ p ∣ s → ¬ p ∣ s' →
            ((∀ g : ℤ[X], g.Monic → Irreducible (g.map (Int.castRingHom (ZMod p))) →
              g.map (Int.castRingHom (ZMod p)) ∣
                (((X ^ m - C b) ^ n - C a : ℤ[X]).map (Int.castRingHom (ZMod p))) →
              ((X ^ m - C b) ^ n - C a : ℤ[X]) ∉ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2) ↔
            ¬ (p : ℤ) ^ 2 ∣ (a ^ (p ^ k) - a)) := by
          intro j k s s' hm_eq hn_eq hps hps'
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            rw [hk0', pow_zero, one_mul] at hn_eq
            apply hps'
            rw [← hn_eq]
            exact Int.ofNat_dvd.mp hpn
          subst hm_eq hn_eq
          exact notMem_span_sq_case_iii hp a b hk1 hps hps'
        constructor
        · intro hall
          refine ⟨fun h => absurd h hpa, fun _ h => absurd h hpb,
            fun _ _ k s' hn_eq hps' => by
              obtain ⟨j, s, hm_eq, hps⟩ := exists_prime_pow_mul_not_dvd hp (by omega : m ≠ 0)
              exact (h_iii_of j k s s' hm_eq hn_eq hps hps').mp hall,
            fun hnabn => absurd (dvd_mul_of_dvd_right hpn (a * b)) hnabn,
            fun hnabmn => absurd (dvd_mul_of_dvd_right hpn (a * b * (m : ℤ))) hnabmn⟩
        · intro hcond
          obtain ⟨j, s, hm_eq, hps⟩ := exists_prime_pow_mul_not_dvd hp (by omega : m ≠ 0)
          obtain ⟨k, s', hn_eq, hps'⟩ := exists_prime_pow_mul_not_dvd hp (by omega : n ≠ 0)
          exact (h_iii_of j k s s' hm_eq hn_eq hps hps').mpr
            (hcond.2.2.1 hp_ab hpn k s' hn_eq hps')
      · have hp_abn : ¬ (p : ℤ) ∣ a * b * (n : ℤ) := fun h =>
          (hp_int.dvd_or_dvd h).elim hp_ab hpn
        by_cases hpm : (p : ℤ) ∣ (m : ℤ)
        · have h_iv_of : ∀ j s : ℕ, m = p ^ j * s → ¬ p ∣ s →
              ((∀ g : ℤ[X], g.Monic → Irreducible (g.map (Int.castRingHom (ZMod p))) →
                g.map (Int.castRingHom (ZMod p)) ∣
                  (((X ^ m - C b) ^ n - C a : ℤ[X]).map (Int.castRingHom (ZMod p))) →
                ((X ^ m - C b) ^ n - C a : ℤ[X]) ∉ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2) ↔
              ∃ Q : ℤ[X], C (p : ℤ) * Q = caseIvRemainder p n j s a b ∧
                IsCoprime (((X ^ s - C b) ^ n - C a).map (Int.castRingHom (ZMod p)))
                  (Q.map (Int.castRingHom (ZMod p)))) := by
            intro j s hm_eq hps
            have hj1 : 1 ≤ j := by
              by_contra hj0
              have hj0' : j = 0 := by omega
              rw [hj0', pow_zero, one_mul] at hm_eq
              apply hps
              rw [← hm_eq]
              exact Int.ofNat_dvd.mp hpm
            subst hm_eq
            exact notMem_span_sq_case_iv hp a b hn hj1 hps
          constructor
          · intro hall
            refine ⟨fun h => absurd h hpa, fun _ h => absurd h hpb,
              fun _ h => absurd h hpn,
              fun _ _ j s hm_eq hps => (h_iv_of j s hm_eq hps).mp hall,
              fun hnabmn => absurd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpm (a * b)) (n : ℤ))
                hnabmn⟩
          · intro hcond
            obtain ⟨j, s, hm_eq, hps⟩ := exists_prime_pow_mul_not_dvd hp (by omega : m ≠ 0)
            exact (h_iv_of j s hm_eq hps).mpr (hcond.2.2.2.1 hp_abn hpm j s hm_eq hps)
        · have hp_abmn : ¬ (p : ℤ) ∣ a * b * (m : ℤ) * (n : ℤ) := fun h =>
            (hp_int.dvd_or_dvd h).elim (fun h1 => (hp_int.dvd_or_dvd h1).elim hp_ab hpm) hpn
          have h_v := notMem_span_sq_case_v hp hm hn hp_abmn hp_discr
          refine ⟨fun hall => ⟨fun h => absurd h hpa, fun _ h => absurd h hpb,
            fun _ h => absurd h hpn, fun _ h => absurd h hpm, fun _ => h_v.mp hall⟩,
            fun hcond => h_v.mpr (hcond.2.2.2.2 hp_abmn)⟩

/-- Polynomial-level monogenicity criterion for an irreducible binomial composition
`F(x) = (x^m - b)^n - a` (`m ≥ 1`, `n ≥ 2`). -/
theorem isMonogenicPoly_binomial_comp_iff {a b : ℤ} {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hirr : Irreducible (((X ^ m - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ))) :
    IsMonogenicPoly ((X ^ m - C b) ^ n - C a) ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (((X ^ m - C b) ^ n - C a : ℤ[X]).discr) →
        ((p : ℤ) ∣ a → ¬ (p : ℤ) ^ 2 ∣ a) ∧
        (¬ (p : ℤ) ∣ a → (p : ℤ) ∣ b → ∀ j k s s' : ℕ,
          m = p ^ j * s → n = p ^ k * s' → ¬ p ∣ s * s' →
            ∃ Q : ℤ[X], C (p : ℤ) * Q = caseIiRemainder p j k s s' a b ∧
              IsCoprime ((X ^ (s * s') - C a).map (Int.castRingHom (ZMod p)))
                (Q.map (Int.castRingHom (ZMod p)))) ∧
        (¬ (p : ℤ) ∣ a * b → (p : ℤ) ∣ n → ∀ k s' : ℕ,
          n = p ^ k * s' → ¬ p ∣ s' → ¬ (p : ℤ) ^ 2 ∣ (a ^ (p ^ k) - a)) ∧
        (¬ (p : ℤ) ∣ a * b * (n : ℤ) → (p : ℤ) ∣ m → ∀ j s : ℕ,
          m = p ^ j * s → ¬ p ∣ s →
            ∃ Q : ℤ[X], C (p : ℤ) * Q = caseIvRemainder p n j s a b ∧
              IsCoprime (((X ^ s - C b) ^ n - C a).map (Int.castRingHom (ZMod p)))
                (Q.map (Int.castRingHom (ZMod p)))) ∧
        (¬ (p : ℤ) ∣ a * b * (m : ℤ) * (n : ℤ) → ¬ (p : ℤ) ^ 2 ∣ ((-b) ^ n - a)) := by
  have hmonic : ((X ^ m - C b) ^ n - C a : ℤ[X]).Monic := by
    have hg : (X ^ m - C b : ℤ[X]).Monic := monic_X_pow_sub_C b (by omega)
    have hgn : ((X ^ m - C b : ℤ[X]) ^ n).Monic := hg.pow n
    have hlt : (C a : ℤ[X]).degree < ((X ^ m - C b : ℤ[X]) ^ n).degree := by
      rw [degree_eq_natDegree hgn.ne_zero, hg.natDegree_pow n, natDegree_X_pow_sub_C]
      exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (by nlinarith))
    exact hgn.sub_of_left hlt
  let _ : Fact (Irreducible (((X ^ m - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ))) := ⟨hirr⟩
  let θ := adjoinRootPrimitiveElement hmonic hirr
  have hmin : minpoly ℤ θ.1 = (X ^ m - C b) ^ n - C a :=
    minpoly_adjoinRootPrimitiveElement hmonic hirr
  rw [isMonogenicPoly_iff_adjoinRoot hmonic hirr, adjoin_eq_top_iff_forall_prime_not_dvd_index θ]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  rw [hmin]
  refine imp_congr_right fun hp_discr => ?_
  exact not_dvd_index_binomial_comp_iff θ hm hn hmin hp (hmin.symm ▸ hp_discr)

end MainTheorem

/-! ### Counterexample to Un-Multiplied Case (iv) in `arXiv:2402.10131v1` -/

section ErrataCaseIvCounterexample

private lemma rat_cube_ne_three (q : ℚ) : q ^ 3 ≠ 3 := by
  intro hq
  have hnum : (q.num : ℤ) ^ 3 = 3 * (q.den : ℤ) ^ 3 := by
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have h1 : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden).mp (Rat.num_div_den q)
    have h2 : (q.num : ℚ) ^ 3 = 3 * (q.den : ℚ) ^ 3 := by rw [h1, mul_pow, hq]
    exact_mod_cast h2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hnat : q.num.natAbs ^ 3 = 3 * q.den ^ 3 := by
    have hpos_num : 0 ≤ q.num := by
      have hden_pos : (1 : ℤ) ≤ q.den := by exact_mod_cast q.pos
      nlinarith [sq_nonneg q.num, sq_nonneg (q.den : ℤ)]
    have habs : (q.num.natAbs : ℤ) ^ 3 = 3 * (q.den : ℤ) ^ 3 := by
      rw [Int.natAbs_of_nonneg hpos_num]
      exact hnum
    exact_mod_cast habs
  have h3_num : 3 ∣ q.num.natAbs := Nat.prime_three.dvd_of_dvd_pow
    (⟨q.den ^ 3, hnat⟩ : 3 ∣ q.num.natAbs ^ 3)
  obtain ⟨k, hk⟩ := h3_num
  have h3_den_pow : 3 ∣ q.den ^ 3 := ⟨3 * k ^ 3, by
    have h9 : 3 * (3 * q.den ^ 3) = 3 * (27 * k ^ 3) := by
      calc 3 * (3 * q.den ^ 3) = 3 * (q.num.natAbs ^ 3) := by rw [hnat]
        _ = 3 * ((3 * k) ^ 3) := by rw [hk]
        _ = 3 * (27 * k ^ 3) := by ring
    linarith⟩
  have h3_den : 3 ∣ q.den := Nat.prime_three.dvd_of_dvd_pow h3_den_pow
  exact Nat.Prime.not_dvd_one Nat.prime_three
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hk ▸ dvd_mul_right 3 k) h3_den)

private lemma irreducible_Y_pow_four_sub_thirteen :
    Irreducible ((X ^ 4 - C 13 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  have hm : (X ^ 4 - C 13 : ℤ[X]).Monic := monic_X_pow_sub_C 13 (by norm_num)
  rw [← hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  have hP : (Ideal.span ({(13 : ℤ)} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr
      (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13))
  refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [Ideal.mem_span_singleton, hm.leadingCoeff]
    norm_num
  · intro n hn
    have hdeg : (X ^ 4 - C 13 : ℤ[X]).degree = 4 := by compute_degree!
    rw [hdeg] at hn
    have hn4 : n < 4 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp
  · have hdeg : (X ^ 4 - C 13 : ℤ[X]).degree = 4 := by compute_degree!
    rw [hdeg]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [coeff_sub, coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte, coeff_C_zero, zero_sub,
      dvd_neg]
    norm_num

/-- The degree-12 polynomial `(x^3 - 2)^4 - 13` is irreducible over `ℚ`. -/
theorem irreducible_caseIv_counterexample :
    Irreducible ((((X ^ 3 - C 2) ^ 4 - C 13 : ℤ[X]).map (algebraMap ℤ ℚ))) := by
  let _ : Fact (Irreducible ((X ^ 4 - C 13 : ℤ[X]).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_Y_pow_four_sub_thirteen⟩
  let qY : ℚ[X] := (X ^ 4 - C 13 : ℤ[X]).map (algebraMap ℤ ℚ)
  let L := AdjoinRoot qY
  let α : L := AdjoinRoot.root qY
  have hqY_eq : qY = X ^ 4 - C 13 := by
    dsimp [qY]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat]
  have hqY_monic : qY.Monic := by
    rw [hqY_eq]
    exact monic_X_pow_sub_C 13 (by norm_num)
  have hqY_deg : qY.natDegree = 4 := by
    rw [hqY_eq]
    compute_degree!
  have hα_pow : α ^ 4 = 13 := by
    have hr := AdjoinRoot.eval₂_root qY
    have h1 : qY.eval₂ (AdjoinRoot.of qY) α = α ^ 4 - 13 := by
      rw [congrArg (fun P => P.eval₂ (AdjoinRoot.of qY) α) hqY_eq,
        eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat]
    exact sub_eq_zero.mp (h1 ▸ hr)
  have hnorm_two_add_α : Algebra.norm ℚ (2 + α) = 3 := by
    let pb := AdjoinRoot.powerBasis (Fact.out : Irreducible qY).ne_zero
    have hmin_α : minpoly ℚ α = qY :=
      (AdjoinRoot.minpoly_powerBasis_gen (Fact.out : Irreducible qY).ne_zero).trans
        (by rw [hqY_monic.leadingCoeff, inv_one, map_one, mul_one])
    have hmin_shift : minpoly ℚ (2 + α) = qY.comp (X - C 2) := by
      have h1 : 2 + α = α + algebraMap ℚ L 2 := by simp [add_comm]
      rw [h1, minpoly.add_algebraMap α (2 : ℚ), hmin_α]
    have hfin_L : Module.finrank ℚ L = 4 := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, hqY_deg]
    have hdeg_shift : (minpoly ℚ (2 + α)).natDegree = 4 := by
      rw [hmin_shift, Polynomial.natDegree_comp, hqY_deg, natDegree_X_sub_C, mul_one]
    have hint2 : IsIntegral ℚ (2 + α) := IsIntegral.of_finite ℚ (2 + α)
    let pb2 := IntermediateField.adjoin.powerBasis hint2
    have hpb2_gen : (pb2.gen : L) = 2 + α := rfl
    have hmin_pb2 : minpoly ℚ pb2.gen = minpoly ℚ (2 + α) := by
      have hval := minpoly.algHom_eq
        (IntermediateField.val (ℚ⟮2 + α⟯ : IntermediateField ℚ L)) Subtype.val_injective pb2.gen
      simpa [hpb2_gen] using hval.symm
    have hfin_adjoin : Module.finrank ℚ (ℚ⟮2 + α⟯ : IntermediateField ℚ L) = 4 := by
      rw [IntermediateField.adjoin.finrank hint2, hdeg_shift]
    have hnorm_pow := norm_eq_norm_adjoin_pow (F := ℚ) (2 + α)
    change Algebra.norm ℚ (2 + α) =
      (Algebra.norm ℚ pb2.gen) ^ (Module.finrank ℚ L / Module.finrank ℚ ℚ⟮2 + α⟯) at hnorm_pow
    rw [hfin_L, hfin_adjoin, Nat.div_self (by norm_num), pow_one,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb2, ← pb2.finrank, hfin_adjoin,
      hmin_pb2, hmin_shift] at hnorm_pow
    have hcoeff0 : (qY.comp (X - C 2)).coeff 0 = 3 := by
      rw [coeff_zero_eq_eval_zero, eval_comp, eval_sub, eval_X, eval_C, zero_sub,
        hqY_eq, eval_sub, eval_pow, eval_X, eval_C]
      norm_num
    rw [hcoeff0] at hnorm_pow
    norm_num at hnorm_pow
    exact hnorm_pow
  let gX : L[X] := X ^ 3 - C (2 + α)
  have hgX_irr : Irreducible gX := by
    have hdeg_gX : gX.natDegree = 3 := by
      dsimp [gX]
      compute_degree!
    refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
      (by omega) (by omega)).2 ?_
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro u
    have hm_gX : gX.Monic := monic_X_pow_sub_C (2 + α) (by norm_num)
    rw [Polynomial.mem_roots hm_gX.ne_zero]
    intro hu
    have hu' : u ^ 3 = 2 + α := by
      rw [Polynomial.IsRoot.def] at hu
      dsimp [gX] at hu
      simp only [eval_sub, eval_pow, eval_X, eval_C] at hu
      exact sub_eq_zero.mp hu
    have hnorm_u := congrArg (Algebra.norm ℚ) hu'
    rw [map_pow, hnorm_two_add_α] at hnorm_u
    exact rat_cube_ne_three (Algebra.norm ℚ u) hnorm_u
  let _ : Fact (Irreducible gX) := ⟨hgX_irr⟩
  let M := AdjoinRoot gX
  let β : M := AdjoinRoot.root gX
  have hβ_pow : β ^ 3 = 2 + algebraMap L M α := by
    have hr := AdjoinRoot.eval₂_root gX
    have h1 : gX.eval₂ (AdjoinRoot.of gX) β = β ^ 3 - (2 + algebraMap L M α) := by
      dsimp [gX]
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      change β ^ 3 - algebraMap L M (2 + α) = β ^ 3 - (2 + algebraMap L M α)
      congr 1
      exact (map_add (algebraMap L M) 2 α).trans (by rw [map_ofNat])
    exact sub_eq_zero.mp (h1 ▸ hr)
  let Fq : ℚ[X] := (((X ^ 3 - C 2) ^ 4 - C 13 : ℤ[X]).map (algebraMap ℤ ℚ))
  have hFq_eq : Fq = (X ^ 3 - C 2) ^ 4 - C 13 := by
    dsimp [Fq]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
    norm_num
  have hFq_monic : Fq.Monic := by
    rw [hFq_eq]
    have hg : (X ^ 3 - C (2 : ℚ)).Monic := monic_X_pow_sub_C 2 (by norm_num)
    have hlt : (C (13 : ℚ)).degree < ((X ^ 3 - C (2 : ℚ)) ^ 4).degree := by
      rw [degree_eq_natDegree (hg.pow 4).ne_zero, hg.natDegree_pow 4, natDegree_X_pow_sub_C]
      compute_degree!
    exact (hg.pow 4).sub_of_left hlt
  have hFq_deg : Fq.natDegree = 12 := by
    rw [hFq_eq]
    compute_degree!
  have haeval_β : aeval β Fq = 0 := by
    rw [hFq_eq, map_sub, map_pow, map_sub, map_pow, aeval_X, aeval_C, aeval_C, map_ofNat, map_ofNat]
    have hsub : β ^ 3 - 2 = algebraMap L M α := by linear_combination hβ_pow
    rw [hsub, ← map_pow, hα_pow, map_ofNat, sub_self]
  have hmin_dvd : minpoly ℚ β ∣ Fq := minpoly.dvd ℚ β haeval_β
  have : Module.Finite ℚ L :=
    PowerBasis.finite (AdjoinRoot.powerBasis (Fact.out : Irreducible qY).ne_zero)
  have : Module.Finite L M :=
    PowerBasis.finite (AdjoinRoot.powerBasis hgX_irr.ne_zero)
  have : Module.Finite ℚ M := Module.Finite.trans L M
  have hfin_M : Module.finrank ℚ M = 12 := by
    have h1 := Module.finrank_mul_finrank ℚ L M
    have hL : Module.finrank ℚ L = 4 := by
      rw [(AdjoinRoot.powerBasis (Fact.out : Irreducible qY).ne_zero).finrank,
        AdjoinRoot.powerBasis_dim, hqY_deg]
    have hLM : Module.finrank L M = 3 := by
      rw [(AdjoinRoot.powerBasis hgX_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
      dsimp [gX]
      compute_degree!
    rw [hL, hLM] at h1
    linarith
  have hadj_top : ℚ⟮β⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hα_mem : algebraMap L M α ∈ ℚ⟮β⟯ := by
      have h1 : algebraMap L M α = β ^ 3 - 2 := by linear_combination -hβ_pow
      rw [h1]
      exact sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ β) 3) (ofNat_mem _ 2)
    have hL_range : ∀ c : L, algebraMap L M c ∈ ℚ⟮β⟯ := by
      intro c
      have hsurj : Algebra.adjoin ℚ {α} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
      have hc : c ∈ Algebra.adjoin ℚ {α} := by
        rw [hsurj]
        trivial
      refine Algebra.adjoin_induction (fun y hy => ?_) (fun r => algebraMap_mem _ r)
        (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
        (fun u v _ _ hu hv => by rw [map_mul]; exact mul_mem hu hv) hc
      rw [Set.mem_singleton_iff.mp hy]
      exact hα_mem
    have hM_surj : Algebra.adjoin L {β} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    have hx : x ∈ Algebra.adjoin L {β} := by
      rw [hM_surj]
      trivial
    refine Algebra.adjoin_induction (fun y hy => ?_) (fun c => hL_range c)
      (fun u v _ _ hu hv => add_mem hu hv) (fun u v _ _ hu hv => mul_mem hu hv) hx
    rw [Set.mem_singleton_iff.mp hy]
    exact IntermediateField.mem_adjoin_simple_self ℚ β
  have hmin_deg : (minpoly ℚ β).natDegree = 12 := by
    have htop : (ℚ⟮β⟯).toSubalgebra = ⊤ := congrArg IntermediateField.toSubalgebra hadj_top
    have hfin_adj : Module.finrank ℚ ℚ⟮β⟯ = 12 := by
      change Module.finrank ℚ (ℚ⟮β⟯).toSubalgebra = 12
      rw [htop, LinearEquiv.finrank_eq Subalgebra.topEquiv.toLinearEquiv, hfin_M]
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ β), hfin_adj]
  obtain ⟨c, hc⟩ := hmin_dvd
  have hc0 : c ≠ 0 := fun h0 => by rw [h0, mul_zero] at hc; exact hFq_monic.ne_zero hc
  have hc_deg : c.natDegree = 0 := by
    have hdeg_mul := congrArg Polynomial.natDegree hc
    rw [Polynomial.natDegree_mul (minpoly.monic (IsIntegral.of_finite ℚ β)).ne_zero hc0,
      hFq_deg, hmin_deg] at hdeg_mul
    omega
  obtain ⟨u, rfl⟩ := Polynomial.natDegree_eq_zero.mp hc_deg
  have hu : Associated (minpoly ℚ β) Fq :=
    ⟨Units.map C.toMonoidHom (Units.mk0 u (by simpa using hc0)), hc.symm⟩
  change Irreducible Fq
  exact hu.irreducible (minpoly.irreducible (IsIntegral.of_finite ℚ β))

/-- `3` divides the discriminant of `(x^3 - 2)^4 - 13`. -/
theorem three_dvd_discr_caseIv_counterexample :
    (3 : ℤ) ∣ (((X ^ 3 - C 2) ^ 4 - C 13 : ℤ[X]).discr) := by
  rw [discr_binomial_comp 13 2 (by norm_num) (by norm_num)]
  norm_num

/-- In `arXiv:2402.10131v1`, the un-multiplied Case (iv) remainder for `(x^3 - 2)^4 - 13` at `p = 3`
vanishes at `x = 1` modulo `3`, so it fails to be coprime to `(x - 2)^4 - 13` modulo `3`. -/
theorem paper_caseIv_condition_fails_counterexample :
    let R_paper : ℤ[X] :=
      C ((13 : ℤ) ^ (3 ^ 1) - 13) +
        C (4 : ℤ) * (∑ i ∈ Finset.Icc 1 (3 - 1),
          C ((Nat.choose (3 ^ 1) (i * 3 ^ (1 - 1)) : ℤ) * (2 : ℤ) ^ i) *
            (X ^ 1 - C 2) ^ (4 * 3 ^ 1 - i * 3 ^ (1 - 1))) +
        C ((4 : ℤ) * ((2 : ℤ) ^ (3 ^ 1) - 2))
    ∃ Q_paper : ℤ[X], C (3 : ℤ) * Q_paper = R_paper ∧
      ¬ IsCoprime (((X ^ 1 - C 2) ^ 4 - C 13 : ℤ[X]).map (Int.castRingHom (ZMod 3)))
        (Q_paper.map (Int.castRingHom (ZMod 3))) := by
  intro R_paper
  let Q_paper : ℤ[X] :=
    C 728 + C 8 * (X ^ 1 - C 2) ^ 11 + C 16 * (X ^ 1 - C 2) ^ 10 + C 8
  refine ⟨Q_paper, ?_, fun hcop => ?_⟩
  · dsimp [R_paper, Q_paper]
    have hsum : (∑ i ∈ Finset.Icc 1 2,
        C ((Nat.choose 3 i : ℤ) * (2 : ℤ) ^ i) * (X - C 2) ^ (12 - i)) =
        C ((Nat.choose 3 1 : ℤ) * 2 ^ 1) * (X - C 2) ^ 11 +
          C ((Nat.choose 3 2 : ℤ) * 2 ^ 2) * (X - C 2) ^ 10 := by
      have h12 : Finset.Icc 1 2 = {1, 2} := by decide
      rw [h12, Finset.sum_pair (by norm_num)]
    simp only [pow_one, mul_one]
    rw [hsum]
    norm_num
    ring
  · let φ := Int.castRingHom (ZMod 3)
    have h1_h : (((X ^ 1 - C 2) ^ 4 - C 13 : ℤ[X]).map φ).eval 1 = 0 := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        eval_sub, eval_pow, eval_X, eval_C]
      decide
    have h1_Q : (Q_paper.map φ).eval 1 = 0 := by
      dsimp [Q_paper]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      decide
    exact (irreducible_X_sub_C (1 : ZMod 3)).not_isUnit
      (hcop.isUnit_of_dvd' (dvd_iff_isRoot.mpr h1_h) (dvd_iff_isRoot.mpr h1_Q))

/-- For `F(x) = (x^3 - 2)^4 - 13`, `3` does not divide the index `[𝓞 K : ℤ[θ]]`. -/
theorem three_not_dvd_index_caseIv_counterexample :
    let hmonic : ((X ^ 3 - C 2) ^ 4 - C 13 : ℤ[X]).Monic := by
      have hg : (X ^ 3 - C (2 : ℤ)).Monic := monic_X_pow_sub_C 2 (by norm_num)
      refine (hg.pow 4).sub_of_left ?_
      rw [degree_eq_natDegree (hg.pow 4).ne_zero, hg.natDegree_pow 4, natDegree_X_pow_sub_C]
      compute_degree!
    let _ : Fact (Irreducible (((X ^ 3 - C 2) ^ 4 - C 13 : ℤ[X]).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_caseIv_counterexample⟩
    ¬ 3 ∣ (adjoinRootPrimitiveElement hmonic irreducible_caseIv_counterexample).index := by
  intro hmonic _
  let θ := adjoinRootPrimitiveElement hmonic irreducible_caseIv_counterexample
  have hmin : minpoly ℤ θ.1 = (X ^ 3 - C 2) ^ 4 - C 13 :=
    minpoly_adjoinRootPrimitiveElement hmonic irreducible_caseIv_counterexample
  have hp3 : Nat.Prime 3 := by decide
  have hd3 : ((3 : ℕ) : ℤ) ∣ (minpoly ℤ θ.1).discr := by
    rw [hmin]
    exact three_dvd_discr_caseIv_counterexample
  rw [not_dvd_index_binomial_comp_iff θ (by norm_num) (by norm_num) hmin hp3 hd3]
  refine ⟨fun h => by norm_num at h, fun _ h => by norm_num at h,
    fun _ h => by norm_num at h, fun _ _ j s hm_eq hps => ?_, fun h => by norm_num at h⟩
  have hj1 : j = 1 := by
    by_contra hj_ne
    rcases lt_or_gt_of_ne hj_ne with hj0 | hj2
    · have hj0' : j = 0 := by omega
      rw [hj0', pow_zero, one_mul] at hm_eq
      exact hps (hm_eq ▸ dvd_rfl)
    · have h9 : 3 ^ 2 ∣ 3 ^ j * s :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega : 2 ≤ j)) s
      rw [← hm_eq] at h9
      omega
  have hs1 : s = 1 := by
    rw [hj1, pow_one] at hm_eq
    omega
  subst hj1 hs1
  let Q : ℤ[X] := C 728 + C 8 * (X ^ 1 - C 2) ^ 11 + C 16 * (X ^ 1 - C 2) ^ 10 +
    C 8 * (X ^ 1 - C 2) ^ 9
  refine ⟨Q, ?_, ?_⟩
  · dsimp [Q]
    rw [caseIvRemainder_def]
    have hsum : (∑ i ∈ Finset.Icc 1 2,
        C ((Nat.choose 3 i : ℤ) * (2 : ℤ) ^ i) * (X - C 2) ^ (12 - i)) =
        C ((Nat.choose 3 1 : ℤ) * 2 ^ 1) * (X - C 2) ^ 11 +
          C ((Nat.choose 3 2 : ℤ) * 2 ^ 2) * (X - C 2) ^ 10 := by
      have h12 : Finset.Icc 1 2 = {1, 2} := by decide
      rw [h12, Finset.sum_pair (by norm_num)]
    have h3_1 : (3 - 1 : ℕ) = 2 := rfl
    have h1_1 : (1 - 1 : ℕ) = 0 := rfl
    have h4_1 : (4 - 1 : ℕ) = 3 := rfl
    simp only [h3_1, h1_1, h4_1, pow_zero, pow_one, mul_one]
    rw [hsum]
    norm_num
    ring
  · let φ := Int.castRingHom (ZMod 3)
    let Qz : (ZMod 3)[X] := C 2 * (X + C 1) ^ 11 + C 1 * (X + C 1) ^ 10 + C 2 * (X + C 1) ^ 9 + C 2
    have hQ_mod : Q.map φ = Qz := by
      dsimp [Q, Qz]
      simp only [φ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, pow_one]
      have h728 : Int.castRingHom (ZMod 3) 728 = 2 := by decide
      have h8 : Int.castRingHom (ZMod 3) 8 = 2 := by decide
      have h16 : Int.castRingHom (ZMod 3) 16 = 1 := by decide
      have h2 : Int.castRingHom (ZMod 3) 2 = 2 := by decide
      have hsub2 : (X - C (2 : ZMod 3)) = X + C 1 := by
        have hc : (-C (2 : ZMod 3)) = C 1 := by
          rw [← C_neg]
          exact congrArg C (by decide : -(2 : ZMod 3) = 1)
        rw [sub_eq_add_neg, hc]
      rw [h728, h8, h16, h2, hsub2]
      ring
    have hh_mod : (((X ^ 1 - C 2) ^ 4 - C 13 : ℤ[X]).map φ) =
        X * (X - C 1) * (X ^ 2 + C 2 * X + C 2) := by
      simp only [φ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        pow_one]
      have h2 : Int.castRingHom (ZMod 3) 2 = 2 := by decide
      have h13 : Int.castRingHom (ZMod 3) 13 = 1 := by decide
      rw [h2, h13]
      have h3z : (C 3 : (ZMod 3)[X]) = 0 := by
        rw [show (3 : ZMod 3) = 0 by decide, C_0]
      have hdiff : (X - C (2 : ZMod 3)) ^ 4 - C 1 -
          X * (X - C 1) * (X ^ 2 + C 2 * X + C 2) =
          C 3 * (-X ^ 3 + C 3 * X ^ 2 - C 4 * X + C 1) := by
        simp only [C_1, map_ofNat]
        ring_nf
        have h3p : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero _ 3
        linear_combination 4 * h3p - 6 * X * h3p + 5 * X ^ 2 * h3p - 2 * X ^ 3 * h3p
      rw [h3z, zero_mul, sub_eq_zero] at hdiff
      exact hdiff
    rw [hh_mod, hQ_mod]
    have hcop_X : IsCoprime (X : (ZMod 3)[X]) Qz := by
      refine (irreducible_X.coprime_iff_not_dvd).mpr fun hdvd => ?_
      obtain ⟨q, hq⟩ := hdvd
      have hev := congrArg (eval 0) hq
      simp only [Qz, eval_mul, eval_X, zero_mul, eval_add, eval_pow, eval_C] at hev
      revert hev; decide
    have hcop_X1 : IsCoprime (X - C 1 : (ZMod 3)[X]) Qz := by
      refine ((irreducible_X_sub_C (1 : ZMod 3)).coprime_iff_not_dvd).mpr fun hdvd => ?_
      have hev := dvd_iff_isRoot.mp hdvd
      simp only [Qz, IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
      revert hev; decide
    have hirr_quad : Irreducible (X ^ 2 + C 2 * X + C 2 : (ZMod 3)[X]) := by
      have hdeg_quad : (X ^ 2 + C 2 * X + C 2 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
      refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
        (by omega) (by omega)).2 ?_
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro u
      have hm : (X ^ 2 + C 2 * X + C 2 : (ZMod 3)[X]).Monic := by
        rw [add_assoc]
        exact monic_X_pow_add (by compute_degree!)
      rw [Polynomial.mem_roots hm.ne_zero]
      intro hroot
      have hev : (X ^ 2 + C 2 * X + C 2 : (ZMod 3)[X]).eval u = 0 := hroot
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
      fin_cases u <;> revert hev <;> decide
    have hcop_quad : IsCoprime (X ^ 2 + C 2 * X + C 2 : (ZMod 3)[X]) Qz := by
      refine (hirr_quad.coprime_iff_not_dvd).mpr fun hdvd => ?_
      have hquad_eq : (X ^ 2 + C 2 * X + C 2 : (ZMod 3)[X]) = (X + C 1) ^ 2 + C 1 := by
        simp only [C_1, map_ofNat]
        ring
      have hrem : Qz = ((X + C 1) ^ 2 + C 1) *
          (C 2 * (X + C 1) ^ 9 + C 1 * (X + C 1) ^ 8 - C 1 * (X + C 1) ^ 6 +
            C 1 * (X + C 1) ^ 4 - C 1 * (X + C 1) ^ 2 + C 1) + C 1 := by
        dsimp [Qz]
        simp only [C_1, map_ofNat]
        ring
      have hdvd1 : (X ^ 2 + C 2 * X + C 2 : (ZMod 3)[X]) ∣ 1 := by
        rw [hquad_eq] at hdvd ⊢
        have hsub := dvd_sub hdvd (dvd_mul_right ((X + C 1) ^ 2 + C 1)
          (C 2 * (X + C 1) ^ 9 + C 1 * (X + C 1) ^ 8 - C 1 * (X + C 1) ^ 6 +
            C 1 * (X + C 1) ^ 4 - C 1 * (X + C 1) ^ 2 + C 1))
        rw [hrem, add_sub_cancel_left] at hsub
        simpa using hsub
      exact hirr_quad.not_isUnit (isUnit_of_dvd_one hdvd1)
    exact (hcop_X.mul_left hcop_X1).mul_left hcop_quad

end ErrataCaseIvCounterexample

end Papers.arxiv_2402_10131
