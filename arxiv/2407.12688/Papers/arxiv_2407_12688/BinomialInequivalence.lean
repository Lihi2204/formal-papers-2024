module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, "Some new
   classes of permutation polynomials and their compositional inverses", arXiv:2407.12688,
   https://arxiv.org/abs/2407.12688, DOI: https://doi.org/10.1016/j.ffa.2025.102685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.PermutationPolynomial.Equivalence
public import Papers.arxiv_2407_12688.OddAndArbitraryClasses
public import Papers.arxiv_2407_12688.KnownClassTable3

import Mathlib.FieldTheory.Finite.Trace

/-!
# Linear Inequivalence of Table 2 Polynomials with Permutation Binomials

This module formalizes Subsection 4.2.2 and Proposition 4.5 of Sartaj Ul Hasan and
Ramandeep Kaur, *Some new classes of permutation polynomials and their compositional inverses*
(`arXiv:2407.12688`, `main.tex`, lines 661–667), together with a
counterexample to the unguarded statement and its sharp repair.

## Main declarations

* `Papers.arxiv_2407_12688.exists_counterexample_prop45`: over $\mathbb{F}_{3^3}$ with $q = 3$,
  $s = 3$, and $r = 3^2 = 9$ (so $\gcd(s, q - 1) = 1$), $f_5(X)$ and the permutation binomial
  $X^3 + X^9$ are both $3$-linearized permutation polynomials and hence linearly equivalent.
* `Papers.arxiv_2407_12688.not_isLinearlyEquivalent_cubicTrace_C_mul_binomial`,
  `Papers.arxiv_2407_12688.not_isLinearlyEquivalent_cubicTrace_binomial`: sharp repaired
  Proposition 4.5 — when $x \mapsto x^s$ is not additive on $\mathbb{F}_{p^m}$, no polynomial of
  the form $L(X) + \mathrm{Tr}_m^{3m}(X)^s$ (with $L$ $(p^m)$-linearized) is linearly equivalent
  to $b X^s + c X^{p^i}$ ($b \neq 0$) or $X^s + c X^{p^i}$ over $\mathbb{F}_{p^{3m}}$, proven via
  the additive radical invariant ($p^{2m}$ vs. $1$).
* `Papers.arxiv_2407_12688.not_isLinearlyEquivalent_permPolyF1_binomial` through
  `Papers.arxiv_2407_12688.not_isLinearlyEquivalent_permPolyF6_binomial` (and their
  `C_mul_binomial` generalizations): explicit instantiations for all six Table-2 classes.
-/

public section

namespace Papers.arxiv_2407_12688

open Polynomial

/-! ### 1. Counterexample to Unguarded Proposition 4.5 -/

section Prop45Counterexample

private lemma ringChar_galoisField (p n : ℕ) [Fact p.Prime] : ringChar (GaloisField p n) = p :=
  CharP.ringChar_of_prime_eq_zero Fact.out (CharP.cast_eq_zero _ p)

/-- **Erratum (Proposition 4.5 / `\label{P2}`)**: Over $\mathbb{F}_{3^3}$ ($p = 3$, $m = 1$,
$q = 3$, $s = 3$, $i = 2$, $r = 3^2 = 9$), $\gcd(s, q - 1) = \gcd(3, 2) = 1$, every Table-2
polynomial $f_5(X)$ ($a \in \mu_{13} \setminus \{1\}$) and the binomial $X^3 + X^9$ are both
$3$-linearized permutation polynomials over $\mathbb{F}_{3^3}$, and therefore linearly equivalent.
This shows that Proposition 4.5 requires the additional hypothesis that $x \mapsto x^s$ is not
additive on $\mathbb{F}_q$. -/
theorem exists_counterexample_prop45 :
    ∃ a ∈ unitCircle (GaloisField 3 (3 * 1)) ((3 ^ 1) ^ 2 + 3 ^ 1 + 1), a ≠ 1 ∧
      Nat.Coprime 3 (3 ^ 1 - 1) ∧
      (permPolyF5 3 1 3 a).IsPermutation ∧
      (X ^ 3 + C (1 : GaloisField 3 (3 * 1)) * X ^ (3 ^ 2)).IsPermutation ∧
      FiniteField.IsLinearlyEquivalent (permPolyF5 3 1 3 a)
        (X ^ 3 + C (1 : GaloisField 3 (3 * 1)) * X ^ (3 ^ 2)) := by
  let K := GaloisField 3 (3 * 1)
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 3 (by decide : 0 < 1)
  have hf5_perm : (permPolyF5 3 1 3 a).IsPermutation :=
    (isPermutation_permPolyF5_iff (by decide) (by decide) ha).mpr ⟨ha1, by decide⟩
  let g : K[X] := X ^ 3 + C (1 : K) * X ^ (3 ^ 2)
  have hcharK : ringChar K = 3 := ringChar_galoisField 3 (3 * 1)
  have hg_lin : g.IsQLinearized (ringChar K) := by
    rw [hcharK]
    refine Polynomial.IsQLinearized.add ?_ (Polynomial.IsQLinearized.C_mul_X_pow 3 2 1)
    simpa only [pow_one] using Polynomial.IsQLinearized.X_pow (R := K) 3 1
  have hf5_lin : (permPolyF5 3 1 3 a).IsQLinearized (ringChar K) := by
    rw [hcharK, permPolyF5_def]
    refine (isQLinearized_prime_linPartF5 3 1 a).add ?_
    rw [relTracePoly_three_mul K 3 (by decide : 0 < 1)]
    have hpow : (X + X ^ (3 ^ 1) + X ^ ((3 ^ 1) ^ 2) : K[X]) ^ 3 =
        X ^ (3 ^ 1) + X ^ (3 ^ 2) + X ^ (3 ^ 3) := by
      rw [add_pow_char, add_pow_char, ← pow_mul, ← pow_mul]
      norm_num
    rw [hpow]
    exact ((Polynomial.IsQLinearized.X_pow (R := K) 3 1).add
      (Polynomial.IsQLinearized.X_pow (R := K) 3 2)).add
      (Polynomial.IsQLinearized.X_pow (R := K) 3 3)
  have hg_perm : g.IsPermutation := by
    refine Finite.injective_iff_bijective.mp fun x y hxy ↦ sub_eq_zero.mp ?_
    have hsub : g.eval (x - y) = 0 := by
      have hadd := FiniteField.eval_add_of_isQLinearized_ringChar hg_lin (x - y) y
      rw [sub_add_cancel] at hadd
      linear_combination hxy - hadd
    by_contra hz
    set z : K := x - y
    have hgz : z ^ 3 + z ^ 9 = 0 := by
      simpa [g] using hsub
    have hz6 : z ^ 6 = -1 := by
      have hmul : z ^ 3 * (1 + z ^ 6) = 0 := by linear_combination hgz
      have h1 : 1 + z ^ 6 = 0 := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hz)
      linear_combination h1
    let _ : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card K = 27 := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 3 (by decide)
    have hz26 : z ^ 26 = 1 := by
      simpa [hcard] using FiniteField.pow_card_sub_one_eq_one z hz
    have hz24 : z ^ 24 = 1 := by
      calc z ^ 24 = (z ^ 6) ^ 4 := by ring
        _ = (-1 : K) ^ 4 := by rw [hz6]
        _ = 1 := by norm_num
    have hz2 : z ^ 2 = 1 := by
      calc z ^ 2 = z ^ 2 * z ^ 24 := by rw [hz24]; ring
        _ = z ^ 26 := by ring
        _ = 1 := hz26
    have hz6_one : z ^ 6 = 1 := by
      calc z ^ 6 = (z ^ 2) ^ 3 := by ring
        _ = 1 := by rw [hz2, one_pow]
    have h2 : (2 : K) = 0 := by linear_combination hz6 - hz6_one
    have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h2)
    omega
  exact ⟨a, ha, ha1, by decide, hf5_perm, hg_perm,
    FiniteField.isLinearlyEquivalent_of_isQLinearized_ringChar hf5_lin hf5_perm hg_lin hg_perm⟩

end Prop45Counterexample

/-! ### 2. Sharp Repaired Proposition 4.5 via the Additive Radical Invariant -/

section Prop45Repaired

private lemma eval_add_C_mul_X_pow_prime_pow {p m : ℕ} [Fact p.Prime]
    (c : GaloisField p (3 * m)) (i : ℕ) (x y : GaloisField p (3 * m)) :
    (C c * X ^ (p ^ i)).eval (x + y) =
      (C c * X ^ (p ^ i)).eval x + (C c * X ^ (p ^ i)).eval y := by
  simp only [eval_mul, eval_C, eval_X_pow, add_pow_char_pow, mul_add]

private lemma natCard_ker_relTracePoly {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    Nat.card {x : GaloisField p (3 * m) |
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0} = (p ^ m) ^ 2 := by
  let E := GaloisField p (3 * m); let F := baseField p m (3 * m)
  have h3m : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hker : ∀ x : E, x ∈ {x : E | (relTracePoly E p m (3 * m)).eval x = 0} ↔
      x ∈ LinearMap.ker (Algebra.trace F E) := fun x ↦ by
    rw [Set.mem_ofPred_eq, LinearMap.mem_ker,
      eval_relTracePoly_eq_algebraTrace hm h3m (dvd_mul_left m 3) x,
      ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hker), FiniteField.natCard_ker_trace,
    finrank_baseField_three_mul hm, natCard_baseField_three_mul hm]

/-- **Sharp Repaired Proposition 4.5 (`\label{P2}`, general leading coefficient)**: over
$\mathbb{F}_{p^{3m}}$ ($0 < m$), if $0 < s$ and $u \mapsto u^s$ is not additive on
$\mathbb{F}_{p^m}$, then for any $(p^m)$-linearized polynomial $L$, any $b \neq 0$, any $c$, and
any $i \in \mathbb{N}$, the polynomial $L(X) + \mathrm{Tr}_m^{3m}(X)^s$ is NOT linearly equivalent
to the binomial $b X^s + c X^{p^i}$. -/
theorem not_isLinearlyEquivalent_cubicTrace_C_mul_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L : (GaloisField p (3 * m))[X]} (hL : L.IsQLinearized (p ^ m))
    {b : GaloisField p (3 * m)} (hb : b ≠ 0) (c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (C b * X ^ s + C c * X ^ (p ^ i)) := by
  let E := GaloisField p (3 * m); let F := baseField p m (3 * m)
  intro hEq
  have hcard_eq := FiniteField.natCard_additiveRadical_eq_of_isLinearlyEquivalent hEq
  have hcardF : Nat.card F = p ^ m := natCard_baseField_three_mul hm
  have hL_add : ∀ x y : E, L.eval (x + y) = L.eval x + L.eval y :=
    (hcardF ▸ hL).eval_add
  have hTr_lin : (relTracePoly E p m (3 * m)).IsQLinearized (Nat.card F) :=
    hcardF ▸ isQLinearized_relTracePoly E p m (3 * m)
  have hrad_lhs :
      FiniteField.additiveRadical (L + (relTracePoly E p m (3 * m)) ^ s) =
        {x : E | (relTracePoly E p m (3 * m)).eval x = 0} :=
    additiveRadical_add_pow_eq_ker_of_isQLinearized hL_add hTr_lin hs hpow
  have hpowE : ∃ u v : E, (u + v) ^ s ≠ u ^ s + v ^ s := by
    obtain ⟨u, v, huv⟩ := hpow
    refine ⟨algebraMap F E u, algebraMap F E v, fun h ↦ huv ?_⟩
    apply (algebraMap F E).injective
    simpa only [map_add, map_pow] using h
  have hrad_rhs :
      FiniteField.additiveRadical (C b * X ^ s + C c * X ^ (p ^ i)) = {0} :=
    FiniteField.additiveRadical_C_mul_X_pow_add_eq_singleton_zero hb
      (eval_add_C_mul_X_pow_prime_pow c i) hs hpowE
  rw [hrad_lhs, hrad_rhs, natCard_ker_relTracePoly hm, Nat.card_unique] at hcard_eq
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ m := le_trans hp2 (Nat.le_self_pow hm.ne' p)
  nlinarith

/-- **Sharp Repaired Proposition 4.5**: over $\mathbb{F}_{p^{3m}}$ ($0 < m$), if
$0 < s$ and $u \mapsto u^s$ is not additive on $\mathbb{F}_{p^m}$, then for any $(p^m)$-linearized
polynomial $L$, any $c \in \mathbb{F}_{p^{3m}}$, and any $i \in \mathbb{N}$, the polynomial
$L(X) + \mathrm{Tr}_m^{3m}(X)^s$ is NOT linearly equivalent to the binomial $X^s + c X^{p^i}$. -/
theorem not_isLinearlyEquivalent_cubicTrace_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    {L : (GaloisField p (3 * m))[X]} (hL : L.IsQLinearized (p ^ m))
    (c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (X ^ s + C c * X ^ (p ^ i)) := by
  simpa only [C_1, one_mul] using
    not_isLinearlyEquivalent_cubicTrace_C_mul_binomial hm hs hpow hL one_ne_zero c

end Prop45Repaired

/-! ### 3. Explicit Corollaries for the Six Table-2 Classes -/

section Table2Corollaries

/-- Sharp repaired Proposition 4.5 for Table-2 class $f_1$ (`permPolyF1`). -/
theorem not_isLinearlyEquivalent_permPolyF1_binomial {m k s i : ℕ}
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField 2 m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a c : GaloisField 2 (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF1 m k s a) (X ^ s + C c * X ^ (2 ^ i)) := by
  rw [permPolyF1_def]
  exact not_isLinearlyEquivalent_cubicTrace_binomial hm hs hpow (isQLinearized_linPartF1 m k a) c

/-- Sharp repaired Proposition 4.5 for Table-2 class $f_2$ (`permPolyF2`). -/
theorem not_isLinearlyEquivalent_permPolyF2_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF2 p m s a) (X ^ s + C c * X ^ (p ^ i)) := by
  rw [permPolyF2_def]
  exact not_isLinearlyEquivalent_cubicTrace_binomial hm hs hpow (isQLinearized_linPartF2 p m a) c

/-- Sharp repaired Proposition 4.5 for Table-2 class $f_3$ (`permPolyF3`). -/
theorem not_isLinearlyEquivalent_permPolyF3_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF3 p m s a) (X ^ s + C c * X ^ (p ^ i)) := by
  rw [permPolyF3_def]
  exact not_isLinearlyEquivalent_cubicTrace_binomial hm hs hpow (isQLinearized_linPartF3 p m a) c

/-- Sharp repaired Proposition 4.5 for Table-2 class $f_4$ (`permPolyF4`). -/
theorem not_isLinearlyEquivalent_permPolyF4_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF4 p m s a) (X ^ s + C c * X ^ (p ^ i)) := by
  rw [permPolyF4_def]
  exact not_isLinearlyEquivalent_cubicTrace_binomial hm hs hpow (isQLinearized_linPartF4 p m a) c

/-- Sharp repaired Proposition 4.5 for Table-2 class $f_5$ (`permPolyF5`). -/
theorem not_isLinearlyEquivalent_permPolyF5_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF5 p m s a) (X ^ s + C c * X ^ (p ^ i)) := by
  rw [permPolyF5_def]
  exact not_isLinearlyEquivalent_cubicTrace_binomial hm hs hpow (isQLinearized_linPartF5 p m a) c

/-- Sharp repaired Proposition 4.5 for Table-2 class $f_6$ (`permPolyF6`). -/
theorem not_isLinearlyEquivalent_permPolyF6_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF6 p m s a) (X ^ s + C c * X ^ (p ^ i)) := by
  rw [permPolyF6_def]
  exact not_isLinearlyEquivalent_cubicTrace_binomial hm hs hpow (isQLinearized_linPartF6 p m a) c

/-- Sharp repaired Proposition 4.5 (general leading coefficient $b \neq 0$) for Table-2 class
$f_1$ (`permPolyF1`). -/
theorem not_isLinearlyEquivalent_permPolyF1_C_mul_binomial {m k s i : ℕ}
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField 2 m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a : GaloisField 2 (3 * m)) {b : GaloisField 2 (3 * m)} (hb : b ≠ 0)
    (c : GaloisField 2 (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF1 m k s a)
      (C b * X ^ s + C c * X ^ (2 ^ i)) := by
  rw [permPolyF1_def]
  exact not_isLinearlyEquivalent_cubicTrace_C_mul_binomial hm hs hpow
    (isQLinearized_linPartF1 m k a) hb c

/-- Sharp repaired Proposition 4.5 (general leading coefficient $b \neq 0$) for Table-2 class
$f_2$ (`permPolyF2`). -/
theorem not_isLinearlyEquivalent_permPolyF2_C_mul_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a : GaloisField p (3 * m)) {b : GaloisField p (3 * m)} (hb : b ≠ 0)
    (c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF2 p m s a)
      (C b * X ^ s + C c * X ^ (p ^ i)) := by
  rw [permPolyF2_def]
  exact not_isLinearlyEquivalent_cubicTrace_C_mul_binomial hm hs hpow
    (isQLinearized_linPartF2 p m a) hb c

/-- Sharp repaired Proposition 4.5 (general leading coefficient $b \neq 0$) for Table-2 class
$f_3$ (`permPolyF3`). -/
theorem not_isLinearlyEquivalent_permPolyF3_C_mul_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a : GaloisField p (3 * m)) {b : GaloisField p (3 * m)} (hb : b ≠ 0)
    (c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF3 p m s a)
      (C b * X ^ s + C c * X ^ (p ^ i)) := by
  rw [permPolyF3_def]
  exact not_isLinearlyEquivalent_cubicTrace_C_mul_binomial hm hs hpow
    (isQLinearized_linPartF3 p m a) hb c

/-- Sharp repaired Proposition 4.5 (general leading coefficient $b \neq 0$) for Table-2 class
$f_4$ (`permPolyF4`). -/
theorem not_isLinearlyEquivalent_permPolyF4_C_mul_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a : GaloisField p (3 * m)) {b : GaloisField p (3 * m)} (hb : b ≠ 0)
    (c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF4 p m s a)
      (C b * X ^ s + C c * X ^ (p ^ i)) := by
  rw [permPolyF4_def]
  exact not_isLinearlyEquivalent_cubicTrace_C_mul_binomial hm hs hpow
    (isQLinearized_linPartF4 p m a) hb c

/-- Sharp repaired Proposition 4.5 (general leading coefficient $b \neq 0$) for Table-2 class
$f_5$ (`permPolyF5`). -/
theorem not_isLinearlyEquivalent_permPolyF5_C_mul_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a : GaloisField p (3 * m)) {b : GaloisField p (3 * m)} (hb : b ≠ 0)
    (c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF5 p m s a)
      (C b * X ^ s + C c * X ^ (p ^ i)) := by
  rw [permPolyF5_def]
  exact not_isLinearlyEquivalent_cubicTrace_C_mul_binomial hm hs hpow
    (isQLinearized_linPartF5 p m a) hb c

/-- Sharp repaired Proposition 4.5 (general leading coefficient $b \neq 0$) for Table-2 class
$f_6$ (`permPolyF6`). -/
theorem not_isLinearlyEquivalent_permPolyF6_C_mul_binomial {p m s i : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (a : GaloisField p (3 * m)) {b : GaloisField p (3 * m)} (hb : b ≠ 0)
    (c : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent (permPolyF6 p m s a)
      (C b * X ^ s + C c * X ^ (p ^ i)) := by
  rw [permPolyF6_def]
  exact not_isLinearlyEquivalent_cubicTrace_C_mul_binomial hm hs hpow
    (isQLinearized_linPartF6 p m a) hb c

end Table2Corollaries

end Papers.arxiv_2407_12688
